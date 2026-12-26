import OMAReductions.R_bicyclic_graph_maximal_energy_R2

-- Credit: @longvvy

noncomputable section

namespace Bicyclic

open Matrix Complex Finset
open OMA.S_bicyclic_graph_maximal_energy

variable {V : Type} [Fintype V] [DecidableEq V]

def mat (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) : Matrix V V ℂ :=
  (x : ℂ) • 1 + I • G.adjMatrix ℂ

theorem det_real (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    (x ^ 2 • (1 : Matrix V V ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det =
      ‖(mat G x).det‖ ^ 2 := by
  have he : (G.adjMatrix ℝ).map (algebraMap ℝ ℂ) = G.adjMatrix ℂ := by
    ext i j
    simp [SimpleGraph.adjMatrix_apply, apply_ite]
  have hc : (mat G x).map (starRingEnd ℂ) =
      (x : ℂ) • (1 : Matrix V V ℂ) - I • G.adjMatrix ℂ := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [mat]
    · simp [mat, h, SimpleGraph.adjMatrix_apply, apply_ite, sub_eq_add_neg]
  have hm : (x ^ 2 • (1 : Matrix V V ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).map
      (algebraMap ℝ ℂ) = mat G x * (mat G x).map (starRingEnd ℂ) := by
    rw [hc, mat, add_mul, mul_sub, mul_sub]
    simp only [smul_mul_smul_comm, one_mul, mul_one, I_mul_I, neg_smul, one_smul]
    rw [mul_comm I (x : ℂ)]
    have h : (x ^ 2 • (1 : Matrix V V ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).map
        (algebraMap ℝ ℂ) = ((x : ℂ) ^ 2) • (1 : Matrix V V ℂ) +
          G.adjMatrix ℂ * G.adjMatrix ℂ := by
      rw [← he, ← Matrix.map_mul]
      ext i j
      by_cases e : i = j
      · subst j
        simp
      · simp [e]
    rw [h, sq]
    abel
  apply Complex.ofReal_injective
  change (algebraMap ℝ ℂ) (Matrix.det (x ^ 2 • (1 : Matrix V V ℝ) +
    G.adjMatrix ℝ * G.adjMatrix ℝ)) = _
  refine ((RingHom.map_det (algebraMap ℝ ℂ) _).trans (congrArg Matrix.det hm)).trans ?_
  rw [det_mul]
  refine (congrArg ((mat G x).det * ·) (RingHom.map_det (starRingEnd ℂ) _).symm).trans ?_
  exact (Complex.mul_conj _).trans (by rw [Complex.normSq_eq_norm_sq])

def dropAt (M : Matrix V V ℂ) (k : V) : Matrix V V ℂ :=
  of fun i j => if i = k then if j = k then 1 else 0
    else if j = k then 0 else M i j

theorem det_single_row (M : Matrix V V ℂ) (k : V) (a : ℂ)
    (h : ∀ j, M k j = if j = k then a else 0) :
    M.det = a * (dropAt M k).det := by
  let N := M.updateRow k (fun j => if j = k then 1 else 0)
  have e : M = N.updateRow k (a • N k) := by
    ext i j
    by_cases hi : i = k
    · subst i
      simp [N, h, mul_ite]
    · simp [N, hi]
  have f : (dropAt M k).det = N.det := by
    apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = k then 0 else -M i k) k
    · simp
    intro i j
    by_cases hi : i = k
    · subst i
      simp [dropAt, N]
    by_cases hj : j = k
    · subst j
      simp [dropAt, N, hi]
    simp [dropAt, N, hi, hj]
  rw [f]
  calc
    M.det = (N.updateRow k (a • N k)).det := congrArg Matrix.det e
    _ = a * N.det := by rw [det_updateRow_smul, updateRow_eq_self]

theorem det_diagonal_add (M N : Matrix V V ℂ) (k : V) (a : ℂ)
    (h : ∀ i j, M i j = N i j + if i = k ∧ j = k then a else 0) :
    M.det = N.det + a * (dropAt N k).det := by
  let r : V → ℂ := fun j => if j = k then a else 0
  have e : M = N.updateRow k (N k + r) := by
    ext i j
    by_cases hi : i = k
    · subst i
      simp [h, r]
    simp [h, hi]
  have f : dropAt (N.updateRow k r) k = dropAt N k := by
    ext i j
    by_cases hi : i = k <;> simp [dropAt, hi]
  rw [e, det_updateRow_add, updateRow_eq_self, det_single_row (N.updateRow k r) k a, f]
  intro j
  simp [r]

def pivot (M : Matrix V V ℂ) (k : V) : Matrix V V ℂ :=
  of fun i j => if i = k then if j = k then 1 else 0 else
    if j = k then 0 else M i j - M i k * M k j / M k k

theorem det_pivot (M : Matrix V V ℂ) (k : V) (h : M k k ≠ 0) :
    M.det = M k k * (pivot M k).det := by
  let c := fun i => if i = k then 0 else -M i k / M k k
  let N : Matrix V V ℂ := of fun i j => M i j + c i * M k j
  have e : N.det = M.det :=
    det_eq_of_forall_row_eq_smul_add_const c k (by simp [c]) (fun _ _ => rfl)
  have f : dropAt Nᵀ k = (pivot M k)ᵀ := by
    ext i j
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj, dropAt, pivot, N, c]
    ring
  rw [← e, ← det_transpose, det_single_row _ k (M k k), f, det_transpose]
  intro j
  by_cases hj : j = k
  · subst j
    simp [N, c]
  simp [N, c, hj]
  field_simp
  ring

def part (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) (s : Finset V) :
    Matrix V V ℂ := of fun i j =>
  if i = j then if i ∈ s then (x : ℂ) else 1
  else if i ∈ s ∧ j ∈ s ∧ G.Adj i j then I else 0

variable (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ)

theorem full : part G x univ = mat G x := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [part, mat]
  simp [part, mat, h, SimpleGraph.adjMatrix_apply, mul_ite]

omit [Fintype V] in
theorem drop_part (s : Finset V) (k : V) :
    dropAt (part G x s) k = part G x (s.erase k) := by
  ext i j
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j
      simp [part, dropAt]
    simp [part, dropAt, hj, Ne.symm hj]
  by_cases hj : j = k
  · subst j
    simp [part, dropAt, hi]
  simp [part, dropAt, hi, hj]

theorem leaf (hx : 0 < x) (s : Finset V) (k u : V) (hk : k ∈ s) (hu : u ∈ s)
    (ha : ∀ j ∈ s, G.Adj k j ↔ j = u) :
    (part G x s).det = x * (part G x (s.erase k)).det +
      (part G x ((s.erase k).erase u)).det := by
  have hu' : u ≠ k := ((ha u hu).mpr rfl).ne.symm
  have d : part G x s k k = (x : ℂ) := by simp [part, hk]
  have e : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have r : ∀ j, part G x s k j = if j = k then (x : ℂ) else if j = u then I else 0 := by
    intro j
    by_cases hj : j = k
    · simp [hj, d]
    by_cases hj' : j ∈ s
    · simp [part, hk, hj, Ne.symm hj, hj', ha j hj']
    have hj'' : j ≠ u := fun h => hj' (h ▸ hu)
    simp [part, hk, hj, Ne.symm hj, hj', hj'']
  have c : ∀ i, part G x s i k = part G x s k i := by
    intro i
    by_cases hi : i = k
    · rw [hi]
    simp [part, hi, Ne.symm hi, hk, show G.Adj i k ↔ G.Adj k i from G.adj_comm i k]
  have p : ∀ i j, pivot (part G x s) k i j =
      part G x (s.erase k) i j + if i = u ∧ j = u then (x : ℂ)⁻¹ else 0 := by
    intro i j
    rw [← drop_part]
    by_cases hi : i = k
    · subst i
      simp [pivot, dropAt, Ne.symm hu']
    by_cases hj : j = k
    · subst j
      simp [pivot, dropAt, hi, Ne.symm hu']
    simp only [pivot, dropAt, of_apply, if_neg hi, if_neg hj, c i, d, r i, r j]
    by_cases hi' : i = u <;> by_cases hj' : j = u <;>
      simp [hi', hj', I_mul_I, div_eq_mul_inv]
  rw [det_pivot _ k (d ▸ e), d, det_diagonal_add _ _ _ _ p, drop_part, mul_add,
    ← mul_assoc, mul_inv_cancel₀ e, one_mul]

def weight (t : ℝ) (s : Finset V) := ‖(part G x s).det‖ / t ^ s.card

theorem weight_leaf (hx : 0 < x) (t : ℝ) (ht : 0 < t) (htx : t * t = x * t + 1)
    (s : Finset V) (k u : V) (hk : k ∈ s) (hu : u ∈ s)
    (ha : ∀ j ∈ s, G.Adj k j ↔ j = u) :
    weight G x t s ≤ (1 - t⁻¹ ^ 2) * weight G x t (s.erase k) +
      t⁻¹ ^ 2 * weight G x t ((s.erase k).erase u) := by
  have hu' : u ≠ k := ((ha u hu).mpr rfl).ne.symm
  have c₁ : s.card = (s.erase k).card + 1 := (card_erase_add_one hk).symm
  have c₂ : (s.erase k).card = ((s.erase k).erase u).card + 1 :=
    (card_erase_add_one (mem_erase.mpr ⟨hu', hu⟩)).symm
  have e : 1 - t⁻¹ ^ 2 = x / t := by
    field_simp
    linarith
  unfold weight
  rw [leaf G x hx s k u hk hu ha, e, c₁, c₂, pow_succ, pow_succ]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  exact le_of_eq (by field_simp)

def fib (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 => x * fib x (n + 1) + fib x n

def prev (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => fib x n

theorem fib_step (n : ℕ) : fib x (n+1) = x * fib x n + prev x n := by
  cases n <;> simp [fib, prev]

theorem fib_pos (hx : 0 < x) (n : ℕ) : 0 < fib x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fib]
  | one => simpa [fib] using hx
  | more n h₁ h₂ => rw [fib]; positivity

def diagD (x : ℝ) (n : ℕ) : ℂ := (prev x n : ℂ) / fib x n

def offD (x : ℝ) (n : ℕ) : ℂ := I * (-I) ^ n / fib x n

theorem fib_ratio (hx : 0 < x) (n : ℕ) :
    (x + diagD x n) * fib x n = (fib x (n+1) : ℂ) := by
  have h : (fib x n : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx n).ne'
  rw [diagD, add_mul, div_mul_cancel₀ _ h, fib_step]
  push_cast
  rfl

theorem den_ne (hx : 0 < x) (n : ℕ) : (x : ℂ) + diagD x n ≠ 0 := by
  have h : (fib x (n+1) : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
  rw [← fib_ratio x hx] at h
  exact left_ne_zero_of_mul h

theorem diag_step (hx : 0 < x) (n : ℕ) :
    diagD x (n+1) = ((x : ℂ) + diagD x n)⁻¹ := by
  have h : (fib x n : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx n).ne'
  rw [diagD, prev, ← fib_ratio x hx]
  field_simp

theorem off_step (hx : 0 < x) (n : ℕ) :
    offD x (n+1) = -I * offD x n / (x + diagD x n) := by
  rw [offD, offD, ← fib_ratio x hx, pow_succ, ← div_div]
  ring

theorem invariant (hx : 0 < x) (n : ℕ) :
    offD x n ^ 2 = diagD x n * (x + diagD x n) - 1 := by
  induction n with
  | zero => simp [offD, diagD, fib, prev, I_sq]
  | succ n ih =>
    rw [off_step x hx, diag_step x hx, div_pow, mul_pow, neg_sq, I_sq, ih]
    have h := den_ne x hx n
    field_simp
    ring

def pt (i a : V) : ℂ := if i = a then 1 else 0

def node (a : V) (d : ℂ) : Matrix V V ℂ :=
  of fun i j => d * pt i a * pt j a

def link (a b : V) (d w : ℂ) : Matrix V V ℂ :=
  of fun i j => d * (pt i a * pt j a + pt i b * pt j b) +
    w * (pt i a * pt j b + pt i b * pt j a)

def wire (x : ℝ) (a : V) : List V → V → Matrix V V ℂ
  | [], b => link a b 0 I
  | k :: l, b => link a k 0 I + node k (x - 1) + wire x k l b

def Free (M : Matrix V V ℂ) (k : V) : Prop :=
  ∀ i, M k i = pt i k ∧ M i k = pt i k

omit [Fintype V] in
theorem Free.more {M : Matrix V V ℂ} {k a b : V} (h : Free M k) (ha : k ≠ a)
    (hb : k ≠ b) (d w : ℂ) :
    Free (M + link a b d w) k := by
  intro i
  simp [link, (h i).1, (h i).2, pt, ha, hb]

omit [Fintype V] in
theorem Free.add_node {M : Matrix V V ℂ} {k a : V} (h : Free M k) (ha : k ≠ a)
    (d : ℂ) : Free (M + node a d) k := by
  intro i
  simp [node, (h i).1, (h i).2, pt, ha]

omit [Fintype V] in
theorem Free.add_wire {M : Matrix V V ℂ} {k a b : V} {l : List V}
    (h : Free M k) (ha : k ≠ a) (hb : k ≠ b) (hl : k ∉ l) :
    Free (M + wire x a l b) k := by
  induction l generalizing M a with
  | nil => exact h.more ha hb _ _
  | cons c l ih =>
    simp only [List.mem_cons, not_or] at hl
    rw [wire, ← add_assoc, ← add_assoc]
    exact ih ((h.more ha hl.1 _ _).add_node hl.1 _) hl.1 hl.2

private theorem contract_entry (hx : 0 < x) (n : ℕ) (a b c e y : ℂ) :
    y + diagD x n * (b * e) -
      (I * a + offD x n * b) * (I * c + offD x n * e) / (x + diagD x n) =
    y + (diagD x (n+1) * (a * c + b * e) + offD x (n+1) * (a * e + b * c)) := by
  rw [diag_step x hx, off_step x hx]
  have h := den_ne x hx n
  field_simp
  linear_combination -a * c * I_sq - b * e * invariant x hx n

theorem contract (hx : 0 < x) (M : Matrix V V ℂ) (k a b : V) (n : ℕ) (h : Free M k)
    (ha : k ≠ a) (hb : k ≠ b) :
    (M + link a k 0 I + node k (x - 1) + link k b (diagD x n) (offD x n)).det =
      (x + diagD x n) * (M + link a b (diagD x (n+1)) (offD x (n+1))).det := by
  let N := M + link a k 0 I + node k (x - 1) + link k b (diagD x n) (offD x n)
  have d : N k k = x + diagD x n := by
    simp [N, link, node, (h k).1, pt, ha, hb]
  change N.det = _
  rw [det_pivot N k (d ▸ den_ne x hx n), d]
  congr 2
  ext i j
  by_cases hi : i = k
  · subst i
    simp [pivot, link, (h j).1, pt, ha, hb]
  by_cases hj : j = k
  · subst j
    simp [pivot, link, (h i).2, pt, hi, ha, hb]
  have tk : pt k k = 1 := if_pos rfl
  have ta : pt k a = 0 := if_neg ha
  have tb : pt k b = 0 := if_neg hb
  have ti : pt i k = 0 := if_neg hi
  have tj : pt j k = 0 := if_neg hj
  simp only [pivot, of_apply, if_neg hi, if_neg hj, d]
  simp only [N, Matrix.add_apply, link, node, of_apply, (h i).2, (h j).1, ti, tj, tk, ta, tb,
    zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
  exact contract_entry x hx n _ _ _ _ _

theorem det_wire (hx : 0 < x) (M : Matrix V V ℂ) (a b : V) (l : List V)
    (hd : l.Nodup) (hf : ∀ i ∈ l, Free M i) (ha : a ∉ l) (hb : b ∉ l) :
    (M + wire x a l b).det =
      (fib x l.length : ℂ) * (M + link a b (diagD x l.length) (offD x l.length)).det := by
  induction l generalizing M a with
  | nil => simp [wire, fib, prev, diagD, offD]
  | cons k l ih =>
    simp only [List.mem_cons, not_or, List.nodup_cons, List.length_cons] at ha hb hd ⊢
    rw [wire, ← add_assoc, ← add_assoc, ih _ k hd.2 _ hd.1 hb.2,
      contract x hx M k a b l.length (hf k List.mem_cons_self) (Ne.symm ha.1) (Ne.symm hb.1),
      ← mul_assoc, mul_comm (fib x l.length : ℂ) (x + diagD x l.length), fib_ratio x hx]
    intro i hi
    have hik : i ≠ k := by rintro rfl; exact hd.1 hi
    have hia : i ≠ a := by rintro rfl; exact ha.2 hi
    exact ((hf i (List.mem_cons_of_mem k hi)).more hia hik _ _).add_node hik _

omit [Fintype V] in
theorem free_one (i : V) : Free (1 : Matrix V V ℂ) i := by
  intro j
  simp [one_apply, pt, eq_comm]

omit [Fintype V] in
theorem link_loop (a : V) (d w : ℂ) : link a a d w = node a (2 * (d + w)) := by
  ext i j
  simp only [link, node, of_apply]
  ring

theorem det_one_node (a : V) (d : ℂ) : (1 + node a d).det = 1 + d := by
  have e : dropAt (1 + node a d) a = 1 := by
    ext i j
    by_cases hi : i = a <;> by_cases hj : j = a <;>
      simp [hi, hj, dropAt, node, pt, one_apply]
    grind
  rw [det_single_row _ a (1 + d), e, det_one, mul_one]
  intro j
  by_cases hj : j = a <;> simp [node, pt, one_apply, hj]
  grind

def two (a b : V) (d e w : ℂ) : Matrix V V ℂ :=
  1 + node a (d - 1) + node b (e - 1) + link a b 0 w

theorem det_two_ne (a b : V) (h : a ≠ b) (d e w : ℂ) (hd : d ≠ 0) :
    (two a b d e w).det = d * e - w ^ 2 := by
  have r : two a b d e w a a = d := by simp [two, node, link, pt, h]
  have p : pivot (two a b d e w) a = 1 + node b (e - 1 - w ^ 2 / d) := by
    ext i j
    by_cases hi : i = a
    · subst i
      simp [pivot, node, pt, one_apply, h, eq_comm]
    by_cases hj : j = a
    · subst j
      simp [pivot, node, pt, one_apply, h, hi]
    simp only [pivot, of_apply, if_neg hi, if_neg hj, r]
    simp [two, node, link, pt, h, one_apply, hi, hj, Ne.symm hj]
    split_ifs <;> ring
  rw [det_pivot _ a (by rw [r]; exact hd), r, p, det_one_node]
  field_simp
  ring

theorem det_two (a b : V) (h : a ≠ b) (d e w : ℂ) :
    (two a b d e w).det = d * e - w ^ 2 := by
  by_cases hd : d ≠ 0
  · exact det_two_ne a b h d e w hd
  push Not at hd
  subst d
  have t : ∀ i j, two a b 1 e w i j = two a b 0 e w i j + if i = a ∧ j = a then 1 else 0 := by
    intro i j
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [two, node, pt, hi, hj, h]
    ring
  have r : dropAt (two a b 0 e w) a = 1 + node b (e - 1) := by
    ext i j
    by_cases hi : i = a <;> by_cases hj : j = a <;>
      simp [hi, hj, h, dropAt, two, node, link, pt, one_apply]
    grind
  have v := det_diagonal_add _ _ _ _ t
  rw [det_two_ne a b h _ _ _ one_ne_zero, r, det_one_node] at v
  linear_combination -v

def frame (x : ℝ) (a b c d : V) (l m r : List V) : Matrix V V ℂ :=
  1 + node a (x - 1) + node b (x - 1) + wire x a l c + wire x b m d + wire x a r b

def reduced (x : ℝ) (a b c d : V) (l m r : ℕ) : Matrix V V ℂ :=
  1 + node a (x - 1) + node b (x - 1) + link a c (diagD x l) (offD x l) +
    link b d (diagD x m) (offD x m) + link a b (diagD x r) (offD x r)

theorem det_frame (hx : 0 < x) (a b c d : V) (l m r : List V)
    (hc : c = a ∨ c = b) (hd : d = a ∨ d = b)
    (hn : (a :: b :: (l ++ m ++ r)).Nodup) :
    (frame x a b c d l m r).det =
      (fib x r.length : ℂ) * (fib x m.length * (fib x l.length *
      (reduced x a b c d l.length m.length r.length).det)) := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn
  obtain ⟨⟨_, ⟨ha₁, ha₂⟩, ha₃⟩, ⟨⟨hb₁, hb₂⟩, hb₃⟩, ⟨hl, hm, hlm⟩, hr, hmr⟩ := hn
  have hc₁ : c ∉ l := hc.elim (fun h => h ▸ ha₁) (fun h => h ▸ hb₁)
  have hd₂ : d ∉ m := hd.elim (fun h => h ▸ ha₂) (fun h => h ▸ hb₂)
  have ne : ∀ i, i ≠ a → i ≠ b → i ≠ c ∧ i ≠ d := by
    intro i ha hb
    constructor <;> rintro rfl <;> tauto
  have nr : ∀ i ∈ r, Free (1 + node a (x - 1) + node b (x - 1) +
      wire x a l c + wire x b m d) i := by
    intro i hi
    have ia : i ≠ a := by rintro rfl; exact ha₃ hi
    have ib : i ≠ b := by rintro rfl; exact hb₃ hi
    have ij := ne i ia ib
    have il : i ∉ l := fun h => hmr i (.inl h) i hi rfl
    have im : i ∉ m := fun h => hmr i (.inr h) i hi rfl
    exact ((((free_one i).add_node ia _).add_node ib _).add_wire x ia ij.1 il).add_wire x ib ij.2 im
  have nm : ∀ i ∈ m, Free (1 + node a (x - 1) + node b (x - 1) +
      wire x a l c + link a b (diagD x r.length) (offD x r.length)) i := by
    intro i hi
    have ia : i ≠ a := by rintro rfl; exact ha₂ hi
    have ib : i ≠ b := by rintro rfl; exact hb₂ hi
    have il : i ∉ l := fun h => hlm i h i hi rfl
    exact ((((free_one i).add_node ia _).add_node ib _).add_wire x ia (ne i ia ib).1 il).more ia ib _ _
  have nl : ∀ i ∈ l, Free (1 + node a (x - 1) + node b (x - 1) +
      link a b (diagD x r.length) (offD x r.length) + link b d (diagD x m.length) (offD x m.length)) i := by
    intro i hi
    have ia : i ≠ a := by rintro rfl; exact ha₁ hi
    have ib : i ≠ b := by rintro rfl; exact hb₁ hi
    exact ((((free_one i).add_node ia _).add_node ib _).more ia ib _ _).more ib (ne i ia ib).2 _ _
  rw [frame, det_wire x hx _ a b r hr nr ha₃ hb₃, add_right_comm _ (wire x b m d),
    det_wire x hx _ b d m hm nm hb₂ hd₂, add_right_comm _ (wire x a l c),
    add_right_comm _ (wire x a l c), det_wire x hx _ a c l hl nl ha₁ hc₁, reduced]
  congr 4
  abel

def rim (x : ℝ) (l : ℕ) : ℂ := x + 2 * (diagD x l + offD x l)

theorem det_loops (hx : 0 < x) (a b : V) (l m r : List V)
    (hn : (a :: b :: (l ++ m ++ r)).Nodup) :
    (frame x a b a b l m r).det = (fib x r.length : ℂ) * (fib x m.length *
      (fib x l.length * ((rim x l.length + diagD x r.length) *
        (rim x m.length + diagD x r.length) - offD x r.length ^ 2))) := by
  have hab : a ≠ b := by
    intro h
    exact (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (.inl h))
  rw [det_frame x hx a b a b l m r (.inl rfl) (.inr rfl) hn,
    ← det_two a b hab]
  congr 4
  ext i j
  simp only [reduced, two, rim, node, link, Matrix.add_apply, of_apply]
  ring

theorem det_theta (hx : 0 < x) (a b : V) (l m r : List V)
    (hn : (a :: b :: (l ++ m ++ r)).Nodup) :
    (frame x a b b a l m r).det = (fib x r.length : ℂ) * (fib x m.length *
      (fib x l.length * ((x + diagD x l.length + diagD x m.length + diagD x r.length) ^ 2 -
        (offD x l.length + offD x m.length + offD x r.length) ^ 2))) := by
  have hab : a ≠ b := by
    intro h
    exact (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (.inl h))
  rw [det_frame x hx a b b a l m r (.inr rfl) (.inl rfl) hn,
    pow_two, ← det_two a b hab]
  congr 4
  ext i j
  simp only [reduced, two, node, link, Matrix.add_apply, of_apply]
  ring

def arc (a : ℕ) : List ℕ → ℕ → ℕ → ℕ → Prop
  | [], b, i, j => i = a ∧ j = b
  | k :: l, b, i, j => i = a ∧ j = k ∨ arc k l b i j

theorem arc_src {a b i j : ℕ} {l : List ℕ} (h : arc a l b i j) : i = a ∨ i ∈ l := by
  induction l generalizing a with
  | nil => exact .inl h.1
  | cons k l ih =>
    rcases h with h|h
    · exact .inl h.1
    exact .inr (List.mem_cons.mpr (ih h))

open scoped Classical in
def bit (p : Prop) : ℂ := if p then 1 else 0

theorem bit_or {p q : Prop} (h : p → ¬ q) : bit (p ∨ q) = bit p + bit q := by
  unfold bit
  split_ifs <;> simp_all

theorem bit_pair (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  unfold bit
  split_ifs <;> simp_all

variable {n : ℕ}

theorem wire_entry (a b i j : Fin n) (l : List (Fin n)) (hn : (a :: l).Nodup) :
    wire x a l b i j = (x - 1) * bit (i = j ∧ i ∈ l) +
      I * (bit (arc a.val (l.map Fin.val) b.val i.val j.val) +
        bit (arc a.val (l.map Fin.val) b.val j.val i.val)) := by
  have e (u v : Fin n) : bit (u.val = v.val) = pt u v := by
    simp [bit, pt, Fin.val_inj]
  induction l generalizing a with
  | nil =>
    simp only [wire, link, of_apply, List.map_nil, arc, List.not_mem_nil, and_false]
    rw [bit_pair, bit_pair, e, e, e, e, show bit False = 0 by simp [bit]]
    ring
  | cons k l ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    have sep (u v : Fin n) : u.val = a.val ∧ v.val = k.val →
        ¬arc k.val (l.map Fin.val) b.val u.val v.val := by
      rintro ⟨h, _⟩ h'
      apply ha
      apply Fin.ext at h
      subst u
      rcases arc_src h' with z|z
      · exact List.mem_cons.mpr (.inl (Fin.ext z))
      obtain ⟨w, hw, he⟩ := List.mem_map.mp z
      exact List.mem_cons.mpr (.inr (Fin.ext he ▸ hw))
    have en : bit (i = j ∧ i ∈ k :: l) = pt i k * pt j k + bit (i = j ∧ i ∈ l) := by
      by_cases hi : i = k
      · subst i
        simp only [List.nodup_cons.mp ht |>.1, List.mem_cons, true_or, and_true,
          and_false]
        by_cases hj : j = k
        · subst j
          simp [pt, bit]
        simp [pt, bit, hj, Ne.symm hj]
      simp [pt, hi]
    simp only [wire, Matrix.add_apply, link, node, of_apply, List.map_cons, arc, ih k ht,
      bit_or (sep i j), bit_or (sep j i), en]
    rw [bit_pair (i.val = a.val), bit_pair (j.val = a.val), e, e, e, e]
    ring

theorem arc_interval (a b s k i j : ℕ) :
    arc a (List.range' s k) b i j ↔
      (k = 0 ∧ i = a ∧ j = b) ∨ (0 < k ∧ (i = a ∧ j = s ∨
        s ≤ i ∧ i + 1 < s + k ∧ j = i + 1 ∨ i + 1 = s + k ∧ j = b)) := by
  induction k generalizing a s with
  | zero => simp [arc]
  | succ k ih =>
    rw [List.range'_succ, arc, ih]
    omega

theorem bit_edges {A B C D E F : Prop} (h : ¬ (A ∨ B ∨ C) ∨ ¬ (D ∨ E ∨ F))
    (h₁ : A → ¬(B ∨ C)) (h₂ : B → ¬ C) (h₃ : D → ¬(E ∨ F)) (h₄ : E → ¬ F) :
    bit ((A ∨ B ∨ C) ∨ (D ∨ E ∨ F)) =
      bit A + (bit B + bit C) + (bit D + (bit E + bit F)) := by
  rw [bit_or (p := A ∨ B ∨ C) (q := D ∨ E ∨ F) (by tauto),
    bit_or h₁, bit_or h₂, bit_or h₃, bit_or h₄]

def fstArc (i j : ℕ) := i < 6 ∧ j = (i + 1) % 6
def sndArc (i j : ℕ) := 6 ≤ i ∧ i < 12 ∧ j = (i - 6 + 1) % 6 + 6
def midArc (n i j : ℕ) := 12 ≤ i ∧ j = i + 1 ∨ i = 0 ∧ j = 12 ∨ i = n - 1 ∧ j = 6

def Dir (n i j : ℕ) := fstArc i j ∨ sndArc i j ∨ midArc n i j

theorem dir_asymm (hn : 14 ≤ n) (i j : ℕ) (h : Dir n i j) : ¬Dir n j i := by
  intro h'
  rcases h with h|h|h <;> rcases h' with h'|h'|h' <;>
    simp only [fstArc, sndArc, midArc] at h h' <;> omega

private theorem flipEnd (A B C D E F G H J K : Prop) :
    ((A ∨ B ∨ C ∨ D ∨ E) ∨ (F ∨ G ∨ H ∨ J ∨ K)) ↔
    ((A ∨ B ∨ C ∨ D ∨ K) ∨ (F ∨ G ∨ H ∨ J ∨ E)) := by
  constructor <;> rintro ((h|h|h|h|h)|(h|h|h|h|h)) <;>
    first | exact .inl (.inl h) | exact .inl (.inr (.inl h)) |
      exact .inl (.inr (.inr (.inl h))) | exact .inl (.inr (.inr (.inr (.inl h)))) |
      exact .inl (.inr (.inr (.inr (.inr h)))) | exact .inr (.inl h) |
      exact .inr (.inr (.inl h)) | exact .inr (.inr (.inr (.inl h))) |
      exact .inr (.inr (.inr (.inr (.inl h)))) | exact .inr (.inr (.inr (.inr (.inr h))))

theorem canonical_adj (hn : 14 ≤ n) (i j : Fin n) :
    bit ((P n).Adj i j) =
      bit (fstArc i j) + (bit (sndArc i j) + bit (midArc n i j)) +
      (bit (fstArc j i) + (bit (sndArc j i) + bit (midArc n j i))) := by
  have e : (P n).Adj i j ↔ (fstArc i j ∨ sndArc i j ∨ midArc n i j) ∨
      (fstArc j i ∨ sndArc j i ∨ midArc n j i) := by
    have eq : rel n i j ∨ rel n j i ↔ Dir n i j ∨ Dir n j i := by
      unfold rel Dir fstArc sndArc midArc
      rw [@and_comm (j.val = n-1) (i.val = 6), @and_comm (i.val = n-1) (j.val = 6)]
      exact flipEnd _ _ _ _ _ _ _ _ _ _
    rw [P, SimpleGraph.fromRel_adj, eq]
    refine and_iff_right_of_imp ?_
    rintro h rfl
    exact dir_asymm hn _ _ (h.elim id id) (h.elim id id)
  rw [e]
  apply bit_edges
  · exact or_iff_not_imp_left.mpr fun h => dir_asymm hn _ _ (not_not.mp h)
  all_goals simp only [fstArc, sndArc, midArc]; omega

def sectionOf (n s k : ℕ) (h : s + k ≤ n) : List (Fin n) :=
  List.ofFn fun i : Fin k => (⟨s + i, by omega⟩ : Fin n)

theorem section_val (s k : ℕ) (h : s + k ≤ n) :
    (sectionOf n s k h).map Fin.val = List.range' s k := by
  apply List.ext_getElem
  · simp [sectionOf]
  intro i hi hj
  simp [sectionOf]

theorem section_mem (s k : ℕ) (h : s + k ≤ n) (i : Fin n) :
    i ∈ sectionOf n s k h ↔ s ≤ i.val ∧ i.val < s + k := by
  have e : i.val ∈ (sectionOf n s k h).map Fin.val ↔ i ∈ sectionOf n s k h := by
    simp [Fin.val_inj]
  rw [← e, section_val, List.mem_range'_1]

theorem base_diagonal (a b i j : Fin n) (ha : a.val = 0) (hb : b.val = 6) (hn : 14 ≤ n)
    (l m r : List (Fin n)) (hl : l = sectionOf n 1 5 (by omega))
    (hm : m = sectionOf n 7 5 (by omega)) (hr : r = sectionOf n 12 (n-12) (by omega)) :
    (1 + node a (x - 1) + node b (x - 1) : Matrix (Fin n) (Fin n) ℂ) i j +
      (x - 1) * bit (i = j ∧ i ∈ l) + (x - 1) * bit (i = j ∧ i ∈ m) +
      (x - 1) * bit (i = j ∧ i ∈ r) = (x : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  by_cases h : i = j
  · subst j
    simp only [Matrix.add_apply, one_apply_eq, node, of_apply, pt, hl, hm, hr, section_mem,
      true_and, bit, Fin.ext_iff, ha, hb]
    split_ifs <;> first | omega | ring
  have e (a : Fin n) : node a (x - 1) i j = 0 := by
    by_cases hi : i = a
    · subst i
      simp [node, pt, Ne.symm h]
    simp [node, pt, hi]
  simp [e, h, bit]

theorem canonical (hn : 14 ≤ n) (a b : Fin n) (ha : a.val = 0) (hb : b.val = 6)
    (l m r : List (Fin n)) (hl : l = sectionOf n 1 5 (by omega))
    (hm : m = sectionOf n 7 5 (by omega)) (hr : r = sectionOf n 12 (n-12) (by omega)) :
    (a :: b :: (l ++ m ++ r)).Nodup ∧
    ∀ [DecidableRel (P n).Adj], mat (P n) x = frame x a b a b l m r := by
  have lu : l.Nodup := by
    apply List.Nodup.of_map Fin.val
    rw [hl, section_val]
    exact List.nodup_range' _ (by decide)
  have mu : m.Nodup := by
    apply List.Nodup.of_map Fin.val
    rw [hm, section_val]
    exact List.nodup_range' _ (by decide)
  have ru : r.Nodup := by
    apply List.Nodup.of_map Fin.val
    rw [hr, section_val]
    exact List.nodup_range' _ (by decide)
  have ald : (a :: l).Nodup := List.nodup_cons.mpr ⟨by rw [hl, section_mem]; omega, lu⟩
  have bmd : (b :: m).Nodup := List.nodup_cons.mpr ⟨by rw [hm, section_mem]; omega, mu⟩
  have ard : (a :: r).Nodup := List.nodup_cons.mpr ⟨by rw [hr, section_mem]; omega, ru⟩
  constructor
  · simp only [List.nodup_cons, List.nodup_append, lu, mu, ru, List.mem_cons,
      List.mem_append, true_and]
    simp only [hl, hm, hr, section_mem, Fin.ext_iff]
    grind
  intro inst
  have ea (u v : Fin n) : arc a.val (l.map Fin.val) a.val u.val v.val ↔ fstArc u v := by
    rw [hl, section_val, arc_interval, ha, fstArc]
    omega
  have eb (u v : Fin n) : arc b.val (m.map Fin.val) b.val u.val v.val ↔ sndArc u v := by
    rw [hm, section_val, arc_interval, hb, sndArc]
    omega
  have er (u v : Fin n) : arc a.val (r.map Fin.val) b.val u.val v.val ↔ midArc n u v := by
    rw [hr, section_val, arc_interval, ha, hb, midArc]
    omega
  ext i j
  have adj : (P n).adjMatrix ℂ i j = bit ((P n).Adj i j) := by
    rw [SimpleGraph.adjMatrix_apply, bit]
    split_ifs <;> rfl
  rw [mat, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    adj, canonical_adj hn i j, frame, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    wire_entry x _ _ _ _ _ ald, wire_entry x _ _ _ _ _ bmd, wire_entry x _ _ _ _ _ ard]
  simp only [ea, eb, er]
  linear_combination -(base_diagonal x a b i j ha hb hn l m r hl hm hr)

def six (x : ℝ) := (x ^ 2 + 4) * (x ^ 2 + 1) ^ 2

theorem rim_five (hx : 0 < x) : rim x 5 * fib x 5 = (six x : ℂ) := by
  have e : (fib x 5 : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
  rw [rim, diagD, offD, add_mul, mul_assoc, add_mul, div_mul_cancel₀ _ e, div_mul_cancel₀ _ e]
  have h : I * (-I) ^ 5 = 1 := by
    rw [show 5 = 2 * 2 + 1 from rfl, pow_succ, pow_mul, neg_sq, I_sq]
    simp
  rw [h]
  norm_num [six, prev, fib]
  ring

def goalVal (x : ℝ) (k : ℕ) : ℝ :=
  six x ^ 2 * fib x (k + 2) + 2 * six x * fib x 5 * fib x (k + 1) +
    fib x 5 ^ 2 * fib x k

theorem goal_pos (hx : 0 < x) (k : ℕ) : 0 < goalVal x k := by
  have a := fib_pos x hx (k+2)
  have b := fib_pos x hx (k+1)
  have c := fib_pos x hx 5
  have d := fib_pos x hx k
  unfold goalVal six
  positivity

theorem goal_step (k : ℕ) :
    goalVal x (k+2) = x * goalVal x (k+1) + goalVal x k := by
  unfold goalVal
  simp only [fib]
  ring

theorem goal_formula (hx : 0 < x) (k : ℕ) :
    (fib x (k + 2) : ℂ) * (fib x 5 * (fib x 5 *
      ((rim x 5 + diagD x (k+2)) * (rim x 5 + diagD x (k+2)) -
        offD x (k+2) ^ 2))) = (goalVal x k : ℂ) := by
  have e : diagD x (k+2) * fib x (k+2) = (fib x (k+1) : ℂ) := by
    rw [diagD, prev, div_mul_cancel₀]
    exact_mod_cast (fib_pos x hx _).ne'
  have d : (fib x (k+2) : ℂ) = x * (fib x (k+1) : ℂ) + fib x k := by
    rw [fib]
    push_cast
    rfl
  rw [invariant x hx, goalVal]
  push_cast
  rw [← rim_five x hx]
  linear_combination (fib x 5 : ℂ)^2 * ((2 * rim x 5 - x) * e + d)

theorem canonical_det (hn : 14 ≤ n) (hx : 0 < x) [DecidableRel (P n).Adj] :
    (mat (P n) x).det = (goalVal x (n-14) : ℂ) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨6, by omega⟩
  let l := sectionOf n 1 5 (by omega)
  let m := sectionOf n 7 5 (by omega)
  let r := sectionOf n 12 (n-12) (by omega)
  obtain ⟨nd, he⟩ := canonical x hn a b rfl rfl l m r rfl rfl rfl
  rw [he, det_loops x hx a b l m r nd]
  have el : l.length = 5 := by simp [l, sectionOf]
  have em : m.length = 5 := by simp [m, sectionOf]
  have er : r.length = n - 14 + 2 := by simp [r, sectionOf]; omega
  rw [el, em, er]
  exact goal_formula x hx _

theorem canonical_norm (hn : 14 ≤ n) (hx : 0 < x) [DecidableRel (P n).Adj] :
    ‖(mat (P n) x).det‖ = goalVal x (n-14) := by
  rw [canonical_det x hn hx, norm_real, Real.norm_eq_abs, abs_of_pos (goal_pos x hx _)]

def Core (s : Finset V) : Prop :=
  ∀ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, j ≠ k ∧ G.Adj i j ∧ G.Adj i k

theorem isolate (s : Finset V) (i : V) (hi : i ∈ s) (ha : ∀ j ∈ s, ¬G.Adj i j) :
    (part G x s).det = x * (part G x (s.erase i)).det := by
  rw [← drop_part]
  apply det_single_row
  intro j
  by_cases h : j = i
  · subst j
    simp [part, hi]
  by_cases h' : j ∈ s
  · simp [part, Ne.symm h, h, ha j h']
  simp [part, h, h', Ne.symm h]

omit [Fintype V] [DecidableRel G.Adj] in
theorem peel {s : Finset V} (hn : ¬Core G s) :
    ∃ i ∈ s, (∀ j ∈ s, ¬G.Adj i j) ∨ ∃ u ∈ s, ∀ j ∈ s, G.Adj i j ↔ j = u := by
  unfold Core at hn
  push Not at hn
  obtain ⟨i, hi, h⟩ := hn
  refine ⟨i, hi, ?_⟩
  by_cases e : ∃ j ∈ s, G.Adj i j
  · obtain ⟨u, hu, ha⟩ := e
    refine .inr ⟨u, hu, fun j hj => ⟨fun he => ?_, fun eq => eq.symm ▸ ha⟩⟩
    by_contra hh
    exact h j hj u hu hh he ha
  exact .inl fun j hj ha => e ⟨j, hj, ha⟩

def Tight (s : Finset V) : Prop :=
  Core G s ∧ ∀ u ∈ s, ¬ Core G (s.erase u)

theorem prune (hx : 0 < x) (B : ℕ → ℝ)
    (h₁ : ∀ n, x * B n < B (n+1))
    (h₂ : ∀ n, x * B (n+1) + B n ≤ B (n+2))
    (hcore : ∀ s : Finset V, Core G s →
      ‖(part G x s).det‖ ≤ B s.card ∧ (‖(part G x s).det‖ = B s.card → Tight G s))
    (s : Finset V) :
    ‖(part G x s).det‖ ≤ B s.card ∧ (‖(part G x s).det‖ = B s.card → Tight G s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : Core G s
    · exact hcore s hs
    suffices h : ‖(part G x s).det‖ < B s.card from ⟨h.le, fun e => (h.ne e).elim⟩
    obtain ⟨i, hi, h⟩ := peel G hs
    obtain ⟨bi, ti⟩ := ih (s.erase i) (erase_ssubset hi)
    have ci := card_erase_add_one hi
    rcases h with ha | ⟨u, hu, ha⟩
    · rw [isolate G x s i hi ha, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
        ← ci]
      exact (mul_le_mul_of_nonneg_left bi hx.le).trans_lt (h₁ _)
    have hu' := mem_erase.mpr ⟨((ha u hu).mpr rfl).ne.symm, hu⟩
    obtain ⟨bu, tu⟩ := ih ((s.erase i).erase u)
      (ssubset_trans (erase_ssubset hu') (erase_ssubset hi))
    have cu := card_erase_add_one hu'
    have hlt : x * ‖(part G x (s.erase i)).det‖ +
        ‖(part G x ((s.erase i).erase u)).det‖ <
        x * B (s.erase i).card + B ((s.erase i).erase u).card := by
      rcases bi.eq_or_lt with he | hl
      · have hne : ‖(part G x ((s.erase i).erase u)).det‖ ≠ B ((s.erase i).erase u).card :=
          fun e => (ti he).2 u hu' (tu e).1
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left bi hx.le) (lt_of_le_of_ne bu hne)
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hl hx) bu
    rw [leaf G x hx s i u hi hu ha]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    refine hlt.trans_le ?_
    rw [← ci, ← cu]
    exact h₂ _

section Degrees

def deg (s : Finset V) (i : V) : ℕ := (s.filter (G.Adj i)).card

def total (s : Finset V) := ∑ i ∈ s, deg G s i

omit [Fintype V] [DecidableEq V] in
theorem two_neighbors (s : Finset V) (i : V) :
    2 ≤ deg G s i ↔ ∃ j ∈ s, ∃ k ∈ s, j ≠ k ∧ G.Adj i j ∧ G.Adj i k := by
  change 1 < (s.filter (G.Adj i)).card ↔ _
  rw [Finset.one_lt_card]
  simp only [mem_filter]
  grind

omit [Fintype V] [DecidableEq V] in
theorem deg_mono {s t : Finset V} (h : s ⊆ t) (i : V) : deg G s i ≤ deg G t i :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype V] in
theorem deg_insert (s : Finset V) (u : V) (hu : u ∉ s) (i : V) :
    deg G (insert u s) i = deg G s i + if G.Adj u i then 1 else 0 := by
  simp only [deg, filter_insert, G.adj_comm i u]
  by_cases h : G.Adj u i
  · rw [if_pos h, if_pos h, card_insert_of_notMem (fun e => hu (mem_filter.mp e).1)]
  simp [h]

omit [Fintype V] in
theorem total_insert (s : Finset V) (u : V) (hu : u ∉ s) :
    total G (insert u s) = total G s + 2 * deg G s u := by
  rw [total, sum_insert hu]
  simp only [deg_insert G s u hu, SimpleGraph.irrefl, if_false, add_zero,
    sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one, total]
  unfold deg
  ring

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem walk_closed (s : Finset V)
    (hc : ∀ i ∈ s, ∀ j, G.Adj i j → j ∈ s)
    {i j : V} (p : G.Walk i j) (hi : i ∈ s) : j ∈ s := by
  induction p with
  | nil => exact hi
  | cons e _ ih => exact ih (hc _ hi _ e)

omit [DecidableEq V] in
theorem boundary (hg : G.Connected) (s : Finset V) (hs : s.Nonempty) (hne : s ≠ univ) :
    ∃ u ∉ s, 0 < deg G s u := by
  by_contra! h
  have hc : ∀ i ∈ s, ∀ j, G.Adj i j → j ∈ s := by
    intro i hi j ha
    by_contra hn
    have hpos : 0 < deg G s j := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, ha.symm⟩⟩
    have := h j hn
    omega
  apply hne
  obtain ⟨i, hi⟩ := hs
  refine eq_univ_of_forall fun j => ?_
  obtain ⟨p⟩ := hg i j
  exact walk_closed G s hc p hi

omit [DecidableEq V] in
theorem total_all (he : G.edgeSet.ncard = Fintype.card V + 1) :
    total G univ = 2 * (univ : Finset V).card + 2 := by
  classical
  have h (i : V) : deg G univ i = G.degree i := by
    rw [deg, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have e : G.edgeFinset.card = Fintype.card V + 1 := by
    rw [G.edgeFinset_card, Set.fintypeCard_eq_ncard, he]
  simp_rw [total, h]
  rw [G.sum_degrees_eq_twice_card_edges, e, card_univ]
  omega

theorem saturation (hg : G.Connected) (he : G.edgeSet.ncard = Fintype.card V + 1)
    (s : Finset V) (hs : s.Nonempty) :
    total G s ≤ 2 * s.card + 2 ∧
      (total G s = 2 * s.card + 2 → ∀ t : Finset V, Core G t → t ⊆ s) := by
  by_cases h : s = univ
  · subst s
    exact ⟨(total_all G he).le, fun _ t _ => subset_univ t⟩
  obtain ⟨u, hu, hd⟩ := boundary G hg s hs h
  obtain ⟨hl, ht⟩ := saturation hg he (insert u s) (insert_nonempty _ _)
  rw [total_insert G s u hu, card_insert_of_notMem hu] at hl ht
  refine ⟨by omega, fun heq t hcore => ?_⟩
  have hsub : t ⊆ insert u s := ht (by omega) t hcore
  intro i hi
  rcases mem_insert.mp (hsub hi) with rfl|hit
  · have h₁ := (two_neighbors G t i).mpr (hcore i hi)
    have h₂ := deg_mono G hsub i
    rw [deg_insert G s i hu] at h₂
    simp at h₂
    omega
  exact hit
termination_by Fintype.card V - s.card
decreasing_by
  have := card_lt_card (ssubset_univ_iff.mpr h)
  rw [card_insert_of_notMem hu]
  simp only [card_univ] at this
  omega

omit [Fintype V] [DecidableEq V] in
theorem core_degree_sum (s : Finset V) (hc : Core G s) :
    total G s = 2 * s.card + ∑ i ∈ s, (deg G s i - 2) := by
  have eq : 2 * s.card = ∑ _i ∈ s, 2 := by simp [mul_comm]
  rw [eq, ← sum_add_distrib, total]
  exact sum_congr rfl fun i hi => (Nat.add_sub_of_le ((two_neighbors G s i).mpr (hc i hi))).symm

theorem exists_core (hg : G.Connected) (he : G.edgeSet.ncard = Fintype.card V + 1) :
    ∃ s : Finset V, Core G s ∧ total G s = 2 * s.card + 2 ∧
      ∀ t : Finset V, Core G t → t ⊆ s := by
  suffices aux : ∀ t : Finset V, total G t = 2 * t.card + 2 →
      ∃ s : Finset V, Core G s ∧ total G s = 2 * s.card + 2 ∧
        ∀ u : Finset V, Core G u → u ⊆ s from aux univ (total_all G he)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ht
    have hne : t.Nonempty := by
      by_contra! h
      simp [h, total] at ht
    by_cases h : Core G t
    · exact ⟨t, h, ht, (saturation G hg he t hne).2 ht⟩
    unfold Core at h
    push Not at h
    obtain ⟨u, hu, hh⟩ := h
    have hd : deg G t u ≤ 1 := by
      by_contra! h'
      obtain ⟨j, hj, k, hk, e, aj, ak⟩ := (two_neighbors G t u).mp h'
      exact hh j hj k hk e aj ak
    have h₁ := total_insert G (t.erase u) u (notMem_erase u t)
    rw [insert_erase hu] at h₁
    have h₂ := deg_mono G (erase_subset u t) u
    have h₃ := card_erase_add_one hu
    apply ih (t.erase u) (erase_ssubset hu)
    by_cases h₄ : (t.erase u).Nonempty
    · have h₅ := (saturation G hg he _ h₄).1
      omega
    rw [not_nonempty_iff_eq_empty.mp h₄] at h₁ h₃
    have ht' : total G t = 0 := by rw [h₁]; simp [total, deg]
    omega

omit [Fintype V] in
theorem total_even (s : Finset V) : Even (total G s) := by
  induction s using Finset.induction_on with
  | empty => simp [total]
  | @insert u s hu ih =>
    rw [total_insert G s u hu]
    exact ih.add (even_two_mul _)

theorem proper_regular (hg : G.Connected) (he : G.edgeSet.ncard = Fintype.card V + 1)
    (s t : Finset V) (hs : Core G s) (ht : Core G t) (hst : t ⊂ s) :
    ∀ i ∈ t, deg G t i = 2 := by
  intro i hi
  obtain ⟨b, c⟩ := saturation G hg he t ⟨i,hi⟩
  have e : total G t ≠ 2 * t.card + 2 := fun h => hst.2 (c h s hs)
  have hsum := core_degree_sum G t ht
  have hp : deg G t i - 2 ≤ ∑ j ∈ t, (deg G t j - 2) :=
    single_le_sum (fun j _ => Nat.zero_le (deg G t j - 2)) hi
  have h₁ := (two_neighbors G t i).mpr (ht i hi)
  obtain ⟨k, hk⟩ := total_even G t
  omega

end Degrees

section Dominant

def lead (t : ℝ) : ℝ := (t * six x + fib x 5) ^ 2 / (t ^ 2 + 1)

def tail (t : ℝ) : ℝ := (six x - t * fib x 5) ^ 2 / (t ^ 2 + 1)

variable (t : ℝ) (ht : 0 < t) (hr : t ^ 2 = x * t + 1)

include ht hr in
theorem goal_closed (k : ℕ) :
    goalVal x k = lead x t * t ^ (k + 2) + tail x t * (-t⁻¹) ^ (k + 2) := by
  let W (j : ℕ) := six x ^ 2 * fib x (j + 1) + 2 * six x * fib x 5 * fib x j +
    fib x 5 ^ 2 * prev x j
  have h₀ : six x ^ 2 + fib x 5 ^ 2 = lead x t + tail x t := by
    unfold lead tail
    field_simp
    ring
  have h₁ : x * six x ^ 2 + 2 * six x * fib x 5 = lead x t * t + tail x t * (-t⁻¹) := by
    unfold lead tail
    field_simp
    linear_combination -six x ^ 2 * (t ^ 2 + 1) * hr
  have hn : (-t⁻¹) ^ 2 = x * (-t⁻¹) + 1 := by
    field_simp
    linarith
  simp only [fib] at h₀ h₁
  have hw : ∀ j : ℕ, W j = lead x t * t ^ (j+1) + tail x t * (-t⁻¹) ^ (j+1) := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => simp [W, fib, prev]; linear_combination h₁
    | one =>
      simp only [W, prev, fib, Nat.reduceAdd, hr, hn]
      linear_combination x * h₁ + h₀
    | more j hj hj' =>
      have eq : W (j+2) = x * W (j+1) + W j := by
        unfold W
        rw [show fib x (j+2+1) = x * fib x (j+2) + fib x (j+1) from fib_step x (j+2),
          show fib x (j+2) = x * fib x (j+1) + fib x j from fib_step x (j+1), prev, prev,
          fib_step x j]
        ring
      rw [eq, hj, hj']
      have hp (z : ℝ) (hz : z ^ 2 = x * z + 1) :
          z ^ (j+2+1) = x * z ^ (j+1+1) + z ^ (j+1) := by
        rw [show j+2+1 = j+1+2 by omega, pow_add _ _ 2, hz, pow_succ _ (j+1)]
        ring
      rw [hp t hr, hp _ hn]
      ring
  exact hw (k+1)

include ht hr in
theorem goal_even (hn : 14 ≤ n) (he : Even n) :
    lead x t / t ^ 12 * t ^ n ≤ goalVal x (n-14) := by
  have h : Even (n - 14 + 2) := by
    obtain ⟨l, hl⟩ := he
    exact ⟨l - 6, by omega⟩
  rw [goal_closed x t ht hr, h.neg_pow]
  have eq : lead x t / t ^ 12 * t ^ n = lead x t * t ^ (n-14+2) := by
    conv => lhs; rhs; rw [show n = 12 + (n - 14 + 2) by omega, pow_add]
    field_simp
  rw [eq]
  unfold tail
  exact le_add_of_nonneg_right (by positivity)

include ht hr in
theorem bounded_even (hx : 0 < x) (hn : 14 ≤ n) (he : Even n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hc : ∀ s : Finset (Fin n), Core H s →
      ‖(part H x s).det‖ < lead x t / t ^ 12 * t ^ s.card) :
    ‖(part H x univ).det‖ < goalVal x (n-14) := by
  let B := fun j : ℕ => lead x t / t ^ 12 * t ^ j
  have le : ∀ j, x * B j < B (j+1) := by
    have ht₁ : x < t := by apply lt_of_mul_lt_mul_right _ ht.le; nlinarith
    have p : 0 < lead x t / t ^ 12 := by
      have h := fib_pos x hx 5
      unfold lead six
      positivity
    intro j
    unfold B
    rw [pow_succ t j, ← mul_assoc _ (t ^ j) t, mul_comm x]
    exact mul_lt_mul_of_pos_left ht₁ (by positivity)
  have recB : ∀ j, x * B (j+1) + B j ≤ B (j+2) := by
    intro j
    unfold B
    rw [pow_add t j 2, hr, pow_succ]
    exact le_of_eq (by ring)
  have aux (s : Finset (Fin n)) (hs : Core H s) :
      ‖(part H x s).det‖ ≤ B s.card ∧ (‖(part H x s).det‖ = B s.card → Tight H s) :=
    ⟨(hc s hs).le, fun h => ((hc s hs).ne h).elim⟩
  obtain ⟨h, heq⟩ := prune H x hx B le recB aux univ
  have hlt : ‖(part H x univ).det‖ < B (univ : Finset (Fin n)).card :=
    h.lt_of_ne fun h' => (hc univ (heq h').1).ne h'
  rw [card_univ, Fintype.card_fin] at hlt
  exact hlt.trans_le (goal_even x t ht hr hn he)

end Dominant

omit [Fintype V] in
theorem branch_degrees (s : Finset V) (hs : Core G s) (he : total G s = 2 * s.card + 2) :
    (∃ i ∈ s, deg G s i = 4 ∧ ∀ j ∈ s, j ≠ i → deg G s j = 2) ∨
    (∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ deg G s i = 3 ∧ deg G s j = 3 ∧
      ∀ k ∈ s, k ≠ i → k ≠ j → deg G s k = 2) := by
  let f := fun i => deg G s i - 2
  have h : ∑ i ∈ s, f i = 2 := Nat.add_left_cancel ((core_degree_sum G s hs).symm.trans he)
  have ex (t : Finset V) (ht : 0 < ∑ i ∈ t, f i) : ∃ i ∈ t, 0 < f i := by
    by_contra! hh
    have hz := sum_eq_zero (s := t) (f := f) fun i hi => Nat.eq_zero_of_le_zero (hh i hi)
    omega
  have hz (t : Finset V) (ht : (∑ i ∈ t, f i) = 0) (i : V) (hi : i ∈ t)
      (his : i ∈ s) : deg G s i = 2 := by
    have h₀ := (two_neighbors G s i).mpr (hs i his)
    have h₁ : f i ≤ ∑ i ∈ t, f i := single_le_sum (fun j _ => Nat.zero_le (f j)) hi
    have h₂ : f i = 0 := by omega
    unfold f at h₂
    omega
  obtain ⟨i, hi, hp⟩ := ex s (by omega)
  rw [← add_sum_erase _ f hi] at h
  by_cases h0 : (∑ j ∈ s.erase i, f j) = 0
  · left
    refine ⟨i, hi, ?_, fun j hj hji => hz _ h0 j (mem_erase.mpr ⟨hji,hj⟩) hj⟩
    have : f i = 2 := by omega
    unfold f at this
    omega
  right
  obtain ⟨j, hj, hq⟩ := ex (s.erase i) (by omega)
  rw [← add_sum_erase _ f hj] at h
  have h₁ : f i = 1 := by omega
  have h₂ : f j = 1 := by omega
  have h₃ : (∑ k ∈ (s.erase i).erase j, f k) = 0 := by omega
  unfold f at h₁ h₂
  exact ⟨i, hi, j, (mem_erase.mp hj).2, (mem_erase.mp hj).1.symm, by omega, by omega,
    fun k hk ki kj => hz _ h₃ k (mem_erase.mpr ⟨kj, mem_erase.mpr ⟨ki,hk⟩⟩) hk⟩

theorem envelope (hx : 0 < x) (s : Finset V) (hmax : ∀ t, Core G t → t ⊆ s)
    (B : ℕ → ℝ) (h₁ : ∀ n, x * B n < B (n+1))
    (h₂ : ∀ n, x * B (n+1) + B n ≤ B (n+2))
    (hs : ‖(part G x s).det‖ ≤ B s.card)
    (hs' : ‖(part G x s).det‖ = B s.card → s ≠ univ ∧ Tight G s)
    (ht : ∀ t, t ⊂ s → Core G t → ‖(part G x t).det‖ < B t.card) :
    ‖(part G x univ).det‖ < B (Fintype.card V) := by
  have hc : ∀ t, Core G t → ‖(part G x t).det‖ ≤ B t.card ∧
      (‖(part G x t).det‖ = B t.card → Tight G t) := by
    intro t h
    rcases (hmax t h).eq_or_ssubset with rfl | hsub
    · exact ⟨hs, fun he => (hs' he).2⟩
    exact ⟨(ht t hsub h).le, fun he => ((ht t hsub h).ne he).elim⟩
  obtain ⟨h, heq⟩ := prune G x hx B h₁ h₂ hc univ
  rw [← card_univ]
  refine h.lt_of_ne fun e => ?_
  have hu := (heq e).1
  have eq : s = univ := eq_univ_of_forall fun i => hmax _ hu (mem_univ i)
  subst s
  exact (hs' e).1 rfl

omit [Fintype V] in
theorem regular_tight {s : Finset V} (hs : Core G s)
    (hd : ∀ i ∈ s, deg G s i = 2) : Tight G s := by
  refine ⟨hs, fun u hu h => ?_⟩
  obtain ⟨j, hj, _, _, _, ha, _⟩ := hs u hu
  have he := deg_insert G (s.erase u) u (notMem_erase _ _) j
  rw [insert_erase hu, hd j hj, if_pos ha] at he
  have h₂ := (two_neighbors G (s.erase u) j).mpr (h j (mem_erase.mpr ⟨ha.ne.symm, hj⟩))
  omega

section Transfer

abbrev Pair := ℝ × ℝ

def step (p : Pair) : Pair := (x * p.1 + p.2, p.1)

def extend (p : Pair) : ℕ → Pair
  | 0 => p
  | k+1 => step x (extend p k)

def innerP (p q : Pair) := p.1 * q.1 + p.2 * q.2

def Good (p : Pair) := 0 < p.1 ∧ 0 < p.2 ∧ x * p.2 ≤ p.1 ∧ x * p.1 ≤ (x ^ 2 + 2) * p.2

def cap (k : ℕ) : Pair := (fib x (k+6) + fib x (k+4) + 2, fib x (k+5))

theorem good_extend (hx : 0 < x) {p : Pair} (hp : Good x p) (k : ℕ) :
    Good x (extend x p k) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rcases ih with ⟨h₁, h₂, h₃, _⟩
    simp only [extend, step, Good]
    exact ⟨by positivity, h₁, by linarith, by nlinarith⟩

theorem fib_odd (hx : 0 < x) (k : ℕ) : x ≤ fib x (2*k+1) := by
  induction k with
  | zero => exact le_of_eq (by simp [fib])
  | succ k ih =>
    rw [show 2 * (k+1) + 1 = 2*k+1+2 by omega, fib]
    exact le_add_of_nonneg_of_le (mul_nonneg hx.le (fib_pos x hx _).le) ih

theorem cap_good (hx : 0 < x) (k : ℕ) (hk : Even k) : Good x (cap x k) := by
  have h := fib_pos x hx (k + 4)
  have h' := fib_pos x hx (k + 5)
  have a : fib x (k+6) = x * fib x (k+5) + fib x (k+4) := fib_step x (k+5)
  have b : fib x (k+5) = x * fib x (k+4) + fib x (k+3) := fib_step x (k+4)
  have c : x ≤ fib x (k+3) := by
    obtain ⟨m, hm⟩ := hk
    rw [show k+3 = 2*(m+1)+1 by omega]
    exact fib_odd x hx _
  simp only [Good, cap, a]
  refine ⟨by positivity, h', by linarith, ?_⟩
  linear_combination -2 * b + 2 * c

theorem innerP_comm (p q : Pair) : innerP p q = innerP q p := by
  unfold innerP
  ring

theorem innerP_shift (p q : Pair) (k : ℕ) :
    innerP (extend x p k) q = innerP p (extend x q k) := by
  have turn (u v : Pair) : innerP (step x u) v = innerP u (step x v) := by
    simp only [step, innerP]
    ring
  have hs (q : Pair) (j : ℕ) : extend x (step x q) j = step x (extend x q j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [extend, ih, extend]
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [extend, turn, ih (step x q), hs q k, extend]

theorem extend_add (p : Pair) (k j : ℕ) :
    extend x p (k+j) = extend x (extend x p k) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, extend, extend, ih]

theorem inner_rec (p q : Pair) (k : ℕ) :
    innerP (extend x p (k+2)) q =
      x * innerP (extend x p (k+1)) q + innerP (extend x p k) q := by
  simp only [extend]
  simp only [innerP, step]
  ring

def gain (p : Pair) (k : ℕ) :=
  innerP (extend x (cap x 0) k) p - ((fib x (k+6) + fib x (k+4)) * p.1 + fib x (k+5) * p.2)

theorem gain_rec (p : Pair) (k : ℕ) :
    gain x p (k+2) = x * gain x p (k+1) + gain x p k := by
  unfold gain
  rw [inner_rec]
  have e (n : ℕ) : fib x (n+2) = x * fib x (n+1) + fib x n := fib_step x (n+1)
  rw [e (k+6), e (k+5), e (k+4)]
  ring

theorem gain_zero (p : Pair) : gain x p 0 = 2 * p.1 := by
  simp only [gain, extend, innerP, cap]
  ring

theorem gain_one (p : Pair) : gain x p 1 =
    (x^4 + 3*x^2 + 3) * p.2 - x^3 * p.1 := by
  norm_num [gain, extend, step, innerP, cap, fib]
  ring

def Weak (p : Pair) := 0 < p.1 ∧ 0 < p.2 ∧ x * p.1 ≤ (x ^ 2 + 2) * p.2

theorem weaken {p : Pair} (hp : Good x p) : Weak x p := ⟨hp.1,hp.2.1,hp.2.2.2⟩

theorem gain_pos (hx : 0 < x) {p : Pair} (hp : Weak x p) (k : ℕ) : 0 < gain x p k := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  induction k using Nat.twoStepInduction with
  | zero => rw [gain_zero]; positivity
  | one =>
    rw [gain_one]
    have h := mul_le_mul_of_nonneg_left h₃ (sq_nonneg x)
    nlinarith [show 0 < (x^2+3) * p.2 by positivity]
  | more k h h' => rw [gain_rec]; positivity

theorem gain_even (hx : 0 < x) {p : Pair} (hp : Weak x p) (k : ℕ) (hk : Even k) :
    innerP (cap x k) p ≤ innerP (extend x (cap x 0) k) p ∧
      (innerP (cap x k) p = innerP (extend x (cap x 0) k) p → k = 0) := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => exact ⟨le_rfl, fun _ => rfl⟩
  | succ m ih =>
    have h : 2 * p.1 ≤ gain x p (m+m) := by
      simp only [innerP, cap] at ih
      simp only [gain, cap, innerP]
      linarith [ih.1]
    have hh : 2 * p.1 < gain x p (m+1+(m+1)) := by
      rw [show m + 1 + (m + 1) = m+m+2 by omega, gain_rec]
      exact h.trans_lt (lt_add_of_pos_left _ (mul_pos hx (gain_pos x hx hp _)))
    have hl : innerP (cap x (m+1+(m+1))) p < innerP (extend x (cap x 0) (m+1+(m+1))) p := by
      simp only [gain, innerP, cap] at hh ⊢
      linarith
    exact ⟨hl.le, fun h => (hl.ne h).elim⟩

theorem shift_cap (hx : 0 < x) {p : Pair} (hp : Good x p) (k : ℕ) (hk : Even k) (r : ℕ) :
    innerP (extend x (cap x k) r) p ≤ innerP (extend x (cap x 0) (k+r)) p ∧
      (innerP (extend x (cap x k) r) p = innerP (extend x (cap x 0) (k+r)) p → k = 0) := by
  rw [extend_add, innerP_shift, innerP_shift x (extend x _ _)]
  exact gain_even x hx (weaken x (good_extend x hx hp r)) k hk

theorem both_caps (hx : 0 < x) (k j : ℕ) (hk : Even k) (hj : Even j) (r : ℕ) :
    innerP (extend x (cap x k) r) (cap x j) ≤
      innerP (extend x (cap x 0) (j+(k+r))) (cap x 0) ∧
      (innerP (extend x (cap x k) r) (cap x j) =
        innerP (extend x (cap x 0) (j+(k+r))) (cap x 0) → k = 0 ∧ j = 0) := by
  obtain ⟨h₁,hk'⟩ := shift_cap x hx (cap_good x hx j hj) k hk r
  obtain ⟨h₂,hj'⟩ := shift_cap x hx (cap_good x hx 0 Even.zero) j hj (k+r)
  rw [innerP_shift, innerP_comm (cap x j)] at h₂ hj'
  refine ⟨h₁.trans h₂, fun e => ⟨hk' (le_antisymm h₁ ?_), hj' (le_antisymm h₂ ?_)⟩⟩
  · exact h₂.trans e.ge
  exact e.ge.trans h₁

def remF (r : ℕ) := fib x r - x * prev x r

theorem rem_succ (r : ℕ) : remF x (r+1) = prev x r := by
  rw [remF, prev, fib_step, add_sub_cancel_left]

theorem prev_nonneg (hx : 0 < x) (r : ℕ) : 0 ≤ prev x r := by
  cases r
  · exact le_rfl
  exact (fib_pos x hx _).le

theorem rem_nonneg (hx : 0 < x) (r : ℕ) : 0 ≤ remF x r := by
  cases r
  · simp [remF, prev, fib]
  rw [rem_succ]
  exact prev_nonneg x hx _

theorem extend_formula (p : Pair) (r : ℕ) : extend x p r =
    (fib x r * p.1 + prev x r * p.2, prev x r * p.1 + remF x r * p.2) := by
  induction r with
  | zero => simp [extend, remF, prev, fib]
  | succ r ih =>
    rw [extend, ih, rem_succ, fib_step, prev, remF]
    simp only [step, Prod.mk.injEq]
    constructor
    · ring
    · trivial

theorem goal_inner (k : ℕ) :
    innerP (extend x (cap x 0) (k + 2)) (cap x 0) = goalVal x k := by
  have h : (cap x 0).1 = six x := by
    norm_num [cap, six, fib]
    ring
  have h' : (cap x 0).2 = fib x 5 := rfl
  rw [extend_formula, innerP, goalVal, rem_succ, prev, prev, h, h']
  ring

def cycleVal (k : ℕ) : ℂ := rim x k * fib x k

theorem cycle_eq (hx : 0 < x) (k : ℕ) :
    cycleVal x k = (fib x (k+1) : ℂ) + prev x k + 2 * (I * (-I)^k) := by
  have e : (fib x k : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
  rw [cycleVal, rim, diagD, offD, add_mul, mul_assoc, add_mul, div_mul_cancel₀ _ e,
    div_mul_cancel₀ _ e, fib_step]
  push_cast
  ring

theorem cycle_le (hx : 0 < x) (k : ℕ) : ‖cycleVal x (k+5)‖ ≤ (cap x k).1 := by
  rw [cycle_eq x hx]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl |>.trans ?_)
  rw [prev, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (fib_pos x hx _), abs_of_pos (fib_pos x hx _)]
  simp [cap]

theorem expanded_loops (hx : 0 < x) (a b : V) (l m r : List V)
    (hn : (a :: b :: (l ++ m ++ r)).Nodup) :
    (frame x a b a b l m r).det =
      ((fib x r.length : ℂ) * cycleVal x l.length + prev x r.length * (fib x l.length : ℂ)) *
        cycleVal x m.length +
      ((prev x r.length : ℂ) * cycleVal x l.length + remF x r.length * (fib x l.length : ℂ)) *
        fib x m.length := by
  rw [det_loops x hx a b l m r hn, invariant x hx]
  have h : diagD x r.length * fib x r.length = (prev x r.length : ℂ) := by
    rw [diagD, div_mul_cancel₀]
    exact_mod_cast (fib_pos x hx _).ne'
  unfold cycleVal remF
  push_cast
  rw [← h]
  ring

theorem linear_le (A B C D : ℝ) (z : ℂ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (hc : ‖z‖ ≤ C) :
    ‖(A : ℂ) * z + (B : ℂ) * D‖ ≤ A * C + B * D := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hd]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hc ha) _

theorem loops_majorize (hx : 0 < x) (a b : V) (l m r : List V)
    (hn : (a :: b :: (l ++ m ++ r)).Nodup) (p q : Pair) (hl : ‖cycleVal x l.length‖ ≤ p.1)
    (hm : ‖cycleVal x m.length‖ ≤ q.1) (hp : p.2 = fib x l.length)
    (hq : q.2 = fib x m.length) :
    ‖(frame x a b a b l m r).det‖ ≤ innerP (extend x p r.length) q := by
  rw [expanded_loops x hx a b l m r hn, extend_formula, innerP, hp, hq]
  have h₁ := linear_le (fib x r.length) (prev x r.length) _ (fib x l.length) _
    (fib_pos x hx _).le (prev_nonneg x hx _) (fib_pos x hx _).le hl
  have h₂ := linear_le (prev x r.length) (remF x r.length) _ (fib x l.length) _
    (prev_nonneg x hx _) (rem_nonneg x hx _) (fib_pos x hx _).le hl
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (fib_pos x hx _)]
  exact add_le_add (mul_le_mul h₁ hm (norm_nonneg _) ((norm_nonneg _).trans h₁))
    (mul_le_mul_of_nonneg_right h₂ (fib_pos x hx _).le)

theorem long_even_loops (hx : 0 < x) (a b : V) (l m r : List V)
    (hn : (a :: b :: (l ++ m ++ r)).Nodup) (k j : ℕ) (hl : l.length = k+5)
    (hm : m.length = j+5) (hk : Even k) (hj : Even j) :
    ‖(frame x a b a b l m r).det‖ ≤ innerP (extend x (cap x 0) (j+(k+r.length))) (cap x 0) ∧
      (‖(frame x a b a b l m r).det‖ = innerP (extend x (cap x 0) (j+(k+r.length))) (cap x 0) →
        l.length = 5 ∧ m.length = 5) := by
  have hu := loops_majorize x hx a b l m r hn (cap x k) (cap x j)
    (hl ▸ cycle_le x hx k) (hm ▸ cycle_le x hx j) (by rw [hl]; rfl) (by rw [hm]; rfl)
  obtain ⟨hv, he⟩ := both_caps x hx k j hk hj r.length
  refine ⟨hu.trans hv, fun e => ?_⟩
  obtain ⟨rfl, rfl⟩ := he (le_antisymm hv (e.ge.trans hu))
  exact ⟨hl, hm⟩

def big (k : ℕ) := innerP (extend x (cap x 0) k) (cap x 0)

theorem big_eq (k : ℕ) : big x (k+2) = goalVal x k := goal_inner x k

theorem big_pos (hx : 0 < x) (k : ℕ) : 0 < big x k := by
  have h := cap_good x hx 0 Even.zero
  have g := good_extend x hx h k
  exact add_pos (mul_pos g.1 h.1) (mul_pos g.2.1 h.2.1)

theorem big_rec (k : ℕ) : big x (k+2) = x * big x (k+1) + big x k :=
  inner_rec x _ _ _

theorem big_closed (t : ℝ) (ht : 0 < t) (hr : t^2 = x*t + 1) (k : ℕ) :
    big x k = lead x t * t ^ k + tail x t * (-t⁻¹) ^ k := by
  have h : (cap x 0).1 = six x := by norm_num [cap,six,fib]; ring
  have h' : (cap x 0).2 = fib x 5 := rfl
  match k with
  | 0 =>
    simp only [big,innerP,extend,h,h',pow_zero,mul_one,lead,tail]
    field_simp
    ring
  | 1 =>
    simp only [big,innerP,extend,step,h,h',pow_one,lead,tail]
    field_simp
    linear_combination -six x ^ 2 * (t ^ 2 + 1) * hr
  | k+2 => rw [big_eq,goal_closed x t ht hr]

def square : Pair := (x^4 + 4*x^2, x^3 + 2*x)

theorem square_good (hx : 0 < x) : Good x (square x) := by
  simp only [square, Good]
  exact ⟨by positivity, by positivity, by nlinarith, by nlinarith⟩

theorem square_val (hx : 0 < x) : ‖cycleVal x 3‖ = (square x).1 := by
  have h : cycleVal x 3 = ((x^4 + 4*x^2 : ℝ) : ℂ) := by
    rw [cycle_eq x hx]
    have e : I * (-I)^3 = -1 := by
      rw [pow_succ, neg_sq, I_sq]
      simp
    rw [e]
    norm_num [fib, prev]
    ring
  rw [h, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rfl

theorem shift_square (hx : 0 < x) {p : Pair} (hp : Good x p) (r : ℕ) :
    innerP (extend x (square x) (r+2)) p < innerP (extend x (cap x 0) r) p := by
  rw [Nat.add_comm r 2, extend_add, innerP_shift, innerP_shift x (cap x 0)]
  let q := extend x p r
  have hq : Good x q := good_extend x hx hp r
  obtain ⟨h₁,h₂,h₃,_⟩ := hq
  have h : innerP (cap x 0) q - innerP (extend x (square x) 2) q =
      (2*x^2+4)*q.1 + x*q.2 + x^2*(q.1-x*q.2) := by
    norm_num [innerP, extend, square, cap, step, fib]
    ring
  apply sub_pos.mp
  rw [h]
  have := sub_nonneg.mpr h₃
  positivity

theorem inner_turn (p q : Pair) (r : ℕ) :
    innerP (extend x p r) q = innerP (extend x q r) p := by
  rw [innerP_shift, innerP_comm]

theorem four_long (hx : 0 < x) (k : ℕ) (hk : Even k) (r : ℕ) (hr : 2 ≤ k+r) :
    innerP (extend x (cap x k) r) (square x) < big x (k+r-2) := by
  have h := (shift_cap x hx (square_good x hx) k hk r).1
  refine h.trans_lt ?_
  rw [inner_turn, big]
  have v := shift_square x hx (cap_good x hx 0 Even.zero) (k+r-2)
  rwa [show k+r-2+2 = k+r by omega] at v

theorem four_four (hx : 0 < x) (r : ℕ) (hr : 4 ≤ r) :
    innerP (extend x (square x) r) (square x) < big x (r-4) := by
  have h := shift_square x hx (square_good x hx) (r-2)
  rw [Nat.sub_add_cancel (show 2 ≤ r by omega)] at h
  refine h.trans ?_
  rw [inner_turn, big]
  have v := shift_square x hx (cap_good x hx 0 Even.zero) (r-4)
  rwa [show r-4+2 = r-2 by omega] at v

theorem even_loops (hx : 0 < x) (a b : V) (l m r : List V)
    (hn : (a :: b :: (l ++ m ++ r)).Nodup)
    (hl : 2 ≤ l.length) (hm : 2 ≤ m.length) (el : Odd l.length) (em : Odd m.length)
    (h : 10 ≤ l.length + m.length + r.length) :
    ‖(frame x a b a b l m r).det‖ ≤ big x (l.length + m.length + r.length - 10) ∧
      (‖(frame x a b a b l m r).det‖ = big x (l.length + m.length + r.length - 10) →
        l.length = 5 ∧ m.length = 5) := by
  have casesLen (v : ℕ) (hv : 2 ≤ v) (ho : Odd v) : v = 3 ∨ ∃ k, Even k ∧ v = k+5 := by
    obtain ⟨w, hw⟩ := ho
    by_cases e : v = 3
    · exact .inl e
    exact .inr ⟨w - 2 + (w - 2), ⟨w - 2,rfl⟩, by omega⟩
  rcases casesLen _ hl el with h₁|⟨k,hk,h₁⟩ <;> rcases casesLen _ hm em with h₂|⟨j,hj,h₂⟩
  · have hu := loops_majorize x hx a b l m r hn (square x) (square x)
      (by rw [h₁, square_val x hx]) (by rw [h₂, square_val x hx])
      (by rw [h₁]; norm_num [fib, square]; ring) (by rw [h₂]; norm_num [fib, square]; ring)
    have v := hu.trans_lt (four_four x hx _ (by omega))
    rw [show l.length + m.length + r.length - 10 = r.length - 4 by omega]
    exact ⟨v.le, fun e => (v.ne e).elim⟩
  · have hu := loops_majorize x hx a b l m r hn (square x) (cap x j)
      (by rw [h₁, square_val x hx]) (by rw [h₂]; exact cycle_le x hx j)
      (by rw [h₁]; norm_num [fib, square]; ring) (by rw [h₂]; rfl)
    rw [inner_turn] at hu
    have v := hu.trans_lt (four_long x hx _ hj _ (by omega))
    rw [show l.length + m.length + r.length - 10 = j + r.length - 2 by omega]
    exact ⟨v.le, fun e => (v.ne e).elim⟩
  · have hu := loops_majorize x hx a b l m r hn (cap x k) (square x)
      (by rw [h₁]; exact cycle_le x hx k) (by rw [h₂, square_val x hx])
      (by rw [h₁]; rfl) (by rw [h₂]; norm_num [fib, square]; ring)
    have v := hu.trans_lt (four_long x hx _ hk _ (by omega))
    rw [show l.length + m.length + r.length - 10 = k + r.length - 2 by omega]
    exact ⟨v.le, fun e => (v.ne e).elim⟩
  rw [show l.length + m.length + r.length - 10 = j + (k + r.length) by omega]
  exact long_even_loops x hx a b l m r hn k j h₁ h₂ hk hj

end Transfer

section Identification

theorem exact_order (l r : List (Fin n)) (hl : l.Nodup) (hr : r.Nodup) (el : l.length = n)
    (er : r.length = n) : ∃ e : Fin n ≃ Fin n, l.map e = r := by
  have bij (z : List (Fin n)) (hz : z.Nodup) (ez : z.length = n) : Function.Bijective z.get :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hz.injective_get, by simp [ez]⟩
  let L := Equiv.ofBijective _ (bij l hl el)
  let R := Equiv.ofBijective _ (bij r hr er)
  let f := finCongr (el.trans er.symm)
  refine ⟨L.symm.trans (f.trans R), ?_⟩
  apply List.ext_getElem
  · simp [el, er]
  intro i hi hj
  have hil : i < l.length := by omega
  rw [List.getElem_map]
  change R (f (L.symm (L ⟨i, hil⟩))) = R ⟨i, hj⟩
  rw [Equiv.symm_apply_apply]
  rfl

theorem wire_map (e : Fin n ≃ Fin n) (a b : Fin n) (l : List (Fin n)) (i j : Fin n) :
    wire x (e a) (l.map e) (e b) (e i) (e j) = wire x a l b i j := by
  induction l generalizing a with
  | nil => simp [wire, link, pt]
  | cons c l ih =>
    simp only [List.map_cons, wire, Matrix.add_apply, ih, node, link, of_apply,
      pt, EmbeddingLike.apply_eq_iff_eq]

theorem frame_map (e : Fin n ≃ Fin n) (a b : Fin n) (l m r : List (Fin n)) (i j : Fin n) :
    frame x (e a) (e b) (e a) (e b) (l.map e) (m.map e) (r.map e) (e i) (e j) =
      frame x a b a b l m r i j := by
  simp [frame, wire_map, node, pt, Matrix.one_apply]

theorem iso_mat {H K : SimpleGraph (Fin n)} [DecidableRel H.Adj] [DecidableRel K.Adj]
    (e : Fin n ≃ Fin n) (h : ∀ i j, mat K x (e i) (e j) = mat H x i j) :
    Nonempty (H ≃g K) := by
  refine ⟨⟨e, ?_⟩⟩
  intro i j
  have he := h i j
  simp [mat, Matrix.one_apply, SimpleGraph.adjMatrix_apply] at he
  by_cases h₁ : K.Adj (e i) (e j) <;> by_cases h₂ : H.Adj i j <;> simp_all
  exact I_ne_zero he.symm

theorem loops_iso (hn : 14 ≤ n) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (a b : Fin n) (l m r : List (Fin n)) (hd : (a :: b :: (l ++ m ++ r)).Nodup)
    (h : mat H x = frame x a b a b l m r) (hl : l.length = 5) (hm : m.length = 5)
    (hr : r.length + 12 = n) : Nonempty (H ≃g P n) := by
  classical
  let a' : Fin n := ⟨0, by omega⟩
  let b' : Fin n := ⟨6, by omega⟩
  let l' := sectionOf n 1 5 (by omega)
  let m' := sectionOf n 7 5 (by omega)
  let r' := sectionOf n 12 (n-12) (by omega)
  obtain ⟨nd, he⟩ := canonical x hn a' b' rfl rfl l' m' r' rfl rfl rfl
  have el : l'.length = 5 := by simp [l', sectionOf]
  have em : m'.length = 5 := by simp [m', sectionOf]
  have er : r'.length = n - 12 := by simp [r', sectionOf]
  obtain ⟨e, heq⟩ := exact_order _ _ hd nd
    (by simp only [List.length_cons, List.length_append]; omega)
    (by simp only [List.length_cons, List.length_append]; omega)
  simp only [List.map_cons, List.map_append, List.cons.injEq] at heq
  obtain ⟨ea, eb, eq⟩ := heq
  obtain ⟨elm, er'⟩ := List.append_inj eq
    (by simp only [List.length_append, List.length_map]; omega)
  obtain ⟨el', em'⟩ := List.append_inj elm (by simp [hl, el])
  apply iso_mat x e
  intro i j
  rw [he, h, ← ea, ← eb, ← el', ← em', ← er', frame_map]

theorem even_loops_strict (hx : 0 < x) (hn : 14 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hi : IsEmpty (H ≃g P n))
    (a b : Fin n) (l m r : List (Fin n)) (hd : (a :: b :: (l ++ m ++ r)).Nodup)
    (h : mat H x = frame x a b a b l m r) (hl : 2 ≤ l.length) (hm : 2 ≤ m.length)
    (el : Odd l.length) (em : Odd m.length) (hs : l.length + m.length + r.length + 2 = n) :
    ‖(part H x univ).det‖ < goalVal x (n-14) := by
  rw [full, h, show n-14 = l.length + m.length + r.length - 12 by omega]
  obtain ⟨le, eq⟩ := even_loops x hx a b l m r hd hl hm el em (by omega)
  rw [show l.length + m.length + r.length - 10 = l.length + m.length + r.length - 12 + 2 by omega,
    big_eq] at le eq
  apply le.lt_of_ne
  intro e
  obtain ⟨h₁, h₂⟩ := eq e
  exact (not_nonempty_iff.mpr hi) (loops_iso x hn H a b l m r hd h h₁ h₂ (by omega))

end Identification

section Regular

omit [Fintype V] in
theorem merge_nodes (a : V) (d e : ℂ) : node a d + node a e = node a (d + e) := by
  ext i j
  simp only [Matrix.add_apply, node, of_apply]
  ring

def loop (a : V) (l : List V) := node a (x - 1) + wire x a l a

theorem det_loop (hx : 0 < x) (a : V) (l : List V) (hl : (a :: l).Nodup) :
    (1 + loop x a l).det = cycleVal x l.length := by
  obtain ⟨ha, hd⟩ := List.nodup_cons.mp hl
  have h : ∀ i ∈ l, Free (1 + node a (x - 1)) i := by
    intro i hi
    exact (free_one i).add_node (show i ≠ a from fun e => ha (e ▸ hi)) _
  rw [loop, ← add_assoc, det_wire x hx _ a a l hd h ha ha, link_loop, add_assoc,
    merge_nodes, det_one_node, cycleVal, rim]
  ring

theorem det_disjoint (hx : 0 < x) (a b : V) (l m : List V)
    (hn : (a :: b :: (l ++ m)).Nodup) :
    (1 + loop x a l + loop x b m).det = cycleVal x l.length * cycleVal x m.length := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at hn
  obtain ⟨⟨hab,ha₁,ha₂⟩,⟨hb₁,hb₂⟩,hl,hm,hd⟩ := hn
  have ef : ∀ i ∈ m, Free (1 + loop x a l + node b (x - 1)) i := by
    intro i hi
    have ia : i ≠ a := by rintro rfl; exact ha₂ hi
    have ib : i ≠ b := by rintro rfl; exact hb₂ hi
    have il : i ∉ l := fun h => hd i h i hi rfl
    rw [loop, ← add_assoc]
    exact (((free_one i).add_node ia _).add_wire x ia ia il).add_node ib _
  rw [show loop x b m = node b (x - 1) + wire x b m b from rfl, ← add_assoc, det_wire x hx _ b b m hm ef hb₂ hb₂, link_loop,
    add_assoc _ (node b _), merge_nodes, loop, ← add_assoc, add_right_comm _ (wire _ _ _ _)]
  let d := (x : ℂ) - 1 + 2 * (diagD x m.length + offD x m.length)
  have eg : ∀ i ∈ l, Free (1 + node a (x - 1) + node b d) i := by
    intro i hi
    have ia : i ≠ a := by rintro rfl; exact ha₁ hi
    have ib : i ≠ b := by rintro rfl; exact hb₁ hi
    exact ((free_one i).add_node ia _).add_node ib _
  rw [det_wire x hx _ a a l hl eg ha₁ ha₁, link_loop, add_right_comm _ (node b _),
    add_assoc 1, merge_nodes]
  have t : 1 + node a (x - 1 + 2 * (diagD x l.length + offD x l.length)) + node b d =
      two a b (rim x l.length) (rim x m.length) 0 := by
    ext i j
    simp only [two, node, link, Matrix.add_apply, of_apply, d, rim]
    ring
  rw [t, det_two _ _ hab, cycleVal, cycleVal]
  ring

end Regular

section Normalized

variable (q : ℝ) (hq : 0 < q) (hq' : q < 1) (he : x * q = 1 - q^2)

include he in
theorem fib_scaled (k : ℕ) :
    (1 + q^2) * (q ^ k * fib x k) = 1 - (-q^2) ^ (k+1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [fib]
  | one =>
    rw [fib, pow_one]
    linear_combination (1 + q^2) * he
  | more k h h' =>
    rw [fib]
    have e : q^(k+2) * (x * fib x (k+1) + fib x k) =
        (1-q^2) * (q^(k+1) * fib x (k+1)) + q^2 * (q^k * fib x k) := by
      linear_combination q^(k+1) * fib x (k+1) * he
    rw [e]
    linear_combination (1-q^2) * h' + q^2 * h

include he in
theorem lucas_scaled (k : ℕ) :
    q^(k+1) * (fib x (k+1) + prev x k) = 1 + (-q^2)^(k+1) := by
  cases k with
  | zero => simp [fib, prev, mul_comm, he, sub_eq_add_neg]
  | succ k =>
    rw [prev]
    apply mul_left_cancel₀ (show (1 + q^2 : ℝ) ≠ 0 by positivity)
    linear_combination fib_scaled x q he (k+2) + q^2 * fib_scaled x q he k

def cycN (k : ℕ) : ℝ := q^(k+1) * ‖cycleVal x k‖

def delN (k : ℕ) : ℝ := q^k * fib x k

include hq he in
theorem odd_scaled (hx : 0 < x) (k : ℕ) (hk : Even k) :
    cycN x q k = 1 + (q^2)^(k+1) := by
  have h : (-I)^k = ((-1 : ℝ)^(k/2) : ℝ) := by
    obtain ⟨j,hj⟩ := hk
    rw [show k = 2*j by omega, pow_mul, neg_sq, I_sq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    push_cast
    rfl
  have e : ‖cycleVal x k‖ ^ 2 = (fib x (k+1) + prev x k)^2 + 4 := by
    rw [cycle_eq x hx, h, ← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, ofReal_re, add_im, ofReal_im, mul_re, mul_im, I_re, I_im]
    ring_nf
    simp
    ring
  have l := lucas_scaled x q he k
  rw [pow_succ (-q^2), hk.neg_pow] at l
  apply (sq_eq_sq₀ (by unfold cycN; positivity) (by positivity)).mp
  rw [cycN, mul_pow, e]
  have h₂ := congrArg (fun z : ℝ => z^2) l
  rw [pow_succ (q^2)]
  rw [show (q ^ 2) ^ k = (q ^ k)^2 by rw [← pow_mul, mul_comm 2 k, pow_mul]] at *
  linear_combination h₂

include hq hq' he in
theorem odd_bounds (hx : 0 < x) (k : ℕ) (hk : Even k) (hl : 2 ≤ k) :
    cycN x q k ≤ 1 + (q^2)^3 ∧ delN x q k ≤ (1+(q^2)^3)/(1+q^2) := by
  have hl' : (q^2)^(k+1) ≤ (q^2)^3 :=
    pow_le_pow_of_le_one (by positivity) (by nlinarith) (by omega)
  rw [odd_scaled x q hq he hx k hk, le_div_iff₀ (by positivity), delN, mul_comm _ (1+q^2),
    fib_scaled x q he, pow_succ (-q^2), hk.neg_pow]
  rw [pow_succ (q^2) k] at hl' ⊢
  constructor <;> linarith

include hq hq' he in
theorem all_bounds (hx : 0 < x) (k : ℕ) (hl : 2 ≤ k) :
    cycN x q k ≤ (1+(q^2)^3)^2 ∧
    cycN x q k + (1+q^2) * delN x q k ≤ 2*(1+(q^2)^3) := by
  by_cases h : Even k
  · obtain ⟨h₁,h₂⟩ := odd_bounds x q hq hq' he hx k h hl
    rw [le_div_iff₀ (by positivity)] at h₂
    constructor
    · exact h₁.trans (by nlinarith [show 0 ≤ (q^2)^3 by positivity])
    linarith
  have hev : Even (k+1) := Nat.even_add_one.mpr h
  have h₁ := fib_scaled x q he k
  rw [hev.neg_pow] at h₁
  have h₂ := lucas_scaled x q he k
  rw [hev.neg_pow] at h₂
  by_cases h₃ : k = 3
  · subst k
    have eq : cycN x q 3 = 1 + (q^2)^4 - 2*q^4 := by
      rw [cycN, square_val x hx]
      norm_num [fib, prev] at h₂
      norm_num [square]
      linear_combination h₂
    unfold delN
    rw [eq]
    have h₄ : (q^2)^4 ≤ q^4 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hq.le hq'.le (by decide)
    norm_num at h₁
    constructor <;> nlinarith [show 0 < q^6 by positivity]
  have h₄ : 6 ≤ k+1 := by obtain ⟨i,hi⟩ := hev; omega
  have h₅ := pow_le_pow_of_le_one hq.le hq'.le h₄
  have h₆ : cycN x q k ≤ 1 + (q^2)^(k+1) + 2*q^(k+1) := by
    rw [← h₂, cycN, cycle_eq x hx]
    have b := norm_add_le ((fib x (k+1) : ℂ) + prev x k) (2 * (I * (-I)^k))
    rw [← ofReal_add, norm_real, Real.norm_eq_abs, abs_of_pos
      (add_pos_of_pos_of_nonneg (fib_pos x hx _) (prev_nonneg x hx _))] at b
    have heq : ‖(2 : ℂ) * (I * (-I)^k)‖ = 2 := by simp
    rw [heq] at b
    rw [mul_comm (2 : ℝ), ← mul_add, ← ofReal_add]
    exact mul_le_mul_of_nonneg_left b (by positivity)
  have h₇ : (q^2)^(k+1) ≤ (q^2)^6 :=
    pow_le_pow_of_le_one (by positivity) (by nlinarith) h₄
  unfold delN
  constructor <;> linarith

def alpha (u : ℝ) :=
  (1+u^3)^2 * (1+2*u+u^3)^2 / (1+u)^3

private theorem first_end {u z y : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hz : z ≤ (1+u^3)^2) (hy : z+(1+u)*y ≤ 2*(1+u^3)) :
    (1+u^3) * z + u * ((1+u^3)/(1+u)) * y < alpha u := by
  have h : (1+u^3) * z + u * ((1+u^3)/(1+u)) * y ≤
      (1+u^3)^3 + u * (1+u^3) * (1-u^6) / (1+u)^2 := by
    field_simp
    linear_combination (1+u+u^2)*hz + u*hy
  refine h.trans_lt ?_
  unfold alpha
  field_simp
  linear_combination 2 * u^4 * (1+u^3) * hu'

private theorem second_end {u z y : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hz : z ≤ (1+u^3)^2) (hy : z+(1+u)*y ≤ 2*(1+u^3)) :
    ((1-u)*(1+u^3)+u*((1+u^3)/(1+u))) * z + u*(1+u^3)*y < alpha u := by
  have h : ((1-u)*(1+u^3)+u*((1+u^3)/(1+u))) * z + u*(1+u^3)*y ≤
      (1-u+u/(1+u)) * (1+u^3)^3 + u*(1+u^3)*(1-u^6)/(1+u) := by
    have h1 := sub_nonneg.mpr hu'.le
    field_simp
    linear_combination (1+u)*(1-u)*hz + u*hy
  refine h.trans_lt ?_
  unfold alpha
  field_simp
  have hp : 0 < (1+u^3) * u^3 * (u^4+3*u^3+3*u+1) := by positivity
  linarith only [hp]

include he in
theorem six_scaled (hx : 0 < x) :
    q^6 * six x = (1+(q^2)^3)^2 := by
  have h : cycleVal x 5 = (six x : ℂ) := rim_five x hx
  rw [cycle_eq x hx] at h
  have e : I * (-I) ^ 5 = 1 := by
    rw [show 5 = 2 * 2 + 1 from rfl, pow_succ, pow_mul, neg_sq, I_sq]
    simp
  rw [e] at h
  have r : six x = fib x 6 + prev x 5 + 2 := by exact_mod_cast (by simpa using h.symm :
    (six x : ℂ) = fib x 6 + (prev x 5 : ℂ) + 2)
  rw [r]
  linear_combination lucas_scaled x q he 5

include hq he in
theorem lead_alpha (hx : 0 < x) : lead x q⁻¹ / (q⁻¹)^12 = alpha (q^2) := by
  have h : q^6 * six x + q^2 * (q^5 * fib x 5) =
      (1+(q^2)^3)*(1+2*q^2+(q^2)^3)/(1+q^2) := by
    rw [six_scaled x q he hx]
    field_simp
    linear_combination q^2 * fib_scaled x q he 5
  have h' : (q⁻¹ * six x + fib x 5) =
      (1+(q^2)^3)*(1+2*q^2+(q^2)^3)/((1+q^2)*q^7) := by
    rw [← div_div, ← h]
    field_simp
  rw [lead, h', alpha]
  field_simp

def cp (k : ℕ) : Pair := (‖cycleVal x k‖, fib x k)

def seriesVal (k j r : ℕ) := q^(k+1) * q^(j+1) * q^r * innerP (extend x (cp x k) r) (cp x j)

include he in
theorem series_step (k j r : ℕ) : seriesVal x q k j (r+2) =
    (1-q^2) * seriesVal x q k j (r+1) + q^2 * seriesVal x q k j r := by
  unfold seriesVal
  rw [inner_rec, ← he]
  ring

theorem series_zero (k j : ℕ) :
    seriesVal x q k j 0 = cycN x q k * cycN x q j + q^2 * delN x q k * delN x q j := by
  simp only [seriesVal, cycN, delN, extend, innerP, cp]
  ring

include he in
theorem series_one (k j : ℕ) :
    seriesVal x q k j 1 =
    ((1-q^2) * cycN x q k + q^2 * delN x q k) * cycN x q j +
      q^2 * cycN x q k * delN x q j := by
  simp only [seriesVal, cycN, delN, extend, step, innerP, cp, ← he]
  ring

include hq hq' he in
theorem odd_upper (hx : 0 < x) (k j : ℕ) (hk : 2 ≤ k) (hj : 2 ≤ j) (h : Even k) (r : ℕ) :
    seriesVal x q k j r < alpha (q^2) := by
  obtain ⟨hi, hi'⟩ := odd_bounds x q hq hq' he hx k h hk
  obtain ⟨hv, hv'⟩ := all_bounds x q hq hq' he hx j hj
  have hz : 0 ≤ cycN x q j := by unfold cycN; positivity
  have hy : 0 ≤ delN x q j := by unfold delN; exact mul_nonneg (by positivity) (fib_pos x hx _).le
  have hu : q^2 < 1 := by nlinarith
  have hu' : 0 < 1 - q^2 := sub_pos.mpr hu
  induction r using Nat.twoStepInduction with
  | zero =>
    rw [series_zero]
    refine lt_of_le_of_lt ?_ (first_end (by positivity) hu hv hv')
    exact add_le_add (mul_le_mul_of_nonneg_right hi hz)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' (by positivity)) hy)
  | one =>
    rw [series_one x q he]
    refine lt_of_le_of_lt ?_ (second_end (by positivity) hu hv hv')
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left hi hu'.le) (mul_le_mul_of_nonneg_left hi' (by positivity))) hz)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) hy)
  | more r hr hr' =>
    rw [series_step x q he]
    exact (add_lt_add (mul_lt_mul_of_pos_left hr' hu')
      (mul_lt_mul_of_pos_left hr (by positivity : 0 < q^2))).trans_eq (by ring)

include hq hq' he in
theorem odd_loops_bound (hx : 0 < x) (a b : V) (l m r : List V)
    (hn : (a :: b :: (l ++ m ++ r)).Nodup) (hl : 2 ≤ l.length)
    (hm : 2 ≤ m.length) (ho : Even l.length ∨ Even m.length)
    (hsize : l.length + m.length + r.length + 2 = n) :
    ‖(frame x a b a b l m r).det‖ < alpha (q^2) * (q⁻¹)^n := by
  have hu := loops_majorize x hx a b l m r hn (cp x l.length) (cp x m.length)
    le_rfl le_rfl rfl rfl
  refine hu.trans_lt ?_
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity), mul_comm,
    show n = (l.length+1)+(m.length+1)+r.length by omega, pow_add, pow_add]
  rcases ho with ho|ho
  · exact odd_upper x q hq hq' he hx _ _ hl hm ho _
  rw [inner_turn, mul_comm (q^(l.length+1))]
  exact odd_upper x q hq hq' he hx _ _ hm hl ho _

theorem exists_scale (hx : 0 < x) : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ x * u = 1 - u^2 := by
  let d := Real.sqrt (x^2 + 4)
  have h : d^2 = x^2 + 4 := Real.sq_sqrt (by positivity)
  have hp : 0 ≤ d := Real.sqrt_nonneg _
  exact ⟨(d-x)/2, by nlinarith, by nlinarith, by nlinarith⟩

theorem odd_loops_strict (hx : 0 < x) (hn : 14 ≤ n) (heven : Even n)
    (a b : V) (l m r : List V) (hd : (a :: b :: (l ++ m ++ r)).Nodup) (hl : 2 ≤ l.length)
    (hm : 2 ≤ m.length) (ho : Even l.length ∨ Even m.length)
    (hsize : l.length + m.length + r.length + 2 = n) :
    ‖(frame x a b a b l m r).det‖ < goalVal x (n-14) := by
  obtain ⟨u,hu,hu',h⟩ := exists_scale x hx
  have hr : (u⁻¹)^2 = x * u⁻¹ + 1 := by field_simp; linarith
  have hle := goal_even x u⁻¹ (by positivity) hr hn heven
  rw [lead_alpha x u hu h hx] at hle
  exact (odd_loops_bound x u hu hu' h hx a b l m r hd hl hm ho hsize).trans_le hle

end Normalized

section Coloring

def Tint (s : Finset V) (d : Prop) (f : V → Fin 2) :=
  ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → (f i = f j ↔ d)

omit [Fintype V] [DecidableRel G.Adj] in
theorem paint (s : Finset V) (u : V) (hu : u ∉ s) (d : Prop) (f : V → Fin 2)
    (hf : Tint G s d f) (b : Fin 2) (h : ∀ i ∈ s, G.Adj u i → f i = b) :
    ∃ g, Tint G (insert u s) d g ∧ ∀ i ∈ s, g i = f i := by
  classical
  let v := if d then b else if b = 0 then 1 else 0
  have hv : v = b ↔ d := by by_cases e' : d <;> fin_cases b <;> simp [v,e']
  let g := fun i => if i = u then v else f i
  have e (i : V) (hi : i ∈ s) : g i = f i := if_neg (by rintro rfl; contradiction)
  refine ⟨g, ?_, e⟩
  have e₀ : g u = v := if_pos rfl
  intro i hi j hj ha
  rcases mem_insert.mp hi with rfl | hi'
  · rw [e₀, e j ((mem_insert.mp hj).resolve_left ha.ne.symm),
      h j ((mem_insert.mp hj).resolve_left ha.ne.symm) ha, hv]
  rcases mem_insert.mp hj with rfl | hj
  · rw [e₀, e i hi', h i hi' ha.symm, eq_comm, hv]
  rw [e i hi', e j hj, hf i hi' j hj ha]

omit [Fintype V] in
theorem paint_one (s : Finset V) (u : V) (hu : u ∉ s) (hd : deg G s u = 1)
    (d : Prop) (f : V → Fin 2) (hf : Tint G s d f) :
    ∃ g, Tint G (insert u s) d g ∧ ∀ i ∈ s, g i = f i := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hd
  refine paint G s u hu d f hf (f i) fun j hj ha => ?_
  have h : j ∈ s.filter (G.Adj u) := mem_filter.mpr ⟨hj,ha⟩
  rw [hi, mem_singleton] at h
  rw [h]

variable (hg : G.Connected) (he : G.edgeSet.ncard = Fintype.card V + 1)

include hg he in
theorem fill (s : Finset V) (hs : s.Nonempty) (ht : total G s = 2*s.card+2)
    (d : Prop) (f : V → Fin 2) (hf : Tint G s d f) :
    ∃ g, Tint G univ d g ∧ ∀ i ∈ s, g i = f i := by
  by_cases h : s = univ
  · subst s; exact ⟨f,hf,fun _ _ => rfl⟩
  obtain ⟨u,hu,hd⟩ := boundary G hg s hs h
  have h₁ := (saturation G hg he (insert u s) (insert_nonempty _ _)).1
  have e := total_insert G s u hu
  have c := card_insert_of_notMem hu
  obtain ⟨g,eg,fg⟩ := paint_one G s u hu (by omega) d f hf
  obtain ⟨k,hk,gk⟩ := fill (insert u s) (insert_nonempty _ _) (by omega) d g eg
  exact ⟨k,hk,fun i hi => (gk i (mem_insert_of_mem hi)).trans (fg i hi)⟩
termination_by Fintype.card V - s.card
decreasing_by
  have := card_lt_card (ssubset_univ_iff.mpr h)
  rw [card_univ] at this
  omega

include hg he in
theorem solid (s : Finset V) (ht : total G s = 2*s.card+2) (f : V → Fin 2)
    (hf : Tint G s True f) (a : V) (ha : a ∈ s) (b : V) (hb : b ∈ s) : f a = f b := by
  obtain ⟨g,hg',e⟩ := fill G hg he s ⟨a,ha⟩ ht True f hf
  have h : ∀ i j, G.Walk i j → g i = g j := by
    intro i j p
    induction p with
    | nil => rfl
    | cons h _ ih => exact ((hg' _ (mem_univ _) _ (mem_univ _) h).mpr trivial).trans ih
  rw [← e a ha, ← e b hb]
  exact h a b (hg a b).some

include hg he in
theorem coloring (s : Finset V) (ht : total G s = 2*s.card+2)
    (f : V → Fin 2) (hf : Tint G s False f) : G.Colorable 2 := by
  have hn : s.Nonempty := by
    by_contra! h
    simp [h, total] at ht
  obtain ⟨g,eg,_⟩ := fill G hg he s hn ht False f hf
  exact ⟨SimpleGraph.Coloring.mk g fun {i j} ha => (eg i (mem_univ i) j (mem_univ j) ha).mp⟩

include hg he in
theorem two_groups (s : Finset V) (ht : total G s = 2*s.card)
    (f : V → Fin 2) (hf : Tint G s True f)
    (a : V) (ha : a ∈ s) (b : V) (hb : b ∈ s) (hab : f a ≠ f b) :
    (∀ g, Tint G s True g → ∀ i ∈ s, ∀ j ∈ s, f i = f j → g i = g j) ∧
    (∀ g, Tint G s False g → G.Colorable 2) := by
  have h : s ≠ univ := by
    rintro rfl
    have := total_all G he
    omega
  obtain ⟨u,hu,hd⟩ := boundary G hg s ⟨a,ha⟩ h
  have h₁ := (saturation G hg he (insert u s) (insert_nonempty _ _)).1
  have e := total_insert G s u hu
  have c := card_insert_of_notMem hu
  by_cases h₂ : deg G s u = 1
  · obtain ⟨k,hk,fk⟩ := paint_one G s u hu h₂ True f hf
    obtain ⟨p,q⟩ := two_groups (insert u s) (by omega) k hk a (mem_insert_of_mem ha)
      b (mem_insert_of_mem hb) (by rw [fk a ha, fk b hb]; exact hab)
    constructor
    · intro g hg' i hi j hj hij
      obtain ⟨l,hl,gl⟩ := paint_one G s u hu h₂ True g hg'
      rw [← gl i hi, ← gl j hj]
      exact p l hl i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
        (by rw [fk i hi, fk j hj, hij])
    intro g hg'
    obtain ⟨l,hl,_⟩ := paint_one G s u hu h₂ False g hg'
    exact q l hl
  have ht' : total G (insert u s) = 2*(insert u s).card+2 := by omega
  obtain ⟨i,hi,j,hj,hij,ai,aj⟩ := (two_neighbors G s u).mp (by omega)
  have either (v : V) (hv : v ∈ s) (av : G.Adj u v) : v = i ∨ v = j := by
    by_contra! hn
    have t : ({v,i,j} : Finset V) ⊆ s.filter (G.Adj u) := by
      simp [insert_subset_iff, hv, av, hi, ai, hj, aj]
    have t' := card_le_card t
    rw [card_insert_of_notMem (by simp [hn.1,hn.2]), card_insert_of_notMem
      (by simp [hij]), card_singleton] at t'
    change 1+1+1 ≤ deg G s u at t'
    omega
  have const (g : V → Fin 2) (h' : Tint G s True g) (eq : g i = g j) :
      ∀ v ∈ s, ∀ w ∈ s, g v = g w := by
    obtain ⟨k,hk,gk⟩ := paint G s u hu True g h' (g j) (by
      intro v hv av
      rcases either v hv av with rfl | rfl <;> first | exact eq | rfl)
    intro v hv w hw
    rw [← gk v hv, ← gk w hw]
    exact solid G hg he _ ht' k hk v (mem_insert_of_mem hv) w (mem_insert_of_mem hw)
  have neq : f i ≠ f j := fun hh => hab (const f hf hh a ha b hb)
  have modif (g : V → Fin 2) (d : Prop) (h' : Tint G s d g) :
      ∃ k, Tint G s d k ∧ k i = k j ∧ ∀ v w, f v = f w → k v = k w → g v = g w := by
    let k := fun v => if g i = g j ∨ f v = f i then g v else if g v = 0 then 1 else 0
    refine ⟨k, ?_, ?_, ?_⟩
    · intro v hv w hw av
      have eq := (hf v hv w hw av).mpr trivial
      rw [← h' v hv w hw av]
      unfold k
      rw [eq]
      split_ifs <;> omega
    · unfold k
      split_ifs <;> omega
    intro v w eq
    unfold k
    rw [eq]
    split_ifs <;> omega
  constructor
  · intro g h' v hv w hw hfw
    obtain ⟨k,hk,eq,r⟩ := modif g True h'
    exact r v w hfw (const k hk eq v hv w hw)
  intro g h'
  obtain ⟨k,hk,eq,_⟩ := modif g False h'
  obtain ⟨l,hl,_⟩ := paint G s u hu False k hk (k j) (by
    intro v hv av
    rcases either v hv av with rfl | rfl <;> first | exact eq | rfl)
  exact coloring G hg he _ ht' l hl
termination_by Fintype.card V - s.card
decreasing_by
  have := card_lt_card (ssubset_univ_iff.mpr h)
  rw [card_univ] at this
  omega

end Coloring

section Trails

abbrev Net (V : Type) := V → V → ℕ

def valence (N : Net V) (v : V) := ∑ i, N v i

def mark (i v : V) : ℕ := if i = v then 1 else 0

def edge (a b : V) : Net V :=
  fun i j => mark i a * mark j b + mark i b * mark j a

def route (a : V) : List V → V → Net V
  | [], b => edge a b
  | v :: l, b => edge a v + route v l b

def Valid (N : Net V) : Prop :=
  (∀ i, N i i = 0) ∧ (∀ i j, N i j = N j i) ∧ (∀ i j, N i j ≤ 1)

omit [DecidableEq V] in
theorem val_add (M N : Net V) (i : V) :
    valence (M+N) i = valence M i + valence N i := by
  simp [valence, sum_add_distrib]

theorem edge_val (a b i : V) : valence (edge a b) i = mark i a + mark i b := by
  simp [valence, edge, mark, sum_add_distrib]

theorem route_val (a b i : V) (l : List V) :
    valence (route a l b) i = mark i a + mark i b + 2 * l.count i := by
  induction l generalizing a with
  | nil => simp [route, edge_val]
  | cons v l ih =>
    rw [route, val_add, edge_val, ih, List.count_cons]
    by_cases h : i = v
    · subst v; simp [mark]; omega
    simp [mark, h, Ne.symm h]
    omega

omit [Fintype V] in
theorem remove_edge {N : Net V} (h : Valid N) {a b : V} (ha : N a b ≠ 0) :
    ∃ R, Valid R ∧ N = edge a b + R := by
  have hn : a ≠ b := by rintro rfl; exact ha (h.1 _)
  have hs : ∀ i j, edge a b i j = edge a b j i := by
    intro i j
    unfold edge
    ring
  have le : ∀ i j, edge a b i j ≤ N i j := by
    intro i j
    have hb : N b a ≠ 0 := by rwa [h.2.1]
    unfold edge mark
    split_ifs <;> grind
  refine ⟨N - edge a b, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; simp [h.1]
  · intro i j
    simp only [Pi.sub_apply]
    rw [hs i j, h.2.1 i j]
  · exact fun i j => (Nat.sub_le (N i j) _).trans (h.2.2 i j)
  funext i j
  exact (Nat.add_sub_of_le (le i j)).symm

def Ends (T : V → Prop) (N : Net V) (a : V) : Prop :=
  ∀ i, ¬ T i → Even (valence N i + mark i a)

theorem extract (T : V → Prop) (N : Net V) (a : V) (h : Valid N)
    (he : Ends T N a) (hp : 0 < valence N a) :
    ∃ (b : V) (l : List V) (R : Net V), T b ∧ (∀ i ∈ l, ¬T i) ∧
      Valid R ∧ N = route a l b + R := by
  classical
  have hw : ∃ w, N a w ≠ 0 := by
    by_contra! hz
    simp [valence, hz] at hp
  obtain ⟨w, hw⟩ := hw
  obtain ⟨M, hM, eq⟩ := remove_edge h hw
  have val (i : V) : valence N i = mark i a + mark i w + valence M i := by
    rw [eq, val_add, edge_val]
  by_cases ht : T w
  · exact ⟨w, [], M, ht, by simp, hM, eq⟩
  have hm : Ends T M w := by
    intro i hi
    obtain ⟨k,hk⟩ := he i hi
    rw [val] at hk
    exact ⟨k - mark i a, by omega⟩
  have hw' : 0 < valence M w := by
    obtain ⟨k,hk⟩ := hm w ht
    simp [mark] at hk
    omega
  obtain ⟨b,l,R,hb,hl,hR,hM'⟩ := extract T M w hM hm hw'
  refine ⟨b,w::l,R,hb,?_,hR,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ht
    exact hl i hi
  rw [route, eq, hM', add_assoc]
termination_by ∑ i, valence N i
decreasing_by
  apply sum_lt_sum
  · intro i _
    rw [val]
    omega
  exact ⟨w, mem_univ _, by rw [val]; simp [mark]⟩

def NoEnds (T : V → Prop) (N : Net V) : Prop :=
  ∀ i, ¬ T i → Even (valence N i)

theorem take_leg (T : V → Prop) {N : Net V} (h : Valid N) (he : NoEnds T N)
    (a : V) (ha : T a) (hp : 0 < valence N a) :
    ∃ (b : V) (l : List V) (M : Net V), T b ∧ (∀ i ∈ l, ¬T i) ∧
      Valid M ∧ NoEnds T M ∧ N = route a l b + M ∧
      ∀ i, T i → valence N i = mark i a + mark i b + valence M i := by
  have ht : Ends T N a := by
    intro i hi
    have hi' : i ≠ a := by rintro rfl; contradiction
    simpa [mark, hi'] using he i hi
  obtain ⟨b,l,M,hb,hl,hM,e⟩ := extract T N a h ht hp
  refine ⟨b,l,M,hb,hl,hM,?_,e,?_⟩
  · intro i hi
    have ia : i ≠ a := by rintro rfl; contradiction
    have ib : i ≠ b := by rintro rfl; contradiction
    obtain ⟨k,hk⟩ := he i hi
    rw [e, val_add, route_val] at hk
    simp only [mark, if_neg ia, if_neg ib] at hk
    exact ⟨k - l.count i, by omega⟩
  intro i hi
  have hin : i ∉ l := fun m => hl _ m hi
  rw [e, val_add, route_val]
  simp [List.count_eq_zero_of_not_mem hin]

theorem split_three {N : Net V} (h : Valid N) (a b : V) (hab : a ≠ b)
    (ha : valence N a = 3) (hb : valence N b = 3)
    (he : NoEnds (fun i => i = a ∨ i = b) N) :
    ∃ (l m r : List V) (R : Net V), Valid R ∧ valence R a = 0 ∧ valence R b = 0 ∧
      (N = route a l a + route b m b + route a r b + R ∨
       N = route a l b + route b m a + route a r b + R) := by
  let T := fun i => i = a ∨ i = b
  have ta : T a := .inl rfl
  have tb : T b := .inr rfl
  obtain ⟨c,u,M,hc,_,hM,heM,e,p⟩ := take_leg T h he a ta (by omega)
  have pa := p a ta
  have pb := p b tb
  change c = a ∨ c = b at hc
  rcases hc with hc|hc <;> subst c
  · simp [mark, Ne.symm hab] at pa pb
    obtain ⟨d,r,K,hd,_,hK,heK,e',p'⟩ := take_leg T hM heM a ta (by omega)
    have qa := p' _ ta
    have qb := p' _ tb
    rcases hd with hd|hd <;> subst d
    · simp [mark] at qa
      omega
    simp [mark, hab, Ne.symm hab] at qa qb
    obtain ⟨w,m,R,hw,_,hR,_,e'',p''⟩ := take_leg T hK heK b tb (by omega)
    have za := p'' _ ta
    have zb := p'' _ tb
    rcases hw with hw|hw <;> subst w
    · simp [mark, hab] at za
      omega
    simp [mark, hab] at za zb
    refine ⟨u,m,r,R,hR,by omega,by omega,.inl ?_⟩
    rw [e,e',e'']; ac_rfl
  simp [mark, hab, Ne.symm hab] at pa pb
  obtain ⟨d,m,K,hd,_,hK,heK,e',p'⟩ := take_leg T hM heM b tb (by omega)
  have qa := p' _ ta
  have qb := p' _ tb
  rcases hd with hd|hd <;> subst d
  · simp [mark, hab, Ne.symm hab] at qa qb
    obtain ⟨w,l,R,hw,_,hR,_,e'',p''⟩ := take_leg T hK heK a ta (by omega)
    have za := p'' _ ta
    have zb := p'' _ tb
    rcases hw with hw|hw <;> subst w
    · simp [mark] at za
      omega
    simp [mark, hab, Ne.symm hab] at za zb
    refine ⟨l,m,u,R,hR,by omega,by omega,.inr ?_⟩
    rw [e,e',e'']; ac_rfl
  simp [mark, hab] at qa qb
  obtain ⟨w,l,R,hw,_,hR,_,e'',p''⟩ := take_leg T hK heK a ta (by omega)
  have za := p'' _ ta
  have zb := p'' _ tb
  rcases hw with hw|hw <;> subst w
  · simp [mark, Ne.symm hab] at za zb
    refine ⟨l,m,u,R,hR,by omega,by omega,.inl ?_⟩
    rw [e,e',e'']; ac_rfl
  simp [mark, Ne.symm hab] at zb
  omega

theorem split_four {N : Net V} (h : Valid N) (a : V)
    (ha : valence N a = 4) (he : NoEnds (fun i => i = a) N) :
    ∃ (l m : List V) (R : Net V), Valid R ∧ valence R a = 0 ∧
      N = route a l a + route a m a + R := by
  let T := fun i => i = a
  have ta : T a := rfl
  obtain ⟨b,l,M,hb,_,hM,heM,e,p⟩ := take_leg T h he a ta (by omega)
  change b = a at hb
  subst b
  have pa := p a ta
  simp [mark] at pa
  obtain ⟨c,m,R,hc,_,hR,_,e',p'⟩ := take_leg T hM heM a ta (by omega)
  change c = a at hc
  subst c
  have qa := p' a ta
  simp [mark] at qa
  exact ⟨l, m, R, hR, by omega, by rw [e,e',add_assoc]⟩

def net (s : Finset V) : Net V :=
  fun i j => if i ∈ s ∧ j ∈ s ∧ G.Adj i j then 1 else 0

omit [Fintype V] in
theorem net_valid (s : Finset V) : Valid (net G s) := by
  refine ⟨by simp [net], ?_, ?_⟩
  · intro i j
    simp [net, G.adj_comm i j, and_left_comm]
  intro i j
  unfold net
  split <;> simp

theorem net_val (s : Finset V) (i : V) :
    valence (net G s) i = if i ∈ s then deg G s i else 0 := by
  by_cases hi : i ∈ s
  · simp only [valence, net, hi, if_true, true_and, deg]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1
    ext
    simp
  simp [net, valence, hi]

omit [DecidableEq V] in
theorem val_ge (N : Net V) (i j : V) : N i j ≤ valence N i :=
  single_le_sum (fun k _ => Nat.zero_le (N i k)) (mem_univ j)

theorem cover {s : Finset V} {a b : V} (ha : a ∈ s)
    (hv : ∀ i, valence (net G s) i = (if i ∈ s then 2 else 0) + mark i a + mark i b)
    (hc : ∀ t : Finset V, Core G t → t ⊂ s → ∀ i ∈ t, deg G t i = 2)
    {U R : Net V} (hr : Valid R) (e : net G s = U + R)
    (w : List V) (hwa : a ∈ w) (hwb : b ∈ w)
    (hu : ∀ i, valence U i = 2 * w.count i + mark i a + mark i b) :
    w.Nodup ∧ w.toFinset = s ∧ net G s = U := by
  have bal (i : V) : 2 * w.count i + valence R i = if i ∈ s then 2 else 0 := by
    have h := hv i
    rw [e, val_add, hu] at h
    omega
  have hn : w.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro i
    have h := bal i
    split at h <;> omega
  have hs : w.toFinset ⊆ s := by
    intro i hi
    by_contra h
    have eq := bal i
    rw [if_neg h] at eq
    have := List.count_pos_iff.mpr (List.mem_toFinset.mp hi)
    omega
  have hr₀ (i : V) (hi : i ∈ w.toFinset) : valence R i = 0 := by
    have eq := bal i
    rw [if_pos (hs hi)] at eq
    have := List.count_pos_iff.mpr (List.mem_toFinset.mp hi)
    omega
  have hclosed (i : V) (hi : i ∈ w.toFinset) (j : V) (hj : j ∈ s) (had : G.Adj i j) :
      j ∈ w.toFinset := by
    have v : net G s j i = 1 := if_pos ⟨hj,hs hi,had.symm⟩
    rw [e, Pi.add_apply, Pi.add_apply, hr.2.1 j i] at v
    by_contra h
    have hj' := mt List.mem_toFinset.mpr h
    have hj₁ : j ≠ a := by rintro rfl; contradiction
    have hj₂ : j ≠ b := by rintro rfl; contradiction
    have u₀ := hu j
    simp [mark, hj₁, hj₂, List.count_eq_zero_of_not_mem hj'] at u₀
    have r₀ := hr₀ i hi
    have := val_ge U j i
    have := val_ge R i j
    omega
  have hdeg (i : V) (hi : i ∈ w.toFinset) : deg G w.toFinset i = deg G s i := by
    unfold deg
    congr 1
    ext j
    simp only [mem_filter]
    exact ⟨fun h => ⟨hs h.1, h.2⟩, fun h => ⟨hclosed i hi j h.1 h.2,h.2⟩⟩
  have hcore : Core G w.toFinset := by
    intro i hi
    apply (two_neighbors G _ _).mp
    rw [hdeg i hi]
    have v := hv i
    rw [net_val, if_pos (hs hi), if_pos (hs hi)] at v
    omega
  have htw : w.toFinset = s := by
    rcases hs.eq_or_ssubset with h|h
    · exact h
    have ha' := List.mem_toFinset.mpr hwa
    have v := hv a
    rw [net_val, if_pos ha, if_pos ha, ← hdeg a ha', hc _ hcore h a ha'] at v
    simp [mark] at v
    omega
  refine ⟨hn, htw, ?_⟩
  funext i j
  rw [e, Pi.add_apply, Pi.add_apply]
  have h₀ := val_ge R i j
  by_cases hi : i ∈ s
  · have := hr₀ i (htw.symm ▸ hi)
    omega
  have h := bal i
  rw [if_neg hi] at h
  omega

omit [Fintype V] in
theorem pt_eq (i v : V) : pt i v = (mark i v : ℂ) := by
  simp [pt, mark, apply_ite]

omit [Fintype V] in
theorem link_edge (a b i j : V) :
    link a b 0 I i j = I * (edge a b i j : ℂ) := by
  simp only [link, of_apply, edge, pt_eq, zero_mul, zero_add]
  push_cast
  ring

omit [Fintype V] in
theorem wire_net (a b i j : V) (l : List V) :
    wire x a l b i j = I * (route a l b i j : ℂ) +
      (x - 1) * pt i j * l.count i := by
  induction l generalizing a with
  | nil => simp [wire, route, link_edge]
  | cons c l ih =>
    rw [wire, route, Matrix.add_apply, Matrix.add_apply, link_edge, ih, List.count_cons]
    simp only [Pi.add_apply, Nat.cast_add, node, of_apply]
    by_cases hi : i = c
    · subst c
      rw [show pt i i = 1 from if_pos rfl, show pt j i = pt i j by simp [pt, eq_comm]]
      simp
      ring
    simp [show pt i c = 0 from if_neg hi, Ne.symm hi]
    ring

omit [Fintype V] in
theorem tally (w : List V) (hw : w.Nodup) (s : Finset V) (hs : w.toFinset = s)
    (i : V) : w.count i = if i ∈ s then 1 else 0 := by
  have le := List.nodup_iff_count_le_one.mp hw i
  subst s
  by_cases hi : i ∈ w
  · rw [if_pos (List.mem_toFinset.mpr hi)]
    have := List.count_pos_iff.mpr hi
    omega
  simp [hi, List.count_eq_zero_of_not_mem hi]

omit [Fintype V] in
theorem part_net (s : Finset V) (i j : V) :
    part G x s i j = (1 : Matrix V V ℂ) i j + I * (net G s i j : ℂ) +
      (x-1) * pt i j * ((if i ∈ s then 1 else 0 : ℕ) : ℂ) := by
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ s <;> simp [part, pt, net, hi]
  by_cases h : i ∈ s ∧ j ∈ s ∧ G.Adj i j
  · simp [part, net, pt, hij, h]
  simp only [part, Matrix.one_apply, net, of_apply, if_neg hij, pt, if_neg h]
  simp

omit [Fintype V] in
theorem node_mark (i j a : V) : node a (x-1) i j = (x-1) * pt i j * (mark i a : ℂ) := by
  simp only [node, of_apply, pt_eq]
  by_cases hi : i = a
  · subst a
    simp [mark, eq_comm]
  simp [mark, hi]

omit [Fintype V] in
theorem count_head (i a : V) (l : List V) : (a :: l).count i = mark i a + l.count i := by
  rw [List.count_cons]
  by_cases h : i = a
  · subst a; simp [mark, add_comm]
  simp [mark, h, Ne.symm h]

omit [Fintype V] in
theorem part_frame (s : Finset V) (a b c d : V) (l m r : List V)
    (hn : (a :: b :: (l ++ m ++ r)).Nodup)
    (hs : (a :: b :: (l ++ m ++ r)).toFinset = s)
    (he : net G s = route a l c + route b m d + route a r b) :
    part G x s = frame x a b c d l m r := by
  ext i j
  rw [part_net, he, ← tally _ hn s hs i]
  simp only [frame, Matrix.add_apply, node_mark, wire_net, count_head, List.count_append, Pi.add_apply,
    Nat.cast_add]
  ring

omit [Fintype V] in
theorem part_double (s : Finset V) (a : V) (l m : List V)
    (hn : (a :: (l ++ m)).Nodup) (hs : (a :: (l ++ m)).toFinset = s)
    (he : net G s = route a l a + route a m a) :
    part G x s = 1 + loop x a l + wire x a m a := by
  ext i j
  rw [part_net, he, ← tally _ hn s hs i]
  simp only [loop, Matrix.add_apply, node_mark, wire_net, count_head, List.count_append,
    Pi.add_apply, Nat.cast_add]
  ring

omit [Fintype V] in
theorem loop_size {a : V} {l : List V} {N : Net V} (h : Valid N)
    (hle : ∀ i j, route a l a i j ≤ N i j) :
    2 ≤ l.length := by
  cases l with
  | nil =>
    have c := hle a a
    simp [route, edge, mark, h.1] at c
  | cons b l =>
    cases l with
    | nil =>
      have c := (hle a b).trans (h.2.2 a b)
      simp [route, edge, mark] at c
      omega
    | cons => simp

omit [Fintype V] in
theorem route_colors {a b : V} {l : List V} {s : Finset V} (c : G.Coloring (Fin 2))
    (h : ∀ i j, route a l b i j ≤ net G s i j) : Even l.length ↔ c a ≠ c b := by
  have adj (u v : V) (h' : ∀ i j, edge u v i j ≤ net G s i j) : c u ≠ c v := by
    apply c.valid
    have hh := h' u v
    by_contra hn
    simp [edge, mark, net, hn] at hh
  induction l generalizing a with
  | nil => simp [adj _ _ h]
  | cons u l ih =>
    have h₁ : c a ≠ c u := adj a u fun i j => (Nat.le_add_right _ _).trans (h i j)
    have h₂ := ih (a := u) fun i j => (Nat.le_add_left _ _).trans (h i j)
    rw [List.length_cons, Nat.even_add_one]
    refine (not_congr h₂).trans ?_
    omega

def Alt (f : V → Fin 2) : V → List V → V → Prop
  | a, [], b => f a ≠ f b
  | a, v :: l, b => f a ≠ f v ∧ Alt f v l b

omit [Fintype V] [DecidableEq V] in
theorem alt_make (f : V → Fin 2) (a b : V) (l : List V) (hl : l.Nodup) (ha : a ∉ l)
    (hb : b ∉ l) (hp : Even l.length ↔ f a ≠ f b) :
    ∃ g, Alt g a l b ∧ ∀ i ∉ l, g i = f i := by
  classical
  induction l generalizing f a with
  | nil => exact ⟨f,hp.mp (by simp),fun _ _ => rfl⟩
  | cons v l ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or, List.length_cons, Nat.even_add_one] at *
    let h := fun i => if i = v then (if f a = 0 then 1 else 0) else f i
    have e : h v = (if f a = 0 then 1 else 0) := if_pos rfl
    obtain ⟨g,hg,eg⟩ := ih h v hl.2 hl.1 hb.2 (by rw [e, show h b = f b from if_neg hb.1]; have r := not_congr hp; simp only [not_not] at r; rw [r]; split <;> omega)
    refine ⟨g,⟨?_,hg⟩,?_⟩
    · rw [eg v hl.1, eg a ha.2, e, show h a = f a from if_neg ha.1]
      split <;> omega
    exact fun i hi => (eg i hi.2).trans (if_neg hi.1)

omit [Fintype V] [DecidableEq V] in
theorem alt_keep {f g : V → Fin 2} {a b : V} {l : List V} (h : Alt f a l b)
    (ha : g a = f a) (hb : g b = f b) (he : ∀ v ∈ l, g v = f v) : Alt g a l b := by
  induction l generalizing a with
  | nil => simpa [Alt, ha, hb] using (show f a ≠ f b from h)
  | cons v l ih =>
    rw [Alt] at h ⊢
    rw [ha, he v List.mem_cons_self]
    exact ⟨h.1, ih h.2 (he v List.mem_cons_self) (fun i hi => he i (List.mem_cons_of_mem _ hi))⟩

omit [Fintype V] in
theorem alt_zero {f : V → Fin 2} {a b : V} {l : List V} (h : Alt f a l b)
    {i j : V} (he : f i = f j) : route a l b i j = 0 := by
  have aux (v w : V) (hw : f v ≠ f w) : edge v w i j = 0 := by
    unfold edge mark
    split_ifs <;> simp_all
  induction l generalizing a with
  | nil => exact aux _ _ h
  | cons v l ih =>
    rw [Alt] at h
    simp [route,aux _ _ h.1, ih h.2]

omit [Fintype V] in
theorem alt_tint (s : Finset V) (f : V → Fin 2)
    (h : ∀ i j, f i = f j → net G s i j = 0) : Tint G s False f := by
  intro i hi j hj ha
  have e : net G s i j = 1 := if_pos ⟨hi,hj,ha⟩
  exact iff_false_intro fun eq => one_ne_zero (e.symm.trans (h _ _ eq))

omit [Fintype V] in
theorem two_alt (s : Finset V) (a b : V) (l m : List V)
    (ha : a ∉ l) (hb : b ∉ m) (hl : l.Nodup) (hm : m.Nodup)
    (am : a ∉ m) (hd : ∀ i ∈ l, i ∉ m)
    (e : net G s = route a l a + route b m b)
    (p : Odd l.length ∧ Odd m.length) : ∃ f, Tint G s False f := by
  obtain ⟨f,hf,_⟩ := alt_make (fun _ => 0) a a l hl ha ha (by simp [p.1])
  obtain ⟨g,hg,eg⟩ := alt_make f b b m hm hb hb (by simp [p.2])
  have h := alt_keep hf (eg a am) (eg a am) fun i hi => eg i (hd i hi)
  refine ⟨g,alt_tint G s g fun i j he => ?_⟩
  simp only [e, Pi.add_apply, alt_zero h he, alt_zero hg he, add_zero]

omit [Fintype V] in
theorem three_alt (s : Finset V) (a b c d : V) (l m r : List V)
    (nd : (a :: b :: (l ++ m ++ r)).Nodup)
    (e : net G s = route a l c + route b m d + route a r b)
    (f : V → Fin 2) (hc : c = a ∨ c = b) (hd : d = a ∨ d = b)
    (pl : Even l.length ↔ f a ≠ f c)
    (pm : Even m.length ↔ f b ≠ f d)
    (pr : Even r.length ↔ f a ≠ f b) : ∃ g, Tint G s False g := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at nd
  obtain ⟨⟨_,⟨al,am⟩,ar⟩,⟨⟨bl,bm⟩,br⟩,⟨hl,hm,lm⟩,hr,lr⟩ := nd
  have cl : c ∉ l := hc.elim (fun e' => e'.symm ▸ al) (fun e' => e'.symm ▸ bl)
  have cm : c ∉ m := hc.elim (fun e' => e'.symm ▸ am) (fun e' => e'.symm ▸ bm)
  have cr : c ∉ r := hc.elim (fun e' => e'.symm ▸ ar) (fun e' => e'.symm ▸ br)
  have dl : d ∉ l := hd.elim (fun e' => e'.symm ▸ al) (fun e' => e'.symm ▸ bl)
  have dm : d ∉ m := hd.elim (fun e' => e'.symm ▸ am) (fun e' => e'.symm ▸ bm)
  have dr : d ∉ r := hd.elim (fun e' => e'.symm ▸ ar) (fun e' => e'.symm ▸ br)
  obtain ⟨g,hg,eg⟩ := alt_make f a c l hl al cl pl
  obtain ⟨h,hh,eh⟩ := alt_make g b d m hm bm dm (by rw [eg b bl, eg d dl, pm])
  obtain ⟨k,hk,ek⟩ := alt_make h a b r hr ar br
    (by rw [eh a am, eh b bm, eg a al, eg b bl, pr])
  have h₁ := alt_keep hg (eh a am) (eh c cm) fun i hi => eh i (fun j => lm i hi i j rfl)
  have h₂ := alt_keep h₁ (ek a ar) (ek c cr) fun i hi => ek i (fun j => lr i (.inl hi) i j rfl)
  have h₃ := alt_keep hh (ek b br) (ek d dr) fun i hi => ek i (fun j => lr i (.inr hi) i j rfl)
  refine ⟨k,alt_tint G s k fun i j he => ?_⟩
  simp only [e, Pi.add_apply, alt_zero hk he, alt_zero h₂ he, alt_zero h₃ he, add_zero]

def Model (s : Finset V) : Prop :=
  (∃ (a : V) (l m : List V), (a :: (l ++ m)).Nodup ∧ (a :: (l ++ m)).toFinset = s ∧
    2 ≤ l.length ∧ 2 ≤ m.length ∧ part G x s = 1 + loop x a l + wire x a m a ∧
    (G.Colorable 2 ↔ Odd l.length ∧ Odd m.length)) ∨
  (∃ (a b : V) (l m r : List V), (a :: b :: (l ++ m ++ r)).Nodup ∧
    (a :: b :: (l ++ m ++ r)).toFinset = s ∧
    ((2 ≤ l.length ∧ 2 ≤ m.length ∧ part G x s = frame x a b a b l m r ∧
      (G.Colorable 2 ↔ Odd l.length ∧ Odd m.length)) ∨
    (part G x s = frame x a b b a l m r ∧
      (G.Colorable 2 ↔ (Even l.length ↔ Even m.length) ∧ (Even l.length ↔ Even r.length)) ∧
      0 < l.length + m.length ∧ 0 < l.length + r.length ∧ 0 < m.length + r.length)))

omit [Fintype V] in
theorem closed_size {s : Finset V} {a : V} {l : List V}
    (h : ∀ i j, route a l a i j ≤ net G s i j) :
    2 ≤ l.length ∧ (G.Colorable 2 → Odd l.length) := by
  refine ⟨loop_size (net_valid G s) h, ?_⟩
  rintro ⟨c⟩
  exact Nat.not_even_iff_odd.mp fun he => (route_colors G c h).mp he rfl

theorem model_four (s : Finset V) (hg : G.Connected) (he' : G.edgeSet.ncard = Fintype.card V + 1)
    (ht : total G s = 2*s.card+2) (a : V) (ha : a ∈ s) (da : deg G s a = 4)
    (hd : ∀ j ∈ s, j ≠ a → deg G s j = 2)
    (hc : ∀ t : Finset V, Core G t → t ⊂ s → ∀ i ∈ t, deg G t i = 2) :
    Model G x s := by
  have hv (i : V) : valence (net G s) i = (if i ∈ s then 2 else 0) + mark i a + mark i a := by
    rw [net_val]
    by_cases hi : i = a
    · subst i
      simp [ha, da, mark]
    by_cases hs : i ∈ s
    · simp [hs, hd i hs hi, mark, hi]
    simp [hs, mark, hi]
  have he : NoEnds (fun i => i = a) (net G s) := by
    intro i hi
    rw [hv]
    by_cases h : i ∈ s <;> simp [mark, h, hi]
  obtain ⟨l,m,R,hR,_,e⟩ := split_four (net_valid G s) a (by rw [net_val, if_pos ha, da]) he
  have hu (i : V) : valence (route a l a + route a m a) i =
      2 * (a :: (l ++ m)).count i + mark i a + mark i a := by
    rw [val_add, route_val, route_val, count_head, List.count_append]
    ring
  obtain ⟨hn, hs, h⟩ := cover G ha hv hc hR e _ List.mem_cons_self List.mem_cons_self hu
  obtain ⟨hl,el⟩ := closed_size G (s := s) (a := a) (l := l) (by
    intro i j
    rw [h]
    exact Nat.le_add_right _ _)
  obtain ⟨hm,em⟩ := closed_size G (s := s) (a := a) (l := m) (by
    intro i j
    rw [h]
    exact Nat.le_add_left _ _)
  refine .inl ⟨a,l,m,hn,hs,hl,hm,part_double G x s a l m hn hs h,⟨fun c => ⟨el c,em c⟩,?_⟩⟩
  intro p
  simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hn
  obtain ⟨f,hf⟩ := two_alt G s a a l m hn.1.1 hn.1.2 hn.2.1 hn.2.2.1 hn.1.2
    (fun i hi hj => hn.2.2.2 i hi i hj rfl) h p
  exact coloring G hg he' _ ht f hf

omit [Fintype V] in
theorem theta_sizes {s : Finset V} {a b : V} {l m r : List V}
    (e : net G s = route a l b + route b m a + route a r b) :
    0 < l.length + m.length ∧ 0 < l.length + r.length ∧ 0 < m.length + r.length := by
  have h := (net_valid G s).2.2 a b
  rw [e, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply] at h
  have hl : l = [] → 1 ≤ route a l b a b := by
    rintro rfl
    simp [route, edge, mark]
  have hm : m = [] → 1 ≤ route b m a a b := by
    rintro rfl
    simp [route, edge, mark]
  have hr : r = [] → 1 ≤ route a r b a b := by
    rintro rfl
    simp [route, edge, mark]
  rw [← List.length_eq_zero_iff] at hl hm hr
  omega

theorem model_three (s : Finset V) (hg : G.Connected) (he' : G.edgeSet.ncard = Fintype.card V + 1)
    (ht : total G s = 2*s.card+2) (a b : V) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (da : deg G s a = 3) (db : deg G s b = 3)
    (hd : ∀ j ∈ s, j ≠ a → j ≠ b → deg G s j = 2)
    (hc : ∀ t : Finset V, Core G t → t ⊂ s → ∀ i ∈ t, deg G t i = 2) :
    Model G x s := by
  have hv (i : V) : valence (net G s) i = (if i ∈ s then 2 else 0) + mark i a + mark i b := by
    rw [net_val]
    by_cases hi : i = a
    · subst i; simp [ha, da, mark, hab]
    by_cases hj : i = b
    · subst i; simp [hb, db, mark, hi]
    by_cases hs : i ∈ s
    · simp [hs, hd i hs hi hj, mark, hi, hj]
    simp [hs, mark, hi, hj]
  have he : NoEnds (fun i => i = a ∨ i = b) (net G s) := by
    intro i hi
    rw [hv]
    by_cases h : i ∈ s <;> simp [mark, h, (not_or.mp hi).1, (not_or.mp hi).2]
  obtain ⟨l,m,r,R,hR,_,_,e⟩ := split_three (net_valid G s) a b hab
    (by rw [net_val, if_pos ha, da]) (by rw [net_val, if_pos hb, db]) he
  let w := a :: b :: (l ++ m ++ r)
  have hw : b ∈ w := List.mem_cons_of_mem _ List.mem_cons_self
  right
  refine ⟨a,b,l,m,r,?_⟩
  rcases e with e|e
  · have hu (i : V) : valence (route a l a + route b m b + route a r b) i =
        2 * w.count i + mark i a + mark i b := by
      simp only [w, val_add, route_val, count_head, List.count_append]
      ring
    obtain ⟨hn, hs, h⟩ := cover G ha hv hc hR e w List.mem_cons_self hw hu
    obtain ⟨hl,el⟩ := closed_size G (s := s) (a := a) (l := l) (by
      intro i j
      simp only [h, Pi.add_apply]; omega)
    obtain ⟨hm,em⟩ := closed_size G (s := s) (a := b) (l := m) (by
      intro i j
      simp only [h, Pi.add_apply]; omega)
    refine ⟨hn,hs,.inl ⟨hl,hm,part_frame G x s a b a b l m r hn hs h,⟨fun c => ⟨el c,em c⟩,?_⟩⟩⟩
    intro p
    classical
    let f := fun i : V => if i = b ∧ Even r.length then (1 : Fin 2) else 0
    have e₀ : Even r.length ↔ f a ≠ f b := by
      by_cases e' : Even r.length <;> simp [f,e',hab]
    obtain ⟨g,hg'⟩ := three_alt G s a b a b l m r hn h f (.inl rfl) (.inr rfl)
      (by simp [p.1]) (by simp [p.2]) e₀
    exact coloring G hg he' _ ht g hg'
  have hu (i : V) : valence (route a l b + route b m a + route a r b) i =
      2 * w.count i + mark i a + mark i b := by
    simp only [w, val_add, route_val, count_head, List.count_append]
    ring
  obtain ⟨hn,hs,h⟩ := cover G ha hv hc hR e w List.mem_cons_self hw hu
  refine ⟨hn,hs,.inr ⟨part_frame G x s a b b a l m r hn hs h, ?_, theta_sizes G h⟩⟩
  constructor
  · rintro ⟨c⟩
    have hl := route_colors G (s := s) (a := a) (b := b) (l := l) c (by
      intro i j; simp only [h, Pi.add_apply]; omega)
    have hm := route_colors G (s := s) (a := b) (b := a) (l := m) c (by
      intro i j; simp only [h, Pi.add_apply]; omega)
    have hr := route_colors G (s := s) (a := a) (b := b) (l := r) c (by
      intro i j; simp only [h, Pi.add_apply]; omega)
    exact ⟨hl.trans (ne_comm.trans hm.symm), hl.trans hr.symm⟩
  intro p
  classical
  let f := fun i : V => if i = b ∧ Even l.length then (1 : Fin 2) else 0
  have e₀ : Even l.length ↔ f a ≠ f b := by
    by_cases e' : Even l.length <;> simp [f,e',hab]
  obtain ⟨g,hg'⟩ := three_alt G s a b b a l m r hn h f (.inr rfl) (.inl rfl) e₀
    (p.1.symm.trans (e₀.trans ne_comm)) (p.2.symm.trans e₀)
  exact coloring G hg he' _ ht g hg'

theorem ring_piece (s : Finset V) (N : Net V) (hN : Valid N) (R : Net V) (hR : Valid R)
    (e : net G s = N + R)
    (hv : ∀ i ∈ s, deg G s i = 2) (h : ∀ i, valence N i = 0 ∨ valence N i = 2)
    (a : V) (ha : 0 < valence N a) :
    ∃ (l : List V) (M : Net V), Valid M ∧ N = route a l a + M ∧
      (∀ i, valence M i = 0 ∨ valence M i = 2) ∧
      (a::l).Nodup ∧ 2 ≤ l.length ∧ (G.Colorable 2 → Odd l.length) ∧
      Tint G s True (fun i => if i ∈ (a::l) then 0 else 1) := by
  have he : NoEnds (fun i => i = a) N := by
    intro i _
    rcases h i with e'|e' <;> rw [e'] <;> decide
  obtain ⟨b,l,M,eb,_,hM,_,eq,_⟩ := take_leg _ hN he a rfl ha
  subst b
  have hle (i j : V) : route a l a i j ≤ net G s i j := by
    simp only [e,eq,Pi.add_apply]; omega
  obtain ⟨hl,hp⟩ := closed_size G hle
  let w := a::l
  have u (i : V) : valence (route a l a) i = 2*w.count i := by
    rw [route_val, show w = a::l from rfl, count_head]
    ring
  have bal (i : V) : 2*w.count i + valence M i + valence R i = if i ∈ s then 2 else 0 := by
    have k := net_val G s i
    rw [e, eq, val_add, val_add, u] at k
    by_cases hi : i ∈ s
    · simpa only [if_pos hi,hv i hi] using k
    simpa only [if_neg hi] using k
  have z (i j : V) (hi : i ∈ w) (hj : j ∉ w) : net G s i j = 0 := by
    have h₀ := bal i
    have h₁ := List.count_pos_iff.mpr hi
    have h₂ := val_ge R i j
    have h₃ := val_ge M i j
    have h₄ := val_ge (route a l a) j i
    rw [u, List.count_eq_zero_of_not_mem hj] at h₄
    have h₅ := hM.2.1 i j
    have h₆ := hR.2.1 i j
    rw [(net_valid G s).2.1, e, eq, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    split at h₀ <;> omega
  refine ⟨l,M,hM,eq,?_,?_,hl,hp,?_⟩
  · intro i
    have t := h i
    rw [eq,val_add,u] at t
    omega
  · apply List.nodup_iff_count_le_one.mpr
    intro i
    have := bal i
    change w.count i ≤ 1
    split at this <;> omega
  intro i hi j hj adj
  have v : net G s i j = 1 := if_pos ⟨hi,hj,adj⟩
  have v' : net G s j i = 1 := if_pos ⟨hj,hi,adj.symm⟩
  change ((if i ∈ w then 0 else 1 : Fin 2) = (if j ∈ w then 0 else 1) ↔ True)
  split_ifs with p q r
  · simp
  · exact (one_ne_zero (v.symm.trans (z i j p q))).elim
  · exact (one_ne_zero (v'.symm.trans (z j i r p))).elim
  simp

def RegularValue (b : Prop) (j : ℕ) (y : ℝ) : Prop :=
  (j = 0 ∧ y = 1) ∨
  (∃ k, j = k+1 ∧ 2 ≤ k ∧ (b → Odd k) ∧ y = ‖cycleVal x k‖) ∨
  (∃ k l, j = k+l+2 ∧ 2 ≤ k ∧ 2 ≤ l ∧ (b ↔ Odd k ∧ Odd l) ∧
    y = ‖cycleVal x k‖ * ‖cycleVal x l‖)

theorem regular_value (hx : 0 < x) (hg : G.Connected) (he : G.edgeSet.ncard = Fintype.card V + 1)
    (s : Finset V) (hv : ∀ i ∈ s, deg G s i = 2) :
    RegularValue x (G.Colorable 2) s.card ‖(part G x s).det‖ := by
  by_cases h : s.Nonempty
  swap
  · have emp : s = ∅ := not_nonempty_iff_eq_empty.mp h
    have h₁ : part G x s = 1 := by ext; simp [part, emp, Matrix.one_apply]
    exact .inl ⟨by simp [emp], by simp [h₁]⟩
  obtain ⟨a,ha⟩ := h
  have v (i : V) : valence (net G s) i = if i ∈ s then 2 else 0 := by
    rw [net_val]
    split <;> first | apply hv; assumption | rfl
  have h₀ : Valid (0 : Net V) := by simp [Valid]
  obtain ⟨l,M,hM,e,hm,nd,hl,hp,hf⟩ := ring_piece G s _ (net_valid G s) 0 h₀
    (add_zero _).symm hv (by intro i; rw [v]; split <;> simp) a (by rw [v, if_pos ha]; decide)
  have bal (i : V) : 2*(a::l).count i + valence M i = if i ∈ s then 2 else 0 := by
    have t := v i
    rw [e,val_add,route_val] at t
    rw [count_head]; omega
  right
  by_cases h₁ : ∀ i, valence M i = 0
  · have hs : (a::l).toFinset = s := by
      ext i
      rw [List.mem_toFinset, ← List.count_pos_iff]
      have t := bal i
      rw [h₁] at t
      split at t <;> rename_i hi <;> simp only [hi,iff_true,iff_false] <;> omega
    have matEq : part G x s = 1 + loop x a l := by
      ext i j
      have z : M i j = 0 := Nat.eq_zero_of_le_zero ((val_ge M i j).trans_eq (h₁ i))
      rw [part_net, e, ← tally _ nd s hs i]
      simp only [loop, Matrix.add_apply, node_mark, wire_net, count_head,
        Pi.add_apply, z, add_zero, Nat.cast_add]
      ring
    exact .inl ⟨l.length, by rw [← hs,List.toFinset_card_of_nodup nd,List.length_cons],hl,hp,
      by rw [matEq, det_loop x hx _ _ nd]⟩
  push Not at h₁
  obtain ⟨b,hb⟩ := h₁
  have hb' := bal b
  have hbs : b ∈ s := by split at hb' <;> first | assumption | omega
  have bn : b ∉ a::l := by
    rw [← List.count_pos_iff, not_lt]
    split at hb' <;> omega
  have ok : Valid (route a l a) := by
    have symm (i j : V) := (net_valid G s).2.1 i j
    have sm (i j : V) := hM.2.1 i j
    have le (i j : V) := (net_valid G s).2.2 i j
    have zz (i : V) := (net_valid G s).1 i
    simp only [e,Pi.add_apply] at symm le zz
    exact ⟨fun i => by have := zz i; omega,fun i j => by
      have := symm i j; have := sm i j; omega, fun i j => by have := le i j; omega⟩
  obtain ⟨m,R,hR,e',_,nd',hl',hp',hg'⟩ := ring_piece G s M hM _ ok (e.trans (add_comm _ _))
    hv hm b (by omega)
  have ht : total G s = 2*s.card := by
    rw [total, sum_congr (s₂ := s) (g := fun _ => 2) rfl hv]
    simp [mul_comm]
  obtain ⟨p,c⟩ := two_groups G hg he s ht _ hf a ha b hbs (by simp [bn])
  have sum (i : V) :
      2*(a::l).count i + 2*(b::m).count i + valence R i = if i ∈ s then 2 else 0 := by
    have t := bal i
    rw [e',val_add,route_val] at t
    rw [count_head i b]; omega
  have z (i : V) : valence R i = 0 := by
    by_contra hz
    have t := sum i
    have hi : i ∈ s := by split at t <;> first | assumption | omega
    rw [if_pos hi] at t
    have hn : i ∉ a::l := by rw [← List.count_pos_iff]; omega
    have hn' : i ∉ b::m := by rw [← List.count_pos_iff]; omega
    have := p _ hg' i hi b hbs (by simp [hn,bn])
    simp [hn'] at this
  let w := a::b::(l++m)
  have wc (i : V) : 2*w.count i = if i ∈ s then 2 else 0 := by
    have t := sum i
    rw [z,count_head,count_head] at t
    simp only [w,count_head,List.count_append]
    omega
  have hw : w.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro i; have := wc i; split at this <;> omega
  have hs : w.toFinset = s := by
    ext i
    rw [List.mem_toFinset, ← List.count_pos_iff]
    have t := wc i
    split at t <;> rename_i hi <;> simp only [hi,iff_true,iff_false] <;> omega
  have eq : net G s = route a l a + route b m b := by
    funext i j
    have zr : R i j = 0 := Nat.eq_zero_of_le_zero ((val_ge R i j).trans_eq (z i))
    simp only [e,e',Pi.add_apply,zr,add_zero]
  have matEq : part G x s = 1 + loop x a l + loop x b m := by
    ext i j
    rw [part_net, eq, ← tally _ hw s hs i]
    simp only [w,loop, Matrix.add_apply, node_mark, wire_net, count_head, List.count_append,
      Pi.add_apply, Nat.cast_add]
    ring
  refine .inr ⟨l.length,m.length,?_,hl,hl',⟨fun h' => ⟨hp h',hp' h'⟩,?_⟩,
    by rw [matEq,det_disjoint x hx a b l m hw,norm_mul]⟩
  · rw [← hs,List.toFinset_card_of_nodup hw]
    simp [w]
  intro hc
  simp only [w,List.nodup_cons,List.nodup_append,List.mem_cons,List.mem_append,not_or] at hw
  obtain ⟨f,ef⟩ := two_alt G s a b l m (by tauto) (by tauto) (by tauto) (by tauto)
    (by tauto) (by grind) eq hc
  exact c f ef

end Trails

theorem model_of_maximal (hg : G.Connected) (he : G.edgeSet.ncard = Fintype.card V + 1)
    (s : Finset V) (hs : Core G s) (h : total G s = 2*s.card+2) : Model G x s := by
  have hh : ∀ t : Finset V, Core G t → t ⊂ s → ∀ i ∈ t, deg G t i = 2 :=
    fun t => proper_regular G hg he s t hs
  rcases branch_degrees G s hs h with ⟨a,ha,da,hd⟩ | ⟨a,ha,b,hb,hab,da,db,hd⟩
  · exact model_four G x s hg he h a ha da hd hh
  exact model_three G x s hg he h a b ha hb hab da db hd hh

theorem loops_all (hx : 0 < x) (hn : 14 ≤ n) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hc : Even n ∨ H.Colorable 2) (hi : IsEmpty (H ≃g P n))
    (a b : Fin n) (l m r : List (Fin n)) (nd : (a :: b :: (l ++ m ++ r)).Nodup)
    (hs : (a :: b :: (l ++ m ++ r)).toFinset = univ)
    (hl : 2 ≤ l.length) (hm : 2 ≤ m.length)
    (h : part H x univ = frame x a b a b l m r)
    (hp : H.Colorable 2 → Odd l.length ∧ Odd m.length) :
    ‖(part H x univ).det‖ < goalVal x (n-14) := by
  have hcard := congrArg Finset.card hs
  rw [List.toFinset_card_of_nodup nd, card_univ, Fintype.card_fin] at hcard
  simp only [List.length_cons, List.length_append] at hcard
  by_cases he : Odd l.length ∧ Odd m.length
  · rw [full] at h
    exact even_loops_strict x hx hn H hi a b l m r nd h hl hm he.1 he.2 hcard
  have ho : Even l.length ∨ Even m.length := by
    rw [not_and_or] at he
    simpa [Nat.not_odd_iff_even] using he
  rw [h]
  exact odd_loops_strict x hx hn (hc.resolve_right (fun e => he (hp e))) a b l m r nd hl hm ho hcard

section Figure

theorem figure_det (hx : 0 < x) (a : V) (l m : List V) (hn : (a :: (l ++ m)).Nodup) :
    (1 + loop x a l + wire x a m a).det =
      cycleVal x l.length * fib x m.length + cycleVal x m.length * fib x l.length -
        x * (fib x l.length : ℂ) * fib x m.length := by
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hn
  obtain ⟨⟨ha,hb⟩,hl,hm,hd⟩ := hn
  have hf : ∀ i ∈ m, Free (1 + loop x a l) i := by
    intro i hi
    have ia : i ≠ a := by rintro rfl; exact hb hi
    have il : i ∉ l := fun h => hd i h i hi rfl
    rw [loop, ← add_assoc]
    exact ((free_one i).add_node ia _).add_wire x ia ia il
  rw [det_wire x hx _ a a m hm hf hb hb, link_loop, loop, ← add_assoc,
    add_right_comm _ (wire x a l a), add_assoc 1, merge_nodes]
  rw [det_wire x hx _ a a l hl _ ha ha, link_loop, add_assoc 1, merge_nodes,
    det_one_node, cycleVal, cycleVal, rim, rim]
  · ring
  intro i hi
  have ia : i ≠ a := by rintro rfl; exact ha hi
  exact (free_one i).add_node ia _

def delta (v : Pair) : Pair := (v.2, v.1 - x * v.2)

theorem figure_transfer (p r : Pair) (k : ℕ) :
    innerP (extend x p (k+1)) (delta x r) = innerP (extend x p k) r := by
  rw [extend]
  simp only [step, innerP, delta]
  ring

theorem figure_flip (p r : Pair) :
    innerP p (delta x r) = innerP r (delta x p) := by
  unfold innerP delta
  ring

theorem delta_weak {p : Pair} (hp : Good x p) (h : x*p.2 < p.1)
    (he : x*p.2 ≤ (x^2+2)*(p.1-x*p.2)) : Weak x (delta x p) :=
  ⟨hp.2.1, sub_pos.mpr h, he⟩

theorem square_weak (hx : 0 < x) : Weak x (delta x (square x)) := by
  apply delta_weak x (square_good x hx)
  · simp only [square]
    nlinarith
  simp only [square]
  nlinarith [sq_pos_of_pos hx]

theorem cap_weak (hx : 0 < x) (k : ℕ) (hk : Even k) : Weak x (delta x (cap x k)) := by
  have h₀ := fib_pos x hx (k+4)
  have h₁ := fib_pos x hx (k+2)
  have h₂ : fib x (k+6) = x * fib x (k+5) + fib x (k+4) := fib_step x (k+5)
  have h₃ : fib x (k+5) = x * fib x (k+4) + fib x (k+3) := fib_step x (k+4)
  have h₄ : fib x (k+4) = x * fib x (k+3) + fib x (k+2) := fib_step x (k+3)
  apply delta_weak x (cap_good x hx k hk)
  · simp only [cap, h₂]
    linarith
  simp only [cap, h₂]
  have h₅ : 0 < (x^2+3)*fib x (k+4) + fib x (k+2) + 2*(x^2+2) := by positivity
  linear_combination x * h₃ - h₄ + h₅.le

theorem square_shift_long (hx : 0 < x) (k : ℕ) (hk : Even k) (h : 3 ≤ k) :
    innerP (cap x k) (delta x (square x)) < big x (k-3) := by
  refine (gain_even x hx (square_weak x hx) k hk).1.trans_lt ?_
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  rw [Nat.add_comm 1, figure_transfer]
  rw [show d+1-3 = 0+d-2 by omega]
  exact four_long x hx 0 Even.zero d (by omega)

theorem long_shift_long (hx : 0 < x) (k j : ℕ) (hk : Even k) (hj : Even j)
    (h₁ : 0 < k) :
    innerP (cap x k) (delta x (cap x j)) < big x (k+j-1) := by
  obtain ⟨h₂,h₃⟩ := gain_even x hx (cap_weak x hx j hj) k hk
  refine (h₂.lt_of_ne fun e => h₁.ne' (h₃ e)).trans_le ?_
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h₁
  rw [Nat.add_comm 1, figure_transfer, inner_turn, big,
    show d+1+j-1 = j+d by omega]
  exact (shift_cap x hx (cap_good x hx 0 Even.zero) j hj d).1

def joined (k j : ℕ) : ℂ :=
  cycleVal x k * fib x j + cycleVal x j * fib x k - x * (fib x k : ℂ) * fib x j

theorem joined_comm (k j : ℕ) : joined x k j = joined x j k := by
  unfold joined
  ring

theorem joined_le (hx : 0 < x) (k j : ℕ) (p z : Pair)
    (hp : ‖cycleVal x k‖ ≤ p.1) (h₁ : p.2 = fib x k)
    (hz : ‖cycleVal x j - x * (fib x j : ℂ)‖ ≤ z.1 - x * z.2)
    (h₂ : z.2 = fib x j) :
    ‖joined x k j‖ ≤ innerP p (delta x z) := by
  have e : joined x k j =
      cycleVal x k * fib x j + (cycleVal x j - x * (fib x j : ℂ)) * fib x k := by
    unfold joined
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (fib_pos x hx j), abs_of_pos (fib_pos x hx k)]
  simp only [innerP, delta, h₁, h₂]
  rw [h₂] at hz
  rw [mul_comm _ (fib x k)]
  exact add_le_add (mul_le_mul_of_nonneg_right hp (fib_pos x hx _).le)
    (mul_le_mul_of_nonneg_left hz (fib_pos x hx _).le)

theorem delta_cap (hx : 0 < x) (k : ℕ) :
    ‖cycleVal x (k+5) - x * (fib x (k+5) : ℂ)‖ ≤ (cap x k).1 - x * (cap x k).2 := by
  have h : cycleVal x (k+5) - x * (fib x (k+5) : ℂ) =
      (fib x (k+4) : ℂ) + fib x (k+4) + 2 * (I * (-I)^(k+5)) := by
    rw [cycle_eq x hx, fib_step, prev]
    push_cast
    ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [← ofReal_add, norm_real, Real.norm_eq_abs, abs_of_pos (add_pos (fib_pos x hx _) (fib_pos x hx _)),
    show ‖(2 : ℂ) * (I * (-I)^(k+5))‖ = 2 by simp]
  simp only [cap]
  have e : fib x (k+6) = x * fib x (k+5) + fib x (k+4) := fib_step x (k+5)
  linarith

theorem delta_sq (hx : 0 < x) :
    ‖cycleVal x 3 - x * (fib x 3 : ℂ)‖ ≤ (square x).1 - x * (square x).2 := by
  have e : I * (-I)^3 = -1 := by rw [pow_succ, neg_sq, I_sq]; simp
  have h : cycleVal x 3 - x * (fib x 3 : ℂ) = ((2*x^2 : ℝ) : ℂ) := by
    rw [cycle_eq x hx, e]
    norm_num [fib,prev]
    ring
  rw [h, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp only [square]
  exact le_of_eq (by ring)

theorem odd_index (k : ℕ) (hl : 2 ≤ k) (ho : Odd k) :
    k = 3 ∨ ∃ i, Even i ∧ k = i+5 := by
  obtain ⟨w, hw⟩ := ho
  by_cases e : k = 3
  · exact .inl e
  exact .inr ⟨w - 2 + (w - 2), ⟨w - 2,rfl⟩, by omega⟩

theorem even_figure (hx : 0 < x) (k j : ℕ) (hl : 2 ≤ k) (hm : 2 ≤ j)
    (ho : Odd k) (ho' : Odd j) (h : 11 ≤ k+j) :
    ‖joined x k j‖ < big x (k+j-11) := by
  rcases odd_index k hl ho with rfl|⟨u,hu,rfl⟩ <;>
    rcases odd_index j hm ho' with rfl|⟨v,hv,rfl⟩
  · omega
  · rw [joined_comm, show 3+(v+5)-11 = v-3 by omega]
    exact (joined_le x hx _ _ _ _ (cycle_le x hx v) rfl (delta_sq x hx)
      (by norm_num [square, fib]; ring)).trans_lt (square_shift_long x hx v hv (by omega))
  · rw [show u+5+3-11 = u-3 by omega]
    exact (joined_le x hx _ _ _ _ (cycle_le x hx u) rfl (delta_sq x hx)
      (by norm_num [square, fib]; ring)).trans_lt (square_shift_long x hx u hu (by omega))
  refine (joined_le x hx _ _ _ _ (cycle_le x hx u) rfl (delta_cap x hx v) rfl).trans_lt ?_
  by_cases h₁ : 0 < u
  · rw [show u+5+(v+5)-11 = u+v-1 by omega]
    exact long_shift_long x hx u v hu hv h₁
  rw [figure_flip, show u+5+(v+5)-11 = v+u-1 by omega]
  exact long_shift_long x hx v u hv hu (by omega)

private theorem mix_ineq {u z y : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hz : z ≤ (1+u^3)^2) (hy : z+(1+u)*y ≤ 2*(1+u^3)) :
    (1+u^3) * y + (z - (1-u)*y) * ((1+u^3)/(1+u)) < alpha u := by
  have h : (1+u^3) * y + (z - (1-u)*y) * ((1+u^3)/(1+u)) ≤
      (1+u^3)/(1+u) * ((1+u^3)^2 + 2*u/(1+u)*(1-u^6)) := by
    have h1 := sub_nonneg.mpr hu'.le
    field_simp
    linear_combination (1-u)*hz + 2*u*hy
  refine h.trans_lt ?_
  unfold alpha
  field_simp
  have hp : 0 < u^2 * (1+u^3) * (u^4+u^3+4*u^2+u+1) := by positivity
  linarith only [hp]

variable (q : ℝ) (hq : 0 < q) (hq' : q < 1) (he : x * q = 1 - q^2)

def modC (k : ℕ) : ℝ := q^(k+1) * ‖cycleVal x k - x * (fib x k : ℂ)‖ +
  (1-q^2) * delN x q k

include hq hq' he in
theorem modC_bound (hx : 0 < x) (k : ℕ) (hl : 2 ≤ k) (ho : Odd k) :
    modC x q k ≤ (1+(q^2)^3)^2 ∧
      modC x q k + (1+q^2)*delN x q k ≤ 2*(1+(q^2)^3) := by
  have f : modC x q k = q^(k+1) *
      (‖cycleVal x k - x * (fib x k : ℂ)‖ + x * fib x k) := by
    unfold modC delN
    rw [← he]
    ring
  rcases odd_index k hl ho with rfl|⟨i,_,rfl⟩
  · have le : modC x q 3 ≤ cycN x q 3 := by
      rw [f, cycN, square_val x hx]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have v := delta_sq x hx
      rw [show fib x 3 = (square x).2 by norm_num [square, fib]; ring] at v ⊢
      linarith
    obtain ⟨h₁,h₂⟩ := all_bounds x q hq hq' he hx 3 hl
    exact ⟨le.trans h₁, by linarith⟩
  have hl' : 6 ≤ i+5+1 := by omega
  have h₁ := pow_le_pow_of_le_one hq.le hq'.le hl'
  have h₂ : (q^2)^(i+5+1) ≤ (q^2)^6 :=
    pow_le_pow_of_le_one (by positivity) (by nlinarith) hl'
  have h₃ := fib_scaled x q he (i+5)
  have e : Even (i+5+1) := ho.add_odd (by decide)
  rw [e.neg_pow] at h₃
  have h₄ : modC x q (i+5) ≤ 1 + (q^2)^(i+5+1) + 2*q^(i+5+1) := by
    have eq := lucas_scaled x q he (i+5)
    rw [e.neg_pow, prev] at eq
    rw [f, ← eq, mul_comm (2 : ℝ), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have v := delta_cap x hx i
    simp only [cap] at v
    linarith
  unfold delN
  constructor <;> linarith

include hq hq' he in
theorem mix_bound (hx : 0 < x) (k j : ℕ) (hl : 2 ≤ k) (hm : 2 ≤ j)
    (ho : Even k) (ho' : Odd j) :
    ‖joined x k j‖ < alpha (q^2) * (q⁻¹)^(k+j+1) := by
  obtain ⟨h₁,h₂⟩ := odd_bounds x q hq hq' he hx k ho hl
  obtain ⟨h₃,h₄⟩ := modC_bound x q hq hq' he hx j hm ho'
  have h₅ := mix_ineq (by positivity) (show q^2 < 1 by nlinarith) h₃ h₄
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
  refine lt_of_le_of_lt ?_ h₅
  have e : joined x k j =
      cycleVal x k * fib x j + (cycleVal x j - x * (fib x j : ℂ)) * fib x k := by
    unfold joined
    ring
  have f : modC x q j - (1-q^2)*delN x q j =
      q^(j+1) * ‖cycleVal x j - x * (fib x j : ℂ)‖ := by unfold modC; ring
  rw [f, e]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (fib_pos x hx j), abs_of_pos (fib_pos x hx k)]
  have e₁ : 0 ≤ delN x q j := mul_nonneg (by positivity) (fib_pos x hx _).le
  have e₂ : 0 ≤ q^(j+1) * ‖cycleVal x j - x * (fib x j : ℂ)‖ := by positivity
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_right h₁ e₁)
    (mul_le_mul_of_nonneg_left h₂ e₂))
  unfold cycN delN
  ring

theorem mix_strict (hx : 0 < x) (k j : ℕ) (hl : 2 ≤ k) (hm : 2 ≤ j)
    (ho : Even k) (ho' : Odd j) (h : 14 ≤ k+j+1) (hn : Even (k+j+1)) :
    ‖joined x k j‖ < goalVal x (k+j+1-14) := by
  obtain ⟨u,hu,hu',hh⟩ := exists_scale x hx
  have hr : (u⁻¹)^2 = x * u⁻¹ + 1 := by field_simp; linarith
  have hle := goal_even x u⁻¹ (by positivity) hr h hn
  rw [lead_alpha x u hu hh hx] at hle
  exact (mix_bound x u hu hu' hh hx k j hl hm ho ho').trans_le hle

theorem figure_strict (hx : 0 < x) (hn : 14 ≤ n)
    (a : V) (l m : List V) (hd : (a :: (l ++ m)).Nodup)
    (hl : 2 ≤ l.length) (hm : 2 ≤ m.length)
    (hs : l.length + m.length + 1 = n)
    (hc : Even n ∨ (Odd l.length ∧ Odd m.length)) :
    ‖(1 + loop x a l + wire x a m a).det‖ < goalVal x (n-14) := by
  rw [figure_det x hx a l m hd]
  change ‖joined x l.length m.length‖ < _
  by_cases h : Odd l.length ∧ Odd m.length
  · rw [show n-14 = l.length+m.length-13 by omega]
    have e := even_figure x hx _ _ hl hm h.1 h.2 (by omega)
    rwa [show l.length+m.length-11 = l.length+m.length-13+2 by omega, big_eq] at e
  have he := hc.resolve_right h
  rw [← hs] at hn he ⊢
  by_cases h₁ : Even l.length
  · have h₂ : Odd m.length := by
      obtain ⟨u,hu⟩ := h₁
      obtain ⟨v,hv⟩ := he
      exact ⟨v-u-1,by omega⟩
    exact mix_strict x hx _ _ hl hm h₁ h₂ hn he
  have h₁' := Nat.not_even_iff_odd.mp h₁
  have h₂ : Even m.length := Classical.byContradiction fun e => h ⟨h₁',Nat.not_even_iff_odd.mp e⟩
  rw [joined_comm, Nat.add_comm l.length m.length]
  rw [Nat.add_comm l.length m.length] at hn he
  exact mix_strict x hx _ _ hm hl h₂ h₁' hn he

end Figure

section ThreePaths

variable (q : ℝ) (hq : 0 < q) (hq' : q < 1) (he : x*q = 1 - q^2)

def zed (k : ℕ) : ℂ := (-I * q)^(k+1)

include he in
theorem zed_sq (k : ℕ) :
    (1 + (q : ℂ)^2) * (delN x q k : ℂ) = 1 - zed q k ^ 2 := by
  have e : zed q k ^ 2 = (-(q : ℂ)^2)^(k+1) := by
    rw [zed, ← pow_mul, mul_comm _ 2, pow_mul, mul_pow, neg_sq, I_sq, neg_one_mul]
  rw [e]
  exact_mod_cast fib_scaled x q he k

include he in
theorem del_prev (k : ℕ) : q^(k+1) * prev x k = 1 - delN x q k := by
  cases k with
  | zero => simp [delN, prev, fib]
  | succ k =>
    rw [prev, delN]
    apply mul_left_cancel₀ (show (1 + q^2 : ℝ) ≠ 0 by positivity)
    linear_combination q^2 * fib_scaled x q he k + fib_scaled x q he (k+1)

include hq he in
theorem zed_parts (hx : 0 < x) (k : ℕ) :
    (1 - zed q k) * (q * diagD x k - q * offD x k) = (q : ℂ)^2 + zed q k ∧
    (1 + zed q k) * (q * diagD x k + q * offD x k) = (q : ℂ)^2 - zed q k := by
  have h : (fib x k : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
  have hd : (delN x q k : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (pow_pos hq k) (fib_pos x hx k)).ne'
  have d : (delN x q k : ℂ) * (q * diagD x k) = 1 - (delN x q k : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, ← del_prev x q he, delN, diagD]
    push_cast
    field_simp
    ring
  have w : (delN x q k : ℂ) * (q * offD x k) = -zed q k := by
    rw [delN, offD, zed, mul_pow, pow_succ, pow_succ]
    push_cast
    field_simp
  have t := zed_sq x q he k
  constructor
  · apply mul_left_cancel₀ hd
    linear_combination (1 - zed q k)*(d-w) - t
  apply mul_left_cancel₀ hd
  linear_combination (1 + zed q k)*(d+w) - t

def thetaLin (u a b c : ℂ) :=
  1 + 2*u - (a*b + b*c + a*c) - u*(a+b+c) + (2+u)*a*b*c

private theorem lin_factor (u a b c A B C : ℂ) (ha : (1-a)*A = u+a)
    (hb : (1-b)*B = u+b) (hc : (1-c)*C = u+c) :
    (1-a)*(1-b)*(1-c)*(1-u + A+B+C) = thetaLin u a b c := by
  unfold thetaLin
  linear_combination (1-b)*(1-c)*ha + (1-a)*(1-c)*hb + (1-a)*(1-b)*hc

def thetaP (u a b c : ℂ) := thetaLin u a b c * thetaLin u (-a) (-b) (-c)

private theorem factor_order (u a b c p s t y w : ℂ)
    (ha : (1+u)*p = 1 - a^2) (hb : (1+u)*s = 1-b^2) (hc : (1+u)*t = 1-c^2) :
    (1+u)^3*(p*s*t)*(y^2-w^2) =
      ((1-a)*(1-b)*(1-c)*(y-w))*((1+a)*(1+b)*(1+c)*(y+w)) := by
  rw [show (1+u)^3*(p*s*t) = ((1+u)*p)*((1+u)*s)*((1+u)*t) by ring,
    ha,hb,hc]
  ring

include hq he in
theorem theta_formula (hx : 0 < x) (a b : V) (l m r : List V)
    (nd : (a :: b :: (l ++ m ++ r)).Nodup) :
    (1+(q : ℂ)^2)^3 * (q : ℂ)^(l.length+m.length+r.length+2) *
      (frame x a b b a l m r).det =
      thetaP (q^2) (zed q l.length) (zed q m.length) (zed q r.length) := by
  have h (k : ℕ) :
      (1 - -zed q k) * (q * diagD x k + q * offD x k) = (q : ℂ)^2 + -zed q k := by
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    exact (zed_parts x q hq he hx k).2
  have e : (1 : ℂ) - q^2 = x * (q : ℂ) := by exact_mod_cast he.symm
  rw [det_theta x hx a b l m r nd]
  let D := (x : ℂ) + diagD x l.length + diagD x m.length + diagD x r.length
  let W := offD x l.length + offD x m.length + offD x r.length
  have eq := factor_order _ _ _ _ _ _ _ (q * D) (q * W)
    (zed_sq x q he l.length) (zed_sq x q he m.length) (zed_sq x q he r.length)
  refine Eq.trans ?_ (eq.trans ?_)
  · unfold delN D W
    push_cast
    ring
  rw [thetaP, ← lin_factor _ _ _ _ _ _ _ (zed_parts x q hq he hx l.length).1
    (zed_parts x q hq he hx m.length).1 (zed_parts x q hq he hx r.length).1,
    ← lin_factor _ _ _ _ _ _ _ (h l.length) (h m.length) (h r.length), e]
  simp only [sub_neg_eq_add]
  congr 2 <;> unfold D W <;> ring

def gain6 (u : ℝ) := (1+u^3)*(1+2*u+u^3)

theorem theta_major (u a b c : ℂ) :
    ‖thetaP u a b c‖ ≤ ‖1+2*u-a*b-c*(a+b)‖^2 + ‖u*(a+b)+c*(u-(2+u)*a*b)‖^2 := by
  have eq : thetaP u a b c = (1+2*u-a*b-c*(a+b))^2 - (u*(a+b)+c*(u-(2+u)*a*b))^2 := by
    unfold thetaP thetaLin
    ring
  rw [eq, ← norm_pow, ← norm_pow]
  exact norm_sub_le _ _

def cross (u p s v : ℝ) : ℝ :=
  (1+2*u-p)^2 + (u^2+v)*s^2 + v*(u-(2+u)*p)^2

theorem theta_mixed₁ (u a b c : ℝ) :
    ‖thetaP u (a*I) (b*I) c‖ ≤ cross u (-(a*b)) (a+b) (c^2) := by
  refine (theta_major _ _ _ _).trans (le_of_eq ?_)
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, one_re, one_im,
    ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat, mul_zero, zero_mul, mul_one, zero_add,
    add_zero, sub_zero, zero_sub, cross]
  ring

theorem theta_mixed₂ (u a b c : ℝ) :
    ‖thetaP u a b (c*I)‖ ≤ cross u (a*b) (a+b) (c^2) := by
  refine (theta_major _ _ _ _).trans (le_of_eq ?_)
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, one_re, one_im,
    ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat, mul_zero, zero_mul, mul_one, zero_add,
    add_zero, sub_zero, zero_sub, cross]
  ring

private theorem cross_bound {u p s v A B C : ℝ} (hu : 0 < u)
    (ha : 0 ≤ A) (hv : 0 ≤ v) (hp : |p| ≤ A) (hs : s^2 ≤ B) (hc : v ≤ C) :
    cross u p s v ≤ (1+2*u+A)^2 + (u^2+C)*B + C*(u+(2+u)*A)^2 := by
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  unfold cross
  have h₁ : (1+2*u-p)^2 ≤ (1+2*u+A)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (show 0 < 1+2*u+A by positivity), abs_le]
    constructor <;> linarith
  have h₂ : (u-(2+u)*p)^2 ≤ (u+(2+u)*A)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (show 0 < u+(2+u)*A by positivity), abs_le]
    constructor <;> nlinarith
  exact add_le_add (add_le_add h₁ (mul_le_mul (by linarith) hs (sq_nonneg _) (by linarith [sq_nonneg u])))
    (mul_le_mul hc h₂ (sq_nonneg _) (hv.trans hc))

private theorem mixed_odd {u p s v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hp : |p| ≤ u^3) (hs : s^2 ≤ u*(1+u^2)^2) (hc : v ≤ u^2) :
    cross u p s v < gain6 u ^ 2 := by
  refine (cross_bound hu (by positivity) hv hp hs hc).trans_lt ?_
  unfold gain6
  have h : 0 < u^12 + 3*u^10 + 8*u^7 + u^6 + 4*u^5 + 7*u^4 := by positivity
  linarith only [h]

private theorem mixed_even {u p s v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hp : |p| ≤ u^3) (hs : s^2 ≤ (u+u^2)^2) (hc : v ≤ u) :
    cross u p s v < gain6 u ^ 2 := by
  refine (cross_bound hu (by positivity) hv hp hs hc).trans_lt ?_
  unfold gain6
  have h : 0 < u^12+4*u^10+3*u^9+8*u^7+2*u^6+u^5+5*u^4 := by positivity
  linarith only [h]

private theorem mixed_square {u s v : ℝ} (hu : 0 < u)
    (hs : s^2 ≤ u*(1+u)^2) (hc : v ≤ u) :
    cross u (u^2) s v < gain6 u ^ 2 := by
  unfold cross gain6
  have h₁ := mul_le_mul (add_le_add_right hc (u^2)) hs (sq_nonneg s) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg (u-(2+u)*u^2))
  have h : 0 < u^12 + 4*u^10 + 4*u^9 + 4*u^8 + 11*u^7 + 2*u^6 + 5*u^5 +
      12*u^4 + 4*u^3 + u^2 := by positivity
  linarith only [h,h₁,h₂]

include hq hq' in
theorem pow_spread (i j a b : ℕ) (h₁ : a ≤ i) (h₂ : a ≤ j) (h₃ : a+b ≤ i+j) :
    q^i + q^j ≤ q^a + q^b := by
  have h := pow_le_pow_of_le_one hq.le hq'.le h₃
  rw [pow_add, pow_add] at h
  have hp := mul_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hq.le hq'.le h₁))
    (sub_nonneg.mpr (pow_le_pow_of_le_one hq.le hq'.le h₂))
  apply le_of_mul_le_mul_left _ (show 0 < q^a by positivity)
  linarith

include hq in
theorem zed_abs (k : ℕ) : ‖zed q k‖ = q^(k+1) := by
  rw [zed, norm_pow, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hq]

theorem zed_prod (i j : ℕ) (h : i+j = 2) : zed q i * zed q j = (q : ℂ)^4 := by
  rw [zed, zed, ← pow_add, show i+1+(j+1) = 2*2 by omega, pow_mul, mul_pow,
    neg_sq, I_sq]
  ring

include hq in
theorem zed_imag (k : ℕ) (hk : Even k) :
    ∃ a : ℝ, zed q k = a*I ∧ |a| = q^(k+1) := by
  obtain ⟨w, hw⟩ := hk
  let a := (-(q^2))^w * (-q)
  have h : zed q k = a*I := by
    rw [zed, pow_succ, show k = 2*w by omega, pow_mul, mul_pow, neg_sq, I_sq]
    unfold a
    push_cast
    ring
  refine ⟨a,h,?_⟩
  have e := zed_abs q hq k
  rwa [h, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at e

include hq in
theorem zed_real (k : ℕ) (hk : Odd k) :
    ∃ a : ℝ, zed q k = a ∧ |a| = q^(k+1) := by
  obtain ⟨w,hw⟩ := hk
  let a := (-(q^2))^(w+1)
  have h : zed q k = a := by
    rw [zed, show k+1 = 2*(w+1) by omega, pow_mul, mul_pow, neg_sq, I_sq]
    unfold a
    push_cast
    ring
  refine ⟨a,h,?_⟩
  have e := zed_abs q hq k
  rwa [h, norm_real, Real.norm_eq_abs] at e

include hq hq' in
theorem sq_add_spread {a b : ℝ} {i j k l : ℕ}
    (ha : |a| = q^i) (hb : |b| = q^j) (h₁ : k ≤ i) (h₂ : k ≤ j) (h₃ : k+l ≤ i+j) :
    (a+b)^2 ≤ (q^k + q^l)^2 := by
  apply sq_le_sq.mpr
  rw [abs_of_pos (show 0 < q^k + q^l by positivity)]
  exact (abs_add_le _ _).trans (by rw [ha,hb]; exact pow_spread q hq hq' _ _ _ _ h₁ h₂ h₃)

include hq hq' in
theorem cross_square {a b : ℝ} {i j : ℕ} (ha : |a| = q^(i+1)) (hb : |b| = q^(j+1))
    (hs : i+j = 2) : (a+b)^2 ≤ q^2 * (1+q^2)^2 := by
  refine (sq_add_spread q hq hq' (k := 1) (l := 3) ha hb (by omega) (by omega) (by omega)).trans ?_
  exact le_of_eq (by ring)

include hq hq' in
theorem bound_EEO (i j k : ℕ) (hi : Even i) (hj : Even j) (hk : Odd k)
    (hij : 0 < i+j) :
    ‖thetaP (q^2) (zed q i) (zed q j) (zed q k)‖ < gain6 (q^2)^2 := by
  obtain ⟨a,ea,ha⟩ := zed_imag q hq i hi
  obtain ⟨b,eb,hb⟩ := zed_imag q hq j hj
  obtain ⟨c,ec,hc⟩ := zed_real q hq k hk
  rw [ea,eb,ec, ← ofReal_pow]
  refine (theta_mixed₁ _ _ _ _).trans_lt ?_
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  obtain ⟨w,hw⟩ := hk
  have hc' : c^2 ≤ (q^2)^2 := by
    rw [← sq_abs, hc]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one hq.le hq'.le (by omega)) _
  by_cases h : i+j = 2
  · have hh := zed_prod q i j h
    have hp : -(a*b) = (q^2)^2 := by
      apply Complex.ofReal_injective
      rw [ea,eb] at hh
      push_cast
      linear_combination hh + (-(a:ℂ) * b) * I_sq
    rw [hp]
    exact mixed_square (by positivity) (cross_square q hq hq' ha hb h) (hc'.trans (by
      have : q^2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg q]))
  apply mixed_odd (by positivity) (sq_nonneg _) _ _ hc'
  · rw [abs_neg, abs_mul, ha, hb, ← pow_add, ← pow_mul]
    exact pow_le_pow_of_le_one hq.le hq'.le (by omega)
  refine (sq_add_spread q hq hq' (k := 1) (l := 5) ha hb (by omega) (by omega) (by omega)).trans ?_
  exact le_of_eq (by ring)

include hq hq' in
theorem bound_OOE (i j k : ℕ) (hi : Odd i) (hj : Odd j) (hk : Even k) :
    ‖thetaP (q^2) (zed q i) (zed q j) (zed q k)‖ < gain6 (q^2)^2 := by
  obtain ⟨a,ea,ha⟩ := zed_real q hq i hi
  obtain ⟨b,eb,hb⟩ := zed_real q hq j hj
  obtain ⟨c,ec,hc⟩ := zed_imag q hq k hk
  rw [ea,eb,ec, ← ofReal_pow]
  refine (theta_mixed₂ _ _ _ _).trans_lt ?_
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  have hc' : c^2 ≤ q^2 := by
    rw [← sq_abs, hc]
    apply pow_le_pow_left₀ (by positivity)
    simpa using pow_le_pow_of_le_one hq.le hq'.le (show 1 ≤ k+1 by omega)
  by_cases h : i+j = 2
  · have hh := zed_prod q i j h
    have hp : a*b = (q^2)^2 := by
      apply Complex.ofReal_injective
      rw [ea,eb] at hh
      push_cast
      linear_combination hh
    rw [hp]
    exact mixed_square (by positivity) (cross_square q hq hq' ha hb h) hc'
  apply mixed_even (by positivity) (sq_nonneg _) _ _ hc'
  · rw [abs_mul, ha, hb, ← pow_add, ← pow_mul]
    exact pow_le_pow_of_le_one hq.le hq'.le (by omega)
  refine (sq_add_spread q hq hq' (k := 2) (l := 4) ha hb (by omega) (by omega) (by omega)).trans ?_
  exact le_of_eq (by ring)

theorem theta_rot (u a b c : ℂ) : thetaP u a b c = thetaP u b c a := by
  unfold thetaP
  congr 1 <;> unfold thetaLin <;> ring

include hq hq' in
theorem mixed_paths (i j k : ℕ) (h₁ : 0 < i+j) (h₂ : 0 < i+k) (h₃ : 0 < j+k)
    (h : ¬((Even i ↔ Even j) ∧ (Even i ↔ Even k))) :
    ‖thetaP (q^2) (zed q i) (zed q j) (zed q k)‖ < gain6 (q^2)^2 := by
  rcases Nat.even_or_odd i with a|a <;> rcases Nat.even_or_odd j with b|b <;>
    rcases Nat.even_or_odd k with c|c
  · exact (h ⟨iff_of_true a b, iff_of_true a c⟩).elim
  · exact bound_EEO q hq hq' i j k a b c h₁
  · rw [theta_rot, theta_rot _ (zed q j)]
    exact bound_EEO q hq hq' k i j c a b (by omega)
  · rw [theta_rot]
    exact bound_OOE q hq hq' j k i b c a
  · rw [theta_rot]
    exact bound_EEO q hq hq' j k i b c a h₃
  · rw [theta_rot, theta_rot _ (zed q j)]
    exact bound_OOE q hq hq' k i j c a b
  · exact bound_OOE q hq hq' i j k a b c
  simp [Nat.not_even_iff_odd.mpr a, Nat.not_even_iff_odd.mpr b, Nat.not_even_iff_odd.mpr c] at h

include hq he in
theorem theta_to_det (hx : 0 < x) (a b : V) (l m r : List V)
    (hd : (a :: b :: (l ++ m ++ r)).Nodup)
    (hn : l.length+m.length+r.length+2 = n) :
    (1+q^2)^3 * q^n * ‖(frame x a b b a l m r).det‖ =
      ‖thetaP (q^2) (zed q l.length) (zed q m.length) (zed q r.length)‖ := by
  have eq := congrArg norm (theta_formula x q hq he hx a b l m r hd)
  rw [hn, norm_mul, norm_mul, norm_pow, norm_pow, ← ofReal_pow, ← ofReal_one, ← ofReal_add,
    norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq, abs_of_pos (by positivity)] at eq
  simpa only [ofReal_pow] using eq

theorem theta_mixed_bound (hx : 0 < x) (a b : V) (l m r : List V)
    (hd : (a :: b :: (l ++ m ++ r)).Nodup) (hn : l.length+m.length+r.length+2 = n)
    (hp : ¬ ((Even l.length ↔ Even m.length) ∧ (Even l.length ↔ Even r.length)))
    (hs : 0 < l.length + m.length ∧ 0 < l.length + r.length ∧ 0 < m.length + r.length)
    (ho : Even n) (hn' : 14 ≤ n) :
    ‖(frame x a b b a l m r).det‖ < goalVal x (n-14) := by
  obtain ⟨u,hu,hu',hh⟩ := exists_scale x hx
  have hr : (u⁻¹)^2 = x * u⁻¹ + 1 := by field_simp; linarith
  have hle := goal_even x u⁻¹ (by positivity) hr hn' ho
  rw [lead_alpha x u hu hh hx] at hle
  refine lt_of_lt_of_le ?_ hle
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1+u^2)^3 * u^n by positivity)
  rw [theta_to_det x u hu hh hx a b l m r hd hn]
  apply lt_of_lt_of_eq (mixed_paths u hu hu' _ _ _ hs.1 hs.2.1 hs.2.2 hp)
  rw [alpha, gain6, inv_pow]
  field_simp

def loss6 (u : ℝ) := (1+u^3) * (u+(2+u)*u^3)

include hq he in
theorem tail_scaled (hx : 0 < x) :
    q^12 * tail x q⁻¹ * (1+q^2)^3 = q^2 * loss6 (q^2)^2 := by
  have e : (1+q^2) * (q^6 * six x - q^5 * fib x 5) = loss6 (q^2) := by
    rw [six_scaled x q he hx, loss6]
    linear_combination -fib_scaled x q he 5
  rw [← e, tail]
  field_simp

include hq he in
theorem target_scaled (hx : 0 < x) (hn : 12 ≤ n) :
    (1+q^2)^3 * q^n * big x (n-12) =
      gain6 (q^2)^2 + (-1 : ℝ)^n * q^2 * (q^(n-12))^2 * loss6 (q^2)^2 := by
  have hr : (q⁻¹)^2 = x * q⁻¹ + 1 := by field_simp; linarith
  have hlead := lead_alpha x q hq he hx
  have hm : lead x q⁻¹ = alpha (q^2) * (q⁻¹)^12 :=
    (div_eq_iff (by positivity)).mp hlead
  rw [big_closed x q⁻¹ (by positivity) hr, inv_inv, hm, neg_pow]
  have eq : (-1 : ℝ)^n = (-1 : ℝ)^(n-12) := by
    conv => lhs; rw [show n = n-12+12 by omega, pow_add]
    norm_num
  rw [eq, mul_add]
  congr 1
  · rw [mul_assoc (alpha _) _ _, ← pow_add, show 12+(n-12) = n by omega, alpha, gain6, inv_pow]
    field_simp
  conv => lhs; lhs; rhs; rw [show n = n-12+12 by omega, pow_add]
  linear_combination (-1 : ℝ)^(n-12)*(q^(n-12))^2 * tail_scaled x q hq he hx

include hq hq' in
theorem pow_triple (i j k a b c : ℕ) (hi : i ≤ j) (hj : j ≤ k) (hk : a ≤ i)
    (hs : a+b ≤ i+j) (h : a+b+c = i+j+k) (hbc : b ≤ c) :
    q^i+q^j+q^k ≤ q^a+q^b+q^c := by
  by_cases e : b ≤ k
  · have h₁ := pow_spread q hq hq' i j a (i+j-a) hk (by omega) (by omega)
    have h₂ := pow_spread q hq hq' (i+j-a) k b c (by omega) e (by omega)
    linarith
  have h₁ := pow_spread q hq hq' j k (j+k-c) c (by omega) (by omega) (by omega)
  have h₂ := pow_spread q hq hq' i (j+k-c) a b hk (by omega) (by omega)
  linarith

private theorem lin_nonneg {u a b c : ℝ} (hu : u < 1) (ha : |a| ≤ u)
    (hb : |b| ≤ u) (hc : |c| ≤ u) :
    0 ≤ 1 + 2*u - (a*b + b*c + a*c) - u*(a+b+c) + (2+u)*a*b*c := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  have a₁ : 0 ≤ 1-a := by linarith
  have b₁ : 0 ≤ 1-b := by linarith
  have c₁ : 0 ≤ 1-c := by linarith
  have a₂ : 0 ≤ u+a := by linarith
  have b₂ : 0 ≤ u+b := by linarith
  have c₂ : 0 ≤ u+c := by linarith
  have h : 0 ≤ 1-u := by linarith
  have e : 0 ≤ (1-a)*(1-b)*(1-c)*(1-u) + (1-a)*(1-b)*(u+c) +
      (1-b)*(1-c)*(u+a) + (1-c)*(1-a)*(u+b) := by positivity
  linear_combination e

def partC (a b c : ℝ) := -(a*b)*(1-c^2) - b*c*(1-a^2) - a*c*(1-b^2)

def realTheta (u a b c : ℝ) :=
  (1+2*u)^2 - (2+u)^2*(a*b*c)^2 +
    ((a*b)^2+(b*c)^2+(a*c)^2-u^2*(a^2+b^2+c^2)) + 2*(1+u)^2 * partC a b c

private theorem real_theta_norm {u a b c : ℝ} (hu : u < 1) (ha : |a| ≤ u)
    (hb : |b| ≤ u) (hc : |c| ≤ u) :
    ‖thetaP u a b c‖ = realTheta u a b c := by
  let f (x y z : ℝ) := 1 + 2*u - (x*y + y*z + x*z) - u*(x+y+z) + (2+u)*x*y*z
  have ef (x y z : ℝ) : thetaLin u x y z = (f x y z : ℂ) := by
    unfold thetaLin f
    push_cast
    rfl
  have h₁ : 0 ≤ f a b c := lin_nonneg hu ha hb hc
  have h₂ : 0 ≤ f (-a) (-b) (-c) := lin_nonneg hu (by rwa [abs_neg])
    (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [thetaP, ← ofReal_neg, ← ofReal_neg, ← ofReal_neg, ef, ef, ← ofReal_mul, norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₁ h₂)]
  unfold f realTheta partC
  ring

private theorem partC_aux {u a b c : ℝ} (hu : 0 < u) (hu' : u < 1)
    (ha : |a| ≤ u) (hb : |b| ≤ u) (hc : |c| ≤ u)
    (hab : 0 ≤ a*b) (hbc : -(b*c) ≤ u^3) (hac : -(a*c) ≤ u^3) :
    partC a b c ≤ 2*u^3 - 2*u^2 * |a*b*c| := by
  have s {z : ℝ} (h : |z| ≤ u) : 0 ≤ 1-z^2 := by
    have h₁ := sq_le_sq.mpr (h.trans (le_abs_self u))
    nlinarith
  have e : |a*b*c| ≤ |a| * |b| * u := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have e' : 2*|a| * |b| ≤ a^2 + b^2 := by
    nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]
  have sa := s ha
  have sb := s hb
  have sc := s hc
  unfold partC
  linear_combination (1-b^2)*hac + (1-a^2)*hbc + (1-c^2)*hab + 2*u^2*e + u^3*e'

private theorem partC_le {u a b c : ℝ} (hu : 0 < u) (hu' : u < 1)
    (ha : |a| ≤ u) (hb : |b| ≤ u) (hc : |c| ≤ u)
    (hab : -(a*b) ≤ u^3) (hbc : -(b*c) ≤ u^3) (hac : -(a*c) ≤ u^3) :
    partC a b c ≤ 2*u^3 - 2*u^2 * |a*b*c| := by
  by_cases h₁ : 0 ≤ a*b
  · exact partC_aux hu hu' ha hb hc h₁ hbc hac
  by_cases h₂ : 0 ≤ b*c
  · have e := partC_aux hu hu' hb hc ha h₂ (by rwa [mul_comm]) (by rwa [mul_comm])
    rw [show b*c*a = a*b*c by ring] at e
    unfold partC at *
    linarith
  have h₃ : 0 ≤ a*c := by
    by_contra! h
    have p := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (lt_of_not_ge h₁) (lt_of_not_ge h₂)) h
    nlinarith only [p, sq_nonneg (a*b*c)]
  have e := partC_aux hu hu' ha hc hb h₃ (by rwa [mul_comm]) hab
  rw [show a*c*b = a*b*c by ring] at e
  unfold partC at *
  linarith

def tMajor (u w : ℝ) :=
  (1+2*u)^2 - (2+u)^2*w^2 + 2*(1+u)^2 * (2*u^3 - 2*u^2*w)

private theorem real_bound {u a b c : ℝ} (hu : 0 < u) (hu' : u < 1)
    (ha : |a| ≤ u) (hb : |b| ≤ u) (hc : |c| ≤ u)
    (hab : -(a*b) ≤ u^3) (hbc : -(b*c) ≤ u^3) (hac : -(a*c) ≤ u^3) :
    ‖thetaP u a b c‖ ≤ tMajor u |a*b*c| := by
  rw [real_theta_norm hu' ha hb hc, tMajor, sq_abs, realTheta]
  have h₁ := sq_le_sq.mpr (ha.trans (le_abs_self u))
  have h₂ := sq_le_sq.mpr (hb.trans (le_abs_self u))
  have h₃ := sq_le_sq.mpr (hc.trans (le_abs_self u))
  linear_combination b^2*h₁ + c^2*h₂ + a^2*h₃ +
    2*(1+u)^2 * partC_le hu hu' ha hb hc hab hbc hac

private theorem major_gap {u v : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    tMajor u (u^7*v) < gain6 u ^ 2 - u^2*v^2*loss6 u ^ 2 := by
  let g := fun z : ℝ => gain6 u ^ 2 - u^2*z^2*loss6 u ^ 2 - tMajor u (u^7*z)
  have g₀ : 0 < g 0 := by
    have p : 0 < u^12+4*u^10+4*u^9+4*u^8+12*u^7+6*u^6+4*u^5+4*u^4 := by positivity
    unfold g gain6 tMajor
    linear_combination p
  have g₁ : 0 < g 1 := by
    have h := sub_pos.mpr hu'
    have p : 0 < u^4*(1-u)*(1+u)*(4*u^7+11*u^6+8*u^5+5*u^4+12*u^3+5*u^2+4*u+3) := by
      positivity
    unfold g gain6 loss6 tMajor
    linear_combination p
  have h : (1-v)*g 0 + v*g 1 ≤ g v := by
    have h₀ := sub_nonneg.mpr hv'
    have p : 0 ≤ v*(1-v)*u^4*(2*u^3+2*u^2+1)*(2*u^6+4*u^5+2*u^3+2*u^2+1) :=
      by positivity
    unfold g gain6 loss6 tMajor
    linear_combination p
  have hp : 0 < g v := lt_of_lt_of_le (by
    rcases hv.eq_or_lt with e|e
    · rw [← e]; simpa using g₀
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) g₀.le) (mul_pos e g₁)) h
  exact sub_pos.mp hp

include hq hq' in
theorem real_product {i j : ℕ} {a b : ℝ} (hi : Odd i) (hj : Odd j)
    (h₁ : zed q i = a) (h₂ : zed q j = b) (ha : |a| = q^(i+1)) (hb : |b| = q^(j+1)) :
    -(a*b) ≤ (q^2)^3 := by
  by_cases h : i+j = 2
  · have heq := zed_prod q i j h
    rw [h₁,h₂, ← ofReal_mul, ← ofReal_pow] at heq
    rw [ofReal_injective heq]
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, ha, hb, ← pow_add, ← pow_mul]
  exact pow_le_pow_of_le_one hq.le hq'.le (by omega)

include hq hq' in
theorem all_real_bound (i j k : ℕ) (hi : Odd i) (hj : Odd j) (hk : Odd k)
    (hn : i+j+k+2 = n) (hl : 13 ≤ n) :
    ‖thetaP (q^2) (zed q i) (zed q j) (zed q k)‖ <
      gain6 (q^2)^2 - q^2 * (q^(n-12))^2 * loss6 (q^2)^2 := by
  obtain ⟨a,ea,ha⟩ := zed_real q hq i hi
  obtain ⟨b,eb,hb⟩ := zed_real q hq j hj
  obtain ⟨c,ec,hc⟩ := zed_real q hq k hk
  have h₁ := real_product q hq hq' hi hj ea eb ha hb
  have h₂ := real_product q hq hq' hj hk eb ec hb hc
  have h₃ := real_product q hq hq' hi hk ea ec ha hc
  obtain ⟨r,hr⟩ := hi
  obtain ⟨s,hs⟩ := hj
  obtain ⟨t,ht⟩ := hk
  have hu : q^2 < 1 := by nlinarith
  rw [ea,eb,ec, ← ofReal_pow]
  refine (real_bound (by positivity) hu (by rw [ha]; exact pow_le_pow_of_le_one hq.le hq'.le (by omega))
    (by rw [hb]; exact pow_le_pow_of_le_one hq.le hq'.le (by omega))
    (by rw [hc]; exact pow_le_pow_of_le_one hq.le hq'.le (by omega)) h₁ h₂ h₃).trans_lt ?_
  have h₄ : |a*b*c| = (q^2)^7*q^(n-13) := by
    rw [abs_mul, abs_mul, ha, hb, hc, ← pow_add, ← pow_add, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [h₄, show n-12 = n-13+1 by omega, pow_succ q (n-13)]
  apply lt_of_lt_of_eq (major_gap (by positivity) hu (by positivity) (pow_le_one₀ hq.le hq'.le))
  ring

def majorOdd (q v : ℝ) :=
  (1 + 2*q^2 + (q^6+q^8*v+q^12*v))^2 +
  (q^2*(q + q^5 + q^7*v) + (2+q^2)*(q^13*v))^2

private theorem odd_gap_aux {q v : ℝ} (hq : 0 < q) (hq' : q < 1)
    (_hv : 0 ≤ v) (hv' : v ≤ 1) :
    majorOdd q v < gain6 (q^2)^2 + q^2*v^2*loss6 (q^2)^2 := by
  have h₀ : 0 < q^24-2*q^22-2*q^16+5*q^14+q^12+2*q^10+6*q^8+q^6 := by
    have h : 0 < q^24+q^14+q^12+2*q^10+6*q^8+q^6 := by positivity
    linarith only [h, pow_le_pow_of_le_one hq.le hq'.le (show 14 ≤ 22 by decide),
      pow_le_pow_of_le_one hq.le hq'.le (show 14 ≤ 16 by decide)]
  have h₁ : 0 ≤ 2*(1-v)*q^8*(q^2+1)^3*(q^4+1)*(q^4-q^2+1) := by
    have h := sub_nonneg.mpr hv'
    have h' : 0 < q^4-q^2+1 := by linarith [sq_nonneg (q^2-1), sq_pos_of_pos hq]
    positivity
  have h₂ : 0 ≤ v^2*(q^24+8*q^22+6*q^20+5*q^18+11*q^16+4*q^14+4*q^12+4*q^10+q^6) := by
    positivity
  unfold majorOdd gain6 loss6
  linear_combination h₀ + h₁ + h₂

private theorem imag_eval (u a b c : ℝ) :
    ‖thetaP u (a*I) (b*I) (c*I)‖ =
      (1 + 2*u + (a*b + b*c + a*c))^2 + (u*(a+b+c) + (2+u)*(a*b*c))^2 := by
  let s := 1 + 2*u + (a*b + b*c + a*c)
  let t := u*(a+b+c) + (2+u)*(a*b*c)
  have f (a b c : ℝ) : thetaLin u (a*I) (b*I) (c*I) =
      ((1 + 2*u + (a*b + b*c + a*c) : ℝ) : ℂ) - ((u*(a+b+c) + (2+u)*(a*b*c) : ℝ) : ℂ)*I := by
    unfold thetaLin
    push_cast
    linear_combination ((2+u:ℂ)*a*b*c*I - ((a:ℂ)*b+b*c+a*c)) * I_sq
  have e : thetaP u (a*I) (b*I) (c*I) = ((s^2+t^2 : ℝ) : ℂ) := by
    rw [thetaP, f, ← neg_mul, ← neg_mul, ← neg_mul, ← ofReal_neg, ← ofReal_neg, ← ofReal_neg, f]
    unfold s t
    push_cast
    linear_combination -((u:ℂ)*(a+b+c) + (2+u:ℂ)*(a*b*c))^2 * I_sq
  rw [e, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

include hq hq' in
private theorem imag_sums {a b c : ℝ} (i j k : ℕ) (hi : Even i) (hj : Even j)
    (ij : i ≤ j) (jk : j ≤ k) (h : 0 < i+j)
    (hn : i+j+k+2 = n) (hl : 12 ≤ n) (ea : zed q i = a*I) (eb : zed q j = b*I)
    (ha : |a| = q^(i+1)) (hb : |b| = q^(j+1)) (hc : |c| = q^(k+1)) :
    |a+b+c| ≤ q + q^5 + q^7*q^(n-12) ∧
      a*b+b*c+a*c ≤ q^6+q^8*q^(n-12)+q^12*q^(n-12) := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  by_cases h₁ : i+j = 2
  · have h₂ : i = 0 := by omega
    have h₃ : j = 2 := by omega
    rw [h₂] at ea ha
    rw [h₃] at eb hb
    have e : a*b = -q^4 := by
      have hh := zed_prod q 0 2 rfl
      rw [ea,eb] at hh
      apply Complex.ofReal_injective
      push_cast
      linear_combination -hh + ((a:ℂ)*b)*I_sq
    have ab : |a+b| ≤ q := by
      have a₂ := congrArg (fun w : ℝ => w^2) ha
      have b₂ := congrArg (fun w : ℝ => w^2) hb
      simp only [sq_abs, Nat.reduceAdd, pow_one] at a₂ b₂
      have hh := pow_le_pow_of_le_one hq.le hq'.le (show 4 ≤ 6 by decide)
      apply (sq_le_sq₀ (abs_nonneg _) hq.le).mp
      rw [sq_abs]
      nlinarith [sq_nonneg (q^2)]
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [hc]
      have hp := pow_le_pow_of_le_one hq.le hq'.le (show 7+(n-12) ≤ k+1 by omega)
      rw [pow_add q 7] at hp
      linarith [show 0 < q^5 by positivity]
    rw [show a*b+b*c+a*c = a*b+(a+b)*c by ring, e]
    have hs := mul_le_mul_of_nonneg_right ab (abs_nonneg c)
    rw [← abs_mul, hc] at hs
    have hp := pow_le_pow_of_le_one hq.le hq'.le (show 8+(n-12) ≤ 1+(k+1) by omega)
    rw [pow_add q 1, pow_add q 8, pow_one] at hp
    linarith [le_abs_self ((a+b)*c), show 0 < q^6 + q^12*q^(n-12) by positivity, sq_nonneg (q^2)]
  constructor
  · have hp := pow_triple q hq hq' (i+1) (j+1) (k+1) 1 5 (7+(n-12))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [pow_one, pow_add q 7] at hp
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rwa [ha,hb,hc]
  have hp := pow_triple q hq hq' (i+1+(j+1)) (i+1+(k+1)) (j+1+(k+1)) 6
      (8+(n-12)) (12+(n-12)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [pow_add q 8, pow_add q 12, pow_add q (i+1), pow_add q (i+1), pow_add q (j+1),
    ← ha, ← hb, ← hc, ← abs_mul, ← abs_mul, ← abs_mul] at hp
  linarith [le_abs_self (a*b),le_abs_self (a*c),le_abs_self (b*c)]

include hq hq' in
private theorem imag_sorted (i j k : ℕ) (hi : Even i) (hj : Even j) (hk : Even k)
    (ij : i ≤ j) (jk : j ≤ k) (h : 0 < i+j) (hn : i+j+k+2 = n) (hl : 12 ≤ n) :
    ‖thetaP (q^2) (zed q i) (zed q j) (zed q k)‖ <
      gain6 (q^2)^2 + q^2*(q^(n-12))^2*loss6 (q^2)^2 := by
  obtain ⟨a,ea,ha⟩ := zed_imag q hq i hi
  obtain ⟨b,eb,hb⟩ := zed_imag q hq j hj
  obtain ⟨c,ec,hc⟩ := zed_imag q hq k hk
  obtain ⟨hs,hp⟩ := imag_sums q hq hq' i j k hi hj ij jk h hn hl ea eb ha hb hc
  rw [ea,eb,ec, ← ofReal_pow, imag_eval]
  refine lt_of_le_of_lt ?_ (odd_gap_aux hq hq' (by positivity) (pow_le_one₀ hq.le hq'.le))
  have prod {u v : ℝ} {z w : ℕ} (hu : |u| = q^(z+1)) (hv : |v| = q^(w+1)) :
      -(q^2) ≤ u*v := by
    have h' : |u*v| ≤ q^2 := by
      rw [abs_mul, hu, hv, ← pow_add]
      exact pow_le_pow_of_le_one hq.le hq'.le (by omega)
    exact (abs_le.mp h').1
  unfold majorOdd
  apply add_le_add
  · apply pow_le_pow_left₀ _ (add_le_add_right hp _) _
    linarith [prod ha hb, prod hb hc, prod ha hc, show q^2 < 1 by nlinarith]
  have htr : |a*b*c| = q^13*q^(n-12) := by
    rw [abs_mul, abs_mul, ha,hb,hc, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  apply sq_le_sq.mpr
  refine (abs_add_le _ _).trans (le_trans ?_ (le_abs_self _))
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg q), abs_of_pos (show 0 < 2+q^2 by positivity), htr]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg q)) le_rfl

theorem theta_swap (u a b c : ℂ) : thetaP u a b c = thetaP u b a c := by
  unfold thetaP
  congr 1 <;> unfold thetaLin <;> ring

include hq hq' in
theorem all_imag_bound (i j k : ℕ) (hi : Even i) (hj : Even j) (hk : Even k)
    (h₁ : 0 < i+j) (h₂ : 0 < i+k) (h₃ : 0 < j+k) (hn : i+j+k+2 = n) (hl : 12 ≤ n) :
    ‖thetaP (q^2) (zed q i) (zed q j) (zed q k)‖ <
      gain6 (q^2)^2 + q^2*(q^(n-12))^2*loss6 (q^2)^2 := by
  by_cases e : i ≤ j
  · by_cases f : j ≤ k
    · exact imag_sorted q hq hq' _ _ _ hi hj hk e f h₁ hn hl
    rw [theta_rot, theta_rot _ (zed q j)]
    by_cases g : k ≤ i
    · exact imag_sorted q hq hq' _ _ _ hk hi hj g e (by omega) (by omega) hl
    rw [theta_swap]
    exact imag_sorted q hq hq' _ _ _ hi hk hj (by omega) (by omega) h₂ (by omega) hl
  by_cases f : i ≤ k
  · rw [theta_swap]
    exact imag_sorted q hq hq' _ _ _ hj hi hk (by omega) f (by omega) (by omega) hl
  rw [theta_rot]
  by_cases g : j ≤ k
  · exact imag_sorted q hq hq' _ _ _ hj hk hi g (by omega) h₃ (by omega) hl
  rw [theta_swap]
  exact imag_sorted q hq hq' _ _ _ hk hj hi (by omega) (by omega) (by omega) (by omega) hl

theorem theta_same_bound (hx : 0 < x) (a b : V) (l m r : List V)
    (hd : (a :: b :: (l ++ m ++ r)).Nodup) (hn : l.length+m.length+r.length+2 = n)
    (hp : (Even l.length ↔ Even m.length) ∧ (Even l.length ↔ Even r.length))
    (hs : 0 < l.length + m.length ∧ 0 < l.length + r.length ∧ 0 < m.length + r.length)
    (hn' : 12 ≤ n) :
    ‖(frame x a b b a l m r).det‖ < big x (n-12) := by
  obtain ⟨u,hu,hu',hh⟩ := exists_scale x hx
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1+u^2)^3 * u^n by positivity)
  rw [theta_to_det x u hu hh hx a b l m r hd hn, target_scaled x u hu hh hx hn']
  by_cases hl : Even l.length
  · have hm := hp.1.mp hl
    have hr := hp.2.mp hl
    have he : Even n := by
      rw [← hn]
      exact ((hl.add hm).add hr).add (by decide : Even 2)
    rw [he.neg_pow, one_pow, one_mul]
    exact all_imag_bound u hu hu' _ _ _ hl hm hr hs.1 hs.2.1 hs.2.2 hn (by omega)
  have hm := Nat.not_even_iff_odd.mp (mt hp.1.mpr hl)
  have hr := Nat.not_even_iff_odd.mp (mt hp.2.mpr hl)
  have h₀ := Nat.not_even_iff_odd.mp hl
  have hne : Odd n := by
    obtain ⟨a',ha⟩ := h₀
    obtain ⟨b',hb⟩ := hm
    obtain ⟨c',hc⟩ := hr
    exact ⟨a'+b'+c'+2, by omega⟩
  have hn₁ : 13 ≤ n := by obtain ⟨w,hw⟩ := hne; omega
  rw [hne.neg_pow, one_pow, neg_mul, neg_mul, neg_mul, one_mul, ← sub_eq_add_neg]
  exact all_real_bound u hu hu' _ _ _ h₀ hm hr hn (by omega)

end ThreePaths

section Other

variable (q : ℝ) (hq : 0 < q) (hq' : q < 1) (he : x*q = 1 - q^2)

private theorem odd_gap {u : ℝ} (h : 0 < u) (h' : u < 1) (z : ℝ) (hz : 0 ≤ z)
    (hz' : z ≤ u^3) :
    (4*(1+u)^2 + (1-u)^2) * ((1+z)/(1+u))^2 -
      4*(1-u)*(1-z)*((1+z)/(1+u)) < ((1+u^3)*(1+2*u+u^3)^2/(1+u)^2)^2 := by
  have a : (1+z)^2 ≤ (1+u^3)^2 := by gcongr
  have b : z^2 ≤ (u^3)^2 := by gcongr
  have p : 0 < (1+u^3) * (u^15 + 8*u^13 + 5*u^12 + 24*u^11 + 32*u^10 + 42*u^9 +
      72*u^8 + 63*u^7 + 66*u^6 + 50*u^5 + 15*u^4 + 4*u^3 + 2*u^2) := by positivity
  have ht : 0 ≤ 1-u := by linarith
  field_simp
  linear_combination p + (4*(1+u)^2 + (1-u)^2)*(1+u)^2*a + 4*(1-u)*(1+u)^3*b

include hq hq' he in
theorem half_bound (hx : 0 < x) (k : ℕ) (hl : 2 ≤ k) (ho : Even k) :
    q^(k+1) * ‖2 * cycleVal x k - x * (fib x k : ℂ)‖ <
      (1+(q^2)^3)*(1+2*q^2+(q^2)^3)^2/(1+q^2)^2 := by
  have h : (-I)^k = ((-1 : ℝ)^(k/2) : ℝ) := by
    obtain ⟨j,hj⟩ := ho
    rw [show k = 2*j by omega, pow_mul, neg_sq, I_sq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    push_cast
    rfl
  have er : (cycleVal x k).re = fib x (k+1) + prev x k := by
    rw [cycle_eq x hx, h]
    simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_im,im_ofNat]; ring
  have eq : ‖2 * cycleVal x k - x * (fib x k : ℂ)‖^2 = 4*‖cycleVal x k‖^2 +
      (x * fib x k)^2 - 4 * (cycleVal x k).re * (x * fib x k) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re,
      ofReal_im, re_ofNat, im_ofNat]
    ring
  let z := (q^2)^(k+1)
  have h₁ : q^(k+1) * ‖cycleVal x k‖ = 1+z := odd_scaled x q hq he hx _ ho
  have h₂ : q^(k+1) * (cycleVal x k).re = 1-z := by
    rw [er,lucas_scaled x q he, pow_succ (-q^2), ho.neg_pow]
    unfold z; rw [pow_succ]; ring
  have h₃ : q^(k+1) * (x * fib x k) = (1-q^2)*((1+z)/(1+q^2)) := by
    have k₁ : (1+q^2)*(q^k*fib x k) = 1+z := by
      rw [fib_scaled x q he, pow_succ (-q^2), ho.neg_pow]
      unfold z; rw [pow_succ]; ring
    rw [← k₁, ← he]
    field_simp
    ring
  have hq₂ : q^2 < 1 := by nlinarith
  have hz : z ≤ (q^2)^3 := pow_le_pow_of_le_one (by positivity) hq₂.le (by omega)
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  refine lt_of_eq_of_lt ?_ (odd_gap (by positivity) hq₂ z (by unfold z; positivity) hz)
  rw [mul_pow,eq]
  have h₄ := congrArg (fun a : ℝ => a^2) h₁
  have h₅ := congrArg (fun a : ℝ => a^2) h₃
  have h₆ := congrArg₂ (fun a b : ℝ => a*b) h₂ h₃
  field_simp at h₅ h₆ ⊢
  linear_combination 4*(1+q^2)^2*h₄ + h₅ - 4*(1+q^2)*h₆

include hq hq' he in
theorem half_product (hx : 0 < x) (k j : ℕ) (hl : 2 ≤ k) (hm : 2 ≤ j)
    (ho : Even k) (ho' : Even j) :
    ‖(2 * cycleVal x k - x * (fib x k : ℂ)) * fib x j‖ * q^(k+j+1) < alpha (q^2) := by
  have b := (odd_bounds x q hq hq' he hx j ho' hm).2
  have a := half_bound x q hq hq' he hx k hl ho
  have c := (mul_lt_mul_of_pos_right a
    (show 0 < delN x q j from mul_pos (by positivity) (fib_pos x hx _))).trans_le
    (mul_le_mul_of_nonneg_left b (by positivity))
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (fib_pos x hx j)]
  refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq c ?_)
  · unfold delN; ring
  unfold alpha
  field_simp

include hq hq' he in
theorem both_odd (hx : 0 < x) (k j : ℕ) (hl : 2 ≤ k) (hm : 2 ≤ j)
    (ho : Even k) (ho' : Even j) :
    ‖joined x k j‖ < alpha (q^2) * (q⁻¹)^(k+j+1) := by
  have a := half_product x q hq hq' he hx k j hl hm ho ho'
  have b := half_product x q hq hq' he hx j k hm hl ho' ho
  rw [Nat.add_comm j k] at b
  have e : 2 * joined x k j = (2 * cycleVal x k - x * (fib x k : ℂ)) * fib x j +
      (2 * cycleVal x j - x * (fib x j : ℂ)) * fib x k := by
    unfold joined; ring
  have h := norm_add_le ((2 * cycleVal x k - x * (fib x k : ℂ)) * fib x j)
    ((2 * cycleVal x j - x * (fib x j : ℂ)) * fib x k)
  rw [← e, norm_mul, Complex.norm_ofNat] at h
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
  linarith only [a,b,mul_le_mul_of_nonneg_right h (show 0 ≤ q^(k+j+1) by positivity)]

include hq hq' he in
theorem regular_nonb (hx : 0 < x) (j : ℕ) (y : ℝ) (b : Prop) (hn : ¬ b)
    (h : RegularValue x b j y) : y < alpha (q^2) * (q⁻¹)^j := by
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity), mul_comm]
  have gap (u : ℝ) (hu : 0 < u) (hu' : u < 1) : (1+u^3)^3 < alpha u := by
    unfold alpha
    field_simp
    have p : 0 < u * (1-u) * (3*u^3+2*u^2+2*u+1) := by
      have := sub_pos.mpr hu'
      positivity
    linarith only [p]
  refine lt_of_le_of_lt ?_ (gap (q^2) (by positivity) (by nlinarith))
  rcases h with ⟨rfl,rfl⟩ | ⟨k,rfl,hl,_,rfl⟩ | ⟨k,l,rfl,hl,hm,hp,rfl⟩
  · rw [pow_zero,one_mul]; exact one_le_pow₀ (by simp; positivity)
  · exact (all_bounds x q hq hq' he hx k hl).1.trans
      (pow_le_pow_right₀ (by simp; positivity) (by decide : 2 ≤ 3))
  rw [show k+l+2 = k+1+(l+1) by omega,pow_add,mul_mul_mul_comm]
  by_cases hk : Even k
  · rw [show (1+(q^2)^3)^3 = (1+(q^2)^3)*(1+(q^2)^3)^2 by ring]
    exact mul_le_mul (odd_bounds x q hq hq' he hx _ hk hl).1
      (all_bounds x q hq hq' he hx _ hm).1 (by positivity) (by positivity)
  have h' : Even l := by
    by_contra e
    exact hn (hp.mpr ⟨Nat.not_even_iff_odd.mp hk,Nat.not_even_iff_odd.mp e⟩)
  rw [show (1+(q^2)^3)^3 = (1+(q^2)^3)^2*(1+(q^2)^3) by ring]
  exact mul_le_mul (all_bounds x q hq hq' he hx _ hl).1
    (odd_bounds x q hq hq' he hx _ h' hm).1 (by positivity) (by positivity)

include hq hq' he in
theorem model_nonb (hx : 0 < x) (s : Finset V) (h : Model G x s) (hn : ¬ G.Colorable 2) :
    ‖(part G x s).det‖ < alpha (q^2) * (q⁻¹)^s.card := by
  rcases h with ⟨a,l,m,nd,hs,hl,hm,h,hp⟩ | ⟨a,b,l,m,r,nd,hs,q'⟩
  · rw [h,figure_det x hx a l m nd,← hs,List.toFinset_card_of_nodup nd,
      List.length_cons,List.length_append]
    change ‖joined x l.length m.length‖ < _
    by_cases h₁ : Even l.length
    · by_cases h₂ : Even m.length
      · exact both_odd x q hq hq' he hx _ _ hl hm h₁ h₂
      exact mix_bound x q hq hq' he hx _ _ hl hm h₁ (Nat.not_even_iff_odd.mp h₂)
    have h₂ : Even m.length := by
      by_contra e
      exact hn (hp.mpr ⟨Nat.not_even_iff_odd.mp h₁,Nat.not_even_iff_odd.mp e⟩)
    rw [joined_comm,Nat.add_comm l.length]
    exact mix_bound x q hq hq' he hx _ _ hm hl h₂ (Nat.not_even_iff_odd.mp h₁)
  have card := congrArg Finset.card hs
  rw [List.toFinset_card_of_nodup nd] at card
  simp only [List.length_cons,List.length_append] at card
  rcases q' with ⟨hl,hm,h,hp⟩ | ⟨h,hp,hsize⟩
  · rw [h]
    have ho : Even l.length ∨ Even m.length := by
      simpa only [not_and_or,Nat.not_odd_iff_even] using mt hp.mpr hn
    exact odd_loops_bound x q hq hq' he hx a b l m r nd hl hm ho card
  rw [h]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1+q^2)^3 * q^s.card by positivity)
  rw [theta_to_det x q hq he hx a b l m r nd card]
  apply lt_of_lt_of_eq (mixed_paths q hq hq' _ _ _ hsize.1 hsize.2.1 hsize.2.2 (mt hp.mpr hn))
  rw [alpha, gain6, inv_pow]
  field_simp

end Other

section Bipartite

-- For a proper subcore the only possible components are isolated cycles.
-- The exceptional initial values depend on the size m of the maximal core.
def limit (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | 2 => x^2 + 1
  | 3 => x^3 + 2*x
  | 4 => x^4 + 4*x^2 + 1
  | 5 => if m < 10 then x^5 + 6*x^3 + 3*x
      else x^5 + 5*x^3 + 3*x
  | 6 => if m < 10 then x^6 + 7*x^4 + 9*x^2 + 4
      else x^6 + 6*x^4 + 9*x^2 + 4
  | 7 => if m < 10 then x^7 + 8*x^5 + 15*x^3 + 8*x
      else x^7 + 7*x^5 + 14*x^3 + 7*x
  | 8 => if m < 10 then x^8 + 9*x^6 + 24*x^4 + 25*x^2 + 9
      else x^8 + 8*x^6 + 20*x^4 + 16*x^2 + 4
  | 9 => if m < 10 then x^9 + 10*x^7 + 32*x^5 + 40*x^3 + 17*x
      else x^9 + 9*x^7 + 27*x^5 + 30*x^3 + 11*x
  | 10 => if m < 10 then x^10 + 11*x^8 + 41*x^6 + 64*x^4 + 42*x^2 + 9
      else if m < 12 then x^10 + 11*x^8 + 41*x^6 + 65*x^4 + 43*x^2 + 9
      else x^10 + 10*x^8 + 35*x^6 + 50*x^4 + 27*x^2 + 4
  | 11 => if m < 10 then x^11 + 12*x^9 + 51*x^7 + 96*x^5 + 82*x^3 + 26*x
      else if m < 12 then x^11 + 12*x^9 + 51*x^7 + 94*x^5 + 77*x^3 + 24*x
      else x^11 + 11*x^9 + 44*x^7 + 77*x^5 + 57*x^3 + 15*x
  | 12 => if m < 10 then x^12 + 13*x^10 + 62*x^8 + 137*x^6 + 146*x^4 + 68*x^2 + 9
      else if m < 12 then x^12 + 13*x^10 + 62*x^8 + 135*x^6 + 142*x^4 + 67*x^2 + 9
      else big x 0
  | i+13 => big x (i+1)

theorem limit_large (m i : ℕ) (hi : 13 ≤ i) :
    limit x m i = big x (i-12) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 13, limit, show k+13-12 = k+1 by omega]

theorem big_start : big x 0 = x^12 + 13*x^10 + 62*x^8 + 138*x^6 + 153*x^4 + 81*x^2 + 16 := by
  norm_num [big,innerP,extend,cap,fib]
  ring

theorem big_next : big x 1 = x^13 + 14*x^11 + 74*x^9 + 188*x^7 + 245*x^5 + 158*x^3 +
    40*x := by
  norm_num [big,innerP,extend,cap,fib,step]
  ring

theorem limit_twelve (m : ℕ) (hm : 12 ≤ m) : limit x m 12 = big x 0 := by
  simp [limit,show ¬ m < 10 by omega,show ¬ m < 12 by omega]

theorem limit_le (hx : 0 < x) (m : ℕ) : limit x m 12 ≤ big x 0 := by
  rw [limit]
  split_ifs
  · rw [big_start]; apply sub_nonneg.mp; ring_nf; positivity
  · rw [big_start]; apply sub_nonneg.mp; ring_nf; positivity
  exact le_rfl

private theorem init_0 (hx : 0 < x) (m i : ℕ) (hi : 0 ≤ i ∧ i ≤ 4) :
    x*limit x m (i+1)+limit x m i ≤ limit x m (i+2) := by
  obtain ⟨h₁,h₂⟩ := hi
  interval_cases i <;> norm_num [limit] <;> (try split_ifs) <;> apply sub_nonneg.mp <;>
    ring_nf <;> positivity

private theorem init_5 (hx : 0 < x) (m i : ℕ) (hi : 5 ≤ i ∧ i ≤ 7) :
    x*limit x m (i+1)+limit x m i ≤ limit x m (i+2) := by
  obtain ⟨h₁,h₂⟩ := hi
  interval_cases i <;> norm_num [limit] <;> split_ifs <;> apply sub_nonneg.mp <;>
    ring_nf <;> positivity

private theorem init_8 (hx : 0 < x) (m i : ℕ) (hi : 8 ≤ i ∧ i ≤ 9) :
    x*limit x m (i+1)+limit x m i ≤ limit x m (i+2) := by
  obtain ⟨h₁,h₂⟩ := hi
  interval_cases i <;> norm_num [limit] <;> split_ifs <;> apply sub_nonneg.mp <;>
    ring_nf <;> positivity

private theorem init_10 (hx : 0 < x) (m : ℕ) :
    x*limit x m 11+limit x m 10 ≤ limit x m 12 ∧
    (12 ≤ m → x*limit x m 11+limit x m 10 < limit x m 12) := by
  simp only [limit,big_start]
  split_ifs
  · exact ⟨le_of_eq (by ring), fun h => by omega⟩
  · exact ⟨le_of_eq (by ring), fun h => by omega⟩
  have aux : x*(x^11 + 11*x^9 + 44*x^7 + 77*x^5 + 57*x^3 + 15*x)+(x^10 + 10*x^8 + 35*x^6 + 50*x^4 + 27*x^2 + 4) < x^12 + 13*x^10 + 62*x^8 + 138*x^6 + 153*x^4 + 81*x^2 + 16 := by
    apply sub_pos.mp; ring_nf; positivity
  exact ⟨aux.le, fun _ => aux⟩

theorem init_11 (hx : 0 < x) (m : ℕ) :
    x*limit x m 12+limit x m 11 < limit x m 13 := by
  change x*limit x m 12+limit x m 11 < big x 1
  simp only [limit,big_start,big_next]
  split_ifs <;> apply sub_pos.mp <;> ring_nf <;> positivity

theorem limit_rec (hx : 0 < x) (m i : ℕ) :
    x*limit x m (i+1)+limit x m i ≤ limit x m (i+2) := by
  by_cases a : i ≤ 4
  · exact init_0 x hx m i (by omega)
  by_cases b : i ≤ 7
  · exact init_5 x hx m i (by omega)
  by_cases c : i ≤ 9
  · exact init_8 x hx m i (by omega)
  by_cases d : i = 10
  · subst i; exact (init_10 x hx m).1
  by_cases e : i = 11
  · subst i; exact (init_11 x hx m).le
  by_cases f : i = 12
  · subst i
    change x * big x 1 + limit x m 12 ≤ big x 2
    rw [big_rec x 0]
    exact add_le_add le_rfl (limit_le x hx m)
  rw [limit_large x m _ (by omega),limit_large x m i (by omega),limit_large x m (i+2) (by omega),
    show i+2-12 = i-12+2 by omega, show i+1-12 = i-12+1 by omega, big_rec]

theorem limit_pos (hx : 0 < x) (m i : ℕ) : 0 < limit x m i := by
  induction i using Nat.twoStepInduction with
  | zero => exact one_pos
  | one => exact hx
  | more i hi hi' => exact lt_of_lt_of_le (by positivity) (limit_rec x hx m i)

theorem limit_step (hx : 0 < x) (m i : ℕ) :
    x * limit x m i ≤ limit x m (i+1) ∧ (1 ≤ i → x * limit x m i < limit x m (i+1)) := by
  cases i with
  | zero => simp [limit]
  | succ i =>
    have h := (lt_add_of_pos_right _ (limit_pos x hx m i)).trans_le (limit_rec x hx m i)
    exact ⟨h.le,fun _ => h⟩

def Large (m j : ℕ) := 13 ≤ j ∨ 12 ≤ j ∧ 12 ≤ m

def Fits (s t : Finset V) :=
  ‖(part G x t).det‖ ≤ limit x s.card t.card ∧
    (Large s.card t.card → ‖(part G x t).det‖ = limit x s.card t.card → t = s)

theorem limit_add (hx : 0 < x) (s t : Finset V) (u : V) (hu : u ∈ t)
    (h₁ : Fits G x s t) (h₂ : Fits G x s (t.erase u)) :
    x*‖(part G x t).det‖ + ‖(part G x (t.erase u)).det‖ ≤ limit x s.card (t.card+1) ∧
    (Large s.card (t.card+1) →
    x*‖(part G x t).det‖ + ‖(part G x (t.erase u)).det‖ < limit x s.card (t.card+1)) := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  have ht := card_erase_add_one hu
  have le : x*limit x s.card t.card + limit x s.card (t.erase u).card ≤
      limit x s.card (t.card+1) := by rw [← ht]; exact limit_rec x hx _ _
  have h := add_le_add (mul_le_mul_of_nonneg_left a hx.le) b
  refine ⟨h.trans le, fun hl => ?_⟩
  unfold Large at hl
  by_cases e : t.card = 11
  · refine h.trans_lt ?_
    rw [e, show (t.erase u).card = 10 by omega]
    exact (init_10 x hx _).2 (by omega)
  by_cases f : t.card = 12
  · refine h.trans_lt ?_
    rw [f, show (t.erase u).card = 11 by omega]
    exact init_11 x hx _
  refine lt_of_lt_of_le ?_ le
  rcases a.eq_or_lt with eq|lt
  · have k := ha (by unfold Large; omega) eq
    have ec := congrArg Finset.card k
    have ne := fun eb => hb (by unfold Large; omega) eb
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a hx.le)
      (b.lt_of_ne fun eb => by have := congrArg Finset.card (ne eb); omega)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt hx) b

theorem prune_bip (hx : 0 < x) (s : Finset V) (h : ∀ t, Core G t → Fits G x s t)
    (t : Finset V) : Fits G x s t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases ht : Core G t
    · exact h t ht
    obtain ⟨i,hi,hh⟩ := peel G ht
    have a := ih (t.erase i) (erase_ssubset hi)
    have ci := card_erase_add_one hi
    rcases hh with he|⟨u,hu,he⟩
    · rw [Fits,isolate G x t i hi he,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hx,← ci]
      have le := mul_le_mul_of_nonneg_left a.1 hx.le
      obtain ⟨b,c⟩ := limit_step x hx s.card (t.erase i).card
      exact ⟨le.trans b, fun hl e => ((le.trans_lt (c (by unfold Large at hl; omega))).ne e).elim⟩
    have hu' := mem_erase.mpr ⟨((he u hu).mpr rfl).ne.symm,hu⟩
    have b := ih ((t.erase i).erase u) (ssubset_trans (erase_ssubset hu') (erase_ssubset hi))
    obtain ⟨d,e⟩ := limit_add G x hx s _ u hu' a b
    have hle : ‖(part G x t).det‖ ≤ x*‖(part G x (t.erase i)).det‖ +
        ‖(part G x ((t.erase i).erase u)).det‖ := by
      rw [leaf G x hx t i u hi hu he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hx]
    rw [Fits,← ci]
    exact ⟨hle.trans d,fun hl eq => ((hle.trans_lt (e hl)).ne eq).elim⟩

theorem beats_lucas (hx : 0 < x) (i : ℕ) :
    fib x (i+12) + fib x (i+10) < big x i ∧
      (Even i → fib x (i+12) + fib x (i+10) + 2 < big x i) := by
  induction i using Nat.twoStepInduction with
  | zero =>
    suffices h : fib x 12 + fib x 10 + 2 < big x 0 from ⟨(lt_add_of_pos_right _ (show (0:ℝ) < 2 by norm_num)).trans h,fun _ => h⟩
    rw [big_start]
    norm_num [fib]
    apply sub_pos.mp; ring_nf; positivity
  | one =>
    refine ⟨?_,fun h => by simp at h⟩
    rw [big_next]
    norm_num [fib]
    apply sub_pos.mp; ring_nf; positivity
  | more i h h' =>
    have a : fib x (i+2+12) = x*fib x (i+1+12)+fib x (i+12) := by
      rw [show i+2+12 = i+12+2 by omega, fib]
    have b : fib x (i+2+10) = x*fib x (i+1+10)+fib x (i+10) := by
      rw [show i+2+10 = i+10+2 by omega, fib]
    rw [b,a,big_rec]
    have hp := mul_lt_mul_of_pos_left h'.1 hx
    refine ⟨by linarith only [hp,h.1],?_⟩
    intro e
    have hi : Even i := by obtain ⟨u,hu⟩ := e; exact ⟨u-1,by omega⟩
    linarith only [hp,h.2 hi]

theorem cycle_big (hx : 0 < x) (k : ℕ) (hk : Odd k) (hl : 12 ≤ k+1) :
    ‖cycleVal x k‖ < big x (k+1-12) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 11 ≤ k by omega)
  have hi : Even i := by obtain ⟨u,hu⟩ := hk; exact ⟨u-5, by omega⟩
  rw [show 11+i+1-12 = i by omega,show 11+i = i+6+5 by omega]
  exact (cycle_le x hx (i+6)).trans_lt ((beats_lucas x hx i).2 hi)

theorem pair_big (hx : 0 < x) (k j : ℕ) (hl : 2 ≤ k) (hm : 2 ≤ j)
    (hk : Odd k) (hj : Odd j) (hs : 12 ≤ k+j+2) :
    ‖cycleVal x k‖ * ‖cycleVal x j‖ < big x (k+j+2-12) := by
  have e : ‖cycleVal x k‖ * ‖cycleVal x j‖ <
      innerP (cp x k) (cp x j) :=
    lt_add_of_pos_right _ (mul_pos (fib_pos x hx k) (fib_pos x hx j))
  refine e.trans_le ?_
  have caple (a : ℕ) (p : Pair) (h : 0 < p.1) :
      innerP (cp x (a+5)) p ≤ innerP (cap x a) p :=
    add_le_add (mul_le_mul_of_nonneg_right (cycle_le x hx a) h.le) le_rfl
  have sq : cp x 3 = square x := by
    rw [cp,square_val x hx]; norm_num [square,fib]; ring
  rcases odd_index k hl hk with rfl|⟨u,hu,rfl⟩ <;>
    rcases odd_index j hm hj with rfl|⟨v,hv,rfl⟩
  · omega
  · rw [sq,innerP_comm,show 3+(v+5)+2-12 = v+0-2 by omega]
    exact (caple v _ (square_good x hx).1).trans (four_long x hx v hv 0 (by omega)).le
  · rw [sq,show u+5+3+2-12 = u+0-2 by omega]
    exact (caple u _ (square_good x hx).1).trans (four_long x hx u hu 0 (by omega)).le
  rw [show u+5+(v+5)+2-12 = v+(u+0) by omega]
  refine le_trans ?_ (both_caps x hx u v hu hv 0).1
  simp only [extend,innerP,cp]
  exact add_le_add (mul_le_mul (cycle_le x hx u) (cycle_le x hx v)
    (norm_nonneg _) (cap_good x hx _ hu).1.le) le_rfl

theorem phase (k : ℕ) : I*(-I)^(k+2) = -(I*(-I)^k) := by
  rw [pow_add,neg_sq,I_sq]
  ring

theorem phase₁ : I*(-I)^1 = 1 := by simp

theorem cycle3 (hx : 0 < x) : cycleVal x 3 = ((x^4+4*x^2 : ℝ) : ℂ) := by
  rw [cycle_eq x hx,phase 1,phase₁]
  norm_num [fib, prev]
  ring

theorem mag3 (hx : 0 < x) : ‖cycleVal x 3‖ = x^4+4*x^2 := by
  rw [cycle3 x hx, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem cycle5 (hx : 0 < x) : cycleVal x 5 = ((x^6+6*x^4+9*x^2+4 : ℝ) : ℂ) := by
  rw [cycle_eq x hx,phase 3,phase 1,phase₁]
  norm_num [fib, prev]
  ring

theorem mag5 (hx : 0 < x) : ‖cycleVal x 5‖ = x^6+6*x^4+9*x^2+4 := by
  rw [cycle5 x hx, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem cycle7 (hx : 0 < x) : cycleVal x 7 = ((x^8+8*x^6+20*x^4+16*x^2 : ℝ) : ℂ) := by
  rw [cycle_eq x hx,phase 5,phase 3,phase 1,phase₁]
  norm_num [fib, prev]
  ring

theorem mag7 (hx : 0 < x) : ‖cycleVal x 7‖ = x^8+8*x^6+20*x^4+16*x^2 := by
  rw [cycle7 x hx, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem cycle9 (hx : 0 < x) : cycleVal x 9 = ((x^10+10*x^8+35*x^6+50*x^4+25*x^2+4 : ℝ) : ℂ) := by
  rw [cycle_eq x hx,phase 7,phase 5,phase 3,phase 1,phase₁]
  norm_num [fib, prev]
  ring

theorem mag9 (hx : 0 < x) : ‖cycleVal x 9‖ = x^10+10*x^8+35*x^6+50*x^4+25*x^2+4 := by
  rw [cycle9 x hx, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem cycle_small (hx : 0 < x) (k m : ℕ) (hk : Odd k) (hl : 2 ≤ k) (hu : k+1 < 12) :
    ‖cycleVal x k‖ ≤ limit x m (k+1) := by
  have : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 := by obtain ⟨i,hi⟩ := hk; omega
  rcases this with rfl|rfl|rfl|rfl <;>
    norm_num [mag3 x hx,mag5 x hx,mag7 x hx,mag9 x hx,limit] <;>
    (try split_ifs) <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem pair_small (hx : 0 < x) (k j m : ℕ) (hk : Odd k) (hj : Odd j)
    (hl : 2 ≤ k) (hm : 2 ≤ j) (hu : k+j+2 < 12) :
    ‖cycleVal x k‖ * ‖cycleVal x j‖ ≤ limit x m (k+j+2) := by
  have : k = 3 ∧ j = 3 ∨ k = 3 ∧ j = 5 ∨ k = 5 ∧ j = 3 := by
    obtain ⟨i,hi⟩ := hk; obtain ⟨a,ha⟩ := hj; omega
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [mag3 x hx,mag5 x hx,limit] <;>
    split_ifs <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem regular_fit (hx : 0 < x) (s t : Finset V) (ht : t ⊂ s)
    (b : Prop) (hb : b) (h : RegularValue x b t.card ‖(part G x t).det‖) :
    Fits G x s t := by
  have ht' := card_lt_card ht
  by_cases e : 12 ≤ t.card
  · have he : limit x s.card t.card = big x (t.card-12) := by
      rcases e.eq_or_lt with he|he
      · rw [← he,limit_twelve x _ (by omega)]
      exact limit_large x _ _ he
    suffices lt : ‖(part G x t).det‖ < limit x s.card t.card from
      ⟨lt.le,fun _ eq => (lt.ne eq).elim⟩
    rw [he]
    rcases h with ⟨a,_⟩|⟨k,a,hk,hp,v⟩|⟨k,j,a,hk,hj,hp,v⟩
    · omega
    · rw [v,a]; exact cycle_big x hx _ (hp hb) (by omega)
    rw [v,a]
    exact pair_big x hx _ _ hk hj (hp.mp hb).1 (hp.mp hb).2 (by omega)
  refine ⟨?_, fun hl => by unfold Large at hl; omega⟩
  rcases h with ⟨a,v⟩|⟨k,a,hk,hp,v⟩|⟨k,j,a,hk,hj,hp,v⟩
  · rw [v,a]; exact le_rfl
  · rw [v,a]; exact cycle_small x hx _ _ (hp hb) hk (by omega)
  rw [v,a]
  exact pair_small x hx _ _ _ (hp.mp hb).1 (hp.mp hb).2 hk hj (by omega)

theorem small_closed (i j : ℕ) (hi : Odd i) (hj : Odd j)
    (hl : 2 ≤ i) (hm : 2 ≤ j) (hs : i+j+1 < 12) :
    i = 3 ∧ j = 3 ∨ i = 3 ∧ j = 5 ∨ i = 5 ∧ j = 3 ∨
    i = 3 ∧ j = 7 ∨ i = 7 ∧ j = 3 ∨ i = 5 ∧ j = 5 := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  omega

theorem joined_small (hx : 0 < x) (i j : ℕ) (hi : Odd i) (hj : Odd j)
    (hl : 2 ≤ i) (hm : 2 ≤ j) (hs : i+j+1 < 12) :
    ‖joined x i j‖ ≤ limit x (i+j+1) (i+j+1) := by
  rcases small_closed i j hi hj hl hm hs with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [joined,cycle3 x hx,cycle5 x hx,cycle7 x hx,← ofReal_mul,← ofReal_add,
      ← ofReal_sub,norm_real,Real.norm_eq_abs,abs_le] <;>
    norm_num [limit,fib] <;> constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem loops_small (hx : 0 < x) (i j k : ℕ) (hi : Odd i) (hj : Odd j)
    (hl : 2 ≤ i) (hm : 2 ≤ j) (hs : i+j+k+2 < 12) :
    innerP (extend x (cp x i) k) (cp x j) ≤ limit x (i+j+k+2) (i+j+k+2) := by
  have a : i = 3 ∧ j = 3 ∨ i = 3 ∧ j = 5 ∨ i = 5 ∧ j = 3 := by
    obtain ⟨u,hu⟩ := hi
    obtain ⟨v,hv⟩ := hj
    omega
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    (have a' : k ≤ 3 := by omega) <;> interval_cases k <;> try omega
  all_goals
    norm_num [innerP,extend,step,cp,mag3 x hx,mag5 x hx,limit,fib]
    apply sub_nonneg.mp
    ring_nf
    positivity

def triple (i j k : ℕ) : ℂ :=
  (fib x k : ℂ) * (fib x j * (fib x i *
    (((x : ℂ) + diagD x i + diagD x j + diagD x k)^2 -
      (offD x i + offD x j + offD x k)^2)))

theorem triple_swap (i j k : ℕ) : triple x i j k = triple x j i k := by
  unfold triple
  rw [add_right_comm (x : ℂ),add_comm (offD x i)]
  ring

theorem triple_rot (i j k : ℕ) : triple x i j k = triple x j k i := by
  unfold triple
  rw [add_right_comm (x : ℂ),add_right_comm ((x : ℂ) + diagD x j),
    add_comm (offD x i), add_right_comm (offD x j)]
  ring

theorem tri_le (i j k : ℕ) (y : ℝ) (eq : triple x i j k = y) (hy : 0 ≤ y)
    (hle : y ≤ limit x (i+j+k+2) (i+j+k+2)) :
    ‖triple x i j k‖ ≤ limit x (i+j+k+2) (i+j+k+2) := by
  rwa [eq,norm_real,Real.norm_eq_abs,abs_of_nonneg hy]

theorem zphase : I * (-I)^0 = I := by simp

private theorem tri022 (hx : 0 < x) :
    ‖triple x 0 2 2‖ ≤ limit x 6 6 := by
  refine tri_le x 0 2 2 (x^6 + 7*x^4 + 7*x^2 + 1) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 0,zphase]
    field_simp [nz]
    norm_num [prev,fib]
    ring_nf
  norm_num [limit]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem tri024 (hx : 0 < x) :
    ‖triple x 0 2 4‖ ≤ limit x 8 8 := by
  refine tri_le x 0 2 4 (x^8 + 9*x^6 + 22*x^4 + 16*x^2 + 1) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 2,phase 0,zphase]
    field_simp [nz]
    norm_num [prev,fib]
    ring_nf
  norm_num [limit]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem tri026 (hx : 0 < x) :
    ‖triple x 0 2 6‖ ≤ limit x 10 10 := by
  refine tri_le x 0 2 6 (x^10 + 11*x^8 + 39*x^6 + 51*x^4 + 18*x^2 + 1) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 4,phase 2,phase 0,zphase]
    field_simp [nz]
    norm_num [prev,fib]
    ring_nf
  norm_num [limit]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem tri044 (hx : 0 < x) :
    ‖triple x 0 4 4‖ ≤ limit x 10 10 := by
  refine tri_le x 0 4 4 (x^10 + 11*x^8 + 41*x^6 + 65*x^4 + 43*x^2 + 9) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 2,phase 0,zphase]
    field_simp [nz]
    norm_num [prev,fib]
    ring_nf
  norm_num [limit]

private theorem tri111 (hx : 0 < x) :
    ‖triple x 1 1 1‖ ≤ limit x 5 5 := by
  refine tri_le x 1 1 1 (x^5 + 6*x^3) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase₁]
    field_simp [nz]
    norm_num [prev,fib]
    ring
  norm_num [limit]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem tri113 (hx : 0 < x) :
    ‖triple x 1 1 3‖ ≤ limit x 7 7 := by
  refine tri_le x 1 1 3 (x^7 + 8*x^5 + 15*x^3 + 8*x) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 1,phase₁]
    field_simp [nz]
    norm_num [prev,fib]
    ring
  norm_num [limit]

private theorem tri115 (hx : 0 < x) :
    ‖triple x 1 1 5‖ ≤ limit x 9 9 := by
  refine tri_le x 1 1 5 (x^9 + 10*x^7 + 30*x^5 + 28*x^3) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 3,phase 1,phase₁]
    field_simp [nz]
    norm_num [prev,fib]
    ring
  norm_num [limit]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem tri117 (hx : 0 < x) :
    ‖triple x 1 1 7‖ ≤ limit x 11 11 := by
  refine tri_le x 1 1 7 (x^11 + 12*x^9 + 49*x^7 + 80*x^5 + 45*x^3 + 8*x) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 5,phase 3,phase 1,phase₁]
    field_simp [nz]
    norm_num [prev,fib]
    ring
  norm_num [limit]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem tri133 (hx : 0 < x) :
    ‖triple x 1 3 3‖ ≤ limit x 9 9 := by
  refine tri_le x 1 3 3 (x^9 + 10*x^7 + 32*x^5 + 40*x^3 + 16*x) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 1,phase₁]
    field_simp [nz]
    norm_num [prev,fib]
    ring
  norm_num [limit]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem tri135 (hx : 0 < x) :
    ‖triple x 1 3 5‖ ≤ limit x 11 11 := by
  refine tri_le x 1 3 5 (x^11 + 12*x^9 + 51*x^7 + 94*x^5 + 71*x^3 + 16*x) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 3,phase 1,phase₁]
    field_simp [nz]
    norm_num [prev,fib]
    ring
  norm_num [limit]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem tri222 (hx : 0 < x) :
    ‖triple x 2 2 2‖ ≤ limit x 8 8 := by
  refine tri_le x 2 2 2 (x^8 + 9*x^6 + 24*x^4 + 25*x^2 + 9) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 0,zphase]
    field_simp [nz]
    norm_num [prev,fib]
    ring_nf
  norm_num [limit]

private theorem tri224 (hx : 0 < x) :
    ‖triple x 2 2 4‖ ≤ limit x 10 10 := by
  refine tri_le x 2 2 4 (x^10 + 11*x^8 + 41*x^6 + 62*x^4 + 32*x^2 + 1) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 2,phase 0,zphase]
    field_simp [nz]
    norm_num [prev,fib]
    ring_nf
  norm_num [limit]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem tri333 (hx : 0 < x) :
    ‖triple x 3 3 3‖ ≤ limit x 11 11 := by
  refine tri_le x 3 3 3 (x^11 + 12*x^9 + 51*x^7 + 92*x^5 + 60*x^3) ?_ (by positivity) ?_
  · have nz (v : ℕ) : (fib x v : ℂ) ≠ 0 := by exact_mod_cast (fib_pos x hx _).ne'
    unfold triple diagD offD
    rw [phase 1,phase₁]
    field_simp [nz]
    norm_num [prev,fib]
    ring
  norm_num [limit]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem tri_sorted (hx : 0 < x) (i j k : ℕ) (h₁ : i ≤ j) (h₂ : j ≤ k)
    (h₃ : 0 < i+j) (h₄ : i+j+k+2 < 12)
    (hp : (Even i ↔ Even j) ∧ (Even i ↔ Even k)) :
    ‖triple x i j k‖ ≤ limit x (i+j+k+2) (i+j+k+2) := by
  simp only [Nat.even_iff] at hp
  have p : i ≤ 3 := by omega
  interval_cases i
  · have cases : j = 2 ∧ k = 2 ∨ j = 2 ∧ k = 4 ∨ j = 2 ∧ k = 6 ∨ j = 4 ∧ k = 4 := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact tri022 x hx
    · exact tri024 x hx
    · exact tri026 x hx
    · exact tri044 x hx
  · have cases : j = 1 ∧ k = 1 ∨ j = 1 ∧ k = 3 ∨ j = 1 ∧ k = 5 ∨ j = 1 ∧ k = 7 ∨ j = 3 ∧ k = 3 ∨ j = 3 ∧ k = 5 := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact tri111 x hx
    · exact tri113 x hx
    · exact tri115 x hx
    · exact tri117 x hx
    · exact tri133 x hx
    · exact tri135 x hx
  · have cases : j = 2 ∧ k = 2 ∨ j = 2 ∧ k = 4 := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact tri222 x hx
    · exact tri224 x hx
  · have cases : j = 3 ∧ k = 3 := by omega
    rcases cases with ⟨rfl,rfl⟩
    · exact tri333 x hx

theorem tri_small (hx : 0 < x) (i j k : ℕ) (hs : i+j+k+2 < 12)
    (hp : (Even i ↔ Even j) ∧ (Even i ↔ Even k))
    (h : 0 < i+j ∧ 0 < i+k ∧ 0 < j+k) :
    ‖triple x i j k‖ ≤ limit x (i+j+k+2) (i+j+k+2) := by
  have aux (a b c : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : 0 < a+b)
      (eq : a+b+c = i+j+k) (p : (Even a ↔ Even b) ∧ (Even a ↔ Even c)) :
      ‖triple x a b c‖ ≤ limit x (i+j+k+2) (i+j+k+2) := by
    rw [← eq]
    exact tri_sorted x hx _ _ _ h₁ h₂ h₃ (by omega) p
  by_cases e : i ≤ j
  · by_cases f : j ≤ k
    · exact aux i j k e f h.1 rfl hp
    rw [triple_rot, triple_rot _ j]
    by_cases g : k ≤ i
    · exact aux k i j g e (by omega) (by omega) (by tauto)
    rw [triple_swap]
    exact aux i k j (by omega) (by omega) h.2.1 (by omega) (by tauto)
  by_cases f : i ≤ k
  · rw [triple_swap]
    exact aux j i k (by omega) f (by omega) (by omega) (by tauto)
  rw [triple_rot]
  by_cases g : j ≤ k
  · exact aux j k i g (by omega) h.2.2 (by omega) (by tauto)
  rw [triple_swap]
  exact aux k j i (by omega) (by omega) (by omega) (by omega) (by tauto)

theorem limit_at (i : ℕ) (hi : 12 ≤ i) : limit x i i = big x (i-12) := by
  rcases hi.eq_or_lt with rfl|hl
  · exact limit_twelve x 12 le_rfl
  exact limit_large x _ _ hl

theorem model_bip (hx : 0 < x) (s : Finset V) (h : Model G x s) (hb : G.Colorable 2) :
    ‖(part G x s).det‖ ≤ limit x s.card s.card := by
  rcases h with ⟨a,l,m,nd,hs,hl,hm,h,hp⟩ | ⟨a,b,l,m,r,nd,hs,ht⟩
  · rw [h,figure_det x hx a l m nd,← hs,List.toFinset_card_of_nodup nd,
      List.length_cons,List.length_append]
    change ‖joined x l.length m.length‖ ≤ _
    obtain ⟨el,em⟩ := hp.mp hb
    by_cases e : 12 ≤ l.length+m.length+1
    · rw [limit_at x _ e,show l.length+m.length+1-12 = l.length+m.length-11 by omega]
      exact (even_figure x hx _ _ hl hm el em (by omega)).le
    exact joined_small x hx _ _ el em hl hm (by omega)
  have card := congrArg Finset.card hs
  rw [List.toFinset_card_of_nodup nd] at card
  simp only [List.length_cons,List.length_append] at card
  rcases ht with ⟨hl,hm,h,hp⟩ | ⟨h,hp,hsize⟩
  · obtain ⟨el,em⟩ := hp.mp hb
    rw [h,← card]
    by_cases e : 12 ≤ l.length+m.length+r.length+2
    · rw [limit_at x _ e,show l.length+m.length+r.length+2-12 =
        l.length+m.length+r.length-10 by omega]
      exact (even_loops x hx a b l m r nd hl hm el em (by omega)).1
    refine (loops_majorize x hx a b l m r nd (cp x l.length) (cp x m.length)
      le_rfl le_rfl rfl rfl).trans ?_
    exact loops_small x hx _ _ _ el em hl hm (by omega)
  rw [h]
  by_cases e : 12 ≤ s.card
  · rw [limit_at x _ e]
    exact (theta_same_bound x hx a b l m r nd card (hp.mp hb) hsize e).le
  rw [← card,det_theta x hx a b l m r nd]
  exact tri_small x hx l.length m.length r.length (by omega) (hp.mp hb) hsize

theorem bip_trees (hx : 0 < x) (hg : G.Connected) (he : G.edgeSet.ncard = Fintype.card V + 1)
    (s : Finset V) (hmax : ∀ t, Core G t → t ⊆ s) (h : Model G x s)
    (hr : ∀ t, Core G t → t ⊂ s → ∀ i ∈ t, deg G t i = 2)
    (hne : s ≠ univ) (hb : G.Colorable 2) (hn : 14 ≤ Fintype.card V) :
    ‖(part G x univ).det‖ < goalVal x (Fintype.card V-14) := by
  have aux (t : Finset V) (ht : Core G t) : Fits G x s t := by
    rcases (hmax t ht).eq_or_ssubset with rfl|ht'
    · exact ⟨model_bip G x hx _ h hb,fun _ _ => rfl⟩
    exact regular_fit G x hx s t ht' _ hb (regular_value G x hx hg he t (hr t ht ht'))
  obtain ⟨le,eq⟩ := prune_bip G x hx s aux univ
  have hl : Large s.card (univ : Finset V).card := .inl (by rw [card_univ]; omega)
  have lt := le.lt_of_ne (fun e => hne (eq hl e).symm)
  rwa [card_univ,limit_large x _ _ (by omega),
    show Fintype.card V-12 = Fintype.card V-14+2 by omega,big_eq] at lt

end Bipartite

end Bicyclic

theorem OMA.solution : OMA.R_bicyclic_graph_maximal_energy_R2.H1 := by
  classical
  intro n hn G hG he hc hi x hx
  rw [Bicyclic.det_real, Bicyclic.det_real]
  apply pow_lt_pow_left₀ _ (norm_nonneg _) (by decide)
  rw [Bicyclic.canonical_norm x (by omega) hx, ← Bicyclic.full]
  have e : G.edgeSet.ncard = Fintype.card (Fin n) + 1 := by simpa using he
  obtain ⟨s, hs, hsE, hm⟩ := Bicyclic.exists_core G hG e
  have hmodel := Bicyclic.model_of_maximal G x hG e s hs hsE
  have hreg : ∀ t : Finset (Fin n), Bicyclic.Core G t → t ⊂ s → ∀ i ∈ t, Bicyclic.deg G t i = 2 :=
    fun t => Bicyclic.proper_regular G hG e s t hs
  by_cases all : s = Finset.univ
  · subst s
    rcases hmodel with ⟨a,l,m,nd,hs',hl,hm',h,hp⟩ | ⟨a,b,l,m,r,nd,hs',q⟩
    · rw [h]
      have e₁ := congrArg Finset.card hs'
      rw [List.toFinset_card_of_nodup nd, Finset.card_univ, Fintype.card_fin,
        List.length_cons, List.length_append] at e₁
      exact Bicyclic.figure_strict x hx (by omega) a l m nd hl hm' e₁ (hc.imp_right hp.mp)
    · rcases q with ⟨hl,hm',h,hp⟩ | ⟨h,hp,hsize⟩
      · exact Bicyclic.loops_all x hx (by omega) G hc hi a b l m r nd hs' hl hm' h hp.mp
      · rw [h]
        have card := congrArg Finset.card hs'
        rw [List.toFinset_card_of_nodup nd, Finset.card_univ, Fintype.card_fin] at card
        simp only [List.length_cons, List.length_append] at card
        by_cases same : (Even l.length ↔ Even m.length) ∧ (Even l.length ↔ Even r.length)
        · have e' := Bicyclic.theta_same_bound x hx a b l m r nd card same hsize (by omega)
          rwa [show n-12 = n-14+2 by omega,Bicyclic.big_eq] at e'
        exact Bicyclic.theta_mixed_bound x hx a b l m r nd card same hsize
          (hc.resolve_right (fun hw => same (hp.mp hw))) (by omega)
  by_cases bip : G.Colorable 2
  swap
  · obtain ⟨q,hq,hq',eq⟩ := Bicyclic.exists_scale x hx
    have hr : (q⁻¹)^2 = x * q⁻¹ + 1 := by field_simp; linarith
    apply Bicyclic.bounded_even x q⁻¹ (by positivity) hr hx (by omega) (hc.resolve_right bip) G
    intro t ht
    rw [Bicyclic.lead_alpha x q hq eq hx]
    rcases (hm t ht).eq_or_ssubset with rfl|h
    · exact Bicyclic.model_nonb G x q hq hq' eq hx t hmodel bip
    exact Bicyclic.regular_nonb x q hq hq' eq hx _ _ _ bip
      (Bicyclic.regular_value G x hx hG e t (hreg t ht h))
  simpa only [Fintype.card_fin] using
    Bicyclic.bip_trees G x hx hG e s hm hmodel hreg all bip (by rw [Fintype.card_fin]; omega)

