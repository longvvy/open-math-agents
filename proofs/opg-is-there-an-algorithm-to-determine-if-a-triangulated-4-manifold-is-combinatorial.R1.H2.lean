-- Credit: @longvvy
import OMAReductions.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1
import Mathlib

namespace PachnerH2

open OMA.S_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial
open OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1

/-! ### 1. Primitive recursive combinators and bitmask arithmetic -/

private abbrev Bdd (b : ℕ) (K : Finset (Finset ℕ)) : Prop :=
  ∀ x ∈ K.biUnion id, x < b

private abbrev Step (b : ℕ) (A B : Finset (Finset ℕ)) : Prop :=
  Bdd b A ∧ Bdd b B ∧ (PachnerMove 4 A B ∨ Relabel A B)

private lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private lemma primrec_bool_beq : Primrec₂ (fun (a b : Bool) => a == b) :=
  Primrec.dom_bool₂ _

private def bit (n k : ℕ) : Bool :=
  decide ((n / 2 ^ k) % 2 = 1)

private lemma bit_eq_testBit (n k : ℕ) : bit n k = n.testBit k := by
  rw [bit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have h : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  generalize (n / 2 ^ k) % 2 = r at h ⊢
  interval_cases r <;> rfl

private lemma primrec_bit : Primrec₂ bit :=
  Primrec.eq.decide.comp₂
    (Primrec.nat_mod.comp₂
      (Primrec.nat_div.comp₂ Primrec₂.left (primrec_pow.comp₂ (Primrec₂.const 2) Primrec₂.right))
      (Primrec₂.const 2))
    (Primrec₂.const 1)

private def sumLt (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumLt f n + f n

private lemma sumLt_eq_finset_sum (f : ℕ → ℕ) (n : ℕ) :
    sumLt f n = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp [sumLt]
  | succ n ih => rw [sumLt, ih, Finset.sum_range_succ]

private lemma primrec_sumLt {α : Type*} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ}
    (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => sumLt (f a) (n a)) :=
  (Primrec.nat_rec' hn (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ k ih => simp [sumLt, ih]

private def anyLt (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => anyLt p n || p n

private lemma anyLt_eq_true (p : ℕ → Bool) (n : ℕ) :
    anyLt p n = true ↔ ∃ x < n, p x = true := by
  induction n with
  | zero => simp [anyLt]
  | succ n ih =>
    simp only [anyLt, Bool.or_eq_true, ih, Nat.lt_succ_iff]
    constructor
    · rintro (⟨x, hx, hp⟩ | hp)
      · exact ⟨x, le_of_lt hx, hp⟩
      · exact ⟨n, le_rfl, hp⟩
    · rintro ⟨x, hx, hp⟩
      rcases lt_or_eq_of_le hx with hlt | rfl
      · exact Or.inl ⟨x, hlt, hp⟩
      · exact Or.inr hp

private lemma primrec_anyLt {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) :
    Primrec (fun a => anyLt (p a) (n a)) :=
  (Primrec.nat_rec' hn (Primrec.const false)
    (Primrec.or.comp (Primrec.snd.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ k ih => simp [anyLt, ih]

private def allLt (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allLt p n && p n

private lemma allLt_eq_true (p : ℕ → Bool) (n : ℕ) :
    allLt p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true, ih, Nat.lt_succ_iff]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases lt_or_eq_of_le hx with hlt | rfl
      · exact h1 x hlt
      · exact h2
    · intro h
      exact ⟨fun x hx => h x (le_of_lt hx), h n le_rfl⟩

private lemma primrec_allLt {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) :
    Primrec (fun a => allLt (p a) (n a)) :=
  (Primrec.nat_rec' hn (Primrec.const true)
    (Primrec.and.comp (Primrec.snd.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂).of_eq fun a => by
    induction n a with
    | zero => rfl
    | succ k ih => simp [allLt, ih]

/-! ### 2. Bitmask bijections for bounded finite sets and complexes -/

private def encSet (s : Finset ℕ) : ℕ :=
  s.sum (fun x => 2 ^ x)

private def decSet (b m : ℕ) : Finset ℕ :=
  (Finset.range b).filter (fun x => m.testBit x)

private lemma testBit_two_pow_add {m a : ℕ} (h : m.testBit a = false) (k : ℕ) :
    (2 ^ a + m).testBit k = (decide (k = a) || m.testBit k) := by
  simp only [← bit_eq_testBit, bit] at h ⊢
  have hma : (m / 2 ^ a) % 2 = 0 := by
    have hne : (m / 2 ^ a) % 2 ≠ 1 := by simpa using h
    omega
  rcases lt_trichotomy k a with hlt | rfl | hgt
  · have hk : k ≠ a := ne_of_lt hlt
    have hpow : 2 ^ a = 2 ^ k * 2 ^ (a - k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have heven : 2 ^ (a - k) % 2 = 0 := by
      have hpos : 1 ≤ a - k := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hpos
      rw [hd, pow_succ]
      omega
    have hdiv : (2 ^ a + m) / 2 ^ k = 2 ^ (a - k) + m / 2 ^ k := by
      rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k)]
    rw [hdiv]
    simp only [hk, decide_false, Bool.false_or]
    have hmod : (2 ^ (a - k) + m / 2 ^ k) % 2 = (m / 2 ^ k) % 2 := by omega
    rw [hmod]
  · have hdiv : (2 ^ k + m) / 2 ^ k = 1 + m / 2 ^ k := by
      simpa using Nat.mul_add_div (Nat.two_pow_pos k) 1 m
    rw [hdiv]
    simp only [decide_true, Bool.true_or, decide_eq_true_eq]
    omega
  · have hk : k ≠ a := ne_of_gt hgt
    simp only [hk, decide_false, Bool.false_or]
    have hq : m / 2 ^ a = 2 * (m / 2 ^ (a + 1)) := by
      have h1 : m / 2 ^ (a + 1) = (m / 2 ^ a) / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      omega
    have hm_eq : m = 2 ^ (a + 1) * (m / 2 ^ (a + 1)) + m % 2 ^ a := by
      have h1 := Nat.div_add_mod m (2 ^ a)
      rw [hq] at h1
      have h2 : 2 ^ a * (2 * (m / 2 ^ (a + 1))) = 2 ^ (a + 1) * (m / 2 ^ (a + 1)) := by
        rw [pow_succ]; ring
      omega
    have hrem_lt : 2 ^ a + m % 2 ^ a < 2 ^ (a + 1) := by
      have hlt' : m % 2 ^ a < 2 ^ a := Nat.mod_lt m (Nat.two_pow_pos a)
      rw [pow_succ]
      omega
    have hdiv_succ : (2 ^ a + m) / 2 ^ (a + 1) = m / 2 ^ (a + 1) := by
      have hrew : 2 ^ a + m = 2 ^ (a + 1) * (m / 2 ^ (a + 1)) + (2 ^ a + m % 2 ^ a) := by
        linarith
      rw [hrew, Nat.mul_add_div (Nat.two_pow_pos (a + 1)), Nat.div_eq_of_lt hrem_lt, add_zero]
    have hsub : k = (a + 1) + (k - (a + 1)) := by omega
    have hdiv_k : (2 ^ a + m) / 2 ^ k = m / 2 ^ k := by
      conv_lhs => rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, hdiv_succ]
      conv_rhs => rw [hsub, pow_add, ← Nat.div_div_eq_div_mul]
    rw [hdiv_k]

private lemma testBit_encSet (s : Finset ℕ) (x : ℕ) :
    (encSet s).testBit x = decide (x ∈ s) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [encSet]
  | @insert a s ha ih =>
    rw [encSet, Finset.sum_insert ha]
    change (2 ^ a + encSet s).testBit x = decide (x ∈ insert a s)
    have ha_false : (encSet s).testBit a = false := by
      rw [ih a]; simp [ha]
    rw [testBit_two_pow_add ha_false, ih x]
    simp [Finset.mem_insert]

private lemma sum_two_pow_range (b : ℕ) :
    (∑ x ∈ Finset.range b, 2 ^ x) + 1 = 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma encSet_lt {b : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, x < b) :
    encSet s < 2 ^ b := by
  have hsub : s ⊆ Finset.range b := fun x hx => Finset.mem_range.mpr (hs x hx)
  have hle : encSet s ≤ ∑ x ∈ Finset.range b, 2 ^ x :=
    Finset.sum_le_sum_of_subset hsub
  have hsum := sum_two_pow_range b
  omega

private lemma decSet_encSet {b : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, x < b) :
    decSet b (encSet s) = s := by
  ext x
  simp only [decSet, Finset.mem_filter, Finset.mem_range, testBit_encSet, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hs x h, h⟩⟩

private lemma encSet_decSet {b m : ℕ} (hm : m < 2 ^ b) :
    encSet (decSet b m) = m := by
  apply Nat.eq_of_testBit_eq
  intro x
  rw [testBit_encSet]
  simp only [decSet, Finset.mem_filter, Finset.mem_range]
  by_cases hx : x < b
  · simp [hx]
  · have hfalse : m.testBit x = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (le_of_not_gt hx)))
    simp [hx, hfalse]

private lemma decSet_subset_range (b m : ℕ) : ∀ x ∈ decSet b m, x < b := by
  intro x hx
  exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1

private lemma encSet_injOn (b : ℕ) :
    Set.InjOn encSet {s : Finset ℕ | ∀ x ∈ s, x < b} := by
  intro s1 hs1 s2 hs2 h
  have := congrArg (decSet b) h
  rwa [decSet_encSet hs1, decSet_encSet hs2] at this

private lemma encSet_union_of_disjoint {s t : Finset ℕ} (h : Disjoint s t) :
    encSet (s ∪ t) = encSet s + encSet t :=
  Finset.sum_union h

private lemma encSet_erase {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    encSet (s.erase x) = encSet s - 2 ^ x := by
  have h := Finset.add_sum_erase s (fun y => 2 ^ y) hx
  change 2 ^ x + encSet (s.erase x) = encSet s at h
  omega

private def encCpx (K : Finset (Finset ℕ)) : ℕ :=
  K.sum (fun s => 2 ^ encSet s)

private def decCpx (b c : ℕ) : Finset (Finset ℕ) :=
  (decSet (2 ^ b) c).image (decSet b)

private lemma bdd_iff_forall_mem {b : ℕ} {K : Finset (Finset ℕ)} :
    Bdd b K ↔ ∀ s ∈ K, ∀ x ∈ s, x < b := by
  constructor
  · intro h s hs x hx
    exact h x (mem_vertices.mpr ⟨s, hs, hx⟩)
  · intro h x hx
    obtain ⟨s, hs, hxs⟩ := mem_vertices.mp hx
    exact h s hs x hxs

private lemma encCpx_eq_encSet_image {b : ℕ} {K : Finset (Finset ℕ)} (hK : Bdd b K) :
    encCpx K = encSet (K.image encSet) := by
  unfold encCpx encSet
  rw [Finset.sum_image]
  intro s1 hs1 s2 hs2 h
  exact encSet_injOn b (bdd_iff_forall_mem.mp hK s1 hs1) (bdd_iff_forall_mem.mp hK s2 hs2) h

private lemma encCpx_lt {b : ℕ} {K : Finset (Finset ℕ)} (hK : Bdd b K) :
    encCpx K < 2 ^ (2 ^ b) := by
  rw [encCpx_eq_encSet_image hK]
  apply encSet_lt
  intro m hm
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
  exact encSet_lt (bdd_iff_forall_mem.mp hK s hs)

private lemma decCpx_bdd (b c : ℕ) : Bdd b (decCpx b c) := by
  rw [bdd_iff_forall_mem]
  intro s hs x hx
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hs
  exact decSet_subset_range b m x hx

private lemma decCpx_encCpx {b : ℕ} {K : Finset (Finset ℕ)} (hK : Bdd b K) :
    decCpx b (encCpx K) = K := by
  unfold decCpx
  rw [encCpx_eq_encSet_image hK]
  have hsub : ∀ m ∈ K.image encSet, m < 2 ^ b := by
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
    exact encSet_lt (bdd_iff_forall_mem.mp hK s hs)
  rw [decSet_encSet hsub, Finset.image_image]
  ext s
  simp only [Finset.mem_image, Function.comp_def]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [decSet_encSet (bdd_iff_forall_mem.mp hK t ht)]
  · intro hs
    exact ⟨s, hs, decSet_encSet (bdd_iff_forall_mem.mp hK s hs)⟩

private lemma encCpx_decCpx {b c : ℕ} (hc : c < 2 ^ (2 ^ b)) :
    encCpx (decCpx b c) = c := by
  rw [encCpx_eq_encSet_image (decCpx_bdd b c)]
  have himg : (decCpx b c).image encSet = decSet (2 ^ b) c := by
    unfold decCpx
    rw [Finset.image_image]
    ext m
    simp only [Finset.mem_image, Function.comp_def]
    constructor
    · rintro ⟨m', hm', rfl⟩
      rwa [encSet_decSet (decSet_subset_range (2 ^ b) c m' hm')]
    · intro hm
      exact ⟨m, hm, encSet_decSet (decSet_subset_range (2 ^ b) c m hm)⟩
  rw [himg, encSet_decSet hc]

private lemma mem_decCpx_iff {b c m : ℕ} (hm : m < 2 ^ b) :
    decSet b m ∈ decCpx b c ↔ bit c m = true := by
  rw [bit_eq_testBit]
  unfold decCpx
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m', hm', heq⟩
    have hm'lt : m' < 2 ^ b := Finset.mem_range.mp (Finset.mem_filter.mp hm').1
    have hm'bit : c.testBit m' = true := (Finset.mem_filter.mp hm').2
    have heq' : m' = m := by
      have := congrArg encSet heq
      rwa [encSet_decSet hm'lt, encSet_decSet hm] at this
    rwa [← heq']
  · intro hbit
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hbit⟩, rfl⟩

/-! ### 3. Bounded boolean checkers for Pachner moves and relabellings -/

private def subsetMask (b m1 m2 : ℕ) : Bool :=
  allLt (fun x => !(bit m1 x) || bit m2 x) b

private lemma subsetMask_eq_true (b m1 m2 : ℕ) :
    subsetMask b m1 m2 = true ↔ decSet b m1 ⊆ decSet b m2 := by
  rw [subsetMask, allLt_eq_true]
  constructor
  · intro h x hx
    simp only [decSet, Finset.mem_filter, Finset.mem_range] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hx' := h x hx.1
    rw [bit_eq_testBit, bit_eq_testBit, hx.2] at hx'
    simpa using hx'
  · intro h x hx
    rw [bit_eq_testBit, bit_eq_testBit]
    cases h1 : m1.testBit x with
    | false => simp
    | true =>
      have hmem : x ∈ decSet b m1 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, h1⟩
      have h2 := (Finset.mem_filter.mp (h hmem)).2
      simp [h2]

private def disjointMask (b m1 m2 : ℕ) : Bool :=
  allLt (fun x => !(bit m1 x && bit m2 x)) b

private lemma disjointMask_eq_true (b m1 m2 : ℕ) :
    disjointMask b m1 m2 = true ↔ Disjoint (decSet b m1) (decSet b m2) := by
  rw [disjointMask, allLt_eq_true, Finset.disjoint_left]
  constructor
  · intro h x hx1 hx2
    simp only [decSet, Finset.mem_filter, Finset.mem_range] at hx1 hx2
    have hx' := h x hx1.1
    rw [bit_eq_testBit, bit_eq_testBit, hx1.2, hx2.2] at hx'
    simp at hx'
  · intro h x hx
    rw [bit_eq_testBit, bit_eq_testBit]
    cases h1 : m1.testBit x with
    | false => simp
    | true =>
      cases h2 : m2.testBit x with
      | false => simp
      | true =>
        exfalso
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, h1⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, h2⟩)

private def cardMask (b m : ℕ) : ℕ :=
  sumLt (fun x => if bit m x then 1 else 0) b

private lemma cardMask_eq_card (b m : ℕ) :
    cardMask b m = (decSet b m).card := by
  rw [cardMask, sumLt_eq_finset_sum]
  simp only [bit_eq_testBit, decSet, Finset.card_filter]

private def pachnerWitness (b cA cB mσ mτ : ℕ) : Bool :=
  decide (0 < mσ) && decide (0 < mτ) && disjointMask b mσ mτ &&
    decide (cardMask b mσ + cardMask b mτ = 6) &&
    allLt (fun mf =>
      ((bit cA mf && subsetMask b mσ mf) ==
        anyLt (fun x => bit mτ x && decide (mf = (mσ + mτ) - 2 ^ x)) b)) (2 ^ b) &&
    allLt (fun mf => !(bit cA mf && subsetMask b mτ mf)) (2 ^ b) &&
    allLt (fun mf =>
      (bit cB mf ==
        ((bit cA mf && !(subsetMask b mσ mf)) ||
          anyLt (fun y => bit mσ y && decide (mf = (mσ + mτ) - 2 ^ y)) b))) (2 ^ b)

private def pachnerBool (b cA cB : ℕ) : Bool :=
  anyLt (fun mσ => anyLt (fun mτ => pachnerWitness b cA cB mσ mτ) (2 ^ b)) (2 ^ b)

private lemma nonempty_decSet_iff {b m : ℕ} (hm : m < 2 ^ b) :
    (decSet b m).Nonempty ↔ 0 < m := by
  constructor
  · intro hne
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    obtain ⟨x, hx⟩ := hne
    simp [decSet] at hx
  · intro hpos
    by_contra hemp
    have he : decSet b m = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have h0 := encSet_decSet hm
    rw [he, encSet, Finset.sum_empty] at h0
    omega

private lemma pachnerWitness_eq_true {b cA cB mσ mτ : ℕ}
    (hmσ : mσ < 2 ^ b) (hmτ : mτ < 2 ^ b) :
    pachnerWitness b cA cB mσ mτ = true ↔
      let σ := decSet b mσ
      let τ := decSet b mτ
      let A := decCpx b cA
      let B := decCpx b cB
      σ.Nonempty ∧ τ.Nonempty ∧ Disjoint σ τ ∧ σ.card + τ.card = 6 ∧
      A.filter (fun f => σ ⊆ f) = τ.image (fun x => (σ ∪ τ).erase x) ∧
      (∀ f ∈ A, ¬ τ ⊆ f) ∧
      B = A.filter (fun f => ¬ σ ⊆ f) ∪ σ.image (fun y => (σ ∪ τ).erase y) := by
  set σ := decSet b mσ
  set τ := decSet b mτ
  set A := decCpx b cA
  set B := decCpx b cB
  have hσ_enc : encSet σ = mσ := encSet_decSet hmσ
  have hτ_enc : encSet τ = mτ := encSet_decSet hmτ
  simp only [pachnerWitness, Bool.and_eq_true, decide_eq_true_eq,
    disjointMask_eq_true, cardMask_eq_card, allLt_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, hdisj⟩, hcard⟩, hc1⟩, hc2⟩, hc3⟩
    have hunion : encSet (σ ∪ τ) = mσ + mτ := by
      rw [encSet_union_of_disjoint hdisj, hσ_enc, hτ_enc]
    refine ⟨(nonempty_decSet_iff hmσ).mpr h1, (nonempty_decSet_iff hmτ).mpr h2, hdisj, hcard,
      ?_, ?_, ?_⟩
    · ext f
      by_cases hf_bdd : ∀ x ∈ f, x < b
      · set mf := encSet f
        have hmf_lt : mf < 2 ^ b := encSet_lt hf_bdd
        have hf_eq : decSet b mf = f := decSet_encSet hf_bdd
        have h1' := hc1 mf hmf_lt
        rw [Finset.mem_filter, ← hf_eq, mem_decCpx_iff hmf_lt, ← subsetMask_eq_true,
          ← Bool.and_eq_true, h1', anyLt_eq_true, Finset.mem_image]
        constructor
        · rintro ⟨x, hxlt, hx⟩
          rw [Bool.and_eq_true, decide_eq_true_eq, bit_eq_testBit] at hx
          have hxmem : x ∈ τ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, hx.1⟩
          refine ⟨x, hxmem, ?_⟩
          have hxun : x ∈ σ ∪ τ := Finset.mem_union_right _ hxmem
          have herase_bdd : ∀ z ∈ (σ ∪ τ).erase x, z < b := by
            intro z hz
            rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hz) with h | h
            · exact decSet_subset_range b mσ z h
            · exact decSet_subset_range b mτ z h
          have henc_er : encSet ((σ ∪ τ).erase x) = mf := by
            rw [encSet_erase hxun, hunion, ← hx.2]
          have := congrArg (decSet b) henc_er
          rwa [decSet_encSet herase_bdd] at this
        · rintro ⟨x, hxτ, hfeq⟩
          have hxlt : x < b := decSet_subset_range b mτ x hxτ
          have hxun : x ∈ σ ∪ τ := Finset.mem_union_right _ hxτ
          refine ⟨x, hxlt, ?_⟩
          rw [Bool.and_eq_true, decide_eq_true_eq, bit_eq_testBit]
          refine ⟨(Finset.mem_filter.mp hxτ).2, ?_⟩
          have := congrArg encSet hfeq
          rw [encSet_decSet hmf_lt, encSet_erase hxun, hunion] at this
          exact this.symm
      · constructor
        · intro hf
          exact absurd (bdd_iff_forall_mem.mp (decCpx_bdd b cA) f (Finset.mem_filter.mp hf).1) hf_bdd
        · intro hf
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
          exfalso; apply hf_bdd
          intro z hz
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hz) with h | h
          · exact decSet_subset_range b mσ z h
          · exact decSet_subset_range b mτ z h
    · intro f hf hτsub
      have hfbdd := bdd_iff_forall_mem.mp (decCpx_bdd b cA) f hf
      set mf := encSet f
      have hmf_lt : mf < 2 ^ b := encSet_lt hfbdd
      have h2' := hc2 mf hmf_lt
      have hmem : bit cA mf = true := (mem_decCpx_iff hmf_lt).mp (by rwa [decSet_encSet hfbdd])
      have hsub : subsetMask b mτ mf = true :=
        (subsetMask_eq_true b mτ mf).mpr (by rwa [decSet_encSet hfbdd])
      rw [hmem, hsub] at h2'
      simp at h2'
    · ext f
      by_cases hf_bdd : ∀ x ∈ f, x < b
      · set mf := encSet f
        have hmf_lt : mf < 2 ^ b := encSet_lt hf_bdd
        have hf_eq : decSet b mf = f := decSet_encSet hf_bdd
        have h3' := hc3 mf hmf_lt
        rw [← hf_eq, mem_decCpx_iff hmf_lt, h3', Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', anyLt_eq_true, Finset.mem_union, Finset.mem_filter,
          Finset.mem_image, mem_decCpx_iff hmf_lt]
        have hnsub : subsetMask b mσ mf = false ↔ ¬ σ ⊆ decSet b mf := by
          rw [← subsetMask_eq_true]; cases subsetMask b mσ mf <;> simp
        rw [hnsub]
        apply or_congr Iff.rfl
        constructor
        · rintro ⟨y, hylt, hy⟩
          rw [Bool.and_eq_true, decide_eq_true_eq, bit_eq_testBit] at hy
          have hymem : y ∈ σ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hylt, hy.1⟩
          refine ⟨y, hymem, ?_⟩
          have hyun : y ∈ σ ∪ τ := Finset.mem_union_left _ hymem
          have herase_bdd : ∀ z ∈ (σ ∪ τ).erase y, z < b := by
            intro z hz
            rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hz) with h | h
            · exact decSet_subset_range b mσ z h
            · exact decSet_subset_range b mτ z h
          have henc_er : encSet ((σ ∪ τ).erase y) = mf := by
            rw [encSet_erase hyun, hunion, ← hy.2]
          have := congrArg (decSet b) henc_er
          rwa [decSet_encSet herase_bdd] at this
        · rintro ⟨y, hyσ, hfeq⟩
          have hylt : y < b := decSet_subset_range b mσ y hyσ
          have hyun : y ∈ σ ∪ τ := Finset.mem_union_left _ hyσ
          refine ⟨y, hylt, ?_⟩
          rw [Bool.and_eq_true, decide_eq_true_eq, bit_eq_testBit]
          refine ⟨(Finset.mem_filter.mp hyσ).2, ?_⟩
          have := congrArg encSet hfeq
          rw [encSet_decSet hmf_lt, encSet_erase hyun, hunion] at this
          exact this.symm
      · constructor
        · intro hf
          exact absurd (bdd_iff_forall_mem.mp (decCpx_bdd b cB) f hf) hf_bdd
        · intro hf
          exfalso; apply hf_bdd
          rcases Finset.mem_union.mp hf with h | h
          · exact bdd_iff_forall_mem.mp (decCpx_bdd b cA) f (Finset.mem_filter.mp h).1
          · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
            intro z hz
            rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hz) with h1' | h1'
            · exact decSet_subset_range b mσ z h1'
            · exact decSet_subset_range b mτ z h1'
  · rintro ⟨h1, h2, hdisj, hcard, hc1, hc2, hc3⟩
    have hunion : encSet (σ ∪ τ) = mσ + mτ := by
      rw [encSet_union_of_disjoint hdisj, hσ_enc, hτ_enc]
    refine ⟨⟨⟨⟨⟨⟨(nonempty_decSet_iff hmσ).mp h1, (nonempty_decSet_iff hmτ).mp h2⟩,
      hdisj⟩, hcard⟩, ?_⟩, ?_⟩, ?_⟩
    · intro mf hmf
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true, ← mem_decCpx_iff hmf, subsetMask_eq_true, anyLt_eq_true]
      have hmem_iff : decSet b mf ∈ A ∧ σ ⊆ decSet b mf ↔
          decSet b mf ∈ τ.image (fun x => (σ ∪ τ).erase x) := by
        rw [← Finset.mem_filter, hc1]
      rw [hmem_iff, Finset.mem_image]
      constructor
      · rintro ⟨x, hxτ, hfeq⟩
        have hxlt : x < b := decSet_subset_range b mτ x hxτ
        have hxun : x ∈ σ ∪ τ := Finset.mem_union_right _ hxτ
        refine ⟨x, hxlt, ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, bit_eq_testBit]
        refine ⟨(Finset.mem_filter.mp hxτ).2, ?_⟩
        have := congrArg encSet hfeq
        rw [encSet_decSet hmf, encSet_erase hxun, hunion] at this
        exact this.symm
      · rintro ⟨x, hxlt, hx⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, bit_eq_testBit] at hx
        have hxmem : x ∈ τ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, hx.1⟩
        refine ⟨x, hxmem, ?_⟩
        have hxun : x ∈ σ ∪ τ := Finset.mem_union_right _ hxmem
        have herase_bdd : ∀ z ∈ (σ ∪ τ).erase x, z < b := by
          intro z hz
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hz) with h | h
          · exact decSet_subset_range b mσ z h
          · exact decSet_subset_range b mτ z h
        have henc_er : encSet ((σ ∪ τ).erase x) = mf := by
          rw [encSet_erase hxun, hunion, ← hx.2]
        have := congrArg (decSet b) henc_er
        rwa [decSet_encSet herase_bdd] at this
    · intro mf hmf
      cases hA : bit cA mf with
      | false => simp
      | true =>
        cases hsub : subsetMask b mτ mf with
        | false => simp
        | true =>
          exfalso
          exact hc2 (decSet b mf) ((mem_decCpx_iff hmf).mpr hA)
            ((subsetMask_eq_true b mτ mf).mp hsub)
    · intro mf hmf
      apply Bool.eq_iff_iff.mpr
      rw [← mem_decCpx_iff hmf]
      change decSet b mf ∈ B ↔ _
      rw [hc3, Finset.mem_union, Finset.mem_filter,
        Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← mem_decCpx_iff hmf,
        anyLt_eq_true, Finset.mem_image]
      have hnsub : subsetMask b mσ mf = false ↔ ¬ σ ⊆ decSet b mf := by
        rw [← subsetMask_eq_true]; cases subsetMask b mσ mf <;> simp
      rw [hnsub]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨y, hyσ, hfeq⟩
        have hylt : y < b := decSet_subset_range b mσ y hyσ
        have hyun : y ∈ σ ∪ τ := Finset.mem_union_left _ hyσ
        refine ⟨y, hylt, ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, bit_eq_testBit]
        refine ⟨(Finset.mem_filter.mp hyσ).2, ?_⟩
        have := congrArg encSet hfeq
        rw [encSet_decSet hmf, encSet_erase hyun, hunion] at this
        exact this.symm
      · rintro ⟨y, hylt, hy⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, bit_eq_testBit] at hy
        have hymem : y ∈ σ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hylt, hy.1⟩
        refine ⟨y, hymem, ?_⟩
        have hyun : y ∈ σ ∪ τ := Finset.mem_union_left _ hymem
        have herase_bdd : ∀ z ∈ (σ ∪ τ).erase y, z < b := by
          intro z hz
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hz) with h | h
          · exact decSet_subset_range b mσ z h
          · exact decSet_subset_range b mτ z h
        have henc_er : encSet ((σ ∪ τ).erase y) = mf := by
          rw [encSet_erase hyun, hunion, ← hy.2]
        have := congrArg (decSet b) henc_er
        rwa [decSet_encSet herase_bdd] at this

private lemma pachnerBool_eq_true (b cA cB : ℕ) :
    pachnerBool b cA cB = true ↔ PachnerMove 4 (decCpx b cA) (decCpx b cB) := by
  rw [pachnerBool, anyLt_eq_true]
  constructor
  · rintro ⟨mσ, hmσ, h⟩
    rw [anyLt_eq_true] at h
    obtain ⟨mτ, hmτ, hw⟩ := h
    have hw' := (pachnerWitness_eq_true hmσ hmτ).mp hw
    exact ⟨decSet b mσ, decSet b mτ, hw'⟩
  · rintro ⟨σ, τ, hσ, hτ, hdisj, hcard, hc1, hc2, hc3⟩
    have hu_bdd : ∀ x ∈ σ ∪ τ, x < b := by
      by_cases h1 : 1 < σ.card
      · have hsub : σ ∪ τ ⊆ (decCpx b cB).biUnion id :=
          visible h1 (hc3 ▸ Finset.subset_union_right)
        exact fun x hx => decCpx_bdd b cB x (hsub hx)
      · have h2 : 1 < τ.card := by omega
        have hsub : σ ∪ τ ⊆ (decCpx b cA).biUnion id :=
          visible h2 (hc1 ▸ Finset.filter_subset _ _)
        exact fun x hx => decCpx_bdd b cA x (hsub hx)
    have hσ_bdd : ∀ x ∈ σ, x < b := fun x hx => hu_bdd x (Finset.mem_union_left _ hx)
    have hτ_bdd : ∀ x ∈ τ, x < b := fun x hx => hu_bdd x (Finset.mem_union_right _ hx)
    refine ⟨encSet σ, encSet_lt hσ_bdd, ?_⟩
    rw [anyLt_eq_true]
    refine ⟨encSet τ, encSet_lt hτ_bdd, ?_⟩
    rw [pachnerWitness_eq_true (encSet_lt hσ_bdd) (encSet_lt hτ_bdd)]
    simpa [decSet_encSet hσ_bdd, decSet_encSet hτ_bdd] using
      ⟨hσ, hτ, hdisj, hcard, hc1, hc2, hc3⟩

/-! #### Bounded relabelling checker -/

private def evalFn (b g x : ℕ) : ℕ :=
  (g / b ^ x) % b

private def inVerts (b cA x : ℕ) : Bool :=
  anyLt (fun mf => bit cA mf && bit mf x) (2 ^ b)

private lemma inVerts_eq_true {b cA x : ℕ} (hx : x < b) :
    inVerts b cA x = true ↔ x ∈ (decCpx b cA).biUnion id := by
  rw [inVerts, anyLt_eq_true, mem_vertices]
  constructor
  · rintro ⟨mf, hmf, h⟩
    rw [Bool.and_eq_true, ← mem_decCpx_iff hmf, bit_eq_testBit] at h
    exact ⟨decSet b mf, h.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, h.2⟩⟩
  · rintro ⟨f, hf, hxf⟩
    have hfbdd := bdd_iff_forall_mem.mp (decCpx_bdd b cA) f hf
    refine ⟨encSet f, encSet_lt hfbdd, ?_⟩
    rw [Bool.and_eq_true, ← mem_decCpx_iff (encSet_lt hfbdd), decSet_encSet hfbdd,
      bit_eq_testBit, testBit_encSet, decide_eq_true_eq]
    exact ⟨hf, hxf⟩

private def mapMask (b g mf : ℕ) : ℕ :=
  sumLt (fun x => if bit mf x then 2 ^ evalFn b g x else 0) b

private lemma mapMask_eq_encSet_image {b g mf : ℕ}
    (hinj : Set.InjOn (evalFn b g) (decSet b mf : Set ℕ)) :
    mapMask b g mf = encSet ((decSet b mf).image (evalFn b g)) := by
  rw [mapMask, sumLt_eq_finset_sum, encSet, Finset.sum_image hinj]
  rw [decSet, Finset.sum_filter]
  congr 1
  ext x
  rw [bit_eq_testBit]

private def relabelWitness (b cA cB g : ℕ) : Bool :=
  allLt (fun x =>
    allLt (fun y =>
      !(inVerts b cA x && inVerts b cA y && decide (evalFn b g x = evalFn b g y)) ||
        decide (x = y)) b) b &&
  allLt (fun mg =>
    (bit cB mg == anyLt (fun mf => bit cA mf && decide (mg = mapMask b g mf)) (2 ^ b))) (2 ^ b)

private def relabelBool (b cA cB : ℕ) : Bool :=
  anyLt (fun g => relabelWitness b cA cB g) (b ^ b)

private lemma exists_base_code {b : ℕ} (hb : 0 < b) (f : ℕ → ℕ) (hf : ∀ x < b, f x < b) :
    ∃ g < b ^ b, ∀ x < b, evalFn b g x = f x := by
  have haux : ∀ n ≤ b, ∃ g < b ^ n, ∀ x < n, evalFn b g x = f x := by
    intro n hn
    induction n with
    | zero => exact ⟨0, by simp, fun x hx => by omega⟩
    | succ n ih =>
      obtain ⟨g, hglt, hg⟩ := ih (Nat.le_of_succ_le hn)
      have hfn : f n < b := hf n (Nat.lt_of_succ_le hn)
      refine ⟨g + f n * b ^ n, ?_, ?_⟩
      · have hle : f n + 1 ≤ b := hfn
        calc
          g + f n * b ^ n < b ^ n + f n * b ^ n := Nat.add_lt_add_right hglt _
          _ = (f n + 1) * b ^ n := by ring
          _ ≤ b * b ^ n := Nat.mul_le_mul_right _ hle
          _ = b ^ (n + 1) := by rw [pow_succ, mul_comm]
      · intro x hx
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with hlt | rfl
        · unfold evalFn
          have hpow : b ^ n = b ^ x * (b * b ^ (n - x - 1)) := by
            have hsub : n = x + (1 + (n - x - 1)) := by omega
            conv_lhs => rw [hsub, pow_add, pow_add, pow_one]
          have hrew : g + f n * b ^ n = b ^ x * (f n * (b * b ^ (n - x - 1))) + g := by
            rw [hpow]; ring
          have hdiv : (g + f n * b ^ n) / b ^ x = f n * (b * b ^ (n - x - 1)) + g / b ^ x := by
            rw [hrew, Nat.mul_add_div (Nat.pow_pos hb)]
          rw [hdiv]
          have hmod : (f n * (b * b ^ (n - x - 1)) + g / b ^ x) % b = (g / b ^ x) % b := by
            rw [show f n * (b * b ^ (n - x - 1)) = b * (f n * b ^ (n - x - 1)) by ring,
              Nat.mul_add_mod]
          rw [hmod]
          exact hg x hlt
        · unfold evalFn
          have hrew : g + f x * b ^ x = b ^ x * f x + g := by ring
          rw [hrew, Nat.mul_add_div (Nat.pow_pos hb), Nat.div_eq_of_lt hglt, add_zero,
            Nat.mod_eq_of_lt hfn]
  exact haux b le_rfl

private lemma relabelBool_eq_true (b cA cB : ℕ) :
    relabelBool b cA cB = true ↔ Relabel (decCpx b cA) (decCpx b cB) := by
  set A := decCpx b cA
  set B := decCpx b cB
  rw [relabelBool, anyLt_eq_true]
  constructor
  · rintro ⟨g, _, hw⟩
    simp only [relabelWitness, Bool.and_eq_true, allLt_eq_true] at hw
    obtain ⟨hinj_raw, himg_raw⟩ := hw
    have hinjV : Set.InjOn (evalFn b g) (A.biUnion id : Set ℕ) := by
      intro x hx y hy heq
      have hxlt : x < b := decCpx_bdd b cA x hx
      have hylt : y < b := decCpx_bdd b cA y hy
      have h1 := hinj_raw x hxlt y hylt
      rw [(inVerts_eq_true hxlt).mpr hx, (inVerts_eq_true hylt).mpr hy] at h1
      simpa [heq] using h1
    let eFn : ℕ → ℕ := fun x => if x ∈ A.biUnion id then evalFn b g x else b + x
    have heFn_inj : Function.Injective eFn := by
      intro x y hxy
      dsimp only [eFn] at hxy
      by_cases hx : x ∈ A.biUnion id <;> by_cases hy : y ∈ A.biUnion id
      · simp only [hx, hy, ↓reduceIte] at hxy
        exact hinjV hx hy hxy
      · simp only [hx, hy, ↓reduceIte] at hxy
        have hbpos : 0 < b := lt_of_le_of_lt (Nat.zero_le x) (decCpx_bdd b cA x hx)
        have hlt : evalFn b g x < b := Nat.mod_lt _ hbpos
        omega
      · simp only [hx, hy, ↓reduceIte] at hxy
        have hbpos : 0 < b := lt_of_le_of_lt (Nat.zero_le y) (decCpx_bdd b cA y hy)
        have hlt : evalFn b g y < b := Nat.mod_lt _ hbpos
        omega
      · simp only [hx, hy, ↓reduceIte] at hxy
        omega
    refine ⟨⟨eFn, heFn_inj⟩, ?_⟩
    ext t
    by_cases ht_bdd : ∀ x ∈ t, x < b
    · set mg := encSet t
      have hmg_lt : mg < 2 ^ b := encSet_lt ht_bdd
      have ht_eq : decSet b mg = t := decSet_encSet ht_bdd
      have hB_iff := himg_raw mg hmg_lt
      simp only [beq_iff_eq] at hB_iff
      rw [← ht_eq, mem_decCpx_iff hmg_lt, hB_iff, anyLt_eq_true, Finset.mem_image]
      constructor
      · rintro ⟨mf, hmf_lt, hmf⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, ← mem_decCpx_iff hmf_lt] at hmf
        refine ⟨decSet b mf, hmf.1, ?_⟩
        have hsubV : (decSet b mf : Set ℕ) ⊆ (A.biUnion id : Set ℕ) := by
          intro x hx
          exact mem_vertices.mpr ⟨decSet b mf, hmf.1, hx⟩
        have hmap_eq : (decSet b mf).map ⟨eFn, heFn_inj⟩ = (decSet b mf).image (evalFn b g) := by
          ext y
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hxV : x ∈ A.biUnion id := hsubV hx
            exact ⟨x, hx, by simp only [eFn, hxV, ↓reduceIte]⟩
          · rintro ⟨x, hx, rfl⟩
            have hxV : x ∈ A.biUnion id := hsubV hx
            exact ⟨x, hx, by simp only [eFn, hxV, ↓reduceIte]⟩
        rw [hmap_eq]
        have himg_bdd : ∀ z ∈ (decSet b mf).image (evalFn b g), z < b := by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          have hbpos : 0 < b := lt_of_le_of_lt (Nat.zero_le x) (decSet_subset_range b mf x hx)
          exact Nat.mod_lt _ hbpos
        have henc := (mapMask_eq_encSet_image (hinjV.mono hsubV)).symm.trans hmf.2.symm
        have := congrArg (decSet b) henc
        rwa [decSet_encSet himg_bdd] at this
      · rintro ⟨s, hsA, hseq⟩
        have hsbdd := bdd_iff_forall_mem.mp (decCpx_bdd b cA) s hsA
        set mf := encSet s
        have hmf_lt : mf < 2 ^ b := encSet_lt hsbdd
        have hs_eq : decSet b mf = s := decSet_encSet hsbdd
        refine ⟨mf, hmf_lt, ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, ← mem_decCpx_iff hmf_lt, hs_eq]
        refine ⟨hsA, ?_⟩
        have hsubV : (decSet b mf : Set ℕ) ⊆ (A.biUnion id : Set ℕ) := by
          intro x hx
          rw [hs_eq] at hx
          exact mem_vertices.mpr ⟨s, hsA, hx⟩
        have hmap_eq : s.map ⟨eFn, heFn_inj⟩ = (decSet b mf).image (evalFn b g) := by
          rw [hs_eq]
          ext y
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hxV : x ∈ A.biUnion id := mem_vertices.mpr ⟨s, hsA, hx⟩
            exact ⟨x, hx, by simp only [eFn, hxV, ↓reduceIte]⟩
          · rintro ⟨x, hx, rfl⟩
            have hxV : x ∈ A.biUnion id := mem_vertices.mpr ⟨s, hsA, hx⟩
            exact ⟨x, hx, by simp only [eFn, hxV, ↓reduceIte]⟩
        rw [mapMask_eq_encSet_image (hinjV.mono hsubV), ← hmap_eq, hseq, encSet_decSet hmg_lt]
    · constructor
      · intro htB
        exact absurd (bdd_iff_forall_mem.mp (decCpx_bdd b cB) t htB) ht_bdd
      · intro htImg
        exfalso; apply ht_bdd
        obtain ⟨s, hsA, rfl⟩ := Finset.mem_image.mp htImg
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
        have hxV : x ∈ A.biUnion id := mem_vertices.mpr ⟨s, hsA, hx⟩
        have hbpos : 0 < b := lt_of_le_of_lt (Nat.zero_le x) (decCpx_bdd b cA x hxV)
        change eFn x < b
        simp only [eFn, hxV, ↓reduceIte]
        exact Nat.mod_lt (g / b ^ x) hbpos
  · rintro ⟨e, hB⟩
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · refine ⟨0, by simp, ?_⟩
      simp only [relabelWitness, Bool.and_eq_true, allLt_eq_true, pow_zero, Nat.lt_one_iff]
      refine ⟨fun x hx => by omega, ?_⟩
      intro mg hmg; subst hmg
      rw [beq_iff_eq]
      apply Bool.eq_iff_iff.mpr
      rw [← mem_decCpx_iff (by simp : 0 < 2 ^ 0)]
      change decSet 0 0 ∈ B ↔ _
      rw [hB, Finset.mem_image, anyLt_eq_true]
      simp only [Nat.lt_one_iff, Bool.and_eq_true, decide_eq_true_eq]
      have hd0 : decSet 0 0 = ∅ := by simp [decSet]
      have hmap0 : mapMask 0 0 0 = 0 := by simp [mapMask, sumLt]
      constructor
      · rintro ⟨s, hsA, _⟩
        have hs0 : s = ∅ := by
          ext x
          have hlt := bdd_iff_forall_mem.mp (decCpx_bdd 0 cA) s hsA
          exact ⟨fun hx => absurd (hlt x hx) (Nat.not_lt_zero x), fun hx => by simp at hx⟩
        refine ⟨0, rfl, ?_, by simp [hmap0]⟩
        rw [← mem_decCpx_iff (by simp : 0 < 2 ^ 0), hd0, ← hs0]
        exact hsA
      · rintro ⟨mf, rfl, hmf, _⟩
        rw [← mem_decCpx_iff (by simp : 0 < 2 ^ 0)] at hmf
        refine ⟨decSet 0 0, hmf, ?_⟩
        simp [hd0]
    · let f : ℕ → ℕ := fun x => if x ∈ A.biUnion id then e x else 0
      have hf : ∀ x < b, f x < b := by
        intro x _
        dsimp only [f]
        split_ifs with hx
        · obtain ⟨s, hsA, hxs⟩ := mem_vertices.mp hx
          have hmem : e x ∈ B.biUnion id :=
            mem_vertices.mpr ⟨s.map e, hB ▸ Finset.mem_image_of_mem _ hsA,
              Finset.mem_map.mpr ⟨x, hxs, rfl⟩⟩
          exact decCpx_bdd b cB (e x) hmem
        · exact hbpos
      obtain ⟨g, hglt, hg⟩ := exists_base_code hbpos f hf
      refine ⟨g, hglt, ?_⟩
      simp only [relabelWitness, Bool.and_eq_true, allLt_eq_true]
      have hge : ∀ x ∈ A.biUnion id, evalFn b g x = e x := by
        intro x hx
        rw [hg x (decCpx_bdd b cA x hx)]
        simp only [f, hx, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · intro x hx y hy
        by_cases hxV : x ∈ A.biUnion id <;> by_cases hyV : y ∈ A.biUnion id
        · rw [(inVerts_eq_true hx).mpr hxV, (inVerts_eq_true hy).mpr hyV,
            hge x hxV, hge y hyV]
          by_cases heq : e x = e y
          · simp [e.injective heq]
          · simp [heq]
        · have hfalse : inVerts b cA y = false := by
            cases hy' : inVerts b cA y with
            | false => rfl
            | true => exact absurd ((inVerts_eq_true hy).mp hy') hyV
          simp [hfalse]
        · have hfalse : inVerts b cA x = false := by
            cases hx' : inVerts b cA x with
            | false => rfl
            | true => exact absurd ((inVerts_eq_true hx).mp hx') hxV
          simp [hfalse]
        · have hfalse : inVerts b cA x = false := by
            cases hx' : inVerts b cA x with
            | false => rfl
            | true => exact absurd ((inVerts_eq_true hx).mp hx') hxV
          simp [hfalse]
      · intro mg hmg
        rw [beq_iff_eq]
        apply Bool.eq_iff_iff.mpr
        rw [← mem_decCpx_iff hmg]
        change decSet b mg ∈ B ↔ _
        rw [hB, Finset.mem_image, anyLt_eq_true]
        constructor
        · rintro ⟨s, hsA, hseq⟩
          have hsbdd := bdd_iff_forall_mem.mp (decCpx_bdd b cA) s hsA
          set mf := encSet s
          have hmf_lt : mf < 2 ^ b := encSet_lt hsbdd
          have hs_eq : decSet b mf = s := decSet_encSet hsbdd
          refine ⟨mf, hmf_lt, ?_⟩
          rw [Bool.and_eq_true, decide_eq_true_eq, ← mem_decCpx_iff hmf_lt, hs_eq]
          refine ⟨hsA, ?_⟩
          have hinj_s : Set.InjOn (evalFn b g) (decSet b mf : Set ℕ) := by
            intro x hx y hy hxy
            rw [hs_eq] at hx hy
            rw [hge x (mem_vertices.mpr ⟨s, hsA, hx⟩),
              hge y (mem_vertices.mpr ⟨s, hsA, hy⟩)] at hxy
            exact e.injective hxy
          rw [mapMask_eq_encSet_image hinj_s, hs_eq]
          have himg_eq : s.image (evalFn b g) = s.map e := by
            ext y
            simp only [Finset.mem_image, Finset.mem_map]
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact ⟨x, hx, (hge x (mem_vertices.mpr ⟨s, hsA, hx⟩)).symm⟩
            · rintro ⟨x, hx, rfl⟩
              exact ⟨x, hx, hge x (mem_vertices.mpr ⟨s, hsA, hx⟩)⟩
          rw [himg_eq, hseq, encSet_decSet hmg]
        · rintro ⟨mf, hmf_lt, hmf⟩
          rw [Bool.and_eq_true, decide_eq_true_eq, ← mem_decCpx_iff hmf_lt] at hmf
          refine ⟨decSet b mf, hmf.1, ?_⟩
          have hinj_s : Set.InjOn (evalFn b g) (decSet b mf : Set ℕ) := by
            intro x hx y hy hxy
            rw [hge x (mem_vertices.mpr ⟨decSet b mf, hmf.1, hx⟩),
              hge y (mem_vertices.mpr ⟨decSet b mf, hmf.1, hy⟩)] at hxy
            exact e.injective hxy
          have himg_eq : (decSet b mf).image (evalFn b g) = (decSet b mf).map e := by
            ext y
            simp only [Finset.mem_image, Finset.mem_map]
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact ⟨x, hx, (hge x (mem_vertices.mpr ⟨decSet b mf, hmf.1, hx⟩)).symm⟩
            · rintro ⟨x, hx, rfl⟩
              exact ⟨x, hx, hge x (mem_vertices.mpr ⟨decSet b mf, hmf.1, hx⟩)⟩
          have hmap_bdd : ∀ z ∈ (decSet b mf).map e, z < b := by
            intro z hz
            obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
            have hmem : e x ∈ B.biUnion id :=
              mem_vertices.mpr ⟨(decSet b mf).map e, hB ▸ Finset.mem_image_of_mem _ hmf.1,
                Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
            exact decCpx_bdd b cB (e x) hmem
          have henc : encSet ((decSet b mf).map e) = mg := by
            rw [← himg_eq, ← mapMask_eq_encSet_image hinj_s, ← hmf.2]
          have := congrArg (decSet b) henc
          rwa [decSet_encSet hmap_bdd] at this

/-! ### 4. Symmetric adjacency and bounded graph reachability -/

private def adjBool (b cA cB : ℕ) : Bool :=
  pachnerBool b cA cB || pachnerBool b cB cA || relabelBool b cA cB || relabelBool b cB cA

private lemma adjBool_eq_true (b cA cB : ℕ) :
    adjBool b cA cB = true ↔
      Step b (decCpx b cA) (decCpx b cB) ∨ Step b (decCpx b cB) (decCpx b cA) := by
  simp only [adjBool, Bool.or_eq_true, pachnerBool_eq_true, relabelBool_eq_true]
  have hA : Bdd b (decCpx b cA) := decCpx_bdd b cA
  have hB : Bdd b (decCpx b cB) := decCpx_bdd b cB
  tauto

private def stepVis (b N vis : ℕ) : ℕ :=
  sumLt (fun y =>
    if bit vis y || anyLt (fun x => bit vis x && adjBool b x y) N then 2 ^ y else 0) N

private lemma stepVis_eq_encSet (b N vis : ℕ) :
    stepVis b N vis =
      encSet ((Finset.range N).filter (fun y =>
        bit vis y || anyLt (fun x => bit vis x && adjBool b x y) N)) := by
  rw [stepVis, sumLt_eq_finset_sum, encSet, Finset.sum_filter]

private lemma stepVis_lt (b N vis : ℕ) : stepVis b N vis < 2 ^ N := by
  rw [stepVis_eq_encSet]
  exact encSet_lt (fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1)

private lemma mem_decSet_stepVis {b N vis y : ℕ} :
    y ∈ decSet N (stepVis b N vis) ↔
      y < N ∧ (bit vis y = true ∨ ∃ x < N, bit vis x = true ∧ adjBool b x y = true) := by
  rw [stepVis_eq_encSet, decSet_encSet (fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1)]
  simp only [Finset.mem_filter, Finset.mem_range, Bool.or_eq_true, anyLt_eq_true, Bool.and_eq_true]

private def reachBool (b start target : ℕ) : Bool :=
  let N := 2 ^ (2 ^ b)
  bit ((stepVis b N)^[N] (2 ^ start)) target

private lemma reachBool_sound {b start target : ℕ}
    (hreach : reachBool b start target = true) :
    Relation.EqvGen (Step b) (decCpx b start) (decCpx b target) := by
  set N := 2 ^ (2 ^ b)
  have haux : ∀ k y, bit ((stepVis b N)^[k] (2 ^ start)) y = true →
      Relation.EqvGen (Step b) (decCpx b start) (decCpx b y) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [Function.iterate_zero, id_eq, bit_eq_testBit] at hy
      have hy_eq : y = start := by
        have h1 : (2 ^ start).testBit y = decide (start = y) := Nat.testBit_two_pow
        rw [h1, decide_eq_true_eq] at hy
        exact hy.symm
      rw [hy_eq]
      exact .refl _
    | succ k ih =>
      intro y hy
      rw [Function.iterate_succ_apply'] at hy
      have hy_lt : y < N := by
        by_contra hge
        have hlt := stepVis_lt b N ((stepVis b N)^[k] (2 ^ start))
        rw [bit_eq_testBit] at hy
        have hfalse := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (le_of_not_gt hge)))
        rw [hfalse] at hy
        exact Bool.false_ne_true hy
      have hmem : y ∈ decSet N (stepVis b N ((stepVis b N)^[k] (2 ^ start))) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, by rwa [← bit_eq_testBit]⟩
      rcases (mem_decSet_stepVis.mp hmem).2 with h1 | ⟨x, _, hxvis, hadj⟩
      · exact ih y h1
      · have hpath := ih x hxvis
        rcases (adjBool_eq_true b x y).mp hadj with hstep | hstep
        · exact .trans _ _ _ hpath (.rel _ _ hstep)
        · exact .trans _ _ _ hpath (.symm _ _ (.rel _ _ hstep))
  exact haux N target hreach

private lemma reachBool_complete {b start target : ℕ}
    (hstart : start < 2 ^ (2 ^ b)) (htarget : target < 2 ^ (2 ^ b))
    (hpath : Relation.EqvGen (Step b) (decCpx b start) (decCpx b target)) :
    reachBool b start target = true := by
  set N := 2 ^ (2 ^ b)
  let V : ℕ → ℕ := fun k => (stepVis b N)^[k] (2 ^ start)
  let S : ℕ → Finset ℕ := fun k => decSet N (V k)
  have hV0 : V 0 = 2 ^ start := rfl
  have hVsucc : ∀ k, V (k + 1) = stepVis b N (V k) := fun k =>
    Function.iterate_succ_apply' (stepVis b N) k (2 ^ start)
  have hVlt : ∀ k, V k < 2 ^ N := by
    intro k
    cases k with
    | zero =>
      rw [hV0]
      exact Nat.pow_lt_pow_right (by omega) hstart
    | succ k =>
      rw [hVsucc]
      exact stepVis_lt b N (V k)
  have hmemS : ∀ k y, y ∈ S k ↔ y < N ∧ bit (V k) y = true := by
    intro k y
    simp only [S, decSet, Finset.mem_filter, Finset.mem_range, bit_eq_testBit]
  have hmono : ∀ k, S k ⊆ S (k + 1) := by
    intro k y hy
    have hy' := (hmemS k y).mp hy
    change y ∈ decSet N (V (k + 1))
    rw [hVsucc]
    exact mem_decSet_stepVis.mpr ⟨hy'.1, Or.inl hy'.2⟩
  have hfix_all : ∀ k, S k = S (k + 1) → ∀ m, S (k + m) = S k := by
    intro k hk m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hVeq : V (k + m) = V k := by
        have h1 := congrArg encSet ih
        rwa [encSet_decSet (hVlt (k + m)), encSet_decSet (hVlt k)] at h1
      change decSet N (V (k + m + 1)) = S k
      rw [hVsucc, hVeq, ← hVsucc]
      exact hk.symm
  have hS0 : start ∈ S 0 := by
    rw [hmemS 0 start, hV0, bit_eq_testBit]
    refine ⟨hstart, ?_⟩
    simp
  have hex_fix : ∃ k ≤ N, S k = S (k + 1) := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k ≤ N + 1, k + 1 ≤ (S k).card := by
      intro k hk
      induction k with
      | zero => exact Finset.card_pos.mpr ⟨start, hS0⟩
      | succ k ih =>
        have hlt : S k ⊂ S (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, hno k (by omega)⟩
        have hclt := Finset.card_lt_card hlt
        have := ih (by omega)
        omega
    have hbig := hcard N (by omega)
    have hle : (S N).card ≤ N := by
      calc
        (S N).card ≤ (Finset.range N).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = N := Finset.card_range N
    omega
  obtain ⟨k0, hk0le, hk0fix⟩ := hex_fix
  have hSN_fix : S N = S (N + 1) := by
    have h1 : S N = S k0 := by
      have := hfix_all k0 hk0fix (N - k0)
      rwa [Nat.add_sub_of_le hk0le] at this
    have h2 : S (N + 1) = S k0 := by
      have := hfix_all k0 hk0fix (N + 1 - k0)
      rwa [Nat.add_sub_of_le (by omega)] at this
    rw [h1, h2]
  have hclosed : ∀ x ∈ S N, ∀ y < N, adjBool b x y = true → y ∈ S N := by
    intro x hx y hylt hadj
    rw [hSN_fix]
    change y ∈ decSet N (V (N + 1))
    rw [hVsucc]
    exact mem_decSet_stepVis.mpr ⟨hylt, Or.inr ⟨x, ((hmemS N x).mp hx).1,
      ((hmemS N x).mp hx).2, hadj⟩⟩
  have hind : ∀ {A B : Finset (Finset ℕ)}, Relation.EqvGen (Step b) A B →
      (Bdd b A → encCpx A ∈ S N → Bdd b B ∧ encCpx B ∈ S N) ∧
      (Bdd b B → encCpx B ∈ S N → Bdd b A ∧ encCpx A ∈ S N) := by
    intro A B h
    induction h with
    | rel A B hstep =>
      obtain ⟨hA, hB, hm⟩ := hstep
      have hAlt : encCpx A < N := encCpx_lt hA
      have hBlt : encCpx B < N := encCpx_lt hB
      have hadjAB : adjBool b (encCpx A) (encCpx B) = true := by
        rw [adjBool_eq_true, decCpx_encCpx hA, decCpx_encCpx hB]
        exact Or.inl ⟨hA, hB, hm⟩
      have hadjBA : adjBool b (encCpx B) (encCpx A) = true := by
        rw [adjBool_eq_true, decCpx_encCpx hA, decCpx_encCpx hB]
        exact Or.inr ⟨hA, hB, hm⟩
      exact ⟨fun _ hmem => ⟨hB, hclosed _ hmem _ hBlt hadjAB⟩,
             fun _ hmem => ⟨hA, hclosed _ hmem _ hAlt hadjBA⟩⟩
    | refl A => exact ⟨fun hA hmem => ⟨hA, hmem⟩, fun hA hmem => ⟨hA, hmem⟩⟩
    | symm A B _ ih => exact ⟨ih.2, ih.1⟩
    | trans A M B _ _ ih1 ih2 =>
      exact ⟨fun hA hmem => let ⟨hM, hmemM⟩ := ih1.1 hA hmem; ih2.1 hM hmemM,
             fun hB hmem => let ⟨hM, hmemM⟩ := ih2.2 hB hmem; ih1.2 hM hmemM⟩
  have hstart_in : start ∈ S N := by
    have hsub : ∀ k, S 0 ⊆ S k := by
      intro k
      induction k with
      | zero => exact Finset.Subset.refl _
      | succ k ih => exact ih.trans (hmono k)
    exact hsub N hS0
  have hres := (hind hpath).1 (decCpx_bdd b start) (by rwa [encCpx_decCpx hstart])
  rw [encCpx_decCpx htarget] at hres
  exact ((hmemS N target).mp hres.2).2

/-! ### 5. Primitive recursiveness of all arithmetic checkers -/

private lemma primrec_subsetMask : Primrec (fun p : (ℕ × ℕ) × ℕ => subsetMask p.1.1 p.1.2 p.2) :=
  primrec_allLt (Primrec.fst.comp Primrec.fst)
    (Primrec.or.comp
      (Primrec.not.comp (primrec_bit.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
      (primrec_bit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂

private lemma primrec_disjointMask : Primrec (fun p : (ℕ × ℕ) × ℕ => disjointMask p.1.1 p.1.2 p.2) :=
  primrec_allLt (Primrec.fst.comp Primrec.fst)
    (Primrec.not.comp
      (Primrec.and.comp
        (primrec_bit.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (primrec_bit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂

private lemma primrec_cardMask : Primrec₂ cardMask :=
  (primrec_sumLt Primrec.fst
    (Primrec.cond
      (primrec_bit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const 1)
      (Primrec.const 0)).to₂).to₂.of_eq fun b m => by
    unfold cardMask
    congr 1; ext x; cases bit m x <;> rfl

private lemma primrec_pachnerWitness :
    Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      pachnerWitness p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  let b : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) → ℕ := fun p => p.1.1.1.1
  let cA : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) → ℕ := fun p => p.1.1.1.2
  let cB : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) → ℕ := fun p => p.1.1.2
  let mσ : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) → ℕ := fun p => p.1.2
  let mτ : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) → ℕ := fun p => p.2
  have hb : Primrec b := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hcA : Primrec cA := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hcB : Primrec cB := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmσ : Primrec mσ := Primrec.snd.comp Primrec.fst
  have hmτ : Primrec mτ := Primrec.snd
  have h2b : Primrec (fun p => 2 ^ b p) := primrec_pow.comp (Primrec.const 2) hb
  have hpart1 : Primrec (fun p =>
      decide (0 < mσ p) && decide (0 < mτ p) && disjointMask (b p) (mσ p) (mτ p) &&
        decide (cardMask (b p) (mσ p) + cardMask (b p) (mτ p) = 6)) :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.nat_lt.decide.comp (Primrec.const 0) hmσ)
          (Primrec.nat_lt.decide.comp (Primrec.const 0) hmτ))
        (primrec_disjointMask.comp ((hb.pair hmσ).pair hmτ)))
      (Primrec.eq.decide.comp
        (Primrec.nat_add.comp (primrec_cardMask.comp hb hmσ) (primrec_cardMask.comp hb hmτ))
        (Primrec.const 6))
  have hpart2 : Primrec (fun p =>
      allLt (fun mf =>
        ((bit (cA p) mf && subsetMask (b p) (mσ p) mf) ==
          anyLt (fun x => bit (mτ p) x && decide (mf = (mσ p + mτ p) - 2 ^ x)) (b p)))
        (2 ^ b p)) := by
    apply primrec_allLt h2b
    refine (primrec_bool_beq.comp
      (Primrec.and.comp
        (primrec_bit.comp (hcA.comp Primrec.fst) Primrec.snd)
        (primrec_subsetMask.comp (((hb.comp Primrec.fst).pair (hmσ.comp Primrec.fst)).pair Primrec.snd)))
      (primrec_anyLt (hb.comp Primrec.fst)
        (Primrec.and.comp
          (primrec_bit.comp (hmτ.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (Primrec.eq.decide.comp
            (Primrec.snd.comp Primrec.fst)
            (Primrec.nat_sub.comp
              (Primrec.nat_add.comp (hmσ.comp (Primrec.fst.comp Primrec.fst))
                (hmτ.comp (Primrec.fst.comp Primrec.fst)))
              (primrec_pow.comp (Primrec.const 2) Primrec.snd)))).to₂)).to₂
  have hpart3 : Primrec (fun p =>
      allLt (fun mf => !(bit (cA p) mf && subsetMask (b p) (mτ p) mf)) (2 ^ b p)) := by
    apply primrec_allLt h2b
    refine (Primrec.not.comp
      (Primrec.and.comp
        (primrec_bit.comp (hcA.comp Primrec.fst) Primrec.snd)
        (primrec_subsetMask.comp (((hb.comp Primrec.fst).pair (hmτ.comp Primrec.fst)).pair Primrec.snd)))).to₂
  have hpart4 : Primrec (fun p =>
      allLt (fun mf =>
        (bit (cB p) mf ==
          ((bit (cA p) mf && !(subsetMask (b p) (mσ p) mf)) ||
            anyLt (fun y => bit (mσ p) y && decide (mf = (mσ p + mτ p) - 2 ^ y)) (b p))))
        (2 ^ b p)) := by
    apply primrec_allLt h2b
    refine (primrec_bool_beq.comp
      (primrec_bit.comp (hcB.comp Primrec.fst) Primrec.snd)
      (Primrec.or.comp
        (Primrec.and.comp
          (primrec_bit.comp (hcA.comp Primrec.fst) Primrec.snd)
          (Primrec.not.comp
            (primrec_subsetMask.comp (((hb.comp Primrec.fst).pair (hmσ.comp Primrec.fst)).pair Primrec.snd))))
        (primrec_anyLt (hb.comp Primrec.fst)
          (Primrec.and.comp
            (primrec_bit.comp (hmσ.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
            (Primrec.eq.decide.comp
              (Primrec.snd.comp Primrec.fst)
              (Primrec.nat_sub.comp
                (Primrec.nat_add.comp (hmσ.comp (Primrec.fst.comp Primrec.fst))
                  (hmτ.comp (Primrec.fst.comp Primrec.fst)))
                (primrec_pow.comp (Primrec.const 2) Primrec.snd)))).to₂))).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hpart1 hpart2) hpart3) hpart4

private lemma primrec_pachnerBool : Primrec (fun p : (ℕ × ℕ) × ℕ => pachnerBool p.1.1 p.1.2 p.2) := by
  apply primrec_anyLt (primrec_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
  refine (primrec_anyLt
    (primrec_pow.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    primrec_pachnerWitness.to₂).to₂

private lemma primrec_evalFn : Primrec (fun p : (ℕ × ℕ) × ℕ => evalFn p.1.1 p.1.2 p.2) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
      (primrec_pow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
    (Primrec.fst.comp Primrec.fst)

private lemma primrec_inVerts : Primrec (fun p : (ℕ × ℕ) × ℕ => inVerts p.1.1 p.1.2 p.2) :=
  primrec_anyLt (primrec_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
    (Primrec.and.comp
      (primrec_bit.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (primrec_bit.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂

private lemma primrec_mapMask : Primrec (fun p : (ℕ × ℕ) × ℕ => mapMask p.1.1 p.1.2 p.2) :=
  (primrec_sumLt (Primrec.fst.comp Primrec.fst)
    (Primrec.cond
      (primrec_bit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (primrec_pow.comp (Primrec.const 2)
        (primrec_evalFn.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)))
      (Primrec.const 0)).to₂).of_eq fun p => by
    unfold mapMask
    congr 1; ext x; cases bit p.2 x <;> rfl

private lemma primrec_relabelWitness :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => relabelWitness p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let b : (((ℕ × ℕ) × ℕ) × ℕ) → ℕ := fun p => p.1.1.1
  let cA : (((ℕ × ℕ) × ℕ) × ℕ) → ℕ := fun p => p.1.1.2
  let cB : (((ℕ × ℕ) × ℕ) × ℕ) → ℕ := fun p => p.1.2
  let g : (((ℕ × ℕ) × ℕ) × ℕ) → ℕ := fun p => p.2
  have hb : Primrec b := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hcA : Primrec cA := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hcB : Primrec cB := Primrec.snd.comp Primrec.fst
  have hg : Primrec g := Primrec.snd
  have h2b : Primrec (fun p => 2 ^ b p) := primrec_pow.comp (Primrec.const 2) hb
  have hp1 : Primrec (fun p =>
      allLt (fun x =>
        allLt (fun y =>
          !(inVerts (b p) (cA p) x && inVerts (b p) (cA p) y &&
              decide (evalFn (b p) (g p) x = evalFn (b p) (g p) y)) ||
            decide (x = y)) (b p)) (b p)) := by
    apply primrec_allLt hb
    refine (primrec_allLt (hb.comp Primrec.fst)
      (Primrec.or.comp
        (Primrec.not.comp
          (Primrec.and.comp
            (Primrec.and.comp
              (primrec_inVerts.comp
                (((hb.comp (Primrec.fst.comp Primrec.fst)).pair
                  (hcA.comp (Primrec.fst.comp Primrec.fst))).pair
                  (Primrec.snd.comp Primrec.fst)))
              (primrec_inVerts.comp
                (((hb.comp (Primrec.fst.comp Primrec.fst)).pair
                  (hcA.comp (Primrec.fst.comp Primrec.fst))).pair
                  Primrec.snd)))
            (Primrec.eq.decide.comp
              (primrec_evalFn.comp
                (((hb.comp (Primrec.fst.comp Primrec.fst)).pair
                  (hg.comp (Primrec.fst.comp Primrec.fst))).pair
                  (Primrec.snd.comp Primrec.fst)))
              (primrec_evalFn.comp
                (((hb.comp (Primrec.fst.comp Primrec.fst)).pair
                  (hg.comp (Primrec.fst.comp Primrec.fst))).pair
                  Primrec.snd)))))
        (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂
  have hp2 : Primrec (fun p =>
      allLt (fun mg =>
        (bit (cB p) mg ==
          anyLt (fun mf => bit (cA p) mf && decide (mg = mapMask (b p) (g p) mf)) (2 ^ b p)))
        (2 ^ b p)) := by
    apply primrec_allLt h2b
    refine (primrec_bool_beq.comp
      (primrec_bit.comp (hcB.comp Primrec.fst) Primrec.snd)
      (primrec_anyLt (h2b.comp Primrec.fst)
        (Primrec.and.comp
          (primrec_bit.comp (hcA.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (Primrec.eq.decide.comp
            (Primrec.snd.comp Primrec.fst)
            (primrec_mapMask.comp
              (((hb.comp (Primrec.fst.comp Primrec.fst)).pair
                (hg.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd)))).to₂)).to₂
  exact Primrec.and.comp hp1 hp2

private lemma primrec_relabelBool : Primrec (fun p : (ℕ × ℕ) × ℕ => relabelBool p.1.1 p.1.2 p.2) :=
  primrec_anyLt (primrec_pow.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
    primrec_relabelWitness.to₂

private lemma primrec_adjBool : Primrec (fun p : (ℕ × ℕ) × ℕ => adjBool p.1.1 p.1.2 p.2) := by
  have hswap : Primrec (fun p : (ℕ × ℕ) × ℕ => ((p.1.1, p.2), p.1.2)) :=
    ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair (Primrec.snd.comp Primrec.fst)
  have h1 : Primrec (fun p : (ℕ × ℕ) × ℕ => pachnerBool p.1.1 p.1.2 p.2) := primrec_pachnerBool
  have h2 : Primrec (fun p : (ℕ × ℕ) × ℕ => pachnerBool p.1.1 p.2 p.1.2) :=
    (primrec_pachnerBool.comp hswap).of_eq fun _ => rfl
  have h3 : Primrec (fun p : (ℕ × ℕ) × ℕ => relabelBool p.1.1 p.1.2 p.2) := primrec_relabelBool
  have h4 : Primrec (fun p : (ℕ × ℕ) × ℕ => relabelBool p.1.1 p.2 p.1.2) :=
    (primrec_relabelBool.comp hswap).of_eq fun _ => rfl
  exact (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp h1 h2) h3) h4).of_eq fun _ => rfl

private lemma primrec_stepVis : Primrec (fun p : (ℕ × ℕ) × ℕ => stepVis p.1.1 p.1.2 p.2) :=
  (primrec_sumLt (Primrec.snd.comp Primrec.fst)
    (Primrec.cond
      (Primrec.or.comp
        (primrec_bit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (primrec_anyLt (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.and.comp
            (primrec_bit.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
            (primrec_adjBool.comp
              (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
                Primrec.snd).pair
                (Primrec.snd.comp Primrec.fst)))).to₂))
      (primrec_pow.comp (Primrec.const 2) Primrec.snd)
      (Primrec.const 0)).to₂).of_eq fun p => by
    unfold stepVis
    congr 1; ext y
    cases (bit p.2 y || anyLt (fun x => bit p.2 x && adjBool p.1.1 x y) p.1.2) <;> rfl

private lemma primrec_reachBool : Primrec (fun p : (ℕ × ℕ) × ℕ => reachBool p.1.1 p.1.2 p.2) := by
  let b : (ℕ × ℕ) × ℕ → ℕ := fun p => p.1.1
  let start : (ℕ × ℕ) × ℕ → ℕ := fun p => p.1.2
  let target : (ℕ × ℕ) × ℕ → ℕ := fun p => p.2
  have hb : Primrec b := Primrec.fst.comp Primrec.fst
  have hstart : Primrec start := Primrec.snd.comp Primrec.fst
  have htarget : Primrec target := Primrec.snd
  have hN : Primrec (fun p => 2 ^ (2 ^ b p)) :=
    primrec_pow.comp (Primrec.const 2) (primrec_pow.comp (Primrec.const 2) hb)
  have hiter : Primrec (fun p => (stepVis (b p) (2 ^ (2 ^ b p)))^[2 ^ (2 ^ b p)] (2 ^ start p)) :=
    Primrec.nat_iterate hN (primrec_pow.comp (Primrec.const 2) hstart)
      (primrec_stepVis.comp (((hb.comp Primrec.fst).pair (hN.comp Primrec.fst)).pair Primrec.snd)).to₂
  exact primrec_bit.comp hiter htarget

/-! ### 6. Canonical compression of `List (List ℕ)` and final `testFn` -/

private def memList (l : List ℕ) (x : ℕ) : Bool :=
  l.foldr (fun a acc => decide (a = x) || acc) false

private lemma memList_eq_true (l : List ℕ) (x : ℕ) :
    memList l x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memList]
  | cons a t ih =>
    simp only [memList, List.foldr_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons] at ih ⊢
    rw [ih, eq_comm]

private lemma primrec_memList : Primrec₂ memList :=
  (Primrec.list_foldr Primrec.fst (Primrec.const false)
    (Primrec.or.comp
      (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

private def dedupList (l : List ℕ) : List ℕ :=
  l.foldr (fun x acc => if memList acc x then acc else x :: acc) []

private lemma dedupList_nil : dedupList [] = [] := rfl

private lemma dedupList_cons (a : ℕ) (t : List ℕ) :
    dedupList (a :: t) = if memList (dedupList t) a then dedupList t else a :: dedupList t := rfl

private lemma mem_dedupList (l : List ℕ) (x : ℕ) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l generalizing x with
  | nil => simp [dedupList_nil]
  | cons a t ih =>
    rw [dedupList_cons]
    split_ifs with h
    · have ha : a ∈ t := (ih a).mp ((memList_eq_true _ _).mp h)
      simp only [List.mem_cons]
      exact ⟨fun hx => Or.inr ((ih x).mp hx), fun hx => by
        rcases hx with hxa | hx
        · rw [hxa]; exact (ih a).mpr ha
        · exact (ih x).mpr hx⟩
    · simp only [List.mem_cons]
      rw [ih x]

private lemma nodup_dedupList (l : List ℕ) : (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList_nil]
  | cons a t ih =>
    rw [dedupList_cons]
    split_ifs with h
    · exact ih
    · refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hmem
      exact h ((memList_eq_true _ _).mpr hmem)

private lemma primrec_dedupList : Primrec dedupList :=
  (Primrec.list_foldr Primrec.id (Primrec.const [])
    (Primrec.cond
      (primrec_memList.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂).of_eq
    fun l => by
      induction l with
      | nil => rfl
      | cons a t ih =>
        dsimp only [id_eq] at ih ⊢
        rw [List.foldr_cons, ih, dedupList_cons]
        cases memList (dedupList t) a <;> rfl

private def idxOf (v : List ℕ) (x : ℕ) : ℕ :=
  v.foldr (fun a acc => if a = x then 0 else acc + 1) 0

private lemma idxOf_cons (a : ℕ) (t : List ℕ) (x : ℕ) :
    idxOf (a :: t) x = if a = x then 0 else idxOf t x + 1 := rfl

private lemma idxOf_lt_length {v : List ℕ} {x : ℕ} (hx : x ∈ v) :
    idxOf v x < v.length := by
  induction v with
  | nil => simp at hx
  | cons a t ih =>
    rw [idxOf_cons, List.length_cons]
    split_ifs with h
    · omega
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact absurd rfl h
      · have := ih ht
        omega

private lemma getElem?_idxOf {v : List ℕ} {x : ℕ} (hx : x ∈ v) :
    v[idxOf v x]? = some x := by
  induction v with
  | nil => simp at hx
  | cons a t ih =>
    rw [idxOf_cons]
    split_ifs with h
    · subst h; simp
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact absurd rfl h
      · simpa using ih ht

private lemma idxOf_injOn (v : List ℕ) : Set.InjOn (idxOf v) {x | x ∈ v} := by
  intro x hx y hy hxy
  have h1 := getElem?_idxOf hx
  have h2 := getElem?_idxOf hy
  rw [hxy] at h1
  exact Option.some.inj (h1.symm.trans h2)

private lemma primrec_idxOf : Primrec₂ idxOf :=
  (Primrec.list_foldr Primrec.fst (Primrec.const 0)
    (Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.const 0)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).to₂).to₂

private def encListSet (l : List ℕ) : ℕ :=
  (dedupList l).foldr (fun x acc => 2 ^ x + acc) 0

private lemma encListSet_eq_encSet (l : List ℕ) : encListSet l = encSet l.toFinset := by
  have haux : ∀ d : List ℕ, d.Nodup → d.foldr (fun x acc => 2 ^ x + acc) 0 = encSet d.toFinset := by
    intro d hd
    induction d with
    | nil => simp [encSet]
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
      simp only [List.foldr_cons, List.toFinset_cons, encSet]
      rw [Finset.sum_insert (by simpa using ha)]
      congr 1
      exact ih ht
  rw [encListSet, haux _ (nodup_dedupList l)]
  congr 1
  ext x
  simp [mem_dedupList]

private lemma primrec_encListSet : Primrec encListSet :=
  Primrec.list_foldr primrec_dedupList (Primrec.const 0)
    (Primrec.nat_add.comp
      (primrec_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

private def encListCpx (L : List (List ℕ)) : ℕ :=
  encListSet (L.map encListSet)

private lemma encListCpx_eq_encCpx {b : ℕ} {L : List (List ℕ)} (hL : Bdd b (decode L)) :
    encListCpx L = encCpx (decode L) := by
  rw [encListCpx, encListSet_eq_encSet, encCpx_eq_encSet_image hL]
  congr 1
  ext m
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, decode]
  constructor
  · rintro ⟨f, hfL, rfl⟩
    exact ⟨f.toFinset, ⟨f, hfL, rfl⟩, (encListSet_eq_encSet f).symm⟩
  · rintro ⟨s, ⟨f, hfL, rfl⟩, rfl⟩
    exact ⟨f, hfL, encListSet_eq_encSet f⟩

private lemma primrec_encListCpx : Primrec encListCpx :=
  primrec_encListSet.comp (Primrec.list_map Primrec.id (primrec_encListSet.comp Primrec.snd).to₂)

private def sphere4Code : ℕ :=
  encCpx (sphere 4)

private def testFn (p : List (List ℕ) × ℕ) : Bool :=
  let L := p.1
  let b := p.2
  let v := dedupList L.flatten
  decide (6 ≤ b) && decide (v.length ≤ b) &&
    reachBool b (encListCpx (L.map (List.map (idxOf v)))) sphere4Code

private lemma primrec_testFn : Primrec testFn := by
  have hL : Primrec (fun p : List (List ℕ) × ℕ => p.1) := Primrec.fst
  have hb : Primrec (fun p : List (List ℕ) × ℕ => p.2) := Primrec.snd
  have hv : Primrec (fun p : List (List ℕ) × ℕ => dedupList p.1.flatten) :=
    primrec_dedupList.comp (Primrec.list_flatten.comp hL)
  have hinner : Primrec₂ (fun (p : List (List ℕ) × ℕ) (f : List ℕ) =>
      f.map (idxOf (dedupList p.1.flatten))) :=
    (Primrec.list_map Primrec.snd
      (primrec_idxOf.comp (hv.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂).to₂
  have hcanon : Primrec (fun p : List (List ℕ) × ℕ =>
      p.1.map (List.map (idxOf (dedupList p.1.flatten)))) :=
    Primrec.list_map hL hinner
  exact (Primrec.and.comp
    (Primrec.and.comp
      (Primrec.nat_le.decide.comp (Primrec.const 6) hb)
      (Primrec.nat_le.decide.comp (Primrec.list_length.comp hv) hb))
    (primrec_reachBool.comp
      ((hb.pair (primrec_encListCpx.comp hcanon)).pair (Primrec.const sphere4Code)))).of_eq fun _ => rfl

/-! ### 7. Connecting `testFn` to `H2` -/

private lemma extend_injOn_perm (s : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f (s : Set ℕ)) :
    ∃ e : Equiv.Perm ℕ, ∀ x ∈ s, e x = f x := by
  set t := s.image f
  set N := (s ∪ t).sup id + 1
  have hsN : s ⊆ Finset.range N := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_union_left _ hx)))
  have htN : t ⊆ Finset.range N := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_union_right _ hx)))
  have hcard : (Finset.range N \ s).card = (Finset.range N \ t).card := by
    rw [Finset.card_sdiff_of_subset hsN, Finset.card_sdiff_of_subset htN,
      Finset.card_image_of_injOn hf]
  let g1 : {x // x ∈ s} ≃ {y // y ∈ t} :=
    Equiv.ofBijective (fun x => ⟨f x.1, Finset.mem_image_of_mem f x.2⟩) ⟨
      fun x1 x2 h => Subtype.ext (hf x1.2 x2.2 (congrArg Subtype.val h)),
      fun y => let ⟨x, hx, hfx⟩ := Finset.mem_image.mp y.2; ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
  let g2 : {x // x ∈ Finset.range N \ s} ≃ {y // y ∈ Finset.range N \ t} :=
    Finset.equivOfCardEq hcard
  let toFun : ℕ → ℕ := fun x =>
    if hx : x ∈ s then (g1 ⟨x, hx⟩).1
    else if hx2 : x ∈ Finset.range N \ s then (g2 ⟨x, hx2⟩).1
    else x
  let invFun : ℕ → ℕ := fun y =>
    if hy : y ∈ t then (g1.symm ⟨y, hy⟩).1
    else if hy2 : y ∈ Finset.range N \ t then (g2.symm ⟨y, hy2⟩).1
    else y
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    dsimp only [toFun, invFun]
    by_cases hx : x ∈ s
    · simp only [hx, ↓reduceDIte]
      have hy : (g1 ⟨x, hx⟩).1 ∈ t := (g1 ⟨x, hx⟩).2
      simp only [hy, ↓reduceDIte]
      exact congrArg Subtype.val (g1.symm_apply_apply ⟨x, hx⟩)
    · simp only [hx, ↓reduceDIte]
      by_cases hx2 : x ∈ Finset.range N \ s
      · simp only [hx2, ↓reduceDIte]
        have hy2 : (g2 ⟨x, hx2⟩).1 ∈ Finset.range N \ t := (g2 ⟨x, hx2⟩).2
        have hny : (g2 ⟨x, hx2⟩).1 ∉ t := (Finset.mem_sdiff.mp hy2).2
        simp only [hny, hy2, ↓reduceDIte]
        exact congrArg Subtype.val (g2.symm_apply_apply ⟨x, hx2⟩)
      · simp only [hx2, ↓reduceDIte]
        have hny : x ∉ t := fun hxt => hx2 (Finset.mem_sdiff.mpr ⟨htN hxt, hx⟩)
        have hny2 : x ∉ Finset.range N \ t := fun h => hx2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, hx⟩)
        simp only [hny, hny2, ↓reduceDIte]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    dsimp only [toFun, invFun]
    by_cases hy : y ∈ t
    · simp only [hy, ↓reduceDIte]
      have hx : (g1.symm ⟨y, hy⟩).1 ∈ s := (g1.symm ⟨y, hy⟩).2
      simp only [hx, ↓reduceDIte]
      exact congrArg Subtype.val (g1.apply_symm_apply ⟨y, hy⟩)
    · simp only [hy, ↓reduceDIte]
      by_cases hy2 : y ∈ Finset.range N \ t
      · simp only [hy2, ↓reduceDIte]
        have hx2 : (g2.symm ⟨y, hy2⟩).1 ∈ Finset.range N \ s := (g2.symm ⟨y, hy2⟩).2
        have hnx : (g2.symm ⟨y, hy2⟩).1 ∉ s := (Finset.mem_sdiff.mp hx2).2
        simp only [hnx, hx2, ↓reduceDIte]
        exact congrArg Subtype.val (g2.apply_symm_apply ⟨y, hy2⟩)
      · simp only [hy2, ↓reduceDIte]
        have hnx : y ∉ s := fun hys => hy2 (Finset.mem_sdiff.mpr ⟨hsN hys, hy⟩)
        have hnx2 : y ∉ Finset.range N \ s := fun h => hy2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, hy⟩)
        simp only [hnx, hnx2, ↓reduceDIte]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
  intro x hx
  change toFun x = f x
  simp only [toFun, hx, ↓reduceDIte, g1]
  rfl

private lemma sphere4_vertices : (sphere 4).biUnion id = Finset.range 6 := by
  ext x
  simp only [mem_vertices, sphere, Finset.mem_powersetCard, Finset.mem_range]
  constructor
  · rintro ⟨f, ⟨hf, _⟩, hxf⟩
    exact Finset.mem_range.mp (hf hxf)
  · intro hx
    let y : ℕ := if x = 0 then 1 else 0
    have hy : y ∈ Finset.range 6 := by
      simp only [y, Finset.mem_range]; split_ifs <;> omega
    have hxy : x ≠ y := by
      dsimp only [y]; split_ifs <;> omega
    refine ⟨(Finset.range 6).erase y, ⟨Finset.erase_subset y _, ?_⟩,
      Finset.mem_erase.mpr ⟨hxy, Finset.mem_range.mpr hx⟩⟩
    rw [Finset.card_erase_of_mem hy, Finset.card_range]

private lemma card_vertices_le_of_bdd_perm {K : Finset (Finset ℕ)} {b : ℕ} {e : Equiv.Perm ℕ}
    (hb : Bdd b (K.image (Finset.map e.toEmbedding))) :
    (K.biUnion id).card ≤ b := by
  have hsub : (K.biUnion id).map e.toEmbedding ⊆ Finset.range b := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨f, hf, hxf⟩ := mem_vertices.mp hx
    exact Finset.mem_range.mpr (hb (e x) (mem_vertices.mpr
      ⟨f.map e.toEmbedding, Finset.mem_image_of_mem _ hf, Finset.mem_map.mpr ⟨x, hxf, rfl⟩⟩))
  calc
    (K.biUnion id).card = ((K.biUnion id).map e.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ (Finset.range b).card := Finset.card_le_card hsub
    _ = b := Finset.card_range b

private lemma decode_vertices (L : List (List ℕ)) :
    (decode L).biUnion id = (dedupList L.flatten).toFinset := by
  ext x
  simp only [mem_vertices, decode, List.mem_toFinset, List.mem_map, mem_dedupList,
    List.mem_flatten]
  constructor
  · rintro ⟨s, ⟨f, hfL, rfl⟩, hxs⟩
    exact ⟨f, hfL, List.mem_toFinset.mp hxs⟩
  · rintro ⟨f, hfL, hxf⟩
    exact ⟨f.toFinset, ⟨f, hfL, rfl⟩, List.mem_toFinset.mpr hxf⟩

private lemma dedup_length_eq_card (L : List (List ℕ)) :
    (dedupList L.flatten).length = ((decode L).biUnion id).card := by
  rw [decode_vertices, List.toFinset_card_of_nodup (nodup_dedupList L.flatten)]

private lemma canon_perm (L : List (List ℕ)) :
    ∃ e : Equiv.Perm ℕ,
      decode (L.map (List.map (idxOf (dedupList L.flatten)))) =
        (decode L).image (Finset.map e.toEmbedding) ∧
      ∀ x ∈ (decode (L.map (List.map (idxOf (dedupList L.flatten))))).biUnion id,
        x < (dedupList L.flatten).length := by
  set v := dedupList L.flatten
  have hinj : Set.InjOn (idxOf v) (((decode L).biUnion id) : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, decode_vertices, List.mem_toFinset] at hx hy
    exact idxOf_injOn v hx hy hxy
  obtain ⟨e, he⟩ := extend_injOn_perm ((decode L).biUnion id) (idxOf v) hinj
  have hdec : decode (L.map (List.map (idxOf v))) = (decode L).image (Finset.map e.toEmbedding) := by
    ext s
    simp only [decode, List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨f, hfL, rfl⟩, rfl⟩
      refine ⟨f.toFinset, ⟨f, hfL, rfl⟩, ?_⟩
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨x, hxf, rfl⟩
        have hxV : x ∈ (decode L).biUnion id :=
          mem_vertices.mpr ⟨f.toFinset, List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hfL, rfl⟩),
            List.mem_toFinset.mpr hxf⟩
        exact ⟨x, hxf, (he x hxV).symm⟩
      · rintro ⟨x, hxf, rfl⟩
        have hxV : x ∈ (decode L).biUnion id :=
          mem_vertices.mpr ⟨f.toFinset, List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hfL, rfl⟩),
            List.mem_toFinset.mpr hxf⟩
        exact ⟨x, hxf, he x hxV⟩
    · rintro ⟨_, ⟨f, hfL, rfl⟩, rfl⟩
      refine ⟨f.map (idxOf v), ⟨f, hfL, rfl⟩, ?_⟩
      ext y
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hxf, rfl⟩
        have hxV : x ∈ (decode L).biUnion id :=
          mem_vertices.mpr ⟨f.toFinset, List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hfL, rfl⟩),
            List.mem_toFinset.mpr hxf⟩
        exact ⟨x, hxf, he x hxV⟩
      · rintro ⟨x, hxf, rfl⟩
        have hxV : x ∈ (decode L).biUnion id :=
          mem_vertices.mpr ⟨f.toFinset, List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hfL, rfl⟩),
            List.mem_toFinset.mpr hxf⟩
        exact ⟨x, hxf, (he x hxV).symm⟩
  refine ⟨e, hdec, ?_⟩
  intro x hx
  rw [mem_vertices] at hx
  obtain ⟨s, hs, hxs⟩ := hx
  simp only [decode, List.mem_toFinset, List.mem_map] at hs
  obtain ⟨_, ⟨f, hfL, rfl⟩, rfl⟩ := hs
  obtain ⟨y, hyf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hxs)
  exact idxOf_lt_length ((mem_dedupList _ _).mpr (List.mem_flatten.mpr ⟨f, hfL, hyf⟩))

private lemma map_one_eq_self (K : Finset (Finset ℕ)) :
    K.image (Finset.map (1 : Equiv.Perm ℕ).toEmbedding) = K := by
  have h1 : Finset.map (1 : Equiv.Perm ℕ).toEmbedding = id := by
    funext a
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right, id_eq]
  rw [h1, Finset.image_id]

private lemma testFn_spec (L : List (List ℕ)) (b : ℕ) :
    testFn (L, b) = true ↔
      ∃ i j : Equiv.Perm ℕ,
        Bdd b ((decode L).image (Finset.map i.toEmbedding)) ∧
        Bdd b ((sphere 4).image (Finset.map j.toEmbedding)) ∧
        Relation.EqvGen (Step b)
          ((decode L).image (Finset.map i.toEmbedding))
          ((sphere 4).image (Finset.map j.toEmbedding)) := by
  set v := dedupList L.flatten
  set Lc := L.map (List.map (idxOf v))
  obtain ⟨e, he_dec, he_bdd⟩ := canon_perm L
  simp only [testFn, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hb6, hvb⟩, hreach⟩
    have hLc_bdd : Bdd b (decode Lc) := fun x hx => lt_of_lt_of_le (he_bdd x hx) hvb
    have hS4_bdd : Bdd b (sphere 4) := by
      intro x hx
      rw [sphere4_vertices, Finset.mem_range] at hx
      omega
    have hstart_eq : encListCpx Lc = encCpx (decode Lc) := encListCpx_eq_encCpx hLc_bdd
    have hpath := reachBool_sound hreach
    rw [hstart_eq, decCpx_encCpx hLc_bdd, sphere4Code, decCpx_encCpx hS4_bdd] at hpath
    refine ⟨e, 1, ?_, ?_, ?_⟩
    · rwa [← he_dec]
    · rwa [map_one_eq_self]
    · rwa [← he_dec, map_one_eq_self]
  · rintro ⟨i, j, hi, hj, hpath⟩
    have hb6 : 6 ≤ b := by
      have hcard := card_vertices_le_of_bdd_perm hj
      rw [sphere4_vertices, Finset.card_range] at hcard
      exact hcard
    have hvb : v.length ≤ b := by
      rw [dedup_length_eq_card]
      exact card_vertices_le_of_bdd_perm hi
    have hLc_bdd : Bdd b (decode Lc) := fun x hx => lt_of_lt_of_le (he_bdd x hx) hvb
    have hS4_bdd : Bdd b (sphere 4) := by
      intro x hx
      rw [sphere4_vertices, Finset.mem_range] at hx
      omega
    have he_bdd' : Bdd b ((decode L).image (Finset.map e.toEmbedding)) := by
      rwa [← he_dec]
    have h1_bdd : Bdd b ((sphere 4).image (Finset.map (1 : Equiv.Perm ℕ).toEmbedding)) := by
      rwa [map_one_eq_self]
    have hpath' : Relation.EqvGen (Step b) (decode Lc) (sphere 4) := by
      rw [he_dec, ← map_one_eq_self (sphere 4)]
      exact .trans _ _ _ (change_names he_bdd' hi) (.trans _ _ _ hpath (change_names hj h1_bdd))
    refine ⟨⟨hb6, hvb⟩, ?_⟩
    have hstart_eq : encListCpx Lc = encCpx (decode Lc) := encListCpx_eq_encCpx hLc_bdd
    rw [hstart_eq]
    have hstart_lt : encCpx (decode Lc) < 2 ^ (2 ^ b) := encCpx_lt hLc_bdd
    have htarget_lt : sphere4Code < 2 ^ (2 ^ b) := encCpx_lt hS4_bdd
    apply reachBool_complete hstart_lt htarget_lt
    rwa [decCpx_encCpx hLc_bdd, sphere4Code, decCpx_encCpx hS4_bdd]

theorem h2_proof : H2 :=
  ⟨testFn, primrec_testFn.to_comp, testFn_spec⟩

end PachnerH2

theorem OMA.solution :
    OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1.H2 :=
  PachnerH2.h2_proof
