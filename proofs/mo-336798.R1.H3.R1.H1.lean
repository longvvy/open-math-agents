-- Credit: @longvvy
import OMAReductions.R_mo_336798_R1_H3_R1

namespace OMA.P_mo_336798_R1_H3_R1_H1

open Finset

section KreinZeroTensor

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def adjI (x y : Fin n) : ℤ :=
  if G.Adj x y then 1 else 0

private def delI (x y : Fin n) : ℤ :=
  if x = y then 1 else 0

private lemma adjI_symm (x y : Fin n) : adjI G x y = adjI G y x := by
  simp [adjI, G.adj_comm]

private lemma adjI_self (x : Fin n) : adjI G x x = 0 := by
  simp [adjI]

private lemma delI_symm (x y : Fin n) : delI x y = delI y x := by
  simp [delI, eq_comm]

private lemma sum_delI (x : Fin n) : ∑ y : Fin n, delI x y = 1 := by
  simp [delI]

private lemma sum_adjI_mul_delI (x y : Fin n) :
    ∑ w : Fin n, adjI G x w * delI w y = adjI G x y := by
  simp [delI]

private lemma sum_delI_mul_adjI (x y : Fin n) :
    ∑ w : Fin n, delI x w * adjI G w y = adjI G x y := by
  simp [delI]

private lemma sum_delI_mul_delI (x y : Fin n) :
    ∑ w : Fin n, delI x w * delI w y = delI x y := by
  simp [delI]

private lemma sum_adjI {k : ℕ}
    (hreg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k) (x : Fin n) :
    ∑ y : Fin n, adjI G x y = (k : ℤ) := by
  have hcard : (Finset.univ.filter (fun v : Fin n => G.Adj v x)).card = k := by
    rw [← Set.ncard_coe_finset]
    convert hreg x using 2
    ext v
    simp
  have hsum : ∑ y : Fin n, adjI G x y =
      ((Finset.univ.filter (fun v : Fin n => G.Adj v x)).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [adjI, G.adj_comm]
  rw [hsum, hcard]

private lemma sum_adjI_mul_adjI {k lam mu : ℕ}
    (hreg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k)
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu))
    (x y : Fin n) :
    ∑ w : Fin n, adjI G x w * adjI G w y =
      (mu : ℤ) + ((k : ℤ) - (mu : ℤ)) * delI x y + ((lam : ℤ) - (mu : ℤ)) * adjI G x y := by
  by_cases hxy : x = y
  · subst hxy
    have hsq : ∀ w : Fin n, adjI G x w * adjI G w x = adjI G x w := by
      intro w
      rw [adjI_symm G w x]
      unfold adjI
      split_ifs <;> ring
    simp_rw [hsq]
    rw [sum_adjI G hreg x, adjI_self G x]
    simp [delI]
  · have hsum : ∑ w : Fin n, adjI G x w * adjI G w y =
        ((Finset.univ.filter (fun v : Fin n => G.Adj v x ∧ G.Adj v y)).card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [adjI, G.adj_comm x w, G.adj_comm w y]
      split_ifs <;> simp_all
    have hcard : (Finset.univ.filter (fun v : Fin n => G.Adj v x ∧ G.Adj v y)).card =
        {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp
    rw [hsum, hcard]
    by_cases hadj : G.Adj x y
    · rw [(hsrg x y hxy).1 hadj]
      simp [delI, adjI, hxy, hadj]
    · rw [(hsrg x y hxy).2 hadj]
      simp [delI, adjI, hxy, hadj]

private lemma srg_mu_mul_n {k lam mu : ℕ} {r s : ℤ} (hn : 2 ≤ n)
    (hsum_rs : (lam : ℤ) - (mu : ℤ) = r + s)
    (hprod_rs : (mu : ℤ) - (k : ℤ) = r * s)
    (hreg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k)
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu)) :
    (mu : ℤ) * (n : ℤ) = ((k : ℤ) - r) * ((k : ℤ) - s) := by
  let x₀ : Fin n := ⟨0, by omega⟩
  have h1 : ∑ y : Fin n, ∑ w : Fin n, adjI G x₀ w * adjI G w y = (k : ℤ) * (k : ℤ) := by
    rw [Finset.sum_comm]
    calc
      ∑ w : Fin n, ∑ y : Fin n, adjI G x₀ w * adjI G w y
        = ∑ w : Fin n, adjI G x₀ w * (∑ y : Fin n, adjI G w y) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ w : Fin n, adjI G x₀ w * (k : ℤ) := by
            simp_rw [sum_adjI G hreg]
      _ = (∑ w : Fin n, adjI G x₀ w) * (k : ℤ) := by rw [← Finset.sum_mul]
      _ = (k : ℤ) * (k : ℤ) := by rw [sum_adjI G hreg]
  have h2 : ∑ y : Fin n, ∑ w : Fin n, adjI G x₀ w * adjI G w y =
      (mu : ℤ) * (n : ℤ) + ((k : ℤ) - (mu : ℤ)) + ((lam : ℤ) - (mu : ℤ)) * (k : ℤ) := by
    simp_rw [sum_adjI_mul_adjI G hreg hsrg]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_delI, sum_adjI G hreg]
    simp [mul_comm]
  have h3 : (mu : ℤ) * (n : ℤ) + ((k : ℤ) - (mu : ℤ)) + ((lam : ℤ) - (mu : ℤ)) * (k : ℤ) =
      (k : ℤ) * (k : ℤ) := h2.symm.trans h1
  linear_combination h3 - (k : ℤ) * hsum_rs + hprod_rs

private def projMat (k : ℕ) (r : ℤ) (x y : Fin n) : ℤ :=
  (n : ℤ) * adjI G x y - (n : ℤ) * r * delI x y - ((k : ℤ) - r)

private lemma projMat_symm (k : ℕ) (r : ℤ) (x y : Fin n) :
    projMat G k r x y = projMat G k r y x := by
  simp only [projMat, adjI_symm, delI_symm]

private lemma sum_projMat_mul {k lam mu : ℕ} {r s : ℤ}
    (hsum_rs : (lam : ℤ) - (mu : ℤ) = r + s)
    (hprod_rs : (mu : ℤ) - (k : ℤ) = r * s)
    (hmu_n : (mu : ℤ) * (n : ℤ) = ((k : ℤ) - r) * ((k : ℤ) - s))
    (hreg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k)
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu))
    (x y : Fin n) :
    ∑ w : Fin n, projMat G k r x w * projMat G k r w y =
      (s - r) * (n : ℤ) * projMat G k r x y := by
  set a : ℤ := (n : ℤ)
  set b : ℤ := -(n : ℤ) * r
  set c : ℤ := -((k : ℤ) - r)
  have hexp : ∀ w : Fin n,
      projMat G k r x w * projMat G k r w y =
        a * a * (adjI G x w * adjI G w y) +
        a * b * (adjI G x w * delI w y) +
        a * b * (delI x w * adjI G w y) +
        a * c * adjI G x w +
        a * c * adjI G w y +
        b * b * (delI x w * delI w y) +
        b * c * delI x w +
        b * c * delI w y +
        c * c := by
    intro w
    dsimp only [projMat, a, b, c]
    ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hwy : ∑ w : Fin n, adjI G w y = (k : ℤ) := by
    simp_rw [adjI_symm G _ y]
    exact sum_adjI G hreg y
  have hdwy : ∑ w : Fin n, delI w y = 1 := by
    simp_rw [delI_symm _ y]
    exact sum_delI y
  rw [sum_adjI_mul_adjI G hreg hsrg, sum_adjI_mul_delI, sum_delI_mul_adjI,
    sum_adjI G hreg, hwy, sum_delI_mul_delI, sum_delI, hdwy]
  dsimp only [projMat, a, b, c]
  linear_combination
    (n : ℤ) ^ 2 * adjI G x y * hsum_rs -
    (n : ℤ) ^ 2 * delI x y * hprod_rs +
    (n : ℤ) * hmu_n

private lemma sum_projMat_cube {k mu : ℕ} {r s : ℤ}
    (hmu_pos : 0 < mu)
    (hprod_rs : (mu : ℤ) - (k : ℤ) = r * s)
    (hmu_n : (mu : ℤ) * (n : ℤ) = ((k : ℤ) - r) * ((k : ℤ) - s))
    (hkrein : ((k : ℤ) + s) * (r + 1) ^ 2 = (s + 1) * ((k : ℤ) + s + 2 * r * s))
    (hreg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k) :
    ∑ w : Fin n, ∑ w' : Fin n, (projMat G k r w w') ^ 3 = 0 := by
  set a : ℤ := (n : ℤ)
  set b : ℤ := -(n : ℤ) * r
  set c : ℤ := -((k : ℤ) - r)
  have hcube_pt : ∀ w w' : Fin n,
      (projMat G k r w w') ^ 3 =
        (a ^ 3 + 3 * a ^ 2 * c + 3 * a * c ^ 2) * adjI G w w' +
        (b ^ 3 + 3 * b ^ 2 * c + 3 * b * c ^ 2) * delI w w' + c ^ 3 := by
    intro w w'
    dsimp only [projMat, adjI, delI, a, b, c]
    by_cases hww : w = w'
    · subst hww
      simp
      ring
    · by_cases hadj : G.Adj w w'
      · simp [hww, hadj]; ring
      · simp [hww, hadj]
  have hinner : ∀ w : Fin n,
      ∑ w' : Fin n, (projMat G k r w w') ^ 3 =
        (a ^ 3 + 3 * a ^ 2 * c + 3 * a * c ^ 2) * (k : ℤ) +
        (b ^ 3 + 3 * b ^ 2 * c + 3 * b * c ^ 2) + c ^ 3 * (n : ℤ) := by
    intro w
    simp_rw [hcube_pt w]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_adjI G hreg, sum_delI]
    ring
  have hval : (a ^ 3 + 3 * a ^ 2 * c + 3 * a * c ^ 2) * (k : ℤ) +
      (b ^ 3 + 3 * b ^ 2 * c + 3 * b * c ^ 2) + c ^ 3 * (n : ℤ) = 0 := by
    have hmu_ne : (mu : ℤ) ≠ 0 := by omega
    have hmul : (mu : ℤ) ^ 3 *
        ((a ^ 3 + 3 * a ^ 2 * c + 3 * a * c ^ 2) * (k : ℤ) +
         (b ^ 3 + 3 * b ^ 2 * c + 3 * b * c ^ 2) + c ^ 3 * (n : ℤ)) = 0 := by
      have hmn : (mu : ℤ) * (n : ℤ) = ((k : ℤ) - r) * ((k : ℤ) - s) := hmu_n
      have hmu_eq : (mu : ℤ) = (k : ℤ) + r * s := by linarith
      have hstep : (mu : ℤ) ^ 3 *
          ((a ^ 3 + 3 * a ^ 2 * c + 3 * a * c ^ 2) * (k : ℤ) +
           (b ^ 3 + 3 * b ^ 2 * c + 3 * b * c ^ 2) + c ^ 3 * (n : ℤ)) =
          ((mu : ℤ) * (n : ℤ)) ^ 3 * ((k : ℤ) - r ^ 3) +
          3 * ((mu : ℤ) * (n : ℤ)) ^ 2 * (mu : ℤ) * c * ((k : ℤ) + r ^ 2) +
          3 * ((mu : ℤ) * (n : ℤ)) * (mu : ℤ) ^ 2 * c ^ 2 * ((k : ℤ) - r) +
          ((mu : ℤ) * (n : ℤ)) * (mu : ℤ) ^ 2 * c ^ 3 := by
        dsimp only [a, b, c]
        ring
      rw [hstep, hmn, hmu_eq]
      dsimp only [c]
      linear_combination
        -(k : ℤ) * ((r - (k : ℤ)) ^ 3) * (s - (k : ℤ)) * (r + 1) * hkrein
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hmu_ne)
  simp_rw [hinner, hval]
  simp

private lemma zero_tensor {k lam mu : ℕ} {r s : ℤ}
    (hmu_pos : 0 < mu)
    (hsum_rs : (lam : ℤ) - (mu : ℤ) = r + s)
    (hprod_rs : (mu : ℤ) - (k : ℤ) = r * s)
    (hmu_n : (mu : ℤ) * (n : ℤ) = ((k : ℤ) - r) * ((k : ℤ) - s))
    (hkrein : ((k : ℤ) + s) * (r + 1) ^ 2 = (s + 1) * ((k : ℤ) + s + 2 * r * s))
    (hreg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k)
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu))
    (x y z : Fin n) :
    ∑ w : Fin n, projMat G k r x w * projMat G k r y w * projMat G k r z w = 0 := by
  let P := projMat G k r
  have hsq_sum :
      ∑ x' : Fin n, ∑ y' : Fin n, ∑ z' : Fin n,
        (∑ w : Fin n, P x' w * P y' w * P z' w) ^ 2 =
      ((s - r) * (n : ℤ)) ^ 3 * ∑ w : Fin n, ∑ w' : Fin n, (P w w') ^ 3 := by
    have h1 :
        ∑ x' : Fin n, ∑ y' : Fin n, ∑ z' : Fin n,
          (∑ w : Fin n, P x' w * P y' w * P z' w) ^ 2 =
        ∑ w : Fin n, ∑ w' : Fin n,
          (∑ x' : Fin n, P x' w * P x' w') *
          (∑ y' : Fin n, P y' w * P y' w') *
          (∑ z' : Fin n, P z' w * P z' w') := by
      have hexp : ∀ x' y' z' : Fin n,
          (∑ w : Fin n, P x' w * P y' w * P z' w) ^ 2 =
          ∑ w : Fin n, ∑ w' : Fin n,
            (P x' w * P x' w') * (P y' w * P y' w') * (P z' w * P z' w') := by
        intro x' y' z'
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        ring
      simp_rw [hexp]
      let F : Fin n → Fin n → Fin n → Fin n → Fin n → ℤ :=
        fun x' y' z' w w' => (P x' w * P x' w') * (P y' w * P y' w') * (P z' w * P z' w')
      have hswap :
          ∑ x' : Fin n, ∑ y' : Fin n, ∑ z' : Fin n, ∑ w : Fin n, ∑ w' : Fin n, F x' y' z' w w' =
          ∑ w : Fin n, ∑ w' : Fin n, ∑ x' : Fin n, ∑ y' : Fin n, ∑ z' : Fin n, F x' y' z' w w' := by
        calc
          ∑ x', ∑ y', ∑ z', ∑ w, ∑ w', F x' y' z' w w'
            = ∑ x', ∑ y', ∑ w, ∑ z', ∑ w', F x' y' z' w w' := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
                exact Finset.sum_comm
          _ = ∑ x', ∑ w, ∑ y', ∑ z', ∑ w', F x' y' z' w w' := by
                refine Finset.sum_congr rfl fun _ _ => ?_
                exact Finset.sum_comm
          _ = ∑ w, ∑ x', ∑ y', ∑ z', ∑ w', F x' y' z' w w' := Finset.sum_comm
          _ = ∑ w, ∑ x', ∑ y', ∑ w', ∑ z', F x' y' z' w w' := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ w, ∑ x', ∑ w', ∑ y', ∑ z', F x' y' z' w w' := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_comm
          _ = ∑ w, ∑ w', ∑ x', ∑ y', ∑ z', F x' y' z' w w' := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      trans ∑ w : Fin n, ∑ w' : Fin n, ∑ x' : Fin n, ∑ y' : Fin n, ∑ z' : Fin n, F x' y' z' w w'
      · exact hswap
      · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
        dsimp only [F]
        calc
          ∑ x', ∑ y', ∑ z', (P x' w * P x' w') * (P y' w * P y' w') * (P z' w * P z' w')
            = ∑ x', ∑ y', ((P x' w * P x' w') * (P y' w * P y' w')) * ∑ z', P z' w * P z' w' := by
                simp_rw [← Finset.mul_sum]
          _ = (∑ x', ∑ y', (P x' w * P x' w') * (P y' w * P y' w')) * ∑ z', P z' w * P z' w' := by
                simp_rw [← Finset.sum_mul]
          _ = (∑ x', (P x' w * P x' w') * ∑ y', P y' w * P y' w') * ∑ z', P z' w * P z' w' := by
                simp_rw [← Finset.mul_sum]
          _ = ((∑ x', P x' w * P x' w') * ∑ y', P y' w * P y' w') * ∑ z', P z' w * P z' w' := by
                rw [← Finset.sum_mul]
    rw [h1]
    have hpair : ∀ w w' : Fin n,
        ∑ u : Fin n, P u w * P u w' = (s - r) * (n : ℤ) * P w w' := by
      intro w w'
      have hsym : ∀ u : Fin n, P u w * P u w' = P w u * P u w' :=
        fun u => by dsimp only [P]; rw [projMat_symm G k r u w]
      simp_rw [hsym]
      exact sum_projMat_mul G hsum_rs hprod_rs hmu_n hreg hsrg w w'
    simp_rw [hpair]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    ring
  rw [sum_projMat_cube G hmu_pos hprod_rs hmu_n hkrein hreg, mul_zero] at hsq_sum
  have hge1 : ∀ x' : Fin n, 0 ≤ ∑ y' : Fin n, ∑ z' : Fin n,
      (∑ w : Fin n, P x' w * P y' w * P z' w) ^ 2 :=
    fun x' => Finset.sum_nonneg fun y' _ => Finset.sum_nonneg fun z' _ => sq_nonneg _
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => hge1 x')).mp hsq_sum x (Finset.mem_univ x)
  have hge2 : ∀ y' : Fin n, 0 ≤ ∑ z' : Fin n,
      (∑ w : Fin n, P x w * P y' w * P z' w) ^ 2 :=
    fun y' => Finset.sum_nonneg fun z' _ => sq_nonneg _
  have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => hge2 y')).mp hx y (Finset.mem_univ y)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ => sq_nonneg _)).mp hy z (Finset.mem_univ z)
  exact sq_eq_zero_iff.mp hz

private lemma triple_count_formula {k lam mu : ℕ} {r s : ℤ}
    (hmu_pos : 0 < mu)
    (hsum_rs : (lam : ℤ) - (mu : ℤ) = r + s)
    (hprod_rs : (mu : ℤ) - (k : ℤ) = r * s)
    (hmu_n : (mu : ℤ) * (n : ℤ) = ((k : ℤ) - r) * ((k : ℤ) - s))
    (hkrein : ((k : ℤ) + s) * (r + 1) ^ 2 = (s + 1) * ((k : ℤ) + s + 2 * r * s))
    (hreg : ∀ x : Fin n, {v : Fin n | G.Adj v x}.ncard = k)
    (hsrg : ∀ x y : Fin n, x ≠ y →
      (G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = lam) ∧
      (¬ G.Adj x y → {v : Fin n | G.Adj v x ∧ G.Adj v y}.ncard = mu))
    {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (n : ℤ) ^ 3 * ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) =
      -((n : ℤ) ^ 2 * (-(n : ℤ) * r) *
          (adjI G x y * adjI G x z + adjI G x y * adjI G y z + adjI G x z * adjI G y z) +
        (n : ℤ) ^ 2 * (-((k : ℤ) - r)) *
          (3 * (mu : ℤ) + ((lam : ℤ) - (mu : ℤ)) * (adjI G x y + adjI G x z + adjI G y z)) +
        2 * (n : ℤ) * (-(n : ℤ) * r) * (-((k : ℤ) - r)) * (adjI G x y + adjI G x z + adjI G y z) +
        3 * (n : ℤ) * (-((k : ℤ) - r)) ^ 2 * (k : ℤ) +
        3 * (-(n : ℤ) * r) * (-((k : ℤ) - r)) ^ 2 +
        (-((k : ℤ) - r)) ^ 3 * (n : ℤ)) := by
  have hzero := zero_tensor G hmu_pos hsum_rs hprod_rs hmu_n hkrein hreg hsrg x y z
  set a : ℤ := (n : ℤ)
  set b : ℤ := -(n : ℤ) * r
  set c : ℤ := -((k : ℤ) - r)
  have hT : ∑ w : Fin n, adjI G x w * adjI G y w * adjI G z w =
      ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) := by
    have hcard : (Finset.univ.filter (fun v : Fin n => G.Adj v x ∧ G.Adj v y ∧ G.Adj v z)).card =
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext v; simp
    rw [← hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [adjI, G.adj_comm x w, G.adj_comm y w, G.adj_comm z w]
    split_ifs <;> simp_all
  have hdd_xy : ∀ w : Fin n, delI x w * delI y w = 0 := by
    intro w; unfold delI; split_ifs <;> simp_all
  have hdd_xz : ∀ w : Fin n, delI x w * delI z w = 0 := by
    intro w; unfold delI; split_ifs <;> simp_all
  have hdd_yz : ∀ w : Fin n, delI y w * delI z w = 0 := by
    intro w; unfold delI; split_ifs <;> simp_all
  have hexp : ∀ w : Fin n,
      projMat G k r x w * projMat G k r y w * projMat G k r z w =
        a ^ 3 * (adjI G x w * adjI G y w * adjI G z w) +
        a ^ 2 * b * (adjI G x w * adjI G y w * delI z w +
                     adjI G x w * delI y w * adjI G z w +
                     delI x w * adjI G y w * adjI G z w) +
        a ^ 2 * c * (adjI G x w * adjI G y w +
                     adjI G x w * adjI G z w +
                     adjI G y w * adjI G z w) +
        a * b * c * (adjI G x w * delI y w + adjI G x w * delI z w +
                     adjI G y w * delI x w + adjI G y w * delI z w +
                     adjI G z w * delI x w + adjI G z w * delI y w) +
        a * c ^ 2 * (adjI G x w + adjI G y w + adjI G z w) +
        b * c ^ 2 * (delI x w + delI y w + delI z w) +
        c ^ 3 := by
    intro w
    have h1 := hdd_xy w
    have h2 := hdd_xz w
    have h3 := hdd_yz w
    dsimp only [projMat, a, b, c]
    linear_combination
      (a * b ^ 2 * adjI G z w + b ^ 2 * c + b ^ 3 * delI z w) * h1 +
      (a * b ^ 2 * adjI G y w + b ^ 2 * c) * h2 +
      (a * b ^ 2 * adjI G x w + b ^ 2 * c) * h3
  simp_rw [hexp] at hzero
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hzero
  have haad1 : ∑ w : Fin n, adjI G x w * adjI G y w * delI z w = adjI G x z * adjI G y z := by
    simp [delI]
  have haad2 : ∑ w : Fin n, adjI G x w * delI y w * adjI G z w = adjI G x y * adjI G y z := by
    simp [delI, adjI_symm G z y]
  have haad3 : ∑ w : Fin n, delI x w * adjI G y w * adjI G z w = adjI G x y * adjI G x z := by
    simp [delI, adjI_symm G y x, adjI_symm G z x]
  have haa : ∀ u v : Fin n, u ≠ v →
      ∑ w : Fin n, adjI G u w * adjI G v w = (mu : ℤ) + ((lam : ℤ) - (mu : ℤ)) * adjI G u v := by
    intro u v huv
    have h := sum_adjI_mul_adjI G hreg hsrg u v
    simp_rw [adjI_symm G _ v] at h
    rw [h]
    simp [delI, huv, adjI_symm G v u]
  have had : ∀ u v : Fin n, ∑ w : Fin n, adjI G u w * delI v w = adjI G u v := by
    intro u v; simp [delI]
  rw [hT, haad1, haad2, haad3, haa x y hxy, haa x z hxz, haa y z hyz,
    had x y, had x z, had y x, had y z, had z x, had z y,
    adjI_symm G y x, adjI_symm G z x, adjI_symm G z y,
    sum_adjI G hreg x, sum_adjI G hreg y, sum_adjI G hreg z,
    sum_delI x, sum_delI y, sum_delI z] at hzero
  dsimp only [a, b, c] at hzero
  linarith

end KreinZeroTensor

end OMA.P_mo_336798_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1.H1 := by
  classical
  intro n G hn hdata
  rcases hdata with ⟨k, lam, mu, r, s, hk_pos, hmu_pos, hsk, hsum_rs, hprod_rs, hkrein, hreg, hsrg⟩
  refine ⟨⟨k, hreg⟩, ⟨lam, mu, hsrg⟩, ?_⟩
  have hmu_n := OMA.P_mo_336798_R1_H3_R1_H1.srg_mu_mul_n G hn hsum_rs hprod_rs hreg hsrg
  have hn3_ne : ((n : ℤ) ^ 3) ≠ 0 := by positivity
  let edgeSum : Fin n → Fin n → Fin n → ℤ := fun x y z =>
    OMA.P_mo_336798_R1_H3_R1_H1.adjI G x y +
    OMA.P_mo_336798_R1_H3_R1_H1.adjI G x z +
    OMA.P_mo_336798_R1_H3_R1_H1.adjI G y z
  let pairSum : Fin n → Fin n → Fin n → ℤ := fun x y z =>
    OMA.P_mo_336798_R1_H3_R1_H1.adjI G x y * OMA.P_mo_336798_R1_H3_R1_H1.adjI G x z +
    OMA.P_mo_336798_R1_H3_R1_H1.adjI G x y * OMA.P_mo_336798_R1_H3_R1_H1.adjI G y z +
    OMA.P_mo_336798_R1_H3_R1_H1.adjI G x z * OMA.P_mo_336798_R1_H3_R1_H1.adjI G y z
  have hsame : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : Fin n,
      x₁ ≠ y₁ → y₁ ≠ z₁ → x₁ ≠ z₁ →
      x₂ ≠ y₂ → y₂ ≠ z₂ → x₂ ≠ z₂ →
      edgeSum x₁ y₁ z₁ = edgeSum x₂ y₂ z₂ →
      pairSum x₁ y₁ z₁ = pairSum x₂ y₂ z₂ →
      {v : Fin n | G.Adj v x₁ ∧ G.Adj v y₁ ∧ G.Adj v z₁}.ncard =
        {v : Fin n | G.Adj v x₂ ∧ G.Adj v y₂ ∧ G.Adj v z₂}.ncard := by
    intro x₁ y₁ z₁ x₂ y₂ z₂ h12 h23 h13 g12 g23 g13 he hp
    have hf1 := OMA.P_mo_336798_R1_H3_R1_H1.triple_count_formula G hmu_pos hsum_rs hprod_rs hmu_n
      hkrein hreg hsrg h12 h23 h13
    have hf2 := OMA.P_mo_336798_R1_H3_R1_H1.triple_count_formula G hmu_pos hsum_rs hprod_rs hmu_n
      hkrein hreg hsrg g12 g23 g13
    dsimp only [edgeSum, pairSum] at he hp
    have heq_mul : (n : ℤ) ^ 3 * ({v : Fin n | G.Adj v x₁ ∧ G.Adj v y₁ ∧ G.Adj v z₁}.ncard : ℤ) =
        (n : ℤ) ^ 3 * ({v : Fin n | G.Adj v x₂ ∧ G.Adj v y₂ ∧ G.Adj v z₂}.ncard : ℤ) := by
      rw [hf1, hf2, he, hp]
    have heq_int := mul_left_cancel₀ hn3_ne heq_mul
    exact_mod_cast heq_int
  have hclass : ∀ (P : Fin n → Fin n → Fin n → Prop) (e0 p0 : ℤ),
      (∀ x y z, P x y z → edgeSum x y z = e0 ∧ pairSum x y z = p0) →
      ∃ a : ℕ, ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → P x y z →
        {v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard = a := by
    intro P e0 p0 hP
    by_cases hex : ∃ x y z : Fin n, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ P x y z
    · rcases hex with ⟨x₀, y₀, z₀, h1, h2, h3, hp₀⟩
      refine ⟨{v : Fin n | G.Adj v x₀ ∧ G.Adj v y₀ ∧ G.Adj v z₀}.ncard, ?_⟩
      intro x y z g1 g2 g3 hpx
      exact hsame x y z x₀ y₀ z₀ g1 g2 g3 h1 h2 h3
        ((hP x y z hpx).1.trans (hP x₀ y₀ z₀ hp₀).1.symm)
        ((hP x y z hpx).2.trans (hP x₀ y₀ z₀ hp₀).2.symm)
    · refine ⟨0, fun x y z g1 g2 g3 hpx => (hex ⟨x, y, z, g1, g2, g3, hpx⟩).elim⟩
  obtain ⟨a0, ha0⟩ := hclass (fun x y z => ¬ G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) 0 0 (by
    rintro x y z ⟨h1, h2, h3⟩
    simp [edgeSum, pairSum, OMA.P_mo_336798_R1_H3_R1_H1.adjI, h1, h2, h3])
  obtain ⟨a1, ha1⟩ := hclass
    (fun x y z => (G.Adj x y ∧ ¬ G.Adj y z ∧ ¬ G.Adj x z) ∨
      (¬ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
      (¬ G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z)) 1 0 (by
    rintro x y z (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
      simp [edgeSum, pairSum, OMA.P_mo_336798_R1_H3_R1_H1.adjI, h1, h2, h3])
  obtain ⟨a2, ha2⟩ := hclass
    (fun x y z => (G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z) ∨
      (G.Adj x y ∧ ¬ G.Adj y z ∧ G.Adj x z) ∨
      (¬ G.Adj x y ∧ G.Adj y z ∧ G.Adj x z)) 2 1 (by
    rintro x y z (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
      simp [edgeSum, pairSum, OMA.P_mo_336798_R1_H3_R1_H1.adjI, h1, h2, h3])
  obtain ⟨a3, ha3⟩ := hclass (fun x y z => G.Adj x y ∧ G.Adj y z ∧ G.Adj x z) 3 3 (by
    rintro x y z ⟨h1, h2, h3⟩
    simp [edgeSum, pairSum, OMA.P_mo_336798_R1_H3_R1_H1.adjI, h1, h2, h3])
  exact ⟨a0, a1, a2, a3, fun x y z hxy hyz hxz =>
    ⟨ha0 x y z hxy hyz hxz, ha1 x y z hxy hyz hxz, ha2 x y z hxy hyz hxz, ha3 x y z hxy hyz hxz⟩⟩
