import OMAReductions.R_Erdos967_erdos_967_variants_two_three_five_R3

-- Credit: @longvvy

open MvPolynomial
open scoped ComplexConjugate

private lemma totalDegree_C_mul_X_le (c : ℚ) (b : Bool) :
    (C c * X b : MvPolynomial Bool ℚ).totalDegree ≤ 1 := by
  calc (C c * X b : MvPolynomial Bool ℚ).totalDegree
      ≤ (C c : MvPolynomial Bool ℚ).totalDegree + (X b : MvPolynomial Bool ℚ).totalDegree :=
        totalDegree_mul _ _
    _ ≤ 0 + 1 := by rw [totalDegree_C, totalDegree_X]
    _ = 1 := by norm_num

private lemma totalDegree_C_mul_X_mul_X_le (c : ℚ) (b₁ b₂ : Bool) :
    (C c * X b₁ * X b₂ : MvPolynomial Bool ℚ).totalDegree ≤ 2 := by
  calc (C c * X b₁ * X b₂ : MvPolynomial Bool ℚ).totalDegree
      ≤ (C c * X b₁ : MvPolynomial Bool ℚ).totalDegree + (X b₂ : MvPolynomial Bool ℚ).totalDegree :=
        totalDegree_mul _ _
    _ ≤ 1 + 1 := Nat.add_le_add (totalDegree_C_mul_X_le c b₁) (by rw [totalDegree_X])
    _ = 2 := by norm_num

theorem OMA.solution : OMA.R_Erdos967_erdos_967_variants_two_three_five_R3.H2 := by
  intro x y z q r p hq hr hp hx hy hz hsum
  let X₁ : MvPolynomial Bool ℚ := X true
  let X₂ : MvPolynomial Bool ℚ := X false
  let A : MvPolynomial Bool ℚ := 1 + X₁ + X₂
  let B : MvPolynomial Bool ℚ :=
    C ((q : ℚ) ^ 2 * (r : ℚ) ^ 2) * X₁ * X₂ + C ((r : ℚ) ^ 2) * X₂ + C ((q : ℚ) ^ 2) * X₁
  let P : MvPolynomial Bool ℚ :=
    C ((p : ℚ) ^ 2) * A * B - C ((q : ℚ) ^ 2 * (r : ℚ) ^ 2) * X₁ * X₂
  refine ⟨P, ?_, ?_, ?_⟩
  · intro hP0
    have hev0 : eval (fun _ : Bool => (1 : ℚ)) P = 0 := by rw [hP0, map_zero]
    have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
    have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
    have hq2 : (1 : ℚ) ≤ (q : ℚ) ^ 2 := by nlinarith
    have hr2 : (1 : ℚ) ≤ (r : ℚ) ^ 2 := by nlinarith
    have hp2 : (1 : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
    have hqr2 : (1 : ℚ) ≤ (q : ℚ) ^ 2 * (r : ℚ) ^ 2 := by nlinarith
    have hpqr : (q : ℚ) ^ 2 * (r : ℚ) ^ 2 ≤ (p : ℚ) ^ 2 * ((q : ℚ) ^ 2 * (r : ℚ) ^ 2) := by
      nlinarith
    simp only [P, A, B, X₁, X₂, map_sub, map_mul, map_add, map_one, eval_C, eval_X] at hev0
    nlinarith
  · have hA : A.totalDegree ≤ 1 := by
      have h1X : ((1 : MvPolynomial Bool ℚ) + X₁).totalDegree ≤ 1 := by
        refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
        · simp
        · simp [X₁]
      refine le_trans (totalDegree_add _ _) (max_le h1X ?_)
      simp [X₂]
    have hB : B.totalDegree ≤ 2 := by
      have hB1 : (C ((q : ℚ) ^ 2 * (r : ℚ) ^ 2) * X₁ * X₂ + C ((r : ℚ) ^ 2) * X₂).totalDegree ≤ 2 :=
        le_trans (totalDegree_add _ _) (max_le (totalDegree_C_mul_X_mul_X_le _ true false)
          (le_trans (totalDegree_C_mul_X_le _ false) (by norm_num)))
      exact le_trans (totalDegree_add _ _) (max_le hB1
        (le_trans (totalDegree_C_mul_X_le _ true) (by norm_num)))
    have hCA : (C ((p : ℚ) ^ 2) * A).totalDegree ≤ 1 := by
      calc (C ((p : ℚ) ^ 2) * A).totalDegree
          ≤ (C ((p : ℚ) ^ 2) : MvPolynomial Bool ℚ).totalDegree + A.totalDegree :=
            totalDegree_mul _ _
        _ ≤ 0 + 1 := Nat.add_le_add (by rw [totalDegree_C]) hA
        _ = 1 := by norm_num
    have hCAB : (C ((p : ℚ) ^ 2) * A * B).totalDegree ≤ 3 := by
      calc (C ((p : ℚ) ^ 2) * A * B).totalDegree
          ≤ (C ((p : ℚ) ^ 2) * A).totalDegree + B.totalDegree := totalDegree_mul _ _
        _ ≤ 1 + 2 := Nat.add_le_add hCA hB
        _ = 3 := by norm_num
    exact le_trans (totalDegree_sub _ _) (max_le hCAB
      (le_trans (totalDegree_C_mul_X_mul_X_le _ true false) (by norm_num)))
  · have hconj : 1 + conj x + conj y + conj z = 0 := by
      have h := congrArg (starRingEnd ℂ) hsum
      simpa [map_add, map_one, map_zero] using h
    have hzz : z * conj z = (1 + x + y) * (1 + conj x + conj y) := by
      have hz1 : z = -(1 + x + y) := by linear_combination hsum
      have hz2 : conj z = -(1 + conj x + conj y) := by linear_combination hconj
      rw [hz2, hz1]
      ring
    rw [hzz] at hz
    simp only [P, A, B, X₁, X₂, map_sub, map_mul, map_add, map_one, aeval_X,
      Bool.false_eq_true, ite_true, ite_false, map_pow, map_natCast, map_ratCast]
    linear_combination
      (q : ℂ) ^ 2 * (r : ℂ) ^ 2 * x * y * hz
      - (p : ℂ) ^ 2 * (1 + x + y) * (r : ℂ) ^ 2 * y * hx
      - (p : ℂ) ^ 2 * (1 + x + y) * (q : ℂ) ^ 2 * x * hy
