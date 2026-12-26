import OMAReductions.R_mo_496227_R1

-- Credit: @longvvy

namespace OMA.P_mo_496227_R1_H2

open Set

private lemma le_sinh_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have hmono : MonotoneOn (fun s : ℝ => Real.sinh s - s) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
    · intro s hs
      have hd : HasDerivAt (fun r : ℝ => Real.sinh r - r) (Real.cosh s - 1) s :=
        (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
      rw [hd.deriv]
      linarith [Real.one_le_cosh s]
  have h0 : (0 : ℝ) ∈ Ici 0 := Set.mem_Ici.mpr le_rfl
  have h := hmono h0 ht ht
  simp only [Real.sinh_zero, sub_zero] at h
  linarith

private lemma sinh_le_mul_cosh_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Real.sinh t ≤ t * Real.cosh t := by
  have hmono : MonotoneOn (fun s : ℝ => s * Real.cosh s - Real.sinh s) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · exact ((differentiable_id.mul Real.differentiable_cosh).sub
        Real.differentiable_sinh).differentiableOn
    · intro s hs
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      have hd : HasDerivAt (fun r : ℝ => r * Real.cosh r - Real.sinh r)
          (1 * Real.cosh s + s * Real.sinh s - Real.cosh s) s :=
        ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
      rw [hd.deriv]
      have hsh : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs0
      nlinarith
  have h0 : (0 : ℝ) ∈ Ici 0 := Set.mem_Ici.mpr le_rfl
  have h := hmono h0 ht ht
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h
  linarith

private lemma cosh_monotoneOn_Ici : MonotoneOn Real.cosh (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact Real.continuous_cosh.continuousOn
  · exact Real.differentiable_cosh.differentiableOn
  · intro s hs
    have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
    rw [(Real.hasDerivAt_cosh s).deriv]
    exact Real.sinh_nonneg_iff.mpr hs0

private lemma hasDerivAt_sinh_mul_div {u x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun r : ℝ => Real.sinh (r * u) / r)
      ((Real.cosh (x * u) * u * x - Real.sinh (x * u) * 1) / x ^ 2) x := by
  have hmul : HasDerivAt (fun r : ℝ => r * u) u x := by
    simpa using (hasDerivAt_id x).mul_const u
  have hsh : HasDerivAt (fun r : ℝ => Real.sinh (r * u)) (Real.cosh (x * u) * u) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (x * u)).comp x hmul
  exact hsh.div (hasDerivAt_id x) hx

private lemma sinh_div_monotoneOn_Ioi {u : ℝ} (hu : 0 ≤ u) :
    MonotoneOn (fun x : ℝ => Real.sinh (x * u) / x) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    exact ((Real.continuous_sinh.comp (continuous_id.mul continuous_const)).continuousAt.div
      continuousAt_id hxne).continuousWithinAt
  · intro x hx
    have hxne : x ≠ 0 := ne_of_gt (by simpa [interior_Ioi] using hx)
    exact (hasDerivAt_sinh_mul_div hxne).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxpos : 0 < x := by simpa [interior_Ioi] using hx
    rw [(hasDerivAt_sinh_mul_div hxpos.ne').deriv]
    apply div_nonneg _ (sq_nonneg x)
    have hkey := sinh_le_mul_cosh_of_nonneg (mul_nonneg hxpos.le hu)
    linarith

theorem main : OMA.R_mo_496227_R1.H2 := by
  intro k u hu x hx y hy hxy
  dsimp only
  by_cases hk : k % 4 = 0
  · simp only [if_pos hk]
    exact cosh_monotoneOn_Ici (mul_nonneg hx hu) (mul_nonneg hy hu)
      (mul_le_mul_of_nonneg_right hxy hu)
  · simp only [if_neg hk]
    by_cases hx0 : x = 0
    · by_cases hy0 : y = 0
      · simp [hx0, hy0]
      · simp only [if_pos hx0, if_neg hy0]
        have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
        rw [le_div_iff₀ hypos]
        have h := le_sinh_of_nonneg (mul_nonneg hypos.le hu)
        linarith
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
      simp only [if_neg hx0, if_neg hypos.ne']
      exact sinh_div_monotoneOn_Ioi hu hxpos hypos hxy

end OMA.P_mo_496227_R1_H2

theorem OMA.solution : OMA.R_mo_496227_R1.H2 :=
  OMA.P_mo_496227_R1_H2.main
