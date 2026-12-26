import OMAReductions.R_mo_496227_R1

-- Credit: @longvvy

open OMA.S_mo_496227
open MatrixGroups MeasureTheory Set

namespace OMA.P_mo_496227_R1_H1

private lemma i_zpow_even (k : ℕ) (he : Even k) :
    (Complex.I : ℂ) ^ (k : ℤ) = ((if k % 4 = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) := by
  rw [zpow_natCast]
  have hdiv : k = 4 * (k / 4) + k % 4 := by omega
  conv_lhs => rw [hdiv, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  obtain ⟨m, hm⟩ := he
  have hmod : k % 4 = 0 ∨ k % 4 = 2 := by omega
  rcases hmod with h0 | h2
  · simp [h0]
  · simp [h2]

private lemma cosh_mul_abs_log {x t : ℝ} (hx : 0 < x) :
    Real.cosh (x * |Real.log t|) = Real.cosh (x * Real.log t) := by
  rw [← Real.cosh_abs (x * Real.log t), abs_mul, abs_of_pos hx]

private lemma sign_mul_sinh_mul_abs_log {x t : ℝ} (ht : 0 < t) :
    (if 1 ≤ t then (1 : ℝ) else -1) * Real.sinh (x * |Real.log t|) =
      Real.sinh (x * Real.log t) := by
  by_cases ht1 : 1 ≤ t
  · rw [if_pos ht1, one_mul, abs_of_nonneg (Real.log_nonneg ht1)]
  · rw [if_neg ht1, abs_of_neg (Real.log_neg ht (not_le.mp ht1)), mul_neg, Real.sinh_neg]
    ring

end OMA.P_mo_496227_R1_H1

theorem OMA.solution : OMA.R_mo_496227_R1.H1 := by
  intro k hk f he x hx
  dsimp only
  let P := ModularForm.weakFEPair (Γ := 𝒮ℒ) hk f
  have hP : IsStrongFEPair P := CuspForm.isStrongFEPair (Γ := 𝒮ℒ) hk f
  have hfg : P.g = P.f := by
    funext t
    change ModularForm.translate f (ModularGroup.S : GL (Fin 2) ℝ)
      (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))) =
      f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))
    rw [ModularForm.coe_translate]
    have hmem : (ModularGroup.S : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩
    exact congrFun (SlashInvariantFormClass.slash_action_eq f _ hmem) _
  let ε : ℝ := if k % 4 = 0 then 1 else -1
  have hε_eq : P.ε = (ε : ℂ) := by
    simpa [P, ε] using OMA.P_mo_496227_R1_H1.i_zpow_even k he
  let s₁ : ℂ := (((k : ℝ) / 2 + x : ℝ) : ℂ)
  let s₂ : ℂ := (((k : ℝ) / 2 - x : ℝ) : ℂ)
  have hs_sub : (P.k : ℂ) - s₂ = s₁ := by
    simp only [P, ModularForm.weakFEPair_k, s₁, s₂, Int.cast_natCast]
    push_cast
    ring
  have hΛ_feq : P.Λ s₁ = (ε : ℂ) * P.Λ s₂ := by
    rw [← hs_sub, P.functional_equation s₂, hε_eq, hP.symm_Λ_eq, hfg, ← hP.Λ_eq, smul_eq_mul]
  have h_real_mellin : ∀ r : ℝ,
      IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * (P.f t).re) (Ioi 0) ∧
      (P.Λ (r : ℂ)).re = ∫ t in Ioi (0 : ℝ), t ^ (r - 1) * (P.f t).re := by
    intro r
    obtain ⟨hconv, hmel⟩ := hP.hasMellin (r : ℂ)
    have heq : EqOn (fun t : ℝ ↦ ((t : ℂ) ^ ((r : ℂ) - 1) • P.f t).re)
        (fun t : ℝ ↦ t ^ (r - 1) * (P.f t).re) (Ioi 0) := by
      intro t (ht : 0 < t)
      dsimp only
      rw [smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow ht.le, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hint_c : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ ((r : ℂ) - 1) • P.f t).re) (Ioi 0) :=
      Complex.reCLM.integrable_comp hconv
    refine ⟨hint_c.congr_fun heq measurableSet_Ioi, ?_⟩
    rw [← hmel, mellin]
    have hre : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((r : ℂ) - 1) • P.f t).re =
        ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ ((r : ℂ) - 1) • P.f t).re :=
      (Complex.reCLM.integral_comp_comm hconv).symm
    rw [hre]
    exact setIntegral_congr_fun measurableSet_Ioi heq
  obtain ⟨hint1, hinteq1⟩ := h_real_mellin ((k : ℝ) / 2 + x)
  obtain ⟨hint2, hinteq2⟩ := h_real_mellin ((k : ℝ) / 2 - x)
  let c : ℝ := if k % 4 = 0 then 1 else x
  have hc : c ≠ 0 := by
    dsimp [c]
    split_ifs <;> positivity
  let integrand (t : ℝ) : ℝ :=
    (if k % 4 = 0 ∨ 1 ≤ t then 1 else -1) *
      (t ^ ((k : ℝ) / 2 - 1) * (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) *
      (if k % 4 = 0 then Real.cosh (x * |Real.log t|)
       else if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x)
  let avg (t : ℝ) : ℝ :=
    (1 / 2 : ℝ) * (t ^ (((k : ℝ) / 2 + x) - 1) * (P.f t).re) +
      (1 / 2 : ℝ) * (ε * (t ^ (((k : ℝ) / 2 - x) - 1) * (P.f t).re))
  have hint_avg : IntegrableOn avg (Ioi 0) :=
    (hint1.const_mul (1 / 2 : ℝ)).add ((hint2.const_mul ε).const_mul (1 / 2 : ℝ))
  have hpoint : EqOn (fun t ↦ c * integrand t) avg (Ioi 0) := by
    intro t (ht : 0 < t)
    have hpow1 : t ^ (((k : ℝ) / 2 + x) - 1) = t ^ ((k : ℝ) / 2 - 1) * t ^ x := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    have hpow2 : t ^ (((k : ℝ) / 2 - x) - 1) = t ^ ((k : ℝ) / 2 - 1) * t ^ (-x) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    have htx : t ^ x = Real.exp (x * Real.log t) := by
      rw [Real.rpow_def_of_pos ht, mul_comm]
    have htnx : t ^ (-x) = Real.exp (-(x * Real.log t)) := by
      rw [Real.rpow_def_of_pos ht]
      congr 1
      ring
    dsimp only [c, integrand, avg, ε]
    change (if k % 4 = 0 then 1 else x) *
      ((if k % 4 = 0 ∨ 1 ≤ t then 1 else -1) *
        (t ^ ((k : ℝ) / 2 - 1) * (P.f t).re) *
        (if k % 4 = 0 then Real.cosh (x * |Real.log t|)
         else if x = 0 then |Real.log t| else Real.sinh (x * |Real.log t|) / x)) =
      (1 / 2 : ℝ) * (t ^ (((k : ℝ) / 2 + x) - 1) * (P.f t).re) +
        (1 / 2 : ℝ) * ((if k % 4 = 0 then (1 : ℝ) else -1) *
          (t ^ (((k : ℝ) / 2 - x) - 1) * (P.f t).re))
    rw [hpow1, hpow2, htx, htnx]
    by_cases hk4 : k % 4 = 0
    · simp only [hk4, true_or, ↓reduceIte, one_mul]
      rw [OMA.P_mo_496227_R1_H1.cosh_mul_abs_log hx, Real.cosh_eq]
      ring
    · simp only [hk4, false_or, ↓reduceIte, hx.ne']
      have hsin := OMA.P_mo_496227_R1_H1.sign_mul_sinh_mul_abs_log (x := x) ht
      have hxne : x ≠ 0 := hx.ne'
      calc
        x * ((if 1 ≤ t then (1 : ℝ) else -1) *
            (t ^ ((k : ℝ) / 2 - 1) * (P.f t).re) *
            (Real.sinh (x * |Real.log t|) / x))
          = (t ^ ((k : ℝ) / 2 - 1) * (P.f t).re) *
              ((if 1 ≤ t then (1 : ℝ) else -1) * Real.sinh (x * |Real.log t|)) := by
            field_simp [hxne]
        _ = (t ^ ((k : ℝ) / 2 - 1) * (P.f t).re) * Real.sinh (x * Real.log t) := by
            rw [hsin]
        _ = (1 / 2 : ℝ) * (t ^ ((k : ℝ) / 2 - 1) * Real.exp (x * Real.log t) * (P.f t).re) +
              (1 / 2 : ℝ) * (-1 * (t ^ ((k : ℝ) / 2 - 1) * Real.exp (-(x * Real.log t)) * (P.f t).re)) := by
            rw [Real.sinh_eq]
            ring
  have hint_integrand : IntegrableOn integrand (Ioi 0) := by
    refine IntegrableOn.congr_fun (hint_avg.const_mul c⁻¹) ?_ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [← hpoint ht, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  refine ⟨hint_integrand, ?_⟩
  change (P.Λ s₁).re = c * ∫ t in Ioi (0 : ℝ), integrand t
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hpoint]
  dsimp only [avg]
  rw [integral_add (hint1.const_mul _) ((hint2.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← hinteq1, ← hinteq2]
  have hre_feq : (P.Λ s₁).re = ε * (P.Λ s₂).re := by
    have h := congrArg Complex.re hΛ_feq
    simpa [Complex.mul_re] using h
  linarith
