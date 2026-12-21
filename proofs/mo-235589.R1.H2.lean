-- Credit: @longvvy
import OMAReductions.R_mo_235589_R1
section Helper
open Complex Filter Metric Set Topology MeasureTheory
open scoped Real Interval ENNReal
namespace Mo235589Cara
private abbrev D1 : Set ℂ := ball (0 : ℂ) 1
open scoped Real
open Complex (I exp normSq normSq_eq_norm_sq normSq_apply norm_real dist_eq norm_exp_ofReal_mul_I ofReal_re ofReal_im sub_re sub_im mul_re mul_im norm_I hasDerivAt_exp)
open Real (norm_of_nonneg pi_pos arccos_pos arccos_nonneg arccos_le_pi cos_arccos strictAntiOn_cos cos_abs sqrt_le_sqrt)
open Set (Icc uIcc uIcc_of_le indicator_of_mem indicator_of_notMem)
open Bornology (IsBounded)
lemma det_complex_mul (c : ℂ) :
    LinearMap.det ((ContinuousLinearMap.mulLeftRight ℂ ℂ c 1).restrictScalars ℝ).toLinearMap =
      normSq c := by
  let b := Complex.basisOneI
  rw [← LinearMap.det_toMatrix b]
  simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, b, normSq_apply]
  have h0 : Complex.basisOneI 0 = (1 : ℂ) := by simp [Complex.basisOneI]
  have h1 : Complex.basisOneI 1 = I := by simp [Complex.basisOneI]
  have hr0 : ∀ z : ℂ, Complex.basisOneI.repr z 0 = z.re := fun z => by simp [Complex.basisOneI]
  have hr1 : ∀ z : ℂ, Complex.basisOneI.repr z 1 = z.im := fun z => by simp [Complex.basisOneI]
  simp only [h0, h1, hr0, hr1]
  change (c * 1 * 1).re * (c * I * 1).im - (c * I * 1).re * (c * 1 * 1).im =
    c.re * c.re + c.im * c.im
  simp
lemma hasFDerivAt_of_holo {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    HasFDerivAt f ((ContinuousLinearMap.mulLeftRight ℂ ℂ (deriv f z) 1).restrictScalars ℝ) z := by
  have hd : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)) z :=
    hf.hasDerivAt.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ =
      (ContinuousLinearMap.mulLeftRight ℂ ℂ (deriv f z) 1).restrictScalars ℝ := by
    ext w; simp [mul_comm]
  rw [← heq]
  exact hd.restrictScalars ℝ
lemma area_bound_deriv_sq {φ : ℂ → ℂ} {U : Set ℂ}
    (hdiff : DifferentiableOn ℂ φ (D1))
    (hinj : InjOn φ (D1))
    (hmaps : MapsTo φ (D1) U)
    (hUbdd : IsBounded U) :
    ∃ A : ℝ, 0 < A ∧
      ∫⁻ z in D1, ENNReal.ofReal (‖deriv φ z‖ ^ 2) ∂volume ≤ ENNReal.ofReal A := by
  obtain ⟨M, hM⟩ := hUbdd.subset_closedBall (0 : ℂ)
  have hM0 : 0 ≤ max M 1 := by positivity
  have hvol_lt : volume (closedBall (0 : ℂ) (max M 1)) < ⊤ :=
    (isCompact_closedBall (0 : ℂ) (max M 1)).measure_lt_top
  let A : ℝ := max (volume (closedBall (0 : ℂ) (max M 1))).toReal 1
  refine ⟨A, by positivity, ?_⟩
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure ℂ)) measurableSet_ball
    (fun z hz => (hasFDerivAt_of_holo (hdiff.differentiableAt (isOpen_ball.mem_nhds hz))).hasFDerivWithinAt)
    hinj (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, setLIntegral_one] at hjac
  have heq : ∫⁻ z in D1, ENNReal.ofReal (‖deriv φ z‖ ^ 2) ∂volume =
      ∫⁻ z in D1,
        ENNReal.ofReal |(LinearMap.det ((ContinuousLinearMap.mulLeftRight ℂ ℂ (deriv φ z) 1).restrictScalars ℝ).toLinearMap)| ∂volume := by
    refine setLIntegral_congr_fun measurableSet_ball fun z _ => ?_
    rw [det_complex_mul, abs_of_nonneg (Complex.normSq_nonneg _), normSq_eq_norm_sq]
  rw [heq, ← hjac]
  calc volume (φ '' D1)
      ≤ volume U := measure_mono hmaps.image_subset
    _ ≤ volume (closedBall (0 : ℂ) (max M 1)) :=
        measure_mono (hM.trans (closedBall_subset_closedBall (le_max_left _ _)))
    _ = ENNReal.ofReal (volume (closedBall (0 : ℂ) (max M 1))).toReal :=
        (ENNReal.ofReal_toReal hvol_lt.ne).symm
    _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal (le_max_left _ _)
lemma sq_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  by_cases hlen : b - a = 0
  · have : a = b := by linarith
    subst this; simp
  have hpos : 0 < b - a := lt_of_le_of_ne (by linarith) (Ne.symm hlen)
  let c : ℝ := (∫ t in a..b, f t) / (b - a)
  have hnonneg : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  have hf_int : IntervalIntegrable f volume a b := (by rwa [uIcc_of_le hab] : ContinuousOn f [[a, b]]).intervalIntegrable
  have hf2_int : IntervalIntegrable (fun t => f t ^ 2) volume a b :=
    ((hf.pow 2).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hexp : ∫ t in a..b, (f t - c) ^ 2 =
      (∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) + c ^ 2 * (b - a) := by
    have heq : (fun t => (f t - c) ^ 2) = fun t => f t ^ 2 - 2 * c * f t + c ^ 2 := by
      ext t; ring
    rw [heq, intervalIntegral.integral_add (hf2_int.sub (hf_int.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2_int (hf_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp] at hnonneg
  have hmul : 0 ≤ (b - a) * ((∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) + c ^ 2 * (b - a)) :=
    mul_nonneg hpos.le hnonneg
  have hsimp : (b - a) * ((∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) + c ^ 2 * (b - a)) =
      (b - a) * (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2 := by
    simp only [c]; field_simp [hpos.ne']; ring
  linarith
theorem courant_lebesgue {φ : ℂ → ℂ} {A : ℝ} (hA : 0 < A)
    (hdiff : DifferentiableOn ℂ φ (D1))
    (henergy : ∫⁻ z in D1, ENNReal.ofReal (‖deriv φ z‖ ^ 2) ∂volume ≤ ENNReal.ofReal A)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ r ∈ Ioo (δ ^ 2) δ, ∃ p₁ p₂ : ℂ,
      let θ := Real.arccos (r / 2)
      let B := Real.sqrt (2 * π * A / Real.log (1 / δ))
      Tendsto (fun t : ℝ => φ (ζ * (1 - (r : ℂ) * exp ((t : ℂ) * I)))) (𝓝[<] θ) (𝓝 p₁) ∧
      Tendsto (fun t : ℝ => φ (ζ * (1 - (r : ℂ) * exp ((t : ℂ) * I)))) (𝓝[>] (-θ)) (𝓝 p₂) ∧
      (∀ t ∈ Ioo (-θ) θ, ‖φ (ζ * (1 - (r : ℂ) * exp ((t : ℂ) * I))) - p₁‖ ≤ B) ∧
      ‖p₁ - p₂‖ ≤ B := by
  let ψ : ℂ → ℂ := fun z => φ (ζ * z)
  have hζ_maps : MapsTo (fun z => ζ * z) (D1) (D1) := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, hζ, one_mul]; exact mem_ball_zero_iff.mp hz
  have hψ_diff : DifferentiableOn ℂ ψ (D1) :=
    hdiff.comp (differentiableOn_id.const_mul ζ) hζ_maps
  have hψ_dnorm : ∀ z ∈ D1, ‖deriv ψ z‖ = ‖deriv φ (ζ * z)‖ := fun z hz => by
    have hd : HasDerivAt ψ (deriv φ (ζ * z) * ζ) z :=
      ((hdiff.differentiableAt (isOpen_ball.mem_nhds (hζ_maps hz))).hasDerivAt).comp z
        (by simpa using (hasDerivAt_id z).const_mul ζ)
    rw [hd.deriv, norm_mul, hζ, mul_one]
  have hψ_energy : ∫⁻ z in D1, ENNReal.ofReal (‖deriv ψ z‖ ^ 2) ∂volume ≤ ENNReal.ofReal A := by
    have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure ℂ)) (measurableSet_ball : MeasurableSet (D1))
      (fun z _ => (hasFDerivAt_of_holo (show DifferentiableAt ℂ (fun w => ζ * w) z by fun_prop)).hasFDerivWithinAt)
      (fun z₁ _ z₂ _ h => mul_left_cancel₀ (fun h0 => by simp [h0] at hζ) h)
      (fun w => ENNReal.ofReal (‖deriv φ w‖ ^ 2))
    have himg : (fun w => ζ * w) '' D1 = D1 := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact hζ_maps hz
      · intro hw; refine ⟨ζ⁻¹ * w, ?_, by field_simp [show ζ ≠ 0 by intro h0; simp [h0] at hζ]⟩
        rw [mem_ball_zero_iff, norm_mul, norm_inv, hζ, inv_one, one_mul]; exact mem_ball_zero_iff.mp hw
    rw [himg] at hjac
    have hcongr : ∫⁻ z in D1, ENNReal.ofReal (‖deriv ψ z‖ ^ 2) ∂volume =
        ∫⁻ z in D1,
          ENNReal.ofReal |LinearMap.det ((ContinuousLinearMap.mulLeftRight ℂ ℂ (deriv (fun w => ζ * w) z) 1).restrictScalars ℝ).toLinearMap| *
          ENNReal.ofReal (‖deriv φ (ζ * z)‖ ^ 2) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hd : deriv (fun w => ζ * w) z = ζ := by simp
      rw [hd, det_complex_mul, normSq_eq_norm_sq, hζ, one_pow, abs_one, ENNReal.ofReal_one, one_mul,
        hψ_dnorm z hz]
    rw [hcongr, ← hjac]; exact henergy
  let P : ℝ × ℝ → ℂ := fun p => (1 : ℂ) - (p.1 : ℂ) * exp ((p.2 : ℂ) * I)
  let Ω : Set (ℝ × ℝ) := { p | p.1 ∈ Ioo (δ ^ 2) δ ∧ p.2 ∈ Ioo (-Real.arccos (p.1 / 2)) (Real.arccos (p.1 / 2)) }
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen { p : ℝ × ℝ | p.1 ∈ Ioo (δ ^ 2) δ } := isOpen_Ioo.preimage continuous_fst
    have h2 : IsOpen { p : ℝ × ℝ | -Real.arccos (p.1 / 2) < p.2 } :=
      isOpen_lt (continuous_neg.comp (Real.continuous_arccos.comp (continuous_fst.div_const 2))) continuous_snd
    have h3 : IsOpen { p : ℝ × ℝ | p.2 < Real.arccos (p.1 / 2) } :=
      isOpen_lt continuous_snd (Real.continuous_arccos.comp (continuous_fst.div_const 2))
    exact h1.inter (h2.inter h3)
  have hP_maps : ∀ p ∈ Ω, P p ∈ D1 := fun p ⟨⟨hr1, hr2⟩, ht1, ht2⟩ => by
    rw [mem_ball_zero_iff]
    have hr_pos : 0 < p.1 := (sq_pos_of_pos hδ0).trans hr1
    have hcos_gt : p.1 / 2 < Real.cos p.2 := by
      have habs : |p.2| < Real.arccos (p.1 / 2) := abs_lt.mpr ⟨ht1, ht2⟩
      have harg_le : Real.arccos (p.1 / 2) ≤ π := arccos_le_pi _
      have harg_nn : 0 ≤ Real.arccos (p.1 / 2) := arccos_nonneg _
      have : Real.cos (Real.arccos (p.1 / 2)) < Real.cos |p.2| :=
        strictAntiOn_cos ⟨abs_nonneg _, habs.le.trans harg_le⟩ ⟨harg_nn, harg_le⟩ habs
      rw [cos_abs, cos_arccos (by linarith) (by linarith)] at this
      exact this
    have hsq : ‖P p‖ ^ 2 < 1 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [P, sub_re, Complex.one_re, mul_re, ofReal_re,
        Complex.exp_ofReal_mul_I_re, ofReal_im, Complex.exp_ofReal_mul_I_im,
        zero_mul, sub_zero, sub_im, Complex.one_im, mul_im, add_zero, zero_sub]
      have htr : (1 - p.1 * Real.cos p.2) * (1 - p.1 * Real.cos p.2) +
          -(p.1 * Real.sin p.2) * -(p.1 * Real.sin p.2) =
          1 - 2 * p.1 * Real.cos p.2 + p.1 ^ 2 * (Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2) := by ring
      rw [htr, Real.sin_sq_add_cos_sq]
      nlinarith
    nlinarith [norm_nonneg (P p)]
  let g (r : ℝ) : ℝ≥0∞ :=
    ∫⁻ t in Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)),
      ENNReal.ofReal (‖deriv ψ (P (r, t))‖ ^ 2 * r) ∂volume
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by
    rw [one_div]; exact (one_lt_inv₀ hδ0).mpr (by linarith))
  have hP_eq_polar (p : ℝ × ℝ) : P p = 1 - Complex.polarCoord.symm p := by
    rw [Complex.polarCoord_symm_apply]
    simp only [P, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hE_int : ∫⁻ r in Ioo (δ ^ 2) δ, g r ∂volume ≤ ENNReal.ofReal A := by
    let F : ℂ → ℝ≥0∞ := (D1).indicator (fun z => ENNReal.ofReal (‖deriv ψ z‖ ^ 2))
    have hpol := Complex.lintegral_comp_polarCoord_symm (fun w => F (1 - w))
    have hsub_vol : ∫⁻ w : ℂ, F (1 - w) ∂volume = ∫⁻ z : ℂ, F z ∂volume := by
      have h1 : ∫⁻ w : ℂ, F (1 - w) ∂volume = ∫⁻ w : ℂ, F (1 + w) ∂volume := by
        simpa [sub_eq_add_neg] using (MeasureTheory.lintegral_neg_eq_self (μ := (volume : Measure ℂ)) (fun w => F (1 + w)))
      rw [h1]
      exact MeasureTheory.lintegral_add_left_eq_self F (1 : ℂ)
    rw [hsub_vol] at hpol
    have hΩ_sub : Ω ⊆ polarCoord.target := fun p hp =>
      ⟨(sq_pos_of_pos hδ0).trans hp.1.1, by
        have hp1_pos : 0 < p.1 := (sq_pos_of_pos hδ0).trans hp.1.1
        have hp1_lt : p.1 < 1 := hp.1.2.trans (by linarith)
        have hpos_arg : Real.arccos (p.1 / 2) < π / 2 := by
          have := Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
            (show (0 : ℝ) < p.1 / 2 by linarith)
          simpa [Real.arccos_zero] using this
        have habs : |p.2| < π / 2 := (abs_lt.mpr hp.2).trans hpos_arg
        constructor <;> linarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2, pi_pos]⟩
    have hmeas_int : Measurable (Ω.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (‖deriv ψ (P p)‖ ^ 2 * p.1))) :=
      (ENNReal.continuous_ofReal.measurable.comp
        (((continuous_norm.measurable.comp (measurable_deriv ψ)).comp
          (by fun_prop : Continuous P).measurable).pow_const 2 |>.mul continuous_fst.measurable)).indicator hΩ_open.measurableSet
    calc ∫⁻ r in Ioo (δ ^ 2) δ, g r ∂volume
        = ∫⁻ r : ℝ, ∫⁻ t : ℝ,
            Ω.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (‖deriv ψ (P p)‖ ^ 2 * p.1)) (r, t) ∂volume ∂volume := by
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun r => ?_
          by_cases hr : r ∈ Ioo (δ ^ 2) δ
          · simp only [indicator_of_mem hr, g]
            rw [← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun t => ?_
            have hmem : (r, t) ∈ Ω ↔ t ∈ Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)) := by
              simp [Ω, hr.1, hr.2]
            by_cases ht : t ∈ Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2))
            · rw [indicator_of_mem ht, indicator_of_mem (hmem.mpr ht)]
            · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.mp ht)]
          · simp only [indicator_of_notMem hr]
            symm; exact lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t =>
              indicator_of_notMem (fun h : (r, t) ∈ Ω => hr h.1) _)
      _ = ∫⁻ p in Ω, ENNReal.ofReal (‖deriv ψ (P p)‖ ^ 2 * p.1) ∂(volume.prod volume) := by
          rw [← MeasureTheory.lintegral_prod _ hmeas_int.aemeasurable, lintegral_indicator hΩ_open.measurableSet]
      _ = ∫⁻ p in Ω, ENNReal.ofReal p.1 • F (1 - Complex.polarCoord.symm p) ∂(volume.prod volume) := by
          refine setLIntegral_congr_fun hΩ_open.measurableSet fun p hp => ?_
          rw [← hP_eq_polar, smul_eq_mul]
          simp only [F, indicator_of_mem (hP_maps p hp)]
          rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      _ ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • F (1 - Complex.polarCoord.symm p) ∂(volume.prod volume) :=
          lintegral_mono_set hΩ_sub
      _ = ∫⁻ z : ℂ, F z ∂volume := hpol
      _ = ∫⁻ z in D1, ENNReal.ofReal (‖deriv ψ z‖ ^ 2) ∂volume := lintegral_indicator measurableSet_ball _
      _ ≤ ENNReal.ofReal A := hψ_energy
  have hex_r : ∃ r ∈ Ioo (δ ^ 2) δ, g r ≤ ENNReal.ofReal (2 * A / (r * Real.log (1 / δ))) := by
    by_contra hbad; push Not at hbad
    have hlog_eq : ∫ r in δ ^ 2..δ, (1 / r) = Real.log (1 / δ) := by
      have hpos1 : 0 < δ ^ 2 := sq_pos_of_pos hδ0
      have h := integral_one_div_of_pos hpos1 hδ0
      rw [h]; congr 1; field_simp [hδ0.ne']
    have hint_low : ENNReal.ofReal (2 * A) ≤ ∫⁻ r in Ioo (δ ^ 2) δ, g r ∂volume := by
      calc ENNReal.ofReal (2 * A)
          = ENNReal.ofReal (2 * A / Real.log (1 / δ) * Real.log (1 / δ)) := by
              congr 1; field_simp [hlog_pos.ne']
        _ = ENNReal.ofReal (2 * A / Real.log (1 / δ)) * ENNReal.ofReal (∫ r in δ ^ 2..δ, (1 / r)) := by
              rw [hlog_eq, ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (2 * A / Real.log (1 / δ)) * ∫⁻ r in Ioo (δ ^ 2) δ, ENNReal.ofReal (1 / r) ∂volume := by
              congr 1
              rw [intervalIntegral.integral_of_le (by nlinarith : δ ^ 2 ≤ δ)]
              have hint_on : IntegrableOn (fun r : ℝ => 1 / r) (Ioc (δ ^ 2) δ) volume :=
                ((continuousOn_id.inv₀ fun r hr => (lt_of_lt_of_le (sq_pos_of_pos hδ0) hr.1).ne').congr
                  (fun r _ => one_div r)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
              have hnn : 0 ≤ᵐ[volume.restrict (Ioc (δ ^ 2) δ)] (fun r : ℝ => 1 / r) :=
                (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
                  one_div_nonneg.mpr ((sq_pos_of_pos hδ0).trans hr.1).le
              rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on hnn,
                MeasureTheory.setLIntegral_congr Ioo_ae_eq_Ioc.symm]
        _ = ∫⁻ r in Ioo (δ ^ 2) δ, ENNReal.ofReal (2 * A / (r * Real.log (1 / δ))) ∂volume := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ ∫⁻ r in Ioo (δ ^ 2) δ, g r ∂volume :=
              setLIntegral_mono' measurableSet_Ioo fun r hr => (hbad r hr).le
    have hle := hint_low.trans hE_int
    have : 2 * A ≤ A := (ENNReal.ofReal_le_ofReal_iff hA.le).mp hle
    linarith
  obtain ⟨r, hr, hgr⟩ := hex_r
  have hr_pos : 0 < r := (sq_pos_of_pos hδ0).trans hr.1
  let θ := Real.arccos (r / 2)
  have hθ_pos : 0 < θ := arccos_pos.mpr (by linarith [hr.2])
  have hθ_lt : θ < π / 2 := by
    have hlt : Real.arccos (r / 2) < Real.arccos 0 :=
      Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩
        (show (0 : ℝ) < r / 2 by linarith)
    rw [Real.arccos_zero] at hlt; exact hlt
  let γ (t : ℝ) : ℂ := ψ (P (r, t))
  have hcs (t₁ t₂ : ℝ) (h1 : -θ < t₁) (hle : t₁ ≤ t₂) (h2 : t₂ < θ) :
      ‖γ t₂ - γ t₁‖ ≤ Real.sqrt ((t₂ - t₁) * (2 * A / Real.log (1 / δ))) := by
    have hsub : Icc t₁ t₂ ⊆ Ioo (-θ) θ := fun t ⟨ha, hb⟩ => ⟨lt_of_lt_of_le h1 ha, lt_of_le_of_lt hb h2⟩
    have hcont_P : Continuous (fun s : ℝ => P (r, s)) := by
      change Continuous fun s : ℝ => (1 : ℂ) - (r : ℂ) * exp ((s : ℂ) * I); fun_prop
    have hhd : ∀ t ∈ uIcc t₁ t₂,
        HasDerivAt γ (deriv ψ (P (r, t)) * (-(r : ℂ) * exp ((t : ℂ) * I) * I)) t := by
      intro t ht
      rw [uIcc_of_le hle] at ht
      have hp : P (r, t) ∈ D1 := hP_maps (r, t) ⟨hr, hsub ht⟩
      have hd1 := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hp)).hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ => P (r, s)) (-(r : ℂ) * exp ((t : ℂ) * I) * I) t := by
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
        have he2 : HasDerivAt (fun s : ℝ => exp ((s : ℂ) * I))
            (exp ((t : ℂ) * I) * I) t :=
          (hasDerivAt_exp ((t : ℂ) * I)).comp t hlin
        have hsub2 := (hasDerivAt_const t (1 : ℂ)).sub (he2.const_mul (r : ℂ))
        exact hsub2.congr_deriv (by ring)
      have hsc := HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℂ) t hd1 hd2
      simpa only [Function.comp_def, smul_eq_mul, mul_comm] using hsc
    have hcont_d : ContinuousOn (fun t : ℝ =>
        deriv ψ (P (r, t)) * (-(r : ℂ) * exp ((t : ℂ) * I) * I)) (Icc t₁ t₂) := by
      intro t ht
      have hp : P (r, t) ∈ D1 := hP_maps (r, t) ⟨hr, hsub ht⟩
      have h1' : ContinuousAt (fun s : ℝ => deriv ψ (P (r, s))) t :=
        ContinuousAt.comp (g := deriv ψ) (f := fun s : ℝ => P (r, s))
          ((hψ_diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hp))
          hcont_P.continuousAt
      have h2' : ContinuousAt (fun s : ℝ => -(r : ℂ) * exp ((s : ℂ) * I) * I) t := by
        fun_prop
      exact (h1'.mul h2').continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
      ((by rwa [uIcc_of_le hle] : ContinuousOn _ [[t₁, t₂]]).intervalIntegrable)
    have hnorm_le : ‖γ t₂ - γ t₁‖ ≤ ∫ t in t₁..t₂, ‖deriv ψ (P (r, t))‖ * r := by
      rw [← hftc]
      calc ‖∫ t in t₁..t₂, deriv ψ (P (r, t)) * (-(r : ℂ) * exp ((t : ℂ) * I) * I)‖
          ≤ ∫ t in t₁..t₂, ‖deriv ψ (P (r, t)) * (-(r : ℂ) * exp ((t : ℂ) * I) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle
        _ = ∫ t in t₁..t₂, ‖deriv ψ (P (r, t))‖ * r := by
            congr 1; ext t
            simp [norm_exp_ofReal_mul_I, norm_I, norm_real,
              norm_of_nonneg hr_pos.le]
    have hcont_f : ContinuousOn (fun t : ℝ => ‖deriv ψ (P (r, t))‖ * r) (Icc t₁ t₂) := by
      intro t ht
      have hp : P (r, t) ∈ D1 := hP_maps (r, t) ⟨hr, hsub ht⟩
      have h1' : ContinuousAt (fun s : ℝ => deriv ψ (P (r, s))) t :=
        ContinuousAt.comp (g := deriv ψ) (f := fun s : ℝ => P (r, s))
          ((hψ_diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hp))
          hcont_P.continuousAt
      exact ((continuous_norm.continuousAt.comp h1').mul continuousAt_const).continuousWithinAt
    have hcs_sq := sq_intervalIntegral_le hle hcont_f
    have hsq_le : ∫ t in t₁..t₂, (‖deriv ψ (P (r, t))‖ * r) ^ 2 ≤ 2 * A / Real.log (1 / δ) := by
      have hrew : ∫ t in t₁..t₂, (‖deriv ψ (P (r, t))‖ * r) ^ 2 =
          r * ∫ t in t₁..t₂, ‖deriv ψ (P (r, t))‖ ^ 2 * r := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
      rw [hrew]
      have hlint : ∫⁻ t in Ioc t₁ t₂, ENNReal.ofReal (‖deriv ψ (P (r, t))‖ ^ 2 * r) ∂volume ≤ g r :=
        lintegral_mono_set (fun t ht => ⟨lt_of_lt_of_le h1 ht.1.le, lt_of_le_of_lt ht.2 h2⟩)
      have hreal : ∫ t in t₁..t₂, ‖deriv ψ (P (r, t))‖ ^ 2 * r ≤ 2 * A / (r * Real.log (1 / δ)) := by
        rw [intervalIntegral.integral_of_le hle]
        have hcont_g : ContinuousOn (fun t : ℝ => ‖deriv ψ (P (r, t))‖ ^ 2 * r) (Icc t₁ t₂) := by
          have : (fun t : ℝ => ‖deriv ψ (P (r, t))‖ ^ 2 * r) = fun t => (‖deriv ψ (P (r, t))‖ * r) ^ 2 / r := by
            ext t; field_simp [hr_pos.ne']
          rw [this]; exact (hcont_f.pow 2).div_const r
        have h1' := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          ((hcont_g.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun t => by positivity)
        have hle' : ENNReal.ofReal (∫ t in Ioc t₁ t₂, ‖deriv ψ (P (r, t))‖ ^ 2 * r ∂volume) ≤
            ENNReal.ofReal (2 * A / (r * Real.log (1 / δ))) := by
          rw [h1']; exact hlint.trans hgr
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle'
      calc r * ∫ t in t₁..t₂, ‖deriv ψ (P (r, t))‖ ^ 2 * r
          ≤ r * (2 * A / (r * Real.log (1 / δ))) := mul_le_mul_of_nonneg_left hreal hr_pos.le
        _ = 2 * A / Real.log (1 / δ) := by field_simp [hr_pos.ne']
    have hnn : 0 ≤ ∫ t in t₁..t₂, ‖deriv ψ (P (r, t))‖ * r :=
      intervalIntegral.integral_nonneg hle (fun t _ => by positivity)
    exact hnorm_le.trans (Real.le_sqrt_of_sq_le (hcs_sq.trans
      (mul_le_mul_of_nonneg_left hsq_le (by linarith))))
  have hc1 : Cauchy (Filter.map γ (𝓝[<] θ)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    let η := min θ (ε ^ 2 * Real.log (1 / δ) / (2 * A))
    have hη : 0 < η := lt_min hθ_pos (by positivity)
    refine ⟨γ '' Ioo (θ - η) θ, Filter.image_mem_map (Ioo_mem_nhdsLT (by linarith)), ?_⟩
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · rw [dist_comm]; exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge hle)
    rw [dist_eq, norm_sub_rev]
    have hbd := hcs t₁ t₂ (by linarith [min_le_left θ (ε ^ 2 * Real.log (1 / δ) / (2 * A)), ht₁.1]) hle ht₂.2
    have hdt : t₂ - t₁ < η := by linarith [ht₁.1, ht₂.2]
    have hlt_sq : (t₂ - t₁) * (2 * A / Real.log (1 / δ)) < ε ^ 2 := by
      have : (t₂ - t₁) * (2 * A / Real.log (1 / δ)) < η * (2 * A / Real.log (1 / δ)) :=
        mul_lt_mul_of_pos_right hdt (by positivity)
      have : η * (2 * A / Real.log (1 / δ)) ≤
          (ε ^ 2 * Real.log (1 / δ) / (2 * A)) * (2 * A / Real.log (1 / δ)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      have : (ε ^ 2 * Real.log (1 / δ) / (2 * A)) * (2 * A / Real.log (1 / δ)) = ε ^ 2 := by
        field_simp [hA.ne', hlog_pos.ne']
      linarith
    exact hbd.trans_lt (Real.sqrt_lt' hε |>.mpr hlt_sq)
  have hc2 : Cauchy (Filter.map γ (𝓝[>] (-θ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    let η := min θ (ε ^ 2 * Real.log (1 / δ) / (2 * A))
    have hη : 0 < η := lt_min hθ_pos (by positivity)
    refine ⟨γ '' Ioo (-θ) (-θ + η), Filter.image_mem_map (Ioo_mem_nhdsGT (by linarith)), ?_⟩
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · rw [dist_comm]; exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge hle)
    rw [dist_eq, norm_sub_rev]
    have hbd := hcs t₁ t₂ ht₁.1 hle (by linarith [min_le_left θ (ε ^ 2 * Real.log (1 / δ) / (2 * A)), ht₂.2])
    have hdt : t₂ - t₁ < η := by linarith [ht₁.1, ht₂.2]
    have hlt_sq : (t₂ - t₁) * (2 * A / Real.log (1 / δ)) < ε ^ 2 := by
      have : (t₂ - t₁) * (2 * A / Real.log (1 / δ)) < η * (2 * A / Real.log (1 / δ)) :=
        mul_lt_mul_of_pos_right hdt (by positivity)
      have : η * (2 * A / Real.log (1 / δ)) ≤
          (ε ^ 2 * Real.log (1 / δ) / (2 * A)) * (2 * A / Real.log (1 / δ)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      have : (ε ^ 2 * Real.log (1 / δ) / (2 * A)) * (2 * A / Real.log (1 / δ)) = ε ^ 2 := by
        field_simp [hA.ne', hlog_pos.ne']
      linarith
    exact hbd.trans_lt (Real.sqrt_lt' hε |>.mpr hlt_sq)
  obtain ⟨p₁, hp₁⟩ := CompleteSpace.complete hc1
  obtain ⟨p₂, hp₂⟩ := CompleteSpace.complete hc2
  have hdiam_t : ∀ t ∈ Ioo (-θ) θ, ‖γ t - p₁‖ ≤ Real.sqrt (2 * π * A / Real.log (1 / δ)) := by
    intro t ht
    refine le_of_tendsto ((tendsto_const_nhds.sub hp₁).norm) ?_
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    have hbd := hcs t s ht.1 hs.1.le hs.2
    rw [norm_sub_rev]
    exact hbd.trans (sqrt_le_sqrt (by
      have hst : s - t ≤ π := by linarith [ht.1, hs.2, hθ_lt]
      have hpos : 0 < A / Real.log (1 / δ) := div_pos hA hlog_pos
      calc (s - t) * (2 * A / Real.log (1 / δ))
          = (s - t) * 2 * (A / Real.log (1 / δ)) := by ring
        _ ≤ π * 2 * (A / Real.log (1 / δ)) := by nlinarith
        _ = 2 * π * A / Real.log (1 / δ) := by ring))
  have hp12 : ‖p₁ - p₂‖ ≤ Real.sqrt (2 * π * A / Real.log (1 / δ)) := by
    refine le_of_tendsto ((tendsto_const_nhds.sub hp₂).norm) ?_
    filter_upwards [Ioo_mem_nhdsGT (show -θ < θ by linarith)] with t ht
    rw [norm_sub_rev]; exact hdiam_t t ht
  exact ⟨r, hr, p₁, p₂, hp₁, hp₂, hdiam_t, hp12⟩
end Mo235589Cara
namespace Mo235589Riemann
private abbrev DOn (f : ℂ → ℂ) (s : Set ℂ) : Prop := DifferentiableOn ℂ f s
private abbrev UI := unitInterval
open scoped Real
open Complex (I exp normSq normSq_eq_norm_sq normSq_apply norm_real dist_eq norm_exp_ofReal_mul_I continuous_re exp_add exp_zero exp_log exp_ne_zero exp_two_pi_mul_I I_ne_zero re_le_norm add_re sub_re sub_im mul_re real_smul exp_nat_mul)
open Real (norm_of_nonneg pi_ne_zero)
open Set (Icc uIcc uIcc_of_le mem_Icc mem_preimage)
open Filter (mem_of_superset)
open Bornology (IsBounded)
open Finset (sum_congr sum_sub_distrib)
structure GridChain (n m : ℕ) where
  hM : ℤ → ℤ → ℤ
  vM : ℤ → ℤ → ℤ
  hM_supp : ∀ i j : ℤ, ¬ (0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j ≤ m) → hM i j = 0
  vM_supp : ∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j < m) → vM i j = 0
  closed : ∀ i j : ℤ, hM (i - 1) j + vM i (j - 1) = hM i j + vM i j
namespace GridChain
variable {n m : ℕ} (c : GridChain n m)
noncomputable def cellWind (i j : ℤ) : ℤ :=
  ∑ k ∈ Finset.Ioc i (n : ℤ), c.vM k j
lemma cellWind_eq_zero_of_ge {i j : ℤ} (hi : (n : ℤ) ≤ i) : c.cellWind i j = 0 := by
  unfold cellWind
  rw [Finset.Ioc_eq_empty (not_lt.mpr hi), Finset.sum_empty]
lemma cellWind_eq_zero_of_j_neg {i j : ℤ} (hj : j < 0) : c.cellWind i j = 0 := by
  unfold cellWind
  exact Finset.sum_eq_zero fun k _ => c.vM_supp k j (fun h => by omega)
lemma cellWind_eq_zero_of_j_ge {i j : ℤ} (hj : (m : ℤ) ≤ j) : c.cellWind i j = 0 := by
  unfold cellWind
  exact Finset.sum_eq_zero fun k _ => c.vM_supp k j (fun h => by omega)
lemma cellWind_sub_vert {i j : ℤ} (hi1 : i ≤ n) :
    c.cellWind (i - 1) j - c.cellWind i j = c.vM i j := by
  unfold cellWind
  have hsplit : Finset.Ioc (i - 1) (n : ℤ) = insert i (Finset.Ioc i (n : ℤ)) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  ring
lemma cellWind_sub_horiz {i j : ℤ} (hi1 : i < n) :
    c.cellWind i j - c.cellWind i (j - 1) = c.hM i j := by
  unfold cellWind
  rw [← sum_sub_distrib]
  have hterm : ∀ k : ℤ, c.vM k j - c.vM k (j - 1) = c.hM (k - 1) j - c.hM k j := fun k => by
    linarith [c.closed k j]
  simp_rw [hterm]
  have htele : ∀ a b : ℤ, a ≤ b →
      ∑ k ∈ Finset.Ioc a b, (c.hM (k - 1) j - c.hM k j) = c.hM a j - c.hM b j := by
    intro a b hab
    obtain ⟨d, hd⟩ := Int.exists_add_of_le hab
    subst hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hsplit : Finset.Ioc a (a + ((d + 1 : ℕ) : ℤ)) =
          insert (a + ((d + 1 : ℕ) : ℤ)) (Finset.Ioc a (a + (d : ℤ))) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
      have hsub : a + ((d + 1 : ℕ) : ℤ) - 1 = a + (d : ℤ) := by push_cast; ring
      rw [hsub]; ring
  rw [htele i (n : ℤ) hi1.le, c.hM_supp (n : ℤ) j (fun h => by omega), sub_zero]
lemma cellWind_eq_zero_of_lt_zero {i j : ℤ} (hi : i < 0) : c.cellWind i j = 0 := by
  have htele_h (y : ℤ) : ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), (c.hM (k - 1) y - c.hM k y) = 0 := by
    have htele : ∀ d : ℕ, ∑ k ∈ Finset.Icc (0 : ℤ) (d : ℤ), (c.hM (k - 1) y - c.hM k y) =
        c.hM (-1) y - c.hM (d : ℤ) y := by
      intro d; induction d with
      | zero => simp
      | succ d ih' =>
        have hs : Finset.Icc (0 : ℤ) ((d + 1 : ℕ) : ℤ) =
            insert ((d + 1 : ℕ) : ℤ) (Finset.Icc (0 : ℤ) (d : ℤ)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ih']
        have hsub : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by push_cast; ring
        rw [hsub]; ring
    rw [htele n, c.hM_supp (-1) y (fun h => by omega), c.hM_supp (n : ℤ) y (fun h => by omega), sub_self]
  have hrow : ∀ r : ℕ, ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), c.vM k (r : ℤ) = 0 := by
    intro r
    induction r with
    | zero =>
      have hsum : ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ),
          (c.hM (k - 1) 0 + c.vM k (-1) - c.hM k 0 - c.vM k 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by have := c.closed k 0; norm_num at this; linarith
      have hv : ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), c.vM k (-1) = 0 :=
        Finset.sum_eq_zero fun k _ => c.vM_supp k (-1) (fun h => by omega)
      have heq : ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), c.vM k 0 =
          (∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), (c.hM (k - 1) 0 - c.hM k 0)) +
          (∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), c.vM k (-1)) -
          (∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ),
            (c.hM (k - 1) 0 + c.vM k (-1) - c.hM k 0 - c.vM k 0)) := by
        rw [← Finset.sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by ring
      have h0 := heq.trans (by rw [htele_h 0, hv, hsum])
      simpa using h0
    | succ r ih =>
      have hsum : ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ),
          (c.hM (k - 1) ((r + 1 : ℕ) : ℤ) + c.vM k (r : ℤ) - c.hM k ((r + 1 : ℕ) : ℤ) - c.vM k ((r + 1 : ℕ) : ℤ)) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have := c.closed k ((r + 1 : ℕ) : ℤ)
          have hsub : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
          rw [hsub] at this; omega
      have heq : ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), c.vM k ((r + 1 : ℕ) : ℤ) =
          (∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), (c.hM (k - 1) ((r + 1 : ℕ) : ℤ) - c.hM k ((r + 1 : ℕ) : ℤ))) +
          (∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), c.vM k (r : ℤ)) -
          (∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ),
            (c.hM (k - 1) ((r + 1 : ℕ) : ℤ) + c.vM k (r : ℤ) - c.hM k ((r + 1 : ℕ) : ℤ) - c.vM k ((r + 1 : ℕ) : ℤ))) := by
        rw [← Finset.sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by ring
      rw [heq, htele_h _, ih, hsum]; ring
  by_cases hj : j < 0
  · exact c.cellWind_eq_zero_of_j_neg hj
  · have hj' : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (not_lt.mp hj)
    rw [← hj']
    unfold cellWind
    calc ∑ k ∈ Finset.Ioc i (n : ℤ), c.vM k (j.toNat : ℤ)
        = ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), c.vM k (j.toNat : ℤ) := by
          symm
          apply Finset.sum_subset (by intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢; omega)
          intro k hk hkn
          exact c.vM_supp k (j.toNat : ℤ) fun h => hkn (Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩)
      _ = 0 := hrow j.toNat
noncomputable def chainInt (xs : ℤ → ℝ) (ys : ℤ → ℝ) (f : ℂ → ℂ) : ℂ :=
  (∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Icc (0 : ℤ) m,
    (c.hM i j : ℂ) * ∫ x in xs i..xs (i + 1), f ((x : ℂ) + (ys j : ℂ) * I)) +
  I * (∑ i ∈ Finset.Icc (0 : ℤ) n, ∑ j ∈ Finset.Ico (0 : ℤ) m,
    (c.vM i j : ℂ) * ∫ y in ys j..ys (j + 1), f ((xs i : ℂ) + (y : ℂ) * I))
lemma sum_cellWind_rectInt (xs ys : ℤ → ℝ) (f : ℂ → ℂ) :
    ∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (0 : ℤ) m,
      (c.cellWind i j : ℂ) *
        ((∫ x in xs i..xs (i + 1), f ((x : ℂ) + (ys j : ℂ) * I)) -
         (∫ x in xs i..xs (i + 1), f ((x : ℂ) + (ys (j + 1) : ℂ) * I)) +
         I * (∫ y in ys j..ys (j + 1), f ((xs (i + 1) : ℂ) + (y : ℂ) * I)) -
         I * (∫ y in ys j..ys (j + 1), f ((xs i : ℂ) + (y : ℂ) * I))) =
    c.chainInt xs ys f := by
  unfold chainInt
  let hI (i j : ℤ) : ℂ := ∫ x in xs i..xs (i + 1), f ((x : ℂ) + (ys j : ℂ) * I)
  let vI (i j : ℤ) : ℂ := ∫ y in ys j..ys (j + 1), f ((xs i : ℂ) + (y : ℂ) * I)
  have hh_tele (i : ℤ) (hi1 : i < n) :
      ∑ j ∈ Finset.Ico (0 : ℤ) m, (c.cellWind i j : ℂ) * (hI i j - hI i (j + 1)) =
      ∑ j ∈ Finset.Icc (0 : ℤ) m, (c.hM i j : ℂ) * hI i j := by
    have h1 : ∑ j ∈ Finset.Ico (0 : ℤ) m, (c.cellWind i j : ℂ) * hI i j =
        ∑ j ∈ Finset.Icc (0 : ℤ) m, (c.cellWind i j : ℂ) * hI i j := by
      apply Finset.sum_subset (by intro j hj; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩)
      intro j hj hjn
      have hjm : j = m := by simp only [Finset.mem_Icc, Finset.mem_Ico] at hj hjn; omega
      simp [hjm, c.cellWind_eq_zero_of_j_ge (le_refl (m : ℤ))]
    have h2 : ∑ j ∈ Finset.Ico (0 : ℤ) m, (c.cellWind i j : ℂ) * hI i (j + 1) =
        ∑ j ∈ Finset.Icc (0 : ℤ) m, (c.cellWind i (j - 1) : ℂ) * hI i j := by
      have hbij : ∑ j ∈ Finset.Ico (0 : ℤ) m, (c.cellWind i j : ℂ) * hI i (j + 1) =
          ∑ j ∈ Finset.Icc (1 : ℤ) m, (c.cellWind i (j - 1) : ℂ) * hI i j :=
        Finset.sum_bij (fun j _ => j + 1)
          (fun j hj => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun j hj => ⟨j - 1, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega, by ring⟩)
          (fun j _ => by simp)
      rw [hbij]
      apply Finset.sum_subset (by intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)
      intro j hj hjn
      have hj0 : j = 0 := by simp only [Finset.mem_Icc] at hj hjn; omega
      simp [hj0, c.cellWind_eq_zero_of_j_neg (show (-1 : ℤ) < 0 by omega)]
    calc ∑ j ∈ Finset.Ico (0 : ℤ) m, (c.cellWind i j : ℂ) * (hI i j - hI i (j + 1))
        = (∑ j ∈ Finset.Ico (0 : ℤ) m, (c.cellWind i j : ℂ) * hI i j) -
          (∑ j ∈ Finset.Ico (0 : ℤ) m, (c.cellWind i j : ℂ) * hI i (j + 1)) := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ Finset.Icc (0 : ℤ) m, ((c.cellWind i j - c.cellWind i (j - 1) : ℤ) : ℂ) * hI i j := by
            rw [h1, h2, ← sum_sub_distrib]
            exact sum_congr rfl fun j _ => by push_cast; ring
      _ = ∑ j ∈ Finset.Icc (0 : ℤ) m, (c.hM i j : ℂ) * hI i j := by
            exact sum_congr rfl fun j _ => by rw [c.cellWind_sub_horiz hi1]
  have hv_tele (j : ℤ) :
      ∑ i ∈ Finset.Ico (0 : ℤ) n, (c.cellWind i j : ℂ) * (vI (i + 1) j - vI i j) =
      ∑ i ∈ Finset.Icc (0 : ℤ) n, (c.vM i j : ℂ) * vI i j := by
    have h1 : ∑ i ∈ Finset.Ico (0 : ℤ) n, (c.cellWind i j : ℂ) * vI (i + 1) j =
        ∑ i ∈ Finset.Icc (0 : ℤ) n, (c.cellWind (i - 1) j : ℂ) * vI i j := by
      have hbij : ∑ i ∈ Finset.Ico (0 : ℤ) n, (c.cellWind i j : ℂ) * vI (i + 1) j =
          ∑ i ∈ Finset.Icc (1 : ℤ) n, (c.cellWind (i - 1) j : ℂ) * vI i j :=
        Finset.sum_bij (fun i _ => i + 1)
          (fun i hi => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun i hi => ⟨i - 1, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢; omega, by ring⟩)
          (fun i _ => by simp)
      rw [hbij]
      apply Finset.sum_subset (by intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)
      intro i hi hin
      have hi0 : i = 0 := by simp only [Finset.mem_Icc] at hi hin; omega
      simp [hi0, c.cellWind_eq_zero_of_lt_zero (show (-1 : ℤ) < 0 by omega)]
    have h2 : ∑ i ∈ Finset.Ico (0 : ℤ) n, (c.cellWind i j : ℂ) * vI i j =
        ∑ i ∈ Finset.Icc (0 : ℤ) n, (c.cellWind i j : ℂ) * vI i j := by
      apply Finset.sum_subset (by intro i hi; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩)
      intro i hi hin
      have hin' : i = n := by simp only [Finset.mem_Icc, Finset.mem_Ico] at hi hin; omega
      simp [hin', c.cellWind_eq_zero_of_ge (le_refl (n : ℤ))]
    calc ∑ i ∈ Finset.Ico (0 : ℤ) n, (c.cellWind i j : ℂ) * (vI (i + 1) j - vI i j)
        = (∑ i ∈ Finset.Ico (0 : ℤ) n, (c.cellWind i j : ℂ) * vI (i + 1) j) -
          (∑ i ∈ Finset.Ico (0 : ℤ) n, (c.cellWind i j : ℂ) * vI i j) := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ Finset.Icc (0 : ℤ) n, ((c.cellWind (i - 1) j - c.cellWind i j : ℤ) : ℂ) * vI i j := by
            rw [h1, h2, ← sum_sub_distrib]
            exact sum_congr rfl fun i _ => by push_cast; ring
      _ = ∑ i ∈ Finset.Icc (0 : ℤ) n, (c.vM i j : ℂ) * vI i j := by
            exact sum_congr rfl fun i hi => by
              have hi' := Finset.mem_Icc.mp hi
              rw [c.cellWind_sub_vert hi'.2]
  have hsplit : ∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (0 : ℤ) m,
      (c.cellWind i j : ℂ) * (hI i j - hI i (j + 1) + I * vI (i + 1) j - I * vI i j) =
      (∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (0 : ℤ) m,
        (c.cellWind i j : ℂ) * (hI i j - hI i (j + 1))) +
      I * (∑ j ∈ Finset.Ico (0 : ℤ) m, ∑ i ∈ Finset.Ico (0 : ℤ) n,
        (c.cellWind i j : ℂ) * (vI (i + 1) j - vI i j)) := by
    calc _ = (∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (0 : ℤ) m,
              (c.cellWind i j : ℂ) * (hI i j - hI i (j + 1))) +
             (∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (0 : ℤ) m,
              I * ((c.cellWind i j : ℂ) * (vI (i + 1) j - vI i j))) := by
            rw [← Finset.sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            exact sum_congr rfl fun j _ => by ring
      _ = _ := by
            congr 1
            rw [Finset.sum_comm, Finset.mul_sum]
            refine sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  change ∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (0 : ℤ) m,
      (c.cellWind i j : ℂ) * (hI i j - hI i (j + 1) + I * vI (i + 1) j - I * vI i j) = _
  rw [hsplit]
  congr 1
  · exact sum_congr rfl fun i hi => hh_tele i (Finset.mem_Ico.mp hi).2
  · congr 1
    calc ∑ j ∈ Finset.Ico (0 : ℤ) m, ∑ i ∈ Finset.Ico (0 : ℤ) n,
          (c.cellWind i j : ℂ) * (vI (i + 1) j - vI i j)
        = ∑ j ∈ Finset.Ico (0 : ℤ) m, ∑ i ∈ Finset.Icc (0 : ℤ) n, (c.vM i j : ℂ) * vI i j :=
          sum_congr rfl fun j _ => hv_tele j
      _ = ∑ i ∈ Finset.Icc (0 : ℤ) n, ∑ j ∈ Finset.Ico (0 : ℤ) m, (c.vM i j : ℂ) * vI i j :=
          Finset.sum_comm
lemma chainInt_eq_zero_of_connected_compl {U : Set ℂ} {xs ys : ℤ → ℝ}
    (hxs : StrictMonoOn xs (Icc (0 : ℤ) n)) (hys : StrictMonoOn ys (Icc (0 : ℤ) m))
    (hUcompl : IsConnected Uᶜ) (hUbdd : IsBounded U)
    (hh_out : ∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j ≤ m → c.hM i j ≠ 0 →
      (Icc (xs i) (xs (i + 1)) ×ℂ {ys j}) ⊆ U)
    (hv_out : ∀ i j : ℤ, 0 ≤ i → i ≤ n → 0 ≤ j → j < m → c.vM i j ≠ 0 →
      ({xs i} ×ℂ Icc (ys j) (ys (j + 1))) ⊆ U)
    {f : ℂ → ℂ} (hf : DOn f U) :
    c.chainInt xs ys f = 0 := by
  rw [← c.sum_cellWind_rectInt xs ys f]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  have hi' := Finset.mem_Ico.mp hi
  have hj' := Finset.mem_Ico.mp hj
  let cell (a b : ℤ) : Set ℂ := Icc (xs a) (xs (a + 1)) ×ℂ Icc (ys b) (ys (b + 1))
  by_cases hw : c.cellWind i j = 0
  · simp [hw]
  · -- Show cell i j ⊆ U! Otherwise Uᶜ meets cell i j, so cellWind i j = 0!
    suffices hsub : cell i j ⊆ U by
      have hrect := integral_boundary_rect_eq_zero_of_differentiableOn f
        ((xs i : ℂ) + (ys j : ℂ) * I) ((xs (i + 1) : ℂ) + (ys (j + 1) : ℂ) * I)
        (by
          have h1 : xs i ≤ xs (i + 1) := (hxs ⟨hi'.1, hi'.2.le⟩ ⟨by omega, by omega⟩ (by omega)).le
          have h2 : ys j ≤ ys (j + 1) := (hys ⟨hj'.1, hj'.2.le⟩ ⟨by omega, by omega⟩ (by omega)).le
          have hsub' : (uIcc ((xs i : ℂ) + (ys j : ℂ) * I).re ((xs (i + 1) : ℂ) + (ys (j + 1) : ℂ) * I).re ×ℂ
              uIcc ((xs i : ℂ) + (ys j : ℂ) * I).im ((xs (i + 1) : ℂ) + (ys (j + 1) : ℂ) * I).im) ⊆ U := by
            simp only [add_re, Complex.ofReal_re, mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
              Complex.add_im, Complex.mul_im, zero_add, uIcc_of_le h1, uIcc_of_le h2]
            exact hsub
          exact hf.mono hsub')
      simp only [add_re, Complex.ofReal_re, mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] at hrect
      rw [hrect, mul_zero]
    by_contra hnot
    obtain ⟨z₀, hz₀c, hz₀U⟩ := not_subset.mp hnot
    let k₀ : ℤ := c.cellWind i j
    have hk₀ : k₀ ≠ 0 := hw
    let extCell (a b : ℤ) : Set ℂ :=
      (if a < 0 then Set.Iic (xs 0) else if n ≤ a then Set.Ici (xs n) else Icc (xs a) (xs (a + 1))) ×ℂ
      (if b < 0 then Set.Iic (ys 0) else if m ≤ b then Set.Ici (ys m) else Icc (ys b) (ys (b + 1)))
    have hcell_sub (a b : ℤ) (ha0 : 0 ≤ a) (ha1 : a < n) (hb0 : 0 ≤ b) (hb1 : b < m) :
        extCell a b = cell a b := by
      simp [extCell, cell, not_lt.mpr ha0, not_le.mpr ha1, not_lt.mpr hb0, not_le.mpr hb1]
    have hcov_univ : ∀ p : ℂ, ∃ a b : ℤ, -1 ≤ a ∧ a ≤ n ∧ -1 ≤ b ∧ b ≤ m ∧ p ∈ extCell a b := by
      intro p
      have hx : ∃ a : ℤ, -1 ≤ a ∧ a ≤ n ∧
          p.re ∈ (if a < 0 then Set.Iic (xs 0) else if n ≤ a then Set.Ici (xs n) else Icc (xs a) (xs (a + 1))) := by
        by_cases h0 : p.re ≤ xs 0
        · exact ⟨-1, le_refl _, by omega, by simp [h0]⟩
        · by_cases hn : xs n ≤ p.re
          · exact ⟨n, by omega, le_refl _, by simp [not_lt.mpr (Int.natCast_nonneg n), hn]⟩
          · push Not at h0 hn
            have hex : ∃ a : ℕ, a < n ∧ xs a ≤ p.re ∧ p.re ≤ xs (a + 1) := by
              by_contra hall; push Not at hall
              have hind : ∀ r : ℕ, r ≤ n → xs r < p.re := by
                intro r hr; induction r with
                | zero => exact h0
                | succ r ih => exact hall r (by omega) (ih (by omega)).le
              exact not_lt.mpr hn.le (hind n (le_refl n))
            obtain ⟨a, ha, hle1, hle2⟩ := hex
            exact ⟨a, by omega, by omega, by
              simp [not_lt.mpr (Int.natCast_nonneg a), not_le.mpr (by exact_mod_cast ha : (a : ℤ) < n)]
              exact ⟨hle1, hle2⟩⟩
      have hy : ∃ b : ℤ, -1 ≤ b ∧ b ≤ m ∧
          p.im ∈ (if b < 0 then Set.Iic (ys 0) else if m ≤ b then Set.Ici (ys m) else Icc (ys b) (ys (b + 1))) := by
        by_cases h0 : p.im ≤ ys 0
        · exact ⟨-1, le_refl _, by omega, by simp [h0]⟩
        · by_cases hm : ys m ≤ p.im
          · exact ⟨m, by omega, le_refl _, by simp [not_lt.mpr (Int.natCast_nonneg m), hm]⟩
          · push Not at h0 hm
            have hex : ∃ b : ℕ, b < m ∧ ys b ≤ p.im ∧ p.im ≤ ys (b + 1) := by
              by_contra hall; push Not at hall
              have hind : ∀ r : ℕ, r ≤ m → ys r < p.im := by
                intro r hr; induction r with
                | zero => exact h0
                | succ r ih => exact hall r (by omega) (ih (by omega)).le
              exact not_lt.mpr hm.le (hind m (le_refl m))
            obtain ⟨b, hb, hle1, hle2⟩ := hex
            exact ⟨b, by omega, by omega, by
              simp [not_lt.mpr (Int.natCast_nonneg b), not_le.mpr (by exact_mod_cast hb : (b : ℤ) < m)]
              exact ⟨hle1, hle2⟩⟩
      obtain ⟨a, ha1, ha2, hpa⟩ := hx
      obtain ⟨b, hb1, hb2, hpb⟩ := hy
      exact ⟨a, b, ha1, ha2, hb1, hb2, hpa, hpb⟩
    have hadj_x (a b : ℤ) (ha : -1 ≤ a) (ha' : a < n) (hb : -1 ≤ b) (hb' : b ≤ m) (p : ℂ)
        (hpU : p ∈ Uᶜ) (hp1 : p ∈ extCell a b) (hp2 : p ∈ extCell (a + 1) b) :
        c.cellWind a b = c.cellWind (a + 1) b := by
      by_cases hbn : b < 0
      · simp [c.cellWind_eq_zero_of_j_neg hbn]
      · by_cases hbm : (m : ℤ) ≤ b
        · simp [c.cellWind_eq_zero_of_j_ge hbm]
        · have hb0 : 0 ≤ b := not_lt.mp hbn
          have hb1 : b < m := not_le.mp hbm
          have hpx : p.re = xs (a + 1) := by
            have h1 := hp1.1; have h2 := hp2.1
            by_cases ha0 : a < 0
            · have haeq : a = -1 := by omega
              subst haeq
              simp only [show (-1 : ℤ) < 0 by omega, if_true, mem_preimage, Set.mem_Iic] at h1
              simp only [show (-1 + 1 : ℤ) = 0 by omega, show ¬ ((0 : ℤ) < 0) by omega, if_false] at h2
              rw [show (-1 + 1 : ℤ) = 0 by omega]
              by_cases hn0 : n = 0
              · subst hn0; simp only [Nat.cast_zero, le_refl, if_true, mem_preimage, Set.mem_Ici] at h2; linarith
              · simp only [show ¬ ((n : ℤ) ≤ 0) by omega, if_false, mem_preimage, mem_Icc] at h2
                linarith
            · by_cases han : (n : ℤ) ≤ a + 1
              · have haeq : a + 1 = n := by omega
                simp only [ha0, if_false, not_le.mpr ha', mem_preimage, mem_Icc] at h1
                simp only [haeq, show ¬ ((n : ℤ) < 0) by omega, if_false, le_refl, if_true, mem_preimage, Set.mem_Ici] at h2
                rw [haeq] at h1 ⊢; linarith
              · simp only [ha0, if_false, not_le.mpr ha', mem_preimage, mem_Icc] at h1
                simp only [show ¬ (a + 1 < 0) by omega, if_false, han, if_false, mem_preimage, mem_Icc] at h2
                linarith
          have hpy : p.im ∈ Icc (ys b) (ys (b + 1)) := by
            simpa [extCell, not_lt.mpr hb0, not_le.mpr hb1] using hp1.2
          have hdiff := c.cellWind_sub_vert (i := a + 1) (j := b) (show a + 1 ≤ n by omega)
          simp only [add_sub_cancel_right] at hdiff
          have hv0 : c.vM (a + 1) b = 0 := by
            by_contra hne
            have hin := hv_out (a + 1) b (by omega) (by omega) hb0 hb1 hne ⟨hpx, hpy⟩
            exact hpU hin
          linarith
    have hadj_y (a b : ℤ) (ha : -1 ≤ a) (ha' : a ≤ n) (hb : -1 ≤ b) (hb' : b < m) (p : ℂ)
        (hpU : p ∈ Uᶜ) (hp1 : p ∈ extCell a b) (hp2 : p ∈ extCell a (b + 1)) :
        c.cellWind a b = c.cellWind a (b + 1) := by
      by_cases han : a < 0
      · simp [c.cellWind_eq_zero_of_lt_zero han]
      · by_cases ham : (n : ℤ) ≤ a
        · simp [c.cellWind_eq_zero_of_ge ham]
        · have ha0 : 0 ≤ a := not_lt.mp han
          have ha1 : a < n := not_le.mp ham
          have hpy : p.im = ys (b + 1) := by
            have h1 := hp1.2; have h2 := hp2.2
            by_cases hb0 : b < 0
            · have hbeq : b = -1 := by omega
              subst hbeq
              simp only [show (-1 : ℤ) < 0 by omega, if_true, mem_preimage, Set.mem_Iic] at h1
              simp only [show (-1 + 1 : ℤ) = 0 by omega, show ¬ ((0 : ℤ) < 0) by omega, if_false] at h2
              rw [show (-1 + 1 : ℤ) = 0 by omega]
              by_cases hm0 : m = 0
              · subst hm0; simp only [Nat.cast_zero, le_refl, if_true, mem_preimage, Set.mem_Ici] at h2; linarith
              · simp only [show ¬ ((m : ℤ) ≤ 0) by omega, if_false, mem_preimage, mem_Icc] at h2
                linarith
            · by_cases hbm : (m : ℤ) ≤ b + 1
              · have hbeq : b + 1 = m := by omega
                simp only [hb0, if_false, not_le.mpr hb', mem_preimage, mem_Icc] at h1
                simp only [hbeq, show ¬ ((m : ℤ) < 0) by omega, if_false, le_refl, if_true, mem_preimage, Set.mem_Ici] at h2
                rw [hbeq] at h1 ⊢; linarith
              · simp only [hb0, if_false, not_le.mpr hb', mem_preimage, mem_Icc] at h1
                simp only [show ¬ (b + 1 < 0) by omega, if_false, hbm, if_false, mem_preimage, mem_Icc] at h2
                linarith
          have hpx : p.re ∈ Icc (xs a) (xs (a + 1)) := by
            simpa [extCell, not_lt.mpr ha0, not_le.mpr ha1] using hp1.1
          have hh0 : c.hM a (b + 1) = 0 := by
            by_contra hne
            have hin := hh_out a (b + 1) ha0 ha1 (by omega) (by omega) hne ⟨hpx, hpy⟩
            exact hpU hin
          have hdiff := c.cellWind_sub_horiz (i := a) (j := b + 1) ha1
          simp only [add_sub_cancel_right] at hdiff
          linarith
    let idx := Finset.Icc (-1 : ℤ) n ×ˢ Finset.Icc (-1 : ℤ) m
    let A : Set ℂ := ⋃ ab ∈ idx.filter (fun p => c.cellWind p.1 p.2 = 0), extCell ab.1 ab.2
    let B : Set ℂ := ⋃ ab ∈ idx.filter (fun p => c.cellWind p.1 p.2 ≠ 0), extCell ab.1 ab.2
    have hcl_ext (a b : ℤ) : IsClosed (extCell a b) := by
      refine IsClosed.reProdIm ?_ ?_
      · split_ifs <;> [exact isClosed_Iic; exact isClosed_Ici; exact isClosed_Icc]
      · split_ifs <;> [exact isClosed_Iic; exact isClosed_Ici; exact isClosed_Icc]
    have hAcl : IsClosed A :=
      isClosed_biUnion_finset fun ab _ => hcl_ext ab.1 ab.2
    have hBcl : IsClosed B :=
      isClosed_biUnion_finset fun ab _ => hcl_ext ab.1 ab.2
    have hcov : Uᶜ ⊆ A ∪ B := by
      intro p _
      obtain ⟨a, b, ha1, ha2, hb1, hb2, hp⟩ := hcov_univ p
      have hidx : (a, b) ∈ idx := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha2⟩, Finset.mem_Icc.mpr ⟨hb1, hb2⟩⟩
      by_cases h0 : c.cellWind a b = 0
      · left; exact Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hidx, h0⟩, hp⟩
      · right; exact Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hidx, h0⟩, hp⟩
    have hA_ne : (Uᶜ ∩ A).Nonempty := by
      obtain ⟨R, hR⟩ := hUbdd.subset_closedBall (0 : ℂ)
      let p : ℂ := ((max (xs n) R + 1 : ℝ) : ℂ)
      have hpU : p ∈ Uᶜ := fun h => by
        have := hR h; rw [mem_closedBall_zero_iff] at this
        have hre : p.re = max (xs n) R + 1 := by simp [p]
        have := (re_le_norm p).trans this
        linarith [le_max_right (xs n) R]
      refine ⟨p, hpU, ?_⟩
      obtain ⟨a, b, ha1, ha2, hb1, hb2, hp'⟩ := hcov_univ p
      have han : a = n := by
        by_contra hne
        have ha_lt : a < n := lt_of_le_of_ne ha2 hne
        have h1 := hp'.1
        by_cases ha0 : a < 0
        · simp [ha0, p] at h1
          have := hxs.monotoneOn ⟨le_refl 0, Int.natCast_nonneg n⟩ ⟨Int.natCast_nonneg n, le_refl _⟩ (Int.natCast_nonneg n)
          linarith [le_max_left (xs n) R]
        · simp [ha0, not_le.mpr ha_lt, p] at h1
          have := hxs.monotoneOn ⟨by omega, by omega⟩ ⟨Int.natCast_nonneg n, le_refl _⟩ (by omega : a + 1 ≤ n)
          linarith [le_max_left (xs n) R, h1.2]
      have hidx : (a, b) ∈ idx := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha2⟩, Finset.mem_Icc.mpr ⟨hb1, hb2⟩⟩
      have hw0 : c.cellWind a b = 0 := by rw [han]; exact c.cellWind_eq_zero_of_ge (le_refl (n : ℤ))
      exact Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨hidx, hw0⟩, hp'⟩
    have hB_ne : (Uᶜ ∩ B).Nonempty := ⟨z₀, hz₀U,
      Set.mem_iUnion₂.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hw⟩,
        by rwa [hcell_sub i j hi'.1 hi'.2 hj'.1 hj'.2]⟩⟩
    have hdisj : ¬ (Uᶜ ∩ (A ∩ B)).Nonempty := by
      rintro ⟨p, hpU, hpA, hpB⟩
      obtain ⟨⟨a₁, b₁⟩, h1, hp1⟩ := mem_iUnion₂.mp hpA
      obtain ⟨⟨a₂, b₂⟩, h2, hp2⟩ := mem_iUnion₂.mp hpB
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      have hbnd1 := Finset.mem_product.mp h1'.1
      have hbnd2 := Finset.mem_product.mp h2'.1
      have hxa1 := Finset.mem_Icc.mp hbnd1.1
      have hyb1 := Finset.mem_Icc.mp hbnd1.2
      have hxa2 := Finset.mem_Icc.mp hbnd2.1
      have hyb2 := Finset.mem_Icc.mp hbnd2.2
      have hstep_x : ∀ a₁ a₂ b : ℤ, -1 ≤ a₁ → a₁ ≤ n → -1 ≤ a₂ → a₂ ≤ n → -1 ≤ b → b ≤ m →
          p ∈ extCell a₁ b → p ∈ extCell a₂ b → c.cellWind a₁ b = c.cellWind a₂ b := by
        intro a₁ a₂ b h1l h1r h2l h2r hbl hbr hp₁ hp₂
        wlog hle : a₁ ≤ a₂ generalizing a₁ a₂
        · exact (this a₂ a₁ h2l h2r h1l h1r hp₂ hp₁ (le_of_not_ge hle)).symm
        obtain ⟨d, hd⟩ := Int.exists_add_of_le hle
        subst hd
        induction d with
        | zero => simp
        | succ d ih =>
          have hadd : a₁ + ((d + 1 : ℕ) : ℤ) = a₁ + (d : ℤ) + 1 := by push_cast; ring
          have hmid : p ∈ extCell (a₁ + (d : ℤ)) b := by
            refine ⟨?_, hp₁.2⟩
            have h1x := hp₁.1; have h2x := hp₂.1
            rw [hadd] at h2x h2r h2l
            have hlt1 : a₁ + (d : ℤ) < n := by omega
            by_cases hneg : a₁ + (d : ℤ) < 0
            · simp only [hneg, if_true, mem_preimage, Set.mem_Iic]
              simp only [show a₁ < 0 by omega, if_true, mem_preimage, Set.mem_Iic] at h1x; exact h1x
            · simp only [hneg, if_false, not_le.mpr hlt1, mem_preimage, mem_Icc]
              have hle_left : xs (a₁ + (d : ℤ)) ≤ p.re := by
                have h2lo : xs (a₁ + (d : ℤ) + 1) ≤ p.re := by
                  by_cases hge2 : (n : ℤ) ≤ a₁ + (d : ℤ) + 1
                  · have heq : a₁ + (d : ℤ) + 1 = n := by omega
                    rw [heq] at h2x ⊢
                    simp only [show ¬ ((n : ℤ) < 0) by omega, if_false, le_refl, if_true, mem_preimage, Set.mem_Ici] at h2x
                    exact h2x
                  · simp only [show ¬ (a₁ + (d : ℤ) + 1 < 0) by omega, if_false, hge2, if_false, mem_preimage, mem_Icc] at h2x
                    exact h2x.1
                have hm : xs (a₁ + (d : ℤ)) ≤ xs (a₁ + (d : ℤ) + 1) :=
                  hxs.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
                exact hm.trans h2lo
              have hle_right : p.re ≤ xs (a₁ + (d : ℤ) + 1) := by
                by_cases ha10 : a₁ < 0
                · simp only [ha10, if_true, mem_preimage, Set.mem_Iic] at h1x
                  have hm := hxs.monotoneOn ⟨le_refl 0, Int.natCast_nonneg n⟩ ⟨by omega, by omega⟩ (by omega : 0 ≤ a₁ + (d : ℤ) + 1)
                  exact h1x.trans hm
                · simp only [ha10, if_false, not_le.mpr (by omega : a₁ < n), mem_preimage, mem_Icc] at h1x
                  have hm := hxs.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega : a₁ + 1 ≤ a₁ + (d : ℤ) + 1)
                  exact h1x.2.trans hm
              exact ⟨hle_left, hle_right⟩
          have hstep1 := ih (by omega) (by omega) hmid (by omega)
          have hstep2 := hadj_x (a₁ + (d : ℤ)) b (by omega) (by omega) hbl hbr p hpU hmid
            (by rw [← hadd]; exact hp₂)
          rw [hstep1, hstep2]; congr 1; push_cast; ring
      have hstep_y : ∀ a b₁ b₂ : ℤ, -1 ≤ a → a ≤ n → -1 ≤ b₁ → b₁ ≤ m → -1 ≤ b₂ → b₂ ≤ m →
          p ∈ extCell a b₁ → p ∈ extCell a b₂ → c.cellWind a b₁ = c.cellWind a b₂ := by
        intro a b₁ b₂ hal har h1l h1r h2l h2r hp₁ hp₂
        wlog hle : b₁ ≤ b₂ generalizing b₁ b₂
        · exact (this b₂ b₁ h2l h2r h1l h1r hp₂ hp₁ (le_of_not_ge hle)).symm
        obtain ⟨d, hd⟩ := Int.exists_add_of_le hle
        subst hd
        induction d with
        | zero => simp
        | succ d ih =>
          have hadd : b₁ + ((d + 1 : ℕ) : ℤ) = b₁ + (d : ℤ) + 1 := by push_cast; ring
          have hmid : p ∈ extCell a (b₁ + (d : ℤ)) := by
            refine ⟨hp₁.1, ?_⟩
            have h1y := hp₁.2; have h2y := hp₂.2
            rw [hadd] at h2y h2r h2l
            have hlt1 : b₁ + (d : ℤ) < m := by omega
            by_cases hneg : b₁ + (d : ℤ) < 0
            · simp only [hneg, if_true, mem_preimage, Set.mem_Iic]
              simp only [show b₁ < 0 by omega, if_true, mem_preimage, Set.mem_Iic] at h1y; exact h1y
            · simp only [hneg, if_false, not_le.mpr hlt1, mem_preimage, mem_Icc]
              have hle_left : ys (b₁ + (d : ℤ)) ≤ p.im := by
                have h2lo : ys (b₁ + (d : ℤ) + 1) ≤ p.im := by
                  by_cases hge2 : (m : ℤ) ≤ b₁ + (d : ℤ) + 1
                  · have heq : b₁ + (d : ℤ) + 1 = m := by omega
                    rw [heq] at h2y ⊢
                    simp only [show ¬ ((m : ℤ) < 0) by omega, if_false, le_refl, if_true, mem_preimage, Set.mem_Ici] at h2y
                    exact h2y
                  · simp only [show ¬ (b₁ + (d : ℤ) + 1 < 0) by omega, if_false, hge2, if_false, mem_preimage, mem_Icc] at h2y
                    exact h2y.1
                have hm : ys (b₁ + (d : ℤ)) ≤ ys (b₁ + (d : ℤ) + 1) :=
                  hys.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
                exact hm.trans h2lo
              have hle_right : p.im ≤ ys (b₁ + (d : ℤ) + 1) := by
                by_cases hb10 : b₁ < 0
                · simp only [hb10, if_true, mem_preimage, Set.mem_Iic] at h1y
                  have hm := hys.monotoneOn ⟨le_refl 0, Int.natCast_nonneg m⟩ ⟨by omega, by omega⟩ (by omega : 0 ≤ b₁ + (d : ℤ) + 1)
                  exact h1y.trans hm
                · simp only [hb10, if_false, not_le.mpr (by omega : b₁ < m), mem_preimage, mem_Icc] at h1y
                  have hm := hys.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega : b₁ + 1 ≤ b₁ + (d : ℤ) + 1)
                  exact h1y.2.trans hm
              exact ⟨hle_left, hle_right⟩
          have hstep1 := ih (by omega) (by omega) hmid (by omega)
          have hstep2 := hadj_y a (b₁ + (d : ℤ)) hal har (by omega) (by omega) p hpU hmid
            (by rw [← hadd]; exact hp₂)
          rw [hstep1, hstep2]; congr 1; push_cast; ring
      have heq : c.cellWind a₁ b₁ = c.cellWind a₂ b₂ :=
        (hstep_x a₁ a₂ b₁ hxa1.1 hxa1.2 hxa2.1 hxa2.2 hyb1.1 hyb1.2 hp1 ⟨hp2.1, hp1.2⟩).trans
        (hstep_y a₂ b₁ b₂ hxa2.1 hxa2.2 hyb1.1 hyb1.2 hyb2.1 hyb2.2 ⟨hp2.1, hp1.2⟩ hp2)
      exact h2'.2 (heq ▸ h1'.2)
    have hsplit := hUcompl.isPreconnected Bᶜ Aᶜ hBcl.isOpen_compl hAcl.isOpen_compl
      (fun p hp => by
        by_contra hnot
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
        exact hdisj ⟨p, hp, hnot.2, hnot.1⟩)
      (by obtain ⟨p, hpU, hpA⟩ := hA_ne; exact ⟨p, hpU, fun hpB => hdisj ⟨p, hpU, hpA, hpB⟩⟩)
      (by obtain ⟨p, hpU, hpB⟩ := hB_ne; exact ⟨p, hpU, fun hpA => hdisj ⟨p, hpU, hpA, hpB⟩⟩)
    obtain ⟨p, hpU, hpB, hpA⟩ := hsplit
    exact (hcov hpU).elim hpA hpB
end GridChain
def IsHVStep (U : Set ℂ) (p q : ℂ) : Prop :=
  (p.im = q.im ∧ (uIcc p.re q.re ×ℂ {p.im}) ⊆ U) ∨
  (p.re = q.re ∧ ({p.re} ×ℂ uIcc p.im q.im) ⊆ U)
noncomputable def hvInt (f : ℂ → ℂ) (p q : ℂ) : ℂ :=
  if p.im = q.im then
    ∫ x in p.re..q.re, f ((x : ℂ) + (p.im : ℂ) * I)
  else
    I * ∫ y in p.im..q.im, f ((p.re : ℂ) + (y : ℂ) * I)
lemma hvInt_symm (f : ℂ → ℂ) {U : Set ℂ} {p q : ℂ} (h : IsHVStep U p q) :
    hvInt f q p = -hvInt f p q := by
  rcases h with ⟨him, _⟩ | ⟨hre, _⟩
  · simp only [hvInt, him, if_true]; rw [intervalIntegral.integral_symm]
  · by_cases him : p.im = q.im
    · have hpq : p = q := Complex.ext hre him
      subst hpq; simp [hvInt]
    · have him' : ¬ q.im = p.im := Ne.symm him
      simp only [hvInt, him, him', if_false]; rw [intervalIntegral.integral_symm]; simp [hre]
inductive HVPath (U : Set ℂ) : ℂ → ℂ → List ℂ → Prop
  | nil {p : ℂ} (hp : p ∈ U) : HVPath U p p []
  | cons {p q r : ℂ} {rest : List ℂ} (hstep : IsHVStep U p q) (hrest : HVPath U q r rest) :
      HVPath U p r (q :: rest)
noncomputable def hvPathInt (f : ℂ → ℂ) : ℂ → List ℂ → ℂ
  | _, [] => 0
  | p, q :: rest => hvInt f p q + hvPathInt f q rest
lemma HVPath.append {U : Set ℂ} {p q r : ℂ} {l₁ l₂ : List ℂ}
    (h₁ : HVPath U p q l₁) (h₂ : HVPath U q r l₂) : HVPath U p r (l₁ ++ l₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact HVPath.cons hstep (ih h₂)
lemma hvPathInt_append (f : ℂ → ℂ) (p : ℂ) (l₁ l₂ : List ℂ) :
    hvPathInt f p (l₁ ++ l₂) = hvPathInt f p l₁ + hvPathInt f (l₁.getLastD p) l₂ := by
  induction l₁ generalizing p with
  | nil => simp [hvPathInt]
  | cons q rest ih =>
    simp only [List.cons_append, hvPathInt, List.getLastD_cons, ih]
    ring
lemma HVPath.end_mem {U : Set ℂ} {p q : ℂ} {l : List ℂ} (h : HVPath U p q l) :
    l.getLastD p = q := by
  induction h with
  | nil _ => rfl
  | @cons p q r rest _ _ ih =>
    cases rest with
    | nil => exact ih
    | cons _ _ => exact ih
lemma HVPath.mem_start {U : Set ℂ} {p q : ℂ} {l : List ℂ} (h : HVPath U p q l) : p ∈ U := by
  induction h with
  | nil hp => exact hp
  | cons hstep _ _ =>
    rcases hstep with ⟨_, hsub⟩ | ⟨_, hsub⟩
    · exact hsub ⟨Set.left_mem_uIcc, rfl⟩
    · exact hsub ⟨rfl, Set.left_mem_uIcc⟩
lemma HVPath.rev {U : Set ℂ} {p q : ℂ} {l : List ℂ} (h : HVPath U p q l) :
    ∃ l' : List ℂ, HVPath U q p l' ∧ ∀ f, hvPathInt f q l' = -hvPathInt f p l := by
  induction h with
  | nil hp => exact ⟨[], HVPath.nil hp, fun f => by simp [hvPathInt]⟩
  | @cons p q r rest hstep hrest ih =>
    obtain ⟨l', hl', hint⟩ := ih
    have hrev_step : IsHVStep U q p := by
      rcases hstep with ⟨him, hsub⟩ | ⟨hre, hsub⟩
      · left; exact ⟨him.symm, by simpa [him, Set.uIcc_comm] using hsub⟩
      · right; exact ⟨hre.symm, by simpa [hre, Set.uIcc_comm] using hsub⟩
    have hlast : l'.getLastD r = q := hl'.end_mem
    refine ⟨l' ++ [p], hl'.append (HVPath.cons hrev_step (HVPath.nil (HVPath.cons hstep hrest).mem_start)),
      fun f => ?_⟩
    rw [hvPathInt_append, hlast, hint f, hvPathInt, hvPathInt, hvInt_symm f hstep]
    change -hvPathInt f q rest + (-hvInt f p q + 0) = -(hvInt f p q + hvPathInt f q rest)
    ring
lemma isHVStep_horiz_of_ball {U : Set ℂ} {c p q : ℂ} {r : ℝ}
    (hball : ball c r ⊆ U) (hp : p ∈ ball c r) (hq : q ∈ ball c r) (him : p.im = q.im) :
    IsHVStep U p q := by
  left; refine ⟨him, fun u ⟨hu1, hu2⟩ => hball ((convex_ball c r).segment_subset hp hq ?_)⟩
  have h1 := Set.mem_uIcc.mp hu1
  have huy : u.im = p.im := hu2
  by_cases hpq : p.re = q.re
  · refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
    apply Complex.ext <;> simp [huy, hpq, show u.re = p.re by rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith]
  · let t : ℝ := (u.re - p.re) / (q.re - p.re)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hpos : 0 < q.re - p.re := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) hpq)
        exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      · have hneg : q.re - p.re < 0 := sub_neg.mpr (lt_of_le_of_ne (ha.trans hb) (Ne.symm hpq))
        exact ⟨div_nonneg_of_nonpos (by linarith) hneg.le, (div_le_one_of_neg hneg).mpr (by linarith)⟩
    refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
    apply Complex.ext
    · simp only [add_re, real_smul, mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      dsimp only [t]; field_simp [sub_ne_zero.mpr (Ne.symm hpq)]; ring
    · simp only [Complex.add_im, real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      rw [huy, him]; ring
lemma isHVStep_vert_of_ball {U : Set ℂ} {c p q : ℂ} {r : ℝ}
    (hball : ball c r ⊆ U) (hp : p ∈ ball c r) (hq : q ∈ ball c r) (hre : p.re = q.re) :
    IsHVStep U p q := by
  right; refine ⟨hre, fun u ⟨hu1, hu2⟩ => hball ((convex_ball c r).segment_subset hp hq ?_)⟩
  have h1 := Set.mem_uIcc.mp hu2
  have hux : u.re = p.re := hu1
  by_cases hpq : p.im = q.im
  · refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
    apply Complex.ext <;> simp [hux, hpq, show u.im = p.im by rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith]
  · let t : ℝ := (u.im - p.im) / (q.im - p.im)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hpos : 0 < q.im - p.im := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) hpq)
        exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      · have hneg : q.im - p.im < 0 := sub_neg.mpr (lt_of_le_of_ne (ha.trans hb) (Ne.symm hpq))
        exact ⟨div_nonneg_of_nonpos (by linarith) hneg.le, (div_le_one_of_neg hneg).mpr (by linarith)⟩
    refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
    apply Complex.ext
    · simp only [add_re, real_smul, mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [hux, hre]; ring
    · simp only [Complex.add_im, real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      dsimp only [t]; field_simp [sub_ne_zero.mpr (Ne.symm hpq)]; ring
lemma exists_hvPath_of_isConnected {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    {p q : ℂ} (hp : p ∈ U) (hq : q ∈ U) : ∃ l, HVPath U p q l := by
  let S : Set ℂ := { z ∈ U | ∃ l, HVPath U p z l }
  have hpS : p ∈ S := ⟨hp, [], HVPath.nil hp⟩
  have hSopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzU, l, hl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z hzU
    refine ⟨r, hr, fun w hw => ⟨hball hw, ?_⟩⟩
    have hmid_mem : ((w.re : ℂ) + (z.im : ℂ) * I) ∈ ball z r := by
      rw [mem_ball, dist_eq] at hw ⊢
      have hsq : ‖((w.re : ℂ) + (z.im : ℂ) * I) - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
          normSq_apply, normSq_apply]
        simp; nlinarith
      nlinarith [norm_nonneg (((w.re : ℂ) + (z.im : ℂ) * I) - z), norm_nonneg (w - z)]
    have h1 := isHVStep_horiz_of_ball hball (mem_ball_self hr) hmid_mem (by simp)
    have h2 := isHVStep_vert_of_ball hball hmid_mem hw (by simp)
    exact ⟨l ++ [((w.re : ℂ) + (z.im : ℂ) * I), w],
      hl.append (HVPath.cons h1 (HVPath.cons h2 (HVPath.nil (hball hw))))⟩
  have hT_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzU, hzS⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z hzU
    refine ⟨r, hr, fun w hw => ⟨hball hw, fun hwS => ?_⟩⟩
    have hmid_mem : ((z.re : ℂ) + (w.im : ℂ) * I) ∈ ball z r := by
      rw [mem_ball, dist_eq] at hw ⊢
      have hsq : ‖((z.re : ℂ) + (w.im : ℂ) * I) - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
          normSq_apply, normSq_apply]
        simp; nlinarith
      nlinarith [norm_nonneg (((z.re : ℂ) + (w.im : ℂ) * I) - z), norm_nonneg (w - z)]
    have h1 := isHVStep_horiz_of_ball hball hw hmid_mem (by simp)
    have h2 := isHVStep_vert_of_ball hball hmid_mem (mem_ball_self hr) (by simp)
    obtain ⟨l, hl⟩ := hwS.2
    exact hzS ⟨hzU, l ++ [((z.re : ℂ) + (w.im : ℂ) * I), z],
      hl.append (HVPath.cons h1 (HVPath.cons h2 (HVPath.nil hzU)))⟩
  by_contra hnot
  obtain ⟨w, _, hwS, hwT⟩ := hUc.isPreconnected S (U \ S) hSopen hT_open
    (fun z hz => by by_cases h : z ∈ S <;> [exact Or.inl h; exact Or.inr ⟨hz, h⟩])
    ⟨p, hp, hpS⟩ ⟨q, hq, hq, fun h => hnot h.2⟩
  exact hwT.2 hwS
lemma hvPathInt_eq_zero_of_connected_compl {U : Set ℂ} (hUbdd : IsBounded U)
    (hUcompl : IsConnected Uᶜ) {p : ℂ} {l : List ℂ} (hl : HVPath U p p l)
    {f : ℂ → ℂ} (hf : DOn f U) : hvPathInt f p l = 0 := by
  let verts : List ℂ := p :: l
  let xFin : Finset ℝ := (verts.map Complex.re).toFinset
  let yFin : Finset ℝ := (verts.map Complex.im).toFinset
  have hxne : xFin.Nonempty := ⟨p.re, by simp [xFin, verts]⟩
  have hyne : yFin.Nonempty := ⟨p.im, by simp [yFin, verts]⟩
  let xsList : List ℝ := xFin.sort (· ≤ ·)
  let ysList : List ℝ := yFin.sort (· ≤ ·)
  have hxs_len : 0 < xsList.length := by
    have h1 : xFin.card = xsList.length := (Finset.length_sort _).symm
    have h2 : 0 < xFin.card := hxne.card_pos
    omega
  have hys_len : 0 < ysList.length := by
    have h1 : yFin.card = ysList.length := (Finset.length_sort _).symm
    have h2 : 0 < yFin.card := hyne.card_pos
    omega
  let n : ℕ := xsList.length - 1
  let m : ℕ := ysList.length - 1
  let xs : ℤ → ℝ := fun i =>
    if hi : 0 ≤ i ∧ i ≤ n then xsList.get ⟨i.toNat, by omega⟩
    else if i < 0 then xsList.head (List.ne_nil_of_length_pos hxs_len)
    else xsList.getLast (List.ne_nil_of_length_pos hxs_len)
  let ys : ℤ → ℝ := fun j =>
    if hj : 0 ≤ j ∧ j ≤ m then ysList.get ⟨j.toNat, by omega⟩
    else if j < 0 then ysList.head (List.ne_nil_of_length_pos hys_len)
    else ysList.getLast (List.ne_nil_of_length_pos hys_len)
  have hxs_mono : StrictMonoOn xs (Icc (0 : ℤ) n) := by
    intro i hi j hj hij
    rw [mem_Icc] at hi hj
    simp only [xs, dif_pos hi, dif_pos hj]
    have hsorted := Finset.pairwise_sort xFin (· ≤ ·)
    have hnodup := Finset.sort_nodup xFin (· ≤ ·)
    have hlt : i.toNat < j.toNat := by omega
    have hlen : (xFin.sort (· ≤ ·)).length = xsList.length := rfl
    have hi_lt : i.toNat < (xFin.sort (· ≤ ·)).length := by omega
    have hj_lt : j.toNat < (xFin.sort (· ≤ ·)).length := by omega
    exact lt_of_le_of_ne
      ((List.pairwise_iff_getElem.mp hsorted) i.toNat j.toNat hi_lt hj_lt hlt)
      (fun heq => hlt.ne (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnodup) (a₁ := ⟨i.toNat, hi_lt⟩) (a₂ := ⟨j.toNat, hj_lt⟩) heq)))
  have hys_mono : StrictMonoOn ys (Icc (0 : ℤ) m) := by
    intro i hi j hj hij
    rw [mem_Icc] at hi hj
    simp only [ys, dif_pos hi, dif_pos hj]
    have hsorted := Finset.pairwise_sort yFin (· ≤ ·)
    have hnodup := Finset.sort_nodup yFin (· ≤ ·)
    have hlt : i.toNat < j.toNat := by omega
    have hlen : (yFin.sort (· ≤ ·)).length = ysList.length := rfl
    have hi_lt : i.toNat < (yFin.sort (· ≤ ·)).length := by omega
    have hj_lt : j.toNat < (yFin.sort (· ≤ ·)).length := by omega
    exact lt_of_le_of_ne
      ((List.pairwise_iff_getElem.mp hsorted) i.toNat j.toNat hi_lt hj_lt hlt)
      (fun heq => hlt.ne (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnodup) (a₁ := ⟨i.toNat, hi_lt⟩) (a₂ := ⟨j.toNat, hj_lt⟩) heq)))
  have hmem_xs (x : ℝ) (hx : x ∈ xFin) : ∃ i : ℤ, 0 ≤ i ∧ i ≤ n ∧ xs i = x := by
    have : x ∈ xsList := (Finset.mem_sort _).mpr hx
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp this
    have hk_le : (k.val : ℤ) ≤ n := by have := k.isLt; omega
    refine ⟨k.val, Int.natCast_nonneg _, hk_le, ?_⟩
    simp only [xs, dif_pos (show 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) ≤ n from ⟨Int.natCast_nonneg _, hk_le⟩)]
    simpa [List.get_eq_getElem] using hk
  have hmem_ys (y : ℝ) (hy : y ∈ yFin) : ∃ j : ℤ, 0 ≤ j ∧ j ≤ m ∧ ys j = y := by
    have : y ∈ ysList := (Finset.mem_sort _).mpr hy
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp this
    have hk_le : (k.val : ℤ) ≤ m := by have := k.isLt; omega
    refine ⟨k.val, Int.natCast_nonneg _, hk_le, ?_⟩
    simp only [ys, dif_pos (show 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) ≤ m from ⟨Int.natCast_nonneg _, hk_le⟩)]
    simpa [List.get_eq_getElem] using hk
  have hbuild : ∀ (a b : ℂ) (rest : List ℂ), HVPath U a b rest →
      a.re ∈ xFin → a.im ∈ yFin → (∀ v ∈ rest, v.re ∈ xFin ∧ v.im ∈ yFin) →
      ∃ (hM vM : ℤ → ℤ → ℤ),
        (∀ i j : ℤ, ¬ (0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j ≤ m) → hM i j = 0) ∧
        (∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j < m) → vM i j = 0) ∧
        (∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j ≤ m → hM i j ≠ 0 →
          (Icc (xs i) (xs (i + 1)) ×ℂ {ys j}) ⊆ U) ∧
        (∀ i j : ℤ, 0 ≤ i → i ≤ n → 0 ≤ j → j < m → vM i j ≠ 0 →
          ({xs i} ×ℂ Icc (ys j) (ys (j + 1))) ⊆ U) ∧
        (∀ i j : ℤ,
          (hM i j + vM i j) - (hM (i - 1) j + vM i (j - 1)) =
          (if xs i = a.re ∧ ys j = a.im ∧ 0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j ≤ m then 1 else 0) -
          (if xs i = b.re ∧ ys j = b.im ∧ 0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j ≤ m then 1 else 0)) ∧
        (∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Icc (0 : ℤ) m,
            (hM i j : ℂ) * ∫ x in xs i..xs (i + 1), f ((x : ℂ) + (ys j : ℂ) * I)) +
          I * (∑ i ∈ Finset.Icc (0 : ℤ) n, ∑ j ∈ Finset.Ico (0 : ℤ) m,
            (vM i j : ℂ) * ∫ y in ys j..ys (j + 1), f ((xs i : ℂ) + (y : ℂ) * I)) =
          hvPathInt f a rest := by
    intro a b rest hpath
    induction hpath with
    | nil _ =>
      intro _ _ _
      exact ⟨fun _ _ => 0, fun _ _ => 0, by simp, by simp, by simp, by simp, by simp, by simp [hvPathInt]⟩
    | @cons a q b rest hstep hrest ih =>
      intro ha1 ha2 hverts
      have hq := hverts q (List.mem_cons_self ..)
      obtain ⟨hM₂, vM₂, hs_h₂, hs_v₂, ho_h₂, ho_v₂, hdiv₂, hint₂⟩ :=
        ih hq.1 hq.2 (fun v hv => hverts v (List.mem_cons_of_mem _ hv))
      obtain ⟨ia, hia0, hia1, hxia⟩ := hmem_xs a.re ha1
      obtain ⟨ja, hja0, hja1, hyja⟩ := hmem_ys a.im ha2
      obtain ⟨iq, hiq0, hiq1, hxiq⟩ := hmem_xs q.re hq.1
      obtain ⟨jq, hjq0, hjq1, hyjq⟩ := hmem_ys q.im hq.2
      have hstep_chain : ∃ (hM₁ vM₁ : ℤ → ℤ → ℤ),
          (∀ i j : ℤ, ¬ (0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j ≤ m) → hM₁ i j = 0) ∧
          (∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j < m) → vM₁ i j = 0) ∧
          (∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j ≤ m → hM₁ i j ≠ 0 →
            (Icc (xs i) (xs (i + 1)) ×ℂ {ys j}) ⊆ U) ∧
          (∀ i j : ℤ, 0 ≤ i → i ≤ n → 0 ≤ j → j < m → vM₁ i j ≠ 0 →
            ({xs i} ×ℂ Icc (ys j) (ys (j + 1))) ⊆ U) ∧
          (∀ i j : ℤ,
            (hM₁ i j + vM₁ i j) - (hM₁ (i - 1) j + vM₁ i (j - 1)) =
            (if i = ia ∧ j = ja then 1 else 0) - (if i = iq ∧ j = jq then 1 else 0)) ∧
          (∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Icc (0 : ℤ) m,
              (hM₁ i j : ℂ) * ∫ x in xs i..xs (i + 1), f ((x : ℂ) + (ys j : ℂ) * I)) +
            I * (∑ i ∈ Finset.Icc (0 : ℤ) n, ∑ j ∈ Finset.Ico (0 : ℤ) m,
              (vM₁ i j : ℂ) * ∫ y in ys j..ys (j + 1), f ((xs i : ℂ) + (y : ℂ) * I)) =
            hvInt f a q := by
        rcases hstep with ⟨him, hsub⟩ | ⟨hre, hsub⟩
        · have hjaq : ja = jq := hys_mono.injOn ⟨hja0, hja1⟩ ⟨hjq0, hjq1⟩ (by rw [hyja, hyjq, him])
          subst hjaq
          let hM₁ : ℤ → ℤ → ℤ := fun i j =>
            if j = ja then (if ia ≤ i ∧ i < iq then 1 else if iq ≤ i ∧ i < ia then -1 else 0) else 0
          refine ⟨hM₁, fun _ _ => 0, ?_, by simp, ?_, by simp, ?_, ?_⟩
          · intro i j h; simp only [hM₁]; split_ifs <;> omega
          · intro i j hi0 hi1 hj0 hj1 hne
            simp only [hM₁] at hne
            have hjeq : j = ja := by by_contra h; simp [h] at hne
            subst hjeq
            have hmem : ∀ x ∈ Icc (xs i) (xs (i + 1)), x ∈ uIcc a.re q.re := by
              intro x ⟨hx1, hx2⟩
              simp only [if_true] at hne
              by_cases h1 : ia ≤ i ∧ i < iq
              · have hle_aq : a.re ≤ q.re := by
                  rw [← hxia, ← hxiq]; exact hxs_mono.monotoneOn ⟨hia0, hia1⟩ ⟨hiq0, hiq1⟩ (by omega)
                rw [uIcc_of_le hle_aq]
                have hx_lo : a.re ≤ xs i := by
                  rw [← hxia]; exact hxs_mono.monotoneOn ⟨hia0, hia1⟩ ⟨hi0, hi1.le⟩ h1.1
                have hx_hi : xs (i + 1) ≤ q.re := by
                  rw [← hxiq]; exact hxs_mono.monotoneOn ⟨by omega, by omega⟩ ⟨hiq0, hiq1⟩ (by omega)
                exact ⟨hx_lo.trans hx1, hx2.trans hx_hi⟩
              · simp only [h1, if_false] at hne
                have h2 : iq ≤ i ∧ i < ia := by by_contra h; simp [h] at hne
                have hle_qa : q.re ≤ a.re := by
                  rw [← hxia, ← hxiq]; exact hxs_mono.monotoneOn ⟨hiq0, hiq1⟩ ⟨hia0, hia1⟩ (by omega)
                rw [Set.uIcc_of_ge hle_qa]
                have hx_lo : q.re ≤ xs i := by
                  rw [← hxiq]; exact hxs_mono.monotoneOn ⟨hiq0, hiq1⟩ ⟨hi0, hi1.le⟩ h2.1
                have hx_hi : xs (i + 1) ≤ a.re := by
                  rw [← hxia]; exact hxs_mono.monotoneOn ⟨by omega, by omega⟩ ⟨hia0, hia1⟩ (by omega)
                exact ⟨hx_lo.trans hx1, hx2.trans hx_hi⟩
            intro u ⟨hu1, hu2⟩
            exact hsub ⟨hmem u.re hu1, by simpa [hyja] using hu2⟩
          · intro i j
            have heq_a : (xs i = a.re ∧ ys j = a.im ∧ 0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j ≤ m) ↔ (i = ia ∧ j = ja) := by
              constructor
              · rintro ⟨hx, hy, h0, h1, h2, h3⟩
                exact ⟨hxs_mono.injOn ⟨h0, h1⟩ ⟨hia0, hia1⟩ (by rwa [hxia]),
                  hys_mono.injOn ⟨h2, h3⟩ ⟨hja0, hja1⟩ (by rwa [hyja])⟩
              · rintro ⟨rfl, rfl⟩; exact ⟨hxia, hyja, hia0, hia1, hja0, hja1⟩
            have heq_q : (xs i = q.re ∧ ys j = q.im ∧ 0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j ≤ m) ↔ (i = iq ∧ j = ja) := by
              constructor
              · rintro ⟨hx, hy, h0, h1, h2, h3⟩
                exact ⟨hxs_mono.injOn ⟨h0, h1⟩ ⟨hiq0, hiq1⟩ (by rwa [hxiq]),
                  hys_mono.injOn ⟨h2, h3⟩ ⟨hja0, hja1⟩ (by rwa [hyja, him])⟩
              · rintro ⟨rfl, rfl⟩; exact ⟨hxiq, hyjq, hiq0, hiq1, hja0, hja1⟩
            simp only [hM₁, add_zero]
            by_cases hja : j = ja
            · subst hja; simp only [if_true, and_true]
              rcases lt_trichotomy ia iq with hlt | heq | hgt
              · split_ifs <;> omega
              · subst heq; split_ifs <;> omega
              · split_ifs <;> omega
            · simp [hja]
          · simp only [hvInt, him, if_true]
            have hsum_eq : ∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Icc (0 : ℤ) m,
                (hM₁ i j : ℂ) * ∫ x in xs i..xs (i + 1), f ((x : ℂ) + (ys j : ℂ) * I) =
                ∑ i ∈ Finset.Ico (0 : ℤ) n,
                  (hM₁ i ja : ℂ) * ∫ x in xs i..xs (i + 1), f ((x : ℂ) + (a.im : ℂ) * I) := by
              refine sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single ja]
              · simp [hyja]
              · intro j _ hne; simp [hM₁, hne]
              · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hja0, hja1⟩) h
            rw [hsum_eq]
            let g : ℝ → ℂ := fun x => f ((x : ℂ) + (a.im : ℂ) * I)
            have hg_int (c₁ c₂ : ℤ) (h1 : 0 ≤ c₁) (h2 : c₁ ≤ n) (h3 : 0 ≤ c₂) (h4 : c₂ ≤ n)
                (hb : uIcc (xs c₁) (xs c₂) ⊆ uIcc a.re q.re) :
                IntervalIntegrable g volume (xs c₁) (xs c₂) :=
              ((hf.continuousOn.mono hsub).comp (Continuous.continuousOn (show Continuous (fun x : ℝ => (x : ℂ) + (a.im : ℂ) * I) by fun_prop)) (fun x hx => ⟨by simpa using hb hx, by simp⟩)).intervalIntegrable
            have htele_pos (a₀ b₀ : ℤ) (ha0 : 0 ≤ a₀) (hab : a₀ ≤ b₀) (hb1 : b₀ ≤ n)
                (hsub' : uIcc (xs a₀) (xs b₀) ⊆ uIcc a.re q.re) :
                ∑ i ∈ Finset.Ico a₀ b₀, ∫ x in xs i..xs (i + 1), g x = ∫ x in xs a₀..xs b₀, g x := by
              obtain ⟨d, hd⟩ := Int.exists_add_of_le hab
              subst hd
              induction d with
              | zero => simp
              | succ d ih' =>
                have hsplit : Finset.Ico a₀ (a₀ + ((d + 1 : ℕ) : ℤ)) =
                    insert (a₀ + (d : ℤ)) (Finset.Ico a₀ (a₀ + (d : ℤ))) := by
                  ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                rw [hsplit, Finset.sum_insert (by simp)]
                have hsub1 : uIcc (xs a₀) (xs (a₀ + d)) ⊆ uIcc a.re q.re := fun x hx => hsub' (by
                  rw [uIcc_of_le (hxs_mono.monotoneOn ⟨ha0, by omega⟩ ⟨by omega, by omega⟩ (by omega))] at hx ⊢
                  exact ⟨hx.1, hx.2.trans (hxs_mono.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, hb1⟩ (by omega))⟩)
                have hsub2 : uIcc (xs (a₀ + d)) (xs (a₀ + ((d + 1 : ℕ) : ℤ))) ⊆ uIcc a.re q.re := fun x hx => hsub' (by
                  rw [uIcc_of_le (hxs_mono.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, hb1⟩ (by omega))] at hx
                  rw [uIcc_of_le (hxs_mono.monotoneOn ⟨ha0, by omega⟩ ⟨by omega, hb1⟩ (by omega))]
                  exact ⟨(hxs_mono.monotoneOn ⟨ha0, by omega⟩ ⟨by omega, by omega⟩ (by omega)).trans hx.1, hx.2⟩)
                rw [ih' (by omega) (by omega) hsub1, add_comm,
                  show a₀ + ((d + 1 : ℕ) : ℤ) = a₀ + (d : ℤ) + 1 by push_cast; ring]
                exact intervalIntegral.integral_add_adjacent_intervals
                  (hg_int a₀ (a₀ + d) ha0 (by omega) (by omega) (by omega) hsub1)
                  (hg_int (a₀ + d) (a₀ + d + 1) (by omega) (by omega) (by omega) (by omega) (by simpa [add_assoc] using hsub2))
            rcases le_or_gt ia iq with hle | hgt
            · have : ∑ i ∈ Finset.Ico (0 : ℤ) n, (hM₁ i ja : ℂ) * ∫ x in xs i..xs (i + 1), g x =
                  ∑ i ∈ Finset.Ico ia iq, ∫ x in xs i..xs (i + 1), g x := by
                symm
                calc ∑ i ∈ Finset.Ico ia iq, ∫ x in xs i..xs (i + 1), g x
                    = ∑ i ∈ Finset.Ico ia iq, (hM₁ i ja : ℂ) * ∫ x in xs i..xs (i + 1), g x :=
                      sum_congr rfl fun i hi => by
                        have := Finset.mem_Ico.mp hi; simp [hM₁, this.1, this.2]
                  _ = ∑ i ∈ Finset.Ico (0 : ℤ) n, (hM₁ i ja : ℂ) * ∫ x in xs i..xs (i + 1), g x :=
                      Finset.sum_subset (fun i hi => by simp only [Finset.mem_Ico] at hi ⊢; omega)
                        (fun i _ hi => by simp only [Finset.mem_Ico] at hi; simp [hM₁]; split_ifs <;> first | omega | simp)
              rw [this, htele_pos ia iq hia0 hle hiq1 (by rw [hxia, hxiq]), hxia, hxiq]
              simp [g, him]
            · have : ∑ i ∈ Finset.Ico (0 : ℤ) n, (hM₁ i ja : ℂ) * ∫ x in xs i..xs (i + 1), g x =
                  -(∑ i ∈ Finset.Ico iq ia, ∫ x in xs i..xs (i + 1), g x) := by
                rw [← Finset.sum_neg_distrib]
                symm
                calc ∑ i ∈ Finset.Ico iq ia, -(∫ x in xs i..xs (i + 1), g x)
                    = ∑ i ∈ Finset.Ico iq ia, (hM₁ i ja : ℂ) * ∫ x in xs i..xs (i + 1), g x :=
                      sum_congr rfl fun i hi => by
                        have := Finset.mem_Ico.mp hi; simp [hM₁, this.1, this.2, show ¬ (ia ≤ i ∧ i < iq) by omega]
                  _ = ∑ i ∈ Finset.Ico (0 : ℤ) n, (hM₁ i ja : ℂ) * ∫ x in xs i..xs (i + 1), g x :=
                      Finset.sum_subset (fun i hi => by simp only [Finset.mem_Ico] at hi ⊢; omega)
                        (fun i _ hi => by simp only [Finset.mem_Ico] at hi; simp [hM₁]; split_ifs <;> first | omega | simp)
              rw [this, htele_pos iq ia hiq0 hgt.le hia1 (by rw [hxia, hxiq, Set.uIcc_comm]),
                hxia, hxiq, intervalIntegral.integral_symm]
              simp [g, him]
        · -- Vertical step (symmetric)
          have hiaq : ia = iq := hxs_mono.injOn ⟨hia0, hia1⟩ ⟨hiq0, hiq1⟩ (by rw [hxia, hxiq, hre])
          subst hiaq
          by_cases him : a.im = q.im
          · have : a = q := Complex.ext hre him
            subst this
            have : ja = jq := hys_mono.injOn ⟨hja0, hja1⟩ ⟨hjq0, hjq1⟩ (by rw [hyja, hyjq])
            subst this
            exact ⟨fun _ _ => 0, fun _ _ => 0, by simp, by simp, by simp, by simp, by simp, by simp [hvInt]⟩
          let vM₁ : ℤ → ℤ → ℤ := fun i j =>
            if i = ia then (if ja ≤ j ∧ j < jq then 1 else if jq ≤ j ∧ j < ja then -1 else 0) else 0
          refine ⟨fun _ _ => 0, vM₁, by simp, ?_, by simp, ?_, ?_, ?_⟩
          · intro i j h; simp only [vM₁]; split_ifs <;> omega
          · intro i j hi0 hi1 hj0 hj1 hne
            simp only [vM₁] at hne
            have hieq : i = ia := by by_contra h; simp [h] at hne
            subst hieq
            have hmem : ∀ y ∈ Icc (ys j) (ys (j + 1)), y ∈ uIcc a.im q.im := by
              intro y ⟨hy1, hy2⟩
              simp only [if_true] at hne
              by_cases h1 : ja ≤ j ∧ j < jq
              · have hle_aq : a.im ≤ q.im := by
                  rw [← hyja, ← hyjq]; exact hys_mono.monotoneOn ⟨hja0, hja1⟩ ⟨hjq0, hjq1⟩ (by omega)
                rw [uIcc_of_le hle_aq]
                have hy_lo : a.im ≤ ys j := by
                  rw [← hyja]; exact hys_mono.monotoneOn ⟨hja0, hja1⟩ ⟨hj0, hj1.le⟩ h1.1
                have hy_hi : ys (j + 1) ≤ q.im := by
                  rw [← hyjq]; exact hys_mono.monotoneOn ⟨by omega, by omega⟩ ⟨hjq0, hjq1⟩ (by omega)
                exact ⟨hy_lo.trans hy1, hy2.trans hy_hi⟩
              · simp only [h1, if_false] at hne
                have h2 : jq ≤ j ∧ j < ja := by by_contra h; simp [h] at hne
                have hle_qa : q.im ≤ a.im := by
                  rw [← hyja, ← hyjq]; exact hys_mono.monotoneOn ⟨hjq0, hjq1⟩ ⟨hja0, hja1⟩ (by omega)
                rw [Set.uIcc_of_ge hle_qa]
                have hy_lo : q.im ≤ ys j := by
                  rw [← hyjq]; exact hys_mono.monotoneOn ⟨hjq0, hjq1⟩ ⟨hj0, hj1.le⟩ h2.1
                have hy_hi : ys (j + 1) ≤ a.im := by
                  rw [← hyja]; exact hys_mono.monotoneOn ⟨by omega, by omega⟩ ⟨hja0, hja1⟩ (by omega)
                exact ⟨hy_lo.trans hy1, hy2.trans hy_hi⟩
            intro u ⟨hu1, hu2⟩
            exact hsub ⟨by simpa [hxia] using hu1, hmem u.im hu2⟩
          · intro i j
            have heq_a : (xs i = a.re ∧ ys j = a.im ∧ 0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j ≤ m) ↔ (i = ia ∧ j = ja) := by
              constructor
              · rintro ⟨hx, hy, h0, h1, h2, h3⟩
                exact ⟨hxs_mono.injOn ⟨h0, h1⟩ ⟨hia0, hia1⟩ (by rwa [hxia]),
                  hys_mono.injOn ⟨h2, h3⟩ ⟨hja0, hja1⟩ (by rwa [hyja])⟩
              · rintro ⟨rfl, rfl⟩; exact ⟨hxia, hyja, hia0, hia1, hja0, hja1⟩
            have heq_q : (xs i = q.re ∧ ys j = q.im ∧ 0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j ≤ m) ↔ (i = ia ∧ j = jq) := by
              constructor
              · rintro ⟨hx, hy, h0, h1, h2, h3⟩
                exact ⟨hxs_mono.injOn ⟨h0, h1⟩ ⟨hia0, hia1⟩ (by rwa [hxia, hre]),
                  hys_mono.injOn ⟨h2, h3⟩ ⟨hjq0, hjq1⟩ (by rwa [hyjq])⟩
              · rintro ⟨rfl, rfl⟩; exact ⟨hxiq, hyjq, hia0, hia1, hjq0, hjq1⟩
            simp only [vM₁, zero_add]
            by_cases hia : i = ia
            · subst hia; simp only [if_true, true_and]
              rcases lt_trichotomy ja jq with hlt | heq | hgt
              · split_ifs <;> omega
              · subst heq; split_ifs <;> omega
              · split_ifs <;> omega
            · simp [hia]
          · simp only [hvInt, if_neg him]
            congr 1
            have hsum_eq : ∑ i ∈ Finset.Icc (0 : ℤ) n, ∑ j ∈ Finset.Ico (0 : ℤ) m,
                (vM₁ i j : ℂ) * ∫ y in ys j..ys (j + 1), f ((xs i : ℂ) + (y : ℂ) * I) =
                ∑ j ∈ Finset.Ico (0 : ℤ) m,
                  (vM₁ ia j : ℂ) * ∫ y in ys j..ys (j + 1), f ((a.re : ℂ) + (y : ℂ) * I) := by
              rw [Finset.sum_eq_single ia]
              · simp [hxia]
              · intro i _ hne; simp [vM₁, hne]
              · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hia0, hia1⟩) h
            rw [hsum_eq]
            let g : ℝ → ℂ := fun y => f ((a.re : ℂ) + (y : ℂ) * I)
            have hg_int (c₁ c₂ : ℤ) (h1 : 0 ≤ c₁) (h2 : c₁ ≤ m) (h3 : 0 ≤ c₂) (h4 : c₂ ≤ m)
                (hb : uIcc (ys c₁) (ys c₂) ⊆ uIcc a.im q.im) :
                IntervalIntegrable g volume (ys c₁) (ys c₂) :=
              ((hf.continuousOn.mono hsub).comp (Continuous.continuousOn (show Continuous (fun y : ℝ => (a.re : ℂ) + (y : ℂ) * I) by fun_prop)) (fun y hy => ⟨by simp, by simpa using hb hy⟩)).intervalIntegrable
            have htele_pos (a₀ b₀ : ℤ) (ha0 : 0 ≤ a₀) (hab : a₀ ≤ b₀) (hb1 : b₀ ≤ m)
                (hsub' : uIcc (ys a₀) (ys b₀) ⊆ uIcc a.im q.im) :
                ∑ j ∈ Finset.Ico a₀ b₀, ∫ y in ys j..ys (j + 1), g y = ∫ y in ys a₀..ys b₀, g y := by
              obtain ⟨d, hd⟩ := Int.exists_add_of_le hab
              subst hd
              induction d with
              | zero => simp
              | succ d ih' =>
                have hsplit : Finset.Ico a₀ (a₀ + ((d + 1 : ℕ) : ℤ)) =
                    insert (a₀ + (d : ℤ)) (Finset.Ico a₀ (a₀ + (d : ℤ))) := by
                  ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                rw [hsplit, Finset.sum_insert (by simp)]
                have hsub1 : uIcc (ys a₀) (ys (a₀ + d)) ⊆ uIcc a.im q.im := fun y hy => hsub' (by
                  rw [uIcc_of_le (hys_mono.monotoneOn ⟨ha0, by omega⟩ ⟨by omega, by omega⟩ (by omega))] at hy ⊢
                  exact ⟨hy.1, hy.2.trans (hys_mono.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, hb1⟩ (by omega))⟩)
                have hsub2 : uIcc (ys (a₀ + d)) (ys (a₀ + ((d + 1 : ℕ) : ℤ))) ⊆ uIcc a.im q.im := fun y hy => hsub' (by
                  rw [uIcc_of_le (hys_mono.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, hb1⟩ (by omega))] at hy
                  rw [uIcc_of_le (hys_mono.monotoneOn ⟨ha0, by omega⟩ ⟨by omega, hb1⟩ (by omega))]
                  exact ⟨(hys_mono.monotoneOn ⟨ha0, by omega⟩ ⟨by omega, by omega⟩ (by omega)).trans hy.1, hy.2⟩)
                rw [ih' (by omega) (by omega) hsub1, add_comm,
                  show a₀ + ((d + 1 : ℕ) : ℤ) = a₀ + (d : ℤ) + 1 by push_cast; ring]
                exact intervalIntegral.integral_add_adjacent_intervals
                  (hg_int a₀ (a₀ + d) ha0 (by omega) (by omega) (by omega) hsub1)
                  (hg_int (a₀ + d) (a₀ + d + 1) (by omega) (by omega) (by omega) (by omega) (by simpa [add_assoc] using hsub2))
            rcases le_or_gt ja jq with hle | hgt
            · have : ∑ j ∈ Finset.Ico (0 : ℤ) m, (vM₁ ia j : ℂ) * ∫ y in ys j..ys (j + 1), g y =
                  ∑ j ∈ Finset.Ico ja jq, ∫ y in ys j..ys (j + 1), g y := by
                symm
                calc ∑ j ∈ Finset.Ico ja jq, ∫ y in ys j..ys (j + 1), g y
                    = ∑ j ∈ Finset.Ico ja jq, (vM₁ ia j : ℂ) * ∫ y in ys j..ys (j + 1), g y :=
                      sum_congr rfl fun j hj => by
                        have := Finset.mem_Ico.mp hj; simp [vM₁, this.1, this.2]
                  _ = ∑ j ∈ Finset.Ico (0 : ℤ) m, (vM₁ ia j : ℂ) * ∫ y in ys j..ys (j + 1), g y :=
                      Finset.sum_subset (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
                        (fun j _ hj => by simp only [Finset.mem_Ico] at hj; simp [vM₁]; split_ifs <;> first | omega | simp)
              rw [this, htele_pos ja jq hja0 hle hjq1 (by rw [hyja, hyjq]), hyja, hyjq]
              simp [g]
            · have : ∑ j ∈ Finset.Ico (0 : ℤ) m, (vM₁ ia j : ℂ) * ∫ y in ys j..ys (j + 1), g y =
                  -(∑ j ∈ Finset.Ico jq ja, ∫ y in ys j..ys (j + 1), g y) := by
                rw [← Finset.sum_neg_distrib]
                symm
                calc ∑ j ∈ Finset.Ico jq ja, -(∫ y in ys j..ys (j + 1), g y)
                    = ∑ j ∈ Finset.Ico jq ja, (vM₁ ia j : ℂ) * ∫ y in ys j..ys (j + 1), g y :=
                      sum_congr rfl fun j hj => by
                        have := Finset.mem_Ico.mp hj; simp [vM₁, this.1, this.2, show ¬ (ja ≤ j ∧ j < jq) by omega]
                  _ = ∑ j ∈ Finset.Ico (0 : ℤ) m, (vM₁ ia j : ℂ) * ∫ y in ys j..ys (j + 1), g y :=
                      Finset.sum_subset (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
                        (fun j _ hj => by simp only [Finset.mem_Ico] at hj; simp [vM₁]; split_ifs <;> first | omega | simp)
              rw [this, htele_pos jq ja hjq0 hgt.le hja1 (by rw [hyja, hyjq, Set.uIcc_comm]),
                hyja, hyjq, intervalIntegral.integral_symm]
              simp [g]
      obtain ⟨hM₁, vM₁, hs_h₁, hs_v₁, ho_h₁, ho_v₁, hdiv₁, hint₁⟩ := hstep_chain
      refine ⟨fun i j => hM₁ i j + hM₂ i j, fun i j => vM₁ i j + vM₂ i j, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j h; simp [hs_h₁ i j h, hs_h₂ i j h]
      · intro i j h; simp [hs_v₁ i j h, hs_v₂ i j h]
      · intro i j hi0 hi1 hj0 hj1 hne
        by_cases h1 : hM₁ i j = 0
        · exact ho_h₂ i j hi0 hi1 hj0 hj1 (by simpa [h1] using hne)
        · exact ho_h₁ i j hi0 hi1 hj0 hj1 h1
      · intro i j hi0 hi1 hj0 hj1 hne
        by_cases h1 : vM₁ i j = 0
        · exact ho_v₂ i j hi0 hi1 hj0 hj1 (by simpa [h1] using hne)
        · exact ho_v₁ i j hi0 hi1 hj0 hj1 h1
      · intro i j
        have hd1 := hdiv₁ i j
        have hd2 := hdiv₂ i j
        have heq_a : (xs i = a.re ∧ ys j = a.im ∧ 0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j ≤ m) ↔ (i = ia ∧ j = ja) := by
          constructor
          · rintro ⟨hx, hy, h0, h1, h2, h3⟩
            exact ⟨hxs_mono.injOn ⟨h0, h1⟩ ⟨hia0, hia1⟩ (by rwa [hxia]),
              hys_mono.injOn ⟨h2, h3⟩ ⟨hja0, hja1⟩ (by rwa [hyja])⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨hxia, hyja, hia0, hia1, hja0, hja1⟩
        have heq_q : (xs i = q.re ∧ ys j = q.im ∧ 0 ≤ i ∧ i ≤ n ∧ 0 ≤ j ∧ j ≤ m) ↔ (i = iq ∧ j = jq) := by
          constructor
          · rintro ⟨hx, hy, h0, h1, h2, h3⟩
            exact ⟨hxs_mono.injOn ⟨h0, h1⟩ ⟨hiq0, hiq1⟩ (by rwa [hxiq]),
              hys_mono.injOn ⟨h2, h3⟩ ⟨hjq0, hjq1⟩ (by rwa [hyjq])⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨hxiq, hyjq, hiq0, hiq1, hjq0, hjq1⟩
        simp only [heq_a, heq_q] at hd2 ⊢
        linarith
      · simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add, hvPathInt]
        linear_combination hint₁ + hint₂
  obtain ⟨hM, vM, hs_h, hs_v, ho_h, ho_v, hdiv, hint⟩ :=
    hbuild p p l hl (by simp [xFin, verts]) (by simp [yFin, verts])
      (fun v hv => ⟨by simp [xFin, verts]; right; exact ⟨v, hv, rfl⟩,
                    by simp [yFin, verts]; right; exact ⟨v, hv, rfl⟩⟩)
  let c : GridChain n m :=
    { hM := hM, vM := vM, hM_supp := hs_h, vM_supp := hs_v,
      closed := fun i j => by have := hdiv i j; simp only [sub_self] at this; linarith }
  have h0 := c.chainInt_eq_zero_of_connected_compl hxs_mono hys_mono hUcompl hUbdd ho_h ho_v hf
  exact hint.symm.trans h0
theorem exists_primitive_of_connected_compl {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    (hUbdd : IsBounded U) (hUcompl : IsConnected Uᶜ)
    {f : ℂ → ℂ} (hf : DOn f U) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (f z) z := by
  classical
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  let F : ℂ → ℂ := fun z =>
    if hz : z ∈ U then
      hvPathInt f z₀ (exists_hvPath_of_isConnected hUo hUc hz₀ hz).choose
    else 0
  have hF_eq (z : ℂ) (hz : z ∈ U) (l : List ℂ) (hl : HVPath U z₀ z l) :
      F z = hvPathInt f z₀ l := by
    simp only [F, dif_pos hz]
    obtain ⟨l', hl', hint'⟩ := hl.rev
    have hloop := (exists_hvPath_of_isConnected hUo hUc hz₀ hz).choose_spec.append hl'
    have h0 := hvPathInt_eq_zero_of_connected_compl hUbdd hUcompl hloop hf
    rw [hvPathInt_append, (exists_hvPath_of_isConnected hUo hUc hz₀ hz).choose_spec.end_mem, hint'] at h0
    linear_combination h0
  refine ⟨F, fun z hz => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z hz
  have hcons := (hf.mono hball).isConservativeOn
  have hw := (hcons.hasDerivAt_wedgeIntegral (hf.continuousOn.mono hball) (mem_ball_self hr)).const_add (F z)
  refine (hw.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds z hr] with w hw
  have hwU : w ∈ U := hball hw
  obtain ⟨lz, hlz⟩ := exists_hvPath_of_isConnected hUo hUc hz₀ hz
  let mid : ℂ := (w.re : ℂ) + (z.im : ℂ) * I
  have hmid_ball : mid ∈ ball z r := by
    rw [mem_ball, dist_eq] at hw ⊢
    have hsq : ‖mid - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
        normSq_apply, normSq_apply]
      simp [mid]; nlinarith
    nlinarith [norm_nonneg (mid - z), norm_nonneg (w - z)]
  have hseg1 := isHVStep_horiz_of_ball hball (mem_ball_self hr) hmid_ball (by simp [mid])
  have hseg2 := isHVStep_vert_of_ball hball hmid_ball hw (by simp [mid])
  have hFw := hF_eq w hwU (lz ++ [mid, w]) (hlz.append (HVPath.cons hseg1 (HVPath.cons hseg2 (HVPath.nil hwU))))
  have hFz := hF_eq z hz lz hlz
  rw [hFw, hvPathInt_append, hlz.end_mem, hvPathInt, hvPathInt, hvPathInt, add_zero, hFz]
  congr 1
  simp only [hvInt, mid, Complex.wedgeIntegral, smul_eq_mul, add_im, ofReal_im, mul_im,
    ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add, if_true]
  by_cases him : z.im = w.im
  · simp [him]
  · simp [him]
theorem exists_holo_sqrt_of_connected_compl {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    (hUbdd : IsBounded U) (hUcompl : IsConnected Uᶜ)
    {f : ℂ → ℂ} (hf : DOn f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DOn g U ∧ ∀ z ∈ U, g z ^ 2 = f z := by
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  have hlogd : DOn (fun z => deriv f z / f z) U :=
    (hf.deriv hUo).div hf hf0
  obtain ⟨L, hL⟩ := exists_primitive_of_connected_compl hUo hUc hUbdd hUcompl hlogd
  have hLd : DOn L U := fun z hz => (hL z hz).differentiableAt.differentiableWithinAt
  have hconst_d : ∀ z ∈ U, HasDerivAt (fun w => f w * exp (-L w)) 0 z := by
    intro z hz
    have hf' := (hf.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    have he' := (hL z hz).neg.cexp
    have hmul : HasDerivAt (fun w => f w * exp (-L w))
        (deriv f z * exp (-L z) + f z * (exp (-L z) * -(deriv f z / f z))) z :=
      hf'.mul he'
    refine hmul.congr_deriv ?_
    have hne := hf0 z hz
    field_simp [hne]; ring
  have hconst : ∀ z ∈ U, f z * exp (-L z) = f z₀ * exp (-L z₀) :=
    fun z hz => (hUo.is_const_of_deriv_eq_zero hUc.isPreconnected
      (fun w hw => (hconst_d w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hconst_d w hw).deriv) hz hz₀)
  let c : ℂ := f z₀ * exp (-L z₀)
  have hc0 : c ≠ 0 := mul_ne_zero (hf0 z₀ hz₀) (exp_ne_zero _)
  refine ⟨fun z => exp ((L z + Complex.log c) / 2), ?_, ?_⟩
  · exact ((hLd.add (differentiableOn_const _)).div_const _).cexp
  · intro z hz
    rw [← exp_nat_mul]
    have : (2 : ℕ) * ((L z + Complex.log c) / 2) = L z + Complex.log c := by push_cast; ring
    rw [this, exp_add, exp_log hc0]
    have hc := hconst z hz
    have h1 := congrArg (· * exp (L z)) hc
    simp only [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h1
    change exp (L z) * (f z₀ * exp (-L z₀)) = f z
    rw [h1, exp_add]; ring
noncomputable def mobius (α w : ℂ) : ℂ := (w - α) / (1 - starRingEnd ℂ α * w)
lemma mobius_denom_ne_zero {α w : ℂ} (hα : ‖α‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - starRingEnd ℂ α * w ≠ 0 := by
  intro h
  have heq : starRingEnd ℂ α * w = 1 := by linear_combination -h
  have h1 : ‖starRingEnd ℂ α * w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖α‖ * ‖w‖ ≤ ‖α‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _ < 1 := by linarith
  rw [heq, norm_one] at h1
  exact lt_irrefl 1 h1
lemma norm_mobius_lt_one {α w : ℂ} (hα : ‖α‖ < 1) (hw : ‖w‖ < 1) : ‖mobius α w‖ < 1 := by
  have hd : 0 < ‖1 - starRingEnd ℂ α * w‖ := norm_pos_iff.mpr (mobius_denom_ne_zero hα hw.le)
  rw [mobius, norm_div, div_lt_one hd]
  have hsq : ‖w - α‖ ^ 2 < ‖1 - starRingEnd ℂ α * w‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    have hdiff : normSq (1 - starRingEnd ℂ α * w) - normSq (w - α) =
        (1 - normSq α) * (1 - normSq w) := by
      simp only [normSq_apply, sub_re, sub_im, Complex.one_re, Complex.one_im,
        mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hα2 : normSq α < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg α]
    have hw2 : normSq w < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    nlinarith
  nlinarith [norm_nonneg (w - α), norm_nonneg (1 - starRingEnd ℂ α * w)]
lemma mobius_inv_left {α w : ℂ} (hα : ‖α‖ < 1) (hw : ‖w‖ < 1) :
    mobius (-α) (mobius α w) = w := by
  have hd1 := mobius_denom_ne_zero hα hw.le
  have hd2 := mobius_denom_ne_zero (by simpa using hα : ‖-α‖ < 1) (norm_mobius_lt_one hα hw).le
  have hnorm : starRingEnd ℂ α * α = (normSq α : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  have h1 : 1 - starRingEnd ℂ α * α ≠ 0 := by
    rw [hnorm]
    have : normSq α < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg α]
    intro h0; exact (show (1 - normSq α : ℝ) ≠ 0 by linarith) (by exact_mod_cast h0)
  simp only [mobius, map_neg, neg_mul, sub_neg_eq_add] at hd2 ⊢
  have hdenom : 1 + starRingEnd ℂ α * ((w - α) / (1 - starRingEnd ℂ α * w)) =
      (1 - starRingEnd ℂ α * α) / (1 - starRingEnd ℂ α * w) := by
    field_simp [hd1]; ring
  have hnum : (w - α) / (1 - starRingEnd ℂ α * w) + α =
      w * (1 - starRingEnd ℂ α * α) / (1 - starRingEnd ℂ α * w) := by
    rw [div_add' _ _ _ hd1]; ring
  rw [hnum, hdenom, div_div_div_cancel_right₀ hd1, mul_div_cancel_right₀ _ h1]
lemma mobius_injOn {α : ℂ} (hα : ‖α‖ < 1) : InjOn (mobius α) (ball 0 1) := by
  intro w₁ hw₁ w₂ hw₂ heq
  rw [← mobius_inv_left hα (mem_ball_zero_iff.mp hw₁),
      ← mobius_inv_left hα (mem_ball_zero_iff.mp hw₂), heq]
lemma mobius_differentiableOn {α : ℂ} (hα : ‖α‖ < 1) :
    DOn (mobius α) (ball 0 1) := by
  intro w hw
  have hd := mobius_denom_ne_zero hα (mem_ball_zero_iff.mp hw).le
  exact ((differentiableAt_id.sub (differentiableAt_const α)).div
    ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.const_mul (starRingEnd ℂ α)))
    hd).differentiableWithinAt
lemma hasDerivAt_mobius {α w : ℂ} (hα : ‖α‖ < 1) (hw : ‖w‖ ≤ 1) :
    HasDerivAt (mobius α) ((1 - (normSq α : ℂ)) / (1 - starRingEnd ℂ α * w) ^ 2) w := by
  have hd := mobius_denom_ne_zero hα hw
  have hnum : HasDerivAt (fun z => z - α) 1 w := (hasDerivAt_id w).sub_const α
  have hden : HasDerivAt (fun z => 1 - starRingEnd ℂ α * z) (-(starRingEnd ℂ α)) w := by
    have h1 : HasDerivAt (fun z => starRingEnd ℂ α * z) (starRingEnd ℂ α * 1) w :=
      (hasDerivAt_id w).const_mul (starRingEnd ℂ α)
    have h2 : HasDerivAt (fun z => 1 - starRingEnd ℂ α * z) (0 - starRingEnd ℂ α * 1) w :=
      (hasDerivAt_const w (1 : ℂ)).sub h1
    exact h2.congr_deriv (by ring)
  have hdiv : HasDerivAt (fun z => (z - α) / (1 - starRingEnd ℂ α * z))
      ((1 * (1 - starRingEnd ℂ α * w) - (w - α) * (-(starRingEnd ℂ α))) /
        (1 - starRingEnd ℂ α * w) ^ 2) w := hnum.div hden hd
  refine hdiv.congr_deriv ?_
  have hnorm : starRingEnd ℂ α * α = (normSq α : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  rw [← hnorm]; ring
theorem montel_unit_ball {U : Set ℂ} (hUo : IsOpen U) {g : ℕ → ℂ → ℂ}
    (hg_diff : ∀ n, DOn (g n) U)
    (hg_bdd : ∀ n, ∀ z ∈ U, ‖g n z‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (G : ℂ → ℂ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun k => g (φ k)) G atTop U ∧
      DOn G U ∧ (∀ z ∈ U, ‖G z‖ ≤ 1) := by
  have hlip' (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ r > 0, cthickening (2 * r) K ⊆ U ∧
        ∀ n z₁ z₂, z₁ ∈ K → ‖z₁ - z₂‖ < r → ‖g n z₁ - g n z₂‖ ≤ (2 / r) * ‖z₁ - z₂‖ := by
    obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hUo hKU
    let r := δ / 2
    have hr : 0 < r := half_pos hδ
    have hK2r : cthickening (2 * r) K ⊆ U := by
      have : 2 * r = δ := by dsimp [r]; ring
      rwa [this]
    refine ⟨r, hr, hK2r, fun n z₁ z₂ hz₁ hdist => ?_⟩
    have hball_sub : ball z₁ r ⊆ U :=
      (ball_subset_closedBall.trans (closedBall_subset_cthickening hz₁ r)).trans
        ((cthickening_mono (by linarith) K).trans hK2r)
    have hderiv_le : ∀ z ∈ ball z₁ r, ‖deriv (g n) z‖ ≤ 1 / r := by
      intro z hz
      have hcb : closedBall z r ⊆ U := by
        intro w hw
        apply hK2r
        refine closedBall_subset_cthickening hz₁ (2 * r) ?_
        rw [mem_closedBall, dist_eq] at hw ⊢
        rw [mem_ball, dist_eq] at hz
        have := norm_add_le (w - z) (z - z₁)
        rw [show (w - z) + (z - z₁) = w - z₁ by ring] at this
        linarith
      rw [← Complex.cderiv_eq_deriv hUo (hg_diff n) hr hcb]
      exact Complex.norm_cderiv_le hr (fun w hw => hg_bdd n w (hcb (sphere_subset_closedBall hw)))
    have hz₂ : z₂ ∈ ball z₁ r := by
      rw [mem_ball, dist_eq, norm_sub_rev]; exact hdist
    have hmv := (convex_ball z₁ r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => ((hg_diff n).differentiableAt (hUo.mem_nhds (hball_sub hz))).hasDerivAt.hasDerivWithinAt)
      hderiv_le hz₂ (mem_ball_self hr)
    have h1 : ‖g n z₁ - g n z₂‖ ≤ (1 / r) * ‖z₁ - z₂‖ := hmv
    have h2 : (1 / r) * ‖z₁ - z₂‖ ≤ (2 / r) * ‖z₁ - z₂‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact div_le_div_of_nonneg_right (by norm_num) hr.le
    exact h1.trans h2
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense ℂ
  let DU : Set ℂ := D ∩ U
  have hDUcount : DU.Countable := hDcount.mono inter_subset_left
  by_cases hUemp : U = ∅
  · subst hUemp
    exact ⟨id, fun _ => 0, strictMono_id, by simp [TendstoLocallyUniformlyOn],
      differentiableOn_empty, by simp⟩
  have hDUne : DU.Nonempty := by
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hUemp
    change (D ∩ U).Nonempty
    rw [Set.inter_comm]
    exact hDdense.inter_open_nonempty U hUo ⟨z, hz⟩
  obtain ⟨d, hd_range⟩ := hDUcount.exists_eq_range hDUne
  have hd_mem : ∀ k, d k ∈ U := fun k => (hd_range ▸ mem_range_self k).2
  have hstep (k : ℕ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ (τ : ℕ → ℕ), StrictMono τ ∧ ∃ L ∈ closedBall (0 : ℂ) 1,
        Tendsto (fun n => g (ψ (τ n)) (d k)) atTop (𝓝 L) := by
    obtain ⟨L, hL, τ, hτ, ht⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).isSeqCompact
        (fun n => by rw [mem_closedBall_zero_iff]; exact hg_bdd (ψ n) (d k) (hd_mem k))
    exact ⟨τ, hτ, L, hL, ht⟩
  let seq : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev =>
      let h := hstep k prev.1 prev.2
      ⟨prev.1 ∘ h.choose, prev.2.comp h.choose_spec.1⟩
  have hseq_sub : ∀ k, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq (k + 1)).1 = (seq k).1 ∘ τ := fun k =>
    ⟨(hstep k (seq k).1 (seq k).2).choose, (hstep k (seq k).1 (seq k).2).choose_spec.1, rfl⟩
  have hseq_conv : ∀ k, ∃ L ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun n => g ((seq (k + 1)).1 n) (d k)) atTop (𝓝 L) := fun k =>
    (hstep k (seq k).1 (seq k).2).choose_spec.2
  have hseq_le : ∀ k j, k ≤ j → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq j).1 = (seq k).1 ∘ τ := by
    intro k j hkj
    induction hkj with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨τ₁, hτ₁, h1⟩ := ih
      obtain ⟨τ₂, hτ₂, h2⟩ := hseq_sub m
      exact ⟨τ₁ ∘ τ₂, hτ₁.comp hτ₂, by rw [h2, h1]; rfl⟩
  let φ : ℕ → ℕ := fun n => (seq n).1 n
  have hφ_mono : StrictMono φ := by
    intro a b hab
    obtain ⟨τ, hτ, hsub⟩ := hseq_le a b hab.le
    calc (seq a).1 a < (seq a).1 b := (seq a).2 hab
      _ ≤ (seq a).1 (τ b) := (seq a).2.monotone (hτ.id_le b)
      _ = (seq b).1 b := by rw [hsub]; rfl
  have hφ_conv (k : ℕ) : ∃ L ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun n => g (φ n) (d k)) atTop (𝓝 L) := by
    obtain ⟨L, hL, ht⟩ := hseq_conv k
    refine ⟨L, hL, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    refine ⟨max N (k + 1), fun n hn => ?_⟩
    obtain ⟨τ, hτ, hsub⟩ := hseq_le (k + 1) n (le_of_max_le_right hn)
    have hidx : N ≤ τ n := (le_of_max_le_left hn).trans (hτ.id_le n)
    have : φ n = (seq (k + 1)).1 (τ n) := by change (seq n).1 n = _; rw [hsub]; rfl
    rw [this]; exact hN (τ n) hidx
  have hucauchy (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
      UniformCauchySeqOn (fun n => g (φ n)) atTop K := by
    obtain ⟨r, hr, hK2r, hbound⟩ := hlip' K hK hKU
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let η := min (r / 2) (ε * r / 6)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hcov : K ⊆ ⋃ k : ℕ, ball (d k) η := by
      intro z hz
      obtain ⟨w, hwB, hwD⟩ := hDdense.inter_open_nonempty (ball z η ∩ U)
        (isOpen_ball.inter hUo) ⟨z, mem_ball_self hη, hKU hz⟩
      have hwDU : w ∈ DU := ⟨hwD, hwB.2⟩
      rw [hd_range] at hwDU
      obtain ⟨k, rfl⟩ := hwDU
      exact mem_iUnion.mpr ⟨k, by simpa [mem_ball, dist_comm] using hwB.1⟩
    obtain ⟨S, hScov⟩ := hK.elim_finite_subcover (fun k => ball (d k) η) (fun _ => isOpen_ball) hcov
    have hN_ex (k : ℕ) : ∃ N, ∀ m n, N ≤ m → N ≤ n → dist (g (φ m) (d k)) (g (φ n) (d k)) < ε / 3 := by
      obtain ⟨L, _, ht⟩ := hφ_conv k
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 6) (by linarith)
      exact ⟨N, fun m n hm hn => by
        calc dist (g (φ m) (d k)) (g (φ n) (d k))
            ≤ dist (g (φ m) (d k)) L + dist L (g (φ n) (d k)) := dist_triangle _ _ _
          _ < ε / 6 + ε / 6 := add_lt_add (hN m hm) (by rw [dist_comm]; exact hN n hn)
          _ = ε / 3 := by ring⟩
    choose N hN using hN_ex
    refine ⟨S.sup N, fun m hm n hn z hz => ?_⟩
    obtain ⟨k, hkS, hzk⟩ := mem_iUnion₂.mp (hScov hz)
    have hdz : ‖z - d k‖ < η := by simpa [mem_ball, dist_eq] using hzk
    have hlt_r : ‖z - d k‖ < r := hdz.trans_le ((min_le_left _ _).trans (by linarith))
    have hbm := hbound (φ m) z (d k) hz hlt_r
    have hbn := hbound (φ n) z (d k) hz hlt_r
    have hmul : (2 / r) * ‖z - d k‖ < ε / 3 := by
      have : (2 / r) * ‖z - d k‖ < (2 / r) * η := mul_lt_mul_of_pos_left hdz (by positivity)
      have : (2 / r) * η ≤ (2 / r) * (ε * r / 6) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have : (2 / r) * (ε * r / 6) = ε / 3 := by field_simp [hr.ne']; ring
      linarith
    have hmid := hN k m n ((Finset.le_sup hkS).trans hm) ((Finset.le_sup hkS).trans hn)
    calc dist (g (φ m) z) (g (φ n) z)
        ≤ dist (g (φ m) z) (g (φ m) (d k)) + dist (g (φ m) (d k)) (g (φ n) (d k)) +
          dist (g (φ n) (d k)) (g (φ n) z) := by
          linarith [dist_triangle (g (φ m) z) (g (φ m) (d k)) (g (φ n) z),
            dist_triangle (g (φ m) (d k)) (g (φ n) (d k)) (g (φ n) z)]
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [dist_eq, dist_eq (g (φ n) (d k)), norm_sub_rev (g (φ n) (d k))]
          linarith
      _ = ε := by ring
  have hpt (z : ℂ) (hz : z ∈ U) : ∃ L, Tendsto (fun n => g (φ n) z) atTop (𝓝 L) := by
    have hc := (hucauchy {z} isCompact_singleton (singleton_subset_iff.mpr hz)).cauchySeq (mem_singleton z)
    exact cauchySeq_tendsto_of_complete hc
  classical
  let G : ℂ → ℂ := fun z => if hz : z ∈ U then (hpt z hz).choose else 0
  have htlu : TendstoLocallyUniformlyOn (fun k => g (φ k)) G atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUo]
    intro K hKU hK
    have hcu := hucauchy K hK hKU
    refine hcu.tendstoUniformlyOn_of_tendsto fun z hz => ?_
    simpa [G, dif_pos (hKU hz)] using (hpt z (hKU hz)).choose_spec
  refine ⟨φ, G, hφ_mono, htlu, htlu.differentiableOn (Eventually.of_forall fun k => hg_diff (φ k)) hUo,
    fun z hz => le_of_tendsto (htlu.tendsto_at hz).norm (Eventually.of_forall fun k => hg_bdd (φ k) z hz)⟩
theorem injOn_of_tendstoLocallyUniformlyOn_injOn {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hg_diff : ∀ n, DOn (g n) U)
    (hg_inj : ∀ n, InjOn (g n) U)
    (htlu : TendstoLocallyUniformlyOn g G atTop U)
    (hnc : ¬ ∃ c, ∀ z ∈ U, G z = c) : InjOn G U := by
  have hGd : DOn G U := htlu.differentiableOn (Eventually.of_forall hg_diff) hUo
  have hGana : AnalyticOnNhd ℂ G U := hGd.analyticOnNhd hUo
  intro z₁ hz₁ z₂ hz₂ hGz
  by_contra hne
  let w₀ := G z₁
  have hfreq : ∀ᶠ z in 𝓝[≠] z₂, G z ≠ w₀ := by
    have h1 := (hGana z₂ hz₂).eventually_eq_or_eventually_ne (analyticAt_const (v := w₀))
    refine h1.resolve_left fun heq => hnc ⟨w₀, ?_⟩
    exact hGana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc.isPreconnected hz₂
      (by exact heq.mono fun z hz => by simpa [w₀, hGz] using hz)
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.isOpen_iff.mp (hUo.sdiff isClosed_singleton) z₂ ⟨hz₂, Ne.symm hne⟩
  have hana_hG : AnalyticAt ℂ (fun z => G z - w₀) z₂ := (hGana z₂ hz₂).sub analyticAt_const
  have hnot_zero : ¬ ∀ᶠ z in 𝓝 z₂, G z - w₀ = 0 := fun hzero => by
    have : ∃ᶠ z in 𝓝[≠] z₂, G z = w₀ :=
      (hzero.filter_mono nhdsWithin_le_nhds).frequently.mono fun z hz => sub_eq_zero.mp hz
    exact this (hfreq.mono fun z hz h => hz h)
  obtain ⟨k, u, hu_ana, hu0, hfac⟩ := hana_hG.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot_zero
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    have := hfac.self_of_nhds
    simp [w₀, hGz] at this
    exact hu0 this.symm
  have htiny := hfac.and ((hu_ana.eventually_analyticAt).and (hu_ana.continuousAt.eventually_ne hu0))
  obtain ⟨ρ₀, hρ₀, hρ₀_ball⟩ := Metric.eventually_nhds_iff.mp htiny
  let ρ := min (ρ₁ / 2) (ρ₀ / 2)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hcb_sub : closedBall z₂ ρ ⊆ U \ {z₁} := fun z hz =>
    hball₁ (by
      rw [mem_ball]; rw [mem_closedBall] at hz
      exact hz.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  have hcb_U : closedBall z₂ ρ ⊆ U := hcb_sub.trans Set.sdiff_subset
  have hcb_ρ₀ : ∀ z ∈ closedBall z₂ ρ, dist z z₂ < ρ₀ := fun z hz =>
    (mem_closedBall.mp hz).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hsph_ne : ∀ z ∈ sphere z₂ ρ, G z - w₀ ≠ 0 := fun z hz => by
    have hp := hρ₀_ball (hcb_ρ₀ z (sphere_subset_closedBall hz))
    change G z - w₀ ≠ 0
    rw [hp.1]
    exact smul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr (ne_of_mem_sphere hz hρ.ne'))) hp.2.2
  let h (n : ℕ) (z : ℂ) : ℂ := g n z - g n z₁
  let hG (z : ℂ) : ℂ := G z - w₀
  have hG_unif : TendstoUniformlyOn h hG atTop (closedBall z₂ ρ) := by
    have h1 : TendstoUniformlyOn g G atTop (closedBall z₂ ρ) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).mp htlu _ hcb_U (isCompact_closedBall z₂ ρ)
    have h2 : Tendsto (fun n => g n z₁) atTop (𝓝 w₀) := htlu.tendsto_at hz₁
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro ε hε
    have h2' : ∀ᶠ n in atTop, dist (g n z₁) w₀ < ε / 2 :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp h2 (ε / 2) (half_pos hε))
    filter_upwards [h1 (ε / 2) (half_pos hε), h2'] with n hn1 hn2 z hz
    calc dist (hG z) (h n z)
        = ‖(G z - g n z) - (w₀ - g n z₁)‖ := by simp [h, hG, dist_eq_norm]; ring_nf
      _ ≤ ‖G z - g n z‖ + ‖w₀ - g n z₁‖ := norm_sub_le _ _
      _ = dist (G z) (g n z) + dist (g n z₁) w₀ := by rw [← dist_eq, ← dist_eq, dist_comm w₀]
      _ < ε / 2 + ε / 2 := add_lt_add (hn1 z hz) hn2
      _ = ε := add_halves ε
  have hderiv_unif : TendstoUniformlyOn (fun n => deriv (h n)) (deriv hG) atTop (sphere z₂ ρ) := by
    have h1 := htlu.deriv (Eventually.of_forall hg_diff) hUo
    have h2 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).mp h1 _
      (sphere_subset_closedBall.trans hcb_U) (isCompact_sphere z₂ ρ)
    exact (h2.congr (Eventually.of_forall fun n z _ => by simp [h, deriv_sub_const])).congr_right
      fun z _ => by simp [hG, deriv_sub_const]
  obtain ⟨zm, hzm, hmin⟩ := (isCompact_sphere z₂ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ.le)
    (continuous_norm.comp_continuousOn ((hGd.continuousOn.sub continuousOn_const).mono (sphere_subset_closedBall.trans hcb_U)))
  let m := ‖hG zm‖
  have hm : 0 < m := norm_pos_iff.mpr (hsph_ne zm hzm)
  have hlog_unif : TendstoUniformlyOn (fun n => logDeriv (h n)) (logDeriv hG) atTop (sphere z₂ ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := (isCompact_sphere z₂ ρ).exists_bound_of_continuousOn
      ((hGd.deriv hUo).continuousOn.mono (sphere_subset_closedBall.trans hcb_U))
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM zm hzm)
    have hdenom_evt : ∀ᶠ n in atTop, ∀ z ∈ sphere z₂ ρ, m / 2 ≤ ‖h n z‖ := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hG_unif (m / 2) (half_pos hm)] with n hn z hz
      have h1 := hn z (sphere_subset_closedBall hz)
      rw [dist_eq] at h1
      have h2 : m ≤ ‖hG z‖ := hmin hz
      have h3 := norm_sub_norm_le (hG z) (h n z)
      linarith
    have h1 := Metric.tendstoUniformlyOn_iff.mp hG_unif (ε * m ^ 2 / (4 * (M + 1))) (by positivity)
    have h2 := Metric.tendstoUniformlyOn_iff.mp hderiv_unif (ε * m / 4) (by positivity)
    filter_upwards [hdenom_evt, h1, h2] with n hden hn1 hn2 z hz
    have hhz : m / 2 ≤ ‖h n z‖ := hden z hz
    have hhGz : m ≤ ‖hG z‖ := hmin hz
    have hne1 : h n z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hm) hhz)
    have hne2 : hG z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm hhGz)
    have hdG : ‖deriv hG z‖ ≤ M := by simpa [hG, deriv_sub_const] using hM z hz
    have hdiff_eq : logDeriv hG z - logDeriv (h n) z =
        ((deriv hG z - deriv (h n) z) * hG z + deriv hG z * (h n z - hG z)) / (hG z * h n z) := by
      rw [logDeriv_apply, logDeriv_apply, div_sub_div _ _ hne2 hne1]; congr 1; ring
    rw [dist_eq, hdiff_eq, norm_div]
    have hnum_le : ‖(deriv hG z - deriv (h n) z) * hG z + deriv hG z * (h n z - hG z)‖ ≤
        ‖deriv hG z - deriv (h n) z‖ * ‖hG z‖ + M * ‖h n z - hG z‖ := by
      calc _ ≤ ‖(deriv hG z - deriv (h n) z) * hG z‖ + ‖deriv hG z * (h n z - hG z)‖ := norm_add_le _ _
        _ = ‖deriv hG z - deriv (h n) z‖ * ‖hG z‖ + ‖deriv hG z‖ * ‖h n z - hG z‖ := by rw [norm_mul, norm_mul]
        _ ≤ _ := by gcongr
    have ht1 : ‖deriv hG z - deriv (h n) z‖ * ‖hG z‖ / ‖hG z * h n z‖ < ε / 2 := by
      have hlt : ‖deriv hG z - deriv (h n) z‖ < ε * m / 4 := by simpa [dist_eq] using hn2 z hz
      rw [norm_mul, mul_comm ‖hG z‖ ‖h n z‖, mul_div_mul_right _ _ (norm_pos_iff.mpr hne2).ne']
      rw [div_lt_iff₀ (norm_pos_iff.mpr hne1)]
      nlinarith
    have ht2 : M * ‖h n z - hG z‖ / ‖hG z * h n z‖ < ε / 2 := by
      have hsub : ‖h n z - hG z‖ < ε * m ^ 2 / (4 * (M + 1)) := by
        simpa [dist_eq, norm_sub_rev] using hn1 z (sphere_subset_closedBall hz)
      rw [div_lt_iff₀ (norm_pos_iff.mpr (mul_ne_zero hne2 hne1))]
      have hle_d : m * (m / 2) ≤ ‖hG z * h n z‖ := by rw [norm_mul]; nlinarith
      have hM_lt : M * (ε * m ^ 2 / (4 * (M + 1))) < ε * m ^ 2 / 4 := by
        have : M / (M + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hpos2 : 0 < ε * m ^ 2 / 4 := by positivity
        calc M * (ε * m ^ 2 / (4 * (M + 1)))
            = (M / (M + 1)) * (ε * m ^ 2 / 4) := by field_simp [show M + 1 ≠ 0 by linarith]
          _ < 1 * (ε * m ^ 2 / 4) := mul_lt_mul_of_pos_right this hpos2
          _ = ε * m ^ 2 / 4 := one_mul _
      nlinarith
    calc ‖(deriv hG z - deriv (h n) z) * hG z + deriv hG z * (h n z - hG z)‖ / ‖hG z * h n z‖
        ≤ (‖deriv hG z - deriv (h n) z‖ * ‖hG z‖ + M * ‖h n z - hG z‖) / ‖hG z * h n z‖ :=
          div_le_div_of_nonneg_right hnum_le (norm_nonneg _)
      _ = _ := add_div _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
      _ = ε := add_halves ε
  have hzero (n : ℕ) : (∮ z in C(z₂, ρ), logDeriv (h n) z) = 0 := by
    have hd : DOn (logDeriv (h n)) (closedBall z₂ ρ) := fun z hz => by
      have hh_d : DifferentiableAt ℂ (h n) z := ((hg_diff n).sub (differentiableOn_const _)).differentiableAt (hUo.mem_nhds (hcb_U hz))
      have hdh_d : DifferentiableAt ℂ (deriv (h n)) z := (((hg_diff n).sub (differentiableOn_const _)).deriv hUo).differentiableAt (hUo.mem_nhds (hcb_U hz))
      have hne_z : h n z ≠ 0 := sub_ne_zero.mpr fun heq => (hcb_sub hz).2 (hg_inj n (hcb_sub hz).1 hz₁ heq)
      exact (hdh_d.div hh_d hne_z).differentiableWithinAt
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le countable_empty
      hd.continuousOn (fun z hz => hd.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall))
  have hlim_zero : (∮ z in C(z₂, ρ), logDeriv hG z) = 0 := by
    have htend : Tendsto (fun n => ∮ z in C(z₂, ρ), logDeriv (h n) z) atTop
        (𝓝 (∮ z in C(z₂, ρ), logDeriv hG z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hlog_unif (ε / (2 * π * ρ + 1)) (by positivity))
      refine ⟨N, fun n hn => ?_⟩
      have hsub : (∮ z in C(z₂, ρ), logDeriv (h n) z) - (∮ z in C(z₂, ρ), logDeriv hG z) =
          ∮ z in C(z₂, ρ), (logDeriv (h n) z - logDeriv hG z) := by
        symm
        refine circleIntegral.integral_sub ?_ ?_
        · exact ((((hg_diff n).sub (differentiableOn_const _)).deriv hUo).continuousOn.mono
            (sphere_subset_closedBall.trans hcb_U) |>.div
            ((hg_diff n).continuousOn.sub continuousOn_const |>.mono (sphere_subset_closedBall.trans hcb_U))
            (fun z hz => sub_ne_zero.mpr fun heq =>
              (hcb_sub (sphere_subset_closedBall hz)).2 (hg_inj n (hcb_sub (sphere_subset_closedBall hz)).1 hz₁ heq))).circleIntegrable hρ.le
        · have hc_eq : logDeriv hG = fun z => deriv G z / (G z - G z₁) := by
            ext z; simp [logDeriv_apply, hG, w₀, deriv_sub_const]
          rw [hc_eq]
          exact (((hGd.deriv hUo).continuousOn.mono (sphere_subset_closedBall.trans hcb_U)).div
            ((hGd.continuousOn.sub continuousOn_const).mono (sphere_subset_closedBall.trans hcb_U))
            hsph_ne).circleIntegrable hρ.le
      rw [dist_eq, hsub]
      have hbd := circleIntegral.norm_integral_le_of_norm_le_const hρ.le fun z hz =>
        (by have := hN n hn z hz; rw [dist_comm, dist_eq] at this; exact this.le :
          ‖logDeriv (h n) z - logDeriv hG z‖ ≤ ε / (2 * π * ρ + 1))
      calc ‖∮ z in C(z₂, ρ), (logDeriv (h n) z - logDeriv hG z)‖
          ≤ 2 * π * ρ * (ε / (2 * π * ρ + 1)) := hbd
        _ < 2 * π * ρ * (ε / (2 * π * ρ)) := by gcongr; linarith
        _ = ε := by field_simp [pi_ne_zero, hρ.ne']
    exact tendsto_nhds_unique htend (by simp [hzero])
  have hsph_eq : ∀ z ∈ sphere z₂ ρ, logDeriv hG z = (k : ℂ) * (z - z₂)⁻¹ + deriv u z / u z := by
    intro z hz
    have hzr := hcb_ρ₀ z (sphere_subset_closedBall hz)
    have hne_z : z - z₂ ≠ 0 := sub_ne_zero.mpr (ne_of_mem_sphere hz hρ.ne')
    have hp := hρ₀_ball hzr
    have hmem_nhd : ∀ᶠ w in 𝓝 z, hG w = (w - z₂) ^ k * u w := by
      filter_upwards [isOpen_ball.mem_nhds hzr] with w hw
      simpa [hG, smul_eq_mul] using (hρ₀_ball hw).1
    have hhd : HasDerivAt hG ((k : ℂ) * (z - z₂) ^ (k - 1) * u z + (z - z₂) ^ k * deriv u z) z := by
      have h1 : HasDerivAt (fun w => (w - z₂) ^ k) ((k : ℂ) * (z - z₂) ^ (k - 1)) z := by
        have hp := ((hasDerivAt_id z).sub_const z₂).pow k
        exact hp.congr_deriv (by simp [id])
      exact (h1.mul hp.2.1.differentiableAt.hasDerivAt).congr_of_eventuallyEq hmem_nhd
    have heq_z : hG z = (z - z₂) ^ k * u z := hmem_nhd.self_of_nhds
    simp only [logDeriv_apply, hhd.deriv, heq_z]
    have hpow : (z - z₂) ^ k = (z - z₂) * (z - z₂) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow]
    field_simp [hne_z, hp.2.2, pow_ne_zero (k - 1) hne_z]
  have hval : (∮ z in C(z₂, ρ), logDeriv hG z) = (k : ℂ) * (2 * π * I) := by
    rw [circleIntegral.integral_congr hρ.le hsph_eq]
    have hdu_diff : DOn (fun z => deriv u z / u z) (closedBall z₂ ρ) := fun z hz => by
      have hp := hρ₀_ball (hcb_ρ₀ z hz)
      exact ((hp.2.1.deriv.differentiableAt).div hp.2.1.differentiableAt hp.2.2).differentiableWithinAt
    have h1 : CircleIntegrable (fun z => (k : ℂ) * (z - z₂)⁻¹) z₂ ρ :=
      ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
        (fun z hz => sub_ne_zero.mpr (ne_of_mem_sphere hz hρ.ne')))).circleIntegrable hρ.le)
    have h2 : CircleIntegrable (fun z => deriv u z / u z) z₂ ρ :=
      (hdu_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable hρ.le
    rw [circleIntegral.integral_add h1 h2, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hρ),
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le countable_empty
        hdu_diff.continuousOn (fun z hz => hdu_diff.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall)),
      add_zero]
  rw [hval] at hlim_zero
  have hne_2pi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
  have hk0 : (k : ℂ) = 0 := (mul_eq_zero.mp hlim_zero).resolve_right hne_2pi
  exact hk_pos.ne' (by exact_mod_cast hk0)
lemma deriv_ne_zero_of_injOn {U : Set ℂ} (hUo : IsOpen U) {f : ℂ → ℂ}
    (hf : DOn f U) (hinj : InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    deriv f z₀ ≠ 0 := by
  have hana := hf.analyticOnNhd hUo z₀ hz₀
  have hfreq : ∀ᶠ z in 𝓝[≠] z₀, f z - f z₀ ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hz₀), self_mem_nhdsWithin] with z hz hzne
    exact sub_ne_zero.mpr fun h => hzne (hinj hz hz₀ h)
  have hnot_zero : ¬ ∀ᶠ z in 𝓝 z₀, f z - f z₀ = 0 := fun hzero => by
    have : ∃ᶠ z in 𝓝[≠] z₀, f z - f z₀ = 0 := (hzero.filter_mono nhdsWithin_le_nhds).frequently
    exact this (hfreq.mono fun z hz h => hz h)
  obtain ⟨k, u, hu_ana, hu0, hfac⟩ :=
    ((hana.sub (analyticAt_const (v := f z₀))).exists_eventuallyEq_pow_smul_nonzero_iff).mpr hnot_zero
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this; have := hfac.self_of_nhds; simp only [Pi.sub_apply, sub_self, pow_zero, one_smul] at this
    exact hu0 this.symm
  by_cases hk1 : k = 1
  · subst hk1
    have hhd : HasDerivAt (fun z => f z - f z₀) (1 * u z₀ + (z₀ - z₀) * deriv u z₀) z₀ :=
      (((hasDerivAt_id z₀).sub_const z₀).mul hu_ana.differentiableAt.hasDerivAt).congr_of_eventuallyEq
        (hfac.mono fun z hz => by simpa [smul_eq_mul] using hz)
    have hderiv_eq : deriv f z₀ = u z₀ := by
      have := hhd.deriv
      rw [deriv_sub_const] at this
      rw [this]; ring
    rw [hderiv_eq]; exact hu0
  · -- k ≥ 2 contradicts injectivity via a local k-th root of u on a small ball.
    exfalso
    have hmem_nhd := hfac.and ((hu_ana.eventually_analyticAt).and (hu_ana.continuousAt.eventually_ne hu0))
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hmem_nhd
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
    let r := min (r₁ / 2) (r₂ / 2)
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    have hbr_U : ball z₀ r ⊆ U := (ball_subset_ball ((min_le_right _ _).trans (by linarith))).trans hball₂
    have hbr_u : ∀ z ∈ ball z₀ r, f z - f z₀ = (z - z₀) ^ k * u z ∧ AnalyticAt ℂ u z ∧ u z ≠ 0 :=
      fun z hz => by
        have hp := hball₁ ((mem_ball.mp hz).trans ((min_le_left _ _).trans_lt (by linarith)))
        exact ⟨by simpa [smul_eq_mul] using hp.1, hp.2⟩
    have hre_evt : ∀ᶠ z in 𝓝 z₀, 0 < ((u z₀)⁻¹ * u z).re :=
      (continuous_re.continuousAt.comp (continuousAt_const.mul hu_ana.continuousAt)).eventually
        (Ioi_mem_nhds (by simp [hu0]))
    obtain ⟨r₃, hr₃, hball₃⟩ := Metric.eventually_nhds_iff.mp hre_evt
    let ρ := min r r₃
    have hρ : 0 < ρ := lt_min hr hr₃
    let v : ℂ → ℂ := fun z => exp ((Complex.log ((u z₀)⁻¹ * u z) + Complex.log (u z₀)) / (k : ℂ))
    have hv_pow : ∀ z ∈ ball z₀ ρ, v z ^ k = u z := fun z hz => by
      rw [← exp_nat_mul]
      have : (k : ℂ) * ((Complex.log ((u z₀)⁻¹ * u z) + Complex.log (u z₀)) / (k : ℂ)) =
          Complex.log ((u z₀)⁻¹ * u z) + Complex.log (u z₀) :=
        mul_div_cancel₀ _ (by exact_mod_cast hk_pos.ne')
      rw [this, exp_add, exp_log (fun h => by
        have := hball₃ ((mem_ball.mp hz).trans_le (min_le_right _ _)); simp [h] at this),
        exp_log hu0]
      field_simp [hu0]
    let g : ℂ → ℂ := fun z => (z - z₀) * v z
    have hv_ne : v z₀ ≠ 0 := exp_ne_zero _
    have hvd : DifferentiableAt ℂ v z₀ := by
      have hlog : DifferentiableAt ℂ (fun z => Complex.log ((u z₀)⁻¹ * u z)) z₀ :=
        (Complex.hasDerivAt_log (Or.inl (by simp [hu0]))).differentiableAt.comp z₀
          ((hu_ana.differentiableAt).const_mul _)
      exact ((hlog.add (differentiableAt_const _)).div_const _).cexp
    have hgd : HasStrictDerivAt g (v z₀) z₀ := by
      have hlog_a : AnalyticAt ℂ (fun z => Complex.log ((u z₀)⁻¹ * u z)) z₀ := by
        have hdiff_log : DOn Complex.log Complex.slitPlane :=
          fun z hz => (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt
        exact ((hdiff_log.analyticOnNhd Complex.isOpen_slitPlane _ (Or.inl (by simp [hu0]))).comp
          (analyticAt_const.mul hu_ana))
      have hv_a : AnalyticAt ℂ v z₀ := by
        have hadd : AnalyticAt ℂ (fun z => Complex.log ((u z₀)⁻¹ * u z) + Complex.log (u z₀)) z₀ :=
          hlog_a.add analyticAt_const
        exact (hadd.div analyticAt_const (by exact_mod_cast hk_pos.ne')).cexp
      have hd : HasStrictDerivAt g (1 * v z₀ + (z₀ - z₀) * deriv v z₀) z₀ :=
        HasStrictDerivAt.mul ((hasStrictDerivAt_id z₀).sub_const z₀) hv_a.hasStrictDerivAt
      simpa using hd
    have hmap : g '' ball z₀ ρ ∈ 𝓝 (0 : ℂ) := by
      have hg0 : g z₀ = 0 := by simp [g]
      rw [← hg0, ← hgd.map_nhds_eq hv_ne]
      exact Filter.image_mem_map (ball_mem_nhds z₀ hρ)
    obtain ⟨ε, hε, hballε⟩ := Metric.mem_nhds_iff.mp hmap
    let ζ : ℂ := exp (2 * π * I / (k : ℂ))
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hne : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
      have : (1 : ℂ) / (k : ℂ) = (m : ℂ) := mul_right_cancel₀ hne (by linear_combination hm)
      have hkm : (k : ℤ) * m = 1 := by
        have : (k : ℂ) * (m : ℂ) = 1 := by
          have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
          field_simp [hk_ne] at this ⊢; exact this.symm
        exact_mod_cast this
      have hge2 : 2 ≤ k := by omega
      have hle : 1 ≤ |m| := by
        by_contra h
        have hlt : |m| < 1 := not_le.mp h
        have hm0 : m = 0 := by rcases abs_lt.mp hlt with ⟨h1, h2⟩; omega
        subst hm0; simp at hkm
      have hpos_m : 1 ≤ |m| := hle
      have hge1 : (k : ℤ) * 1 ≤ (k : ℤ) * |m| := mul_le_mul_of_nonneg_left hpos_m (Int.natCast_nonneg k)
      have h1 : |(k : ℤ) * m| = (k : ℤ) * |m| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg k)]
      rw [hkm] at h1; norm_num at h1; omega
    have hζ_norm : ‖ζ‖ = 1 := by
      have heq : ζ = exp (((2 * π / (k : ℝ) : ℝ) : ℂ) * I) := by
        dsimp only [ζ]; push_cast; ring_nf
      rw [heq, norm_exp_ofReal_mul_I]
    have hζ_pow : ζ ^ k = 1 := by
      rw [← exp_nat_mul]
      have : (k : ℂ) * (2 * π * I / (k : ℂ)) = 2 * π * I :=
        mul_div_cancel₀ _ (by exact_mod_cast hk_pos.ne')
      rw [this, exp_two_pi_mul_I]
    let w : ℂ := ((ε / 2 : ℝ) : ℂ)
    have hw1 : w ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff]; show ‖((ε / 2 : ℝ) : ℂ)‖ < ε
      rw [norm_real, norm_of_nonneg (half_pos hε).le]; linarith
    have hw2 : ζ * w ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul]; exact mem_ball_zero_iff.mp hw1
    obtain ⟨z₁, hz₁, hgz₁⟩ := hballε hw1
    obtain ⟨z₂, hz₂, hgz₂⟩ := hballε hw2
    have hz_ne : z₁ ≠ z₂ := fun h => by
      subst h; rw [hgz₁] at hgz₂
      have hw0 : w ≠ 0 := by simp [w, hε.ne']
      exact hζ_ne1 (mul_right_cancel₀ hw0 (by simpa using hgz₂.symm))
    have hf_eq : f z₁ = f z₂ := by
      have h1 := (hbr_u z₁ (ball_subset_ball (min_le_left _ _) hz₁)).1
      have h2 := (hbr_u z₂ (ball_subset_ball (min_le_left _ _) hz₂)).1
      have hpow1 : g z₁ ^ k = f z₁ - f z₀ := by
        simp only [g, mul_pow, hv_pow z₁ hz₁, h1]
      have hpow2 : g z₂ ^ k = f z₂ - f z₀ := by
        simp only [g, mul_pow, hv_pow z₂ hz₂, h2]
      have hsub : f z₁ - f z₀ = f z₂ - f z₀ := by
        rw [← hpow1, ← hpow2, hgz₁, hgz₂, mul_pow, hζ_pow, one_mul]
      linear_combination hsub
    exact hz_ne (hinj (hbr_U (ball_subset_ball (min_le_left _ _) hz₁))
      (hbr_U (ball_subset_ball (min_le_left _ _) hz₂)) hf_eq)
theorem riemann_mapping_theorem {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    (hUbdd : IsBounded U) (hUcompl : IsConnected Uᶜ) :
    ∃ (φ ψ : ℂ → ℂ),
      DOn φ (ball 0 1) ∧ MapsTo φ (ball 0 1) U ∧
      (∀ z ∈ ball 0 1, deriv φ z ≠ 0) ∧
      DOn ψ U ∧ MapsTo ψ U (ball 0 1) ∧
      LeftInvOn ψ φ (ball 0 1) ∧ LeftInvOn φ ψ U := by
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  obtain ⟨a, ha⟩ := hUcompl.nonempty
  let F : Set (ℂ → ℂ) :=
    { g | DOn g U ∧ InjOn g U ∧ MapsTo g U (ball 0 1) ∧ g z₀ = 0 }
  have hF_ne : F.Nonempty := by
    obtain ⟨s, hs_diff, hs_pow⟩ := exists_holo_sqrt_of_connected_compl hUo hUc hUbdd hUcompl
      (differentiableOn_id.sub (differentiableOn_const a))
      (fun z hz h0 => ha (by dsimp at h0; rw [← sub_eq_zero.mp h0]; exact hz))
    have hs_pow' : ∀ z ∈ U, s z ^ 2 = z - a := hs_pow
    have hs_inj : InjOn s U := fun z₁ hz₁ z₂ hz₂ heq => by
      have h1 := hs_pow' z₁ hz₁; have h2 := hs_pow' z₂ hz₂
      rw [heq] at h1; exact sub_left_injective (h1.symm.trans h2)
    have hs_ne0 : ∀ z ∈ U, s z ≠ 0 := fun z hz h0 => by
      have := hs_pow' z hz; simp [h0] at this; exact ha (sub_eq_zero.mp this.symm ▸ hz)
    have hs_deriv0 : deriv s z₀ ≠ 0 := deriv_ne_zero_of_injOn hUo hs_diff hs_inj hz₀
    have hs_open : s '' U ∈ 𝓝 (s z₀) := by
      rw [← (hs_diff.analyticOnNhd hUo z₀ hz₀).hasStrictDerivAt.map_nhds_eq hs_deriv0]
      exact Filter.image_mem_map (hUo.mem_nhds hz₀)
    obtain ⟨ε, hε, hballε⟩ := Metric.mem_nhds_iff.mp hs_open
    have hdisj : ∀ z ∈ U, ε ≤ ‖s z + s z₀‖ := by
      intro z hz
      by_contra hlt; push Not at hlt
      have hmem : -s z ∈ ball (s z₀) ε := by
        rw [mem_ball, dist_eq, show -s z - s z₀ = -(s z + s z₀) by ring, norm_neg]; exact hlt
      obtain ⟨w, hwU, hsw⟩ := hballε hmem
      have hsq : w - a = z - a := by
        rw [← hs_pow' w hwU, ← hs_pow' z hz, hsw]; ring
      have hwz : w = z := sub_left_injective hsq
      subst hwz
      have : s w = 0 := by linear_combination hsw / 2
      exact hs_ne0 w hwU this
    let h : ℂ → ℂ := fun z => ((ε / 2 : ℝ) : ℂ) / (s z + s z₀)
    have hh_diff : DOn h U :=
      (differentiableOn_const _).div (hs_diff.add (differentiableOn_const _))
        (fun z hz h0 => by have := hdisj z hz; simp [h0] at this; linarith)
    have hh_maps : MapsTo h U (ball 0 1) := by
      intro z hz
      rw [mem_ball_zero_iff]
      have hge := hdisj z hz
      rw [show h z = ((ε / 2 : ℝ) : ℂ) / (s z + s z₀) from rfl, norm_div, norm_real,
        norm_of_nonneg (half_pos hε).le, div_lt_one (lt_of_lt_of_le hε hge)]
      linarith
    have hh_inj : InjOn h U := fun z₁ hz₁ z₂ hz₂ heq => by
      have h1 : s z₁ + s z₀ ≠ 0 := fun h0 => by have := hdisj z₁ hz₁; simp [h0] at this; linarith
      have h2 : s z₂ + s z₀ ≠ 0 := fun h0 => by have := hdisj z₂ hz₂; simp [h0] at this; linarith
      have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hε).ne'
      have : s z₁ + s z₀ = s z₂ + s z₀ := by
        simp only [h] at heq
        have h' : ((ε / 2 : ℝ) : ℂ) * (s z₂ + s z₀) = ((ε / 2 : ℝ) : ℂ) * (s z₁ + s z₀) := by
          have hdiv : ((ε / 2 : ℝ) : ℂ) / (s z₁ + s z₀) = ((ε / 2 : ℝ) : ℂ) / (s z₂ + s z₀) := heq
          exact (div_eq_div_iff h1 h2).mp hdiv
        exact (mul_left_cancel₀ hne h').symm
      exact hs_inj hz₁ hz₂ (add_right_cancel this)
    have hα : ‖h z₀‖ < 1 := mem_ball_zero_iff.mp (hh_maps hz₀)
    refine ⟨mobius (h z₀) ∘ h, ?_, ?_, ?_, by simp [mobius]⟩
    · exact (mobius_differentiableOn hα).comp hh_diff hh_maps
    · exact (mobius_injOn hα).comp hh_inj hh_maps
    · exact fun z hz => mem_ball_zero_iff.mpr (norm_mobius_lt_one hα (mem_ball_zero_iff.mp (hh_maps hz)))
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  let D : Set ℝ := (fun g => ‖deriv g z₀‖) '' F
  have hD_bdd : BddAbove D := by
    refine ⟨1 / r₀, ?_⟩
    rintro _ ⟨g, ⟨hg_d, _, hg_m, hg_0⟩, rfl⟩
    exact Complex.norm_deriv_le_div_of_mapsTo_ball (hg_d.mono hball₀)
      (fun z hz => by
        rw [hg_0, mem_closedBall_zero_iff]
        exact (mem_ball_zero_iff.mp (hg_m (hball₀ hz))).le) hr₀
  let M := sSup D
  have hM_pos : 0 < M := by
    obtain ⟨g₀, hg₀⟩ := hF_ne
    have hpos : 0 < ‖deriv g₀ z₀‖ := norm_pos_iff.mpr (deriv_ne_zero_of_injOn hUo hg₀.1 hg₀.2.1 hz₀)
    exact lt_of_lt_of_le hpos (le_csSup hD_bdd ⟨g₀, hg₀, rfl⟩)
  have hseq (n : ℕ) : ∃ g ∈ F, M - 1 / ((n : ℝ) + 1) < ‖deriv g z₀‖ := by
    have hlt : M - 1 / ((n : ℝ) + 1) < M := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨g, hgF, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (hF_ne.image _) hlt
    exact ⟨g, hgF, hgt⟩
  choose g hgF hg_max using hseq
  obtain ⟨τ, ψ, hτ, htlu, hψ_diff, hψ_le⟩ := montel_unit_ball hUo
    (fun n => (hgF n).1)
    (fun n z hz => (mem_ball_zero_iff.mp ((hgF n).2.2.1 hz)).le)
  have hψ_0 : ψ z₀ = 0 := tendsto_nhds_unique (htlu.tendsto_at hz₀)
    (by simp [show ∀ k, g (τ k) z₀ = 0 from fun k => (hgF (τ k)).2.2.2])
  have hψ_dnorm : ‖deriv ψ z₀‖ = M := by
    have htd : Tendsto (fun k => ‖deriv (g (τ k)) z₀‖) atTop (𝓝 ‖deriv ψ z₀‖) :=
      ((htlu.deriv (Eventually.of_forall fun k => (hgF (τ k)).1) hUo).tendsto_at hz₀).norm
    have hle : ∀ k, ‖deriv (g (τ k)) z₀‖ ≤ M := fun k => le_csSup hD_bdd ⟨g (τ k), hgF (τ k), rfl⟩
    have hge : ∀ k : ℕ, M - 1 / ((k : ℝ) + 1) ≤ ‖deriv (g (τ k)) z₀‖ := fun k => by
      have h1 : (k : ℝ) + 1 ≤ (τ k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hτ.id_le k)
      have h2 : 1 / ((τ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) h1
      linarith [hg_max (τ k)]
    have hlow : Tendsto (fun k : ℕ => M - 1 / ((k : ℝ) + 1)) atTop (𝓝 M) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [sub_zero] using (tendsto_const_nhds (x := M)).sub h0
    exact tendsto_nhds_unique htd (tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hge hle)
  have hψ_nc : ¬ ∃ c, ∀ z ∈ U, ψ z = c := by
    rintro ⟨c, hc⟩
    have : deriv ψ z₀ = 0 := by
      have hev : ψ =ᶠ[𝓝 z₀] fun _ => c := Filter.eventually_of_mem (hUo.mem_nhds hz₀) hc
      rw [hev.deriv_eq, deriv_const]
    rw [this, norm_zero] at hψ_dnorm
    linarith
  have hψ_inj : InjOn ψ U := injOn_of_tendstoLocallyUniformlyOn_injOn hUo hUc
    (fun k => (hgF (τ k)).1) (fun k => (hgF (τ k)).2.1) htlu hψ_nc
  have hψ_maps : MapsTo ψ U (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hψ_le z hz) fun heq => hψ_nc ?_
    have hmax := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUc.isPreconnected hUo hψ_diff hz
      (fun w hw => (hψ_le w hw).trans_eq heq.symm)
    exact ⟨ψ z, fun w hw => hmax hw⟩
  have hψ_F : ψ ∈ F := ⟨hψ_diff, hψ_inj, hψ_maps, hψ_0⟩
  have hψ_surj : ∀ α ∈ ball (0 : ℂ) 1, ∃ z ∈ U, ψ z = α := by
    intro α hα
    by_contra hmiss
    push Not at hmiss
    have hα_n : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
    have hα_ne0 : α ≠ 0 := fun h0 => hmiss z₀ hz₀ (hψ_0.trans h0.symm)
    let T1 : ℂ → ℂ := fun z => mobius α (ψ z)
    have hT1_diff : DOn T1 U := (mobius_differentiableOn hα_n).comp hψ_diff hψ_maps
    have hT1_maps : MapsTo T1 U (ball 0 1) :=
      fun z hz => mem_ball_zero_iff.mpr (norm_mobius_lt_one hα_n (mem_ball_zero_iff.mp (hψ_maps hz)))
    have hT1_ne0 : ∀ z ∈ U, T1 z ≠ 0 := fun z hz h0 => by
      have := mobius_injOn hα_n (hψ_maps hz) hα (by simpa [T1, mobius] using h0)
      exact hmiss z hz this
    obtain ⟨S, hS_diff, hS_pow⟩ := exists_holo_sqrt_of_connected_compl hUo hUc hUbdd hUcompl hT1_diff hT1_ne0
    have hS_inj : InjOn S U := fun z₁ hz₁ z₂ hz₂ heq => by
      have h1 := hS_pow z₁ hz₁; have h2 := hS_pow z₂ hz₂
      rw [heq] at h1
      exact hψ_inj hz₁ hz₂ (mobius_injOn hα_n (hψ_maps hz₁) (hψ_maps hz₂) (h1.symm.trans h2))
    have hS_maps : MapsTo S U (ball 0 1) := fun z hz => by
      rw [mem_ball_zero_iff]
      have : ‖S z‖ ^ 2 < 1 := by
        rw [← norm_pow, hS_pow z hz]; exact mem_ball_zero_iff.mp (hT1_maps hz)
      nlinarith [norm_nonneg (S z)]
    let β := S z₀
    have hβ_n : ‖β‖ < 1 := mem_ball_zero_iff.mp (hS_maps hz₀)
    have hβ_sq : ‖β‖ ^ 2 = ‖α‖ := by
      rw [← norm_pow, hS_pow z₀ hz₀]; simp [T1, hψ_0, mobius]
    have hβ_pos : 0 < ‖β‖ := by
      have : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne0
      nlinarith [norm_nonneg β]
    let g' : ℂ → ℂ := fun z => mobius β (S z)
    have hg'_F : g' ∈ F :=
      ⟨(mobius_differentiableOn hβ_n).comp hS_diff hS_maps,
       (mobius_injOn hβ_n).comp hS_inj hS_maps,
       fun z hz => mem_ball_zero_iff.mpr (norm_mobius_lt_one hβ_n (mem_ball_zero_iff.mp (hS_maps hz))),
       by simp [g', β, mobius]⟩
    have hT1_d : deriv T1 z₀ = (1 - (normSq α : ℂ)) * deriv ψ z₀ := by
      have hd1 := hasDerivAt_mobius hα_n (show ‖ψ z₀‖ ≤ 1 by simp [hψ_0])
      have hd2 := (hψ_diff.differentiableAt (hUo.mem_nhds hz₀)).hasDerivAt
      have hd := (hd1.comp z₀ hd2).deriv
      change deriv T1 z₀ = _ at hd
      simpa [hψ_0] using hd
    have hS_d : 2 * β * deriv S z₀ = deriv T1 z₀ := by
      have hd1 := ((hS_diff.differentiableAt (hUo.mem_nhds hz₀)).hasDerivAt).pow 2
      have hev : (fun z => S z ^ 2) =ᶠ[𝓝 z₀] T1 := Filter.eventually_of_mem (hUo.mem_nhds hz₀) hS_pow
      rw [← hev.deriv_eq]
      have h := hd1.deriv
      have h := hd1.deriv
      change deriv (fun z => S z ^ 2) z₀ = _ at h
      simpa [β, mul_assoc] using h.symm
    have hg'_d : deriv g' z₀ = (1 - (normSq β : ℂ))⁻¹ * deriv S z₀ := by
      have hd1 := hasDerivAt_mobius hβ_n hβ_n.le
      have hd2 := (hS_diff.differentiableAt (hUo.mem_nhds hz₀)).hasDerivAt
      have h1 : 1 - (normSq β : ℂ) ≠ 0 := by
        have : normSq β < 1 := by rw [normSq_eq_norm_sq]; nlinarith
        intro h0; exact (show (1 - normSq β : ℝ) ≠ 0 by linarith) (by exact_mod_cast h0)
      have hnorm : starRingEnd ℂ β * β = (normSq β : ℂ) := by rw [mul_comm, Complex.mul_conj]
      have hd := (hd1.comp z₀ hd2).deriv
      change deriv g' z₀ = _ at hd ⊢
      rw [hd, hnorm]
      field_simp [h1]
    have hnorm_rel : 2 * ‖β‖ * ‖deriv g' z₀‖ = (1 + ‖α‖) * M := by
      have h1 : ‖deriv g' z₀‖ * (1 - ‖β‖ ^ 2) = ‖deriv S z₀‖ := by
        rw [hg'_d, norm_mul, norm_inv]
        have hns : (1 - (normSq β : ℂ)) = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
          rw [normSq_eq_norm_sq]; push_cast; ring
        have hpos : 0 < 1 - ‖β‖ ^ 2 := by nlinarith
        rw [hns, norm_real, norm_of_nonneg hpos.le]
        field_simp [hpos.ne']
      have h2 : 2 * ‖β‖ * ‖deriv S z₀‖ = (1 - ‖α‖ ^ 2) * M := by
        have := congrArg norm hS_d
        rw [hT1_d, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at this
        have hns : (1 - (normSq α : ℂ)) = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) := by
          rw [normSq_eq_norm_sq]; push_cast; ring
        have hpos : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
        rw [hns, norm_real, norm_of_nonneg hpos.le, hψ_dnorm] at this
        exact this
      have hpos : 0 < 1 - ‖α‖ := by linarith
      have hmul : (1 - ‖α‖) * (2 * ‖β‖ * ‖deriv g' z₀‖) = (1 - ‖α‖) * ((1 + ‖α‖) * M) := by
        calc (1 - ‖α‖) * (2 * ‖β‖ * ‖deriv g' z₀‖)
            = 2 * ‖β‖ * (‖deriv g' z₀‖ * (1 - ‖β‖ ^ 2)) := by rw [hβ_sq]; ring
          _ = 2 * ‖β‖ * ‖deriv S z₀‖ := by rw [h1]
          _ = (1 - ‖α‖ ^ 2) * M := h2
          _ = (1 - ‖α‖) * ((1 + ‖α‖) * M) := by ring
      exact mul_left_cancel₀ hpos.ne' hmul
    have hgt : M < ‖deriv g' z₀‖ := by
      have hsq_pos : 0 < (1 - ‖β‖) ^ 2 := sq_pos_of_pos (sub_pos.mpr hβ_n)
      have hgt1 : 2 * ‖β‖ < 1 + ‖α‖ := by nlinarith [hβ_sq]
      nlinarith [hM_pos, hβ_pos, hnorm_rel]
    exact not_lt.mpr (le_csSup hD_bdd ⟨g', hg'_F, rfl⟩) hgt
  classical
  let φ : ℂ → ℂ := fun w => if hw : w ∈ ball (0 : ℂ) 1 then (hψ_surj w hw).choose else 0
  have hφ_maps : MapsTo φ (ball 0 1) U := fun w hw => by
    simp only [φ, dif_pos hw]; exact (hψ_surj w hw).choose_spec.1
  have hleft_φ : LeftInvOn φ ψ U := fun z hz => by
    have hψz : ψ z ∈ ball 0 1 := hψ_maps hz
    simp only [φ, dif_pos hψz]
    exact hψ_inj (hψ_surj (ψ z) hψz).choose_spec.1 hz (hψ_surj (ψ z) hψz).choose_spec.2
  have hleft_ψ : LeftInvOn ψ φ (ball 0 1) := fun w hw => by
    simp only [φ, dif_pos hw]; exact (hψ_surj w hw).choose_spec.2
  have hφ_cont : ContinuousOn φ (ball 0 1) := by
    intro w hw
    have hz : φ w ∈ U := hφ_maps hw
    have hdz : deriv ψ (φ w) ≠ 0 := deriv_ne_zero_of_injOn hUo hψ_diff hψ_inj hz
    have hsd := (hψ_diff.analyticOnNhd hUo (φ w) hz).hasStrictDerivAt
    let hloc := (hsd.hasStrictFDerivAt_equiv hdz).toOpenPartialHomeomorph ψ
    have hmem_src0 : φ w ∈ hloc.source := (hsd.hasStrictFDerivAt_equiv hdz).mem_toOpenPartialHomeomorph_source
    have hmem : w ∈ hloc.target := by
      have : ψ (φ w) = w := hleft_ψ hw
      rw [← this]; exact hloc.map_source hmem_src0
    have hinv_eq : φ =ᶠ[𝓝 w] hloc.symm := by
      have hmem_src : hloc.symm w ∈ U := by
        have : hloc.symm w = φ w := by
          have := hloc.left_inv hmem_src0
          change hloc.symm (ψ (φ w)) = φ w at this
          rwa [hleft_ψ hw] at this
        rwa [this]
      filter_upwards [isOpen_ball.mem_nhds hw,
        hloc.open_target.mem_nhds hmem,
        (hloc.symm.continuousAt hmem).preimage_mem_nhds (hUo.mem_nhds hmem_src)] with w' hw' hmem' hsrc
      have hri : ψ (hloc.symm w') = w' := hloc.right_inv hmem'
      exact hψ_inj (hφ_maps hw') hsrc ((hleft_ψ hw').trans hri.symm)
    exact (hloc.symm.continuousAt hmem).congr hinv_eq.symm |>.continuousWithinAt
  have hφ_diff : DOn φ (ball 0 1) := by
    intro w hw
    have hz : φ w ∈ U := hφ_maps hw
    have hdz : deriv ψ (φ w) ≠ 0 := deriv_ne_zero_of_injOn hUo hψ_diff hψ_inj hz
    have hhd := ((hψ_diff.analyticOnNhd hUo (φ w) hz).hasStrictDerivAt).of_local_left_inverse
      (hφ_cont.continuousAt (isOpen_ball.mem_nhds hw)) hdz
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hleft_ψ)
    exact hhd.hasDerivAt.differentiableAt.differentiableWithinAt
  have hφ_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv φ w ≠ 0 := fun w hw => by
    have hd1 := (hψ_diff.differentiableAt (hUo.mem_nhds (hφ_maps hw))).hasDerivAt
    have hd2 := (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hev : (ψ ∘ φ) =ᶠ[𝓝 w] id := Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hleft_ψ
    have hcomp := (hd1.comp w hd2).congr_of_eventuallyEq hev.symm
    have hmul : deriv ψ (φ w) * deriv φ w = 1 := hcomp.unique (hasDerivAt_id w)
    exact right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)
  exact ⟨φ, ψ, hφ_diff, hφ_maps, hφ_deriv, hψ_diff, hψ_maps, hleft_ψ, hleft_φ⟩
end Mo235589Riemann
namespace Mo235589H2
private abbrev DOn (f : ℂ → ℂ) (s : Set ℂ) : Prop := DifferentiableOn ℂ f s
private abbrev S1 : Set ℂ := sphere (0 : ℂ) 1
private abbrev cD1 : Set ℂ := closedBall (0 : ℂ) 1
private abbrev D1 : Set ℂ := ball (0 : ℂ) 1
private abbrev UI := unitInterval
private abbrev uiS := unitInterval.symm
private lemma cM (x : ℝ) : min 1 (max 0 x) ∈ UI := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
private lemma hcU : Continuous (fun x : ℝ => (⟨min 1 (max 0 x), cM x⟩ : UI)) := Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _
open scoped Real
open Complex (I exp normSq_eq_norm_sq normSq_apply norm_real dist_eq norm_exp_ofReal_mul_I continuous_re continuous_im continuous_exp continuous_ofReal exp_add exp_sub exp_zero exp_log exp_re exp_ne_zero exp_two_pi_mul_I exp_int_mul_two_pi_mul_I exp_eq_exp_iff_exists_int I_ne_zero ofReal_one ofReal_zero norm_mul_exp_arg_mul_I abs_re_le_norm abs_arg_lt_pi_div_two_iff continuousAt_arg arg_le_pi neg_pi_lt_arg arg_neg_iff sin_arg re_le_norm sub_re sub_im neg_re real_smul log_re log_im log_exp norm_I norm_exp conj_ofReal conj_I exp_conj exp_nat_mul ofReal_neg)
open Real (norm_of_nonneg norm_eq_abs pi_pos pi_ne_zero arccos_pos arccos_nonneg arccos_le_pi cos_arccos strictAntiOn_cos strictMonoOn_sin sin_pos_of_pos_of_lt_pi cos_abs continuousAt_log log_lt_log log_le_log exp_pos exp_lt_exp sqrt_le_sqrt sqrt_sq cos_pos_of_mem_Ioo)
open Set (Icc Ico Ioc uIcc disjoint_left mem_setOf_eq)
open Metric (tendsto_nhdsWithin_nhds)
open Filter (Eventually mem_of_superset)
open Bornology (IsBounded)
open Function (Injective Involutive)
noncomputable def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun v => ⟨v 0, v 1⟩
      invFun := fun z => WithLp.toLp 2 ![z.re, z.im]
      map_add' := fun u v => by apply Complex.ext <;> simp
      map_smul' := fun r v => by apply Complex.ext <;> simp
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun z => by apply Complex.ext <;> simp }
    (fun v => by
      change ‖(⟨v 0, v 1⟩ : ℂ)‖ ≤ ‖v‖
      have h : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, sq]
      nlinarith [norm_nonneg (⟨v 0, v 1⟩ : ℂ), norm_nonneg v])
    (fun z => by
      change ‖(WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2))‖ ≤ ‖z‖
      have h : ‖(WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2)), norm_nonneg z])
lemma exists_good_component {K : Set ℂ} (hKcomp : IsCompact K) (hKcompl : IsConnected Kᶜ)
    (hKint : (interior K).Nonempty) :
    ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ IsBounded U ∧ U ⊆ interior K ∧
      IsConnected Uᶜ ∧ frontier U ⊆ frontier K := by
  obtain ⟨u₀, hu₀⟩ := hKint
  let U := connectedComponentIn (interior K) u₀
  have hUsub : U ⊆ interior K := connectedComponentIn_subset _ _
  have hUopen : IsOpen U := isOpen_interior.connectedComponentIn
  have hUconn : IsConnected U := isConnected_connectedComponentIn_iff.mpr hu₀
  have hUbdd : IsBounded U := hKcomp.isBounded.subset (hUsub.trans interior_subset)
  have hUcompl : IsConnected Uᶜ := by
    refine ⟨hKcompl.nonempty.mono (compl_subset_compl.mpr (hUsub.trans interior_subset)), ?_⟩
    intro A B hAo hBo hcov hA hB
    by_contra hdisj
    have hKsub : Kᶜ ⊆ Uᶜ := compl_subset_compl.mpr (hUsub.trans interior_subset)
    have hKsplit : Kᶜ ⊆ A ∨ Kᶜ ⊆ B := by
      by_cases hKA : (Kᶜ ∩ A).Nonempty
      · left
        intro x hx
        by_contra hxA
        have hxB : x ∈ B := (hcov (hKsub hx)).resolve_left hxA
        obtain ⟨y, hyK, hyA, hyB⟩ :=
          hKcompl.isPreconnected A B hAo hBo (hKsub.trans hcov) hKA ⟨x, hx, hxB⟩
        exact hdisj ⟨y, hKsub hyK, hyA, hyB⟩
      · right
        intro x hx
        exact (hcov (hKsub hx)).resolve_left fun hxA => hKA ⟨x, hx, hxA⟩
    have key : ∀ A₁ B₁ : Set ℂ, IsOpen A₁ → IsOpen B₁ → Uᶜ ⊆ A₁ ∪ B₁ →
        (Uᶜ ∩ A₁).Nonempty → (Uᶜ ∩ B₁).Nonempty → Kᶜ ⊆ A₁ →
        (Uᶜ ∩ (A₁ ∩ B₁)).Nonempty := by
      intro A₁ B₁ hA₁o hB₁o hcov₁ _ hB₁ne hKsub₁
      by_contra hdisj₁
      let C := Uᶜ ∩ B₁
      have hCeq : C = Uᶜ \ A₁ := by
        ext x; constructor
        · rintro ⟨hxU, hxB⟩; exact ⟨hxU, fun hxA => hdisj₁ ⟨x, hxU, hxA, hxB⟩⟩
        · rintro ⟨hxU, hxA⟩; exact ⟨hxU, (hcov₁ hxU).resolve_left hxA⟩
      have hCcl : IsClosed C := by rw [hCeq]; exact hUopen.isClosed_compl.sdiff hA₁o
      have hCsubK : C ⊆ K := fun x hx => by
        by_contra hxK; exact hdisj₁ ⟨x, hx.1, hKsub₁ hxK, hx.2⟩
      have hCnu : C ≠ univ := fun huniv =>
        (huniv ▸ mem_univ u₀ : u₀ ∈ C).1 (mem_connectedComponentIn hu₀)
      have hCnotopen : ¬ IsOpen C := fun hCo => by
        rcases isClopen_iff.mp ⟨hCcl, hCo⟩ with h | h
        · exact hB₁ne.ne_empty h
        · exact hCnu h
      have hnot_sub : ¬ C ⊆ interior C := fun h => hCnotopen (interior_eq_iff_isOpen.mp
        (subset_antisymm interior_subset h))
      obtain ⟨b, hbC, hbni⟩ := not_subset.mp hnot_sub
      have hUUB : U ∪ C = (Uᶜ ∩ A₁)ᶜ := by
        ext x; constructor
        · rintro (hxU | hxC) ⟨hxU', hxA⟩
          · exact hxU' hxU
          · exact hdisj₁ ⟨x, hxU', hxA, hxC.2⟩
        · intro hx
          by_cases hxU : x ∈ U
          · exact Or.inl hxU
          · exact Or.inr ⟨hxU, (hcov₁ hxU).resolve_left fun hxA => hx ⟨hxU, hxA⟩⟩
      have hUBopen : IsOpen (U ∪ C) := by
        have : (Uᶜ ∩ A₁) = Uᶜ \ B₁ := by
          ext x; constructor
          · rintro ⟨hxU, hxA⟩; exact ⟨hxU, fun hxB => hdisj₁ ⟨x, hxU, hxA, hxB⟩⟩
          · rintro ⟨hxU, hxB⟩; exact ⟨hxU, (hcov₁ hxU).resolve_right hxB⟩
        rw [hUUB, this]
        exact (hUopen.isClosed_compl.sdiff hB₁o).isOpen_compl
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUBopen b (Or.inr hbC)
      have hballInt : ball b ε ⊆ interior K :=
        isOpen_ball.subset_interior_iff.mpr
          (hball.trans (union_subset (hUsub.trans interior_subset) hCsubK))
      have hnotC : ¬ ball b ε ⊆ C := fun h =>
        hbni (mem_interior.mpr ⟨ball b ε, h, isOpen_ball, mem_ball_self hε⟩)
      obtain ⟨u, hub, huC⟩ := not_subset.mp hnotC
      have huU : u ∈ U := (hball hub).resolve_right huC
      have hballU : ball b ε ⊆ U := by
        have h1 : ball b ε ⊆ connectedComponentIn (interior K) u :=
          (convex_ball b ε).isPreconnected.subset_connectedComponentIn hub hballInt
        have heq : connectedComponentIn (interior K) u = U := (connectedComponentIn_eq huU).symm
        rwa [heq] at h1
      exact hbC.1 (hballU (mem_ball_self hε))
    rcases hKsplit with hKA | hKB
    · exact hdisj (key A B hAo hBo hcov hA hB hKA)
    · exact hdisj (by simpa [inter_comm] using key B A hBo hAo (by rwa [union_comm]) hB hA hKB)
  have hfront : frontier U ⊆ frontier K := by
    intro x hx
    refine ⟨closure_mono (hUsub.trans interior_subset) hx.1, fun hxint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
    obtain ⟨u, huU, hub⟩ := Metric.mem_closure_iff.mp hx.1 ε hε
    have h1 : ball x ε ⊆ connectedComponentIn (interior K) u :=
      (convex_ball x ε).isPreconnected.subset_connectedComponentIn (by simpa [dist_comm] using hub) hball
    have heq : connectedComponentIn (interior K) u = U := (connectedComponentIn_eq huU).symm
    rw [heq] at h1
    exact hx.2 (hUopen.interior_eq.symm ▸ h1 (mem_ball_self hε))
  exact ⟨U, hUopen, hUconn, hUbdd, hUsub, hUcompl, hfront⟩
lemma exists_exp_lift_of_ne_zero (f : C(UI, ℂ)) (hf : ∀ t, f t ≠ 0) :
    ∃ L : C(UI, ℂ), (∀ t, exp (L t) = f t) ∧ L 0 = Complex.log (f 0) := by
  let g : C(UI, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t, hf t⟩, f.continuous.subtype_mk _⟩
  obtain ⟨L, hLf, hL0⟩ := Complex.isCoveringMap_exp.exists_path_lifts g (Complex.log (f 0))
    (Subtype.ext (exp_log (hf 0)).symm)
  exact ⟨L, fun t => congrArg Subtype.val (congrFun hLf t), hL0⟩
lemma exists_exp_lift_sub (f : C(UI, ℂ)) (w : ℂ) (hw : ∀ t, f t ≠ w) :
    ∃ L : C(UI, ℂ), (∀ t, exp (L t) = f t - w) ∧ L 0 = Complex.log (f 0 - w) :=
  exists_exp_lift_of_ne_zero ⟨fun t => f t - w, f.continuous.sub continuous_const⟩
    (fun t => sub_ne_zero.mpr (hw t))
lemma exp_lift_unique {L₁ L₂ : C(UI, ℂ)}
    (heq : ∀ t, exp (L₁ t) = exp (L₂ t)) (h0 : L₁ 0 = L₂ 0) :
    ∀ t, L₁ t = L₂ t := by
  have hdiff : Continuous (fun t : UI => (L₁ t - L₂ t) / (2 * π * I)) :=
    (L₁.continuous.sub L₂.continuous).div_const _
  have hint : ∀ t : UI, ∃ k : ℤ, (L₁ t - L₂ t) / (2 * π * I) = k := by
    intro t
    have h1 : exp (L₁ t - L₂ t) = 1 := by
      rw [exp_sub, heq t, div_self (exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨k, ?_⟩
    have hne : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
    rw [hk, mul_div_cancel_right₀ _ hne]
  have hconst : ∀ t : UI, (L₁ t - L₂ t) / (2 * π * I) = 0 := by
    let S : Set UI := { s | (L₁ s - L₂ s) / (2 * π * I) = 0 }
    have hS0 : (0 : UI) ∈ S := by simp [S, h0]
    have hScl : IsClosed S := isClosed_eq hdiff continuous_const
    have hSo : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro s hs
      have hmem : D1 ∈ 𝓝 ((L₁ s - L₂ s) / (2 * π * I)) := by
        rw [show (L₁ s - L₂ s) / (2 * π * I) = 0 from hs]
        exact ball_mem_nhds 0 one_pos
      filter_upwards [hdiff.continuousAt.preimage_mem_nhds hmem] with u hu
      obtain ⟨k, hk⟩ := hint u
      change (L₁ u - L₂ u) / (2 * π * I) = 0
      have hu' : (L₁ u - L₂ u) / (2 * π * I) ∈ D1 := hu
      rw [hk] at hu' ⊢
      have hlt : |(k : ℝ)| < 1 := by simpa [mem_ball_zero_iff] using hu'
      have hk0 : k = 0 := by
        have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [(abs_lt.mp hlt).1] : (-1 : ℝ) < k)
        have h2 : k < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hlt).2
        omega
      simp [hk0]
    have hSu : S = univ :=
      (isClopen_iff.mp ⟨hScl, hSo⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, hS0⟩)
    intro t; exact show t ∈ S by rw [hSu]; trivial
  intro t
  have hne : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (hconst t)).resolve_right hne)
noncomputable def expLift {x y : ℂ} (γ : Path x y) (w : ℂ) (hw : ∀ t, γ t ≠ w) :
    C(UI, ℂ) :=
  (exists_exp_lift_sub γ.toContinuousMap w hw).choose
lemma expLift_spec {x y : ℂ} (γ : Path x y) (w : ℂ) (hw : ∀ t, γ t ≠ w) :
    (∀ t, exp (expLift γ w hw t) = γ t - w) ∧
    expLift γ w hw 0 = Complex.log (x - w) := by
  have h := (exists_exp_lift_sub γ.toContinuousMap w hw).choose_spec
  refine ⟨h.1, ?_⟩
  change (exists_exp_lift_sub γ.toContinuousMap w hw).choose 0 = Complex.log (x - w)
  rw [h.2]; exact congrArg (fun z => Complex.log (z - w)) γ.source
noncomputable def liftInc {x y : ℂ} (γ : Path x y) (w : ℂ) (hw : ∀ t, γ t ≠ w) : ℂ :=
  expLift γ w hw 1 - expLift γ w hw 0
lemma liftInc_eq_of_lift {x y : ℂ} (γ : Path x y) {w : ℂ} (hw : ∀ t, γ t ≠ w)
    (L : C(UI, ℂ)) (hL : ∀ t, exp (L t) = γ t - w) :
    L 1 - L 0 = liftInc γ w hw := by
  have hspec := expLift_spec γ w hw
  let L' : C(UI, ℂ) := ⟨fun t => L t - (L 0 - expLift γ w hw 0), L.continuous.sub continuous_const⟩
  have hconst : ∀ t, L' t = expLift γ w hw t := exp_lift_unique (fun t => by
    change exp (L t - (L 0 - expLift γ w hw 0)) = _
    have h0 : exp (L 0 - expLift γ w hw 0) = 1 := by
      rw [exp_sub, hL 0, hspec.1 0, div_self (sub_ne_zero.mpr (hw 0))]
    rw [exp_sub, h0, div_one, hL t, hspec.1 t]) (by simp [L'])
  have h1 : L 1 - (L 0 - expLift γ w hw 0) = expLift γ w hw 1 := hconst 1
  unfold liftInc; linear_combination h1
noncomputable def wind {x : ℂ} (γ : Path x x) (w : ℂ) : ℤ := by
  classical
  exact if hw : ∀ t, γ t ≠ w then
    (Complex.exp_eq_one_iff.mp (show exp (expLift γ w hw 1 - expLift γ w hw 0) = 1 by
      rw [exp_sub, (expLift_spec γ w hw).1 1, (expLift_spec γ w hw).1 0, γ.target, γ.source]
      exact div_self (sub_ne_zero.mpr (by simpa [γ.target] using hw 1)))).choose
  else 0
lemma wind_spec {x : ℂ} (γ : Path x x) {w : ℂ} (hw : ∀ t, γ t ≠ w)
    (L : C(UI, ℂ)) (hL : ∀ t, exp (L t) = γ t - w) :
    L 1 - L 0 = (wind γ w : ℂ) * (2 * π * I) := by
  have hspec := expLift_spec γ w hw
  have hwind : expLift γ w hw 1 - expLift γ w hw 0 = (wind γ w : ℂ) * (2 * π * I) := by
    unfold wind; rw [dif_pos hw]
    exact (Complex.exp_eq_one_iff.mp (show exp (expLift γ w hw 1 - expLift γ w hw 0) = 1 by
      rw [exp_sub, hspec.1 1, hspec.1 0, γ.target, γ.source]
      exact div_self (sub_ne_zero.mpr (by simpa [γ.target] using hw 1)))).choose_spec
  rw [liftInc_eq_of_lift γ hw L hL, liftInc, hwind]
lemma wind_eq_of_lift_diff {x : ℂ} (γ : Path x x) {w : ℂ} (hw : ∀ t, γ t ≠ w)
    (L : C(UI, ℂ)) (hL : ∀ t, exp (L t) = γ t - w) (k : ℤ)
    (hk : L 1 - L 0 = (k : ℂ) * (2 * π * I)) : wind γ w = k := by
  have h := (wind_spec γ hw L hL).symm.trans hk
  have hne : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
  exact_mod_cast mul_right_cancel₀ hne h
lemma wind_eq_zero_of_re_pos_mul {x : ℂ} (γ : Path x x) {w c : ℂ} (hc : c ≠ 0)
    (hre : ∀ t, 0 < (c * (γ t - w)).re) : wind γ w = 0 := by
  have hw : ∀ t, γ t ≠ w := fun t h => by simpa [h] using hre t
  let L : C(UI, ℂ) :=
    ⟨fun t => Complex.log (c * (γ t - w)) - Complex.log c,
      (continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (g := Complex.log) (f := fun s : UI => c * (γ s - w))
          (continuousAt_clog (Or.inl (hre t)))
          ((show Continuous fun s : UI => c * (γ s - w) by fun_prop).continuousAt)).sub
        continuous_const⟩
  refine wind_eq_of_lift_diff γ hw L (fun t => ?_) 0 ?_
  · change exp (Complex.log (c * (γ t - w)) - Complex.log c) = γ t - w
    rw [exp_sub, exp_log (mul_ne_zero hc (sub_ne_zero.mpr (hw t))),
      exp_log hc, mul_div_cancel_left₀ _ hc]
  · simp [L, γ.target, γ.source]
lemma wind_eq_zero_of_re_lt {x : ℂ} (γ : Path x x) {a : ℝ} {w : ℂ}
    (hγ : ∀ t, a ≤ (γ t).re) (hw : w.re < a) : wind γ w = 0 :=
  wind_eq_zero_of_re_pos_mul γ one_ne_zero (fun t => by simp; linarith [hγ t])
lemma wind_locally_constant {x : ℂ} (γ : Path x x) {w : ℂ} (hw : ∀ t, γ t ≠ w) :
    ∀ᶠ w' in 𝓝 w, wind γ w' = wind γ w := by
  have hcomp : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcomp.isClosed.isOpen_compl w
    (by rintro ⟨t, ht⟩; exact hw t ht)
  filter_upwards [ball_mem_nhds w hε] with w' hw'
  have hdw : ‖w' - w‖ < ε := by rwa [mem_ball, dist_eq] at hw'
  have hratio : ∀ t, ‖(w' - w) / (γ t - w)‖ < 1 := fun t => by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr (hw t)))]
    have hmem : γ t ∉ ball w ε := fun h => hball h ⟨t, rfl⟩
    rw [mem_ball, dist_eq, not_lt] at hmem
    exact hdw.trans_le hmem
  have hw'ne : ∀ t, γ t ≠ w' := fun t h => by
    have := hratio t
    have heq : (w' - w) / (γ t - w) = 1 := by
      have h1 : w' - w = γ t - w := by rw [h]
      rw [h1, div_self (sub_ne_zero.mpr (hw t))]
    simp [heq] at this
  have hre : ∀ t, 0 < (1 - (w' - w) / (γ t - w)).re := fun t => by
    have h1 : |((w' - w) / (γ t - w)).re| < 1 := (abs_re_le_norm _).trans_lt (hratio t)
    simp only [sub_re, Complex.one_re]; linarith [(abs_lt.mp h1).2]
  let L0 := expLift γ w hw
  have hL0 := expLift_spec γ w hw
  let L : C(UI, ℂ) :=
    ⟨fun t => L0 t + Complex.log (1 - (w' - w) / (γ t - w)),
      L0.continuous.add (continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (g := Complex.log) (f := fun s : UI => 1 - (w' - w) / (γ s - w))
          (continuousAt_clog (Or.inl (hre t)))
          ((show Continuous fun s : UI => 1 - (w' - w) / (γ s - w) from
            continuous_const.sub (continuous_const.div (γ.continuous.sub continuous_const)
              (fun s => sub_ne_zero.mpr (hw s)))).continuousAt))⟩
  refine wind_eq_of_lift_diff γ hw'ne L (fun t => ?_) (wind γ w) ?_
  · change exp (L0 t + Complex.log (1 - (w' - w) / (γ t - w))) = γ t - w'
    rw [exp_add, hL0.1 t, exp_log (fun h => by simpa [h] using hre t)]
    have hne : γ t - w ≠ 0 := sub_ne_zero.mpr (hw t)
    field_simp [hne]; ring
  · change (L0 1 + Complex.log (1 - (w' - w) / (γ 1 - w))) -
      (L0 0 + Complex.log (1 - (w' - w) / (γ 0 - w))) = (wind γ w : ℂ) * (2 * π * I)
    rw [γ.target, γ.source]
    linear_combination wind_spec γ hw L0 hL0.1
lemma wind_eq_on_connected {x : ℂ} (γ : Path x x) {S : Set ℂ}
    (hS : IsPreconnected S) (hdisj : S ⊆ (range γ)ᶜ) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) : wind γ w₁ = wind γ w₂ := by
  have hloc : IsLocallyConstant (fun z : S => wind γ z.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have hne : ∀ t, γ t ≠ z.1 := fun t h => hdisj z.2 ⟨t, h⟩
    exact (continuous_subtype_val.tendsto z).eventually (wind_locally_constant γ hne)
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact hloc.apply_eq_of_preconnectedSpace ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
lemma liftInc_trans {x y z : ℂ} (γ₁ : Path x y) (γ₂ : Path y z) {w : ℂ}
    (h₁ : ∀ t, γ₁ t ≠ w) (h₂ : ∀ t, γ₂ t ≠ w) :
    liftInc (γ₁.trans γ₂) w (fun t => by
      rw [Path.trans_apply]
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos ht]; exact h₁ _
      · rw [dif_neg ht]; exact h₂ _) =
    liftInc γ₁ w h₁ + liftInc γ₂ w h₂ := by
  have h12 : ∀ t, (γ₁.trans γ₂) t ≠ w := fun t => by
    rw [Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht]; exact h₁ _
    · rw [dif_neg ht]; exact h₂ _
  let L₁ := expLift γ₁ w h₁
  let L₂ := expLift γ₂ w h₂
  have hL₁ := expLift_spec γ₁ w h₁
  have hL₂ := expLift_spec γ₂ w h₂
  let Lfun : UI → ℂ := fun t =>
    if ht : (t : ℝ) ≤ 1 / 2 then
      L₁ ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
    else
      L₂ ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩ + (L₁ 1 - L₂ 0)
  have hcont : Continuous Lfun := by
    have hfun : Lfun = fun t : UI =>
        if (t : ℝ) ≤ 1 / 2 then
          L₁ ⟨min 1 (max 0 (2 * (t : ℝ))), cM _⟩
        else
          L₂ ⟨min 1 (max 0 (2 * (t : ℝ) - 1)), cM _⟩ +
            (L₁ 1 - L₂ 0) := by
      ext t
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · simp only [Lfun, dif_pos ht, if_pos ht]
        exact congrArg L₁ (Subtype.ext (by
          change 2 * (t : ℝ) = min 1 (max 0 (2 * (t : ℝ)))
          rw [max_eq_right (by linarith [t.2.1]), min_eq_right (by linarith)]))
      · simp only [Lfun, dif_neg ht, if_neg ht]
        exact congrArg (· + (L₁ 1 - L₂ 0)) (congrArg L₂ (Subtype.ext (by
          change 2 * (t : ℝ) - 1 = min 1 (max 0 (2 * (t : ℝ) - 1))
          rw [max_eq_right (by linarith), min_eq_right (by linarith [t.2.2])])))
    rw [hfun]
    refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
    · exact L₁.continuous.comp ((continuous_const.min (continuous_const.max (continuous_const.mul continuous_subtype_val))).subtype_mk _)
    · exact (L₂.continuous.comp ((continuous_const.min (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const))).subtype_mk _)).add continuous_const
    · intro t ht
      have ht' : (t : ℝ) = 1 / 2 := ht
      have harg1 : (⟨min 1 (max 0 (2 * (t : ℝ))), cM _⟩ : UI) = 1 := by
        apply Subtype.ext; change min 1 (max 0 (2 * (t : ℝ))) = 1; rw [ht']; norm_num
      have harg2 : (⟨min 1 (max 0 (2 * (t : ℝ) - 1)), cM _⟩ : UI) = 0 := by
        apply Subtype.ext; change min 1 (max 0 (2 * (t : ℝ) - 1)) = 0; rw [ht']; norm_num
      simp only [harg1, harg2]; ring
  have hL12 : ∀ t, exp (Lfun t) = (γ₁.trans γ₂) t - w := by
    intro t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [Path.trans_apply, dif_pos ht]; simp only [Lfun, dif_pos ht]; exact hL₁.1 _
    · rw [Path.trans_apply, dif_neg ht]; simp only [Lfun, dif_neg ht]
      have h0 : exp (L₁ 1 - L₂ 0) = 1 := by
        rw [exp_sub, hL₁.1 1, hL₂.1 0, γ₁.target, γ₂.source]
        exact div_self (sub_ne_zero.mpr (by simpa [γ₂.source] using h₂ 0))
      rw [exp_add, h0, mul_one, hL₂.1 _]
  rw [← liftInc_eq_of_lift (γ₁.trans γ₂) h12 ⟨Lfun, hcont⟩ hL12]
  have h0 : Lfun 0 = L₁ 0 := by
    simp only [Lfun, Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, dif_pos]
    congr 1; apply Subtype.ext; norm_num
  have h1 : Lfun 1 = L₂ 1 + (L₁ 1 - L₂ 0) := by
    simp only [Lfun, Icc.coe_one, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num]
    exact congrArg (· + (L₁ 1 - L₂ 0)) (congrArg L₂ (Subtype.ext (by norm_num)))
  change Lfun 1 - Lfun 0 = liftInc γ₁ w h₁ + liftInc γ₂ w h₂
  rw [h0, h1]; unfold liftInc; ring
lemma liftInc_reparam {x y : ℂ} (γ₁ γ₂ : Path x y) (τ : C(UI, UI))
    (hτ0 : τ 0 = 0) (hτ1 : τ 1 = 1) (heq : ∀ t, γ₁ t = γ₂ (τ t))
    {w : ℂ} (h₂ : ∀ t, γ₂ t ≠ w) :
    liftInc γ₁ w (fun t => heq t ▸ h₂ (τ t)) = liftInc γ₂ w h₂ := by
  let L : C(UI, ℂ) := ⟨fun t => expLift γ₂ w h₂ (τ t),
    (expLift γ₂ w h₂).continuous.comp τ.continuous⟩
  have hL : ∀ t, exp (L t) = γ₁ t - w := fun t => by
    change exp (expLift γ₂ w h₂ (τ t)) = γ₁ t - w
    rw [(expLift_spec γ₂ w h₂).1 (τ t), heq t]
  rw [← liftInc_eq_of_lift γ₁ _ L hL]
  change expLift γ₂ w h₂ (τ 1) - expLift γ₂ w h₂ (τ 0) = _
  rw [hτ0, hτ1]; rfl
lemma liftInc_cast {x₁ y₁ x₂ y₂ : ℂ} (γ : Path x₁ y₁) (hx : x₂ = x₁) (hy : y₂ = y₁)
    {w : ℂ} (hw : ∀ t, (γ.cast hx hy) t ≠ w) :
    liftInc (γ.cast hx hy) w hw = liftInc γ w (fun t => hw t) := by
  subst hx; subst hy; rfl
lemma wind_trans_path {x y : ℂ} (γ₁ : Path x y) (γ₂ : Path y x) {w : ℂ}
    (h₁ : ∀ t, γ₁ t ≠ w) (h₂ : ∀ t, γ₂ t ≠ w) :
    (wind (γ₁.trans γ₂) w : ℂ) * (2 * π * I) = liftInc γ₁ w h₁ + liftInc γ₂ w h₂ := by
  have h12 : ∀ t, (γ₁.trans γ₂) t ≠ w := fun t => by
    rw [Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht]; exact h₁ _
    · rw [dif_neg ht]; exact h₂ _
  rw [← wind_spec (γ₁.trans γ₂) h12 (expLift (γ₁.trans γ₂) w h12) (expLift_spec _ _ _).1]
  exact liftInc_trans γ₁ γ₂ h₁ h₂
lemma liftInc_continuous_in_w {x y : ℂ} (γ : Path x y) {w : ℂ} (hw : ∀ t, γ t ≠ w) :
    Tendsto (fun w' => @dite ℂ (∀ t, γ t ≠ w') (Classical.propDecidable _) (fun h => liftInc γ w' h) (fun _ => 0))
      (𝓝 w) (𝓝 (liftInc γ w hw)) := by
  classical
  have hcomp : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcomp.isClosed.isOpen_compl w
    (by rintro ⟨t, ht⟩; exact hw t ht)
  have hev : ∀ᶠ w' in 𝓝 w,
      (if h : ∀ t, γ t ≠ w' then liftInc γ w' h else 0) =
        liftInc γ w hw +
          (Complex.log (1 - (w' - w) / (y - w)) - Complex.log (1 - (w' - w) / (x - w))) := by
    filter_upwards [ball_mem_nhds w hε] with w' hw'
    have hdw : ‖w' - w‖ < ε := by rwa [mem_ball, dist_eq] at hw'
    have hratio : ∀ t, ‖(w' - w) / (γ t - w)‖ < 1 := fun t => by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr (hw t)))]
      have hmem : γ t ∉ ball w ε := fun h => hball h ⟨t, rfl⟩
      rw [mem_ball, dist_eq, not_lt] at hmem
      exact hdw.trans_le hmem
    have hw'ne : ∀ t, γ t ≠ w' := fun t h => by
      have := hratio t
      have heq : (w' - w) / (γ t - w) = 1 := by
        have h1 : w' - w = γ t - w := by rw [h]
        rw [h1, div_self (sub_ne_zero.mpr (hw t))]
      simp [heq] at this
    rw [dif_pos hw'ne]
    have hre : ∀ t, 0 < (1 - (w' - w) / (γ t - w)).re := fun t => by
      have h1 : |((w' - w) / (γ t - w)).re| < 1 := (abs_re_le_norm _).trans_lt (hratio t)
      simp only [sub_re, Complex.one_re]; linarith [(abs_lt.mp h1).2]
    let L0 := expLift γ w hw
    have hL0 := expLift_spec γ w hw
    let L : C(UI, ℂ) :=
      ⟨fun t => L0 t + Complex.log (1 - (w' - w) / (γ t - w)),
        L0.continuous.add (continuous_iff_continuousAt.mpr fun t =>
          ContinuousAt.comp (g := Complex.log) (f := fun s : UI => 1 - (w' - w) / (γ s - w))
            (continuousAt_clog (Or.inl (hre t)))
            ((show Continuous fun s : UI => 1 - (w' - w) / (γ s - w) from
              continuous_const.sub (continuous_const.div (γ.continuous.sub continuous_const)
                (fun s => sub_ne_zero.mpr (hw s)))).continuousAt))⟩
    have hL : ∀ t, exp (L t) = γ t - w' := fun t => by
      change exp (L0 t + Complex.log (1 - (w' - w) / (γ t - w))) = γ t - w'
      rw [exp_add, hL0.1 t, exp_log (fun h => by simpa [h] using hre t)]
      have hne : γ t - w ≠ 0 := sub_ne_zero.mpr (hw t)
      field_simp [hne]; ring
    rw [← liftInc_eq_of_lift γ hw'ne L hL]
    change (L0 1 + Complex.log (1 - (w' - w) / (γ 1 - w))) -
      (L0 0 + Complex.log (1 - (w' - w) / (γ 0 - w))) =
      (L0 1 - L0 0) + (Complex.log (1 - (w' - w) / (y - w)) - Complex.log (1 - (w' - w) / (x - w)))
    rw [γ.target, γ.source]; ring
  have htend : Tendsto (fun w' => liftInc γ w hw +
      (Complex.log (1 - (w' - w) / (y - w)) - Complex.log (1 - (w' - w) / (x - w))))
      (𝓝 w) (𝓝 (liftInc γ w hw)) := by
    have h1 : Tendsto (fun w' => Complex.log (1 - (w' - w) / (y - w))) (𝓝 w) (𝓝 0) := by
      have hc : ContinuousAt (fun w' => Complex.log (1 - (w' - w) / (y - w))) w :=
        (continuousAt_clog (Or.inl (by simp))).comp (by fun_prop)
      simpa using hc.tendsto
    have h2 : Tendsto (fun w' => Complex.log (1 - (w' - w) / (x - w))) (𝓝 w) (𝓝 0) := by
      have hc : ContinuousAt (fun w' => Complex.log (1 - (w' - w) / (x - w))) w :=
        (continuousAt_clog (Or.inl (by simp))).comp (by fun_prop)
      simpa using hc.tendsto
    simpa using tendsto_const_nhds.add (h1.sub h2)
  exact htend.congr' (hev.mono fun _ h => h.symm)
lemma log_ofReal_mul_I_pos {d : ℝ} (hd : 0 < d) :
    Complex.log ((d : ℂ) * I) = Real.log d + (π / 2) * I := by
  rw [Complex.log_ofReal_mul hd I_ne_zero, Complex.log_I]
lemma log_ofReal_mul_I_neg {d : ℝ} (hd : 0 < d) :
    Complex.log (((-d : ℝ) : ℂ) * I) = Real.log d - (π / 2) * I := by
  have heq : (((-d : ℝ) : ℂ) * I) = (d : ℂ) * (-I) := by push_cast; ring
  rw [heq, Complex.log_ofReal_mul hd (neg_ne_zero.mpr I_ne_zero), Complex.log_neg_I]; ring
noncomputable def vertSeg (a y₁ y₂ : ℝ) : Path ((a : ℂ) + (y₁ : ℂ) * I) ((a : ℂ) + (y₂ : ℂ) * I) where
  toFun t := (a : ℂ) + ((y₁ + (t : ℝ) * (y₂ - y₁) : ℝ) : ℂ) * I
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp
lemma liftInc_vertSeg_jump (a y₁ y₂ y₀ : ℝ) (hy₁ : y₁ < y₀) (hy₂ : y₀ < y₂) :
    Tendsto (fun ε : ℝ =>
      let w₁ : ℂ := ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I
      let w₂ : ℂ := ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I
      (@dite ℂ (∀ t, vertSeg a y₁ y₂ t ≠ w₁) (Classical.propDecidable _) (fun h₁ => liftInc (vertSeg a y₁ y₂) w₁ h₁) (fun _ => 0)) -
      (@dite ℂ (∀ t, vertSeg a y₁ y₂ t ≠ w₂) (Classical.propDecidable _) (fun h₂ => liftInc (vertSeg a y₁ y₂) w₂ h₂) (fun _ => 0)))
      (𝓝[>] 0) (𝓝 (-2 * π * I)) := by
  classical
  have hev : (fun ε : ℝ =>
      (if h₁ : ∀ t, vertSeg a y₁ y₂ t ≠ ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I
        then liftInc (vertSeg a y₁ y₂) (((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) h₁ else 0) -
      (if h₂ : ∀ t, vertSeg a y₁ y₂ t ≠ ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I
        then liftInc (vertSeg a y₁ y₂) (((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I) h₂ else 0))
      =ᶠ[𝓝[>] 0]
      (fun ε : ℝ =>
        (Complex.log ((ε : ℂ) + ((y₀ - y₂ : ℝ) : ℂ) * I) -
         Complex.log ((ε : ℂ) + ((y₀ - y₁ : ℝ) : ℂ) * I)) -
        (Complex.log ((ε : ℂ) + ((y₂ - y₀ : ℝ) : ℂ) * I) -
         Complex.log ((ε : ℂ) + ((y₁ - y₀ : ℝ) : ℂ) * I))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hw1 : ∀ t, vertSeg a y₁ y₂ t ≠ ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I := fun t h => by
      have := congrArg Complex.re h; simp [vertSeg] at this; linarith
    have hw2 : ∀ t, vertSeg a y₁ y₂ t ≠ ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I := fun t h => by
      have := congrArg Complex.re h; simp [vertSeg] at this; linarith
    rw [dif_pos hw1, dif_pos hw2]
    have h1 : liftInc (vertSeg a y₁ y₂) (((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) hw1 =
        Complex.log ((ε : ℂ) + ((y₀ - y₂ : ℝ) : ℂ) * I) -
        Complex.log ((ε : ℂ) + ((y₀ - y₁ : ℝ) : ℂ) * I) := by
      let L : C(UI, ℂ) :=
        ⟨fun t => Complex.log ((ε : ℂ) + ((y₀ - (y₁ + (t : ℝ) * (y₂ - y₁)) : ℝ) : ℂ) * I) +
            π * I,
          (continuous_iff_continuousAt.mpr fun t =>
            ContinuousAt.comp (g := Complex.log)
              (f := fun s : UI => (ε : ℂ) + ((y₀ - (y₁ + (s : ℝ) * (y₂ - y₁)) : ℝ) : ℂ) * I)
              (continuousAt_clog (Or.inl (by simp; exact hε)))
              ((show Continuous fun s : UI => (ε : ℂ) + ((y₀ - (y₁ + (s : ℝ) * (y₂ - y₁)) : ℝ) : ℂ) * I by fun_prop).continuousAt)).add continuous_const⟩
      have hL : ∀ t, exp (L t) = vertSeg a y₁ y₂ t - (((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) :=
        fun t => by
          change exp (Complex.log _ + π * I) = _
          rw [exp_add, Complex.exp_pi_mul_I, exp_log (by
            intro h; have := congrArg Complex.re h; simp at this; linarith)]
          apply Complex.ext <;> simp [vertSeg]
      rw [← liftInc_eq_of_lift (vertSeg a y₁ y₂) hw1 L hL]; simp [L]
    have h2 : liftInc (vertSeg a y₁ y₂) (((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I) hw2 =
        Complex.log ((ε : ℂ) + ((y₂ - y₀ : ℝ) : ℂ) * I) -
        Complex.log ((ε : ℂ) + ((y₁ - y₀ : ℝ) : ℂ) * I) := by
      let L : C(UI, ℂ) :=
        ⟨fun t => Complex.log ((ε : ℂ) + ((y₁ + (t : ℝ) * (y₂ - y₁) - y₀ : ℝ) : ℂ) * I),
          continuous_iff_continuousAt.mpr fun t =>
            ContinuousAt.comp (g := Complex.log)
              (f := fun s : UI => (ε : ℂ) + ((y₁ + (s : ℝ) * (y₂ - y₁) - y₀ : ℝ) : ℂ) * I)
              (continuousAt_clog (Or.inl (by simp; exact hε)))
              ((show Continuous fun s : UI => (ε : ℂ) + ((y₁ + (s : ℝ) * (y₂ - y₁) - y₀ : ℝ) : ℂ) * I by fun_prop).continuousAt)⟩
      have hL : ∀ t, exp (L t) = vertSeg a y₁ y₂ t - (((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I) :=
        fun t => by
          change exp (Complex.log ((ε : ℂ) + ((y₁ + (t : ℝ) * (y₂ - y₁) - y₀ : ℝ) : ℂ) * I)) = _
          rw [exp_log (by
            intro h; have := congrArg Complex.re h; simp at this; linarith)]
          apply Complex.ext <;> simp [vertSeg]
      rw [← liftInc_eq_of_lift (vertSeg a y₁ y₂) hw2 L hL]; simp [L]
    rw [h1, h2]
  refine Tendsto.congr' hev.symm ?_
  have htend_im (d : ℝ) (hd : d ≠ 0) :
      Tendsto (fun ε : ℝ => Complex.log ((ε : ℂ) + (d : ℂ) * I)) (𝓝[>] 0)
        (𝓝 (Complex.log ((d : ℂ) * I))) := by
    have hc : ContinuousAt (fun ε : ℝ => Complex.log ((ε : ℂ) + (d : ℂ) * I)) 0 :=
      (continuousAt_clog (Or.inr (by simp [hd]))).comp (by fun_prop)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have ht := ((htend_im (y₀ - y₂) (by linarith)).sub (htend_im (y₀ - y₁) (by linarith))).sub
    ((htend_im (y₂ - y₀) (by linarith)).sub (htend_im (y₁ - y₀) (by linarith)))
  convert ht using 1
  rw [log_ofReal_mul_I_pos (show 0 < y₀ - y₁ by linarith),
      log_ofReal_mul_I_pos (show 0 < y₂ - y₀ by linarith)]
  have hneg1 : Complex.log (((y₀ - y₂ : ℝ) : ℂ) * I) =
      Real.log (y₂ - y₀) - (π / 2) * I := by
    simpa [show -(y₂ - y₀) = y₀ - y₂ by ring] using log_ofReal_mul_I_neg (show 0 < y₂ - y₀ by linarith)
  have hneg2 : Complex.log (((y₁ - y₀ : ℝ) : ℂ) * I) =
      Real.log (y₀ - y₁) - (π / 2) * I := by
    simpa [show -(y₀ - y₁) = y₁ - y₀ by ring] using log_ofReal_mul_I_neg (show 0 < y₀ - y₁ by linarith)
  rw [hneg1, hneg2]; ring
lemma liftInc_split3 {x₀ x₁ x₂ x₃ w : ℂ}
    (s : Path x₀ x₃) (s₁ : Path x₀ x₁) (s₂ : Path x₁ x₂) (s₃ : Path x₂ x₃)
    {δ ρ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < δ)
    (f : ℝ → ℂ)
    (hs : ∀ t : UI, s t = f (-δ + (t : ℝ) * (2 * δ)))
    (hs₁ : ∀ t : UI, s₁ t = f (-δ + (t : ℝ) * (δ - ρ)))
    (hs₂ : ∀ t : UI, s₂ t = f (-ρ + (t : ℝ) * (2 * ρ)))
    (hs₃ : ∀ t : UI, s₃ t = f (ρ + (t : ℝ) * (δ - ρ)))
    (h1w : ∀ t, s₁ t ≠ w) (h2w : ∀ t, s₂ t ≠ w) (h3w : ∀ t, s₃ t ≠ w)
    (hsw : ∀ t, s t ≠ w) :
    liftInc s w hsw = liftInc s₁ w h1w + (liftInc s₂ w h2w + liftInc s₃ w h3w) := by
  have hδ : 0 < δ := hρ.trans hρ_lt
  have h23w : ∀ t, (s₂.trans s₃) t ≠ w := fun t => by
    rw [Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht]; exact h2w _
    · rw [dif_neg ht]; exact h3w _
  have h123 := (liftInc_trans s₁ (s₂.trans s₃) h1w h23w).trans
    (congrArg (liftInc s₁ w h1w + ·) (liftInc_trans s₂ s₃ h2w h3w))
  rw [← h123]
  let g : UI → UI := fun t =>
    if ht1 : (t : ℝ) ≤ 1 / 2 then
      ⟨((δ - ρ) / (2 * δ)) * (2 * (t : ℝ)), ⟨mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith [t.2.1]), by
        have hdiv : ((δ - ρ) / (2 * δ)) * (2 * (t : ℝ)) ≤ (δ - ρ) / (2 * δ) :=
          mul_le_of_le_one_right (div_nonneg (by linarith) (by linarith)) (by linarith)
        have hle1 : (δ - ρ) / (2 * δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith⟩⟩
    else if ht2 : (t : ℝ) ≤ 3 / 4 then
      ⟨(δ - ρ) / (2 * δ) + (ρ / δ) * (4 * (t : ℝ) - 2),
        ⟨add_nonneg (div_nonneg (by linarith) (by linarith)) (mul_nonneg (div_nonneg hρ.le hδ.le) (by linarith)), by
          have h1 : (ρ / δ) * (4 * (t : ℝ) - 2) ≤ ρ / δ :=
            mul_le_of_le_one_right (div_nonneg hρ.le hδ.le) (by linarith)
          have h2 : (δ - ρ) / (2 * δ) + ρ / δ = (δ + ρ) / (2 * δ) := by field_simp [hδ.ne']; ring
          have h3 : (δ + ρ) / (2 * δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith⟩⟩
    else
      ⟨(δ + ρ) / (2 * δ) + ((δ - ρ) / (2 * δ)) * (4 * (t : ℝ) - 3),
        ⟨add_nonneg (div_nonneg (by linarith) (by linarith))
          (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)), by
          have h1 : ((δ - ρ) / (2 * δ)) * (4 * (t : ℝ) - 3) ≤ (δ - ρ) / (2 * δ) :=
            mul_le_of_le_one_right (div_nonneg (by linarith) (by linarith)) (by linarith [t.2.2])
          have h2 : (δ + ρ) / (2 * δ) + (δ - ρ) / (2 * δ) = 1 := by field_simp [hδ.ne']; ring
          linarith⟩⟩
  have hg_cont : Continuous g := by
    have hfun : g = fun t : UI =>
        if (t : ℝ) ≤ 1 / 2 then
          ⟨min 1 (max 0 (((δ - ρ) / (2 * δ)) * (2 * (t : ℝ)))), cM _⟩
        else if (t : ℝ) ≤ 3 / 4 then
          ⟨min 1 (max 0 ((δ - ρ) / (2 * δ) + (ρ / δ) * (4 * (t : ℝ) - 2))), cM _⟩
        else
          ⟨min 1 (max 0 ((δ + ρ) / (2 * δ) + ((δ - ρ) / (2 * δ)) * (4 * (t : ℝ) - 3))), cM _⟩ := by
      ext t
      by_cases ht1 : (t : ℝ) ≤ 1 / 2
      · simp only [g, dif_pos ht1, if_pos ht1]
        have h0 : 0 ≤ ((δ - ρ) / (2 * δ)) * (2 * (t : ℝ)) :=
          mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith [t.2.1])
        have h1 : ((δ - ρ) / (2 * δ)) * (2 * (t : ℝ)) ≤ 1 :=
          (mul_le_of_le_one_right (div_nonneg (by linarith) (by linarith)) (by linarith)).trans
            ((div_le_one (by linarith)).mpr (by linarith))
        change ((δ - ρ) / (2 * δ)) * (2 * (t : ℝ)) = min 1 (max 0 (((δ - ρ) / (2 * δ)) * (2 * (t : ℝ))))
        rw [max_eq_right h0, min_eq_right h1]
      · by_cases ht2 : (t : ℝ) ≤ 3 / 4
        · simp only [g, dif_neg ht1, if_neg ht1, dif_pos ht2, if_pos ht2]
          have h0 : 0 ≤ (δ - ρ) / (2 * δ) + (ρ / δ) * (4 * (t : ℝ) - 2) :=
            add_nonneg (div_nonneg (by linarith) (by linarith)) (mul_nonneg (div_nonneg hρ.le hδ.le) (by linarith))
          have h1 : (δ - ρ) / (2 * δ) + (ρ / δ) * (4 * (t : ℝ) - 2) ≤ 1 := by
            have ha : (ρ / δ) * (4 * (t : ℝ) - 2) ≤ ρ / δ :=
              mul_le_of_le_one_right (div_nonneg hρ.le hδ.le) (by linarith)
            have hb : (δ - ρ) / (2 * δ) + ρ / δ = (δ + ρ) / (2 * δ) := by field_simp [hδ.ne']; ring
            have hc : (δ + ρ) / (2 * δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
          change (δ - ρ) / (2 * δ) + (ρ / δ) * (4 * (t : ℝ) - 2) =
            min 1 (max 0 ((δ - ρ) / (2 * δ) + (ρ / δ) * (4 * (t : ℝ) - 2)))
          rw [max_eq_right h0, min_eq_right h1]
        · simp only [g, dif_neg ht1, if_neg ht1, dif_neg ht2, if_neg ht2]
          have h0 : 0 ≤ (δ + ρ) / (2 * δ) + ((δ - ρ) / (2 * δ)) * (4 * (t : ℝ) - 3) :=
            add_nonneg (div_nonneg (by linarith) (by linarith))
              (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith))
          have h1 : (δ + ρ) / (2 * δ) + ((δ - ρ) / (2 * δ)) * (4 * (t : ℝ) - 3) ≤ 1 := by
            have ha : ((δ - ρ) / (2 * δ)) * (4 * (t : ℝ) - 3) ≤ (δ - ρ) / (2 * δ) :=
              mul_le_of_le_one_right (div_nonneg (by linarith) (by linarith)) (by linarith [t.2.2])
            have hb : (δ + ρ) / (2 * δ) + (δ - ρ) / (2 * δ) = 1 := by field_simp [hδ.ne']; ring
            linarith
          change (δ + ρ) / (2 * δ) + ((δ - ρ) / (2 * δ)) * (4 * (t : ℝ) - 3) =
            min 1 (max 0 ((δ + ρ) / (2 * δ) + ((δ - ρ) / (2 * δ)) * (4 * (t : ℝ) - 3)))
          rw [max_eq_right h0, min_eq_right h1]
    rw [hfun]
    refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
    · exact (continuous_const.min (continuous_const.max (continuous_const.mul (continuous_const.mul continuous_subtype_val)))).subtype_mk _
    · refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
      · exact (continuous_const.min (continuous_const.max (continuous_const.add (continuous_const.mul ((continuous_const.mul continuous_subtype_val).sub continuous_const))))).subtype_mk _
      · exact (continuous_const.min (continuous_const.max (continuous_const.add (continuous_const.mul ((continuous_const.mul continuous_subtype_val).sub continuous_const))))).subtype_mk _
      · intro t ht; apply Subtype.ext; dsimp only; rw [ht]; congr 2; field_simp [hδ.ne']; ring
    · intro t ht; apply Subtype.ext; dsimp only; rw [ht, if_pos (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]; congr 2; ring
  have hg_eq : ∀ t, (s₁.trans (s₂.trans s₃)) t = s (g t) := by
    intro t
    rw [Path.trans_apply]
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos h1, hs₁, hs]; simp only [g, dif_pos h1]
      congr 1; field_simp [hδ.ne']
    · rw [dif_neg h1, Path.trans_apply]
      by_cases h2 : (t : ℝ) ≤ 3 / 4
      · rw [dif_pos (show 2 * (t : ℝ) - 1 ≤ 1 / 2 by linarith), hs₂, hs]; simp only [g, dif_neg h1, dif_pos h2]
        congr 1; field_simp [hδ.ne']; ring
      · rw [dif_neg (show ¬ (2 * (t : ℝ) - 1 ≤ 1 / 2) by linarith), hs₃, hs]; simp only [g, dif_neg h1, dif_neg h2]
        congr 1; field_simp [hδ.ne']; ring
  have hg0 : g 0 = 0 := by
    apply Subtype.ext; dsimp only [g, Icc.coe_zero]; rw [dif_pos (by norm_num)]; ring
  have hg1 : g 1 = 1 := by
    apply Subtype.ext; dsimp only [g, Icc.coe_one]
    rw [dif_neg (by norm_num), dif_neg (by norm_num)]; field_simp [hδ.ne']; ring
  exact (liftInc_reparam (s₁.trans (s₂.trans s₃)) s ⟨g, hg_cont⟩ hg0 hg1 hg_eq hsw).symm
lemma wind_jump_holo {φ : ℂ → ℂ} {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hdiff : DOn φ (ball z₀ (2 * δ)))
    (hinj : InjOn φ (ball z₀ (2 * δ)))
    (hderiv : deriv φ z₀ ≠ 0)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    {s : Path (φ (z₀ - (δ : ℂ) * ζ * I)) (φ (z₀ + (δ : ℂ) * ζ * I))}
    (hs : ∀ t, s t = φ (z₀ + (((-δ + (t : ℝ) * (2 * δ) : ℝ) : ℂ) * ζ * I)))
    {γ : Path (φ (z₀ + (δ : ℂ) * ζ * I)) (φ (z₀ - (δ : ℂ) * ζ * I))}
    (hγ : ∀ t, γ t ≠ φ z₀) :
    ∃ η ∈ Ioo (0 : ℝ) δ,
      wind (s.trans γ) (φ (z₀ + (η : ℂ) * ζ)) - wind (s.trans γ) (φ (z₀ - (η : ℂ) * ζ)) = -1 := by
  classical
  have hana : AnalyticOnNhd ℂ φ (ball z₀ (2 * δ)) := hdiff.analyticOnNhd isOpen_ball
  let q : ℂ × ℂ → ℂ := fun p =>
    if p.1 = p.2 then deriv φ p.1 else (φ p.1 - φ p.2) / (p.1 - p.2)
  have hq_cont : ContinuousOn q (ball z₀ (2 * δ) ×ˢ ball z₀ (2 * δ)) := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases huv : u = v
    · subst huv
      have hd := (hana u hu).hasStrictDerivAt.hasStrictFDerivAt
      have hlit : (fun p : ℂ × ℂ => φ p.1 - φ p.2 - (p.1 - p.2) * deriv φ u) =o[𝓝 (u, u)]
          fun p : ℂ × ℂ => p.1 - p.2 := by
        simpa [sub_eq_add_neg, smul_eq_mul, mul_comm] using hd.isLittleO
      have hcd : ContinuousAt (deriv φ) u :=
        hana.deriv.continuousOn.continuousAt (isOpen_ball.mem_nhds hu)
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hlit.bound (half_pos hε))
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hcd ε hε
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ⟨u', v'⟩ hdist => ?_⟩
      have hdu' : dist u' u < min r₁ r₂ :=
        lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq] using hdist)
      have hdv' : dist v' u < min r₁ r₂ :=
        lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq] using hdist)
      simp only [show q (u, u) = deriv φ u from if_pos rfl]
      change dist (q (u', v')) (deriv φ u) < ε
      by_cases heq : u' = v'
      · subst heq; simp only [q, if_pos rfl]
        exact hball₂ (hdu'.trans_le (min_le_right _ _))
      · have hne : u' - v' ≠ 0 := sub_ne_zero.mpr heq
        have hbd := hball₁ (show dist (u', v') (u, u) < r₁ by
          rw [Prod.dist_eq]
          exact max_lt (hdu'.trans_le (min_le_left _ _)) (hdv'.trans_le (min_le_left _ _)))
        simp only [q, if_neg heq]
        rw [dist_eq, show (φ u' - φ v') / (u' - v') - deriv φ u =
            (φ u' - φ v' - (u' - v') * deriv φ u) / (u' - v') by field_simp [hne],
          norm_div]
        calc ‖φ u' - φ v' - (u' - v') * deriv φ u‖ / ‖u' - v'‖
            ≤ ε / 2 := (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr hbd
          _ < ε := half_lt_self hε
    · have hc : ContinuousAt (fun p : ℂ × ℂ => (φ p.1 - φ p.2) / (p.1 - p.2)) (u, v) :=
        (((hana u hu).continuousAt.comp continuous_fst.continuousAt).sub
         ((hana v hv).continuousAt.comp continuous_snd.continuousAt)).div
          (continuous_fst.sub continuous_snd).continuousAt (sub_ne_zero.mpr huv)
      have hev : q =ᶠ[𝓝 (u, v)] fun p => (φ p.1 - φ p.2) / (p.1 - p.2) := by
        filter_upwards [(isOpen_compl_singleton.preimage (continuous_fst.sub continuous_snd)).mem_nhds
          (sub_ne_zero.mpr huv)] with p hp
        exact if_neg (sub_ne_zero.mp hp)
      exact hc.congr hev.symm
  have hq0 : q (z₀, z₀) = deriv φ z₀ := if_pos rfl
  have hq_nhd : ∀ᶠ p : ℂ × ℂ in 𝓝 (z₀, z₀), 0 < ((deriv φ z₀)⁻¹ * q p).re := by
    have hc : ContinuousAt (fun p : ℂ × ℂ => ((deriv φ z₀)⁻¹ * q p).re) (z₀, z₀) :=
      continuous_re.continuousAt.comp
        (continuousAt_const.mul (hq_cont.continuousAt
          ((isOpen_ball.prod isOpen_ball).mem_nhds
            ⟨mem_ball_self (by linarith), mem_ball_self (by linarith)⟩)))
    exact hc.eventually (Ioi_mem_nhds (by simp [hq0, hderiv]))
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp hq_nhd
  let ρ := min (δ / 2) (r₀ / 2)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ_lt : ρ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hq_re : ∀ u v : ℂ, ‖u - z₀‖ ≤ ρ → ‖v - z₀‖ ≤ ρ → 0 < ((deriv φ z₀)⁻¹ * q (u, v)).re := by
    intro u v hu hv
    apply hr₀_ball
    rw [Prod.dist_eq, max_lt_iff, dist_eq, dist_eq]
    exact ⟨lt_of_le_of_lt hu ((min_le_right _ _).trans_lt (by linarith)),
      lt_of_le_of_lt hv ((min_le_right _ _).trans_lt (by linarith))⟩
  have hmem_ball (z : ℂ) (hz : ‖z - z₀‖ < 2 * δ) : z ∈ ball z₀ (2 * δ) := by
    rwa [mem_ball, dist_eq]
  have hζ0 : ζ ≠ 0 := fun h' => by simp [h'] at hζ
  let s_pt (r : ℝ) : ℂ := φ (z₀ + (r : ℂ) * ζ * I)
  have hs_pt_neg : s_pt (-δ) = φ (z₀ - (δ : ℂ) * ζ * I) := by
    simp only [s_pt, ofReal_neg]; congr 1; ring
  have hs_pt_pos : s_pt δ = φ (z₀ + (δ : ℂ) * ζ * I) := by simp [s_pt]
  let s₁ : Path (s_pt (-δ)) (s_pt (-ρ)) :=
    { toFun := fun t => s_pt (-δ + (t : ℝ) * (δ - ρ))
      continuous_toFun := hdiff.continuousOn.comp_continuous (by fun_prop) fun t =>
        hmem_ball _ (by
          simp only [add_sub_cancel_left, norm_mul, norm_I, mul_one, hζ, norm_real, norm_eq_abs]
          rw [abs_lt]; constructor <;> nlinarith [t.2.1, t.2.2])
      source' := by simp
      target' := by simp only [Icc.coe_one, one_mul]; congr 1; ring }
  let s₂ : Path (s_pt (-ρ)) (s_pt ρ) :=
    { toFun := fun t => s_pt (-ρ + (t : ℝ) * (2 * ρ))
      continuous_toFun := hdiff.continuousOn.comp_continuous (by fun_prop) fun t =>
        hmem_ball _ (by
          simp only [add_sub_cancel_left, norm_mul, norm_I, mul_one, hζ, norm_real, norm_eq_abs]
          rw [abs_lt]; constructor <;> nlinarith [t.2.1, t.2.2])
      source' := by simp
      target' := by simp only [Icc.coe_one, one_mul]; congr 1; ring }
  let s₃ : Path (s_pt ρ) (s_pt δ) :=
    { toFun := fun t => s_pt (ρ + (t : ℝ) * (δ - ρ))
      continuous_toFun := hdiff.continuousOn.comp_continuous (by fun_prop) fun t =>
        hmem_ball _ (by
          simp only [add_sub_cancel_left, norm_mul, norm_I, mul_one, hζ, norm_real, norm_eq_abs]
          rw [abs_lt]; constructor <;> nlinarith [t.2.1, t.2.2])
      source' := by simp
      target' := by simp only [Icc.coe_one, one_mul]; congr 1; ring }
  let γ' : Path (s_pt δ) (s_pt (-δ)) := γ.cast hs_pt_pos hs_pt_neg
  let R : Path (s_pt ρ) (s_pt (-ρ)) := s₃.trans (γ'.trans s₁)
  have hs1_ne : ∀ t, s₁ t ≠ φ z₀ := fun t h => by
    have heq := hinj (hmem_ball _ (by
      simp only [add_sub_cancel_left, norm_mul, norm_I, mul_one, hζ, norm_real, norm_eq_abs]
      rw [abs_lt]; constructor <;> nlinarith [t.2.1, t.2.2])) (mem_ball_self (by linarith)) h
    have hz : ((-δ + (t : ℝ) * (δ - ρ) : ℝ) : ℂ) * ζ * I = 0 := by linear_combination heq
    have hr0 : (-δ + (t : ℝ) * (δ - ρ) : ℝ) = 0 := by
      exact_mod_cast (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right I_ne_zero)).resolve_right hζ0
    nlinarith [t.2.2]
  have hs3_ne : ∀ t, s₃ t ≠ φ z₀ := fun t h => by
    have heq := hinj (hmem_ball _ (by
      simp only [add_sub_cancel_left, norm_mul, norm_I, mul_one, hζ, norm_real, norm_eq_abs]
      rw [abs_lt]; constructor <;> nlinarith [t.2.1, t.2.2])) (mem_ball_self (by linarith)) h
    have hz : ((ρ + (t : ℝ) * (δ - ρ) : ℝ) : ℂ) * ζ * I = 0 := by linear_combination heq
    have hr0 : (ρ + (t : ℝ) * (δ - ρ) : ℝ) = 0 := by
      exact_mod_cast (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right I_ne_zero)).resolve_right hζ0
    nlinarith [t.2.1]
  have hR_ne : ∀ t, R t ≠ φ z₀ := fun t => by
    rw [show R t = (s₃.trans (γ'.trans s₁)) t from rfl, Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht]; exact hs3_ne _
    · rw [dif_neg ht, Path.trans_apply]
      by_cases ht2 : 2 * (t : ℝ) - 1 ≤ 1 / 2
      · rw [dif_pos ht2]; exact hγ _
      · rw [dif_neg ht2]; exact hs1_ne _
  have hφ_tend_plus : Tendsto (fun η : ℝ => φ (z₀ + (η : ℂ) * ζ)) (𝓝[>] 0) (𝓝 (φ z₀)) := by
    have hc : ContinuousAt (fun η : ℝ => φ (z₀ + (η : ℂ) * ζ)) 0 :=
      ContinuousAt.comp (g := φ) (f := fun η : ℝ => z₀ + (η : ℂ) * ζ)
        (by simpa using (hana z₀ (mem_ball_self (by linarith))).continuousAt) (by fun_prop)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hφ_tend_minus : Tendsto (fun η : ℝ => φ (z₀ - (η : ℂ) * ζ)) (𝓝[>] 0) (𝓝 (φ z₀)) := by
    have hc : ContinuousAt (fun η : ℝ => φ (z₀ - (η : ℂ) * ζ)) 0 :=
      ContinuousAt.comp (g := φ) (f := fun η : ℝ => z₀ - (η : ℂ) * ζ)
        (by simpa using (hana z₀ (mem_ball_self (by linarith))).continuousAt) (by fun_prop)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hR_diff : Tendsto (fun η : ℝ =>
      (if h₁ : ∀ t, R t ≠ φ (z₀ + (η : ℂ) * ζ) then liftInc R (φ (z₀ + (η : ℂ) * ζ)) h₁ else 0) -
      (if h₂ : ∀ t, R t ≠ φ (z₀ - (η : ℂ) * ζ) then liftInc R (φ (z₀ - (η : ℂ) * ζ)) h₂ else 0))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((liftInc_continuous_in_w R hR_ne).comp hφ_tend_plus).sub
      ((liftInc_continuous_in_w R hR_ne).comp hφ_tend_minus)
  have hs2_eq (e : ℝ) (he : |e| ≤ ρ) (hene : e ≠ 0) :
      ∃ hw : ∀ t, s₂ t ≠ φ (z₀ + (e : ℂ) * ζ),
        liftInc s₂ (φ (z₀ + (e : ℂ) * ζ)) hw =
          liftInc (vertSeg 0 (-ρ) ρ) (e : ℂ) (fun t h => by
            have := congrArg Complex.re h; simp [vertSeg] at this; exact hene this.symm) +
          (Complex.log ((deriv φ z₀)⁻¹ * q (z₀ + (ρ : ℂ) * ζ * I, z₀ + (e : ℂ) * ζ)) -
           Complex.log ((deriv φ z₀)⁻¹ * q (z₀ + ((-ρ : ℝ) : ℂ) * ζ * I, z₀ + (e : ℂ) * ζ))) := by
    let u (t : UI) : ℂ := z₀ + ((-ρ + (t : ℝ) * (2 * ρ) : ℝ) : ℂ) * ζ * I
    let v : ℂ := z₀ + (e : ℂ) * ζ
    have hu_norm : ∀ t, ‖u t - z₀‖ ≤ ρ := fun t => by
      simp only [u, add_sub_cancel_left, norm_mul, norm_I, mul_one, hζ, norm_real, norm_eq_abs]
      rw [abs_le]; constructor <;> nlinarith [t.2.1, t.2.2]
    have hv_norm : ‖v - z₀‖ ≤ ρ := by simpa [v, hζ] using he
    have hne : ∀ t, s₂ t ≠ φ v := fun t h => by
      have heq := hinj (hmem_ball _ (lt_of_le_of_lt (hu_norm t) (by linarith)))
        (hmem_ball _ (lt_of_le_of_lt hv_norm (by linarith))) h
      have hmul : (u t - v) * ζ⁻¹ = 0 := by rw [sub_eq_zero.mpr heq, zero_mul]
      have hsimp : (u t - v) * ζ⁻¹ = (((-ρ + (t : ℝ) * (2 * ρ) : ℝ) : ℂ) * I - (e : ℂ)) := by
        dsimp only [u, v]; field_simp [hζ0]; ring
      rw [hsimp] at hmul
      have hre' := congrArg Complex.re hmul
      simp at hre'; exact hene hre'
    refine ⟨hne, ?_⟩
    have hvne : ∀ t, vertSeg 0 (-ρ) ρ t ≠ (e : ℂ) := fun t h => by
      have := congrArg Complex.re h; simp [vertSeg] at this; exact hene this.symm
    have hre_t : ∀ t, 0 < ((deriv φ z₀)⁻¹ * q (u t, v)).re := fun t => hq_re (u t) v (hu_norm t) hv_norm
    let L : C(UI, ℂ) :=
      ⟨fun t => expLift (vertSeg 0 (-ρ) ρ) (e : ℂ) hvne t +
          Complex.log ((deriv φ z₀)⁻¹ * q (u t, v)) + Complex.log (deriv φ z₀ * ζ),
        ((expLift (vertSeg 0 (-ρ) ρ) (e : ℂ) hvne).continuous.add
          (continuous_iff_continuousAt.mpr fun t =>
            ContinuousAt.comp (g := Complex.log)
              (f := fun s : UI => (deriv φ z₀)⁻¹ * q (u s, v))
              (continuousAt_clog (Or.inl (hre_t t)))
              (continuousAt_const.mul ((hq_cont.continuousAt
                ((isOpen_ball.prod isOpen_ball).mem_nhds
                  ⟨hmem_ball _ (lt_of_le_of_lt (hu_norm t) (by linarith)),
                   hmem_ball _ (lt_of_le_of_lt hv_norm (by linarith))⟩)).comp
                ((show ContinuousAt u t by fun_prop).prodMk continuousAt_const))))).add continuous_const⟩
    have hL : ∀ t, exp (L t) = s₂ t - φ v := fun t => by
      change exp (expLift (vertSeg 0 (-ρ) ρ) (e : ℂ) hvne t +
          Complex.log ((deriv φ z₀)⁻¹ * q (u t, v)) + Complex.log (deriv φ z₀ * ζ)) = φ (u t) - φ v
      rw [exp_add, exp_add, (expLift_spec (vertSeg 0 (-ρ) ρ) (e : ℂ) hvne).1 t,
        exp_log (fun h => by simpa [h] using hre_t t),
        exp_log (mul_ne_zero hderiv hζ0)]
      have hdiff_ne : u t - v ≠ 0 := sub_ne_zero.mpr fun h => by
        have hmul : (u t - v) * ζ⁻¹ = 0 := by rw [sub_eq_zero.mpr h, zero_mul]
        have hsimp : (u t - v) * ζ⁻¹ = (((-ρ + (t : ℝ) * (2 * ρ) : ℝ) : ℂ) * I - (e : ℂ)) := by
          dsimp only [u, v]; field_simp [hζ0]; ring
        rw [hsimp] at hmul
        have hre' := congrArg Complex.re hmul; simp at hre'; exact hene hre'
      have hqeq : q (u t, v) = (φ (u t) - φ v) / (u t - v) := if_neg (sub_ne_zero.mp hdiff_ne)
      have hv_eq : vertSeg 0 (-ρ) ρ t - (e : ℂ) = (u t - v) * ζ⁻¹ := by
        change (0 : ℂ) + (((-ρ + (t : ℝ) * (ρ - -ρ) : ℝ) : ℂ) * I) - (e : ℂ) = (u t - v) * ζ⁻¹
        dsimp only [u, v]
        field_simp [hζ0]; push_cast; ring
      rw [hqeq, hv_eq]; field_simp [hderiv, hζ0, hdiff_ne]
    rw [← liftInc_eq_of_lift s₂ hne L hL]
    have hu0 : u 0 = z₀ + ((-ρ : ℝ) : ℂ) * ζ * I := by simp [u]
    have hu1 : u 1 = z₀ + (ρ : ℂ) * ζ * I := by
      simp only [u, Icc.coe_one, one_mul]
      congr 1; push_cast; ring
    simp only [L, ContinuousMap.coe_mk, hu0, hu1, liftInc, v]; ring
  have hs2_diff : Tendsto (fun η : ℝ =>
      (if h₁ : ∀ t, s₂ t ≠ φ (z₀ + (η : ℂ) * ζ) then liftInc s₂ (φ (z₀ + (η : ℂ) * ζ)) h₁ else 0) -
      (if h₂ : ∀ t, s₂ t ≠ φ (z₀ - (η : ℂ) * ζ) then liftInc s₂ (φ (z₀ - (η : ℂ) * ζ)) h₂ else 0))
      (𝓝[>] 0) (𝓝 (-2 * π * I)) := by
    have hlog_c (a : ℝ) (ha : |a| ≤ ρ) :
        Tendsto (fun η : ℝ =>
          Complex.log ((deriv φ z₀)⁻¹ * q (z₀ + (a : ℂ) * ζ * I, z₀ + (η : ℂ) * ζ)) -
          Complex.log ((deriv φ z₀)⁻¹ * q (z₀ + (a : ℂ) * ζ * I, z₀ - (η : ℂ) * ζ)))
          (𝓝[>] 0) (𝓝 0) := by
      have ha_n : ‖(z₀ + (a : ℂ) * ζ * I) - z₀‖ ≤ ρ := by simpa [hζ] using ha
      have hre0 : 0 < ((deriv φ z₀)⁻¹ * q (z₀ + (a : ℂ) * ζ * I, z₀)).re :=
        hq_re _ z₀ ha_n (by simp [hρ.le])
      have hpair_mem : (z₀ + (a : ℂ) * ζ * I, z₀) ∈ ball z₀ (2 * δ) ×ˢ ball z₀ (2 * δ) :=
        ⟨hmem_ball _ (lt_of_le_of_lt ha_n (by linarith)), mem_ball_self (by linarith)⟩
      have hc_p1 : ContinuousAt (fun η : ℝ => (z₀ + (a : ℂ) * ζ * I, z₀ + (η : ℂ) * ζ)) 0 := by fun_prop
      have hc_p2 : ContinuousAt (fun η : ℝ => (z₀ + (a : ℂ) * ζ * I, z₀ - (η : ℂ) * ζ)) 0 := by fun_prop
      have hq_ca : ContinuousAt q (z₀ + (a : ℂ) * ζ * I, z₀) :=
        hq_cont.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hpair_mem)
      have hc1 : ContinuousAt (fun η : ℝ =>
          Complex.log ((deriv φ z₀)⁻¹ * q (z₀ + (a : ℂ) * ζ * I, z₀ + (η : ℂ) * ζ))) 0 :=
        ContinuousAt.comp (g := Complex.log)
          (f := fun η : ℝ => (deriv φ z₀)⁻¹ * q (z₀ + (a : ℂ) * ζ * I, z₀ + (η : ℂ) * ζ))
          (continuousAt_clog (Or.inl (by simpa using hre0)))
          (continuousAt_const.mul (ContinuousAt.comp (g := q)
            (f := fun η : ℝ => (z₀ + (a : ℂ) * ζ * I, z₀ + (η : ℂ) * ζ))
            (by simpa using hq_ca) hc_p1))
      have hc2 : ContinuousAt (fun η : ℝ =>
          Complex.log ((deriv φ z₀)⁻¹ * q (z₀ + (a : ℂ) * ζ * I, z₀ - (η : ℂ) * ζ))) 0 :=
        ContinuousAt.comp (g := Complex.log)
          (f := fun η : ℝ => (deriv φ z₀)⁻¹ * q (z₀ + (a : ℂ) * ζ * I, z₀ - (η : ℂ) * ζ))
          (continuousAt_clog (Or.inl (by simpa using hre0)))
          (continuousAt_const.mul (ContinuousAt.comp (g := q)
            (f := fun η : ℝ => (z₀ + (a : ℂ) * ζ * I, z₀ - (η : ℂ) * ζ))
            (by simpa using hq_ca) hc_p2))
      simpa using (hc1.tendsto.sub hc2.tendsto).mono_left nhdsWithin_le_nhds
    have hjump := liftInc_vertSeg_jump 0 (-ρ) ρ 0 (by linarith) (by linarith)
    have hcomb := (hjump.add (hlog_c ρ (by simp [abs_of_pos hρ]))).sub
      (hlog_c (-ρ) (by simp [abs_of_pos hρ]))
    simp only [add_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with η ⟨hη0, hηρ⟩
    obtain ⟨hw1, heq1⟩ := hs2_eq η (by rw [abs_of_pos hη0]; exact hηρ.le) hη0.ne'
    obtain ⟨hw2, heq2⟩ := hs2_eq (-η) (by rw [abs_neg, abs_of_pos hη0]; exact hηρ.le) (neg_ne_zero.mpr hη0.ne')
    have hsub_pt : φ (z₀ - (η : ℂ) * ζ) = φ (z₀ + ((-η : ℝ) : ℂ) * ζ) := by push_cast; ring_nf
    simp only [hsub_pt] at *
    rw [dif_pos hw1, dif_pos hw2, heq1, heq2]
    have hv1 : ((0 + η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = (η : ℂ) := by simp
    have hv2 : ((0 - η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = ((-η : ℝ) : ℂ) := by simp
    have hv1_ne : ∀ t, vertSeg 0 (-ρ) ρ t ≠ ((0 + η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := by
      rw [hv1]; exact fun t h => by have := congrArg Complex.re h; simp [vertSeg] at this; exact hη0.ne' this.symm
    have hv2_ne : ∀ t, vertSeg 0 (-ρ) ρ t ≠ ((0 - η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := by
      rw [hv2]; exact fun t h => by have := congrArg Complex.re h; simp [vertSeg] at this; exact hη0.ne' this
    rw [dif_pos hv1_ne, dif_pos hv2_ne]
    simp only [hv1, hv2, show z₀ - (η : ℂ) * ζ = z₀ + ((-η : ℝ) : ℂ) * ζ by push_cast; ring]; ring
  have htot := hs2_diff.add hR_diff
  simp only [add_zero] at htot
  have hball_mem := htot.eventually (ball_mem_nhds _ pi_pos)
  have hR_ok : ∀ᶠ η : ℝ in 𝓝[>] 0,
      (∀ t, R t ≠ φ (z₀ + (η : ℂ) * ζ)) ∧ (∀ t, R t ≠ φ (z₀ - (η : ℂ) * ζ)) := by
    have hcomp := (isCompact_range R.continuous).isClosed.isOpen_compl
    have hm : φ z₀ ∈ (range R)ᶜ := by rintro ⟨t, ht⟩; exact hR_ne t ht
    exact ((hφ_tend_plus.eventually (hcomp.mem_nhds hm)).and
      (hφ_tend_minus.eventually (hcomp.mem_nhds hm))).mono fun η ⟨h1, h2⟩ =>
      ⟨fun t ht => h1 ⟨t, ht⟩, fun t ht => h2 ⟨t, ht⟩⟩
  obtain ⟨η, ⟨hη0, hηρ⟩, hdist, hR1, hR2⟩ :=
    Eventually.exists (Eventually.and (show ∀ᶠ η in 𝓝[>] 0, η ∈ Ioo 0 ρ from Ioo_mem_nhdsGT hρ)
      (hball_mem.and hR_ok))
  obtain ⟨hs2_1, _⟩ := hs2_eq η (by rw [abs_of_pos hη0]; exact hηρ.le) hη0.ne'
  obtain ⟨hs2_2, _⟩ := hs2_eq (-η) (by rw [abs_neg, abs_of_pos hη0]; exact hηρ.le) (neg_ne_zero.mpr hη0.ne')
  have hs2_2' : ∀ t, s₂ t ≠ φ (z₀ - (η : ℂ) * ζ) := fun t => by
    simpa [show z₀ - (η : ℂ) * ζ = z₀ + ((-η : ℝ) : ℂ) * ζ by push_cast; ring] using hs2_2 t
  have hwind_eq (w : ℂ) (hs2w : ∀ t, s₂ t ≠ w) (hRw : ∀ t, R t ≠ w) :
      (wind (s.trans γ) w : ℂ) * (2 * π * I) = liftInc s₂ w hs2w + liftInc R w hRw := by
    have hs3w : ∀ t, s₃ t ≠ w := fun t => by
      have h : R ⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ = s₃ t := by
        change (s₃.trans (γ'.trans s₁)) ⟨(t : ℝ) / 2, _⟩ = s₃ t
        rw [Path.trans_apply, dif_pos (show (t : ℝ) / 2 ≤ 1 / 2 by linarith [t.2.2])]
        exact congrArg s₃ (Subtype.ext (by change 2 * ((t : ℝ) / 2) = (t : ℝ); ring))
      exact h ▸ hRw _
    have hγs1w : ∀ t, (γ'.trans s₁) t ≠ w := fun t => by
      have h : R ⟨1 / 2 + (t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ = (γ'.trans s₁) t := by
        change (s₃.trans (γ'.trans s₁)) ⟨1 / 2 + (t : ℝ) / 2, _⟩ = (γ'.trans s₁) t
        by_cases ht0 : (t : ℝ) = 0
        · rw [Path.trans_apply, dif_pos (by linarith : 1 / 2 + (t : ℝ) / 2 ≤ 1 / 2)]
          rw [show (⟨2 * (1 / 2 + (t : ℝ) / 2), _⟩ : UI) = 1 from
            Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) = 1; linarith),
            s₃.target, show t = 0 from Subtype.ext ht0, (γ'.trans s₁).source]
        · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          rw [Path.trans_apply, dif_neg (show ¬ (1 / 2 + (t : ℝ) / 2 ≤ 1 / 2) by linarith)]
          exact congrArg (γ'.trans s₁) (Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) - 1 = (t : ℝ); ring))
      exact h ▸ hRw _
    have hγ'w : ∀ t, γ' t ≠ w := fun t => by
      have h : (γ'.trans s₁) ⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ = γ' t := by
        rw [Path.trans_apply, dif_pos (show (t : ℝ) / 2 ≤ 1 / 2 by linarith [t.2.2])]
        exact congrArg γ' (Subtype.ext (by change 2 * ((t : ℝ) / 2) = (t : ℝ); ring))
      exact h ▸ hγs1w _
    have hs1w : ∀ t, s₁ t ≠ w := fun t => by
      have h : (γ'.trans s₁) ⟨1 / 2 + (t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ = s₁ t := by
        by_cases ht0 : (t : ℝ) = 0
        · rw [Path.trans_apply, dif_pos (by linarith : 1 / 2 + (t : ℝ) / 2 ≤ 1 / 2)]
          rw [show (⟨2 * (1 / 2 + (t : ℝ) / 2), _⟩ : UI) = 1 from
            Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) = 1; linarith),
            γ'.target, show t = 0 from Subtype.ext ht0, s₁.source]
        · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          rw [Path.trans_apply, dif_neg (show ¬ (1 / 2 + (t : ℝ) / 2 ≤ 1 / 2) by linarith)]
          exact congrArg s₁ (Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) - 1 = (t : ℝ); ring))
      exact h ▸ hγs1w _
    have hRsplit : liftInc R w hRw = liftInc s₃ w hs3w + (liftInc γ' w hγ'w + liftInc s₁ w hs1w) := by
      rw [liftInc_trans s₃ (γ'.trans s₁) hs3w hγs1w, liftInc_trans γ' s₁ hγ'w hs1w]
    have hsw : ∀ t, s t ≠ w := fun t => by
      let r : ℝ := -δ + (t : ℝ) * (2 * δ)
      rw [hs]
      by_cases h1 : r ≤ -ρ
      · let u : UI := ⟨(r + δ) / (δ - ρ), ⟨div_nonneg (by dsimp [r]; nlinarith [t.2.1]) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩⟩
        have : s₁ u = φ (z₀ + (r : ℂ) * ζ * I) := by
          show s_pt (-δ + ((r + δ) / (δ - ρ)) * (δ - ρ)) = _
          have hr : -δ + (r + δ) / (δ - ρ) * (δ - ρ) = r := by field_simp [show δ - ρ ≠ 0 by linarith]; ring
          simp only [s_pt, hr]
        exact this ▸ hs1w u
      · by_cases h2 : r ≤ ρ
        · let u : UI := ⟨(r + ρ) / (2 * ρ), ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩⟩
          have : s₂ u = φ (z₀ + (r : ℂ) * ζ * I) := by
            show s_pt (-ρ + ((r + ρ) / (2 * ρ)) * (2 * ρ)) = _
            have hr : -ρ + (r + ρ) / (2 * ρ) * (2 * ρ) = r := by field_simp [show 2 * ρ ≠ 0 by linarith]; ring
            simp only [s_pt, hr]
          exact this ▸ hs2w u
        · let u : UI := ⟨(r - ρ) / (δ - ρ), ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by dsimp [r]; nlinarith [t.2.2])⟩⟩
          have : s₃ u = φ (z₀ + (r : ℂ) * ζ * I) := by
            show s_pt (ρ + ((r - ρ) / (δ - ρ)) * (δ - ρ)) = _
            have hr : ρ + (r - ρ) / (δ - ρ) * (δ - ρ) = r := by field_simp [show δ - ρ ≠ 0 by linarith]; ring
            simp only [s_pt, hr]
          exact this ▸ hs3w u
    have hs_eq : liftInc s w hsw = liftInc s₁ w hs1w + (liftInc s₂ w hs2w + liftInc s₃ w hs3w) := by
      have hsc_eq : ∀ t, (s.cast hs_pt_neg hs_pt_pos) t = s_pt (-δ + (t : ℝ) * (2 * δ)) := fun t => by
        change s t = _; rw [hs]
      have hrep := liftInc_split3 (s.cast hs_pt_neg hs_pt_pos) s₁ s₂ s₃ hρ hρ_lt s_pt hsc_eq
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hs1w hs2w hs3w hsw
      exact (liftInc_cast s hs_pt_neg hs_pt_pos hsw).symm.trans hrep
    rw [wind_trans_path s γ hsw hγ'w, hs_eq, hRsplit, ← liftInc_cast γ hs_pt_pos hs_pt_neg hγ'w]; ring
  have h1 := hwind_eq _ hs2_1 hR1
  have h2 := hwind_eq _ hs2_2' hR2
  refine ⟨η, ⟨hη0, hηρ.trans hρ_lt⟩, ?_⟩
  rw [dif_pos hs2_1, dif_pos hs2_2', dif_pos hR1, dif_pos hR2] at hdist
  set k₁ : ℤ := wind (s.trans γ) (φ (z₀ + (η : ℂ) * ζ))
  set k₂ : ℤ := wind (s.trans γ) (φ (z₀ - (η : ℂ) * ζ))
  set A₁ : ℂ := liftInc s₂ (φ (z₀ + (η : ℂ) * ζ)) hs2_1
  set A₂ : ℂ := liftInc s₂ (φ (z₀ - (η : ℂ) * ζ)) hs2_2'
  set B₁ : ℂ := liftInc R (φ (z₀ + (η : ℂ) * ζ)) hR1
  set B₂ : ℂ := liftInc R (φ (z₀ - (η : ℂ) * ζ)) hR2
  have h1' : (k₁ : ℂ) * (2 * π * I) = A₁ + B₁ := h1
  have h2' : (k₂ : ℂ) * (2 * π * I) = A₂ + B₂ := h2
  have hdist' : dist ((A₁ - A₂) + (B₁ - B₂)) (-2 * π * I) < π := hdist
  have hdiff : ((k₁ - k₂ : ℤ) : ℂ) * (2 * π * I) = (A₁ - A₂) + (B₁ - B₂) := by
    rw [Int.cast_sub, sub_mul, h1', h2']; ring
  rw [← hdiff, dist_eq] at hdist'
  set k : ℤ := k₁ - k₂
  have hnorm : |(k + 1 : ℝ)| * (2 * π) < π := by
    have heq : (k : ℂ) * (2 * π * I) - (-2 * π * I) =
        ((k + 1 : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) * I := by push_cast; ring
    rw [heq, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real,
      norm_eq_abs, norm_of_nonneg (by positivity)] at hdist'
    exact hdist'
  have habs : |(k + 1 : ℝ)| < 1 / 2 := by nlinarith [pi_pos]
  have hk1 : -1 < k + 1 := by exact_mod_cast (by linarith [(abs_lt.mp habs).1] : (-1 : ℝ) < (k + 1 : ℝ))
  have hk2 : k + 1 < 1 := by exact_mod_cast (by linarith [(abs_lt.mp habs).2] : (k + 1 : ℝ) < 1)
  omega
def segPath (p q : ℂ) : Path p q where
  toFun t := ((1 - (t : ℝ) : ℝ) : ℂ) * p + ((t : ℝ) : ℂ) * q
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp
lemma segPath_re (p q : ℂ) (t : UI) :
    (segPath p q t).re = (1 - (t : ℝ)) * p.re + (t : ℝ) * q.re := by
  simp [segPath]
lemma segPath_im (p q : ℂ) (t : UI) :
    (segPath p q t).im = (1 - (t : ℝ)) * p.im + (t : ℝ) * q.im := by
  simp [segPath]
lemma segPath_re_eq_of_eq {p q : ℂ} (h : p.re = q.re) (t : UI) :
    (segPath p q t).re = p.re := by
  rw [segPath_re, h]; ring
lemma segPath_im_eq_of_eq {p q : ℂ} (h : p.im = q.im) (t : UI) :
    (segPath p q t).im = p.im := by
  rw [segPath_im, h]; ring
lemma segPath_im_mem_Icc {p q : ℂ} (h : p.im ≤ q.im) (t : UI) :
    (segPath p q t).im ∈ Icc p.im q.im := by
  rw [segPath_im]
  exact ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
lemma segPath_re_mem_Icc {p q : ℂ} (h : p.re ≤ q.re) (t : UI) :
    (segPath p q t).re ∈ Icc p.re q.re := by
  rw [segPath_re]
  exact ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
lemma liftInc_symm {x y : ℂ} (γ : Path x y) {w : ℂ} (hw : ∀ t, γ t ≠ w) :
    liftInc γ.symm w (fun t => hw (uiS t)) = -liftInc γ w hw := by
  let L : C(UI, ℂ) := ⟨fun t => expLift γ w hw (uiS t),
    (expLift γ w hw).continuous.comp unitInterval.continuous_symm⟩
  have hL : ∀ t, exp (L t) = γ.symm t - w := fun t => by
    change exp (expLift γ w hw (uiS t)) = γ (uiS t) - w
    exact (expLift_spec γ w hw).1 (uiS t)
  have hsymm_w : ∀ t, γ.symm t ≠ w := fun t => hw (uiS t)
  rw [← liftInc_eq_of_lift γ.symm hsymm_w L hL]
  change expLift γ w hw (uiS 1) - expLift γ w hw (uiS 0) =
    -(expLift γ w hw 1 - expLift γ w hw 0)
  simp only [unitInterval.symm_one, unitInterval.symm_zero]; ring
def reflectH (z : ℂ) : ℂ := -starRingEnd ℂ z
@[simp] lemma reflectH_re (z : ℂ) : (reflectH z).re = -z.re := by simp [reflectH]
@[simp] lemma reflectH_im (z : ℂ) : (reflectH z).im = z.im := by simp [reflectH]
@[simp] lemma reflectH_invol (z : ℂ) : reflectH (reflectH z) = z := by
  apply Complex.ext <;> simp
lemma reflectH_continuous : Continuous reflectH := by unfold reflectH; fun_prop
lemma reflectH_injective : Injective reflectH :=
  Involutive.injective reflectH_invol
noncomputable def reflectPath {a b y₁ y₂ : ℝ}
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I)) :
    Path (((-b : ℝ) : ℂ) + (y₂ : ℂ) * I) (((-a : ℝ) : ℂ) + (y₁ : ℂ) * I) where
  toFun t := reflectH (σ (uiS t))
  continuous_toFun := reflectH_continuous.comp (σ.continuous.comp unitInterval.continuous_symm)
  source' := by apply Complex.ext <;> simp [σ.target]
  target' := by apply Complex.ext <;> simp [σ.source]
lemma liftInc_reflect {x y : ℂ} (γ : Path x y) {w : ℂ} (hw : ∀ t, γ t ≠ w) :
    liftInc (γ.map reflectH_continuous) (reflectH w)
      (fun t h => hw t (reflectH_injective h)) =
      starRingEnd ℂ (liftInc γ w hw) := by
  let L : C(UI, ℂ) := ⟨fun t => starRingEnd ℂ (expLift γ w hw t) + (π : ℂ) * I,
    (Complex.continuous_conj.comp (expLift γ w hw).continuous).add continuous_const⟩
  have hL : ∀ t, exp (L t) = (γ.map reflectH_continuous) t - reflectH w := fun t => by
    change exp (starRingEnd ℂ (expLift γ w hw t) + (π : ℂ) * I) =
      reflectH (γ t) - reflectH w
    rw [exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one, exp_conj,
      (expLift_spec γ w hw).1 t]
    simp [reflectH]; ring
  rw [← liftInc_eq_of_lift (γ.map reflectH_continuous) _ L hL]
  change (starRingEnd ℂ (expLift γ w hw 1) + (π : ℂ) * I) -
    (starRingEnd ℂ (expLift γ w hw 0) + (π : ℂ) * I) =
    starRingEnd ℂ (expLift γ w hw 1 - expLift γ w hw 0)
  rw [map_sub]; ring
lemma wind_spec_liftInc {x : ℂ} (γ : Path x x) {w : ℂ} (hw : ∀ t, γ t ≠ w) :
    liftInc γ w hw = (wind γ w : ℂ) * (2 * π * I) :=
  wind_spec γ hw (expLift γ w hw) (expLift_spec γ w hw).1
lemma wind_reflect_symm {x : ℂ} (γ : Path x x) {w : ℂ} (hw : ∀ t, γ t ≠ w) :
    wind ((γ.map reflectH_continuous).symm) (reflectH w) = wind γ w := by
  have hw1 : ∀ t, (γ.map reflectH_continuous) t ≠ reflectH w := fun t h => hw t (reflectH_injective h)
  have hw2 : ∀ t, (γ.map reflectH_continuous).symm t ≠ reflectH w := fun t => hw1 (uiS t)
  have hinc : liftInc ((γ.map reflectH_continuous).symm) (reflectH w) hw2 = liftInc γ w hw := by
    rw [liftInc_symm (γ.map reflectH_continuous) hw1, liftInc_reflect γ hw,
      wind_spec_liftInc γ hw]
    simp only [map_mul, map_ofNat, map_intCast, conj_ofReal, conj_I]; ring
  have h1 := wind_spec_liftInc ((γ.map reflectH_continuous).symm) hw2
  rw [hinc, wind_spec_liftInc γ hw] at h1
  have h2π : (2 * π * I : ℂ) ≠ 0 := by
    simp [pi_ne_zero, I_ne_zero]
  exact_mod_cast mul_right_cancel₀ h2π h1.symm
noncomputable def closeTop {a b M y₁ y₂ : ℝ}
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I)) :
    Path ((a : ℂ) + (y₁ : ℂ) * I) ((a : ℂ) + (y₁ : ℂ) * I) :=
  σ.trans ((segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I)).trans
    ((segPath ((b : ℂ) + (M : ℂ) * I) ((a : ℂ) + (M : ℂ) * I)).trans
      (segPath ((a : ℂ) + (M : ℂ) * I) ((a : ℂ) + (y₁ : ℂ) * I))))
lemma segPath_map_reflectH (u v : ℂ) :
    (segPath u v).map reflectH_continuous = segPath (reflectH u) (reflectH v) := by
  ext t; change reflectH (((1 - (t : ℝ) : ℝ) : ℂ) * u + ((t : ℝ) : ℂ) * v) =
    ((1 - (t : ℝ) : ℝ) : ℂ) * reflectH u + ((t : ℝ) : ℂ) * reflectH v
  apply Complex.ext <;> simp [reflectH] <;> ring
lemma segPath_symm_eq (u v : ℂ) : (segPath u v).symm = segPath v u := by
  ext t; apply Complex.ext <;> simp [segPath, uiS] <;> ring
lemma wind_closeTop_reflectPath {a b M y₁ y₂ : ℝ}
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    {w : ℂ} (hw : ∀ t, closeTop (M := M) σ t ≠ w) :
    wind (closeTop (M := M) (reflectPath σ)) (reflectH w) = wind (closeTop (M := M) σ) w := by
  let p₁ : ℂ := (a : ℂ) + (y₁ : ℂ) * I
  let p₂ : ℂ := (b : ℂ) + (y₂ : ℂ) * I
  let p₃ : ℂ := (b : ℂ) + (M : ℂ) * I
  let p₄ : ℂ := (a : ℂ) + (M : ℂ) * I
  have hmem_seg1 : ∀ t, ∃ u, closeTop (M := M) σ u = σ t := fun t =>
    ⟨⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩, by
      unfold closeTop; rw [Path.trans_apply, dif_pos (by linarith [t.2.2])]
      exact congrArg σ (Subtype.ext (by change 2 * ((t : ℝ) / 2) = (t : ℝ); ring))⟩
  have hmem_rest : ∀ t, ∃ u, closeTop (M := M) σ u =
      ((segPath p₂ p₃).trans ((segPath p₃ p₄).trans (segPath p₄ p₁))) t := fun t =>
    ⟨⟨1 / 2 + (t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩, by
      unfold closeTop
      by_cases ht0 : (t : ℝ) = 0
      · rw [Path.trans_apply, dif_pos (by linarith)]
        rw [show (⟨2 * (1 / 2 + (t : ℝ) / 2), _⟩ : UI) = 1 from
          Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) = 1; linarith),
          σ.target, show t = 0 from Subtype.ext ht0, Path.source]
      · rw [Path.trans_apply, dif_neg (by linarith [lt_of_le_of_ne t.2.1 (Ne.symm ht0)])]
        exact congrArg _ (Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) - 1 = (t : ℝ); ring))⟩
  have h1w : ∀ t, σ t ≠ w := fun t h => by obtain ⟨u, hu⟩ := hmem_seg1 t; exact hw u (hu.trans h)
  have h234w : ∀ t, ((segPath p₂ p₃).trans ((segPath p₃ p₄).trans (segPath p₄ p₁))) t ≠ w :=
    fun t h => by obtain ⟨u, hu⟩ := hmem_rest t; exact hw u (hu.trans h)
  have hsplit_ne {x y z : ℂ} (α : Path x y) (β : Path y z) (h : ∀ t, (α.trans β) t ≠ w) :
      (∀ t, α t ≠ w) ∧ (∀ t, β t ≠ w) := by
    refine ⟨fun t ht => h ⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ ?_,
      fun t ht => h ⟨1 / 2 + (t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ ?_⟩
    · rw [Path.trans_apply, dif_pos (by linarith [t.2.2])]
      exact (congrArg α (Subtype.ext (by change 2 * ((t : ℝ) / 2) = (t : ℝ); ring))).trans ht
    · by_cases ht0 : (t : ℝ) = 0
      · rw [Path.trans_apply, dif_pos (by linarith),
          show (⟨2 * (1 / 2 + (t : ℝ) / 2), _⟩ : UI) = 1 from
            Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) = 1; linarith),
          α.target]; simpa [show t = 0 from Subtype.ext ht0, β.source] using ht
      · rw [Path.trans_apply, dif_neg (by linarith [lt_of_le_of_ne t.2.1 (Ne.symm ht0)])]
        exact (congrArg β (Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) - 1 = (t : ℝ); ring))).trans ht
  have ⟨he2, he34⟩ := hsplit_ne _ _ h234w
  have ⟨he3, he4⟩ := hsplit_ne _ _ he34
  have hr_ne {x y : ℂ} (α : Path x y) (h : ∀ t, α t ≠ w) :
      ∀ t, (α.map reflectH_continuous).symm t ≠ reflectH w :=
    fun t ht => h (uiS t) (reflectH_injective ht)
  have hflip {x y : ℂ} (α : Path x y) (h : ∀ t, α t ≠ w) :
      liftInc (α.map reflectH_continuous).symm (reflectH w) (hr_ne α h) = -starRingEnd ℂ (liftInc α w h) := by
    rw [liftInc_symm (α.map reflectH_continuous) (fun t ht => h t (reflectH_injective ht)),
      liftInc_reflect α h]
  have hseg_r {u v : ℂ} (huv : ∀ t, segPath u v t ≠ w) :
      ∀ t, segPath (reflectH v) (reflectH u) t ≠ reflectH w := fun t => by
    rw [← segPath_symm_eq, ← segPath_map_reflectH]; exact hr_ne (segPath u v) huv t
  have hflip_seg {u v : ℂ} (huv : ∀ t, segPath u v t ≠ w) :
      liftInc (segPath (reflectH v) (reflectH u)) (reflectH w) (hseg_r huv) =
      -starRingEnd ℂ (liftInc (segPath u v) w huv) := by
    have heq_p : ((segPath u v).map reflectH_continuous).symm = segPath (reflectH v) (reflectH u) := by
      rw [segPath_map_reflectH, segPath_symm_eq]
    have hL : ∀ t, segPath (reflectH v) (reflectH u) t ≠ reflectH w := hseg_r huv
    rw [← hflip (segPath u v) huv]
    have hcongr : ∀ {a₁ b₁ a₂ b₂ : ℂ} (γ₁ : Path a₁ b₁) (γ₂ : Path a₂ b₂)
        (ha : a₁ = a₂) (hb : b₁ = b₂) (h1 : ∀ t, γ₁ t ≠ reflectH w) (h2 : ∀ t, γ₂ t ≠ reflectH w),
        (∀ t, γ₁ t = γ₂ t) → liftInc γ₁ (reflectH w) h1 = liftInc γ₂ (reflectH w) h2 := by
      intro a₁ b₁ a₂ b₂ γ₁ γ₂ ha hb h1 h2 hfun
      subst ha; subst hb; congr 1; ext t; exact hfun t
    exact hcongr _ _ (by simp)
      (by simp) _ _
      (fun t => by rw [heq_p])
  let f1 := segPath (reflectH p₁) (reflectH p₄)
  let f2 := segPath (reflectH p₄) (reflectH p₃)
  let f3 := segPath (reflectH p₃) (reflectH p₂)
  have hf1 : ∀ t, f1 t ≠ reflectH w := hseg_r he4
  have hf2 : ∀ t, f2 t ≠ reflectH w := hseg_r he3
  have hf3 : ∀ t, f3 t ≠ reflectH w := hseg_r he2
  have hf23 : ∀ t, (f2.trans f3) t ≠ reflectH w := fun t => by
    rw [Path.trans_apply]; split_ifs <;> [exact hf2 _; exact hf3 _]
  have hf123 : ∀ t, (f1.trans (f2.trans f3)) t ≠ reflectH w := fun t => by
    rw [Path.trans_apply]; split_ifs <;> [exact hf1 _; exact hf23 _]
  have hS_ne : ∀ t, reflectPath σ t ≠ reflectH w := hr_ne σ h1w
  have hrp₁ : reflectH p₁ = ((-a : ℝ) : ℂ) + (y₁ : ℂ) * I := by apply Complex.ext <;> simp [p₁]
  have hrp₂ : reflectH p₂ = ((-b : ℝ) : ℂ) + (y₂ : ℂ) * I := by apply Complex.ext <;> simp [p₂]
  have hrp₃ : reflectH p₃ = ((-b : ℝ) : ℂ) + (M : ℂ) * I := by apply Complex.ext <;> simp [p₃]
  have hrp₄ : reflectH p₄ = ((-a : ℝ) : ℂ) + (M : ℂ) * I := by apply Complex.ext <;> simp [p₄]
  let f1' := segPath (((-a : ℝ) : ℂ) + (y₁ : ℂ) * I) (((-a : ℝ) : ℂ) + (M : ℂ) * I)
  let f2' := segPath (((-a : ℝ) : ℂ) + (M : ℂ) * I) (((-b : ℝ) : ℂ) + (M : ℂ) * I)
  let f3' := segPath (((-b : ℝ) : ℂ) + (M : ℂ) * I) (((-b : ℝ) : ℂ) + (y₂ : ℂ) * I)
  have hf1' : ∀ t, f1' t ≠ reflectH w := fun t => by
    have : f1' t = f1 t := by dsimp [f1', f1]; rw [hrp₁, hrp₄]
    rw [this]; exact hf1 t
  have hf2' : ∀ t, f2' t ≠ reflectH w := fun t => by
    have : f2' t = f2 t := by dsimp [f2', f2]; rw [hrp₄, hrp₃]
    rw [this]; exact hf2 t
  have hf3' : ∀ t, f3' t ≠ reflectH w := fun t => by
    have : f3' t = f3 t := by dsimp [f3', f3]; rw [hrp₃, hrp₂]
    rw [this]; exact hf3 t
  have hf23' : ∀ t, (f2'.trans f3') t ≠ reflectH w := fun t => by
    rw [Path.trans_apply]; split_ifs <;> [exact hf2' _; exact hf3' _]
  have hf123' : ∀ t, (f1'.trans (f2'.trans f3')) t ≠ reflectH w := fun t => by
    rw [Path.trans_apply]; split_ifs <;> [exact hf1' _; exact hf23' _]
  have h_eq_L : ∀ t, closeTop (M := M) (reflectPath σ) t ≠ reflectH w := fun t => by
    change ((reflectPath σ).trans (f1'.trans (f2'.trans f3'))) t ≠ reflectH w
    rw [Path.trans_apply]; split_ifs <;> [exact hS_ne _; exact hf123' _]
  have hlift_seg_cast {u₁ v₁ u₂ v₂ : ℂ} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (h1 : ∀ t, segPath u₁ v₁ t ≠ reflectH w) (h2 : ∀ t, segPath u₂ v₂ t ≠ reflectH w) :
      liftInc (segPath u₁ v₁) (reflectH w) h1 = liftInc (segPath u₂ v₂) (reflectH w) h2 := by
    subst hu; subst hv; rfl
  have hinc_ct : liftInc (closeTop (M := M) (reflectPath σ)) (reflectH w) h_eq_L =
      -starRingEnd ℂ (liftInc (closeTop (M := M) σ) w hw) := by
    have hL : liftInc (closeTop (M := M) (reflectPath σ)) (reflectH w) h_eq_L =
        liftInc (reflectPath σ) (reflectH w) hS_ne +
        (liftInc f1 (reflectH w) hf1 + (liftInc f2 (reflectH w) hf2 + liftInc f3 (reflectH w) hf3)) := by
      have h1 := liftInc_trans (reflectPath σ) (f1'.trans (f2'.trans f3')) hS_ne hf123'
      have h2 := liftInc_trans f1' (f2'.trans f3') hf1' hf23'
      have h3 := liftInc_trans f2' f3' hf2' hf3'
      change liftInc ((reflectPath σ).trans (f1'.trans (f2'.trans f3'))) (reflectH w) h_eq_L = _
      rw [h1, h2, h3, hlift_seg_cast hrp₁.symm hrp₄.symm hf1' hf1,
        hlift_seg_cast hrp₄.symm hrp₃.symm hf2' hf2, hlift_seg_cast hrp₃.symm hrp₂.symm hf3' hf3]
    have hR : liftInc (closeTop (M := M) σ) w hw =
        liftInc σ w h1w + (liftInc (segPath p₂ p₃) w he2 + (liftInc (segPath p₃ p₄) w he3 + liftInc (segPath p₄ p₁) w he4)) := by
      have h1 := liftInc_trans σ ((segPath p₂ p₃).trans ((segPath p₃ p₄).trans (segPath p₄ p₁))) h1w h234w
      have h2 := liftInc_trans (segPath p₂ p₃) ((segPath p₃ p₄).trans (segPath p₄ p₁)) he2 he34
      have h3 := liftInc_trans (segPath p₃ p₄) (segPath p₄ p₁) he3 he4
      exact h1.trans (congrArg _ (h2.trans (congrArg _ h3)))
    rw [hL, hR, show liftInc (reflectPath σ) (reflectH w) hS_ne = -starRingEnd ℂ (liftInc σ w h1w) from hflip σ h1w,
      hflip_seg he4, hflip_seg he3, hflip_seg he2]
    simp only [map_add]; ring
  have h1 := wind_spec_liftInc (closeTop (M := M) (reflectPath σ)) h_eq_L
  have h2 := wind_spec_liftInc (closeTop (M := M) σ) hw
  rw [hinc_ct, h2] at h1
  have hneg : -starRingEnd ℂ ((wind (closeTop (M := M) σ) w : ℂ) * (2 * π * I)) =
      (wind (closeTop (M := M) σ) w : ℂ) * (2 * π * I) := by
    simp only [map_mul, map_ofNat, map_intCast, conj_ofReal, conj_I]; ring
  rw [hneg] at h1
  have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
  exact_mod_cast mul_right_cancel₀ h2π h1.symm
lemma closeTop_range_subset {a b M y₁ y₂ : ℝ}
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I)) :
    ∀ t, closeTop (M := M) σ t ∈
      range σ ∪
      range (segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I)) ∪
      range (segPath ((b : ℂ) + (M : ℂ) * I) ((a : ℂ) + (M : ℂ) * I)) ∪
      range (segPath ((a : ℂ) + (M : ℂ) * I) ((a : ℂ) + (y₁ : ℂ) * I)) := by
  intro t
  unfold closeTop
  rw [Path.trans_apply]
  by_cases h1 : (t : ℝ) ≤ 1 / 2
  · rw [dif_pos h1]; left; left; left; exact ⟨_, rfl⟩
  · rw [dif_neg h1, Path.trans_apply]
    by_cases h2 : 2 * (t : ℝ) - 1 ≤ 1 / 2
    · rw [dif_pos h2]; left; left; right; exact ⟨_, rfl⟩
    · rw [dif_neg h2, Path.trans_apply]
      by_cases h3 : 2 * (2 * (t : ℝ) - 1) - 1 ≤ 1 / 2
      · rw [dif_pos h3]; left; right; exact ⟨_, rfl⟩
      · rw [dif_neg h3]; right; exact ⟨_, rfl⟩
lemma wind_closeTop_eq_zero_of_re_lt {a b M y₁ y₂ : ℝ} (hab : a ≤ b)
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    (hre : ∀ t, a ≤ (σ t).re) {w : ℂ} (hw : w.re < a) :
    wind (closeTop (M := M) σ) w = 0 := by
  refine wind_eq_zero_of_re_pos_mul _ one_ne_zero fun t => ?_
  simp only [one_mul, sub_re, sub_pos]
  rcases closeTop_range_subset (M := M) σ t with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
  · rw [← hs]; exact lt_of_lt_of_le hw (hre s)
  · rw [← hs, segPath_re_eq_of_eq (by simp)]; simp; linarith
  · rw [← hs]; have := segPath_re_mem_Icc (p := (a : ℂ) + (M : ℂ) * I)
      (q := (b : ℂ) + (M : ℂ) * I) (by simp [hab]) (uiS s)
    simp only [segPath_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero] at this ⊢
    change w.re < (1 - (s : ℝ)) * b + (s : ℝ) * a
    nlinarith [s.2.1, s.2.2]
  · rw [← hs, segPath_re_eq_of_eq (by simp)]; simp; linarith
lemma wind_closeTop_eq_zero_of_re_gt {a b M y₁ y₂ : ℝ} (hab : a ≤ b)
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    (hre : ∀ t, (σ t).re ≤ b) {w : ℂ} (hw : b < w.re) :
    wind (closeTop (M := M) σ) w = 0 := by
  refine wind_eq_zero_of_re_pos_mul _ (neg_ne_zero.mpr one_ne_zero) fun t => ?_
  simp only [neg_mul, one_mul, neg_re, sub_re, neg_sub, sub_pos]
  rcases closeTop_range_subset (M := M) σ t with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
  · rw [← hs]; exact lt_of_le_of_lt (hre s) hw
  · rw [← hs, segPath_re_eq_of_eq (by simp)]; simp; linarith
  · rw [← hs]
    simp only [segPath_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero]
    nlinarith [s.2.1, s.2.2]
  · rw [← hs, segPath_re_eq_of_eq (by simp)]; simp; linarith
lemma wind_closeTop_eq_zero_of_im_gt {a b M y₁ y₂ : ℝ}
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    (hy₁ : y₁ ≤ M) (hy₂ : y₂ ≤ M) (him : ∀ t, (σ t).im ≤ M) {w : ℂ} (hw : M < w.im) :
    wind (closeTop (M := M) σ) w = 0 := by
  refine wind_eq_zero_of_re_pos_mul _ I_ne_zero fun t => ?_
  simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
    sub_im, neg_sub, sub_pos]
  rcases closeTop_range_subset (M := M) σ t with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
  · rw [← hs]; exact lt_of_le_of_lt (him s) hw
  · rw [← hs]; have := (segPath_im_mem_Icc (p := (b : ℂ) + (y₂ : ℂ) * I)
      (q := (b : ℂ) + (M : ℂ) * I) (by simp [hy₂]) s).2
    simp at this; linarith
  · rw [← hs, segPath_im_eq_of_eq (by simp)]; simp; linarith
  · rw [← hs]
    simp only [segPath_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add]
    nlinarith [s.2.1, s.2.2]
lemma wind_closeTop_eq_zero_of_im_lt {a b M y₁ y₂ m : ℝ}
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    (hy₁ : m ≤ y₁) (hy₂ : m ≤ y₂) (hmM : m ≤ M) (him : ∀ t, m ≤ (σ t).im)
    {w : ℂ} (hw : w.im < m) :
    wind (closeTop (M := M) σ) w = 0 := by
  refine wind_eq_zero_of_re_pos_mul _ (neg_ne_zero.mpr I_ne_zero) fun t => ?_
  simp only [neg_mul, neg_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    one_mul, zero_sub, neg_neg, sub_im, sub_pos]
  rcases closeTop_range_subset (M := M) σ t with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
  · rw [← hs]; exact lt_of_lt_of_le hw (him s)
  · rw [← hs]
    simp only [segPath_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add]
    nlinarith [s.2.1, s.2.2]
  · rw [← hs, segPath_im_eq_of_eq (by simp)]; simp; linarith
  · rw [← hs]
    simp only [segPath_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add]
    nlinarith [s.2.1, s.2.2]
lemma wind_closeTop_jump_left {a b M y₁ y₂ y₀ : ℝ} (hab : a < b)
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    (hσ_re : ∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a < (σ t).re)
    (hσ_re_ge : ∀ t : UI, a ≤ (σ t).re)
    (hy₁ : y₁ < y₀) (hyM : y₀ < M) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, wind (closeTop (M := M) σ) (((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) = 1 := by
  classical
  let p_start : ℂ := (a : ℂ) + (y₁ : ℂ) * I
  let p_top_l : ℂ := (a : ℂ) + (M : ℂ) * I
  let R : Path p_start p_top_l :=
    σ.trans ((segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I)).trans
      (segPath ((b : ℂ) + (M : ℂ) * I) p_top_l))
  let d : Path p_top_l p_start := segPath p_top_l p_start
  let z₀ : ℂ := (a : ℂ) + (y₀ : ℂ) * I
  have hR_ne : ∀ t, R t ≠ z₀ := by
    intro t ht
    unfold R at ht
    rw [Path.trans_apply] at ht
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos h1] at ht
      let s : UI := ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
      have hre : (σ s).re = a := by simpa [z₀] using congrArg Complex.re ht
      have him : (σ s).im = y₀ := by simpa [z₀] using congrArg Complex.im ht
      by_cases hs0 : (s : ℝ) = 0
      · have hs' : s = 0 := Subtype.ext hs0
        rw [hs', σ.source] at him; simp at him; linarith
      · by_cases hs1 : (s : ℝ) = 1
        · have hs' : s = 1 := Subtype.ext hs1
          rw [hs', σ.target] at hre; simp at hre; linarith
        · exact (hσ_re s (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) (lt_of_le_of_ne s.2.2 hs1)).ne' hre
    · rw [dif_neg h1, Path.trans_apply] at ht
      by_cases h2 : 2 * (t : ℝ) - 1 ≤ 1 / 2
      · rw [dif_pos h2] at ht
        have hre := congrArg Complex.re ht
        rw [segPath_re_eq_of_eq (by simp)] at hre; simp [z₀] at hre; linarith
      · rw [dif_neg h2] at ht
        have him := congrArg Complex.im ht
        rw [segPath_im_eq_of_eq (by simp [p_top_l])] at him; simp [p_top_l, z₀] at him; linarith
  have hwind_eq (w : ℂ) (hRw : ∀ t, R t ≠ w) (hdw : ∀ t, d t ≠ w) :
      (wind (closeTop (M := M) σ) w : ℂ) * (2 * π * I) =
        liftInc R w hRw + liftInc d w hdw := by
    have hRd_eq : (closeTop (M := M) σ) =
        (σ.trans ((segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I)).trans
          ((segPath ((b : ℂ) + (M : ℂ) * I) p_top_l).trans d))) := rfl
    have h1w : ∀ t, σ t ≠ w := fun t h => by
      have : R ⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ = σ t := by
        unfold R; rw [Path.trans_apply, dif_pos (by linarith [t.2.2])]
        exact congrArg σ (Subtype.ext (by change 2 * ((t : ℝ) / 2) = (t : ℝ); ring))
      exact hRw _ (this.trans h)
    have hrest_w : ∀ t,
        ((segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I)).trans
          (segPath ((b : ℂ) + (M : ℂ) * I) p_top_l)) t ≠ w := fun t h => by
      have : R ⟨1 / 2 + (t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ =
          ((segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I)).trans
            (segPath ((b : ℂ) + (M : ℂ) * I) p_top_l)) t := by
        unfold R
        by_cases ht0 : (t : ℝ) = 0
        · rw [Path.trans_apply, dif_pos (by linarith)]
          rw [show (⟨2 * (1 / 2 + (t : ℝ) / 2), _⟩ : UI) = 1 from
            Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) = 1; linarith),
            σ.target, show t = 0 from Subtype.ext ht0, Path.source]
        · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          rw [Path.trans_apply, dif_neg (by linarith)]
          exact congrArg _ (Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) - 1 = (t : ℝ); ring))
      exact hRw _ (this.trans h)
    have h2w : ∀ t, segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I) t ≠ w :=
      fun t h => by
        have hstep : ((segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I)).trans
          (segPath ((b : ℂ) + (M : ℂ) * I) p_top_l))
          ⟨(t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ =
          segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I) t := by
          rw [Path.trans_apply, dif_pos (by linarith [t.2.2])]
          exact congrArg _ (Subtype.ext (by change 2 * ((t : ℝ) / 2) = (t : ℝ); ring))
        exact hrest_w _ (hstep.trans h)
    have h3w : ∀ t, segPath ((b : ℂ) + (M : ℂ) * I) p_top_l t ≠ w := fun t h => by
      have hstep : ((segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I)).trans
        (segPath ((b : ℂ) + (M : ℂ) * I) p_top_l))
        ⟨1 / 2 + (t : ℝ) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ =
        segPath ((b : ℂ) + (M : ℂ) * I) p_top_l t := by
        by_cases ht0 : (t : ℝ) = 0
        · rw [Path.trans_apply, dif_pos (by linarith)]
          rw [show (⟨2 * (1 / 2 + (t : ℝ) / 2), _⟩ : UI) = 1 from
            Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) = 1; linarith),
            Path.target, show t = 0 from Subtype.ext ht0, Path.source]
        · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          rw [Path.trans_apply, dif_neg (by linarith)]
          exact congrArg _ (Subtype.ext (by change 2 * (1 / 2 + (t : ℝ) / 2) - 1 = (t : ℝ); ring))
      exact hrest_w _ (hstep.trans h)
    have h3dw : ∀ t, ((segPath ((b : ℂ) + (M : ℂ) * I) p_top_l).trans d) t ≠ w := fun t => by
      rw [Path.trans_apply]; split_ifs <;> [exact h3w _; exact hdw _]
    have h23dw : ∀ t, ((segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I)).trans
        ((segPath ((b : ℂ) + (M : ℂ) * I) p_top_l).trans d)) t ≠ w := fun t => by
      rw [Path.trans_apply]; split_ifs <;> [exact h2w _; exact h3dw _]
    rw [hRd_eq, wind_trans_path σ _ h1w h23dw,
      liftInc_trans _ _ h2w h3dw, liftInc_trans _ _ h3w hdw,
      show liftInc R w hRw = liftInc σ w h1w + (liftInc _ w h2w + liftInc _ w h3w) from
        (liftInc_trans σ _ h1w hrest_w).trans (congrArg _ (liftInc_trans _ _ h2w h3w))]
    ring
  have hd_eq : d = (vertSeg a y₁ M).symm := by
    ext t; apply Complex.ext
    · simp [d, segPath, vertSeg, p_top_l, p_start]; ring
    · simp [d, segPath, vertSeg, p_top_l, p_start, uiS]; ring
  have hjump_d : Tendsto (fun ε : ℝ =>
      (if h₁ : ∀ t, d t ≠ ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I then liftInc d _ h₁ else 0) -
      (if h₂ : ∀ t, d t ≠ ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I then liftInc d _ h₂ else 0))
      (𝓝[>] 0) (𝓝 (2 * π * I)) := by
    have hj := (liftInc_vertSeg_jump a y₁ M y₀ hy₁ hyM).neg
    have hlim : -(-2 * (π : ℂ) * I) = 2 * (π : ℂ) * I := by ring
    rw [hlim] at hj
    refine hj.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hv1 : ∀ t, vertSeg a y₁ M t ≠ ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I :=
      fun t h => by have := congrArg Complex.re h; simp [vertSeg] at this; linarith
    have hv2 : ∀ t, vertSeg a y₁ M t ≠ ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I :=
      fun t h => by have := congrArg Complex.re h; simp [vertSeg] at this; linarith
    have hd1 : ∀ t, d t ≠ ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I := fun t => by
      rw [hd_eq]; exact hv1 (uiS t)
    have hd2 : ∀ t, d t ≠ ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I := fun t => by
      rw [hd_eq]; exact hv2 (uiS t)
    dsimp only
    rw [dif_pos hv1, dif_pos hv2, dif_pos hd1, dif_pos hd2]
    have hs1 : liftInc d _ hd1 = -liftInc (vertSeg a y₁ M) _ hv1 := by
      have := liftInc_symm (vertSeg a y₁ M) hv1
      simpa [hd_eq] using this
    have hs2 : liftInc d _ hd2 = -liftInc (vertSeg a y₁ M) _ hv2 := by
      have := liftInc_symm (vertSeg a y₁ M) hv2
      simpa [hd_eq] using this
    rw [hs1, hs2]; ring
  have hR_tend1 : Tendsto (fun ε : ℝ => ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) (𝓝[>] 0) (𝓝 z₀) := by
    have hc : ContinuousAt (fun ε : ℝ => ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) 0 := by fun_prop
    simpa [z₀] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hR_tend2 : Tendsto (fun ε : ℝ => ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I) (𝓝[>] 0) (𝓝 z₀) := by
    have hc : ContinuousAt (fun ε : ℝ => ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I) 0 := by fun_prop
    simpa [z₀] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hR_diff : Tendsto (fun ε : ℝ =>
      (if h₁ : ∀ t, R t ≠ ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I then liftInc R _ h₁ else 0) -
      (if h₂ : ∀ t, R t ≠ ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I then liftInc R _ h₂ else 0))
      (𝓝[>] 0) (𝓝 0) := by
    have hc := liftInc_continuous_in_w R hR_ne
    have h1 : Tendsto (fun ε : ℝ => if h₁ : ∀ t, R t ≠ ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I then liftInc R _ h₁ else 0) (𝓝[>] 0) (𝓝 (liftInc R z₀ hR_ne)) :=
      hc.comp hR_tend1
    have h2 : Tendsto (fun ε : ℝ => if h₂ : ∀ t, R t ≠ ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I then liftInc R _ h₂ else 0) (𝓝[>] 0) (𝓝 (liftInc R z₀ hR_ne)) :=
      hc.comp hR_tend2
    simpa using h1.sub h2
  have htot := hR_diff.add hjump_d
  simp only [zero_add] at htot
  have hR_ok : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∀ t, R t ≠ ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) ∧
      (∀ t, R t ≠ ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I) := by
    have hcomp := (isCompact_range R.continuous).isClosed.isOpen_compl
    have hm : z₀ ∈ (range R)ᶜ := by rintro ⟨t, ht⟩; exact hR_ne t ht
    exact ((hR_tend1.eventually (hcomp.mem_nhds hm)).and
      (hR_tend2.eventually (hcomp.mem_nhds hm))).mono fun ε ⟨h1, h2⟩ =>
      ⟨fun t ht => h1 ⟨t, ht⟩, fun t ht => h2 ⟨t, ht⟩⟩
  filter_upwards [self_mem_nhdsWithin, htot.eventually (ball_mem_nhds _ pi_pos), hR_ok]
    with ε (hε : 0 < ε) hdist ⟨hR1, hR2⟩
  have hd1 : ∀ t, d t ≠ ((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I :=
    fun t h => by
      have := congrArg Complex.re h
      have hre : (d t).re = a := by dsimp [d]; rw [segPath_re_eq_of_eq (by simp [p_top_l, p_start])]; simp [p_top_l]
      rw [hre] at this; simp at this; linarith
  have hd2 : ∀ t, d t ≠ ((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I :=
    fun t h => by
      have := congrArg Complex.re h
      have hre : (d t).re = a := by dsimp [d]; rw [segPath_re_eq_of_eq (by simp [p_top_l, p_start])]; simp [p_top_l]
      rw [hre] at this; simp at this; linarith
  have hw_left : wind (closeTop (M := M) σ) (((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I) = 0 :=
    wind_closeTop_eq_zero_of_re_lt hab.le σ hσ_re_ge (by simp; linarith)
  have h1 := hwind_eq _ hR1 hd1
  have h2 := hwind_eq _ hR2 hd2
  rw [dif_pos hR1, dif_pos hR2, dif_pos hd1, dif_pos hd2] at hdist
  set k : ℤ := wind (closeTop (M := M) σ) (((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I)
  have hdiff : (k : ℂ) * (2 * π * I) =
      (liftInc R _ hR1 - liftInc R _ hR2) + (liftInc d _ hd1 - liftInc d _ hd2) := by
    have h20 : liftInc R (((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I) hR2 +
        liftInc d (((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I) hd2 = 0 := by
      rw [← h2, hw_left]; simp
    have h1' : (k : ℂ) * (2 * π * I) = liftInc R _ hR1 + liftInc d _ hd1 := h1
    calc (k : ℂ) * (2 * π * I)
        = (liftInc R _ hR1 + liftInc d _ hd1) - 0 := by rw [sub_zero]; exact h1'
      _ = (liftInc R _ hR1 + liftInc d _ hd1) - (liftInc R _ hR2 + liftInc d _ hd2) := by rw [h20]
      _ = (liftInc R _ hR1 - liftInc R _ hR2) + (liftInc d _ hd1 - liftInc d _ hd2) := by ring
  rw [← hdiff, dist_eq] at hdist
  have hnorm : |(k - 1 : ℝ)| * (2 * π) < π := by
    have heq : (k : ℂ) * (2 * π * I) - (2 * π * I) =
        ((k - 1 : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) * I := by push_cast; ring
    rw [heq, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real,
      norm_eq_abs, norm_of_nonneg (by positivity)] at hdist
    exact hdist
  have habs : |(k - 1 : ℝ)| < 1 / 2 := by nlinarith [pi_pos]
  have hk_eq : k - 1 = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(k - 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  omega
lemma wind_closeTop_eq_one_near_left_pt {a b M y₁ y₂ y₀ : ℝ} (hab : a < b)
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    (hσ_re : ∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a < (σ t).re)
    (hσ_re_ge : ∀ t : UI, a ≤ (σ t).re)
    (hy₁ : y₁ < y₀) (hyM : y₀ < M) :
    ∀ᶠ z : ℂ in 𝓝 ((a : ℂ) + (y₀ : ℂ) * I),
      a < z.re → wind (closeTop (M := M) σ) z = 1 := by
  let z₀ : ℂ := (a : ℂ) + (y₀ : ℂ) * I
  let R : Set ℂ :=
    range σ ∪
    range (segPath ((b : ℂ) + (y₂ : ℂ) * I) ((b : ℂ) + (M : ℂ) * I)) ∪
    range (segPath ((b : ℂ) + (M : ℂ) * I) ((a : ℂ) + (M : ℂ) * I))
  have hR_cl : IsClosed R :=
    ((isCompact_range σ.continuous).isClosed.union
      (isCompact_range (segPath _ _).continuous).isClosed).union
      (isCompact_range (segPath _ _).continuous).isClosed
  have hz₀_out : z₀ ∉ R := by
    rintro ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩)
    · have hre : (σ s).re = a := by simpa [z₀] using congrArg Complex.re hs
      have him : (σ s).im = y₀ := by simpa [z₀] using congrArg Complex.im hs
      by_cases hs0 : (s : ℝ) = 0
      · rw [show s = 0 from Subtype.ext hs0, σ.source] at him; simp at him; linarith
      · by_cases hs1 : (s : ℝ) = 1
        · rw [show s = 1 from Subtype.ext hs1, σ.target] at hre; simp at hre; linarith
        · exact (hσ_re s (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) (lt_of_le_of_ne s.2.2 hs1)).ne' hre
    · have hre := congrArg Complex.re hs; rw [segPath_re_eq_of_eq (by simp)] at hre; simp [z₀] at hre; linarith
    · have him := congrArg Complex.im hs; rw [segPath_im_eq_of_eq (by simp)] at him; simp [z₀] at him; linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hR_cl.isOpen_compl z₀ hz₀_out
  let H : Set ℂ := ball z₀ r ∩ { z : ℂ | a < z.re }
  have hH_conv : Convex ℝ H := (convex_ball z₀ r).inter fun x hx y hy s t hs ht hst => by
    simp only [mem_setOf_eq, Complex.add_re, real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    have h : a * (s + t) < s * x.re + t * y.re := by
      by_cases hs0 : s = 0
      · subst hs0; simp at hst; subst hst; linarith [hy]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        nlinarith [hx, hy]
    rw [hst, mul_one] at h; exact h
  have hH_disj : Disjoint H (range (closeTop (M := M) σ)) := by
    rw [disjoint_left]
    rintro z ⟨hzb, hzre⟩ ⟨t, ht⟩
    rcases closeTop_range_subset (M := M) σ t with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
    · exact hball hzb (Or.inl (Or.inl ⟨s, hs.trans ht⟩))
    · exact hball hzb (Or.inl (Or.inr ⟨s, hs.trans ht⟩))
    · exact hball hzb (Or.inr ⟨s, hs.trans ht⟩)
    · have hre := congrArg Complex.re (hs.trans ht)
      rw [segPath_re_eq_of_eq (by simp)] at hre; simp at hre
      exact absurd hre.symm (ne_of_gt hzre)
  have hjump := wind_closeTop_jump_left (M := M) hab σ hσ_re hσ_re_ge hy₁ hyM
  obtain ⟨ε, ⟨hε0, hεr⟩, hε1⟩ := (Eventually.and (Ioo_mem_nhdsGT hr) hjump).exists
  have hp : (((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) ∈ H :=
    ⟨by rw [mem_ball, dist_eq]
        have : (((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) - z₀ = (ε : ℂ) := by dsimp [z₀]; push_cast; ring
        rw [this, norm_real, norm_of_nonneg hε0.le]; exact hεr,
     by simp; linarith⟩
  filter_upwards [ball_mem_nhds z₀ hr] with z hz hre
  exact (wind_eq_on_connected (closeTop (M := M) σ) hH_conv.isPreconnected hH_disj.subset_compl_right ⟨hz, hre⟩ hp).trans hε1
lemma wind_closeTop_eq_zero_near_left_pt {a b M y₁ y₂ y₀ : ℝ} (hab : a < b)
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    (hσ_re : ∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a < (σ t).re)
    (hσ_re_ge : ∀ t : UI, a ≤ (σ t).re)
    (hy₀ : y₀ < y₁) (hyM : y₁ ≤ M) :
    ∀ᶠ z : ℂ in 𝓝 ((a : ℂ) + (y₀ : ℂ) * I), wind (closeTop (M := M) σ) z = 0 := by
  let z₀ : ℂ := (a : ℂ) + (y₀ : ℂ) * I
  have hz₀_out : z₀ ∉ range (closeTop (M := M) σ) := by
    rintro ⟨t, ht⟩
    rcases closeTop_range_subset (M := M) σ t with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
    · have hre : (σ s).re = a := by simpa [z₀] using congrArg Complex.re (hs.trans ht)
      have him : (σ s).im = y₀ := by simpa [z₀] using congrArg Complex.im (hs.trans ht)
      by_cases hs0 : (s : ℝ) = 0
      · rw [show s = 0 from Subtype.ext hs0, σ.source] at him; simp at him; linarith
      · by_cases hs1 : (s : ℝ) = 1
        · rw [show s = 1 from Subtype.ext hs1, σ.target] at hre; simp at hre; linarith
        · exact (hσ_re s (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) (lt_of_le_of_ne s.2.2 hs1)).ne' hre
    · have hre := congrArg Complex.re (hs.trans ht); rw [segPath_re_eq_of_eq (by simp)] at hre; simp [z₀] at hre; linarith
    · have him := congrArg Complex.im (hs.trans ht); rw [segPath_im_eq_of_eq (by simp)] at him; simp [z₀] at him; linarith
    · have him := congrArg Complex.im (hs.trans ht)
      have hge : y₁ ≤ (segPath ((a : ℂ) + (M : ℂ) * I) ((a : ℂ) + (y₁ : ℂ) * I) s).im := by
        simp only [segPath_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; nlinarith [s.2.1, s.2.2]
      simp [z₀] at him; linarith
  have hopen := (isCompact_range (closeTop (M := M) σ).continuous).isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀_out
  have hp : (((a - r / 2 : ℝ) : ℂ) + (y₀ : ℂ) * I) ∈ ball z₀ r := by
    rw [mem_ball, dist_eq]
    have : (((a - r / 2 : ℝ) : ℂ) + (y₀ : ℂ) * I) - z₀ = -((r / 2 : ℝ) : ℂ) := by dsimp [z₀]; push_cast; ring
    rw [this, norm_neg, norm_real, norm_of_nonneg (half_pos hr).le]; linarith
  filter_upwards [ball_mem_nhds z₀ hr] with z hz
  exact (wind_eq_on_connected _ (convex_ball z₀ r).isPreconnected (fun w hw => hball hw) hz hp).trans
    (wind_closeTop_eq_zero_of_re_lt hab.le σ hσ_re_ge (by simp; linarith))
lemma wind_closeTop_eq_zero_below_left {a b M y₁ y₂ y₀ : ℝ} (hab : a < b)
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    (hσ_re : ∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a < (σ t).re)
    (hσ_re_ge : ∀ t : UI, a ≤ (σ t).re)
    (hy₀ : y₀ < y₁) (hyM : y₁ ≤ M) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, wind (closeTop (M := M) σ) (((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) = 0 := by
  have hz₀_out : ((a : ℂ) + (y₀ : ℂ) * I) ∉ range (closeTop (M := M) σ) := by
    rintro ⟨t, ht⟩
    rcases closeTop_range_subset (M := M) σ t with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
    · have hre : (σ s).re = a := by simpa using congrArg Complex.re (hs.trans ht)
      have him : (σ s).im = y₀ := by simpa using congrArg Complex.im (hs.trans ht)
      by_cases hs0 : (s : ℝ) = 0
      · rw [show s = 0 from Subtype.ext hs0, σ.source] at him; simp at him; linarith
      · by_cases hs1 : (s : ℝ) = 1
        · rw [show s = 1 from Subtype.ext hs1, σ.target] at hre; simp at hre; linarith
        · exact (hσ_re s (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) (lt_of_le_of_ne s.2.2 hs1)).ne' hre
    · have hre := congrArg Complex.re (hs.trans ht)
      rw [segPath_re_eq_of_eq (by simp)] at hre; simp at hre
      linarith
    · have him := congrArg Complex.im (hs.trans ht)
      rw [segPath_im_eq_of_eq (by simp)] at him; simp at him; linarith
    · have him := congrArg Complex.im (hs.trans ht)
      have hge : y₁ ≤ (segPath ((a : ℂ) + (M : ℂ) * I) ((a : ℂ) + (y₁ : ℂ) * I) s).im := by
        simp only [segPath_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        nlinarith [s.2.1, s.2.2]
      simp at him; linarith
  have hopen := (isCompact_range (closeTop (M := M) σ).continuous).isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen _ hz₀_out
  filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε0, hεr⟩
  have h1 : (((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) ∈ ball ((a : ℂ) + (y₀ : ℂ) * I) r := by
    rw [mem_ball, dist_eq]
    have heq : (((a + ε : ℝ) : ℂ) + (y₀ : ℂ) * I) - ((a : ℂ) + (y₀ : ℂ) * I) = (ε : ℂ) := by
      push_cast; ring
    rw [heq, norm_real, norm_of_nonneg hε0.le]; exact hεr
  have h2 : (((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I) ∈ ball ((a : ℂ) + (y₀ : ℂ) * I) r := by
    rw [mem_ball, dist_eq]
    have heq : (((a - ε : ℝ) : ℂ) + (y₀ : ℂ) * I) - ((a : ℂ) + (y₀ : ℂ) * I) = -(ε : ℂ) := by
      push_cast; ring
    rw [heq, norm_neg, norm_real, norm_of_nonneg hε0.le]; exact hεr
  have heq := wind_eq_on_connected (closeTop (M := M) σ) (convex_ball _ r).isPreconnected
    (fun z hz ⟨t, ht⟩ => hball hz ⟨t, ht⟩) h1 h2
  rw [heq]
  exact wind_closeTop_eq_zero_of_re_lt hab.le σ hσ_re_ge (by simp; linarith)
lemma wind_closeTop_eq_one_near_top {a b M M₀ y₁ y₂ : ℝ} (hab : a < b)
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    (hσ_re : ∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a < (σ t).re)
    (hσ_re_ge : ∀ t : UI, a ≤ (σ t).re)
    (hσ_im_lt : ∀ t : UI, (σ t).im < M₀)
    (hy₁ : y₁ < M₀) (hy₂ : y₂ < M₀) (hM₀M : M₀ < M)
    {w : ℂ} (hw_re1 : a < w.re) (hw_re2 : w.re < b) (hw_im1 : M₀ < w.im) (hw_im2 : w.im < M) :
    wind (closeTop (M := M) σ) w = 1 := by
  let Rtop : Set ℂ := { z | a < z.re ∧ z.re < b ∧ M₀ < z.im ∧ z.im < M }
  have hconv : Convex ℝ Rtop := by
    intro x hx y hy s t hs ht hst
    simp only [Rtop, mem_setOf_eq, Complex.add_re, Complex.add_im, real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] at hx hy ⊢
    have h1 : a * (s + t) < s * x.re + t * y.re := by
      by_cases hs0 : s = 0
      · subst hs0; simp at hst; subst hst; linarith [hy.1]
      · nlinarith [hx.1, hy.1, lt_of_le_of_ne hs (Ne.symm hs0)]
    have h2 : s * x.re + t * y.re < b * (s + t) := by
      by_cases hs0 : s = 0
      · subst hs0; simp at hst; subst hst; linarith [hy.2.1]
      · nlinarith [hx.2.1, hy.2.1, lt_of_le_of_ne hs (Ne.symm hs0)]
    have h3 : M₀ * (s + t) < s * x.im + t * y.im := by
      by_cases hs0 : s = 0
      · subst hs0; simp at hst; subst hst; linarith [hy.2.2.1]
      · nlinarith [hx.2.2.1, hy.2.2.1, lt_of_le_of_ne hs (Ne.symm hs0)]
    have h4 : s * x.im + t * y.im < M * (s + t) := by
      by_cases hs0 : s = 0
      · subst hs0; simp at hst; subst hst; linarith [hy.2.2.2]
      · nlinarith [hx.2.2.2, hy.2.2.2, lt_of_le_of_ne hs (Ne.symm hs0)]
    rw [hst, mul_one] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hdisj : Disjoint Rtop (range (closeTop (M := M) σ)) := by
    rw [disjoint_left]
    rintro z ⟨hre1, hre2, him1, him2⟩ ⟨t, ht⟩
    rcases closeTop_range_subset (M := M) σ t with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
    · have := hσ_im_lt s; rw [hs, ht] at this; linarith
    · have := congrArg Complex.re (hs.trans ht); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
    · have := congrArg Complex.im (hs.trans ht); rw [segPath_im_eq_of_eq (by simp)] at this; simp at this; linarith
    · have := congrArg Complex.re (hs.trans ht); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
  have hjump := wind_closeTop_jump_left (M := M) hab σ hσ_re hσ_re_ge (y₀ := w.im) (by linarith) hw_im2
  obtain ⟨ε, ⟨hε0, hεb⟩, hε1⟩ :=
    (Eventually.and (Ioo_mem_nhdsGT (sub_pos.mpr hab)) hjump).exists
  have hp : (((a + ε : ℝ) : ℂ) + (w.im : ℂ) * I) ∈ Rtop :=
    ⟨by simp; linarith, by simp; linarith, by simp; exact hw_im1, by simp; exact hw_im2⟩
  exact (wind_eq_on_connected (closeTop (M := M) σ) hconv.isPreconnected hdisj.subset_compl_right
    ⟨hw_re1, hw_re2, hw_im1, hw_im2⟩ hp).trans hε1
lemma exists_strictMono_or_strictAnti_subseq {y : ℕ → ℝ} {L U : ℝ}
    (hbdd : ∀ n, y n ∈ Icc L U) (hinj : Injective y) :
    (∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (y ∘ τ)) ∨
    (∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictAnti (y ∘ τ)) := by
  obtain ⟨y₀, _, φ, hφ, ht⟩ := (isCompact_Icc (a := L) (b := U)).isSeqCompact hbdd
  have hinf : (Set.Infinite { n | y₀ < y (φ n) }) ∨ (Set.Infinite { n | y (φ n) < y₀ }) := by
    by_contra h
    push Not at h
    have hfin : ({ n | y₀ < y (φ n) } ∪ { n | y (φ n) < y₀ }).Finite := h.1.union h.2
    obtain ⟨N, hN⟩ := hfin.bddAbove
    have h1 : y (φ (N + 1)) = y₀ := by
      have hnot : N + 1 ∉ { n | y₀ < y (φ n) } ∪ { n | y (φ n) < y₀ } := fun hm =>
        by linarith [hN hm]
      simp only [Set.mem_union, mem_setOf_eq, not_or, not_lt] at hnot
      linarith
    have h2 : y (φ (N + 2)) = y₀ := by
      have hnot : N + 2 ∉ { n | y₀ < y (φ n) } ∪ { n | y (φ n) < y₀ } := fun hm =>
        by linarith [hN hm]
      simp only [Set.mem_union, mem_setOf_eq, not_or, not_lt] at hnot
      linarith
    have := hφ.injective (hinj (h1.trans h2.symm))
    omega
  rcases hinf with hgt | hlt
  · right
    have hstep (n : ℕ) (prev : ℕ) (hprev : y₀ < y (φ prev)) :
        ∃ m, prev < m ∧ y₀ < y (φ m) ∧ y (φ m) < y (φ prev) := by
      have hpos : 0 < y (φ prev) - y₀ := sub_pos.mpr hprev
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (y (φ prev) - y₀) hpos
      obtain ⟨m, hm_mem, hm_gt⟩ := hgt.exists_gt (max prev N)
      refine ⟨m, lt_of_le_of_lt (le_max_left _ _) hm_gt, hm_mem, ?_⟩
      have hd := hN m (le_trans (le_max_right _ _) hm_gt.le)
      simp only [Function.comp_apply, Real.dist_eq, abs_lt] at hd; linarith
    obtain ⟨m₀, hm₀⟩ := hgt.nonempty
    let idx : ℕ → { m : ℕ // y₀ < y (φ m) } :=
      Nat.rec ⟨m₀, hm₀⟩ fun k prev =>
        let h := hstep k prev.1 prev.2
        ⟨h.choose, h.choose_spec.2.1⟩
    refine ⟨fun k => φ (idx k).1, hφ.comp (strictMono_nat_of_lt_succ fun k =>
      (hstep k (idx k).1 (idx k).2).choose_spec.1),
      strictAnti_nat_of_succ_lt fun k => (hstep k (idx k).1 (idx k).2).choose_spec.2.2⟩
  · left
    have hstep (n : ℕ) (prev : ℕ) (hprev : y (φ prev) < y₀) :
        ∃ m, prev < m ∧ y (φ m) < y₀ ∧ y (φ prev) < y (φ m) := by
      have hpos : 0 < y₀ - y (φ prev) := sub_pos.mpr hprev
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (y₀ - y (φ prev)) hpos
      obtain ⟨m, hm_mem, hm_gt⟩ := hlt.exists_gt (max prev N)
      refine ⟨m, lt_of_le_of_lt (le_max_left _ _) hm_gt, hm_mem, ?_⟩
      have hd := hN m (le_trans (le_max_right _ _) hm_gt.le)
      simp only [Function.comp_apply, Real.dist_eq, abs_lt] at hd; linarith
    obtain ⟨m₀, hm₀⟩ := hlt.nonempty
    let idx : ℕ → { m : ℕ // y (φ m) < y₀ } :=
      Nat.rec ⟨m₀, hm₀⟩ fun k prev =>
        let h := hstep k prev.1 prev.2
        ⟨h.choose, h.choose_spec.2.1⟩
    refine ⟨fun k => φ (idx k).1, hφ.comp (strictMono_nat_of_lt_succ fun k =>
      (hstep k (idx k).1 (idx k).2).choose_spec.1),
      strictMono_nat_of_lt_succ fun k => (hstep k (idx k).1 (idx k).2).choose_spec.2.2⟩
noncomputable def subPath {x y : ℂ} (γ : Path x y) {s t : UI} (hst : (s : ℝ) ≤ (t : ℝ)) :
    Path (γ s) (γ t) where
  toFun u := γ ⟨(s : ℝ) + (u : ℝ) * ((t : ℝ) - (s : ℝ)),
    ⟨by nlinarith [s.2.1, u.2.1], by nlinarith [t.2.2, u.2.2]⟩⟩
  continuous_toFun := γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by congr 1; apply Subtype.ext; simp
  target' := by congr 1; apply Subtype.ext; simp
lemma norm_one_sub_mul_exp_lt_one {r t : ℝ} (hr0 : 0 < r) (hcos : r / 2 < Real.cos t) :
    ‖1 - (r : ℂ) * exp ((t : ℂ) * I)‖ < 1 := by
  have hsq : ‖1 - (r : ℂ) * exp ((t : ℂ) * I)‖ ^ 2 < 1 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, sub_zero, add_zero, sub_im, Complex.one_im, Complex.mul_im, zero_sub]
    have htrig : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
      have := Real.sin_sq_add_cos_sq t; nlinarith
    have hsq_eq : (1 - r * Real.cos t) * (1 - r * Real.cos t) + -(r * Real.sin t) * -(r * Real.sin t) =
        1 + r * (r - 2 * Real.cos t) := by linear_combination r ^ 2 * htrig
    nlinarith
  nlinarith [norm_nonneg (1 - (r : ℂ) * exp ((t : ℂ) * I))]
lemma mem_crosscut_arc_of_mem_ball {ζ z : ℂ} {r : ℝ}
    (hζ : ‖ζ‖ = 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hz : z ∈ D1) (hdist : ‖z - ζ‖ = r) :
    ∃ t ∈ Ioo (-Real.arccos (r / 2)) (Real.arccos (r / 2)),
      z = ζ * (1 - (r : ℂ) * exp ((t : ℂ) * I)) := by
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  let w : ℂ := (1 - z * ζ⁻¹) / (r : ℂ)
  have hw_norm : ‖w‖ = 1 := by
    have hw_eq : w = (ζ - z) / ((r : ℂ) * ζ) := by
      dsimp only [w]; field_simp [hζ0, hr0.ne']
    rw [hw_eq]
    rw [norm_div, norm_mul, norm_real, norm_of_nonneg hr0.le, hζ, mul_one,
      norm_sub_rev, hdist, div_self hr0.ne']
  let t : ℝ := Complex.arg w
  have ht_exp : exp ((t : ℂ) * I) = w := by
    have := norm_mul_exp_arg_mul_I w
    rw [hw_norm, ofReal_one, one_mul] at this
    exact this
  have hz_eq : z = ζ * (1 - (r : ℂ) * exp ((t : ℂ) * I)) := by
    rw [ht_exp]; dsimp only [w]; field_simp [hζ0, hr0.ne']; ring
  have hnorm_lt : ‖1 - (r : ℂ) * exp ((t : ℂ) * I)‖ < 1 := by
    have := mem_ball_zero_iff.mp hz
    rwa [hz_eq, norm_mul, hζ, one_mul] at this
  have hcos : r / 2 < Real.cos t := by
    have hsq : ‖1 - (r : ℂ) * exp ((t : ℂ) * I)‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (1 - (r : ℂ) * exp ((t : ℂ) * I))]
    rw [← normSq_eq_norm_sq, normSq_apply] at hsq
    simp only [sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, sub_zero, add_zero, sub_im, Complex.one_im, Complex.mul_im, zero_sub] at hsq
    have htrig : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
      have := Real.sin_sq_add_cos_sq t; nlinarith
    have hsq_eq : (1 - r * Real.cos t) * (1 - r * Real.cos t) + -(r * Real.sin t) * -(r * Real.sin t) =
        1 + r * (r - 2 * Real.cos t) := by linear_combination r ^ 2 * htrig
    nlinarith
  have ht_bd : |t| < Real.arccos (r / 2) := by
    have hpi : |t| ≤ π := abs_le.mpr ⟨(neg_pi_lt_arg w).le, arg_le_pi w⟩
    have hcos_abs : Real.cos |t| = Real.cos t := cos_abs t
    have h1 : Real.cos (Real.arccos (r / 2)) = r / 2 :=
      cos_arccos (by linarith) (by linarith)
    by_contra hge; push Not at hge
    have hmono := strictAntiOn_cos.antitoneOn
      ⟨arccos_nonneg _, arccos_le_pi _⟩
      ⟨abs_nonneg t, hpi⟩ hge
    rw [hcos_abs, h1] at hmono
    linarith
  exact ⟨t, abs_lt.mp ht_bd, hz_eq⟩
lemma exists_shell_crossing {U : Set ℂ} {φ : ℂ → ℂ} {ζ q v : ℂ} {ρ r_in r_out : ℝ}
    (hζ : ‖ζ‖ = 1) (hρ : 0 < ρ) (hr_in : 0 < r_in) (hr_out_lt : r_out < 1)
    (hφ_diff : DOn φ (D1)) (hφ_maps : MapsTo φ (D1) U)
    (hv_b : v ∈ D1) (hv_gt : r_in < ‖v - ζ‖) (hv_lt : ‖v - ζ‖ < r_out)
    (hv_far : 3 * ρ < ‖φ v - q‖)
    (hstart_lt : ‖φ (ζ * (1 - (r_out : ℂ))) - q‖ < ρ / 2) :
    let a := Real.log ρ
    let b := Real.log (2 * ρ)
    ∃ (y₁ y₂ : ℝ) (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I)),
      (∀ t : UI, q + exp (σ t) ∈ U) ∧
      (∀ t : UI, a ≤ (σ t).re ∧ (σ t).re ≤ b) ∧
      (∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a < (σ t).re ∧ (σ t).re < b) ∧
      (∀ t : UI, ∃ z ∈ D1,
        r_in < ‖z - ζ‖ ∧ ‖z - ζ‖ < r_out ∧ φ z = q + exp (σ t)) := by
  intro a b
  have hr_out_mem : ζ * (1 - (r_out : ℂ)) ∈ D1 := by
    rw [mem_ball_zero_iff, norm_mul, hζ, one_mul]
    have heq : 1 - (r_out : ℂ) = ((1 - r_out : ℝ) : ℂ) := by push_cast; ring
    rw [heq, norm_real, norm_of_nonneg (by linarith)]
    linarith [lt_trans hr_in (lt_trans hv_gt hv_lt)]
  have hcont_rad : ContinuousAt (fun r : ℝ => ‖φ (ζ * (1 - (r : ℂ))) - q‖) r_out :=
    (continuous_norm.continuousAt.comp
      ((ContinuousAt.comp (g := φ) (f := fun r : ℝ => ζ * (1 - (r : ℂ)))
        (hφ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hr_out_mem)) (by fun_prop)).sub continuousAt_const))
  obtain ⟨δr, hδr, hδr_ball⟩ := Metric.eventually_nhds_iff.mp
    (hcont_rad.eventually (Iio_mem_nhds (hstart_lt.trans (by linarith : ρ / 2 < ρ))))
  let r_s : ℝ := max ((‖v - ζ‖ + r_out) / 2) (r_out - δr / 2)
  have hrs_gt : ‖v - ζ‖ < r_s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hrs_lt : r_s < r_out := max_lt (by linarith) (by linarith)
  have hrs_close : ‖φ (ζ * (1 - (r_s : ℂ))) - q‖ < ρ := hδr_ball (by
    rw [Real.dist_eq, abs_of_neg (by linarith : r_s - r_out < 0)]
    have := le_max_right ((‖v - ζ‖ + r_out) / 2) (r_out - δr / 2)
    linarith)
  obtain ⟨tv, htv, hv_eq⟩ := mem_crosscut_arc_of_mem_ball hζ
    (lt_trans hr_in hv_gt) (hv_lt.trans hr_out_lt) hv_b rfl
  let z_s : ℂ := ζ * (1 - (r_s : ℂ))
  let α_fun (t : UI) : ℂ :=
    if (t : ℝ) ≤ 1 / 2 then
      ζ * (1 - (‖v - ζ‖ : ℂ) * exp ((((1 - 2 * (t : ℝ)) * tv : ℝ) : ℂ) * I))
    else
      ζ * (1 - ((‖v - ζ‖ + (2 * (t : ℝ) - 1) * (r_s - ‖v - ζ‖) : ℝ) : ℂ))
  have hα_cont : Continuous α_fun := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const ?_
    intro t ht; simp [ht]
  have hα_shell : ∀ t : UI,
      α_fun t ∈ D1 ∧ r_in < ‖α_fun t - ζ‖ ∧ ‖α_fun t - ζ‖ < r_out := by
    intro t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [α_fun, if_pos ht]
      have hθ_bd : |(1 - 2 * (t : ℝ)) * tv| < Real.arccos (‖v - ζ‖ / 2) := by
        have habs : |1 - 2 * (t : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
        rw [abs_mul]
        calc |1 - 2 * (t : ℝ)| * |tv| ≤ 1 * |tv| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          _ = |tv| := one_mul _
          _ < _ := abs_lt.mpr htv
      have hmem_b : ζ * (1 - (‖v - ζ‖ : ℂ) * exp ((((1 - 2 * (t : ℝ)) * tv : ℝ) : ℂ) * I)) ∈ D1 := by
        rw [mem_ball_zero_iff, norm_mul, hζ, one_mul]
        have hcos : ‖v - ζ‖ / 2 < Real.cos ((1 - 2 * (t : ℝ)) * tv) := by
          have h1 : Real.cos (Real.arccos (‖v - ζ‖ / 2)) = ‖v - ζ‖ / 2 :=
            cos_arccos (by linarith [norm_nonneg (v - ζ)]) (by linarith [hv_lt, hr_out_lt])
          rw [← h1, ← cos_abs ((1 - 2 * (t : ℝ)) * tv)]
          exact strictAntiOn_cos ⟨abs_nonneg _, hθ_bd.le.trans (arccos_le_pi _)⟩
            ⟨arccos_nonneg _, arccos_le_pi _⟩ hθ_bd
        exact norm_one_sub_mul_exp_lt_one (lt_trans hr_in hv_gt) hcos
      have hnorm_eq : ‖ζ * (1 - (‖v - ζ‖ : ℂ) * exp ((((1 - 2 * (t : ℝ)) * tv : ℝ) : ℂ) * I)) - ζ‖ = ‖v - ζ‖ := by
        have heq : ζ * (1 - (‖v - ζ‖ : ℂ) * exp ((((1 - 2 * (t : ℝ)) * tv : ℝ) : ℂ) * I)) - ζ =
            -((‖v - ζ‖ : ℂ) * ζ * exp ((((1 - 2 * (t : ℝ)) * tv : ℝ) : ℂ) * I)) := by ring
        rw [heq, norm_neg, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one,
          hζ, mul_one, norm_real, norm_of_nonneg (norm_nonneg _)]
      exact ⟨hmem_b, hnorm_eq.symm ▸ hv_gt, hnorm_eq.symm ▸ hv_lt⟩
    · simp only [α_fun, if_neg ht]
      set r' : ℝ := ‖v - ζ‖ + (2 * (t : ℝ) - 1) * (r_s - ‖v - ζ‖)
      have hr'_gt : r_in < r' := by
        have : ‖v - ζ‖ ≤ r' := by nlinarith [t.2.2]
        linarith
      have hr'_lt : r' < r_out := by
        have : r' ≤ r_s := by nlinarith [t.2.2]
        linarith
      have hmem_b : ζ * (1 - (r' : ℂ)) ∈ D1 := by
        rw [mem_ball_zero_iff, norm_mul, hζ, one_mul]
        have heq : 1 - (r' : ℂ) = ((1 - r' : ℝ) : ℂ) := by push_cast; ring
        rw [heq, norm_real, norm_of_nonneg (by linarith)]
        linarith
      have hnorm_eq : ‖ζ * (1 - (r' : ℂ)) - ζ‖ = r' := by
        have heq : ζ * (1 - (r' : ℂ)) - ζ = -((r' : ℂ) * ζ) := by ring
        rw [heq, norm_neg, norm_mul, hζ, mul_one, norm_real, norm_of_nonneg (by linarith)]
      exact ⟨hmem_b, hnorm_eq.symm ▸ hr'_gt, hnorm_eq.symm ▸ hr'_lt⟩
  let γ_fun (t : UI) : ℂ := φ (α_fun (uiS t))
  have hγ_cont : Continuous γ_fun :=
    hφ_diff.continuousOn.comp_continuous (hα_cont.comp unitInterval.continuous_symm) fun t => (hα_shell _).1
  have hγ0 : ‖γ_fun 0 - q‖ < ρ := by
    have hα1 : α_fun 1 = z_s := by dsimp [α_fun, z_s]; rw [if_neg (by norm_num)]; push_cast; ring
    simpa [γ_fun, hα1, z_s] using hrs_close
  have hγ1 : 2 * ρ < ‖γ_fun 1 - q‖ := by
    have hα0 : α_fun 0 = v := by simp [α_fun]; exact hv_eq.symm
    have h1 : γ_fun 1 = φ v := by simp [γ_fun, hα0]
    rw [h1]; linarith
  let S_hi : Set ℝ := { t ∈ Icc (0 : ℝ) 1 | 2 * ρ ≤ ‖γ_fun ⟨min 1 (max 0 t), cM _⟩ - q‖ }
  have hShi_ne : S_hi.Nonempty := ⟨1, ⟨zero_le_one, le_refl _⟩, by simpa using hγ1.le⟩
  have hShi_cl : IsClosed S_hi :=
    isClosed_Icc.inter (isClosed_le continuous_const
      ((continuous_norm.comp ((hγ_cont.comp (hcU)).sub continuous_const))))
  let t₁ : ℝ := sInf S_hi
  have ht₁_mem : t₁ ∈ S_hi := hShi_cl.csInf_mem hShi_ne ⟨0, fun t ht => ht.1.1⟩
  let t₁I : UI := ⟨t₁, ht₁_mem.1⟩
  have hnorm_t1 : ‖γ_fun t₁I - q‖ = 2 * ρ := by
    refine le_antisymm ?_ (by simpa [t₁I, min_eq_right ht₁_mem.1.2, max_eq_right ht₁_mem.1.1] using ht₁_mem.2)
    by_contra hgt; push Not at hgt
    have hcont_n : ContinuousAt (fun t : ℝ => ‖γ_fun ⟨min 1 (max 0 t), cM _⟩ - q‖) t₁ :=
      (continuous_norm.comp ((hγ_cont.comp (hcU)).sub continuous_const)).continuousAt
    have hpos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 => by
      have ht10 : t₁I = 0 := Subtype.ext h0.symm
      rw [ht10] at hgt; linarith
    have hgt' : 2 * ρ < (fun t : ℝ => ‖γ_fun ⟨min 1 (max 0 t), cM _⟩ - q‖) t₁ := by
      simpa [t₁I, min_eq_right t₁I.2.2, max_eq_right t₁I.2.1] using hgt
    obtain ⟨δ, hδ, hdb⟩ := Metric.eventually_nhds_iff.mp (hcont_n.eventually (Ioi_mem_nhds hgt'))
    let s := max 0 (t₁ - δ / 2)
    have hs_mem : s ∈ S_hi := ⟨⟨le_max_left _ _, (max_le ht₁_mem.1.1 (by linarith)).trans ht₁_mem.1.2⟩,
      (hdb (by rw [Real.dist_eq, abs_of_neg (by linarith [max_lt hpos (by linarith : t₁ - δ / 2 < t₁)])]; linarith [le_max_right 0 (t₁ - δ / 2)])).le⟩
    have hle : t₁ ≤ s := csInf_le ⟨0, fun t ht => ht.1.1⟩ hs_mem
    have hlt_s : s < t₁ := max_lt hpos (by linarith)
    linarith
  have hlt_t1 : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), t < t₁ → ‖γ_fun ⟨t, ht⟩ - q‖ < 2 * ρ := by
    intro t ht hlt
    by_contra hge; push Not at hge
    have hmem : t ∈ S_hi := ⟨ht, by simpa [min_eq_right ht.2, max_eq_right ht.1] using hge⟩
    exact not_le_of_gt hlt (csInf_le ⟨0, fun s hs => hs.1.1⟩ hmem)
  let S_lo : Set ℝ := { t ∈ Icc (0 : ℝ) t₁ | ‖γ_fun ⟨min 1 (max 0 t), cM _⟩ - q‖ ≤ ρ }
  have hSlo_ne : S_lo.Nonempty := ⟨0, ⟨le_refl _, ht₁_mem.1.1⟩, by simpa using hγ0.le⟩
  have hSlo_cl : IsClosed S_lo :=
    isClosed_Icc.inter (isClosed_le
      (continuous_norm.comp ((hγ_cont.comp (hcU)).sub continuous_const))
      continuous_const)
  let t₀ : ℝ := sSup S_lo
  have ht₀_mem : t₀ ∈ S_lo := hSlo_cl.csSup_mem hSlo_ne ⟨t₁, fun t ht => ht.1.2⟩
  let t₀I : UI := ⟨t₀, ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁_mem.1.2⟩⟩
  have hnorm_t0 : ‖γ_fun t₀I - q‖ = ρ := by
    refine le_antisymm (by simpa [t₀I, min_eq_right t₀I.2.2, max_eq_right t₀I.2.1] using ht₀_mem.2) ?_
    by_contra hlt; push Not at hlt
    have hcont_n : ContinuousAt (fun t : ℝ => ‖γ_fun ⟨min 1 (max 0 t), cM _⟩ - q‖) t₀ :=
      (continuous_norm.comp ((hγ_cont.comp (hcU)).sub continuous_const)).continuousAt
    have hlt1 : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun heq => by
      have : t₀I = t₁I := Subtype.ext heq; rw [this] at hlt; linarith
    have hlt' : (fun t : ℝ => ‖γ_fun ⟨min 1 (max 0 t), cM _⟩ - q‖) t₀ < ρ := by
      simpa [t₀I, min_eq_right t₀I.2.2, max_eq_right t₀I.2.1] using hlt
    obtain ⟨δ, hδ, hdb⟩ := Metric.eventually_nhds_iff.mp (hcont_n.eventually (Iio_mem_nhds hlt'))
    let s := min t₁ (t₀ + δ / 2)
    have hs_mem : s ∈ S_lo := ⟨⟨ht₀_mem.1.1.trans (le_min ht₀_mem.1.2 (by linarith)), min_le_left _ _⟩,
      (hdb (by rw [Real.dist_eq, abs_of_pos (by linarith [lt_min hlt1 (by linarith : t₀ < t₀ + δ / 2)])]; linarith [min_le_right t₁ (t₀ + δ / 2)])).le⟩
    have hge := le_csSup ⟨t₁, fun t ht => ht.1.2⟩ hs_mem
    linarith [lt_min hlt1 (by linarith : t₀ < t₀ + δ / 2)]
  have ht01 : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun heq => by
    have : t₀I = t₁I := Subtype.ext heq; rw [this] at hnorm_t0; linarith
  have hgt_t0 : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) t₁), t₀ < t → ρ < ‖γ_fun ⟨t, ⟨ht.1, ht.2.trans ht₁_mem.1.2⟩⟩ - q‖ := by
    intro t ht hlt
    by_contra hle; push Not at hle
    have hmem : t ∈ S_lo := ⟨ht, by simpa [min_eq_right (ht.2.trans ht₁_mem.1.2), max_eq_right ht.1] using hle⟩
    exact not_le_of_gt hlt (le_csSup ⟨t₁, fun s hs => hs.1.2⟩ hmem)
  let η : Path (γ_fun t₀I - q) (γ_fun t₁I - q) :=
    { toFun := fun s => γ_fun ⟨t₀ + (s : ℝ) * (t₁ - t₀),
        ⟨add_nonneg ht₀_mem.1.1 (mul_nonneg s.2.1 (sub_pos.mpr ht01).le),
         by have := mul_le_of_le_one_left (sub_pos.mpr ht01).le s.2.2; linarith [ht₁_mem.1.2]⟩⟩ - q
      continuous_toFun := (hγ_cont.comp (Continuous.subtype_mk (by fun_prop) _)).sub continuous_const
      source' := by simp [t₀I]
      target' := by simp [t₁I] }
  have hη_ne : ∀ s, η s ≠ 0 := fun s h => by
    have hd : 0 < t₁ - t₀ := sub_pos.mpr ht01
    have hu0 : 0 ≤ t₀ + (s : ℝ) * (t₁ - t₀) := add_nonneg ht₀_mem.1.1 (mul_nonneg s.2.1 hd.le)
    have hut1 : t₀ + (s : ℝ) * (t₁ - t₀) ≤ t₁ := by have := mul_le_of_le_one_left hd.le s.2.2; linarith
    have hle : ρ ≤ ‖η s‖ := by
      by_cases hs0 : (s : ℝ) = 0
      · have : s = 0 := Subtype.ext hs0; rw [this, η.source, hnorm_t0]
      · exact (hgt_t0 _ ⟨hu0, hut1⟩ (by have := mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) hd; linarith)).le
    rw [h, norm_zero] at hle; linarith
  obtain ⟨L, hL_exp, _⟩ := exists_exp_lift_of_ne_zero η hη_ne
  have hL0_re : (L 0).re = a := by
    have h := congrArg (‖·‖) (hL_exp 0)
    have h0 : ‖η 0‖ = ρ := (congrArg (‖·‖) η.source).trans hnorm_t0
    have h_eq : Real.exp (L 0).re = ρ := (norm_exp (L 0)).symm.trans (h.trans h0)
    simpa [a, Real.log_exp] using congrArg Real.log h_eq
  have hL1_re : (L 1).re = b := by
    have h := congrArg (‖·‖) (hL_exp 1)
    have h1 : ‖η 1‖ = 2 * ρ := (congrArg (‖·‖) η.target).trans hnorm_t1
    have h_eq : Real.exp (L 1).re = 2 * ρ := (norm_exp (L 1)).symm.trans (h.trans h1)
    simpa [b, Real.log_exp] using congrArg Real.log h_eq
  let σ : Path ((a : ℂ) + ((L 0).im : ℂ) * I) ((b : ℂ) + ((L 1).im : ℂ) * I) :=
    { toFun := L, continuous_toFun := L.continuous
      source' := by apply Complex.ext <;> simp [hL0_re]
      target' := by apply Complex.ext <;> simp [hL1_re] }
  refine ⟨(L 0).im, (L 1).im, σ, ?_, ?_, ?_, ?_⟩
  · intro s
    have hd : 0 < t₁ - t₀ := sub_pos.mpr ht01
    have hu0 : 0 ≤ t₀ + (s : ℝ) * (t₁ - t₀) := add_nonneg ht₀_mem.1.1 (mul_nonneg s.2.1 hd.le)
    have hu1 : t₀ + (s : ℝ) * (t₁ - t₀) ≤ 1 := by
      have := mul_le_of_le_one_left hd.le s.2.2; linarith [ht₁_mem.1.2]
    have heq : q + exp (σ s) = γ_fun ⟨t₀ + (s : ℝ) * (t₁ - t₀), hu0, hu1⟩ := by
      change q + exp (L s) = _
      have hLs := hL_exp s; change exp (L s) = γ_fun ⟨t₀ + (s : ℝ) * (t₁ - t₀), hu0, hu1⟩ - q at hLs
      rw [hLs]; ring
    rw [heq]; exact hφ_maps (hα_shell _).1
  · intro s
    have hnorm_eq : Real.exp (σ s).re = ‖η s‖ := (norm_exp (σ s)).symm.trans (congrArg (‖·‖) (hL_exp s))
    have hd : 0 < t₁ - t₀ := sub_pos.mpr ht01
    have hu0 : 0 ≤ t₀ + (s : ℝ) * (t₁ - t₀) := add_nonneg ht₀_mem.1.1 (mul_nonneg s.2.1 hd.le)
    have hut1 : t₀ + (s : ℝ) * (t₁ - t₀) ≤ t₁ := by have := mul_le_of_le_one_left hd.le s.2.2; linarith
    have hu1 : t₀ + (s : ℝ) * (t₁ - t₀) ≤ 1 := hut1.trans ht₁_mem.1.2
    have hge : ρ ≤ ‖η s‖ := by
      by_cases hs0 : (s : ℝ) = 0
      · rw [show s = 0 from Subtype.ext hs0, η.source, hnorm_t0]
      · exact (hgt_t0 _ ⟨hu0, hut1⟩ (by have := mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) hd; linarith)).le
    have hle : ‖η s‖ ≤ 2 * ρ := by
      by_cases hs1 : (s : ℝ) = 1
      · rw [show s = 1 from Subtype.ext hs1, η.target, hnorm_t1]
      · exact (hlt_t1 _ ⟨hu0, hu1⟩ (by have := mul_lt_mul_of_pos_right (lt_of_le_of_ne s.2.2 hs1) hd; linarith)).le
    exact ⟨by rw [← hnorm_eq] at hge; simpa [a, Real.log_exp] using log_le_log hρ hge,
           by rw [← hnorm_eq] at hle; have hlog := log_le_log (exp_pos _) hle; rwa [Real.log_exp] at hlog⟩
  · intro s hs0 hs1
    have hnorm_eq : Real.exp (σ s).re = ‖η s‖ := (norm_exp (σ s)).symm.trans (congrArg (‖·‖) (hL_exp s))
    have hd : 0 < t₁ - t₀ := sub_pos.mpr ht01
    have hu0 : 0 ≤ t₀ + (s : ℝ) * (t₁ - t₀) := add_nonneg ht₀_mem.1.1 (mul_nonneg s.2.1 hd.le)
    have hut1 : t₀ + (s : ℝ) * (t₁ - t₀) ≤ t₁ := by have := mul_le_of_le_one_left hd.le s.2.2; linarith
    have hu1 : t₀ + (s : ℝ) * (t₁ - t₀) ≤ 1 := hut1.trans ht₁_mem.1.2
    have hgt : ρ < ‖η s‖ := hgt_t0 _ ⟨hu0, hut1⟩ (by have := mul_pos hs0 hd; linarith)
    have hlt : ‖η s‖ < 2 * ρ := hlt_t1 _ ⟨hu0, hu1⟩ (by have := mul_lt_mul_of_pos_right hs1 hd; linarith)
    exact ⟨by rw [← hnorm_eq] at hgt; simpa [a, Real.log_exp] using log_lt_log hρ hgt,
           by rw [← hnorm_eq] at hlt; have hlog := log_lt_log (exp_pos _) hlt; rwa [Real.log_exp] at hlog⟩
  · intro s
    have hd : 0 < t₁ - t₀ := sub_pos.mpr ht01
    have hu0 : 0 ≤ t₀ + (s : ℝ) * (t₁ - t₀) := add_nonneg ht₀_mem.1.1 (mul_nonneg s.2.1 hd.le)
    have hu1 : t₀ + (s : ℝ) * (t₁ - t₀) ≤ 1 := by
      have := mul_le_of_le_one_left hd.le s.2.2; linarith [ht₁_mem.1.2]
    let uI : UI := ⟨t₀ + (s : ℝ) * (t₁ - t₀), hu0, hu1⟩
    have hs_sh := hα_shell (uiS uI)
    refine ⟨α_fun (uiS uI), hs_sh.1, hs_sh.2.1, hs_sh.2.2, ?_⟩
    change γ_fun uI = q + exp (L s)
    have hLs := hL_exp s; change exp (L s) = γ_fun uI - q at hLs
    rw [hLs]; ring
noncomputable def expLocalHomeo (c : ℂ) : OpenPartialHomeomorph ℂ ℂ where
  toFun := exp
  invFun w := c + Complex.log (w * exp (-c))
  source := { z : ℂ | |(z - c).im| < π / 2 }
  target := { w : ℂ | 0 < (w * exp (-c)).re }
  map_source' z hz := by
    change 0 < (exp z * exp (-c)).re
    rw [← exp_add, show z + -c = z - c by ring, exp_re]
    exact mul_pos (exp_pos _) (cos_pos_of_mem_Ioo (abs_lt.mp hz))
  map_target' w hw := by
    change |(c + Complex.log (w * exp (-c)) - c).im| < π / 2
    rw [add_sub_cancel_left, log_im]
    exact abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  left_inv' z hz := by
    change |(z - c).im| < π / 2 at hz
    have hlt := abs_lt.mp hz
    rw [← exp_add, show z + -c = z - c by ring,
      log_exp (by linarith [pi_pos]) (by linarith [pi_pos])]
    ring
  right_inv' w hw := by
    change 0 < (w * exp (-c)).re at hw
    have hne : w * exp (-c) ≠ 0 := fun h => by rw [h] at hw; simp at hw
    rw [exp_add, exp_log hne, mul_comm (exp c), mul_assoc,
      ← exp_add, neg_add_cancel, exp_zero, mul_one]
  open_source := isOpen_lt (continuous_abs.comp (continuous_im.comp (continuous_id.sub continuous_const))) continuous_const
  open_target := isOpen_lt continuous_const (continuous_re.comp (continuous_id.mul continuous_const))
  continuousOn_toFun := continuous_exp.continuousOn
  continuousOn_invFun := continuousOn_const.add fun w hw => by
    change 0 < (w * exp (-c)).re at hw
    have hne : w * exp (-c) ≠ 0 := fun h => by rw [h] at hw; simp at hw
    have hmul : ContinuousAt (fun u : ℂ => u * exp (-c)) w := continuousAt_id.mul continuousAt_const
    have hre : ContinuousAt (fun u : ℂ => Real.log ‖u * exp (-c)‖) w :=
      ContinuousAt.comp (f := fun u : ℂ => ‖u * exp (-c)‖) (g := Real.log)
        (continuousAt_log (norm_ne_zero_iff.mpr hne)) (continuous_norm.continuousAt.comp hmul)
    have him : ContinuousAt (fun u : ℂ => (u * exp (-c)).arg) w :=
      ContinuousAt.comp (f := fun u : ℂ => u * exp (-c)) (g := Complex.arg)
        (continuousAt_arg (Or.inl hw)) hmul
    have hsum : ContinuousAt (fun u : ℂ => (Real.log ‖u * exp (-c)‖ : ℂ) + ((u * exp (-c)).arg : ℂ) * I) w :=
      (continuous_ofReal.continuousAt.comp hre).add
        ((continuous_ofReal.continuousAt.comp him).mul continuousAt_const)
    exact (hsum.congr (Eventually.of_forall fun u => by
      apply Complex.ext <;> simp [log_re, log_im])).continuousWithinAt
lemma lift_im_le_of_wind
    {K U : Set ℂ} {q : ℂ} {a b y₁ y₂ y_hi M₀ M t_ex : ℝ}
    (hUK : U ⊆ K) (hab : a < b) (hM₀_gt_hi : y_hi < M₀) (hM₀_lt_M : M₀ < M)
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    (hσ_U : ∀ s : UI, q + exp (σ s) ∈ U)
    (hσ_re_bd : ∀ s : UI, a ≤ (σ s).re ∧ (σ s).re ≤ b)
    (hσ_re_int : ∀ s : UI, 0 < (s : ℝ) → (s : ℝ) < 1 → a < (σ s).re ∧ (σ s).re < b)
    (hσ_im_hi : ∀ s : UI, (σ s).im ≤ y_hi)
    (hy₁_hi : y₁ ≤ y_hi) (hy₂_hi : y₂ ≤ y_hi)
    (τ : C(UI, ℂ)) (ht_ex_le1 : t_ex ≤ 1)
    (hτ0_re1 : a < (τ 0).re) (hτ0_re2 : (τ 0).re < b) (hτ0_im_M : (τ 0).im < M)
    (hτ0_wind : wind (closeTop (M := M) σ) (τ 0) = 0)
    (hre_in : ∀ t : UI, (t : ℝ) < t_ex → a < (τ t).re ∧ (τ t).re < b)
    (hτ_Kc : ∀ t : UI, q + exp (τ t) ∈ Kᶜ)
    {t : UI} (ht_le : (t : ℝ) ≤ t_ex) :
    (τ t).im ≤ M₀ := by
  have hM_gt_hi : y_hi < M := lt_trans hM₀_gt_hi hM₀_lt_M
  have hτ0_im_hi : (τ 0).im ≤ y_hi := by
    by_contra hgt; push Not at hgt
    have h1 := wind_closeTop_eq_one_near_top (M := M) (M₀ := (y_hi + (τ 0).im) / 2) hab σ
      (fun s h0 h1 => (hσ_re_int s h0 h1).1) (fun s => (hσ_re_bd s).1)
      (fun s => by linarith [hσ_im_hi s]) (by linarith) (by linarith)
      (by linarith) hτ0_re1 hτ0_re2 (by linarith) hτ0_im_M
    omega
  by_contra hgt; push Not at hgt
  let clamp (u : ℝ) : UI := ⟨min 1 (max 0 u), cM _⟩
  have hclamp_cont : Continuous clamp := hcU
  let T : Set ℝ := { s ∈ Icc (0 : ℝ) t_ex | M₀ ≤ (τ (clamp s)).im }
  have hT_ne : T.Nonempty := ⟨t.1, ⟨t.2.1, ht_le⟩, by
    have hc : clamp t.1 = t := Subtype.ext (by change min 1 (max 0 t.1) = t.1; rw [max_eq_right t.2.1, min_eq_right t.2.2])
    rw [hc]; exact hgt.le⟩
  have hT_cl : IsClosed T :=
    isClosed_Icc.inter (isClosed_le continuous_const (continuous_im.comp (τ.continuous.comp hclamp_cont)))
  let s_top : ℝ := sInf T
  have hs_top_mem : s_top ∈ T := hT_cl.csInf_mem hT_ne ⟨0, fun s hs => hs.1.1⟩
  let s_topI : UI := ⟨s_top, ⟨hs_top_mem.1.1, hs_top_mem.1.2.trans ht_ex_le1⟩⟩
  have hcl_stop : clamp s_top = s_topI := Subtype.ext (by
    change min 1 (max 0 s_top) = s_top; rw [max_eq_right s_topI.2.1, min_eq_right s_topI.2.2])
  have hs_top_ge : M₀ ≤ (τ s_topI).im := by
    have h2 : M₀ ≤ (τ (clamp s_top)).im := hs_top_mem.2
    rwa [hcl_stop] at h2
  have hs_top_pos : 0 < s_top := lt_of_le_of_ne hs_top_mem.1.1 fun h0 => by
    have : s_topI = 0 := Subtype.ext h0.symm
    rw [this] at hs_top_ge; linarith
  have hno_above {u : ℝ} (hu0 : 0 ≤ u) (hu_lt_s : u < s_top) (hu_le_ex : u ≤ t_ex) :
      (τ (clamp u)).im ≤ M₀ := by
    by_contra hg; push Not at hg
    have hm : u ∈ T := ⟨⟨hu0, hu_le_ex⟩, hg.le⟩
    linarith [csInf_le ⟨0, fun w hw => hw.1.1⟩ hm]
  have harc_disj {s : ℝ} (hs0 : 0 ≤ s) (hs_lt_ex : s < t_ex) (hs_le_s : s ≤ s_top)
      (hstop_le : s = s_top → (τ (clamp s_top)).im ≤ M₀) :
      Disjoint ((fun u : ℝ => τ (clamp u)) '' Icc 0 s) (range (closeTop (M := M) σ)) := by
    rw [disjoint_left]
    rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩ ⟨v, hv⟩
    let uI : UI := clamp u
    have huI_val : (uI : ℝ) = u := by
      change min 1 (max 0 u) = u
      rw [max_eq_right hu0, min_eq_right (hu1.trans (hs_lt_ex.le.trans ht_ex_le1))]
    have huI_lt : (uI : ℝ) < t_ex := by rw [huI_val]; linarith
    have huI_im : (τ uI).im ≤ M₀ := by
      by_cases he : u = s_top
      · have hcl_val : (clamp s_top : ℝ) = s_top := congrArg Subtype.val hcl_stop
        have hsub : uI = clamp s_top := Subtype.ext (huI_val.trans (he.trans hcl_val.symm))
        rw [hsub]; exact hstop_le (le_antisymm hs_le_s (he ▸ hu1))
      · exact hno_above hu0 (lt_of_le_of_ne (hu1.trans hs_le_s) he) (huI_val ▸ huI_lt.le)
    rcases closeTop_range_subset (M := M) σ v with ((⟨w, hw⟩ | ⟨w, hw⟩) | ⟨w, hw⟩) | ⟨w, hw⟩
    · have heq : σ w = τ uI := by rw [hw]; exact hv
      exact hτ_Kc uI (hUK (heq ▸ hσ_U w))
    · have := congrArg Complex.re (hw.trans hv); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith [(hre_in uI huI_lt).2]
    · have := congrArg Complex.im (hw.trans hv); rw [segPath_im_eq_of_eq (by simp)] at this; simp at this; linarith [hM₀_lt_M]
    · have := congrArg Complex.re (hw.trans hv); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith [(hre_in uI huI_lt).1]
  have hcl0 : clamp 0 = 0 := Subtype.ext (by change min 1 (max 0 0) = 0; norm_num)
  have hwind_zero {s : ℝ} (hs0 : 0 ≤ s) (hs_lt_ex : s < t_ex) (hs_le_s : s ≤ s_top)
      (hstop_le : s = s_top → (τ (clamp s_top)).im ≤ M₀) :
      wind (closeTop (M := M) σ) (τ (clamp s)) = 0 :=
    (wind_eq_on_connected _ ((convex_Icc 0 s).isPreconnected.image _ (τ.continuous.comp hclamp_cont).continuousOn)
      (harc_disj hs0 hs_lt_ex hs_le_s hstop_le).subset_compl_right
      ⟨s, ⟨hs0, le_refl _⟩, rfl⟩ ⟨0, ⟨le_refl _, hs0⟩, by change τ (clamp 0) = τ 0; rw [hcl0]⟩).trans hτ0_wind
  have hcontra_at {s : ℝ} (hs0 : 0 ≤ s) (hs_lt_ex : s < t_ex) (hs_le_s : s ≤ s_top)
      (hmid : (y_hi + M₀) / 2 < (τ (clamp s)).im) (hstop_le : s = s_top → (τ (clamp s_top)).im ≤ M₀) :
      False := by
    let sI : UI := clamp s
    have hsI_val : (sI : ℝ) = s := by
      change min 1 (max 0 s) = s
      rw [max_eq_right hs0, min_eq_right (hs_lt_ex.le.trans ht_ex_le1)]
    have hsI_lt : (sI : ℝ) < t_ex := by rw [hsI_val]; exact hs_lt_ex
    have hsI_im : (τ sI).im ≤ M₀ := by
      by_cases he : s = s_top
      · exact (congrArg (fun x => (τ (clamp x)).im) he) ▸ hstop_le he
      · exact hno_above hs0 (lt_of_le_of_ne hs_le_s he) hs_lt_ex.le
    have h1 := wind_closeTop_eq_one_near_top (M := M) (M₀ := (y_hi + M₀) / 2) hab σ
      (fun u h0 h1 => (hσ_re_int u h0 h1).1) (fun u => (hσ_re_bd u).1)
      (fun u => by linarith [hσ_im_hi u]) (by linarith) (by linarith)
      (by linarith) (hre_in sI hsI_lt).1 (hre_in sI hsI_lt).2 hmid (by linarith)
    have h0 := hwind_zero hs0 hs_lt_ex hs_le_s hstop_le
    change wind (closeTop (M := M) σ) (τ (clamp s)) = 1 at h1
    omega
  have hc : ContinuousAt (fun s : ℝ => (τ (clamp s)).im) s_top :=
    (continuous_im.comp (τ.continuous.comp hclamp_cont)).continuousAt
  by_cases heq : s_top = t_ex
  · have hgt_mid : (y_hi + M₀) / 2 < (τ (clamp s_top)).im := by rw [hcl_stop]; linarith
    have hev_im : ∀ᶠ s : ℝ in 𝓝[<] s_top, (y_hi + M₀) / 2 < (τ (clamp s)).im :=
      (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s_top))).eventually (Ioi_mem_nhds hgt_mid)
    obtain ⟨s, ⟨hs0, hs1⟩, him⟩ := (Eventually.and (Ioo_mem_nhdsLT hs_top_pos) hev_im).exists
    exact hcontra_at hs0.le (heq ▸ hs1) hs1.le him (fun h => absurd h (ne_of_lt hs1))
  · have hs_top_lt : s_top < t_ex := lt_of_le_of_ne hs_top_mem.1.2 heq
    have hs_top_im : (τ s_topI).im = M₀ := by
      refine le_antisymm ?_ hs_top_ge
      by_contra hg; push Not at hg
      have hgt_cl : M₀ < (τ (clamp s_top)).im := by rwa [hcl_stop]
      have hev_im : ∀ᶠ s : ℝ in 𝓝[<] s_top, M₀ < (τ (clamp s)).im :=
        (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s_top))).eventually (Ioi_mem_nhds hgt_cl)
      obtain ⟨s, ⟨hs0, hs1⟩, him⟩ := (Eventually.and (Ioo_mem_nhdsLT hs_top_pos) hev_im).exists
      linarith [hno_above hs0.le hs1 (hs1.le.trans hs_top_lt.le)]
    exact hcontra_at hs_top_mem.1.1 hs_top_lt (le_refl _) (by rw [hcl_stop, hs_top_im]; linarith)
      (fun _ => by rw [hcl_stop, hs_top_im])
lemma arc_disj_closeTop
    {K U : Set ℂ} {q : ℂ} {a b y₁ y₂ M₀ M : ℝ}
    (hUK : U ⊆ K) (hM₀_lt_M : M₀ < M)
    (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I))
    (hσ_U : ∀ s : UI, q + exp (σ s) ∈ U)
    (τ : C(UI, ℂ)) (t : UI)
    (hre : ∀ u : UI, (u : ℝ) ≤ (t : ℝ) → a < (τ u).re ∧ (τ u).re < b)
    (him : ∀ u : UI, (u : ℝ) ≤ (t : ℝ) → (τ u).im ≤ M₀)
    (hKc : ∀ u : UI, q + exp (τ u) ∈ Kᶜ) :
    Disjoint ((fun u : ℝ => τ ⟨min 1 (max 0 u), cM _⟩) '' Icc 0 t.1)
      (range (closeTop (M := M) σ)) := by
  rw [disjoint_left]
  rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩ ⟨v, hv⟩
  let uI : UI := ⟨min 1 (max 0 u), cM _⟩
  have huI_val : (uI : ℝ) = u := by
    change min 1 (max 0 u) = u
    rw [max_eq_right hu0, min_eq_right (hu1.trans t.2.2)]
  have huI_le : (uI : ℝ) ≤ (t : ℝ) := huI_val.le.trans hu1
  have huI_re := hre uI huI_le
  have huI_im := him uI huI_le
  rcases closeTop_range_subset (M := M) σ v with ((⟨w, hw⟩ | ⟨w, hw⟩) | ⟨w, hw⟩) | ⟨w, hw⟩
  · have heq : σ w = τ uI := by rw [hw]; exact hv
    exact hKc uI (hUK (heq ▸ hσ_U w))
  · have := congrArg Complex.re (hw.trans hv); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith [huI_re.2]
  · have := congrArg Complex.im (hw.trans hv); rw [segPath_im_eq_of_eq (by simp)] at this; simp at this; linarith [hM₀_lt_M]
  · have := congrArg Complex.re (hw.trans hv); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith [huI_re.1]
lemma strip_run_contradiction
    {K : Set ℂ} {q : ℂ} {y_lo y_hi M₀ M α β : ℝ}
    (hKc : IsCompact K) (hKloc : LocallyPathConnectedSpace K)
    (hM_gt_hi : y_hi < M) (hM₀_lt_M : M₀ < M)
    (hαβ : α < β)
    (hφmap : ℂ → ℂ) (hφ_cont : Continuous hφmap) (hφ_inv : Involutive hφmap)
    (z₁ z₂ w₁ w₂ : ℕ → ℝ)
    (γ : ∀ j, Path ((α : ℂ) + (z₁ j : ℂ) * I) ((β : ℂ) + (z₂ j : ℂ) * I))
    (η : ∀ j, Path ((α : ℂ) + (w₁ j : ℂ) * I) ((β : ℂ) + (w₂ j : ℂ) * I))
    (hγ_im : ∀ j (s : UI), y_lo ≤ (γ j s).im ∧ (γ j s).im ≤ y_hi)
    (hγ_re : ∀ j (s : UI), α ≤ (γ j s).re ∧ (γ j s).re ≤ β)
    (hγ_re_int : ∀ j (s : UI), 0 < (s : ℝ) → (s : ℝ) < 1 → α < (γ j s).re ∧ (γ j s).re < β)
    (hγ_K : ∀ j (s : UI), q + exp (hφmap (γ j s)) ∈ K)
    (hη_im : ∀ j (s : UI), (η j s).im ≤ M₀)
    (hη_re : ∀ j (s : UI), α ≤ (η j s).re ∧ (η j s).re ≤ β)
    (hη_re_int : ∀ j (s : UI), 0 < (s : ℝ) → (s : ℝ) < 1 → α < (η j s).re ∧ (η j s).re < β)
    (hη_Kc : ∀ j (s : UI), q + exp (hφmap (η j s)) ∈ Kᶜ)
    (hbetween : ∀ j₁ j₂, j₁ < j₂ → (z₁ j₁ < w₁ j₁ ∧ w₁ j₁ < z₁ j₂) ∨ (z₁ j₂ < w₁ j₁ ∧ w₁ j₁ < z₁ j₁)) :
    False := by
  classical
  let α_mid : ℝ := (α + β) / 2
  have hαm_gt : α < α_mid := by dsimp [α_mid]; linarith
  have hαm_lt : α_mid < β := by dsimp [α_mid]; linarith
  have hu_ex (j : ℕ) : ∃ s : UI, (γ j s).re = α_mid := by
    have h0 : (γ j 0).re < α_mid := by rw [(γ j).source]; simpa using hαm_gt
    have h1 : α_mid < (γ j 1).re := by rw [(γ j).target]; simpa using hαm_lt
    let clamp (x : ℝ) : UI := ⟨min 1 (max 0 x), cM _⟩
    have hc0 : clamp 0 = 0 := Subtype.ext (by simp [clamp])
    have hc1 : clamp 1 = 1 := Subtype.ext (by simp [clamp])
    have hf_cont : Continuous (fun x : ℝ => (γ j (clamp x)).re) :=
      continuous_re.comp ((γ j).continuous.comp
        (hcU))
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      hf_cont.continuousOn (show α_mid ∈ Icc ((γ j (clamp 0)).re) ((γ j (clamp 1)).re) by
        rw [hc0, hc1]; exact ⟨h0.le, h1.le⟩)
    exact ⟨clamp s, hs⟩
  choose s_seq hs_re using hu_ex
  have hs_int (j : ℕ) : 0 < (s_seq j : ℝ) ∧ (s_seq j : ℝ) < 1 := by
    refine ⟨lt_of_le_of_ne (s_seq j).2.1 fun h0 => ?_, lt_of_le_of_ne (s_seq j).2.2 fun h1 => ?_⟩
    · have := hs_re j; rw [show s_seq j = 0 from Subtype.ext h0.symm, (γ j).source] at this; simp at this; linarith
    · have := hs_re j; rw [show s_seq j = 1 from Subtype.ext h1, (γ j).target] at this; simp at this; linarith
  obtain ⟨y_star, hy_star, ψ_sub, hψ_mono, hψ_tend⟩ :=
    (isCompact_Icc (a := y_lo) (b := y_hi)).isSeqCompact (fun j => hγ_im j (s_seq j))
  let z_star : ℂ := (α_mid : ℂ) + (y_star : ℂ) * I
  have hz_tend : Tendsto (fun j => γ (ψ_sub j) (s_seq (ψ_sub j))) atTop (𝓝 z_star) := by
    have hre_t : Tendsto (fun j => (γ (ψ_sub j) (s_seq (ψ_sub j))).re) atTop (𝓝 α_mid) := by
      simpa [hs_re] using tendsto_const_nhds
    exact ((continuous_ofReal.continuousAt.tendsto.comp hre_t).add
      ((continuous_ofReal.continuousAt.tendsto.comp hψ_tend).mul tendsto_const_nhds)).congr
        fun j => by apply Complex.ext <;> simp
  let w_star : ℂ := q + exp (hφmap z_star)
  have hw_star_K : w_star ∈ K := hKc.isClosed.mem_of_tendsto
    (((continuous_const.add (continuous_exp.comp hφ_cont)).continuousAt.tendsto).comp hz_tend)
    (Eventually.of_forall fun j => hγ_K (ψ_sub j) (s_seq (ψ_sub j)))
  let hloc := expLocalHomeo (hφmap z_star)
  have hmem_src : hφmap z_star ∈ hloc.source := by change |(hφmap z_star - hφmap z_star).im| < π / 2; simp [pi_pos]
  let hφ_homeo : ℂ ≃ₜ ℂ := ⟨⟨hφmap, hφmap, hφ_inv, hφ_inv⟩, hφ_cont, hφ_cont⟩
  let box : Set ℂ := { z | α < z.re ∧ z.re < β ∧ z.im < M }
  have hopen_box : IsOpen box :=
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter
        (isOpen_lt continuous_im continuous_const))
  let B_src : Set ℂ := hφmap '' (box ∩ hφmap ⁻¹' hloc.source)
  have hB_open : IsOpen B_src := hφ_homeo.isOpenMap _ (hopen_box.inter (hloc.open_source.preimage hφ_cont))
  have hB_sub : B_src ⊆ hloc.source := by rintro _ ⟨z, ⟨_, hz⟩, rfl⟩; exact hz
  let O : Set ℂ := (q + ·) '' (hloc '' B_src)
  have hO_open : IsOpen O := (Homeomorph.addLeft q).isOpenMap _ (hloc.isOpen_image_of_subset_source hB_open hB_sub)
  have hw_O : w_star ∈ O := ⟨_, ⟨hφmap z_star, ⟨z_star, ⟨⟨by simp [z_star]; exact hαm_gt, by simp [z_star]; exact hαm_lt, by simp [z_star]; exact lt_of_le_of_lt hy_star.2 hM_gt_hi⟩, hmem_src⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨V, ⟨hV_open, hwV, hV_conn⟩, hV_sub⟩ :=
    (isOpen_isPathConnected_basis (⟨w_star, hw_star_K⟩ : K)).mem_iff.mp
      ((hO_open.preimage continuous_subtype_val).mem_nhds hw_O)
  have hV_ball : ∃ r > 0, K ∩ ball w_star r ⊆ Subtype.val '' V := by
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hV_open
    have hw_W : w_star ∈ W := show (⟨w_star, hw_star_K⟩ : K) ∈ Subtype.val ⁻¹' W by rw [hW_eq]; exact hwV
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open w_star hw_W
    exact ⟨r, hr, fun z ⟨hzK, hzb⟩ => ⟨⟨z, hzK⟩, hW_eq ▸ hball hzb, rfl⟩⟩
  obtain ⟨r_V, hr_V, hVr⟩ := hV_ball
  have ht_w : Tendsto (fun j => q + exp (hφmap (γ (ψ_sub j) (s_seq (ψ_sub j))))) atTop (𝓝 w_star) :=
    ((continuous_const.add (continuous_exp.comp hφ_cont)).continuousAt.tendsto).comp hz_tend
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp ht_w r_V hr_V
  have ht_src : ∀ᶠ j in atTop, hφmap (γ (ψ_sub j) (s_seq (ψ_sub j))) ∈ hloc.source :=
    (hφ_cont.continuousAt.tendsto.comp hz_tend).eventually (hloc.open_source.mem_nhds hmem_src)
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp ht_src
  let N : ℕ := max N1 N2
  let j₁ : ℕ := ψ_sub N
  let j₂ : ℕ := ψ_sub (N + 1)
  have hj_lt : j₁ < j₂ := hψ_mono (Nat.lt_succ_self N)
  let u₁ : ℂ := γ j₁ (s_seq j₁)
  let u₂ : ℂ := γ j₂ (s_seq j₂)
  have hu₁_src : hφmap u₁ ∈ hloc.source := hN2 N (le_max_right _ _)
  have hu₂_src : hφmap u₂ ∈ hloc.source := hN2 (N + 1) (le_trans (le_max_right _ _) (Nat.le_succ N))
  have hu₁_V : q + exp (hφmap u₁) ∈ Subtype.val '' V :=
    hVr ⟨hγ_K j₁ (s_seq j₁), hN1 N (le_max_left _ _)⟩
  have hu₂_V : q + exp (hφmap u₂) ∈ Subtype.val '' V :=
    hVr ⟨hγ_K j₂ (s_seq j₂), hN1 (N + 1) (le_trans (le_max_left _ _) (Nat.le_succ N))⟩
  obtain ⟨⟨v₁, hv₁K⟩, hv₁V, hv₁eq⟩ := hu₁_V
  obtain ⟨⟨v₂, hv₂K⟩, hv₂V, hv₂eq⟩ := hu₂_V
  obtain ⟨β_K, hβV⟩ := hV_conn.joinedIn ⟨v₁, hv₁K⟩ hv₁V ⟨v₂, hv₂K⟩ hv₂V
  have hβ_sub : ∀ t, (β_K t).1 - q ∈ hloc '' B_src := fun t => by
    obtain ⟨y, hy, hyeq⟩ := hV_sub (hβV t)
    exact (show (β_K t).1 - q = y by linear_combination -hyeq) ▸ hy
  have hβ_tgt : ∀ t, (β_K t).1 - q ∈ hloc.target := fun t => by
    obtain ⟨x, hx, hxe⟩ := hβ_sub t; rw [← hxe]; exact hloc.map_source (hB_sub hx)
  let g (t : UI) : ℂ := hφmap (hloc.symm ((β_K t).1 - q))
  have hg_cont : Continuous g := hφ_cont.comp (hloc.continuousOn_symm.comp_continuous
    ((continuous_subtype_val.comp β_K.continuous).sub continuous_const) hβ_tgt)
  have hg_mem : ∀ t, g t ∈ box ∧ q + exp (hφmap (g t)) ∈ K := fun t => by
    obtain ⟨x, hx, hxe⟩ := hβ_sub t
    have hsym : hloc.symm ((β_K t).1 - q) = x := by rw [← hxe]; exact hloc.left_inv (hB_sub hx)
    obtain ⟨z, ⟨hzbox, _⟩, rfl⟩ := hx
    refine ⟨by simpa [g, hsym, hφ_inv z] using hzbox, ?_⟩
    have hrig : exp (hφmap (g t)) = (β_K t).1 - q := by
      change hloc (hφmap (g t)) = (β_K t).1 - q
      rw [show hφmap (g t) = hloc.symm ((β_K t).1 - q) from by dsimp only [g]; exact hφ_inv _]
      exact hloc.right_inv (hβ_tgt t)
    rw [hrig, add_sub_cancel]; exact (β_K t).2
  have hg0 : g 0 = u₁ := by
    have hv : (β_K 0).1 - q = exp (hφmap u₁) := by rw [show (β_K 0).1 = v₁ from congrArg Subtype.val β_K.source]; linear_combination hv₁eq
    change hφmap (hloc.symm ((β_K 0).1 - q)) = u₁
    rw [hv, show exp (hφmap u₁) = hloc (hφmap u₁) from rfl, hloc.left_inv hu₁_src, hφ_inv u₁]
  have hg1 : g 1 = u₂ := by
    have hv : (β_K 1).1 - q = exp (hφmap u₂) := by rw [show (β_K 1).1 = v₂ from congrArg Subtype.val β_K.target]; linear_combination hv₂eq
    change hφmap (hloc.symm ((β_K 1).1 - q)) = u₂
    rw [hv, show exp (hφmap u₂) = hloc (hφmap u₂) from rfl, hloc.left_inv hu₂_src, hφ_inv u₂]
  let Λ := closeTop (M := M) (η j₁)
  have hdisj_of_box (S : Set ℂ) (hSb : ∀ z ∈ S, z ∈ box ∧ q + exp (hφmap z) ∈ K) :
      Disjoint S (range Λ) := by
    rw [disjoint_left]
    rintro z hz ⟨u, hu⟩
    obtain ⟨⟨hr1, hr2, him⟩, hK⟩ := hSb z hz
    rcases closeTop_range_subset (M := M) (η j₁) u with ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩) | ⟨v, hv⟩
    · exact hη_Kc j₁ v (by rw [hv, hu]; exact hK)
    · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
    · have := congrArg Complex.im (hv.trans hu); rw [segPath_im_eq_of_eq (by simp)] at this; simp at this; linarith
    · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
  have heq_u : wind Λ u₁ = wind Λ u₂ :=
    wind_eq_on_connected Λ (isPreconnected_range hg_cont)
      (hdisj_of_box (range g) (by rintro _ ⟨t, rfl⟩; exact hg_mem t)).subset_compl_right
      ⟨0, hg0⟩ ⟨1, hg1⟩
  have hγ_wind_eq (j : ℕ) (val : ℤ)
      (hev : ∀ᶠ z : ℂ in 𝓝 ((α : ℂ) + (z₁ j : ℂ) * I), α < z.re → wind Λ z = val) :
      wind Λ (γ j (s_seq j)) = val := by
    let S_int : Set ℂ := γ j '' { s : UI | 0 < (s : ℝ) ∧ (s : ℝ) < 1 }
    have hconn_j : IsPreconnected S_int := by
      let img_eq : S_int = (fun x : ℝ => γ j ⟨min 1 (max 0 x), cM _⟩) '' Ioo 0 1 := by
        ext z; constructor
        · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
          exact ⟨s.1, ⟨h0, h1⟩, congrArg _ (Subtype.ext (by change min 1 (max 0 s.1) = s.1; rw [max_eq_right h0.le, min_eq_right h1.le]))⟩
        · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
          exact ⟨⟨min 1 (max 0 x), _⟩, ⟨by simp [max_eq_right h0.le, min_eq_right h1.le, h0], by simp [max_eq_right h0.le, min_eq_right h1.le, h1]⟩, rfl⟩
      rw [img_eq]
      exact (convex_Ioo (0 : ℝ) 1).isPreconnected.image _
        ((γ j).continuous.comp (hcU)).continuousOn
    have hdisj_j : Disjoint S_int (range Λ) :=
      hdisj_of_box S_int (by rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩; exact ⟨⟨(hγ_re_int j s hs0 hs1).1, (hγ_re_int j s hs0 hs1).2, lt_of_le_of_lt (hγ_im j s).2 hM_gt_hi⟩, hγ_K j s⟩)
    have hc0 : ContinuousAt (fun x : ℝ => γ j ⟨min 1 (max 0 x), cM _⟩) 0 :=
      ((γ j).continuous.comp (hcU)).continuousAt
    obtain ⟨x, ⟨hx0, hx1⟩, hwx⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
      ((hc0.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa [(γ j).source] using hev))).exists
    let s₀ : UI := ⟨min 1 (max 0 x), cM _⟩
    have hs₀_int : 0 < (s₀ : ℝ) ∧ (s₀ : ℝ) < 1 := ⟨by simp [s₀, max_eq_right hx0.le, min_eq_right hx1.le, hx0], by simp [s₀, max_eq_right hx0.le, min_eq_right hx1.le, hx1]⟩
    exact (wind_eq_on_connected Λ hconn_j hdisj_j.subset_compl_right ⟨s_seq j, hs_int j, rfl⟩ ⟨s₀, hs₀_int, rfl⟩).trans
      (hwx (hγ_re_int j s₀ hs₀_int.1 hs₀_int.2).1)
  rcases hbetween j₁ j₂ hj_lt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hw1 := hγ_wind_eq j₁ 0
      ((wind_closeTop_eq_zero_near_left_pt (M := M) hαβ (η j₁)
        (fun s h0 h1 => (hη_re_int j₁ s h0 h1).1) (fun s => (hη_re j₁ s).1) h1
        (by have := hη_im j₁ 0; rw [(η j₁).source] at this; simp at this; linarith [hM₀_lt_M])).mono fun _ h _ => h)
    have hw2 := hγ_wind_eq j₂ 1
      (wind_closeTop_eq_one_near_left_pt (M := M) hαβ (η j₁)
        (fun s h0 h1 => (hη_re_int j₁ s h0 h1).1) (fun s => (hη_re j₁ s).1) h2
        (lt_of_le_of_lt (by have := hγ_im j₂ 0; rw [(γ j₂).source] at this; simpa using this.2) hM_gt_hi))
    change wind Λ u₁ = 0 at hw1; change wind Λ u₂ = 1 at hw2; omega
  · have hw1 := hγ_wind_eq j₁ 1
      (wind_closeTop_eq_one_near_left_pt (M := M) hαβ (η j₁)
        (fun s h0 h1 => (hη_re_int j₁ s h0 h1).1) (fun s => (hη_re j₁ s).1) h2
        (lt_of_le_of_lt (by have := hγ_im j₁ 0; rw [(γ j₁).source] at this; simpa using this.2) hM_gt_hi))
    have hw2 := hγ_wind_eq j₂ 0
      ((wind_closeTop_eq_zero_near_left_pt (M := M) hαβ (η j₁)
        (fun s h0 h1 => (hη_re_int j₁ s h0 h1).1) (fun s => (hη_re j₁ s).1) h1
        (by have := hη_im j₁ 0; rw [(η j₁).source] at this; simp at this; linarith [hM₀_lt_M])).mono fun _ h _ => h)
    change wind Λ u₁ = 1 at hw1; change wind Λ u₂ = 0 at hw2; omega
lemma strip_exit_left
    {τ : C(UI, ℂ)}
    {K U : Set ℂ} {q : ℂ} {a a_L a_R b y_lo y_hi M₀ M : ℝ}
    {y₁s y₂s : ℕ → ℝ}
    (hUK : U ⊆ K) (hab : a < b)
    (haL_gt : a < a_L) (haR_lt : a_R < b)
    (hM₀_gt_hi : y_hi < M₀) (hM₀_lt_M : M₀ < M)
    (σs : ∀ idx, Path ((a : ℂ) + (y₁s idx : ℂ) * I) ((b : ℂ) + (y₂s idx : ℂ) * I))
    (hσs_U : ∀ idx (s : UI), q + exp (σs idx s) ∈ U)
    (hσs_re_bd : ∀ idx (s : UI), a ≤ (σs idx s).re ∧ (σs idx s).re ≤ b)
    (hσs_re_int : ∀ idx (s : UI), 0 < (s : ℝ) → (s : ℝ) < 1 → a < (σs idx s).re ∧ (σs idx s).re < b)
    (hy₁s_im_bdd : ∀ idx, y_lo ≤ y₁s idx ∧ y₁s idx ≤ y_hi)
    (hy₂s_im_bdd : ∀ idx, y_lo ≤ y₂s idx ∧ y₂s idx ≤ y_hi)
    (i_lo i_hi : ℕ)
    (hqk_gt : a_L < (τ 0).re) (hqk_lt : (τ 0).re < a_R)
    (t_ex : ℝ) (ht_ex_pos : 0 < t_ex) (ht_ex_le1 : t_ex ≤ 1)
    (hre_in : ∀ t : UI, (t : ℝ) < t_ex → a < (τ t).re ∧ (τ t).re < b)
    (hτ_im_le : ∀ t : UI, (t : ℝ) ≤ t_ex → (τ t).im ≤ M₀)
    (hτ_Kc' : ∀ t : UI, q + exp (τ t) ∈ Kᶜ)
    (hτ_in_Rk : ∀ t : UI, (t : ℝ) < t_ex →
      a < (τ t).re ∧ (τ t).re < b ∧ (τ t).im < M ∧
      τ t ∉ range (closeTop (M := M) (σs i_lo)) ∧
      τ t ∉ range (closeTop (M := M) (σs i_hi)) ∧
      wind (closeTop (M := M) (σs i_lo)) (τ t) = 1 ∧
      wind (closeTop (M := M) (σs i_hi)) (τ t) = 0)
    (hleft : (τ ⟨t_ex, ⟨ht_ex_pos.le, ht_ex_le1⟩⟩).re ≤ a) :
    ∃ (yL yR : ℝ) (η : Path ((a : ℂ) + (yL : ℂ) * I) ((a_L : ℂ) + (yR : ℂ) * I)),
      y₁s i_lo < yL ∧ yL < y₁s i_hi ∧
      (∀ t : UI, a ≤ (η t).re ∧ (η t).re ≤ a_L) ∧
      (∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a < (η t).re ∧ (η t).re < a_L) ∧
      (∀ t : UI, (η t).im ≤ M₀) ∧
      (∀ t : UI, q + exp (η t) ∈ Kᶜ) := by
  let t_exI : UI := ⟨t_ex, ⟨ht_ex_pos.le, ht_ex_le1⟩⟩
  have ht_ex_mem_1 : t_ex ∈ Icc (0 : ℝ) 1 := ⟨ht_ex_pos.le, ht_ex_le1⟩
  have hcl_ex : (⟨min 1 (max 0 t_ex), cM _⟩ : UI) = t_exI :=
    Subtype.ext (by change min 1 (max 0 t_ex) = t_ex; rw [max_eq_right t_exI.2.1, min_eq_right t_exI.2.2])
  have hre_ex : (τ t_exI).re = a := by
    refine le_antisymm (hleft) ?_
    have hc : ContinuousAt (fun s : ℝ => (τ ⟨min 1 (max 0 s), cM _⟩).re) t_ex :=
      (continuous_re.comp (τ.continuous.comp (hcU))).continuousAt
    have htend : Tendsto (fun s : ℝ => (τ ⟨min 1 (max 0 s), cM _⟩).re) (𝓝[<] t_ex) (𝓝 (τ t_exI).re) := by
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t_ex))
      rwa [hcl_ex] at ht
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT ht_ex_pos] with s ⟨hs0, hs1⟩
    exact (hre_in ⟨min 1 (max 0 s), cM _⟩ (by simp [max_eq_right hs0.le, min_eq_right (hs1.le.trans t_exI.2.2), hs1])).1.le
  let yL : ℝ := (τ t_exI).im
  have hyL_gt : y₁s (i_lo) < yL := by
    have hne : yL ≠ y₁s (i_lo) := fun he =>
      hτ_Kc' t_exI (hUK (by
        have : τ t_exI = σs (i_lo) 0 := by rw [(σs (i_lo)).source]; apply Complex.ext <;> simp [hre_ex, yL, he]
        rw [this]; exact hσs_U (i_lo) 0))
    refine lt_of_le_of_ne ?_ hne.symm
    by_contra hlt; push Not at hlt
    have hev := wind_closeTop_eq_zero_near_left_pt (M := M) hab (σs (i_lo))
      (fun s h0 h1 => (hσs_re_int (i_lo) s h0 h1).1) (fun s => (hσs_re_bd (i_lo) s).1)
      hlt (by linarith [(hy₁s_im_bdd (i_lo)).2])
    have hc : ContinuousAt (fun s : ℝ => τ ⟨min 1 (max 0 s), cM _⟩) t_ex :=
      (τ.continuous.comp (hcU)).continuousAt
    obtain ⟨s, ⟨hs0, hs1⟩, hw0⟩ := (Eventually.and (Ioo_mem_nhdsLT ht_ex_pos)
      ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t_ex))).eventually (by
        have heq : τ t_exI = (a : ℂ) + (yL : ℂ) * I := by apply Complex.ext <;> simp [hre_ex, yL]
        have h := hev; rw [← heq] at h; rwa [hcl_ex]))).exists
    have hw1 := (hτ_in_Rk ⟨min 1 (max 0 s), cM _⟩ (by simp [max_eq_right hs0.le, min_eq_right (hs1.le.trans t_exI.2.2), hs1])).2.2.2.2.2.1
    omega
  have hyL_lt : yL < y₁s (i_hi) := by
    have hne : yL ≠ y₁s (i_hi) := fun he =>
      hτ_Kc' t_exI (hUK (by
        have : τ t_exI = σs (i_hi) 0 := by rw [(σs (i_hi)).source]; apply Complex.ext <;> simp [hre_ex, yL, he]
        rw [this]; exact hσs_U (i_hi) 0))
    refine lt_of_le_of_ne ?_ hne
    by_contra hgt; push Not at hgt
    have hev := wind_closeTop_eq_one_near_left_pt (M := M) hab (σs (i_hi))
      (fun s h0 h1 => (hσs_re_int (i_hi) s h0 h1).1) (fun s => (hσs_re_bd (i_hi) s).1)
      hgt (lt_of_le_of_lt (hτ_im_le t_exI le_rfl) hM₀_lt_M)
    have hc : ContinuousAt (fun s : ℝ => τ ⟨min 1 (max 0 s), cM _⟩) t_ex :=
      (τ.continuous.comp (hcU)).continuousAt
    obtain ⟨s, ⟨hs0, hs1⟩, hw1'⟩ := (Eventually.and (Ioo_mem_nhdsLT ht_ex_pos)
      ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t_ex))).eventually (by
        have heq : τ t_exI = (a : ℂ) + (yL : ℂ) * I := by apply Complex.ext <;> simp [hre_ex, yL]
        have h := hev; rw [← heq] at h; rwa [hcl_ex]))).exists
    let sI : UI := ⟨min 1 (max 0 s), cM _⟩
    have hsI_lt : (sI : ℝ) < t_ex := by simp [sI, max_eq_right hs0.le, min_eq_right (hs1.le.trans t_exI.2.2), hs1]
    have hw1 : wind (closeTop (M := M) (σs i_hi)) (τ sI) = 1 := hw1' (hre_in sI hsI_lt).1
    have hw0 : wind (closeTop (M := M) (σs i_hi)) (τ sI) = 0 := (hτ_in_Rk sI hsI_lt).2.2.2.2.2.2
    omega
  let S_mid : Set ℝ := { s ∈ Icc (0 : ℝ) t_ex | a_L ≤ (τ ⟨min 1 (max 0 s), cM _⟩).re }
  have hSmid_cl : IsClosed S_mid :=
    isClosed_Icc.inter (isClosed_le continuous_const (continuous_re.comp (τ.continuous.comp (hcU))))
  let s_mid : ℝ := sSup S_mid
  have hs_mid_mem : s_mid ∈ S_mid := hSmid_cl.csSup_mem ⟨0, ⟨le_refl _, ht_ex_mem_1.1⟩, by simpa using hqk_gt.le⟩ ⟨t_ex, fun s hs => hs.1.2⟩
  have hs_mid_lt : s_mid < t_ex := lt_of_le_of_ne hs_mid_mem.1.2 fun heq => by
    have : a_L ≤ (τ t_exI).re := by simpa [heq, t_exI, min_eq_right t_exI.2.2, max_eq_right t_exI.2.1] using hs_mid_mem.2
    linarith
  let s_midI : UI := ⟨s_mid, ⟨hs_mid_mem.1.1, hs_mid_mem.1.2.trans ht_ex_mem_1.2⟩⟩
  have hs_mid_re : (τ s_midI).re = a_L := by
    refine le_antisymm ?_ (by have h := hs_mid_mem.2; have hcm : (⟨min 1 (max 0 s_mid), cM _⟩ : UI) = s_midI := Subtype.ext (by change min 1 (max 0 s_mid) = s_mid; rw [max_eq_right s_midI.2.1, min_eq_right s_midI.2.2]); rwa [hcm] at h)
    by_contra hgt; push Not at hgt
    have hc : ContinuousAt (fun s : ℝ => (τ ⟨min 1 (max 0 s), cM _⟩).re) s_mid :=
      (continuous_re.comp (τ.continuous.comp (hcU))).continuousAt
    obtain ⟨s, ⟨hs0, hs1⟩, hre⟩ := (Eventually.and (Ioo_mem_nhdsGT hs_mid_lt)
      ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s_mid))).eventually (Ioi_mem_nhds (by simpa [s_midI, min_eq_right s_midI.2.2, max_eq_right s_midI.2.1] using hgt)))).exists
    have hmemS : s ∈ S_mid := ⟨⟨hs_mid_mem.1.1.trans hs0.le, hs1.le⟩, hre.le⟩
    have := le_csSup ⟨t_ex, fun u hu => hu.1.2⟩ hmemS
    linarith
  let η : Path ((a : ℂ) + (yL : ℂ) * I) ((a_L : ℂ) + ((τ s_midI).im : ℂ) * I) :=
    { toFun := fun s => τ ⟨t_ex - (s : ℝ) * (t_ex - s_mid),
        ⟨by nlinarith [hs_mid_mem.1.1, s.2.2], by nlinarith [ht_ex_mem_1.2, s.2.1]⟩⟩
      continuous_toFun := τ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      source' := by apply Complex.ext <;> simp [t_exI, hre_ex, yL]
      target' := by apply Complex.ext <;> simp [s_midI, hs_mid_re] }
  refine ⟨yL, (τ s_midI).im, η, hyL_gt, hyL_lt, ?_, ?_, ?_, ?_⟩
  · intro s; constructor
    · by_cases h0 : (s : ℝ) = 0
      · rw [show s = 0 from Subtype.ext h0, η.source]; simp
      · exact (hre_in _ (by nlinarith [lt_of_le_of_ne s.2.1 (Ne.symm h0)])).1.le
    · by_cases h1 : (s : ℝ) = 1
      · rw [show s = 1 from Subtype.ext h1, η.target]; simp
      · by_contra hg; push Not at hg
        have hs_gt : s_mid < t_ex - (s : ℝ) * (t_ex - s_mid) := by nlinarith [lt_of_le_of_ne s.2.2 h1]
        have h0le : 0 ≤ t_ex - (s : ℝ) * (t_ex - s_mid) := by nlinarith [hs_mid_mem.1.1, s.2.2]
        have h1le : t_ex - (s : ℝ) * (t_ex - s_mid) ≤ 1 := by nlinarith [ht_ex_mem_1.2, s.2.1]
        have hm : t_ex - (s : ℝ) * (t_ex - s_mid) ∈ S_mid :=
          ⟨⟨by linarith [hs_mid_mem.1.1], by nlinarith [s.2.1]⟩, by
            have hsub : (⟨min 1 (max 0 (t_ex - (s : ℝ) * (t_ex - s_mid))), cM _⟩ : UI) =
                ⟨t_ex - (s : ℝ) * (t_ex - s_mid), ⟨h0le, h1le⟩⟩ := Subtype.ext (by simp [min_eq_right h1le, max_eq_right h0le])
            change a_L ≤ (τ ⟨min 1 (max 0 (t_ex - (s : ℝ) * (t_ex - s_mid))), cM _⟩).re
            rw [hsub]; exact hg.le⟩
        exact not_le_of_gt hs_gt (le_csSup ⟨t_ex, fun u hu => hu.1.2⟩ hm)
  · intro s hs0 hs1; constructor
    · exact (hre_in _ (by nlinarith)).1
    · by_contra hg; push Not at hg
      have hs_gt : s_mid < t_ex - (s : ℝ) * (t_ex - s_mid) := by nlinarith
      have h0le : 0 ≤ t_ex - (s : ℝ) * (t_ex - s_mid) := by nlinarith [hs_mid_mem.1.1, s.2.2]
      have h1le : t_ex - (s : ℝ) * (t_ex - s_mid) ≤ 1 := by nlinarith [ht_ex_mem_1.2, s.2.1]
      have hm : t_ex - (s : ℝ) * (t_ex - s_mid) ∈ S_mid :=
        ⟨⟨by linarith [hs_mid_mem.1.1], by nlinarith⟩, by
          have hsub : (⟨min 1 (max 0 (t_ex - (s : ℝ) * (t_ex - s_mid))), cM _⟩ : UI) =
              ⟨t_ex - (s : ℝ) * (t_ex - s_mid), ⟨h0le, h1le⟩⟩ := Subtype.ext (by simp [min_eq_right h1le, max_eq_right h0le])
          change a_L ≤ (τ ⟨min 1 (max 0 (t_ex - (s : ℝ) * (t_ex - s_mid))), cM _⟩).re
          rw [hsub]; exact hg⟩
      exact not_le_of_gt hs_gt (le_csSup ⟨t_ex, fun u hu => hu.1.2⟩ hm)
  · intro s; exact hτ_im_le _ (by nlinarith [s.2.1])
  · intro s; exact hτ_Kc' _
lemma strip_exit_right
    {τ : C(UI, ℂ)}
    {K U : Set ℂ} {q : ℂ} {a a_L a_R b y_lo y_hi M₀ M : ℝ}
    {y₁s y₂s : ℕ → ℝ}
    (hUK : U ⊆ K) (hab : a < b)
    (haL_gt : a < a_L) (haR_lt : a_R < b)
    (hM₀_gt_hi : y_hi < M₀) (hM₀_lt_M : M₀ < M)
    (σs : ∀ idx, Path ((a : ℂ) + (y₁s idx : ℂ) * I) ((b : ℂ) + (y₂s idx : ℂ) * I))
    (hσs_U : ∀ idx (s : UI), q + exp (σs idx s) ∈ U)
    (hσs_re_bd : ∀ idx (s : UI), a ≤ (σs idx s).re ∧ (σs idx s).re ≤ b)
    (hσs_re_int : ∀ idx (s : UI), 0 < (s : ℝ) → (s : ℝ) < 1 → a < (σs idx s).re ∧ (σs idx s).re < b)
    (hy₁s_im_bdd : ∀ idx, y_lo ≤ y₁s idx ∧ y₁s idx ≤ y_hi)
    (hy₂s_im_bdd : ∀ idx, y_lo ≤ y₂s idx ∧ y₂s idx ≤ y_hi)
    (i_lo i_hi : ℕ)
    (hqk_gt : a_L < (τ 0).re) (hqk_lt : (τ 0).re < a_R)
    (t_ex : ℝ) (ht_ex_pos : 0 < t_ex) (ht_ex_le1 : t_ex ≤ 1)
    (hre_in : ∀ t : UI, (t : ℝ) < t_ex → a < (τ t).re ∧ (τ t).re < b)
    (hτ_im_le : ∀ t : UI, (t : ℝ) ≤ t_ex → (τ t).im ≤ M₀)
    (hτ_Kc' : ∀ t : UI, q + exp (τ t) ∈ Kᶜ)
    (hτ_in_Rk : ∀ t : UI, (t : ℝ) < t_ex →
      a < (τ t).re ∧ (τ t).re < b ∧ (τ t).im < M ∧
      τ t ∉ range (closeTop (M := M) (σs i_lo)) ∧
      τ t ∉ range (closeTop (M := M) (σs i_hi)) ∧
      wind (closeTop (M := M) (σs i_lo)) (τ t) = 1 ∧
      wind (closeTop (M := M) (σs i_hi)) (τ t) = 0)
    (hright : b ≤ (τ ⟨t_ex, ⟨ht_ex_pos.le, ht_ex_le1⟩⟩).re) :
    ∃ (yL yR : ℝ) (η : Path ((a_R : ℂ) + (yL : ℂ) * I) ((b : ℂ) + (yR : ℂ) * I)),
      y₂s i_lo < yR ∧ yR < y₂s i_hi ∧
      (∀ t : UI, a_R ≤ (η t).re ∧ (η t).re ≤ b) ∧
      (∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a_R < (η t).re ∧ (η t).re < b) ∧
      (∀ t : UI, (η t).im ≤ M₀) ∧
      (∀ t : UI, q + exp (η t) ∈ Kᶜ) := by
  let t_exI : UI := ⟨t_ex, ⟨ht_ex_pos.le, ht_ex_le1⟩⟩
  have ht_ex_mem_1 : t_ex ∈ Icc (0 : ℝ) 1 := ⟨ht_ex_pos.le, ht_ex_le1⟩
  have hcl_ex : (⟨min 1 (max 0 t_ex), cM _⟩ : UI) = t_exI :=
    Subtype.ext (by change min 1 (max 0 t_ex) = t_ex; rw [max_eq_right t_exI.2.1, min_eq_right t_exI.2.2])
  have hre_ex : (τ t_exI).re = b := by
    refine le_antisymm ?_ (hright)
    have hc : ContinuousAt (fun s : ℝ => (τ ⟨min 1 (max 0 s), cM _⟩).re) t_ex :=
      (continuous_re.comp (τ.continuous.comp (hcU))).continuousAt
    have htend : Tendsto (fun s : ℝ => (τ ⟨min 1 (max 0 s), cM _⟩).re) (𝓝[<] t_ex) (𝓝 (τ t_exI).re) := by
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t_ex))
      rwa [hcl_ex] at ht
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT ht_ex_pos] with s ⟨hs0, hs1⟩
    exact (hre_in ⟨min 1 (max 0 s), cM _⟩ (by simp [max_eq_right hs0.le, min_eq_right (hs1.le.trans t_exI.2.2), hs1])).2.le
  let yR : ℝ := (τ t_exI).im
  have hσ_r_re (idx : ℕ) : ∀ s : UI, 0 < (s : ℝ) → (s : ℝ) < 1 → -b < (reflectPath (σs idx) s).re :=
    fun s h0 h1 => by
      have := (hσs_re_int idx (uiS s) (by change 0 < 1 - (s : ℝ); linarith) (by change 1 - (s : ℝ) < 1; linarith)).2
      simp [reflectPath]; linarith
  have hσ_r_ge (idx : ℕ) : ∀ s : UI, -b ≤ (reflectPath (σs idx) s).re :=
    fun s => by simp [reflectPath]; linarith [(hσs_re_bd idx (uiS s)).2]
  have hyR_gt : y₂s (i_lo) < yR := by
    have hne : yR ≠ y₂s (i_lo) := fun he =>
      hτ_Kc' t_exI (hUK (by
        have : τ t_exI = σs (i_lo) 1 := by rw [(σs (i_lo)).target]; apply Complex.ext <;> simp [hre_ex, yR, he]
        rw [this]; exact hσs_U (i_lo) 1))
    refine lt_of_le_of_ne ?_ hne.symm
    by_contra hlt; push Not at hlt
    have hev := wind_closeTop_eq_zero_near_left_pt (M := M) (by linarith : -b < -a) (reflectPath (σs (i_lo)))
      (hσ_r_re (i_lo)) (hσ_r_ge (i_lo)) hlt (by linarith [(hy₂s_im_bdd (i_lo)).2])
    have hc : ContinuousAt (fun s : ℝ => reflectH (τ ⟨min 1 (max 0 s), cM _⟩)) t_ex :=
      (reflectH_continuous.comp (τ.continuous.comp (hcU))).continuousAt
    obtain ⟨s, ⟨hs0, hs1⟩, hw0⟩ := (Eventually.and (Ioo_mem_nhdsLT ht_ex_pos)
      ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t_ex))).eventually (by
        have heq : reflectH (τ t_exI) = ((-b : ℝ) : ℂ) + (yR : ℂ) * I := by apply Complex.ext <;> simp [hre_ex, yR]
        have h := hev; rw [← heq] at h; rwa [hcl_ex]))).exists
    let sI : UI := ⟨min 1 (max 0 s), cM _⟩
    have hsI_lt : (sI : ℝ) < t_ex := by simp [sI, max_eq_right hs0.le, min_eq_right (hs1.le.trans t_exI.2.2), hs1]
    have hmem := hτ_in_Rk sI hsI_lt
    have hwr := wind_closeTop_reflectPath (M := M) (σs (i_lo)) (fun t h => hmem.2.2.2.1 ⟨t, h⟩)
    change wind (closeTop (M := M) (reflectPath (σs i_lo))) (reflectH (τ sI)) = 0 at hw0
    change wind (closeTop (M := M) (reflectPath (σs i_lo))) (reflectH (τ sI)) = wind (closeTop (M := M) (σs i_lo)) (τ sI) at hwr
    rw [hw0, hmem.2.2.2.2.2.1] at hwr
    exact absurd hwr (by norm_num)
  have hyR_lt : yR < y₂s (i_hi) := by
    have hne : yR ≠ y₂s (i_hi) := fun he =>
      hτ_Kc' t_exI (hUK (by
        have : τ t_exI = σs (i_hi) 1 := by rw [(σs (i_hi)).target]; apply Complex.ext <;> simp [hre_ex, yR, he]
        rw [this]; exact hσs_U (i_hi) 1))
    refine lt_of_le_of_ne ?_ hne
    by_contra hgt; push Not at hgt
    have hev := wind_closeTop_eq_one_near_left_pt (M := M) (by linarith : -b < -a) (reflectPath (σs (i_hi)))
      (hσ_r_re (i_hi)) (hσ_r_ge (i_hi)) hgt (lt_of_le_of_lt (hτ_im_le t_exI le_rfl) hM₀_lt_M)
    have hc : ContinuousAt (fun s : ℝ => reflectH (τ ⟨min 1 (max 0 s), cM _⟩)) t_ex :=
      (reflectH_continuous.comp (τ.continuous.comp (hcU))).continuousAt
    obtain ⟨s, ⟨hs0, hs1⟩, hw1'⟩ := (Eventually.and (Ioo_mem_nhdsLT ht_ex_pos)
      ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t_ex))).eventually (by
        have heq : reflectH (τ t_exI) = ((-b : ℝ) : ℂ) + (yR : ℂ) * I := by apply Complex.ext <;> simp [hre_ex, yR]
        have h := hev; rw [← heq] at h; rwa [hcl_ex]))).exists
    let sI : UI := ⟨min 1 (max 0 s), cM _⟩
    have hsI_lt : (sI : ℝ) < t_ex := by simp [sI, max_eq_right hs0.le, min_eq_right (hs1.le.trans t_exI.2.2), hs1]
    have hmem := hτ_in_Rk sI hsI_lt
    have hw1 : wind (closeTop (M := M) (reflectPath (σs i_hi))) (reflectH (τ sI)) = 1 := hw1' (by simp; exact hmem.2.1)
    have hwr := wind_closeTop_reflectPath (M := M) (σs (i_hi)) (fun t h => hmem.2.2.2.2.1 ⟨t, h⟩)
    change wind (closeTop (M := M) (reflectPath (σs i_hi))) (reflectH (τ sI)) = wind (closeTop (M := M) (σs i_hi)) (τ sI) at hwr
    rw [hw1, hmem.2.2.2.2.2.2] at hwr
    exact absurd hwr (by norm_num)
  let S_mid : Set ℝ := { s ∈ Icc (0 : ℝ) t_ex | (τ ⟨min 1 (max 0 s), cM _⟩).re ≤ a_R }
  have hSmid_cl : IsClosed S_mid :=
    isClosed_Icc.inter (isClosed_le (continuous_re.comp (τ.continuous.comp (hcU))) continuous_const)
  let s_mid : ℝ := sSup S_mid
  have hs_mid_mem : s_mid ∈ S_mid := hSmid_cl.csSup_mem ⟨0, ⟨le_refl _, ht_ex_mem_1.1⟩, by simpa using hqk_lt.le⟩ ⟨t_ex, fun s hs => hs.1.2⟩
  have hs_mid_lt : s_mid < t_ex := lt_of_le_of_ne hs_mid_mem.1.2 fun heq => by
    have : (τ t_exI).re ≤ a_R := by simpa [heq, t_exI, min_eq_right t_exI.2.2, max_eq_right t_exI.2.1] using hs_mid_mem.2
    linarith
  let s_midI : UI := ⟨s_mid, ⟨hs_mid_mem.1.1, hs_mid_mem.1.2.trans ht_ex_mem_1.2⟩⟩
  have hs_mid_re : (τ s_midI).re = a_R := by
    refine le_antisymm (by have h := hs_mid_mem.2; have hcm : (⟨min 1 (max 0 s_mid), cM _⟩ : UI) = s_midI := Subtype.ext (by change min 1 (max 0 s_mid) = s_mid; rw [max_eq_right s_midI.2.1, min_eq_right s_midI.2.2]); rwa [hcm] at h) ?_
    by_contra hlt; push Not at hlt
    have hc : ContinuousAt (fun s : ℝ => (τ ⟨min 1 (max 0 s), cM _⟩).re) s_mid :=
      (continuous_re.comp (τ.continuous.comp (hcU))).continuousAt
    obtain ⟨s, ⟨hs0, hs1⟩, hre⟩ := (Eventually.and (Ioo_mem_nhdsGT hs_mid_lt)
      ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s_mid))).eventually (Iio_mem_nhds (by simpa [s_midI, min_eq_right s_midI.2.2, max_eq_right s_midI.2.1] using hlt)))).exists
    have hmemS : s ∈ S_mid := ⟨⟨hs_mid_mem.1.1.trans hs0.le, hs1.le⟩, hre.le⟩
    have := le_csSup ⟨t_ex, fun u hu => hu.1.2⟩ hmemS
    linarith
  let η : Path ((a_R : ℂ) + ((τ s_midI).im : ℂ) * I) ((b : ℂ) + (yR : ℂ) * I) :=
    { toFun := fun s => τ ⟨s_mid + (s : ℝ) * (t_ex - s_mid),
        ⟨by have := mul_nonneg s.2.1 (sub_nonneg.mpr hs_mid_lt.le); linarith [hs_mid_mem.1.1],
         by have := mul_le_of_le_one_left (sub_nonneg.mpr hs_mid_lt.le) s.2.2; linarith [ht_ex_mem_1.2]⟩⟩
      continuous_toFun := τ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      source' := by apply Complex.ext <;> simp [s_midI, hs_mid_re]
      target' := by apply Complex.ext <;> simp [t_exI, hre_ex, yR] }
  refine ⟨(τ s_midI).im, yR, η, hyR_gt, hyR_lt, ?_, ?_, ?_, ?_⟩
  · intro s
    have hd_pos : 0 < t_ex - s_mid := sub_pos.mpr hs_mid_lt
    have hm_le_ex : (s : ℝ) * (t_ex - s_mid) ≤ t_ex - s_mid := mul_le_of_le_one_left hd_pos.le s.2.2
    have hm_ge0 : 0 ≤ (s : ℝ) * (t_ex - s_mid) := mul_nonneg s.2.1 hd_pos.le
    constructor
    · by_cases h0 : (s : ℝ) = 0
      · rw [show s = 0 from Subtype.ext h0, η.source]; simp
      · by_contra hlt; push Not at hlt
        have hpos : 0 < (s : ℝ) * (t_ex - s_mid) := mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm h0)) hd_pos
        have hs_gt : s_mid < s_mid + (s : ℝ) * (t_ex - s_mid) := by linarith
        have h0le : 0 ≤ s_mid + (s : ℝ) * (t_ex - s_mid) := by linarith [hs_mid_mem.1.1]
        have h1le : s_mid + (s : ℝ) * (t_ex - s_mid) ≤ 1 := by linarith [ht_ex_mem_1.2]
        have hm : s_mid + (s : ℝ) * (t_ex - s_mid) ∈ S_mid :=
          ⟨⟨h0le, by linarith⟩, by
            have hsub : (⟨min 1 (max 0 (s_mid + (s : ℝ) * (t_ex - s_mid))), cM _⟩ : UI) =
                ⟨s_mid + (s : ℝ) * (t_ex - s_mid), ⟨h0le, h1le⟩⟩ := Subtype.ext (by simp [min_eq_right h1le, max_eq_right h0le])
            change (τ ⟨min 1 (max 0 (s_mid + (s : ℝ) * (t_ex - s_mid))), cM _⟩).re ≤ a_R
            rw [hsub]; exact hlt.le⟩
        exact not_le_of_gt hs_gt (le_csSup ⟨t_ex, fun u hu => hu.1.2⟩ hm)
    · by_cases h1 : (s : ℝ) = 1
      · rw [show s = 1 from Subtype.ext h1, η.target]; simp
      · have hlt_ex : (s : ℝ) * (t_ex - s_mid) < t_ex - s_mid := by
          have := mul_lt_mul_of_pos_right (lt_of_le_of_ne s.2.2 h1) hd_pos; linarith
        exact (hre_in _ (by change s_mid + (s : ℝ) * (t_ex - s_mid) < t_ex; linarith)).2.le
  · intro s hs0 hs1
    have hd_pos : 0 < t_ex - s_mid := sub_pos.mpr hs_mid_lt
    have hm_pos : 0 < (s : ℝ) * (t_ex - s_mid) := mul_pos hs0 hd_pos
    have hm_lt : (s : ℝ) * (t_ex - s_mid) < t_ex - s_mid := by
      have := mul_lt_mul_of_pos_right hs1 hd_pos; linarith
    constructor
    · by_contra hlt; push Not at hlt
      have hs_gt : s_mid < s_mid + (s : ℝ) * (t_ex - s_mid) := by linarith
      have h0le : 0 ≤ s_mid + (s : ℝ) * (t_ex - s_mid) := by linarith [hs_mid_mem.1.1]
      have h1le : s_mid + (s : ℝ) * (t_ex - s_mid) ≤ 1 := by linarith [ht_ex_mem_1.2]
      have hm : s_mid + (s : ℝ) * (t_ex - s_mid) ∈ S_mid :=
        ⟨⟨h0le, by linarith⟩, by
          have hsub : (⟨min 1 (max 0 (s_mid + (s : ℝ) * (t_ex - s_mid))), cM _⟩ : UI) =
              ⟨s_mid + (s : ℝ) * (t_ex - s_mid), ⟨h0le, h1le⟩⟩ := Subtype.ext (by simp [min_eq_right h1le, max_eq_right h0le])
          change (τ ⟨min 1 (max 0 (s_mid + (s : ℝ) * (t_ex - s_mid))), cM _⟩).re ≤ a_R
          rw [hsub]; exact hlt⟩
      exact not_le_of_gt hs_gt (le_csSup ⟨t_ex, fun u hu => hu.1.2⟩ hm)
    · exact (hre_in _ (by change s_mid + (s : ℝ) * (t_ex - s_mid) < t_ex; linarith)).2
  · intro s
    have hm_le : (s : ℝ) * (t_ex - s_mid) ≤ t_ex - s_mid := mul_le_of_le_one_left (sub_nonneg.mpr hs_mid_lt.le) s.2.2
    exact hτ_im_le _ (by change s_mid + (s : ℝ) * (t_ex - s_mid) ≤ t_ex; linarith)
  · intro s; exact hτ_Kc' _
lemma strip_exit_from_lift
    {K U : Set ℂ} {q qk : ℂ} {a a_L a_R b y_lo y_hi M₀ M : ℝ}
    {y₁s y₂s : ℕ → ℝ}
    (hUK : U ⊆ K) (hab : a < b)
    (haL_gt : a < a_L) (haR_lt : a_R < b)
    (hM₀_gt_hi : y_hi < M₀) (hM₀_lt_M : M₀ < M)
    (σs : ∀ idx, Path ((a : ℂ) + (y₁s idx : ℂ) * I) ((b : ℂ) + (y₂s idx : ℂ) * I))
    (hσs_U : ∀ idx (s : UI), q + exp (σs idx s) ∈ U)
    (hσs_re_bd : ∀ idx (s : UI), a ≤ (σs idx s).re ∧ (σs idx s).re ≤ b)
    (hσs_re_int : ∀ idx (s : UI), 0 < (s : ℝ) → (s : ℝ) < 1 → a < (σs idx s).re ∧ (σs idx s).re < b)
    (hσs_im_bdd : ∀ idx (s : UI), y_lo ≤ (σs idx s).im ∧ (σs idx s).im ≤ y_hi)
    (hy₁s_im_bdd : ∀ idx, y_lo ≤ y₁s idx ∧ y₁s idx ≤ y_hi)
    (hy₂s_im_bdd : ∀ idx, y_lo ≤ y₂s idx ∧ y₂s idx ≤ y_hi)
    (i_lo i_hi : ℕ)
    (hqk_re1 : a < qk.re) (hqk_re2 : qk.re < b) (hqk_im : qk.im < M)
    (hqk_gt : a_L < qk.re) (hqk_lt : qk.re < a_R)
    (hqk_wlo : wind (closeTop (M := M) (σs i_lo)) qk = 1)
    (hqk_whi : wind (closeTop (M := M) (σs i_hi)) qk = 0)
    (τ : C(UI, ℂ)) (hτ0 : τ 0 = qk)
    (hτ_Kc' : ∀ t : UI, q + exp (τ t) ∈ Kᶜ)
    (hτ1_gt : b < (τ 1).re) :
    (∃ (yL yR : ℝ) (η : Path ((a : ℂ) + (yL : ℂ) * I) ((a_L : ℂ) + (yR : ℂ) * I)),
      y₁s i_lo < yL ∧ yL < y₁s i_hi ∧
      (∀ t : UI, a ≤ (η t).re ∧ (η t).re ≤ a_L) ∧
      (∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a < (η t).re ∧ (η t).re < a_L) ∧
      (∀ t : UI, (η t).im ≤ M₀) ∧
      (∀ t : UI, q + exp (η t) ∈ Kᶜ)) ∨
    (∃ (yL yR : ℝ) (η : Path ((a_R : ℂ) + (yL : ℂ) * I) ((b : ℂ) + (yR : ℂ) * I)),
      y₂s i_lo < yR ∧ yR < y₂s i_hi ∧
      (∀ t : UI, a_R ≤ (η t).re ∧ (η t).re ≤ b) ∧
      (∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a_R < (η t).re ∧ (η t).re < b) ∧
      (∀ t : UI, (η t).im ≤ M₀) ∧
      (∀ t : UI, q + exp (η t) ∈ Kᶜ)) := by
  let Rk : Set ℂ :=
    { z | a < z.re ∧ z.re < b ∧ z.im < M ∧
      z ∉ range (closeTop (M := M) (σs i_lo)) ∧
      z ∉ range (closeTop (M := M) (σs i_hi)) ∧
      wind (closeTop (M := M) (σs i_lo)) z = 1 ∧
      wind (closeTop (M := M) (σs i_hi)) z = 0 }
  let E : Set ℝ := { t ∈ Icc (0 : ℝ) 1 |
    let z := τ ⟨min 1 (max 0 t), cM _⟩
    z.re ≤ a ∨ b ≤ z.re }
  have hE_ne : E.Nonempty := ⟨1, ⟨zero_le_one, le_refl _⟩, Or.inr (by simpa using hτ1_gt.le)⟩
  have hE_cl : IsClosed E :=
    isClosed_Icc.inter ((isClosed_le (continuous_re.comp (τ.continuous.comp (hcU))) continuous_const).union
      (isClosed_le continuous_const (continuous_re.comp (τ.continuous.comp (hcU)))))
  let t_ex : ℝ := sInf E
  have ht_ex_mem : t_ex ∈ E := hE_cl.csInf_mem hE_ne ⟨0, fun t ht => ht.1.1⟩
  let t_exI : UI := ⟨t_ex, ht_ex_mem.1⟩
  have ht_ex_pos : 0 < t_ex := lt_of_le_of_ne ht_ex_mem.1.1 fun h0 => by
    have heq0 : (⟨min 1 (max 0 t_ex), cM _⟩ : UI) = 0 :=
      Subtype.ext (by change min 1 (max 0 t_ex) = 0; rw [← h0]; norm_num)
    have h2 := ht_ex_mem.2
    dsimp only [E, mem_setOf_eq] at h2
    rw [heq0, hτ0] at h2
    rcases h2 with h | h <;> linarith [hqk_re1, hqk_re2]
  have hre_in : ∀ t : UI, (t : ℝ) < t_ex → a < (τ t).re ∧ (τ t).re < b := by
    intro t hlt; by_contra hbad; push Not at hbad
    have hm : (t : ℝ) ∈ E := ⟨t.2, by
      have heq : min 1 (max 0 (t : ℝ)) = (t : ℝ) := by rw [max_eq_right t.2.1, min_eq_right t.2.2]
      by_cases h1 : (τ t).re ≤ a
      · left; simpa [heq] using h1
      · right; simpa [heq] using hbad (lt_of_not_ge h1)⟩
    exact not_le_of_gt hlt (csInf_le ⟨0, fun s hs => hs.1.1⟩ hm)
  have hτ_not_lo : ∀ t, τ t ∉ range (closeTop (M := M) (σs (i_lo))) → True := fun _ _ => trivial
  have hτ_im_le : ∀ t : UI, (t : ℝ) ≤ t_ex → (τ t).im ≤ M₀ := fun t ht_le =>
    lift_im_le_of_wind hUK hab hM₀_gt_hi hM₀_lt_M (σs (i_hi))
      (hσs_U (i_hi)) (hσs_re_bd (i_hi)) (hσs_re_int (i_hi))
      (fun s => (hσs_im_bdd (i_hi) s).2) (hy₁s_im_bdd (i_hi)).2 (hy₂s_im_bdd (i_hi)).2
      τ ht_ex_mem.1.2 (by rw [hτ0]; exact hqk_re1) (by rw [hτ0]; exact hqk_re2) (by rw [hτ0]; exact hqk_im)
      (by rw [hτ0]; exact hqk_whi) hre_in hτ_Kc' ht_le
  have hτ_in_Rk : ∀ t : UI, (t : ℝ) < t_ex → τ t ∈ Rk := by
    intro t ht_lt
    have harc_disj (idx : ℕ) : Disjoint ((fun u : ℝ => τ ⟨min 1 (max 0 u), cM _⟩) '' Icc 0 t.1)
        (range (closeTop (M := M) (σs idx))) :=
      arc_disj_closeTop hUK hM₀_lt_M (σs idx) (hσs_U idx) τ t
        (fun u hu => hre_in u (lt_of_le_of_lt hu ht_lt))
        (fun u hu => hτ_im_le u (hu.trans ht_lt.le))
        hτ_Kc'
    have hconn := (convex_Icc (0 : ℝ) t.1).isPreconnected.image
      (fun u : ℝ => τ ⟨min 1 (max 0 u), cM _⟩)
      (τ.continuous.comp (hcU)).continuousOn
    have hpt_t : τ t ∈ (fun u : ℝ => τ ⟨min 1 (max 0 u), cM _⟩) '' Icc 0 t.1 := by
      refine ⟨t.1, ⟨t.2.1, le_refl _⟩, ?_⟩
      exact congrArg τ (Subtype.ext (by change min 1 (max 0 t.1) = t.1; rw [max_eq_right t.2.1, min_eq_right t.2.2]))
    have hpt_0 : qk ∈ (fun u : ℝ => τ ⟨min 1 (max 0 u), cM _⟩) '' Icc 0 t.1 := by
      refine ⟨0, ⟨le_refl _, t.2.1⟩, ?_⟩
      have hz0 : (⟨min 1 (max 0 (0 : ℝ)), cM _⟩ : UI) = 0 :=
        Subtype.ext (by change min 1 (max 0 (0 : ℝ)) = 0; norm_num)
      exact (congrArg τ hz0).trans hτ0
    refine ⟨(hre_in t ht_lt).1, (hre_in t ht_lt).2, lt_of_le_of_lt (hτ_im_le t ht_lt.le) hM₀_lt_M,
      fun hm => disjoint_left.mp (harc_disj (i_lo)) hpt_t hm,
      fun hm => disjoint_left.mp (harc_disj (i_hi)) hpt_t hm,
      (wind_eq_on_connected _ hconn (harc_disj (i_lo)).subset_compl_right hpt_t hpt_0).trans hqk_wlo,
      (wind_eq_on_connected _ hconn (harc_disj (i_hi)).subset_compl_right hpt_t hpt_0).trans hqk_whi⟩
  rcases ht_ex_mem.2 with hleft | hright
  · left
    have hcl_ex : (⟨min 1 (max 0 t_ex), cM _⟩ : UI) = t_exI :=
      Subtype.ext (by change min 1 (max 0 t_ex) = t_ex; rw [max_eq_right t_exI.2.1, min_eq_right t_exI.2.2])
    have hl : (τ t_exI).re ≤ a := by
      change (τ ⟨min 1 (max 0 t_ex), cM _⟩).re ≤ a at hleft
      rwa [hcl_ex] at hleft
    exact strip_exit_left hUK hab haL_gt haR_lt hM₀_gt_hi hM₀_lt_M
      σs hσs_U hσs_re_bd hσs_re_int hy₁s_im_bdd hy₂s_im_bdd i_lo i_hi
      (by rwa [hτ0]) (by rwa [hτ0]) t_ex ht_ex_pos ht_ex_mem.1.2 hre_in hτ_im_le hτ_Kc' hτ_in_Rk hl
  · right
    have hcl_ex : (⟨min 1 (max 0 t_ex), cM _⟩ : UI) = t_exI :=
      Subtype.ext (by change min 1 (max 0 t_ex) = t_ex; rw [max_eq_right t_exI.2.1, min_eq_right t_exI.2.2])
    have hr : b ≤ (τ t_exI).re := by
      change b ≤ (τ ⟨min 1 (max 0 t_ex), cM _⟩).re at hright
      rwa [hcl_ex] at hright
    exact strip_exit_right hUK hab haL_gt haR_lt hM₀_gt_hi hM₀_lt_M
      σs hσs_U hσs_re_bd hσs_re_int hy₁s_im_bdd hy₂s_im_bdd i_lo i_hi
      (by rwa [hτ0]) (by rwa [hτ0]) t_ex ht_ex_pos ht_ex_mem.1.2 hre_in hτ_im_le hτ_Kc' hτ_in_Rk hr
lemma strip_contra_right
    {K U : Set ℂ} {q : ℂ} {a a_R b y_lo y_hi M₀ M : ℝ}
    {y₁s y₂s : ℕ → ℝ}
    (hKc : IsCompact K) (hKloc : LocallyPathConnectedSpace K)
    (hUK : U ⊆ K) (haR_gt : a < a_R) (haR_lt : a_R < b)
    (hM_gt_hi : y_hi < M) (hM₀_lt_M : M₀ < M)
    (σs : ∀ k, Path ((a : ℂ) + (y₁s k : ℂ) * I) ((b : ℂ) + (y₂s k : ℂ) * I))
    (hσs_U : ∀ k (s : UI), q + exp (σs k s) ∈ U)
    (hσs_re_int : ∀ k (s : UI), 0 < (s : ℝ) → (s : ℝ) < 1 → a < (σs k s).re ∧ (σs k s).re < b)
    (hσs_im_bdd : ∀ k (s : UI), y_lo ≤ (σs k s).im ∧ (σs k s).im ≤ y_hi)
    (hy2_lt_of_hy1_lt : ∀ {i j : ℕ}, y₁s i < y₁s j → y₂s i < y₂s j)
    (τ : ℕ → ℕ) (hτ_ord : StrictMono (y₁s ∘ τ) ∨ StrictAnti (y₁s ∘ τ))
    (lo hi : ℕ → ℕ)
    (hlo_def : ∀ k, lo k = if y₁s (τ (2 * k)) < y₁s (τ (2 * k + 1)) then τ (2 * k) else τ (2 * k + 1))
    (hhi_def : ∀ k, hi k = if y₁s (τ (2 * k)) < y₁s (τ (2 * k + 1)) then τ (2 * k + 1) else τ (2 * k))
    (htrunc_first : ∀ {α β β' y₁ y₂ : ℝ}, α < β → β < β' →
      ∀ (σ : Path ((α : ℂ) + (y₁ : ℂ) * I) ((β' : ℂ) + (y₂ : ℂ) * I)),
      (∀ s : UI, 0 < (s : ℝ) → (s : ℝ) < 1 → α < (σ s).re) →
      ∃ (y₂' : ℝ) (σ' : Path ((α : ℂ) + (y₁ : ℂ) * I) ((β : ℂ) + (y₂' : ℂ) * I)),
        (∀ s : UI, α ≤ (σ' s).re ∧ (σ' s).re ≤ β) ∧
        (∀ s : UI, 0 < (s : ℝ) → (s : ℝ) < 1 → α < (σ' s).re ∧ (σ' s).re < β) ∧
        (∀ s : UI, ∃ t : UI, σ' s = σ t))
    (S_R : Set ℕ) (hR_inf : S_R.Infinite)
    (hSR_spec : ∀ k ∈ S_R, ∃ (yL yR : ℝ) (η : Path ((a_R : ℂ) + (yL : ℂ) * I) ((b : ℂ) + (yR : ℂ) * I)),
      y₂s (lo k) < yR ∧ yR < y₂s (hi k) ∧
      (∀ t : UI, a_R ≤ (η t).re ∧ (η t).re ≤ b) ∧
      (∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a_R < (η t).re ∧ (η t).re < b) ∧
      (∀ t : UI, (η t).im ≤ M₀) ∧ (∀ t : UI, q + exp (η t) ∈ Kᶜ)) :
    False := by
  let κ : ℕ → ℕ := Nat.nth (· ∈ S_R)
  have hκ_mono : StrictMono κ := Nat.nth_strictMono hR_inf
  have hκ_mem : ∀ j, κ j ∈ S_R := fun j => Nat.nth_mem_of_infinite hR_inf j
  have hκ_spec : ∀ j, _ := fun j => hSR_spec (κ j) (hκ_mem j)
  choose wL wR η_raw hw_gt hw_lt hη_re hη_re_int hη_im hη_Kc using hκ_spec
  let η (j : ℕ) := reflectPath (η_raw j)
  have hσ_r_int (idx : ℕ) (s : UI) (h0 : 0 < (s : ℝ)) (h1 : (s : ℝ) < 1) :
      -b < (reflectPath (σs idx) s).re := by
    have := (hσs_re_int idx (uiS s) (by change 0 < 1 - (s : ℝ); linarith) (by change 1 - (s : ℝ) < 1; linarith)).2
    simp [reflectPath]; linarith
  rcases hτ_ord with hinc | hdec
  · have hlo_eq (k : ℕ) : lo k = τ (2 * k) := by rw [hlo_def]; exact if_pos (hinc (Nat.lt_succ_self (2 * k)))
    have hhi_eq (k : ℕ) : hi k = τ (2 * k + 1) := by rw [hhi_def]; exact if_pos (hinc (Nat.lt_succ_self (2 * k)))
    have htr (j : ℕ) := htrunc_first (α := -b) (β := -a_R) (β' := -a)
      (by linarith) (by linarith : -a_R < -a) (reflectPath (σs (lo (κ j)))) (hσ_r_int _)
    choose z₂ γ hγ_re hγ_re_int hγ_sub using htr
    exact strip_run_contradiction hKc hKloc hM_gt_hi hM₀_lt_M (by linarith : -b < -a_R) reflectH reflectH_continuous reflectH_invol
      (fun j => y₂s (lo (κ j))) z₂ wR wL γ η
      (fun j s => by obtain ⟨t, ht⟩ := hγ_sub j s; rw [ht]; simpa [reflectPath] using hσs_im_bdd (lo (κ j)) (uiS t))
      hγ_re hγ_re_int
      (fun j s => by
        obtain ⟨t, ht⟩ := hγ_sub j s
        rw [ht]
        change q + exp (reflectH (reflectH (σs (lo (κ j)) (uiS t)))) ∈ K
        rw [reflectH_invol]
        exact hUK (hσs_U (lo (κ j)) (uiS t)))
      (fun j s => by simpa [η, reflectPath] using hη_im j (uiS s))
      (fun j s => by simp [η, reflectPath]; constructor <;> linarith [(hη_re j (uiS s)).1, (hη_re j (uiS s)).2])
      (fun j s h0 h1 => by
        have := hη_re_int j (uiS s) (by change 0 < 1 - (s : ℝ); linarith) (by change 1 - (s : ℝ) < 1; linarith)
        simp [η, reflectPath]; constructor <;> linarith)
      (fun j s => by simp [η, reflectPath]; exact hη_Kc j (uiS s))
      (fun j₁ j₂ hj => by
        have hκlt : 2 * κ j₁ + 1 < 2 * κ j₂ := by have := hκ_mono hj; omega
        have hy1_lt : y₁s (hi (κ j₁)) < y₁s (lo (κ j₂)) := by
          rw [hhi_eq (κ j₁), hlo_eq (κ j₂)]; exact hinc hκlt
        exact Or.inl ⟨hw_gt j₁, lt_trans (hw_lt j₁) (hy2_lt_of_hy1_lt hy1_lt)⟩)
  · have hlo_eq (k : ℕ) : lo k = τ (2 * k + 1) := by rw [hlo_def]; exact if_neg (not_lt.mpr (hdec (Nat.lt_succ_self (2 * k))).le)
    have hhi_eq (k : ℕ) : hi k = τ (2 * k) := by rw [hhi_def]; exact if_neg (not_lt.mpr (hdec (Nat.lt_succ_self (2 * k))).le)
    have htr (j : ℕ) := htrunc_first (α := -b) (β := -a_R) (β' := -a)
      (by linarith) (by linarith : -a_R < -a) (reflectPath (σs (hi (κ j)))) (hσ_r_int _)
    choose z₂ γ hγ_re hγ_re_int hγ_sub using htr
    exact strip_run_contradiction hKc hKloc hM_gt_hi hM₀_lt_M (by linarith : -b < -a_R) reflectH reflectH_continuous reflectH_invol
      (fun j => y₂s (hi (κ j))) z₂ wR wL γ η
      (fun j s => by obtain ⟨t, ht⟩ := hγ_sub j s; rw [ht]; simpa [reflectPath] using hσs_im_bdd (hi (κ j)) (uiS t))
      hγ_re hγ_re_int
      (fun j s => by
        obtain ⟨t, ht⟩ := hγ_sub j s
        rw [ht]
        change q + exp (reflectH (reflectH (σs (hi (κ j)) (uiS t)))) ∈ K
        rw [reflectH_invol]
        exact hUK (hσs_U (hi (κ j)) (uiS t)))
      (fun j s => by simpa [η, reflectPath] using hη_im j (uiS s))
      (fun j s => by simp [η, reflectPath]; constructor <;> linarith [(hη_re j (uiS s)).1, (hη_re j (uiS s)).2])
      (fun j s h0 h1 => by
        have := hη_re_int j (uiS s) (by change 0 < 1 - (s : ℝ); linarith) (by change 1 - (s : ℝ) < 1; linarith)
        simp [η, reflectPath]; constructor <;> linarith)
      (fun j s => by simp [η, reflectPath]; exact hη_Kc j (uiS s))
      (fun j₁ j₂ hj => by
        have hκlt : 2 * κ j₁ + 1 < 2 * κ j₂ := by have := hκ_mono hj; omega
        have hy1_lt : y₁s (hi (κ j₂)) < y₁s (lo (κ j₁)) := by
          rw [hhi_eq (κ j₂), hlo_eq (κ j₁)]; exact hdec hκlt
        exact Or.inr ⟨lt_trans (hy2_lt_of_hy1_lt hy1_lt) (hw_gt j₁), hw_lt j₁⟩)
lemma strip_contradiction
    {K U : Set ℂ} {q : ℂ} {ρ a b y_lo y_hi : ℝ}
    (hKc : IsCompact K) (hKloc : LocallyPathConnectedSpace K) (hKcompl : IsConnected Kᶜ)
    (hUo : IsOpen U) (hUK : U ⊆ K) (hfr : frontier U ⊆ frontier K)
    (hq_K : q ∈ K) (hρ : 0 < ρ) (hab : a < b) (ha_eq : a = Real.log ρ) (hb_eq : b = Real.log (2 * ρ))
    (y₁s y₂s : ℕ → ℝ)
    (σs : ∀ k, Path ((a : ℂ) + (y₁s k : ℂ) * I) ((b : ℂ) + (y₂s k : ℂ) * I))
    (hσs_U : ∀ k s, q + exp (σs k s) ∈ U)
    (hσs_re_bd : ∀ k s, a ≤ (σs k s).re ∧ (σs k s).re ≤ b)
    (hσs_re_int : ∀ k (s : UI), 0 < (s : ℝ) → (s : ℝ) < 1 → a < (σs k s).re ∧ (σs k s).re < b)
    (hσs_im_bdd : ∀ k s, y_lo ≤ (σs k s).im ∧ (σs k s).im ≤ y_hi)
    (hσ_disj : ∀ {k l : ℕ}, k ≠ l → ∀ s t, σs k s ≠ σs l t)
    (hsep_σ : ∀ {k l : ℕ}, k ≠ l → ∀ {x y : ℂ} (γ : Path x y),
      (∀ t, γ t ∈ U) →
      x ∈ range (fun s => q + exp (σs k s)) →
      y ∈ range (fun s => q + exp (σs l s)) →
      ∃ t, ‖γ t - q‖ < ρ / 2)
    (hy₁s_bdd : ∀ k, y₁s k ∈ Icc y_lo y_hi) :
    False := by
  classical
  have hy₁s_inj : Injective y₁s := by
    intro k l h; by_contra hne
    exact hσ_disj hne 0 0 (by rw [(σs k).source, (σs l).source, h])
  have hy₁s_im_bdd (k : ℕ) : y_lo ≤ y₁s k ∧ y₁s k ≤ y_hi := by
    have := hσs_im_bdd k 0; rw [(σs k).source] at this; simpa using this
  have hy₂s_im_bdd (k : ℕ) : y_lo ≤ y₂s k ∧ y₂s k ≤ y_hi := by
    have := hσs_im_bdd k 1; rw [(σs k).target] at this; simpa using this
  have hcl_sub : closure U ⊆ K := closure_minimal hUK hKc.isClosed
  have hq_cl : q ∈ K := hq_K
  let M : ℝ := y_hi + 2
  let M₀ : ℝ := y_hi + 1
  have hM_gt_hi : y_hi < M := by dsimp [M]; linarith
  have hM₀_gt_hi : y_hi < M₀ := by dsimp [M₀]; linarith
  have hM₀_lt_M : M₀ < M := by dsimp [M₀, M]; linarith
  obtain ⟨τ, hτ_mono, hτ_ord⟩ :=
    (show (∃ τ : ℕ → ℕ, StrictMono τ ∧ (StrictMono (y₁s ∘ τ) ∨ StrictAnti (y₁s ∘ τ))) from by
      rcases exists_strictMono_or_strictAnti_subseq hy₁s_bdd hy₁s_inj with ⟨τ, h1, h2⟩ | ⟨τ, h1, h2⟩
      · exact ⟨τ, h1, Or.inl h2⟩
      · exact ⟨τ, h1, Or.inr h2⟩)
  let lo (k : ℕ) : ℕ := if y₁s (τ (2 * k)) < y₁s (τ (2 * k + 1)) then τ (2 * k) else τ (2 * k + 1)
  let hi (k : ℕ) : ℕ := if y₁s (τ (2 * k)) < y₁s (τ (2 * k + 1)) then τ (2 * k + 1) else τ (2 * k)
  have hlo_lt_hi (k : ℕ) : y₁s (lo k) < y₁s (hi k) := by
    dsimp only [lo, hi]; split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) (fun he => by
        have := hτ_mono.injective (hy₁s_inj he); omega)
  have hlo_ne_hi (k : ℕ) : lo k ≠ hi k := fun h => (hlo_lt_hi k).ne (congrArg y₁s h)
  let R (k : ℕ) : Set ℂ :=
    { z | a < z.re ∧ z.re < b ∧ z.im < M ∧
      z ∉ range (closeTop (M := M) (σs (lo k))) ∧
      z ∉ range (closeTop (M := M) (σs (hi k))) ∧
      wind (closeTop (M := M) (σs (lo k))) z = 1 ∧
      wind (closeTop (M := M) (σs (hi k))) z = 0 }
  have hRk_open (k : ℕ) : IsOpen (R k) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨h1, h2, h3, hnl, hnh, hwl, hwh⟩
    have hopen_lo := (isCompact_range (closeTop (M := M) (σs (lo k))).continuous).isClosed.isOpen_compl
    have hopen_hi := (isCompact_range (closeTop (M := M) (σs (hi k))).continuous).isClosed.isOpen_compl
    have hopen_box : IsOpen { w : ℂ | a < w.re ∧ w.re < b ∧ w.im < M } :=
      (isOpen_lt continuous_const continuous_re).inter
        ((isOpen_lt continuous_re continuous_const).inter
          (isOpen_lt continuous_im continuous_const))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hopen_box.inter (hopen_lo.inter hopen_hi)) z
      ⟨⟨h1, h2, h3⟩, hnl, hnh⟩
    refine mem_of_superset (ball_mem_nhds z hr) fun w hw => ?_
    obtain ⟨⟨hw1, hw2, hw3⟩, hwnl, hwnh⟩ := hball hw
    refine ⟨hw1, hw2, hw3, hwnl, hwnh, ?_, ?_⟩
    · exact (wind_eq_on_connected _ (convex_ball z r).isPreconnected
        (fun u hu hm => (hball hu).2.1 hm) hw (mem_ball_self hr)).trans hwl
    · exact (wind_eq_on_connected _ (convex_ball z r).isPreconnected
        (fun u hu hm => (hball hu).2.2 hm) hw (mem_ball_self hr)).trans hwh
  have hSint_conn (idx : ℕ) : IsPreconnected (σs idx '' { s : UI | 0 < (s : ℝ) ∧ (s : ℝ) < 1 }) := by
    let img_eq : σs idx '' { s : UI | 0 < (s : ℝ) ∧ (s : ℝ) < 1 } =
        (fun x : ℝ => σs idx ⟨min 1 (max 0 x), cM _⟩) '' Ioo 0 1 := by
      ext z; constructor
      · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
        exact ⟨s.1, ⟨h0, h1⟩, congrArg _ (Subtype.ext (by change min 1 (max 0 s.1) = s.1; rw [max_eq_right h0.le, min_eq_right h1.le]))⟩
      · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
        exact ⟨⟨min 1 (max 0 x), cM _⟩, ⟨by simp [max_eq_right h0.le, min_eq_right h1.le, h0], by simp [max_eq_right h0.le, min_eq_right h1.le, h1]⟩, rfl⟩
    rw [img_eq]
    exact (convex_Ioo (0 : ℝ) 1).isPreconnected.image _
      ((σs idx).continuous.comp (hcU)).continuousOn
  have hdisj_lh (i j : ℕ) (hij : i ≠ j) :
      Disjoint (σs i '' { s : UI | 0 < (s : ℝ) ∧ (s : ℝ) < 1 }) (range (closeTop (M := M) (σs j))) := by
    rw [disjoint_left]
    rintro z ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨u, hu⟩
    rcases closeTop_range_subset (M := M) (σs j) u with ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩) | ⟨v, hv⟩
    · exact hσ_disj hij s v (hv.trans hu).symm
    · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this
      linarith [(hσs_re_int i s hs0 hs1).2]
    · have := congrArg Complex.im (hv.trans hu); rw [segPath_im_eq_of_eq (by simp)] at this; simp at this
      linarith [(hσs_im_bdd i s).2]
    · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this
      linarith [(hσs_re_int i s hs0 hs1).1]
  let a' : ℝ := (a + b) / 2
  let a_L : ℝ := (3 * a + b) / 4
  let a_R : ℝ := (a + 3 * b) / 4
  have ha'_gt : a < a' := by dsimp [a']; linarith
  have ha'_lt : a' < b := by dsimp [a']; linarith
  have haL_gt : a < a_L := by dsimp [a_L]; linarith
  have haL_lt : a_L < a' := by dsimp [a_L, a']; linarith
  have haR_gt : a' < a_R := by dsimp [a_R, a']; linarith
  have haR_lt : a_R < b := by dsimp [a_R]; linarith
  have hRk_hit_Kc (k : ℕ) : ∃ qk ∈ R k, a_L < qk.re ∧ qk.re < a_R ∧ q + exp qk ∈ Kᶜ := by
    let A : Set ℝ := { y ∈ Icc (y_lo - 1) (y_hi + 1) |
      (a' : ℂ) + (y : ℂ) * I ∈ range (σs (lo k)) }
    have hA_ne : A.Nonempty := by
      have h0 : (σs (lo k) 0).re < a' := by rw [(σs (lo k)).source]; simpa using ha'_gt
      have h1 : a' < (σs (lo k) 1).re := by rw [(σs (lo k)).target]; simpa using ha'_lt
      let clamp (x : ℝ) : UI := ⟨min 1 (max 0 x), cM _⟩
      have hc0 : clamp 0 = 0 := Subtype.ext (by simp [clamp])
      have hc1 : clamp 1 = 1 := Subtype.ext (by simp [clamp])
      have hf_cont : Continuous (fun x : ℝ => (σs (lo k) (clamp x)).re) :=
        continuous_re.comp ((σs (lo k)).continuous.comp
          (hcU))
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
        hf_cont.continuousOn (show a' ∈ Icc ((σs (lo k) (clamp 0)).re) ((σs (lo k) (clamp 1)).re) by
          rw [hc0, hc1]; exact ⟨h0.le, h1.le⟩)
      have hb := hσs_im_bdd (lo k) (clamp t)
      have ht' : (σs (lo k) (clamp t)).re = a' := ht
      refine ⟨(σs (lo k) (clamp t)).im, ⟨by linarith, by linarith⟩, clamp t, ?_⟩
      apply Complex.ext
      · simpa using ht'
      · simp
    have hA_cl : IsClosed A :=
      isClosed_Icc.inter ((isCompact_range (σs (lo k)).continuous).isClosed.preimage (by fun_prop))
    let y_top : ℝ := sSup A
    have hy_top_mem : y_top ∈ A := hA_cl.csSup_mem hA_ne ⟨y_hi + 1, fun y hy => hy.1.2⟩
    obtain ⟨t_top, ht_top⟩ := hy_top_mem.2
    have hy_top_le : y_top ≤ y_hi := by
      have := (hσs_im_bdd (lo k) t_top).2
      have : y_top = (σs (lo k) t_top).im := by simpa using congrArg Complex.im ht_top.symm
      linarith
    have ht_int : 0 < (t_top : ℝ) ∧ (t_top : ℝ) < 1 := by
      refine ⟨lt_of_le_of_ne t_top.2.1 fun h0 => ?_, lt_of_le_of_ne t_top.2.2 fun h1 => ?_⟩
      · have := congrArg Complex.re ht_top; rw [show t_top = 0 from Subtype.ext h0.symm, (σs (lo k)).source] at this
        simp at this; linarith
      · have := congrArg Complex.re ht_top; rw [show t_top = 1 from Subtype.ext h1, (σs (lo k)).target] at this
        simp at this; linarith
    have hwhi_on_lo : wind (closeTop (M := M) (σs (hi k))) ((a' : ℂ) + (y_top : ℂ) * I) = 0 := by
      have hev := wind_closeTop_eq_zero_near_left_pt (M := M) hab (σs (hi k))
        (fun s h0 h1 => (hσs_re_int (hi k) s h0 h1).1) (fun s => (hσs_re_bd (hi k) s).1)
        (hlo_lt_hi k) (by linarith [(hy₁s_im_bdd (hi k)).2])
      have hc0 : ContinuousAt (fun x : ℝ => σs (lo k) ⟨min 1 (max 0 x), cM _⟩) 0 :=
        ((σs (lo k)).continuous.comp (hcU)).continuousAt
      obtain ⟨x, ⟨hx0, hx1⟩, hwx⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
        ((hc0.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa [(σs (lo k)).source] using hev))).exists
      let s₀ : UI := ⟨min 1 (max 0 x), cM _⟩
      have hs₀_int : 0 < (s₀ : ℝ) ∧ (s₀ : ℝ) < 1 := ⟨by simp [s₀, max_eq_right hx0.le, min_eq_right hx1.le, hx0], by simp [s₀, max_eq_right hx0.le, min_eq_right hx1.le, hx1]⟩
      rw [← ht_top]
      exact (wind_eq_on_connected _ (hSint_conn (lo k)) (hdisj_lh (lo k) (hi k) (hlo_ne_hi k)).subset_compl_right
        ⟨t_top, ht_int, rfl⟩ ⟨s₀, hs₀_int, rfl⟩).trans hwx
    let B : Set ℝ := { y ∈ Icc y_top (y_hi + 3 / 2) |
      (a' : ℂ) + (y : ℂ) * I ∈ range (σs (hi k)) }
    have hB_ne : B.Nonempty := by
      by_contra hemp
      have hseg_conn : IsPreconnected ((fun y : ℝ => (a' : ℂ) + (y : ℂ) * I) '' Icc y_top (y_hi + 3 / 2)) :=
        (convex_Icc y_top (y_hi + 3 / 2)).isPreconnected.image _ (by fun_prop)
      have hseg_disj : Disjoint ((fun y : ℝ => (a' : ℂ) + (y : ℂ) * I) '' Icc y_top (y_hi + 3 / 2))
          (range (closeTop (M := M) (σs (hi k)))) := by
        rw [disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ ⟨u, hu⟩
        rcases closeTop_range_subset (M := M) (σs (hi k)) u with ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩) | ⟨v, hv⟩
        · exact hemp ⟨y, hy, v, hv.trans hu⟩
        · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
        · have := congrArg Complex.im (hv.trans hu); rw [segPath_im_eq_of_eq (by simp)] at this; simp at this; linarith [hy.2]
        · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
      have htop_1 : wind (closeTop (M := M) (σs (hi k))) ((a' : ℂ) + ((y_hi + 3 / 2 : ℝ) : ℂ) * I) = 1 :=
        wind_closeTop_eq_one_near_top (M := M) (M₀ := M₀) hab (σs (hi k))
          (fun s h0 h1 => (hσs_re_int (hi k) s h0 h1).1) (fun s => (hσs_re_bd (hi k) s).1)
          (fun s => by linarith [(hσs_im_bdd (hi k) s).2])
          (by linarith [(hy₁s_im_bdd (hi k)).2]) (by linarith [(hy₂s_im_bdd (hi k)).2])
          hM₀_lt_M (by simpa using ha'_gt) (by simpa using ha'_lt)
          (by simp; dsimp [M₀]; linarith) (by simp; dsimp [M]; linarith)
      have heq := wind_eq_on_connected (closeTop (M := M) (σs (hi k))) hseg_conn hseg_disj.subset_compl_right
        ⟨y_top, ⟨le_refl _, by linarith⟩, rfl⟩
        ⟨y_hi + 3 / 2, ⟨by linarith, le_refl _⟩, rfl⟩
      change wind (closeTop (M := M) (σs (hi k))) ((a' : ℂ) + (y_top : ℂ) * I) = wind (closeTop (M := M) (σs (hi k))) ((a' : ℂ) + ((y_hi + 3 / 2 : ℝ) : ℂ) * I) at heq
      omega
    have hB_cl : IsClosed B :=
      isClosed_Icc.inter ((isCompact_range (σs (hi k)).continuous).isClosed.preimage (by fun_prop))
    let y_e : ℝ := sInf B
    have hy_e_mem : y_e ∈ B := hB_cl.csInf_mem hB_ne ⟨y_top, fun y hy => hy.1.1⟩
    obtain ⟨t_e, ht_e⟩ := hy_e_mem.2
    have hy_e_le : y_e ≤ y_hi := by
      have := (hσs_im_bdd (hi k) t_e).2
      have : y_e = (σs (hi k) t_e).im := by simpa using congrArg Complex.im ht_e.symm
      linarith
    have hy_lt : y_top < y_e := lt_of_le_of_ne hy_e_mem.1.1 fun heq =>
      hσ_disj (hlo_ne_hi k) t_top t_e (by rw [ht_top, ht_e, heq])
    have hmem_Rk (y : ℝ) (hy1 : y_top < y) (hy2 : y < y_e) :
        ((a' : ℂ) + (y : ℂ) * I) ∈ R k := by
      have hnot_lo : ((a' : ℂ) + (y : ℂ) * I) ∉ range (closeTop (M := M) (σs (lo k))) := by
        rintro ⟨u, hu⟩
        rcases closeTop_range_subset (M := M) (σs (lo k)) u with ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩) | ⟨v, hv⟩
        · have hmem : y ∈ A := ⟨⟨by linarith [hy_top_mem.1.1], by linarith⟩, v, hv.trans hu⟩
          exact not_le_of_gt hy1 (le_csSup ⟨y_hi + 1, fun s hs => hs.1.2⟩ hmem)
        · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
        · have := congrArg Complex.im (hv.trans hu); rw [segPath_im_eq_of_eq (by simp)] at this; simp at this; linarith
        · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
      have hnot_hi : ((a' : ℂ) + (y : ℂ) * I) ∉ range (closeTop (M := M) (σs (hi k))) := by
        rintro ⟨u, hu⟩
        rcases closeTop_range_subset (M := M) (σs (hi k)) u with ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩) | ⟨v, hv⟩
        · have hmem : y ∈ B := ⟨⟨hy1.le, by linarith⟩, v, hv.trans hu⟩
          exact not_le_of_gt hy2 (csInf_le ⟨y_top, fun s hs => hs.1.1⟩ hmem)
        · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
        · have := congrArg Complex.im (hv.trans hu); rw [segPath_im_eq_of_eq (by simp)] at this; simp at this; linarith
        · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
      have hwl : wind (closeTop (M := M) (σs (lo k))) ((a' : ℂ) + (y : ℂ) * I) = 1 := by
        let ray : Set ℂ := (fun t : ℝ => (a' : ℂ) + (t : ℂ) * I) '' Set.Ioo y_top M
        have hray_disj : Disjoint ray (range (closeTop (M := M) (σs (lo k)))) := by
          rw [disjoint_left]
          rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩ ⟨u, hu⟩
          rcases closeTop_range_subset (M := M) (σs (lo k)) u with ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩) | ⟨v, hv⟩
          · have hb := hσs_im_bdd (lo k) v
            have ht_eq : t = (σs (lo k) v).im := by simpa using congrArg Complex.im (hv.trans hu).symm
            exact not_le_of_gt ht1 (le_csSup ⟨y_hi + 1, fun s hs => hs.1.2⟩ ⟨⟨by linarith [hy_top_mem.1.1], by linarith⟩, v, hv.trans hu⟩)
          · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
          · have := congrArg Complex.im (hv.trans hu); rw [segPath_im_eq_of_eq (by simp)] at this; simp at this; linarith
          · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
        have htop_1 := wind_closeTop_eq_one_near_top (M := M) (M₀ := M₀) hab (σs (lo k))
          (w := (a' : ℂ) + ((y_hi + 3 / 2 : ℝ) : ℂ) * I)
          (fun s h0 h1 => (hσs_re_int (lo k) s h0 h1).1) (fun s => (hσs_re_bd (lo k) s).1)
          (fun s => by linarith [(hσs_im_bdd (lo k) s).2])
          (by linarith [(hy₁s_im_bdd (lo k)).2]) (by linarith [(hy₂s_im_bdd (lo k)).2])
          hM₀_lt_M (by simpa using ha'_gt) (by simpa using ha'_lt)
          (by simp; dsimp [M₀]; linarith) (by simp; dsimp [M]; linarith)
        exact (wind_eq_on_connected _ ((convex_Ioo y_top M).isPreconnected.image _ (by fun_prop))
          hray_disj.subset_compl_right ⟨y, ⟨hy1, by linarith⟩, rfl⟩ ⟨y_hi + 3 / 2, ⟨by linarith, by dsimp [M]; linarith⟩, rfl⟩).trans htop_1
      have hwh : wind (closeTop (M := M) (σs (hi k))) ((a' : ℂ) + (y : ℂ) * I) = 0 := by
        let seg : Set ℂ := (fun t : ℝ => (a' : ℂ) + (t : ℂ) * I) '' Ico y_top y_e
        have hseg_disj : Disjoint seg (range (closeTop (M := M) (σs (hi k)))) := by
          rw [disjoint_left]
          rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩ ⟨u, hu⟩
          rcases closeTop_range_subset (M := M) (σs (hi k)) u with ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩) | ⟨v, hv⟩
          · exact not_le_of_gt ht2 (csInf_le ⟨y_top, fun s hs => hs.1.1⟩ ⟨⟨ht1, by linarith⟩, v, hv.trans hu⟩)
          · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
          · have := congrArg Complex.im (hv.trans hu); rw [segPath_im_eq_of_eq (by simp)] at this; simp at this; linarith
          · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this; linarith
        exact (wind_eq_on_connected _ ((convex_Ico y_top y_e).isPreconnected.image _ (by fun_prop))
          hseg_disj.subset_compl_right ⟨y, ⟨hy1.le, hy2⟩, rfl⟩ ⟨y_top, ⟨le_refl _, hy_lt⟩, rfl⟩).trans hwhi_on_lo
      exact ⟨by simp; exact ha'_gt, by simp; exact ha'_lt, by simp; linarith, hnot_lo, hnot_hi, hwl, hwh⟩
    have hex_notU : ∃ y_p ∈ Set.Ioo y_top y_e, q + exp ((a' : ℂ) + (y_p : ℂ) * I) ∉ U := by
      by_contra hall; push Not at hall
      have htop_U : q + exp ((a' : ℂ) + (y_top : ℂ) * I) ∈ U := by
        rw [← ht_top]; exact hσs_U (lo k) t_top
      have he_U : q + exp ((a' : ℂ) + (y_e : ℂ) * I) ∈ U := by
        rw [← ht_e]; exact hσs_U (hi k) t_e
      let vp : Path (q + exp ((a' : ℂ) + (y_top : ℂ) * I))
          (q + exp ((a' : ℂ) + (y_e : ℂ) * I)) :=
        { toFun := fun s => q + exp ((a' : ℂ) + ((y_top + (s : ℝ) * (y_e - y_top) : ℝ) : ℂ) * I)
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      have hvp_U : ∀ s, vp s ∈ U := fun s => by
        by_cases h0 : (s : ℝ) = 0
        · rw [show s = 0 from Subtype.ext h0, vp.source]; exact htop_U
        · by_cases h1 : (s : ℝ) = 1
          · rw [show s = 1 from Subtype.ext h1, vp.target]; exact he_U
          · exact hall _ ⟨by nlinarith [lt_of_le_of_ne s.2.1 (Ne.symm h0)], by nlinarith [lt_of_le_of_ne s.2.2 h1]⟩
      have hhit : ∃ s, ‖vp s - q‖ < ρ / 2 :=
        hsep_σ (hlo_ne_hi k) vp hvp_U ⟨t_top, by dsimp only; rw [ht_top]⟩ ⟨t_e, by dsimp only; rw [ht_e]⟩
      obtain ⟨s, hs⟩ := hhit
      have hnorm : ‖vp s - q‖ = Real.exp a' := by
        change ‖q + exp _ - q‖ = _; rw [add_sub_cancel_left, norm_exp]; simp
      have hgt_ρ : ρ < Real.exp a' := by
        calc ρ = Real.exp a := by rw [ha_eq, Real.exp_log hρ]
          _ < Real.exp a' := exp_lt_exp.mpr ha'_gt
      linarith
    obtain ⟨y_p, ⟨hyp1, hyp2⟩, hyp_notU⟩ := hex_notU
    let F : Set ℝ := { y ∈ Icc y_top y_p | q + exp ((a' : ℂ) + (y : ℂ) * I) ∉ U }
    have hF_cl : IsClosed F := isClosed_Icc.inter (hUo.isClosed_compl.preimage (by fun_prop))
    let y_fr : ℝ := sInf F
    have hy_fr_mem : y_fr ∈ F := hF_cl.csInf_mem ⟨y_p, ⟨hyp1.le, le_refl _⟩, hyp_notU⟩ ⟨y_top, fun y hy => hy.1.1⟩
    have hy_fr_gt : y_top < y_fr := lt_of_le_of_ne hy_fr_mem.1.1 fun heq => by
      have : q + exp ((a' : ℂ) + (y_top : ℂ) * I) ∈ U := by rw [← ht_top]; exact hσs_U (lo k) t_top
      exact hy_fr_mem.2 (heq ▸ this)
    have hfr_pt : q + exp ((a' : ℂ) + (y_fr : ℂ) * I) ∈ frontier U := by
      refine ⟨?_, fun hint => hy_fr_mem.2 (hUo.interior_eq ▸ hint)⟩
      have htend : Tendsto (fun n : ℕ => q + exp ((a' : ℂ) + ((y_fr - (y_fr - y_top) / (n + 2 : ℝ) : ℝ) : ℂ) * I))
          atTop (𝓝 (q + exp ((a' : ℂ) + (y_fr : ℂ) * I))) := by
        have h1 : Tendsto (fun n : ℕ => y_fr - (y_fr - y_top) / (n + 2 : ℝ)) atTop (𝓝 y_fr) := by
          have hd : Tendsto (fun n : ℕ => (y_fr - y_top) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub hd
        exact ((by fun_prop : Continuous (fun y : ℝ => q + exp ((a' : ℂ) + (y : ℂ) * I))).continuousAt.tendsto).comp h1
      refine isClosed_closure.mem_of_tendsto htend (Eventually.of_forall fun n => subset_closure ?_)
      by_contra hnot
      have hpos : (0 : ℝ) < (y_fr - y_top) / (n + 2 : ℝ) := div_pos (sub_pos.mpr hy_fr_gt) (by positivity)
      have hle_d : (y_fr - y_top) / (n + 2 : ℝ) ≤ y_fr - y_top :=
        div_le_self (sub_pos.mpr hy_fr_gt).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hm : y_fr - (y_fr - y_top) / (n + 2 : ℝ) ∈ F :=
        ⟨⟨by linarith, by linarith [hy_fr_mem.1.2]⟩, hnot⟩
      have := csInf_le ⟨y_top, fun y hy => hy.1.1⟩ hm
      linarith
    have hfr_K : q + exp ((a' : ℂ) + (y_fr : ℂ) * I) ∈ frontier K := hfr hfr_pt
    have hRk_fr : ((a' : ℂ) + (y_fr : ℂ) * I) ∈ R k :=
      hmem_Rk y_fr hy_fr_gt (lt_of_le_of_lt hy_fr_mem.1.2 hyp2)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hRk_open k) _ hRk_fr
    let δ' : ℝ := min δ ((b - a) / 4)
    have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
    let hloc := expLocalHomeo ((a' : ℂ) + (y_fr : ℂ) * I)
    have hmem_src : ((a' : ℂ) + (y_fr : ℂ) * I) ∈ hloc.source := by
      change |(((a' : ℂ) + (y_fr : ℂ) * I) - ((a' : ℂ) + (y_fr : ℂ) * I)).im| < π / 2; simp [pi_pos]
    have hopen_img : IsOpen (hloc '' (hloc.source ∩ ball ((a' : ℂ) + (y_fr : ℂ) * I) δ')) :=
      hloc.isOpen_image_of_subset_source (hloc.open_source.inter isOpen_ball) Set.inter_subset_left
    have hopen_W : IsOpen ((q + ·) '' (hloc '' (hloc.source ∩ ball ((a' : ℂ) + (y_fr : ℂ) * I) δ'))) :=
      (Homeomorph.addLeft q).isOpenMap _ hopen_img
    have hmem_W : q + exp ((a' : ℂ) + (y_fr : ℂ) * I) ∈
        (q + ·) '' (hloc '' (hloc.source ∩ ball ((a' : ℂ) + (y_fr : ℂ) * I) δ')) :=
      ⟨_, ⟨_, ⟨hmem_src, mem_ball_self hδ'_pos⟩, rfl⟩, rfl⟩
    have hhit_Kc : ∃ w ∈ (q + ·) '' (hloc '' (hloc.source ∩ ball ((a' : ℂ) + (y_fr : ℂ) * I) δ')), w ∈ Kᶜ := by
      by_contra hemp; push Not at hemp
      exact hfr_K.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset (hopen_W.mem_nhds hmem_W) fun w hw => not_not.mp (hemp w hw)))
    obtain ⟨w, ⟨_, ⟨qk, ⟨_, hqk_b⟩, rfl⟩, rfl⟩, hwKc⟩ := hhit_Kc
    have hqk_dist : ‖qk - ((a' : ℂ) + (y_fr : ℂ) * I)‖ < (b - a) / 4 :=
      lt_of_lt_of_le (by have hb := mem_ball.mp hqk_b; rwa [dist_eq] at hb) (min_le_right _ _)
    have hre_diff : |qk.re - a'| < (b - a) / 4 :=
      lt_of_le_of_lt (by simpa using abs_re_le_norm (qk - ((a' : ℂ) + (y_fr : ℂ) * I))) hqk_dist
    have ⟨hl, hr⟩ := abs_lt.mp hre_diff
    exact ⟨qk, hδ_sub (ball_subset_ball (min_le_left _ _) hqk_b), by dsimp [a_L, a'] at *; linarith,
      by dsimp [a_R, a'] at *; linarith, hwKc⟩
  have hy2_lt_of_hy1_lt {i j : ℕ} (hlt : y₁s i < y₁s j) : y₂s i < y₂s j := by
    have hij : i ≠ j := fun h => hlt.ne (congrArg y₁s h)
    have h1_on : ∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 →
        wind (closeTop (M := M) (σs i)) (σs j t) = 1 := by
      have hev := wind_closeTop_eq_one_near_left_pt (M := M) hab (σs i)
        (fun s h0 h1 => (hσs_re_int i s h0 h1).1) (fun s => (hσs_re_bd i s).1)
        hlt (by linarith [(hy₁s_im_bdd j).2])
      have hc0 : ContinuousAt (fun x : ℝ => σs j ⟨min 1 (max 0 x), cM _⟩) 0 :=
        ((σs j).continuous.comp (hcU)).continuousAt
      obtain ⟨x, ⟨hx0, hx1⟩, hwx⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
        ((hc0.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa [(σs j).source] using hev))).exists
      let s₀ : UI := ⟨min 1 (max 0 x), cM _⟩
      have hs₀_int : 0 < (s₀ : ℝ) ∧ (s₀ : ℝ) < 1 := ⟨by simp [s₀, max_eq_right hx0.le, min_eq_right hx1.le, hx0], by simp [s₀, max_eq_right hx0.le, min_eq_right hx1.le, hx1]⟩
      intro t ht0 ht1
      exact (wind_eq_on_connected _ (hSint_conn j) (hdisj_lh j i hij.symm).subset_compl_right ⟨t, ⟨ht0, ht1⟩, rfl⟩ ⟨s₀, hs₀_int, rfl⟩).trans
        (hwx (hσs_re_int j s₀ hs₀_int.1 hs₀_int.2).1)
    have hne : y₂s i ≠ y₂s j := fun he => hσ_disj hij 1 1 (by rw [(σs i).target, (σs j).target, he])
    refine lt_of_le_of_ne ?_ hne
    by_contra hgt; push Not at hgt
    have hσ_r_re : ∀ s : UI, 0 < (s : ℝ) → (s : ℝ) < 1 → -b < (reflectPath (σs i) s).re :=
      fun s h0 h1 => by
        have := (hσs_re_int i (uiS s) (by change 0 < 1 - (s : ℝ); linarith) (by change 1 - (s : ℝ) < 1; linarith)).2
        simp [reflectPath]; linarith
    have hσ_r_ge : ∀ s : UI, -b ≤ (reflectPath (σs i) s).re :=
      fun s => by simp [reflectPath]; linarith [(hσs_re_bd i (uiS s)).2]
    have hev := wind_closeTop_eq_zero_near_left_pt (M := M) (by linarith : -b < -a) (reflectPath (σs i))
      hσ_r_re hσ_r_ge hgt (by linarith [(hy₂s_im_bdd i).2])
    have hc1 : ContinuousAt (fun x : ℝ => reflectH (σs j ⟨min 1 (max 0 x), cM _⟩)) 1 :=
      (reflectH_continuous.comp ((σs j).continuous.comp (hcU))).continuousAt
    obtain ⟨x, ⟨hx0, hx1⟩, hw0⟩ := (Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      ((hc1.tendsto.mono_left nhdsWithin_le_nhds).eventually (by
        have heq : reflectH (σs j 1) = ((-b : ℝ) : ℂ) + (y₂s j : ℂ) * I := by
          rw [(σs j).target]; apply Complex.ext <;> simp
        have hev' : ∀ᶠ z : ℂ in 𝓝 (reflectH (σs j 1)), wind (closeTop (M := M) (reflectPath (σs i))) z = 0 := by
          rw [heq]; simpa using hev
        simpa using hev'))).exists
    let sI : UI := ⟨min 1 (max 0 x), cM _⟩
    have hsI_int : 0 < (sI : ℝ) ∧ (sI : ℝ) < 1 := ⟨by simp [sI, max_eq_right hx0.le, min_eq_right hx1.le, hx0], by simp [sI, max_eq_right hx0.le, min_eq_right hx1.le, hx1]⟩
    have hwr := wind_closeTop_reflectPath (M := M) (σs i)
      (fun t h => disjoint_left.mp (hdisj_lh j i hij.symm) ⟨sI, hsI_int, rfl⟩ ⟨t, h⟩)
    change wind (closeTop (M := M) (reflectPath (σs i))) (reflectH (σs j sI)) = 0 at hw0
    change wind (closeTop (M := M) (reflectPath (σs i))) (reflectH (σs j sI)) = wind (closeTop (M := M) (σs i)) (σs j sI) at hwr
    rw [hw0, h1_on sI hsI_int.1 hsI_int.2] at hwr
    exact absurd hwr (by norm_num)
  have htrunc_first {α β β' y₁ y₂ : ℝ} (hαβ : α < β) (hββ' : β < β')
      (σ : Path ((α : ℂ) + (y₁ : ℂ) * I) ((β' : ℂ) + (y₂ : ℂ) * I))
      (hre_int : ∀ s : UI, 0 < (s : ℝ) → (s : ℝ) < 1 → α < (σ s).re) :
      ∃ (y₂' : ℝ) (σ' : Path ((α : ℂ) + (y₁ : ℂ) * I) ((β : ℂ) + (y₂' : ℂ) * I)),
        (∀ s : UI, α ≤ (σ' s).re ∧ (σ' s).re ≤ β) ∧
        (∀ s : UI, 0 < (s : ℝ) → (s : ℝ) < 1 → α < (σ' s).re ∧ (σ' s).re < β) ∧
        (∀ s : UI, ∃ t : UI, σ' s = σ t) := by
    let S : Set ℝ := { t ∈ Icc (0 : ℝ) 1 |
      β ≤ (σ ⟨min 1 (max 0 t), cM _⟩).re }
    have hS_cl : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const
        (continuous_re.comp (σ.continuous.comp (hcU))))
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_cl.csInf_mem ⟨1, ⟨zero_le_one, le_refl _⟩, by simp [σ.target, hββ'.le]⟩ ⟨0, fun t ht => ht.1.1⟩
    let t₁I : UI := ⟨t₁, ht₁_mem.1⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 => by
      have : β ≤ (σ 0).re := by simpa [show t₁ = 0 from h0.symm] using ht₁_mem.2
      rw [σ.source] at this; simp at this; linarith
    have ht₁_re : (σ t₁I).re = β := by
      refine le_antisymm ?_ (by simpa [t₁I, min_eq_right t₁I.2.2, max_eq_right t₁I.2.1] using ht₁_mem.2)
      by_contra hg; push Not at hg
      have hc : ContinuousAt (fun t : ℝ => (σ ⟨min 1 (max 0 t), cM _⟩).re) t₁ :=
        (continuous_re.comp (σ.continuous.comp (hcU))).continuousAt
      obtain ⟨s, ⟨hs0, hs1⟩, hre⟩ := (Eventually.and (Ioo_mem_nhdsLT ht₁_pos)
        ((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₁))).eventually (Ioi_mem_nhds (by simpa [t₁I, min_eq_right t₁I.2.2, max_eq_right t₁I.2.1] using hg)))).exists
      have hmemS : s ∈ S := ⟨⟨hs0.le, hs1.le.trans ht₁_mem.1.2⟩, hre.le⟩
      have := csInf_le ⟨0, fun u hu => hu.1.1⟩ hmemS
      linarith
    let σ' : Path ((α : ℂ) + (y₁ : ℂ) * I) ((β : ℂ) + ((σ t₁I).im : ℂ) * I) :=
      { toFun := fun s => σ ⟨(s : ℝ) * t₁, ⟨by nlinarith [s.2.1], by nlinarith [s.2.2, ht₁_mem.1.2]⟩⟩
        continuous_toFun := σ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
        source' := by simp [σ.source]
        target' := by apply Complex.ext <;> simp [t₁I, ht₁_re] }
    refine ⟨(σ t₁I).im, σ', ?_, ?_, fun s => ⟨_, rfl⟩⟩
    · intro s; constructor
      · by_cases h0 : (s : ℝ) = 0
        · rw [show s = 0 from Subtype.ext h0, σ'.source]; simp
        · by_cases h1 : (s : ℝ) = 1
          · rw [show s = 1 from Subtype.ext h1, σ'.target]; simp; exact hαβ.le
          · exact (hre_int _ (by nlinarith [lt_of_le_of_ne s.2.1 (Ne.symm h0)]) (by nlinarith [lt_of_le_of_ne s.2.2 h1, ht₁_mem.1.2])).le
      · by_cases h1 : (s : ℝ) = 1
        · rw [show s = 1 from Subtype.ext h1, σ'.target]; simp
        · by_contra hg; push Not at hg
          have hlt : (s : ℝ) * t₁ < t₁ := by nlinarith [lt_of_le_of_ne s.2.2 h1]
          have h0le : 0 ≤ (s : ℝ) * t₁ := mul_nonneg s.2.1 ht₁_mem.1.1
          have h1le : (s : ℝ) * t₁ ≤ 1 := mul_le_one₀ s.2.2 ht₁_mem.1.1 ht₁_mem.1.2
          have hmemS : (s : ℝ) * t₁ ∈ S := ⟨⟨h0le, h1le⟩, by
            have hsub : (⟨min 1 (max 0 ((s : ℝ) * t₁)), cM _⟩ : UI) =
                ⟨(s : ℝ) * t₁, ⟨h0le, h1le⟩⟩ := Subtype.ext (by simp [min_eq_right h1le, max_eq_right h0le])
            rw [hsub]; exact hg.le⟩
          have := csInf_le ⟨0, fun u hu => hu.1.1⟩ hmemS
          linarith
    · intro s hs0 hs1; constructor
      · exact hre_int _ (by nlinarith) (by nlinarith [ht₁_mem.1.2])
      · by_contra hg; push Not at hg
        have hlt : (s : ℝ) * t₁ < t₁ := by nlinarith
        have h0le : 0 ≤ (s : ℝ) * t₁ := mul_nonneg s.2.1 ht₁_mem.1.1
        have h1le : (s : ℝ) * t₁ ≤ 1 := mul_le_one₀ s.2.2 ht₁_mem.1.1 ht₁_mem.1.2
        have hmemS : (s : ℝ) * t₁ ∈ S := ⟨⟨h0le, h1le⟩, by
          have hsub : (⟨min 1 (max 0 ((s : ℝ) * t₁)), cM _⟩ : UI) =
              ⟨(s : ℝ) * t₁, ⟨h0le, h1le⟩⟩ := Subtype.ext (by simp [min_eq_right h1le, max_eq_right h0le])
          rw [hsub]; exact hg⟩
        have := csInf_le ⟨0, fun u hu => hu.1.1⟩ hmemS
        linarith
  have hexit_ex (k : ℕ) :
      (∃ (yL yR : ℝ) (η : Path ((a : ℂ) + (yL : ℂ) * I) ((a_L : ℂ) + (yR : ℂ) * I)),
        y₁s (lo k) < yL ∧ yL < y₁s (hi k) ∧
        (∀ t : UI, a ≤ (η t).re ∧ (η t).re ≤ a_L) ∧
        (∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a < (η t).re ∧ (η t).re < a_L) ∧
        (∀ t : UI, (η t).im ≤ M₀) ∧
        (∀ t : UI, q + exp (η t) ∈ Kᶜ)) ∨
      (∃ (yL yR : ℝ) (η : Path ((a_R : ℂ) + (yL : ℂ) * I) ((b : ℂ) + (yR : ℂ) * I)),
        y₂s (lo k) < yR ∧ yR < y₂s (hi k) ∧
        (∀ t : UI, a_R ≤ (η t).re ∧ (η t).re ≤ b) ∧
        (∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a_R < (η t).re ∧ (η t).re < b) ∧
        (∀ t : UI, (η t).im ≤ M₀) ∧
        (∀ t : UI, q + exp (η t) ∈ Kᶜ)) := by
    obtain ⟨qk, hqk_R, hqk_gt, hqk_lt, hqk_Kc⟩ := hRk_hit_Kc k
    obtain ⟨Rb, hRb_sub⟩ := hKc.isBounded.subset_ball q
    let Rbig : ℝ := max Rb (2 * ρ) + 1
    let z_inf : ℂ := q + (Rbig : ℂ)
    have hz_inf_Kc : z_inf ∈ Kᶜ := fun hm => by
      have := mem_ball.mp (hRb_sub hm)
      rw [dist_eq, show z_inf - q = (Rbig : ℂ) by dsimp [z_inf]; ring,
        norm_real, norm_of_nonneg (by positivity)] at this
      linarith [le_max_left Rb (2 * ρ)]
    have hKc_path : IsPathConnected Kᶜ :=
      hKc.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp hKcompl
    obtain ⟨τ_raw, hτ_Kc⟩ := hKc_path.joinedIn (q + exp qk) hqk_Kc z_inf hz_inf_Kc
    have hτ_ne : ∀ t, τ_raw t - q ≠ 0 := fun t h =>
      hτ_Kc t (by rw [sub_eq_zero.mp h]; exact hq_K)
    obtain ⟨L₀, hL₀_exp, _⟩ := exists_exp_lift_of_ne_zero
      ⟨fun t => τ_raw t - q, τ_raw.continuous.sub continuous_const⟩ hτ_ne
    have hshift0 : ∃ m : ℤ, L₀ 0 + (m : ℂ) * (2 * π * I) = qk := by
      have heq : exp (L₀ 0) = exp qk := by
        simpa [τ_raw.source] using hL₀_exp 0
      obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp heq.symm
      exact ⟨m, by linear_combination -hm⟩
    obtain ⟨m₀, hm₀⟩ := hshift0
    let τ : C(UI, ℂ) := ⟨fun t => L₀ t + (m₀ : ℂ) * (2 * π * I), L₀.continuous.add continuous_const⟩
    have hτ0 : τ 0 = qk := hm₀
    have hτ_Kc' : ∀ t, q + exp (τ t) ∈ Kᶜ := fun t => by
      have : exp (τ t) = τ_raw t - q := by
        change exp (L₀ t + (m₀ : ℂ) * (2 * π * I)) = _
        rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]; exact hL₀_exp t
      rw [this, add_sub_cancel]; exact hτ_Kc t
    have hτ1_gt : b < (τ 1).re := by
      have : exp (τ 1) = z_inf - q := by
        change exp (L₀ 1 + (m₀ : ℂ) * (2 * π * I)) = _
        rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]; simpa [τ_raw.target] using hL₀_exp 1
      have hn : Real.exp (τ 1).re = Rbig := by
        have := congrArg (‖·‖) this
        rw [norm_exp, show z_inf - q = (Rbig : ℂ) by dsimp [z_inf]; ring,
          norm_real, norm_of_nonneg (by positivity)] at this; exact this
      have : 2 * ρ < Rbig := by linarith [le_max_right Rb (2 * ρ)]
      rw [← hn] at this
      simpa [hb_eq, Real.log_exp] using log_lt_log (by linarith) this
    exact strip_exit_from_lift hUK hab haL_gt haR_lt hM₀_gt_hi hM₀_lt_M
      σs hσs_U hσs_re_bd hσs_re_int hσs_im_bdd hy₁s_im_bdd hy₂s_im_bdd
      (lo k) (hi k) hqk_R.1 hqk_R.2.1 hqk_R.2.2.1 hqk_gt hqk_lt hqk_R.2.2.2.2.2.1 hqk_R.2.2.2.2.2.2
      τ hτ0 hτ_Kc' hτ1_gt
  let S_L : Set ℕ := { k | ∃ (yL yR : ℝ) (η : Path ((a : ℂ) + (yL : ℂ) * I) ((a_L : ℂ) + (yR : ℂ) * I)),
    y₁s (lo k) < yL ∧ yL < y₁s (hi k) ∧
    (∀ t : UI, a ≤ (η t).re ∧ (η t).re ≤ a_L) ∧
    (∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a < (η t).re ∧ (η t).re < a_L) ∧
    (∀ t, (η t).im ≤ M₀) ∧ (∀ t, q + exp (η t) ∈ Kᶜ) }
  let S_R : Set ℕ := { k | ∃ (yL yR : ℝ) (η : Path ((a_R : ℂ) + (yL : ℂ) * I) ((b : ℂ) + (yR : ℂ) * I)),
    y₂s (lo k) < yR ∧ yR < y₂s (hi k) ∧
    (∀ t : UI, a_R ≤ (η t).re ∧ (η t).re ≤ b) ∧
    (∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a_R < (η t).re ∧ (η t).re < b) ∧
    (∀ t, (η t).im ≤ M₀) ∧ (∀ t, q + exp (η t) ∈ Kᶜ) }
  have hinf : S_L.Infinite ∨ S_R.Infinite := by
    by_contra h; push Not at h
    exact Set.infinite_univ ((h.1.union h.2).subset fun k _ => hexit_ex k)
  rcases hinf with hL_inf | hR_inf
  · let κ : ℕ → ℕ := Nat.nth (· ∈ S_L)
    have hκ_mono : StrictMono κ := Nat.nth_strictMono hL_inf
    have hκ_mem : ∀ j, κ j ∈ S_L := fun j => Nat.nth_mem_of_infinite hL_inf j
    choose w₁ w₂ η hw_gt hw_lt hη_re hη_re_int hη_im hη_Kc using hκ_mem
    rcases hτ_ord with hinc | hdec
    · have hlo_eq (k : ℕ) : lo k = τ (2 * k) := by dsimp only [lo]; exact if_pos (hinc (Nat.lt_succ_self (2 * k)))
      have hhi_eq (k : ℕ) : hi k = τ (2 * k + 1) := by dsimp only [hi]; exact if_pos (hinc (Nat.lt_succ_self (2 * k)))
      have htr (j : ℕ) := htrunc_first haL_gt (lt_trans haL_lt ha'_lt) (σs (lo (κ j))) (fun s h0 h1 => (hσs_re_int _ s h0 h1).1)
      choose z₂ γ hγ_re hγ_re_int hγ_sub using htr
      exact strip_run_contradiction hKc hKloc hM_gt_hi hM₀_lt_M haL_gt id continuous_id (fun _ => rfl) (fun j => y₁s (lo (κ j))) z₂ w₁ w₂ γ η
        (fun j s => by obtain ⟨t, ht⟩ := hγ_sub j s; rw [ht]; exact hσs_im_bdd _ t)
        hγ_re hγ_re_int
        (fun j s => by obtain ⟨t, ht⟩ := hγ_sub j s; rw [ht]; exact hUK (hσs_U _ t))
        hη_im hη_re hη_re_int hη_Kc
        (fun j₁ j₂ hj => Or.inl ⟨hw_gt j₁, lt_trans (hw_lt j₁) (by
          rw [hhi_eq, hlo_eq]; exact hinc (by have := hκ_mono hj; omega))⟩)
    · have hlo_eq (k : ℕ) : lo k = τ (2 * k + 1) := by dsimp only [lo]; exact if_neg (not_lt.mpr (hdec (Nat.lt_succ_self (2 * k))).le)
      have hhi_eq (k : ℕ) : hi k = τ (2 * k) := by dsimp only [hi]; exact if_neg (not_lt.mpr (hdec (Nat.lt_succ_self (2 * k))).le)
      have htr (j : ℕ) := htrunc_first haL_gt (lt_trans haL_lt ha'_lt) (σs (hi (κ j))) (fun s h0 h1 => (hσs_re_int _ s h0 h1).1)
      choose z₂ γ hγ_re hγ_re_int hγ_sub using htr
      exact strip_run_contradiction hKc hKloc hM_gt_hi hM₀_lt_M haL_gt id continuous_id (fun _ => rfl) (fun j => y₁s (hi (κ j))) z₂ w₁ w₂ γ η
        (fun j s => by obtain ⟨t, ht⟩ := hγ_sub j s; rw [ht]; exact hσs_im_bdd _ t)
        hγ_re hγ_re_int
        (fun j s => by obtain ⟨t, ht⟩ := hγ_sub j s; rw [ht]; exact hUK (hσs_U _ t))
        hη_im hη_re hη_re_int hη_Kc
        (fun j₁ j₂ hj => Or.inr ⟨lt_trans (by
          rw [hhi_eq, hlo_eq]; exact hdec (by have := hκ_mono hj; omega)) (hw_gt j₁), hw_lt j₁⟩)
  · exact strip_contra_right hKc hKloc hUK (lt_trans haL_gt (lt_trans haL_lt haR_gt)) haR_lt
      hM_gt_hi hM₀_lt_M σs hσs_U hσs_re_int hσs_im_bdd hy2_lt_of_hy1_lt
      τ hτ_ord lo hi (fun _ => rfl) (fun _ => rfl) htrunc_first S_R hR_inf (fun _ hk => hk)
theorem exists_limit_at_boundary
    {K U : Set ℂ} {φ ψ : ℂ → ℂ} {A : ℝ}
    (hKc : IsCompact K) (hKloc : LocallyPathConnectedSpace K)
    (hKcompl : IsConnected Kᶜ)
    (hUo : IsOpen U) (hUbdd : IsBounded U)
    (hUK : U ⊆ K) (hfr : frontier U ⊆ frontier K)
    (hφ_diff : DOn φ (D1))
    (hφ_maps : MapsTo φ (D1) U)
    (hφ_deriv : ∀ z ∈ D1, deriv φ z ≠ 0)
    (hψ_diff : DOn ψ U)
    (hψ_maps : MapsTo ψ U (D1))
    (hleft_ψ : LeftInvOn ψ φ (D1))
    (hleft_φ : LeftInvOn φ ψ U)
    (hA : 0 < A)
    (henergy : ∫⁻ z in D1, ENNReal.ofReal (‖deriv φ z‖ ^ 2) ∂volume ≤ ENNReal.ofReal A)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ L ∈ frontier U, Tendsto φ (𝓝[D1] ζ) (𝓝 L) := by
  classical
  have hφ_inj : InjOn φ (D1) := hleft_ψ.injOn
  have hφ_surj : SurjOn φ (D1) U := fun y hy => ⟨ψ y, hψ_maps hy, hleft_φ hy⟩
  have hcl_sub : closure U ⊆ K := closure_minimal hUK hKc.isClosed
  have hcl_compact : IsCompact (closure U) := hKc.of_isClosed_subset isClosed_closure hcl_sub
  have hlim_fr : ∀ {u : ℕ → ℂ} {L : ℂ},
      (∀ n, u n ∈ D1) → Tendsto u atTop (𝓝 ζ) →
      Tendsto (fun n => φ (u n)) atTop (𝓝 L) → L ∈ frontier U := by
    intro u L hu htu htφ
    have hLcl : L ∈ closure U :=
      isClosed_closure.mem_of_tendsto htφ (Eventually.of_forall fun n => subset_closure (hφ_maps (hu n)))
    refine ⟨hLcl, fun hLint => ?_⟩
    have hLU : L ∈ U := by rwa [hUo.interior_eq] at hLint
    have hψ_t : Tendsto (fun n => ψ (φ (u n))) atTop (𝓝 (ψ L)) :=
      (hψ_diff.continuousOn.continuousAt (hUo.mem_nhds hLU)).tendsto.comp htφ
    have hψ_eq : (fun n => ψ (φ (u n))) = u := funext fun n => hleft_ψ (hu n)
    rw [hψ_eq] at hψ_t
    have hζ_eq : ζ = ψ L := tendsto_nhds_unique htu hψ_t
    have hlt := mem_ball_zero_iff.mp (hψ_maps hLU)
    rw [← hζ_eq, hζ] at hlt
    exact lt_irrefl 1 hlt
  let u₀ (n : ℕ) : ℂ := ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ζ
  have hu₀_mem : ∀ n, u₀ n ∈ D1 := fun n => by
    rw [mem_ball_zero_iff, norm_mul, hζ, mul_one, norm_real,
      norm_of_nonneg (show (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) by
        have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith)]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hu₀_tend : Tendsto u₀ atTop (𝓝 ζ) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
          simp only [Function.comp_apply]; push_cast; ring
      simpa using tendsto_const_nhds.sub this
    simpa [u₀] using (continuous_ofReal.tendsto 1 |>.comp h1).mul (tendsto_const_nhds (x := ζ))
  obtain ⟨L, _, τ₀, hτ₀, htL⟩ := hcl_compact.isSeqCompact (fun n => subset_closure (hφ_maps (hu₀_mem n)))
  have hL_fr : L ∈ frontier U := hlim_fr (fun n => hu₀_mem (τ₀ n)) (hu₀_tend.comp hτ₀.tendsto_atTop) htL
  refine ⟨L, hL_fr, ?_⟩
  by_contra hnot
  rw [tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hbad⟩ := hnot
  have hseq_w (n : ℕ) : ∃ w ∈ D1, ‖w - ζ‖ < 1 / ((n : ℝ) + 1) ∧ ε₀ ≤ ‖φ w - L‖ := by
    obtain ⟨w, hw, hd, hge⟩ := hbad (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨w, hw, by simpa [dist_eq] using hd, by simpa [dist_eq] using hge⟩
  choose wseq hw_ball hw_dist hw_far using hseq_w
  have hw_tend : Tendsto wseq atTop (𝓝 ζ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq]
    refine (hw_dist n).trans ?_
    rw [div_lt_iff₀ (by positivity)]
    have hgt : 1 / ε < (n : ℝ) + 1 := hN.trans (by exact_mod_cast (show N < n + 1 by omega))
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  obtain ⟨wlim, _, τw, hτw, htw⟩ := hcl_compact.isSeqCompact (fun n => subset_closure (hφ_maps (hw_ball n)))
  have hw_far_lim : ε₀ ≤ ‖wlim - L‖ :=
    ge_of_tendsto ((htw.sub tendsto_const_nhds).norm) (Eventually.of_forall fun n => hw_far (τw n))
  have hLw_ne : L ≠ wlim := fun h => by simp [h] at hw_far_lim; linarith
  let δstep (m : ℕ) (r_prev : ℝ) : ℝ :=
    min (min (r_prev / 2) (1 / 4)) (Real.exp (-(2 * π * A * ((m : ℝ) + 2) ^ 2)))
  have hstep (m : ℕ) (r_prev : ℝ) (hr_prev : 0 < r_prev) :
      ∃ r ∈ Ioo 0 (min (r_prev / 2) (1 / 4)), ∃ p₁ p₂ : ℂ,
        let θ := Real.arccos (r / 2)
        let B := 1 / ((m : ℝ) + 2)
        Tendsto (fun t : ℝ => φ (ζ * (1 - (r : ℂ) * exp ((t : ℂ) * I)))) (𝓝[<] θ) (𝓝 p₁) ∧
        Tendsto (fun t : ℝ => φ (ζ * (1 - (r : ℂ) * exp ((t : ℂ) * I)))) (𝓝[>] (-θ)) (𝓝 p₂) ∧
        (∀ t ∈ Ioo (-θ) θ, ‖φ (ζ * (1 - (r : ℂ) * exp ((t : ℂ) * I))) - p₁‖ ≤ B) ∧
        ‖p₁ - p₂‖ ≤ B := by
    let δ := δstep m r_prev
    have hδ0 : 0 < δ := lt_min (lt_min (half_pos hr_prev) (by norm_num)) (exp_pos _)
    have hδ1 : δ < 1 / 2 := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
    obtain ⟨r, ⟨hr1, hr2⟩, p₁, p₂, hp1, hp2, hdiam, hp12⟩ :=
      Mo235589Cara.courant_lebesgue hA hφ_diff henergy hζ hδ0 hδ1
    have hB_le : Real.sqrt (2 * π * A / Real.log (1 / δ)) ≤ 1 / ((m : ℝ) + 2) := by
      have hlog_ge : 2 * π * A * ((m : ℝ) + 2) ^ 2 ≤ Real.log (1 / δ) := by
        have hle : δ ≤ Real.exp (-(2 * π * A * ((m : ℝ) + 2) ^ 2)) := min_le_right _ _
        have h1 : Real.exp (2 * π * A * ((m : ℝ) + 2) ^ 2) ≤ 1 / δ := by
          rw [le_div_iff₀ hδ0]
          calc Real.exp (2 * π * A * ((m : ℝ) + 2) ^ 2) * δ
              ≤ Real.exp (2 * π * A * ((m : ℝ) + 2) ^ 2) *
                Real.exp (-(2 * π * A * ((m : ℝ) + 2) ^ 2)) :=
                mul_le_mul_of_nonneg_left hle (exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        simpa [Real.log_exp] using log_le_log (exp_pos _) h1
      have hdiv_le : 2 * π * A / Real.log (1 / δ) ≤ (1 / ((m : ℝ) + 2)) ^ 2 := by
        have hpos : 0 < 2 * π * A * ((m : ℝ) + 2) ^ 2 := by positivity
        calc 2 * π * A / Real.log (1 / δ)
            ≤ 2 * π * A / (2 * π * A * ((m : ℝ) + 2) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) hpos hlog_ge
          _ = (1 / ((m : ℝ) + 2)) ^ 2 := by field_simp [pi_ne_zero, hA.ne']
      exact (sqrt_le_sqrt hdiv_le).trans_eq (sqrt_sq (by positivity))
    exact ⟨r, ⟨lt_trans (sq_pos_of_pos hδ0) hr1, lt_of_lt_of_le hr2 (min_le_left _ _)⟩, p₁, p₂,
      hp1, hp2, fun t ht => (hdiam t ht).trans hB_le, hp12.trans hB_le⟩
  let rRec : ℕ → { r : ℝ // 0 < r } :=
    Nat.rec ⟨1 / 2, by norm_num⟩ fun m prev =>
      let h := hstep m prev.1 prev.2
      ⟨h.choose, h.choose_spec.1.1⟩
  let rseq (m : ℕ) : ℝ := (rRec (m + 1)).1
  have hr_spec (m : ℕ) : 0 < rseq m ∧ rseq m < 1 / 4 ∧ (m = 0 → rseq m < 1 / 4) ∧
      ∃ p₁ p₂ : ℂ,
        let θ := Real.arccos (rseq m / 2)
        let B := 1 / ((m : ℝ) + 2)
        Tendsto (fun t : ℝ => φ (ζ * (1 - (rseq m : ℂ) * exp ((t : ℂ) * I)))) (𝓝[<] θ) (𝓝 p₁) ∧
        Tendsto (fun t : ℝ => φ (ζ * (1 - (rseq m : ℂ) * exp ((t : ℂ) * I)))) (𝓝[>] (-θ)) (𝓝 p₂) ∧
        (∀ t ∈ Ioo (-θ) θ, ‖φ (ζ * (1 - (rseq m : ℂ) * exp ((t : ℂ) * I))) - p₁‖ ≤ B) ∧
        ‖p₁ - p₂‖ ≤ B := by
    have h := (hstep m (rRec m).1 (rRec m).2).choose_spec
    exact ⟨h.1.1, lt_of_lt_of_le h.1.2 (min_le_right _ _), fun _ => lt_of_lt_of_le h.1.2 (min_le_right _ _), h.2⟩
  have hr_anti : StrictAnti rseq := strictAnti_nat_of_succ_lt fun m =>
    lt_of_lt_of_le (hstep (m + 1) (rRec (m + 1)).1 (rRec (m + 1)).2).choose_spec.1.2
      ((min_le_left _ _).trans (by linarith [(rRec (m + 1)).2]))
  have hr_tend : Tendsto rseq atTop (𝓝 0) := by
    have hle : ∀ m : ℕ, rseq m ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      intro m; induction m with
      | zero => have := (hr_spec 0).2.1; norm_num; linarith
      | succ m ih =>
        have h1 : rseq (m + 1) < rseq m / 2 :=
          lt_of_lt_of_le (hstep (m + 1) (rRec (m + 1)).1 (rRec (m + 1)).2).choose_spec.1.2
            ((min_le_left _ _))
        calc rseq (m + 1) ≤ rseq m / 2 := h1.le
          _ ≤ (1 / 2 : ℝ) ^ (m + 1) / 2 := by linarith
          _ = (1 / 2 : ℝ) ^ (m + 2) := by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1))
      (fun m => (hr_spec m).1.le) hle
  have hp1_ex (m : ℕ) : ∃ p₁ ∈ closure U,
      ∀ t ∈ Ioo (-Real.arccos (rseq m / 2)) (Real.arccos (rseq m / 2)),
        ‖φ (ζ * (1 - (rseq m : ℂ) * exp ((t : ℂ) * I))) - p₁‖ ≤ 1 / ((m : ℝ) + 2) := by
    obtain ⟨_, _, _, p₁, _, hp1, _, hdiam, _⟩ := hr_spec m
    have hmem : p₁ ∈ closure U := by
      refine isClosed_closure.mem_of_tendsto hp1 ?_
      have hθ : 0 < Real.arccos (rseq m / 2) := arccos_pos.mpr (by linarith [(hr_spec m).2.1])
      filter_upwards [Ioo_mem_nhdsLT hθ] with t ht
      apply subset_closure; apply hφ_maps
      rw [mem_ball_zero_iff, norm_mul, hζ, one_mul]
      have hcos : rseq m / 2 < Real.cos t := by
        have h1 : Real.cos (Real.arccos (rseq m / 2)) = rseq m / 2 :=
          cos_arccos (by linarith [(hr_spec m).1]) (by linarith [(hr_spec m).2.1])
        rw [← h1, ← cos_abs t]
        have habs : |t| < Real.arccos (rseq m / 2) := by rw [abs_of_pos ht.1]; exact ht.2
        have hmem1 : |t| ∈ Icc (0 : ℝ) π := ⟨abs_nonneg t, habs.le.trans (arccos_le_pi _)⟩
        have hmem2 : Real.arccos (rseq m / 2) ∈ Icc (0 : ℝ) π := ⟨arccos_nonneg _, arccos_le_pi _⟩
        exact strictAntiOn_cos hmem1 hmem2 habs
      exact norm_one_sub_mul_exp_lt_one (hr_spec m).1 hcos
    exact ⟨p₁, hmem, hdiam⟩
  choose p₁seq hp₁_cl hp₁_diam using hp1_ex
  obtain ⟨q, hq_cl, τq, hτq, htq⟩ := hcl_compact.isSeqCompact hp₁_cl
  have hex_tgt : ∃ (wt : ℂ) (vseq : ℕ → ℂ), wt ≠ q ∧
      (∀ n, vseq n ∈ D1) ∧ Tendsto vseq atTop (𝓝 ζ) ∧ Tendsto (fun n => φ (vseq n)) atTop (𝓝 wt) := by
    by_cases hLq : L = q
    · exact ⟨wlim, fun n => wseq (τw n), hLq ▸ hLw_ne.symm, fun n => hw_ball (τw n),
        hw_tend.comp hτw.tendsto_atTop, htw⟩
    · exact ⟨L, fun n => u₀ (τ₀ n), hLq, fun n => hu₀_mem (τ₀ n),
        hu₀_tend.comp hτ₀.tendsto_atTop, htL⟩
  obtain ⟨wt, vseq, hwt_ne, hv_ball, hv_tend, hv_φtend⟩ := hex_tgt
  let ρ : ℝ := ‖wt - q‖ / 4
  have hρ : 0 < ρ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwt_ne)) (by norm_num)
  have hcc_small : ∀ᶠ j in atTop, ∀ z ∈ D1, ‖z - ζ‖ = rseq (τq j) → ‖φ z - q‖ < ρ / 2 := by
    have h1 := Metric.tendsto_atTop.mp htq (ρ / 4) (by positivity)
    have h2 : ∀ᶠ j in atTop, 1 / ((τq j : ℝ) + 2) < ρ / 4 := by
      have ht0 : Tendsto (fun j : ℕ => 1 / ((τq j : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).comp hτq.tendsto_atTop
          |>.congr fun j => by simp only [Function.comp_apply]; push_cast; ring
      exact ht0.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N1, hN1⟩ := h1
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp h2
    refine eventually_atTop.mpr ⟨max N1 N2, fun j hj z hz hdist => ?_⟩
    obtain ⟨t, ht, hzeq⟩ := mem_crosscut_arc_of_mem_ball hζ (hr_spec (τq j)).1
      ((hr_spec (τq j)).2.1.trans (by norm_num)) hz hdist
    have hd1 : ‖φ z - p₁seq (τq j)‖ ≤ 1 / ((τq j : ℝ) + 2) := by rw [hzeq]; exact hp₁_diam (τq j) t ht
    have hd2 : ‖p₁seq (τq j) - q‖ < ρ / 4 := by
      simpa [dist_eq] using hN1 j (le_trans (le_max_left _ _) hj)
    have hd3 : 1 / ((τq j : ℝ) + 2) < ρ / 4 := hN2 j (le_trans (le_max_right _ _) hj)
    have htri := norm_add_le (φ z - p₁seq (τq j)) (p₁seq (τq j) - q)
    rw [sub_add_sub_cancel] at htri
    linarith
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hcc_small
  have hshell_step (j_prev : ℕ) (hj : J₀ ≤ j_prev) :
      ∃ j_next > j_prev, ∃ v ∈ D1,
        rseq (τq j_next) < ‖v - ζ‖ ∧ ‖v - ζ‖ < rseq (τq j_prev) ∧ 3 * ρ < ‖φ v - q‖ := by
    have h1 := Metric.tendsto_atTop.mp hv_tend (rseq (τq j_prev)) (hr_spec (τq j_prev)).1
    have h2 := Metric.tendsto_atTop.mp hv_φtend ρ hρ
    obtain ⟨N1, hN1⟩ := h1; obtain ⟨N2, hN2⟩ := h2
    let n := max N1 N2
    let v := vseq n
    have hv_b : v ∈ D1 := hv_ball n
    have hv_lt : ‖v - ζ‖ < rseq (τq j_prev) := by simpa [dist_eq] using hN1 n (le_max_left _ _)
    have hv_pos : 0 < ‖v - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => by
      have := mem_ball_zero_iff.mp hv_b; rw [h, hζ] at this; linarith)
    have hv_far : 3 * ρ < ‖φ v - q‖ := by
      have hd : ‖φ v - wt‖ < ρ := by simpa [dist_eq] using hN2 n (le_max_right _ _)
      have htri := norm_add_le (φ v - wt) (wt - q)
      have htri2 := norm_add_le (wt - φ v) (φ v - q)
      rw [sub_add_sub_cancel] at htri2
      have hrev : ‖wt - φ v‖ = ‖φ v - wt‖ := norm_sub_rev _ _
      have hwq : ‖wt - q‖ = 4 * ρ := by dsimp [ρ]; ring
      linarith
    obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp (hr_tend.comp hτq.tendsto_atTop) ‖v - ζ‖ hv_pos
    let j_next := max (j_prev + 1) N3
    have hj_lt : rseq (τq j_next) < ‖v - ζ‖ := by
      have := hN3 j_next (le_max_right _ _)
      simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_pos (hr_spec (τq j_next)).1] at this
      exact this
    exact ⟨j_next, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), v, hv_b, hj_lt, hv_lt, hv_far⟩
  let jRec : ℕ → { j : ℕ // J₀ ≤ j } :=
    Nat.rec ⟨J₀, le_refl _⟩ fun _ prev =>
      let h := hshell_step prev.1 prev.2
      ⟨h.choose, le_trans prev.2 h.choose_spec.1.le⟩
  have hmono_jRec : StrictMono (fun i => (jRec i).1) :=
    strictMono_nat_of_lt_succ fun i => (hshell_step (jRec i).1 (jRec i).2).choose_spec.1
  have hr_jRec_anti {i j : ℕ} (hij : i ≤ j) : rseq (τq (jRec j).1) ≤ rseq (τq (jRec i).1) :=
    hr_anti.antitone (hτq.monotone (hmono_jRec.monotone hij))
  let a : ℝ := Real.log ρ
  let b : ℝ := Real.log (2 * ρ)
  have hab : a < b := log_lt_log hρ (by linarith)
  have hσ_ex (k : ℕ) : ∃ (y₁ y₂ : ℝ) (σ : Path ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I)),
      (∀ t : UI, q + exp (σ t) ∈ U) ∧
      (∀ t : UI, a ≤ (σ t).re ∧ (σ t).re ≤ b) ∧
      (∀ t : UI, 0 < (t : ℝ) → (t : ℝ) < 1 → a < (σ t).re ∧ (σ t).re < b) ∧
      (∀ t : UI, ∃ z ∈ D1,
        rseq (τq (jRec (k + 1)).1) < ‖z - ζ‖ ∧ ‖z - ζ‖ < rseq (τq (jRec k).1) ∧
        φ z = q + exp (σ t)) := by
    let j0 := (jRec k).1
    let j1 := (jRec (k + 1)).1
    let r_out := rseq (τq j0)
    let r_in := rseq (τq j1)
    obtain ⟨_, v, hv_b, hv_gt, hv_lt, hv_far⟩ := (hshell_step j0 (jRec k).2).choose_spec
    have hr_out_mem : ζ * (1 - (r_out : ℂ)) ∈ D1 := by
      rw [mem_ball_zero_iff, norm_mul, hζ, one_mul]
      have heq : 1 - (r_out : ℂ) = ((1 - r_out : ℝ) : ℂ) := by push_cast; ring
      rw [heq, norm_real, norm_of_nonneg (by linarith [(hr_spec (τq j0)).2.1])]
      linarith [(hr_spec (τq j0)).1]
    have hstart_lt : ‖φ (ζ * (1 - (r_out : ℂ))) - q‖ < ρ / 2 :=
      hJ₀ j0 (jRec k).2 _ hr_out_mem (by
        have heq : ζ * (1 - (r_out : ℂ)) - ζ = -((r_out : ℂ) * ζ) := by ring
        rw [heq, norm_neg, norm_mul, hζ, mul_one, norm_real,
          norm_of_nonneg (hr_spec (τq j0)).1.le])
    exact exists_shell_crossing hζ hρ (hr_spec (τq j1)).1 ((hr_spec (τq j0)).2.1.trans (by norm_num))
      hφ_diff hφ_maps hv_b hv_gt hv_lt hv_far hstart_lt
  choose y₁raw y₂raw σraw hσ_U hσ_re hσ_re_int hσ_shell using hσ_ex
  have hsep {k l : ℕ} (hkl : k < l) {x y : ℂ} (γ : Path x y)
      (hγU : ∀ t, γ t ∈ U) (hx : x ∈ range (fun s => q + exp (σraw k s)))
      (hy : y ∈ range (fun s => q + exp (σraw l s))) :
      ∃ t, ‖γ t - q‖ < ρ / 2 := by
    obtain ⟨sk, hsk⟩ := hx; obtain ⟨sl, hsl⟩ := hy
    obtain ⟨zk, hzk_b, hzk_gt, hzk_lt, hφzk⟩ := hσ_shell k sk
    obtain ⟨zl, hzl_b, hzl_gt, hzl_lt, hφzl⟩ := hσ_shell l sl
    have hr_mid_le : rseq (τq (jRec l).1) ≤ rseq (τq (jRec (k + 1)).1) :=
      hr_jRec_anti (Nat.succ_le_of_lt hkl)
    let f (t : UI) : ℂ := ψ (γ t)
    have hf_ball : ∀ t, f t ∈ D1 := fun t => hψ_maps (hγU t)
    have hf_eq : ∀ t, φ (f t) = γ t := fun t => hleft_φ (hγU t)
    have hfk : f 0 = zk := hφ_inj (hf_ball 0) hzk_b (by rw [hf_eq 0, γ.source, ← hsk, hφzk])
    have hfl : f 1 = zl := hφ_inj (hf_ball 1) hzl_b (by rw [hf_eq 1, γ.target, ← hsl, hφzl])
    have hf_cont : Continuous f := hψ_diff.continuousOn.comp_continuous γ.continuous hγU
    have h0_gt : rseq (τq (jRec (k + 1)).1) < ‖f 0 - ζ‖ := by rw [hfk]; exact hzk_gt
    have h1_lt : ‖f 1 - ζ‖ < rseq (τq (jRec (k + 1)).1) := by rw [hfl]; exact lt_of_lt_of_le hzl_lt hr_mid_le
    let clamp (x : ℝ) : UI := ⟨min 1 (max 0 x), cM _⟩
    have hc_cont : Continuous (fun x : ℝ => ‖f (clamp x) - ζ‖) :=
      continuous_norm.comp ((hf_cont.comp (hcU)).sub continuous_const)
    have h0_eq : clamp 0 = 0 := Subtype.ext (by simp [clamp])
    have h1_eq : clamp 1 = 1 := Subtype.ext (by simp [clamp])
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
      hc_cont.continuousOn (by rw [h0_eq, h1_eq]; exact ⟨h1_lt.le, h0_gt.le⟩)
    refine ⟨clamp t, ?_⟩
    rw [← hf_eq (clamp t)]
    exact hJ₀ (jRec (k + 1)).1 (jRec (k + 1)).2 (f (clamp t)) (hf_ball (clamp t)) ht
  let shiftPath (k : ℕ) (m : ℤ) :
      Path ((a : ℂ) + ((y₁raw k + (m : ℝ) * (2 * π) : ℝ) : ℂ) * I)
           ((b : ℂ) + ((y₂raw k + (m : ℝ) * (2 * π) : ℝ) : ℂ) * I) :=
    { toFun := fun t => σraw k t + (m : ℂ) * (2 * π * I)
      continuous_toFun := (σraw k).continuous.add continuous_const
      source' := by rw [(σraw k).source]; push_cast; ring
      target' := by rw [(σraw k).target]; push_cast; ring }
  have hshift_ex (k : ℕ) : ∃ m : ℤ,
      y₁raw (k + 1) + (m : ℝ) * (2 * π) ∈ Set.Ioo (y₁raw 0) (y₁raw 0 + 2 * π) := by
    let d : ℝ := (y₁raw (k + 1) - y₁raw 0) / (2 * π)
    let m : ℤ := -⌊d⌋
    have hpos : (0 : ℝ) < 2 * π := by positivity
    have hd_eq : d * (2 * π) = y₁raw (k + 1) - y₁raw 0 := div_mul_cancel₀ _ hpos.ne'
    have hlo : y₁raw 0 ≤ y₁raw (k + 1) + (m : ℝ) * (2 * π) := by
      have h1 : (⌊d⌋ : ℝ) * (2 * π) ≤ d * (2 * π) := mul_le_mul_of_nonneg_right (Int.floor_le d) hpos.le
      have hm_eq : (m : ℝ) = -(⌊d⌋ : ℝ) := by dsimp only [m]; push_cast; rfl
      rw [hm_eq]; linarith
    have hhi : y₁raw (k + 1) + (m : ℝ) * (2 * π) < y₁raw 0 + 2 * π := by
      have h1 : d * (2 * π) < ((⌊d⌋ : ℝ) + 1) * (2 * π) := mul_lt_mul_of_pos_right (Int.lt_floor_add_one d) hpos
      have hm_eq : (m : ℝ) = -(⌊d⌋ : ℝ) := by dsimp only [m]; push_cast; rfl
      rw [hm_eq]; linarith
    have hne : y₁raw (k + 1) + (m : ℝ) * (2 * π) ≠ y₁raw 0 := fun heq => by
      have hexp : exp (σraw (k + 1) 0) = exp (σraw 0 0) := by
        rw [(σraw (k + 1)).source, (σraw 0).source]
        have hdiff : ((a : ℂ) + (y₁raw (k + 1) : ℂ) * I) - ((a : ℂ) + (y₁raw 0 : ℂ) * I) =
            ((-m : ℤ) : ℂ) * (2 * π * I) := by
          push_cast; linear_combination I * (by exact_mod_cast heq : (y₁raw (k + 1) : ℂ) + (m : ℂ) * (2 * π) = (y₁raw 0 : ℂ))
        exact exp_eq_exp_iff_exists_int.mpr ⟨-m, hdiff ▸ by ring⟩
      obtain ⟨z1, hb1, hgt1, hlt1, hφ1⟩ := hσ_shell (k + 1) 0
      obtain ⟨z0, hb0, hgt0, hlt0, hφ0⟩ := hσ_shell 0 0
      have hφeq : φ z1 = φ z0 := by rw [hφ1, hφ0, hexp]
      have hz_eq : z1 = z0 := hφ_inj hb1 hb0 hφeq
      subst hz_eq
      have hle : rseq (τq (jRec (k + 1)).1) ≤ rseq (τq (jRec 1).1) :=
        hr_jRec_anti (Nat.succ_le_succ (Nat.zero_le k))
      linarith
    exact ⟨m, lt_of_le_of_ne hlo hne.symm, hhi⟩
  choose mshift hmshift using hshift_ex
  let y₁s (k : ℕ) : ℝ := y₁raw (k + 1) + (mshift k : ℝ) * (2 * π)
  let y₂s (k : ℕ) : ℝ := y₂raw (k + 1) + (mshift k : ℝ) * (2 * π)
  let σs (k : ℕ) : Path ((a : ℂ) + (y₁s k : ℂ) * I) ((b : ℂ) + (y₂s k : ℂ) * I) :=
    shiftPath (k + 1) (mshift k)
  have hσ_disj {k l : ℕ} (hkl : k ≠ l) (s t : UI) : σs k s ≠ σs l t := by
    intro heq
    have hexp : exp (σraw (k + 1) s) = exp (σraw (l + 1) t) := by
      have h1 : exp (σs k s) = exp (σraw (k + 1) s) := by
        change exp (σraw (k + 1) s + (mshift k : ℂ) * (2 * π * I)) = _
        rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      have h2 : exp (σs l t) = exp (σraw (l + 1) t) := by
        change exp (σraw (l + 1) t + (mshift l : ℂ) * (2 * π * I)) = _
        rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      rw [← h1, ← h2, heq]
    obtain ⟨zk, hbk, hgtk, hltk, hφk⟩ := hσ_shell (k + 1) s
    obtain ⟨zl, hbl, hgtl, hltl, hφl⟩ := hσ_shell (l + 1) t
    have hz_eq : zk = zl := hφ_inj hbk hbl (by rw [hφk, hφl, hexp])
    subst hz_eq
    rcases lt_or_gt_of_ne hkl with h | h
    · have := hr_jRec_anti (Nat.succ_le_of_lt (Nat.succ_lt_succ h)); linarith
    · have := hr_jRec_anti (Nat.succ_le_of_lt (Nat.succ_lt_succ h)); linarith
  have hσ_disj0 (k : ℕ) (m : ℤ) (s t : UI) : σs k s ≠ shiftPath 0 m t := by
    intro heq
    have hexp : exp (σraw (k + 1) s) = exp (σraw 0 t) := by
      have h1 : exp (σs k s) = exp (σraw (k + 1) s) := by
        change exp (σraw (k + 1) s + (mshift k : ℂ) * (2 * π * I)) = _
        rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      have h2 : exp (shiftPath 0 m t) = exp (σraw 0 t) := by
        change exp (σraw 0 t + (m : ℂ) * (2 * π * I)) = _
        rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      rw [← h1, ← h2, heq]
    obtain ⟨zk, hbk, _, hltk, hφk⟩ := hσ_shell (k + 1) s
    obtain ⟨z0, hb0, hgt0, _, hφ0⟩ := hσ_shell 0 t
    have hz_eq : zk = z0 := hφ_inj hbk hb0 (by rw [hφk, hφ0, hexp])
    subst hz_eq
    have hle : rseq (τq (jRec (k + 1)).1) ≤ rseq (τq (jRec 1).1) :=
      hr_jRec_anti (Nat.succ_le_succ (Nat.zero_le k))
    linarith
  obtain ⟨tmax0, _, htmax0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_im.comp (σraw 0).continuous).continuousOn
  obtain ⟨tmin0, _, htmin0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_im.comp (σraw 0).continuous).continuousOn
  let y_lo : ℝ := (σraw 0 tmin0).im
  let y_hi : ℝ := (σraw 0 tmax0).im + 2 * π
  have hσ0_im_lo : ∀ t, y_lo ≤ (σraw 0 t).im := fun t => htmin0 (Set.mem_univ t)
  have hσ0_im_hi : ∀ t, (σraw 0 t).im ≤ (σraw 0 tmax0).im := fun t => htmax0 (Set.mem_univ t)
  have hσs_im_bdd (k : ℕ) (t : UI) : y_lo ≤ (σs k t).im ∧ (σs k t).im ≤ y_hi := by
    obtain ⟨tmaxk, _, htmaxk⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_im.comp (σs k).continuous).continuousOn
    obtain ⟨tmink, _, htmink⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_im.comp (σs k).continuous).continuousOn
    let M' : ℝ := max y_hi (σs k tmaxk).im + 2
    have hM'_gt_hi : y_hi < M' := by linarith [le_max_left y_hi (σs k tmaxk).im]
    have hM'_gt_k : (σs k tmaxk).im < M' := by linarith [le_max_right y_hi (σs k tmaxk).im]
    have hσ0_re' : ∀ s : UI, 0 < (s : ℝ) → (s : ℝ) < 1 → a < (σraw 0 s).re :=
      fun s h0 h1 => (hσ_re_int 0 s h0 h1).1
    have hσ0_re_ge' : ∀ s, a ≤ (σraw 0 s).re := fun s => (hσ_re 0 s).1
    have hσ01_re' : ∀ s : UI, 0 < (s : ℝ) → (s : ℝ) < 1 → a < (shiftPath 0 1 s).re :=
      fun s h0 h1 => by simpa [shiftPath] using (hσ_re_int 0 s h0 h1).1
    have hσ01_re_ge' : ∀ s, a ≤ (shiftPath 0 1 s).re := fun s => by simpa [shiftPath] using (hσ_re 0 s).1
    have hσs_re_int' : ∀ s : UI, 0 < (s : ℝ) → (s : ℝ) < 1 → a < (σs k s).re ∧ (σs k s).re < b :=
      fun s h0 h1 => by simpa [σs, shiftPath] using hσ_re_int (k + 1) s h0 h1
    have hσs_re_bd' : ∀ s : UI, a ≤ (σs k s).re ∧ (σs k s).re ≤ b :=
      fun s => by simpa [σs, shiftPath] using hσ_re (k + 1) s
    let S_int : Set ℂ := σs k '' { s : UI | 0 < (s : ℝ) ∧ (s : ℝ) < 1 }
    have hSint_conn : IsPreconnected S_int := by
      let img_eq : S_int = (fun x : ℝ => σs k ⟨min 1 (max 0 x), cM _⟩) '' Ioo 0 1 := by
        ext z; constructor
        · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
          exact ⟨s.1, ⟨h0, h1⟩, congrArg _ (Subtype.ext (by change min 1 (max 0 s.1) = s.1; rw [max_eq_right h0.le, min_eq_right h1.le]))⟩
        · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
          exact ⟨⟨min 1 (max 0 x), _⟩, ⟨by simp [max_eq_right h0.le, min_eq_right h1.le, h0], by simp [max_eq_right h0.le, min_eq_right h1.le, h1]⟩, rfl⟩
      rw [img_eq]
      exact (convex_Ioo (0 : ℝ) 1).isPreconnected.image _
        ((σs k).continuous.comp (hcU)).continuousOn
    have hdisj_lo : Disjoint S_int (range (closeTop (M := M') (σraw 0))) := by
      rw [disjoint_left]
      rintro z ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨u, hu⟩
      rcases closeTop_range_subset (M := M') (σraw 0) u with ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩) | ⟨v, hv⟩
      · have h0 : shiftPath 0 0 v = σraw 0 v := by simp [shiftPath]
        exact hσ_disj0 k 0 s v (by rw [h0, hv, hu])
      · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this
        linarith [(hσs_re_int' s hs0 hs1).2]
      · have h_im := congrArg Complex.im (hv.trans hu); rw [segPath_im_eq_of_eq (by simp)] at h_im; simp at h_im
        have hs_le : (σs k s).im ≤ (σs k tmaxk).im := htmaxk (Set.mem_univ s)
        linarith [hs_le, hM'_gt_k]
      · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this
        linarith [(hσs_re_int' s hs0 hs1).1]
    have hdisj_hi : Disjoint S_int (range (closeTop (M := M') (shiftPath 0 1))) := by
      rw [disjoint_left]
      rintro z ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨u, hu⟩
      rcases closeTop_range_subset (M := M') (shiftPath 0 1) u with ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩) | ⟨v, hv⟩
      · exact hσ_disj0 k 1 s v (by rw [hv, hu])
      · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this
        linarith [(hσs_re_int' s hs0 hs1).2]
      · have h_im := congrArg Complex.im (hv.trans hu); rw [segPath_im_eq_of_eq (by simp)] at h_im; simp at h_im
        have hs_le : (σs k s).im ≤ (σs k tmaxk).im := htmaxk (Set.mem_univ s)
        linarith [hs_le, hM'_gt_k]
      · have := congrArg Complex.re (hv.trans hu); rw [segPath_re_eq_of_eq (by simp)] at this; simp at this
        linarith [(hσs_re_int' s hs0 hs1).1]
    have hwind_lo_eq : ∀ z ∈ S_int, wind (closeTop (M := M') (σraw 0)) z = 1 := by
      have hy0_hi : y₁raw 0 ≤ (σraw 0 tmax0).im := by
        have := hσ0_im_hi 0; rw [(σraw 0).source] at this; simpa using this
      have hev := wind_closeTop_eq_one_near_left_pt (M := M') hab (σraw 0) hσ0_re' hσ0_re_ge'
        (y₀ := y₁s k) (hmshift k).1 (by linarith [(hmshift k).2])
      have hcont0 : ContinuousAt (fun x : ℝ => σs k ⟨min 1 (max 0 x), cM _⟩) 0 :=
        ((σs k).continuous.comp (hcU)).continuousAt
      have hev' : ∀ᶠ x : ℝ in 𝓝[>] 0, a < (σs k ⟨min 1 (max 0 x), cM _⟩).re →
          wind (closeTop (M := M') (σraw 0)) (σs k ⟨min 1 (max 0 x), cM _⟩) = 1 :=
        ((hcont0.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa [(σs k).source] using hev))
      obtain ⟨x, ⟨hx0, hx1⟩, hwx⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one) hev').exists
      let s₀ : UI := ⟨min 1 (max 0 x), cM _⟩
      have hs₀_int : 0 < (s₀ : ℝ) ∧ (s₀ : ℝ) < 1 := ⟨by simp [s₀, max_eq_right hx0.le, min_eq_right hx1.le, hx0], by simp [s₀, max_eq_right hx0.le, min_eq_right hx1.le, hx1]⟩
      have hval := hwx (hσs_re_int' s₀ hs₀_int.1 hs₀_int.2).1
      intro z hz
      exact (wind_eq_on_connected _ hSint_conn hdisj_lo.subset_compl_right hz ⟨s₀, hs₀_int, rfl⟩).trans hval
    have hwind_hi_eq : ∀ z ∈ S_int, wind (closeTop (M := M') (shiftPath 0 1)) z = 0 := by
      have hy0_hi : y₁raw 0 ≤ (σraw 0 tmax0).im := by
        have := hσ0_im_hi 0; rw [(σraw 0).source] at this; simpa using this
      have hlt_y : y₁s k < y₁raw 0 + ((1 : ℤ) : ℝ) * (2 * π) := by
        simpa [y₁s] using (hmshift k).2
      have hlt_M' : y₁raw 0 + ((1 : ℤ) : ℝ) * (2 * π) ≤ M' := by
        have h1 : y₁raw 0 + 2 * π ≤ y_hi := by
          change y₁raw 0 + 2 * π ≤ (σraw 0 tmax0).im + 2 * π; linarith [hy0_hi]
        push_cast; linarith [h1, hM'_gt_hi]
      have hev := wind_closeTop_eq_zero_near_left_pt (M := M') hab (shiftPath 0 1) hσ01_re' hσ01_re_ge'
        (y₀ := y₁s k) hlt_y hlt_M'
      have hcont0 : ContinuousAt (fun x : ℝ => σs k ⟨min 1 (max 0 x), cM _⟩) 0 :=
        ((σs k).continuous.comp (hcU)).continuousAt
      have hev0 : ∀ᶠ z : ℂ in 𝓝 ((σs k) ⟨min 1 (max 0 (0 : ℝ)), cM _⟩),
          wind (closeTop (M := M') (shiftPath 0 1)) z = 0 := by
        have hz0 : (⟨min 1 (max 0 (0 : ℝ)), cM _⟩ : UI) = 0 :=
          Subtype.ext (by norm_num)
        rw [hz0, (σs k).source]; exact hev
      have hev' := (hcont0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually hev0
      obtain ⟨x, ⟨hx0, hx1⟩, hwx⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one) hev').exists
      let s₀ : UI := ⟨min 1 (max 0 x), cM _⟩
      have hs₀_int : 0 < (s₀ : ℝ) ∧ (s₀ : ℝ) < 1 := ⟨by simp [s₀, max_eq_right hx0.le, min_eq_right hx1.le, hx0], by simp [s₀, max_eq_right hx0.le, min_eq_right hx1.le, hx1]⟩
      intro z hz
      exact (wind_eq_on_connected _ hSint_conn hdisj_hi.subset_compl_right hz ⟨s₀, hs₀_int, rfl⟩).trans hwx
    have hlo : y_lo ≤ (σs k t).im := by
      by_contra hlt; push Not at hlt
      by_cases h0 : (t : ℝ) = 0
      · have h1 := hσ0_im_lo 0; rw [(σraw 0).source] at h1; simp at h1
        rw [show t = 0 from Subtype.ext h0, (σs k).source] at hlt; simp at hlt; linarith [(hmshift k).1]
      · by_cases h1 : (t : ℝ) = 1
        · have hge := hσ0_im_lo 0; rw [(σraw 0).source] at hge; simp at hge
          have hmem : ∀ᶠ s : ℝ in 𝓝[<] 1, (σs k ⟨min 1 (max 0 s), cM _⟩).im < y_lo := by
            have hc : ContinuousAt (fun s : ℝ => (σs k ⟨min 1 (max 0 s), cM _⟩).im) 1 :=
              (continuous_im.comp ((σs k).continuous.comp (hcU))).continuousAt
            exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by simpa [show t = 1 from Subtype.ext h1] using hlt))
          obtain ⟨s, ⟨hs0, hs1⟩, him_lt⟩ := (Eventually.and (Ioo_mem_nhdsLT zero_lt_one) hmem).exists
          let sI : UI := ⟨min 1 (max 0 s), cM _⟩
          have h1' := hwind_lo_eq (σs k sI) ⟨sI, ⟨by simp [sI, max_eq_right hs0.le, min_eq_right hs1.le, hs0], by simp [sI, max_eq_right hs0.le, min_eq_right hs1.le, hs1]⟩, rfl⟩
          have h0' := wind_closeTop_eq_zero_of_im_lt (M := M') (σraw 0) (m := y_lo)
            (by have := hσ0_im_lo 0; rw [(σraw 0).source] at this; simpa using this)
            (by have := hσ0_im_lo 1; rw [(σraw 0).target] at this; simpa using this)
            (by have := hσ0_im_lo tmax0; dsimp [y_hi] at hM'_gt_hi; linarith [pi_pos]) hσ0_im_lo him_lt
          change wind (closeTop (M := M') (σraw 0)) (σs k sI) = 1 at h1'
          change wind (closeTop (M := M') (σraw 0)) (σs k sI) = 0 at h0'
          omega
        · have h1' := hwind_lo_eq (σs k t) ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩, rfl⟩
          have h0' := wind_closeTop_eq_zero_of_im_lt (M := M') (σraw 0) (m := y_lo)
            (by have := hσ0_im_lo 0; rw [(σraw 0).source] at this; simpa using this)
            (by have := hσ0_im_lo 1; rw [(σraw 0).target] at this; simpa using this)
            (by have := hσ0_im_lo tmax0; dsimp [y_hi] at hM'_gt_hi; linarith [pi_pos]) hσ0_im_lo hlt
          omega
    have hhi : (σs k t).im ≤ y_hi := by
      by_contra hgt; push Not at hgt
      by_cases h0 : (t : ℝ) = 0
      · rw [show t = 0 from Subtype.ext h0, (σs k).source] at hgt; simp at hgt
        have := hσ0_im_hi 0; rw [(σraw 0).source] at this; simp at this; linarith [(hmshift k).2]
      · by_cases h1 : (t : ℝ) = 1
        · have hmem : ∀ᶠ s : ℝ in 𝓝[<] 1, y_hi < (σs k ⟨min 1 (max 0 s), cM _⟩).im := by
            have hc : ContinuousAt (fun s : ℝ => (σs k ⟨min 1 (max 0 s), cM _⟩).im) 1 :=
              (continuous_im.comp ((σs k).continuous.comp (hcU))).continuousAt
            exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds (by simpa [show t = 1 from Subtype.ext h1] using hgt))
          obtain ⟨s, ⟨hs0, hs1⟩, him_gt⟩ := (Eventually.and (Ioo_mem_nhdsLT zero_lt_one) hmem).exists
          let sI : UI := ⟨min 1 (max 0 s), cM _⟩
          have hsI_int : 0 < (sI : ℝ) ∧ (sI : ℝ) < 1 := ⟨by simp [sI, max_eq_right hs0.le, min_eq_right hs1.le, hs0], by simp [sI, max_eq_right hs0.le, min_eq_right hs1.le, hs1]⟩
          have h0' := hwind_hi_eq (σs k sI) ⟨sI, hsI_int, rfl⟩
          have hle_max : (σs k sI).im ≤ (σs k tmaxk).im := htmaxk (Set.mem_univ sI)
          have h1' := wind_closeTop_eq_one_near_top (M := M') (M₀ := (y_hi + (σs k sI).im) / 2) hab (shiftPath 0 1)
            hσ01_re' hσ01_re_ge'
            (fun u => by
              have hu := hσ0_im_hi u
              have him_u : (shiftPath 0 1 u).im = (σraw 0 u).im + 2 * π := by simp [shiftPath]
              dsimp [y_hi]; linarith)
            (by have := hσ0_im_hi 0; rw [(σraw 0).source] at this; simp at this; dsimp [y_hi]; linarith)
            (by have := hσ0_im_hi 1; rw [(σraw 0).target] at this; simp at this; dsimp [y_hi]; linarith)
            (by linarith [hle_max, hM'_gt_k])
            (hσs_re_int' sI hsI_int.1 hsI_int.2).1 (hσs_re_int' sI hsI_int.1 hsI_int.2).2
            (by linarith) (by linarith [hle_max, hM'_gt_k])
          omega
        · have ht_int : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩
          have h0' := hwind_hi_eq (σs k t) ⟨t, ht_int, rfl⟩
          have hle_max : (σs k t).im ≤ (σs k tmaxk).im := htmaxk (Set.mem_univ t)
          have h1' := wind_closeTop_eq_one_near_top (M := M') (M₀ := (y_hi + (σs k t).im) / 2) hab (shiftPath 0 1)
            hσ01_re' hσ01_re_ge'
            (fun u => by
              have hu := hσ0_im_hi u
              have him_u : (shiftPath 0 1 u).im = (σraw 0 u).im + 2 * π := by simp [shiftPath]
              dsimp [y_hi]; linarith)
            (by have := hσ0_im_hi 0; rw [(σraw 0).source] at this; simp at this; dsimp [y_hi]; linarith)
            (by have := hσ0_im_hi 1; rw [(σraw 0).target] at this; simp at this; dsimp [y_hi]; linarith)
            (by linarith [hle_max, hM'_gt_k])
            (hσs_re_int' t ht_int.1 ht_int.2).1 (hσs_re_int' t ht_int.1 ht_int.2).2
            (by linarith) (by linarith [hle_max, hM'_gt_k])
          omega
    exact ⟨hlo, hhi⟩
  exact strip_contradiction hKc hKloc hKcompl hUo hUK hfr (hcl_sub hq_cl) hρ hab rfl rfl
    y₁s y₂s σs
    (fun k s => by
      have heq : exp (σs k s) = exp (σraw (k + 1) s) := by
        change exp (σraw (k + 1) s + (mshift k : ℂ) * (2 * π * I)) = _
        rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      rw [heq]; exact hσ_U (k + 1) s)
    (fun k s => by simpa [σs, shiftPath] using hσ_re (k + 1) s)
    (fun k s h0 h1 => by simpa [σs, shiftPath] using hσ_re_int (k + 1) s h0 h1)
    hσs_im_bdd
    (fun hkl s t => hσ_disj hkl s t)
    (fun {k l} hkl {x y} γ hγU ⟨sk, hsk⟩ ⟨sl, hsl⟩ => by
      have heq_k : q + exp (σs k sk) = q + exp (σraw (k + 1) sk) := by
        change q + exp (σraw (k + 1) sk + (mshift k : ℂ) * (2 * π * I)) = _
        rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      have heq_l : q + exp (σs l sl) = q + exp (σraw (l + 1) sl) := by
        change q + exp (σraw (l + 1) sl + (mshift l : ℂ) * (2 * π * I)) = _
        rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · exact hsep (Nat.add_lt_add_right hlt 1) γ hγU ⟨sk, heq_k.symm.trans hsk⟩ ⟨sl, heq_l.symm.trans hsl⟩
      · obtain ⟨t, ht⟩ := hsep (Nat.add_lt_add_right hgt 1) γ.symm (fun u => hγU _)
          ⟨sl, heq_l.symm.trans hsl⟩ ⟨sk, heq_k.symm.trans hsk⟩
        exact ⟨uiS t, ht⟩)
    (fun k => by have := hσs_im_bdd k 0; rw [(σs k).source] at this; simpa using this)
theorem caratheodory_extension
    {K U : Set ℂ} {φ ψ : ℂ → ℂ} {A : ℝ}
    (hKc : IsCompact K) (hKloc : LocallyPathConnectedSpace K)
    (hKcompl : IsConnected Kᶜ)
    (hUo : IsOpen U) (hUbdd : IsBounded U)
    (hUK : U ⊆ K) (hfr : frontier U ⊆ frontier K)
    (hφ_diff : DOn φ (D1))
    (hφ_maps : MapsTo φ (D1) U)
    (hφ_deriv : ∀ z ∈ D1, deriv φ z ≠ 0)
    (hψ_diff : DOn ψ U)
    (hψ_maps : MapsTo ψ U (D1))
    (hleft_ψ : LeftInvOn ψ φ (D1))
    (hleft_φ : LeftInvOn φ ψ U)
    (hA : 0 < A)
    (henergy : ∫⁻ z in D1, ENNReal.ofReal (‖deriv φ z‖ ^ 2) ∂volume ≤ ENNReal.ofReal A) :
    ∃ φbar : ℂ → ℂ,
      ContinuousOn φbar (cD1) ∧
      (∀ z ∈ D1, φbar z = φ z) ∧
      (∀ z ∈ S1, φbar z ∈ frontier U) ∧
      closure U ⊆ φbar '' cD1 := by
  classical
  have hlim (ζ : ℂ) (hζ : ζ ∈ S1) :=
    exists_limit_at_boundary hKc hKloc hKcompl hUo hUbdd hUK hfr
      hφ_diff hφ_maps hφ_deriv hψ_diff hψ_maps hleft_ψ hleft_φ hA henergy
      (mem_sphere_zero_iff_norm.mp hζ)
  let φbar (z : ℂ) : ℂ :=
    if hz : z ∈ S1 then (hlim z hz).choose else φ z
  have heq : ∀ z ∈ D1, φbar z = φ z := fun z hz => by
    have hns : z ∉ S1 := fun hs => by
      linarith [mem_ball_zero_iff.mp hz, mem_sphere_zero_iff_norm.mp hs]
    exact dif_neg hns
  have hfr_map : ∀ z ∈ S1, φbar z ∈ frontier U := fun z hz => by
    simp only [φbar, dif_pos hz]; exact (hlim z hz).choose_spec.1
  have hcont : ContinuousOn φbar (cD1) := by
    intro z hz
    by_cases hb : z ∈ D1
    · refine ((hφ_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hb)).congr ?_).continuousWithinAt
      filter_upwards [ball_mem_nhds z (sub_pos.mpr (mem_ball_zero_iff.mp hb))] with w hw
      have hwb : w ∈ D1 := by
        rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq] at hw
        have := norm_add_le (w - z) z; rw [sub_add_cancel] at this; linarith
      exact (heq w hwb).symm
    · have hs : z ∈ S1 := by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.mp hz) (not_lt.mp (by rwa [mem_ball_zero_iff] at hb))
      have hLz : Tendsto φ (𝓝[D1] z) (𝓝 (φbar z)) := by
        simp only [φbar, dif_pos hs]; exact (hlim z hs).choose_spec.2
      rw [ContinuousWithinAt, tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := tendsto_nhdsWithin_nhds.mp hLz (ε / 2) (half_pos hε)
      refine ⟨δ / 2, half_pos hδ, fun w hw hd => ?_⟩
      by_cases hwb : w ∈ D1
      · rw [heq w hwb]
        exact lt_trans (hball hwb (lt_trans hd (half_lt_self hδ))) (half_lt_self hε)
      · have hws : w ∈ S1 := by
          rw [mem_sphere_zero_iff_norm]
          exact le_antisymm (mem_closedBall_zero_iff.mp hw) (not_lt.mp (by rwa [mem_ball_zero_iff] at hwb))
        have hLw : Tendsto φ (𝓝[D1] w) (𝓝 (φbar w)) := by
          simp only [φbar, dif_pos hws]; exact (hlim w hws).choose_spec.2
        have htend : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[<] 1) (𝓝[D1] w) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : ContinuousAt (fun t : ℝ => (t : ℂ) * w) 1 := by fun_prop
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
            rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hws, mul_one,
              norm_real, norm_of_nonneg ht0.le]; exact ht1
        have h1 : ∀ᶠ t : ℝ in 𝓝[<] 1, dist (φ ((t : ℂ) * w)) (φbar w) < ε / 2 :=
          (hLw.comp htend).eventually (ball_mem_nhds (φbar w) (half_pos hε))
        have h2 : ∀ᶠ t : ℝ in 𝓝[<] 1, dist ((t : ℂ) * w) z < δ := by
          have hc : ContinuousAt (fun t : ℝ => dist ((t : ℂ) * w) z) 1 := by fun_prop
          exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (Iio_mem_nhds (by simpa using lt_trans hd (half_lt_self hδ)))
        obtain ⟨t, ⟨ht0, ht1⟩, hdw, hdz⟩ := (Eventually.and (Ioo_mem_nhdsLT zero_lt_one) (h1.and h2)).exists
        have htb : (t : ℂ) * w ∈ D1 := by
          rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hws, mul_one,
            norm_real, norm_of_nonneg ht0.le]; exact ht1
        have hdz' := hball htb hdz
        calc dist (φbar w) (φbar z)
            ≤ dist (φbar w) (φ ((t : ℂ) * w)) + dist (φ ((t : ℂ) * w)) (φbar z) := dist_triangle _ _ _
          _ = dist (φ ((t : ℂ) * w)) (φbar w) + dist (φ ((t : ℂ) * w)) (φbar z) := by rw [dist_comm (φbar w)]
          _ < ε / 2 + ε / 2 := add_lt_add hdw hdz'
          _ = ε := add_halves ε
  have hsurj : closure U ⊆ φbar '' cD1 := by
    have hcl_img : IsClosed (φbar '' cD1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hcont).isClosed
    have hU_sub : U ⊆ φbar '' cD1 := fun y hy =>
      ⟨ψ y, ball_subset_closedBall (hψ_maps hy), by rw [heq _ (hψ_maps hy), hleft_φ hy]⟩
    exact closure_minimal hU_sub hcl_img
  exact ⟨φbar, hcont, heq, hfr_map, hsurj⟩
lemma not_const_on_open_arc
    {φ φbar : ℂ → ℂ}
    (hdiff : DOn φ (D1))
    (hinj : InjOn φ (D1))
    (hcont : ContinuousOn φbar (cD1))
    (heq : ∀ z ∈ D1, φbar z = φ z)
    {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {r : ℝ} (hr : 0 < r) {p : ℂ}
    (hconst : ∀ ζ ∈ S1, ‖ζ - ζ₀‖ < r → φbar ζ = p) : False := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * π / r)
  have hN_pos : 0 < N := by
    by_contra h0
    have : N = 0 := by omega
    subst this; simp at hN; linarith [div_pos (by positivity : 0 < 4 * π) hr]
  let ω : ℂ := exp (((2 * π / (N : ℝ) : ℝ) : ℂ) * I)
  have hω_norm : ‖ω‖ = 1 := norm_exp_ofReal_mul_I _
  have hω_maps (k : ℕ) : MapsTo (fun z => ω ^ k * z) (cD1) (cD1) :=
    fun z hz => by
      rw [mem_closedBall_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
      exact mem_closedBall_zero_iff.mp hz
  have hω_maps_ball (k : ℕ) : MapsTo (fun z => ω ^ k * z) (D1) (D1) :=
    fun z hz => by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
      exact mem_ball_zero_iff.mp hz
  let F : ℂ → ℂ := fun z => ∏ k ∈ Finset.range N, (φbar (ω ^ k * z) - p)
  have hF_cont : ContinuousOn F (cD1) :=
    continuousOn_finsetProd _ fun k _ =>
      (hcont.comp (continuous_const.mul continuous_id).continuousOn (hω_maps k)).sub continuousOn_const
  have hF_diff : DOn F (D1) := by
    have hFeq : EqOn F (fun z => ∏ k ∈ Finset.range N, (φ (ω ^ k * z) - p)) (D1) :=
      fun z hz => Finset.prod_congr rfl fun k _ => by rw [heq _ (hω_maps_ball k hz)]
    refine (DifferentiableOn.congr ?_ hFeq)
    refine DifferentiableOn.fun_finsetProd fun k _ => ?_
    exact (hdiff.comp (differentiableOn_id.const_mul (ω ^ k)) (hω_maps_ball k)).sub (differentiableOn_const p)
  have hF_sph : ∀ z ∈ S1, F z = 0 := by
    intro z hz
    have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz_norm
    let θ : ℝ := Complex.arg (ζ₀ * z⁻¹)
    let θ' : ℝ := if θ < 0 then θ + 2 * π else θ
    have hθ'_lo : 0 ≤ θ' := by
      dsimp only [θ']; split_ifs with h
      · linarith [neg_pi_lt_arg (ζ₀ * z⁻¹)]
      · linarith
    have hθ'_hi : θ' ≤ 2 * π := by
      dsimp only [θ']; split_ifs with h
      · linarith
      · linarith [arg_le_pi (ζ₀ * z⁻¹)]
    have hexp_θ' : exp ((θ' : ℂ) * I) = ζ₀ * z⁻¹ := by
      have harg : exp ((θ : ℂ) * I) = ζ₀ * z⁻¹ := by
        have h1 := norm_mul_exp_arg_mul_I (ζ₀ * z⁻¹)
        have hn : ‖ζ₀ * z⁻¹‖ = 1 := by rw [norm_mul, norm_inv, hζ₀, hz_norm, inv_one, mul_one]
        rw [hn, ofReal_one, one_mul] at h1
        exact h1
      dsimp only [θ']; split_ifs
      · push_cast; rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one, harg]
      · exact harg
    let k : ℕ := ⌊θ' * (N : ℝ) / (2 * π)⌋₊
    have hk_lt : k < N ∨ k = N := by
      have hle : θ' * (N : ℝ) / (2 * π) ≤ (N : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      have : k ≤ N := Nat.floor_le_of_le hle
      omega
    let k' : ℕ := if k < N then k else 0
    have hk'_mem : k' ∈ Finset.range N := by
      rw [Finset.mem_range]; dsimp only [k']; split_ifs <;> assumption
    have hdist_lt : ‖ω ^ k' * z - ζ₀‖ < r := by
      rcases hk_lt with hlt | heq
      · have hmul : ‖ω ^ k' * z - ζ₀‖ = ‖exp ((((k' : ℝ) * (2 * π / (N : ℝ)) - θ' : ℝ) : ℂ) * I) - 1‖ := by
          have h1 : ω ^ k' = exp ((((k' : ℝ) * (2 * π / (N : ℝ)) : ℝ) : ℂ) * I) := by
            dsimp only [ω]; rw [← exp_nat_mul]; congr 1; push_cast; ring
          have h2 : ζ₀ = exp ((θ' : ℂ) * I) * z := by
            rw [hexp_θ', mul_assoc, inv_mul_cancel₀ hz0, mul_one]
          calc ‖ω ^ k' * z - ζ₀‖
              = ‖(exp ((((k' : ℝ) * (2 * π / (N : ℝ)) : ℝ) : ℂ) * I) -
                  exp ((θ' : ℂ) * I)) * z‖ := by rw [h1, h2]; ring_nf
            _ = ‖exp ((((k' : ℝ) * (2 * π / (N : ℝ)) : ℝ) : ℂ) * I) -
                  exp ((θ' : ℂ) * I)‖ := by rw [norm_mul, hz_norm, mul_one]
            _ = ‖(exp ((((k' : ℝ) * (2 * π / (N : ℝ)) - θ' : ℝ) : ℂ) * I) - 1) *
                  exp ((θ' : ℂ) * I)‖ := by
                  congr 1; rw [sub_mul, one_mul, ← exp_add]; congr 2; push_cast; ring
            _ = _ := by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
        rw [hmul]
        have hlip (α : ℝ) : ‖exp ((α : ℂ) * I) - 1‖ ≤ |α| := by
          have hderiv : ∀ t ∈ uIcc (0 : ℝ) α,
              HasDerivAt (fun s : ℝ => exp ((s : ℂ) * I))
                (exp ((t : ℂ) * I) * I) t := fun t _ => by
            have hd : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
            simpa using hd.cexp
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
          simp only [ofReal_zero, zero_mul, exp_zero] at hftc
          rw [← hftc]
          calc ‖∫ t in (0 : ℝ)..α, exp ((t : ℂ) * I) * I‖
              ≤ |∫ t in (0 : ℝ)..α, ‖exp ((t : ℂ) * I) * I‖| :=
                intervalIntegral.norm_integral_le_abs_integral_norm
            _ = |∫ t in (0 : ℝ)..α, (1 : ℝ)| := by simp [norm_exp_ofReal_mul_I, norm_I]
            _ = |α| := by simp
        refine (hlip _).trans_lt ?_
        have hstep : 0 < 2 * π / (N : ℝ) := by positivity
        have hangle_bd : |(k' : ℝ) * (2 * π / (N : ℝ)) - θ'| ≤ 2 * π / (N : ℝ) := by
          simp only [k', if_pos hlt]
          have h1 := Nat.floor_le (show 0 ≤ θ' * (N : ℝ) / (2 * π) by positivity)
          have h2 := Nat.lt_floor_add_one (θ' * (N : ℝ) / (2 * π))
          have hmul := mul_le_mul_of_nonneg_right h1 hstep.le
          have hmul2 := mul_lt_mul_of_pos_right h2 hstep
          have hc : θ' * (N : ℝ) / (2 * π) * (2 * π / (N : ℝ)) = θ' := by
            field_simp [pi_ne_zero, (show (N : ℝ) ≠ 0 by positivity)]
          rw [abs_le]; constructor <;> linarith
        have hsmall : 2 * π / (N : ℝ) < r := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hr).mp hN
          linarith [pi_pos]
        exact lt_of_le_of_lt hangle_bd hsmall
      · simp only [k', if_neg (by omega : ¬ k < N), pow_zero, one_mul]
        have h1 : (N : ℝ) ≤ θ' * (N : ℝ) / (2 * π) := by
          have hfl := Nat.floor_le (show 0 ≤ θ' * (N : ℝ) / (2 * π) by positivity)
          have hcast : (⌊θ' * (N : ℝ) / (2 * π)⌋₊ : ℝ) = (N : ℝ) := by exact_mod_cast heq
          linarith
        have h2 : 2 * π ≤ θ' := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp h1
          nlinarith [show (0 : ℝ) < (N : ℝ) by positivity]
        have hθ'_eq : θ' = 2 * π := le_antisymm hθ'_hi h2
        rw [hθ'_eq, show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I] at hexp_θ'
        have hz_eq : z = ζ₀ := by
          have := congrArg (· * z) hexp_θ'.symm
          simpa [mul_assoc, inv_mul_cancel₀ hz0] using this.symm
        rw [hz_eq, sub_self, norm_zero]; exact hr
    refine Finset.prod_eq_zero hk'_mem ?_
    have hnorm_k : ‖ω ^ k' * z‖ = 1 := by rw [norm_mul, norm_pow, hω_norm, one_pow, one_mul, hz_norm]
    rw [hconst _ (mem_sphere_zero_iff_norm.mpr hnorm_k) hdist_lt, sub_self]
  have hF_zero : ∀ z ∈ D1, F z = 0 := by
    intro z hz
    have hle : ‖F z‖ ≤ 0 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0 : ℂ)) (r := 1))
        ⟨hF_diff, by rwa [closure_ball 0 one_ne_zero]⟩
        (fun w hw => ?_) (subset_closure hz)
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
      rw [hF_sph w hw, norm_zero]
    exact norm_le_zero_iff.mp hle
  have hbad_fin : (⋃ k ∈ Finset.range N, { z ∈ D1 | φ (ω ^ k * z) = p }).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_
    refine Set.Subsingleton.finite fun z₁ ⟨hz₁, h1⟩ z₂ ⟨hz₂, h2⟩ => ?_
    have hmul : ω ^ k * z₁ = ω ^ k * z₂ := hinj (hω_maps_ball k hz₁) (hω_maps_ball k hz₂) (h1.trans h2.symm)
    exact mul_left_cancel₀ (pow_ne_zero k (exp_ne_zero _)) hmul
  have hball_inf : (D1).Infinite := by
    let f : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)
    refine Set.infinite_of_injective_forall_mem (f := f) (fun m n h => ?_) fun n => ?_
    · have hre : (f m).re = (f n).re := congrArg Complex.re h
      change (((1 : ℝ) / ((m : ℝ) + 2) : ℝ) : ℂ).re = (((1 : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ).re at hre
      simp only [Complex.ofReal_re] at hre
      have : (m : ℝ) + 2 = (n : ℝ) + 2 := by field_simp at hre; linarith
      exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
    · rw [mem_ball_zero_iff, norm_real, norm_of_nonneg (by positivity)]
      exact (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨z₁, hz₁, hz₁_good⟩ := (hball_inf.sdiff hbad_fin).nonempty
  have hF_ne0 : F z₁ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    rw [heq _ (hω_maps_ball k hz₁)]
    exact sub_ne_zero.mpr fun h => hz₁_good (Set.mem_iUnion₂.mpr ⟨k, hk, hz₁, h⟩)
  exact hF_ne0 (hF_zero z₁ hz₁)
lemma half_add_eta_mem_sec {ζ₁ : ℂ} {β δ η : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < 2 * π)
    (hδ_le1 : δ ≤ 1 / 8) (hδ_le2 : δ ≤ Real.sin (min (β / 2) (π / 4)) / 4)
    (hη0 : 0 < η) (hηδ : η < δ) :
    (((1 / 2 : ℝ) : ℂ) + (η : ℂ) * I) * ζ₁ ∈
      (fun p : ℝ × ℝ => ((p.1 : ℂ) * exp ((p.2 : ℂ) * I) * ζ₁)) '' (Ioo 0 1 ×ˢ Ioo 0 β) := by
  let w : ℂ := ((1 / 2 : ℝ) : ℂ) + (η : ℂ) * I
  let r : ℝ := ‖w‖
  let θ : ℝ := Complex.arg w
  have hr0 : 0 < r := norm_pos_iff.mpr fun h => by
    have := congrArg Complex.re h; simp [w] at this
  have hr1 : r < 1 := by
    have hsq : ‖w‖ ^ 2 < 1 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp [w]; nlinarith
    nlinarith [norm_nonneg w]
  have hθ_pos : 0 < θ := by
    have h1 : 0 < w.im := by simp [w]; exact hη0
    have h2 : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr h1.le
    refine lt_of_le_of_ne h2 fun h0 => ?_
    have hsin : Real.sin (Complex.arg w) = w.im / ‖w‖ := sin_arg w
    rw [show Complex.arg w = 0 from h0.symm, Real.sin_zero] at hsin
    have him0 : w.im = 0 := (div_eq_zero_iff.mp hsin.symm).resolve_right hr0.ne'
    linarith
  have hθ_lt : θ < β := by
    have hre_pos : 0 < w.re := by simp [w]
    have hθ_le : θ ≤ π / 2 := (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos))).2.le
    have hsin_eq : Real.sin θ = η / r := by simpa [θ, r, w] using sin_arg w
    have hr_ge : (1 / 2 : ℝ) ≤ r := by simpa [r, w] using re_le_norm w
    have hm_pos : 0 < min (β / 2) (π / 4) := lt_min (by linarith) (by linarith [pi_pos])
    have hm_le : min (β / 2) (π / 4) ≤ π / 2 := (min_le_right _ _).trans (by linarith [pi_pos])
    have hpos_s : 0 < Real.sin (min (β / 2) (π / 4)) :=
      sin_pos_of_pos_of_lt_pi hm_pos (lt_of_le_of_lt hm_le (by linarith [pi_pos]))
    have hsin_lt : Real.sin θ < Real.sin (min (β / 2) (π / 4)) := by
      calc Real.sin θ = η / r := hsin_eq
        _ ≤ η / (1 / 2) := div_le_div_of_nonneg_left hη0.le (by norm_num) hr_ge
        _ = 2 * η := by ring
        _ < 2 * δ := by linarith
        _ < Real.sin (min (β / 2) (π / 4)) := by linarith
    have hlt_min : θ < min (β / 2) (π / 4) := by
      by_contra hge; push Not at hge
      have hmono := strictMonoOn_sin.monotoneOn
        ⟨by linarith [pi_pos], hm_le⟩ ⟨by linarith [pi_pos], hθ_le⟩ hge
      linarith
    exact hlt_min.trans_le ((min_le_left _ _).trans (by linarith))
  exact ⟨(r, θ), ⟨⟨hr0, hr1⟩, ⟨hθ_pos, hθ_lt⟩⟩, congrArg (· * ζ₁) (norm_mul_exp_arg_mul_I w)⟩
lemma half_sub_eta_mem_sec {ζ₁ : ℂ} {β δ η : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < 2 * π)
    (hδ_le1 : δ ≤ 1 / 8) (hδ_le2 : δ ≤ Real.sin (min ((2 * π - β) / 2) (π / 4)) / 4)
    (hη0 : 0 < η) (hηδ : η < δ) :
    (((1 / 2 : ℝ) : ℂ) - (η : ℂ) * I) * ζ₁ ∈
      (fun p : ℝ × ℝ => ((p.1 : ℂ) * exp ((p.2 : ℂ) * I) * ζ₁)) '' (Ioo 0 1 ×ˢ Ioo β (2 * π)) := by
  let w : ℂ := ((1 / 2 : ℝ) : ℂ) - (η : ℂ) * I
  let r : ℝ := ‖w‖
  let θ : ℝ := 2 * π + Complex.arg w
  have hr0 : 0 < r := norm_pos_iff.mpr fun h => by
    have := congrArg Complex.re h; simp [w] at this
  have hr1 : r < 1 := by
    have hsq : ‖w‖ ^ 2 < 1 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp [w]; nlinarith
    nlinarith [norm_nonneg w]
  have hre_pos : 0 < w.re := by simp [w]
  have him_neg : w.im < 0 := by simp [w]; exact hη0
  have harg_neg : Complex.arg w < 0 := arg_neg_iff.mpr him_neg
  have harg_gt : -(π / 2) < Complex.arg w :=
    (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos))).1
  have hsin_eq : Real.sin (-Complex.arg w) = η / r := by
    rw [Real.sin_neg, sin_arg]; simp [w, r]; ring
  have hr_ge : (1 / 2 : ℝ) ≤ r := by simpa [r, w] using re_le_norm w
  have hm_pos : 0 < min ((2 * π - β) / 2) (π / 4) := lt_min (by linarith) (by linarith [pi_pos])
  have hm_le : min ((2 * π - β) / 2) (π / 4) ≤ π / 2 := (min_le_right _ _).trans (by linarith [pi_pos])
  have hpos_s : 0 < Real.sin (min ((2 * π - β) / 2) (π / 4)) :=
    sin_pos_of_pos_of_lt_pi hm_pos (lt_of_le_of_lt hm_le (by linarith [pi_pos]))
  have hsin_lt : Real.sin (-Complex.arg w) < Real.sin (min ((2 * π - β) / 2) (π / 4)) := by
    calc Real.sin (-Complex.arg w) = η / r := hsin_eq
      _ ≤ η / (1 / 2) := div_le_div_of_nonneg_left hη0.le (by norm_num) hr_ge
      _ = 2 * η := by ring
      _ < 2 * δ := by linarith
      _ < Real.sin (min ((2 * π - β) / 2) (π / 4)) := by linarith
  have hlt_min : -Complex.arg w < min ((2 * π - β) / 2) (π / 4) := by
    by_contra hge; push Not at hge
    have hmono := strictMonoOn_sin.monotoneOn
      ⟨by linarith [pi_pos], hm_le⟩ ⟨by linarith [pi_pos], by linarith⟩ hge
    linarith
  have hθ_mem : θ ∈ Ioo β (2 * π) :=
    ⟨by dsimp [θ]; linarith [min_le_left ((2 * π - β) / 2) (π / 4)], by dsimp [θ]; linarith⟩
  refine ⟨(r, θ), ⟨⟨hr0, hr1⟩, hθ_mem⟩, ?_⟩
  refine congrArg (· * ζ₁) ?_
  dsimp only [r, θ]; push_cast
  rw [add_mul, exp_add, exp_two_pi_mul_I, one_mul]
  exact (norm_mul_exp_arg_mul_I w).trans (by simp [w])
lemma no_loop_through_two_radii
    {K U : Set ℂ} {φ φbar : ℂ → ℂ}
    (hKc : IsCompact K) (hKcompl : IsConnected Kᶜ)
    (hUo : IsOpen U) (hUK : U ⊆ K) (hfr : frontier U ⊆ frontier K)
    (hφ_diff : DOn φ (D1))
    (hφ_maps : MapsTo φ (D1) U)
    (hφ_deriv : ∀ z ∈ D1, deriv φ z ≠ 0)
    (hφ_inj : InjOn φ (D1))
    (hcont : ContinuousOn φbar (cD1))
    (heq : ∀ z ∈ D1, φbar z = φ z)
    (hfr_map : ∀ z ∈ S1, φbar z ∈ frontier U)
    {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ S1) (hζ₂ : ζ₂ ∈ S1) (hne : ζ₁ ≠ ζ₂)
    (α : Path (φbar ζ₁) (φbar ζ₂))
    (hα_K : ∀ t : UI, α t ∈ K)
    (hα_notU : ∀ t : UI, α t ∉ U)
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 2 * π)
    (hζ₂_eq : ζ₂ = exp ((β : ℂ) * I) * ζ₁)
    (θ₁ θ₂ : ℝ) (hθ₁ : θ₁ ∈ Ioo 0 β) (hθ₂ : θ₂ ∈ Ioo β (2 * π))
    (hη₁_out : φbar (exp ((θ₁ : ℂ) * I) * ζ₁) ∉ range α)
    (hη₂_out : φbar (exp ((θ₂ : ℂ) * I) * ζ₁) ∉ range α) :
    False := by
  have hζ₁n : ‖ζ₁‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₁
  have hζ₂n : ‖ζ₂‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₂
  have hζ₁0 : ζ₁ ≠ 0 := fun h => by simp [h] at hζ₁n
  let rad (ζ : ℂ) (t : UI) : ℂ := ((t : ℝ) : ℂ) * ζ
  have hrad_mem (ζ : ℂ) (hζ : ‖ζ‖ = 1) (t : UI) : rad ζ t ∈ cD1 := by
    rw [mem_closedBall_zero_iff, norm_mul, hζ, mul_one, norm_real,
      norm_of_nonneg t.2.1]; exact t.2.2
  have hrad_ball (ζ : ℂ) (hζ : ‖ζ‖ = 1) (t : UI) (ht : (t : ℝ) < 1) :
      rad ζ t ∈ D1 := by
    rw [mem_ball_zero_iff, norm_mul, hζ, mul_one, norm_real,
      norm_of_nonneg t.2.1]; exact ht
  let α₁ : Path (φ 0) (φbar ζ₁) :=
    { toFun := fun t => φbar (rad ζ₁ t)
      continuous_toFun := hcont.comp_continuous (by fun_prop) (hrad_mem ζ₁ hζ₁n)
      source' := by simp [rad, heq 0 (mem_ball_self zero_lt_one)]
      target' := by simp [rad] }
  let α₂ : Path (φ 0) (φbar ζ₂) :=
    { toFun := fun t => φbar (rad ζ₂ t)
      continuous_toFun := hcont.comp_continuous (by fun_prop) (hrad_mem ζ₂ hζ₂n)
      source' := by simp [rad, heq 0 (mem_ball_self zero_lt_one)]
      target' := by simp [rad] }
  let z₀ : ℂ := ((1 / 2 : ℝ) : ℂ) * ζ₁
  have hz₀_b : z₀ ∈ D1 := by
    rw [mem_ball_zero_iff, norm_mul, hζ₁n, mul_one, norm_real]; norm_num
  have hcl_sub : closure U ⊆ K := closure_minimal hUK hKc.isClosed
  let sec (θ₁ θ₂ : ℝ) : Set ℂ :=
    (fun p : ℝ × ℝ => ((p.1 : ℂ) * exp ((p.2 : ℂ) * I) * ζ₁)) '' (Ioo 0 1 ×ˢ Ioo θ₁ θ₂)
  have hsec_conn (θ₁ θ₂ : ℝ) : IsPreconnected (sec θ₁ θ₂) :=
    ((convex_Ioo (0 : ℝ) 1).isPreconnected.prod (convex_Ioo θ₁ θ₂).isPreconnected).image _
      (Continuous.continuousOn (by fun_prop))
  have hsec_ball (θ₁ θ₂ : ℝ) : sec θ₁ θ₂ ⊆ D1 := by
    rintro _ ⟨⟨r, θ⟩, ⟨⟨hr0, hr1⟩, _⟩, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, norm_mul, hζ₁n, mul_one, norm_exp_ofReal_mul_I, mul_one,
      norm_real, norm_of_nonneg hr0.le]; exact hr1
  have hsec_disj_rad (θ₁ θ₂ : ℝ) (h0_out : ∀ θ ∈ Ioo θ₁ θ₂, ∀ m : ℤ, θ ≠ (m : ℝ) * (2 * π))
      (hβ_out : ∀ θ ∈ Ioo θ₁ θ₂, ∀ m : ℤ, θ ≠ β + (m : ℝ) * (2 * π)) :
      ∀ z ∈ sec θ₁ θ₂, (∀ t : UI, z ≠ rad ζ₁ t) ∧ (∀ t : UI, z ≠ rad ζ₂ t) := by
    rintro _ ⟨⟨r, θ⟩, ⟨⟨hr0, hr1⟩, hθ⟩, rfl⟩
    refine ⟨fun t h => ?_, fun t h => ?_⟩
    · have ht_eq : (r : ℂ) * exp ((θ : ℂ) * I) = (t : ℂ) :=
        mul_right_cancel₀ hζ₁0 h
      have hnorm : r = t.1 := by
        have := congrArg (‖·‖) ht_eq
        simpa [norm_exp_ofReal_mul_I, norm_of_nonneg hr0.le, norm_of_nonneg t.2.1] using this
      rw [hnorm] at ht_eq
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (hnorm ▸ hr0.ne')
      have he1 : exp ((θ : ℂ) * I) = 1 :=
        mul_left_cancel₀ ht0 (by simpa using ht_eq)
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he1
      have hre : θ = (m : ℝ) * (2 * π) := by
        have := congrArg Complex.im hm; simp at this; linarith
      exact h0_out θ hθ m hre
    · rw [hζ₂_eq] at h
      have ht_eq : (r : ℂ) * exp ((θ : ℂ) * I) = (t : ℂ) * exp ((β : ℂ) * I) :=
        mul_right_cancel₀ hζ₁0 (by simpa [mul_assoc] using h)
      have hnorm : r = t.1 := by
        have := congrArg (‖·‖) ht_eq
        simpa [norm_exp_ofReal_mul_I, norm_of_nonneg hr0.le, norm_of_nonneg t.2.1] using this
      rw [hnorm] at ht_eq
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (hnorm ▸ hr0.ne')
      have he1 : exp ((θ : ℂ) * I) = exp ((β : ℂ) * I) :=
        mul_left_cancel₀ ht0 ht_eq
      obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.mp he1
      have hre : θ = β + (m : ℝ) * (2 * π) := by
        have := congrArg Complex.im hm; simp at this; linarith
      exact hβ_out θ hθ m hre
  have hS1_disj := hsec_disj_rad 0 β
    (fun θ ⟨h1, h2⟩ m hm => by
      have : (m : ℝ) * (2 * π) ∈ Ioo (0 : ℝ) (2 * π) := ⟨hm ▸ h1, lt_trans (hm ▸ h2) hβ_lt⟩
      have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by nlinarith [pi_pos, this.1])
      have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [pi_pos, this.2])
      omega)
    (fun θ ⟨h1, h2⟩ m hm => by
      have : (m : ℝ) * (2 * π) ∈ Ioo (-β) 0 := ⟨by linarith, by linarith⟩
      have hm0 : m < 0 := by exact_mod_cast (show (m : ℝ) < 0 by nlinarith [pi_pos, this.2])
      have hm1 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith [pi_pos, this.1, hβ_lt])
      omega)
  have hS2_disj := hsec_disj_rad β (2 * π)
    (fun θ ⟨h1, h2⟩ m hm => by
      have : (m : ℝ) * (2 * π) ∈ Ioo (0 : ℝ) (2 * π) := ⟨lt_trans hβ_pos (hm ▸ h1), hm ▸ h2⟩
      have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by nlinarith [pi_pos, this.1])
      have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [pi_pos, this.2])
      omega)
    (fun θ ⟨h1, h2⟩ m hm => by
      have : (m : ℝ) * (2 * π) ∈ Ioo (0 : ℝ) (2 * π - β) := ⟨by linarith, by linarith⟩
      have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by nlinarith [pi_pos, this.1])
      have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [pi_pos, this.2, hβ_pos])
      omega)
  let η₁ : ℂ := exp ((θ₁ : ℂ) * I) * ζ₁
  let η₂ : ℂ := exp ((θ₂ : ℂ) * I) * ζ₁
  let δ : ℝ := min (1 / 8) (min (Real.sin (min (β / 2) (π / 4)) / 4)
    (Real.sin (min ((2 * π - β) / 2) (π / 4)) / 4))
  have hδ_pos : 0 < δ := by
    have hs1 : 0 < Real.sin (min (β / 2) (π / 4)) :=
      sin_pos_of_pos_of_lt_pi (lt_min (by linarith) (by positivity))
        ((min_le_right _ _).trans_lt (by linarith [pi_pos]))
    have hs2 : 0 < Real.sin (min ((2 * π - β) / 2) (π / 4)) :=
      sin_pos_of_pos_of_lt_pi (lt_min (by linarith) (by positivity))
        ((min_le_right _ _).trans_lt (by linarith [pi_pos]))
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hball_sub : ball z₀ (2 * δ) ⊆ D1 := fun z hz => by
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq] at hz
    have hz0n : ‖z₀‖ = 1 / 2 := by rw [show z₀ = ((1 / 2 : ℝ) : ℂ) * ζ₁ from rfl, norm_mul, hζ₁n, mul_one, norm_real]; norm_num
    have hdl : δ ≤ 1 / 8 := min_le_left _ _
    have := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at this; linarith
  let ζ_n : ℂ := -(ζ₁ * I)
  have hζ_n : ‖ζ_n‖ = 1 := by simp [ζ_n, hζ₁n]
  have hζ_n_I : ζ_n * I = ζ₁ := by simp [ζ_n, mul_assoc]
  let s : Path (φ (z₀ - (δ : ℂ) * ζ_n * I)) (φ (z₀ + (δ : ℂ) * ζ_n * I)) :=
    { toFun := fun t => φ (z₀ + (((-δ + (t : ℝ) * (2 * δ) : ℝ) : ℂ) * ζ_n * I))
      continuous_toFun := hφ_diff.continuousOn.comp_continuous (by fun_prop) fun t =>
        hball_sub (by
          rw [mem_ball, dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one,
            norm_mul, hζ_n, mul_one, norm_real, norm_eq_abs, abs_lt]
          exact ⟨by nlinarith [t.2.1, hδ_pos], by nlinarith [t.2.2, hδ_pos]⟩)
      source' := by change φ (z₀ + (((-δ + (0 : ℝ) * (2 * δ) : ℝ) : ℂ) * ζ_n * I)) = _; congr 1; push_cast; ring
      target' := by simp [mul_assoc]; congr 2; push_cast; ring }
  have hδ_le' : δ ≤ 1 / 8 := min_le_left _ _
  let t_hi : UI := ⟨1 / 2 + δ, ⟨by linarith, by linarith⟩⟩
  have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
  let t_lo : UI := ⟨1 / 2 - δ, ⟨by linarith, by linarith⟩⟩
  let γ_rest : Path (φ (z₀ + (δ : ℂ) * ζ_n * I)) (φ (z₀ - (δ : ℂ) * ζ_n * I)) :=
    ((subPath α₁ (s := t_hi) (t := 1) (by change 1 / 2 + δ ≤ 1; linarith)).cast
      (by
        have hmem : z₀ + (δ : ℂ) * ζ_n * I ∈ D1 := hball_sub (by
          rw [mem_ball, dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_mul, hζ_n, mul_one, norm_real, norm_of_nonneg hδ_pos.le]; linarith)
        rw [show α₁ t_hi = φbar (rad ζ₁ t_hi) from rfl,
          show rad ζ₁ t_hi = z₀ + (δ : ℂ) * ζ_n * I by
            dsimp [rad, t_hi, z₀]; rw [mul_assoc, hζ_n_I]; push_cast; ring,
          heq _ hmem])
      α₁.target.symm).trans
    (α.trans (α₂.symm.trans ((subPath α₁ (s := 0) (t := t_lo) (by change 0 ≤ 1 / 2 - δ; linarith)).cast (by simp [α₁.source])
      (by
        have hmem : z₀ - (δ : ℂ) * ζ_n * I ∈ D1 := hball_sub (by
          rw [mem_ball, dist_eq, show (z₀ - (δ : ℂ) * ζ_n * I) - z₀ = -((δ : ℂ) * ζ_n * I) by ring, norm_neg, norm_mul, norm_I, mul_one, norm_mul, hζ_n, mul_one, norm_real, norm_of_nonneg hδ_pos.le]; linarith)
        rw [show α₁ t_lo = φbar (rad ζ₁ t_lo) from rfl,
          show rad ζ₁ t_lo = z₀ - (δ : ℂ) * ζ_n * I by
            dsimp [rad, t_lo, z₀]; rw [mul_assoc, hζ_n_I]; push_cast; ring,
          heq _ hmem]))))
  have hγ_ne : ∀ t, γ_rest t ≠ φ z₀ := by
    intro t ht
    unfold γ_rest at ht
    rw [Path.trans_apply] at ht
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos h1] at ht
      have h2t0 : 0 ≤ 2 * (t : ℝ) := by linarith [t.2.1]
      have h2t1 : 2 * (t : ℝ) ≤ 1 := by linarith
      have hu_lo : 0 ≤ 1 / 2 + δ + (2 * (t : ℝ)) * (1 - (1 / 2 + δ)) := by nlinarith
      have hu_hi : 1 / 2 + δ + (2 * (t : ℝ)) * (1 - (1 / 2 + δ)) ≤ 1 := by nlinarith
      let u : UI := ⟨1 / 2 + δ + (2 * (t : ℝ)) * (1 - (1 / 2 + δ)), hu_lo, hu_hi⟩
      have ht' : α₁ u = φ z₀ := ht
      by_cases hu1 : (u : ℝ) = 1
      · rw [show u = 1 from Subtype.ext hu1, α₁.target] at ht'
        have hfr1 := hfr_map ζ₁ hζ₁; rw [ht'] at hfr1
        exact hfr1.2 (by rw [hUo.interior_eq]; exact hφ_maps hz₀_b)
      · have hult : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu1
        have ht'' : φbar (rad ζ₁ u) = φ z₀ := ht'
        rw [heq _ (hrad_ball ζ₁ hζ₁n u hult)] at ht''
        have heq_z : rad ζ₁ u = z₀ := hφ_inj (hrad_ball ζ₁ hζ₁n u hult) hz₀_b ht''
        have hreal : (u : ℝ) = 1 / 2 := by exact_mod_cast (mul_right_cancel₀ hζ₁0 heq_z)
        have hge : 1 / 2 + δ ≤ (u : ℝ) := by dsimp [u]; nlinarith
        linarith
    · rw [dif_neg h1, Path.trans_apply] at ht
      by_cases hαs : 2 * (t : ℝ) - 1 ≤ 1 / 2
      · rw [dif_pos hαs] at ht
        exact hα_notU _ (ht.symm ▸ hφ_maps hz₀_b)
      · rw [dif_neg hαs, Path.trans_apply] at ht
        by_cases h2 : 2 * (2 * (t : ℝ) - 1) - 1 ≤ 1 / 2
        · rw [dif_pos h2] at ht
          set u : UI := uiS ⟨2 * (2 * (2 * (t : ℝ) - 1) - 1), _⟩
          by_cases hu1 : (u : ℝ) = 1
          · have hu_eq : α₂ u = φbar ζ₂ := by rw [show u = 1 from Subtype.ext hu1, α₂.target]
            change α₂ u = φ z₀ at ht; rw [hu_eq] at ht
            have hfr2 := hfr_map ζ₂ hζ₂; rw [ht] at hfr2
            exact hfr2.2 (by rw [hUo.interior_eq]; exact hφ_maps hz₀_b)
          · have hult : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu1
            change φbar (rad ζ₂ u) = φ z₀ at ht
            rw [heq _ (hrad_ball ζ₂ hζ₂n u hult)] at ht
            have heq_z : rad ζ₂ u = z₀ := hφ_inj (hrad_ball ζ₂ hζ₂n u hult) hz₀_b ht
            have hn : (u : ℝ) = 1 / 2 := by
              have := congrArg (‖·‖) heq_z
              simpa [rad, z₀, hζ₁n, hζ₂n, norm_of_nonneg u.2.1] using this
            have hhalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
            exact hne (mul_left_cancel₀ hhalf (by simpa [rad, z₀, hn] using heq_z.symm))
        · rw [dif_neg h2] at ht
          have hwt0 : 0 ≤ 2 * (2 * (2 * (t : ℝ) - 1) - 1) - 1 := by linarith
          have hwt1 : 2 * (2 * (2 * (t : ℝ) - 1) - 1) - 1 ≤ 1 := by linarith [t.2.2]
          have hu0 : 0 ≤ 0 + (2 * (2 * (2 * (t : ℝ) - 1) - 1) - 1) * (1 / 2 - δ - 0) := by nlinarith
          have hu1 : 0 + (2 * (2 * (2 * (t : ℝ) - 1) - 1) - 1) * (1 / 2 - δ - 0) ≤ 1 := by nlinarith
          let u : UI := ⟨0 + (2 * (2 * (2 * (t : ℝ) - 1) - 1) - 1) * (1 / 2 - δ - 0), hu0, hu1⟩
          have hult : (u : ℝ) < 1 := by dsimp [u]; nlinarith
          have ht' : φbar (rad ζ₁ u) = φ z₀ := ht
          rw [heq _ (hrad_ball ζ₁ hζ₁n u hult)] at ht'
          have heq_z : rad ζ₁ u = z₀ := hφ_inj (hrad_ball ζ₁ hζ₁n u hult) hz₀_b ht'
          have hreal : (u : ℝ) = 1 / 2 := by exact_mod_cast (mul_right_cancel₀ hζ₁0 heq_z)
          have hle : (u : ℝ) ≤ 1 / 2 - δ := by dsimp [u]; nlinarith
          linarith
  obtain ⟨η, ⟨hη0, hηδ⟩, hjump⟩ := wind_jump_holo hδ_pos (hφ_diff.mono hball_sub) (hφ_inj.mono hball_sub)
    (hφ_deriv z₀ hz₀_b) ζ_n hζ_n (s := s) (fun t => by change φ (z₀ + (((-δ + (t : ℝ) * (2 * δ) : ℝ) : ℂ) * ζ_n * I)) = _; congr 1) hγ_ne
  have hrange_sub : range (s.trans γ_rest) ⊆
      φbar '' (range (rad ζ₁) ∪ range (rad ζ₂)) ∪ range α := by
    rintro _ ⟨t, rfl⟩
    rw [Path.trans_apply]
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos h1]
      set r' : ℝ := 1 / 2 + (-δ + (2 * (t : ℝ)) * (2 * δ))
      have hr'0 : 0 ≤ r' := by dsimp [r']; nlinarith [t.2.1, hδ_le]
      have hr'1 : r' ≤ 1 := by dsimp [r']; nlinarith [t.2.2, hδ_le]
      have hz_eq : z₀ + (((-δ + (2 * (t : ℝ)) * (2 * δ) : ℝ) : ℂ) * ζ_n * I) = rad ζ₁ ⟨r', hr'0, hr'1⟩ := by
        dsimp [z₀, rad, r']; rw [mul_assoc, hζ_n_I]; push_cast; ring
      left; refine ⟨rad ζ₁ ⟨r', hr'0, hr'1⟩, Or.inl ⟨_, rfl⟩, ?_⟩
      rw [heq _ (hrad_ball ζ₁ hζ₁n ⟨r', hr'0, hr'1⟩ (by change 1 / 2 + (-δ + 2 * (t : ℝ) * (2 * δ)) < 1; nlinarith [h1, hδ_le]))]
      change φ (rad ζ₁ ⟨r', hr'0, hr'1⟩) = φ (z₀ + (((-δ + (2 * (t : ℝ)) * (2 * δ) : ℝ) : ℂ) * ζ_n * I))
      rw [hz_eq]
    · rw [dif_neg h1]; unfold γ_rest; rw [Path.trans_apply]
      by_cases h2 : 2 * (t : ℝ) - 1 ≤ 1 / 2
      · rw [dif_pos h2]; left; exact ⟨_, Or.inl ⟨_, rfl⟩, rfl⟩
      · rw [dif_neg h2, Path.trans_apply]
        split_ifs
        · right; exact ⟨_, rfl⟩
        · rw [Path.trans_apply]; split_ifs
          · left; exact ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩
          · left; exact ⟨_, Or.inl ⟨_, rfl⟩, rfl⟩
  have hrange_Up : range (s.trans γ_rest) ⊆ U ∪ range α := by
    intro w hw
    rcases hrange_sub hw with ⟨z, hz, rfl⟩ | hαm
    · rcases hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · by_cases ht1 : (t : ℝ) = 1
        · right; rw [show t = 1 from Subtype.ext ht1]; exact ⟨0, α.source.trans (by simp [rad])⟩
        · left; rw [heq _ (hrad_ball ζ₁ hζ₁n t (lt_of_le_of_ne t.2.2 ht1))]
          exact hφ_maps (hrad_ball ζ₁ hζ₁n t (lt_of_le_of_ne t.2.2 ht1))
      · by_cases ht1 : (t : ℝ) = 1
        · right; rw [show t = 1 from Subtype.ext ht1]; exact ⟨1, α.target.trans (by simp [rad])⟩
        · left; rw [heq _ (hrad_ball ζ₂ hζ₂n t (lt_of_le_of_ne t.2.2 ht1))]
          exact hφ_maps (hrad_ball ζ₂ hζ₂n t (lt_of_le_of_ne t.2.2 ht1))
    · right; exact hαm
  have hη_open (i : ℂ) (hi_sph : i ∈ S1) (hi_out : φbar i ∉ range α) :
      ∃ r > 0, Disjoint (ball (φbar i) r) (range (s.trans γ_rest)) ∧
        (ball (φbar i) r ∩ Kᶜ).Nonempty ∧
        (∃ t ∈ Ioo (0 : ℝ) 1, φ ((t : ℂ) * i) ∈ ball (φbar i) r) := by
    have hfr_i : φbar i ∈ frontier U := hfr_map i hi_sph
    have hout : φbar i ∉ range (s.trans γ_rest) := fun hm => by
      rcases hrange_Up hm with hU | hαm
      · exact hfr_i.2 (by rwa [hUo.interior_eq])
      · exact hi_out hαm
    have hopen := (isCompact_range (s.trans γ_rest).continuous).isClosed.isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (φbar i) hout
    have hKc_ne : (ball (φbar i) r ∩ Kᶜ).Nonempty := by
      have hfr_K : φbar i ∈ frontier K := hfr hfr_i
      have hnot_int : φbar i ∉ interior K := hfr_K.2
      by_contra hemp
      have hsub : ball (φbar i) r ⊆ K := fun z hz => by_contra fun hK => hemp ⟨z, hz, hK⟩
      exact hnot_int (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hr) hsub))
    have ht_ex : ∃ t ∈ Ioo (0 : ℝ) 1, φ ((t : ℂ) * i) ∈ ball (φbar i) r := by
      have hi_n : ‖i‖ = 1 := mem_sphere_zero_iff_norm.mp hi_sph
      have htend : Tendsto (fun t : ℝ => φbar ((t : ℂ) * i)) (𝓝[<] 1) (𝓝 (φbar i)) := by
        have h1 : Tendsto (fun t : ℝ => (t : ℂ) * i) (𝓝[<] 1) (𝓝[cD1] i) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : ContinuousAt (fun t : ℝ => (t : ℂ) * i) 1 := by fun_prop
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
            rw [mem_closedBall_zero_iff, norm_mul, hi_n, mul_one, norm_real,
              norm_of_nonneg ht0.le]; exact ht1.le
        exact (hcont i (sphere_subset_closedBall hi_sph)).tendsto.comp h1
      obtain ⟨t, ⟨ht0, ht1⟩, hmem⟩ :=
        (Eventually.and (Ioo_mem_nhdsLT zero_lt_one) (htend.eventually (ball_mem_nhds (φbar i) hr))).exists
      have htb : (t : ℂ) * i ∈ D1 := by
        rw [mem_ball_zero_iff, norm_mul, hi_n, mul_one, norm_real, norm_of_nonneg ht0.le]; exact ht1
      exact ⟨t, ⟨ht0, ht1⟩, by rwa [← heq _ htb]⟩
    exact ⟨r, hr, disjoint_left.mpr fun z hz => hball hz, hKc_ne, ht_ex⟩
  have hη₁_sph : η₁ ∈ S1 := by simp [η₁, norm_exp_ofReal_mul_I, hζ₁n]
  have hη₂_sph : η₂ ∈ S1 := by simp [η₂, norm_exp_ofReal_mul_I, hζ₁n]
  obtain ⟨r₁, hr₁, hB₁_disj, ⟨c₁, hc₁B, hc₁K⟩, t₁, ht₁, ht₁B⟩ := hη_open η₁ hη₁_sph hη₁_out
  obtain ⟨r₂, hr₂, hB₂_disj, ⟨c₂, hc₂B, hc₂K⟩, t₂, ht₂, ht₂B⟩ := hη_open η₂ hη₂_sph hη₂_out
  have hz_minus_mem : z₀ - (η : ℂ) * ζ_n ∈ sec 0 β := by
    rw [show z₀ - (η : ℂ) * ζ_n = (((1 / 2 : ℝ) : ℂ) + (η : ℂ) * I) * ζ₁ by dsimp [z₀, ζ_n]; ring]
    exact half_add_eta_mem_sec hβ_pos hβ_lt (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hη0 hηδ
  have hz_plus_mem : z₀ + (η : ℂ) * ζ_n ∈ sec β (2 * π) := by
    rw [show z₀ + (η : ℂ) * ζ_n = (((1 / 2 : ℝ) : ℂ) - (η : ℂ) * I) * ζ₁ by dsimp [z₀, ζ_n]; ring]
    exact half_sub_eta_mem_sec hβ_pos hβ_lt (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)) hη0 hηδ
  have hφS_disj (θ₁ θ₂ : ℝ) (hd : ∀ z ∈ sec θ₁ θ₂, (∀ t, z ≠ rad ζ₁ t) ∧ (∀ t, z ≠ rad ζ₂ t)) :
      Disjoint (φ '' sec θ₁ θ₂) (range (s.trans γ_rest)) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hm
    rcases hrange_sub hm with ⟨w, hw, hφw⟩ | ⟨t, ht⟩
    · have hwb : w ∈ D1 := by
        rcases hw with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · by_cases ht1 : (t : ℝ) = 1
          · exfalso; rw [show t = 1 from Subtype.ext ht1] at hφw
            have hfr1 := hfr_map ζ₁ hζ₁; simp [rad] at hφw; rw [hφw] at hfr1
            exact hfr1.2 (by rw [hUo.interior_eq]; exact hφ_maps (hsec_ball θ₁ θ₂ hz))
          · exact hrad_ball ζ₁ hζ₁n t (lt_of_le_of_ne t.2.2 ht1)
        · by_cases ht1 : (t : ℝ) = 1
          · exfalso; rw [show t = 1 from Subtype.ext ht1] at hφw
            have hfr2 := hfr_map ζ₂ hζ₂; simp [rad] at hφw; rw [hφw] at hfr2
            exact hfr2.2 (by rw [hUo.interior_eq]; exact hφ_maps (hsec_ball θ₁ θ₂ hz))
          · exact hrad_ball ζ₂ hζ₂n t (lt_of_le_of_ne t.2.2 ht1)
      rw [heq w hwb] at hφw
      have hzw : z = w := hφ_inj (hsec_ball θ₁ θ₂ hz) hwb hφw.symm
      rcases hw with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact (hd z hz).1 t hzw
      · exact (hd z hz).2 t hzw
    · exact hα_notU t (ht.symm ▸ hφ_maps (hsec_ball θ₁ θ₂ hz))
  have hKc_disj : Disjoint Kᶜ (range (s.trans γ_rest)) := by
    rw [disjoint_left]
    intro w hw hm
    rcases hrange_Up hm with hU | ⟨t, ht⟩
    · exact hw (hUK hU)
    · exact hw (ht ▸ hα_K t)
  have hconn1 : IsPreconnected (φ '' sec 0 β ∪ ball (φbar η₁) r₁) :=
    ((hsec_conn 0 β).image φ (hφ_diff.continuousOn.mono (hsec_ball 0 β))).union
      (φ ((t₁ : ℂ) * η₁)) ⟨(t₁ : ℂ) * η₁, ⟨(t₁, θ₁), ⟨ht₁, hθ₁⟩, by dsimp [η₁]; ring⟩, rfl⟩ ht₁B
      (convex_ball _ _).isPreconnected
  have hconn2 : IsPreconnected ((φ '' sec 0 β ∪ ball (φbar η₁) r₁) ∪ Kᶜ) :=
    hconn1.union c₁ (Or.inr hc₁B) hc₁K hKcompl.isPreconnected
  have hconn3 : IsPreconnected (((φ '' sec 0 β ∪ ball (φbar η₁) r₁) ∪ Kᶜ) ∪ ball (φbar η₂) r₂) :=
    hconn2.union c₂ (Or.inr hc₂K) hc₂B (convex_ball _ _).isPreconnected
  have hconn4 : IsPreconnected ((((φ '' sec 0 β ∪ ball (φbar η₁) r₁) ∪ Kᶜ) ∪ ball (φbar η₂) r₂) ∪ φ '' sec β (2 * π)) :=
    hconn3.union (φ ((t₂ : ℂ) * η₂)) (Or.inr ht₂B) ⟨(t₂ : ℂ) * η₂, ⟨(t₂, θ₂), ⟨ht₂, hθ₂⟩, by dsimp [η₂]; ring⟩, rfl⟩
      ((hsec_conn β (2 * π)).image φ (hφ_diff.continuousOn.mono (hsec_ball β (2 * π))))
  have hdisj_all : Disjoint ((((φ '' sec 0 β ∪ ball (φbar η₁) r₁) ∪ Kᶜ) ∪ ball (φbar η₂) r₂) ∪ φ '' sec β (2 * π))
      (range (s.trans γ_rest)) :=
    ((((hφS_disj 0 β hS1_disj).union_left hB₁_disj).union_left hKc_disj).union_left hB₂_disj).union_left
      (hφS_disj β (2 * π) hS2_disj)
  have heq_w : wind (s.trans γ_rest) (φ (z₀ + (η : ℂ) * ζ_n)) = wind (s.trans γ_rest) (φ (z₀ - (η : ℂ) * ζ_n)) :=
    wind_eq_on_connected (s.trans γ_rest) hconn4 hdisj_all.subset_compl_right
      (Or.inr ⟨z₀ + (η : ℂ) * ζ_n, hz_plus_mem, rfl⟩)
      (Or.inl (Or.inl (Or.inl (Or.inl ⟨z₀ - (η : ℂ) * ζ_n, hz_minus_mem, rfl⟩))))
  omega
lemma exists_angle_between_sphere {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ S1)
    (hζ₂ : ζ₂ ∈ S1) (hne : ζ₁ ≠ ζ₂) :
    ∃ β : ℝ, 0 < β ∧ β < 2 * π ∧ ζ₂ = exp ((β : ℂ) * I) * ζ₁ := by
  have hζ₁n : ‖ζ₁‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₁
  have hζ₂n : ‖ζ₂‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₂
  have hζ₁0 : ζ₁ ≠ 0 := fun h => by simp [h] at hζ₁n
  let β_raw : ℝ := Complex.arg (ζ₂ * ζ₁⁻¹)
  let β : ℝ := if β_raw ≤ 0 then β_raw + 2 * π else β_raw
  have hne0 : β_raw ≠ 0 := fun h0 => by
    have h1 := norm_mul_exp_arg_mul_I (ζ₂ * ζ₁⁻¹)
    have hn : ‖ζ₂ * ζ₁⁻¹‖ = 1 := by rw [norm_mul, norm_inv, hζ₂n, hζ₁n, inv_one, mul_one]
    rw [hn, ofReal_one, one_mul, show Complex.arg (ζ₂ * ζ₁⁻¹) = 0 from h0,
      ofReal_zero, zero_mul, exp_zero] at h1
    exact hne (by have := congrArg (· * ζ₁) h1.symm; simpa [mul_assoc, inv_mul_cancel₀ hζ₁0] using this.symm)
  refine ⟨β, ?_, ?_, ?_⟩
  · dsimp only [β]; split_ifs with h
    · linarith [neg_pi_lt_arg (ζ₂ * ζ₁⁻¹)]
    · linarith
  · dsimp only [β]; split_ifs with h
    · linarith [lt_of_le_of_ne h hne0]
    · linarith [arg_le_pi (ζ₂ * ζ₁⁻¹)]
  · have h1 := norm_mul_exp_arg_mul_I (ζ₂ * ζ₁⁻¹)
    have hn : ‖ζ₂ * ζ₁⁻¹‖ = 1 := by rw [norm_mul, norm_inv, hζ₂n, hζ₁n, inv_one, mul_one]
    rw [hn, ofReal_one, one_mul] at h1
    have hexp : exp ((β : ℂ) * I) = ζ₂ * ζ₁⁻¹ := by
      dsimp only [β]; split_ifs
      · push_cast; rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]; exact h1
      · exact h1
    rw [hexp, mul_assoc, inv_mul_cancel₀ hζ₁0, mul_one]
lemma boundary_ext_injOn_sphere
    {K U : Set ℂ} {φ φbar : ℂ → ℂ}
    (hKc : IsCompact K) (hKcompl : IsConnected Kᶜ)
    (hUo : IsOpen U) (hUK : U ⊆ K) (hfr : frontier U ⊆ frontier K)
    (hφ_diff : DOn φ (D1))
    (hφ_maps : MapsTo φ (D1) U)
    (hφ_deriv : ∀ z ∈ D1, deriv φ z ≠ 0)
    (hφ_inj : InjOn φ (D1))
    (hcont : ContinuousOn φbar (cD1))
    (heq : ∀ z ∈ D1, φbar z = φ z)
    (hfr_map : ∀ z ∈ S1, φbar z ∈ frontier U) :
    InjOn φbar (S1) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ hφeq
  by_contra hne
  obtain ⟨β, hβ_pos, hβ_lt, hζ₂_eq⟩ := exists_angle_between_sphere hζ₁ hζ₂ hne
  have hζ₁n : ‖ζ₁‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₁
  have hex_arc_pt (θ₁ θ₂ : ℝ) (hlt : θ₁ < θ₂) :
      ∃ θ ∈ Ioo θ₁ θ₂, φbar (exp ((θ : ℂ) * I) * ζ₁) ≠ φbar ζ₁ := by
    by_contra hall; push Not at hall
    let θm : ℝ := (θ₁ + θ₂) / 2
    let ζm : ℂ := exp ((θm : ℂ) * I) * ζ₁
    have hζm_n : ‖ζm‖ = 1 := by simp [ζm, norm_exp_ofReal_mul_I, hζ₁n]
    have hζm0 : ζm ≠ 0 := fun h => by simp [h] at hζm_n
    have harg_c : ContinuousAt (fun ζ : ℂ => Complex.arg (ζ * ζm⁻¹)) ζm :=
      (continuousAt_arg (Or.inl (by simp [hζm0]))).comp (continuousAt_id.mul continuousAt_const)
    have hhalf_pos : 0 < (θ₂ - θ₁) / 2 := by linarith
    obtain ⟨r, hr, hball_a⟩ := Metric.eventually_nhds_iff.mp
      (harg_c.eventually (Ioo_mem_nhds (by simp [hζm0]; linarith : -(θ₂ - θ₁) / 2 < Complex.arg (ζm * ζm⁻¹))
        (by simp [hζm0]; linarith : Complex.arg (ζm * ζm⁻¹) < (θ₂ - θ₁) / 2)))
    exact not_const_on_open_arc hφ_diff hφ_inj hcont heq hζm_n hr fun ζ hζs hd => by
      have ha := hball_a (by rwa [dist_eq])
      let θ : ℝ := θm + Complex.arg (ζ * ζm⁻¹)
      have hθ : θ ∈ Ioo θ₁ θ₂ := ⟨by dsimp [θ, θm]; linarith [ha.1], by dsimp [θ, θm]; linarith [ha.2]⟩
      have hζ_eq : exp ((θ : ℂ) * I) * ζ₁ = ζ := by
        have h1 := norm_mul_exp_arg_mul_I (ζ * ζm⁻¹)
        have hn : ‖ζ * ζm⁻¹‖ = 1 := by rw [norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp hζs, hζm_n, inv_one, mul_one]
        rw [hn, ofReal_one, one_mul] at h1
        dsimp only [θ]; push_cast
        rw [add_mul, exp_add, mul_comm (exp ((θm : ℂ) * I)),
          mul_assoc, show exp ((θm : ℂ) * I) * ζ₁ = ζm from rfl, h1,
          mul_assoc, inv_mul_cancel₀ hζm0, mul_one]
      rw [← hζ_eq]; exact hall θ hθ
  obtain ⟨θ₁, hθ₁, hη₁_ne⟩ := hex_arc_pt 0 β hβ_pos
  obtain ⟨θ₂, hθ₂, hη₂_ne⟩ := hex_arc_pt β (2 * π) hβ_lt
  let α : Path (φbar ζ₁) (φbar ζ₂) := (Path.refl (φbar ζ₁)).cast rfl hφeq.symm
  have hα_range : range α = {φbar ζ₁} := by
    ext w; constructor
    · rintro ⟨t, rfl⟩; rfl
    · rintro rfl; exact ⟨0, rfl⟩
  have hcl_sub : closure U ⊆ K := closure_minimal hUK hKc.isClosed
  exact no_loop_through_two_radii hKc hKcompl hUo hUK hfr hφ_diff hφ_maps hφ_deriv hφ_inj
    hcont heq hfr_map hζ₁ hζ₂ hne α
    (fun _ => hcl_sub (hfr_map ζ₁ hζ₁).1)
    (fun _ h => (hfr_map ζ₁ hζ₁).2 (by rwa [hUo.interior_eq]))
    β hβ_pos hβ_lt hζ₂_eq θ₁ θ₂ hθ₁ hθ₂
    (by rwa [hα_range, Set.mem_singleton_iff])
    (by rwa [hα_range, Set.mem_singleton_iff])
lemma closure_eq_of_no_cut_points
    {K U : Set ℂ} {φbar : ℂ → ℂ} {φ : ℂ → ℂ}
    (hKc : IsCompact K) (hKconn : IsConnected K) (hKloc : LocallyPathConnectedSpace K)
    (hKcompl : IsConnected Kᶜ)
    (hUo : IsOpen U) (hUK : U ⊆ K) (hfr : frontier U ⊆ frontier K)
    (hφ_diff : DOn φ (D1))
    (hφ_maps : MapsTo φ (D1) U)
    (hφ_deriv : ∀ z ∈ D1, deriv φ z ≠ 0)
    (hφ_inj : InjOn φ (D1))
    (hno_cut : ∀ p ∈ K, IsConnected (K \ {p}))
    (hhomeo : cD1 ≃ₜ closure U)
    (hhomeo_eq : ∀ z : cD1, (hhomeo z : ℂ) = φbar z.1)
    (hcont : ContinuousOn φbar (cD1))
    (hfr_map : ∀ z ∈ S1, φbar z ∈ frontier U)
    (heq : ∀ z ∈ D1, φbar z = φ z) :
    closure U = K := by
  have hcl_sub : closure U ⊆ K := closure_minimal hUK hKc.isClosed
  by_contra hne
  have hdiff_ne : (K \ closure U).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h =>
    hne (Set.Subset.antisymm hcl_sub (Set.sdiff_eq_empty.mp h))
  obtain ⟨x₀, hx₀K, hx₀cl⟩ := hdiff_ne
  let C : Set ℂ := connectedComponentIn (K \ closure U) x₀
  have hC_sub : C ⊆ K \ closure U := connectedComponentIn_subset _ _
  have hC_ne : C.Nonempty := ⟨x₀, mem_connectedComponentIn ⟨hx₀K, hx₀cl⟩⟩
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr ⟨hx₀K, hx₀cl⟩
  have hC_open_K : IsOpen (Subtype.val ⁻¹' C : Set K) := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨y, hyK⟩ hyC
    have hy_diff : y ∈ K \ closure U := hC_sub hyC
    have hopen_diff : IsOpen (Subtype.val ⁻¹' (closure U)ᶜ : Set K) :=
      (isOpen_compl_iff.mpr isClosed_closure).preimage continuous_subtype_val
    obtain ⟨V, ⟨hV_open, hyV, hV_conn⟩, hV_sub⟩ :=
      (isOpen_isPathConnected_basis (⟨y, hyK⟩ : K)).mem_iff.mp
        (hopen_diff.mem_nhds hy_diff.2)
    refine mem_of_superset (hV_open.mem_nhds hyV) ?_
    rintro ⟨z, hzK⟩ hzV
    have hconn_img : IsConnected (Subtype.val '' V) :=
      ⟨⟨y, ⟨y, hyK⟩, hyV, rfl⟩, hV_conn.isConnected.isPreconnected.image _ continuous_subtype_val.continuousOn⟩
    have hsub_diff : Subtype.val '' V ⊆ K \ closure U := by
      rintro _ ⟨⟨w, hw⟩, hwV, rfl⟩; exact ⟨hw, hV_sub hwV⟩
    have hmem_comp : z ∈ connectedComponentIn (K \ closure U) y :=
      hconn_img.isPreconnected.subset_connectedComponentIn ⟨⟨y, hyK⟩, hyV, rfl⟩ hsub_diff ⟨⟨z, hzK⟩, hzV, rfl⟩
    have hCeq : C = connectedComponentIn (K \ closure U) y := connectedComponentIn_eq hyC
    rw [hCeq]
    exact hmem_comp
  have hcl_C_in_diff : closure C ∩ (K \ closure U) ⊆ C := by
    rintro y ⟨hy_cl, hy_diff⟩
    have hopen_diff : IsOpen (Subtype.val ⁻¹' (closure U)ᶜ : Set K) :=
      (isOpen_compl_iff.mpr isClosed_closure).preimage continuous_subtype_val
    obtain ⟨V, ⟨hV_open, hyV, hV_conn⟩, hV_sub⟩ :=
      (isOpen_isPathConnected_basis (⟨y, hy_diff.1⟩ : K)).mem_iff.mp
        (hopen_diff.mem_nhds hy_diff.2)
    have hV_open_C : ∃ r > 0, K ∩ ball y r ⊆ Subtype.val '' V := by
      obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hV_open
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open y (by
        have : (⟨y, hy_diff.1⟩ : K) ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hyV
        exact this)
      refine ⟨r, hr, fun z ⟨hzK, hzb⟩ => ?_⟩
      have : (⟨z, hzK⟩ : K) ∈ V := by rw [← hW_eq]; exact hball hzb
      exact ⟨⟨z, hzK⟩, this, rfl⟩
    obtain ⟨r, hr, hVr⟩ := hV_open_C
    obtain ⟨c, hcC, hcb⟩ := Metric.mem_closure_iff.mp hy_cl r hr
    have hcV : c ∈ Subtype.val '' V := hVr ⟨(hC_sub hcC).1, by rwa [mem_ball, dist_comm]⟩
    have hsub_diff : Subtype.val '' V ⊆ K \ closure U := by
      rintro _ ⟨⟨w, hw⟩, hwV, rfl⟩; exact ⟨hw, hV_sub hwV⟩
    have hconn_img : IsConnected (Subtype.val '' V) :=
      ⟨⟨y, ⟨y, hy_diff.1⟩, hyV, rfl⟩, hV_conn.isConnected.isPreconnected.image _ continuous_subtype_val.continuousOn⟩
    have hy_in_c : y ∈ connectedComponentIn (K \ closure U) c :=
      hconn_img.isPreconnected.subset_connectedComponentIn hcV hsub_diff ⟨⟨y, hy_diff.1⟩, hyV, rfl⟩
    rwa [← connectedComponentIn_eq hcC] at hy_in_c
  have hcl_C_U_fr : closure C ∩ closure U ⊆ frontier U := by
    rintro y ⟨hyC, hyU⟩
    refine ⟨hyU, fun hint => ?_⟩
    rw [hUo.interior_eq] at hint
    obtain ⟨c, hcU, hcC⟩ := mem_closure_iff.mp hyC U hUo hint
    exact (hC_sub hcC).2 (subset_closure hcU)
  let S : Set ℂ := closure C ∩ frontier U
  have hS_ne : S.Nonempty := by
    by_contra hemp
    have hC_cl_K : IsClosed (Subtype.val ⁻¹' C : Set K) := by
      have heq_cl : (Subtype.val ⁻¹' C : Set K) = Subtype.val ⁻¹' closure C := by
        ext ⟨y, hyK⟩; constructor
        · exact fun h => subset_closure h
        · intro hycl
          by_cases hyU : y ∈ closure U
          · exact False.elim (hemp ⟨y, hycl, hcl_C_U_fr ⟨hycl, hyU⟩⟩)
          · exact hcl_C_in_diff ⟨hycl, hyK, hyU⟩
      rw [heq_cl]; exact isClosed_closure.preimage continuous_subtype_val
    obtain ⟨u₀, hu₀U⟩ := (⟨φ 0, hφ_maps (mem_ball_self zero_lt_one)⟩ : U.Nonempty)
    have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hKconn.isPreconnected
    have hpart := isClopen_iff.mp ⟨hC_cl_K, hC_open_K⟩
    rcases hpart with hemp' | huniv
    · have : (⟨x₀, hx₀K⟩ : K) ∈ (Subtype.val ⁻¹' C : Set K) := mem_connectedComponentIn ⟨hx₀K, hx₀cl⟩
      rw [hemp'] at this; exact this
    · have : (⟨u₀, hUK hu₀U⟩ : K) ∈ (Subtype.val ⁻¹' C : Set K) := by rw [huniv]; trivial
      exact (hC_sub this).2 (subset_closure hu₀U)
  have hS_nontriv : ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ ≠ p₂ := by
    obtain ⟨p, hp⟩ := hS_ne
    by_contra hall; push Not at hall
    have hS_eq : ∀ q ∈ S, q = p := fun q hq => (hall p hp q hq).symm
    have hC_open_p : IsOpen (Subtype.val ⁻¹' C : Set ↑(K \ {p})) := by
      have hinc : Continuous (fun x : ↑(K \ {p}) => (⟨x.1, x.2.1⟩ : K)) :=
        continuous_subtype_val.subtype_mk _
      exact hC_open_K.preimage hinc
    have hC_cl_p : IsClosed (Subtype.val ⁻¹' C : Set ↑(K \ {p})) := by
      have heq_cl : (Subtype.val ⁻¹' C : Set ↑(K \ {p})) = Subtype.val ⁻¹' closure C := by
        ext ⟨y, hyK, hyp⟩; constructor
        · exact fun h => subset_closure h
        · intro hycl
          by_cases hyU : y ∈ closure U
          · exfalso; exact hyp (hS_eq y ⟨hycl, hcl_C_U_fr ⟨hycl, hyU⟩⟩)
          · exact hcl_C_in_diff ⟨hycl, hyK, hyU⟩
      rw [heq_cl]; exact isClosed_closure.preimage continuous_subtype_val
    have : PreconnectedSpace ↑(K \ {p}) := isPreconnected_iff_preconnectedSpace.mp (hno_cut p (hcl_sub hp.2.1)).isPreconnected
    have hpart := isClopen_iff.mp ⟨hC_cl_p, hC_open_p⟩
    obtain ⟨u₀, hu₀U⟩ := (⟨φ 0, hφ_maps (mem_ball_self zero_lt_one)⟩ : U.Nonempty)
    have hu₀_nep : u₀ ≠ p := fun h => hp.2.2 (by rwa [hUo.interior_eq, ← h])
    rcases hpart with hemp' | huniv
    · have hx₀_nep : x₀ ≠ p := fun h => hx₀cl (h ▸ hp.2.1)
      have : (⟨x₀, hx₀K, hx₀_nep⟩ : ↑(K \ {p})) ∈ (Subtype.val ⁻¹' C : Set ↑(K \ {p})) :=
        mem_connectedComponentIn ⟨hx₀K, hx₀cl⟩
      rw [hemp'] at this; exact this
    · have : (⟨u₀, hUK hu₀U, hu₀_nep⟩ : ↑(K \ {p})) ∈ (Subtype.val ⁻¹' C : Set ↑(K \ {p})) := by
        rw [huniv]; trivial
      exact (hC_sub this).2 (subset_closure hu₀U)
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩ := hS_nontriv
  have hp₁K : p₁ ∈ K := hcl_sub hp₁.2.1
  have hp₂K : p₂ ∈ K := hcl_sub hp₂.2.1
  have hε_pos : 0 < ‖p₁ - p₂‖ / 2 := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne)) (by norm_num)
  have htail (p : ℂ) (hp : p ∈ S) :
      ∃ (p' c : ℂ) (δ : Path p' c),
        p' ∈ S ∧ p' ∈ ball p (‖p₁ - p₂‖ / 2) ∧ c ∈ C ∧
        (∀ t : UI, δ t ∈ K) ∧
        (∀ t : UI, 0 < (t : ℝ) → δ t ∈ C) := by
    have hpK : p ∈ K := hcl_sub hp.2.1
    have hopen_b : IsOpen (Subtype.val ⁻¹' ball p (‖p₁ - p₂‖ / 2) : Set K) :=
      isOpen_ball.preimage continuous_subtype_val
    obtain ⟨V, ⟨hV_open, hpV, hV_conn⟩, hV_sub⟩ :=
      (isOpen_isPathConnected_basis (⟨p, hpK⟩ : K)).mem_iff.mp
        (hopen_b.mem_nhds (mem_ball_self hε_pos))
    have hV_ball : ∃ r > 0, K ∩ ball p r ⊆ Subtype.val '' V := by
      obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hV_open
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open p (by have : (⟨p, hpK⟩ : K) ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ hpV; exact this)
      exact ⟨r, hr, fun z ⟨hzK, hzb⟩ => ⟨⟨z, hzK⟩, hW_eq ▸ hball hzb, rfl⟩⟩
    obtain ⟨r, hr, hVr⟩ := hV_ball
    obtain ⟨c, hcC, hcb⟩ := Metric.mem_closure_iff.mp hp.1 r hr
    have hcV : c ∈ Subtype.val '' V := hVr ⟨(hC_sub hcC).1, by rwa [mem_ball, dist_comm]⟩
    obtain ⟨⟨c', hc'K⟩, hc'V, hc'eq⟩ := hcV
    have hc'C : c' ∈ C := by change c' ∈ C; rw [show c' = c from hc'eq]; exact hcC
    obtain ⟨γ, hγV⟩ := hV_conn.joinedIn ⟨p, hpK⟩ hpV ⟨c', hc'K⟩ hc'V
    let A : Set ℝ := { t ∈ Icc (0 : ℝ) 1 |
      (γ ⟨min 1 (max 0 t), cM _⟩).1 ∈ closure U }
    have hA_ne : A.Nonempty := ⟨0, ⟨le_refl _, zero_le_one⟩, by simpa [γ.source] using hp.2.1⟩
    have hA_cl : IsClosed A :=
      isClosed_Icc.inter (isClosed_closure.preimage
        (continuous_subtype_val.comp (γ.continuous.comp
          (hcU))))
    let t₀ : ℝ := sSup A
    have ht₀_mem : t₀ ∈ A := hA_cl.csSup_mem hA_ne ⟨1, fun t ht => ht.1.2⟩
    let t₀I : UI := ⟨t₀, ht₀_mem.1⟩
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h1 => by
      have : (γ t₀I).1 = c' := by rw [show t₀I = 1 from Subtype.ext h1, γ.target]
      have hU : (γ t₀I).1 ∈ closure U := by
        simpa [t₀I, min_eq_right ht₀_mem.1.2, max_eq_right ht₀_mem.1.1] using ht₀_mem.2
      exact (hC_sub hc'C).2 (this ▸ hU)
    have hgt_notU : ∀ t : UI, t₀ < (t : ℝ) → (t : ℝ) ≤ 1 → (γ t).1 ∉ closure U := by
      intro t hgt hle hU
      have hm : (t : ℝ) ∈ A := ⟨⟨ht₀_mem.1.1.trans hgt.le, hle⟩,
        by simpa [min_eq_right t.2.2, max_eq_right t.2.1] using hU⟩
      exact not_le_of_gt hgt (le_csSup ⟨1, fun s hs => hs.1.2⟩ hm)
    let δ : Path (γ t₀I).1 c' :=
      { toFun := fun s => (γ ⟨t₀ + (s : ℝ) * (1 - t₀),
          ⟨by nlinarith [ht₀_mem.1.1, s.2.1], by nlinarith [ht₀_mem.1.2, s.2.2]⟩⟩).1
        continuous_toFun := continuous_subtype_val.comp (γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
        source' := by simp [t₀I]
        target' := by simp [γ.target] }
    have hδ_C : ∀ s : UI, 0 < (s : ℝ) → δ s ∈ C := by
      intro s hs0
      let I_tail : Set ℂ := (fun u : ℝ => (γ ⟨min 1 (max 0 u), cM _⟩).1) '' Ioc t₀ 1
      have hI_conn : IsPreconnected I_tail :=
        (convex_Ioc t₀ 1).isPreconnected.image _
          (continuous_subtype_val.comp (γ.continuous.comp
            (hcU))).continuousOn
      have hI_sub : I_tail ⊆ K \ closure U := by
        rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
        have h0u : 0 ≤ u := ht₀_mem.1.1.trans hu0.le
        have hu_eq : min 1 (max 0 u) = u := by rw [max_eq_right h0u, min_eq_right hu1]
        exact ⟨(γ _).2, hgt_notU ⟨min 1 (max 0 u), _⟩ (by simpa [hu_eq] using hu0) (by simpa [hu_eq] using hu1)⟩
      have hc'_in : c' ∈ I_tail := ⟨1, ⟨ht₀_lt1, le_refl _⟩, by simp [γ.target]⟩
      have hs_in : δ s ∈ I_tail := ⟨t₀ + (s : ℝ) * (1 - t₀),
        ⟨by nlinarith, by nlinarith [s.2.2]⟩, by
          congr 1; apply congrArg (fun x => (γ x).1); apply Subtype.ext
          change min 1 (max 0 (t₀ + (s : ℝ) * (1 - t₀))) = t₀ + (s : ℝ) * (1 - t₀)
          rw [max_eq_right (by nlinarith [ht₀_mem.1.1, s.2.1]), min_eq_right (by nlinarith [s.2.2])]⟩
      have hmem := hI_conn.subset_connectedComponentIn hc'_in hI_sub hs_in
      rwa [← connectedComponentIn_eq hc'C] at hmem
    have hp'_clC : (γ t₀I).1 ∈ closure C := by
      have htend : Tendsto (fun s : ℝ => δ ⟨min 1 (max 0 s), cM _⟩) (𝓝[>] 0) (𝓝 (γ t₀I).1) := by
        have hc : ContinuousAt (fun s : ℝ => δ ⟨min 1 (max 0 s), cM _⟩) 0 :=
          (δ.continuous.comp (hcU)).continuousAt
        simpa [δ.source] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine isClosed_closure.mem_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s ⟨hs0, hs1⟩
      exact subset_closure (hδ_C ⟨min 1 (max 0 s), _⟩ (by simp [max_eq_right hs0.le, min_eq_right hs1.le, hs0]))
    have hp'_clU : (γ t₀I).1 ∈ closure U := by
      simpa [t₀I, min_eq_right ht₀_mem.1.2, max_eq_right ht₀_mem.1.1] using ht₀_mem.2
    exact ⟨(γ t₀I).1, c', δ, ⟨hp'_clC, hcl_C_U_fr ⟨hp'_clC, hp'_clU⟩⟩,
      hV_sub (hγV t₀I), hc'C, fun s => (γ _).2, hδ_C⟩
  obtain ⟨p₁', c₁, δ₁, hp₁', hp₁'_b, hc₁C, hδ₁_K, hδ₁_C⟩ := htail p₁ hp₁
  obtain ⟨p₂', c₂, δ₂, hp₂', hp₂'_b, hc₂C, hδ₂_K, hδ₂_C⟩ := htail p₂ hp₂
  have hp'_ne : p₁' ≠ p₂' := fun heq_p => by
    have h1 := mem_ball.mp hp₁'_b
    have h2 := mem_ball.mp (heq_p ▸ hp₂'_b)
    have htri := dist_triangle p₁ p₁' p₂
    rw [dist_comm p₁ p₁'] at htri
    have hd12 : dist p₁ p₂ = ‖p₁ - p₂‖ := dist_eq p₁ p₂
    linarith
  have hC_pathConn : IsPathConnected (Subtype.val ⁻¹' C : Set K) := by
    have hconn_sub : IsConnected (Subtype.val ⁻¹' C : Set K) := by
      refine ⟨⟨⟨c₁, (hC_sub hc₁C).1⟩, hc₁C⟩, ?_⟩
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := Subtype.val ⁻¹' C)).mp (by
        have heq_img : Subtype.val '' (Subtype.val ⁻¹' C : Set K) = C := by
          ext z; constructor
          · rintro ⟨⟨w, _⟩, hwC, rfl⟩; exact hwC
          · intro hzC; exact ⟨⟨z, (hC_sub hzC).1⟩, hzC, rfl⟩
        rw [heq_img]; exact hC_conn.isPreconnected)
    exact hC_open_K.isConnected_iff_isPathConnected.mp hconn_sub
  obtain ⟨βK, hβK⟩ := hC_pathConn.joinedIn
    (⟨c₁, (hC_sub hc₁C).1⟩ : K) hc₁C (⟨c₂, (hC_sub hc₂C).1⟩ : K) hc₂C
  let β : Path c₁ c₂ :=
    { toFun := fun t => (βK t).1
      continuous_toFun := continuous_subtype_val.comp βK.continuous
      source' := by simp [βK.source]
      target' := by simp [βK.target] }
  have hβ_C : ∀ t : UI, β t ∈ C := fun t => hβK t
  let ζ₁ : ℂ := (hhomeo.symm ⟨p₁', hp₁'.2.1⟩).1
  let ζ₂ : ℂ := (hhomeo.symm ⟨p₂', hp₂'.2.1⟩).1
  have hζ₁_eq : φbar ζ₁ = p₁' := by
    have := hhomeo.apply_symm_apply ⟨p₁', hp₁'.2.1⟩
    have h1 := congrArg Subtype.val this; rwa [hhomeo_eq] at h1
  have hζ₂_eq' : φbar ζ₂ = p₂' := by
    have := hhomeo.apply_symm_apply ⟨p₂', hp₂'.2.1⟩
    have h1 := congrArg Subtype.val this; rwa [hhomeo_eq] at h1
  have hζ₁_sph : ζ₁ ∈ S1 := by
    have hcl := (hhomeo.symm ⟨p₁', hp₁'.2.1⟩).2
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.mp hcl) ?_
    by_contra hlt; push Not at hlt
    have hU : p₁' ∈ U := by rw [← hζ₁_eq, heq ζ₁ (mem_ball_zero_iff.mpr hlt)]; exact hφ_maps (mem_ball_zero_iff.mpr hlt)
    exact hp₁'.2.2 (by rwa [hUo.interior_eq])
  have hζ₂_sph : ζ₂ ∈ S1 := by
    have hcl := (hhomeo.symm ⟨p₂', hp₂'.2.1⟩).2
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.mp hcl) ?_
    by_contra hlt; push Not at hlt
    have hU : p₂' ∈ U := by rw [← hζ₂_eq', heq ζ₂ (mem_ball_zero_iff.mpr hlt)]; exact hφ_maps (mem_ball_zero_iff.mpr hlt)
    exact hp₂'.2.2 (by rwa [hUo.interior_eq])
  have hζ_ne : ζ₁ ≠ ζ₂ := fun h => hp'_ne (by rw [← hζ₁_eq, ← hζ₂_eq', h])
  let α : Path (φbar ζ₁) (φbar ζ₂) := (δ₁.trans (β.trans δ₂.symm)).cast hζ₁_eq hζ₂_eq'
  have hα_K : ∀ t : UI, α t ∈ K := fun t => by
    change (δ₁.trans (β.trans δ₂.symm)) t ∈ K
    rw [Path.trans_apply]; split_ifs
    · exact hδ₁_K _
    · rw [Path.trans_apply]; split_ifs
      · exact (hC_sub (hβ_C _)).1
      · exact hδ₂_K _
  have hα_notU : ∀ t : UI, α t ∉ U := fun t hU => by
    change (δ₁.trans (β.trans δ₂.symm)) t ∈ U at hU
    rw [Path.trans_apply] at hU; split_ifs at hU
    · set s : UI := ⟨2 * (t : ℝ), _⟩
      by_cases hs0 : (s : ℝ) = 0
      · rw [show s = 0 from Subtype.ext hs0, δ₁.source] at hU
        exact hp₁'.2.2 (by rwa [hUo.interior_eq])
      · exact (hC_sub (hδ₁_C s (lt_of_le_of_ne s.2.1 (Ne.symm hs0)))).2 (subset_closure hU)
    · rw [Path.trans_apply] at hU; split_ifs at hU
      · exact (hC_sub (hβ_C _)).2 (subset_closure hU)
      · set s : UI := uiS ⟨2 * (2 * (t : ℝ) - 1) - 1, _⟩
        change δ₂ s ∈ U at hU
        by_cases hs0 : (s : ℝ) = 0
        · rw [show s = 0 from Subtype.ext hs0, δ₂.source] at hU
          exact hp₂'.2.2 (by rwa [hUo.interior_eq])
        · exact (hC_sub (hδ₂_C s (lt_of_le_of_ne s.2.1 (Ne.symm hs0)))).2 (subset_closure hU)
  have hα_fr_sub : ∀ w ∈ range α, w ∈ frontier U → w = p₁' ∨ w = p₂' := by
    rintro _ ⟨t, rfl⟩ hfrw
    change (δ₁.trans (β.trans δ₂.symm)) t ∈ frontier U at hfrw
    change (δ₁.trans (β.trans δ₂.symm)) t = p₁' ∨ (δ₁.trans (β.trans δ₂.symm)) t = p₂'
    rw [Path.trans_apply] at hfrw ⊢; split_ifs at hfrw ⊢
    · set s : UI := ⟨2 * (t : ℝ), _⟩
      by_cases hs0 : (s : ℝ) = 0
      · left; change δ₁ s = p₁'; rw [show s = 0 from Subtype.ext hs0, δ₁.source]
      · exfalso; exact (hC_sub (hδ₁_C s (lt_of_le_of_ne s.2.1 (Ne.symm hs0)))).2 hfrw.1
    · rw [Path.trans_apply] at hfrw ⊢; split_ifs at hfrw ⊢
      · exfalso; exact (hC_sub (hβ_C _)).2 hfrw.1
      · set s : UI := uiS ⟨2 * (2 * (t : ℝ) - 1) - 1, _⟩
        by_cases hs0 : (s : ℝ) = 0
        · right; change δ₂ s = p₂'; rw [show s = 0 from Subtype.ext hs0, δ₂.source]
        · exfalso; exact (hC_sub (hδ₂_C s (lt_of_le_of_ne s.2.1 (Ne.symm hs0)))).2 hfrw.1
  obtain ⟨β_ang, hβ_pos, hβ_lt, hζ₂_ang⟩ := exists_angle_between_sphere hζ₁_sph hζ₂_sph hζ_ne
  have hη_out (θ : ℝ) (hθ_ne0 : ∀ m : ℤ, θ ≠ (m : ℝ) * (2 * π))
      (hθ_neβ : ∀ m : ℤ, θ ≠ β_ang + (m : ℝ) * (2 * π)) :
      φbar (exp ((θ : ℂ) * I) * ζ₁) ∉ range α := by
    intro hm
    let η : ℂ := exp ((θ : ℂ) * I) * ζ₁
    have hη_sph : η ∈ S1 := by
      simp [η, norm_exp_ofReal_mul_I, mem_sphere_zero_iff_norm.mp hζ₁_sph]
    have hη_ne1 : η ≠ ζ₁ := fun h => by
      have hζ₁0 : ζ₁ ≠ 0 := fun h0 => by simp [h0] at hζ₁_sph
      have he1 : exp ((θ : ℂ) * I) = 1 :=
        mul_right_cancel₀ hζ₁0 (by simpa [η] using h)
      obtain ⟨m, hm'⟩ := Complex.exp_eq_one_iff.mp he1
      exact hθ_ne0 m (by have := congrArg Complex.im hm'; simp at this; linarith)
    have hη_ne2 : η ≠ ζ₂ := fun h => by
      have hζ₁0 : ζ₁ ≠ 0 := fun h0 => by simp [h0] at hζ₁_sph
      rw [hζ₂_ang] at h
      have he1 : exp ((θ : ℂ) * I) = exp ((β_ang : ℂ) * I) :=
        mul_right_cancel₀ hζ₁0 h
      obtain ⟨m, hm'⟩ := exp_eq_exp_iff_exists_int.mp he1
      exact hθ_neβ m (by have := congrArg Complex.im hm'; simp at this; linarith)
    rcases hα_fr_sub _ hm (hfr_map η hη_sph) with h1 | h2
    · exact hη_ne1 (congrArg Subtype.val (hhomeo.injective (a₁ := ⟨η, sphere_subset_closedBall hη_sph⟩) (a₂ := ⟨ζ₁, sphere_subset_closedBall hζ₁_sph⟩) (Subtype.ext (by rw [hhomeo_eq, hhomeo_eq, hζ₁_eq]; exact h1))))
    · exact hη_ne2 (congrArg Subtype.val (hhomeo.injective (a₁ := ⟨η, sphere_subset_closedBall hη_sph⟩) (a₂ := ⟨ζ₂, sphere_subset_closedBall hζ₂_sph⟩) (Subtype.ext (by rw [hhomeo_eq, hhomeo_eq, hζ₂_eq']; exact h2))))
  exact no_loop_through_two_radii hKc hKcompl hUo hUK hfr hφ_diff hφ_maps hφ_deriv hφ_inj
    hcont heq hfr_map hζ₁_sph hζ₂_sph hζ_ne α hα_K hα_notU β_ang hβ_pos hβ_lt hζ₂_ang
    (β_ang / 2) ((β_ang + 2 * π) / 2)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (hη_out (β_ang / 2)
      (fun m hm => by
        have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by nlinarith [pi_pos])
        have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [pi_pos])
        omega)
      (fun m hm => by
        have hm0 : m < 0 := by exact_mod_cast (show (m : ℝ) < 0 by nlinarith [pi_pos])
        have hm1 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith [pi_pos])
        omega))
    (hη_out ((β_ang + 2 * π) / 2)
      (fun m hm => by
        have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by nlinarith [pi_pos])
        have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [pi_pos])
        omega)
      (fun m hm => by
        have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by nlinarith [pi_pos])
        have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [pi_pos])
        omega))
end Mo235589H2
end Helper

theorem OMA.solution : OMA.R_mo_235589_R1.H2 := by
  intro K hKc hKconn hKloc hKcompl hKint hno_cut
  let e := Mo235589H2.planeEquiv
  let K' : Set ℂ := e '' K
  have hKc' : IsCompact K' := hKc.image e.continuous
  have hKconn' : IsConnected K' := hKconn.image e e.continuous.continuousOn
  have hKcompl' : IsConnected K'ᶜ := by
    have heq : K'ᶜ = e '' Kᶜ := (e.toEquiv.image_compl K).symm
    rw [heq]; exact hKcompl.image e e.continuous.continuousOn
  have hKint' : (interior K').Nonempty := by
    obtain ⟨x, hx⟩ := hKint
    refine ⟨e x, ?_⟩
    have heq_i : e '' interior K = interior K' := e.toHomeomorph.image_interior K
    rw [← heq_i]; exact ⟨x, hx, rfl⟩
  have hKloc' : LocallyPathConnectedSpace K' := by
    let hE : K ≃ₜ K' := e.toHomeomorph.image K
    exact hE.isQuotientMap.locallyPathConnectedSpace
  have hno_cut' : ∀ p ∈ K', IsConnected (K' \ {p}) := by
    rintro _ ⟨q, hq, rfl⟩
    have heq : K' \ {e q} = e '' (K \ {q}) := by
      ext z; constructor
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        exact ⟨x, ⟨hx, fun h => hne (by simpa using congrArg e h)⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun h => hne (e.injective h)⟩
    rw [heq]; exact (hno_cut q hq).image e e.continuous.continuousOn
  obtain ⟨U, hUo, hUc, hUbdd, hUKint, hUcompl, hfr⟩ :=
    Mo235589H2.exists_good_component hKc' hKcompl' hKint'
  have hUK : U ⊆ K' := hUKint.trans interior_subset
  obtain ⟨φ, ψ, hφ_diff, hφ_maps, hφ_deriv, hψ_diff, hψ_maps, hleft_ψ, hleft_φ⟩ :=
    Mo235589Riemann.riemann_mapping_theorem hUo hUc hUbdd hUcompl
  obtain ⟨A, hA, henergy⟩ :=
    Mo235589Cara.area_bound_deriv_sq hφ_diff hleft_ψ.injOn hφ_maps hUbdd
  obtain ⟨φbar, hcont, heq_b, hfr_map, hsurj_cl⟩ :=
    Mo235589H2.caratheodory_extension hKc' hKloc' hKcompl' hUo hUbdd hUK hfr
      hφ_diff hφ_maps hφ_deriv hψ_diff hψ_maps hleft_ψ hleft_φ hA henergy
  have hinj_sph : Set.InjOn φbar (Metric.sphere (0 : ℂ) 1) :=
    Mo235589H2.boundary_ext_injOn_sphere hKc' hKcompl' hUo hUK hfr hφ_diff hφ_maps hφ_deriv
      hleft_ψ.injOn hcont heq_b hfr_map
  have hinj_cl : Set.InjOn φbar (Metric.closedBall (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ h
    by_cases h1 : z₁ ∈ Metric.ball (0 : ℂ) 1 <;> by_cases h2 : z₂ ∈ Metric.ball (0 : ℂ) 1
    · rw [heq_b z₁ h1, heq_b z₂ h2] at h; exact hleft_ψ.injOn h1 h2 h
    · have hs2 : z₂ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.mp hz₂) (not_lt.mp (by rwa [mem_ball_zero_iff] at h2))
      have hU1 : φbar z₁ ∈ U := by rw [heq_b z₁ h1]; exact hφ_maps h1
      have hfr2 : φbar z₂ ∈ frontier U := hfr_map z₂ hs2
      exfalso; rw [← h] at hfr2; exact hfr2.2 (by rwa [hUo.interior_eq])
    · have hs1 : z₁ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.mp hz₁) (not_lt.mp (by rwa [mem_ball_zero_iff] at h1))
      have hU2 : φbar z₂ ∈ U := by rw [heq_b z₂ h2]; exact hφ_maps h2
      have hfr1 : φbar z₁ ∈ frontier U := hfr_map z₁ hs1
      exfalso; rw [h] at hfr1; exact hfr1.2 (by rwa [hUo.interior_eq])
    · have hs1 : z₁ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.mp hz₁) (not_lt.mp (by rwa [mem_ball_zero_iff] at h1))
      have hs2 : z₂ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.mp hz₂) (not_lt.mp (by rwa [mem_ball_zero_iff] at h2))
      exact hinj_sph hs1 hs2 h
  have hmaps_cl : Set.MapsTo φbar (Metric.closedBall (0 : ℂ) 1) (closure U) := by
    intro z hz
    by_cases hb : z ∈ Metric.ball (0 : ℂ) 1
    · rw [heq_b z hb]; exact subset_closure (hφ_maps hb)
    · have hs : z ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.mp hz) (not_lt.mp (by rwa [mem_ball_zero_iff] at hb))
      exact (hfr_map z hs).1
  let f : Metric.closedBall (0 : ℂ) 1 → closure U := fun z => ⟨φbar z.1, hmaps_cl z.2⟩
  have hf_cont : Continuous f := (hcont.comp_continuous continuous_subtype_val (fun z => z.2)).subtype_mk _
  have hf_bij : Function.Bijective f :=
    ⟨fun z₁ z₂ h => Subtype.ext (hinj_cl z₁.2 z₂.2 (congrArg Subtype.val h)),
     fun ⟨y, hy⟩ => by obtain ⟨z, hz, rfl⟩ := hsurj_cl hy; exact ⟨⟨z, hz⟩, rfl⟩⟩
  let hhomeo : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont)
  have hcl_eq : closure U = K' :=
    Mo235589H2.closure_eq_of_no_cut_points hKc' hKconn' hKloc' hKcompl' hUo hUK hfr
      hφ_diff hφ_maps hφ_deriv hleft_ψ.injOn hno_cut' hhomeo (fun _ => rfl) hcont hfr_map heq_b
  let hK_to_K' : K ≃ₜ K' := e.toHomeomorph.image K
  let hK'_to_cl : K' ≃ₜ closure U := Homeomorph.setCongr hcl_eq.symm
  let hdisk : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    e.symm.toHomeomorph.image (Metric.closedBall (0 : ℂ) 1) |>.trans
      (Homeomorph.setCongr (by
        ext x; simp))
  exact ⟨((hK_to_K'.trans hK'_to_cl).trans hhomeo.symm).trans hdisk⟩
