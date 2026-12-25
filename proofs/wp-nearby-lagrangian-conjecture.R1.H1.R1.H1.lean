-- Credit: @longvvy
import OMAReductions.R_wp_nearby_lagrangian_conjecture_R1_H1_R1

section WindingNumberSec
open Set Filter Topology Metric MeasureTheory Complex
open scoped ContDiff

namespace HeliumNearbyLag1D.Winding

/-- Angle-derivative integrand `((q t - x) * p' t - (p t - y) * q' t) / ((q t - x)^2 + (p t - y)^2)`. -/
noncomputable def angleIntegrand (γ : ℝ → ℝ × ℝ) (z : ℝ × ℝ) (t : ℝ) : ℝ :=
  let u := (γ t).1 - z.1
  let v := (γ t).2 - z.2
  let u' := deriv (fun s => (γ s).1) t
  let v' := deriv (fun s => (γ s).2) t
  (u * v' - v * u') / (u^2 + v^2)

/-- Winding number integral of a closed smooth curve `γ` around `z`. -/
noncomputable def wind (γ : ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..1, angleIntegrand γ z t

/-- Conversion from `ℝ × ℝ` to `ℂ`. -/
def toC (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

lemma toC_norm_sq (p : ℝ × ℝ) : ‖toC p‖^2 = p.1^2 + p.2^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [toC, sq]

lemma toC_ne_zero {p : ℝ × ℝ} (h : p ≠ 0) : toC p ≠ 0 := by
  intro hc
  apply h
  exact Prod.ext (congrArg Complex.re hc) (congrArg Complex.im hc)

/-- Key algebraic identity: if `f(t) = γ(t) - z ≠ 0`, then
`exp(-I * ∫₀^t angleIntegrand) * (toC (γ t - z) / ‖toC (γ t - z)‖)` has zero derivative! -/
lemma unit_phase_const {γ : ℝ → ℝ × ℝ} {z : ℝ × ℝ} {a b : ℝ}
    (hsm : ContDiff ℝ ∞ γ)
    (hne : ∀ t ∈ Icc a b, γ t ≠ z) :
    ∀ t ∈ Icc a b,
      toC (γ t - z) / (‖toC (γ t - z)‖ : ℂ) *
        Complex.exp (-Complex.I * ∫ s in a..t, angleIntegrand γ z s) =
      toC (γ a - z) / (‖toC (γ a - z)‖ : ℂ) := by
  let u : ℝ → ℝ := fun t => (γ t).1 - z.1
  let v : ℝ → ℝ := fun t => (γ t).2 - z.2
  let r2 : ℝ → ℝ := fun t => u t ^ 2 + v t ^ 2
  let r : ℝ → ℝ := fun t => Real.sqrt (r2 t)
  have hr2_pos : ∀ t ∈ Icc a b, 0 < r2 t := by
    intro t ht
    have h := hne t ht
    have : u t ≠ 0 ∨ v t ≠ 0 := by
      by_contra hall; push Not at hall
      exact h (Prod.ext (sub_eq_zero.mp hall.1) (sub_eq_zero.mp hall.2))
    rcases this with hu | hv
    · positivity
    · positivity
  have hr_eq : ∀ t, ‖toC (γ t - z)‖ = r t := fun t => by
    have : ‖toC (γ t - z)‖^2 = r2 t := toC_norm_sq (γ t - z)
    dsimp [r]; rw [← this, Real.sqrt_sq (norm_nonneg _)]
  have hdu : ∀ t, HasDerivAt u (deriv (fun s => (γ s).1) t) t := fun t =>
    (((hsm.fst.differentiable (by simp)).differentiableAt).hasDerivAt.sub_const z.1)
  have hdv : ∀ t, HasDerivAt v (deriv (fun s => (γ s).2) t) t := fun t =>
    (((hsm.snd.differentiable (by simp)).differentiableAt).hasDerivAt.sub_const z.2)
  have hdr2 : ∀ t, HasDerivAt r2 (2 * (u t * deriv (fun s => (γ s).1) t + v t * deriv (fun s => (γ s).2) t)) t := by
    intro t
    have h1 := (hdu t).pow 2
    have h2 := (hdv t).pow 2
    exact (h1.add h2).congr_deriv (by ring)
  have hdr : ∀ t ∈ Icc a b,
      HasDerivAt r ((u t * deriv (fun s => (γ s).1) t + v t * deriv (fun s => (γ s).2) t) / r t) t := by
    intro t ht
    have hsq := (hdr2 t).sqrt (ne_of_gt (hr2_pos t ht))
    convert hsq using 1
    dsimp [r]; ring
  have hang_cont : ContinuousOn (angleIntegrand γ z) (Icc a b) := by
    have hcont_u : Continuous u := (hsm.fst.continuous).sub continuous_const
    have hcont_v : Continuous v := (hsm.snd.continuous).sub continuous_const
    have hcont_u' : Continuous (deriv (fun s => (γ s).1)) :=
      (hsm.fst.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcont_v' : Continuous (deriv (fun s => (γ s).2)) :=
      (hsm.snd.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((hcont_u.mul hcont_v').sub (hcont_v.mul hcont_u')).continuousOn.div
      ((hcont_u.pow 2).add (hcont_v.pow 2)).continuousOn
      (fun t ht => ne_of_gt (hr2_pos t ht))
  -- Differentiate F(t) := (u t + I * v t) / r t * exp(-I * ∫ s in a..t, angleIntegrand)
  let A : ℝ → ℝ := fun t => ∫ s in a..t, angleIntegrand γ z s
  let F : ℝ → ℂ := fun t =>
    ((u t + Complex.I * v t) / (r t : ℂ)) * Complex.exp (-Complex.I * (A t : ℂ))
  have hF_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt F 0 (Icc a b) t := by
    intro t ht
    by_cases hab : a = b
    · subst hab
      have hta : t = a := le_antisymm ht.2 ht.1
      subst hta
      rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty]
      exact tendsto_bot
    have hab_lt : a < b := lt_of_le_of_ne (le_trans ht.1 ht.2) hab
    have hrt_pos : 0 < r t := Real.sqrt_pos.mpr (hr2_pos t ht)
    have hrt_ne : (r t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrt_pos)
    have hA_d : HasDerivWithinAt A (angleIntegrand γ z t) (Icc a b) t := by
      let g_ext : ℝ → ℝ := fun s => angleIntegrand γ z (max a (min b s))
      have hg_ext_cont : Continuous g_ext :=
        hang_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
          (fun s => ⟨le_max_left _ _, max_le (le_of_lt hab_lt) (min_le_left _ _)⟩)
      have hA_ext_d : HasDerivAt (fun x => ∫ s in a..x, g_ext s) (g_ext t) t :=
        intervalIntegral.integral_hasDerivAt_right (hg_ext_cont.intervalIntegrable a t)
          (Continuous.stronglyMeasurableAtFilter hg_ext_cont volume (𝓝 t))
          hg_ext_cont.continuousAt
      have hclamp_t : max a (min b t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
      rw [show g_ext t = angleIntegrand γ z t from by dsimp [g_ext]; rw [hclamp_t]] at hA_ext_d
      refine hA_ext_d.hasDerivWithinAt.congr (fun x hx => ?_) ?_
      · dsimp [A]
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs_I : s ∈ Icc a b := by
          rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, le_trans hs.2 hx.2⟩
        dsimp [g_ext]; rw [min_eq_right hs_I.2, max_eq_right hs_I.1]
      · dsimp [A]
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs_I : s ∈ Icc a b := by
          rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, le_trans hs.2 ht.2⟩
        dsimp [g_ext]; rw [min_eq_right hs_I.2, max_eq_right hs_I.1]
    have hduC : HasDerivAt (fun s => (u s : ℂ)) ((deriv (fun s => (γ s).1) t : ℝ) : ℂ) t :=
      (hdu t).ofReal_comp
    have hdvC : HasDerivAt (fun s => (v s : ℂ)) ((deriv (fun s => (γ s).2) t : ℝ) : ℂ) t :=
      (hdv t).ofReal_comp
    have hnum : HasDerivAt (fun s => (u s : ℂ) + Complex.I * (v s : ℂ))
        (((deriv (fun s => (γ s).1) t : ℝ) : ℂ) + Complex.I * ((deriv (fun s => (γ s).2) t : ℝ) : ℂ)) t :=
      hduC.add (hdvC.const_mul Complex.I)
    have hden : HasDerivAt (fun s => (r s : ℂ))
        (((u t * deriv (fun s => (γ s).1) t + v t * deriv (fun s => (γ s).2) t) / r t : ℝ) : ℂ) t :=
      (hdr t ht).ofReal_comp
    have hquot := hnum.div hden hrt_ne
    have hexp : HasDerivWithinAt (fun s => Complex.exp (-Complex.I * (A s : ℂ)))
        (Complex.exp (-Complex.I * (A t : ℂ)) * (-Complex.I * (angleIntegrand γ z t : ℂ))) (Icc a b) t :=
      (((hA_d.ofReal_comp).const_mul (-Complex.I)).cexp)
    have hprod := hquot.hasDerivWithinAt.mul hexp
    have halg :
        (((↑(deriv (fun s => (γ s).1) t) + Complex.I * ↑(deriv (fun s => (γ s).2) t)) * ↑(r t) -
            (↑(u t) + Complex.I * ↑(v t)) * ↑((u t * deriv (fun s => (γ s).1) t + v t * deriv (fun s => (γ s).2) t) / r t)) /
          (↑(r t) : ℂ) ^ 2 * Complex.exp (-Complex.I * ↑(A t)) +
        (↑(u t) + Complex.I * ↑(v t)) / ↑(r t) *
          (Complex.exp (-Complex.I * ↑(A t)) * (-Complex.I * ↑(angleIntegrand γ z t)))) = 0 := by
      have hR2 : (↑(r t) : ℂ) ^ 2 = (↑(u t) : ℂ) ^ 2 + (↑(v t) : ℂ) ^ 2 := by
        have : r t ^ 2 = u t ^ 2 + v t ^ 2 := Real.sq_sqrt (le_of_lt (hr2_pos t ht))
        exact_mod_cast this
      have hR2_ne : (↑(u t) : ℂ) ^ 2 + (↑(v t) : ℂ) ^ 2 ≠ 0 := by rw [← hR2]; exact pow_ne_zero 2 hrt_ne
      have hAng : (↑(angleIntegrand γ z t) : ℂ) =
          ((↑(u t) : ℂ) * ↑(deriv (fun s => (γ s).2) t) - (↑(v t) : ℂ) * ↑(deriv (fun s => (γ s).1) t)) /
          ((↑(u t) : ℂ) ^ 2 + (↑(v t) : ℂ) ^ 2) := by
        simp [angleIntegrand, u, v]
      rw [hAng]
      push_cast
      field_simp [hrt_ne, hR2_ne]
      rw [hR2]
      have hz0 : ((↑(deriv (fun s => (γ s).1) t) + Complex.I * ↑(deriv (fun s => (γ s).2) t)) *
              (↑(u t) ^ 2 + ↑(v t) ^ 2) -
            (↑(u t) + Complex.I * ↑(v t)) *
              (↑(deriv (fun s => (γ s).1) t) * ↑(u t) + ↑(deriv (fun s => (γ s).2) t) * ↑(v t))) *
            (↑(u t) ^ 2 + ↑(v t) ^ 2) +
          -(Complex.I * (↑(u t) ^ 2 + ↑(v t) ^ 2) * (↑(u t) + Complex.I * ↑(v t)) *
              (↑(deriv (fun s => (γ s).2) t) * ↑(u t) - ↑(deriv (fun s => (γ s).1) t) * ↑(v t))) = 0 := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hz0]; ring
    exact hprod.congr_deriv halg
  intro t ht
  have hab : a ≤ b := le_trans ht.1 ht.2
  have heq_F : F t = F a := by
    by_cases h : a = b
    · have : t = a := le_antisymm (h ▸ ht.2) ht.1; rw [this]
    · exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
        (fun s hs => (hF_deriv s hs).differentiableWithinAt)
        (fun s hs => by
          have huniq : UniqueDiffWithinAt ℝ (Icc a b) s := uniqueDiffOn_Icc (lt_of_le_of_ne hab h) s hs
          rw [(hF_deriv s hs).hasFDerivWithinAt.fderivWithin huniq]
          ext; simp)
        ht ⟨le_rfl, hab⟩
  have htoC : ∀ s, toC (γ s - z) = (u s : ℂ) + Complex.I * (v s : ℂ) := fun s => by
    apply Complex.ext <;> simp [toC, u, v]
  rw [hr_eq t, hr_eq a, htoC t, htoC a]
  simpa [F, A] using heq_F

/-- For a closed smooth curve `γ` (`γ 1 = γ 0`) avoiding `z`, `wind γ z` is an integer! -/
theorem wind_eq_int {γ : ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hsm : ContDiff ℝ ∞ γ) (hclosed : γ 1 = γ 0)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z) :
    ∃ k : ℤ, wind γ z = (k : ℝ) := by
  have hc := unit_phase_const hsm hne 1 ⟨zero_le_one, le_rfl⟩
  rw [hclosed] at hc
  have hne0 : toC (γ 0 - z) / (‖toC (γ 0 - z)‖ : ℂ) ≠ 0 := by
    apply div_ne_zero
    · exact toC_ne_zero (sub_ne_zero.mpr (hne 0 ⟨le_rfl, zero_le_one⟩))
    · exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (toC_ne_zero (sub_ne_zero.mpr (hne 0 ⟨le_rfl, zero_le_one⟩))))
  have hexp1 : Complex.exp (-Complex.I * ∫ s in (0 : ℝ)..1, angleIntegrand γ z s) = 1 :=
    mul_left_cancel₀ hne0 (by simpa using hc)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
  refine ⟨-n, ?_⟩
  have hre : -(∫ s in (0 : ℝ)..1, angleIntegrand γ z s) = 2 * Real.pi * (n : ℝ) := by
    have := congrArg Complex.im hn
    simp [mul_assoc] at this
    linarith
  dsimp [wind]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi]
  push_cast; linarith

/-! ### Exact Area Formula: `∫_{[-R, R]²} wind γ z = -∫₀¹ p q'` -/

private lemma hasDerivAt_arctan_div {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hu0 : u t ≠ 0) :
    HasDerivAt (fun s => Real.arctan (v s / u s))
      ((u t * v' - v t * u') / ((u t) ^ 2 + (v t) ^ 2)) t :=
  ((hv.div hu hu0).arctan).congr_deriv (by simp only [Pi.div_apply]; field_simp [hu0])

private lemma hasDerivAt_neg_arctan_div {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) (hv0 : v t ≠ 0) :
    HasDerivAt (fun s => -Real.arctan (u s / v s))
      ((u t * v' - v t * u') / ((u t) ^ 2 + (v t) ^ 2)) t :=
  ((hu.div hv hv0).arctan.neg).congr_deriv (by simp only [Pi.div_apply]; field_simp [hv0]; ring)

lemma wind_eq_zero_of_large {γ : ℝ → ℝ × ℝ} {R : ℝ} {z : ℝ × ℝ}
    (hsm : ContDiff ℝ ∞ γ) (hclosed : γ 1 = γ 0)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ R) (hz : R < ‖z‖) :
    wind γ z = 0 := by
  have hcont : ContinuousOn (angleIntegrand γ z) (Icc 0 1) := fun t ht => by
    unfold angleIntegrand
    have hne : γ t ≠ z := fun he => by linarith [hbd t ht, he ▸ hz]
    have hD : ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2 ≠ 0 := fun h0 => hne (Prod.ext
      (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])
      (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)]))
    have hq := (hsm.fst.continuous.sub (continuous_const (y := z.1))).mul (hsm.snd.continuous_deriv (by simp))
    have hp := (hsm.snd.continuous.sub (continuous_const (y := z.2))).mul (hsm.fst.continuous_deriv (by simp))
    have hd := ((hsm.fst.continuous.sub (continuous_const (y := z.1))).pow 2).add ((hsm.snd.continuous.sub (continuous_const (y := z.2))).pow 2)
    exact ((hq.sub hp).continuousAt.div hd.continuousAt hD).continuousWithinAt
  have hi : IntervalIntegrable (angleIntegrand γ z) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]; exact hcont.integrableOn_Icc
  unfold wind
  suffices h0 : ∫ t in (0 : ℝ)..1, angleIntegrand γ z t = 0 by simp [h0]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz
  rcases lt_max_iff.mp hz with hx | hy
  · have hne : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (γ t).1 - z.1 ≠ 0 := fun t ht h0 => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have h1 := le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (γ t)) (hbd t ht)
      have h2 : |(γ t).1| = |z.1| := congrArg abs (eq_of_sub_eq_zero h0)
      linarith
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.arctan (((γ s).2 - z.2) / ((γ s).1 - z.1))) (angleIntegrand γ z t) t := fun t ht =>
      hasDerivAt_arctan_div ((hsm.fst.differentiable (by simp) t).hasDerivAt.sub_const _)
        ((hsm.snd.differentiable (by simp) t).hasDerivAt.sub_const _) (hne t ht)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hclosed, sub_self]
  · have hne : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (γ t).2 - z.2 ≠ 0 := fun t ht h0 => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have h1 := le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le (γ t)) (hbd t ht)
      have h2 : |(γ t).2| = |z.2| := congrArg abs (eq_of_sub_eq_zero h0)
      linarith
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => -Real.arctan (((γ s).1 - z.1) / ((γ s).2 - z.2))) (angleIntegrand γ z t) t := fun t ht =>
      hasDerivAt_neg_arctan_div ((hsm.fst.differentiable (by simp) t).hasDerivAt.sub_const _)
        ((hsm.snd.differentiable (by simp) t).hasDerivAt.sub_const _) (hne t ht)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hclosed, sub_self]

/-- Exact elementary 2D kernel integral on `[-R', R']²`:
`I(q, p, R') := ∫ y in (-R')..R', (1/2) * log(((q + R')^2 + (p - y)^2) / ((q - R')^2 + (p - y)^2))`
satisfies `|I(q, p, R') - π * q| ≤ 40 * R^2 / R'` uniformly for `|q|, |p| ≤ R` and `R' ≥ 2 * R`! -/
lemma kernel_rect_approx {R R' q p : ℝ} (hR : 0 ≤ R) (hR' : max (4 * R) 1 ≤ R')
    (hq : |q| ≤ R) (hp : |p| ≤ R) :
    |(1 / 2 : ℝ) * (∫ y in (-R')..R',
        Real.log (((q + R')^2 + (p - y)^2) / ((q - R')^2 + (p - y)^2))) - Real.pi * q| ≤
      100 * R^2 / R' := by
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hR')
  have hR'_4R : 4 * R ≤ R' := le_trans (le_max_left _ _) hR'
  set a := q / R'
  set b := p / R'
  have ha : |a| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hR'_pos, div_le_iff₀ hR'_pos]; linarith
  have hb : |b| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hR'_pos, div_le_iff₀ hR'_pos]; linarith
  have hR_div : R / R' ≤ 1 / 4 := by rw [div_le_iff₀ hR'_pos]; linarith
  have hab_a : |a| ≤ R / R' := by rw [abs_div, abs_of_pos hR'_pos]; exact div_le_div_of_nonneg_right hq (le_of_lt hR'_pos)
  have hab_b : |b| ≤ R / R' := by rw [abs_div, abs_of_pos hR'_pos]; exact div_le_div_of_nonneg_right hp (le_of_lt hR'_pos)
  -- Substitute y = R' * s
  have hsub : ∫ y in (-R')..R',
        Real.log (((q + R')^2 + (p - y)^2) / ((q - R')^2 + (p - y)^2)) =
      R' * ∫ s in (-1 : ℝ)..1,
        Real.log (((1 + a)^2 + (s - b)^2) / ((1 - a)^2 + (s - b)^2)) := by
    have hR'_ne : R' ≠ 0 := ne_of_gt hR'_pos
    have hrew : ∀ s : ℝ,
        Real.log (((q + R')^2 + (p - R' * s)^2) / ((q - R')^2 + (p - R' * s)^2)) =
        Real.log (((1 + a)^2 + (s - b)^2) / ((1 - a)^2 + (s - b)^2)) := fun s => by
      congr 1; dsimp [a, b]; field_simp [hR'_ne]; ring
    have hc := intervalIntegral.integral_comp_mul_left
      (f := fun y => Real.log (((q + R')^2 + (p - y)^2) / ((q - R')^2 + (p - y)^2)))
      (a := -1) (b := 1) hR'_ne
    rw [show R' * (-1) = -R' by ring, mul_one] at hc
    simp only [hrew, smul_eq_mul] at hc
    calc ∫ y in (-R')..R', Real.log (((q + R')^2 + (p - y)^2) / ((q - R')^2 + (p - y)^2))
        = R' * (R'⁻¹ * ∫ y in (-R')..R', Real.log (((q + R')^2 + (p - y)^2) / ((q - R')^2 + (p - y)^2))) := by
          field_simp [hR'_ne]
      _ = R' * ∫ s in (-1 : ℝ)..1, Real.log (((1 + a)^2 + (s - b)^2) / ((1 - a)^2 + (s - b)^2)) := by
          rw [← hc]
  have hrew_goal : |(1 / 2 : ℝ) * (∫ y in (-R')..R',
      Real.log (((q + R')^2 + (p - y)^2) / ((q - R')^2 + (p - y)^2))) - Real.pi * q| =
    |(1 / 2 : ℝ) * (R' * ∫ s in (-1 : ℝ)..1,
      Real.log (((1 + a)^2 + (s - b)^2) / ((1 - a)^2 + (s - b)^2))) - Real.pi * q| :=
    congrArg (fun u => |(1 / 2 : ℝ) * u - Real.pi * q|) hsub
  rw [hrew_goal]
  -- Compare log(((1+a)^2 + (s-b)^2)/((1-a)^2 + (s-b)^2)) with 4 * a / (1 + s^2)!
  have hpi_eq : ∫ s in (-1 : ℝ)..1, (1 / (1 + s^2) : ℝ) = Real.pi / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.arctan)
      (fun s _ => Real.hasDerivAt_arctan s)
      ((continuous_const.div (continuous_const.add (continuous_pow 2))
        (fun s : ℝ => ne_of_gt (show 0 < 1 + s^2 by positivity))).intervalIntegrable (-1) 1)
    rw [h, Real.arctan_one, Real.arctan_neg, Real.arctan_one]; ring
  have hmain_eq : Real.pi * q = (1 / 2 : ℝ) * (R' * ∫ s in (-1 : ℝ)..1, 4 * a / (1 + s^2)) := by
    have : ∫ s in (-1 : ℝ)..1, 4 * a / (1 + s^2) = 4 * a * ∫ s in (-1 : ℝ)..1, (1 / (1 + s^2) : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun s _ => by ring
    rw [this, hpi_eq]; dsimp [a]; field_simp [ne_of_gt hR'_pos]; ring
  rw [hmain_eq]
  -- Rewrite diff as (1/2) * R' * ∫ s in -1..1, (log(...) - 4*a/(1+s^2))
  have hcont1 : Continuous (fun s : ℝ => Real.log (((1 + a)^2 + (s - b)^2) / ((1 - a)^2 + (s - b)^2))) := by
    refine Continuous.log ?_ fun s => ne_of_gt (div_pos (by nlinarith [(abs_le.mp ha).1]) (by nlinarith [(abs_le.mp ha).2]))
    exact ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun s => ne_of_gt (by nlinarith [(abs_le.mp ha).2])))
  have hcont2 : Continuous (fun s : ℝ => 4 * a / (1 + s^2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun s => by positivity)
  rw [show (1 / 2 : ℝ) * (R' * ∫ s in (-1 : ℝ)..1, Real.log (((1 + a)^2 + (s - b)^2) / ((1 - a)^2 + (s - b)^2))) -
      (1 / 2 : ℝ) * (R' * ∫ s in (-1 : ℝ)..1, 4 * a / (1 + s^2)) =
      (R' / 2) * ∫ s in (-1 : ℝ)..1,
        (Real.log (((1 + a)^2 + (s - b)^2) / ((1 - a)^2 + (s - b)^2)) - 4 * a / (1 + s^2)) by
      rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]; ring]
  -- Pointwise bound: for each s ∈ [-1, 1], |log(...) - 4*a/(1+s^2)| ≤ 40 * (R / R')^2!
  have hpt : ∀ s ∈ Icc (-1 : ℝ) 1,
      |Real.log (((1 + a)^2 + (s - b)^2) / ((1 - a)^2 + (s - b)^2)) - 4 * a / (1 + s^2)| ≤
      100 * (R / R')^2 := by
    intro s _
    set g : ℝ → ℝ := fun t => Real.log ((1 + t)^2 + (s - b)^2)
    have hden_pos : ∀ t : ℝ, |t| ≤ |a| → 1 / 4 ≤ (1 + t)^2 + (s - b)^2 := fun t ht => by
      have : |t| ≤ 1 / 4 := le_trans ht ha
      nlinarith [(abs_le.mp this).1, sq_nonneg (s - b)]
    have hgd : ∀ t : ℝ, |t| ≤ |a| →
        HasDerivAt g (2 * (1 + t) / ((1 + t)^2 + (s - b)^2)) t := fun t ht => by
      have hp' : 0 < (1 + t)^2 + (s - b)^2 := by linarith [hden_pos t ht]
      have h1 : HasDerivAt (fun u : ℝ => (1 + u)^2 + (s - b)^2) (2 * (1 + t)) t := by
        have hsub' := (hasDerivAt_id t).const_add 1
        have hsq' : HasDerivAt (fun u : ℝ => (1 + u)^2) (2 * (1 + t)) t := by
          have hm : HasDerivAt (fun u : ℝ => (1 + u) * (1 + u)) (1 * (1 + t) + (1 + t) * 1) t :=
            hsub'.mul hsub'
          exact (hm.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun u => by ring)
        exact hsq'.add_const ((s - b)^2)
      exact h1.log (ne_of_gt hp')
    have hdiff_eq : Real.log (((1 + a)^2 + (s - b)^2) / ((1 - a)^2 + (s - b)^2)) = g a - g (-a) := by
      dsimp [g]
      have h1 : 0 < (1 + a)^2 + (s - b)^2 := by linarith [hden_pos a le_rfl]
      have h2 : 0 < (1 - a)^2 + (s - b)^2 := by
        have h2' := hden_pos (-a) (by simp)
        have h2'' : (1 + -a)^2 + (s - b)^2 = (1 - a)^2 + (s - b)^2 := by ring
        linarith
      rw [Real.log_div (ne_of_gt h1) (ne_of_gt h2)]; congr 2
    rw [hdiff_eq]
    have hta_of_mem : ∀ t ∈ uIcc (-a) a, |t| ≤ |a| := fun t ht => by
      rcases le_total 0 a with h0 | h0
      · rw [uIcc_of_le (by linarith)] at ht; rw [abs_of_nonneg h0]; exact abs_le.mpr ht
      · rw [uIcc_of_ge (by linarith)] at ht; rw [abs_of_nonpos h0]; exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcont_d : ContinuousOn (fun t : ℝ => 2 * (1 + t) / ((1 + t)^2 + (s - b)^2)) (uIcc (-a) a) :=
      ((continuous_const.mul (continuous_const.add continuous_id)).continuousOn.div
        (((continuous_const.add continuous_id).pow 2).add continuous_const).continuousOn
        fun t ht => ne_of_gt (by linarith [hden_pos t (hta_of_mem t ht)]))
    have hftc : g a - g (-a) = ∫ t in (-a)..a, 2 * (1 + t) / ((1 + t)^2 + (s - b)^2) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hgd t (hta_of_mem t ht))
        hcont_d.intervalIntegrable).symm
    have hconst_int : 4 * a / (1 + s^2) = ∫ _t in (-a)..a, 2 / (1 + s^2) := by
      rw [intervalIntegral.integral_const]; simp; ring
    rw [hftc, hconst_int, ← intervalIntegral.integral_sub]
    · have hRR_nn : 0 ≤ R / R' := div_nonneg hR (le_of_lt hR'_pos)
      have h1s_pos : 0 < 1 + s^2 := by positivity
      have hbd_in : ∀ t ∈ uIcc (-a) a,
          |2 * (1 + t) / ((1 + t)^2 + (s - b)^2) - 2 / (1 + s^2)| ≤ 50 * (R / R') := by
        intro t ht
        have hta : |t| ≤ |a| := hta_of_mem t ht
        have ht_bd : |t| ≤ R / R' := le_trans hta hab_a
        have ht_half : |t| ≤ 1 / 4 := le_trans ht_bd hR_div
        have hD1 : 1 / 4 ≤ (1 + t)^2 + (s - b)^2 := hden_pos t hta
        have hD2 : 1 ≤ 1 + s^2 := by nlinarith [sq_nonneg s]
        have hD1_pos : 0 < (1 + t)^2 + (s - b)^2 := by linarith
        rw [div_sub_div _ _ (ne_of_gt hD1_pos) (ne_of_gt h1s_pos),
          abs_div, abs_of_pos (mul_pos hD1_pos h1s_pos)]
        have hnum_eq : 2 * (1 + t) * (1 + s^2) - ((1 + t)^2 + (s - b)^2) * 2 =
            2 * t * (s^2 - 1 - t) + 2 * b * (2 * s - b) := by ring
        rw [hnum_eq]
        have h1_bd : |2 * t * (s^2 - 1 - t)| ≤ 3 * (R / R') * (1 + s^2) := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          have hfac : |s^2 - 1 - t| ≤ (3 / 2) * (1 + s^2) := by
            have hs2 : 0 ≤ s^2 := sq_nonneg s
            have ht' := abs_le.mp ht_half
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hm1 : 2 * |t| ≤ 2 * (R / R') := by linarith
          calc 2 * |t| * |s^2 - 1 - t|
              ≤ (2 * (R / R')) * ((3 / 2) * (1 + s^2)) :=
                mul_le_mul hm1 hfac (abs_nonneg _) (by linarith)
            _ = 3 * (R / R') * (1 + s^2) := by ring
        have h2_bd : |2 * b * (2 * s - b)| ≤ 5 * (R / R') * (1 + s^2) := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          have hfac : |2 * s - b| ≤ (5 / 2) * (1 + s^2) := by
            have hb' := abs_le.mp hb
            have hs2 : 0 ≤ s^2 := sq_nonneg s
            have h2s : |2 * s| ≤ 1 + s^2 := by
              rw [abs_mul, abs_of_pos two_pos]
              have hsq' : 0 ≤ (|s| - 1)^2 := sq_nonneg _
              have habs_sq : |s|^2 = s^2 := sq_abs s
              linarith [show (|s| - 1)^2 = |s|^2 - 2 * |s| + 1 by ring]
            have h2s' := abs_le.mp h2s
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hm2 : 2 * |b| ≤ 2 * (R / R') := by linarith
          calc 2 * |b| * |2 * s - b|
              ≤ (2 * (R / R')) * ((5 / 2) * (1 + s^2)) :=
                mul_le_mul hm2 hfac (abs_nonneg _) (by linarith)
            _ = 5 * (R / R') * (1 + s^2) := by ring
        have hD1_lb : 3 / 16 * (1 + s^2) ≤ (1 + t)^2 + (s - b)^2 := by
          have ht' := abs_le.mp ht_half
          have hb' := abs_le.mp hb
          have h1t : (9 : ℝ) / 16 ≤ (1 + t)^2 := by
            have : (3 : ℝ) / 4 ≤ 1 + t := by linarith
            calc (9 : ℝ) / 16 = (3 / 4)^2 := by norm_num
              _ ≤ (1 + t)^2 := by gcongr
          have hsb : s^2 / 2 - b^2 ≤ (s - b)^2 := by
            have : 0 ≤ (s - 2 * b)^2 := sq_nonneg _
            linarith [show (s - 2 * b)^2 = s^2 - 4 * s * b + 4 * b^2 by ring,
                      show (s - b)^2 = s^2 - 2 * s * b + b^2 by ring]
          have hb2 : b^2 ≤ 1 / 16 := by
            have : |b|^2 ≤ (1 / 4 : ℝ)^2 := by gcongr
            rw [sq_abs] at this; linarith
          have hs2 : 0 ≤ s^2 := sq_nonneg s
          linarith
        have hnum_le : |2 * t * (s^2 - 1 - t) + 2 * b * (2 * s - b)| ≤ 8 * (R / R') * (1 + s^2) :=
          le_trans (abs_add_le _ _) (by linarith)
        have hden_le : 3 / 16 * (1 + s^2) * (1 + s^2) ≤ ((1 + t)^2 + (s - b)^2) * (1 + s^2) :=
          mul_le_mul_of_nonneg_right hD1_lb (le_of_lt h1s_pos)
        calc |2 * t * (s^2 - 1 - t) + 2 * b * (2 * s - b)| /
              (((1 + t)^2 + (s - b)^2) * (1 + s^2))
            ≤ (8 * (R / R') * (1 + s^2)) / (3 / 16 * (1 + s^2) * (1 + s^2)) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
          _ = 128 / 3 * (R / R') / (1 + s^2) := by field_simp [ne_of_gt h1s_pos]; ring
          _ ≤ 50 * (R / R') := le_trans (div_le_self (by linarith) hD2) (by linarith)
      have hres := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ => 2 * (1 + t) / ((1 + t)^2 + (s - b)^2) - 2 / (1 + s^2))
        (a := -a) (b := a)
        (fun t ht => by
          rw [Real.norm_eq_abs]; exact hbd_in t (uIoc_subset_uIcc ht))
      rw [Real.norm_eq_abs, show |a - -a| = 2 * |a| by rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos]] at hres
      calc _ ≤ 50 * (R / R') * (2 * |a|) := hres
        _ ≤ 50 * (R / R') * (2 * (R / R')) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab_a (by norm_num)) (by positivity)
        _ = 100 * (R / R')^2 := by ring
    · exact hcont_d.intervalIntegrable
    · exact intervalIntegrable_const
  rw [abs_mul, abs_of_pos (by positivity : 0 < R' / 2)]
  have hres := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s : ℝ => Real.log (((1 + a)^2 + (s - b)^2) / ((1 - a)^2 + (s - b)^2)) - 4 * a / (1 + s^2))
    (a := -1) (b := 1)
    (fun s hs => by
      have hs' : s ∈ Ioc (-1 : ℝ) 1 := by rwa [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      rw [Real.norm_eq_abs]; exact hpt s ⟨le_of_lt hs'.1, hs'.2⟩)
  rw [Real.norm_eq_abs, show |(1 : ℝ) - -1| = 2 by norm_num] at hres
  calc (R' / 2) * |∫ s in (-1 : ℝ)..1,
          (Real.log (((1 + a)^2 + (s - b)^2) / ((1 - a)^2 + (s - b)^2)) - 4 * a / (1 + s^2))|
      ≤ (R' / 2) * (100 * (R / R')^2 * 2) := mul_le_mul_of_nonneg_left hres (by positivity)
    _ = 100 * R^2 / R' := by field_simp [ne_of_gt hR'_pos]

/-- Elementary dyadic-annulus proof that `z ↦ ‖z - a‖⁻¹` is integrable on `[-R', R']²`,
with uniform bound `≤ 64 * R'` for ALL `a ∈ [-R', R']²`! (Zero polar coordinates!) -/
lemma lintegral_inv_norm_le_rect {R' : ℝ} (hR' : 0 < R') {a : ℝ × ℝ}
    (ha : a ∈ Icc (-R') R' ×ˢ Icc (-R') R') :
    ∫⁻ z in Icc (-R') R' ×ˢ Icc (-R') R', ENNReal.ofReal (‖z - a‖⁻¹) ≤ ENNReal.ofReal (64 * R') := by
  set D := 2 * R'
  have hD_pos : 0 < D := by positivity
  let A : ℕ → Set (ℝ × ℝ) := fun k =>
    {z : ℝ × ℝ | D * (1 / 2 : ℝ) ^ (k + 1) < ‖z - a‖ ∧ ‖z - a‖ ≤ D * (1 / 2 : ℝ) ^ k}
  have hcov : (Icc (-R') R' ×ˢ Icc (-R') R') \ {a} ⊆ ⋃ k : ℕ, A k := by
    intro z ⟨hz, hne⟩
    have hpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hle : ‖z - a‖ ≤ D := by
      have hD_eq : D = 2 * R' := rfl
      rw [Prod.norm_def, max_le_iff]
      exact ⟨by rw [Real.norm_eq_abs]; change |z.1 - a.1| ≤ D; exact abs_le.mpr ⟨by linarith [hz.1.1, ha.1.2], by linarith [hz.1.2, ha.1.1]⟩,
             by rw [Real.norm_eq_abs]; change |z.2 - a.2| ≤ D; exact abs_le.mpr ⟨by linarith [hz.2.1, ha.2.2], by linarith [hz.2.2, ha.2.1]⟩⟩
    -- Find smallest k such that D * (1/2)^(k+1) < ‖z - a‖
    have hex : ∃ k : ℕ, D * (1 / 2 : ℝ) ^ (k + 1) < ‖z - a‖ := by
      have ht : Filter.Tendsto (fun k : ℕ => D * (1 / 2 : ℝ) ^ (k + 1)) Filter.atTop (𝓝 0) := by
        have := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        simpa using (this.comp (Filter.tendsto_add_atTop_nat 1)).const_mul D
      exact (ht.eventually (gt_mem_nhds hpos)).exists
    classical
    have hk_lt : D * (1 / 2 : ℝ) ^ (Nat.find hex + 1) < ‖z - a‖ := Nat.find_spec hex
    have hk_le : ‖z - a‖ ≤ D * (1 / 2 : ℝ) ^ (Nat.find hex) := by
      cases hk : Nat.find hex with
      | zero => simpa using hle
      | succ m =>
        have hmin : ¬ D * (1 / 2 : ℝ) ^ (m + 1) < ‖z - a‖ :=
          Nat.find_min hex (by omega)
        exact le_of_not_gt hmin
    exact mem_iUnion.mpr ⟨Nat.find hex, hk_lt, hk_le⟩
  have hvol_ball : ∀ r : ℝ, 0 ≤ r → volume (closedBall a r) = ENNReal.ofReal ((2 * r) ^ 2) := by
    intro r hr
    have heq : closedBall a r = Icc (a.1 - r) (a.1 + r) ×ˢ Icc (a.2 - r) (a.2 + r) := by
      ext ⟨x, y⟩
      simp [mem_closedBall, Prod.dist_eq, Real.dist_eq, abs_le]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    rw [show a.1 + r - (a.1 - r) = 2 * r by ring, show a.2 + r - (a.2 - r) = 2 * r by ring,
      ← ENNReal.ofReal_mul (by linarith), sq]
  have hsing : volume ({a} : Set (ℝ × ℝ)) = 0 := by
    have : ({a} : Set (ℝ × ℝ)) = {a.1} ×ˢ {a.2} := by ext ⟨x, y⟩; simp [Prod.ext_iff]
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  calc ∫⁻ z in Icc (-R') R' ×ˢ Icc (-R') R', ENNReal.ofReal (‖z - a‖⁻¹)
      = ∫⁻ z in (Icc (-R') R' ×ˢ Icc (-R') R') \ {a}, ENNReal.ofReal (‖z - a‖⁻¹) := by
        refine (setLIntegral_congr ?_).symm
        exact (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hsing))
    _ ≤ ∫⁻ z in ⋃ k : ℕ, A k, ENNReal.ofReal (‖z - a‖⁻¹) := lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ z in A k, ENNReal.ofReal (‖z - a‖⁻¹) := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (16 * R' * (1 / 2 : ℝ) ^ k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        set rk := D * (1 / 2 : ℝ) ^ k
        set rk1 := D * (1 / 2 : ℝ) ^ (k + 1)
        have hrk_pos : 0 < rk := by positivity
        have hrk1_pos : 0 < rk1 := by positivity
        have hsub : A k ⊆ closedBall a rk := fun z hz => by
          rw [mem_closedBall, dist_eq_norm]; exact hz.2
        calc ∫⁻ z in A k, ENNReal.ofReal (‖z - a‖⁻¹)
            ≤ ∫⁻ _z in A k, ENNReal.ofReal (rk1⁻¹) :=
              setLIntegral_mono' (measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
                |>.inter (measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const))
                fun z hz => ENNReal.ofReal_le_ofReal (inv_anti₀ hrk1_pos (le_of_lt hz.1))
          _ = ENNReal.ofReal (rk1⁻¹) * volume (A k) := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (rk1⁻¹) * volume (closedBall a rk) :=
              mul_le_mul_right (measure_mono hsub) _
          _ = ENNReal.ofReal (rk1⁻¹ * (2 * rk) ^ 2) := by
              rw [hvol_ball rk (le_of_lt hrk_pos), ← ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (16 * R' * (1 / 2 : ℝ) ^ k) := by
              congr 1; dsimp [rk, rk1, D]; field_simp; ring
    _ = ENNReal.ofReal (∑' k : ℕ, 16 * R' * (1 / 2 : ℝ) ^ k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (16 * R'))]
    _ = ENNReal.ofReal (32 * R') := by
        congr 1; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    _ ≤ ENNReal.ofReal (64 * R') := ENNReal.ofReal_le_ofReal (by linarith)

/-- **Exact 2D Green's / Winding-Area Formula**:
For ANY closed smooth curve `γ : ℝ → ℝ × ℝ` (`γ 1 = γ 0`) contained in `[-R, R]²`,
`∫ z in [-R, R]² , wind γ z = -∫ t in 0..1, (γ t).2 * deriv (fun s => (γ s).1) t`! -/
theorem wind_area_eq {γ : ℝ → ℝ × ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsm : ContDiff ℝ ∞ γ) (hclosed : γ 1 = γ 0)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ R) :
    ∫ z in Icc (-R) R ×ˢ Icc (-R) R, wind γ z =
      -(∫ t in (0 : ℝ)..1, (γ t).2 * deriv (fun s => (γ s).1) t) := by
  have hc1 : Continuous (deriv (fun s => (γ s).1)) :=
    (hsm.fst.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc2 : Continuous (deriv (fun s => (γ s).2)) :=
    (hsm.snd.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2.continuousOn
  set M := max (max M1 M2) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      |deriv (fun s => (γ s).1) t| ≤ M ∧ |deriv (fun s => (γ s).2) t| ≤ M := fun t ht =>
    ⟨le_trans (by simpa [Real.norm_eq_abs] using hM1 t ht) (le_trans (le_max_left _ _) (le_max_left _ _)),
     le_trans (by simpa [Real.norm_eq_abs] using hM2 t ht) (le_trans (le_max_right _ _) (le_max_left _ _))⟩
  -- Compare with (1/2) * ∫₀¹ (q p' - p q') = -∫₀¹ p q' (by 1D FTC on q*p)
  have hIBP : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      ((γ t).1 * deriv (fun s => (γ s).2) t - (γ t).2 * deriv (fun s => (γ s).1) t) =
      -(∫ t in (0 : ℝ)..1, (γ t).2 * deriv (fun s => (γ s).1) t) := by
    have hprod_zero : ∫ t in (0 : ℝ)..1,
        ((γ t).1 * deriv (fun s => (γ s).2) t + (γ t).2 * deriv (fun s => (γ s).1) t) = 0 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => (γ s).1 * (γ s).2)
            ((γ t).1 * deriv (fun s => (γ s).2) t + (γ t).2 * deriv (fun s => (γ s).1) t) t := fun t _ => by
        have h1' := ((hsm.fst.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
        have h2' := ((hsm.snd.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
        exact (h1'.mul h2').congr_deriv (by ring)
      have hint : IntervalIntegrable (fun t => (γ t).1 * deriv (fun s => (γ s).2) t + (γ t).2 * deriv (fun s => (γ s).1) t) volume 0 1 :=
        ((hsm.fst.continuous.mul hc2).add (hsm.snd.continuous.mul hc1)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hclosed, sub_self]
    have hi1 : IntervalIntegrable (fun t => (γ t).1 * deriv (fun s => (γ s).2) t) volume 0 1 :=
      (hsm.fst.continuous.mul hc2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t => (γ t).2 * deriv (fun s => (γ s).1) t) volume 0 1 :=
      (hsm.snd.continuous.mul hc1).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hi1 hi2] at hprod_zero
    rw [intervalIntegral.integral_sub hi1 hi2]
    linarith
  rw [← hIBP]
  -- Show |LHS - RHS| ≤ ε for every ε > 0 by choosing R' ≥ max (4 * R) 1 large enough!
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  set R' := max (max (4 * R) 1) (200 * R^2 * M / (Real.pi * ε) + 1)
  have hR'_4R : max (4 * R) 1 ≤ R' := le_max_left _ _
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hR'_4R)
  have hR'_ge_R : R ≤ R' := by linarith [le_max_left (4 * R) 1]
  let sqR : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  let sqR' : Set (ℝ × ℝ) := Icc (-R') R' ×ˢ Icc (-R') R'
  -- Step 1: ∫_{sqR} wind γ = ∫_{sqR'} wind γ (since wind γ = 0 on sqR' \ sqR!)
  have heq_sq : ∫ z in sqR, wind γ z = ∫ z in sqR', wind γ z := by
    have hsub : sqR ⊆ sqR' := prod_mono (Icc_subset_Icc (by linarith) (by linarith))
      (Icc_subset_Icc (by linarith) (by linarith))
    have hzero : EqOn (wind γ) 0 (sqR' \ sqR) := fun z hz => by
      have hgt : R < ‖z‖ := by
        by_contra hle; push Not at hle
        have h1 : |z.1| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le z) hle
        have h2 : |z.2| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le z) hle
        exact hz.2 ⟨abs_le.mp h1, abs_le.mp h2⟩
      exact wind_eq_zero_of_large hsm hclosed hbd hgt
    have hsd : ∫ z in sqR' \ sqR, wind γ z = 0 := by
      rw [setIntegral_congr_fun ((measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_Icc.prod measurableSet_Icc)) hzero]
      simp
    have hu : sqR' = sqR ∪ (sqR' \ sqR) := (union_diff_cancel hsub).symm
    have hwind_int : IntegrableOn (wind γ) sqR' volume := by
      -- wind γ z is bounded and a.e. strongly measurable
      have : IntegrableOn (fun z => (1 / (2 * Real.pi)) * ∫ t in Ioc (0 : ℝ) 1, angleIntegrand γ z t) sqR' volume := by
        have hF_tmp : Integrable (fun p : (ℝ × ℝ) × ℝ => angleIntegrand γ p.1 p.2)
            ((volume.restrict sqR').prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
          have hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => angleIntegrand γ p.1 p.2)
              ((volume.restrict sqR').prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
            ((((((hsm.fst.continuous.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).mul (hc2.comp continuous_snd)).sub
              (((hsm.snd.continuous.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).mul (hc1.comp continuous_snd))).measurable).div
              (((((hsm.fst.continuous.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).pow 2).add
                (((hsm.snd.continuous.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).pow 2)).measurable)).aestronglyMeasurable
          refine ⟨hm, ?_⟩
          show ∫⁻ p : (ℝ × ℝ) × ℝ, ‖angleIntegrand γ p.1 p.2‖ₑ
              ∂((volume.restrict sqR').prod (volume.restrict (Ioc (0 : ℝ) 1))) < ⊤
          rw [lintegral_prod_symm _ hm.enorm]
          calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in sqR', ‖angleIntegrand γ z t‖ₑ
              ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * M * (64 * R')) := by
                refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
                have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
                have hga : γ t ∈ sqR' :=
                  ⟨abs_le.mp (le_trans (le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (γ t)) (hbd t ht')) hR'_ge_R),
                   abs_le.mp (le_trans (le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le (γ t)) (hbd t ht')) hR'_ge_R)⟩
                calc ∫⁻ z in sqR', ‖angleIntegrand γ z t‖ₑ
                    = ∫⁻ z in sqR', ENNReal.ofReal ‖angleIntegrand γ z t‖ :=
                      lintegral_congr fun z => (ofReal_norm_eq_enorm _).symm
                  _ ≤ ∫⁻ z in sqR', ENNReal.ofReal (2 * M) * ENNReal.ofReal (‖z - γ t‖⁻¹) := by
                      refine lintegral_mono fun z => ?_
                      rw [← ENNReal.ofReal_mul (by positivity)]
                      refine ENNReal.ofReal_le_ofReal ?_
                      by_cases hze : z = γ t
                      · subst hze; simp [angleIntegrand]
                      · have hpos : 0 < ‖z - γ t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hze)
                        have hsq : ‖z - γ t‖ ^ 2 ≤ ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2 := by
                          have : ‖z - γ t‖ ≤ max |(γ t).1 - z.1| |(γ t).2 - z.2| := by
                            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; simp [abs_sub_comm]
                          rcases le_max_iff.mp this with h1 | h2
                          · nlinarith [sq_abs ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)]
                          · nlinarith [sq_abs ((γ t).2 - z.2), sq_nonneg ((γ t).1 - z.1)]
                        have h1 : |(γ t).1 - z.1| ≤ ‖z - γ t‖ := by
                          rw [abs_sub_comm]; simpa [Real.norm_eq_abs] using norm_fst_le (z - γ t)
                        have h2 : |(γ t).2 - z.2| ≤ ‖z - γ t‖ := by
                          rw [abs_sub_comm]; simpa [Real.norm_eq_abs] using norm_snd_le (z - γ t)
                        have hnum : |((γ t).1 - z.1) * deriv (fun s => (γ s).2) t - ((γ t).2 - z.2) * deriv (fun s => (γ s).1) t| ≤
                            2 * M * ‖z - γ t‖ := by
                          calc _ ≤ |(γ t).1 - z.1| * |deriv (fun s => (γ s).2) t| + |(γ t).2 - z.2| * |deriv (fun s => (γ s).1) t| := by
                                rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
                            _ ≤ ‖z - γ t‖ * M + ‖z - γ t‖ * M :=
                                add_le_add (mul_le_mul h1 (hM_bd t ht').2 (abs_nonneg _) (norm_nonneg _))
                                           (mul_le_mul h2 (hM_bd t ht').1 (abs_nonneg _) (norm_nonneg _))
                            _ = 2 * M * ‖z - γ t‖ := by ring
                        dsimp [angleIntegrand]; rw [abs_div, abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hpos) hsq)]
                        calc _ ≤ 2 * M * ‖z - γ t‖ / ‖z - γ t‖ ^ 2 :=
                              div_le_div₀ (by positivity) hnum (sq_pos_of_pos hpos) hsq
                          _ = 2 * M * ‖z - γ t‖⁻¹ := by field_simp [ne_of_gt hpos]
                  _ = ENNReal.ofReal (2 * M) * ∫⁻ z in sqR', ENNReal.ofReal (‖z - γ t‖⁻¹) :=
                      lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).norm.measurable.inv))
                  _ ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal (64 * R') :=
                      mul_le_mul_right (lintegral_inv_norm_le_rect hR'_pos hga) _
                  _ = ENNReal.ofReal (2 * M * (64 * R')) := (ENNReal.ofReal_mul (by positivity)).symm
            _ = ENNReal.ofReal (2 * M * (64 * R')) * volume (Ioc (0 : ℝ) 1) := setLIntegral_const _ _
            _ < ⊤ := by simp [Real.volume_Ioc]
        exact (hF_tmp.integral_prod_left).const_mul (1 / (2 * Real.pi))
      have heq_w : wind γ = fun z => (1 / (2 * Real.pi)) * ∫ t in Ioc (0 : ℝ) 1, angleIntegrand γ z t :=
        funext fun z => by simp [wind, intervalIntegral.integral_of_le zero_le_one]
      rwa [heq_w]
    conv_rhs => rw [hu, setIntegral_union disjoint_sdiff_self_right
      ((measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_Icc.prod measurableSet_Icc))
      (hwind_int.mono_set hsub) (hwind_int.mono_set diff_subset), hsd, add_zero]
  rw [heq_sq]
  -- Step 2: Swap integrals on sqR' × Ioc 0 1 by Fubini!
  let F : ℝ × ℝ → ℝ → ℝ := fun z t => angleIntegrand γ z t
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict sqR').prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict sqR').prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      have hc_num : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          ((γ p.2).1 - p.1.1) * deriv (fun s => (γ s).2) p.2 - ((γ p.2).2 - p.1.2) * deriv (fun s => (γ s).1) p.2) :=
        (((hsm.fst.continuous.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).mul (hc2.comp continuous_snd)).sub
        (((hsm.snd.continuous.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).mul (hc1.comp continuous_snd))
      have hc_den : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          ((γ p.2).1 - p.1.1) ^ 2 + ((γ p.2).2 - p.1.2) ^ 2) :=
        (((hsm.fst.continuous.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).pow 2).add
        (((hsm.snd.continuous.comp continuous_snd).sub (continuous_snd.comp continuous_fst)).pow 2)
      exact (hc_num.measurable.div hc_den.measurable).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    change ∫⁻ p, ‖Function.uncurry F p‖ₑ ∂((volume.restrict sqR').prod (volume.restrict (Ioc (0 : ℝ) 1))) < ⊤
    rw [lintegral_prod_symm _ hmeas.enorm]
    have hbd_t : ∀ t ∈ Ioc (0 : ℝ) 1,
        ∫⁻ z in sqR', ENNReal.ofReal ‖F z t‖ ≤ ENNReal.ofReal (2 * M * (64 * R')) := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
      have hga : γ t ∈ sqR' := by
        have h1 : |(γ t).1| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (γ t)) (hbd t ht')
        have h2 : |(γ t).2| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le (γ t)) (hbd t ht')
        exact ⟨abs_le.mp (by linarith), abs_le.mp (by linarith)⟩
      calc ∫⁻ z in sqR', ENNReal.ofReal ‖F z t‖
          ≤ ∫⁻ z in sqR', ENNReal.ofReal (2 * M) * ENNReal.ofReal (‖z - γ t‖⁻¹) := by
            refine lintegral_mono fun z => ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            by_cases hze : z = γ t
            · subst hze; simp [F, angleIntegrand]
            · have hpos : 0 < ‖z - γ t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hze)
              have hsq : ‖z - γ t‖ ^ 2 ≤ ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2 := by
                have : ‖z - γ t‖ ≤ max |(γ t).1 - z.1| |(γ t).2 - z.2| := by
                  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; simp [abs_sub_comm]
                rcases le_max_iff.mp this with h1 | h2
                · nlinarith [sq_abs ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)]
                · nlinarith [sq_abs ((γ t).2 - z.2), sq_nonneg ((γ t).1 - z.1)]
              have hnum : |((γ t).1 - z.1) * deriv (fun s => (γ s).2) t - ((γ t).2 - z.2) * deriv (fun s => (γ s).1) t| ≤
                  2 * M * ‖z - γ t‖ := by
                have h1 : |(γ t).1 - z.1| ≤ ‖z - γ t‖ := by
                  rw [abs_sub_comm]; simpa [Real.norm_eq_abs] using norm_fst_le (z - γ t)
                have h2 : |(γ t).2 - z.2| ≤ ‖z - γ t‖ := by
                  rw [abs_sub_comm]; simpa [Real.norm_eq_abs] using norm_snd_le (z - γ t)
                calc _ ≤ |(γ t).1 - z.1| * |deriv (fun s => (γ s).2) t| + |(γ t).2 - z.2| * |deriv (fun s => (γ s).1) t| := by
                      rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
                  _ ≤ ‖z - γ t‖ * M + ‖z - γ t‖ * M :=
                      add_le_add (mul_le_mul h1 (hM_bd t ht').2 (abs_nonneg _) (norm_nonneg _))
                                 (mul_le_mul h2 (hM_bd t ht').1 (abs_nonneg _) (norm_nonneg _))
                  _ = 2 * M * ‖z - γ t‖ := by ring
              dsimp [F, angleIntegrand]; rw [abs_div, abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hpos) hsq)]
              calc |((γ t).1 - z.1) * deriv (fun s => (γ s).2) t - ((γ t).2 - z.2) * deriv (fun s => (γ s).1) t| /
                    (((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2)
                  ≤ 2 * M * ‖z - γ t‖ / ‖z - γ t‖ ^ 2 :=
                    div_le_div₀ (by positivity) hnum (sq_pos_of_pos hpos) hsq
                _ = 2 * M * ‖z - γ t‖⁻¹ := by field_simp [ne_of_gt hpos]
        _ = ENNReal.ofReal (2 * M) * ∫⁻ z in sqR', ENNReal.ofReal (‖z - γ t‖⁻¹) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((continuous_id.sub continuous_const).norm.measurable.inv))
        _ ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal (64 * R') :=
            mul_le_mul_right (lintegral_inv_norm_le_rect hR'_pos hga) _
        _ = ENNReal.ofReal (2 * M * (64 * R')) := (ENNReal.ofReal_mul (by positivity)).symm
    calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in sqR', ‖F z t‖ₑ
        = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in sqR', ENNReal.ofReal ‖F z t‖ := by
          refine lintegral_congr fun t => lintegral_congr fun z => ofReal_norm_eq_enorm (F z t) |>.symm
      _ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * M * (64 * R')) :=
          setLIntegral_mono' measurableSet_Ioc hbd_t
      _ = ENNReal.ofReal (2 * M * (64 * R')) * volume (Ioc (0 : ℝ) 1) := setLIntegral_const _ _
      _ < ⊤ := by simp [Real.volume_Ioc]
  have hswap : ∫ z in sqR', wind γ z =
      (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..1, ∫ z in sqR', F z t := by
    have h1 : ∫ z in sqR', wind γ z = (1 / (2 * Real.pi)) * ∫ z in sqR', ∫ t in Ioc (0 : ℝ) 1, F z t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z _ => ?_
      simp [wind, intervalIntegral.integral_of_le zero_le_one, F]
    rw [h1, integral_integral_swap hF_int, intervalIntegral.integral_of_le zero_le_one]
  rw [hswap]
  -- Step 3: Bound |∫ z in sqR', F z t - π * (q p' - p q')| ≤ 200 * R^2 * M / R' for every t ∈ [0, 1]!
  have hinner_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      |(∫ z in sqR', F z t) - Real.pi * ((γ t).1 * deriv (fun s => (γ s).2) t -
        (γ t).2 * deriv (fun s => (γ s).1) t)| ≤ 200 * R^2 * M / R' := by
    intro t ht
    set q := (γ t).1; set p := (γ t).2
    set q' := deriv (fun s => (γ s).1) t; set p' := deriv (fun s => (γ s).2) t
    have hq_bd : |q| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (γ t)) (hbd t ht)
    have hp_bd : |p| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le (γ t)) (hbd t ht)
    have hga : (q, p) ∈ sqR' := ⟨abs_le.mp (by linarith), abs_le.mp (by linarith)⟩
    let K1 : ℝ × ℝ → ℝ := fun z => (q - z.1) / ((q - z.1)^2 + (p - z.2)^2)
    let K2 : ℝ × ℝ → ℝ := fun z => (p - z.2) / ((q - z.1)^2 + (p - z.2)^2)
    have hK_int : IntegrableOn K1 sqR' volume ∧ IntegrableOn K2 sqR' volume := by
      have hdom : IntegrableOn (fun z : ℝ × ℝ => ‖z - (q, p)‖⁻¹) sqR' volume := by
        refine ⟨(continuous_id.sub continuous_const).norm.measurable.inv.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => inv_nonneg.mpr (norm_nonneg _))]
        exact lt_of_le_of_lt (lintegral_inv_norm_le_rect hR'_pos hga) ENNReal.ofReal_lt_top
      have hle_dom : ∀ (f : ℝ × ℝ → ℝ) (hf : Measurable f),
          (∀ z : ℝ × ℝ, ‖f z‖ ≤ ‖z - (q, p)‖⁻¹) → IntegrableOn f sqR' volume :=
        fun f hf hbd' => hdom.mono' hf.aestronglyMeasurable (ae_of_all _ hbd')
      constructor
      · refine hle_dom K1 (((continuous_const.sub continuous_fst).measurable).div
          (((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2)).measurable) fun z => ?_
        by_cases hze : z = (q, p)
        · subst hze; simp [K1]
        · have hpos : 0 < ‖z - (q, p)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hze)
          have hsq : ‖z - (q, p)‖ ^ 2 ≤ (q - z.1)^2 + (p - z.2)^2 := by
            have : ‖z - (q, p)‖ ≤ max |q - z.1| |p - z.2| := by
              rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; simp [abs_sub_comm]
            rcases le_max_iff.mp this with h1 | h2
            · nlinarith [sq_abs (q - z.1), sq_nonneg (p - z.2)]
            · nlinarith [sq_abs (p - z.2), sq_nonneg (q - z.1)]
          have h1 : |q - z.1| ≤ ‖z - (q, p)‖ := by
            rw [abs_sub_comm]; simpa [Real.norm_eq_abs] using norm_fst_le (z - (q, p))
          dsimp [K1]; rw [abs_div, abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hpos) hsq)]
          calc |q - z.1| / ((q - z.1)^2 + (p - z.2)^2)
              ≤ ‖z - (q, p)‖ / ‖z - (q, p)‖ ^ 2 := div_le_div₀ (by positivity) h1 (sq_pos_of_pos hpos) hsq
            _ = ‖z - (q, p)‖⁻¹ := by field_simp [ne_of_gt hpos]
      · refine hle_dom K2 (((continuous_const.sub continuous_snd).measurable).div
          (((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2)).measurable) fun z => ?_
        by_cases hze : z = (q, p)
        · subst hze; simp [K2]
        · have hpos : 0 < ‖z - (q, p)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hze)
          have hsq : ‖z - (q, p)‖ ^ 2 ≤ (q - z.1)^2 + (p - z.2)^2 := by
            have : ‖z - (q, p)‖ ≤ max |q - z.1| |p - z.2| := by
              rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; simp [abs_sub_comm]
            rcases le_max_iff.mp this with h1 | h2
            · nlinarith [sq_abs (q - z.1), sq_nonneg (p - z.2)]
            · nlinarith [sq_abs (p - z.2), sq_nonneg (q - z.1)]
          have h1 : |p - z.2| ≤ ‖z - (q, p)‖ := by
            rw [abs_sub_comm]; simpa [Real.norm_eq_abs] using norm_snd_le (z - (q, p))
          dsimp [K2]; rw [abs_div, abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hpos) hsq)]
          calc |p - z.2| / ((q - z.1)^2 + (p - z.2)^2)
              ≤ ‖z - (q, p)‖ / ‖z - (q, p)‖ ^ 2 := div_le_div₀ (by positivity) h1 (sq_pos_of_pos hpos) hsq
            _ = ‖z - (q, p)‖⁻¹ := by field_simp [ne_of_gt hpos]
    have hsplit : ∫ z in sqR', F z t = p' * (∫ z in sqR', K1 z) - q' * (∫ z in sqR', K2 z) := by
      have heq : (fun z => F z t) = fun z => p' * K1 z - q' * K2 z := funext fun z => by
        dsimp [F, angleIntegrand, K1, K2]; ring
      rw [heq, integral_sub (hK_int.1.const_mul p') (hK_int.2.const_mul q'),
        integral_const_mul, integral_const_mul]
    -- Compute ∫_{sqR'} K1 by Fubini + 1D FTC in x (for y ≠ p)!
    have hI1_eq : ∫ z in sqR', K1 z = (1 / 2 : ℝ) * ∫ y in (-R')..R',
        Real.log (((q + R')^2 + (p - y)^2) / ((q - R')^2 + (p - y)^2)) := by
      have hfub : ∫ z in sqR', K1 z = ∫ y in Icc (-R') R', ∫ x in Icc (-R') R', K1 (x, y) := by
        have hI : Integrable K1 ((volume.restrict (Icc (-R') R')).prod (volume.restrict (Icc (-R') R'))) := by
          rw [Measure.prod_restrict]; exact hK_int.1
        change ∫ z, K1 z ∂(volume.restrict sqR') = _
        rw [show sqR' = Icc (-R') R' ×ˢ Icc (-R') R' from rfl, Measure.volume_eq_prod,
          ← Measure.prod_restrict]
        exact MeasureTheory.integral_prod_symm K1 hI
      rw [hfub, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hae_p : ∀ᵐ y : ℝ, y ≠ p := by
        rw [ae_iff]; simp
      filter_upwards [hae_p] with y hyp
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hpos_d : ∀ x : ℝ, 0 < (q - x)^2 + (p - y)^2 := fun x => by
        have : p - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyp); positivity
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := -R') (b := R')
        (f := fun x : ℝ => -(1 / 2 : ℝ) * Real.log ((q - x)^2 + (p - y)^2))
        (f' := fun x : ℝ => (q - x) / ((q - x)^2 + (p - y)^2))
        (fun x _ => by
          have h1 : HasDerivAt (fun u : ℝ => (q - u)^2 + (p - y)^2) (-2 * (q - x)) x := by
            have hsub := (hasDerivAt_id x).const_sub q
            have hsq : HasDerivAt (fun u : ℝ => (q - u)^2) (-2 * (q - x)) x := by
              have hm : HasDerivAt (fun u : ℝ => (q - u) * (q - u)) ((-1) * (q - x) + (q - x) * (-1)) x :=
                hsub.mul hsub
              exact (hm.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun u => by ring)
            exact hsq.add_const ((p - y)^2)
          exact ((h1.log (ne_of_gt (hpos_d x))).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring))
        (((continuous_const.sub continuous_id).div
          (((continuous_const.sub continuous_id).pow 2).add continuous_const)
          (fun x => ne_of_gt (hpos_d x))).intervalIntegrable (-R') R')
      intro _
      dsimp [K1]; rw [hftc, show -(1 / 2 : ℝ) * Real.log ((q - R')^2 + (p - y)^2) -
          -(1 / 2 : ℝ) * Real.log ((q - -R')^2 + (p - y)^2) =
          (1 / 2 : ℝ) * (Real.log ((q - -R')^2 + (p - y)^2) - Real.log ((q - R')^2 + (p - y)^2)) by ring,
        ← Real.log_div (ne_of_gt (hpos_d (-R'))) (ne_of_gt (hpos_d R'))]
      congr 2; ring
    have hI2_eq : ∫ z in sqR', K2 z = (1 / 2 : ℝ) * ∫ x in (-R')..R',
        Real.log (((p + R')^2 + (q - x)^2) / ((p - R')^2 + (q - x)^2)) := by
      have hfub : ∫ z in sqR', K2 z = ∫ x in Icc (-R') R', ∫ y in Icc (-R') R', K2 (x, y) := by
        have hI : Integrable K2 ((volume.restrict (Icc (-R') R')).prod (volume.restrict (Icc (-R') R'))) := by
          rw [Measure.prod_restrict]; exact hK_int.2
        change ∫ z, K2 z ∂(volume.restrict sqR') = _
        rw [show sqR' = Icc (-R') R' ×ˢ Icc (-R') R' from rfl, Measure.volume_eq_prod,
          ← Measure.prod_restrict]
        exact MeasureTheory.integral_prod K2 hI
      rw [hfub, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hae_q : ∀ᵐ x : ℝ, x ≠ q := by
        rw [ae_iff]; simp
      filter_upwards [hae_q] with x hxq
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hpos_d : ∀ y : ℝ, 0 < (q - x)^2 + (p - y)^2 := fun y => by
        have : q - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxq); positivity
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := -R') (b := R')
        (f := fun y : ℝ => -(1 / 2 : ℝ) * Real.log ((q - x)^2 + (p - y)^2))
        (f' := fun y : ℝ => (p - y) / ((q - x)^2 + (p - y)^2))
        (fun y _ => by
          have h1 : HasDerivAt (fun u : ℝ => (q - x)^2 + (p - u)^2) (-2 * (p - y)) y := by
            have hsub := (hasDerivAt_id y).const_sub p
            have hsq : HasDerivAt (fun u : ℝ => (p - u)^2) (-2 * (p - y)) y := by
              have hm : HasDerivAt (fun u : ℝ => (p - u) * (p - u)) ((-1) * (p - y) + (p - y) * (-1)) y :=
                hsub.mul hsub
              exact (hm.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun u => by ring)
            exact hsq.const_add ((q - x)^2)
          exact ((h1.log (ne_of_gt (hpos_d y))).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring))
        (((continuous_const.sub continuous_id).div
          (continuous_const.add ((continuous_const.sub continuous_id).pow 2))
          (fun y => ne_of_gt (hpos_d y))).intervalIntegrable (-R') R')
      intro _
      dsimp [K2]; rw [hftc, show -(1 / 2 : ℝ) * Real.log ((q - x)^2 + (p - R')^2) -
          -(1 / 2 : ℝ) * Real.log ((q - x)^2 + (p - -R')^2) =
          (1 / 2 : ℝ) * (Real.log ((q - x)^2 + (p - -R')^2) - Real.log ((q - x)^2 + (p - R')^2)) by ring,
        ← Real.log_div (ne_of_gt (hpos_d (-R'))) (ne_of_gt (hpos_d R'))]
      congr 2; ring
    have hb1 := kernel_rect_approx hR hR'_4R hq_bd hp_bd
    have hb2 := kernel_rect_approx hR hR'_4R hp_bd hq_bd
    rw [hsplit]
    rw [show (∫ z in sqR', K1 z) = _ from hI1_eq, show (∫ z in sqR', K2 z) = _ from hI2_eq]
    calc |p' * ((1 / 2 : ℝ) * (∫ y in (-R')..R', Real.log (((q + R')^2 + (p - y)^2) / ((q - R')^2 + (p - y)^2)))) -
            q' * ((1 / 2 : ℝ) * (∫ x in (-R')..R', Real.log (((p + R')^2 + (q - x)^2) / ((p - R')^2 + (q - x)^2)))) -
            Real.pi * (q * p' - p * q')|
        = |p' * ((1 / 2 : ℝ) * (∫ y in (-R')..R', Real.log (((q + R')^2 + (p - y)^2) / ((q - R')^2 + (p - y)^2))) - Real.pi * q) -
            q' * ((1 / 2 : ℝ) * (∫ x in (-R')..R', Real.log (((p + R')^2 + (q - x)^2) / ((p - R')^2 + (q - x)^2))) - Real.pi * p)| := by congr 1; ring
      _ ≤ |p'| * |(1 / 2 : ℝ) * (∫ y in (-R')..R', Real.log (((q + R')^2 + (p - y)^2) / ((q - R')^2 + (p - y)^2))) - Real.pi * q| +
          |q'| * |(1 / 2 : ℝ) * (∫ x in (-R')..R', Real.log (((p + R')^2 + (q - x)^2) / ((p - R')^2 + (q - x)^2))) - Real.pi * p| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ M * (100 * R^2 / R') + M * (100 * R^2 / R') :=
          add_le_add (mul_le_mul (hM_bd t ht).2 hb1 (abs_nonneg _) hM_nn)
                     (mul_le_mul (hM_bd t ht).1 hb2 (abs_nonneg _) hM_nn)
      _ = 200 * R^2 * M / R' := by ring
  -- Step 4: Integrate bound over t ∈ [0, 1] and divide by 2π!
  have hdiff_eq : (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..1, ∫ z in sqR', F z t) -
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ((γ t).1 * deriv (fun s => (γ s).2) t -
        (γ t).2 * deriv (fun s => (γ s).1) t)) =
      (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..1,
        ((∫ z in sqR', F z t) - Real.pi * ((γ t).1 * deriv (fun s => (γ s).2) t -
          (γ t).2 * deriv (fun s => (γ s).1) t)) := by
    have hI_F : IntervalIntegrable (fun t => ∫ z in sqR', F z t) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hF_int.integral_prod_right
    have hI_A : IntervalIntegrable (fun t => Real.pi * ((γ t).1 * deriv (fun s => (γ s).2) t -
        (γ t).2 * deriv (fun s => (γ s).1) t)) volume 0 1 :=
      (continuous_const.mul ((hsm.fst.continuous.mul hc2).sub (hsm.snd.continuous.mul hc1))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hI_F hI_A, mul_sub, intervalIntegral.integral_const_mul]
    field_simp [Real.pi_ne_zero]
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hres := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => (∫ z in sqR', F z t) - Real.pi * ((γ t).1 * deriv (fun s => (γ s).2) t -
      (γ t).2 * deriv (fun s => (γ s).1) t))
    (a := (0 : ℝ)) (b := 1)
    (fun t ht => by
      have ht' : t ∈ Ioc (0 : ℝ) 1 := by rwa [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      rw [Real.norm_eq_abs]; exact hinner_bd t ⟨le_of_lt ht'.1, ht'.2⟩)
  rw [Real.norm_eq_abs, show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hres
  calc (1 / (2 * Real.pi)) * |∫ t in (0 : ℝ)..1,
          ((∫ z in sqR', F z t) - Real.pi * ((γ t).1 * deriv (fun s => (γ s).2) t -
            (γ t).2 * deriv (fun s => (γ s).1) t))|
      ≤ (1 / (2 * Real.pi)) * (200 * R^2 * M / R') := mul_le_mul_of_nonneg_left hres (by positivity)
    _ = 100 * R^2 * M / (Real.pi * R') := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ ε := by
        have hbig : 200 * R^2 * M / (Real.pi * ε) < R' := by
          linarith [le_max_right (max (4 * R) 1) (200 * R^2 * M / (Real.pi * ε) + 1)]
        have hpiε : 0 < Real.pi * ε := by positivity
        rw [div_le_iff₀ (by positivity : 0 < Real.pi * R')]
        have := (div_lt_iff₀ hpiε).mp hbig
        nlinarith [sq_nonneg R, Real.pi_pos]

/-- For a smooth curve `γ` with `γ 1 = γ 0 + (w, 0)` (`w ≠ 0`), the improper integral
`windInf γ z = (1 / (2π)) * ∫ t : ℝ, angleIntegrand γ z t` satisfies `exp(2π i * windInf) = -1`,
i.e., `windInf γ z = k + 1/2` for some `k : ℤ`. -/
noncomputable def windInf (γ : ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ, angleIntegrand γ z t

/-! ### Tubular Neighborhood, 2-Component Separation, Local Jump, `w = ±1` -/

/-- Left-pointing smooth normal vector `(-p', q')` of `γ(t) = (q(t), p(t))`. -/
noncomputable def normVec (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (-(deriv (fun s => (γ s).2) t), deriv (fun s => (γ s).1) t)

/-- Normal tubular map `Φ(t, s) = γ(t) + s • normVec γ t`. -/
noncomputable def tubMap (γ : ℝ → ℝ × ℝ) (ts : ℝ × ℝ) : ℝ × ℝ :=
  γ ts.1 + ts.2 • normVec γ ts.1

lemma tubMap_contDiff {γ : ℝ → ℝ × ℝ} (hsm : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (tubMap γ) := by
  have hd1 : ContDiff ℝ ∞ (deriv (fun s => (γ s).1)) :=
    (hsm.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd2 : ContDiff ℝ ∞ (deriv (fun s => (γ s).2)) :=
    (hsm.snd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hn : ContDiff ℝ ∞ (normVec γ) := hd2.neg.prodMk hd1
  exact (hsm.comp contDiff_fst).add (contDiff_snd.smul (hn.comp contDiff_fst))

lemma tubMap_periodic_int {γ : ℝ → ℝ × ℝ} {w : ℝ}
    (hper : ∀ t : ℝ, γ (t + 1) = γ t + (w, 0)) (t s : ℝ) (k : ℤ) :
    tubMap γ (t + k, s) = tubMap γ (t, s) + (k * w, 0) := by
  have hpi : ∀ u : ℝ, ∀ m : ℤ, γ (u + m) = γ u + (m * w, 0) := fun u m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ r ih =>
      rw [show u + ↑(r + 1 : ℤ) = (u + ↑(r : ℤ)) + 1 by push_cast; ring, hper, ih]
      exact Prod.ext (by dsimp; push_cast; ring) (by simp)
    | pred r ih =>
      have hp := hper (u + ↑(-(r : ℤ) - 1))
      rw [show u + ↑(-(r : ℤ) - 1) + 1 = u + ↑(-(r : ℤ)) by push_cast; ring] at hp
      have heq := hp.symm.trans ih
      exact Prod.ext (by have := congrArg Prod.fst heq; dsimp at this ⊢; push_cast at this ⊢; linarith)
        (by have := congrArg Prod.snd heq; simpa using this)
  have hsh1 : (fun u => (γ (u + k)).1) = fun u => (γ u).1 + k * w := funext fun u => by rw [hpi]; rfl
  have hsh2 : (fun u => (γ (u + k)).2) = fun u => (γ u).2 := funext fun u => by rw [hpi]; simp
  have hd1 : deriv (fun u => (γ u).1) (t + k) = deriv (fun u => (γ u).1) t := by
    have := congrArg (fun f => deriv f t) hsh1
    rw [show deriv (fun u => (γ (u + (k : ℝ))).1) t = deriv (fun u => (γ u).1) (t + k) from
      deriv_comp_add_const (f := fun u => (γ u).1) (k : ℝ) t, deriv_add_const] at this
    exact this
  have hd2 : deriv (fun u => (γ u).2) (t + k) = deriv (fun u => (γ u).2) t := by
    have := congrArg (fun f => deriv f t) hsh2
    rw [show deriv (fun u => (γ (u + (k : ℝ))).2) t = deriv (fun u => (γ u).2) (t + k) from
      deriv_comp_add_const (f := fun u => (γ u).2) (k : ℝ) t] at this
    exact this
  unfold tubMap normVec
  rw [hpi, hd1, hd2]
  exact Prod.ext (by ring) (by ring)

/-- Every smooth embedded `1`-periodic curve (closed `w = 0` or cylinder `w ≠ 0`) admits a
uniform open tubular neighborhood `tubMap γ` on `ℝ × (-δ, δ)` injective modulo `ℤ`! -/
theorem exists_tubular_nbhd {γ : ℝ → ℝ × ℝ} {w : ℝ}
    (hsm : ContDiff ℝ ∞ γ)
    (hper : ∀ t : ℝ, γ (t + 1) = γ t + (w, 0))
    (hinj : ∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ → ∃ k : ℤ, t₁ = t₂ + k)
    (himm : ∀ t : ℝ, deriv (fun s => (γ s).1) t ≠ 0 ∨ deriv (fun s => (γ s).2) t ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t s : ℝ, |s| < δ → IsOpen (tubMap γ '' (Ioo (t - δ) (t + δ) ×ˢ Ioo (-δ) δ))) ∧
      IsOpen (tubMap γ '' (univ ×ˢ Ioo (0 : ℝ) δ)) ∧
      IsOpen (tubMap γ '' (univ ×ˢ Ioo (-δ) (0 : ℝ))) ∧
      (∀ t₁ t₂ s₁ s₂ : ℝ, |s₁| < δ → |s₂| < δ →
        tubMap γ (t₁, s₁) = tubMap γ (t₂, s₂) → (∃ k : ℤ, t₁ = t₂ + k) ∧ s₁ = s₂) := by
  have hΦ := tubMap_contDiff hsm
  have hpi : ∀ u : ℝ, ∀ m : ℤ, γ (u + m) = γ u + (m * w, 0) := fun u m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ r ih =>
      rw [show u + ↑(r + 1 : ℤ) = (u + ↑(r : ℤ)) + 1 by push_cast; ring, hper, ih]
      exact Prod.ext (by dsimp; push_cast; ring) (by simp)
    | pred r ih =>
      have hp := hper (u + ↑(-(r : ℤ) - 1))
      rw [show u + ↑(-(r : ℤ) - 1) + 1 = u + ↑(-(r : ℤ)) by push_cast; ring] at hp
      have heq := hp.symm.trans ih
      exact Prod.ext (by have := congrArg Prod.fst heq; dsimp at this ⊢; push_cast at this ⊢; linarith)
        (by have := congrArg Prod.snd heq; simpa using this)
  -- Helper: fderiv of tubMap at (t, 0) is an invertible linear map (det = ‖γ'(t)‖² > 0)!
  have hinv_at : ∀ t : ℝ, ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      e.toContinuousLinearMap = fderiv ℝ (tubMap γ) (t, 0) := by
    intro t
    set q' := deriv (fun s => (γ s).1) t
    set p' := deriv (fun s => (γ s).2) t
    have hD_pos : 0 < q' ^ 2 + p' ^ 2 := by
      rcases himm t with h1 | h2
      · positivity
      · positivity
    let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun v => (v.1 * q' - v.2 * p', v.1 * p' + v.2 * q')
        map_add' := fun u v => Prod.ext (by dsimp; ring) (by dsimp; ring)
        map_smul' := fun c u => Prod.ext (by dsimp; ring) (by dsimp; ring) }
    let Linv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun v => ((v.1 * q' + v.2 * p') / (q' ^ 2 + p' ^ 2),
                           (v.2 * q' - v.1 * p') / (q' ^ 2 + p' ^ 2))
        map_add' := fun u v => Prod.ext (by dsimp; field_simp; ring) (by dsimp; field_simp; ring)
        map_smul' := fun c u => Prod.ext (by dsimp; field_simp) (by dsimp; field_simp) }
    let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (LinearEquiv.ofLinearMap L Linv
        (LinearMap.ext fun ⟨x, y⟩ => Prod.ext (by dsimp [L, Linv]; field_simp [ne_of_gt hD_pos]; ring)
          (by dsimp [L, Linv]; field_simp [ne_of_gt hD_pos]; ring))
        (LinearMap.ext fun ⟨x, y⟩ => Prod.ext (by dsimp [L, Linv]; field_simp [ne_of_gt hD_pos]; ring)
          (by dsimp [L, Linv]; field_simp [ne_of_gt hD_pos]; ring))).toContinuousLinearEquiv
    refine ⟨e, ?_⟩
    have hdγ1 : HasDerivAt (fun s => (γ s).1) q' t :=
      ((hsm.fst.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    have hdγ2 : HasDerivAt (fun s => (γ s).2) p' t :=
      ((hsm.snd.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
    have hdn_diff : DifferentiableAt ℝ (normVec γ) t := by
      have hd1 : ContDiff ℝ ∞ (deriv (fun s => (γ s).1)) :=
        (hsm.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hd2 : ContDiff ℝ ∞ (deriv (fun s => (γ s).2)) :=
        (hsm.snd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact ((hd2.neg.prodMk hd1).differentiable (by simp)).differentiableAt
    have hfd : HasFDerivAt (tubMap γ) e.toContinuousLinearMap (t, 0) := by
      have h1 : HasFDerivAt (fun ts : ℝ × ℝ => γ ts.1)
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (q', p')).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (t, 0) := by
        have hγd : HasFDerivAt γ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (q', p')) t := by
          have := (hdγ1.prodMk hdγ2).hasFDerivAt
          exact this.congr_fderiv (by ext r <;> simp)
        exact hγd.comp (t, 0) hasFDerivAt_fst
      have h2 : HasFDerivAt (fun ts : ℝ × ℝ => ts.2 • normVec γ ts.1)
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (normVec γ t)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, 0) := by
        have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, (0 : ℝ)))).smul
          (hdn_diff.hasFDerivAt.comp (t, 0) hasFDerivAt_fst)
        exact h.congr_fderiv (by ext ⟨v1, v2⟩ <;> simp [normVec])
      exact (h1.add h2).congr_fderiv (by ext ⟨v1, v2⟩ <;> simp [e, L, normVec] <;> ring)
    exact hfd.fderiv.symm
  -- Around each t₀ ∈ [0, 1], IFT gives a radius r(t₀) > 0 where tubMap is an open embedding!
  have hloc : ∀ t₀ : ℝ, ∃ r : ℝ, 0 < r ∧
      InjOn (tubMap γ) (ball (t₀, 0) r) ∧
      ∀ U : Set (ℝ × ℝ), IsOpen U → U ⊆ ball (t₀, 0) r → IsOpen (tubMap γ '' U) := by
    intro t₀
    obtain ⟨e, he⟩ := hinv_at t₀
    have hsfd : HasStrictFDerivAt (tubMap γ) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t₀, 0) := by
      rw [he]; exact (hΦ.contDiffAt).hasStrictFDerivAt (by simp)
    let φ := hsfd.toOpenPartialHomeomorph (tubMap γ)
    have hmem : (t₀, (0 : ℝ)) ∈ φ.source := hsfd.mem_toOpenPartialHomeomorph_source
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp φ.open_source (t₀, 0) hmem
    refine ⟨r, hr_pos, φ.injOn.mono hr_sub, fun U hUo hUsub => ?_⟩
    have h := φ.isOpen_image_of_subset_source hUo (hUsub.trans hr_sub)
    simpa [φ, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using h
  -- Extract uniform radius r₀ > 0 on [0, 1] by compactness!
  choose rL hrL_pos hrL_inj hrL_open using hloc
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t₀ : ℝ => Ioo (t₀ - rL t₀ / 2) (t₀ + rL t₀ / 2))
    (fun _ => isOpen_Ioo)
    (fun t _ => mem_iUnion.mpr ⟨t, by linarith [hrL_pos t], by linarith [hrL_pos t]⟩)
  have hF_ne : F.Nonempty := by
    rcases mem_iUnion₂.mp (hF_cov ⟨le_rfl, zero_le_one⟩) with ⟨t₀, ht₀, _⟩; exact ⟨t₀, ht₀⟩
  set r₀ := F.inf' hF_ne (fun t₀ => rL t₀ / 2)
  have hr₀_pos : 0 < r₀ := by
    obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_inf' hF_ne (fun t₀ => rL t₀ / 2)
    rw [show r₀ = rL m / 2 from hmeq]; linarith [hrL_pos m]
  -- Every (t, s) with |s| < r₀ lies in ball (t₀ + k, 0) (rL t₀) for some t₀ ∈ F, k : ℤ!
  have hball_cov : ∀ t : ℝ, ∃ (t₀ : ℝ) (_ : t₀ ∈ F) (k : ℤ),
      ball (t, (0 : ℝ)) r₀ ⊆ ball (t₀ + k, 0) (rL t₀) := by
    intro t
    set k := Int.floor t
    have hfrac : t - k ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    rcases mem_iUnion₂.mp (hF_cov hfrac) with ⟨t₀, ht₀, hmem⟩
    have hr_le : r₀ ≤ rL t₀ / 2 := Finset.inf'_le _ ht₀
    refine ⟨t₀, ht₀, k, fun ⟨u, v⟩ huv => ?_⟩
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at huv ⊢
    simp only [sub_zero] at huv ⊢
    have h1 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) huv)
    exact max_lt (abs_lt.mpr ⟨by linarith [h1.1, hmem.1, hr_le], by linarith [h1.2, hmem.2, hr_le]⟩)
                 (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) huv) (by linarith [hrL_pos t₀]))
  -- Openness for any δ ≤ r₀!
  have hopen_of : ∀ (U : Set (ℝ × ℝ)), IsOpen U → (∀ p ∈ U, |p.2| < r₀) → IsOpen (tubMap γ '' U) := by
    intro U hUo hUbd
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨t, s⟩, hts, rfl⟩
    obtain ⟨t₀, _, k, hk⟩ := hball_cov t
    let V := U ∩ ball (t, 0) r₀
    have hVo : IsOpen V := hUo.inter isOpen_ball
    have hmem_V : (t, s) ∈ V := ⟨hts, by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; simp [hr₀_pos, hUbd (t, s) hts]⟩
    let V_sh : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (p.1 - k, p.2)) '' V
    have hV_sh_o : IsOpen V_sh := by
      have : V_sh = (fun p : ℝ × ℝ => (p.1 + k, p.2)) ⁻¹' V := by
        ext ⟨u, v⟩; constructor
        · rintro ⟨⟨x, y⟩, hxy, he⟩; cases he; simpa using hxy
        · intro h; exact ⟨(u + k, v), h, by simp⟩
      rw [this]; exact hVo.preimage (by fun_prop)
    have hV_sh_sub : V_sh ⊆ ball (t₀, 0) (rL t₀) := by
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      have hm := hk hxy.2
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hm ⊢
      rwa [show x - ↑k - t₀ = x - (t₀ + ↑k) by ring]
    have hImg_o : IsOpen (tubMap γ '' V_sh) := hrL_open t₀ V_sh hV_sh_o hV_sh_sub
    have hImg_eq : tubMap γ '' V = (fun z : ℝ × ℝ => z + (k * w, 0)) '' (tubMap γ '' V_sh) := by
      ext z; constructor
      · rintro ⟨⟨x, y⟩, hxy, rfl⟩
        refine ⟨tubMap γ (x - k, y), ⟨(x - k, y), ⟨(x, y), hxy, rfl⟩, rfl⟩, ?_⟩
        have := tubMap_periodic_int hper (x - k) y k
        simpa [sub_add_cancel] using this.symm
      · rintro ⟨_, ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, rfl⟩, rfl⟩
        refine ⟨(x, y), hxy, ?_⟩
        have := tubMap_periodic_int hper (x - k) y k
        simpa [sub_add_cancel] using this
    have hVo_img : IsOpen (tubMap γ '' V) := by
      rw [hImg_eq]
      have : (fun z : ℝ × ℝ => z + (k * w, 0)) '' (tubMap γ '' V_sh) =
          (fun z : ℝ × ℝ => z - (k * w, 0)) ⁻¹' (tubMap γ '' V_sh) := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; simpa using hy
        · intro h; exact ⟨z - (k * w, 0), h, by simp⟩
      rw [this]; exact hImg_o.preimage (by fun_prop)
    exact Filter.mem_of_superset (hVo_img.mem_nhds ⟨(t, s), hmem_V, rfl⟩) (image_mono inter_subset_left)
  -- Global injectivity mod ℤ for sufficiently small δ ∈ (0, r₀]!
  by_contra hno
  have hbad : ∀ n : ℕ, ∃ t₁ t₂ s₁ s₂ : ℝ,
      |s₁| < min r₀ (1 / (n + 1 : ℝ)) ∧ |s₂| < min r₀ (1 / (n + 1 : ℝ)) ∧
      tubMap γ (t₁, s₁) = tubMap γ (t₂, s₂) ∧ ¬((∃ k : ℤ, t₁ = t₂ + k) ∧ s₁ = s₂) := by
    intro n
    set δ := min r₀ (1 / (n + 1 : ℝ))
    have hδ_pos : 0 < δ := lt_min hr₀_pos (by positivity)
    have hδ_le : δ ≤ r₀ := min_le_left _ _
    by_contra hall; push Not at hall
    exact hno ⟨δ, hδ_pos,
      fun t _ _ => hopen_of _ (isOpen_Ioo.prod isOpen_Ioo) fun p hp => lt_of_lt_of_le (abs_lt.mpr hp.2) hδ_le,
      hopen_of _ (isOpen_univ.prod isOpen_Ioo) fun p hp => lt_of_lt_of_le (by rw [abs_of_pos hp.2.1]; exact hp.2.2) hδ_le,
      hopen_of _ (isOpen_univ.prod isOpen_Ioo) fun p hp => lt_of_lt_of_le (by rw [abs_of_neg hp.2.2]; linarith [hp.2.1]) hδ_le,
      hall⟩
  choose t1 t2 s1 s2 hs1 hs2 heq hnot using hbad
  -- Shift t1 n into [0, 1], and bound t2 n into a compact [-B, B]!
  let t1' : ℕ → ℝ := fun n => t1 n - Int.floor (t1 n)
  let t2' : ℕ → ℝ := fun n =>
    if w = 0 then t2 n - Int.floor (t2 n) else t2 n - Int.floor (t1 n)
  have ht1'_mem : ∀ n, t1' n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (t1 n)]⟩
  have hnorm_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ M ∧ ‖normVec γ t‖ ≤ M := by
    have hd1 : Continuous (deriv (fun s => (γ s).1)) := (hsm.fst.continuous_fderiv (by simp)).clm_apply continuous_const
    have hd2 : Continuous (deriv (fun s => (γ s).2)) := (hsm.snd.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hsm.continuous.continuousOn
    obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd2.neg.prodMk hd1).continuousOn
    exact ⟨max (max M1 M2) 0, le_max_right _ _, fun t ht =>
      ⟨le_trans (hM1 t ht) (le_trans (le_max_left _ _) (le_max_left _ _)),
       le_trans (hM2 t ht) (le_trans (le_max_right _ _) (le_max_left _ _))⟩⟩
  obtain ⟨M, hM_nn, hM_bd⟩ := hnorm_bd
  have heq' : ∀ n, tubMap γ (t1' n, s1 n) = tubMap γ (t2' n, s2 n) := fun n => by
    have h1 := tubMap_periodic_int hper (t1 n) (s1 n) (-Int.floor (t1 n))
    by_cases hw : w = 0
    · have h2 := tubMap_periodic_int hper (t2 n) (s2 n) (-Int.floor (t2 n))
      rw [show t1' n = t1 n + ↑(-Int.floor (t1 n)) by simp only [t1', Int.fract, Int.cast_neg]; ring,
          show t2' n = t2 n + ↑(-Int.floor (t2 n)) by simp only [t2', if_pos hw, Int.fract, Int.cast_neg]; ring, h1, h2, heq n, hw]
      simp
    · have h2 := tubMap_periodic_int hper (t2 n) (s2 n) (-Int.floor (t1 n))
      rw [show t1' n = t1 n + ↑(-Int.floor (t1 n)) by simp only [t1', Int.fract, Int.cast_neg]; ring,
          show t2' n = t2 n + ↑(-Int.floor (t1 n)) by simp only [t2', if_neg hw, Int.fract, Int.cast_neg]; ring, h1, h2, heq n]
  have hnot' : ∀ n, ¬((∃ k : ℤ, t1' n = t2' n + k) ∧ s1 n = s2 n) := fun n ⟨⟨k, hk⟩, hs⟩ => by
    by_cases hw : w = 0
    · exact hnot n ⟨⟨k + Int.floor (t1 n) - Int.floor (t2 n), by
        simp only [t1', t2', if_pos hw] at hk; push_cast; linarith⟩, hs⟩
    · exact hnot n ⟨⟨k, by simp only [t1', t2', if_neg hw] at hk; linarith⟩, hs⟩
  -- Bound t2' n inside [-B, B]
  set B : ℝ := if w = 0 then 1 else (2 * M + 2 * r₀ * M) / |w| + 2
  have ht2'_mem : ∀ n, t2' n ∈ Icc (-B) B := fun n => by
    by_cases hw : w = 0
    · simp only [t2', if_pos hw, B, ↓reduceIte]
      exact ⟨by linarith [Int.floor_le (t2 n)], by linarith [Int.lt_floor_add_one (t2 n)]⟩
    · have hB_eq : B = (2 * M + 2 * r₀ * M) / |w| + 2 := if_neg hw
      set f2 := Int.floor (t2' n)
      have hfrac2 : t2' n - f2 ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (t2' n)]⟩
      have hper2 := tubMap_periodic_int hper (t2' n - f2) (s2 n) f2
      rw [sub_add_cancel] at hper2
      have hdist : |(f2 : ℝ) * w| ≤ 2 * M + 2 * r₀ * M := by
        have hdiff_eq : ((f2 : ℝ) * w, (0 : ℝ)) = tubMap γ (t1' n, s1 n) - tubMap γ (t2' n - f2, s2 n) := by
          rw [heq' n, hper2]; simp
        have hfst : |(f2 : ℝ) * w| ≤ ‖tubMap γ (t1' n, s1 n)‖ + ‖tubMap γ (t2' n - f2, s2 n)‖ := by
          have h1 := norm_fst_le (tubMap γ (t1' n, s1 n) - tubMap γ (t2' n - f2, s2 n))
          have h2 : (tubMap γ (t1' n, s1 n) - tubMap γ (t2' n - f2, s2 n)).1 = (f2 : ℝ) * w := by
            rw [← hdiff_eq]
          rw [h2, Real.norm_eq_abs] at h1
          exact le_trans h1 (norm_sub_le _ _)
        have hnb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, |s| < r₀ → ‖tubMap γ (t, s)‖ ≤ M + r₀ * M := fun t ht s hs => by
          calc ‖γ t + s • normVec γ t‖ ≤ ‖γ t‖ + ‖s • normVec γ t‖ := norm_add_le _ _
            _ = ‖γ t‖ + |s| * ‖normVec γ t‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ M + r₀ * M := add_le_add (hM_bd t ht).1 (mul_le_mul (le_of_lt hs) (hM_bd t ht).2 (norm_nonneg _) (le_of_lt hr₀_pos))
        linarith [hnb (t1' n) (ht1'_mem n) (s1 n) (lt_of_lt_of_le (hs1 n) (min_le_left _ _)),
                  hnb (t2' n - f2) hfrac2 (s2 n) (lt_of_lt_of_le (hs2 n) (min_le_left _ _))]
      have hf2_bd : |(f2 : ℝ)| ≤ (2 * M + 2 * r₀ * M) / |w| := by
        rw [abs_mul] at hdist
        exact (le_div_iff₀ (abs_pos.mpr hw)).mpr hdist
      have hfrac_bd := hfrac2
      have h1 := abs_le.mp hf2_bd
      rw [hB_eq]; exact ⟨by linarith [hfrac_bd.1], by linarith [hfrac_bd.2]⟩
  -- Extract convergent subsequence of (t1' n, t2' n) in [0, 1] × [-B, B]!
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-B) B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨a₁, a₂⟩, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq (x := fun n => (t1' n, t2' n))
    fun n => ⟨ht1'_mem n, ht2'_mem n⟩
  have ht1_tend : Filter.Tendsto (fun k => t1' (φ k)) Filter.atTop (𝓝 a₁) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have ht2_tend : Filter.Tendsto (fun k => t2' (φ k)) Filter.atTop (𝓝 a₂) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hs_tend : ∀ (s : ℕ → ℝ), (∀ n, |s n| < min r₀ (1 / (n + 1 : ℝ))) →
      Filter.Tendsto (fun k => s (φ k)) Filter.atTop (𝓝 0) := fun s hs => by
    refine squeeze_zero_norm (a := fun k => (1 : ℝ) / (φ k + 1 : ℝ))
      (fun k => le_of_lt (lt_of_lt_of_le (hs (φ k)) (min_le_right _ _))) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
  have hs1_tend := hs_tend s1 hs1
  have hs2_tend := hs_tend s2 hs2
  have heq_lim : γ a₁ = γ a₂ := by
    have hL : Filter.Tendsto (fun k => tubMap γ (t1' (φ k), s1 (φ k))) Filter.atTop (𝓝 (γ a₁)) := by
      have := hΦ.continuous.continuousAt.tendsto.comp (ht1_tend.prodMk_nhds hs1_tend)
      simpa [Function.comp_def, tubMap] using this
    have hR : Filter.Tendsto (fun k => tubMap γ (t2' (φ k), s2 (φ k))) Filter.atTop (𝓝 (γ a₂)) := by
      have := hΦ.continuous.continuousAt.tendsto.comp (ht2_tend.prodMk_nhds hs2_tend)
      simpa [Function.comp_def, tubMap] using this
    have hLeq : (fun k => tubMap γ (t1' (φ k), s1 (φ k))) = fun k => tubMap γ (t2' (φ k), s2 (φ k)) :=
      funext fun k => heq' (φ k)
    rw [hLeq] at hL
    exact tendsto_nhds_unique hL hR
  obtain ⟨m, hm⟩ := hinj a₁ a₂ heq_lim
  obtain ⟨t₀, _, k₀, hk₀⟩ := hball_cov a₁
  have hev1 : ∀ᶠ k in Filter.atTop, (t1' (φ k), s1 (φ k)) ∈ ball (t₀ + k₀, 0) (rL t₀) :=
    (ht1_tend.prodMk_nhds hs1_tend).eventually (isOpen_ball.mem_nhds (hk₀ (mem_ball_self hr₀_pos)))
  have hev2 : ∀ᶠ k in Filter.atTop, (t2' (φ k) + m, s2 (φ k)) ∈ ball (t₀ + k₀, 0) (rL t₀) :=
    ((ht2_tend.add_const (m : ℝ)).prodMk_nhds hs2_tend).eventually
      (isOpen_ball.mem_nhds (by rw [← hm]; exact hk₀ (mem_ball_self hr₀_pos)))
  obtain ⟨k, h1k, h2k⟩ := (hev1.and hev2).exists
  have h1_sh : (t1' (φ k) - k₀, s1 (φ k)) ∈ ball (t₀, 0) (rL t₀) := by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h1k ⊢
    rwa [show t1' (φ k) - ↑k₀ - t₀ = t1' (φ k) - (t₀ + ↑k₀) by ring]
  have h2_sh : (t2' (φ k) + m - k₀, s2 (φ k)) ∈ ball (t₀, 0) (rL t₀) := by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h2k ⊢
    rwa [show t2' (φ k) + ↑m - ↑k₀ - t₀ = t2' (φ k) + ↑m - (t₀ + ↑k₀) by ring]
  have hmw : (m : ℝ) * w = 0 := by
    have := congrArg Prod.fst heq_lim
    rw [hm, hpi] at this; dsimp at this; linarith
  have htub_eq : tubMap γ (t1' (φ k) - k₀, s1 (φ k)) = tubMap γ (t2' (φ k) + m - k₀, s2 (φ k)) := by
    have hA := tubMap_periodic_int hper (t1' (φ k) - k₀) (s1 (φ k)) k₀
    have hB := tubMap_periodic_int hper (t2' (φ k) + m - k₀) (s2 (φ k)) (k₀ - m)
    rw [sub_add_cancel] at hA
    rw [show t2' (φ k) + m - k₀ + ↑(k₀ - m) = t2' (φ k) by push_cast; ring] at hB
    have he := heq' (φ k); rw [hA, hB] at he
    exact Prod.ext (by have := congrArg Prod.fst he; dsimp at this; push_cast at this; linarith)
      (by have := congrArg Prod.snd he; simpa using this)
  have heq_pts := hrL_inj t₀ h1_sh h2_sh htub_eq
  exact hnot' (φ k) ⟨⟨m, by have := congrArg Prod.fst heq_pts; linarith⟩, congrArg Prod.snd heq_pts⟩

private lemma arctan_add_arctan_inv {x : ℝ} (hx : x ≠ 0) :
    Real.arctan x + Real.arctan x⁻¹ = if 0 < x then Real.pi / 2 else -(Real.pi / 2) := by
  split_ifs with hp
  · have := Real.arctan_inv_of_pos hp; linarith
  · have hn : x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hx
    have := Real.arctan_inv_of_neg hn; linarith

private lemma per_int {γ : ℝ → ℝ × ℝ} {w : ℝ} (hper : ∀ t, γ (t + 1) = γ t + (w, 0)) (u : ℝ) (m : ℤ) :
    γ (u + m) = γ u + (m * w, 0) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ r ih =>
    have hstep : γ (u + (r : ℝ) + 1) = γ (u + (r : ℝ)) + (w, 0) := hper (u + (r : ℝ))
    have ih' : γ (u + (r : ℝ)) = γ u + ((r : ℝ) * w, 0) := by simpa using ih
    rw [show u + (((r : ℤ) + 1 : ℤ) : ℝ) = u + (r : ℝ) + 1 by push_cast; ring, hstep, ih']
    exact Prod.ext (by dsimp; push_cast; ring) (by dsimp; ring)
  | pred r ih =>
    have hp := hper (u + ((-(r : ℤ) - 1 : ℤ) : ℝ))
    have ih' : γ (u - (r : ℝ)) = γ u + ((-(r : ℝ)) * w, 0) := by simpa [sub_eq_add_neg] using ih
    rw [show u + ((-(r : ℤ) - 1 : ℤ) : ℝ) + 1 = u - (r : ℝ) by push_cast; ring, ih'] at hp
    have h := congrArg (fun p : ℝ × ℝ => p - (w, 0)) hp
    simp only [add_sub_cancel_right] at h
    exact h.symm.trans (Prod.ext (by dsimp; push_cast; ring) (by dsimp; ring))

private lemma continuous_angleIntegrand {γ : ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hsm : ContDiff ℝ ∞ γ) (hz : z ∉ range γ) : Continuous (angleIntegrand γ z) := by
  unfold angleIntegrand
  have hq := (hsm.fst.continuous.sub (continuous_const (y := z.1))).mul (hsm.snd.continuous_deriv (by simp))
  have hp := (hsm.snd.continuous.sub (continuous_const (y := z.2))).mul (hsm.fst.continuous_deriv (by simp))
  have hd := ((hsm.fst.continuous.sub (continuous_const (y := z.1))).pow 2).add ((hsm.snd.continuous.sub (continuous_const (y := z.2))).pow 2)
  exact (hq.sub hp).div hd fun t h0 =>
    hz ⟨t, Prod.ext (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])
                    (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])⟩

/-- Exact local jump identity for `angleIntegrand` across a smooth embedded curve at `t = 0`:
for sufficiently small `η > 0` and all sufficiently small `ε > 0`,
`(∫ t in (-η)..η, angleIntegrand γ (tubMap γ (0, ε)) t) - (∫ t in (-η)..η, angleIntegrand γ (tubMap γ (0, -ε)) t)`
equals `2 * π + (boundary arctan difference)` which tends to `2 * π` as `ε → 0⁺`! -/
lemma local_jump_interval {γ : ℝ → ℝ × ℝ}
    (hsm : ContDiff ℝ ∞ γ)
    (himm : deriv (fun s => (γ s).1) 0 ≠ 0 ∨ deriv (fun s => (γ s).2) 0 ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧
      (∀ t ∈ Icc (-η) η, t ≠ 0 → γ t ≠ γ 0) ∧
      Filter.Tendsto
        (fun ε : ℝ =>
          (∫ t in (-η)..η, angleIntegrand γ (tubMap γ (0, ε)) t) -
          (∫ t in (-η)..η, angleIntegrand γ (tubMap γ (0, -ε)) t))
        (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
  let q := fun s => (γ s).1
  let p := fun s => (γ s).2
  have hqd : ContDiff ℝ ∞ (deriv q) := (hsm.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hpd : ContDiff ℝ ∞ (deriv p) := (hsm.snd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  set r := Real.sqrt (deriv q 0 ^ 2 + deriv p 0 ^ 2)
  have hr2 : 0 < deriv q 0 ^ 2 + deriv p 0 ^ 2 := by
    rcases himm with h | h <;> positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2
  have hr_sq : r ^ 2 = deriv q 0 ^ 2 + deriv p 0 ^ 2 := Real.sq_sqrt hr2.le
  set c := deriv q 0 / r
  set s := deriv p 0 / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; rw [div_pow, div_pow, ← add_div, hr_sq, div_self (ne_of_gt hr2)]
  let u : ℝ → ℝ := fun t => c * (q t - q 0) + s * (p t - p 0)
  let v : ℝ → ℝ := fun t => -s * (q t - q 0) + c * (p t - p 0)
  have hu_sm : ContDiff ℝ ∞ u :=
    (contDiff_const.mul (hsm.fst.sub contDiff_const)).add (contDiff_const.mul (hsm.snd.sub contDiff_const))
  have hv_sm : ContDiff ℝ ∞ v :=
    (contDiff_const.mul (hsm.fst.sub contDiff_const)).add (contDiff_const.mul (hsm.snd.sub contDiff_const))
  have hu0 : u 0 = 0 := by simp [u]
  have hv0 : v 0 = 0 := by simp [v]
  have hu_d : ∀ t, HasDerivAt u (c * deriv q t + s * deriv p t) t := fun t =>
    (((hsm.fst.differentiable (by simp) t).hasDerivAt.sub_const _).const_mul c).add
    (((hsm.snd.differentiable (by simp) t).hasDerivAt.sub_const _).const_mul s)
  have hv_d : ∀ t, HasDerivAt v (-s * deriv q t + c * deriv p t) t := fun t =>
    (((hsm.fst.differentiable (by simp) t).hasDerivAt.sub_const _).const_mul (-s)).add
    (((hsm.snd.differentiable (by simp) t).hasDerivAt.sub_const _).const_mul c)
  have hdu0 : c * deriv q 0 + s * deriv p 0 = r := by
    dsimp [c, s]; field_simp [ne_of_gt hr_pos]; linarith [hr_sq]
  have hdv0 : -s * deriv q 0 + c * deriv p 0 = 0 := by dsimp [c, s]; ring
  have hu_dc : Continuous (fun t => c * deriv q t + s * deriv p t) :=
    (continuous_const.mul hqd.continuous).add (continuous_const.mul hpd.continuous)
  have hv_dc : Continuous (fun t => -s * deriv q t + c * deriv p t) :=
    (continuous_const.mul hqd.continuous).add (continuous_const.mul hpd.continuous)
  have hnhds_u : ∀ᶠ t in 𝓝 (0 : ℝ), r / 2 < c * deriv q t + s * deriv p t :=
    (isOpen_lt continuous_const hu_dc).mem_nhds (by show r / 2 < c * deriv q 0 + s * deriv p 0; linarith [hdu0])
  have hnhds_v : ∀ᶠ t in 𝓝 (0 : ℝ), |-s * deriv q t + c * deriv p t| < r / 4 :=
    (isOpen_lt hv_dc.abs continuous_const).mem_nhds (by show |-s * deriv q 0 + c * deriv p 0| < r / 4; rw [hdv0, abs_zero]; linarith)
  obtain ⟨η, hη_pos, hη_prop⟩ := Metric.eventually_nhds_iff.mp (hnhds_u.and hnhds_v)
  set η' := min (η / 2) (1 / 4)
  have hη'_pos : 0 < η' := by positivity
  have hη'_le : η' ≤ 1 / 4 := min_le_right _ _
  have hu_pos_d : ∀ t ∈ Icc (-η') η', r / 2 < c * deriv q t + s * deriv p t := fun t ht =>
    (hη_prop (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left (η / 2) (1 / 4)])).1
  have hv_sm_d : ∀ t ∈ Icc (-η') η', |-s * deriv q t + c * deriv p t| < r / 4 := fun t ht =>
    (hη_prop (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_left (η / 2) (1 / 4)])).2
  have hu_strict : StrictMonoOn u (Icc (-η') η') :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hu_sm.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht; rw [(hu_d t).deriv]; linarith [hu_pos_d t ⟨ht.1.le, ht.2.le⟩]
  have hu_ne : ∀ t ∈ Icc (-η') η', t ≠ 0 → u t ≠ 0 := fun t ht hne h0 => by
    rcases lt_or_gt_of_ne hne with hl | hg
    · have := hu_strict ht ⟨by linarith, by linarith⟩ hl; rw [hu0] at this; linarith
    · have := hu_strict ⟨by linarith, by linarith⟩ ht hg; rw [hu0] at this; linarith
  have hγ_ne : ∀ t ∈ Icc (-η') η', t ≠ 0 → γ t ≠ γ 0 := fun t ht hne he =>
    hu_ne t ht hne (by simp [u, q, p, he])
  -- Rotation invariance of angleIntegrand at tubMap γ (0, σ)
  have hai_eq : ∀ σ t : ℝ,
      angleIntegrand γ (tubMap γ (0, σ)) t =
        (u t * (-s * deriv q t + c * deriv p t) - (v t - σ * r) * (c * deriv q t + s * deriv p t)) /
        ((u t) ^ 2 + (v t - σ * r) ^ 2) := fun σ t => by
    unfold angleIntegrand tubMap normVec
    dsimp [u, v, q, p]
    have hx : (γ t).1 - ((γ 0).1 + σ * -deriv (fun s => (γ s).2) 0) =
        c * u t - s * (v t - σ * r) := by
      have hsr : s * r = deriv p 0 := div_mul_cancel₀ _ (ne_of_gt hr_pos)
      calc (γ t).1 - ((γ 0).1 + σ * -deriv p 0)
          = (c ^ 2 + s ^ 2) * (q t - q 0) + σ * (s * r) := by rw [hcs, hsr]; dsimp [q, p]; ring
        _ = c * u t - s * (v t - σ * r) := by dsimp [u, v]; ring
    have hy : (γ t).2 - ((γ 0).2 + σ * deriv (fun s => (γ s).1) 0) =
        s * u t + c * (v t - σ * r) := by
      have hcr : c * r = deriv q 0 := div_mul_cancel₀ _ (ne_of_gt hr_pos)
      calc (γ t).2 - ((γ 0).2 + σ * deriv q 0)
          = (c ^ 2 + s ^ 2) * (p t - p 0) - σ * (c * r) := by rw [hcs, hcr]; dsimp [q, p]; ring
        _ = s * u t + c * (v t - σ * r) := by dsimp [u, v]; ring
    have hnum : ((γ t).1 - ((γ 0).1 + σ * -deriv (fun s => (γ s).2) 0)) * deriv (fun s => (γ s).2) t -
        ((γ t).2 - ((γ 0).2 + σ * deriv (fun s => (γ s).1) 0)) * deriv (fun s => (γ s).1) t =
        u t * (-s * deriv q t + c * deriv p t) - (v t - σ * r) * (c * deriv q t + s * deriv p t) := by
      rw [hx, hy]; dsimp [q, p]; ring
    have hden : ((γ t).1 - ((γ 0).1 + σ * -deriv (fun s => (γ s).2) 0)) ^ 2 +
        ((γ t).2 - ((γ 0).2 + σ * deriv (fun s => (γ s).1) 0)) ^ 2 =
        (u t) ^ 2 + (v t - σ * r) ^ 2 := by
      rw [hx, hy]
      have := congrArg (· * ((u t) ^ 2 + (v t - σ * r) ^ 2)) hcs
      linarith
    exact congrArg₂ Div.div hnum hden
  -- Exact closed form for I(σ) when 0 < |σ| < η' / 4!
  have hI_eq : ∀ σ : ℝ, σ ≠ 0 → |σ| < η' / 4 →
      ∫ t in (-η')..η', angleIntegrand γ (tubMap γ (0, σ)) t =
        Real.arctan ((v η' - σ * r) / u η') - Real.arctan ((v (-η') - σ * r) / u (-η')) +
          if 0 < σ then Real.pi else -Real.pi := by
    intro σ hσ_ne hσ_lt
    set a := 2 * |σ|
    have ha_pos : 0 < a := by positivity
    have ha_lt : a < η' := by linarith
    have hv_bd : ∀ t ∈ Icc (-a) a, |v t| ≤ |σ| * r / 2 := fun t ht => by
      have h0 : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
      have hmvt := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := v) (f' := fun w => -s * deriv q w + c * deriv p w)
        (fun w _ => (hv_d w).hasDerivWithinAt)
        (fun w hw => by
          simpa [Real.norm_eq_abs] using (hv_sm_d w ⟨by linarith [hw.1], by linarith [hw.2]⟩).le)
        h0 ht
      rw [hv0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
      have ht_abs : |t| ≤ a := abs_le.mpr ht
      have : r / 4 * |t| ≤ r / 4 * a := mul_le_mul_of_nonneg_left ht_abs (by linarith)
      linarith
    have hvs_ne : ∀ t ∈ Icc (-a) a, v t - σ * r ≠ 0 := fun t ht h0 => by
      have hb := hv_bd t ht
      have : |v t| = |σ| * r := by rw [sub_eq_zero.mp h0, abs_mul, abs_of_pos hr_pos]
      linarith [mul_pos (abs_pos.mpr hσ_ne) hr_pos]
    have hden_pos : ∀ t ∈ Icc (-η') η', 0 < (u t) ^ 2 + (v t - σ * r) ^ 2 := fun t ht => by
      by_cases hta : |t| ≤ a
      · have := hvs_ne t (abs_le.mp hta); positivity
      · have := hu_ne t ht (fun h0 => by subst h0; simp at hta; linarith); positivity
    have hcont : ContinuousOn (fun t => angleIntegrand γ (tubMap γ (0, σ)) t) (Icc (-η') η') := by
      intro t ht
      rw [show angleIntegrand γ (tubMap γ (0, σ)) = _ from funext (hai_eq σ)]
      have hnum_c : Continuous (fun w => u w * (-s * deriv q w + c * deriv p w) - (v w - σ * r) * (c * deriv q w + s * deriv p w)) :=
        (hu_sm.continuous.mul hv_dc).sub ((hv_sm.continuous.sub continuous_const).mul hu_dc)
      have hden_c : Continuous (fun w => (u w) ^ 2 + (v w - σ * r) ^ 2) :=
        (hu_sm.continuous.pow 2).add ((hv_sm.continuous.sub continuous_const).pow 2)
      exact (hnum_c.continuousAt.div hden_c.continuousAt (ne_of_gt (hden_pos t ht))).continuousWithinAt
    have hi : ∀ x y : ℝ, x ∈ Icc (-η') η' → y ∈ Icc (-η') η' →
        IntervalIntegrable (fun t => angleIntegrand γ (tubMap γ (0, σ)) t) volume x y := fun x y hx hy =>
      (hcont.mono (fun w hw => by
        rw [Set.mem_uIcc] at hw
        rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])).intervalIntegrable
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hi (-η') (-a) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
      (hi (-a) a ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hi (-η') a ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
      (hi a η' ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩)).symm
    rw [hsplit2, hsplit1]
    have hL : ∫ t in (-η')..(-a), angleIntegrand γ (tubMap γ (0, σ)) t =
        Real.arctan ((v (-a) - σ * r) / u (-a)) - Real.arctan ((v (-η') - σ * r) / u (-η')) := by
      have hEq : ∀ t ∈ Set.uIcc (-η') (-a),
          HasDerivAt (fun w => Real.arctan ((v w - σ * r) / u w)) (angleIntegrand γ (tubMap γ (0, σ)) t) t := by
        intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
        rw [hai_eq σ t]
        exact hasDerivAt_arctan_div (hu_d t) ((hv_d t).sub_const _) (hu_ne t ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2]))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hEq (hi (-η') (-a) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
    have hR : ∫ t in a..η', angleIntegrand γ (tubMap γ (0, σ)) t =
        Real.arctan ((v η' - σ * r) / u η') - Real.arctan ((v a - σ * r) / u a) := by
      have hEq : ∀ t ∈ Set.uIcc a η',
          HasDerivAt (fun w => Real.arctan ((v w - σ * r) / u w)) (angleIntegrand γ (tubMap γ (0, σ)) t) t := by
        intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
        rw [hai_eq σ t]
        exact hasDerivAt_arctan_div (hu_d t) ((hv_d t).sub_const _) (hu_ne t ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1]))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hEq (hi a η' ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩)
    have hM : ∫ t in (-a)..a, angleIntegrand γ (tubMap γ (0, σ)) t =
        -Real.arctan (u a / (v a - σ * r)) - (-Real.arctan (u (-a) / (v (-a) - σ * r))) := by
      have hEq : ∀ t ∈ Set.uIcc (-a) a,
          HasDerivAt (fun w => -Real.arctan (u w / (v w - σ * r))) (angleIntegrand γ (tubMap γ (0, σ)) t) t := by
        intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
        rw [hai_eq σ t]
        exact hasDerivAt_neg_arctan_div (hu_d t) ((hv_d t).sub_const _) (hvs_ne t ht)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hEq (hi (-a) a ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
    rw [hL, hM, hR]
    have hua_pos : 0 < u a := by
      have := hu_strict ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ha_pos; rwa [hu0] at this
    have huna_neg : u (-a) < 0 := by
      have := hu_strict ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (neg_lt_zero.mpr ha_pos); rwa [hu0] at this
    have h1 := arctan_add_arctan_inv (div_ne_zero (hvs_ne a ⟨by linarith, le_rfl⟩) (ne_of_gt hua_pos))
    have h2 := arctan_add_arctan_inv (div_ne_zero (hvs_ne (-a) ⟨le_rfl, by linarith⟩) (ne_of_lt huna_neg))
    rw [inv_div] at h1 h2
    have hba := hv_bd a ⟨by linarith, le_rfl⟩
    have hbna := hv_bd (-a) ⟨le_rfl, by linarith⟩
    rcases lt_or_gt_of_ne hσ_ne with hσn | hσp
    · have hsr : 0 < (-σ) * r := mul_pos (neg_pos.mpr hσn) hr_pos
      have hvp1 : 0 < v a - σ * r := by rw [abs_of_neg hσn] at hba; linarith [(abs_le.mp hba).1]
      have hvp2 : 0 < v (-a) - σ * r := by rw [abs_of_neg hσn] at hbna; linarith [(abs_le.mp hbna).1]
      rw [if_pos (div_pos hvp1 hua_pos)] at h1
      rw [if_neg (not_lt.mpr (div_neg_of_pos_of_neg hvp2 huna_neg).le)] at h2
      rw [if_neg (not_lt.mpr hσn.le)]; linarith
    · have hsr : 0 < σ * r := mul_pos hσp hr_pos
      have hvn1 : v a - σ * r < 0 := by rw [abs_of_pos hσp] at hba; linarith [(abs_le.mp hba).2]
      have hvn2 : v (-a) - σ * r < 0 := by rw [abs_of_pos hσp] at hbna; linarith [(abs_le.mp hbna).2]
      rw [if_neg (not_lt.mpr (div_neg_of_neg_of_pos hvn1 hua_pos).le)] at h1
      rw [if_pos (div_pos_of_neg_of_neg hvn2 huna_neg)] at h2
      rw [if_pos hσp]; linarith
  refine ⟨η', hη'_pos, hη'_le, hγ_ne, ?_⟩
  have hev : (fun ε : ℝ =>
      (∫ t in (-η')..η', angleIntegrand γ (tubMap γ (0, ε)) t) -
      (∫ t in (-η')..η', angleIntegrand γ (tubMap γ (0, -ε)) t)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ =>
        2 * Real.pi +
        (Real.arctan ((v η' - ε * r) / u η') - Real.arctan ((v η' - (-ε) * r) / u η')) -
        (Real.arctan ((v (-η') - ε * r) / u (-η')) - Real.arctan ((v (-η') - (-ε) * r) / u (-η')))) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < η' / 4)] with ε hε
    rw [hI_eq ε (ne_of_gt hε.1) (by rw [abs_of_pos hε.1]; exact hε.2),
        hI_eq (-ε) (neg_ne_zero.mpr (ne_of_gt hε.1)) (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2),
        if_pos hε.1, if_neg (not_lt.mpr (by linarith [hε.1]))]
    ring
  refine Filter.Tendsto.congr' hev.symm ?_
  have hc1 : Continuous (fun ε : ℝ => Real.arctan ((v η' - ε * r) / u η')) :=
    Real.continuous_arctan.comp ((continuous_const.sub (continuous_id.mul continuous_const)).div_const _)
  have hc2 : Continuous (fun ε : ℝ => Real.arctan ((v η' - (-ε) * r) / u η')) :=
    Real.continuous_arctan.comp ((continuous_const.sub (continuous_id.neg.mul continuous_const)).div_const _)
  have hc3 : Continuous (fun ε : ℝ => Real.arctan ((v (-η') - ε * r) / u (-η'))) :=
    Real.continuous_arctan.comp ((continuous_const.sub (continuous_id.mul continuous_const)).div_const _)
  have hc4 : Continuous (fun ε : ℝ => Real.arctan ((v (-η') - (-ε) * r) / u (-η'))) :=
    Real.continuous_arctan.comp ((continuous_const.sub (continuous_id.neg.mul continuous_const)).div_const _)
  have ht := (((continuous_const (y := 2 * Real.pi)).add (hc1.sub hc2)).sub (hc3.sub hc4)).continuousAt.tendsto (x := 0)
  have ht' : Filter.Tendsto (fun ε : ℝ => 2 * Real.pi +
      (Real.arctan ((v η' - ε * r) / u η') - Real.arctan ((v η' - (-ε) * r) / u η')) -
      (Real.arctan ((v (-η') - ε * r) / u (-η')) - Real.arctan ((v (-η') - (-ε) * r) / u (-η'))))
      (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
    have h1 : Filter.Tendsto (fun ε : ℝ => 2 * Real.pi +
        (Real.arctan ((v η' - ε * r) / u η') - Real.arctan ((v η' - (-ε) * r) / u η')) -
        (Real.arctan ((v (-η') - ε * r) / u (-η')) - Real.arctan ((v (-η') - (-ε) * r) / u (-η'))))
        (𝓝 0) (𝓝 (2 * Real.pi)) := by
      have hc : Continuous (fun ε : ℝ => 2 * Real.pi +
          (Real.arctan ((v η' - ε * r) / u η') - Real.arctan ((v η' - (-ε) * r) / u η')) -
          (Real.arctan ((v (-η') - ε * r) / u (-η')) - Real.arctan ((v (-η') - (-ε) * r) / u (-η')))) :=
        ((continuous_const.add (hc1.sub hc2)).sub (hc3.sub hc4))
      simpa using hc.continuousAt.tendsto (x := 0)
    exact h1.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact ht'

/-- For a periodic-modulo-`(w, 0)` simple smooth curve with tubular radius `δ`,
the two components `U₊` and `U₋` of `(range γ)ᶜ` are open and cover `(range γ)ᶜ`! -/
lemma compl_eq_union_two_components {γ : ℝ → ℝ × ℝ} {w δ : ℝ}
    (hsm : ContDiff ℝ ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t + (w, 0))
    (himm : ∀ t, deriv (fun s => (γ s).1) t ≠ 0 ∨ deriv (fun s => (γ s).2) t ≠ 0)
    (hδ_pos : 0 < δ)
    (hopen_p : IsOpen (tubMap γ '' (univ ×ˢ Ioo 0 δ)))
    (hopen_m : IsOpen (tubMap γ '' (univ ×ˢ Ioo (-δ) 0)))
    (htinj : ∀ t₁ t₂ s₁ s₂, |s₁| < δ → |s₂| < δ →
      tubMap γ (t₁, s₁) = tubMap γ (t₂, s₂) → (∃ k : ℤ, t₁ = t₂ + k) ∧ s₁ = s₂) :
    let Upos := connectedComponentIn (range γ)ᶜ (tubMap γ (0, δ / 2))
    let Uneg := connectedComponentIn (range γ)ᶜ (tubMap γ (0, -(δ / 2)))
    IsOpen Upos ∧ IsOpen Uneg ∧ Upos ∪ Uneg = (range γ)ᶜ ∧
      tubMap γ '' (univ ×ˢ Ioo 0 δ) ⊆ Upos ∧
      tubMap γ '' (univ ×ˢ Ioo (-δ) 0) ⊆ Uneg := by
  intro Upos Uneg
  have hpi : ∀ u (m : ℤ), γ (u + m) = γ u + (m * w, 0) := per_int hper
  have hclosed_range : IsClosed (range γ) := by
    by_cases hw : w = 0
    · have heq : range γ = γ '' Icc 0 1 := by
        ext z; constructor
        · rintro ⟨t, rfl⟩
          exact ⟨t - Int.floor t, ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩,
            by rw [show t - ↑⌊t⌋ = t + ↑(-⌊t⌋) by push_cast; ring, hpi, hw]; simp⟩
        · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
      rw [heq]; exact (isCompact_Icc.image hsm.continuous).isClosed
    · refine isClosed_iff_clusterPt.mpr fun z hz => ?_
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsm.continuous.continuousOn
      set B : ℝ := (|z.1| + max M 0 + 2) / |w| + 2
      have hsub : range γ ∩ ball z 1 ⊆ γ '' Icc (-B) B := by
        rintro _ ⟨⟨t, rfl⟩, hzb⟩
        refine ⟨t, ?_, rfl⟩
        have hf : t - Int.floor t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
        have h1 : (γ t).1 = (γ (t - Int.floor t)).1 + (Int.floor t : ℝ) * w := by
          have := congrArg Prod.fst (hpi (t - Int.floor t) (Int.floor t))
          simpa [sub_add_cancel] using this
        have h2 : |(γ t).1 - z.1| < 1 := by
          have := norm_fst_le (γ t - z)
          rw [Real.norm_eq_abs] at this
          exact lt_of_le_of_lt this (by simpa [mem_ball, dist_eq_norm] using hzb)
        have h3 : |(γ (t - Int.floor t)).1| ≤ max M 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (γ (t - Int.floor t)))
            (le_trans (hM _ hf) (le_max_left _ _))
        have h4 : |(Int.floor t : ℝ) * w| ≤ |z.1| + max M 0 + 1 := by
          have heq : (Int.floor t : ℝ) * w = ((γ t).1 - z.1) + z.1 - (γ (t - Int.floor t)).1 := by linarith
          rw [heq]
          calc |((γ t).1 - z.1) + z.1 - (γ (t - Int.floor t)).1|
              ≤ |((γ t).1 - z.1) + z.1| + |(γ (t - Int.floor t)).1| := abs_sub _ _
            _ ≤ |(γ t).1 - z.1| + |z.1| + |(γ (t - Int.floor t)).1| := by linarith [abs_add_le ((γ t).1 - z.1) z.1]
            _ ≤ |z.1| + max M 0 + 1 := by linarith
        rw [abs_mul] at h4
        have hfl := (le_div_iff₀ (abs_pos.mpr hw)).mpr h4
        have hfb := abs_le.mp hfl
        have hteq : t = (t - Int.floor t) + (Int.floor t : ℝ) := by ring
        have hfl1 : -B + 1 ≤ (Int.floor t : ℝ) := by
          have : -((|z.1| + max M 0 + 1) / |w|) ≤ (Int.floor t : ℝ) := hfb.1
          have : (|z.1| + max M 0 + 1) / |w| ≤ (|z.1| + max M 0 + 2) / |w| := div_le_div_of_nonneg_right (by linarith) (abs_nonneg w)
          change -(((|z.1| + max M 0 + 2) / |w|) + 2) + 1 ≤ (Int.floor t : ℝ)
          linarith
        have hfl2 : (Int.floor t : ℝ) ≤ B - 1 := by
          have : (Int.floor t : ℝ) ≤ (|z.1| + max M 0 + 1) / |w| := hfb.2
          have : (|z.1| + max M 0 + 1) / |w| ≤ (|z.1| + max M 0 + 2) / |w| := div_le_div_of_nonneg_right (by linarith) (abs_nonneg w)
          change (Int.floor t : ℝ) ≤ ((|z.1| + max M 0 + 2) / |w|) + 2 - 1
          linarith
        exact ⟨by linarith [hf.1, hfl1, hteq], by linarith [hf.2, hfl2, hteq]⟩
      have hcl_im : IsClosed (γ '' Icc (-B) B) := (isCompact_Icc.image hsm.continuous).isClosed
      have hmem : z ∈ closure (γ '' Icc (-B) B) :=
        closure_mono hsub (by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hne : (ball z (min ε 1) ∩ range γ).Nonempty := by
            haveI : (𝓝 z ⊓ Filter.principal (range γ)).NeBot := hz
            exact Filter.nonempty_of_mem (Filter.inter_mem_inf
              (isOpen_ball.mem_nhds (mem_ball_self (lt_min hε zero_lt_one))) (Filter.mem_principal_self _))
          obtain ⟨y, hyb, hyr⟩ := hne
          have hyz : dist y z < min ε 1 := mem_ball.mp hyb
          exact ⟨y, ⟨hyr, mem_ball.mpr (lt_of_lt_of_le hyz (min_le_right _ _))⟩, lt_of_lt_of_le (dist_comm z y ▸ hyz) (min_le_left _ _)⟩)
      rw [hcl_im.closure_eq] at hmem
      rcases hmem with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  have hopen_c : IsOpen (range γ)ᶜ := hclosed_range.isOpen_compl
  have hCpos_sub : tubMap γ '' (univ ×ˢ Ioo 0 δ) ⊆ (range γ)ᶜ := by
    rintro _ ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩ ⟨t', ht'⟩
    have := htinj t t' s 0 (by rw [abs_of_pos hs.1]; exact hs.2) (by simpa using hδ_pos) (by simpa [tubMap] using ht'.symm)
    linarith [hs.1, this.2]
  have hCneg_sub : tubMap γ '' (univ ×ˢ Ioo (-δ) 0) ⊆ (range γ)ᶜ := by
    rintro _ ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩ ⟨t', ht'⟩
    have := htinj t t' s 0 (by rw [abs_of_neg hs.2]; linarith [hs.1]) (by simpa using hδ_pos) (by simpa [tubMap] using ht'.symm)
    linarith [hs.2, this.2]
  have htub_cont : Continuous (tubMap γ) := by
    unfold tubMap normVec
    exact (hsm.continuous.comp continuous_fst).add
      (continuous_snd.smul (((hsm.snd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.neg.prodMk
        ((hsm.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous |>.comp continuous_fst))
  have hCpos_conn : IsConnected (tubMap γ '' (univ ×ˢ Ioo 0 δ)) :=
    (isConnected_univ.prod (isConnected_Ioo hδ_pos)).image _ htub_cont.continuousOn
  have hCneg_conn : IsConnected (tubMap γ '' (univ ×ˢ Ioo (-δ) 0)) :=
    (isConnected_univ.prod (isConnected_Ioo (by linarith))).image _ htub_cont.continuousOn
  have hCpos_U : tubMap γ '' (univ ×ˢ Ioo 0 δ) ⊆ Upos :=
    hCpos_conn.isPreconnected.subset_connectedComponentIn
      ⟨(0, δ / 2), ⟨trivial, by linarith, by linarith⟩, rfl⟩ hCpos_sub
  have hCneg_U : tubMap γ '' (univ ×ˢ Ioo (-δ) 0) ⊆ Uneg :=
    hCneg_conn.isPreconnected.subset_connectedComponentIn
      ⟨(0, -(δ / 2)), ⟨trivial, by linarith, by linarith⟩, rfl⟩ hCneg_sub
  refine ⟨hopen_c.connectedComponentIn, hopen_c.connectedComponentIn, ?_, hCpos_U, hCneg_U⟩
  ext z; constructor
  · rintro (hz | hz)
    · exact connectedComponentIn_subset _ _ hz
    · exact connectedComponentIn_subset _ _ hz
  · intro hz
    -- Minimize Euclidean squared distance from z to γ(t) on a compact interval [-B, B]
    let d2 : ℝ → ℝ := fun t => ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2
    have hd2_cont : Continuous d2 :=
      ((hsm.fst.continuous.sub continuous_const).pow 2).add ((hsm.snd.continuous.sub continuous_const).pow 2)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsm.continuous.continuousOn
    set B : ℝ := if w = 0 then 1 else (|z.1| + max M 0 + Real.sqrt (d2 0) + 2) / |w| + 2
    have h0_mem : (0 : ℝ) ∈ Icc (-B) B := by
      by_cases hw : w = 0
      · simp only [B, if_pos hw]; norm_num
      · simp only [B, if_neg hw]
        have hpos : 0 ≤ (|z.1| + max M 0 + Real.sqrt (d2 0) + 2) / |w| + 2 := by positivity
        exact ⟨by linarith, hpos⟩
    obtain ⟨tstar, htstar_mem, htstar_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hd2_cont.continuousOn
    have hmin_all : ∀ t : ℝ, d2 tstar ≤ d2 t := fun t => by
      by_cases hw : w = 0
      · have hf : t - Int.floor t ∈ Icc (-B) B := by
          simp only [B, if_pos hw]
          exact ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
        have heq : γ (t - Int.floor t) = γ t := by
          rw [show t - ↑⌊t⌋ = t + ↑(-⌊t⌋) by push_cast; ring, hpi, hw]; simp
        have := htstar_min hf
        change d2 tstar ≤ d2 t
        have hd_eq : d2 (t - ↑⌊t⌋) = d2 t := by dsimp only [d2]; rw [heq]
        have h' : d2 tstar ≤ d2 (t - ↑⌊t⌋) := htstar_min hf
        linarith
      · by_cases htB : t ∈ Icc (-B) B
        · exact htstar_min htB
        · -- For |t| > B, |(γ t).1 - z.1| > √(d2 0), so d2 t > d2 0 ≥ d2 tstar!
          have hB_eq : B = (|z.1| + max M 0 + Real.sqrt (d2 0) + 2) / |w| + 2 := if_neg hw
          have htabs : B < |t| := by
            by_contra hle; push Not at hle; exact htB (abs_le.mp hle)
          have hfl_gt : (|z.1| + max M 0 + Real.sqrt (d2 0) + 2) / |w| < |(Int.floor t : ℝ)| := by
            have h1 : |t - Int.floor t| ≤ 1 := abs_le.mpr ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
            have h2 := abs_sub_abs_le_abs_sub t (Int.floor t)
            have h3 : |t| ≤ |(Int.floor t : ℝ)| + |t - Int.floor t| := by
              calc |t| = |(Int.floor t : ℝ) + (t - Int.floor t)| := by congr 1; ring
                _ ≤ _ := abs_add_le _ _
            linarith
          have hfw : |z.1| + max M 0 + Real.sqrt (d2 0) + 2 < |(Int.floor t : ℝ) * w| := by
            rw [abs_mul]; exact (div_lt_iff₀ (abs_pos.mpr hw)).mp hfl_gt
          have hf0 : t - Int.floor t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
          have h3 : |(γ (t - Int.floor t)).1| ≤ max M 0 :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (γ (t - Int.floor t))) (le_trans (hM _ hf0) (le_max_left _ _))
          have h1 : (γ t).1 = (γ (t - Int.floor t)).1 + (Int.floor t : ℝ) * w := by
            simpa [sub_add_cancel] using congrArg Prod.fst (hpi (t - Int.floor t) (Int.floor t))
          have hdiff : Real.sqrt (d2 0) < |(γ t).1 - z.1| := by
            have heq : (Int.floor t : ℝ) * w = ((γ t).1 - z.1) + z.1 - (γ (t - Int.floor t)).1 := by linarith
            have hb : |(Int.floor t : ℝ) * w| ≤ |(γ t).1 - z.1| + |z.1| + |(γ (t - Int.floor t)).1| := by
              rw [heq]
              calc |((γ t).1 - z.1) + z.1 - (γ (t - Int.floor t)).1|
                  ≤ |((γ t).1 - z.1) + z.1| + |(γ (t - Int.floor t)).1| := abs_sub _ _
                _ ≤ _ := by linarith [abs_add_le ((γ t).1 - z.1) z.1]
            linarith
          have hd_gt : d2 0 < d2 t := by
            have hsq : d2 0 < ((γ t).1 - z.1) ^ 2 := by
              have hnn : 0 ≤ d2 0 := by dsimp [d2]; positivity
              nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (d2 0), sq_abs ((γ t).1 - z.1)]
            dsimp [d2] at *; nlinarith [sq_nonneg ((γ t).2 - z.2)]
          exact le_trans (htstar_min h0_mem) hd_gt.le
    have hmin_loc : IsLocalMin d2 tstar := Filter.Eventually.of_forall hmin_all
    have hd2_deriv : HasDerivAt d2
        (2 * ((γ tstar).1 - z.1) * deriv (fun s => (γ s).1) tstar +
         2 * ((γ tstar).2 - z.2) * deriv (fun s => (γ s).2) tstar) tstar := by
      have h1 := ((hsm.fst.differentiable (by simp) tstar).hasDerivAt.sub_const z.1).pow 2
      have h2 := ((hsm.snd.differentiable (by simp) tstar).hasDerivAt.sub_const z.2).pow 2
      exact (h1.add h2).congr_deriv (by ring)
    have hperp : ((γ tstar).1 - z.1) * deriv (fun s => (γ s).1) tstar +
        ((γ tstar).2 - z.2) * deriv (fun s => (γ s).2) tstar = 0 := by
      have h0 : 2 * ((γ tstar).1 - z.1) * deriv (fun s => (γ s).1) tstar +
          2 * ((γ tstar).2 - z.2) * deriv (fun s => (γ s).2) tstar = 0 :=
        hmin_loc.hasDerivAt_eq_zero hd2_deriv
      linarith
    set q' := deriv (fun s => (γ s).1) tstar
    set p' := deriv (fun s => (γ s).2) tstar
    have hden_pos : 0 < q' ^ 2 + p' ^ 2 := by rcases himm tstar with h | h <;> positivity
    set c : ℝ := (-(z.1 - (γ tstar).1) * p' + (z.2 - (γ tstar).2) * q') / (q' ^ 2 + p' ^ 2)
    have hz_eq : z = tubMap γ (tstar, c) := by
      unfold tubMap normVec
      have h1 : z.1 = (γ tstar).1 + c * -p' := by
        dsimp [c]; field_simp [ne_of_gt hden_pos]
        have hp' : ((γ tstar).1 - z.1) * q' + ((γ tstar).2 - z.2) * p' = 0 := hperp
        linarith [congrArg (fun x => x * q') hp']
      have h2 : z.2 = (γ tstar).2 + c * q' := by
        dsimp [c]; field_simp [ne_of_gt hden_pos]
        have hp' : ((γ tstar).1 - z.1) * q' + ((γ tstar).2 - z.2) * p' = 0 := hperp
        linarith [congrArg (fun x => x * p') hp']
      exact Prod.ext h1 h2
    have hc_ne : c ≠ 0 := fun hc0 => hz ⟨tstar, by rw [hz_eq, hc0]; simp [tubMap]⟩
    -- Segment u ↦ tubMap γ (tstar, u * c) for u ∈ (0, 1] lies completely in (range γ)ᶜ!
    have hseg_sub : (fun u : ℝ => tubMap γ (tstar, u * c)) '' Ioc 0 1 ⊆ (range γ)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩ ⟨t', ht'⟩
      have hdist_sq : d2 t' < d2 tstar := by
        have h1 : (γ t').1 - z.1 = (u - 1) * (c * -p') := by
          have hf := congrArg Prod.fst ht'.symm
          have hz1 := congrArg Prod.fst hz_eq
          simp only [tubMap, normVec, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hf hz1
          linarith
        have h2 : (γ t').2 - z.2 = (u - 1) * (c * q') := by
          have hs := congrArg Prod.snd ht'.symm
          have hz2 := congrArg Prod.snd hz_eq
          simp only [tubMap, normVec, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hs hz2
          linarith
        have hts : d2 tstar = c ^ 2 * (q' ^ 2 + p' ^ 2) := by
          have hz1 := congrArg Prod.fst hz_eq; have hz2 := congrArg Prod.snd hz_eq
          simp only [tubMap, normVec, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hz1 hz2
          dsimp [d2]; rw [hz1, hz2]; ring
        have ht'_eq : d2 t' = (1 - u) ^ 2 * (c ^ 2 * (q' ^ 2 + p' ^ 2)) := by
          dsimp [d2]; rw [h1, h2]; ring
        rw [hts, ht'_eq]
        have hc2 : 0 < c ^ 2 * (q' ^ 2 + p' ^ 2) := by positivity
        have hlt1 : (1 - u) ^ 2 < 1 := by nlinarith [hu.1, hu.2]
        nlinarith [hc2, hlt1]
      linarith [hmin_all t']
    have hseg_conn : IsPreconnected ((fun u : ℝ => tubMap γ (tstar, u * c)) '' Ioc 0 1) :=
      (convex_Ioc 0 1).isPreconnected.image _
        (htub_cont.comp (continuous_const.prodMk (continuous_id.mul continuous_const))).continuousOn
    set u0 : ℝ := min (δ / (2 * |c|)) 1
    have hu0_mem : u0 ∈ Ioc 0 1 := ⟨lt_min (by positivity) zero_lt_one, min_le_right _ _⟩
    have hpt_sub : tubMap γ (tstar, u0 * c) ∈ (range γ)ᶜ := hseg_sub ⟨u0, hu0_mem, rfl⟩
    have hsame : connectedComponentIn (range γ)ᶜ z = connectedComponentIn (range γ)ᶜ (tubMap γ (tstar, u0 * c)) := by
      have hz_in : z ∈ (fun u : ℝ => tubMap γ (tstar, u * c)) '' Ioc 0 1 :=
        ⟨1, ⟨zero_lt_one, le_rfl⟩, by simpa using hz_eq.symm⟩
      exact connectedComponentIn_eq (hseg_conn.subset_connectedComponentIn hz_in hseg_sub ⟨u0, hu0_mem, rfl⟩)
    have huc_abs : |u0 * c| < δ := by
      rw [abs_mul, abs_of_pos hu0_mem.1]
      have := mul_le_mul_of_nonneg_right (min_le_left (δ / (2 * |c|)) 1) (abs_nonneg c)
      have hdiv : δ / (2 * |c|) * |c| = δ / 2 := by field_simp [ne_of_gt (abs_pos.mpr hc_ne)]
      linarith
    rcases lt_or_gt_of_ne hc_ne with hcn | hcp
    · right
      have hmem : tubMap γ (tstar, u0 * c) ∈ tubMap γ '' (univ ×ˢ Ioo (-δ) 0) :=
        ⟨(tstar, u0 * c), ⟨trivial, by linarith [(abs_lt.mp huc_abs).1], mul_neg_of_pos_of_neg hu0_mem.1 hcn⟩, rfl⟩
      have heq := connectedComponentIn_eq (hCneg_U hmem)
      exact show z ∈ Uneg from by
        change z ∈ connectedComponentIn (range γ)ᶜ (tubMap γ (0, -(δ / 2)))
        rw [heq, ← hsame]
        exact mem_connectedComponentIn hz
    · left
      have hmem : tubMap γ (tstar, u0 * c) ∈ tubMap γ '' (univ ×ˢ Ioo 0 δ) :=
        ⟨(tstar, u0 * c), ⟨trivial, mul_pos hu0_mem.1 hcp, (abs_lt.mp huc_abs).2⟩, rfl⟩
      have heq := connectedComponentIn_eq (hCpos_U hmem)
      exact show z ∈ Upos from by
        change z ∈ connectedComponentIn (range γ)ᶜ (tubMap γ (0, δ / 2))
        rw [heq, ← hsame]
        exact mem_connectedComponentIn hz

private lemma continuousAt_integral_angleIntegrand {γ : ℝ → ℝ × ℝ} {a b : ℝ} {y : ℝ × ℝ}
    (hsm : ContDiff ℝ ∞ γ)
    (hdisj : ∀ t ∈ Set.uIcc a b, γ t ≠ y) :
    ContinuousAt (fun w => ∫ t in a..b, angleIntegrand γ w t) y := by
  have hcomp : IsCompact (Set.uIcc a b) := isCompact_uIcc
  have hd_pos : ∃ d > 0, ∀ w ∈ ball y d, ∀ t ∈ Set.uIcc a b, d ≤ ‖γ t - w‖ := by
    obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn ⟨a, Set.left_mem_uIcc⟩ (hsm.continuous.sub continuous_const).norm.continuousOn
    set d₀ := ‖γ t₀ - y‖
    have hd₀ : 0 < d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj t₀ ht₀))
    refine ⟨d₀ / 2, by positivity, fun w hw t ht => ?_⟩
    have h1 : ‖γ t - y‖ ≥ d₀ := hmin ht
    have h2 : ‖w - y‖ < d₀ / 2 := by simpa [mem_ball, dist_eq_norm] using hw
    have htri : ‖γ t - y‖ ≤ ‖γ t - w‖ + ‖w - y‖ := by
      simpa using norm_add_le (γ t - w) (w - y)
    linarith
  obtain ⟨d, hd_pos, hd⟩ := hd_pos
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    ((hsm.snd.continuous_deriv (by simp)).prodMk (hsm.fst.continuous_deriv (by simp))).continuousOn
  set M' := max M 0
  have hden_ge : ∀ w ∈ ball y d, ∀ t ∈ Set.uIcc a b,
      d ^ 2 ≤ ((γ t).1 - w.1) ^ 2 + ((γ t).2 - w.2) ^ 2 := fun w hw t ht => by
    have h1 := hd w hw t ht
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    change d ≤ max |(γ t).1 - w.1| |(γ t).2 - w.2| at h1
    by_cases h : |(γ t).1 - w.1| ≤ |(γ t).2 - w.2|
    · rw [max_eq_right h] at h1; nlinarith [sq_abs ((γ t).2 - w.2), sq_nonneg ((γ t).1 - w.1)]
    · rw [max_eq_left (le_of_not_ge h)] at h1; nlinarith [sq_abs ((γ t).1 - w.1), sq_nonneg ((γ t).2 - w.2)]
  have hmeas_w : ∀ w ∈ ball y d, ContinuousOn (angleIntegrand γ w) (Set.uIcc a b) := fun w hw t ht => by
    unfold angleIntegrand
    have hq := (hsm.fst.continuous.sub (continuous_const (y := w.1))).mul (hsm.snd.continuous_deriv (by simp))
    have hp := (hsm.snd.continuous.sub (continuous_const (y := w.2))).mul (hsm.fst.continuous_deriv (by simp))
    have hd_c := ((hsm.fst.continuous.sub (continuous_const (y := w.1))).pow 2).add ((hsm.snd.continuous.sub (continuous_const (y := w.2))).pow 2)
    have hpos : 0 < ((γ t).1 - w.1) ^ 2 + ((γ t).2 - w.2) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hd_pos) (hden_ge w hw t ht)
    exact ((hq.sub hp).continuousAt.div hd_c.continuousAt (ne_of_gt hpos)).continuousWithinAt
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => 2 * M' / d) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hd_pos)] with w hw
    exact (hmeas_w w hw).aestronglyMeasurable measurableSet_uIcc |>.mono_set Set.uIoc_subset_uIcc
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hd_pos)] with w hw
    refine ae_of_all _ fun t ht => ?_
    have htu := Set.uIoc_subset_uIcc ht
    have hden := hden_ge w hw t htu
    have hdx : |(γ t).1 - w.1| ≤ Real.sqrt (((γ t).1 - w.1) ^ 2 + ((γ t).2 - w.2) ^ 2) :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg ((γ t).2 - w.2)])
    have hdy : |(γ t).2 - w.2| ≤ Real.sqrt (((γ t).1 - w.1) ^ 2 + ((γ t).2 - w.2) ^ 2) :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg ((γ t).1 - w.1)])
    have hsq_ge : d ≤ Real.sqrt (((γ t).1 - w.1) ^ 2 + ((γ t).2 - w.2) ^ 2) :=
      Real.le_sqrt_of_sq_le hden
    have hq'_bd : |deriv (fun s => (γ s).1) t| ≤ M' :=
      le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le (deriv (fun s => (γ s).2) t, deriv (fun s => (γ s).1) t))
        (le_trans (hM t htu) (le_max_left _ _))
    have hp'_bd : |deriv (fun s => (γ s).2) t| ≤ M' :=
      le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (deriv (fun s => (γ s).2) t, deriv (fun s => (γ s).1) t))
        (le_trans (hM t htu) (le_max_left _ _))
    set S := Real.sqrt (((γ t).1 - w.1) ^ 2 + ((γ t).2 - w.2) ^ 2)
    have hS_pos : 0 < S := lt_of_lt_of_le hd_pos hsq_ge
    have hden_pos : 0 < ((γ t).1 - w.1) ^ 2 + ((γ t).2 - w.2) ^ 2 := by nlinarith [sq_pos_of_pos hd_pos, hden]
    unfold angleIntegrand
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc |((γ t).1 - w.1) * deriv (fun s => (γ s).2) t - ((γ t).2 - w.2) * deriv (fun s => (γ s).1) t| /
          (((γ t).1 - w.1) ^ 2 + ((γ t).2 - w.2) ^ 2)
        ≤ (|((γ t).1 - w.1)| * |deriv (fun s => (γ s).2) t| + |((γ t).2 - w.2)| * |deriv (fun s => (γ s).1) t|) / (S ^ 2) := by
          rw [show S ^ 2 = ((γ t).1 - w.1) ^ 2 + ((γ t).2 - w.2) ^ 2 from Real.sq_sqrt hden_pos.le]
          gcongr
          calc |((γ t).1 - w.1) * deriv (fun s => (γ s).2) t - ((γ t).2 - w.2) * deriv (fun s => (γ s).1) t|
              ≤ |((γ t).1 - w.1) * deriv (fun s => (γ s).2) t| + |((γ t).2 - w.2) * deriv (fun s => (γ s).1) t| := abs_sub _ _
            _ = _ := by rw [abs_mul, abs_mul]
      _ ≤ (S * M' + S * M') / (S ^ 2) := by gcongr
      _ = 2 * M' / S := by field_simp [ne_of_gt hS_pos]; ring
      _ ≤ 2 * M' / d := div_le_div_of_nonneg_left (by positivity) hd_pos hsq_ge
  · refine ae_of_all _ fun t ht => ?_
    have htu := Set.uIoc_subset_uIcc ht
    have hden : ((γ t).1 - y.1) ^ 2 + ((γ t).2 - y.2) ^ 2 ≠ 0 := fun h0 => by
      have h1 : (γ t).1 = y.1 := by nlinarith [sq_nonneg ((γ t).1 - y.1), sq_nonneg ((γ t).2 - y.2)]
      have h2 : (γ t).2 = y.2 := by nlinarith [sq_nonneg ((γ t).1 - y.1), sq_nonneg ((γ t).2 - y.2)]
      exact hdisj t htu (Prod.ext h1 h2)
    unfold angleIntegrand
    exact (((continuous_const.sub continuous_fst).mul continuous_const).sub
      ((continuous_const.sub continuous_snd).mul continuous_const)).continuousAt.div
      (((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2)).continuousAt hden

/-- Exactness rules out contractible loops (`w ≠ 0`)! -/
theorem winding_ne_zero_of_exact_closed {γ : ℝ → ℝ × ℝ} {w : ℝ}
    (hsm : ContDiff ℝ ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t + (w, 0))
    (hinj : ∀ t₁ t₂, γ t₁ = γ t₂ → ∃ k : ℤ, t₁ = t₂ + k)
    (himm : ∀ t, deriv (fun s => (γ s).1) t ≠ 0 ∨ deriv (fun s => (γ s).2) t ≠ 0)
    (hexact : ∫ t in (0 : ℝ)..1, (γ t).2 * deriv (fun s => (γ s).1) t = 0) :
    w ≠ 0 := by
  intro hw; subst hw
  have hper0 : ∀ t, γ (t + 1) = γ t := fun t => by have := hper t; simpa [Prod.add_def] using this
  have hper' : ∀ t, γ (t + 1) = γ t + (0, 0) := fun t => by rw [hper0 t]; simp
  obtain ⟨δ, hδ_pos, _, hopen_p, hopen_m, htinj⟩ := exists_tubular_nbhd hsm hper' hinj himm
  obtain ⟨hUpos_open, hUneg_open, hcover, hCp_sub, hCm_sub⟩ :=
    compl_eq_union_two_components hsm hper' himm hδ_pos hopen_p hopen_m htinj
  obtain ⟨η, hη_pos, hη_le, hγ_ne, htend⟩ := local_jump_interval hsm (himm 0)
  -- Split wind γ = (1/2π) * (∫_{-η}^η + ∫_η^{1-η}) to see W₊ - W₋ = 1!
  have hper_ai : ∀ z t, angleIntegrand γ z (t + 1) = angleIntegrand γ z t := fun z t => by
    unfold angleIntegrand
    have hq : deriv (fun s => (γ s).1) (t + 1) = deriv (fun s => (γ s).1) t := by
      have h1 : (fun s => (γ (s + 1)).1) = fun s => (γ s).1 := funext fun s => congrArg Prod.fst (hper0 s)
      have := congrArg (fun f => deriv f t) h1
      simpa [deriv_comp_add_const (f := fun s => (γ s).1)] using this
    have hp : deriv (fun s => (γ s).2) (t + 1) = deriv (fun s => (γ s).2) t := by
      have h1 : (fun s => (γ (s + 1)).2) = fun s => (γ s).2 := funext fun s => congrArg Prod.snd (hper0 s)
      have := congrArg (fun f => deriv f t) h1
      simpa [deriv_comp_add_const (f := fun s => (γ s).2)] using this
    rw [hper0 t, hq, hp]
  have hwind_shift : ∀ z, z ∉ range γ →
      wind γ z = (1 / (2 * Real.pi)) * ((∫ t in (-η)..η, angleIntegrand γ z t) + (∫ t in η..(1 - η), angleIntegrand γ z t)) := by
    intro z hz
    unfold wind
    congr 1
    have hcont : Continuous (angleIntegrand γ z) := continuous_angleIntegrand hsm hz
    have hsh : ∫ t in (-η)..(1 - η), angleIntegrand γ z t = ∫ t in (0 : ℝ)..1, angleIntegrand γ z t := by
      have h := (show Function.Periodic (angleIntegrand γ z) 1 from hper_ai z).intervalIntegral_add_eq (-η) 0
      simpa only [zero_add, show -η + 1 = 1 - η by ring] using h
    rw [← hsh, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-η) η) (hcont.intervalIntegrable η (1 - η))]
  -- Show wind is constant on Upos and on Uneg!
  have hwind_const : ∀ z₀, z₀ ∉ range γ →
      ∀ z ∈ connectedComponentIn (range γ)ᶜ z₀, wind γ z = wind γ z₀ := by
    intro z₀ hz₀
    have hloc : IsLocallyConstant (fun z : ↥(range γ)ᶜ => wind γ z.1) := by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro c
      refine isOpen_iff_mem_nhds.mpr fun ⟨z, hz⟩ hzc => ?_
      -- Pick r small enough that ball z r ⊆ (range γ)ᶜ; then wind is constant on ball z r
      have hr_ex : ∃ r : ℝ, 0 < r ∧ ball z r ⊆ (range γ)ᶜ :=
        Metric.isOpen_iff.mp (by
          have hcl : IsClosed (range γ) := by
            have heq : range γ = γ '' Icc 0 1 := by
              ext y; constructor
              · rintro ⟨t, rfl⟩
                have hpi : ∀ u (m : ℤ), γ (u + m) = γ u := fun u m => by
                  induction m using Int.induction_on with
                  | zero => simp
                  | succ r ih => rw [show u + ↑(r + 1 : ℤ) = (u + ↑(r : ℤ)) + 1 by push_cast; ring, hper0, ih]
                  | pred r ih =>
                    have hp := hper0 (u + ↑(-(r : ℤ) - 1))
                    rw [show u + ↑(-(r : ℤ) - 1) + 1 = u + ↑(-(r : ℤ)) by push_cast; ring] at hp
                    exact hp.symm.trans ih
                exact ⟨t - Int.floor t, ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩,
                  by rw [show t - ↑⌊t⌋ = t + ↑(-⌊t⌋) by push_cast; ring, hpi]⟩
              · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
            rw [heq]; exact (isCompact_Icc.image hsm.continuous).isClosed
          exact hcl.isOpen_compl) z hz
      obtain ⟨r, hr_pos, hr_sub⟩ := hr_ex
      have hcont_on : ContinuousOn (wind γ) (ball z r) := fun y hy =>
        (continuousAt_const.mul (continuousAt_integral_angleIntegrand hsm (fun t _ ht => hr_sub hy ⟨t, ht⟩))).continuousWithinAt
      have heq_b : ∀ y ∈ ball z r, wind γ y = wind γ z := fun y hy => by
        by_contra hne
        have hconn : IsPreconnected ((wind γ) '' ball z r) := (convex_ball z r).isPreconnected.image _ hcont_on
        set mid := (wind γ y + wind γ z) / 2
        obtain ⟨k₁, hk₁⟩ := wind_eq_int hsm (by simpa using hper0 0) (fun t _ ht => hr_sub hy ⟨t, ht⟩)
        obtain ⟨k₂, hk₂⟩ := wind_eq_int hsm (by simpa using hper0 0) (fun t _ ht => hz ⟨t, ht⟩)
        have hne_int : k₁ ≠ k₂ := fun he => hne (by rw [hk₁, hk₂, he])
        set c₀ : ℝ := (min k₁ k₂ : ℤ) + 1 / 2
        have hlo : (min k₁ k₂ : ℝ) < c₀ := by dsimp [c₀]; push_cast; linarith
        have hhi : c₀ < (max k₁ k₂ : ℝ) := by
          have : (min k₁ k₂ : ℤ) + 1 ≤ max k₁ k₂ := Int.add_one_le_of_lt (by omega)
          have : (min k₁ k₂ : ℝ) + 1 ≤ (max k₁ k₂ : ℝ) := by exact_mod_cast this
          dsimp [c₀]; push_cast; linarith
        have hc_mem : c₀ ∈ (wind γ) '' ball z r := by
          rcases lt_or_gt_of_ne hne_int with hlt | hgt
          · have hmin : min k₁ k₂ = k₁ := min_eq_left hlt.le
            have hmax : max k₁ k₂ = k₂ := max_eq_right hlt.le
            exact hconn.Icc_subset ⟨y, hy, rfl⟩ ⟨z, mem_ball_self hr_pos, rfl⟩
              ⟨by rw [hk₁, ← hmin]; exact_mod_cast hlo.le, by rw [hk₂, ← hmax]; exact_mod_cast hhi.le⟩
          · have hmin : min k₁ k₂ = k₂ := min_eq_right hgt.le
            have hmax : max k₁ k₂ = k₁ := max_eq_left hgt.le
            exact hconn.Icc_subset ⟨z, mem_ball_self hr_pos, rfl⟩ ⟨y, hy, rfl⟩
              ⟨by rw [hk₂, ← hmin]; exact_mod_cast hlo.le, by rw [hk₁, ← hmax]; exact_mod_cast hhi.le⟩
        rcases hc_mem with ⟨w, hw, hwc⟩
        obtain ⟨k, hk⟩ := wind_eq_int hsm (by simpa using hper0 0) (fun t _ ht => hr_sub hw ⟨t, ht⟩)
        rw [hk] at hwc
        have hhalf : (k : ℝ) - (min k₁ k₂ : ℤ) = 1 / 2 := by dsimp [c₀] at hwc; linarith
        have h2 : (2 * (k - min k₁ k₂) : ℤ) = 1 := by
          have : ((2 * (k - min k₁ k₂) : ℤ) : ℝ) = (1 : ℝ) := by push_cast at hhalf ⊢; linarith
          exact_mod_cast this
        omega
      filter_upwards [(continuous_subtype_val.continuousAt (x := ⟨z, hz⟩)).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr_pos))] with w hw
      exact (heq_b w.1 hw).trans hzc
    intro z hz
    let C := connectedComponentIn (range γ)ᶜ z₀
    haveI : ConnectedSpace C := isConnected_iff_connectedSpace.mp ⟨⟨z₀, mem_connectedComponentIn hz₀⟩, isPreconnected_connectedComponentIn⟩
    let A : Set C := {x | wind γ x.1 = wind γ z₀}
    have hA_op : IsOpen A := (hloc.isOpen_fiber (wind γ z₀)).preimage (continuous_inclusion (connectedComponentIn_subset (range γ)ᶜ z₀))
    have hA_cl : IsClosed A := isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun x hx => by
      let y : ↥(range γ)ᶜ := ⟨x.1, connectedComponentIn_subset (range γ)ᶜ z₀ x.2⟩
      have hsub : {w : ↥(range γ)ᶜ | wind γ w.1 = wind γ y.1} ∈ 𝓝 y :=
        (hloc.isOpen_fiber (wind γ y.1)).mem_nhds rfl
      filter_upwards [(continuous_inclusion (connectedComponentIn_subset (range γ)ᶜ z₀)).continuousAt.preimage_mem_nhds hsub] with w hw
      intro hAw; exact hx (hw.symm.trans hAw)
    rcases isClopen_iff.mp ⟨hA_cl, hA_op⟩ with hemp | huniv
    · exfalso; have : (⟨z₀, mem_connectedComponentIn hz₀⟩ : C) ∈ A := rfl; rw [hemp] at this; exact this
    · exact show (⟨z, hz⟩ : C) ∈ A by rw [huniv]; trivial
  let Upos := connectedComponentIn (range γ)ᶜ (tubMap γ (0, δ / 2))
  let Uneg := connectedComponentIn (range γ)ᶜ (tubMap γ (0, -(δ / 2)))
  -- Wait: extract W₊ - W₋ = 1 using htend!
  set Wp := wind γ (tubMap γ (0, δ / 2))
  set Wm := wind γ (tubMap γ (0, -(δ / 2)))
  have hWp_eq : ∀ z ∈ Upos, wind γ z = Wp := hwind_const _ (connectedComponentIn_subset _ _ (mem_connectedComponentIn (by
    exact hCp_sub ⟨(0, δ / 2), ⟨trivial, by linarith, by linarith⟩, rfl⟩ |> fun _ =>
      connectedComponentIn_subset _ _ (by
        have := hCp_sub ⟨(0, δ / 2), ⟨trivial, by linarith, by linarith⟩, rfl⟩; exact this))))
  have hWm_eq : ∀ z ∈ Uneg, wind γ z = Wm := fun z hz =>
    hwind_const _ (connectedComponentIn_subset _ _ (hCm_sub ⟨(0, -(δ / 2)), ⟨trivial, by linarith, by linarith⟩, rfl⟩)) z hz
  have hdiff_eq : Wp - Wm = 1 := by
    -- Pick tail integral continuity at γ 0 (since η ≤ 1/4, γ t ≠ γ 0 on [η, 1 - η])!
    have htail_cont : ContinuousAt (fun z => ∫ t in η..(1 - η), angleIntegrand γ z t) (γ 0) :=
      continuousAt_integral_angleIntegrand hsm fun t ht he => by
        rw [Set.uIcc_of_le (by linarith [hη_le])] at ht
        obtain ⟨k, hk⟩ := hinj t 0 he
        have hk0 : (k : ℝ) = t := by linarith
        have h0lt : (0 : ℝ) < k := by linarith [ht.1]
        have hlt1 : (k : ℝ) < 1 := by linarith [ht.2]
        have : (0 : ℤ) < k := by exact_mod_cast h0lt
        have : k < (1 : ℤ) := by exact_mod_cast hlt1
        omega
    have hlim : Filter.Tendsto
        (fun ε : ℝ => wind γ (tubMap γ (0, ε)) - wind γ (tubMap γ (0, -ε)))
        (𝓝[>] 0) (𝓝 1) := by
      have hev : (fun ε : ℝ => wind γ (tubMap γ (0, ε)) - wind γ (tubMap γ (0, -ε))) =ᶠ[𝓝[>] 0]
          (fun ε : ℝ => (1 / (2 * Real.pi)) * (
            ((∫ t in (-η)..η, angleIntegrand γ (tubMap γ (0, ε)) t) -
             (∫ t in (-η)..η, angleIntegrand γ (tubMap γ (0, -ε)) t)) +
            ((∫ t in η..(1 - η), angleIntegrand γ (tubMap γ (0, ε)) t) -
             (∫ t in η..(1 - η), angleIntegrand γ (tubMap γ (0, -ε)) t)))) := by
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
        rw [hwind_shift _ (connectedComponentIn_subset _ _ (hCp_sub ⟨(0, ε), ⟨trivial, hε.1, hε.2⟩, rfl⟩)),
            hwind_shift _ (connectedComponentIn_subset _ _ (hCm_sub ⟨(0, -ε), ⟨trivial, by linarith [hε.2], by linarith [hε.1]⟩, rfl⟩))]
        ring
      refine Filter.Tendsto.congr' hev.symm ?_
      have ht1 : Filter.Tendsto (fun ε : ℝ => tubMap γ (0, ε)) (𝓝[>] 0) (𝓝 (γ 0)) := by
        have h : Continuous fun ε : ℝ => γ 0 + ε • normVec γ 0 := continuous_const.add (continuous_id.smul continuous_const)
        have h0 := (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [tubMap] using h0
      have ht2 : Filter.Tendsto (fun ε : ℝ => tubMap γ (0, -ε)) (𝓝[>] 0) (𝓝 (γ 0)) := by
        have h : Continuous fun ε : ℝ => γ 0 + (-ε) • normVec γ 0 := continuous_const.add (continuous_id.neg.smul continuous_const)
        have h0 := (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [tubMap] using h0
      have ht_tail : Filter.Tendsto (fun ε : ℝ =>
          (∫ t in η..(1 - η), angleIntegrand γ (tubMap γ (0, ε)) t) -
          (∫ t in η..(1 - η), angleIntegrand γ (tubMap γ (0, -ε)) t)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (htail_cont.tendsto.comp ht1).sub (htail_cont.tendsto.comp ht2)
      have htot := (htend.add ht_tail).const_mul (1 / (2 * Real.pi))
      have heq_c : (1 / (2 * Real.pi)) * (2 * Real.pi + 0) = 1 := by field_simp [Real.pi_ne_zero]; ring
      rwa [heq_c] at htot
    have hev_const : (fun ε : ℝ => wind γ (tubMap γ (0, ε)) - wind γ (tubMap γ (0, -ε))) =ᶠ[𝓝[>] 0]
        fun _ => Wp - Wm := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      rw [hWp_eq _ (hCp_sub ⟨(0, ε), ⟨trivial, hε.1, hε.2⟩, rfl⟩),
          hWm_eq _ (hCm_sub ⟨(0, -ε), ⟨trivial, by linarith [hε.2], by linarith [hε.1]⟩, rfl⟩)]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev_const.symm) hlim
  -- One of Wp, Wm is 0 (the unbounded component!), the other is ±1!
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsm.continuous.continuousOn
  set R₀ : ℝ := max M 0
  have hzero_out : ∀ z : ℝ × ℝ, R₀ < ‖z‖ → wind γ z = 0 := fun z hz =>
    wind_eq_zero_of_large (R := R₀) hsm (by simpa using hper0 0) (fun t ht => le_trans (hM t ht) (le_max_left _ _)) hz
  set R : ℝ := max R₀ (max M 0) + 2
  have hR_pos : 0 < R := by positivity
  have hrange_in : ∀ t : ℝ, |(γ t).1| < R ∧ |(γ t).2| < R := fun t => by
    have hpi : ∀ u (m : ℤ), γ (u + m) = γ u := fun u m => by
      induction m using Int.induction_on with
      | zero => simp
      | succ r ih => rw [show u + ↑(r + 1 : ℤ) = (u + ↑(r : ℤ)) + 1 by push_cast; ring, hper0, ih]
      | pred r ih =>
        have hp := hper0 (u + ↑(-(r : ℤ) - 1))
        rw [show u + ↑(-(r : ℤ) - 1) + 1 = u + ↑(-(r : ℤ)) by push_cast; ring] at hp
        exact hp.symm.trans ih
    have hf : t - Int.floor t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have heq : γ t = γ (t - Int.floor t) := by rw [show t - ↑⌊t⌋ = t + ↑(-⌊t⌋) by push_cast; ring, hpi]
    rw [heq]
    have hb := hM _ hf
    have h1 : |(γ (t - Int.floor t)).1| ≤ max M 0 :=
      le_trans (show |(γ (t - Int.floor t)).1| ≤ ‖γ (t - Int.floor t)‖ by simpa [Real.norm_eq_abs] using norm_fst_le (γ (t - Int.floor t))) (le_trans hb (le_max_left _ _))
    have h2 : |(γ (t - Int.floor t)).2| ≤ max M 0 :=
      le_trans (show |(γ (t - Int.floor t)).2| ≤ ‖γ (t - Int.floor t)‖ by simpa [Real.norm_eq_abs] using norm_snd_le (γ (t - Int.floor t))) (le_trans hb (le_max_left _ _))
    constructor <;> linarith [le_max_right R₀ (max M 0)]
  have hz_out : (R, (0 : ℝ)) ∈ (range γ)ᶜ := fun ⟨t, ht⟩ => by
    have := (hrange_in t).1; rw [ht] at this; simp [abs_of_pos hR_pos] at this
  have hwind_out : wind γ (R, 0) = 0 := hzero_out (R, 0) (by rw [Prod.norm_def]; simp [abs_of_pos hR_pos, max_eq_left hR_pos.le]; linarith [le_max_left R₀ (max M 0)])
  have hbox_zero : ∫ z in Icc (-R) R ×ˢ Icc (-R) R, wind γ z = 0 := by
    rw [wind_area_eq hR_pos.le hsm (by simpa using hper0 0)
      (fun t _ => by rw [Prod.norm_def]; exact max_le (hrange_in t).1.le (hrange_in t).2.le), hexact, neg_zero]
  have hrange_null : volume (range γ) = 0 := by
    have heq : range γ = γ '' Icc 0 1 := by
      ext y; constructor
      · rintro ⟨t, rfl⟩
        have hpi : ∀ u (m : ℤ), γ (u + m) = γ u := fun u m => by
          induction m using Int.induction_on with
          | zero => simp
          | succ r ih => rw [show u + ↑(r + 1 : ℤ) = (u + ↑(r : ℤ)) + 1 by push_cast; ring, hper0, ih]
          | pred r ih =>
            have hp := hper0 (u + ↑(-(r : ℤ) - 1))
            rw [show u + ↑(-(r : ℤ) - 1) + 1 = u + ↑(-(r : ℤ)) by push_cast; ring] at hp
            exact hp.symm.trans ih
        exact ⟨t - Int.floor t, ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩,
          by rw [show t - ↑⌊t⌋ = t + ↑(-⌊t⌋) by push_cast; ring, hpi]⟩
      · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
    rw [heq]
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hsm.fderiv_right (m := ∞) (by simp)).continuous.continuousOn
    set L' : ℝ := max L 0 + 1
    have hlip : LipschitzOnWith L'.toNNReal γ (Icc 0 1) :=
      (convex_Icc 0 1).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun t _ => hsm.differentiable (by simp) t)
        (fun t ht => by
          have := hL t ht
          have h1 : ‖fderiv ℝ γ t‖ ≤ L' := le_trans this (by linarith [le_max_left L 0])
          exact (Real.le_toNNReal_iff_coe_le (by positivity)).mpr h1)
    have hcov : ∀ N : ℕ, 0 < N → volume (γ '' Icc 0 1) ≤ ENNReal.ofReal (4 * L' ^ 2 / N) := by
      intro N hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast hN
      have hsub : γ '' Icc 0 1 ⊆ ⋃ k ∈ Finset.range N, closedBall (γ ((k : ℝ) / N)) (L' / N) := by
        rintro _ ⟨t, ht, rfl⟩
        by_cases ht1 : t = 1
        · subst ht1
          refine mem_biUnion (Finset.mem_range.mpr (Nat.sub_lt hN zero_lt_one)) ?_
          rw [mem_closedBall, dist_eq_norm]
          have := hlip.dist_le_mul 1 ht ((N - 1 : ℕ) / N : ℝ)
            ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le N 1) (by positivity)⟩
          rw [dist_eq_norm, Real.dist_eq, show (1 : ℝ) - ((N - 1 : ℕ) : ℝ) / N = 1 / N by
            rw [Nat.cast_sub hN]; field_simp [ne_of_gt hNp]; ring, abs_of_pos (by positivity)] at this
          simpa [Real.coe_toNNReal _ (by positivity : 0 ≤ L'), div_eq_mul_inv] using this
        · set k := Nat.floor (t * N)
          have hk_lt : k < N := by
            refine Nat.floor_lt (mul_nonneg ht.1 hNp.le) |>.mpr ?_
            have : t < 1 := lt_of_le_of_ne ht.2 ht1
            nlinarith
          refine mem_biUnion (Finset.mem_range.mpr hk_lt) ?_
          rw [mem_closedBall]
          have htk_mem : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
            ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk_lt.le) hNp.le⟩
          have hd := hlip.dist_le_mul t ht ((k : ℝ) / N) htk_mem
          have ht_dist : dist t ((k : ℝ) / N) ≤ 1 / N := by
            rw [Real.dist_eq, abs_of_nonneg (by
              have := Nat.floor_le (mul_nonneg ht.1 hNp.le)
              have := (div_le_iff₀ hNp).mpr this; linarith)]
            have := Nat.lt_floor_add_one (t * N)
            have := (lt_div_iff₀ hNp).mpr this
            have : t - (k : ℝ) / N ≤ 1 / N := by field_simp [ne_of_gt hNp] at *; linarith
            exact this
          calc dist (γ t) (γ ((k : ℝ) / N)) ≤ L' * dist t ((k : ℝ) / N) := by
                simpa [Real.coe_toNNReal _ (by positivity : 0 ≤ L')] using hd
            _ ≤ L' * (1 / N) := mul_le_mul_of_nonneg_left ht_dist (by positivity)
            _ = L' / N := by ring
      calc volume (γ '' Icc 0 1) ≤ volume (⋃ k ∈ Finset.range N, closedBall (γ ((k : ℝ) / N)) (L' / N)) := measure_mono hsub
        _ ≤ ∑ k ∈ Finset.range N, volume (closedBall (γ ((k : ℝ) / N)) (L' / N)) := measure_biUnion_finset_le _ _
        _ = ∑ _k ∈ Finset.range N, ENNReal.ofReal ((2 * (L' / N)) ^ 2) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [show closedBall (γ ((k : ℝ) / N)) (L' / N) =
                Icc ((γ ((k : ℝ) / N)).1 - L' / N) ((γ ((k : ℝ) / N)).1 + L' / N) ×ˢ
                Icc ((γ ((k : ℝ) / N)).2 - L' / N) ((γ ((k : ℝ) / N)).2 + L' / N) by
              ext ⟨x, y⟩; simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, mem_prod, mem_Icc, abs_le]
              constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩]
            rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
                ← ENNReal.ofReal_mul (by linarith [div_pos (by positivity : 0 < L') hNp])]
            congr 1; ring
        _ = ENNReal.ofReal (4 * L' ^ 2 / N) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [ne_of_gt hNp]; ring
    exact le_antisymm (ge_of_tendsto (by
      have h0 : Filter.Tendsto (fun N : ℕ => 4 * L' ^ 2 / (N : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact hcov N hN)) (zero_le)
  -- Contradiction: nonzero constant wind on nonempty open subset of (-R, R)², zero elsewhere!
  have hcase : (Wm = 0 ∧ Wp = 1 ∧ 0 < volume (Upos ∩ Icc (-R) R ×ˢ Icc (-R) R)) ∨
      (Wp = 0 ∧ Wm = -1 ∧ 0 < volume (Uneg ∩ Icc (-R) R ×ˢ Icc (-R) R)) := by
    have hmem_box : ∀ z ∈ Upos ∪ Uneg, wind γ z ≠ 0 → z ∈ Ioo (-R) R ×ˢ Ioo (-R) R := fun z _ hnz => by
      by_contra hnot
      have hge : R₀ < ‖z‖ := by
        rw [Prod.norm_def]
        by_contra hlt; push Not at hlt
        exact hnot ⟨abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt hlt (by dsimp [R]; linarith [le_max_left R₀ (max M 0)]))),
                    abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) (lt_of_le_of_lt hlt (by dsimp [R]; linarith [le_max_left R₀ (max M 0)])))⟩
      exact hnz (hzero_out z hge)
    have hz_in : (R, (0 : ℝ)) ∈ Upos ∪ Uneg := by rw [hcover]; exact hz_out
    rcases hz_in with hzP | hzN
    · right
      have hWp0 : Wp = 0 := (hWp_eq _ hzP).symm.trans hwind_out
      have hWm1 : Wm = -1 := by linarith
      refine ⟨hWp0, hWm1, ?_⟩
      have hU_sub : Uneg ⊆ Ioo (-R) R ×ˢ Ioo (-R) R := fun z hz => hmem_box z (Or.inr hz) (by rw [hWm_eq z hz, hWm1]; norm_num)
      have hne : Uneg.Nonempty := ⟨tubMap γ (0, -(δ / 2)), hCm_sub ⟨(0, -(δ / 2)), ⟨trivial, by linarith, by linarith⟩, rfl⟩⟩
      rw [Set.inter_eq_left.mpr (hU_sub.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))]
      exact hUneg_open.measure_pos volume hne
    · left
      have hWm0 : Wm = 0 := (hWm_eq _ hzN).symm.trans hwind_out
      have hWp1 : Wp = 1 := by linarith
      refine ⟨hWm0, hWp1, ?_⟩
      have hU_sub : Upos ⊆ Ioo (-R) R ×ˢ Ioo (-R) R := fun z hz => hmem_box z (Or.inl hz) (by rw [hWp_eq z hz, hWp1]; norm_num)
      have hne : Upos.Nonempty := ⟨tubMap γ (0, δ / 2), hCp_sub ⟨(0, δ / 2), ⟨trivial, by linarith, by linarith⟩, rfl⟩⟩
      rw [Set.inter_eq_left.mpr (hU_sub.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))]
      exact hUpos_open.measure_pos volume hne
  rcases hcase with ⟨hWm0, hWp1, hvol⟩ | ⟨hWp0, hWm1, hvol⟩
  · have hpos_int : ∫ z in Icc (-R) R ×ˢ Icc (-R) R, wind γ z =
        (volume (Upos ∩ Icc (-R) R ×ˢ Icc (-R) R)).toReal := by
      have hae : wind γ =ᵐ[volume.restrict (Icc (-R) R ×ˢ Icc (-R) R)]
          (Upos ∩ Icc (-R) R ×ˢ Icc (-R) R).indicator (fun _ => (1 : ℝ)) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' (isClosed_Icc.prod isClosed_Icc).measurableSet]
        filter_upwards [compl_mem_ae_iff.mpr hrange_null] with z hz hzb
        have hzc : z ∈ Upos ∪ Uneg := by rw [hcover]; exact hz
        rcases hzc with hzP | hzN
        · have hm : z ∈ Upos ∩ Icc (-R) R ×ˢ Icc (-R) R := ⟨hzP, hzb⟩
          rw [Set.indicator_of_mem hm, hWp_eq z hzP, hWp1]
        · by_cases hp : z ∈ Upos
          · have hm : z ∈ Upos ∩ Icc (-R) R ×ˢ Icc (-R) R := ⟨hp, hzb⟩
            rw [Set.indicator_of_mem hm, hWp_eq z hp, hWp1]
          · have hnm : z ∉ Upos ∩ Icc (-R) R ×ˢ Icc (-R) R := fun h => hp h.1
            rw [Set.indicator_of_notMem hnm, hWm_eq z hzN, hWm0]
      rw [integral_congr_ae hae, integral_indicator (hUpos_open.measurableSet.inter (isClosed_Icc.prod isClosed_Icc).measurableSet)]
      rw [Measure.restrict_restrict (hUpos_open.measurableSet.inter (isClosed_Icc.prod isClosed_Icc).measurableSet),
          Set.inter_eq_left.mpr Set.inter_subset_right, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [hpos_int] at hbox_zero
    have hfin : volume (Upos ∩ Icc (-R) R ×ˢ Icc (-R) R) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by
        rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
    exact (ENNReal.toReal_pos (ne_of_gt hvol) hfin).ne' hbox_zero
  · have hneg_int : ∫ z in Icc (-R) R ×ˢ Icc (-R) R, wind γ z =
        -(volume (Uneg ∩ Icc (-R) R ×ˢ Icc (-R) R)).toReal := by
      have hae : wind γ =ᵐ[volume.restrict (Icc (-R) R ×ˢ Icc (-R) R)]
          (Uneg ∩ Icc (-R) R ×ˢ Icc (-R) R).indicator (fun _ => (-1 : ℝ)) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' (isClosed_Icc.prod isClosed_Icc).measurableSet]
        filter_upwards [compl_mem_ae_iff.mpr hrange_null] with z hz hzb
        have hzc : z ∈ Upos ∪ Uneg := by rw [hcover]; exact hz
        rcases hzc with hzP | hzN
        · by_cases hn : z ∈ Uneg
          · have hm : z ∈ Uneg ∩ Icc (-R) R ×ˢ Icc (-R) R := ⟨hn, hzb⟩
            rw [Set.indicator_of_mem hm, hWm_eq z hn, hWm1]
          · have hnm : z ∉ Uneg ∩ Icc (-R) R ×ˢ Icc (-R) R := fun h => hn h.1
            rw [Set.indicator_of_notMem hnm, hWp_eq z hzP, hWp0]
        · have hm : z ∈ Uneg ∩ Icc (-R) R ×ˢ Icc (-R) R := ⟨hzN, hzb⟩
          rw [Set.indicator_of_mem hm, hWm_eq z hzN, hWm1]
      rw [integral_congr_ae hae, integral_indicator (hUneg_open.measurableSet.inter (isClosed_Icc.prod isClosed_Icc).measurableSet)]
      rw [Measure.restrict_restrict (hUneg_open.measurableSet.inter (isClosed_Icc.prod isClosed_Icc).measurableSet),
          Set.inter_eq_left.mpr Set.inter_subset_right, setIntegral_const, smul_eq_mul, mul_neg, mul_one, Measure.real]
    rw [hneg_int] at hbox_zero
    have hfin : volume (Uneg ∩ Icc (-R) R ×ˢ Icc (-R) R) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by
        rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
    exact (ENNReal.toReal_pos (ne_of_gt hvol) hfin).ne' (by linarith)

/-- Finite closed-form improper winding number for a curve with `γ(t+1) = γ(t) + (w, 0)` (`w ≠ 0`). -/
noncomputable def windInfAt (γ : ℝ → ℝ × ℝ) (N : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ((∫ t in (-N)..N, angleIntegrand γ z t) +
      Real.arctan (((γ (-N)).2 - z.2) / ((γ (-N)).1 - z.1)) -
      Real.arctan (((γ N).2 - z.2) / ((γ N).1 - z.1)))

private lemma windInfAt_eq_of_le {γ : ℝ → ℝ × ℝ} {N₁ N₂ : ℝ} {z : ℝ × ℝ}
    (hsm : ContDiff ℝ ∞ γ) (hz : z ∉ range γ) (hle : N₁ ≤ N₂) (hN₁ : 0 ≤ N₁)
    (hdisj : ∀ t : ℝ, N₁ ≤ |t| → (γ t).1 - z.1 ≠ 0) :
    windInfAt γ N₁ z = windInfAt γ N₂ z := by
  have hiM : IntervalIntegrable (angleIntegrand γ z) volume (-N₁) N₁ :=
    (continuous_angleIntegrand hsm hz).intervalIntegrable (-N₁) N₁
  have hiR : IntervalIntegrable (angleIntegrand γ z) volume N₁ N₂ :=
    (continuous_angleIntegrand hsm hz).intervalIntegrable N₁ N₂
  have hiL : IntervalIntegrable (angleIntegrand γ z) volume (-N₂) (-N₁) :=
    (continuous_angleIntegrand hsm hz).intervalIntegrable (-N₂) (-N₁)
  have hR_d : ∀ t ∈ Set.uIcc N₁ N₂,
      HasDerivAt (fun s => Real.arctan (((γ s).2 - z.2) / ((γ s).1 - z.1))) (angleIntegrand γ z t) t := by
    intro t ht; rw [Set.uIcc_of_le hle] at ht
    exact hasDerivAt_arctan_div ((hsm.fst.differentiable (by simp) t).hasDerivAt.sub_const _)
      ((hsm.snd.differentiable (by simp) t).hasDerivAt.sub_const _)
      (hdisj t (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1))
  have hL_d : ∀ t ∈ Set.uIcc (-N₂) (-N₁),
      HasDerivAt (fun s => Real.arctan (((γ s).2 - z.2) / ((γ s).1 - z.1))) (angleIntegrand γ z t) t := by
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    exact hasDerivAt_arctan_div ((hsm.fst.differentiable (by simp) t).hasDerivAt.sub_const _)
      ((hsm.snd.differentiable (by simp) t).hasDerivAt.sub_const _)
      (hdisj t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]))
  have hIR := intervalIntegral.integral_eq_sub_of_hasDerivAt hR_d hiR
  have hIL := intervalIntegral.integral_eq_sub_of_hasDerivAt hL_d hiL
  have hs1 := (intervalIntegral.integral_add_adjacent_intervals hiL hiM).symm
  have hs2 := (intervalIntegral.integral_add_adjacent_intervals (hiL.trans hiM) hiR).symm
  unfold windInfAt; rw [hs2, hs1, hIL, hIR]; ring

private lemma windInfAt_large_y {γ : ℝ → ℝ × ℝ} {w N : ℝ} {z : ℝ × ℝ}
    (hsm : ContDiff ℝ ∞ γ) (hper : ∀ t, γ (t + 1) = γ t + (w, 0)) (hw : 0 < w)
    (hN : 0 ≤ N) (hdisj : ∀ t : ℝ, N ≤ |t| → (γ t).1 - z.1 ≠ 0)
    (hy_ne : ∀ t : ℝ, (γ t).2 - z.2 ≠ 0)
    (hsgn : (∀ t, (γ t).2 < z.2) ∨ (∀ t, z.2 < (γ t).2)) :
    ((∀ t, (γ t).2 < z.2) → windInfAt γ N z = 1 / 2) ∧
    ((∀ t, z.2 < (γ t).2) → windInfAt γ N z = -(1 / 2)) := by
  have hz : z ∉ range γ := fun ⟨t, ht⟩ => hy_ne t (by rw [ht]; simp)
  have hpi : ∀ u (m : ℤ), γ (u + m) = γ u + (m * w, 0) := per_int hper
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hsm.continuous.continuousOn
  set M := max M₀ 0 + 1
  have hq_pos : Filter.Tendsto (fun t : ℝ => (γ t).1 - z.1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun t => ?_)
      ((tendsto_id.const_mul_atTop hw).atTop_add (tendsto_const_nhds (x := -(M + |z.1| + w))))
    have hf : t - Int.floor t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have h1 : (γ t).1 = (γ (t - Int.floor t)).1 + (Int.floor t : ℝ) * w := by
      simpa [sub_add_cancel] using congrArg Prod.fst (hpi (t - Int.floor t) (Int.floor t))
    have h2 : |(γ (t - Int.floor t)).1| ≤ M :=
      le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (γ (t - Int.floor t))) (le_trans (hM₀ _ hf) (by linarith [le_max_left M₀ 0]))
    have hfl : t - 1 < Int.floor t := by linarith [Int.lt_floor_add_one t]
    have := mul_le_mul_of_nonneg_right hfl.le hw.le
    change w * t + -(M + |z.1| + w) ≤ (γ t).1 - z.1
    rw [h1]; linarith [(abs_le.mp h2).1, le_abs_self z.1]
  have hq_neg : Filter.Tendsto (fun t : ℝ => (γ (-t)).1 - z.1) Filter.atTop Filter.atBot := by
    refine Filter.tendsto_atBot_mono (fun t => ?_)
      ((Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity : 0 < w))).atBot_add (tendsto_const_nhds (x := M + |z.1| + w)))
    have hf : -t - Int.floor (-t) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (-t)]⟩
    have h1 : (γ (-t)).1 = (γ (-t - Int.floor (-t))).1 + (Int.floor (-t) : ℝ) * w := by
      simpa [sub_add_cancel] using congrArg Prod.fst (hpi (-t - Int.floor (-t)) (Int.floor (-t)))
    have h2 : |(γ (-t - Int.floor (-t))).1| ≤ M :=
      le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (γ (-t - Int.floor (-t)))) (le_trans (hM₀ _ hf) (by linarith [le_max_left M₀ 0]))
    have hfl : (Int.floor (-t) : ℝ) ≤ -t := Int.floor_le (-t)
    have := mul_le_mul_of_nonneg_right hfl hw.le
    change (γ (-t)).1 - z.1 ≤ -(w * t) + (M + |z.1| + w)
    rw [h1]; linarith [(abs_le.mp h2).2, neg_le_abs z.1]
  have hp_bd : ∀ t : ℝ, |(γ t).2 - z.2| ≤ M + |z.2| := fun t => by
    have hf : t - Int.floor t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have h1 : (γ t).2 = (γ (t - Int.floor t)).2 := by
      simpa [sub_add_cancel] using congrArg Prod.snd (hpi (t - Int.floor t) (Int.floor t))
    have h2 : |(γ (t - Int.floor t)).2| ≤ M :=
      le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le (γ (t - Int.floor t))) (le_trans (hM₀ _ hf) (by linarith [le_max_left M₀ 0]))
    rw [h1]; linarith [abs_sub (γ (t - Int.floor t)).2 z.2]
  have hval : ∀ t : ℝ, N ≤ t →
      windInfAt γ t z = (1 / (2 * Real.pi)) *
        (-Real.arctan (((γ t).1 - z.1) / ((γ t).2 - z.2)) + Real.arctan (((γ (-t)).1 - z.1) / ((γ (-t)).2 - z.2)) +
          Real.arctan (((γ (-t)).2 - z.2) / ((γ (-t)).1 - z.1)) - Real.arctan (((γ t).2 - z.2) / ((γ t).1 - z.1))) := by
    intro t ht
    unfold windInfAt
    have hEq : ∀ s ∈ Set.uIcc (-t) t,
        HasDerivAt (fun u => -Real.arctan (((γ u).1 - z.1) / ((γ u).2 - z.2))) (angleIntegrand γ z s) s := fun s _ =>
      hasDerivAt_neg_arctan_div ((hsm.fst.differentiable (by simp) s).hasDerivAt.sub_const _)
        ((hsm.snd.differentiable (by simp) s).hasDerivAt.sub_const _) (hy_ne s)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hEq ((continuous_angleIntegrand hsm hz).intervalIntegrable _ _)]
    ring
  have hconst_ev : ∀ᶠ t : ℝ in Filter.atTop, windInfAt γ t z = windInfAt γ N z := by
    filter_upwards [Filter.eventually_ge_atTop N] with t ht
    exact (windInfAt_eq_of_le hsm hz ht hN hdisj).symm
  have hdiv_zero_pos : Filter.Tendsto (fun t : ℝ => ((γ t).2 - z.2) / ((γ t).1 - z.1)) Filter.atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun t => (M + |z.2|) / ((γ t).1 - z.1))
      (by filter_upwards [hq_pos.eventually_gt_atTop 0] with t ht
          rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
          exact div_le_div_of_nonneg_right (hp_bd t) ht.le)
      (tendsto_const_nhds.div_atTop hq_pos)
  have hdiv_zero_neg : Filter.Tendsto (fun t : ℝ => ((γ (-t)).2 - z.2) / ((γ (-t)).1 - z.1)) Filter.atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun t => (M + |z.2|) / -((γ (-t)).1 - z.1))
      (by filter_upwards [hq_neg.eventually_lt_atBot 0] with t ht
          rw [Real.norm_eq_abs, abs_div, abs_of_neg ht]
          exact div_le_div_of_nonneg_right (hp_bd (-t)) (by linarith))
      (tendsto_const_nhds.div_atTop (Filter.tendsto_neg_atBot_atTop.comp hq_neg))
  refine ⟨fun hlt => ?_, fun hgt => ?_⟩
  · have hM2_pos : 0 < M + |z.2| := by linarith [abs_nonneg z.2, (show 0 < M by positivity)]
    have h1 : Filter.Tendsto (fun t : ℝ => ((γ t).1 - z.1) / ((γ t).2 - z.2)) Filter.atTop Filter.atBot :=
      Filter.tendsto_atBot_mono' Filter.atTop
        (by filter_upwards [hq_pos.eventually_gt_atTop 0] with t ht
            have hneg : (γ t).2 - z.2 < 0 := sub_neg.mpr (hlt t)
            have hlo : -(M + |z.2|) ≤ (γ t).2 - z.2 := (abs_le.mp (hp_bd t)).1
            have hpos : 0 < -((γ t).2 - z.2) := by linarith
            change ((γ t).1 - z.1) / ((γ t).2 - z.2) ≤ -(((γ t).1 - z.1) / (M + |z.2|))
            rw [div_eq_mul_inv, show -(((γ t).1 - z.1) / (M + |z.2|)) = ((γ t).1 - z.1) * -((M + |z.2|)⁻¹) by ring]
            have hinv : ((γ t).2 - z.2)⁻¹ ≤ -((M + |z.2|)⁻¹) := by
              rw [show ((γ t).2 - z.2)⁻¹ = -((-((γ t).2 - z.2))⁻¹) by field_simp [ne_of_lt hneg]]
              exact neg_le_neg (inv_anti₀ hpos (by linarith))
            exact mul_le_mul_of_nonneg_left hinv ht.le)
        (Filter.tendsto_neg_atTop_atBot.comp (hq_pos.atTop_div_const hM2_pos))
    have h2 : Filter.Tendsto (fun t : ℝ => ((γ (-t)).1 - z.1) / ((γ (-t)).2 - z.2)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono' Filter.atTop
        (by filter_upwards [hq_neg.eventually_lt_atBot 0] with t ht
            have hneg : (γ (-t)).2 - z.2 < 0 := sub_neg.mpr (hlt (-t))
            have hlo : -(M + |z.2|) ≤ (γ (-t)).2 - z.2 := (abs_le.mp (hp_bd (-t))).1
            have hpos : 0 < -((γ (-t)).2 - z.2) := by linarith
            change -(((γ (-t)).1 - z.1) * (M + |z.2|)⁻¹) ≤ ((γ (-t)).1 - z.1) / ((γ (-t)).2 - z.2)
            rw [div_eq_mul_inv, show -(((γ (-t)).1 - z.1) * (M + |z.2|)⁻¹) = ((γ (-t)).1 - z.1) * -((M + |z.2|)⁻¹) by ring]
            have hinv : ((γ (-t)).2 - z.2)⁻¹ ≤ -((M + |z.2|)⁻¹) := by
              rw [show ((γ (-t)).2 - z.2)⁻¹ = -((-((γ (-t)).2 - z.2))⁻¹) by field_simp [ne_of_lt hneg]]
              exact neg_le_neg (inv_anti₀ hpos (by linarith))
            exact mul_le_mul_of_nonpos_left hinv ht.le)
        (Filter.tendsto_neg_atBot_atTop.comp (hq_neg.atBot_div_const hM2_pos))
    have hlim : Filter.Tendsto (fun t : ℝ => windInfAt γ t z) Filter.atTop (𝓝 (1 / 2)) := by
      have hev : (fun t : ℝ => windInfAt γ t z) =ᶠ[Filter.atTop]
          fun t : ℝ => (1 / (2 * Real.pi)) *
            (-Real.arctan (((γ t).1 - z.1) / ((γ t).2 - z.2)) +
              Real.arctan (((γ (-t)).1 - z.1) / ((γ (-t)).2 - z.2)) +
              Real.arctan (((γ (-t)).2 - z.2) / ((γ (-t)).1 - z.1)) -
              Real.arctan (((γ t).2 - z.2) / ((γ t).1 - z.1))) := by
        filter_upwards [Filter.eventually_ge_atTop N] with t ht; exact hval t ht
      refine Filter.Tendsto.congr' hev.symm ?_
      have htot := (((((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1).neg).add
        ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2)).add
        (Real.continuous_arctan.continuousAt.tendsto.comp hdiv_zero_neg)).sub
        (Real.continuous_arctan.continuousAt.tendsto.comp hdiv_zero_pos) |>.const_mul (1 / (2 * Real.pi))
      have heq_c : (1 / (2 * Real.pi)) * (-( -(Real.pi / 2)) + Real.pi / 2 + Real.arctan 0 - Real.arctan 0) = 1 / 2 := by
        rw [Real.arctan_zero]; field_simp [Real.pi_ne_zero]; ring
      rwa [heq_c] at htot
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hconst_ev)) hlim
  · have hM2_pos : 0 < M + |z.2| := by linarith [abs_nonneg z.2, (show 0 < M by positivity)]
    have h1 : Filter.Tendsto (fun t : ℝ => ((γ t).1 - z.1) / ((γ t).2 - z.2)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono' _
        (by filter_upwards [hq_pos.eventually_gt_atTop 0] with t ht
            have hpos : 0 < (γ t).2 - z.2 := sub_pos.mpr (hgt t)
            have hhi : (γ t).2 - z.2 ≤ M + |z.2| := (abs_le.mp (hp_bd t)).2
            exact div_le_div_of_nonneg_left ht.le hpos hhi)
        (hq_pos.atTop_div_const hM2_pos)
    have h2 : Filter.Tendsto (fun t : ℝ => ((γ (-t)).1 - z.1) / ((γ (-t)).2 - z.2)) Filter.atTop Filter.atBot :=
      Filter.tendsto_atBot_mono' _
        (by filter_upwards [hq_neg.eventually_lt_atBot 0] with t ht
            have hpos : 0 < (γ (-t)).2 - z.2 := sub_pos.mpr (hgt (-t))
            have hhi : (γ (-t)).2 - z.2 ≤ M + |z.2| := (abs_le.mp (hp_bd (-t))).2
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonpos_left (inv_anti₀ hpos hhi) ht.le)
        (hq_neg.atBot_div_const hM2_pos)
    have hlim : Filter.Tendsto (fun t : ℝ => windInfAt γ t z) Filter.atTop (𝓝 (-(1 / 2))) := by
      have hev : (fun t : ℝ => windInfAt γ t z) =ᶠ[Filter.atTop]
          fun t : ℝ => (1 / (2 * Real.pi)) *
            (-Real.arctan (((γ t).1 - z.1) / ((γ t).2 - z.2)) +
              Real.arctan (((γ (-t)).1 - z.1) / ((γ (-t)).2 - z.2)) +
              Real.arctan (((γ (-t)).2 - z.2) / ((γ (-t)).1 - z.1)) -
              Real.arctan (((γ t).2 - z.2) / ((γ t).1 - z.1))) := by
        filter_upwards [Filter.eventually_ge_atTop N] with t ht; exact hval t ht
      refine Filter.Tendsto.congr' hev.symm ?_
      have htot := (((((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).neg).add
        ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2)).add
        (Real.continuous_arctan.continuousAt.tendsto.comp hdiv_zero_neg)).sub
        (Real.continuous_arctan.continuousAt.tendsto.comp hdiv_zero_pos) |>.const_mul (1 / (2 * Real.pi))
      have heq_c : (1 / (2 * Real.pi)) * (-(Real.pi / 2) + -(Real.pi / 2) + Real.arctan 0 - Real.arctan 0) = -(1 / 2) := by
        rw [Real.arctan_zero]; field_simp [Real.pi_ne_zero]; ring
      rwa [heq_c] at htot
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hconst_ev)) hlim

private lemma hasDerivAt_ai_x {γ : ℝ → ℝ × ℝ} {z : ℝ × ℝ} {t : ℝ}
    (hden : ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2 ≠ 0) :
    HasDerivAt (fun x => angleIntegrand γ (x, z.2) t)
      ((deriv (fun s => (γ s).2) t * (((γ t).1 - z.1) ^ 2 - ((γ t).2 - z.2) ^ 2) -
        2 * ((γ t).1 - z.1) * ((γ t).2 - z.2) * deriv (fun s => (γ s).1) t) /
       (((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2) ^ 2) z.1 := by
  unfold angleIntegrand
  have h1 : HasDerivAt (fun x => (γ t).1 - x) (-1) z.1 := (hasDerivAt_id z.1).const_sub _
  have hnum := (h1.mul_const (deriv (fun s => (γ s).2) t)).sub_const (((γ t).2 - z.2) * deriv (fun s => (γ s).1) t)
  have hd := (h1.pow 2).add_const (((γ t).2 - z.2) ^ 2)
  exact (hnum.div hd hden).congr_deriv (by
    simp only [Pi.pow_apply]; field_simp [hden]; ring)

private lemma hasDerivAt_ai_y {γ : ℝ → ℝ × ℝ} {z : ℝ × ℝ} {t : ℝ}
    (hden : ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2 ≠ 0) :
    HasDerivAt (fun y => angleIntegrand γ (z.1, y) t)
      ((deriv (fun s => (γ s).1) t * (((γ t).1 - z.1) ^ 2 - ((γ t).2 - z.2) ^ 2) +
        2 * ((γ t).1 - z.1) * ((γ t).2 - z.2) * deriv (fun s => (γ s).2) t) /
       (((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2) ^ 2) z.2 := by
  unfold angleIntegrand
  have h2 : HasDerivAt (fun y => (γ t).2 - y) (-1) z.2 := (hasDerivAt_id z.2).const_sub _
  have hnum := (h2.mul_const (deriv (fun s => (γ s).1) t)).const_sub (((γ t).1 - z.1) * deriv (fun s => (γ s).2) t)
  have hd := (h2.pow 2).const_add (((γ t).1 - z.1) ^ 2)
  exact (hnum.div hd hden).congr_deriv (by
    simp only [Pi.pow_apply]; field_simp [hden]; ring)

private lemma hasDerivAt_tail_x {γ : ℝ → ℝ × ℝ} {z : ℝ × ℝ} {t : ℝ}
    (hq : (γ t).1 - z.1 ≠ 0) :
    HasDerivAt (fun x => Real.arctan (((γ t).2 - z.2) / ((γ t).1 - x)))
      (((γ t).2 - z.2) / (((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2)) z.1 := by
  have hd := (((hasDerivAt_id z.1).const_sub (γ t).1).inv hq |>.const_mul ((γ t).2 - z.2)).arctan
  have heq : (fun x => Real.arctan (((γ t).2 - z.2) / ((γ t).1 - x))) =
      fun x => Real.arctan (((γ t).2 - z.2) * ((γ t).1 - x)⁻¹) := funext fun x => by rw [div_eq_mul_inv]
  rw [heq]; exact hd.congr_deriv (by simp only [Pi.inv_apply, id_eq]; field_simp [hq])

private lemma hasDerivAt_tail_y {γ : ℝ → ℝ × ℝ} {z : ℝ × ℝ} {t : ℝ}
    (hq : (γ t).1 - z.1 ≠ 0) :
    HasDerivAt (fun y => Real.arctan (((γ t).2 - y) / ((γ t).1 - z.1)))
      (-((γ t).1 - z.1) / (((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2)) z.2 := by
  have hd := (((hasDerivAt_id z.2).const_sub (γ t).2).div_const ((γ t).1 - z.1)).arctan
  exact hd.congr_deriv (by dsimp only [id_eq]; field_simp [hq])

private lemma windInfAt_const_on_ball {γ : ℝ → ℝ × ℝ} {N r : ℝ} {z₀ : ℝ × ℝ}
    (hsm : ContDiff ℝ ∞ γ) (hN : 0 ≤ N) (hr : 0 < r)
    (hsub : ball z₀ r ⊆ (range γ)ᶜ)
    (hdisj : ∀ z ∈ ball z₀ r, ∀ t : ℝ, N ≤ |t| → (γ t).1 - z.1 ≠ 0) :
    ∀ z ∈ ball z₀ r, windInfAt γ N z = windInfAt γ N z₀ := by
  -- Step 1: Differentiate x ↦ windInfAt γ N (x, y) to get 0!
  have hdx0 : ∀ z ∈ ball z₀ r, HasDerivAt (fun x => windInfAt γ N (x, z.2)) 0 z.1 := by
    intro z hz
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
    have hcomp : IsCompact (Icc (-N) N ×ˢ closedBall z.1 (ρ / 2)) := isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨⟨t0, x0⟩, hm0, hmin⟩ := hcomp.exists_isMinOn
      ⟨(0, z.1), ⟨by linarith, by linarith⟩, mem_closedBall_self (by positivity)⟩
      (f := fun p : ℝ × ℝ => ‖γ p.1 - (p.2, z.2)‖)
      ((hsm.continuous.comp continuous_fst).sub (continuous_snd.prodMk continuous_const)).norm.continuousOn
    set d := ‖γ t0 - (x0, z.2)‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr fun he =>
      hsub (hρ_sub (mem_ball.mpr (by
        have : dist x0 z.1 ≤ ρ / 2 := mem_closedBall.mp hm0.2
        rw [Prod.dist_eq, dist_self]; simp [max_eq_left dist_nonneg]; linarith))) ⟨t0, he⟩)
    have hden_ge : ∀ x ∈ ball z.1 (ρ / 2), ∀ t ∈ Icc (-N) N,
        d ^ 2 ≤ ((γ t).1 - x) ^ 2 + ((γ t).2 - z.2) ^ 2 := fun x hx t ht => by
      have h1 : d ≤ ‖γ t - (x, z.2)‖ := hmin (a := (t, x)) ⟨ht, ball_subset_closedBall hx⟩
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub] at h1
      by_cases h : |(γ t).1 - x| ≤ |(γ t).2 - z.2|
      · rw [max_eq_right h] at h1; nlinarith [sq_abs ((γ t).2 - z.2), sq_nonneg ((γ t).1 - x)]
      · rw [max_eq_left (le_of_not_ge h)] at h1; nlinarith [sq_abs ((γ t).1 - x), sq_nonneg ((γ t).2 - z.2)]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hsm.snd.continuous_deriv (by simp)).prodMk (hsm.fst.continuous_deriv (by simp))).continuousOn
    set M' := max M 0
    have hint_d : HasDerivAt (fun x => ∫ t in (-N)..N, angleIntegrand γ (x, z.2) t)
        (((γ N).2 - z.2) / (((γ N).1 - z.1) ^ 2 + ((γ N).2 - z.2) ^ 2) -
         ((γ (-N)).2 - z.2) / (((γ (-N)).1 - z.1) ^ 2 + ((γ (-N)).2 - z.2) ^ 2)) z.1 := by
      let F' : ℝ → ℝ → ℝ := fun x t =>
        (deriv (fun s => (γ s).2) t * (((γ t).1 - x) ^ 2 - ((γ t).2 - z.2) ^ 2) -
         2 * ((γ t).1 - x) * ((γ t).2 - z.2) * deriv (fun s => (γ s).1) t) /
        (((γ t).1 - x) ^ 2 + ((γ t).2 - z.2) ^ 2) ^ 2
      have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun x t => angleIntegrand γ (x, z.2) t) (F' := F')
        (bound := fun _ => 2 * M' / d ^ 2)
        (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < ρ / 2)))
        (by filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < ρ / 2))] with x hx
            have hxm : (x, z.2) ∈ ball z₀ r := hρ_sub (mem_ball.mpr (by
              rw [Prod.dist_eq, dist_self]; simp [max_eq_left dist_nonneg]; linarith [mem_ball.mp hx]))
            exact (continuous_angleIntegrand hsm (hsub hxm)).aestronglyMeasurable)
        ((continuous_angleIntegrand hsm (hsub hz)).intervalIntegrable (-N) N)
        (by
          have hq' := hsm.fst.continuous_deriv (by simp)
          have hp' := hsm.snd.continuous_deriv (by simp)
          have hnum := (hp'.mul (((hsm.fst.continuous.sub (continuous_const (y := z.1))).pow 2).sub ((hsm.snd.continuous.sub (continuous_const (y := z.2))).pow 2))).sub
            ((((continuous_const (y := (2 : ℝ))).mul (hsm.fst.continuous.sub (continuous_const (y := z.1)))).mul (hsm.snd.continuous.sub (continuous_const (y := z.2)))).mul hq')
          have hden := (((hsm.fst.continuous.sub (continuous_const (y := z.1))).pow 2).add ((hsm.snd.continuous.sub (continuous_const (y := z.2))).pow 2)).pow 2
          exact (hnum.div hden fun t => by
            by_contra h0
            have hsq : ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2 = 0 := sq_eq_zero_iff.mp h0
            exact hsub hz ⟨t, Prod.ext (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])
                                       (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])⟩).aestronglyMeasurable)
        (ae_of_all _ fun t ht x hx => by
            have htu : t ∈ Icc (-N) N := by rw [Set.uIoc_of_le (by linarith)] at ht; exact ⟨ht.1.le, ht.2⟩
            have hD := hden_ge x hx t htu
            set D := ((γ t).1 - x) ^ 2 + ((γ t).2 - z.2) ^ 2
            have hD_pos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hd_pos) hD
            have hq'_bd : |deriv (fun s => (γ s).1) t| ≤ M' :=
              le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le (deriv (fun s => (γ s).2) t, deriv (fun s => (γ s).1) t)) (le_trans (hM t htu) (le_max_left _ _))
            have hp'_bd : |deriv (fun s => (γ s).2) t| ≤ M' :=
              le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (deriv (fun s => (γ s).2) t, deriv (fun s => (γ s).1) t)) (le_trans (hM t htu) (le_max_left _ _))
            have ha1 : |((γ t).1 - x) ^ 2 - ((γ t).2 - z.2) ^ 2| ≤ D :=
              abs_le.mpr ⟨by dsimp [D]; nlinarith [sq_nonneg ((γ t).1 - x)], by dsimp [D]; nlinarith [sq_nonneg ((γ t).2 - z.2)]⟩
            have ha2 : |2 * ((γ t).1 - x) * ((γ t).2 - z.2)| ≤ D := by
              rw [show 2 * ((γ t).1 - x) * ((γ t).2 - z.2) = 2 * (((γ t).1 - x) * ((γ t).2 - z.2)) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
              dsimp [D]; nlinarith [sq_nonneg (|((γ t).1 - x)| - |((γ t).2 - z.2)|), abs_mul ((γ t).1 - x) ((γ t).2 - z.2),
                sq_abs ((γ t).1 - x), sq_abs ((γ t).2 - z.2)]
            dsimp [F']; rw [abs_div, abs_of_pos (by positivity : 0 < D ^ 2)]
            calc |deriv (fun s => (γ s).2) t * (((γ t).1 - x) ^ 2 - ((γ t).2 - z.2) ^ 2) -
                  2 * ((γ t).1 - x) * ((γ t).2 - z.2) * deriv (fun s => (γ s).1) t| / D ^ 2
                ≤ (|deriv (fun s => (γ s).2) t| * |((γ t).1 - x) ^ 2 - ((γ t).2 - z.2) ^ 2| +
                   |2 * ((γ t).1 - x) * ((γ t).2 - z.2)| * |deriv (fun s => (γ s).1) t|) / D ^ 2 := by
                  gcongr; calc _ ≤ |_| + |_| := abs_sub _ _
                    _ = _ := by rw [abs_mul, abs_mul]
              _ ≤ (M' * D + D * M') / D ^ 2 := by gcongr
              _ = 2 * M' / D := by field_simp [ne_of_gt hD_pos]; ring
              _ ≤ 2 * M' / d ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hD)
        (intervalIntegrable_const (μ := volume))
        (ae_of_all _ fun t ht x hx => by
            have htu : t ∈ Icc (-N) N := by rw [Set.uIoc_of_le (by linarith)] at ht; exact ⟨ht.1.le, ht.2⟩
            exact hasDerivAt_ai_x (z := (x, z.2)) (ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hd_pos) (hden_ge x hx t htu))))).2
      have hftc : ∫ t in (-N)..N, F' z.1 t =
          ((γ N).2 - z.2) / (((γ N).1 - z.1) ^ 2 + ((γ N).2 - z.2) ^ 2) -
          ((γ (-N)).2 - z.2) / (((γ (-N)).1 - z.1) ^ 2 + ((γ (-N)).2 - z.2) ^ 2) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ((γ t).2 - z.2) / (((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2))
          (fun t _ => ?_) ?_
        · have hD : ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2 ≠ 0 := fun h0 =>
            hsub hz ⟨t, Prod.ext (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])
                                 (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])⟩
          have hd1 := (hsm.fst.differentiable (by simp) t).hasDerivAt.sub_const z.1
          have hd2 := (hsm.snd.differentiable (by simp) t).hasDerivAt.sub_const z.2
          have h := hd2.div ((hd1.pow 2).add (hd2.pow 2)) hD
          exact h.congr_deriv (by dsimp [F']; field_simp [hD]; ring)
        · have hq' := hsm.fst.continuous_deriv (by simp)
          have hp' := hsm.snd.continuous_deriv (by simp)
          have hnum := (hp'.mul (((hsm.fst.continuous.sub (continuous_const (y := z.1))).pow 2).sub ((hsm.snd.continuous.sub (continuous_const (y := z.2))).pow 2))).sub
            ((((continuous_const (y := (2 : ℝ))).mul (hsm.fst.continuous.sub (continuous_const (y := z.1)))).mul (hsm.snd.continuous.sub (continuous_const (y := z.2)))).mul hq')
          have hden := (((hsm.fst.continuous.sub (continuous_const (y := z.1))).pow 2).add ((hsm.snd.continuous.sub (continuous_const (y := z.2))).pow 2)).pow 2
          exact (hnum.div hden fun t => by
            by_contra h0
            have hsq : ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2 = 0 := sq_eq_zero_iff.mp h0
            exact hsub hz ⟨t, Prod.ext (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])
                                       (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])⟩).intervalIntegrable (-N) N
      rwa [hftc] at hleib
    unfold windInfAt
    have h1 := hasDerivAt_tail_x (z := z) (hdisj z hz (-N) (by rw [abs_neg, abs_of_nonneg hN]))
    have h2 := hasDerivAt_tail_x (z := z) (hdisj z hz N (by rw [abs_of_nonneg hN]))
    have htot := ((hint_d.add h1).sub h2).const_mul (1 / (2 * Real.pi))
    have h0 : (1 / (2 * Real.pi)) *
        ((((γ N).2 - z.2) / (((γ N).1 - z.1) ^ 2 + ((γ N).2 - z.2) ^ 2) -
          ((γ (-N)).2 - z.2) / (((γ (-N)).1 - z.1) ^ 2 + ((γ (-N)).2 - z.2) ^ 2) +
          ((γ (-N)).2 - z.2) / (((γ (-N)).1 - z.1) ^ 2 + ((γ (-N)).2 - z.2) ^ 2)) -
         ((γ N).2 - z.2) / (((γ N).1 - z.1) ^ 2 + ((γ N).2 - z.2) ^ 2)) = 0 := by ring
    rwa [h0] at htot
  -- Step 2: Differentiate y ↦ windInfAt γ N (x, y) to get 0!
  have hdy0 : ∀ z ∈ ball z₀ r, HasDerivAt (fun y => windInfAt γ N (z.1, y)) 0 z.2 := by
    intro z hz
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
    have hcomp : IsCompact (Icc (-N) N ×ˢ closedBall z.2 (ρ / 2)) := isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨⟨t0, y0⟩, hm0, hmin⟩ := hcomp.exists_isMinOn
      ⟨(0, z.2), ⟨by linarith, by linarith⟩, mem_closedBall_self (by positivity)⟩
      (f := fun p : ℝ × ℝ => ‖γ p.1 - (z.1, p.2)‖)
      ((hsm.continuous.comp continuous_fst).sub (continuous_const.prodMk continuous_snd)).norm.continuousOn
    set d := ‖γ t0 - (z.1, y0)‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr fun he =>
      hsub (hρ_sub (mem_ball.mpr (by
        have : dist y0 z.2 ≤ ρ / 2 := mem_closedBall.mp hm0.2
        rw [Prod.dist_eq, dist_self]; simp [max_eq_right dist_nonneg]; linarith))) ⟨t0, he⟩)
    have hden_ge : ∀ y ∈ ball z.2 (ρ / 2), ∀ t ∈ Icc (-N) N,
        d ^ 2 ≤ ((γ t).1 - z.1) ^ 2 + ((γ t).2 - y) ^ 2 := fun y hy t ht => by
      have h1 : d ≤ ‖γ t - (z.1, y)‖ := hmin (a := (t, y)) ⟨ht, ball_subset_closedBall hy⟩
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub] at h1
      by_cases h : |(γ t).1 - z.1| ≤ |(γ t).2 - y|
      · rw [max_eq_right h] at h1; nlinarith [sq_abs ((γ t).2 - y), sq_nonneg ((γ t).1 - z.1)]
      · rw [max_eq_left (le_of_not_ge h)] at h1; nlinarith [sq_abs ((γ t).1 - z.1), sq_nonneg ((γ t).2 - y)]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hsm.snd.continuous_deriv (by simp)).prodMk (hsm.fst.continuous_deriv (by simp))).continuousOn
    set M' := max M 0
    have hint_d : HasDerivAt (fun y => ∫ t in (-N)..N, angleIntegrand γ (z.1, y) t)
        (-((γ N).1 - z.1) / (((γ N).1 - z.1) ^ 2 + ((γ N).2 - z.2) ^ 2) -
         -((γ (-N)).1 - z.1) / (((γ (-N)).1 - z.1) ^ 2 + ((γ (-N)).2 - z.2) ^ 2)) z.2 := by
      let F' : ℝ → ℝ → ℝ := fun y t =>
        (deriv (fun s => (γ s).1) t * (((γ t).1 - z.1) ^ 2 - ((γ t).2 - y) ^ 2) +
         2 * ((γ t).1 - z.1) * ((γ t).2 - y) * deriv (fun s => (γ s).2) t) /
        (((γ t).1 - z.1) ^ 2 + ((γ t).2 - y) ^ 2) ^ 2
      have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun y t => angleIntegrand γ (z.1, y) t) (F' := F')
        (bound := fun _ => 2 * M' / d ^ 2)
        (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < ρ / 2)))
        (by filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < ρ / 2))] with y hy
            have hym : (z.1, y) ∈ ball z₀ r := hρ_sub (mem_ball.mpr (by
              rw [Prod.dist_eq, dist_self]; simp [max_eq_right dist_nonneg]; linarith [mem_ball.mp hy]))
            exact (continuous_angleIntegrand hsm (hsub hym)).aestronglyMeasurable)
        ((continuous_angleIntegrand hsm (hsub hz)).intervalIntegrable (-N) N)
        (by
          have hq' := hsm.fst.continuous_deriv (by simp)
          have hp' := hsm.snd.continuous_deriv (by simp)
          have hnum := (hq'.mul (((hsm.fst.continuous.sub (continuous_const (y := z.1))).pow 2).sub ((hsm.snd.continuous.sub (continuous_const (y := z.2))).pow 2))).add
            ((((continuous_const (y := (2 : ℝ))).mul (hsm.fst.continuous.sub (continuous_const (y := z.1)))).mul (hsm.snd.continuous.sub (continuous_const (y := z.2)))).mul hp')
          have hden := (((hsm.fst.continuous.sub (continuous_const (y := z.1))).pow 2).add ((hsm.snd.continuous.sub (continuous_const (y := z.2))).pow 2)).pow 2
          exact (hnum.div hden fun t => by
            by_contra h0
            have hsq : ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2 = 0 := sq_eq_zero_iff.mp h0
            exact hsub hz ⟨t, Prod.ext (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])
                                       (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])⟩).aestronglyMeasurable)
        (ae_of_all _ fun t ht y hy => by
            have htu : t ∈ Icc (-N) N := by rw [Set.uIoc_of_le (by linarith)] at ht; exact ⟨ht.1.le, ht.2⟩
            have hD := hden_ge y hy t htu
            set D := ((γ t).1 - z.1) ^ 2 + ((γ t).2 - y) ^ 2
            have hD_pos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hd_pos) hD
            have hq'_bd : |deriv (fun s => (γ s).1) t| ≤ M' :=
              le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le (deriv (fun s => (γ s).2) t, deriv (fun s => (γ s).1) t)) (le_trans (hM t htu) (le_max_left _ _))
            have hp'_bd : |deriv (fun s => (γ s).2) t| ≤ M' :=
              le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (deriv (fun s => (γ s).2) t, deriv (fun s => (γ s).1) t)) (le_trans (hM t htu) (le_max_left _ _))
            have ha1 : |((γ t).1 - z.1) ^ 2 - ((γ t).2 - y) ^ 2| ≤ D :=
              abs_le.mpr ⟨by dsimp [D]; nlinarith [sq_nonneg ((γ t).1 - z.1)], by dsimp [D]; nlinarith [sq_nonneg ((γ t).2 - y)]⟩
            have ha2 : |2 * ((γ t).1 - z.1) * ((γ t).2 - y)| ≤ D := by
              rw [show 2 * ((γ t).1 - z.1) * ((γ t).2 - y) = 2 * (((γ t).1 - z.1) * ((γ t).2 - y)) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
              dsimp [D]; nlinarith [sq_nonneg (|((γ t).1 - z.1)| - |((γ t).2 - y)|), abs_mul ((γ t).1 - z.1) ((γ t).2 - y),
                sq_abs ((γ t).1 - z.1), sq_abs ((γ t).2 - y)]
            dsimp [F']; rw [abs_div, abs_of_pos (by positivity : 0 < D ^ 2)]
            calc |deriv (fun s => (γ s).1) t * (((γ t).1 - z.1) ^ 2 - ((γ t).2 - y) ^ 2) +
                  2 * ((γ t).1 - z.1) * ((γ t).2 - y) * deriv (fun s => (γ s).2) t| / D ^ 2
                ≤ (|deriv (fun s => (γ s).1) t| * |((γ t).1 - z.1) ^ 2 - ((γ t).2 - y) ^ 2| +
                   |2 * ((γ t).1 - z.1) * ((γ t).2 - y)| * |deriv (fun s => (γ s).2) t|) / D ^ 2 := by
                  gcongr; calc _ ≤ |_| + |_| := abs_add_le _ _
                    _ = _ := by rw [abs_mul, abs_mul]
              _ ≤ (M' * D + D * M') / D ^ 2 := by gcongr
              _ = 2 * M' / D := by field_simp [ne_of_gt hD_pos]; ring
              _ ≤ 2 * M' / d ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hD)
        (intervalIntegrable_const (μ := volume))
        (ae_of_all _ fun t ht y hy => by
            have htu : t ∈ Icc (-N) N := by rw [Set.uIoc_of_le (by linarith)] at ht; exact ⟨ht.1.le, ht.2⟩
            exact hasDerivAt_ai_y (z := (z.1, y)) (ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hd_pos) (hden_ge y hy t htu))))).2
      have hftc : ∫ t in (-N)..N, F' z.2 t =
          -((γ N).1 - z.1) / (((γ N).1 - z.1) ^ 2 + ((γ N).2 - z.2) ^ 2) -
          -((γ (-N)).1 - z.1) / (((γ (-N)).1 - z.1) ^ 2 + ((γ (-N)).2 - z.2) ^ 2) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -((γ t).1 - z.1) / (((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2))
          (fun t _ => ?_) ?_
        · have hD : ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2 ≠ 0 := fun h0 =>
            hsub hz ⟨t, Prod.ext (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])
                                 (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])⟩
          have hd1 := (hsm.fst.differentiable (by simp) t).hasDerivAt.sub_const z.1
          have hd2 := (hsm.snd.differentiable (by simp) t).hasDerivAt.sub_const z.2
          have h := hd1.neg.div ((hd1.pow 2).add (hd2.pow 2)) hD
          exact h.congr_deriv (by dsimp [F']; field_simp [hD]; ring)
        · have hq' := hsm.fst.continuous_deriv (by simp)
          have hp' := hsm.snd.continuous_deriv (by simp)
          have hnum := (hq'.mul (((hsm.fst.continuous.sub (continuous_const (y := z.1))).pow 2).sub ((hsm.snd.continuous.sub (continuous_const (y := z.2))).pow 2))).add
            ((((continuous_const (y := (2 : ℝ))).mul (hsm.fst.continuous.sub (continuous_const (y := z.1)))).mul (hsm.snd.continuous.sub (continuous_const (y := z.2)))).mul hp')
          have hden := (((hsm.fst.continuous.sub (continuous_const (y := z.1))).pow 2).add ((hsm.snd.continuous.sub (continuous_const (y := z.2))).pow 2)).pow 2
          exact (hnum.div hden fun t => by
            by_contra h0
            have hsq : ((γ t).1 - z.1) ^ 2 + ((γ t).2 - z.2) ^ 2 = 0 := sq_eq_zero_iff.mp h0
            exact hsub hz ⟨t, Prod.ext (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])
                                       (by nlinarith [sq_nonneg ((γ t).1 - z.1), sq_nonneg ((γ t).2 - z.2)])⟩).intervalIntegrable (-N) N
      rwa [hftc] at hleib
    unfold windInfAt
    have h1 := hasDerivAt_tail_y (z := z) (hdisj z hz (-N) (by rw [abs_neg, abs_of_nonneg hN]))
    have h2 := hasDerivAt_tail_y (z := z) (hdisj z hz N (by rw [abs_of_nonneg hN]))
    have htot := ((hint_d.add h1).sub h2).const_mul (1 / (2 * Real.pi))
    have h0 : (1 / (2 * Real.pi)) *
        ((-((γ N).1 - z.1) / (((γ N).1 - z.1) ^ 2 + ((γ N).2 - z.2) ^ 2) -
          -((γ (-N)).1 - z.1) / (((γ (-N)).1 - z.1) ^ 2 + ((γ (-N)).2 - z.2) ^ 2) +
          -((γ (-N)).1 - z.1) / (((γ (-N)).1 - z.1) ^ 2 + ((γ (-N)).2 - z.2) ^ 2)) -
         -((γ N).1 - z.1) / (((γ N).1 - z.1) ^ 2 + ((γ N).2 - z.2) ^ 2)) = 0 := by ring
    rwa [h0] at htot
  -- Step 3: Move horizontally (z₀.1 → z.1) then vertically (z₀.2 → z.2) inside ball z₀ r!
  intro z hz
  have hmem_h : ∀ x ∈ Set.uIcc z₀.1 z.1, (x, z₀.2) ∈ ball z₀ r := fun x hx => by
    rw [mem_ball, Prod.dist_eq, dist_self]; simp only [max_eq_left dist_nonneg]
    rw [Real.dist_eq]
    have hz1 : |z.1 - z₀.1| < r := lt_of_le_of_lt (le_max_left _ _) (by simpa [mem_ball, Prod.dist_eq, Real.dist_eq] using hz)
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hz1).1], by linarith [(abs_lt.mp hz1).2]⟩
  have hmem_v : ∀ y ∈ Set.uIcc z₀.2 z.2, (z.1, y) ∈ ball z₀ r := fun y hy => by
    rw [mem_ball, Prod.dist_eq]
    have hz1 : |z.1 - z₀.1| < r := lt_of_le_of_lt (le_max_left _ _) (by simpa [mem_ball, Prod.dist_eq, Real.dist_eq] using hz)
    have hz2 : |z.2 - z₀.2| < r := lt_of_le_of_lt (le_max_right _ _) (by simpa [mem_ball, Prod.dist_eq, Real.dist_eq] using hz)
    refine max_lt (by simpa [Real.dist_eq] using hz1) ?_
    rw [Real.dist_eq]
    rw [Set.mem_uIcc] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hz2).1], by linarith [(abs_lt.mp hz2).2]⟩
  have h1 : windInfAt γ N (z.1, z₀.2) = windInfAt γ N z₀ := by
    by_cases he : z₀.1 = z.1
    · rw [← he]
    · exact (convex_uIcc z₀.1 z.1).is_const_of_fderivWithin_eq_zero
        (f := fun x => windInfAt γ N (x, z₀.2))
        (fun x hx => (hdx0 (x, z₀.2) (hmem_h x hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hd : HasDerivAt (fun x => windInfAt γ N (x, z₀.2)) 0 x := hdx0 (x, z₀.2) (hmem_h x hx)
          have hmem : x ∈ Icc (min z₀.1 z.1) (max z₀.1 z.1) := hx
          rw [show Set.uIcc z₀.1 z.1 = Icc (min z₀.1 z.1) (max z₀.1 z.1) from rfl,
              hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin
                (uniqueDiffOn_Icc (by
                  rcases lt_or_gt_of_ne he with h | h
                  · simpa [min_eq_left h.le, max_eq_right h.le] using h
                  · simpa [min_eq_right h.le, max_eq_left h.le] using h) x hmem)]; ext; simp)
        Set.right_mem_uIcc Set.left_mem_uIcc
  have h2 : windInfAt γ N (z.1, z.2) = windInfAt γ N (z.1, z₀.2) := by
    by_cases he : z₀.2 = z.2
    · rw [← he]
    · exact (convex_uIcc z₀.2 z.2).is_const_of_fderivWithin_eq_zero
        (f := fun y => windInfAt γ N (z.1, y))
        (fun y hy => (hdy0 (z.1, y) (hmem_v y hy)).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          have hd : HasDerivAt (fun y => windInfAt γ N (z.1, y)) 0 y := hdy0 (z.1, y) (hmem_v y hy)
          have hmem : y ∈ Icc (min z₀.2 z.2) (max z₀.2 z.2) := hy
          rw [show Set.uIcc z₀.2 z.2 = Icc (min z₀.2 z.2) (max z₀.2 z.2) from rfl,
              hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin
                (uniqueDiffOn_Icc (by
                  rcases lt_or_gt_of_ne he with h | h
                  · simpa [min_eq_left h.le, max_eq_right h.le] using h
                  · simpa [min_eq_right h.le, max_eq_left h.le] using h) y hmem)]; ext; simp)
        Set.right_mem_uIcc Set.left_mem_uIcc
  exact h2.trans h1

private lemma abs_w_eq_one_and_sep_pos {γ : ℝ → ℝ × ℝ} {w : ℤ}
    (hsm : ContDiff ℝ ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t + ((w : ℝ), 0))
    (hinj_cyl : ∀ t₁ t₂ (k : ℤ), γ t₁ = γ t₂ + ((k : ℝ), 0) → ∃ m : ℤ, t₁ = t₂ + m)
    (himm : ∀ t, deriv (fun s => (γ s).1) t ≠ 0 ∨ deriv (fun s => (γ s).2) t ≠ 0)
    (hw_pos : 0 < w) :
    |w| = 1 ∧
    ∃ (δ M : ℝ) (Upos Uneg : Set (ℝ × ℝ)),
      0 < δ ∧ 0 < M ∧
      IsOpen Upos ∧ IsOpen Uneg ∧ Disjoint Upos Uneg ∧
      IsConnected Upos ∧ IsConnected Uneg ∧
      Upos ∪ Uneg = (range γ)ᶜ ∧
      (∀ t₁ t₂ s₁ s₂, |s₁| < δ → |s₂| < δ →
        tubMap γ (t₁, s₁) = tubMap γ (t₂, s₂) → (∃ k : ℤ, t₁ = t₂ + k) ∧ s₁ = s₂) ∧
      tubMap γ '' (univ ×ˢ Ioo 0 δ) ⊆ Upos ∧
      tubMap γ '' (univ ×ˢ Ioo (-δ) 0) ⊆ Uneg ∧
      (∀ t : ℝ, |(γ t).2| ≤ M) ∧
      ((∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Upos) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Uneg) ∨
       (∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Uneg) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Upos)) := by
  have hw_rpos : (0 : ℝ) < w := by exact_mod_cast hw_pos
  have hinj : ∀ t₁ t₂, γ t₁ = γ t₂ → ∃ m : ℤ, t₁ = t₂ + m := fun t₁ t₂ h =>
    hinj_cyl t₁ t₂ 0 (by simpa [Prod.add_def] using h)
  obtain ⟨δ, hδ_pos, _, hopen_p, hopen_m, htinj⟩ := exists_tubular_nbhd hsm hper hinj himm
  obtain ⟨hUpos_open, hUneg_open, hcover, hCp_sub, hCm_sub⟩ :=
    compl_eq_union_two_components hsm hper himm hδ_pos hopen_p hopen_m htinj
  -- Define global windInf on (range γ)ᶜ via M-bound
  have hpi : ∀ u (m : ℤ), γ (u + m) = γ u + ((m : ℝ) * (w : ℝ), 0) := per_int hper
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hsm.continuous.continuousOn
  set M := max M₀ 0 + 1
  have hM_bd : ∀ t ∈ Icc (0 : ℝ) 1, |(γ t).1| ≤ M ∧ |(γ t).2| ≤ M := fun t ht =>
    ⟨le_trans (show |(γ t).1| ≤ ‖γ t‖ by simpa [Real.norm_eq_abs] using norm_fst_le (γ t)) (le_trans (hM₀ t ht) (by linarith [le_max_left M₀ 0])),
     le_trans (show |(γ t).2| ≤ ‖γ t‖ by simpa [Real.norm_eq_abs] using norm_snd_le (γ t)) (le_trans (hM₀ t ht) (by linarith [le_max_left M₀ 0]))⟩
  have hp_bd_all : ∀ t : ℝ, |(γ t).2| ≤ M := fun t => by
    have hf : t - Int.floor t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have h1 : (γ t).2 = (γ (t - Int.floor t)).2 := by
      simpa [sub_add_cancel] using congrArg Prod.snd (hpi (t - Int.floor t) (Int.floor t))
    rw [h1]; exact (hM_bd _ hf).2
  let Nof : ℝ × ℝ → ℝ := fun z => (|z.1| + M + 2) / (w : ℝ) + 2
  have hN_disj : ∀ z : ℝ × ℝ, ∀ N : ℝ, Nof z ≤ N → ∀ t : ℝ, N ≤ |t| → (γ t).1 - z.1 ≠ 0 := by
    intro z N hN t ht h0
    have hf : t - Int.floor t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have h1 : (γ t).1 = (γ (t - Int.floor t)).1 + (Int.floor t : ℝ) * w := by
      simpa [sub_add_cancel] using congrArg Prod.fst (hpi (t - Int.floor t) (Int.floor t))
    have hfl_abs : (|z.1| + M + 2) / (w : ℝ) < |(Int.floor t : ℝ)| := by
      have hdiff : |t - Int.floor t| ≤ 1 := abs_le.mpr ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
      have := abs_sub_abs_le_abs_sub t (Int.floor t)
      dsimp [Nof] at hN; linarith
    have hfw : |z.1| + M + 2 < |(Int.floor t : ℝ) * w| := by
      rw [abs_mul, abs_of_pos hw_rpos]; exact (div_lt_iff₀ hw_rpos).mp hfl_abs
    have hq0 := (hM_bd _ hf).1
    rw [h1] at h0; have heq := eq_of_sub_eq_zero h0
    have hmw_eq : (Int.floor t : ℝ) * w = z.1 - (γ (t - Int.floor t)).1 := by linarith
    have hmw_le : |(Int.floor t : ℝ) * w| ≤ |z.1| + |(γ (t - Int.floor t)).1| := by
      rw [hmw_eq]; exact abs_sub _ _
    linarith
  let W : ℝ × ℝ → ℝ := fun z => windInfAt γ (Nof z) z
  have hW_eq : ∀ z N, z ∉ range γ → Nof z ≤ N → windInfAt γ N z = W z := fun z N hz hN =>
    (windInfAt_eq_of_le hsm hz hN (by dsimp [Nof]; positivity) (hN_disj z (Nof z) le_rfl)).symm
  have hW_const : ∀ z₀, z₀ ∉ range γ →
      ∀ z ∈ connectedComponentIn (range γ)ᶜ z₀, W z = W z₀ := by
    intro z₀ hz₀
    have hloc : IsLocallyConstant (fun z : ↥(range γ)ᶜ => W z.1) := by
      rw [IsLocallyConstant.iff_isOpen_fiber]; intro c
      refine isOpen_iff_mem_nhds.mpr fun ⟨z, hz⟩ hzc => ?_
      have hcl : IsClosed (range γ) := by
        have hopen_c : IsOpen (range γ)ᶜ := by
          rw [← hcover]; exact hUpos_open.union hUneg_open
        exact isOpen_compl_iff.mp hopen_c
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl z hz
      set r' := min r 1
      set N := (|z.1| + M + 4) / (w : ℝ) + 2
      have hN_ge : ∀ y ∈ ball z r', Nof y ≤ N := fun y hy => by
        dsimp [Nof, N]
        have hd1 : |y.1 - z.1| < 1 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le (y - z))
          (lt_of_lt_of_le (mem_ball_iff_norm.mp hy) (min_le_right _ _))
        have hd2 : |y.1| ≤ |z.1| + 1 := by
          calc |y.1| = |z.1 + (y.1 - z.1)| := by congr 1; ring
            _ ≤ |z.1| + |y.1 - z.1| := abs_add_le _ _
            _ ≤ |z.1| + 1 := by linarith
        have : |y.1| + M + 2 ≤ |z.1| + M + 4 := by linarith
        have := div_le_div_of_nonneg_right this hw_rpos.le
        linarith
      filter_upwards [(continuous_subtype_val.continuousAt (x := ⟨z, hz⟩)).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r')))] with y hy
      have heq := windInfAt_const_on_ball hsm (by dsimp [N]; positivity) (by positivity)
        (fun u hu => hr_sub (lt_of_lt_of_le (show dist u z < r' from hu) (min_le_left _ _)))
        (fun u hu t ht => hN_disj u N (hN_ge u hu) t ht) y.1 hy
      rw [hW_eq y.1 N y.2 (hN_ge y.1 hy), hW_eq z N hz (hN_ge z (mem_ball_self (by positivity)))] at heq
      exact heq.trans hzc
    intro z hz
    let C := connectedComponentIn (range γ)ᶜ z₀
    haveI : ConnectedSpace C := isConnected_iff_connectedSpace.mp ⟨⟨z₀, mem_connectedComponentIn hz₀⟩, isPreconnected_connectedComponentIn⟩
    let A : Set C := {x | W x.1 = W z₀}
    have hA_op : IsOpen A := (hloc.isOpen_fiber (W z₀)).preimage (continuous_inclusion (connectedComponentIn_subset (range γ)ᶜ z₀))
    have hA_cl : IsClosed A := isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun x hx => by
      let y : ↥(range γ)ᶜ := ⟨x.1, connectedComponentIn_subset (range γ)ᶜ z₀ x.2⟩
      have hsub : {w : ↥(range γ)ᶜ | W w.1 = W y.1} ∈ 𝓝 y :=
        (hloc.isOpen_fiber (W y.1)).mem_nhds rfl
      filter_upwards [(continuous_inclusion (connectedComponentIn_subset (range γ)ᶜ z₀)).continuousAt.preimage_mem_nhds hsub] with w hw
      intro hAw; exact hx (hw.symm.trans hAw)
    rcases isClopen_iff.mp ⟨hA_cl, hA_op⟩ with hemp | huniv
    · exfalso; have : (⟨z₀, mem_connectedComponentIn hz₀⟩ : C) ∈ A := rfl; rw [hemp] at this; exact this
    · exact show (⟨z, hz⟩ : C) ∈ A by rw [huniv]; trivial
  -- Show W(tubMap(0, ε)) - W(tubMap(0, -ε)) → 1, so Disjoint Upos Uneg!
  set Upos := connectedComponentIn (range γ)ᶜ (tubMap γ (0, δ / 2))
  set Uneg := connectedComponentIn (range γ)ᶜ (tubMap γ (0, -(δ / 2)))
  have hCp_c : ∀ ε ∈ Ioo 0 δ, tubMap γ (0, ε) ∉ range γ := fun ε hε =>
    connectedComponentIn_subset _ _ (hCp_sub ⟨(0, ε), ⟨trivial, hε.1, hε.2⟩, rfl⟩)
  have hCm_c : ∀ ε ∈ Ioo 0 δ, tubMap γ (0, -ε) ∉ range γ := fun ε hε =>
    connectedComponentIn_subset _ _ (hCm_sub ⟨(0, -ε), ⟨trivial, by linarith [hε.2], by linarith [hε.1]⟩, rfl⟩)
  have hdiff_one : W (tubMap γ (0, δ / 2)) - W (tubMap γ (0, -(δ / 2))) = 1 := by
    obtain ⟨η, hη_pos, _, _, htend⟩ := local_jump_interval hsm (himm 0)
    set N := max (Nof (γ 0)) (η + 1) + 2
    have hN_ge_nhds : ∀ᶠ z in 𝓝 (γ 0), Nof z ≤ N := by
      have hc : Continuous Nof := ((continuous_fst.abs.add continuous_const).add continuous_const).div_const _ |>.add continuous_const
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
        (show Nof (γ 0) < max (Nof (γ 0)) (η + 1) + 2 by linarith [le_max_left (Nof (γ 0)) (η + 1)])] with z hz
      exact hz.le
    have hht : ∀ (g : ℝ → ℝ × ℝ), Filter.Tendsto g (𝓝[>] 0) (𝓝 (γ 0)) →
        ∀ᶠ ε in 𝓝[>] 0, Nof (g ε) ≤ N := fun g hg => hg.eventually hN_ge_nhds
    have ht1 : Filter.Tendsto (fun ε : ℝ => tubMap γ (0, ε)) (𝓝[>] 0) (𝓝 (γ 0)) := by
      have h : Continuous fun ε : ℝ => γ 0 + ε • normVec γ 0 := continuous_const.add (continuous_id.smul continuous_const)
      simpa [tubMap] using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto (fun ε : ℝ => tubMap γ (0, -ε)) (𝓝[>] 0) (𝓝 (γ 0)) := by
      have h : Continuous fun ε : ℝ => γ 0 + (-ε) • normVec γ 0 := continuous_const.add (continuous_id.neg.smul continuous_const)
      simpa [tubMap] using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have htail_L : ContinuousAt (fun z => ∫ t in (-N)..(-η), angleIntegrand γ z t) (γ 0) :=
      continuousAt_integral_angleIntegrand hsm fun t ht he => by
        rw [Set.uIcc_of_le (by dsimp [N]; linarith [le_max_right (Nof (γ 0)) (η + 1)])] at ht
        obtain ⟨k, hk⟩ := hinj t 0 he
        have hk_eq : (k : ℝ) = t := by linarith
        have hk_ne : k ≠ 0 := by intro h0; subst h0; simp at hk_eq; linarith [ht.2]
        have h1 := congrArg Prod.fst (hpi 0 k); rw [zero_add] at h1
        have h2 := congrArg Prod.fst he
        rw [← hk_eq, h1] at h2; dsimp at h2
        have : (k : ℝ) * w = 0 := by linarith
        exact mul_ne_zero (Int.cast_ne_zero.mpr hk_ne) (ne_of_gt hw_rpos) this
    have htail_R : ContinuousAt (fun z => ∫ t in η..N, angleIntegrand γ z t) (γ 0) :=
      continuousAt_integral_angleIntegrand hsm fun t ht he => by
        rw [Set.uIcc_of_le (by dsimp [N]; linarith [le_max_right (Nof (γ 0)) (η + 1)])] at ht
        obtain ⟨k, hk⟩ := hinj t 0 he
        have hk_eq : (k : ℝ) = t := by linarith
        have hk_ne : k ≠ 0 := by intro h0; subst h0; simp at hk_eq; linarith [ht.1]
        have h1 := congrArg Prod.fst (hpi 0 k); rw [zero_add] at h1
        have h2 := congrArg Prod.fst he
        rw [← hk_eq, h1] at h2; dsimp at h2
        have : (k : ℝ) * w = 0 := by linarith
        exact mul_ne_zero (Int.cast_ne_zero.mpr hk_ne) (ne_of_gt hw_rpos) this
    have htail_A : ContinuousAt (fun z : ℝ × ℝ =>
        Real.arctan (((γ (-N)).2 - z.2) / ((γ (-N)).1 - z.1)) -
        Real.arctan (((γ N).2 - z.2) / ((γ N).1 - z.1))) (γ 0) := by
      have hn1 := hN_disj (γ 0) N (by dsimp [N]; linarith [le_max_left (Nof (γ 0)) (η + 1)]) (-N) (by rw [abs_neg, abs_of_nonneg (by dsimp [N]; positivity)])
      have hn2 := hN_disj (γ 0) N (by dsimp [N]; linarith [le_max_left (Nof (γ 0)) (η + 1)]) N (by rw [abs_of_nonneg (by dsimp [N]; positivity)])
      exact (Real.continuous_arctan.continuousAt.comp ((continuous_const.sub continuous_snd).continuousAt.div (continuous_const.sub continuous_fst).continuousAt hn1)).sub
            (Real.continuous_arctan.continuousAt.comp ((continuous_const.sub continuous_snd).continuousAt.div (continuous_const.sub continuous_fst).continuousAt hn2))
    have hlim : Filter.Tendsto (fun ε : ℝ => W (tubMap γ (0, ε)) - W (tubMap γ (0, -ε))) (𝓝[>] 0) (𝓝 1) := by
      have hev : (fun ε : ℝ => W (tubMap γ (0, ε)) - W (tubMap γ (0, -ε))) =ᶠ[𝓝[>] 0]
          fun ε => (1 / (2 * Real.pi)) * (
            ((∫ t in (-η)..η, angleIntegrand γ (tubMap γ (0, ε)) t) - (∫ t in (-η)..η, angleIntegrand γ (tubMap γ (0, -ε)) t)) +
            (((∫ t in (-N)..(-η), angleIntegrand γ (tubMap γ (0, ε)) t) + (∫ t in η..N, angleIntegrand γ (tubMap γ (0, ε)) t) +
              (Real.arctan (((γ (-N)).2 - (tubMap γ (0, ε)).2) / ((γ (-N)).1 - (tubMap γ (0, ε)).1)) -
               Real.arctan (((γ N).2 - (tubMap γ (0, ε)).2) / ((γ N).1 - (tubMap γ (0, ε)).1)))) -
             ((∫ t in (-N)..(-η), angleIntegrand γ (tubMap γ (0, -ε)) t) + (∫ t in η..N, angleIntegrand γ (tubMap γ (0, -ε)) t) +
              (Real.arctan (((γ (-N)).2 - (tubMap γ (0, -ε)).2) / ((γ (-N)).1 - (tubMap γ (0, -ε)).1)) -
               Real.arctan (((γ N).2 - (tubMap γ (0, -ε)).2) / ((γ N).1 - (tubMap γ (0, -ε)).1)))))) := by
        filter_upwards [Ioo_mem_nhdsGT hδ_pos, hht _ ht1, hht _ ht2] with ε hε hN1 hN2
        have hp1 := hCp_c ε hε; have hp2 := hCm_c ε hε
        rw [← hW_eq _ N hp1 hN1, ← hW_eq _ N hp2 hN2]
        unfold windInfAt
        have hs : ∀ z, z ∉ range γ → ∫ t in (-N)..N, angleIntegrand γ z t =
            (∫ t in (-N)..(-η), angleIntegrand γ z t) + (∫ t in (-η)..η, angleIntegrand γ z t) + (∫ t in η..N, angleIntegrand γ z t) := fun z hz => by
          have hc := continuous_angleIntegrand hsm hz
          have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable (-N) (-η)) (hc.intervalIntegrable (-η) η)
          have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable (-N) η) (hc.intervalIntegrable η N)
          linarith
        rw [hs _ hp1, hs _ hp2]; ring
      refine Filter.Tendsto.congr' hev.symm ?_
      have htc := (htail_L.add htail_R).add htail_A
      have ht_tail := by
        simpa using (htc.tendsto.comp ht1).sub (htc.tendsto.comp ht2)
      have htot := (htend.add ht_tail).const_mul (1 / (2 * Real.pi))
      have hval : (1 / (2 * Real.pi)) * (2 * Real.pi + 0) = 1 := by field_simp [Real.pi_ne_zero]; ring
      rwa [hval] at htot
    have hev_const : (fun ε : ℝ => W (tubMap γ (0, ε)) - W (tubMap γ (0, -ε))) =ᶠ[𝓝[>] 0]
        fun _ => W (tubMap γ (0, δ / 2)) - W (tubMap γ (0, -(δ / 2))) := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      rw [hW_const _ (hCp_c (δ / 2) ⟨by linarith, by linarith⟩) _ (hCp_sub ⟨(0, ε), ⟨trivial, hε.1, hε.2⟩, rfl⟩),
          hW_const _ (hCm_c (δ / 2) ⟨by linarith, by linarith⟩) _ (hCm_sub ⟨(0, -ε), ⟨trivial, by linarith [hε.2], by linarith [hε.1]⟩, rfl⟩)]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev_const.symm) hlim
  have hdisj : Disjoint Upos Uneg := by
    rw [Set.disjoint_left]; intro z hzP hzN
    have heq : W (tubMap γ (0, δ / 2)) = W (tubMap γ (0, -(δ / 2))) :=
      (hW_const _ (hCp_c (δ / 2) ⟨by linarith, by linarith⟩) z hzP).symm.trans
      (hW_const _ (hCm_c (δ / 2) ⟨by linarith, by linarith⟩) z hzN)
    linarith
  -- Identify top and bottom half-planes {y > M} and {y < -M} in Upos, Uneg!
  have hW_top : ∀ z : ℝ × ℝ, M < z.2 → W z = 1 / 2 := fun z hz =>
    (windInfAt_large_y hsm hper hw_rpos (by dsimp [Nof]; positivity) (hN_disj z (Nof z) le_rfl)
      (fun t => by linarith [(abs_le.mp (hp_bd_all t)).2]) (Or.inl fun t => by linarith [(abs_le.mp (hp_bd_all t)).2])).1
      (fun t => by linarith [(abs_le.mp (hp_bd_all t)).2])
  have hW_bot : ∀ z : ℝ × ℝ, z.2 < -M → W z = -(1 / 2) := fun z hz =>
    (windInfAt_large_y hsm hper hw_rpos (by dsimp [Nof]; positivity) (hN_disj z (Nof z) le_rfl)
      (fun t => by linarith [(abs_le.mp (hp_bd_all t)).1]) (Or.inr fun t => by linarith [(abs_le.mp (hp_bd_all t)).1])).2
      (fun t => by linarith [(abs_le.mp (hp_bd_all t)).1])
  have hT_sub_of_pair : ∀ (A B : Set (ℝ × ℝ)),
      IsOpen A → IsOpen B → Disjoint A B → A ∪ B = (range γ)ᶜ →
      IsConnected A → IsConnected B →
      (∃ zA ∈ A, zA + (1, 0) ∈ A) → (∃ zB ∈ B, zB + (1, 0) ∈ B) →
      range γ ⊆ closure B →
      (fun p : ℝ × ℝ => p + (1, 0)) '' range γ ⊆ A → False := by
    intro A B hAo hBo hAB hcov' hAc hBc ⟨zA, hzA, hzA'⟩ ⟨zB, hzB, hzB'⟩ hclB hTsub
    let hT_homeo : Homeomorph (ℝ × ℝ) (ℝ × ℝ) := Homeomorph.addRight (1, 0)
    have hTB_sub : B ⊆ hT_homeo '' B := by
      have hB_in : B ⊆ (hT_homeo '' range γ)ᶜ := fun p hp ⟨q, hq, heq⟩ =>
        Set.disjoint_left.mp hAB (hTsub ⟨q, hq, heq⟩) hp
      have hcomp_eq : connectedComponentIn (hT_homeo '' range γ)ᶜ (hT_homeo zB) = hT_homeo '' B := by
        have hBs : B = connectedComponentIn (range γ)ᶜ zB := by
          refine Subset.antisymm (hBc.isPreconnected.subset_connectedComponentIn hzB (fun p hp => by rw [← hcov']; exact Or.inr hp)) ?_
          have hsub_BA : connectedComponentIn (range γ)ᶜ zB ⊆ B ∪ A := fun p hp => by
            rw [union_comm, hcov']; exact connectedComponentIn_subset _ _ hp
          exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hBo hAo
            hAB.symm hsub_BA ⟨zB, mem_connectedComponentIn (by rw [← hcov']; exact Or.inr hzB), hzB⟩
        have h1 := hT_homeo.image_connectedComponentIn (s := (range γ)ᶜ) (x := zB)
          (by rw [← hcov']; exact Or.inr hzB)
        rw [← hBs, Set.image_compl_eq hT_homeo.bijective] at h1
        exact h1.symm
      rw [← hcomp_eq]
      have hzB_in : zB ∈ (hT_homeo '' range γ)ᶜ := hB_in hzB
      have hzB'_in : zB ∈ connectedComponentIn (hT_homeo '' range γ)ᶜ (hT_homeo zB) :=
        hBc.isPreconnected.subset_connectedComponentIn hzB' hB_in hzB
      have hce : connectedComponentIn (hT_homeo '' range γ)ᶜ (hT_homeo zB) = connectedComponentIn (hT_homeo '' range γ)ᶜ zB :=
        connectedComponentIn_eq hzB'_in
      rw [hce]; exact hBc.isPreconnected.subset_connectedComponentIn hzB hB_in
    have hrange_in_TB : range γ ⊆ hT_homeo '' B := fun p hp => by
      have hp_not : p ∉ hT_homeo '' range γ := fun ⟨q, hq, heq⟩ => by
        have hpA : p ∈ A := hTsub ⟨q, hq, heq⟩
        have hpc : p ∈ (range γ)ᶜ := by rw [← hcov']; exact Or.inl hpA
        exact hpc hp
      have hp_in : p ∈ hT_homeo '' A ∪ hT_homeo '' B := by
        rw [← Set.image_union, hcov', Set.image_compl_eq hT_homeo.bijective]; exact hp_not
      rcases hp_in with hpTA | hpTB
      · exfalso
        have hTAo : IsOpen (hT_homeo '' A) := hT_homeo.isOpenMap _ hAo
        obtain ⟨u, huTA, huB⟩ := mem_closure_iff.mp (hclB hp) (hT_homeo '' A) hTAo hpTA
        have huTB : u ∈ hT_homeo '' B := hTB_sub huB
        rcases huTA with ⟨a, ha, rfl⟩; rcases huTB with ⟨b, hb, heq⟩
        have hab : b = a := hT_homeo.injective heq
        exact Set.disjoint_left.mp hAB ha (hab ▸ hb)
      · exact hpTB
    have hTA_sub : hT_homeo '' A ⊆ A := by
      have hTA_disj : hT_homeo '' A ⊆ (range γ)ᶜ := fun p hp hpr => by
        rcases hp with ⟨a, ha, rfl⟩; rcases hrange_in_TB hpr with ⟨b, hb, heq⟩
        have hab : b = a := hT_homeo.injective heq
        exact Set.disjoint_left.mp hAB ha (hab ▸ hb)
      have hTA_conn : IsPreconnected (hT_homeo '' A) := hAc.isPreconnected.image hT_homeo hT_homeo.continuous.continuousOn
      exact hTA_conn.subset_left_of_subset_union hAo hBo hAB (by rwa [hcov']) ⟨hT_homeo zA, ⟨zA, hzA, rfl⟩, hzA'⟩
    -- By induction on k ≥ 1, T^[k] '' range γ ⊆ A!
    have hind : ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ, γ t + ((k : ℝ), 0) ∈ A := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        intro t
        by_cases hm : m = 0
        · subst hm; simpa using hTsub ⟨γ t, ⟨t, rfl⟩, rfl⟩
        · have hprev := ih (by omega) t
          have := hTA_sub ⟨_, hprev, rfl⟩
          simpa [hT_homeo, Prod.add_def, add_assoc] using this
    have hcontra := hind w.toNat (by omega) 0
    have hw_cast : ((w.toNat : ℕ) : ℝ) = (w : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw_pos.le
    rw [hw_cast, show γ 0 + ((w : ℝ), 0) = γ 1 by simpa using (hper 0).symm] at hcontra
    have : γ 1 ∈ (range γ)ᶜ := by rw [← hcov']; exact Or.inl hcontra
    exact this ⟨1, rfl⟩
  have hw_abs : |w| = 1 := by
    by_contra hne
    have hw2 : 2 ≤ w := by
      rw [abs_of_pos hw_pos] at hne; omega
    have hT_disj : ∀ p ∈ ((fun q : ℝ × ℝ => q + (1, 0)) '' range γ), p ∈ (range γ)ᶜ := by
      rintro _ ⟨_, ⟨t₁, rfl⟩, rfl⟩ ⟨t₂, ht₂⟩
      obtain ⟨m, hm⟩ := hinj_cyl t₂ t₁ 1 (by simpa using ht₂)
      have h1 := congrArg Prod.fst (hpi t₁ m)
      rw [← hm, ht₂] at h1; dsimp at h1
      have hm1 : m * w = 1 := by exact_mod_cast (show (m : ℝ) * w = 1 by linarith)
      have hdvd : w ∣ 1 := ⟨m, by linarith⟩
      have hle1 := Int.le_of_dvd (by norm_num) hdvd
      omega
    have hcl_side : ∀ (sgn : ℝ) (U : Set (ℝ × ℝ)), (sgn = 1 ∨ sgn = -1) →
        (∀ t s : ℝ, 0 < s → s < δ → tubMap γ (t, sgn * s) ∈ U) → range γ ⊆ closure U := by
      intro sgn U hsgn hmem p hp
      rcases hp with ⟨t, rfl⟩
      rw [_root_.mem_closure_iff]; intro V hVo htV
      have hcont : Continuous (fun s : ℝ => tubMap γ (t, sgn * s)) := by
        change Continuous (fun s : ℝ => γ t + (sgn * s) • normVec γ t)
        exact continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
      obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp (hVo.preimage hcont) 0 (by simpa [tubMap] using htV)
      set s := min (ε / 2) (δ / 2)
      have hs_pos : 0 < s := by positivity
      exact ⟨tubMap γ (t, sgn * s),
        hε (mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; linarith [min_le_left (ε / 2) (δ / 2)])),
        hmem t s hs_pos (by linarith [min_le_right (ε / 2) (δ / 2)])⟩
    have hclP : range γ ⊆ closure Upos := hcl_side 1 Upos (Or.inl rfl) fun t s h1 h2 =>
      hCp_sub ⟨(t, s), ⟨trivial, by linarith, by linarith⟩, by simp [one_mul]⟩
    have hclN : range γ ⊆ closure Uneg := hcl_side (-1) Uneg (Or.inr rfl) fun t s h1 h2 =>
      hCm_sub ⟨(t, -s), ⟨trivial, by linarith, by linarith⟩, by simp⟩
    have htop_in : (0, M + 2) ∈ Upos ∪ Uneg := by rw [hcover]; intro ⟨t, ht⟩; linarith [(abs_le.mp (hp_bd_all t)).2, congrArg Prod.snd ht]
    have hbot_in : (0, -(M + 2)) ∈ Upos ∪ Uneg := by rw [hcover]; intro ⟨t, ht⟩; linarith [(abs_le.mp (hp_bd_all t)).1, congrArg Prod.snd ht]
    have hhoriz_same : ∀ (y : ℝ) (U : Set (ℝ × ℝ)) (u : ℝ × ℝ),
        U = connectedComponentIn (range γ)ᶜ u → u ∉ range γ →
        (∀ t, (γ t).2 ≠ y) → (0, y) ∈ U → (1, y) ∈ U := by
      intro y U u hU hu hne h0
      have hconn : IsPreconnected ((fun x : ℝ => (x, y)) '' Icc 0 1) :=
        (convex_Icc 0 1).isPreconnected.image _ (continuous_id.prodMk continuous_const).continuousOn
      have hsub : (fun x : ℝ => (x, y)) '' Icc 0 1 ⊆ (range γ)ᶜ := by
        rintro _ ⟨x, _, rfl⟩ ⟨t, ht⟩; exact hne t (congrArg Prod.snd ht)
      have h0' : (0, y) ∈ connectedComponentIn (range γ)ᶜ u := hU ▸ h0
      have h1 := hconn.subset_connectedComponentIn ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩ hsub
        ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
      change (1, y) ∈ connectedComponentIn (range γ)ᶜ (0, y) at h1
      rw [← connectedComponentIn_eq h0'] at h1
      exact hU.symm ▸ h1
    have hz_pair : (∃ zP ∈ Upos, zP + (1, 0) ∈ Upos) ∧ (∃ zN ∈ Uneg, zN + (1, 0) ∈ Uneg) := by
      rcases htop_in with htP | htN
      · rcases hbot_in with hbP | hbN
        · exfalso
          have h1 := hW_const _ (hCp_c (δ / 2) ⟨by linarith, by linarith⟩) _ htP
          have h2 := hW_const _ (hCp_c (δ / 2) ⟨by linarith, by linarith⟩) _ hbP
          rw [hW_top _ (by linarith)] at h1; rw [hW_bot _ (by linarith)] at h2; linarith
        · exact ⟨⟨(0, M + 2), htP, by simpa using hhoriz_same (M + 2) Upos _ rfl (hCp_c (δ / 2) ⟨by linarith, by linarith⟩) (fun t => by linarith [(abs_le.mp (hp_bd_all t)).2]) htP⟩,
                 ⟨(0, -(M + 2)), hbN, by simpa using hhoriz_same (-(M + 2)) Uneg _ rfl (hCm_c (δ / 2) ⟨by linarith, by linarith⟩) (fun t => by linarith [(abs_le.mp (hp_bd_all t)).1]) hbN⟩⟩
      · rcases hbot_in with hbP | hbN
        · exact ⟨⟨(0, -(M + 2)), hbP, by simpa using hhoriz_same (-(M + 2)) Upos _ rfl (hCp_c (δ / 2) ⟨by linarith, by linarith⟩) (fun t => by linarith [(abs_le.mp (hp_bd_all t)).1]) hbP⟩,
                 ⟨(0, M + 2), htN, by simpa using hhoriz_same (M + 2) Uneg _ rfl (hCm_c (δ / 2) ⟨by linarith, by linarith⟩) (fun t => by linarith [(abs_le.mp (hp_bd_all t)).2]) htN⟩⟩
        · exfalso
          have h1 := hW_const _ (hCm_c (δ / 2) ⟨by linarith, by linarith⟩) _ htN
          have h2 := hW_const _ (hCm_c (δ / 2) ⟨by linarith, by linarith⟩) _ hbN
          rw [hW_top _ (by linarith)] at h1; rw [hW_bot _ (by linarith)] at h2; linarith
    have hTconn : IsPreconnected ((fun q : ℝ × ℝ => q + (1, 0)) '' range γ) := by
      rw [← Set.image_univ]
      exact (isConnected_univ.image γ hsm.continuous.continuousOn).isPreconnected.image
        (fun q : ℝ × ℝ => q + (1, 0)) (continuous_id.add continuous_const).continuousOn
    have hTsub_or : (fun q : ℝ × ℝ => q + (1, 0)) '' range γ ⊆ Upos ∨
        (fun q : ℝ × ℝ => q + (1, 0)) '' range γ ⊆ Uneg := by
      have h0 : γ 0 + (1, 0) ∈ Upos ∪ Uneg := by rw [hcover]; exact hT_disj _ ⟨γ 0, ⟨0, rfl⟩, rfl⟩
      rcases h0 with h0P | h0N
      · left; intro p hp
        have h1 := hTconn.subset_connectedComponentIn ⟨γ 0, ⟨0, rfl⟩, rfl⟩ hT_disj hp
        change p ∈ connectedComponentIn (range γ)ᶜ (γ 0 + (1, 0)) at h1
        rw [← connectedComponentIn_eq h0P] at h1; exact h1
      · right; intro p hp
        have h1 := hTconn.subset_connectedComponentIn ⟨γ 0, ⟨0, rfl⟩, rfl⟩ hT_disj hp
        change p ∈ connectedComponentIn (range γ)ᶜ (γ 0 + (1, 0)) at h1
        rw [← connectedComponentIn_eq h0N] at h1; exact h1
    have hPconn : IsConnected Upos := ⟨⟨tubMap γ (0, δ / 2), mem_connectedComponentIn (hCp_c (δ / 2) ⟨by linarith, by linarith⟩)⟩, isPreconnected_connectedComponentIn⟩
    have hNconn : IsConnected Uneg := ⟨⟨tubMap γ (0, -(δ / 2)), mem_connectedComponentIn (hCm_c (δ / 2) ⟨by linarith, by linarith⟩)⟩, isPreconnected_connectedComponentIn⟩
    rcases hTsub_or with hTP | hTN
    · exact hT_sub_of_pair Upos Uneg hUpos_open hUneg_open hdisj hcover hPconn hNconn hz_pair.1 hz_pair.2 hclN hTP
    · exact hT_sub_of_pair Uneg Upos hUneg_open hUpos_open hdisj.symm (by rwa [Set.union_comm]) hNconn hPconn hz_pair.2 hz_pair.1 hclP hTN
  have hPconn : IsConnected Upos := ⟨⟨tubMap γ (0, δ / 2), mem_connectedComponentIn (hCp_c (δ / 2) ⟨by linarith, by linarith⟩)⟩, isPreconnected_connectedComponentIn⟩
  have hNconn : IsConnected Uneg := ⟨⟨tubMap γ (0, -(δ / 2)), mem_connectedComponentIn (hCm_c (δ / 2) ⟨by linarith, by linarith⟩)⟩, isPreconnected_connectedComponentIn⟩
  have hhalf_sep :
      ((∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Upos) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Uneg)) ∨
      ((∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Uneg) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Upos)) := by
    have htop_conn : IsPreconnected {z : ℝ × ℝ | M + 1 ≤ z.2} := by
      have h : (univ : Set ℝ) ×ˢ Ici (M + 1) = {z : ℝ × ℝ | M + 1 ≤ z.2} := by ext ⟨x, y⟩; simp
      rw [← h]; exact (convex_univ.prod (convex_Ici (M + 1))).isPreconnected
    have hbot_conn : IsPreconnected {z : ℝ × ℝ | z.2 ≤ -(M + 1)} := by
      have h : (univ : Set ℝ) ×ˢ Iic (-(M + 1)) = {z : ℝ × ℝ | z.2 ≤ -(M + 1)} := by ext ⟨x, y⟩; simp
      rw [← h]; exact (convex_univ.prod (convex_Iic (-(M + 1)))).isPreconnected
    have htop_sub : {z : ℝ × ℝ | M + 1 ≤ z.2} ⊆ Upos ∪ Uneg := fun z hz => by
      rw [hcover]; intro ⟨t, ht⟩; dsimp at hz; linarith [(abs_le.mp (hp_bd_all t)).2, congrArg Prod.snd ht]
    have hbot_sub : {z : ℝ × ℝ | z.2 ≤ -(M + 1)} ⊆ Upos ∪ Uneg := fun z hz => by
      rw [hcover]; intro ⟨t, ht⟩; dsimp at hz; linarith [(abs_le.mp (hp_bd_all t)).1, congrArg Prod.snd ht]
    have htop_or : {z : ℝ × ℝ | M + 1 ≤ z.2} ⊆ Upos ∨ {z : ℝ × ℝ | M + 1 ≤ z.2} ⊆ Uneg := by
      rcases htop_sub (show (0, M + 2) ∈ {z : ℝ × ℝ | M + 1 ≤ z.2} by dsimp; linarith) with hP | hN
      · exact Or.inl (htop_conn.subset_left_of_subset_union hUpos_open hUneg_open hdisj htop_sub ⟨(0, M + 2), by dsimp; linarith, hP⟩)
      · exact Or.inr (htop_conn.subset_left_of_subset_union hUneg_open hUpos_open hdisj.symm (by rwa [Set.union_comm]) ⟨(0, M + 2), by dsimp; linarith, hN⟩)
    have hbot_or : {z : ℝ × ℝ | z.2 ≤ -(M + 1)} ⊆ Upos ∨ {z : ℝ × ℝ | z.2 ≤ -(M + 1)} ⊆ Uneg := by
      rcases hbot_sub (show (0, -(M + 2)) ∈ {z : ℝ × ℝ | z.2 ≤ -(M + 1)} by dsimp; linarith) with hP | hN
      · exact Or.inl (hbot_conn.subset_left_of_subset_union hUpos_open hUneg_open hdisj hbot_sub ⟨(0, -(M + 2)), by dsimp; linarith, hP⟩)
      · exact Or.inr (hbot_conn.subset_left_of_subset_union hUneg_open hUpos_open hdisj.symm (by rwa [Set.union_comm]) ⟨(0, -(M + 2)), by dsimp; linarith, hN⟩)
    rcases htop_or with htP | htN
    · rcases hbot_or with hbP | hbN
      · exfalso
        have h1 := hW_const _ (hCp_c (δ / 2) ⟨by linarith, by linarith⟩) _ (htP (show (0, M + 2) ∈ _ by dsimp; linarith))
        have h2 := hW_const _ (hCp_c (δ / 2) ⟨by linarith, by linarith⟩) _ (hbP (show (0, -(M + 2)) ∈ _ by dsimp; linarith))
        rw [hW_top _ (by linarith)] at h1; rw [hW_bot _ (by linarith)] at h2; linarith
      · exact Or.inl ⟨htP, hbN⟩
    · rcases hbot_or with hbP | hbN
      · exact Or.inr ⟨htN, hbP⟩
      · exfalso
        have h1 := hW_const _ (hCm_c (δ / 2) ⟨by linarith, by linarith⟩) _ (htN (show (0, M + 2) ∈ _ by dsimp; linarith))
        have h2 := hW_const _ (hCm_c (δ / 2) ⟨by linarith, by linarith⟩) _ (hbN (show (0, -(M + 2)) ∈ _ by dsimp; linarith))
        rw [hW_top _ (by linarith)] at h1; rw [hW_bot _ (by linarith)] at h2; linarith
  exact ⟨hw_abs, δ, M, Upos, Uneg, hδ_pos, by positivity, hUpos_open, hUneg_open, hdisj, hPconn, hNconn,
    hcover, htinj, hCp_sub, hCm_sub, hp_bd_all, hhalf_sep⟩

/-- **Essential Simple Closed Curves in the Cylinder `S¹ × ℝ` have Winding Number `|w| = 1`!** -/
theorem abs_w_eq_one_of_exact_cyl {γ : ℝ → ℝ × ℝ} {w : ℤ}
    (hsm : ContDiff ℝ ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t + ((w : ℝ), 0))
    (hinj_cyl : ∀ t₁ t₂ (k : ℤ), γ t₁ = γ t₂ + ((k : ℝ), 0) → ∃ m : ℤ, t₁ = t₂ + m)
    (himm : ∀ t, deriv (fun s => (γ s).1) t ≠ 0 ∨ deriv (fun s => (γ s).2) t ≠ 0)
    (hw_ne : w ≠ 0) :
    |w| = 1 := by
  rcases lt_or_gt_of_ne hw_ne with hneg | hpos
  · have h := (abs_w_eq_one_and_sep_pos (γ := fun t => γ (-t)) (w := -w)
      (hsm.comp contDiff_neg)
      (fun t => by
        have hp := hper (-t - 1)
        rw [show -t - 1 + 1 = -t by ring] at hp
        have h := congrArg (fun p : ℝ × ℝ => p - ((w : ℝ), 0)) hp
        simp only [add_sub_cancel_right] at h
        rw [show -(t + 1) = -t - 1 by ring, h.symm]; exact Prod.ext (by dsimp; push_cast; ring) (by dsimp; ring))
      (fun t₁ t₂ k h => by obtain ⟨m, hm⟩ := hinj_cyl (-t₁) (-t₂) k h; exact ⟨-m, by push_cast; linarith⟩)
      (fun t => by
        have hd1 : deriv (fun s => (γ (-s)).1) t = -deriv (fun s => (γ s).1) (-t) := by
          simpa [Function.comp_def] using (deriv_comp_neg (f := fun s => (γ s).1) t)
        have hd2 : deriv (fun s => (γ (-s)).2) t = -deriv (fun s => (γ s).2) (-t) := by
          simpa [Function.comp_def] using (deriv_comp_neg (f := fun s => (γ s).2) t)
        rw [hd1, hd2]; rcases himm (-t) with h | h
        · exact Or.inl (neg_ne_zero.mpr h)
        · exact Or.inr (neg_ne_zero.mpr h))
      (by omega)).1
    simpa [abs_neg] using h
  · exact (abs_w_eq_one_and_sep_pos hsm hper hinj_cyl himm hpos).1

/-- Cylinder separation for a `w = 1` simple closed curve, exported for `smooth_curve_to_polyomino`. -/
theorem cyl_two_components_sep {γ : ℝ → ℝ × ℝ}
    (hsm : ContDiff ℝ ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t + (1, 0))
    (hinj_cyl : ∀ t₁ t₂ (k : ℤ), γ t₁ = γ t₂ + ((k : ℝ), 0) → ∃ m : ℤ, t₁ = t₂ + m)
    (himm : ∀ t, deriv (fun s => (γ s).1) t ≠ 0 ∨ deriv (fun s => (γ s).2) t ≠ 0) :
    ∃ (δ M : ℝ) (Upos Uneg : Set (ℝ × ℝ)),
      0 < δ ∧ 0 < M ∧
      IsOpen Upos ∧ IsOpen Uneg ∧ Disjoint Upos Uneg ∧
      IsConnected Upos ∧ IsConnected Uneg ∧
      Upos ∪ Uneg = (range γ)ᶜ ∧
      (∀ t₁ t₂ s₁ s₂, |s₁| < δ → |s₂| < δ →
        tubMap γ (t₁, s₁) = tubMap γ (t₂, s₂) → (∃ k : ℤ, t₁ = t₂ + k) ∧ s₁ = s₂) ∧
      tubMap γ '' (univ ×ˢ Ioo 0 δ) ⊆ Upos ∧
      tubMap γ '' (univ ×ˢ Ioo (-δ) 0) ⊆ Uneg ∧
      (∀ t : ℝ, |(γ t).2| ≤ M) ∧
      ((∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Upos) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Uneg) ∨
       (∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Uneg) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Upos)) :=
  (abs_w_eq_one_and_sep_pos (w := 1) hsm (by simpa using hper) hinj_cyl himm zero_lt_one).2

end HeliumNearbyLag1D.Winding
end WindingNumberSec

theorem OMA.solution : OMA.R_wp_nearby_lagrangian_conjecture_R1_H1_R1.H1 := by
  intro γ w hsm hper hinj_cyl himm hexact
  have hinj0 : ∀ t₁ t₂, γ t₁ = γ t₂ → ∃ k : ℤ, t₁ = t₂ + k := fun t₁ t₂ h =>
    hinj_cyl t₁ t₂ 0 (by rw [Int.cast_zero]; exact h.trans (Prod.ext (add_zero _).symm (add_zero _).symm))
  have hw_ne_r : (w : ℝ) ≠ 0 :=
    HeliumNearbyLag1D.Winding.winding_ne_zero_of_exact_closed hsm hper hinj0 himm hexact
  have hw_ne : w ≠ 0 := fun h => hw_ne_r (by exact_mod_cast h)
  refine ⟨HeliumNearbyLag1D.Winding.abs_w_eq_one_of_exact_cyl hsm hper hinj_cyl himm hw_ne, ?_⟩
  intro hw1; subst hw1
  exact HeliumNearbyLag1D.Winding.cyl_two_components_sep hsm (by simpa using hper) hinj_cyl himm
