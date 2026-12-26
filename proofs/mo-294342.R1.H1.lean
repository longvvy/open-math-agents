import OMAReductions.R_mo_294342_R1

-- Credit: @longvvy

open OMA.S_mo_294342
open MeasureTheory Real Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise

noncomputable section
namespace AxialTwist

private abbrev S := sphere (0 : Space) 1
private abbrev σ : Measure S := volume.toSphere

private lemma norm3 (u : Space) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc]

private lemma dot3 (u v : Space) : ⟪u, v⟫ = v 0 * u 0 + v 1 * u 1 + v 2 * u 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ, add_assoc]

private lemma normS (u : S) : ‖(u : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property

private lemma ints {E : Type} [NormedAddCommGroup E] {g : S → E} (h : Continuous g) :
    Integrable g σ := integrableOn_univ.mp (h.continuousOn.integrableOn_compact isCompact_univ)

private def ortho (f : Space → Space) (ha : ∀ u v, f (u + v) = f u + f v)
    (hm : ∀ (c : ℝ) u, f (c • u) = c • f u) (hn : ∀ u, ‖f u‖ ^ 2 = ‖u‖ ^ 2) :
    Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := f
      map_add' := ha
      map_smul' := hm
      norm_map' := fun u => by change ‖f u‖ = ‖u‖; nlinarith [hn u, norm_nonneg (f u), norm_nonneg u] } rfl

-- Orthogonal changes of variable preserve the cones defining surface measure.
private lemma invariant (e : Space ≃ₗᵢ[ℝ] Space) (g : Space → ℝ) :
    (∫ u : S, g (e u) ∂σ) = ∫ u : S, g u ∂σ := by
  let T : S ≃ₜ S := e.toHomeomorph.subtype (fun u => by
    change u ∈ sphere (0 : Space) 1 ↔ e u ∈ sphere (0 : Space) 1
    simp)
  have hT : MeasurePreserving T σ σ := by
    refine ⟨T.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply T.continuous.measurable hs,
      Measure.toSphere_apply' _ (T.continuous.measurable hs), Measure.toSphere_apply' _ hs]
    congr 1
    have he : ∀ A : Set Space, volume (e ⁻¹' A) = volume A := by
      intro A
      exact (e.toHomeomorph.measurableEmbedding.map_apply (volume : Measure Space) A).symm.trans
        (congrArg (fun m : Measure Space => m A) e.measurePreserving.map_eq)
    rw [← he (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
    congr 1
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨T u, hu, rfl⟩, (map_smul e r (u : Space)).symm⟩
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨T.symm u, ?_, rfl⟩, ?_⟩
      · simpa only [mem_preimage, T.apply_symm_apply] using hu
      · apply e.injective
        rw [map_smul, ← hx]
        exact congrArg (fun w : S => r • (w : Space)) (T.apply_symm_apply u)
  exact hT.integral_comp T.measurableEmbedding (fun u : S => g u)

private def swapYZ : Space ≃ₗᵢ[ℝ] Space :=
  ortho (fun u => !₂[u 0, u 2, u 1])
    (by intros; ext i; fin_cases i <;> rfl)
    (by intros; ext i; fin_cases i <;> rfl)
    (by intro u; simp [norm3]; ring)

private def flipY : Space ≃ₗᵢ[ℝ] Space :=
  ortho (fun u => !₂[u 0, -u 1, u 2])
    (by intros; ext i; fin_cases i <;> simp; ring)
    (by intros; ext i; fin_cases i <;> simp)
    (by intro u; simp [norm3])

private def turn (t : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  ortho (fun u => !₂[cos t * u 0 + sin t * u 1, cos t * u 1 - sin t * u 0, u 2])
    (by intros; ext i; fin_cases i <;> simp <;> ring)
    (by intros; ext i; fin_cases i <;> simp <;> ring)
    (by
      intro u
      simp [norm3]
      linear_combination (u 0 ^ 2 + u 1 ^ 2) * sin_sq_add_cos_sq t)

private lemma swap_integral (h : ℝ → ℝ → ℝ → ℝ) :
    (∫ u : S, h (u.val 0) (u.val 2) (u.val 1) ∂σ) =
      ∫ u : S, h (u.val 0) (u.val 1) (u.val 2) ∂σ :=
  invariant swapYZ (fun u => h (u 0) (u 1) (u 2))

private lemma square_integral (h : ℝ → ℝ) (hc : Continuous h) :
    2 * (∫ u : S, h (u.val 0) * u.val 1 ^ 2 ∂σ) =
      ∫ u : S, h (u.val 0) * (1 - u.val 0 ^ 2) ∂σ := by
  have he := swap_integral (fun x y _ => h x * y ^ 2)
  dsimp only at he
  rw [two_mul]
  nth_rw 1 [← he]
  rw [← integral_add (ints (by fun_prop)) (ints (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with u
  have hs := norm3 u.val
  rw [normS] at hs
  rw [← mul_add, show u.val 2 ^ 2 + u.val 1 ^ 2 = 1 - u.val 0 ^ 2 by linarith]

private lemma diff_constant (F D : ℝ → S → ℝ)
    (hc : ∀ t, Continuous (F t)) (hd : Continuous (Function.uncurry D))
    (h : ∀ t u, HasDerivAt (fun s => F s u) (D t u) t)
    (k : ℝ) (hk : ∀ t, (∫ u, F t u ∂σ) = k) : (∫ u, D 0 u ∂σ) = 0 := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_univ (X := S))).exists_bound_of_continuousOn
    hd.continuousOn
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ) (F := F) (F' := D)
    (bound := fun _ => C) (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t => (hc t).aestronglyMeasurable) (ints (hc 0))
    ((hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun u t ht => hC (t, u) ⟨ht, mem_univ _⟩)
    (integrable_const C) (Eventually.of_forall fun u t _ => h t u)
  have H' := H.2
  simp_rw [hk] at H'
  exact H'.unique (hasDerivAt_const _ _)

-- Differentiate the rotation-invariant integral of x^(n+1) y at t = 0.
private lemma recur (n : ℕ) :
    (n + 3 : ℝ) * (∫ u : S, u.val 0 ^ (n+2) ∂σ) =
    (n + 1 : ℝ) * (∫ u : S, u.val 0 ^ n ∂σ) := by
  let X := fun (t : ℝ) (u : S) => cos t * u.val 0 + sin t * u.val 1
  let Y := fun (t : ℝ) (u : S) => cos t * u.val 1 - sin t * u.val 0
  let F := fun t u => X t u ^ (n+1) * Y t u
  let D := fun t u => (n + 1 : ℝ) * (X t u ^ n * Y t u ^ 2) - X t u ^ (n+2)
  have hd (t : ℝ) (u : S) : HasDerivAt (fun s => F s u) (D t u) t := by
    have dx : HasDerivAt (fun s => X s u) (Y t u) t := by
      refine (((hasDerivAt_cos t).mul_const (u.val 0)).fun_add
        ((hasDerivAt_sin t).mul_const (u.val 1))).congr_deriv ?_
      dsimp [Y]; ring
    have dy : HasDerivAt (fun s => Y s u) (-X t u) t := by
      refine (((hasDerivAt_cos t).mul_const (u.val 1)).fun_sub
        ((hasDerivAt_sin t).mul_const (u.val 0))).congr_deriv ?_
      dsimp [X]; ring
    refine ((dx.fun_pow (n+1)).fun_mul dy).congr_deriv ?_
    dsimp [D]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hi := diff_constant F D (by intro t; unfold F X Y; fun_prop)
    (by unfold Function.uncurry D X Y; fun_prop) hd (∫ u : S, F 0 u ∂σ) (by
      intro t
      have he := invariant (turn t) (fun u => u 0 ^ (n+1) * u 1)
      exact he.trans (by simp [F, X, Y]))
  simp only [D, X, Y, cos_zero, sin_zero, one_mul, zero_mul, add_zero, sub_zero] at hi
  rw [integral_sub (ints (by fun_prop)) (ints (by fun_prop)), integral_const_mul] at hi
  have hs := square_integral (fun x => x ^ n) (by fun_prop)
  simp only [mul_sub, mul_one, ← pow_add] at hs
  rw [integral_sub (ints (by fun_prop)) (ints (by fun_prop))] at hs
  linear_combination -2 * hi + (n + 1 : ℝ) * hs

private lemma moments (n : ℕ) :
    (∫ u : S, u.val 0 ^ n ∂σ) = σ.real univ / 2 * ∫ x : ℝ in -1..1, x ^ n := by
  rw [integral_pow]
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one =>
    have he : (∫ u : S, cos π * u.val 0 + sin π * u.val 1 ∂σ) =
        ∫ u : S, u.val 0 ∂σ := invariant (turn π) (fun u => u 0)
    simp [integral_neg] at he
    norm_num
    linarith
  | more n ih _ =>
    have he := recur n
    rw [ih] at he
    apply mul_left_cancel₀ (show (n : ℝ) + 3 ≠ 0 by positivity)
    rw [he]
    push_cast
    rw [show n + 2 + 1 = n + 1 + 2 by omega, pow_add (-1 : ℝ) (n+1)]
    simp only [one_pow]
    field_simp
    ring

private lemma poly_slice (p : Polynomial ℝ) :
    (∫ u : S, p.eval (u.val 0) ∂σ) = σ.real univ / 2 * ∫ x : ℝ in -1..1, p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (ints (show Continuous (fun u : S => p.eval (u.val 0)) from p.continuous.comp (show Continuous (fun u : S => u.val 0) by fun_prop)))
        (ints (show Continuous (fun u : S => q.eval (u.val 0)) from q.continuous.comp (show Continuous (fun u : S => u.val 0) by fun_prop))),
      intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _), hp, hq, mul_add]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, integral_const_mul, intervalIntegral.integral_const_mul,
      moments]
    ring

-- Archimedes' zone formula, obtained from the moments by uniform approximation.
private lemma slice (h : ℝ → ℝ) (hc : Continuous h) :
    (∫ u : S, h (u.val 0) ∂σ) = σ.real univ / 2 * ∫ x : ℝ in -1..1, h x := by
  have hm : 0 ≤ σ.real univ := measureReal_nonneg
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (2 * σ.real univ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 h hc.continuousOn δ hd
  have h₁ : ‖∫ u : S, p.eval (u.val 0) - h (u.val 0) ∂σ‖ ≤ δ * σ.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with u
    have hu := PiLp.norm_apply_le u.val 0
    rw [normS, Real.norm_eq_abs] at hu
    rw [Real.norm_eq_abs]
    exact (hp _ (abs_le.mp hu)).le
  have h₂ : ‖∫ x : ℝ in -1..1, p.eval x - h x‖ ≤ δ * |(1 : ℝ) - (-1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [Real.norm_eq_abs]
    exact (hp x ⟨hx.1.le, hx.2⟩).le
  rw [integral_sub (ints (show Continuous (fun u : S => p.eval (u.val 0)) from p.continuous.comp (show Continuous (fun u : S => u.val 0) by fun_prop))) (ints (by fun_prop)),
    Real.norm_eq_abs, poly_slice] at h₁
  rw [intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), Real.norm_eq_abs] at h₂
  norm_num at h₂
  have hd' : δ * (2 * σ.real univ + 1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨hl, hu⟩ := abs_le.mp h₂
  obtain ⟨ha, hb⟩ := abs_le.mp h₁
  apply abs_le.mpr
  constructor <;> linarith only [hd, hd', ha, hb, mul_le_mul_of_nonneg_left hl hm,
    mul_le_mul_of_nonneg_left hu hm]

private lemma oddY (g : Space → ℝ) (h : ∀ u, g !₂[u 0, -u 1, u 2] = -g u) :
    (∫ u : S, g u ∂σ) = 0 := by
  have hi : (∫ u : S, g !₂[u.val 0, -u.val 1, u.val 2] ∂σ) = ∫ u : S, g u ∂σ :=
    invariant flipY g
  simp_rw [h, integral_neg] at hi
  linarith

private lemma cancel (g : ℝ → ℝ) (hg : Continuous g)
    (hz : (∫ x : ℝ in -1..1, g x * (1 - x ^ 2)) = 0) (i : Fin 3) :
    (∫ u : S, u.val 1 * g (u.val 0) * u.val i ∂σ) = 0 := by
  fin_cases i
  · exact oddY (fun u => u 1 * g (u 0) * u 0) (by intro u; simp)
  · have hs := square_integral g hg
    rw [slice (fun x => g x * (1 - x ^ 2)) (by fun_prop), hz, mul_zero] at hs
    refine (integral_congr_ae ?_).trans ((mul_eq_zero.mp hs).resolve_left (by norm_num))
    filter_upwards with u
    simp
    ring
  · exact oddY (fun u => u 1 * g (u 0) * u 2) (by intro u; simp)

private lemma cancelZ (g : ℝ → ℝ) (hg : Continuous g)
    (hz : (∫ x : ℝ in -1..1, g x * (1 - x ^ 2)) = 0) (i : Fin 3) :
    (∫ u : S, u.val 2 * g (u.val 0) * u.val i ∂σ) = 0 := by
  fin_cases i
  · exact (swap_integral (fun x y _ => y * g x * x)).trans (cancel g hg hz 0)
  · exact (swap_integral (fun x y z => y * g x * z)).trans (cancel g hg hz 2)
  · exact (swap_integral (fun x y _ => y * g x * y)).trans (cancel g hg hz 1)

-- A polynomial majorant suffices at c = √8.
private lemma cos_majorant (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let G : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hm : MonotoneOn G (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (by unfold G; fun_prop)
      (by unfold G; fun_prop) ?_
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    have hd := (((hasDerivAt_const t (1 : ℝ)).fun_sub
      (((hasDerivAt_id' t).fun_pow 2).div_const 2)).fun_add
        (((hasDerivAt_id' t).fun_pow 4).div_const 24)).fun_sub (hasDerivAt_cos t)
    unfold G
    rw [hd.deriv]
    norm_num
    linarith [sin_gt_sub_cube ht]
  have h := hm (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
  simp [G, show |x| ^ 4 = x ^ 4 by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]] at h
  linarith

private lemma cos_end :
    (∫ t : ℝ in -(2 * π)..2 * π, cos (√8 * cos t)) ≤ 0 := by
  let g : ℝ → ℝ := fun t => 1 - 4 * cos t ^ 2 + 8 / 3 * cos t ^ 4
  let G : ℝ → ℝ := fun t => ((2 / 3) * cos t ^ 2 - 1) * sin t * cos t
  have hd (t : ℝ) : HasDerivAt G (g t) t := by
    refine ((((((hasDerivAt_cos t).fun_pow 2).const_mul (2/3)).sub_const 1).fun_mul
      (hasDerivAt_sin t)).fun_mul (hasDerivAt_cos t)).congr_deriv ?_
    dsimp [g]
    linear_combination (1 - 2 * cos t ^ 2) * sin_sq_add_cos_sq t
  have hi : (∫ t : ℝ in -(2 * π)..2 * π, g t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)]
    simp [G]
  refine le_trans (intervalIntegral.integral_mono_on (by linarith [pi_pos])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (show Continuous g by unfold g; fun_prop) _ _) ?_) hi.le
  intro t _
  refine (cos_majorant _).trans (le_of_eq ?_)
  rw [show (√8 * cos t) ^ 4 = ((√8 * cos t) ^ 2) ^ 2 by ring, mul_pow,
    Real.sq_sqrt (by norm_num)]
  dsimp [g]
  ring

private lemma sine_zero (c : ℝ) :
    (∫ t : ℝ in -(2 * π)..2 * π, sin (c * cos t)) = 0 := by
  let g := fun t : ℝ => sin (c * cos t)
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    Continuous.intervalIntegrable (by unfold g; fun_prop) _ _
  have pair (a : ℝ) : (∫ t in a..a + π + π, g t) = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi a (a+π)) (hi _ _),
      ← intervalIntegral.integral_comp_add_right g π]
    simp [g, Real.cos_add_pi, intervalIntegral.integral_neg]
  have h₁ := pair (-(2 * π))
  have h₂ := pair 0
  rw [show -(2 * π) + π + π = 0 by ring] at h₁
  rw [show (0 : ℝ) + π + π = 2 * π by ring] at h₂
  change (∫ t in -(2 * π)..2 * π, g t) = 0
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi _ _), h₁, h₂, add_zero]

private lemma angle_parameter :
    ∃ c : ℝ, (∫ t : ℝ in -(2 * π)..2 * π, cos (c * cos t)) = 0 := by
  let J := fun c : ℝ => ∫ t : ℝ in -(2 * π)..2 * π, cos (c * cos t)
  have hc : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun c t => cos (c * cos t)) (by unfold Function.uncurry; fun_prop) continuous_const
  have h0 : 0 ≤ J 0 := by
    simp [J]
    linarith [pi_pos]
  obtain ⟨c, _, he⟩ := intermediate_value_Icc' (Real.sqrt_nonneg 8) hc.continuousOn
    (show (0 : ℝ) ∈ Icc (J √8) (J 0) from ⟨cos_end, h0⟩)
  exact ⟨c, he⟩

private def phase (x : ℝ) := 3 * π * (x - x ^ 3 / 3)
private def angle (c x : ℝ) := c * cos (phase x)
private def height (c : ℝ) (u : Space) :=
  u 1 * sin (angle c (u 0)) + u 2 * cos (angle c (u 0))

private lemma phase_deriv (x : ℝ) : HasDerivAt phase (3 * π * (1 - x ^ 2)) x := by
  refine (((hasDerivAt_id' x).fun_sub (((hasDerivAt_id' x).fun_pow 3).div_const 3)).const_mul
    (3 * π)).congr_deriv ?_
  norm_num

private lemma change_angle (g : ℝ → ℝ) (hc : Continuous g)
    (hz : (∫ t : ℝ in -(2 * π)..2 * π, g t) = 0) :
    (∫ x : ℝ in -1..1, g (phase x) * (1 - x ^ 2)) = 0 := by
  have hi := intervalIntegral.integral_comp_mul_deriv (a := (-1 : ℝ)) (b := 1)
    (f := phase) (f' := fun x => 3 * π * (1 - x ^ 2))
    (fun x _ => phase_deriv x) (by fun_prop) hc
  rw [show phase (-1) = -(2 * π) by unfold phase; ring,
    show phase 1 = 2 * π by unfold phase; ring, hz] at hi
  apply mul_left_cancel₀ (show 3 * π ≠ 0 by positivity)
  rw [mul_zero, ← intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ hi
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Function.comp_apply]
  ring

private lemma moment_zero (c : ℝ) (hc : (∫ t : ℝ in -(2 * π)..2 * π, cos (c * cos t)) = 0) :
    (∫ u : S, height c u • (u : Space) ∂σ) = 0 := by
  have hs := change_angle (fun t => sin (c * cos t)) (by fun_prop) (sine_zero c)
  have ht := change_angle (fun t => cos (c * cos t)) (by fun_prop) hc
  have hi : Integrable (fun u : S => height c u • (u : Space)) σ :=
    ints (by unfold height angle phase; fun_prop)
  ext i
  change EuclideanSpace.proj i (∫ u : S, height c u • (u : Space) ∂σ) = (0 : ℝ)
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  change (∫ u : S, height c u * u.val i ∂σ) = 0
  simp only [height, add_mul]
  rw [integral_add (ints (by unfold angle phase; fun_prop)) (ints (by unfold angle phase; fun_prop)),
    cancel (fun x => sin (angle c x)) (by unfold angle phase; fun_prop) hs i,
    cancelZ (fun x => cos (angle c x)) (by unfold angle phase; fun_prop) ht i, add_zero]

private def pole (c : ℝ) : Space := !₂[0, sin c, cos c]

private lemma unit_pole (c : ℝ) : ‖pole c‖ = 1 := by
  have hs : ‖pole c‖ ^ 2 = 1 := by simp [norm3, pole, sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (pole c)]

private lemma smooth (c : ℝ) : ContDiff ℝ 2 (height c) := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun u : Space => u i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  unfold height angle phase
  exact ((h 1).mul ((contDiff_const.mul
    ((contDiff_const.mul ((h 0).sub (((h 0).pow 3).div_const 3))).cos)).sin)).add
      ((h 2).mul ((contDiff_const.mul
        ((contDiff_const.mul ((h 0).sub (((h 0).pow 3).div_const 3))).cos)).cos))

private lemma odd_height (c : ℝ) (u : Space) : height c (-u) = -height c u := by
  have he : phase (-u 0) = -phase (u 0) := by unfold phase; ring
  simp [height, angle, he]
  ring

private lemma grad (c : ℝ) (u v : Space) :
    fderiv ℝ (height c) u v =
      deriv (angle c) (u 0) * (u 1 * cos (angle c (u 0)) - u 2 * sin (angle c (u 0))) * v 0 +
      sin (angle c (u 0)) * v 1 + cos (angle c (u 0)) * v 2 := by
  let P : Fin 3 → Space →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hp (i : Fin 3) (w : Space) : P i w = w i := rfl
  have ha : Differentiable ℝ (angle c) := by unfold angle phase; fun_prop
  have hd := (ha (P 0 u)).hasDerivAt.comp_hasFDerivAt u (P 0).hasFDerivAt
  have hh := (((P 1).hasFDerivAt (x := u)).mul hd.sin).add
    ((P 2).hasFDerivAt.mul hd.cos)
  have he := hh.fderiv
  change fderiv ℝ (height c) u = _ at he
  rw [he]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Function.comp_apply, hp]
  ring

private lemma stationary (c : ℝ) (v : Space) (hv : ⟪v, pole c⟫ = 0) :
    fderiv ℝ (height c) (pole c) v = 0 := by
  rw [dot3] at hv
  rw [grad]
  simp [pole, angle, phase, mul_comm (cos c) (sin c)] at hv ⊢
  exact hv

private lemma poles_only (c : ℝ) (u : Space) (hu : ‖u‖ = 1)
    (h : ∀ v : Space, ⟪v, u⟫ = 0 → fderiv ℝ (height c) u v = 0) :
    u = pole c ∨ u = -pole c := by
  let k := fderiv ℝ (height c) u u
  have hk (v : Space) : fderiv ℝ (height c) u v = k * ⟪v, u⟫ := by
    have ht := h (v - ⟪v, u⟫ • u) (by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      ring)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at ht
    exact ht.trans (mul_comm _ _)
  have hx := hk !₂[1, 0, 0]
  have hy := hk !₂[0, 1, 0]
  have hz := hk !₂[0, 0, 1]
  simp [grad, dot3] at hx hy hz
  have hs := sin_sq_add_cos_sq (angle c (u 0))
  rw [hy, hz] at hs
  have hn : k ≠ 0 := by intro he; simp [he] at hs
  have h0 : u 0 = 0 := by
    rw [hy, hz, show u 1 * (k * u 2) - u 2 * (k * u 1) = 0 by ring, mul_zero] at hx
    exact (mul_eq_zero.mp hx.symm).resolve_left hn
  have hu' := norm3 u
  rw [h0, hu] at hu'
  have hk2 : k ^ 2 = 1 := by
    linear_combination hs + k ^ 2 * hu'
  have ha : angle c (u 0) = c := by simp [h0, angle, phase]
  rw [ha] at hy hz
  rcases sq_eq_one_iff.mp hk2 with he | he
  · left
    rw [he, one_mul] at hy hz
    ext i
    fin_cases i <;> simp [pole, h0, hy, hz]
  · right
    rw [he, neg_one_mul] at hy hz
    ext i
    fin_cases i <;> simp [pole, h0, hy, hz]

-- At the pole the angle has zero velocity. Its acceleration cancels in the
-- second derivative because (sin c, cos c) is normal to its own circle.
private lemma second (c : ℝ) (v : Space) :
    iteratedDeriv 2 (fun t : ℝ => height c (cos t • pole c + sin t • v)) 0 = -1 := by
  let Y := fun (a b t : ℝ) => cos t * a + sin t * b
  let V := fun (a b t : ℝ) => -sin t * a + cos t * b
  have dy (a b t : ℝ) : HasDerivAt (Y a b) (V a b t) t :=
    ((hasDerivAt_cos t).mul_const a).fun_add ((hasDerivAt_sin t).mul_const b)
  have dv (a b : ℝ) : HasDerivAt (V a b) (-a) 0 := by
    refine (((hasDerivAt_sin 0).neg.mul_const a).fun_add
      ((hasDerivAt_cos 0).mul_const b)).congr_deriv ?_
    simp
  let B := fun t => angle c (sin t * v 0)
  have hB : ContDiff ℝ 2 B := by unfold B angle phase; fun_prop
  have db (t : ℝ) := (hB.differentiable (by norm_num) t).hasDerivAt
  have b0 : B 0 = c := by simp [B, angle, phase]
  have db0 : deriv B 0 = 0 := by
    have hp := (phase_deriv (sin 0 * v 0)).comp 0 ((hasDerivAt_sin 0).mul_const (v 0))
    have he : deriv B 0 = _ := (hp.cos.const_mul c).deriv
    rw [he]
    simp [phase]
  let y := Y (sin c) (v 1)
  let z := Y (cos c) (v 2)
  let y' := V (sin c) (v 1)
  let z' := V (cos c) (v 2)
  let W := fun t => y t * sin (B t) + z t * cos (B t)
  have hw : (fun t : ℝ => height c (cos t • pole c + sin t • v)) = W := by
    ext t
    simp [height, pole, W, y, z, Y, B]
  let D := fun t => (y' t * sin (B t) + y t * (cos (B t) * deriv B t)) +
    (z' t * cos (B t) + z t * (-sin (B t) * deriv B t))
  have hd : deriv W = D := by
    funext t
    exact (((dy _ _ t).fun_mul (db t).sin).fun_add
      ((dy _ _ t).fun_mul (db t).cos)).deriv
  have ddb := (hB.differentiable_deriv_two 0).hasDerivAt
  rw [hw, iteratedDeriv_succ (n := 1), iteratedDeriv_one, hd]
  have he : HasDerivAt D (-1) 0 := by
    refine ((((dv (sin c) (v 1)).fun_mul (db 0).sin).fun_add
      ((dy (sin c) (v 1) 0).fun_mul ((db 0).cos.fun_mul ddb))).fun_add
      (((dv (cos c) (v 2)).fun_mul (db 0).cos).fun_add
        ((dy (cos c) (v 2) 0).fun_mul ((db 0).sin.neg.fun_mul ddb)))).congr_deriv ?_
    simp [db0, b0, Y]
    linear_combination -sin_sq_add_cos_sq c
  exact he.deriv

end AxialTwist

open AxialTwist

theorem OMA.solution : OMA.R_mo_294342_R1.H1 := by
  obtain ⟨c, hc⟩ := angle_parameter
  refine ⟨height c, smooth c, odd_height c, moment_zero c hc, pole c, unit_pole c, stationary c,
    ?_, poles_only c⟩
  intro v _ _
  rw [second]
  norm_num

end
