import OMAReductions.R_mo_433042_R1
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

-- Credit: @longvvy

open Set Filter Metric MeasureTheory OMA.S_mo_433042
open scoped ContDiff ENNReal Convolution Topology

noncomputable section
namespace LocalCompactness

-- Repeated scalar mean value estimates on two separated subintervals.
private lemma someBound (n : ℕ) (C a b : ℝ) (hab : a < b) :
    ∃ D : ℝ, ∀ f : ℕ → ℝ → ℝ, (∀ i t, HasDerivAt (f i) (f (i+1) t) t) →
      (∀ t ∈ Icc a b, ‖f 0 t‖ ≤ C) → ∃ t ∈ Icc a b, ‖f n t‖ ≤ D := by
  induction n generalizing a b with
  | zero => exact ⟨C, fun _ _ h => ⟨a, left_mem_Icc.mpr hab.le, h a (left_mem_Icc.mpr hab.le)⟩⟩
  | succ n ih =>
    obtain ⟨l, hal, hlb⟩ := exists_between hab
    obtain ⟨r, hlr, hrb⟩ := exists_between hlb
    obtain ⟨A, hA⟩ := ih a l hal
    obtain ⟨B, hB⟩ := ih r b hrb
    refine ⟨(B+A)/(r-l), fun f h hf => ?_⟩
    obtain ⟨x, ⟨hax,hxl⟩, hx⟩ := hA f h fun t ht => hf t ⟨ht.1, ht.2.trans hlb.le⟩
    obtain ⟨y, ⟨hry,hyb⟩, hy⟩ := hB f h fun t ht => hf t ⟨by linarith [ht.1], ht.2⟩
    have hxy := (hxl.trans_lt hlr).trans_le hry
    obtain ⟨t, ⟨hxt, hty⟩, ht⟩ := exists_hasDerivAt_eq_slope (f n) (f (n+1)) hxy
      (fun s _ => (h n s).continuousAt.continuousWithinAt) (fun s _ => h n s)
    refine ⟨t, ⟨hax.trans hxt.le, hty.le.trans hyb⟩, ?_⟩
    rw [ht, norm_div, Real.norm_eq_abs (y-x), abs_of_pos (sub_pos.mpr hxy)]
    have hnum := (norm_sub_le _ _).trans (add_le_add hy hx)
    exact div_le_div₀ ((norm_nonneg _).trans hnum) hnum (sub_pos.mpr hlr) (by linarith)

private lemma firstBound (k : ℕ) (hk : 1 ≤ k) (C : ℝ) (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f : ℕ → ℝ → ℝ, (∀ i t, HasDerivAt (f i) (f (i+1) t) t) →
      (∀ t ∈ Icc (0:ℝ) 1, ‖f 0 t‖ ≤ C) →
      (∀ t ∈ Icc (0:ℝ) 1, ‖f k t‖ ≤ C) → ∀ t ∈ Icc (0:ℝ) 1, ‖f 1 t‖ ≤ L := by
  induction k, hk using Nat.le_induction generalizing C with
  | base => exact ⟨C,hC,fun _ _ _ h => h⟩
  | succ n hn ih =>
    obtain ⟨D,hD⟩ := someBound n C 0 1 zero_lt_one
    obtain ⟨L,hL,h⟩ := ih (C + |D|) (by positivity)
    refine ⟨L,hL,fun f hf h0 h1 => h f hf (fun t ht => (h0 t ht).trans
      (le_add_of_nonneg_right (abs_nonneg D))) ?_⟩
    obtain ⟨x,hx,hfx⟩ := hD f hf h0
    intro t ht
    have hdist := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => (hf n y).differentiableAt)
      (fun y hy => by rw [(hf n y).deriv]; exact h1 y hy) hx ht
    have htx : ‖t-x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]
    exact (norm_le_norm_sub_add (f n t) (f n x)).trans (add_le_add
      (hdist.trans (mul_le_of_le_one_right hC htx)) (hfx.trans (le_abs_self _)))

variable {d k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def D (n : ℕ) (v : Space d) (f : Space d → F) (x : Space d) :=
  iteratedFDeriv ℝ n f x (fun _ => v)

private lemma D_zero (v : Space d) (f : Space d → F) : D 0 v f = f := by
  funext x
  exact iteratedFDeriv_zero_apply _

private lemma D_succ (n : ℕ) (v : Space d) {f : Space d → F} (hf : ContDiff ℝ ∞ f)
    (x : Space d) : D (n+1) v f x = fderiv ℝ (D n v f) x v := by
  have h := hf.differentiable_iteratedFDeriv (m := n) (by exact_mod_cast ENat.natCast_lt_top n) x
  exact h.iteratedFDeriv_succ_apply_left' (m := fun _ => v)

private lemma D_diff (n : ℕ) (v : Space d) {f : Space d → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (D n v f) := by
  induction n with
  | zero => rwa [D_zero]
  | succ n ih =>
    rw [show D (n+1) v f = _ from funext (D_succ n v hf)]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private lemma D_line {f : Space d → F} (hf : ContDiff ℝ ∞ f) (v x : Space d)
    (l : F →L[ℝ] ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => l (D n v f (x + s • v))) (l (D (n+1) v f (x + t • v))) t := by
  rw [D_succ n v hf]
  have ht : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact l.hasFDerivAt.comp_hasDerivAt t
    (((D_diff n v hf).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht)

private abbrev axis (i : Fin d) : Space d := EuclideanSpace.single i 1

private lemma operatorBound (L : ℝ) (hL : 0 ≤ L) (A : Space d →L[ℝ] F)
    (h : ∀ i, ‖A (axis i)‖ ≤ L) : ‖A‖ ≤ d * L := by
  refine A.opNorm_le_bound (by positivity) fun z => ?_
  have he : ∑ i, z i • axis i = z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z
  calc
    ‖A z‖ = ‖∑ i, z i • A (axis i)‖ := by
      conv => lhs; rw [← he, map_sum]
      simp only [map_smul]
    _ ≤ ∑ _i : Fin d, ‖z‖ * L := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le z i) (h i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp; ring

private lemma smoothBound (d k : ℕ) (hk : 1 ≤ k) (C : ℝ) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : Space d → F, ContDiff ℝ ∞ f →
      (∀ x, ‖f x‖ ≤ C) → (∀ i x, ‖x‖ ≤ 2 → ‖D k (axis i) f x‖ ≤ C) →
      ∀ x, ‖x‖ ≤ 1 → dist (f x) (f 0) ≤ M * ‖x‖ := by
  obtain ⟨L,hL,h⟩ := firstBound k hk C hC
  refine ⟨d * L, by positivity, fun f hf h0 hkf x hx => ?_⟩
  have hb : ∀ y ∈ closedBall (0 : Space d) 1, ‖fderiv ℝ f y‖ ≤ d * L := by
    intro y hy
    rw [mem_closedBall, dist_zero_right] at hy
    refine operatorBound L hL _ fun i => ?_
    by_cases hz : ‖fderiv ℝ f y (axis i)‖ = 0
    · exact hz.le.trans hL
    obtain ⟨l,hl,he⟩ := exists_dual_vector ℝ _ hz
    have hl' (z : F) : ‖l z‖ ≤ ‖z‖ := by simpa [hl] using l.le_opNorm z
    have ht := h (fun n t => l (D n (axis i) f (y + t • axis i)))
      (D_line hf _ y l)
      (by intro t _; rw [D_zero]; exact (hl' _).trans (h0 _))
      (by
        intro t ht
        refine (hl' _).trans (hkf i _ ((norm_add_le _ _).trans ?_))
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, axis, EuclideanSpace.single, PiLp.norm_single,
          norm_one, mul_one]
        linarith [ht.2]) 0 (left_mem_Icc.mpr zero_le_one)
    simpa [D, show l (fderiv ℝ f y (axis i)) = ‖fderiv ℝ f y (axis i)‖ from he] using ht
  rw [dist_eq_norm]
  simpa only [sub_zero] using (convex_closedBall (0 : Space d) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf.differentiable (by simp) y) hb (mem_closedBall_self zero_le_one)
    (mem_closedBall.mpr ((dist_zero_right _).le.trans hx))

private lemma D_support (n : ℕ) (v : Space d) (φ : Space d → ℝ) :
    tsupport (D n v φ) ⊆ tsupport φ := by
  refine Subset.trans (closure_mono ?_) (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n)
  intro x hx h
  apply hx
  simp [D, show iteratedFDeriv ℝ n φ x = 0 from h]

private def smooth (f : Space d → F) (φ : Space d → ℝ) :=
  f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] φ

private lemma smooth_diff {f : Space d → F} (hf : Continuous f) {φ : Space d → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (smooth f φ) :=
  hc.contDiff_convolution_right _ hf.locallyIntegrable hφ

private lemma smooth_D {f : Space d → F} (hf : Continuous f) {φ : Space d → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ) (v : Space d) (n : ℕ) :
    D n v (smooth f φ) = smooth f (D n v φ) := by
  induction n with
  | zero => rw [D_zero, D_zero]
  | succ n ih =>
    have hd := D_diff n v hφ
    have hdc : HasCompactSupport (D n v φ) :=
      hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (D_support n v φ)
    funext x
    rw [D_succ n v (smooth_diff hf hc hφ), ih]
    unfold smooth
    rw [(hdc.hasFDerivAt_convolution_right _ hf.locallyIntegrable
      (hd.of_le (by simp)) x).fderiv, convolution_precompR_apply _ hf.locallyIntegrable
        (hdc.fderiv ℝ) (hd.continuous_fderiv (by simp))]
    rw [show D (n+1) v φ = _ from funext (D_succ n v hφ)]

variable [CompleteSpace F]

private lemma smooth_norm {f : Space d → F} (hf : Continuous f) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C) (b : ContDiffBump (0 : Space d)) (y : Space d) :
    ‖smooth f (b.normed volume) y‖ ≤ C := by
  unfold smooth
  rw [convolution_flip, ← dist_zero_right]
  exact dist_convolution_le hC b.support_normed_eq.subset b.nonneg_normed b.integral_normed
    hf.aestronglyMeasurable fun x _ => by rw [dist_zero_right]; exact h x

private lemma smooth_close {f : Space d → F} (hf : Continuous f) {ε : ℝ}
    (b : ContDiffBump (0 : Space d)) (y : Space d)
    (h : ∀ x ∈ ball y b.rOut, dist (f x) (f y) ≤ ε) :
    dist (smooth f (b.normed volume) y) (f y) ≤ ε := by
  unfold smooth
  rw [convolution_flip]
  exact b.dist_normed_convolution_le hf.aestronglyMeasurable h

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

-- Restrict only after translating, to keep translations measure preserving.
private def orbit (B : Set (Space d)) (U : Lp ℝ q (volume : Measure (Space d)))
    (y : Space d) : Lp ℝ q (volume.restrict B) :=
  LpToLpRestrictCLM _ _ ℝ volume q B
    (Lp.compMeasurePreserving _ (measurePreserving_sub_right volume y) U)

private lemma orbit_cont (hq : q ≠ ⊤) (B : Set (Space d))
    (U : Lp ℝ q (volume : Measure (Space d))) : Continuous (orbit B U) := by
  let a : C(Space d × Space d, Space d) := ⟨fun p => p.2 - p.1, by fun_prop⟩
  have hm : ∀ y, MeasurePreserving (a.curry y) volume volume :=
    fun y => measurePreserving_sub_right volume y
  exact (LpToLpRestrictCLM _ _ ℝ volume q B).continuous.comp
    (continuous_const.compMeasurePreservingLp a.curry.continuous hm hq)

private lemma orbit_norm (B : Set (Space d)) (U : Lp ℝ q (volume : Measure (Space d)))
    (y : Space d) : ‖orbit B U y‖ ≤ ‖U‖ :=
  (norm_Lp_toLp_restrict_le B _).trans (Lp.norm_compMeasurePreserving U
    (measurePreserving_sub_right volume y)).le

private lemma orbit_coe (B : Set (Space d)) (U : Lp ℝ q (volume : Measure (Space d)))
    {u : Space d → ℝ} (hu : U =ᵐ[volume] u) (y : Space d) :
    orbit B U y =ᵐ[volume.restrict B] fun x => u (x - y) := by
  have hm := measurePreserving_sub_right volume y
  exact (LpToLpRestrictCLM_coeFn ℝ B _).trans (ae_restrict_of_ae
    ((Lp.coeFn_compMeasurePreserving U hm).trans (hm.quasiMeasurePreserving.ae_eq_comp hu)))

private lemma setFunctional {μ : Measure (Space d)} [IsFiniteMeasure μ] (q : ℝ≥0∞)
    [Fact (1 ≤ q)] {s : Set (Space d)} (hs : MeasurableSet s) :
    ∃ L : Lp ℝ q μ →L[ℝ] ℝ, ∀ f, L f = ∫ x in s, f x ∂μ := by
  let : q.HolderConjugate q.conjExponent := .conjExponent Fact.out
  let : q.conjExponent.HolderConjugate q := ENNReal.HolderConjugate.symm
  let : Fact (1 ≤ q.conjExponent) := ⟨ENNReal.HolderConjugate.one_le q.conjExponent q⟩
  let g := indicatorConstLp q.conjExponent hs (measure_ne_top μ s) (1 : ℝ)
  refine ⟨((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q q.conjExponent).flip g, fun f => ?_⟩
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral,
    ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := q.conjExponent) (hs := hs)
    (hμs := measure_ne_top μ s) (c := (1 : ℝ))] with x hx
  change f x * g x = _
  unfold g
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

-- Evaluate an Lp-valued convolution by testing on every measurable subset.
private lemma smooth_orbit_aux (hq : q ≠ ⊤) (B : Set (Space d))
    [IsFiniteMeasure (volume.restrict B)] (U : Lp ℝ q (volume : Measure (Space d)))
    {u : Space d → ℝ} (hu : U =ᵐ[volume] u) (hi : Integrable u)
    {φ : Space d → ℝ} (hc : HasCompactSupport φ) (hφ : Continuous φ) (y : Space d) :
    ⇑(smooth (orbit B U) φ y) =ᵐ[volume.restrict B] fun x =>
      ∫ z, φ (y - z) * u (x - z) := by
  let μ := (volume : Measure (Space d)).restrict B
  let H : Space d → Space d → ℝ := fun x z => φ (y-z) * u (x-z)
  have hH : Integrable (Function.uncurry H) (μ.prod volume) :=
    (((hφ.integrable_of_hasCompactSupport hc).comp_sub_left y).convolution_integrand
      (ContinuousLinearMap.mul ℝ ℝ) hi).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
  let K : Space d → Lp ℝ q μ := fun z => φ (y-z) • orbit B U z
  have hK : Integrable K :=
    hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (orbit_cont hq B U).locallyIntegrable hφ y
  change (⇑(∫ z, K z)) =ᵐ[μ] fun x => ∫ z, H x z
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable Fact.out) hH.integral_prod_left
  intro s hs _
  obtain ⟨L,hL⟩ := setFunctional (μ := μ) q hs
  have hHs : Integrable (Function.uncurry H) ((μ.restrict s).prod volume) :=
    hH.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  change (∫ x in s, (∫ z, K z) x ∂μ) = ∫ x in s, (∫ z, H x z) ∂μ
  rw [← hL, ← L.integral_comp_comm hK, integral_integral_swap hHs]
  apply integral_congr_ae
  filter_upwards with z
  rw [hL]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [Lp.coeFn_smul (φ (y-z)) (orbit B U z), orbit_coe B U hu z] with x hx hx'
  change (φ (y-z) • orbit B U z) x = _
  rw [hx, Pi.smul_apply, hx']
  rfl

private def kernel (φ u : Space d → ℝ) (a : Space d) : ℝ :=
  ∫ z, u z * φ (a + z)

private lemma smooth_orbit (hq : q ≠ ⊤) (B : Set (Space d))
    [IsFiniteMeasure (volume.restrict B)] (U : Lp ℝ q (volume : Measure (Space d)))
    {u : Space d → ℝ} (hu : U =ᵐ[volume] u) (hi : Integrable u)
    {φ : Space d → ℝ} (hc : HasCompactSupport φ) (hφ : Continuous φ) (y : Space d) :
    ⇑(smooth (orbit B U) φ y) =ᵐ[volume.restrict B] fun x => kernel φ u (y-x) := by
  filter_upwards [smooth_orbit_aux hq B U hu hi hc hφ y] with x hx
  rw [hx, kernel, ← integral_sub_left_eq_self (fun z => u z * φ (y - x + z)) volume x]
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_comm, show y-x+(x-z) = y-z by abel]

private abbrev ballR (d : ℕ) (R : ℝ) := closedBall (0 : Space d) R
private abbrev big (d : ℕ) (R : ℝ) := ballR d (|R| + 3)

private lemma in_big {R : ℝ} {x : Space d} (hx : x ∈ ballR d R) :
    x ∈ big d R :=
  closedBall_subset_closedBall (by linarith [le_abs_self R] : R ≤ |R| + 3) hx

private lemma kernel_cut {R : ℝ} {x y : Space d} (hx : x ∈ ballR d R)
    (hy : ‖y‖ ≤ 2) {φ : Space d → ℝ} (hs : tsupport φ ⊆ ballR d 1)
    (u : Space d → ℝ) :
    kernel φ ((big d R).indicator u) (y-x) = kernel φ u (y-x) := by
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : φ (y-x+z) = 0
  · simp [h]
  have hz := hs (subset_tsupport φ (show y-x+z ∈ Function.support φ from h))
  rw [ballR, mem_closedBall, dist_zero_right] at hx hz
  have h' : z ∈ big d R := by
    rw [big, ballR, mem_closedBall, dist_zero_right]
    have h1 := norm_sub_le (y-x+z) (y-x)
    rw [add_sub_cancel_left] at h1
    linarith [norm_sub_le y x, le_abs_self R]
  rw [indicator_of_mem h']

private def Prepared (R C : ℝ) (u : Space d → ℝ)
    (U : Lp ℝ q (volume : Measure (Space d))) : Prop :=
  U =ᵐ[volume] (big d R).indicator u ∧ Integrable ((big d R).indicator u) ∧ ‖U‖ ≤ C

private lemma local_deriv (hq : q ≠ ⊤) {R C : ℝ} {u g : Space d → ℝ}
    {U G : Lp ℝ q (volume : Measure (Space d))}
    (hu : Prepared R C u U) (hg : Prepared R C g G)
    {v : Space d} (hw : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * D k v φ x) = (-1 : ℝ)^k * ∫ x, g x * φ x)
    {φ : Space d → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ ballR d 1) (y : Space d) (hy : ‖y‖ ≤ 2) :
    D k v (smooth (orbit (ballR d R) U) φ) y =
      ((-1 : ℝ)^k) • smooth (orbit (ballR d R) G) φ y := by
  have : IsFiniteMeasure (volume.restrict (ballR d R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hd : HasCompactSupport (D k v φ) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (D_support k v φ)
  rw [smooth_D (orbit_cont hq _ _) hc hφ]
  apply Lp.ext
  filter_upwards [ae_restrict_mem (show MeasurableSet (ballR d R) from
    isClosed_closedBall.measurableSet),
    smooth_orbit hq (ballR d R) U hu.1 hu.2.1 hd (D_diff k v hφ).continuous y,
    smooth_orbit hq (ballR d R) G hg.1 hg.2.1 hc hφ.continuous y,
    Lp.coeFn_smul ((-1 : ℝ)^k) (smooth (orbit (ballR d R) G) φ y)] with x hx h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul,
    kernel_cut hx hy ((D_support k v φ).trans hs), kernel_cut hx hy hs]
  have h := hw (fun z => φ (y-x+z)) (hφ.comp (contDiff_const.add contDiff_id))
    (hc.comp_homeomorph (Homeomorph.addLeft (y-x)))
  simpa only [kernel, D, iteratedFDeriv_comp_add_left] using h

-- Pass to the unsmoothed translation map at two points at a time.
private lemma pass_bound {f : Space d → F} (hf : Continuous f) {M : ℝ}
    (h : ∀ b : ContDiffBump (0 : Space d), b.rOut ≤ 1 → ∀ x, ‖x‖ ≤ 1 →
      dist (smooth f (b.normed volume) x) (smooth f (b.normed volume) 0) ≤ M * ‖x‖)
    (x : Space d) (hx : ‖x‖ ≤ 1) : dist (f x) (f 0) ≤ M * ‖x‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a,ha,ha'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/2) (by positivity)
  obtain ⟨c,hc,hc'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) (ε/2) (by positivity)
  let r := min 1 (min a c)
  have hr : 0 < r := lt_min zero_lt_one (lt_min ha hc)
  let b : ContDiffBump (0 : Space d) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have h1 : dist (smooth f (b.normed volume) x) (f x) ≤ ε/2 :=
    smooth_close hf b x fun _ ht => (ha' ((mem_ball.mp ht).trans_le
      ((min_le_right 1 _).trans (min_le_left a c)))).le
  have h2 : dist (smooth f (b.normed volume) 0) (f 0) ≤ ε/2 :=
    smooth_close hf b 0 fun _ ht => (hc' ((mem_ball.mp ht).trans_le
      ((min_le_right 1 _).trans (min_le_right a c)))).le
  rw [dist_comm] at h1
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add h1
    (h b (min_le_left _ _) x hx)) h2).trans (by linarith))

private lemma approx (d k : ℕ) (hk : 1 ≤ k) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) (R C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ContDiffBump (0 : Space d), ∀ (u : Space d → ℝ)
      (U : Lp ℝ q (volume : Measure (Space d))), Prepared R C u U →
      (∀ i : Fin d, ∃ (g : Space d → ℝ) (G : Lp ℝ q (volume : Measure (Space d))),
        Prepared R C g G ∧ ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∫ x, u x * D k (axis i) φ x) = (-1 : ℝ)^k * ∫ x, g x * φ x) →
      dist (smooth (orbit (ballR d R) U) (b.normed volume) 0)
        (orbit (ballR d R) U 0) ≤ ε := by
  obtain ⟨M,hM,h⟩ := smoothBound (F := Lp ℝ q (volume.restrict (ballR d R))) d k hk C hC
  obtain ⟨r,hr,hr'⟩ := exists_pos_mul_lt hε M
  have hr1 := lt_min zero_lt_one hr
  let b : ContDiffBump (0 : Space d) :=
    ⟨min 1 r / 2, min 1 r, half_pos hr1, half_lt_self hr1⟩
  refine ⟨b, fun u U hu hg => ?_⟩
  have hU := orbit_cont hq (ballR d R) U
  have ht : ∀ x, ‖x‖ ≤ 1 → dist (orbit (ballR d R) U x)
      (orbit (ballR d R) U 0) ≤ M * ‖x‖ := by
    apply pass_bound hU
    intro a ha
    apply h _ (smooth_diff hU a.hasCompactSupport_normed a.contDiff_normed)
      (smooth_norm hU hC (fun y => (orbit_norm _ _ y).trans hu.2.2) a)
    intro i y hy
    obtain ⟨g,G,hG,hw⟩ := hg i
    have hs : tsupport (a.normed volume) ⊆ ballR d 1 := by
      rw [a.tsupport_normed_eq]
      exact closedBall_subset_closedBall ha
    rw [local_deriv hq hu hG hw a.hasCompactSupport_normed a.contDiff_normed hs y hy,
      norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact smooth_norm (orbit_cont hq _ G) hC (fun z => (orbit_norm _ _ z).trans hG.2.2) a y
  apply smooth_close hU
  intro x hx
  rw [mem_ball, dist_zero_right] at hx
  exact (ht x (hx.le.trans (min_le_left _ _))).trans
    ((mul_le_mul_of_nonneg_left (hx.le.trans (min_le_right _ _)) hM).trans hr'.le)

private lemma net_of_tb {X : Type} [MetricSpace X] (f : ℕ → X)
    (h : TotallyBounded (range f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a : Fin m → ℕ), ∀ j, ∃ i, dist (f j) (f (a i)) < ε := by
  obtain ⟨t, ht, hfin, hnet⟩ := Metric.finite_approx_of_totallyBounded h ε hε
  let := hfin.fintype
  let e := Fintype.equivFin t
  choose a ha using fun x : t => show ∃ j, f j = x.1 from ht x.2
  refine ⟨_, fun i => a (e.symm i), fun j => ?_⟩
  obtain ⟨x,hx,hjx⟩ := mem_iUnion₂.mp (hnet (mem_range_self j))
  refine ⟨e ⟨x,hx⟩, ?_⟩
  simp only [e.symm_apply_apply, ha]
  exact hjx

private lemma ascoli_net (R : ℝ) (w : ℕ → Space d → ℝ)
    (hb : ∃ A : ℝ, ∀ j x, ‖w j x‖ ≤ A)
    (he : UniformEquicontinuous w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a : Fin m → ℕ), ∀ j, ∃ i, ∀ x ∈ ballR d R,
      dist (w j x) (w (a i) x) ≤ ε := by
  have : CompactSpace (ballR d R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f := fun j => BoundedContinuousFunction.mkOfCompact
    (⟨fun x : ballR d R => w j x, (he.equicontinuous.continuous j).comp continuous_subtype_val⟩ :
      C(ballR d R, ℝ))
  obtain ⟨A,hA⟩ := hb
  have hc : IsCompact (closure (range f)) := by
    refine BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0 : ℝ) A) _
      ?_ ?_
    · rintro _ x ⟨j,rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact hA j x
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro η hη
      obtain ⟨δ,hδ,h⟩ := Metric.uniformEquicontinuous_iff.mp he η hη
      refine ⟨δ,hδ,fun y hy => ?_⟩
      rintro ⟨_,j,rfl⟩
      exact h x y (show dist (x : Space d) y < δ from (dist_comm y x ▸ hy)) j
  obtain ⟨m,a,ha⟩ := net_of_tb f (hc.totallyBounded.subset subset_closure) hε
  refine ⟨m,a,fun j => ?_⟩
  obtain ⟨i,hi⟩ := ha j
  exact ⟨i, fun x hx => (BoundedContinuousFunction.dist_coe_le_dist
    (f := f j) (g := f (a i)) ⟨x,hx⟩).trans hi.le⟩

private lemma kernel_net (R : ℝ) {φ : Space d → ℝ} (hc : HasCompactSupport φ)
    (hφ : Continuous φ) (u : ℕ → Space d → ℝ) (hi : ∀ j, Integrable (u j))
    {A : ℝ} (hA : ∀ j, (∫ z, ‖u j z‖) ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a : Fin m → ℕ), ∀ j, ∃ i, ∀ x ∈ ballR d R,
      dist (kernel φ (u j) (0-x)) (kernel φ (u (a i)) (0-x)) ≤ ε := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hφ
  have hM0 := (norm_nonneg _).trans (hM 0)
  apply ascoli_net R (fun j x => kernel φ (u j) (0-x)) _ _ hε
  · refine ⟨A*M, fun j x => ?_⟩
    refine (norm_integral_le_of_norm_le ((hi j).norm.mul_const M) ?_).trans ?_
    · filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hA j) hM0
  · rw [Metric.uniformEquicontinuous_iff]
    intro η hη
    obtain ⟨r,hr,hr'⟩ := exists_pos_mul_lt hη A
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
      (hc.uniformContinuous_of_continuous hφ) r hr
    refine ⟨δ,hδ, fun x y hxy j => ?_⟩
    have hint (x : Space d) : Integrable (fun z => u j z * φ (0-x+z)) :=
      (hi j).mul_bdd (hφ.comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => hM _)
    rw [dist_eq_norm, kernel, kernel, ← integral_sub (hint x) (hint y)]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le ((hi j).norm.mul_const r) ?_) ?_
    · filter_upwards with z
      rw [← mul_sub, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← dist_eq_norm]
      exact (h (show dist (0-x+z) (0-y+z) < δ by rwa [dist_add_right, dist_sub_left])).le
    · rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_right (hA j) hr.le).trans_lt hr'

private lemma L1_bound {R C : ℝ} (u : ℕ → Space d → ℝ)
    (U : ℕ → Lp ℝ q (volume : Measure (Space d))) (hu : ∀ j, Prepared R C (u j) (U j)) :
    ∃ A : ℝ, ∀ j, (∫ z, ‖(big d R).indicator (u j) z‖) ≤ A := by
  let Q := big d R
  have hQ : MeasurableSet Q := isClosed_closedBall.measurableSet
  have : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  obtain ⟨L,hL⟩ := setFunctional (μ := volume.restrict Q) q MeasurableSet.univ
  refine ⟨‖L‖ * C, fun j => ?_⟩
  let V := LpToLpRestrictCLM _ _ ℝ volume q Q (U j)
  let W := (Lp.memLp V).norm.toLp _
  have hn : ‖W‖ ≤ C := by
    have he : ‖W‖ = ‖V‖ := by
      unfold W
      rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
    rw [he]
    exact (norm_Lp_toLp_restrict_le _ _).trans (hu j).2.2
  have he : (∫ z, ‖Q.indicator (u j) z‖) = L W := by
    rw [hL, setIntegral_univ, ← integral_indicator hQ]
    apply integral_congr_ae
    have hv : V =ᵐ[volume.restrict Q] Q.indicator (u j) :=
      (LpToLpRestrictCLM_coeFn ℝ Q _).trans (ae_restrict_of_ae (hu j).1)
    have hw : W =ᵐ[volume.restrict Q] fun z => ‖Q.indicator (u j) z‖ :=
      ((Lp.memLp V).norm.coeFn_toLp).trans (by
        filter_upwards [hv] with z hz
        rw [hz])
    filter_upwards [(ae_restrict_iff' hQ).mp hw] with z hz
    by_cases h : z ∈ Q
    · simpa only [indicator_of_mem h] using (hz h).symm
    · simp [h]
  rw [he]
  exact (le_abs_self _).trans ((L.le_opNorm W).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))

private lemma smooth_net (hq : q ≠ ⊤) {R C : ℝ} (u : ℕ → Space d → ℝ)
    (U : ℕ → Lp ℝ q (volume : Measure (Space d))) (hu : ∀ j, Prepared R C (u j) (U j))
    {φ : Space d → ℝ} (hc : HasCompactSupport φ) (hφ : Continuous φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a : Fin m → ℕ), ∀ j, ∃ i,
      dist (smooth (orbit (ballR d R) (U j)) φ 0)
        (smooth (orbit (ballR d R) (U (a i))) φ 0) < ε := by
  have : IsFiniteMeasure (volume.restrict (ballR d R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  obtain ⟨η,hη,h⟩ := exists_pos_mul_lt hε
    ((measureUnivNNReal (volume.restrict (ballR d R)) : ℝ) ^ q.toReal⁻¹)
  obtain ⟨A,hA⟩ := L1_bound u U hu
  obtain ⟨m,a,ha⟩ := kernel_net R hc hφ (fun j => (big d R).indicator (u j))
    (fun j => (hu j).2.1) hA hη
  have he (j : ℕ) := smooth_orbit hq (ballR d R) (U j) (hu j).1 (hu j).2.1 hc hφ 0
  refine ⟨m,a,fun j => ?_⟩
  obtain ⟨i, hi⟩ := ha j
  refine ⟨i, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_of_ae_bound hη.le ?_) h
  filter_upwards [ae_restrict_mem (show MeasurableSet (ballR d R) from
    isClosed_closedBall.measurableSet), Lp.coeFn_sub (smooth (orbit (ballR d R) (U j)) φ 0)
      (smooth (orbit (ballR d R) (U (a i))) φ 0), he j, he (a i)]
    with x hx hs hj hi'
  rw [hs, Pi.sub_apply, hj, hi', ← dist_eq_norm]
  exact hi x hx

-- Compare measures only on the two compact balls that occur in the argument.
private lemma densityBounds (R : ℝ) (ρ : Fin d → ℝ → ℝ)
    (hc : ∀ i, Continuous (ρ i)) (hp : ∀ i t, 0 < ρ i t) :
    ∃ a b : ℝ≥0∞, a ≠ ⊤ ∧ b ≠ ⊤ ∧
      volume.restrict (big d R) ≤ a • productDensity ρ ∧
      (productDensity ρ).restrict (ballR d R) ≤ b • volume.restrict (ballR d R) := by
  let w : Space d → ℝ := fun x => ∏ i, ρ i (x i)
  have hw : Continuous w := by
    unfold w
    exact continuous_finsetProd _ fun i _ => (hc i).comp (EuclideanSpace.proj i).continuous
  have hpos (x : Space d) : 0 < w x := Finset.prod_pos fun i _ => hp i _
  have hQ : IsCompact (big d R) := isCompact_closedBall _ _
  have hne : (big d R).Nonempty := ⟨0, mem_closedBall_self (by positivity)⟩
  obtain ⟨l,_,hl⟩ := hQ.exists_isMinOn hne hw.continuousOn
  obtain ⟨r,_,hr⟩ := hQ.exists_isMaxOn hne hw.continuousOn
  let c := ENNReal.ofReal (w l)
  have h0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (hpos l)).ne'
  refine ⟨c⁻¹, ENNReal.ofReal (w r), ENNReal.inv_ne_top.mpr h0, ENNReal.ofReal_ne_top, ?_, ?_⟩
  · have h : c • volume.restrict (big d R) ≤ productDensity ρ := by
      refine le_trans ?_ (Measure.restrict_le_self (μ := productDensity ρ) (s := big d R))
      rw [← withDensity_const, productDensity, restrict_withDensity isClosed_closedBall.measurableSet]
      apply withDensity_mono
      filter_upwards [ae_restrict_mem (show MeasurableSet (big d R) from
        isClosed_closedBall.measurableSet)] with x hx
      exact ENNReal.ofReal_le_ofReal (hl hx)
    calc
      volume.restrict (big d R) = c⁻¹ • (c • volume.restrict (big d R)) := by
        rw [smul_smul, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_smul]
      _ ≤ _ := by
        intro s
        rw [Measure.smul_apply, Measure.smul_apply]
        exact mul_le_mul_right (h s) _
  · rw [productDensity, restrict_withDensity isClosed_closedBall.measurableSet,
      ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (show MeasurableSet (ballR d R) from
      isClosed_closedBall.measurableSet)] with x hx
    exact ENNReal.ofReal_le_ofReal (hr (in_big hx))

private def factor (q c : ℝ≥0∞) := (c ^ (1/q).toReal).toReal

omit [Fact (1 ≤ q)] in
private lemma compare_norm {μ ν : Measure (Space d)} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hle : ν ≤ c • μ) {u : Space d → ℝ} (hu : MemLp u q μ) :
    (eLpNorm u q ν).toReal ≤ factor q c * (eLpNorm u q μ).toReal := by
  unfold factor
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc) hu.eLpNorm_ne_top)
      (eLpNorm_le_of_measure_le_smul hle)

private lemma prepare {μ : Measure (Space d)} {a : ℝ≥0∞} (ha : a ≠ ⊤) {R C : ℝ}
    (hle : volume.restrict (big d R) ≤ a • μ) {u : Space d → ℝ} (hu : MemLp u q μ)
    (hn : lpNorm u q μ ≤ C) :
    ∃ U : Lp ℝ q (volume : Measure (Space d)), Prepared R (factor q a * C) u U := by
  have hQ : MeasurableSet (big d R) := isClosed_closedBall.measurableSet
  have : IsFiniteMeasure (volume.restrict (big d R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hm := hu.of_measure_le_smul ha hle
  have hi := (memLp_indicator_iff_restrict hQ).mpr hm
  refine ⟨hi.toLp _, hi.coeFn_toLp, (integrable_indicator_iff hQ).mpr (hm.integrable Fact.out), ?_⟩
  rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hQ]
  refine (compare_norm ha hle hu).trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  rwa [toReal_eLpNorm hu.aestronglyMeasurable]

private lemma orbit_zero {u : Space d → ℝ} {U : Lp ℝ q (volume : Measure (Space d))}
    {R C : ℝ} (hu : Prepared R C u U) :
    orbit (ballR d R) U 0 =ᵐ[volume.restrict (ballR d R)] u := by
  filter_upwards [orbit_coe (ballR d R) U hu.1 0, ae_restrict_mem
    (show MeasurableSet (ballR d R) from isClosed_closedBall.measurableSet)] with x hx h
  rw [hx, sub_zero, indicator_of_mem (in_big h)]

private lemma back {μ : Measure (Space d)} {b : ℝ≥0∞} (hb : b ≠ ⊤) {R C : ℝ}
    (hle : μ.restrict (ballR d R) ≤ b • volume.restrict (ballR d R))
    {u v : Space d → ℝ} {U V : Lp ℝ q (volume : Measure (Space d))}
    (hu : Prepared R C u U) (hv : Prepared R C v V) (hm : MemLp (u-v) q μ) :
    lpNorm ((ballR d R).indicator (u-v)) q μ ≤
      factor q b * dist (orbit (ballR d R) U 0) (orbit (ballR d R) V 0) := by
  have hB : MeasurableSet (ballR d R) := isClosed_closedBall.measurableSet
  have he := (Lp.coeFn_sub (orbit (ballR d R) U 0) (orbit (ballR d R) V 0)).trans
    ((orbit_zero hu).sub (orbit_zero hv))
  rw [← toReal_eLpNorm (hm.indicator hB).aestronglyMeasurable,
    eLpNorm_indicator_eq_eLpNorm_restrict hB, dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae he]
  exact compare_norm hb hle ((Lp.memLp _).ae_eq he)

end LocalCompactness

open LocalCompactness

theorem OMA.solution : OMA.R_mo_433042_R1.H2 := by
  intro d k p _ hk hp ρ hρ u g hS hC R ε hε
  obtain ⟨C,hC⟩ := hC
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨a,b,ha,hb,hlo,hhi⟩ := densityBounds R ρ
    (fun i => (hρ i).1.continuous) (fun i => (hρ i).2.1)
  have hC0 : 0 ≤ C := lpNorm_nonneg.trans (hC 0).1
  choose U hU using fun j => prepare ha hlo (hS j).1 (hC j).1
  obtain ⟨δ,hδ,hδε⟩ := exists_pos_mul_lt hε (factor q b)
  have hδ4 : 0 < δ/4 := by positivity
  obtain ⟨φ,hφ⟩ := approx d k hk q hqt R (factor q a * C)
    (mul_nonneg ENNReal.toReal_nonneg hC0) hδ4
  let T := fun j => orbit (ballR d R) (U j)
  let W := fun j => smooth (T j) (φ.normed volume) 0
  have ha' (j : ℕ) : dist (W j) (T j 0) ≤ δ/4 := by
    apply hφ (u j) (U j) (hU j)
    intro i
    let α : Fin k → Fin d := fun _ => i
    obtain ⟨G,hG⟩ := prepare ha hlo ((hS j).2 α).1 ((hC j).2 α)
    exact ⟨g j α, G, hG, ((hS j).2 α).2⟩
  obtain ⟨m,σ,hσ⟩ := smooth_net (φ := φ.normed volume) hqt u U hU
    φ.hasCompactSupport_normed
    (φ.contDiff_normed (n := ⊤)).continuous hδ4
  refine ⟨m, fun i => u (σ i), fun i => (hS (σ i)).1, fun j => ?_⟩
  obtain ⟨i,hi⟩ := hσ j
  refine ⟨i, ?_⟩
  have hdist : dist (T j 0) (T (σ i) 0) ≤ δ := by
    have h1 := ha' j
    rw [dist_comm] at h1
    have h2 : dist (W j) (W (σ i)) < δ/4 := hi
    exact (dist_triangle4 _ _ _ _).trans
      ((add_le_add (add_le_add h1 h2.le) (ha' (σ i))).trans (by linarith))
  exact (back hb hhi (hU j) (hU (σ i)) ((hS j).1.sub (hS (σ i)).1)).trans_lt
    ((mul_le_mul_of_nonneg_left hdist ENNReal.toReal_nonneg).trans_lt hδε)

end
