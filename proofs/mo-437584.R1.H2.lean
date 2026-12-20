import OMAReductions.R_mo_437584_R1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.MeasureTheory.Measure.Hausdorff

-- Credit: @longvvy

/-!
Finiteness of intrinsic Hausdorff volume and nullity of equidistance bisectors
on a compact connected smooth Riemannian manifold of dimension at least 2.

We build local normal coordinates via the inverse function theorem, prove Gauss's
lemma and local nonbranching of minimizing geodesics, bound Hausdorff measure via
Lipschitz chart parametrizations, construct unit-speed minimizers by Arzela-Ascoli,
and combine 1D differentiability of monotone functions with Fubini and backward
geodesic uniqueness to show every equidistance bisector has measure zero.
-/

namespace HeliumH2

open Filter Set Topology MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

/-! ### Section 1: Continuous-map operators and `C¹` Nemytskii composition -/

abbrev UI := unitInterval

def projUI (t : ℝ) : UI := projIcc 0 1 zero_le_one t

@[simp] lemma projUI_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (projUI t : ℝ) = t := by
  simp [projUI, projIcc_of_mem zero_le_one ht]

@[simp] lemma projUI_coe (t : UI) : projUI (t : ℝ) = t := by
  simp [projUI]

lemma continuous_projUI : Continuous projUI := continuous_projIcc (h := zero_le_one)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def constCM : E →L[ℝ] C(UI, E) :=
  LinearMap.mkContinuous
    { toFun := fun v => ContinuousMap.const UI v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun _ => le_rfl)

@[simp] lemma constCM_apply (v : E) (t : UI) : constCM v t = v := rfl

def evalCM (t : UI) : C(UI, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => f t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by
      rw [one_mul]
      exact ContinuousMap.norm_coe_le_norm f t)

@[simp] lemma evalCM_apply (t : UI) (f : C(UI, E)) : evalCM t f = f t := rfl

def applyCMInner {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : C(UI, X →L[ℝ] Y)) :
    C(UI, X) →L[ℝ] C(UI, Y) :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨fun t => A t (h t), A.continuous.clm_apply h.continuous⟩
      map_add' := fun h₁ h₂ => by ext t; simp
      map_smul' := fun c h => by ext t; simp }
    ‖A‖ (fun h =>
      (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
        calc ‖A t (h t)‖ ≤ ‖A t‖ * ‖h t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖A‖ * ‖h‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm A t)
              (ContinuousMap.norm_coe_le_norm h t) (norm_nonneg (h t)) (norm_nonneg A))

@[simp] lemma applyCMInner_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : C(UI, X →L[ℝ] Y)) (h : C(UI, X)) (t : UI) :
    applyCMInner A h t = A t (h t) := rfl

def applyCM {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    C(UI, X →L[ℝ] Y) →L[ℝ] C(UI, X) →L[ℝ] C(UI, Y) :=
  LinearMap.mkContinuous
    { toFun := fun A : C(UI, X →L[ℝ] Y) => applyCMInner A
      map_add' := fun A₁ A₂ => by
        apply ContinuousLinearMap.ext; intro h; apply ContinuousMap.ext; intro t
        simp [applyCMInner]
      map_smul' := fun c A => by
        apply ContinuousLinearMap.ext; intro h; apply ContinuousMap.ext; intro t
        simp [applyCMInner] }
    1 (fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound (applyCMInner (X := X) (Y := Y) A) (norm_nonneg A) fun h => ?_
      exact (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
        calc ‖A t (h t)‖ ≤ ‖A t‖ * ‖h t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖A‖ * ‖h‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm A t)
              (ContinuousMap.norm_coe_le_norm h t) (norm_nonneg (h t)) (norm_nonneg A))

@[simp] lemma applyCM_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : C(UI, X →L[ℝ] Y)) (h : C(UI, X)) (t : UI) :
    applyCM A h t = A t (h t) := rfl

def intFun (f : C(UI, E)) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, f (projUI s)

lemma hasDerivAt_intFun_real [CompleteSpace E] (f : C(UI, E)) (t : ℝ) :
    HasDerivAt (intFun f) (f (projUI t)) t := by
  have hc : Continuous (fun s : ℝ => f (projUI s)) := f.continuous.comp continuous_projUI
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t))
    hc.continuousAt

lemma hasDerivAt_intFun [CompleteSpace E] (f : C(UI, E)) (t : UI) :
    HasDerivAt (intFun f) (f t) (t : ℝ) := by
  simpa [projUI_coe] using hasDerivAt_intFun_real f (t : ℝ)

lemma continuous_intFun [CompleteSpace E] (f : C(UI, E)) : Continuous (intFun f) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_intFun_real f t).continuousAt

def intOp [CompleteSpace E] : C(UI, E) →L[ℝ] C(UI, E) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun t => intFun f t, (continuous_intFun f).comp continuous_subtype_val⟩
      map_add' := fun f₁ f₂ => by
        ext t
        have h₁ := (f₁.continuous.comp continuous_projUI).intervalIntegrable (μ := volume) 0 (t : ℝ)
        have h₂ := (f₂.continuous.comp continuous_projUI).intervalIntegrable (μ := volume) 0 (t : ℝ)
        exact intervalIntegral.integral_add h₁ h₂
      map_smul' := fun c f => by
        ext t
        exact intervalIntegral.integral_smul c _ }
    1 (fun f => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t => ?_
      change ‖∫ s in (0 : ℝ)..(t : ℝ), f (projUI s)‖ ≤ ‖f‖
      calc ‖∫ s in (0 : ℝ)..(t : ℝ), f (projUI s)‖
          ≤ ‖f‖ * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
              ContinuousMap.norm_coe_le_norm f (projUI s)
        _ ≤ ‖f‖ * 1 := by
            gcongr
            rw [sub_zero, abs_of_nonneg t.2.1]
            exact t.2.2
        _ = ‖f‖ := mul_one _)

@[simp] lemma intOp_apply [CompleteSpace E] (f : C(UI, E)) (t : UI) :
    intOp f t = ∫ s in (0 : ℝ)..(t : ℝ), f (projUI s) := rfl

lemma intOp_eval_zero [CompleteSpace E] (f : C(UI, E)) : intOp f 0 = 0 := by
  change ∫ s in (0 : ℝ)..(0 : ℝ), f (projUI s) = 0
  exact intervalIntegral.integral_same

open scoped Classical in
def compCM {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set X) (F : X → Y) (u : C(UI, X)) : C(UI, Y) :=
  if h : (∀ t : UI, u t ∈ U) ∧ ContinuousOn F U then
    ⟨fun t => F (u t), h.2.comp_continuous u.continuous h.1⟩
  else 0

lemma compCM_apply_of_mem {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} {F : X → Y} (hFc : ContinuousOn F U) {u : C(UI, X)}
    (hu : ∀ t : UI, u t ∈ U) (t : UI) :
    compCM U F u t = F (u t) := by
  simp [compCM, hu, hFc]

lemma isOpen_mem_forall_UI {X : Type*} [NormedAddCommGroup X] {U : Set X} (hU : IsOpen U) :
    IsOpen {u : C(UI, X) | ∀ t : UI, u t ∈ U} := by
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  have hsub : range u ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact hu t
  obtain ⟨r, hr, hball⟩ := (isCompact_range u.continuous).exists_cthickening_subset_open hU hsub
  filter_upwards [Metric.ball_mem_nhds u hr] with v hv t
  apply hball
  exact Metric.mem_cthickening_of_dist_le (v t) (u t) r (range u) (mem_range_self t)
    (by
      rw [dist_eq_norm]
      have hle : ‖v t - u t‖ ≤ ‖v - u‖ := ContinuousMap.norm_coe_le_norm (v - u) t
      have hlt : ‖v - u‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      exact hle.trans hlt.le)

lemma exists_uniform_cont_UI {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {U : Set X} (hU : IsOpen U) {G : X → Y} (hG : ContinuousOn G U)
    {u₀ : C(UI, X)} (hu₀ : ∀ t : UI, u₀ t ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : UI, ∀ x, dist x (u₀ t) < δ → x ∈ U ∧ dist (G x) (G (u₀ t)) < ε := by
  have hcov : ∀ t : UI, ∃ d > 0, Metric.ball (u₀ t) (2 * d) ⊆ U ∧
      ∀ x ∈ Metric.ball (u₀ t) (2 * d), ∀ y ∈ Metric.ball (u₀ t) (2 * d),
        dist (G x) (G y) < ε := by
    intro t
    have hcont : ContinuousAt G (u₀ t) := hG.continuousAt (hU.mem_nhds (hu₀ t))
    obtain ⟨d₁, hd₁, h₁⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    obtain ⟨d₂, hd₂, h₂⟩ := Metric.isOpen_iff.mp hU (u₀ t) (hu₀ t)
    refine ⟨min d₁ d₂ / 2, by positivity, ?_, ?_⟩
    · intro x hx
      apply h₂
      simp only [Metric.mem_ball] at hx ⊢
      linarith [min_le_right d₁ d₂]
    · intro x hx y hy
      have hx' : dist x (u₀ t) < d₁ := by
        simp only [Metric.mem_ball] at hx; linarith [min_le_left d₁ d₂]
      have hy' : dist y (u₀ t) < d₁ := by
        simp only [Metric.mem_ball] at hy; linarith [min_le_left d₁ d₂]
      calc dist (G x) (G y) ≤ dist (G x) (G (u₀ t)) + dist (G (u₀ t)) (G y) := dist_triangle _ _ _
        _ = dist (G x) (G (u₀ t)) + dist (G y) (G (u₀ t)) := by rw [dist_comm (G (u₀ t))]
        _ < ε / 2 + ε / 2 := add_lt_add (h₁ hx') (h₁ hy')
        _ = ε := add_halves ε
  choose d hd hball hdist using hcov
  have hopen_cov : range u₀ ⊆ ⋃ t : UI, Metric.ball (u₀ t) (d t) := by
    rintro _ ⟨t, rfl⟩
    exact mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hd t)⟩
  obtain ⟨S, hS⟩ := (isCompact_range u₀.continuous).elim_finite_subcover
    (fun t : UI => Metric.ball (u₀ t) (d t)) (fun _ => Metric.isOpen_ball) hopen_cov
  have hne : S.Nonempty := by
    obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp (hS (mem_range_self (0 : UI)))
    exact ⟨t, ht⟩
  let δ := S.inf' hne d
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun t _ => hd t
  refine ⟨δ, hδ, fun t x hx => ?_⟩
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp (hS (mem_range_self t))
  have hδs : δ ≤ d s := Finset.inf'_le d hs
  have hxs : x ∈ Metric.ball (u₀ s) (2 * d s) := by
    rw [Metric.mem_ball] at hts ⊢
    linarith [dist_triangle x (u₀ t) (u₀ s)]
  have hts' : u₀ t ∈ Metric.ball (u₀ s) (2 * d s) := by
    rw [Metric.mem_ball] at hts ⊢
    linarith [hd s]
  exact ⟨hball s hxs, hdist s x hxs (u₀ t) hts'⟩

lemma contDiffAt_compCM_one {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) {F : X → Y} (hF : ContDiffOn ℝ 1 F U)
    {u₀ : C(UI, X)} (hu₀ : ∀ t : UI, u₀ t ∈ U) :
    ContDiffAt ℝ 1 (compCM U F) u₀ := by
  have hFc : ContinuousOn F U := hF.continuousOn
  have hDFc : ContinuousOn (fderiv ℝ F) U := by
    intro x hx
    exact ((hF.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  let V : Set C(UI, X) := {u : C(UI, X) | ∀ t : UI, u t ∈ U}
  have hopen : V ∈ 𝓝 u₀ := (isOpen_mem_forall_UI hU).mem_nhds hu₀
  have hhas : ∀ u ∈ V,
      HasFDerivAt (compCM U F) (applyCM (compCM U (fderiv ℝ F) u)) u := by
    intro u hu
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hclose⟩ := exists_uniform_cont_UI hU hDFc hu hc
    filter_upwards [Metric.ball_mem_nhds (0 : C(UI, X)) hδ] with h hh
    have hh' : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have huh : ∀ t : UI, (u + h) t ∈ U := fun t =>
      (hclose t (u t + h t) (by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact (ContinuousMap.norm_coe_le_norm h t).trans_lt hh')).1
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    change ‖compCM U F (u + h) t - compCM U F u t - applyCM (compCM U (fderiv ℝ F) u) h t‖
      ≤ c * ‖h‖
    rw [compCM_apply_of_mem hFc huh t, compCM_apply_of_mem hFc hu t,
      applyCM_apply, compCM_apply_of_mem hDFc hu t]
    let g : ℝ → Y := fun s => F (u t + s • h t) - s • fderiv ℝ F (u t) (h t)
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt g ((fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t)) s := by
      intro s hs
      have hmem : u t + s • h t ∈ U := (hclose t (u t + s • h t) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        calc s * ‖h t‖ ≤ 1 * ‖h‖ := mul_le_mul hs.2 (ContinuousMap.norm_coe_le_norm h t)
              (norm_nonneg _) zero_le_one
          _ = ‖h‖ := one_mul _
          _ < δ := hh')).1
      have hFd : HasFDerivAt F (fderiv ℝ F (u t + s • h t)) (u t + s • h t) :=
        ((hF.contDiffAt (hU.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => u t + s • h t) (h t) s := by
        simpa using (hasDerivAt_id s).smul_const (h t) |>.const_add (u t)
      have hlin : HasDerivAt (fun s : ℝ => s • fderiv ℝ F (u t) (h t))
          (fderiv ℝ F (u t) (h t)) s := by
        simpa using (hasDerivAt_id s).smul_const (fderiv ℝ F (u t) (h t))
      change HasDerivAt ((F ∘ fun s : ℝ => u t + s • h t) -
        fun s : ℝ => s • fderiv ℝ F (u t) (h t)) _ s
      simpa using (hFd.comp_hasDerivAt s hline).sub hlin
    have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t)‖ ≤ c * ‖h‖ := by
      intro s hs
      have hdist_DF : dist (fderiv ℝ F (u t + s • h t)) (fderiv ℝ F (u t)) < c :=
        (hclose t (u t + s • h t) (by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
          calc s * ‖h t‖ ≤ 1 * ‖h‖ := mul_le_mul hs.2 (ContinuousMap.norm_coe_le_norm h t)
                (norm_nonneg _) zero_le_one
            _ = ‖h‖ := one_mul _
            _ < δ := hh')).2
      calc ‖(fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t)‖
          ≤ ‖fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)‖ * ‖h t‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ c * ‖h‖ := mul_le_mul (by rw [← dist_eq_norm]; exact hdist_DF.le)
            (ContinuousMap.norm_coe_le_norm h t) (norm_nonneg _) hc.le
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g)
      (f' := fun s => (fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t))
      (fun s hs => (hseg s hs).hasDerivWithinAt)
      (fun s hs => hbound s hs)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hgeq : g 1 - g 0 = F (u t + h t) - F (u t) - fderiv ℝ F (u t) (h t) := by
      simp only [g, one_smul, zero_smul, add_zero, sub_zero]
      abel
    rw [hgeq] at hmv
    simpa [one_mul, sub_zero] using hmv
  have hcont_fderiv : ContinuousOn (fun u => applyCM (compCM U (fderiv ℝ F) u)) V := by
    intro u₁ hu₁
    refine ContinuousAt.continuousWithinAt ?_
    have hcont_comp : ContinuousAt (compCM U (fderiv ℝ F)) u₁ := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hclose⟩ := exists_uniform_cont_UI hU hDFc hu₁ (half_pos hε)
      refine ⟨δ, hδ, fun u hu => ?_⟩
      have hu' : ∀ t : UI, u t ∈ U := fun t =>
        (hclose t (u t) (by
          rw [dist_eq_norm]
          exact (ContinuousMap.norm_coe_le_norm (u - u₁) t).trans_lt
            (by simpa [Metric.mem_ball, dist_eq_norm] using hu))).1
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t => ?_)
        (half_lt_self hε)
      change ‖compCM U (fderiv ℝ F) u t - compCM U (fderiv ℝ F) u₁ t‖ ≤ ε / 2
      rw [compCM_apply_of_mem hDFc hu' t, compCM_apply_of_mem hDFc hu₁ t, ← dist_eq_norm]
      exact (hclose t (u t) (by
        rw [dist_eq_norm]
        exact (ContinuousMap.norm_coe_le_norm (u - u₁) t).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hu))).2.le
    exact applyCM.continuous.continuousAt.comp hcont_comp
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_cast]
  rw [contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun u => applyCM (compCM U (fderiv ℝ F) u), ⟨V, hopen, hhas⟩, ?_⟩
  rw [Nat.cast_zero, contDiffAt_zero]
  exact ⟨V, hopen, hcont_fderiv⟩

/-! ### Section 2: Symmetric positive-definite metric operator, Christoffel symbols, exponential map, and Gauss lemma -/

section LocalMetric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma metricOp_bounds_on_ball {Ω : Set F} {G : F → F →L[ℝ] F}
    {x₀ : F} (hx₀ : x₀ ∈ Ω) (hΩ : IsOpen Ω)
    (hG_c : ContinuousOn G Ω) (hG_pos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) :
    ∃ r > 0, ∃ m > 0, ∃ M > 0, Metric.closedBall x₀ r ⊆ Ω ∧
      ∀ x ∈ Metric.closedBall x₀ r, ∀ v : F,
        m * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫ ∧ ⟪G x v, v⟫ ≤ M * ‖v‖ ^ 2 := by
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let r := r₁ / 2
  have hr : 0 < r := half_pos hr₁
  have hcb : Metric.closedBall x₀ r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hsub₁
  by_cases hnt : Nontrivial F
  · let K : Set (F × F) := Metric.closedBall x₀ r ×ˢ Metric.sphere (0 : F) 1
    have hKc : IsCompact K :=
      (isCompact_closedBall x₀ r).prod (isCompact_sphere (0 : F) 1)
    have hKne : K.Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : F)
      exact ⟨(x₀, ‖v‖⁻¹ • v), Metric.mem_closedBall_self hr.le, by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    let φ : F × F → ℝ := fun p => ⟪G p.1 p.2, p.2⟫
    have hφc : ContinuousOn φ K := by
      intro p hp
      have hgp : ContinuousAt G p.1 := hG_c.continuousAt (hΩ.mem_nhds (hcb hp.1))
      exact ((hgp.comp continuousAt_fst).clm_apply continuousAt_snd).inner continuousAt_snd
        |>.continuousWithinAt
    obtain ⟨p₁, hp₁, hmin⟩ := hKc.exists_isMinOn hKne hφc
    obtain ⟨p₂, hp₂, hmax⟩ := hKc.exists_isMaxOn hKne hφc
    have hne₁ : p₁.2 ≠ 0 := by intro h; have := hp₁.2; simp [h] at this
    have hm : 0 < φ p₁ := hG_pos p₁.1 (hcb hp₁.1) p₁.2 hne₁
    have hM : 0 < φ p₂ := lt_of_lt_of_le hm (hmin hp₂)
    refine ⟨r, hr, φ p₁, hm, φ p₂, hM, hcb, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have h1 : φ p₁ ≤ ⟪G x (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫ := hmin (a := (x, ‖v‖⁻¹ • v)) ⟨hx, hu⟩
      have h2 : ⟪G x (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫ ≤ φ p₂ := hmax (a := (x, ‖v‖⁻¹ • v)) ⟨hx, hu⟩
      have heq : ⟪G x (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫ = (‖v‖ ^ 2)⁻¹ * ⟪G x v, v⟫ := by
        simp [map_smul, inner_smul_left, inner_smul_right, sq, mul_assoc]
      have hpos : 0 < ‖v‖ ^ 2 := by positivity
      rw [heq] at h1 h2
      constructor
      · have := mul_le_mul_of_nonneg_right h1 hpos.le
        field_simp at this; linarith
      · have := mul_le_mul_of_nonneg_right h2 hpos.le
        field_simp at this; linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨r, hr, 1, one_pos, 1, one_pos, hcb, fun x _ v => ?_⟩
    have : v = 0 := Subsingleton.elim v 0
    simp [this]

/-- Convert a continuous bilinear form on `F` to a continuous linear operator via Riesz duality. -/
def metricOp (b : F →L[ℝ] F →L[ℝ] ℝ) : F →L[ℝ] F :=
  (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearMap.comp b

def metricOpCLM : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := metricOp
      map_add' := fun b₁ b₂ => by ext v; simp [metricOp]
      map_smul' := fun c b => by ext v; simp [metricOp] }
    1 (fun b => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun v => ?_
      change ‖(InnerProductSpace.toDual ℝ F).symm (b v)‖ ≤ ‖b‖ * ‖v‖
      rw [(InnerProductSpace.toDual ℝ F).symm.norm_map]
      exact ContinuousLinearMap.le_opNorm b v)

@[simp] lemma inner_metricOp (b : F →L[ℝ] F →L[ℝ] ℝ) (v w : F) :
    ⟪metricOp b v, w⟫ = b v w := by
  simp [metricOp, InnerProductSpace.toDual_symm_apply]

lemma isInvertible_of_pos_op {T : F →L[ℝ] F} (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪T v, v⟫) :
    T.IsInvertible := by
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hp := hpos v hne
    rw [hv, inner_zero_left] at hp
    exact lt_irrefl 0 hp
  have hbij : Function.Bijective T :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

/-- Swap arguments of a depth-2 operator derivative `D : F →L[ℝ] (F →L[ℝ] F)`. -/
def flipInner (D : F →L[ℝ] F →L[ℝ] F) (v : F) : F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun u => D u v
      map_add' := fun u₁ u₂ => by simp
      map_smul' := fun c u => by simp }
    (‖D‖ * ‖v‖) (fun u =>
      calc ‖D u v‖ ≤ ‖D u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ = ‖D‖ * ‖v‖ * ‖u‖ := by ring)

def flipOp (D : F →L[ℝ] F →L[ℝ] F) : F →L[ℝ] F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := flipInner D
      map_add' := fun v₁ v₂ => ContinuousLinearMap.ext fun u => by simp [flipInner]
      map_smul' := fun c v => ContinuousLinearMap.ext fun u => by simp [flipInner] }
    ‖D‖ (fun v =>
      ContinuousLinearMap.opNorm_le_bound (flipInner D v)
        (mul_nonneg (norm_nonneg D) (norm_nonneg v)) fun u =>
        calc ‖D u v‖ ≤ ‖D u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖D‖ * ‖u‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
          _ = ‖D‖ * ‖v‖ * ‖u‖ := by ring)

def flipCLM : (F →L[ℝ] F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun D : F →L[ℝ] F →L[ℝ] F => flipOp D
      map_add' := fun D₁ D₂ => ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun u => by simp [flipOp, flipInner]
      map_smul' := fun c D => ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun u => by simp [flipOp, flipInner] }
    1 (fun D => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound (flipOp D) (norm_nonneg D) fun v => ?_
      change ‖flipOp D v‖ ≤ ‖D‖ * ‖v‖
      refine ContinuousLinearMap.opNorm_le_bound (flipInner D v)
        (mul_nonneg (norm_nonneg D) (norm_nonneg v)) fun u => ?_
      calc ‖D u v‖ ≤ ‖D u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ = ‖D‖ * ‖v‖ * ‖u‖ := by ring)

omit [FiniteDimensional ℝ F] in
@[simp] lemma flipCLM_apply (D : F →L[ℝ] F →L[ℝ] F) (v u : F) :
    flipCLM D v u = D u v := by
  simp [flipCLM, flipOp, flipInner]

/-- Adjoint of `A : F →L[ℝ] F` applied to `v : F`, packaged as a `CLM`! -/
def adjointApply (A : F →L[ℝ] F) (v : F) : F :=
  (InnerProductSpace.toDual ℝ F).symm ((innerSL ℝ v).comp A)

@[simp] lemma inner_adjointApply (A : F →L[ℝ] F) (v u : F) :
    ⟪adjointApply A v, u⟫ = ⟪A u, v⟫ := by
  simp [adjointApply, InnerProductSpace.toDual_symm_apply, real_inner_comm]

def adjointCLM : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
  let mk (A : F →L[ℝ] F) : F →L[ℝ] F :=
    LinearMap.mkContinuous
      { toFun := adjointApply A
        map_add' := fun v₁ v₂ => by
          apply ext_inner_right ℝ; intro u
          simp [inner_add_right, inner_add_left]
        map_smul' := fun c v => by
          apply ext_inner_right ℝ; intro u
          simp [inner_smul_right, inner_smul_left] }
      ‖A‖ (fun v => by
        change ‖(InnerProductSpace.toDual ℝ F).symm ((innerSL ℝ v).comp A)‖ ≤ ‖A‖ * ‖v‖
        rw [(InnerProductSpace.toDual ℝ F).symm.norm_map]
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg v)) fun u => ?_
        calc ‖⟪v, A u⟫‖ ≤ ‖v‖ * ‖A u‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
          _ = ‖A‖ * ‖v‖ * ‖u‖ := by ring)
  LinearMap.mkContinuous
    { toFun := mk
      map_add' := fun A₁ A₂ => by
        ext v; apply ext_inner_right ℝ; intro u
        change ⟪adjointApply (A₁ + A₂) v, u⟫ = ⟪adjointApply A₁ v + adjointApply A₂ v, u⟫
        simp [inner_add_left]
      map_smul' := fun c A => by
        ext v; apply ext_inner_right ℝ; intro u
        change ⟪adjointApply (c • A) v, u⟫ = ⟪c • adjointApply A v, u⟫
        simp [inner_smul_left] }
    1 (fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound (mk A) (norm_nonneg A) fun v => ?_
      change ‖(InnerProductSpace.toDual ℝ F).symm ((innerSL ℝ v).comp A)‖ ≤ ‖A‖ * ‖v‖
      rw [(InnerProductSpace.toDual ℝ F).symm.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg v)) fun u => ?_
      calc ‖⟪v, A u⟫‖ ≤ ‖v‖ * ‖A u‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ = ‖A‖ * ‖v‖ * ‖u‖ := by ring)

@[simp] lemma adjointCLM_apply (A : F →L[ℝ] F) (v : F) :
    adjointCLM A v = adjointApply A v := by
  simp [adjointCLM]

/-- Christoffel quadratic map `q(x, v) = Γ(x)(v, v)` associated to a metric operator `G`. -/
def christoffelQuad (G : F → F →L[ℝ] F) (x v : F) : F :=
  (G x).inverse (fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v)

lemma inner_christoffelQuad {G : F → F →L[ℝ] F} {x : F}
    (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) (v u : F) :
    ⟪G x (christoffelQuad G x v), u⟫ =
      ⟪fderiv ℝ G x v v, u⟫ - (2 : ℝ)⁻¹ * ⟪fderiv ℝ G x u v, v⟫ := by
  obtain ⟨e, he⟩ := isInvertible_of_pos_op hpos
  have hinv : (G x).inverse = e.symm.toContinuousLinearMap := by
    rw [← he]
    exact ContinuousLinearMap.inverse_equiv e
  rw [christoffelQuad, hinv, ← he]
  have happ : (e : F →L[ℝ] F) ((e.symm : F →L[ℝ] F)
      (fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v)) =
      fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v :=
    e.apply_symm_apply _
  rw [happ, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    adjointCLM_apply, inner_adjointApply, flipCLM_apply]

lemma christoffelQuad_smul (G : F → F →L[ℝ] F) (x : F) (c : ℝ) (v : F) :
    christoffelQuad G x (c • v) = (c ^ 2) • christoffelQuad G x v := by
  have hrhs : fderiv ℝ G x (c • v) (c • v) -
      (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) (c • v)) (c • v) =
      (c ^ 2) • (fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v) := by
    simp only [map_smul, smul_apply, smul_sub, smul_smul]
    rw [show c * c = c ^ 2 by ring, show (2 : ℝ)⁻¹ * c ^ 2 = c ^ 2 * (2 : ℝ)⁻¹ by ring]
  change (G x).inverse (fderiv ℝ G x (c • v) (c • v) -
    (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) (c • v)) (c • v)) = _
  rw [hrhs, map_smul]
  rfl

lemma contDiffOn_christoffelQuad {Ω : Set F} (hΩ : IsOpen Ω)
    {G : F → F →L[ℝ] F} (hG : ContDiffOn ℝ 2 G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) :
    ContDiffOn ℝ 1 (fun p : F × F => christoffelQuad G p.1 p.2) (Ω ×ˢ univ) := by
  intro p hp
  have hp1 : p.1 ∈ Ω := hp.1
  have hinv_diff : ContDiffAt ℝ 1 (fun x => (G x).inverse) p.1 := by
    have hM : ContDiffAt ℝ 1 G p.1 := (hG.contDiffAt (hΩ.mem_nhds hp1)).of_le (by norm_cast)
    exact (isInvertible_of_pos_op (hpos p.1 hp1)).contDiffAt_map_inverse.comp p.1 hM
  have hDG : ContDiffAt ℝ 1 (fderiv ℝ G) p.1 :=
    (hG.contDiffAt (hΩ.mem_nhds hp1)).fderiv_right (m := 1) (by norm_cast)
  have h1 : ContDiffAt ℝ 1 (fun q : F × F => fderiv ℝ G q.1 q.2 q.2) p :=
    ((hDG.comp p contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd
  have h2 : ContDiffAt ℝ 1 (fun q : F × F =>
      adjointCLM (flipCLM (fderiv ℝ G q.1) q.2) q.2) p := by
    have hflip_cd : ContDiff ℝ 1 (flipCLM (F := F) : (F →L[ℝ] F →L[ℝ] F) → (F →L[ℝ] F →L[ℝ] F)) :=
      contDiff_one_iff_fderiv.mpr ⟨(flipCLM (F := F)).differentiable, by
        have h : fderiv ℝ (flipCLM (F := F) : (F →L[ℝ] F →L[ℝ] F) → (F →L[ℝ] F →L[ℝ] F)) =
            fun _ => flipCLM (F := F) :=
          funext fun x => (flipCLM (F := F)).hasFDerivAt.fderiv
        rw [h]; exact continuous_const⟩
    have hflip1 : ContDiffAt ℝ 1 (fun q : F × F => flipCLM (fderiv ℝ G q.1)) p :=
      hflip_cd.contDiffAt.comp p (hDG.comp p contDiffAt_fst)
    have hflip : ContDiffAt ℝ 1 (fun q : F × F => flipCLM (fderiv ℝ G q.1) q.2) p :=
      hflip1.clm_apply contDiffAt_snd
    have hadj_cd : ContDiff ℝ 1 (adjointCLM (F := F) : (F →L[ℝ] F) → (F →L[ℝ] F)) :=
      contDiff_one_iff_fderiv.mpr ⟨(adjointCLM (F := F)).differentiable, by
        have h : fderiv ℝ (adjointCLM (F := F) : (F →L[ℝ] F) → (F →L[ℝ] F)) =
            fun _ => adjointCLM (F := F) :=
          funext fun x => (adjointCLM (F := F)).hasFDerivAt.fderiv
        rw [h]; exact continuous_const⟩
    exact (hadj_cd.contDiffAt.comp p hflip).clm_apply contDiffAt_snd
  have hrhs : ContDiffAt ℝ 1 (fun q : F × F =>
      fderiv ℝ G q.1 q.2 q.2 - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G q.1) q.2) q.2) p :=
    h1.sub (h2.const_smul (2 : ℝ)⁻¹)
  exact ((hinv_diff.comp p contDiffAt_fst).clm_apply hrhs).contDiffWithinAt

lemma hasFDerivAt_christoffelQuad_zero {Ω : Set F} (hΩ : IsOpen Ω)
    {G : F → F →L[ℝ] F} (hG : ContDiffOn ℝ 2 G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (x₀ : F) (hx₀ : x₀ ∈ Ω) :
    HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2) (0 : F × F →L[ℝ] F) (x₀, 0) := by
  have hd : ContDiffAt ℝ 1 (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) :=
    (contDiffOn_christoffelQuad hΩ hG hpos).contDiffAt
      ((hΩ.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)
  have hzero : ∀ x : F, christoffelQuad G x 0 = 0 := by intro x; simp [christoffelQuad]
  have hf := (hd.differentiableAt one_ne_zero).hasFDerivAt
  suffices fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) = 0 by
    rwa [this] at hf
  apply ContinuousLinearMap.ext; rintro ⟨dx, dv⟩
  have h1 : fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) (dx, 0) = 0 := by
    have hx_d : HasDerivAt (fun s : ℝ => x₀ + s • dx) dx 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dx).const_add x₀
    have hline : HasDerivAt (fun s : ℝ => (x₀ + s • dx, (0 : F))) (dx, 0) 0 :=
      hx_d.prodMk (hasDerivAt_const (0 : ℝ) (0 : F))
    have hf' : HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2)
        (fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0))
        (x₀ + (0 : ℝ) • dx, (0 : F)) := by simpa using hf
    have hc := hf'.comp_hasDerivAt 0 hline
    have hconst : (fun p : F × F => christoffelQuad G p.1 p.2) ∘
        (fun s : ℝ => (x₀ + s • dx, (0 : F))) = fun _ => 0 :=
      funext fun s => hzero _
    exact hc.unique (by rw [hconst]; exact hasDerivAt_const 0 0)
  have h2 : fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) (0, dv) = 0 := by
    have hv_d : HasDerivAt (fun s : ℝ => s • dv) dv 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const dv
    have hline : HasDerivAt (fun s : ℝ => (x₀, s • dv)) (0, dv) 0 :=
      (hasDerivAt_const (0 : ℝ) x₀).prodMk hv_d
    have hf' : HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2)
        (fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0))
        (x₀, (0 : ℝ) • dv) := by simpa using hf
    have hc := hf'.comp_hasDerivAt 0 hline
    have hquad : (fun p : F × F => christoffelQuad G p.1 p.2) ∘ (fun s : ℝ => (x₀, s • dv)) =
        fun s : ℝ => (s ^ 2) • christoffelQuad G x₀ dv :=
      funext fun s => christoffelQuad_smul G x₀ s dv
    have hd_quad : HasDerivAt (fun s : ℝ => (s ^ 2) • christoffelQuad G x₀ dv) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const (christoffelQuad G x₀ dv)
    exact hc.unique (by rw [hquad]; exact hd_quad)
  have hsplit : (dx, dv) = (dx, (0 : F)) + ((0 : F), dv) := by simp
  rw [hsplit, map_add, h1, h2, add_zero]
  rfl

def pairCM : C(UI, F) × C(UI, F) →L[ℝ] C(UI, F × F) :=
  LinearMap.mkContinuous
    { toFun := fun p => ⟨fun t => (p.1 t, p.2 t), p.1.continuous.prodMk p.2.continuous⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun p => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun t =>
        max_le_max (ContinuousMap.norm_coe_le_norm p.1 t) (ContinuousMap.norm_coe_le_norm p.2 t))

omit [FiniteDimensional ℝ F] in
@[simp] lemma pairCM_apply (p : C(UI, F) × C(UI, F)) (t : UI) :
    pairCM p t = (p.1 t, p.2 t) := rfl

/-- Geodesic operator whose zero locus gives geodesics `γ(t) = p + ∫₀ᵗ w`, `w(t) = v - ∫₀ᵗ Γ(γ, w)`. -/
def geodOp [CompleteSpace F] (Ω : Set F) (G : F → F →L[ℝ] F)
    (z : F × F × C(UI, F) × C(UI, F)) : F × F × C(UI, F) × C(UI, F) :=
  (z.1, z.2.1, z.2.2.1 - constCM z.1 - intOp z.2.2.2,
    z.2.2.2 - constCM z.2.1 +
      intOp (compCM (Ω ×ˢ univ) (fun q : F × F => christoffelQuad G q.1 q.2)
        (pairCM (z.2.2.1, z.2.2.2))))

/-- Linearization of `geodOp` at `(x₀, 0, const x₀, 0)` as a `ContinuousLinearEquiv`. -/
def geodLinEquiv [CompleteSpace F] :
    (F × F × C(UI, F) × C(UI, F)) ≃L[ℝ] (F × F × C(UI, F) × C(UI, F)) :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := fun z => (z.1, z.2.1, z.2.2.1 - constCM z.1 - intOp z.2.2.2,
        z.2.2.2 - constCM z.2.1)
      map_add' := fun a b => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp; abel
      map_smul' := fun c a => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp [smul_sub]
      cont := by fun_prop }
    { toFun := fun z => (z.1, z.2.1, z.2.2.1 + constCM z.1 + intOp (z.2.2.2 + constCM z.2.1),
        z.2.2.2 + constCM z.2.1)
      map_add' := fun a b => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp; abel
      map_smul' := fun c a => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp [smul_add]
      cont := by fun_prop }
    (fun z => by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext t; simp [map_add, map_sub]; abel
      · ext t; simp)
    (fun z => by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext t; simp [map_add]; abel
      · ext t; simp)

def shearEquiv : (F × F) ≃L[ℝ] (F × F) :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := fun pv : F × F => (pv.1, pv.1 + pv.2)
      map_add' := fun _ _ => by ext <;> simp; abel
      map_smul' := fun _ _ => by ext <;> simp
      cont := by fun_prop }
    { toFun := fun pq : F × F => (pq.1, pq.2 - pq.1)
      map_add' := fun _ _ => by ext <;> simp; abel
      map_smul' := fun _ _ => by ext <;> simp [smul_sub]
      cont := by fun_prop }
    (fun _ => by ext <;> simp)
    (fun _ => by ext <;> simp)

/-- Main Euclidean local Riemannian geometry package around `x₀ ∈ Ω`. -/
structure LocalExpData {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (Ω : Set F) (G : F → F →L[ℝ] F) (x₀ : F) where
  δ : ℝ
  ε : ℝ
  r : ℝ
  hδ : 0 < δ
  hε : 0 < ε
  hr : 0 < r
  hr_le_δ : r ≤ δ
  geod : F × F → C(UI, F)
  vel : F × F → C(UI, F)
  expMap : F × F → F
  invMap : F → F → F
  hgeod_mem : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    geod (p, v) t ∈ Ω
  hgeod_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    geod (p, v) t = p + ∫ s in (0 : ℝ)..(t : ℝ), vel (p, v) (projUI s)
  hvel_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    vel (p, v) t = v - ∫ s in (0 : ℝ)..(t : ℝ),
      christoffelQuad G (geod (p, v) (projUI s)) (vel (p, v) (projUI s))
  hgeod_zero : ∀ p ∈ Metric.ball x₀ δ, ∀ t : UI, geod (p, 0) t = p
  hscale : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ∀ lam, ∀ hlam : lam ∈ Icc (0 : ℝ) 1, ∀ t : UI,
    geod (p, lam • v) t =
      geod (p, v) ⟨lam * t, ⟨mul_nonneg hlam.1 t.2.1, by nlinarith [hlam.1, hlam.2, t.2.1, t.2.2]⟩⟩
  hexp_eq : ∀ p v, expMap (p, v) = geod (p, v) 1
  hexp_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ContDiffAt ℝ 1 (fun v' => expMap (p, v')) v
  hball_sub_δ : ∀ p ∈ Metric.ball x₀ r, ∀ v : F, ⟪G p v, v⟫ ≤ ε ^ 2 → v ∈ Metric.ball (0 : F) δ
  hspeed : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    ⟪G (geod (p, v) t) (vel (p, v) t), vel (p, v) t⟫ = ⟪G p v, v⟫
  hleft_inv : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    invMap p (expMap (p, v)) = v
  hright_inv : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}),
    expMap (p, invMap p q) = q
  hinv_lt : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}),
    ⟪G p (invMap p q), invMap p q⟫ < ε ^ 2
  hopen_V : ∀ p ∈ Metric.ball x₀ r,
    IsOpen (expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}))
  hinv_c1_V : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}),
    ContDiffAt ℝ 1 (invMap p) q
  hr_sub_V : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ Metric.ball x₀ r,
    q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}) ∧
      ⟪G p (invMap p q), invMap p q⟫ < (ε / 2) ^ 2
  hgauss : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ w : F,
    ⟪G (expMap (p, v)) (fderiv ℝ (fun v' => expMap (p, v')) v v),
      fderiv ℝ (fun v' => expMap (p, v')) v w⟫ = ⟪G p v, w⟫
  hDf_inj : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    Function.Injective (fderiv ℝ (fun v' => expMap (p, v')) v)

set_option maxHeartbeats 800000 in
lemma exists_localExpData {Ω : Set F} (hΩ : IsOpen Ω)
    {G : F → F →L[ℝ] F} (hG : ContDiffOn ℝ 2 G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    {x₀ : F} (hx₀ : x₀ ∈ Ω) :
    Nonempty (LocalExpData Ω G x₀) := by
  let Z := F × F × C(UI, F) × C(UI, F)
  let z₀ : Z := (x₀, 0, constCM x₀, 0)
  have hQ_c1 : ContDiffOn ℝ 1 (fun q : F × F => christoffelQuad G q.1 q.2) (Ω ×ˢ univ) :=
    contDiffOn_christoffelQuad hΩ hG hpos
  have hpair_mem : ∀ t : UI, pairCM (constCM x₀, (0 : C(UI, F))) t ∈ Ω ×ˢ (univ : Set F) :=
    fun _ => ⟨hx₀, mem_univ _⟩
  let compQ : C(UI, F × F) → C(UI, F) :=
    compCM (Ω ×ˢ univ) (fun q : F × F => christoffelQuad G q.1 q.2)
  have hcomp_c1 : ContDiffAt ℝ 1 compQ (pairCM (constCM x₀, 0)) :=
    contDiffAt_compCM_one (hΩ.prod isOpen_univ) hQ_c1 hpair_mem
  have hgeodOp_c1 : ContDiffAt ℝ 1 (geodOp Ω G) z₀ := by
    have h1 : ContDiffAt ℝ 1 (fun z : Z => z.1) z₀ := contDiffAt_fst
    have h2 : ContDiffAt ℝ 1 (fun z : Z => z.2.1) z₀ := contDiffAt_fst.comp z₀ contDiffAt_snd
    have h3 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1) z₀ :=
      contDiffAt_fst.comp z₀ (contDiffAt_snd.comp z₀ contDiffAt_snd)
    have h4 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.2) z₀ :=
      contDiffAt_snd.comp z₀ (contDiffAt_snd.comp z₀ contDiffAt_snd)
    have hc3 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1 - constCM z.1 - intOp z.2.2.2) z₀ :=
      (h3.sub ((constCM (E := F)).contDiff.contDiffAt.comp z₀ h1)).sub
        ((intOp (E := F)).contDiff.contDiffAt.comp z₀ h4)
    have hgw : ContDiffAt ℝ 1 (fun z : Z => pairCM (z.2.2.1, z.2.2.2)) z₀ :=
      (pairCM (F := F)).contDiff.contDiffAt.comp z₀ (h3.prodMk h4)
    have hQgw : ContDiffAt ℝ 1 (fun z : Z => compQ (pairCM (z.2.2.1, z.2.2.2))) z₀ :=
      hcomp_c1.comp (f := fun z : Z => pairCM (z.2.2.1, z.2.2.2)) z₀ hgw
    have hc4 : ContDiffAt ℝ 1 (fun z : Z =>
        z.2.2.2 - constCM z.2.1 + intOp (compQ (pairCM (z.2.2.1, z.2.2.2)))) z₀ :=
      (h4.sub ((constCM (E := F)).contDiff.contDiffAt.comp z₀ h2)).add
        ((intOp (E := F)).contDiff.contDiffAt.comp z₀ hQgw)
    exact h1.prodMk (h2.prodMk (hc3.prodMk hc4))
  have hgeodOp_fderiv : HasFDerivAt (geodOp Ω G) (geodLinEquiv (F := F) : Z →L[ℝ] Z) z₀ := by
    have hQ0 := hasFDerivAt_christoffelQuad_zero hΩ hG hpos x₀ hx₀
    have hcomp_fderiv : HasFDerivAt compQ (0 : C(UI, F × F) →L[ℝ] C(UI, F)) (pairCM (constCM x₀, 0)) := by
      have hfd := (hcomp_c1.differentiableAt one_ne_zero).hasFDerivAt
      suffices fderiv ℝ compQ (pairCM (constCM x₀, 0)) = 0 by rwa [this] at hfd
      have hopen : {u : C(UI, F × F) | ∀ t : UI, u t ∈ Ω ×ˢ (univ : Set F)} ∈
          𝓝 (pairCM (constCM x₀, 0)) :=
        (isOpen_mem_forall_UI (hΩ.prod isOpen_univ)).mem_nhds hpair_mem
      ext h t
      have hev : HasDerivAt (fun s : ℝ => compQ (pairCM (constCM x₀, 0) + s • h) t)
          (fderiv ℝ compQ (pairCM (constCM x₀, 0)) h t) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => pairCM (constCM x₀, 0) + s • h) h 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add (pairCM (constCM x₀, 0))
        have hfd' : HasFDerivAt compQ (fderiv ℝ compQ (pairCM (constCM x₀, 0)))
            (pairCM (constCM x₀, 0) + (0 : ℝ) • h) := by simpa using hfd
        have h2 : HasDerivAt (fun s : ℝ => compQ (pairCM (constCM x₀, 0) + s • h))
            (fderiv ℝ compQ (pairCM (constCM x₀, 0)) h) 0 := by
          simpa [Function.comp_def] using hfd'.comp_hasDerivAt 0 h1
        exact (evalCM (E := F) t).hasFDerivAt.comp_hasDerivAt 0 h2
      have hev2 : HasDerivAt (fun s : ℝ =>
          christoffelQuad G (x₀ + s • (h t).1) (s • (h t).2)) 0 0 := by
        have hline : HasDerivAt (fun s : ℝ => (x₀, (0 : F)) + s • h t) (h t) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (h t)).const_add (x₀, (0 : F))
        have hQ0' : HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2)
            (0 : F × F →L[ℝ] F) ((x₀, (0 : F)) + (0 : ℝ) • h t) := by simpa using hQ0
        have hc := hQ0'.comp_hasDerivAt 0 hline
        simpa [Function.comp_def] using hc
      have hEq : (fun s : ℝ => compQ (pairCM (constCM x₀, 0) + s • h) t) =ᶠ[𝓝 0]
          (fun s : ℝ => christoffelQuad G (x₀ + s • (h t).1) (s • (h t).2)) := by
        have hcont : ContinuousAt (fun s : ℝ => pairCM (constCM x₀, 0) + s • h) 0 := by
          fun_prop
        filter_upwards [hcont.preimage_mem_nhds (by simpa using hopen)] with s hs
        have hs' : ∀ τ : UI, (pairCM (constCM x₀, 0) + s • h) τ ∈ Ω ×ˢ (univ : Set F) :=
          fun τ => ⟨hs τ.1 τ.2.1 τ.2.2, mem_univ _⟩
        rw [compCM_apply_of_mem hQ_c1.continuousOn hs' t]
        simp [pairCM]
      exact (hev.congr_of_eventuallyEq hEq.symm).unique hev2
    have h1 : HasFDerivAt (fun z : Z => z.1) (ContinuousLinearMap.fst ℝ F _) z₀ := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : Z => z.2.1)
        ((ContinuousLinearMap.fst ℝ F _).comp (ContinuousLinearMap.snd ℝ F _)) z₀ :=
      hasFDerivAt_fst.comp z₀ hasFDerivAt_snd
    have h3 : HasFDerivAt (fun z : Z => z.2.2.1)
        ((ContinuousLinearMap.fst ℝ C(UI, F) _).comp
          ((ContinuousLinearMap.snd ℝ F _).comp (ContinuousLinearMap.snd ℝ F _))) z₀ :=
      hasFDerivAt_fst.comp z₀ (hasFDerivAt_snd.comp z₀ hasFDerivAt_snd)
    have h4 : HasFDerivAt (fun z : Z => z.2.2.2)
        ((ContinuousLinearMap.snd ℝ C(UI, F) _).comp
          ((ContinuousLinearMap.snd ℝ F _).comp (ContinuousLinearMap.snd ℝ F _))) z₀ :=
      hasFDerivAt_snd.comp z₀ (hasFDerivAt_snd.comp z₀ hasFDerivAt_snd)
    have hgw := (pairCM (F := F)).hasFDerivAt.comp z₀ (h3.prodMk h4)
    have hc3 := (h3.sub ((constCM (E := F)).hasFDerivAt.comp z₀ h1)).sub
      ((intOp (E := F)).hasFDerivAt.comp z₀ h4)
    have hc4 := (h4.sub ((constCM (E := F)).hasFDerivAt.comp z₀ h2)).add
      ((intOp (E := F)).hasFDerivAt.comp z₀ (hcomp_fderiv.comp z₀ hgw))
    refine (h1.prodMk (h2.prodMk (hc3.prodMk hc4))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z => Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · ext t; change (z.2.2.1 - constCM z.1 - intOp z.2.2.2) t = _; simp [geodLinEquiv]
    · ext t; change (z.2.2.2 - constCM z.2.1 + intOp (0 : C(UI, F))) t = _; simp [geodLinEquiv]
  -- Apply Inverse Function Theorem to geodOp at z₀
  let φ : OpenPartialHomeomorph Z Z :=
    hgeodOp_c1.toOpenPartialHomeomorph (geodOp Ω G) hgeodOp_fderiv one_ne_zero
  have hφz₀ : z₀ ∈ φ.source :=
    hgeodOp_c1.mem_toOpenPartialHomeomorph_source hgeodOp_fderiv one_ne_zero
  let w₀ : Z := (x₀, 0, 0, 0)
  have hgeodOp_z₀ : geodOp Ω G z₀ = w₀ := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · ext t
      change constCM x₀ t - x₀ - ∫ s in (0 : ℝ)..(t : ℝ), (0 : C(UI, F)) (projUI s) = 0
      simp
    · ext t
      have h0 : compQ (pairCM (constCM x₀, 0)) = 0 := by
        ext s
        rw [compCM_apply_of_mem hQ_c1.continuousOn hpair_mem s]
        simp [christoffelQuad]
      change (0 : F) - 0 + ∫ s in (0 : ℝ)..(t : ℝ), compQ (pairCM (constCM x₀, 0)) (projUI s) = 0
      rw [h0]
      simp
  have hw₀ : w₀ ∈ φ.target := by
    rw [← hgeodOp_z₀]
    exact hgeodOp_c1.image_mem_toOpenPartialHomeomorph_target hgeodOp_fderiv one_ne_zero
  have hφsymm_c1 : ContDiffAt ℝ 1 φ.symm w₀ := by
    have := hgeodOp_c1.to_localInverse hgeodOp_fderiv one_ne_zero
    rwa [hgeodOp_z₀] at this
  have hφsymm_w₀ : φ.symm w₀ = z₀ := by
    rw [← hgeodOp_z₀]
    exact φ.left_inv hφz₀
  -- Define geod, vel, expMap, Ψ
  let geod : F × F → C(UI, F) := fun pv => (φ.symm (pv.1, pv.2, 0, 0)).2.2.1
  let vel : F × F → C(UI, F) := fun pv => (φ.symm (pv.1, pv.2, 0, 0)).2.2.2
  let expMap : F × F → F := fun pv => geod pv 1
  let Ψ : F × F → F × F := fun pv => (pv.1, expMap pv)
  have hφsymm_fderiv : HasFDerivAt φ.symm ((geodLinEquiv (F := F)).symm : Z →L[ℝ] Z) w₀ := by
    have h2 : HasFDerivAt φ.symm (fderiv ℝ φ.symm w₀) (geodOp Ω G z₀) := by
      rw [hgeodOp_z₀]
      exact (hφsymm_c1.differentiableAt one_ne_zero).hasFDerivAt
    have hid : φ.symm ∘ geodOp Ω G =ᶠ[𝓝 z₀] id := by
      filter_upwards [φ.open_source.mem_nhds hφz₀] with z hz
      exact φ.left_inv hz
    have hcomp' : fderiv ℝ φ.symm w₀ ∘L (geodLinEquiv (F := F) : Z →L[ℝ] Z) =
        ContinuousLinearMap.id ℝ Z :=
      ((h2.comp z₀ hgeodOp_fderiv).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id z₀)
    have hfd := (hφsymm_c1.differentiableAt one_ne_zero).hasFDerivAt
    suffices fderiv ℝ φ.symm w₀ = ((geodLinEquiv (F := F)).symm : Z →L[ℝ] Z) by rwa [this] at hfd
    apply ContinuousLinearMap.ext; intro y
    have := congrArg (fun L : Z →L[ℝ] Z => L ((geodLinEquiv (F := F)).symm y)) hcomp'
    simpa using this
  have hprojγ : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1) z₀ :=
    contDiffAt_fst.comp z₀ (contDiffAt_snd.comp z₀ contDiffAt_snd)
  have hΨ_c1 : ContDiffAt ℝ 1 Ψ (x₀, 0) := by
    have hemb : ContDiffAt ℝ 1 (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))))
        (x₀, 0) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have hsym_comp : ContDiffAt ℝ 1 (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0) :=
      hφsymm_c1.comp (x₀, 0) hemb
    have hγ : ContDiffAt ℝ 1 geod (x₀, 0) := by
      have hz : (φ.symm ((x₀, (0 : F)).1, (x₀, (0 : F)).2, 0, 0)) = z₀ := hφsymm_w₀
      rw [← hz] at hprojγ
      exact hprojγ.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0) hsym_comp
    have hexp : ContDiffAt ℝ 1 expMap (x₀, 0) :=
      (evalCM (E := F) (1 : UI)).contDiff.contDiffAt.comp (f := geod) (x₀, 0) hγ
    exact contDiffAt_fst.prodMk hexp
  have hΨ_fderiv : HasFDerivAt Ψ (shearEquiv (F := F) : F × F →L[ℝ] F × F) (x₀, 0) := by
    have h0c : HasFDerivAt (fun _ : F × F => (0 : C(UI, F))) (0 : F × F →L[ℝ] C(UI, F)) (x₀, 0) :=
      hasFDerivAt_const (0 : C(UI, F)) (x₀, 0)
    have hemb : HasFDerivAt (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))))
        ((ContinuousLinearMap.fst ℝ F F).prod
          ((ContinuousLinearMap.snd ℝ F F).prod
            ((0 : F × F →L[ℝ] C(UI, F)).prod (0 : F × F →L[ℝ] C(UI, F))))) (x₀, 0) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (h0c.prodMk h0c))
    have hproj_fd : HasFDerivAt (fun z : Z => z.2.2.1)
        ((ContinuousLinearMap.fst ℝ C(UI, F) _).comp
          ((ContinuousLinearMap.snd ℝ F _).comp (ContinuousLinearMap.snd ℝ F _))) z₀ :=
      hasFDerivAt_fst.comp z₀ (hasFDerivAt_snd.comp z₀ hasFDerivAt_snd)
    rw [← hφsymm_w₀] at hproj_fd
    have hγ := hproj_fd.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0)
      (hφsymm_fderiv.comp (f := fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) (x₀, 0) hemb)
    have h := hasFDerivAt_fst.prodMk ((evalCM (E := F) (1 : UI)).hasFDerivAt.comp (x₀, 0) hγ)
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun pv => Prod.ext ?_ ?_
    · simp [shearEquiv]
    · dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, evalCM_apply]
      change ((geodLinEquiv (F := F)).symm (pv.1, pv.2, 0, 0)).2.2.1 1 = pv.1 + pv.2
      simp [geodLinEquiv, intOp_apply, intervalIntegral.integral_const]
  -- Apply IFT to Ψ at (x₀, 0)
  let ψ : OpenPartialHomeomorph (F × F) (F × F) :=
    hΨ_c1.toOpenPartialHomeomorph Ψ hΨ_fderiv one_ne_zero
  have hψ_mem : (x₀, (0 : F)) ∈ ψ.source :=
    hΨ_c1.mem_toOpenPartialHomeomorph_source hΨ_fderiv one_ne_zero
  have hΨ_zero : Ψ (x₀, 0) = (x₀, x₀) := by
    change (x₀, (φ.symm w₀).2.2.1 1) = (x₀, x₀)
    rw [hφsymm_w₀]
    rfl
  have hψ_target : (x₀, x₀) ∈ ψ.target := by
    rw [← hΨ_zero]
    exact hΨ_c1.image_mem_toOpenPartialHomeomorph_target hΨ_fderiv one_ne_zero
  have hψsymm_c1 : ContDiffAt ℝ 1 ψ.symm (x₀, x₀) := by
    have := hΨ_c1.to_localInverse hΨ_fderiv one_ne_zero
    rwa [hΨ_zero] at this
  have hψsymm_zero : ψ.symm (x₀, x₀) = (x₀, 0) := by
    rw [← hΨ_zero]
    exact ψ.left_inv hψ_mem
  let invMap : F → F → F := fun p q => (ψ.symm (p, q)).2
  obtain ⟨ρ₁, hρ₁, hφ_ball⟩ := Metric.isOpen_iff.mp φ.open_source z₀ hφz₀
  obtain ⟨ρ₂, hρ₂, hΩ_ball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let ρ := min ρ₁ (ρ₂ / 2)
  have hρ : 0 < ρ := by positivity
  have hgood_pv : ∀ᶠ pv : F × F in 𝓝 (x₀, (0 : F)),
      (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))) ∈ φ.target ∧
      dist (φ.symm (pv.1, pv.2, 0, 0)) z₀ < ρ ∧
      pv ∈ ψ.source ∧
      ContDiffAt ℝ 1 φ.symm (pv.1, pv.2, 0, 0) ∧
      ContDiffAt ℝ 1 Ψ pv ∧
      ContDiffAt ℝ 1 ψ.symm (Ψ pv) := by
    have hemb : ContinuousAt (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))))
        (x₀, 0) := by fun_prop
    have hcomp_c : ContinuousAt (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0) :=
      hφsymm_c1.continuousAt.comp (f := fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) hemb
    have hball_mem : Metric.ball z₀ ρ ∈ 𝓝 (φ.symm (x₀, 0, 0, 0)) := by
      change Metric.ball z₀ ρ ∈ 𝓝 (φ.symm w₀)
      rw [hφsymm_w₀]
      exact Metric.ball_mem_nhds z₀ hρ
    filter_upwards
      [hemb.preimage_mem_nhds (φ.open_target.mem_nhds hw₀),
       hcomp_c.preimage_mem_nhds hball_mem,
       ψ.open_source.mem_nhds hψ_mem,
       hemb.preimage_mem_nhds (hφsymm_c1.eventually (by simp)),
       hΨ_c1.eventually (by simp),
       hΨ_c1.continuousAt.preimage_mem_nhds
         (by rw [hΨ_zero]; exact hψsymm_c1.eventually (by simp))] with pv a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.mem_nhds_iff.mp hgood_pv
  let δ := min δ₀ ρ
  have hδ : 0 < δ := by positivity
  have hpv_prop : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      (p, v, (0 : C(UI, F)), (0 : C(UI, F))) ∈ φ.target ∧
      dist (φ.symm (p, v, 0, 0)) z₀ < ρ ∧
      (p, v) ∈ ψ.source ∧
      ContDiffAt ℝ 1 φ.symm (p, v, 0, 0) ∧
      ContDiffAt ℝ 1 Ψ (p, v) ∧
      ContDiffAt ℝ 1 ψ.symm (Ψ (p, v)) := by
    intro p hp v hv
    apply hδ₀_prop (a := (p, v))
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_left _ _))
      (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_left _ _))
  have hgeod_mem : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      geod (p, v) t ∈ Ω := by
    intro p hp v hv t
    have hdist := (hpv_prop p hp v hv).2.1
    apply hΩ_ball
    rw [Metric.mem_ball]
    have h1 : dist (geod (p, v) t) x₀ ≤ ‖geod (p, v) - constCM x₀‖ := by
      rw [dist_eq_norm]
      exact ContinuousMap.norm_coe_le_norm (geod (p, v) - constCM x₀) t
    have h2 : ‖geod (p, v) - constCM x₀‖ ≤ dist (φ.symm (p, v, 0, 0)) z₀ := by
      rw [← dist_eq_norm]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith [min_le_right ρ₁ (ρ₂ / 2)]
  have hgeod_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      geod (p, v) t = p + ∫ s in (0 : ℝ)..(t : ℝ), vel (p, v) (projUI s) := by
    intro p hp v hv t
    have hfp := φ.right_inv (hpv_prop p hp v hv).1
    have h1 : (φ.symm (p, v, 0, 0)).1 = p := by
      have := congrArg Prod.fst hfp; simpa [φ, geodOp] using this
    have h3 : (geod (p, v) - constCM p - intOp (vel (p, v))) t = 0 := by
      have := congrArg (fun z : Z => z.2.2.1 t) hfp
      simpa [φ, geodOp, geod, vel, h1] using this
    change geod (p, v) t - p - ∫ s in (0 : ℝ)..(t : ℝ), vel (p, v) (projUI s) = 0 at h3
    rw [sub_eq_zero, sub_eq_iff_eq_add] at h3
    exact h3.trans (add_comm _ _)
  have hvel_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      vel (p, v) t = v - ∫ s in (0 : ℝ)..(t : ℝ),
        christoffelQuad G (geod (p, v) (projUI s)) (vel (p, v) (projUI s)) := by
    intro p hp v hv t
    have hfp := φ.right_inv (hpv_prop p hp v hv).1
    have h2 : (φ.symm (p, v, 0, 0)).2.1 = v := by
      have := congrArg (fun z : Z => z.2.1) hfp; simpa [φ, geodOp] using this
    have h4 : (vel (p, v) - constCM v + intOp (compQ (pairCM (geod (p, v), vel (p, v))))) t = 0 := by
      have := congrArg (fun z : Z => z.2.2.2 t) hfp
      simpa [φ, geodOp, geod, vel, compQ, h2] using this
    change vel (p, v) t - v + ∫ s in (0 : ℝ)..(t : ℝ),
      compQ (pairCM (geod (p, v), vel (p, v))) (projUI s) = 0 at h4
    have hint : ∫ s in (0 : ℝ)..(t : ℝ), compQ (pairCM (geod (p, v), vel (p, v))) (projUI s) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          christoffelQuad G (geod (p, v) (projUI s)) (vel (p, v) (projUI s)) := by
      congr 1; funext s
      rw [compCM_apply_of_mem hQ_c1.continuousOn
        (fun τ => ⟨hgeod_mem p hp v hv τ, mem_univ _⟩) (projUI s)]
      rfl
    rw [hint] at h4
    have := eq_neg_of_add_eq_zero_left h4
    rw [sub_eq_iff_eq_add] at this
    simpa [sub_eq_add_neg, add_comm] using this
  have hgeod_zero : ∀ p ∈ Metric.ball x₀ δ, ∀ t : UI, geod (p, 0) t = p := by
    intro p hp t
    let zp : Z := (p, 0, constCM p, 0)
    have hzp_in : zp ∈ φ.source := by
      apply hφ_ball
      rw [Metric.mem_ball]
      have hd1 : dist p x₀ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right _ _)
      have hd2 : dist (constCM p) (constCM x₀) < ρ := by
        have : ‖constCM p - constCM x₀‖ ≤ ‖p - x₀‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl
        rw [dist_eq_norm]; exact lt_of_le_of_lt this (by simpa [dist_eq_norm] using hd1)
      have : dist zp z₀ = max (dist p x₀) (dist (constCM p) (constCM x₀)) := by
        change max (dist p x₀) (max (dist (0 : F) 0) (max (dist (constCM p) (constCM x₀)) (dist (0 : C(UI, F)) 0))) = _
        simp [dist_self]
      rw [this]
      exact (max_lt hd1 hd2).trans_le (min_le_left _ _)
    have hfp : φ zp = (p, 0, 0, 0) := by
      change geodOp Ω G zp = (p, 0, 0, 0)
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext s
        change constCM p s - p - ∫ u in (0 : ℝ)..(s : ℝ), (0 : C(UI, F)) (projUI u) = 0
        simp
      · ext s
        have hp_Ω : p ∈ Ω := hΩ_ball (by
          rw [Metric.mem_ball]
          have hd : dist p x₀ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right _ _)
          have hρ_le : ρ ≤ ρ₂ / 2 := min_le_right _ _
          linarith)
        have h0 : compQ (pairCM (constCM p, 0)) = 0 := by
          ext τ
          rw [compCM_apply_of_mem hQ_c1.continuousOn (fun _ => ⟨hp_Ω, mem_univ _⟩) τ]
          simp [christoffelQuad]
        change (0 : F) - 0 + ∫ u in (0 : ℝ)..(s : ℝ), compQ (pairCM (constCM p, 0)) (projUI u) = 0
        rw [h0]; simp
    have heq := φ.left_inv hzp_in
    rw [hfp] at heq
    have := congrArg (fun z : Z => z.2.2.1 t) heq
    simpa [geod, zp] using this
  -- Derivatives along a geodesic
  have hgeod_hasDeriv : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      HasDerivAt (fun s : ℝ => p + intFun (vel (p, v)) s) (vel (p, v) t) (t : ℝ) := by
    intro p hp v hv t
    simpa using (hasDerivAt_intFun (vel (p, v)) t).const_add p
  -- Constant G-speed along geodesics
  have hspeed : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      ⟪G (geod (p, v) t) (vel (p, v) t), vel (p, v) t⟫ = ⟪G p v, v⟫ := by
    intro p hp v hv t
    let γe : ℝ → F := fun s => p + intFun (vel (p, v)) s
    let qCM : C(UI, F) := ⟨fun τ => christoffelQuad G (geod (p, v) τ) (vel (p, v) τ),
      hQ_c1.continuousOn.comp_continuous ((geod (p, v)).continuous.prodMk (vel (p, v)).continuous)
        (fun τ => ⟨hgeod_mem p hp v hv τ, mem_univ _⟩)⟩
    let we : ℝ → F := fun s => v - intFun qCM s
    let Efun : ℝ → ℝ := fun s => ⟪G (γe s) (we s), we s⟫
    have hγe_eq : ∀ τ : UI, γe τ = geod (p, v) τ := fun τ => (hgeod_eq p hp v hv τ).symm
    have hwe_eq : ∀ τ : UI, we τ = vel (p, v) τ := fun τ => (hvel_eq p hp v hv τ).symm
    have hderiv_zero : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Efun 0 (Icc 0 1) s := by
      intro s hs
      let τ : UI := ⟨s, hs⟩
      have hγd : HasDerivAt γe (vel (p, v) τ) s := hgeod_hasDeriv p hp v hv τ
      have hwd : HasDerivAt we (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)) s := by
        simpa [qCM] using (hasDerivAt_intFun qCM τ).const_sub v
      have hGd : HasFDerivAt G (fderiv ℝ G (geod (p, v) τ)) (geod (p, v) τ) :=
        ((hG.contDiffAt (hΩ.mem_nhds (hgeod_mem p hp v hv τ))).differentiableAt (by norm_cast)).hasFDerivAt
      rw [← hγe_eq τ] at hGd
      have h1 : HasDerivAt (fun r => G (γe r)) (fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ)) s := by
        have hcomp := hGd.comp_hasDerivAt s hγd
        rw [hγe_eq τ] at hcomp
        exact hcomp
      have h2 := (h1.clm_apply hwd).inner ℝ hwd
      have hval : ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we s) +
          G (γe s) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), we s⟫ +
          ⟪G (γe s) (we s), -christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)⟫ = 0 := by
        change ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we τ) +
          G (γe τ) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), we τ⟫ +
          ⟪G (γe τ) (we τ), -christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)⟫ = 0
        rw [hγe_eq τ, hwe_eq τ, inner_add_left, map_neg, inner_neg_left, inner_neg_right,
          hsym (geod (p, v) τ) (hgeod_mem p hp v hv τ) (vel (p, v) τ)
            (christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)),
          inner_christoffelQuad (hpos (geod (p, v) τ) (hgeod_mem p hp v hv τ))]
        ring
      have h2' : HasDerivAt Efun 0 s :=
        h2.congr_deriv (by rw [← hval]; ring)
      exact h2'.hasDerivWithinAt
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (f := Efun)
      (fun s hs => (hderiv_zero s hs).differentiableWithinAt)
      (fun s hs => by
        rw [(hderiv_zero s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext; simp)
      t.2 (left_mem_Icc.mpr zero_le_one)
    have h0 : Efun 0 = ⟪G p v, v⟫ := by
      change ⟪G (γe (0 : UI)) (we (0 : UI)), we (0 : UI)⟫ = ⟪G p v, v⟫
      rw [hγe_eq 0, hwe_eq 0, hgeod_eq p hp v hv 0, hvel_eq p hp v hv 0]
      simp
    have ht : Efun t = ⟪G (geod (p, v) t) (vel (p, v) t), vel (p, v) t⟫ := by
      simp [Efun, hγe_eq t, hwe_eq t]
    exact ht.symm.trans (hconst.trans h0)
  -- Scaling: geod (p, λ • v) t = geod (p, v) (λ t) for λ ∈ [0, 1]
  have hscale : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ∀ lam, ∀ hlam : lam ∈ Icc (0 : ℝ) 1, ∀ t : UI,
      geod (p, lam • v) t =
        geod (p, v) ⟨lam * t, ⟨mul_nonneg hlam.1 t.2.1, by nlinarith [hlam.1, hlam.2, t.2.1, t.2.2]⟩⟩ := by
    intro p hp v hv lam hlam t
    let sc (s : UI) : UI :=
      ⟨lam * s, ⟨mul_nonneg hlam.1 s.2.1, by nlinarith [hlam.1, hlam.2, s.2.1, s.2.2]⟩⟩
    have hsc_cont : Continuous sc :=
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    let γ₁ : C(UI, F) := ⟨fun s => geod (p, v) (sc s), (geod (p, v)).continuous.comp hsc_cont⟩
    let w₁ : C(UI, F) := ⟨fun s => lam • vel (p, v) (sc s),
      continuous_const.smul ((vel (p, v)).continuous.comp hsc_cont)⟩
    let z₁ : Z := (p, lam • v, γ₁, w₁)
    have hz₁_in : z₁ ∈ φ.source := by
      apply hφ_ball
      have hdist := (hpv_prop p hp v hv).2.1
      rw [Metric.mem_ball]
      have hd_p : dist p x₀ < ρ := by
        have := Metric.mem_ball.mp hp
        exact lt_of_lt_of_le this (min_le_right _ _)
      have hd_v : dist (lam • v) 0 < ρ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hlam.1]
        have hv_lt : ‖v‖ < ρ := by
          have hv1 : dist v 0 < δ := Metric.mem_ball.mp hv
          rw [dist_zero_right] at hv1
          exact lt_of_lt_of_le hv1 (min_le_right _ _)
        calc lam * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)
          _ = ‖v‖ := one_mul _
          _ < ρ := hv_lt
      have hd_γ : dist γ₁ (constCM x₀) < ρ := by
        have hle : ‖γ₁ - constCM x₀‖ ≤ ‖geod (p, v) - constCM x₀‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s =>
            ContinuousMap.norm_coe_le_norm (geod (p, v) - constCM x₀) (sc s)
        have hlt : ‖geod (p, v) - constCM x₀‖ < ρ := by
          simpa [z₀, geod, dist_eq_norm] using
            lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hdist
        rw [dist_eq_norm]; exact lt_of_le_of_lt hle hlt
      have hd_w : dist w₁ 0 < ρ := by
        have hle : ‖w₁‖ ≤ ‖vel (p, v)‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => by
            change ‖lam • vel (p, v) (sc s)‖ ≤ ‖vel (p, v)‖
            rw [norm_smul, Real.norm_of_nonneg hlam.1]
            calc lam * ‖vel (p, v) (sc s)‖ ≤ 1 * ‖vel (p, v)‖ :=
                  mul_le_mul hlam.2 (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) zero_le_one
              _ = ‖vel (p, v)‖ := one_mul _
        have hlt : ‖vel (p, v)‖ < ρ := by
          simpa [z₀, vel, dist_zero_right] using
            lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hdist
        rw [dist_zero_right]; exact lt_of_le_of_lt hle hlt
      have : dist z₁ z₀ = max (dist p x₀) (max (dist (lam • v) 0)
          (max (dist γ₁ (constCM x₀)) (dist w₁ 0))) := by
        change max (dist p x₀) (max (dist (lam • v) 0) (max (dist γ₁ (constCM x₀)) (dist w₁ 0))) = _
        rfl
      rw [this]
      exact (max_lt hd_p (max_lt hd_v (max_lt hd_γ hd_w))).trans_le (min_le_left _ _)
    have hfp : φ z₁ = (p, lam • v, 0, 0) := by
      change geodOp Ω G z₁ = (p, lam • v, 0, 0)
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext s
        change geod (p, v) (sc s) - p - ∫ u in (0 : ℝ)..(s : ℝ), w₁ (projUI u) = 0
        rw [hgeod_eq p hp v hv (sc s)]
        have hsub : ∫ u in (0 : ℝ)..(s : ℝ), w₁ (projUI u) =
            ∫ r in (0 : ℝ)..(lam * (s : ℝ)), vel (p, v) (projUI r) := by
          have hc : ∀ u ∈ uIcc (0 : ℝ) (s : ℝ),
              w₁ (projUI u) = lam • vel (p, v) (projUI (lam * u)) := by
            intro u hu
            rw [uIcc_of_le s.2.1] at hu
            have hle1 : u ≤ 1 := hu.2.trans s.2.2
            have hlu : lam * u ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hlam.1 hu.1, by nlinarith [hlam.1, hlam.2, hu.1, hle1]⟩
            simp only [w₁, ContinuousMap.coe_mk, sc, projUI_of_mem ⟨hu.1, hle1⟩]
            congr 2
            exact Subtype.ext (by simp [projUI_of_mem hlu])
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_smul]
          have hch := intervalIntegral.smul_integral_comp_mul_left
            (f := fun r : ℝ => vel (p, v) (projUI r)) (a := (0 : ℝ)) (b := (s : ℝ)) lam
          simpa [mul_zero] using hch
        rw [hsub, add_sub_cancel_left, sub_self]
      · ext s
        change lam • vel (p, v) (sc s) - lam • v + ∫ u in (0 : ℝ)..(s : ℝ),
          compQ (pairCM (γ₁, w₁)) (projUI u) = 0
        rw [hvel_eq p hp v hv (sc s), smul_sub]
        have hsub : ∫ u in (0 : ℝ)..(s : ℝ), compQ (pairCM (γ₁, w₁)) (projUI u) =
            lam • ∫ r in (0 : ℝ)..(lam * (s : ℝ)),
              christoffelQuad G (geod (p, v) (projUI r)) (vel (p, v) (projUI r)) := by
          have hc : ∀ u ∈ uIcc (0 : ℝ) (s : ℝ),
              compQ (pairCM (γ₁, w₁)) (projUI u) =
              lam • (lam • christoffelQuad G (geod (p, v) (projUI (lam * u)))
                (vel (p, v) (projUI (lam * u)))) := by
            intro u hu
            rw [uIcc_of_le s.2.1] at hu
            have hle1 : u ≤ 1 := hu.2.trans s.2.2
            have hlu : lam * u ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hlam.1 hu.1, by nlinarith [hlam.1, hlam.2, hu.1, hle1]⟩
            rw [compCM_apply_of_mem hQ_c1.continuousOn
              (fun τ => ⟨hgeod_mem p hp v hv (sc τ), mem_univ _⟩) (projUI u)]
            change christoffelQuad G (geod (p, v) (sc (projUI u)))
              (lam • vel (p, v) (sc (projUI u))) = _
            rw [christoffelQuad_smul, sq, mul_smul]
            have hsc_eq : sc (projUI u) = projUI (lam * u) :=
              Subtype.ext (by simp [sc, projUI_of_mem ⟨hu.1, hle1⟩, projUI_of_mem hlu])
            rw [hsc_eq]
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_smul,
            intervalIntegral.integral_smul]
          congr 1
          have hch := intervalIntegral.smul_integral_comp_mul_left
            (f := fun r : ℝ => christoffelQuad G (geod (p, v) (projUI r)) (vel (p, v) (projUI r)))
            (a := (0 : ℝ)) (b := (s : ℝ)) lam
          simpa [mul_zero] using hch
        rw [hsub]
        abel
    have heq := φ.left_inv hz₁_in
    rw [hfp] at heq
    have := congrArg (fun z : Z => z.2.2.1 t) heq
    simpa [geod, z₁, γ₁, sc] using this
  have hgeod_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ContDiffAt ℝ 1 geod (p, v) := by
    intro p hp v hv
    have hemb : ContDiffAt ℝ 1 (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) (p, v) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have h1 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1) (φ.symm (p, v, 0, 0)) :=
      contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
    have hsc : ContDiffAt ℝ 1 (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) :=
      (hpv_prop p hp v hv).2.2.2.1.comp (p, v) hemb
    exact h1.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) hsc
  have hvel_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ContDiffAt ℝ 1 vel (p, v) := by
    intro p hp v hv
    have hemb : ContDiffAt ℝ 1 (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) (p, v) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have h1 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.2) (φ.symm (p, v, 0, 0)) :=
      contDiffAt_snd.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
    have hsc : ContDiffAt ℝ 1 (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) :=
      (hpv_prop p hp v hv).2.2.2.1.comp (p, v) hemb
    exact h1.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) hsc
  have hexp_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ContDiffAt ℝ 1 (fun v' => expMap (p, v')) v := by
    intro p hp v hv
    exact (evalCM (E := F) (1 : UI)).contDiff.contDiffAt.comp v
      ((hgeod_c1 p hp v hv).comp v (contDiffAt_const.prodMk contDiffAt_id))
  -- Radial derivative of expMap equals vel at t = 1
  have hradial : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      fderiv ℝ (fun v' => expMap (p, v')) v v = vel (p, v) 1 := by
    intro p hp v hv
    have hfd := ((hexp_c1 p hp v hv).differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => s • v) v 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    have hfd' : HasFDerivAt (fun v' => expMap (p, v')) (fderiv ℝ (fun v' => expMap (p, v')) v) ((1 : ℝ) • v) := by
      simpa [one_smul] using hfd
    have hlhs : HasDerivWithinAt (fun s : ℝ => expMap (p, s • v))
        (fderiv ℝ (fun v' => expMap (p, v')) v v) (Icc (0 : ℝ) 1) 1 := by
      have hc : HasDerivAt ((fun v' => expMap (p, v')) ∘ fun s : ℝ => s • v)
          (fderiv ℝ (fun v' => expMap (p, v')) v v) 1 := hfd'.comp_hasDerivAt 1 hline
      exact hc.hasDerivWithinAt
    have hrhs : HasDerivWithinAt (fun s : ℝ => p + intFun (vel (p, v)) s)
        (vel (p, v) 1) (Icc (0 : ℝ) 1) 1 :=
      (hgeod_hasDeriv p hp v hv 1).hasDerivWithinAt
    have heq : EqOn (fun s : ℝ => expMap (p, s • v))
        (fun s : ℝ => p + intFun (vel (p, v)) s) (Icc 0 1) := by
      intro s hs
      have hsc := hscale p hp v hv s hs 1
      change geod (p, s • v) 1 = p + intFun (vel (p, v)) s
      rw [hsc]
      have hge := hgeod_eq p hp v hv
        ⟨s * (1 : ℝ), ⟨mul_nonneg hs.1 zero_le_one, by nlinarith [hs.1, hs.2]⟩⟩
      simpa [intFun, mul_one] using hge
    have h1 := (hlhs.congr heq.symm (heq.symm (right_mem_Icc.mpr zero_le_one))).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
    have h2 := hrhs.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
    exact h1.symm.trans h2
  -- Gauss's Lemma!
  have hgauss : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ w : F,
      ⟪G (expMap (p, v)) (fderiv ℝ (fun v' => expMap (p, v')) v v),
        fderiv ℝ (fun v' => expMap (p, v')) v w⟫ = ⟪G p v, w⟫ := by
    intro p hp v hv w
    rw [hradial p hp v hv]
    let γ_v : F → C(UI, F) := fun v' => geod (p, v')
    let w_v : F → C(UI, F) := fun v' => vel (p, v')
    have hγ_fd : HasFDerivAt γ_v (fderiv ℝ γ_v v) v :=
      (((hgeod_c1 p hp v hv).comp v (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hw_fd : HasFDerivAt w_v (fderiv ℝ w_v v) v :=
      (((hvel_c1 p hp v hv).comp v (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        one_ne_zero).hasFDerivAt
    let J : C(UI, F) := fderiv ℝ γ_v v w
    let K : C(UI, F) := fderiv ℝ w_v v w
    have hJ_int : J = intOp K := by
      have hev : γ_v =ᶠ[𝓝 v] fun v' => constCM p + intOp (w_v v') := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with v' hv'
        ext t
        simpa [γ_v, w_v, intOp_apply] using hgeod_eq p hp v' hv' t
      have hfd2 : HasFDerivAt (fun v' => constCM p + intOp (w_v v'))
          (intOp.comp (fderiv ℝ w_v v)) v := by
        simpa using ((intOp (E := F)).hasFDerivAt.comp v hw_fd).const_add (constCM p)
      have := (hγ_fd.congr_of_eventuallyEq hev.symm).unique hfd2
      exact congrArg (fun L : F →L[ℝ] C(UI, F) => L w) this
    have hvar_speed : ∀ t : UI,
        ⟪fderiv ℝ G (geod (p, v) t) (J t) (vel (p, v) t), vel (p, v) t⟫ +
          2 * ⟪G (geod (p, v) t) (vel (p, v) t), K t⟫ = 2 * ⟪G p v, w⟫ := by
      intro t
      have hγt : HasFDerivAt (fun v' => γ_v v' t) ((evalCM (E := F) t).comp (fderiv ℝ γ_v v)) v :=
        (evalCM (E := F) t).hasFDerivAt.comp v hγ_fd
      have hwt : HasFDerivAt (fun v' => w_v v' t) ((evalCM (E := F) t).comp (fderiv ℝ w_v v)) v :=
        (evalCM (E := F) t).hasFDerivAt.comp v hw_fd
      have hGd : HasFDerivAt G (fderiv ℝ G (γ_v v t)) (γ_v v t) :=
        ((hG.contDiffAt (hΩ.mem_nhds (hgeod_mem p hp v hv t))).differentiableAt (by norm_cast)).hasFDerivAt
      have hlhs_fd := ((hGd.comp v hγt).clm_apply hwt).inner ℝ hwt
      have hrhs_fd := ((G p).hasFDerivAt).inner ℝ (hasFDerivAt_id v)
      have hev : (fun v' => ⟪G (γ_v v' t) (w_v v' t), w_v v' t⟫) =ᶠ[𝓝 v]
          (fun v' => ⟪G p v', v'⟫) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with v' hv'
        exact hspeed p hp v' hv' t
      have heq := congrArg (fun L : F →L[ℝ] ℝ => L w)
        ((hlhs_fd.congr_of_eventuallyEq hev.symm).unique hrhs_fd)
      have hp_Ω : p ∈ Ω := by
        have := hgeod_mem p hp v hv 0
        rw [hgeod_eq p hp v hv 0] at this; simpa using this
      simp only [fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.flip_apply, evalCM_apply, ContinuousLinearMap.id_apply,
        Function.comp_apply] at heq
      have hsym_t := hsym (geod (p, v) t) (hgeod_mem p hp v hv t)
      have hsym_p := hsym p hp_Ω
      change ⟪G (geod (p, v) t) (vel (p, v) t), K t⟫ +
        ⟪G (geod (p, v) t) (K t) + fderiv ℝ G (geod (p, v) t) (J t) (vel (p, v) t), vel (p, v) t⟫ =
        ⟪G p v, w⟫ + ⟪G p w, v⟫ at heq
      rw [inner_add_left,
        hsym_t (K t) (vel (p, v) t),
        hsym_p w v] at heq
      linarith
    let γe : ℝ → F := fun s => p + intFun (vel (p, v)) s
    let qCM : C(UI, F) := ⟨fun τ => christoffelQuad G (geod (p, v) τ) (vel (p, v) τ),
      hQ_c1.continuousOn.comp_continuous ((geod (p, v)).continuous.prodMk (vel (p, v)).continuous)
        (fun τ => ⟨hgeod_mem p hp v hv τ, mem_univ _⟩)⟩
    let we : ℝ → F := fun s => v - intFun qCM s
    let Je : ℝ → F := intFun K
    let Hfun : ℝ → ℝ := fun s => ⟪G (γe s) (we s), Je s⟫ - s * ⟪G p v, w⟫
    have hγe_eq : ∀ τ : UI, γe τ = geod (p, v) τ := fun τ => (hgeod_eq p hp v hv τ).symm
    have hwe_eq : ∀ τ : UI, we τ = vel (p, v) τ := fun τ => (hvel_eq p hp v hv τ).symm
    have hJe_eq : ∀ τ : UI, Je τ = J τ := fun τ => by
      change intOp K τ = J τ; rw [← hJ_int]
    have hH_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Hfun 0 (Icc 0 1) s := by
      intro s hs
      let τ : UI := ⟨s, hs⟩
      have hγd : HasDerivAt γe (vel (p, v) τ) s := hgeod_hasDeriv p hp v hv τ
      have hwd : HasDerivAt we (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)) s := by
        simpa [qCM] using (hasDerivAt_intFun qCM τ).const_sub v
      have hJd : HasDerivAt Je (K τ) s := hasDerivAt_intFun K τ
      have hGd : HasFDerivAt G (fderiv ℝ G (geod (p, v) τ)) (geod (p, v) τ) :=
        ((hG.contDiffAt (hΩ.mem_nhds (hgeod_mem p hp v hv τ))).differentiableAt (by norm_cast)).hasFDerivAt
      rw [← hγe_eq τ] at hGd
      have h1 : HasDerivAt (fun r => G (γe r)) (fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ)) s := by
        have hcomp := hGd.comp_hasDerivAt s hγd
        rw [hγe_eq τ] at hcomp
        exact hcomp
      have h2 := ((h1.clm_apply hwd).inner ℝ hJd).sub
        (by simpa using (hasDerivAt_id s).mul_const ⟪G p v, w⟫)
      have hval : ⟪G (γe s) (we s), K τ⟫ +
          ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we s) +
          G (γe s) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), Je s⟫ -
          ⟪G p v, w⟫ = 0 := by
        change ⟪G (γe τ) (we τ), K τ⟫ +
          ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we τ) +
          G (γe τ) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), Je τ⟫ -
          ⟪G p v, w⟫ = 0
        rw [hγe_eq τ, hwe_eq τ, hJe_eq τ, inner_add_left, map_neg, inner_neg_left,
          inner_christoffelQuad (hpos (geod (p, v) τ) (hgeod_mem p hp v hv τ))]
        linarith [hvar_speed τ]
      rw [hval] at h2
      exact h2.hasDerivWithinAt
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (f := Hfun)
      (fun s hs => (hH_deriv s hs).differentiableWithinAt)
      (fun s hs => by
        rw [(hH_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext; simp)
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    have hH0 : Hfun 0 = 0 := by
      have hJ0 : Je (0 : ℝ) = 0 := by
        change intOp K (0 : UI) = 0; rw [intOp_eval_zero]
      change ⟪G (γe 0) (we 0), Je 0⟫ - 0 * ⟪G p v, w⟫ = 0
      rw [hJ0, inner_zero_right, zero_mul, sub_self]
    have hH1 : Hfun 1 =
        ⟪G (expMap (p, v)) (vel (p, v) 1), fderiv ℝ (fun v' => expMap (p, v')) v w⟫ - ⟪G p v, w⟫ := by
      have hJ1 : J 1 = fderiv ℝ (fun v' => expMap (p, v')) v w := by
        have hfd := (evalCM (1 : UI)).hasFDerivAt.comp v hγ_fd
        exact congrArg (fun L : F →L[ℝ] F => L w) hfd.fderiv.symm
      change ⟪G (γe (1 : UI)) (we (1 : UI)), Je (1 : UI)⟫ - 1 * ⟪G p v, w⟫ = _
      rw [hγe_eq 1, hwe_eq 1, hJe_eq 1, hJ1, one_mul]
    linarith [hconst.trans hH0]
  -- Injectivity of fderiv (exp_p) v
  have hDf_inj : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      Function.Injective (fderiv ℝ (fun v' => expMap (p, v')) v) := by
    intro p hp v hv
    have hpv := hpv_prop p hp v hv
    have hcomp := (hpv.2.2.2.2.2.differentiableAt one_ne_zero).hasFDerivAt.comp (p, v)
      (hpv.2.2.2.2.1.differentiableAt one_ne_zero).hasFDerivAt
    have hid : ψ.symm ∘ Ψ =ᶠ[𝓝 (p, v)] id := by
      filter_upwards [ψ.open_source.mem_nhds hpv.2.2.1] with pv' hpv'
      exact ψ.left_inv hpv'
    have hleft : fderiv ℝ ψ.symm (Ψ (p, v)) ∘L fderiv ℝ Ψ (p, v) =
        ContinuousLinearMap.id ℝ (F × F) :=
      (hcomp.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id (p, v))
    have hinjΨ : Function.Injective (fderiv ℝ Ψ (p, v)) := by
      intro a b hab
      have ha := congrArg (fun L : F × F →L[ℝ] F × F => L a) hleft
      have hb := congrArg (fun L : F × F →L[ℝ] F × F => L b) hleft
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    have hslice : HasFDerivAt (fun v' => Ψ (p, v'))
        ((fderiv ℝ Ψ (p, v)).comp (ContinuousLinearMap.inr ℝ F F)) v :=
      (hpv.2.2.2.2.1.differentiableAt one_ne_zero).hasFDerivAt.comp v
        ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v))
    have hslice2 : HasFDerivAt (fun v' => (p, expMap (p, v')))
        ((0 : F →L[ℝ] F).prod (fderiv ℝ (fun v' => expMap (p, v')) v)) v :=
      (hasFDerivAt_const p v).prodMk ((hexp_c1 p hp v hv).differentiableAt one_ne_zero).hasFDerivAt
    have hEq := hslice.unique hslice2
    intro w₁ w₂ hw
    have : fderiv ℝ Ψ (p, v) (0, w₁) = fderiv ℝ Ψ (p, v) (0, w₂) := by
      have h1 := congrArg (fun L : F →L[ℝ] F × F => L w₁) hEq
      have h2 := congrArg (fun L : F →L[ℝ] F × F => L w₂) hEq
      simpa [hw] using h1.trans (by simpa [hw] using h2.symm)
    exact congrArg Prod.snd (hinjΨ this)
  obtain ⟨r_m, hr_m, m, hm, M, hM, hcb_m, hbounds⟩ :=
    metricOp_bounds_on_ball hx₀ hΩ hG.continuousOn hpos
  let δ' := min δ r_m
  have hδ' : 0 < δ' := by positivity
  let ε := √m * (δ' / 2)
  have hε : 0 < ε := by positivity
  have hball_sub_δ' : ∀ p ∈ Metric.ball x₀ δ', ∀ v : F, ⟪G p v, v⟫ ≤ ε ^ 2 →
      v ∈ Metric.ball (0 : F) δ' := by
    intro p hp v hv
    have hp_cb : p ∈ Metric.closedBall x₀ r_m :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hp)
    have hlow := (hbounds p hp_cb v).1
    have hε2 : ε ^ 2 = m * (δ' / 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt hm.le]
    have hsq : ‖v‖ ^ 2 ≤ (δ' / 2) ^ 2 := by nlinarith
    have hnorm : ‖v‖ ≤ δ' / 2 := by nlinarith [norm_nonneg v]
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hgood_pq : ∀ᶠ pq : F × F in 𝓝 (x₀, x₀),
      pq ∈ ψ.target ∧
      pq.1 ∈ Metric.ball x₀ δ' ∧
      pq.2 ∈ Metric.ball x₀ δ' ∧
      (ψ.symm pq).2 ∈ Metric.ball (0 : F) δ' ∧
      ⟪G pq.1 (ψ.symm pq).2, (ψ.symm pq).2⟫ < (ε / 2) ^ 2 ∧
      ContDiffAt ℝ 1 ψ.symm pq := by
    have h5 : ∀ᶠ pq : F × F in 𝓝 (x₀, x₀), ⟪G pq.1 (ψ.symm pq).2, (ψ.symm pq).2⟫ < (ε / 2) ^ 2 := by
      have hc : ContinuousAt (fun pq : F × F => ⟪G pq.1 (ψ.symm pq).2, (ψ.symm pq).2⟫) (x₀, x₀) :=
        (((hG.continuousOn.continuousAt (hΩ.mem_nhds hx₀)).comp continuousAt_fst).clm_apply
          (continuousAt_snd.comp hψsymm_c1.continuousAt)).inner
          (continuousAt_snd.comp hψsymm_c1.continuousAt)
      exact hc.preimage_mem_nhds (by
        have hpos_r : (0 : ℝ) < (ε / 2) ^ 2 := by positivity
        have h0 : ⟪G x₀ (ψ.symm (x₀, x₀)).2, (ψ.symm (x₀, x₀)).2⟫ = 0 := by
          rw [hψsymm_zero]; simp
        exact Iio_mem_nhds (h0.symm ▸ hpos_r))
    have h4 : ∀ᶠ pq : F × F in 𝓝 (x₀, x₀), (ψ.symm pq).2 ∈ Metric.ball (0 : F) δ' := by
      have hc : ContinuousAt (fun pq : F × F => (ψ.symm pq).2) (x₀, x₀) :=
        continuousAt_snd.comp hψsymm_c1.continuousAt
      have hb : Metric.ball (0 : F) δ' ∈ 𝓝 (ψ.symm (x₀, x₀)).2 := by
        rw [hψsymm_zero]; exact Metric.ball_mem_nhds 0 hδ'
      exact hc.preimage_mem_nhds hb
    filter_upwards
      [ψ.open_target.mem_nhds hψ_target,
       continuousAt_fst.preimage_mem_nhds (Metric.ball_mem_nhds x₀ hδ'),
       continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds x₀ hδ'),
       h4,
       h5,
       hψsymm_c1.eventually (by simp)] with pq a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨r₀, hr₀, hr₀_prop⟩ := Metric.mem_nhds_iff.mp hgood_pq
  let r := min r₀ δ'
  have hr : 0 < r := by positivity
  have hψ_fst : ∀ p q, (p, q) ∈ ψ.target → (ψ.symm (p, q)).1 = p := by
    intro p q h
    have := congrArg Prod.fst (ψ.right_inv h)
    simpa [ψ, Ψ] using this
  have hright_inv_all : ∀ p q, (p, q) ∈ ψ.target → expMap (p, invMap p q) = q := by
    intro p q h
    have hr' := ψ.right_inv h
    have h1 := hψ_fst p q h
    have h2 : expMap (ψ.symm (p, q)) = q := congrArg Prod.snd hr'
    rwa [show ψ.symm (p, q) = (p, invMap p q) from Prod.ext h1 rfl] at h2
  have hleft_inv_all : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      invMap p (expMap (p, v)) = v := by
    intro p hp v hv
    have := congrArg Prod.snd (ψ.left_inv (hpv_prop p hp v hv).2.2.1)
    simpa [ψ, Ψ, invMap] using this
  have hopen_V_aux : ∀ p ∈ Metric.ball x₀ r,
      expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}) =
        {q : F | (p, q) ∈ ψ.target ∧ ⟪G p (invMap p q), invMap p q⟫ < ε ^ 2} := by
    intro p hp
    have hp' : p ∈ Metric.ball x₀ δ' := Metric.ball_subset_ball (min_le_right _ _) hp
    have hpδ : p ∈ Metric.ball x₀ δ := Metric.ball_subset_ball (min_le_left _ _) hp'
    ext q
    constructor
    · rintro ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩
      simp only [mem_singleton_iff] at hp_eq
      subst hp_eq
      have hvδ : v ∈ Metric.ball (0 : F) δ :=
        Metric.ball_subset_ball (min_le_left _ _) (hball_sub_δ' p' hp' v hv.le)
      refine ⟨ψ.map_source (hpv_prop p' hpδ v hvδ).2.2.1, ?_⟩
      rwa [hleft_inv_all p' hpδ v hvδ]
    · rintro ⟨ht, hlt⟩
      exact ⟨(p, invMap p q), ⟨rfl, hlt⟩, hright_inv_all p q ht⟩
  refine ⟨{
    δ := δ
    ε := ε
    r := r
    hδ := hδ
    hε := hε
    hr := hr
    hr_le_δ := (min_le_right _ _).trans (min_le_left _ _)
    geod := geod
    vel := vel
    expMap := expMap
    invMap := invMap
    hgeod_mem := hgeod_mem
    hgeod_eq := hgeod_eq
    hvel_eq := hvel_eq
    hgeod_zero := hgeod_zero
    hscale := hscale
    hexp_eq := fun _ _ => rfl
    hexp_c1 := hexp_c1
    hball_sub_δ := fun p hp v hv =>
      Metric.ball_subset_ball (min_le_left _ _)
        (hball_sub_δ' p (Metric.ball_subset_ball (min_le_right _ _) hp) v hv)
    hspeed := hspeed
    hleft_inv := hleft_inv_all
    hright_inv := fun p hp q hq => by
      rw [hopen_V_aux p hp] at hq
      exact hright_inv_all p q hq.1
    hinv_lt := fun p hp q hq => by
      rw [hopen_V_aux p hp] at hq
      exact hq.2
    hopen_V := fun p hp => by
      rw [hopen_V_aux p hp]
      refine isOpen_iff_mem_nhds.mpr fun q ⟨ht, hlt⟩ => ?_
      have hc_pair : ContinuousAt (fun q' : F => (p, q')) q := continuousAt_const.prodMk continuousAt_id
      have hcs : ContinuousAt (fun q' : F => invMap p q') q :=
        continuousAt_snd.comp ((ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds ht)).comp hc_pair)
      have hcg : ContinuousAt (fun q' : F => ⟪G p (invMap p q'), invMap p q'⟫) q :=
        (continuousAt_const.clm_apply hcs).inner hcs
      filter_upwards [hc_pair.preimage_mem_nhds (ψ.open_target.mem_nhds ht),
        hcg.preimage_mem_nhds (Iio_mem_nhds hlt)] with q' a1 a2
      exact ⟨a1, a2⟩
    hinv_c1_V := fun p hp q hq => by
      rw [hopen_V_aux p hp] at hq
      have hp' : p ∈ Metric.ball x₀ δ' := Metric.ball_subset_ball (min_le_right _ _) hp
      have hpδ : p ∈ Metric.ball x₀ δ := Metric.ball_subset_ball (min_le_left _ _) hp'
      have hvδ : invMap p q ∈ Metric.ball (0 : F) δ :=
        Metric.ball_subset_ball (min_le_left _ _) (hball_sub_δ' p hp' (invMap p q) hq.2.le)
      have hc1_symm : ContDiffAt ℝ 1 ψ.symm (p, q) := by
        have heq : Ψ (p, invMap p q) = (p, q) := by simp [Ψ, hright_inv_all p q hq.1]
        rw [← heq]
        exact (hpv_prop p hpδ (invMap p q) hvδ).2.2.2.2.2
      exact contDiffAt_snd.comp q (hc1_symm.comp q (contDiffAt_const.prodMk contDiffAt_id))
    hr_sub_V := fun p hp q hq => by
      have hpq : (p, q) ∈ Metric.ball (x₀, x₀) r₀ := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_left _ _))
          (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))
      have hpr := hr₀_prop hpq
      refine ⟨?_, hpr.2.2.2.2.1⟩
      rw [hopen_V_aux p hp]
      exact ⟨hpr.1, hpr.2.2.2.2.1.trans (by nlinarith)⟩
    hgauss := hgauss
    hDf_inj := hDf_inj
  }⟩

end LocalMetric

/-! ### Section 3: Gauss's lemma curve inequality and rigidity -/

section CurveGauss

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def gNorm (G : F → F →L[ℝ] F) (x v : F) : ℝ := √⟪G x v, v⟫

omit [FiniteDimensional ℝ F] in
lemma gNorm_nonneg (G : F → F →L[ℝ] F) (x v : F) : 0 ≤ gNorm G x v := Real.sqrt_nonneg _

omit [FiniteDimensional ℝ F] in
lemma gNorm_pos {G : F → F →L[ℝ] F} {x v : F} (hpos : 0 < ⟪G x v, v⟫) : 0 < gNorm G x v :=
  Real.sqrt_pos.mpr hpos

omit [FiniteDimensional ℝ F] in
lemma gNorm_sq {G : F → F →L[ℝ] F} {x v : F} (hnn : 0 ≤ ⟪G x v, v⟫) :
    gNorm G x v ^ 2 = ⟪G x v, v⟫ :=
  Real.sq_sqrt hnn

omit [FiniteDimensional ℝ F] in
lemma gNorm_smul {G : F → F →L[ℝ] F} {x v : F} {c : ℝ} :
    gNorm G x (c • v) = |c| * gNorm G x v := by
  unfold gNorm
  have heq : ⟪G x (c • v), c • v⟫ = c ^ 2 * ⟪G x v, v⟫ := by
    simp [map_smul, inner_smul_left, inner_smul_right, sq, mul_assoc]
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

omit [FiniteDimensional ℝ F] in
lemma gNorm_zero (G : F → F →L[ℝ] F) (x : F) : gNorm G x 0 = 0 := by
  simp [gNorm]

omit [FiniteDimensional ℝ F] in
lemma gNorm_nonneg_of_pos {G : F → F →L[ℝ] F} {x : F}
    (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) (v : F) : 0 ≤ ⟪G x v, v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hpos v hv).le

omit [FiniteDimensional ℝ F] in
lemma gNorm_eq_zero_iff {G : F → F →L[ℝ] F} {x : F}
    (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) (v : F) :
    gNorm G x v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (gNorm_pos (hpos v hne)).ne' h
  · rintro rfl; exact gNorm_zero G x

lemma curve_gauss_pointwise {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    (data : LocalExpData Ω G x₀)
    {p : F} (hp : p ∈ Metric.ball x₀ data.r)
    {σ : ℝ → F} {σ' : F} {s : Set ℝ} {t : ℝ}
    (hσd : HasDerivWithinAt σ σ' s t)
    (hσV : σ t ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2}))
    (hσ_ne : σ t ≠ p) :
    let ξ := fun τ => data.invMap p (σ τ)
    let ρ := fun τ => gNorm G p (ξ τ)
    let u := fun τ => (ρ τ)⁻¹ • ξ τ
    ∃ (ρ' : ℝ) (u' : F),
      HasDerivWithinAt ρ ρ' s t ∧
      HasDerivWithinAt u u' s t ∧
      ρ' ≤ gNorm G (σ t) σ' ∧
      (ρ' = gNorm G (σ t) σ' → u' = 0) := by
  intro ξ ρ u
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hpΩ : p ∈ Ω := by
    have := data.hgeod_mem p hpδ 0 (Metric.mem_ball_self data.hδ) 0
    rwa [data.hgeod_zero p hpδ 0] at this
  have hξ_lt : ⟪G p (ξ t), ξ t⟫ < data.ε ^ 2 := data.hinv_lt p hp (σ t) hσV
  have hξ_δ : ξ t ∈ Metric.ball (0 : F) data.δ := data.hball_sub_δ p hp (ξ t) hξ_lt.le
  have hexp_ξ : data.expMap (p, ξ t) = σ t := data.hright_inv p hp (σ t) hσV
  have hσΩ : σ t ∈ Ω := by
    have := data.hgeod_mem p hpδ (ξ t) hξ_δ 1
    rwa [← data.hexp_eq, hexp_ξ] at this
  have hξ_ne : ξ t ≠ 0 := by
    intro h0
    apply hσ_ne
    rw [← hexp_ξ, h0, data.hexp_eq, data.hgeod_zero p hpδ 1]
  have hρ_pos : 0 < ρ t := gNorm_pos (hpos p hpΩ (ξ t) hξ_ne)
  have hρ_ne : ρ t ≠ 0 := hρ_pos.ne'
  -- Differentiate ξ = invMap p ∘ σ
  have hinv_fd : HasFDerivAt (data.invMap p) (fderiv ℝ (data.invMap p) (σ t)) (σ t) :=
    ((data.hinv_c1_V p hp (σ t) hσV).differentiableAt one_ne_zero).hasFDerivAt
  let ξ' : F := fderiv ℝ (data.invMap p) (σ t) σ'
  have hξd : HasDerivWithinAt ξ ξ' s t := hinv_fd.comp_hasDerivWithinAt t hσd
  -- Chain rule: D(exp_p)(ξ t)(ξ') = σ'
  let D : F →L[ℝ] F := fderiv ℝ (fun v' => data.expMap (p, v')) (ξ t)
  have hD_ξ' : D ξ' = σ' := by
    have hexp_fd : HasFDerivAt (fun v' => data.expMap (p, v')) D (ξ t) :=
      ((data.hexp_c1 p hpδ (ξ t) hξ_δ).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp_id : (fun v' => data.invMap p (data.expMap (p, v'))) =ᶠ[𝓝 (ξ t)] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hξ_δ] with v' hv'
      exact data.hleft_inv p hpδ v' hv'
    have hcomp_id2 : (fun q => data.expMap (p, data.invMap p q)) =ᶠ[𝓝 (σ t)] id := by
      filter_upwards [(data.hopen_V p hp).mem_nhds hσV] with q hq
      exact data.hright_inv p hp q hq
    have hexp_fd' : HasFDerivAt (fun v' => data.expMap (p, v')) D (data.invMap p (σ t)) := hexp_fd
    have hcomp_fd2 : HasFDerivAt (fun q => data.expMap (p, data.invMap p q))
        (D ∘L fderiv ℝ (data.invMap p) (σ t)) (σ t) :=
      hexp_fd'.comp (σ t) hinv_fd
    have hright_id : D ∘L fderiv ℝ (data.invMap p) (σ t) = ContinuousLinearMap.id ℝ F :=
      (hcomp_fd2.congr_of_eventuallyEq hcomp_id2.symm).unique (hasFDerivAt_id (σ t))
    have := congrArg (fun L : F →L[ℝ] F => L σ') hright_id
    simpa [ξ'] using this
  -- Derivative of ρ² and ρ
  have hsq_d : HasDerivWithinAt (fun τ => ⟪G p (ξ τ), ξ τ⟫) (2 * ⟪G p (ξ t), ξ'⟫) s t := by
    have hGξ : HasDerivWithinAt (fun τ => G p (ξ τ)) (G p ξ') s t :=
      (G p).hasFDerivAt.comp_hasDerivWithinAt t hξd
    have h := hGξ.inner ℝ hξd
    have hval : ⟪G p (ξ t), ξ'⟫ + ⟪G p ξ', ξ t⟫ = 2 * ⟪G p (ξ t), ξ'⟫ := by
      rw [hsym p hpΩ ξ' (ξ t)]; ring
    rwa [hval] at h
  let ρ' : ℝ := (ρ t)⁻¹ * ⟪G p (ξ t), ξ'⟫
  have hρd : HasDerivWithinAt ρ ρ' s t := by
    have h := hsq_d.sqrt (hpos p hpΩ (ξ t) hξ_ne).ne'
    have hval : 2 * ⟪G p (ξ t), ξ'⟫ / (2 * √⟪G p (ξ t), ξ t⟫) = ρ' := by
      change 2 * ⟪G p (ξ t), ξ'⟫ / (2 * ρ t) = (ρ t)⁻¹ * ⟪G p (ξ t), ξ'⟫
      field_simp [hρ_ne]
    rwa [hval] at h
  -- Derivative of u = ρ⁻¹ • ξ
  have hinv_ρd : HasDerivWithinAt (fun τ => (ρ τ)⁻¹) (-(ρ t ^ 2)⁻¹ * ρ') s t := by
    have h := hρd.inv hρ_ne
    have hval : -ρ' / ρ t ^ 2 = -(ρ t ^ 2)⁻¹ * ρ' := by ring
    rwa [hval] at h
  let u' : F := (ρ t)⁻¹ • (ξ' - ρ' • u t)
  have hud : HasDerivWithinAt u u' s t := by
    have h := hinv_ρd.smul hξd
    have hval : (ρ t)⁻¹ • ξ' + (-(ρ t ^ 2)⁻¹ * ρ') • ξ t = u' := by
      simp only [u', u, smul_sub, smul_smul]
      have : (ρ t)⁻¹ * (ρ' * (ρ t)⁻¹) = (ρ t ^ 2)⁻¹ * ρ' := by field_simp [hρ_ne]
      rw [sub_eq_add_neg, ← neg_smul, neg_mul, this]
    rwa [hval] at h
  -- Orthogonality: ⟪G p (ξ t), u'⟫ = 0
  have horth : ⟪G p (ξ t), u'⟫ = 0 := by
    have hsq : ⟪G p (ξ t), ξ t⟫ = ρ t ^ 2 := (gNorm_sq (hpos p hpΩ (ξ t) hξ_ne).le).symm
    simp only [u', u, inner_smul_right, inner_sub_right, hsq, ρ']
    field_simp [hρ_ne]
    ring
  -- Gauss's lemma decomposition of σ'
  have hξ'_split : ξ' = ((ρ t)⁻¹ * ρ') • ξ t + (ρ t) • u' := by
    simp only [u', u, smul_sub, smul_smul]
    rw [show ρ t * ((ρ t)⁻¹ * (ρ' * (ρ t)⁻¹)) = (ρ t)⁻¹ * ρ' by field_simp [hρ_ne]]
    rw [show ρ t * (ρ t)⁻¹ = (1 : ℝ) by field_simp [hρ_ne], one_smul]
    abel
  have hσ'_split : σ' = ((ρ t)⁻¹ * ρ') • D (ξ t) + D ((ρ t) • u') := by
    rw [← hD_ξ', hξ'_split, map_add, map_smul]
  have hcross : ⟪G (σ t) (D (ξ t)), D ((ρ t) • u')⟫ = 0 := by
    have hg := data.hgauss p hpδ (ξ t) hξ_δ ((ρ t) • u')
    rw [hexp_ξ] at hg
    rw [hg, inner_smul_right, horth, mul_zero]
  have hrad_sq : ⟪G (σ t) (D (ξ t)), D (ξ t)⟫ = ρ t ^ 2 := by
    have hg := data.hgauss p hpδ (ξ t) hξ_δ (ξ t)
    rw [hexp_ξ] at hg
    rw [hg, gNorm_sq (hpos p hpΩ (ξ t) hξ_ne).le]
  have hpyth : ⟪G (σ t) σ', σ'⟫ = ρ' ^ 2 + ⟪G (σ t) (D ((ρ t) • u')), D ((ρ t) • u')⟫ := by
    rw [hσ'_split, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hsym (σ t) hσΩ (D ((ρ t) • u')) (D (ξ t)), hcross, hrad_sq]
    simp only [RCLike.conj_to_real]
    field_simp [hρ_ne]
    ring
  have htang_nn : 0 ≤ ⟪G (σ t) (D ((ρ t) • u')), D ((ρ t) • u')⟫ :=
    gNorm_nonneg_of_pos (hpos (σ t) hσΩ) _
  have hρ'_le : ρ' ≤ gNorm G (σ t) σ' := by
    have h1 : ρ' ^ 2 ≤ ⟪G (σ t) σ', σ'⟫ := by linarith
    calc ρ' ≤ |ρ'| := le_abs_self _
      _ = √(ρ' ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √⟪G (σ t) σ', σ'⟫ := Real.sqrt_le_sqrt h1
  refine ⟨ρ', u', hρd, hud, hρ'_le, fun heq => ?_⟩
  have hsq_eq : ⟪G (σ t) σ', σ'⟫ = ρ' ^ 2 := by
    have hnn := gNorm_nonneg_of_pos (hpos (σ t) hσΩ) σ'
    rw [← gNorm_sq hnn, ← heq]
  have htang_zero : ⟪G (σ t) (D ((ρ t) • u')), D ((ρ t) • u')⟫ = 0 := by linarith
  have hD_zero : D ((ρ t) • u') = 0 := by
    by_contra hne
    exact (hpos (σ t) hσΩ _ hne).ne' htang_zero
  have hru_zero : (ρ t) • u' = 0 :=
    data.hDf_inj p hpδ (ξ t) hξ_δ (by rwa [map_zero])
  exact (smul_eq_zero.mp hru_zero).resolve_left hρ_ne

omit [FiniteDimensional ℝ F] in
lemma continuousOn_speed {Ω : Set F} {G : F → F →L[ℝ] F} (hG : ContinuousOn G Ω)
    {a b : ℝ} {σ : ℝ → F} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hσΩ : ∀ t ∈ Icc a b, σ t ∈ Ω)
    (hab : a < b) :
    ContinuousOn (fun t => gNorm G (σ t) (derivWithin σ (Icc a b) t)) (Icc a b) := by
  have hd : ContinuousOn (derivWithin σ (Icc a b)) (Icc a b) :=
    (hσ.continuousOn_fderivWithin (uniqueDiffOn_Icc hab) le_rfl).clm_apply continuousOn_const
      |>.congr fun t ht => (fderivWithin_derivWithin (f := σ) (s := Icc a b) (x := t)).symm
  have hGc : ContinuousOn (fun t => G (σ t)) (Icc a b) := hG.comp hσ.continuousOn hσΩ
  exact Real.continuous_sqrt.comp_continuousOn ((hGc.clm_apply hd).inner hd)

lemma eq_zero_of_nonneg_continuousOn_integral_eq_zero {a b : ℝ} (hlt : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hnn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hint : ∫ t in a..b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hnn t ht) (Ne.symm hne)
  have hab : a ≤ b := hlt.le
  have hmem : ∀ᶠ s in 𝓝[Icc a b] t, f t / 2 < f s :=
    (hf t ht).preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self hpos))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  let l := max a (t - δ / 2)
  let r := min b (t + δ / 2)
  have hlr : l < r := by
    simp only [l, r, lt_min_iff, max_lt_iff]
    exact ⟨⟨hlt, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  have hsub : Icc l r ⊆ Icc a b := fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
  have hlow : ∀ s ∈ Icc l r, f t / 2 ≤ f s := by
    intro s hs
    apply le_of_lt
    apply hδ_sub
    refine ⟨?_, hsub hs⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1, le_max_right a (t - δ / 2)],
           by linarith [hs.2, min_le_right b (t + δ / 2)]⟩
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have h1 : ∫ s in l..r, f t / 2 ≤ ∫ s in l..r, f s :=
    intervalIntegral.integral_mono_on hlr.le intervalIntegrable_const
      (hfi.mono_set (by rw [uIcc_of_le hlr.le, uIcc_of_le hab]; exact hsub)) hlow
  have h2 : ∫ s in l..r, f s ≤ ∫ s in a..b, f s := by
    have ha_l : a ≤ l := le_max_left _ _
    have hr_b : r ≤ b := min_le_left _ _
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hfi.mono_set (by rw [uIcc_of_le ha_l, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl (hlr.le.trans hr_b)))
      (hfi.mono_set (by rw [uIcc_of_le hlr.le, uIcc_of_le hab]; exact hsub))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hfi.mono_set (by rw [uIcc_of_le (ha_l.trans hlr.le), uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hr_b))
      (hfi.mono_set (by rw [uIcc_of_le hr_b, uIcc_of_le hab]; exact Icc_subset_Icc (ha_l.trans hlr.le) le_rfl))
    have hnn1 : 0 ≤ ∫ s in a..l, f s :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun s hs => hnn s ⟨hs.1, hs.2.trans (hlr.le.trans (min_le_left _ _))⟩
    have hnn2 : 0 ≤ ∫ s in r..b, f s :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun s hs => hnn s ⟨((le_max_left _ _).trans hlr.le).trans hs.1, hs.2⟩
    linarith
  have hpos_int : 0 < ∫ s in l..r, f t / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith
  linarith

lemma curve_gauss_integral {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (hG : ContinuousOn G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    (data : LocalExpData Ω G x₀)
    {p : F} (hp : p ∈ Metric.ball x₀ data.r)
    {a b : ℝ} (hab : a ≤ b) {σ : ℝ → F}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b))
    (hσV : ∀ t ∈ Icc a b, σ t ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2}) ∧ σ t ≠ p) :
    let ξ := fun τ => data.invMap p (σ τ)
    let ρ := fun τ => gNorm G p (ξ τ)
    let u := fun τ => (ρ τ)⁻¹ • ξ τ
    ρ b - ρ a ≤ ∫ t in a..b, gNorm G (σ t) (derivWithin σ (Icc a b) t) ∧
    ((∫ t in a..b, gNorm G (σ t) (derivWithin σ (Icc a b) t)) = ρ b - ρ a → u b = u a) := by
  intro ξ ρ u
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hσΩ : ∀ t ∈ Icc a b, σ t ∈ Ω := by
    intro t ht
    have hvδ := data.hball_sub_δ p hp (ξ t) (data.hinv_lt p hp (σ t) (hσV t ht).1).le
    have := data.hgeod_mem p hpδ (ξ t) hvδ 1
    rwa [← data.hexp_eq, data.hright_inv p hp (σ t) (hσV t ht).1] at this
  have hpt : ∀ t ∈ Icc a b,
      HasDerivWithinAt ρ (derivWithin ρ (Icc a b) t) (Icc a b) t ∧
      HasDerivWithinAt u (derivWithin u (Icc a b) t) (Icc a b) t ∧
      derivWithin ρ (Icc a b) t ≤ gNorm G (σ t) (derivWithin σ (Icc a b) t) ∧
      (derivWithin ρ (Icc a b) t = gNorm G (σ t) (derivWithin σ (Icc a b) t) →
        derivWithin u (Icc a b) t = 0) := by
    intro t ht
    have hσd : HasDerivWithinAt σ (derivWithin σ (Icc a b) t) (Icc a b) t :=
      (hσ.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    obtain ⟨ρ', u', hρd, hud, hle, hrig⟩ :=
      curve_gauss_pointwise hpos hsym data hp hσd (hσV t ht).1 (hσV t ht).2
    have hρeq : derivWithin ρ (Icc a b) t = ρ' :=
      hρd.derivWithin (uniqueDiffOn_Icc hlt t ht)
    have hueq : derivWithin u (Icc a b) t = u' :=
      hud.derivWithin (uniqueDiffOn_Icc hlt t ht)
    rw [hρeq, hueq]
    exact ⟨hρeq.symm ▸ hρd, hueq.symm ▸ hud, hle, hrig⟩
  have hρ_cont : ContinuousOn (derivWithin ρ (Icc a b)) (Icc a b) := by
    have hξ_c1 : ContDiffOn ℝ 1 ξ (Icc a b) := fun t ht =>
      (data.hinv_c1_V p hp (σ t) (hσV t ht).1).contDiffWithinAt.comp t (hσ t ht)
        (fun _ _ => mem_univ _)
    have hρ_c1 : ContDiffOn ℝ 1 ρ (Icc a b) := by
      intro t ht
      have hξ_ne : ξ t ≠ 0 := by
        intro h0; apply (hσV t ht).2
        have hr := data.hright_inv p hp (σ t) (hσV t ht).1
        rw [show data.invMap p (σ t) = 0 from h0, data.hexp_eq, data.hgeod_zero p hpδ 1] at hr
        exact hr.symm
      have hpΩ : p ∈ Ω := by
        have := data.hgeod_mem p hpδ 0 (Metric.mem_ball_self data.hδ) 0
        rwa [data.hgeod_zero p hpδ 0] at this
      have hsq_c1 : ContDiffWithinAt ℝ 1 (fun τ => ⟪G p (ξ τ), ξ τ⟫) (Icc a b) t :=
        ((G p).contDiff.contDiffAt.comp_contDiffWithinAt t (hξ_c1 t ht)).inner ℝ (hξ_c1 t ht)
      exact (Real.contDiffAt_sqrt (hpos p hpΩ (ξ t) hξ_ne).ne').comp_contDiffWithinAt t hsq_c1
    exact (hρ_c1.continuousOn_fderivWithin (uniqueDiffOn_Icc hlt) le_rfl).clm_apply continuousOn_const
      |>.congr fun t ht => (fderivWithin_derivWithin (f := ρ) (s := Icc a b) (x := t)).symm
  have hsp_cont : ContinuousOn (fun t => gNorm G (σ t) (derivWithin σ (Icc a b) t)) (Icc a b) :=
    continuousOn_speed hG hσ hσΩ hlt
  have hftc : ∫ t in a..b, derivWithin ρ (Icc a b) t = ρ b - ρ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun t ht => (hpt t ht).1.continuousWithinAt)
      (fun t ht => by
        have hd := (hpt t ⟨ht.1.le, ht.2.le⟩).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        exact hd)
      (hρ_cont.intervalIntegrable_of_Icc hab)
  have hle_int : ρ b - ρ a ≤ ∫ t in a..b, gNorm G (σ t) (derivWithin σ (Icc a b) t) := by
    rw [← hftc]
    exact intervalIntegral.integral_mono_on hab
      (hρ_cont.intervalIntegrable_of_Icc hab)
      (hsp_cont.intervalIntegrable_of_Icc hab)
      fun t ht => (hpt t ht).2.2.1
  refine ⟨hle_int, fun heq => ?_⟩
  let diff : ℝ → ℝ := fun t => gNorm G (σ t) (derivWithin σ (Icc a b) t) - derivWithin ρ (Icc a b) t
  have hdiff_zero : ∀ t ∈ Icc a b, diff t = 0 :=
    eq_zero_of_nonneg_continuousOn_integral_eq_zero hlt (hsp_cont.sub hρ_cont)
      (fun t ht => sub_nonneg.mpr (hpt t ht).2.2.1)
      (by
        rw [intervalIntegral.integral_sub (hsp_cont.intervalIntegrable_of_Icc hab)
          (hρ_cont.intervalIntegrable_of_Icc hab), hftc, heq, sub_self])
  have hu_zero : ∀ t ∈ Icc a b, derivWithin u (Icc a b) t = 0 := fun t ht =>
    (hpt t ht).2.2.2 (sub_eq_zero.mp (hdiff_zero t ht)).symm
  exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (f := u)
    (fun t ht => (hpt t ht).2.1.differentiableWithinAt)
    (fun t ht => by
      apply ContinuousLinearMap.ext; intro s
      have h0 : fderivWithin ℝ u (Icc a b) t 1 = 0 := by
        rw [fderivWithin_derivWithin]
        exact hu_zero t ht
      have := congrArg (fun v => s • v) h0
      rw [← map_smul, smul_eq_mul, mul_one, smul_zero] at this
      exact this)
    (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)

lemma curve_gauss_from_center {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (hG : ContinuousOn G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    (data : LocalExpData Ω G x₀)
    {p : F} (hp : p ∈ Metric.ball x₀ data.r)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) {σ : ℝ → F}
    (hσ : ContDiffOn ℝ 1 σ (Icc 0 t₁))
    (hσ0 : σ 0 = p)
    (hσV : ∀ t ∈ Icc 0 t₁, σ t ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2})) :
    gNorm G p (data.invMap p (σ t₁)) ≤
      ∫ t in (0 : ℝ)..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hσΩ : ∀ t ∈ Icc 0 t₁, σ t ∈ Ω := by
    intro t ht
    have hvδ := data.hball_sub_δ p hp (data.invMap p (σ t)) (data.hinv_lt p hp (σ t) (hσV t ht)).le
    have := data.hgeod_mem p hpδ (data.invMap p (σ t)) hvδ 1
    rwa [← data.hexp_eq, data.hright_inv p hp (σ t) (hσV t ht)] at this
  have hinv_p : data.invMap p p = 0 := by
    have := data.hleft_inv p hpδ 0 (Metric.mem_ball_self data.hδ)
    rwa [data.hexp_eq, data.hgeod_zero p hpδ 1] at this
  rcases ht₁.eq_or_lt with rfl | hlt
  · simp [hσ0, hinv_p, gNorm_zero]
  have hsp_cont : ContinuousOn (fun t => gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t)) (Icc 0 t₁) :=
    continuousOn_speed hG hσ hσΩ hlt
  by_cases hend : σ t₁ = p
  · rw [hend, hinv_p, gNorm_zero]
    exact intervalIntegral.integral_nonneg ht₁ fun t _ => gNorm_nonneg _ _ _
  let S : Set ℝ := {t ∈ Icc 0 t₁ | σ t = p}
  have hS_ne : S.Nonempty := ⟨0, left_mem_Icc.mpr ht₁, hσ0⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ h => h.1.2⟩
  have hS_closed : IsClosed S :=
    hσ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := IsClosed.csSup_mem hS_closed hS_ne hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun h => hend (h ▸ ht₀_mem.2)
  have hne_after : ∀ t ∈ Ioc t₀ t₁, σ t ≠ p := fun t ht h =>
    (not_le_of_gt ht.1) (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, h⟩)
  let ρ : ℝ → ℝ := fun τ => gNorm G p (data.invMap p (σ τ))
  have hρ_bound : ∀ s ∈ Ioo t₀ t₁,
      ρ t₁ - ρ s ≤ ∫ t in (0 : ℝ)..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
    intro s hs
    have hs_in : Icc s t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc (ht₀_mem.1.1.trans hs.1.le) le_rfl
    have hgi := (curve_gauss_integral hG hpos hsym data hp hs.2.le
      (hσ.mono hs_in) (fun t ht => ⟨hσV t (hs_in ht), hne_after t ⟨hs.1.trans_le ht.1, ht.2⟩⟩)).1
    have hcongr : ∫ t in s..t₁, gNorm G (σ t) (derivWithin σ (Icc s t₁) t) =
        ∫ t in s..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
      refine intervalIntegral.integral_congr_ae (μ := volume) ?_
      filter_upwards [compl_mem_ae_iff.mpr (show (volume : Measure ℝ) ({t₁} : Set ℝ) = 0 by simp)]
        with t ht hmem
      rw [uIoc_of_le hs.2.le] at hmem
      have ht_lt : t < t₁ := lt_of_le_of_ne hmem.2 (by simpa using ht)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 ht_lt),
        derivWithin_of_mem_nhds (Icc_mem_nhds ((ht₀_mem.1.1.trans hs.1.le).trans_lt hmem.1) ht_lt)]
    rw [hcongr] at hgi
    have hfi : IntervalIntegrable (fun t => gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t)) volume 0 t₁ :=
      hsp_cont.intervalIntegrable_of_Icc ht₁
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hfi.mono_set (by rw [uIcc_of_le (ht₀_mem.1.1.trans hs.1.le), uIcc_of_le ht₁]; exact Icc_subset_Icc le_rfl hs.2.le))
      (hfi.mono_set (by rw [uIcc_of_le hs.2.le, uIcc_of_le ht₁]; exact hs_in))
    have hnn0 : 0 ≤ ∫ t in (0 : ℝ)..s, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) :=
      intervalIntegral.integral_nonneg (ht₀_mem.1.1.trans hs.1.le) fun t _ => gNorm_nonneg _ _ _
    linarith
  have hρ_tend : Tendsto (fun s => ρ t₁ - ρ s) (𝓝[>] t₀) (𝓝 (ρ t₁)) := by
    have hρc : ContinuousWithinAt ρ (Icc 0 t₁) t₀ := by
      have h1 : ContinuousWithinAt (fun τ => data.invMap p (σ τ)) (Icc 0 t₁) t₀ :=
        (data.hinv_c1_V p hp (σ t₀) (hσV t₀ ht₀_mem.1)).continuousAt.comp_continuousWithinAt
          (hσ.continuousOn t₀ ht₀_mem.1)
      exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        (((continuousAt_const.clm_apply continuousAt_id).inner continuousAt_id).comp_continuousWithinAt h1)
    have hρ_t0 : ρ t₀ = 0 := by simp [ρ, ht₀_mem.2, hinv_p, gNorm_zero]
    have hmem_Icc : Icc 0 t₁ ∈ 𝓝[>] t₀ := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
      exact ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩
    have ht_ρ : Tendsto ρ (𝓝[>] t₀) (𝓝 0) := by
      rw [← hρ_t0]
      exact hρc.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem_Icc)
    simpa [sub_zero] using tendsto_const_nhds.sub ht_ρ
  have hev : ∀ᶠ s in 𝓝[>] t₀,
      ρ t₁ - ρ s ≤ ∫ t in (0 : ℝ)..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
    exact hρ_bound s hs
  exact le_of_tendsto hρ_tend hev

end CurveGauss

end

end HeliumH2

/-! ### Section 4: Manifold pullback, exact local distance formula, and main theorem -/

section ManifoldH2

open Bundle Manifold Filter Set MeasureTheory HeliumH2
open scoped ContDiff Topology ENNReal RealInnerProductSpace

/-- Local normal-coordinate package on `chartAt (EuclideanSpace ℝ (Fin n)) z`. -/
structure ManifoldChartData
    (n : ℕ) (M : Type) [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
    (z : M) where
  G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
  hG_smooth : ContDiffOn ℝ 2 G (chartAt (EuclideanSpace ℝ (Fin n)) z).target
  hG_sym : ∀ x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) z).target,
    ∀ v w : EuclideanSpace ℝ (Fin n), ⟪G x v, w⟫ = ⟪G x w, v⟫
  hG_pos : ∀ x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) z).target,
    ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪G x v, v⟫
  data : LocalExpData (chartAt (EuclideanSpace ℝ (Fin n)) z).target G
    (chartAt (EuclideanSpace ℝ (Fin n)) z z)
  hlen_chart : ∀ {a b : ℝ}, a ≤ b → ∀ {γ : ℝ → M},
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 γ (Icc a b) →
    (∀ t ∈ Icc a b, γ t ∈ (chartAt (EuclideanSpace ℝ (Fin n)) z).source) →
    pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ a b =
      ENNReal.ofReal (∫ t in a..b,
        gNorm G (chartAt (EuclideanSpace ℝ (Fin n)) z (γ t))
          (derivWithin (chartAt (EuclideanSpace ℝ (Fin n)) z ∘ γ) (Icc a b) t))
  hed_of_U : ∀ p ∈ (chartAt (EuclideanSpace ℝ (Fin n)) z).source ∩
      chartAt (EuclideanSpace ℝ (Fin n)) z ⁻¹'
        Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) z z) data.r,
    ∀ q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) z).source ∩
      chartAt (EuclideanSpace ℝ (Fin n)) z ⁻¹'
        Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) z z) data.r,
      edist p q = ENNReal.ofReal (gNorm G (chartAt (EuclideanSpace ℝ (Fin n)) z p)
        (data.invMap (chartAt (EuclideanSpace ℝ (Fin n)) z p)
          (chartAt (EuclideanSpace ℝ (Fin n)) z q))) ∧
      edist p q < ENNReal.ofReal (data.ε / 2)
  hnonbranch :
    ∀ a ∈ (chartAt (EuclideanSpace ℝ (Fin n)) z).source ∩
        chartAt (EuclideanSpace ℝ (Fin n)) z ⁻¹'
          Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) z z) data.r,
      ∀ b ∈ (chartAt (EuclideanSpace ℝ (Fin n)) z).source ∩
        chartAt (EuclideanSpace ℝ (Fin n)) z ⁻¹'
          Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) z z) data.r,
      ∀ c ∈ (chartAt (EuclideanSpace ℝ (Fin n)) z).source ∩
        chartAt (EuclideanSpace ℝ (Fin n)) z ⁻¹'
          Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) z z) data.r,
      ∀ d ∈ (chartAt (EuclideanSpace ℝ (Fin n)) z).source ∩
        chartAt (EuclideanSpace ℝ (Fin n)) z ⁻¹'
          Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) z z) data.r,
      a ≠ b → edist b c = edist b d →
      edist a c = edist a b + edist b c →
      edist a d = edist a b + edist b d → c = d

lemma exists_manifoldChartData
    (n : ℕ) (M : Type) [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
    (z : M) :
    Nonempty (ManifoldChartData n M z) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := chartAt E z
  let x₀ : E := e z
  let Ω : Set E := e.target
  have hΩ : IsOpen Ω := e.open_target
  have hx₀ : x₀ ∈ Ω := e.map_source (mem_chart_source E z)
  have he_symm_md : ∀ x ∈ Ω, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x := fun x hx =>
    ((contMDiffOn_extChartAt_symm z).mdifferentiableOn one_ne_zero x
      (by simpa [extChartAt_target] using hx)).mdifferentiableAt
      (by simpa [extChartAt_target] using hΩ.mem_nhds hx)
  have he_md : ∀ y ∈ e.source, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e y := fun y hy =>
    (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (x := z) (y := y) hy)
  -- Express the pulled-back metric operator G(x) explicitly in the standard orthonormal basis!
  let basisV (i : Fin n) : E := EuclideanSpace.single i (1 : ℝ)
  let gEntry (i j : Fin n) (x : E) : ℝ :=
    ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x (basisV i),
     mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x (basisV j)⟫
  let G (x : E) : E →L[ℝ] E :=
    ∑ i : Fin n, ∑ j : Fin n, gEntry i j x • (innerSL ℝ (basisV i)).smulRight (basisV j)
  have hG_smooth : ContDiffOn ℝ 2 G Ω := by
    have hentry_smooth : ∀ i j : Fin n, ContDiffOn ℝ 2 (gEntry i j) Ω := by
      intro i j x hx
      have hsec_v : ∀ v : E,
          ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
            (fun x' : E => TotalSpace.mk' E (e.symm x')
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x' v)) x := by
        intro v
        have he_s : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) z).symm
            (extChartAt 𝓘(ℝ, E) z).target :=
          contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) z
        have htm : ContMDiffOn (𝓘(ℝ, E).tangent) (𝓘(ℝ, E).tangent) ∞
            (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z).symm (extChartAt 𝓘(ℝ, E) z).target)
            (π E (TangentSpace 𝓘(ℝ, E)) ⁻¹' (extChartAt 𝓘(ℝ, E) z).target) :=
          ContMDiffOn.contMDiffOn_tangentMapWithin he_s (by simp)
            (by simpa [extChartAt_target] using hΩ.uniqueMDiffOn)
        let constSec : (x' : E) → TangentSpace 𝓘(ℝ, E) x' := fun _ => v
        have hconst : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
            (fun x' : E => TotalSpace.mk' E x' (constSec x')) x := by
          rw [contMDiffAt_section]
          simp only [trivializationAt_model_space_apply, constSec]
          exact contMDiffAt_const
        have hmem_t : TotalSpace.mk' E x (constSec x) ∈
            π E (TangentSpace 𝓘(ℝ, E)) ⁻¹' (extChartAt 𝓘(ℝ, E) z).target :=
          by simpa [extChartAt_target] using hx
        have hopen_t : IsOpen (π E (TangentSpace 𝓘(ℝ, E) (M := E)) ⁻¹' (extChartAt 𝓘(ℝ, E) z).target) :=
          (by simpa [extChartAt_target] using hΩ : IsOpen (extChartAt 𝓘(ℝ, E) z).target).preimage
            (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) (M := E)))
        have htm_at := htm.contMDiffAt (hopen_t.mem_nhds hmem_t)
        have hcomp := htm_at.comp x hconst
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [hΩ.mem_nhds hx] with x' hx'
        simp only [Function.comp_apply, tangentMapWithin, constSec, TotalSpace.mk']
        have htarget : (extChartAt 𝓘(ℝ, E) z).target = Ω := by simp [Ω, e]
        have hsymm : (↑(extChartAt 𝓘(ℝ, E) z).symm : E → M) = e.symm := rfl
        rw [htarget, hsymm, mfderivWithin_of_isOpen hΩ hx']
      have hinner : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (gEntry i j) x :=
        (hsec_v (basisV i)).inner_bundle (hsec_v (basisV j))
      have h2_le : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) :=
        WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
      exact ((contMDiffAt_iff_contDiffAt.mp hinner).of_le h2_le).contDiffWithinAt
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact (hentry_smooth i j).smul contDiffOn_const
  have hG_inner : ∀ x ∈ Ω, ∀ v w : E,
      ⟪G x v, w⟫ = ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x w⟫ := by
    intro x hx v w
    have hbasis_exp : ∀ u : E, u = ∑ i : Fin n, ⟪u, basisV i⟫ • basisV i := fun u => by
      have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u
      exact h.symm.trans (Finset.sum_congr rfl fun i _ => by
        rw [EuclideanSpace.inner_single_right]
        simp [basisV, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply])
    have hlhs : ⟪G x v, w⟫ =
        ∑ i : Fin n, ∑ j : Fin n, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x := by
      have hG_app : G x v =
          ∑ i : Fin n, ∑ j : Fin n, (gEntry i j x * ⟪basisV i, v⟫) • basisV j := by
        change (∑ i : Fin n, ∑ j : Fin n, gEntry i j x • (innerSL ℝ (basisV i)).smulRight (basisV j)) v = _
        rw [sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
      rw [hG_app]
      calc ⟪∑ i : Fin n, ∑ j : Fin n, (gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫
          = ∑ i : Fin n, ⟪∑ j : Fin n, (gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫ :=
            sum_inner ..
        _ = ∑ i : Fin n, ∑ j : Fin n, ⟪(gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫ :=
            Finset.sum_congr rfl fun i _ => sum_inner ..
        _ = ∑ i : Fin n, ∑ j : Fin n, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [real_inner_smul_left, real_inner_comm (basisV i) v, real_inner_comm (basisV j) w]
              ring
    have hrhs : ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x w⟫ =
        ∑ i : Fin n, ∑ j : Fin n, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x := by
      let L : E →L[ℝ] TangentSpace 𝓘(ℝ, E) (e.symm x) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x
      have hL_sum : ∀ u : E, L u = ∑ i : Fin n, ⟪u, basisV i⟫ • L (basisV i) := fun u => by
        conv_lhs => rw [hbasis_exp u]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul L _ _
      change ⟪L v, L w⟫ = _
      rw [hL_sum v, hL_sum w]
      calc ⟪∑ i : Fin n, ⟪v, basisV i⟫ • L (basisV i), ∑ j : Fin n, ⟪w, basisV j⟫ • L (basisV j)⟫
          = ∑ i : Fin n, ⟪⟪v, basisV i⟫ • L (basisV i), ∑ j : Fin n, ⟪w, basisV j⟫ • L (basisV j)⟫ :=
            sum_inner ..
        _ = ∑ i : Fin n, ∑ j : Fin n, ⟪⟪v, basisV i⟫ • L (basisV i), ⟪w, basisV j⟫ • L (basisV j)⟫ :=
            Finset.sum_congr rfl fun i _ => inner_sum ..
        _ = ∑ i : Fin n, ∑ j : Fin n, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [real_inner_smul_left, real_inner_smul_right]
              change ⟪v, basisV i⟫ * (⟪w, basisV j⟫ * gEntry i j x) = _
              ring
    exact hlhs.trans hrhs.symm
  have hG_sym : ∀ x ∈ Ω, ∀ v w : E, ⟪G x v, w⟫ = ⟪G x w, v⟫ := by
    intro x hx v w
    rw [hG_inner x hx v w, hG_inner x hx w v, real_inner_comm]
  have hG_pos : ∀ x ∈ Ω, ∀ v : E, v ≠ 0 → 0 < ⟪G x v, v⟫ := by
    intro x hx v hv
    rw [hG_inner x hx v v]
    refine real_inner_self_pos.mpr fun h0 => hv ?_
    have hy : e.symm x ∈ e.source := e.map_target hx
    have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm x)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
      have h1 := mfderiv_comp x (he_md (e.symm x) hy) (he_symm_md x hx)
      have hid : (e ∘ e.symm) =ᶠ[𝓝 x] id := by
        filter_upwards [hΩ.mem_nhds hx] with x' hx'; exact e.right_inv hx'
      rw [← h1, hid.mfderiv_eq, mfderiv_id]
    have hvv := congrArg (fun L => L v) hcomp
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x v) = v at hvv
    rw [h0, map_zero] at hvv
    exact hvv.symm
  -- Norm of a tangent vector equals gNorm of its chart image
  have hnorm_chart : ∀ y ∈ e.source, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      ‖v‖ = gNorm G (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v : E) := by
    intro y hy v
    have hx : e y ∈ Ω := e.map_source hy
    have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) y) := by
      have h1 := mfderiv_comp y (he_symm_md (e y) hx) (he_md y hy)
      have hid : (e.symm ∘ e) =ᶠ[𝓝 y] id := by
        filter_upwards [e.open_source.mem_nhds hy] with y' hy'; exact e.left_inv hy'
      rw [← h1, hid.mfderiv_eq, mfderiv_id]
    have hrec : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v) = v :=
      congrArg (fun L => L v) hcomp
    unfold gNorm
    change ‖v‖ = √⟪G (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v⟫
    rw [hG_inner (e y) hx (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v),
      hrec, norm_eq_sqrt_real_inner]
    have hinner_eq : ∀ (y₁ : M) (_ : y₁ = y) (w : E),
        @inner ℝ (TangentSpace 𝓘(ℝ, E) y) _ w w = @inner ℝ (TangentSpace 𝓘(ℝ, E) y₁) _ w w := by
      rintro y₁ rfl w; rfl
    congr 1
    exact hinner_eq (e.symm (e y)) (e.left_inv hy) v
  -- Length of a C¹ curve staying in e.source equals the chart integral
  have hlen_chart : ∀ {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M},
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b) → (∀ t ∈ Icc a b, γ t ∈ e.source) →
      pathELength 𝓘(ℝ, E) γ a b =
        ENNReal.ofReal (∫ t in a..b, gNorm G (e (γ t)) (derivWithin (e ∘ γ) (Icc a b) t)) := by
    intro a b hab γ hγ hγs
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    have hη_c1 : ContDiffOn ℝ 1 (e ∘ γ) (Icc a b) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ hγs
    have hsp_cont : ContinuousOn (fun t => gNorm G (e (γ t)) (derivWithin (e ∘ γ) (Icc a b) t)) (Icc a b) :=
      continuousOn_speed hG_smooth.continuousOn hη_c1 (fun t ht => e.map_source (hγs t ht)) hlt
    rw [pathELength_eq_lintegral_mfderivWithin_Icc,
      intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hsp_cont.integrableOn_Icc) (ae_of_all _ fun _ => gNorm_nonneg _ _ _)]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hcomp := mfderivWithin_comp t (he_md (γ t) (hγs t ht)).mdifferentiableWithinAt
      (hγ.mdifferentiableOn one_ne_zero t ht) hγs
      (by rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]; exact uniqueDiffOn_Icc hlt t ht)
    have h1 := congrArg (fun L => L 1) hcomp
    have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) =
        derivWithin (e ∘ γ) (Icc a b) t := by
      have hcomp2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ γ) (Icc a b) t 1 =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) := by
        have hc := mfderiv_comp_mfderivWithin t (he_md (γ t) (hγs t ht))
          (hγ.mdifferentiableOn one_ne_zero t ht)
          (by rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]; exact uniqueDiffOn_Icc hlt t ht)
        exact congrArg (fun L => L 1) hc
      have hcomp2' : (fderivWithin ℝ (e ∘ γ) (Icc a b) t) 1 =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) := by
        rw [show (fderivWithin ℝ (e ∘ γ) (Icc a b) t) 1 =
          mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ γ) (Icc a b) t 1 by
            simp [mfderivWithin_eq_fderivWithin]; rfl]
        exact hcomp2
      rw [← hcomp2']
      exact (fderivWithin_derivWithin (f := e ∘ γ) (s := Icc a b) (x := t)).symm
    have hnorm := hnorm_chart (γ t) (hγs t ht) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1)
    rw [hd] at hnorm
    rw [← ofReal_norm, hnorm]
  -- Build local exponential map on Ω = e.target around x₀ = e z
  obtain ⟨data⟩ := exists_localExpData hΩ hG_smooth hG_pos hG_sym hx₀
  let Vp (p : E) : Set E := data.expMap '' (({p} : Set E) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2})
  let Kp (p : E) (L : ℝ) : Set E := data.expMap '' (({p} : Set E) ×ˢ {v | ⟪G p v, v⟫ ≤ L ^ 2})
  have hVp_sub_Ω : ∀ p ∈ Metric.ball x₀ data.r, Vp p ⊆ Ω := by
    intro p hp q hq
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    have hvδ := data.hball_sub_δ p hp (data.invMap p q) (data.hinv_lt p hp q hq).le
    have := data.hgeod_mem p hpδ (data.invMap p q) hvδ 1
    rwa [← data.hexp_eq, data.hright_inv p hp q hq] at this
  have hKp_sub_Ω : ∀ p ∈ Metric.ball x₀ data.r, ∀ L, 0 ≤ L → L ≤ data.ε → Kp p L ⊆ Ω := by
    intro p hp L hL0 hLε
    rintro q ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩
    simp only [mem_singleton_iff] at hp_eq
    subst hp_eq
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    have hvδ := data.hball_sub_δ p' hp v (hv.trans (by nlinarith))
    have := data.hgeod_mem p' hpδ v hvδ 1
    rwa [← data.hexp_eq] at this
  have hKp_compact : ∀ p ∈ Metric.ball x₀ data.r, ∀ L, 0 ≤ L → L < data.ε →
      IsCompact (e.symm '' Kp p L) := by
    intro p hp L hL0 hLε
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    let B : Set E := {v : E | ⟪G p v, v⟫ ≤ L ^ 2}
    have hB_closed : IsClosed B := isClosed_le
      ((continuous_const.clm_apply continuous_id).inner continuous_id) continuous_const
    have hB_sub : B ⊆ Metric.ball (0 : E) data.δ :=
      fun v hv => data.hball_sub_δ p hp v (hv.trans (by nlinarith))
    have hB_compact : IsCompact B :=
      (isCompact_closedBall (0 : E) data.δ).of_isClosed_subset hB_closed
        (hB_sub.trans Metric.ball_subset_closedBall)
    have hcont_exp : ContinuousOn (fun v => data.expMap (p, v)) B :=
      fun v hv => (data.hexp_c1 p hpδ v (hB_sub hv)).continuousAt.continuousWithinAt
    have hK_eq : Kp p L = (fun v => data.expMap (p, v)) '' B := by
      ext q; constructor
      · rintro ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩; simp at hp_eq; subst hp_eq; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨(p, v), ⟨rfl, hv⟩, rfl⟩
    have hK_compact : IsCompact (Kp p L) := hK_eq ▸ hB_compact.image_of_continuousOn hcont_exp
    have hsym_cont : ContinuousOn e.symm (Kp p L) :=
      e.continuousOn_symm.mono (hKp_sub_Ω p hp L hL0 hLε.le)
    exact hK_compact.image_of_continuousOn hsym_cont
  -- Radial geodesic upper bounds on distance
  have hrad_dist : ∀ p ∈ Metric.ball x₀ data.r, ∀ v : E, ⟪G p v, v⟫ < data.ε ^ 2 →
      ∀ t ∈ Icc (0 : ℝ) 1,
        edist (e.symm p) (e.symm (data.geod (p, v) (projUI t))) ≤ ENNReal.ofReal (t * gNorm G p v) ∧
        edist (e.symm (data.geod (p, v) (projUI t))) (e.symm (data.expMap (p, v))) ≤
          ENNReal.ofReal ((1 - t) * gNorm G p v) := by
    intro p hp v hv t ht
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    have hvδ := data.hball_sub_δ p hp v hv.le
    let γe : ℝ → E := fun s => p + intFun (data.vel (p, v)) s
    have hγe_eq : ∀ s ∈ Icc (0 : ℝ) 1, γe s = data.geod (p, v) (projUI s) := by
      intro s hs
      have := data.hgeod_eq p hpδ v hvδ (projUI s)
      rw [projUI_of_mem hs] at this
      exact this.symm
    have hγe_c1 : ContDiffOn ℝ 1 γe (Icc 0 1) :=
      (contDiff_one_iff_deriv.mpr
        ⟨fun s => ((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).differentiableAt,
         ((data.vel (p, v)).continuous.comp continuous_projUI).congr fun s =>
           ((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).deriv.symm⟩).contDiffOn
    have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e.symm ∘ γe) (Icc 0 1) := by
      refine (contMDiffOn_extChartAt_symm z).comp ?_ fun s hs => ?_
      · rwa [contMDiffOn_iff_contDiffOn]
      · change γe s ∈ (extChartAt 𝓘(ℝ, E) z).target
        rw [hγe_eq s hs]
        simpa [extChartAt_target] using data.hgeod_mem p hpδ v hvδ (projUI s)
    have hγ_speed : ∀ s ∈ Icc (0 : ℝ) 1,
        gNorm G (e ((e.symm ∘ γe) s)) (derivWithin (e ∘ (e.symm ∘ γe)) (Icc 0 1) s) =
          gNorm G p v := by
      intro s hs
      have hmem : γe s ∈ Ω := by rw [hγe_eq s hs]; exact data.hgeod_mem p hpδ v hvδ (projUI s)
      have heq_on : EqOn (e ∘ (e.symm ∘ γe)) γe (Icc 0 1) := fun r hr =>
        e.right_inv (by rw [hγe_eq r hr]; exact data.hgeod_mem p hpδ v hvδ (projUI r))
      rw [Function.comp_apply, e.right_inv hmem,
        derivWithin_congr heq_on (heq_on hs),
        (((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc zero_lt_one s hs),
        hγe_eq s hs]
      unfold gNorm
      rw [data.hspeed p hpδ v hvδ (projUI s)]
    have hlen_sub : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
        pathELength 𝓘(ℝ, E) (e.symm ∘ γe) a b = ENNReal.ofReal ((b - a) * gNorm G p v) := by
      intro a b ha hab hb
      have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
      rw [hlen_chart hab (hγ_c1.mono hsub) (fun s hs =>
        e.map_target (by rw [hγe_eq s (hsub hs)]; exact data.hgeod_mem p hpδ v hvδ (projUI s)))]
      congr 1
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      have hc : ∫ s in a..b, gNorm G (e ((e.symm ∘ γe) s)) (derivWithin (e ∘ (e.symm ∘ γe)) (Icc a b) s) =
          ∫ s in a..b, gNorm G p v := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (show volume ({b} : Set ℝ) = 0 by simp)] with s hs hmem
        rw [uIoc_of_le hlt.le] at hmem
        have hs_lt : s < b := lt_of_le_of_ne hmem.2 (by simpa using hs)
        have h1 : derivWithin (e ∘ (e.symm ∘ γe)) (Icc a b) s =
            derivWithin (e ∘ (e.symm ∘ γe)) (Icc 0 1) s := by
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hs_lt),
            derivWithin_of_mem_nhds (Icc_mem_nhds (ha.trans_lt hmem.1) (hs_lt.trans_le hb))]
        rw [h1, hγ_speed s ⟨ha.trans hmem.1.le, hs_lt.le.trans hb⟩]
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
    have h0_eq : (e.symm ∘ γe) 0 = e.symm p := by
      change e.symm (p + intFun (data.vel (p, v)) 0) = e.symm p
      simp [intFun]
    have ht_eq : (e.symm ∘ γe) t = e.symm (data.geod (p, v) (projUI t)) := by
      change e.symm (γe t) = _; rw [hγe_eq t ht]
    have h1_eq : (e.symm ∘ γe) 1 = e.symm (data.expMap (p, v)) := by
      change e.symm (γe 1) = _
      rw [hγe_eq 1 (right_mem_Icc.mpr zero_le_one), data.hexp_eq]
      congr 2
      exact Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
    constructor
    · rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      calc riemannianEDist 𝓘(ℝ, E) (e.symm p) (e.symm (data.geod (p, v) (projUI t)))
          ≤ pathELength 𝓘(ℝ, E) (e.symm ∘ γe) 0 t :=
            riemannianEDist_le_pathELength (hγ_c1.mono (Icc_subset_Icc le_rfl ht.2)) h0_eq ht_eq ht.1
        _ = ENNReal.ofReal (t * gNorm G p v) := by simpa [sub_zero] using hlen_sub 0 t le_rfl ht.1 ht.2
    · rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      calc riemannianEDist 𝓘(ℝ, E) (e.symm (data.geod (p, v) (projUI t))) (e.symm (data.expMap (p, v)))
          ≤ pathELength 𝓘(ℝ, E) (e.symm ∘ γe) t 1 :=
            riemannianEDist_le_pathELength (hγ_c1.mono (Icc_subset_Icc ht.1 le_rfl)) ht_eq h1_eq ht.2
        _ = ENNReal.ofReal ((1 - t) * gNorm G p v) := hlen_sub t 1 ht.1 ht.2 le_rfl
  -- Exact local distance characterization
  let U : Set M := e.source ∩ e ⁻¹' Metric.ball x₀ data.r
  have hU_mem : U ∈ 𝓝 z :=
    inter_mem (e.open_source.mem_nhds (mem_chart_source E z))
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds (mem_chart_source E z))).preimage_mem_nhds
        (Metric.ball_mem_nhds x₀ data.hr))
  have hescape : ∀ {p : M} (hp : p ∈ U) {L : ℝ} (hL : 0 < L) (hLε : L < data.ε)
      {γ : ℝ → M}, γ 0 = p → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ →
      pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal L →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source ∩ e ⁻¹' Kp (e p) L) ∧
      gNorm G (e p) (data.invMap (e p) (e (γ 1))) < L := by
    intro p hp L hL hLε γ hγ0 hγ hlen
    have hp_r : e p ∈ Metric.ball x₀ data.r := hp.2
    have hpδ : e p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp_r
    have hpΩ : e p ∈ Ω := e.map_source hp.1
    have hK_eq : e.source ∩ e ⁻¹' Kp (e p) L = e.symm '' Kp (e p) L := by
      ext y; constructor
      · rintro ⟨hy, hK⟩; exact ⟨e y, hK, e.left_inv hy⟩
      · rintro ⟨x, hK, rfl⟩
        have hxΩ := hKp_sub_Ω (e p) hp_r L hL.le hLε.le hK
        exact ⟨e.map_target hxΩ, by simpa [e.right_inv hxΩ] using hK⟩
    have hK_closed : IsClosed (e.source ∩ e ⁻¹' Kp (e p) L) :=
      hK_eq ▸ (hKp_compact (e p) hp_r L hL.le hLε).isClosed
    have hK_sub_V : Kp (e p) L ⊆ Vp (e p) := by
      rintro q ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩
      have hsq_lt : L ^ 2 < data.ε ^ 2 := pow_lt_pow_left₀ hLε hL.le two_ne_zero
      exact ⟨(p', v), ⟨hp_eq, hv.trans_lt hsq_lt⟩, rfl⟩
    have h0_mem : (0 : ℝ) ∈ γ ⁻¹' (e.source ∩ e ⁻¹' Kp (e p) L) := by
      rw [mem_preimage, hγ0]
      refine ⟨hp.1, ⟨(e p, 0), ⟨rfl, by simp; positivity⟩, ?_⟩⟩
      rw [data.hexp_eq, data.hgeod_zero (e p) hpδ 1]
    have hA_closed : IsClosed (γ ⁻¹' (e.source ∩ e ⁻¹' Kp (e p) L) ∩ Icc 0 1) :=
      (hK_closed.preimage hγ.continuous).inter isClosed_Icc
    have hall : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' (e.source ∩ e ⁻¹' Kp (e p) L) := by
      refine hA_closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0_mem ?_
      rintro t₁ ⟨ht₁0, ht₁1⟩ ht₁_mem
      have hγs : ∀ t ∈ Icc 0 t₁, γ t ∈ e.source := fun t ht => (ht₁_mem ht).1
      have hσ_c1 : ContDiffOn ℝ 1 (e ∘ γ) (Icc 0 t₁) := by
        rw [← contMDiffOn_iff_contDiffOn]
        exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ.contMDiffOn hγs
      have hdist_lt : gNorm G (e p) (data.invMap (e p) (e (γ t₁))) < L := by
        have hgi := curve_gauss_from_center hG_smooth.continuousOn hG_pos hG_sym data hp_r ht₁0
          hσ_c1 (congrArg e hγ0) (fun t ht => hK_sub_V (ht₁_mem ht).2)
        have hlen_t1 := hlen_chart ht₁0 hγ.contMDiffOn hγs
        have hle1 : pathELength 𝓘(ℝ, E) γ 0 t₁ < ENNReal.ofReal L :=
          (pathELength_mono le_rfl ht₁1.le).trans_lt hlen
        rw [hlen_t1] at hle1
        have hreal : ∫ t in (0 : ℝ)..t₁, gNorm G (e (γ t)) (derivWithin (e ∘ γ) (Icc 0 t₁) t) < L :=
          (ENNReal.ofReal_lt_ofReal_iff hL).mp hle1
        exact hgi.trans_lt hreal
      have hin_open : γ t₁ ∈ e.source ∩ e ⁻¹' Vp (e p) :=
        ⟨(ht₁_mem (right_mem_Icc.mpr ht₁0)).1, hK_sub_V (ht₁_mem (right_mem_Icc.mpr ht₁0)).2⟩
      have hlt_sq : ⟪G (e p) (data.invMap (e p) (e (γ t₁))), data.invMap (e p) (e (γ t₁))⟫ < L ^ 2 := by
        rw [← gNorm_sq (gNorm_nonneg_of_pos (hG_pos (e p) hpΩ) _)]
        exact pow_lt_pow_left₀ hdist_lt (gNorm_nonneg _ _ _) two_ne_zero
      let W : Set M := e.source ∩ e ⁻¹' (Vp (e p) ∩ {q | ⟪G (e p) (data.invMap (e p) q), data.invMap (e p) q⟫ < L ^ 2})
      have hW_open : IsOpen W := by
        refine e.continuousOn.isOpen_inter_preimage e.open_source ?_
        refine isOpen_iff_mem_nhds.mpr fun q ⟨hqV, hqL⟩ => ?_
        have hcs := (data.hinv_c1_V (e p) hp_r q hqV).continuousAt
        have hcg : ContinuousAt
            (fun q' => ⟪G (e p) (data.invMap (e p) q'), data.invMap (e p) q'⟫) q :=
          ((continuousAt_const (y := G (e p))).clm_apply hcs).inner hcs
        exact inter_mem ((data.hopen_V (e p) hp_r).mem_nhds hqV) (hcg.preimage_mem_nhds (Iio_mem_nhds hqL))
      have hW_sub : W ⊆ e.source ∩ e ⁻¹' Kp (e p) L := fun y ⟨hy, hqV, hqL⟩ =>
        ⟨hy, ⟨(e p, data.invMap (e p) (e y)), ⟨rfl, by
          change ⟪G (e p) (data.invMap (e p) (e y)), data.invMap (e p) (e y)⟫ ≤ L ^ 2
          exact le_of_lt hqL⟩, data.hright_inv (e p) hp_r (e y) hqV⟩⟩
      exact hγ.continuous.continuousWithinAt
        (mem_of_superset (hW_open.mem_nhds ⟨hin_open.1, hin_open.2, hlt_sq⟩) hW_sub)
    refine ⟨hall, ?_⟩
    have hγs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source := fun t ht => (hall ht).1
    have hσ_c1 : ContDiffOn ℝ 1 (e ∘ γ) (Icc 0 1) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ.contMDiffOn hγs
    have hgi := curve_gauss_from_center hG_smooth.continuousOn hG_pos hG_sym data hp_r zero_le_one
      hσ_c1 (congrArg e hγ0) (fun t ht => hK_sub_V (hall ht).2)
    rw [hlen_chart zero_le_one hγ.contMDiffOn hγs] at hlen
    exact hgi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL).mp hlen)
  have hed_of_lt : ∀ p ∈ U, ∀ y : M, edist p y < ENNReal.ofReal data.ε →
      y ∈ e.source ∧ e y ∈ Vp (e p) ∧ edist p y = ENNReal.ofReal (gNorm G (e p) (data.invMap (e p) (e y))) := by
    intro p hp y hlt
    have hlt_r : riemannianEDist 𝓘(ℝ, E) p y < ENNReal.ofReal data.ε := by
      rwa [← IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    obtain ⟨L_e, hLe_gt, hLe_lt⟩ := exists_between hlt_r
    let L := L_e.toReal
    have hL_pos : 0 < L := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hLe_gt))
      (ne_top_of_lt hLe_lt)
    have hL_lt : L < data.ε := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hLe_lt
      rwa [ENNReal.toReal_ofReal data.hε.le] at this
    have hLe_eq : ENNReal.ofReal L = L_e := ENNReal.ofReal_toReal (ne_top_of_lt hLe_lt)
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hLe_gt zero_lt_one
    rw [← hLe_eq] at hlen
    obtain ⟨hall, _⟩ := hescape hp hL_pos hL_lt hγ0 hγ hlen
    have hyK := hall 1 (right_mem_Icc.mpr zero_le_one)
    rw [hγ1] at hyK
    have hyV : e y ∈ Vp (e p) := by
      obtain ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, hq⟩ := hyK.2
      exact ⟨(p', v), ⟨hp_eq, hv.trans_lt (pow_lt_pow_left₀ hL_lt hL_pos.le two_ne_zero)⟩, hq⟩
    refine ⟨hyK.1, hyV, le_antisymm ?_ ?_⟩
    · have hrad := (hrad_dist (e p) hp.2 (data.invMap (e p) (e y))
        (data.hinv_lt (e p) hp.2 (e y) hyV) 1 (right_mem_Icc.mpr zero_le_one)).1
      have hproj1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [e.left_inv hp.1, hproj1, ← data.hexp_eq, data.hright_inv (e p) hp.2 (e y) hyV,
        e.left_inv hyK.1, one_mul] at hrad
      exact hrad
    · apply le_of_forall_gt
      intro r hr
      have hr' : riemannianEDist 𝓘(ℝ, E) p y < min r (ENNReal.ofReal data.ε) := by
        rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
        exact lt_min hr hlt
      obtain ⟨M_e, hMe_gt, hMe_lt⟩ := exists_between hr'
      let M := M_e.toReal
      have hM_pos : 0 < M := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hMe_gt))
        (ne_top_of_lt (hMe_lt.trans_le (min_le_right _ _)))
      have hM_lt : M < data.ε := by
        have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hMe_lt.trans_le (min_le_right _ _))
        rwa [ENNReal.toReal_ofReal data.hε.le] at this
      have hMe_eq : ENNReal.ofReal M = M_e := ENNReal.ofReal_toReal (ne_top_of_lt (hMe_lt.trans_le (min_le_right _ _)))
      obtain ⟨γ', hγ0', hγ1', hγ', hlen', -⟩ :=
        exists_lt_locally_constant_of_riemannianEDist_lt hMe_gt zero_lt_one
      rw [← hMe_eq] at hlen'
      have hlt_M := (hescape hp hM_pos hM_lt hγ0' hγ' hlen').2
      rw [hγ1'] at hlt_M
      exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hlt_M |>.trans (by rw [hMe_eq]; exact hMe_lt.trans_le (min_le_left _ _))
  have hed_of_U : ∀ p ∈ U, ∀ q ∈ U,
      edist p q = ENNReal.ofReal (gNorm G (e p) (data.invMap (e p) (e q))) ∧
      edist p q < ENNReal.ofReal (data.ε / 2) := by
    intro p hp q hq
    obtain ⟨hqV, hlt_sq⟩ := data.hr_sub_V (e p) hp.2 (e q) hq.2
    have hgn_lt : gNorm G (e p) (data.invMap (e p) (e q)) < data.ε / 2 := by
      have hpos_e : 0 < data.ε / 2 := half_pos data.hε
      rw [← Real.sqrt_sq hpos_e.le]
      exact Real.sqrt_lt_sqrt (gNorm_nonneg_of_pos (hG_pos (e p) (e.map_source hp.1)) _) hlt_sq
    have hle : edist p q ≤ ENNReal.ofReal (gNorm G (e p) (data.invMap (e p) (e q))) := by
      have hrad := (hrad_dist (e p) hp.2 (data.invMap (e p) (e q))
        (data.hinv_lt (e p) hp.2 (e q) hqV) 1 (right_mem_Icc.mpr zero_le_one)).1
      have hproj1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [e.left_inv hp.1, hproj1, ← data.hexp_eq, data.hright_inv (e p) hp.2 (e q) hqV,
        e.left_inv hq.1, one_mul] at hrad
      exact hrad
    have hlt_ε : edist p q < ENNReal.ofReal data.ε :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff data.hε).mpr (by linarith [data.hε]))
    exact ⟨(hed_of_lt p hp q hlt_ε).2.2,
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos data.hε)).mpr hgn_lt)⟩
  -- Return ManifoldChartData and prove local nonbranching!
  refine ⟨⟨G, hG_smooth, hG_sym, hG_pos, data, hlen_chart, hed_of_U,
    fun a ha b hb c hc d hd hab hbc_eq hac_eq had_eq => ?_⟩⟩
  by_cases hcb : c = b
  · subst hcb
    rw [edist_self] at hbc_eq
    exact edist_eq_zero.mp hbc_eq.symm
  have hdb : d ≠ b := by
    intro h; subst h
    rw [edist_self] at hbc_eq
    exact hcb (edist_eq_zero.mp hbc_eq).symm
  -- Helper: any x ∈ U with x ≠ b and edist a x = edist a b + edist b x has the same radial direction from a as b
  have same_ray : ∀ x ∈ U, x ≠ b → edist a x = edist a b + edist b x →
      (gNorm G (e a) (data.invMap (e a) (e x)))⁻¹ • data.invMap (e a) (e x) =
      (gNorm G (e a) (data.invMap (e a) (e b)))⁻¹ • data.invMap (e a) (e b) := by
    intro x hx hxb hax
    have haΩ : e a ∈ Ω := e.map_source ha.1
    have hbΩ : e b ∈ Ω := e.map_source hb.1
    have hbx_ed := (hed_of_U b hb x hx).1
    have hbx_lt := (hed_of_U b hb x hx).2
    have hax_lt : edist a x < ENNReal.ofReal data.ε := by
      rw [hax]
      calc edist a b + edist b x
          < ENNReal.ofReal (data.ε / 2) + ENNReal.ofReal (data.ε / 2) :=
            ENNReal.add_lt_add (hed_of_U a ha b hb).2 hbx_lt
        _ = ENNReal.ofReal data.ε := by
            rw [← ENNReal.ofReal_add (half_pos data.hε).le (half_pos data.hε).le, add_halves]
    let v : E := data.invMap (e b) (e x)
    have hv_lt : ⟪G (e b) v, v⟫ < data.ε ^ 2 :=
      data.hinv_lt (e b) hb.2 (e x) (data.hr_sub_V (e b) hb.2 (e x) hx.2).1
    have hbδ : e b ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hb.2
    have hvδ : v ∈ Metric.ball (0 : E) data.δ := data.hball_sub_δ (e b) hb.2 v hv_lt.le
    let σ : ℝ → E := fun t => e b + intFun (data.vel (e b, v)) t
    have hσ_eq : ∀ t ∈ Icc (0 : ℝ) 1, σ t = data.geod (e b, v) (projUI t) := by
      intro t ht
      have := data.hgeod_eq (e b) hbδ v hvδ (projUI t)
      rw [projUI_of_mem ht] at this
      exact this.symm
    have hσ_0 : σ 0 = e b := by simp [σ, intFun]
    have hσ_1 : σ 1 = e x := by
      have hproj1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [hσ_eq 1 (right_mem_Icc.mpr zero_le_one), hproj1, ← data.hexp_eq]
      exact data.hright_inv (e b) hb.2 (e x) (data.hr_sub_V (e b) hb.2 (e x) hx.2).1
    have hσ_c1 : ContDiffOn ℝ 1 σ (Icc 0 1) :=
      (contDiff_one_iff_deriv.mpr
        ⟨fun s => ((hasDerivAt_intFun_real (data.vel (e b, v)) s).const_add (e b)).differentiableAt,
         ((data.vel (e b, v)).continuous.comp continuous_projUI).congr fun s =>
           ((hasDerivAt_intFun_real (data.vel (e b, v)) s).const_add (e b)).deriv.symm⟩).contDiffOn
    have hσ_in_Va : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Vp (e a) ∧ σ t ≠ e a := by
      intro t ht
      have hrad := hrad_dist (e b) hb.2 v hv_lt t ht
      rw [e.left_inv hb.1, ← hσ_eq t ht,
        data.hright_inv (e b) hb.2 (e x) (data.hr_sub_V (e b) hb.2 (e x) hx.2).1,
        e.left_inv hx.1] at hrad
      have hd_bt : edist b (e.symm (σ t)) ≤ edist b x := by
        rw [hbx_ed]
        exact hrad.1.trans (ENNReal.ofReal_le_ofReal (by nlinarith [ht.2, gNorm_nonneg G (e b) v]))
      have hd_at : edist a (e.symm (σ t)) < ENNReal.ofReal data.ε :=
        calc edist a (e.symm (σ t))
            ≤ edist a b + edist b (e.symm (σ t)) := edist_triangle _ _ _
          _ ≤ edist a b + edist b x := add_le_add_right hd_bt _
          _ = edist a x := hax.symm
          _ < ENNReal.ofReal data.ε := hax_lt
      have hmem := hed_of_lt a ha (e.symm (σ t)) hd_at
      have hσΩ : σ t ∈ Ω := by rw [hσ_eq t ht]; exact data.hgeod_mem (e b) hbδ v hvδ (projUI t)
      have he_σ : e (e.symm (σ t)) = σ t := e.right_inv hσΩ
      rw [he_σ] at hmem
      refine ⟨hmem.2.1, fun h_eq => ?_⟩
      have hd_tc : edist (e.symm (σ t)) x ≤ edist b x := by
        rw [hbx_ed]
        exact hrad.2.trans (ENNReal.ofReal_le_ofReal (by nlinarith [ht.1, gNorm_nonneg G (e b) v]))
      rw [h_eq, e.left_inv ha.1] at hd_tc
      have hle_eq : edist a b + edist b x ≤ edist b x := hax ▸ hd_tc
      have hfin : edist b x ≠ ⊤ := ne_top_of_lt (hbx_lt.trans ((ENNReal.ofReal_lt_ofReal_iff data.hε).mpr (half_lt_self data.hε)))
      have h0 : edist a b = 0 := by
        have := (ENNReal.add_le_add_iff_right hfin).mp
          (show edist a b + edist b x ≤ 0 + edist b x by rwa [zero_add])
        exact le_antisymm this bot_le
      exact hab (edist_eq_zero.mp h0)
    have hgi := (curve_gauss_integral hG_smooth.continuousOn hG_pos hG_sym data ha.2 zero_le_one
      hσ_c1 hσ_in_Va).2
    have hspeed_int : ∫ t in (0 : ℝ)..1, gNorm G (σ t) (derivWithin σ (Icc 0 1) t) = gNorm G (e b) v := by
      have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
          gNorm G (σ t) (derivWithin σ (Icc 0 1) t) = gNorm G (e b) v := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        rw [(((hasDerivAt_intFun_real (data.vel (e b, v)) t).const_add (e b)).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht), hσ_eq t ht]
        unfold gNorm
        rw [data.hspeed (e b) hbδ v hvδ (projUI t)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hab_real : (edist a b).toReal = gNorm G (e a) (data.invMap (e a) (e b)) := by
      rw [(hed_of_U a ha b hb).1, ENNReal.toReal_ofReal (gNorm_nonneg _ _ _)]
    have hax_real : (edist a x).toReal = gNorm G (e a) (data.invMap (e a) (e x)) := by
      rw [(hed_of_U a ha x hx).1, ENNReal.toReal_ofReal (gNorm_nonneg _ _ _)]
    have hbx_real : (edist b x).toReal = gNorm G (e b) v := by
      rw [hbx_ed, ENNReal.toReal_ofReal (gNorm_nonneg _ _ _)]
    have heq_int : ∫ t in (0 : ℝ)..1, gNorm G (σ t) (derivWithin σ (Icc 0 1) t) =
        gNorm G (e a) (data.invMap (e a) (σ 1)) - gNorm G (e a) (data.invMap (e a) (σ 0)) := by
      rw [hspeed_int, hσ_0, hσ_1, ← hab_real, ← hax_real, ← hbx_real, hax,
        ENNReal.toReal_add (ne_top_of_lt (hed_of_U a ha b hb).2 |>.trans_eq rfl)
          (ne_top_of_lt hbx_lt)]
      ring
    have := hgi heq_int
    dsimp only at this
    rwa [hσ_0, hσ_1] at this
  have huc := same_ray c hc hcb hac_eq
  have hud := same_ray d hd hdb had_eq
  have hρ_eq : gNorm G (e a) (data.invMap (e a) (e c)) = gNorm G (e a) (data.invMap (e a) (e d)) := by
    have h1 := (hed_of_U a ha c hc).1
    have h2 := (hed_of_U a ha d hd).1
    have heq : edist a c = edist a d := by rw [hac_eq, hbc_eq, had_eq]
    rw [h1, h2] at heq
    exact (ENNReal.ofReal_eq_ofReal_iff (gNorm_nonneg _ _ _) (gNorm_nonneg _ _ _)).mp heq
  have hρ_c_ne : gNorm G (e a) (data.invMap (e a) (e c)) ≠ 0 := by
    intro h0
    have hac0 : edist a c = 0 := by rw [(hed_of_U a ha c hc).1, h0, ENNReal.ofReal_zero]
    have hab0 : edist a b = 0 := le_antisymm (by rw [← hac0, hac_eq]; exact le_self_add) bot_le
    exact hab (edist_eq_zero.mp hab0)
  have hinv_eq : data.invMap (e a) (e c) = data.invMap (e a) (e d) := by
    have hu_eq : (gNorm G (e a) (data.invMap (e a) (e c)))⁻¹ • data.invMap (e a) (e c) =
        (gNorm G (e a) (data.invMap (e a) (e c)))⁻¹ • data.invMap (e a) (e d) := by
      rw [huc, ← hud, hρ_eq]
    exact smul_right_injective E (inv_ne_zero hρ_c_ne) hu_eq
  have hec_eq_ed : e c = e d := by
    rw [← data.hright_inv (e a) ha.2 (e c) (data.hr_sub_V (e a) ha.2 (e c) hc.2).1,
      ← data.hright_inv (e a) ha.2 (e d) (data.hr_sub_V (e a) ha.2 (e d) hd.2).1,
      hinv_eq]
  exact e.injOn hc.1 hd.1 hec_eq_ed


/-! ### Section 5: Chart Lipschitz bounds and finiteness of Hausdorff measure -/

lemma chart_symm_lipschitzOn_ball
    {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    {z : M} (mc : ManifoldChartData m M z) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ mc.data.r ∧
      Metric.ball (chartAt (EuclideanSpace ℝ (Fin m)) z z) ρ ⊆
        (chartAt (EuclideanSpace ℝ (Fin m)) z).target ∧
      ∃ K : NNReal, LipschitzOnWith K (chartAt (EuclideanSpace ℝ (Fin m)) z).symm
        (Metric.ball (chartAt (EuclideanSpace ℝ (Fin m)) z z) ρ) := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := chartAt E z
  let x₀ : E := e z
  have hx₀ : x₀ ∈ e.target := e.map_source (mem_chart_source E z)
  obtain ⟨ρ₁, hρ₁_pos, c, hc_pos, C, hC_pos, hρ₁_sub, hbounds⟩ :=
    metricOp_bounds_on_ball hx₀ e.open_target mc.hG_smooth.continuousOn mc.hG_pos
  let ρ : ℝ := min ρ₁ mc.data.r
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos mc.data.hr
  have hρ_sub : Metric.ball x₀ ρ ⊆ e.target :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans
      (Metric.ball_subset_closedBall.trans hρ₁_sub)
  let K : NNReal := ⟨√C, Real.sqrt_nonneg C⟩
  refine ⟨ρ, hρ_pos, min_le_right _ _, hρ_sub, K, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, y₁ + t • (y₂ - y₁) ∈ Metric.ball x₀ ρ := fun t ht => by
    have hconv : Convex ℝ (Metric.ball x₀ ρ) := convex_ball x₀ ρ
    have := hconv hy₁ hy₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    convert this using 1
    simp [smul_sub, sub_smul]
    abel
  let σ : ℝ → E := fun t => y₁ + t • (y₂ - y₁)
  let γ : ℝ → M := fun t => e.symm (σ t)
  have hσ_c1 : ContDiffOn ℝ 1 σ (Icc 0 1) := by
    have : ContDiff ℝ 1 σ := contDiff_const.add (contDiff_id.smul contDiff_const)
    exact this.contDiffOn
  have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) := by
    refine (contMDiffOn_extChartAt_symm z).comp ?_ fun t ht => ?_
    · rwa [contMDiffOn_iff_contDiffOn]
    · simpa [extChartAt_target] using hρ_sub (hseg_mem t ht)
  have hγ_src : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source := fun t ht =>
    e.map_target (hρ_sub (hseg_mem t ht))
  have hlen := mc.hlen_chart zero_le_one hγ_c1 hγ_src
  have hdist_le : edist (e.symm y₁) (e.symm y₂) ≤ pathELength 𝓘(ℝ, E) γ 0 1 := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    refine riemannianEDist_le_pathELength hγ_c1 ?_ ?_ zero_le_one
    · simp [γ, σ]
    · simp [γ, σ]
  have hint_le : ∫ t in (0 : ℝ)..1,
      gNorm mc.G (e (γ t)) (derivWithin (e ∘ γ) (Icc 0 1) t) ≤ √C * ‖y₂ - y₁‖ := by
    have hsp_eq : ∀ t ∈ Icc (0 : ℝ) 1,
        gNorm mc.G (e (γ t)) (derivWithin (e ∘ γ) (Icc 0 1) t) ≤ √C * ‖y₂ - y₁‖ := by
      intro t ht
      have hmem_t : σ t ∈ Metric.ball x₀ ρ := hseg_mem t ht
      have hmem_ρ₁ : σ t ∈ Metric.closedBall x₀ ρ₁ :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hmem_t)
      have heq_on : EqOn (e ∘ γ) σ (Icc 0 1) := fun r hr =>
        e.right_inv (hρ_sub (hseg_mem r hr))
      have hd_σ : HasDerivAt σ (y₂ - y₁) t :=
        ((hasDerivAt_const t y₁).add ((hasDerivAt_id t).smul_const (y₂ - y₁))).congr_deriv
          (by simp)
      have hcomp_eq : e (γ t) = σ t := e.right_inv (hρ_sub hmem_t)
      rw [hcomp_eq,
        derivWithin_congr heq_on (heq_on ht),
        hd_σ.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      unfold gNorm
      have hbd := (hbounds (σ t) hmem_ρ₁ (y₂ - y₁)).2
      calc √⟪mc.G (σ t) (y₂ - y₁), y₂ - y₁⟫
          ≤ √(C * ‖y₂ - y₁‖ ^ 2) := Real.sqrt_le_sqrt hbd
        _ = √C * √(‖y₂ - y₁‖ ^ 2) := Real.sqrt_mul hC_pos.le _
        _ = √C * ‖y₂ - y₁‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
    have hsp_cont : ContinuousOn (fun t => gNorm mc.G (e (γ t))
        (derivWithin (e ∘ γ) (Icc 0 1) t)) (Icc 0 1) := by
      have heγ_c1 : ContDiffOn ℝ 1 (e ∘ γ) (Icc 0 1) := by
        rw [← contMDiffOn_iff_contDiffOn]
        exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ_c1 hγ_src
      exact continuousOn_speed mc.hG_smooth.continuousOn heγ_c1
        (fun t ht => e.map_source (hγ_src t ht)) zero_lt_one
    calc ∫ t in (0 : ℝ)..1, gNorm mc.G (e (γ t)) (derivWithin (e ∘ γ) (Icc 0 1) t)
        ≤ ∫ t in (0 : ℝ)..1, √C * ‖y₂ - y₁‖ :=
          intervalIntegral.integral_mono_on zero_le_one
            (hsp_cont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
            intervalIntegrable_const hsp_eq
      _ = √C * ‖y₂ - y₁‖ := by simp
  have hreal := (hdist_le.trans (hlen ▸ ENNReal.ofReal_le_ofReal hint_le))
  rw [edist_dist] at hreal
  have hfin := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ √C * ‖y₂ - y₁‖)).mp hreal
  change dist (e.symm y₁) (e.symm y₂) ≤ √C * dist y₁ y₂
  simpa [dist_eq_norm, norm_sub_rev] using hfin

lemma hausdorffMeasure_image_le_volume
    {m : ℕ} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {φ : EuclideanSpace ℝ (Fin m) → M} {s : Set (EuclideanSpace ℝ (Fin m))}
    {K : NNReal} (hK : LipschitzOnWith K φ s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (Measure.hausdorffMeasure (m : ℝ) : Measure M) (φ '' s) ≤
        C * volume (EuclideanSpace.equiv (Fin m) ℝ '' s) := by
  let L_eq : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm
  let KL : NNReal := ‖(L_eq : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m))‖₊
  have hKL : LipschitzWith KL L_eq := L_eq.lipschitz
  let ψ : (Fin m → ℝ) → M := φ ∘ L_eq
  have hψ_lip : LipschitzOnWith (K * KL) ψ (EuclideanSpace.equiv (Fin m) ℝ '' s) := by
    refine hK.comp (hKL.lipschitzOnWith) ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [L_eq] using hx
  have himg : ψ '' (EuclideanSpace.equiv (Fin m) ℝ '' s) = φ '' s := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp [ψ, L_eq]⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨EuclideanSpace.equiv (Fin m) ℝ x, ⟨x, hx, rfl⟩, by simp [ψ, L_eq]⟩
  refine ⟨((K * KL : NNReal) : ℝ≥0∞) ^ (m : ℝ), ?_, ?_⟩
  · exact ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg m) ENNReal.coe_ne_top
  · rw [← himg]
    have h1 := hψ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg m)
    have hpi : (Measure.hausdorffMeasure (m : ℝ) : Measure (Fin m → ℝ)) = volume := by
      simpa using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin m))
    rwa [hpi] at h1

lemma isFiniteMeasure_hausdorffMeasure_of_compact
    {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] :
    IsFiniteMeasure (Measure.hausdorffMeasure (m : ℝ) : Measure M) := by
  let E := EuclideanSpace ℝ (Fin m)
  have hcover : ∀ z : M, ∃ W : Set M, IsOpen W ∧ z ∈ W ∧
      (Measure.hausdorffMeasure (m : ℝ) : Measure M) W < ⊤ := by
    intro z
    obtain ⟨mc⟩ := exists_manifoldChartData m M z
    obtain ⟨ρ, hρ_pos, hρ_r, hρ_sub, K, hK⟩ := chart_symm_lipschitzOn_ball mc
    let e := chartAt E z
    let B : Set E := Metric.ball (e z) ρ
    let W : Set M := e.source ∩ e ⁻¹' B
    have hW_open : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hzW : z ∈ W := ⟨mem_chart_source E z, Metric.mem_ball_self hρ_pos⟩
    have hW_eq : W = e.symm '' B := by
      ext y; constructor
      · rintro ⟨hy, hyB⟩; exact ⟨e y, hyB, e.left_inv hy⟩
      · rintro ⟨x, hxB, rfl⟩
        have hx_sub : x ∈ e.target := hρ_sub hxB
        exact ⟨e.map_target hx_sub, by simpa [e.right_inv hx_sub] using hxB⟩
    obtain ⟨C, hC_ne, hle⟩ := hausdorffMeasure_image_le_volume hK
    have hvol_lt : volume (EuclideanSpace.equiv (Fin m) ℝ '' B) < ⊤ := by
      have hbdd : Bornology.IsBounded (EuclideanSpace.equiv (Fin m) ℝ '' B) :=
        ((EuclideanSpace.equiv (Fin m) ℝ).lipschitz.isBounded_image Metric.isBounded_ball)
      exact hbdd.measure_lt_top
    exact ⟨W, hW_open, hzW, hW_eq ▸ hle.trans_lt (ENNReal.mul_lt_top hC_ne.lt_top hvol_lt)⟩
  choose W hW_open hzW hW_lt using hcover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW_open
    (fun z _ => mem_iUnion.mpr ⟨z, hzW z⟩)
  refine ⟨lt_of_le_of_lt (measure_mono ht) ?_⟩
  refine lt_of_le_of_lt (measure_biUnion_finset_le t W) ?_
  exact ENNReal.sum_lt_top.mpr fun z _ => hW_lt z

/-! ### Section 6: Geodesic backward uniqueness and radial distance derivative -/

lemma christoffelQuad_neg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (G : F → F →L[ℝ] F) (x v : F) :
    christoffelQuad G x (-v) = christoffelQuad G x v := by
  have := christoffelQuad_smul G x (-1) v
  simpa using this

lemma geod_backward_unique {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set F} (hΩ : IsOpen Ω)
    {G : F → F →L[ℝ] F} (hG : ContDiffOn ℝ 2 G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    {x₀ : F} (data : LocalExpData Ω G x₀)
    {p q v_p v_q : F}
    (hp : p ∈ Metric.ball x₀ data.δ) (hq : q ∈ Metric.ball x₀ data.δ)
    (hvp : v_p ∈ Metric.ball (0 : F) data.δ) (hvq : v_q ∈ Metric.ball (0 : F) data.δ)
    (hexp_eq : data.expMap (p, v_p) = data.expMap (q, v_q))
    (hvel_eq : data.vel (p, v_p) 1 = data.vel (q, v_q) 1) :
    p = q := by
  let Q : F × F → F := fun u => christoffelQuad G u.1 u.2
  let V : F × F → F × F := fun u => (u.2, -Q u)
  have hQ_c1 : ContDiffOn ℝ 1 Q (Ω ×ˢ univ) := contDiffOn_christoffelQuad hΩ hG hpos
  have hV_c1 : ContDiffOn ℝ 1 V (Ω ×ˢ univ) := contDiffOn_snd.prodMk hQ_c1.neg
  -- Time-reversed geodesic trajectories on [0, 1]
  let g₁ : ℝ → F := fun t => p + intFun (data.vel (p, v_p)) (1 - t)
  let w₁ : ℝ → F := fun t => -data.vel (p, v_p) (projUI (1 - t))
  let g₂ : ℝ → F := fun t => q + intFun (data.vel (q, v_q)) (1 - t)
  let w₂ : ℝ → F := fun t => -data.vel (q, v_q) (projUI (1 - t))
  let z₁ : ℝ → F × F := fun t => (g₁ t, w₁ t)
  let z₂ : ℝ → F × F := fun t => (g₂ t, w₂ t)
  have hg_eq : ∀ {a v : F}, a ∈ Metric.ball x₀ data.δ → v ∈ Metric.ball (0 : F) data.δ →
      ∀ t ∈ Icc (0 : ℝ) 1, a + intFun (data.vel (a, v)) (1 - t) =
        data.geod (a, v) (projUI (1 - t)) := by
    intro a v ha hv t ht
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have := data.hgeod_eq a ha v hv (projUI (1 - t))
    rw [projUI_of_mem h1t] at this
    exact this.symm
  have hvel_deriv : ∀ {a v : F}, a ∈ Metric.ball x₀ data.δ → v ∈ Metric.ball (0 : F) data.δ →
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => -data.vel (a, v) (projUI (1 - s)))
          (-Q (a + intFun (data.vel (a, v)) (1 - t), -data.vel (a, v) (projUI (1 - t))))
          (Icc 0 1) t := by
    intro a v ha hv t ht
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    let φ : ℝ → F := fun r => v - ∫ s in (0 : ℝ)..r,
      Q (data.geod (a, v) (projUI s), data.vel (a, v) (projUI s))
    have hc_int : Continuous (fun s : ℝ =>
        Q (data.geod (a, v) (projUI s), data.vel (a, v) (projUI s))) := by
      refine hQ_c1.continuousOn.comp_continuous ?_ fun s =>
        ⟨data.hgeod_mem a ha v hv (projUI s), mem_univ _⟩
      exact ((data.geod (a, v)).continuous.comp continuous_projUI).prodMk
        ((data.vel (a, v)).continuous.comp continuous_projUI)
    have hφ_deriv : ∀ r : ℝ, HasDerivAt φ
        (-Q (data.geod (a, v) (projUI r), data.vel (a, v) (projUI r))) r := fun r => by
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hc_int.intervalIntegrable 0 r)
        (hc_int.stronglyMeasurableAtFilter volume (𝓝 r))
        hc_int.continuousAt
      have hsub := (hasDerivAt_const r v).sub hd
      exact hsub.congr_deriv (by simp)
    have hφ_eq : EqOn (fun s => -data.vel (a, v) (projUI (1 - s))) (fun s => -φ (1 - s)) (Icc 0 1) := by
      intro s hs
      have h1s : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
      have := data.hvel_eq a ha v hv (projUI (1 - s))
      rw [projUI_of_mem h1s] at this
      exact congrArg Neg.neg this
    have hcomp : HasDerivAt (fun s => -φ (1 - s))
        (-Q (data.geod (a, v) (projUI (1 - t)), data.vel (a, v) (projUI (1 - t)))) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hc := (hφ_deriv (1 - t)).scomp t hsub
      have hneg := hc.neg
      exact hneg.congr_deriv (by simp)
    have hQ_eq : Q (data.geod (a, v) (projUI (1 - t)), data.vel (a, v) (projUI (1 - t))) =
        Q (a + intFun (data.vel (a, v)) (1 - t), -data.vel (a, v) (projUI (1 - t))) := by
      rw [hg_eq ha hv t ht]
      exact (christoffelQuad_neg G _ _).symm
    rw [← hQ_eq]
    exact hcomp.hasDerivWithinAt.congr hφ_eq (hφ_eq ht)
  have hz_deriv : ∀ {a v : F}, a ∈ Metric.ball x₀ data.δ → v ∈ Metric.ball (0 : F) data.δ →
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => (a + intFun (data.vel (a, v)) (1 - s),
          -data.vel (a, v) (projUI (1 - s))))
          (V (a + intFun (data.vel (a, v)) (1 - t), -data.vel (a, v) (projUI (1 - t))))
          (Icc 0 1) t := by
    intro a v ha hv t ht
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s => a + intFun (data.vel (a, v)) (1 - s))
        (-data.vel (a, v) (projUI (1 - t))) t := by
      have hc := (hasDerivAt_intFun_real (data.vel (a, v)) (1 - t)).scomp t hsub
      exact ((hasDerivAt_const t a).add hc).congr_deriv (by simp)
    exact h1.hasDerivWithinAt.prodMk (hvel_deriv ha hv t ht)
  have hz_mem : ∀ {a v : F}, a ∈ Metric.ball x₀ data.δ → v ∈ Metric.ball (0 : F) data.δ →
      ∀ t ∈ Icc (0 : ℝ) 1,
        (a + intFun (data.vel (a, v)) (1 - t), -data.vel (a, v) (projUI (1 - t))) ∈ Ω ×ˢ univ := by
    intro a v ha hv t ht
    refine ⟨?_, mem_univ _⟩
    rw [hg_eq ha hv t ht]
    exact data.hgeod_mem a ha v hv (projUI (1 - t))
  have hz1_0 : z₁ 0 = z₂ 0 := by
    have hproj1 : projUI (1 - 0) = (1 : UI) := by
      ext; simp
    have h1 : g₁ 0 = data.expMap (p, v_p) := by
      change p + intFun (data.vel (p, v_p)) (1 - 0) = data.expMap (p, v_p)
      rw [hg_eq hp hvp 0 (left_mem_Icc.mpr zero_le_one), hproj1, data.hexp_eq]
    have h2 : g₂ 0 = data.expMap (q, v_q) := by
      change q + intFun (data.vel (q, v_q)) (1 - 0) = data.expMap (q, v_q)
      rw [hg_eq hq hvq 0 (left_mem_Icc.mpr zero_le_one), hproj1, data.hexp_eq]
    exact Prod.ext (h1.trans (hexp_eq.trans h2.symm)) (by
      change -data.vel (p, v_p) (projUI (1 - 0)) = -data.vel (q, v_q) (projUI (1 - 0))
      rw [hproj1, hvel_eq])
  have hcont1 : ContinuousOn z₁ (Icc 0 1) :=
    fun t ht => (hz_deriv hp hvp t ht).continuousWithinAt
  have hcont2 : ContinuousOn z₂ (Icc 0 1) :=
    fun t ht => (hz_deriv hq hvq t ht).continuousWithinAt
  -- Standard clopen connectedness / local Gronwall argument on [0, 1]
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Icc (0 : ℝ) t, z₁ s = z₂ s}
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, fun s hs => by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0; exact hz1_0⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem_Icc : t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun _ ht => ht.1.2⟩
  have hz_eq_t0 : ∀ s ∈ Icc (0 : ℝ) t₀, z₁ s = z₂ s := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · have hlt_cl : ∀ t ∈ Icc (0 : ℝ) 1, (∀ u ∈ Ico (0 : ℝ) t, z₁ u = z₂ u) → z₁ t = z₂ t := by
        intro t ht hu
        rcases ht.1.eq_or_lt with rfl | ht_pos
        · exact hz1_0
        · have hne : (𝓝[Ico (0 : ℝ) t] t).NeBot := by
            have hmem : t ∈ closure (Ico (0 : ℝ) t) := by
              rw [closure_Ico ht_pos.ne]
              exact right_mem_Icc.mpr ht_pos.le
            exact mem_closure_iff_nhdsWithin_neBot.mp hmem
          have h1 : Tendsto z₁ (𝓝[Ico (0 : ℝ) t] t) (𝓝 (z₁ t)) :=
            (hcont1.continuousWithinAt ht).mono Ico_subset_Icc_self |>.mono_left
              (nhdsWithin_mono t (Ico_subset_Ico_right ht.2))
          have h2 : Tendsto z₂ (𝓝[Ico (0 : ℝ) t] t) (𝓝 (z₂ t)) :=
            (hcont2.continuousWithinAt ht).mono Ico_subset_Icc_self |>.mono_left
              (nhdsWithin_mono t (Ico_subset_Ico_right ht.2))
          have heq_f : z₁ =ᶠ[𝓝[Ico (0 : ℝ) t] t] z₂ := by
            filter_upwards [self_mem_nhdsWithin] with u hu'; exact hu u hu'
          exact tendsto_nhds_unique (h1.congr' heq_f) h2
      refine hlt_cl t₀ ht₀_mem_Icc fun u hu => ?_
      obtain ⟨x, hxS, hux⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hu.2
      exact hxS.2 u ⟨hu.1, hux.le⟩
    · obtain ⟨x, hxS, hsx⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt
      exact hxS.2 s ⟨hs.1, hsx.le⟩
  have ht₀_eq : z₁ t₀ = z₂ t₀ := hz_eq_t0 t₀ ⟨ht₀_mem_Icc.1, le_rfl⟩
  have ht₀_one : t₀ = 1 := by
    by_contra hne
    have hlt1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem_Icc.2 hne
    have hu_mem : z₁ t₀ ∈ Ω ×ˢ univ := hz_mem hp hvp t₀ ht₀_mem_Icc
    have hV_lip_loc : ∃ r' > 0, ∃ K : NNReal,
        LipschitzOnWith K V (Metric.ball (z₁ t₀) r') ∧ Metric.ball (z₁ t₀) r' ⊆ Ω ×ˢ univ := by
      have hdiff_at : ContDiffAt ℝ 1 V (z₁ t₀) :=
        hV_c1.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds hu_mem)
      obtain ⟨K, s, hs, hKs⟩ := hdiff_at.exists_lipschitzOnWith
      obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp
        (inter_mem hs ((hΩ.prod isOpen_univ).mem_nhds hu_mem))
      exact ⟨r', hr'_pos, K, hKs.mono (hr'_sub.trans inter_subset_left),
        hr'_sub.trans inter_subset_right⟩
    obtain ⟨r', hr'_pos, K, hK_lip, _⟩ := hV_lip_loc
    have hc1_t0 : ∀ᶠ t in 𝓝[Icc 0 1] t₀, z₁ t ∈ Metric.ball (z₁ t₀) r' :=
      (hcont1.continuousWithinAt ht₀_mem_Icc).preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hr'_pos)
    have hc2_t0 : ∀ᶠ t in 𝓝[Icc 0 1] t₀, z₂ t ∈ Metric.ball (z₁ t₀) r' := by
      rw [ht₀_eq]
      exact (hcont2.continuousWithinAt ht₀_mem_Icc).preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hr'_pos)
    obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hc1_t0.and hc2_t0)
    let t₁ : ℝ := min 1 (t₀ + δ' / 2)
    have ht₀_lt_t₁ : t₀ < t₁ := lt_min hlt1 (by linarith)
    have ht₁_le_1 : t₁ ≤ 1 := min_le_left _ _
    have hball_on : ∀ t ∈ Icc t₀ t₁, z₁ t ∈ Metric.ball (z₁ t₀) r' ∧ z₂ t ∈ Metric.ball (z₁ t₀) r' := by
      intro t ht
      refine hδ'_sub ⟨?_, ⟨ht₀_mem_Icc.1.trans ht.1, ht.2.trans ht₁_le_1⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have : t ≤ t₀ + δ' / 2 := ht.2.trans (min_le_right _ _)
      linarith
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun t => z₁ t - z₂ t)
      (f' := fun t => V (z₁ t) - V (z₂ t))
      (δ := 0) (K := (K : ℝ)) (ε := 0) (a := t₀) (b := t₁)
      ((hcont1.sub hcont2).mono (Icc_subset_Icc ht₀_mem_Icc.1 ht₁_le_1))
      (fun t ht => by
        have hd1 := hz_deriv hp hvp t ⟨ht₀_mem_Icc.1.trans ht.1, ht.2.le.trans ht₁_le_1⟩
        have hd2 := hz_deriv hq hvq t ⟨ht₀_mem_Icc.1.trans ht.1, ht.2.le.trans ht₁_le_1⟩
        have hsub_s : Ico t t₁ ⊆ Icc 0 1 := fun s hs =>
          ⟨ht₀_mem_Icc.1.trans (ht.1.trans hs.1), hs.2.le.trans ht₁_le_1⟩
        exact (hd1.sub hd2).mono_of_mem_nhdsWithin (mem_of_superset (Ico_mem_nhdsGE ht.2) hsub_s))
      (by simp [ht₀_eq])
      (fun t ht => by
        have hb := hball_on t ⟨ht.1, ht.2.le⟩
        have hlip := hK_lip.dist_le_mul (z₁ t) hb.1 (z₂ t) hb.2
        simpa [dist_eq_norm] using hlip)
    have ht₁_S : t₁ ∈ S := by
      refine ⟨⟨ht₀_mem_Icc.1.trans ht₀_lt_t₁.le, ht₁_le_1⟩, fun s hs => ?_⟩
      by_cases hle : s ≤ t₀
      · exact hz_eq_t0 s ⟨hs.1, hle⟩
      · push Not at hle
        have h := hgron s ⟨hle.le, hs.2⟩
        simp [gronwallBound] at h
        exact sub_eq_zero.mp h
    linarith [le_csSup hS_bdd ht₁_S]
  have h1 := hz_eq_t0 1 ⟨zero_le_one, by rw [ht₀_one]⟩
  have hg1_1 : g₁ 1 = p := by simp [g₁, intFun]
  have hg2_1 : g₂ 1 = q := by simp [g₂, intFun]
  exact hg1_1.symm.trans ((congrArg Prod.fst h1).trans hg2_1)

lemma fderiv_expMap_self {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (data : LocalExpData Ω G x₀) {p v : F}
    (hp : p ∈ Metric.ball x₀ data.δ) (hv : v ∈ Metric.ball (0 : F) data.δ) :
    fderiv ℝ (fun v' => data.expMap (p, v')) v v = data.vel (p, v) 1 := by
  have hline : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have h1 : HasDerivWithinAt (fun t : ℝ => data.expMap (p, t • v))
      (fderiv ℝ (fun v' => data.expMap (p, v')) v v) (Icc 0 1) 1 := by
    have hf : HasFDerivAt (fun v' => data.expMap (p, v'))
        (fderiv ℝ (fun v' => data.expMap (p, v')) v) ((1 : ℝ) • v) := by
      simpa using ((data.hexp_c1 p hp v hv).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := hf.comp_hasDerivAt (1 : ℝ) hline
    exact hcomp.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t : ℝ => p + intFun (data.vel (p, v)) t)
      (data.vel (p, v) 1) (Icc 0 1) 1 := by
    have hd := ((hasDerivAt_const (1 : ℝ) p).add (hasDerivAt_intFun_real (data.vel (p, v)) 1)).congr_deriv (zero_add _)
    have hproj1 : projUI 1 = (1 : UI) := by ext; simp
    rw [hproj1] at hd
    exact hd.hasDerivWithinAt
  have heq : EqOn (fun t : ℝ => p + intFun (data.vel (p, v)) t)
      (fun t : ℝ => data.expMap (p, t • v)) (Icc 0 1) := by
    intro t ht
    symm
    change data.expMap (p, t • v) = p + intFun (data.vel (p, v)) t
    rw [data.hexp_eq, data.hscale p hp v hv t ht 1]
    have hprojt : (⟨t * ((1 : UI) : ℝ), ⟨mul_nonneg ht.1 zero_le_one, by change t * 1 ≤ 1; linarith [ht.2]⟩⟩ : UI) =
        projUI t := by ext; simp [projUI_of_mem ht]
    rw [hprojt, data.hgeod_eq p hp v hv (projUI t), projUI_of_mem ht]
    rfl
  have h1' := h1.congr heq (heq (right_mem_Icc.mpr zero_le_one))
  exact (h1'.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))).symm.trans
    (h2.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)))

lemma hasFDerivAt_gNorm_invMap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set F} {G : F → F →L[ℝ] F}
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    {x₀ : F} (data : LocalExpData Ω G x₀)
    {p q : F} (hp : p ∈ Metric.ball x₀ data.r) (hpΩ : p ∈ Ω)
    (hqV : q ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2}))
    (hqp : q ≠ p) :
    let v := data.invMap p q
    let ρ := gNorm G p v
    HasFDerivAt (fun w => gNorm G p (data.invMap p w))
      ((1 / ρ) • innerSL ℝ (G q (data.vel (p, v) 1))) q := by
  intro v ρ
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hv_lt : ⟪G p v, v⟫ < data.ε ^ 2 := data.hinv_lt p hp q hqV
  have hvδ : v ∈ Metric.ball (0 : F) data.δ := data.hball_sub_δ p hp v hv_lt.le
  have hv_ne : v ≠ 0 := by
    intro h0
    have : data.expMap (p, v) = p := by rw [h0, data.hexp_eq, data.hgeod_zero p hpδ 1]
    exact hqp ((data.hright_inv p hp q hqV).symm.trans this)
  have hρ_sq_pos : 0 < ⟪G p v, v⟫ := hpos p hpΩ v hv_ne
  have hρ_pos : 0 < ρ := gNorm_pos hρ_sq_pos
  have hinv_diff : HasFDerivAt (data.invMap p) (fderiv ℝ (data.invMap p) q) q :=
    ((data.hinv_c1_V p hp q hqV).differentiableAt one_ne_zero).hasFDerivAt
  have hquad_diff : HasFDerivAt (fun u : F => ⟪G p u, u⟫)
      ((2 : ℝ) • innerSL ℝ (G p v)) v := by
    have h1 : HasFDerivAt (fun u : F => G p u) (G p) v := (G p).hasFDerivAt
    have h2 : HasFDerivAt (fun u : F => u) (ContinuousLinearMap.id ℝ F) v := hasFDerivAt_id v
    have h3 := h1.inner ℝ h2
    refine h3.congr_fderiv ?_
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [hsym p hpΩ u v]
    ring
  have hcomp_q : HasFDerivAt (fun w => ⟪G p (data.invMap p w), data.invMap p w⟫)
      (((2 : ℝ) • innerSL ℝ (G p v)).comp (fderiv ℝ (data.invMap p) q)) q :=
    hquad_diff.comp q hinv_diff
  have hsqrt : HasFDerivAt (fun w => √⟪G p (data.invMap p w), data.invMap p w⟫)
      ((1 / (2 * ρ)) • (((2 : ℝ) • innerSL ℝ (G p v)).comp (fderiv ℝ (data.invMap p) q))) q := by
    have hs := Real.hasDerivAt_sqrt hρ_sq_pos.ne'
    exact (hs.comp_hasFDerivAt q hcomp_q).congr_fderiv (by
      ext u; simp [ρ, gNorm, one_div])
  -- Use A ∘ B = id and Gauss's lemma
  let A := fderiv ℝ (fun v' => data.expMap (p, v')) v
  let B := fderiv ℝ (data.invMap p) q
  have hAB : ∀ u : F, A (B u) = u := by
    have heq_id : (fun w => data.expMap (p, data.invMap p w)) =ᶠ[𝓝 q] id := by
      filter_upwards [(data.hopen_V p hp).mem_nhds hqV] with w hw
      exact data.hright_inv p hp w hw
    have hexp_d : HasFDerivAt (fun v' => data.expMap (p, v')) A v :=
      ((data.hexp_c1 p hpδ v hvδ).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp_d : HasFDerivAt (fun w => data.expMap (p, data.invMap p w)) (A.comp B) q :=
      hexp_d.comp q hinv_diff
    have hid_d : HasFDerivAt (fun w => data.expMap (p, data.invMap p w))
        (ContinuousLinearMap.id ℝ F) q :=
      (hasFDerivAt_id q).congr_of_eventuallyEq heq_id
    intro u
    exact congrArg (fun L => L u) (hcomp_d.unique hid_d)
  refine hsqrt.congr_fderiv ?_
  ext u
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  have hgauss := data.hgauss p hpδ v hvδ (B u)
  rw [data.hright_inv p hp q hqV, hAB u, fderiv_expMap_self data hpδ hvδ] at hgauss
  rw [← hgauss]
  field_simp [hρ_pos.ne']

/-! ### Section 7: Existence of unit-speed minimizing curves on compact manifolds -/

lemma exists_unit_speed_minimizer
    {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M]
    {a x : M} (hax : a ≠ x) :
    let d := dist a x
    0 < d ∧ ∃ γ : ℝ → M, γ 0 = a ∧ γ d = x ∧
      ∀ s ∈ Icc (0 : ℝ) d, ∀ t ∈ Icc (0 : ℝ) d, dist (γ s) (γ t) = |s - t| := by
  let E := EuclideanSpace ℝ (Fin m)
  let d := dist a x
  have hd_pos : 0 < d := dist_pos.mpr hax
  refine ⟨hd_pos, ?_⟩
  -- For each k, construct a (d + 1/(k+1))-Lipschitz continuous curve from a to x on UI
  have happrox : ∀ k : ℕ, ∃ f : C(UI, M), f 0 = a ∧ f 1 = x ∧
      ∀ s t : UI, dist (f s) (f t) ≤ (d + 1 / ((k : ℝ) + 1)) * |(s : ℝ) - (t : ℝ)| := by
    intro k
    let L : ℝ := d + 1 / ((k : ℝ) + 1)
    have hL_gt : d < L := by
      dsimp [L]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hL_pos : 0 < L := hd_pos.trans hL_gt
    have hed_lt : riemannianEDist 𝓘(ℝ, E) a x < ENNReal.ofReal L := by
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)), edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr hL_gt
    obtain ⟨α, hα0, hα1, hα_c1, hα_len, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hed_lt zero_lt_one
    -- Arclength function s(t) = (pathELength α 0 t).toReal
    let sFun : ℝ → ℝ := fun t => (pathELength 𝓘(ℝ, E) α 0 t).toReal
    have hlen_lt_top : ∀ t ∈ Icc (0 : ℝ) 1, pathELength 𝓘(ℝ, E) α 0 t ≠ ⊤ := fun t ht =>
      ne_top_of_lt ((pathELength_mono le_rfl ht.2).trans_lt (hα_len.trans_le le_rfl))
    have hℓ_lt : sFun 1 < L := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hα_len
      rwa [ENNReal.toReal_ofReal hL_pos.le] at this
    have hℓ_ge : d ≤ sFun 1 := by
      have hle : edist a x ≤ pathELength 𝓘(ℝ, E) α 0 1 := by
        rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
        exact riemannianEDist_le_pathELength hα_c1.contMDiffOn hα0 hα1 zero_le_one
      have := ENNReal.toReal_mono (hlen_lt_top 1 (right_mem_Icc.mpr zero_le_one)) hle
      rwa [edist_dist, ENNReal.toReal_ofReal hd_pos.le] at this
    have hℓ_pos : 0 < sFun 1 := hd_pos.trans_le hℓ_ge
    let ℓ : ℝ := sFun 1
    have hs_mono : MonotoneOn sFun (Icc 0 1) := by
      intro t₁ ht₁ t₂ ht₂ hle
      exact ENNReal.toReal_mono (hlen_lt_top t₂ ht₂) (pathELength_mono le_rfl hle)
    have hs_cont : ContinuousOn sFun (Icc 0 1) := by
      let spd : ℝ → ℝ := fun u => ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) α u (1 : ℝ)‖
      have hspd_cont : Continuous spd := by
        let sec : ℝ → TangentBundle 𝓘(ℝ, E) M :=
          fun u : ℝ => TotalSpace.mk' E (α u) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) α u (1 : ℝ))
        have htm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).tangent) 0 sec := by
          have ht := hα_c1.contMDiff_tangentMap (m := 0) (by norm_num)
          let lift : ℝ → TangentBundle 𝓘(ℝ, ℝ) ℝ := fun u => TotalSpace.mk' ℝ u (1 : ℝ)
          have hlift : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).tangent) 0 lift := by
            intro u
            exact (contMDiffAt_section (s := fun x : ℝ => (1 : TangentSpace 𝓘(ℝ, ℝ) x)) u).mpr
              (by simp [trivializationAt_model_space_apply]; exact contMDiffAt_const)
          simpa [Function.comp_def, tangentMap, lift, sec] using ht.comp hlift
        have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (TangentSpace 𝓘(ℝ, E) (M := M)) :=
          IsContMDiffRiemannianBundle.of_le (show (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
        have hinner : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 (fun u : ℝ => ⟪(sec u).2, (sec u).2⟫) :=
          htm.inner_bundle htm
        have hsqrt : Continuous (fun u : ℝ => √⟪(sec u).2, (sec u).2⟫) :=
          Real.continuous_sqrt.comp hinner.continuous
        exact hsqrt.congr fun u => (norm_eq_sqrt_real_inner _).symm
      have hs_eq : EqOn sFun (fun t => ∫ u in (0 : ℝ)..t, spd u) (Icc 0 1) := by
        intro t ht
        dsimp only [sFun]
        rw [pathELength_eq_lintegral_mfderiv_Icc,
          intervalIntegral.integral_of_le ht.1,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ => norm_nonneg _),
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            (hspd_cont.continuousOn.integrableOn_Icc) (ae_of_all _ fun _ => norm_nonneg _)]
        congr 1
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun u _ => ?_
        exact (ofReal_norm _).symm
      have hint_cont : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, spd u) :=
        intervalIntegral.continuous_primitive (fun a b => hspd_cont.intervalIntegrable a b) 0
      exact hint_cont.continuousOn.congr hs_eq
    have hs_0 : sFun 0 = 0 := by simp [sFun]
    -- Generalized inverse τ(u) = sInf {t ∈ Icc 0 1 | u * ℓ ≤ sFun t}
    let τ : UI → ℝ := fun u => sInf {t ∈ Icc (0 : ℝ) 1 | (u : ℝ) * ℓ ≤ sFun t}
    have hτ_mem : ∀ u : UI, τ u ∈ Icc (0 : ℝ) 1 ∧ sFun (τ u) = (u : ℝ) * ℓ := by
      intro u
      let Au : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (u : ℝ) * ℓ ≤ sFun t}
      have h1_Au : (1 : ℝ) ∈ Au := ⟨right_mem_Icc.mpr zero_le_one, by nlinarith [u.2.2, hℓ_pos]⟩
      have hAu_bdd : BddBelow Au := ⟨0, fun _ ht => ht.1.1⟩
      have hAu_closed : IsClosed Au :=
        hs_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hτ_Au : τ u ∈ Au := hAu_closed.csInf_mem ⟨1, h1_Au⟩ hAu_bdd
      refine ⟨hτ_Au.1, le_antisymm ?_ hτ_Au.2⟩
      by_contra hgt
      push Not at hgt
      have hτ_pos : 0 < τ u := by
        by_contra h0
        have : τ u = 0 := le_antisymm (not_lt.mp h0) hτ_Au.1.1
        rw [this, hs_0] at hgt
        nlinarith [u.2.1, hℓ_pos]
      have hcont_at := hs_cont.continuousWithinAt hτ_Au.1
      have hev : ∀ᶠ t in 𝓝[Icc 0 1] (τ u), (u : ℝ) * ℓ < sFun t :=
        hcont_at.preimage_mem_nhdsWithin (Ioi_mem_nhds hgt)
      obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
      let t' : ℝ := max 0 (τ u - δ' / 2)
      have ht'_lt : t' < τ u := max_lt hτ_pos (by linarith)
      have ht'_mem : t' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht'_lt.le.trans hτ_Au.1.2⟩
      have ht'_ball : t' ∈ Metric.ball (τ u) δ' := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
        have : τ u - δ' / 2 ≤ t' := le_max_right _ _
        linarith
      have ht'_Au : t' ∈ Au := ⟨ht'_mem, (hδ'_sub ⟨ht'_ball, ht'_mem⟩).le⟩
      linarith [csInf_le hAu_bdd ht'_Au]
    have hlip_f : ∀ s t : UI, dist (α (τ s)) (α (τ t)) ≤ L * |(s : ℝ) - (t : ℝ)| := by
      have hle_ord : ∀ s t : UI, (s : ℝ) ≤ (t : ℝ) → dist (α (τ s)) (α (τ t)) ≤ L * ((t : ℝ) - (s : ℝ)) := by
        intro s t hst
        have hs' := hτ_mem s
        have ht' := hτ_mem t
        have hτ_le : τ s ≤ τ t := by
          refine csInf_le_csInf ⟨0, fun _ h => h.1.1⟩
            ⟨1, right_mem_Icc.mpr zero_le_one, by nlinarith [t.2.2, hℓ_pos]⟩ ?_
          intro r hr
          exact ⟨hr.1, (mul_le_mul_of_nonneg_right hst hℓ_pos.le).trans hr.2⟩
        have hed : edist (α (τ s)) (α (τ t)) ≤ pathELength 𝓘(ℝ, E) α (τ s) (τ t) := by
          rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
          exact riemannianEDist_le_pathELength hα_c1.contMDiffOn rfl rfl hτ_le
        have hadd := pathELength_add (I := 𝓘(ℝ, E)) (γ := α) hs'.1.1 hτ_le
        have hreal_add : sFun (τ s) + (pathELength 𝓘(ℝ, E) α (τ s) (τ t)).toReal = sFun (τ t) := by
          have hfin1 := hlen_lt_top (τ s) hs'.1
          have hfin2 := hlen_lt_top (τ t) ht'.1
          have hfin_mid : pathELength 𝓘(ℝ, E) α (τ s) (τ t) ≠ ⊤ := by
            intro htop; rw [htop, add_top] at hadd; exact hfin2 hadd.symm
          have := congrArg ENNReal.toReal hadd
          rwa [ENNReal.toReal_add hfin1 hfin_mid] at this
        have hdist_le : dist (α (τ s)) (α (τ t)) ≤ (pathELength 𝓘(ℝ, E) α (τ s) (τ t)).toReal := by
          have hfin_mid : pathELength 𝓘(ℝ, E) α (τ s) (τ t) ≠ ⊤ := by
            intro htop; rw [htop, add_top] at hadd; exact hlen_lt_top (τ t) ht'.1 hadd.symm
          have := ENNReal.toReal_mono hfin_mid hed
          rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at this
        have : (pathELength 𝓘(ℝ, E) α (τ s) (τ t)).toReal = ((t : ℝ) - (s : ℝ)) * ℓ := by
          linarith [hs'.2, ht'.2, hreal_add]
        rw [this] at hdist_le
        nlinarith [hdist_le, hℓ_lt, sub_nonneg.mpr hst]
      intro s t
      rcases le_total (s : ℝ) (t : ℝ) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hle_ord s t h
      · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hle_ord t s h
    have hf_cont : Continuous (fun u : UI => α (τ u)) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨L, hL_pos.le⟩) hlip_f).continuous
    have h0_eq : α (τ 0) = a := by
      have hτ0 := hτ_mem 0
      have hτ0_0 : τ 0 = 0 := le_antisymm
        (csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨left_mem_Icc.mpr zero_le_one, by simp [hs_0]⟩) hτ0.1.1
      rw [hτ0_0, hα0]
    have h1_eq : α (τ 1) = x := by
      have hτ1 := hτ_mem 1
      have hlen_tail : pathELength 𝓘(ℝ, E) α (τ 1) 1 = 0 := by
        have hadd := pathELength_add (I := 𝓘(ℝ, E)) (γ := α) hτ1.1.1 hτ1.1.2
        have hfin1 := hlen_lt_top (τ 1) hτ1.1
        have hfin2 := hlen_lt_top 1 (right_mem_Icc.mpr zero_le_one)
        have heq_toReal : (pathELength 𝓘(ℝ, E) α 0 (τ 1)).toReal =
            (pathELength 𝓘(ℝ, E) α 0 1).toReal := by simpa [sFun, ℓ] using hτ1.2
        have hfin_eq : pathELength 𝓘(ℝ, E) α 0 (τ 1) = pathELength 𝓘(ℝ, E) α 0 1 := by
          rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2, heq_toReal]
        rw [hfin_eq] at hadd
        have := (ENNReal.add_right_inj hfin2).mp (hadd.trans (add_zero _).symm)
        exact this
      have hed0 : edist (α (τ 1)) x = 0 := by
        refine le_antisymm ?_ bot_le
        rw [← hα1, IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
        exact (riemannianEDist_le_pathELength hα_c1.contMDiffOn rfl rfl hτ1.1.2).trans_eq hlen_tail
      exact edist_eq_zero.mp hed0
    exact ⟨⟨fun u => α (τ u), hf_cont⟩, h0_eq, h1_eq, hlip_f⟩
  choose f hf0 hf1 hflip using happrox
  let K : NNReal := ⟨d + 1, by linarith⟩
  let S : Set C(UI, M) := {g | LipschitzWith K g}
  have hf_mem : ∀ k : ℕ, f k ∈ S := fun k => by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    calc dist (f k s) (f k t)
        ≤ (d + 1 / ((k : ℝ) + 1)) * |(s : ℝ) - (t : ℝ)| := hflip k s t
      _ ≤ (d + 1) * |(s : ℝ) - (t : ℝ)| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have : 1 / ((k : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
          linarith
      _ = (K : ℝ) * dist s t := by rfl
  have hS_eq : Equicontinuous ((↑) : S → UI → M) := by
    refine (UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr fun ε hε =>
      ⟨ε / (d + 2), by positivity, fun s t hst g => ?_⟩))
    have hlt := g.2.dist_le_mul s t
    have h1 : (K : ℝ) * dist s t < (K : ℝ) * (ε / (d + 2)) :=
      mul_lt_mul_of_pos_left hst (by change 0 < d + 1; linarith)
    have h2 : (K : ℝ) * (ε / (d + 2)) < ε := by
      change (d + 1) * (ε / (d + 2)) < ε
      have hdiv : (d + 1) / (d + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have heq' : (d + 1) * (ε / (d + 2)) = (d + 1) / (d + 2) * ε := by ring
      rw [heq']
      exact (mul_lt_mul_of_pos_right hdiv hε).trans_eq (one_mul ε)
    linarith
  have hS_compact : IsCompact S := by
    refine ArzelaAscoli.isCompact_of_equicontinuous S ?_ hS_eq
    have hcl_pi : IsClosed (ContinuousMap.toFun '' S : Set (UI → M)) := by
      have heq_pi : ContinuousMap.toFun '' S =
          ⋂ s : UI, ⋂ t : UI, {g : UI → M | dist (g s) (g t) ≤ (K : ℝ) * dist s t} := by
        ext g; simp only [mem_image, mem_iInter, mem_ofPred_eq, S]
        constructor
        · rintro ⟨f, hf, rfl⟩ s t; exact hf.dist_le_mul s t
        · intro h
          have hlip : LipschitzWith K g := LipschitzWith.of_dist_le_mul h
          exact ⟨⟨g, hlip.continuous⟩, hlip, rfl⟩
      rw [heq_pi]
      exact isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const
    exact isCompact_univ.of_isClosed_subset hcl_pi (subset_univ _)
  obtain ⟨g, hgS, φ, hφ_mono, hφ_tend⟩ := hS_compact.tendsto_subseq hf_mem
  have hpt : ∀ u : UI, Tendsto (fun n => f (φ n) u) atTop (𝓝 (g u)) := fun u =>
    (continuous_eval_const u).continuousAt.tendsto.comp hφ_tend
  have hg0 : g 0 = a := tendsto_nhds_unique (hpt 0) (by simp [hf0])
  have hg1 : g 1 = x := tendsto_nhds_unique (hpt 1) (by simp [hf1])
  have hg_lip : ∀ s t : UI, dist (g s) (g t) ≤ d * |(s : ℝ) - (t : ℝ)| := by
    intro s t
    have hlim_l : Tendsto (fun n => dist (f (φ n) s) (f (φ n) t)) atTop (𝓝 (dist (g s) (g t))) :=
      (hpt s).dist (hpt t)
    have hlim_r : Tendsto (fun n => (d + 1 / ((φ n : ℝ) + 1)) * |(s : ℝ) - (t : ℝ)|)
        atTop (𝓝 (d * |(s : ℝ) - (t : ℝ)|)) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa using (tendsto_const_nhds.add h0).mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' hlim_l hlim_r fun n => hflip (φ n) s t
  have hg_eq : ∀ s t : UI, dist (g s) (g t) = d * |(s : ℝ) - (t : ℝ)| := by
    have hle : ∀ s t : UI, (s : ℝ) ≤ (t : ℝ) → dist (g s) (g t) = d * ((t : ℝ) - (s : ℝ)) := by
      intro s t hst
      refine le_antisymm ?_ ?_
      · have := hg_lip s t
        rwa [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] at this
      · have htri : dist a x ≤ dist (g 0) (g s) + dist (g s) (g t) + dist (g t) (g 1) := by
          rw [← hg0, ← hg1]
          exact (dist_triangle _ (g t) _).trans (add_le_add_left (dist_triangle _ (g s) _) _)
        have h0s : dist (g 0) (g s) ≤ d * (s : ℝ) := by
          have := hg_lip 0 s; simpa [abs_of_nonneg s.2.1, abs_neg] using this
        have ht1 : dist (g t) (g 1) ≤ d * (1 - (t : ℝ)) := by
          have := hg_lip t 1
          have hsub : |(t : ℝ) - 1| = 1 - (t : ℝ) := by
            rw [abs_of_nonpos (sub_nonpos.mpr t.2.2), neg_sub]
          simpa [hsub] using this
        linarith
    intro s t
    rcases le_total (s : ℝ) (t : ℝ) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hle s t h
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hle t s h
  refine ⟨fun t => g (projUI (t / d)), ?_, ?_, ?_⟩
  · change g (projUI (0 / d)) = a
    have h0 : projUI (0 / d) = (0 : UI) := by
      ext; change (projUI (0 / d) : ℝ) = 0
      rw [projUI_of_mem (by simp : 0 / d ∈ Icc (0 : ℝ) 1), zero_div]
    rw [h0, hg0]
  · change g (projUI (d / d)) = x
    have h1 : projUI (d / d) = (1 : UI) := by
      ext; change (projUI (d / d) : ℝ) = 1
      rw [div_self hd_pos.ne', projUI_of_mem (right_mem_Icc.mpr zero_le_one)]
    rw [h1, hg1]
  · intro s hs t ht
    have hsd : s / d ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).mpr hs.2⟩
    have htd : t / d ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hd_pos.le, (div_le_one hd_pos).mpr ht.2⟩
    rw [hg_eq, projUI_of_mem hsd, projUI_of_mem htd, ← sub_div, abs_div, abs_of_pos hd_pos,
      mul_div_cancel₀ _ hd_pos.ne']

/-! ### Section 8: 1D differentiability, isolated points, and Fubini on boxes -/

lemma ae_differentiableAt_of_lipschitzOn_Ioo {a b : ℝ} {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzOnWith K f (Ioo a b)) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo a b → DifferentiableAt ℝ f t := by
  by_cases hab : a < b
  · let r : ℕ → ℝ := fun n => (b - a) / (2 * ((n : ℝ) + 2))
    let an : ℕ → ℝ := fun n => a + r n
    let bn : ℕ → ℝ := fun n => b - r n
    have hsub : ∀ n : ℕ, Icc (an n) (bn n) ⊆ Ioo a b := fun n t ht => by
      have hr_pos : 0 < r n := by dsimp [r]; positivity
      exact ⟨by dsimp [an] at ht; linarith [ht.1], by dsimp [bn] at ht; linarith [ht.2]⟩
    have han_lt : ∀ n : ℕ, an n < bn n := fun n => by
      dsimp [an, bn, r]
      have : 0 < b - a := sub_pos.mpr hab
      have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : (b - a) / (2 * ((n : ℝ) + 2)) < (b - a) / 2 :=
        div_lt_div_of_pos_left ‹0 < b - a› (by positivity) (by nlinarith)
      linarith
    have hae_n : ∀ n : ℕ, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (an n) (bn n) → DifferentiableAt ℝ f t := by
      intro n
      let g : ℝ → ℝ := fun t => f (projIcc (an n) (bn n) (han_lt n).le t) + (K : ℝ) * t
      have hg_mono : Monotone g := by
        intro s t hst
        let s' := projIcc (an n) (bn n) (han_lt n).le s
        let t' := projIcc (an n) (bn n) (han_lt n).le t
        have hs'_le : (s' : ℝ) ≤ (t' : ℝ) := monotone_projIcc (han_lt n).le hst
        have hdiff_le : (t' : ℝ) - (s' : ℝ) ≤ t - s := by
          have := (LipschitzWith.projIcc (han_lt n).le).dist_le_mul t s
          rw [NNReal.coe_one, one_mul] at this
          have h1 : dist t' s' = (t' : ℝ) - (s' : ℝ) := by
            change |(t' : ℝ) - (s' : ℝ)| = _
            exact abs_of_nonneg (sub_nonneg.mpr hs'_le)
          have h2 : dist t s = t - s := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
          linarith
        have hfl := hf.dist_le_mul s' (hsub n s'.2) t' (hsub n t'.2)
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs'_le), neg_sub] at hfl
        have : f s' - f t' ≤ (K : ℝ) * (t' - s') := (le_abs_self _).trans hfl
        have : (K : ℝ) * ((t' : ℝ) - (s' : ℝ)) ≤ (K : ℝ) * (t - s) :=
          mul_le_mul_of_nonneg_left hdiff_le K.2
        dsimp [g]
        linarith
      filter_upwards [hg_mono.ae_differentiableAt] with t ht hmem
      have hfg : f =ᶠ[𝓝 t] fun s => g s - (K : ℝ) * s := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
        dsimp [g]
        rw [projIcc_of_mem (han_lt n).le (Ioo_subset_Icc_self hs)]
        ring
      exact (ht.sub (differentiableAt_id.const_mul (K : ℝ))).congr_of_eventuallyEq hfg
    filter_upwards [ae_all_iff.mpr hae_n] with t ht hmem
    have hδ : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2)
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (2 * min (t - a) (b - t)))
    have hr_lt : r n < min (t - a) (b - t) := by
      dsimp [r]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (b - a) / (2 * min (t - a) (b - t)) < (n : ℝ) + 2 := by linarith
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * min (t - a) (b - t))).mp h1
      linarith
    exact ht n ⟨by dsimp [an]; linarith [hr_lt.trans_le (min_le_left _ _)],
      by dsimp [bn]; linarith [hr_lt.trans_le (min_le_right _ _)]⟩
  · filter_upwards with t ht
    exact False.elim (hab (ht.1.trans ht.2))

lemma countable_isolated_points_real (S : Set ℝ) :
    {t ∈ S | ∃ ε > 0, ∀ s ∈ S, |s - t| < ε → s = t}.Countable := by
  let I := {t ∈ S | ∃ ε > 0, ∀ s ∈ S, |s - t| < ε → s = t}
  have hex : ∀ t : I, ∃ pq : ℚ × ℚ, (pq.1 : ℝ) < t.1 ∧ (t.1 : ℝ) < pq.2 ∧
      ∀ s ∈ S, (pq.1 : ℝ) < s → s < pq.2 → s = t.1 := by
    rintro ⟨t, htS, ε, hε, huniq⟩
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self t hε)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    refine ⟨(p, q), hp2, hq1, fun s hs hps hsq => huniq s hs ?_⟩
    rw [abs_lt]; constructor <;> linarith
  choose φ hφ using hex
  have hinj : Function.Injective φ := by
    rintro t₁ t₂ heq
    have h1 := hφ t₁
    have h2 := hφ t₂
    rw [heq] at h1
    exact Subtype.ext (h1.2.2 t₂.1 t₂.2.1 h2.1 h2.2.1).symm
  have : Countable I := Function.Injective.countable hinj
  exact Set.to_countable I

lemma measurableSet_diffAt_slice {m : ℕ} (i : Fin m) {Q : Set (Fin m → ℝ)}
    (hQ : IsOpen Q) {f : (Fin m → ℝ) → ℝ} (hf : ContinuousOn f Q) :
    MeasurableSet {x ∈ Q | DifferentiableAt ℝ (fun t : ℝ => f (Function.update x i t)) (x i)} := by
  classical
  let g : (Fin m → ℝ) → ℝ := fun x => if x ∈ Q then f x else 0
  have hg_meas : Measurable g := by
    refine measurable_of_isOpen fun U hU => ?_
    have h2 : g ⁻¹' U = (Q ∩ f ⁻¹' U) ∪ (Qᶜ ∩ (fun _ => (0 : ℝ)) ⁻¹' U) := by
      ext x; by_cases hx : x ∈ Q <;> simp [g, hx]
    rw [h2]
    exact (hf.isOpen_inter_preimage hQ hU).measurableSet.union
      (hQ.measurableSet.compl.inter (measurable_const hU.measurableSet))
  let D (q : ℚ) (x : Fin m → ℝ) : ℝ :=
    (g (Function.update x i (x i + (q : ℝ))) - g x) / (q : ℝ)
  have hD_meas : ∀ q : ℚ, Measurable (D q) := fun q => by
    have hupd : Measurable (fun x : Fin m → ℝ => Function.update x i (x i + (q : ℝ))) :=
      measurable_pi_lambda _ fun j => by
        by_cases hji : j = i
        · subst hji
          have heq_f : (fun x : Fin m → ℝ => Function.update x j (x j + (q : ℝ)) j) =
              fun x : Fin m → ℝ => x j + (q : ℝ) := funext fun x => Function.update_self j _ x
          rw [heq_f]
          exact (measurable_pi_apply j).add measurable_const
        · have heq_f : (fun x : Fin m → ℝ => Function.update x i (x i + (q : ℝ)) j) =
              fun x : Fin m → ℝ => x j := funext fun x => Function.update_of_ne hji _ x
          rw [heq_f]
          exact measurable_pi_apply j
    exact ((hg_meas.comp hupd).sub hg_meas).div_const (q : ℝ)
  let C : Set (Fin m → ℝ) :=
    Q ∩ ⋂ n : ℕ, ⋃ k : ℕ, ⋂ q₁ : ℚ, ⋂ q₂ : ℚ,
      if (q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ |(q₁ : ℝ)| < 1 / ((k : ℝ) + 1) ∧ |(q₂ : ℝ)| < 1 / ((k : ℝ) + 1))
      then {x | |D q₁ x - D q₂ x| ≤ 1 / ((n : ℝ) + 1)}
      else univ
  have hC_meas : MeasurableSet C := by
    refine hQ.measurableSet.inter (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
      MeasurableSet.iInter fun q₁ => MeasurableSet.iInter fun q₂ => ?_)
    split_ifs
    · exact measurableSet_le ((hD_meas q₁).sub (hD_meas q₂)).abs measurable_const
    · exact MeasurableSet.univ
  have heq : {x ∈ Q | DifferentiableAt ℝ (fun t : ℝ => f (Function.update x i t)) (x i)} = C := by
    ext x
    constructor
    · rintro ⟨hxQ, hdiff⟩
      refine ⟨hxQ, mem_iInter.mpr fun n => ?_⟩
      have hupd_mem : ∀ᶠ t : ℝ in 𝓝 (x i), Function.update x i t ∈ Q := by
        have hc : Continuous (fun t : ℝ => Function.update x i t) :=
          continuous_pi fun j => by
            by_cases hji : j = i
            · subst hji
              have : (fun t : ℝ => Function.update x j t j) = id :=
                funext fun t => Function.update_self j t x
              rw [this]; exact continuous_id
            · have : (fun t : ℝ => Function.update x i t j) = fun _ => x j :=
                funext fun t => Function.update_of_ne hji t x
              rw [this]; exact continuous_const
        have h0 : Function.update x i (x i) = x := by simp
        exact hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact hQ.mem_nhds hxQ)
      let d := deriv (fun t : ℝ => f (Function.update x i t)) (x i)
      have hslope := hdiff.hasDerivAt.tendsto_slope_zero
      have hε : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      have hev := (Metric.tendsto_nhds.mp hslope _ hε).and
        (show ∀ᶠ h : ℝ in 𝓝[≠] 0, Function.update x i (x i + h) ∈ Q by
          have hc : Continuous (fun h : ℝ => x i + h) := continuous_const.add continuous_id
          have h0 : x i + (0 : ℝ) = x i := add_zero _
          have ht : Tendsto (fun h : ℝ => x i + h) (𝓝[≠] 0) (𝓝 (x i)) :=
            (h0 ▸ hc.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
          exact ht.eventually hupd_mem)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
      refine mem_iUnion.mpr ⟨k, mem_iInter.mpr fun q₁ => mem_iInter.mpr fun q₂ => ?_⟩
      split_ifs with hcond
      · rcases hcond with ⟨hq₁_ne, hq₂_ne, hq₁_lt, hq₂_lt⟩
        have hle_δ : 1 / ((k : ℝ) + 1) ≤ δ := by
          have hk' : 1 / δ < (k : ℝ) + 1 := by linarith
          rw [div_le_iff₀ (by positivity)]
          have := (div_lt_iff₀ hδ_pos).mp hk'
          linarith
        have h1 := hδ_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hq₁_lt.trans_le hle_δ,
          Rat.cast_ne_zero.mpr hq₁_ne⟩
        have h2 := hδ_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hq₂_lt.trans_le hle_δ,
          Rat.cast_ne_zero.mpr hq₂_ne⟩
        have hD1 : D q₁ x = (q₁ : ℝ)⁻¹ • (f (Function.update x i (x i + (q₁ : ℝ))) -
            f (Function.update x i (x i))) := by
          simp [D, g, hxQ, h1.2, div_eq_inv_mul]
        have hD2 : D q₂ x = (q₂ : ℝ)⁻¹ • (f (Function.update x i (x i + (q₂ : ℝ))) -
            f (Function.update x i (x i))) := by
          simp [D, g, hxQ, h2.2, div_eq_inv_mul]
        rw [mem_ofPred_eq, hD1, hD2]
        have h1' : |(q₁ : ℝ)⁻¹ • (f (Function.update x i (x i + (q₁ : ℝ))) -
            f (Function.update x i (x i))) - d| < 1 / (2 * ((n : ℝ) + 1)) := by
          simpa [Real.dist_eq] using h1.1
        have h2' : |(q₂ : ℝ)⁻¹ • (f (Function.update x i (x i + (q₂ : ℝ))) -
            f (Function.update x i (x i))) - d| < 1 / (2 * ((n : ℝ) + 1)) := by
          simpa [Real.dist_eq] using h2.1
        calc |(q₁ : ℝ)⁻¹ • (f (Function.update x i (x i + (q₁ : ℝ))) - f (Function.update x i (x i))) -
              (q₂ : ℝ)⁻¹ • (f (Function.update x i (x i + (q₂ : ℝ))) - f (Function.update x i (x i)))|
            ≤ |(q₁ : ℝ)⁻¹ • (f (Function.update x i (x i + (q₁ : ℝ))) - f (Function.update x i (x i))) - d| +
              |(q₂ : ℝ)⁻¹ • (f (Function.update x i (x i + (q₂ : ℝ))) - f (Function.update x i (x i))) - d| := by
                simpa [sub_sub_sub_cancel_right, abs_sub_comm] using
                  abs_sub_le _ d _
          _ ≤ 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := add_le_add h1'.le h2'.le
          _ = 1 / ((n : ℝ) + 1) := by field_simp; ring
      · exact mem_univ _
    · rintro ⟨hxQ, hC⟩
      refine ⟨hxQ, ?_⟩
      -- By Cauchy completeness of ℝ and continuity of f on Q, rational slopes converge to d,
      -- and by continuity of f the real slope converges to the same d.
      have hupd_mem : ∀ᶠ h : ℝ in 𝓝 0, Function.update x i (x i + h) ∈ Q := by
        have hc : Continuous (fun h : ℝ => Function.update x i (x i + h)) :=
          continuous_pi fun j => by
            by_cases hji : j = i
            · subst hji
              have : (fun h : ℝ => Function.update x j (x j + h) j) = fun h => x j + h :=
                funext fun h => Function.update_self j _ x
              rw [this]; exact continuous_const.add continuous_id
            · have : (fun h : ℝ => Function.update x i (x i + h) j) = fun _ => x j :=
                funext fun h => Function.update_of_ne hji _ x
              rw [this]; exact continuous_const
        have h0 : Function.update x i (x i + (0 : ℝ)) = x := by simp
        exact hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact hQ.mem_nhds hxQ)
      obtain ⟨δ₀, hδ₀_pos, hδ₀_Q⟩ := Metric.mem_nhds_iff.mp hupd_mem
      have hcauchy : ∀ ε > 0, ∃ δ > 0, δ ≤ δ₀ ∧ ∀ h₁ h₂ : ℝ, h₁ ≠ 0 → h₂ ≠ 0 →
          |h₁| < δ → |h₂| < δ →
          |(f (Function.update x i (x i + h₁)) - f x) / h₁ -
           (f (Function.update x i (x i + h₂)) - f x) / h₂| ≤ ε := by
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have hn_le : 1 / ((n : ℝ) + 1) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_lt_iff₀ hε).mp (show 1 / ε < (n : ℝ) + 1 by linarith)
          linarith
        obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hC n)
        let δ := min δ₀ (1 / ((k : ℝ) + 1))
        refine ⟨δ, lt_min hδ₀_pos (by positivity), min_le_left _ _, fun h₁ h₂ hh₁ hh₂ ha₁ ha₂ => ?_⟩
        -- Approximate h₁, h₂ by nonzero rationals q₁, q₂ using continuity of f
        have hrat_approx : ∀ h : ℝ, h ≠ 0 → |h| < δ → ∀ η > 0,
            ∃ q : ℚ, q ≠ 0 ∧ |(q : ℝ)| < 1 / ((k : ℝ) + 1) ∧
              |D q x - (f (Function.update x i (x i + h)) - f x) / h| < η := by
          intro h hh ha η hη
          have hmem_h : Function.update x i (x i + h) ∈ Q :=
            hδ₀_Q (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact ha.trans_le (min_le_left _ _))
          have hcont_s : ContinuousAt (fun r : ℝ => (f (Function.update x i (x i + r)) - f x) / r) h := by
            have hc1 : Continuous (fun r : ℝ => Function.update x i (x i + r)) :=
              continuous_pi fun j => by
                by_cases hji : j = i
                · subst hji
                  have : (fun r : ℝ => Function.update x j (x j + r) j) = fun r => x j + r :=
                    funext fun r => Function.update_self j _ x
                  rw [this]; exact continuous_const.add continuous_id
                · have : (fun r : ℝ => Function.update x i (x i + r) j) = fun _ => x j :=
                    funext fun r => Function.update_of_ne hji _ x
                  rw [this]; exact continuous_const
            have hcf : ContinuousAt (fun r : ℝ => f (Function.update x i (x i + r))) h :=
              ContinuousAt.comp (g := f) (f := fun r : ℝ => Function.update x i (x i + r))
                (hf.continuousAt (hQ.mem_nhds hmem_h)) hc1.continuousAt
            exact (hcf.sub continuousAt_const).div continuousAt_id hh
          have hev_s : ∀ᶠ r : ℝ in 𝓝 h,
              r ≠ 0 ∧ |r| < δ ∧
              |(f (Function.update x i (x i + r)) - f x) / r -
               (f (Function.update x i (x i + h)) - f x) / h| < η :=
            Filter.Eventually.and (isOpen_ne.mem_nhds hh)
              (Filter.Eventually.and
                (continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds ha))
                (Metric.tendsto_nhds.mp hcont_s η hη))
          obtain ⟨ρ', hρ'_pos, hρ'_sub⟩ := Metric.mem_nhds_iff.mp hev_s
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show h - ρ' < h + ρ' by linarith)
          have hq_ball : (q : ℝ) ∈ Metric.ball h ρ' := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
          obtain ⟨hq_ne, hq_abs, hq_close⟩ := hρ'_sub hq_ball
          have hq_Q : Function.update x i (x i + (q : ℝ)) ∈ Q :=
            hδ₀_Q (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hq_abs.trans_le (min_le_left _ _))
          refine ⟨q, Rat.cast_ne_zero.mp hq_ne, hq_abs.trans_le (min_le_right _ _), ?_⟩
          simpa [D, g, hxQ, hq_Q] using hq_close
        refine le_of_forall_pos_le_add fun η hη => ?_
        obtain ⟨q₁, hq₁_ne, hq₁_lt, hq₁_c⟩ := hrat_approx h₁ hh₁ ha₁ (η / 2) (half_pos hη)
        obtain ⟨q₂, hq₂_ne, hq₂_lt, hq₂_c⟩ := hrat_approx h₂ hh₂ ha₂ (η / 2) (half_pos hη)
        have hq_bd := mem_iInter.mp (mem_iInter.mp hk q₁) q₂
        rw [if_pos ⟨hq₁_ne, hq₂_ne, hq₁_lt, hq₂_lt⟩] at hq_bd
        change |D q₁ x - D q₂ x| ≤ 1 / ((n : ℝ) + 1) at hq_bd
        calc |(f (Function.update x i (x i + h₁)) - f x) / h₁ -
              (f (Function.update x i (x i + h₂)) - f x) / h₂|
            ≤ |(f (Function.update x i (x i + h₁)) - f x) / h₁ - D q₁ x| +
              |D q₁ x - D q₂ x| +
              |D q₂ x - (f (Function.update x i (x i + h₂)) - f x) / h₂| := by
                have := abs_sub_le ((f (Function.update x i (x i + h₁)) - f x) / h₁) (D q₁ x)
                  ((f (Function.update x i (x i + h₂)) - f x) / h₂)
                have := abs_sub_le (D q₁ x) (D q₂ x)
                  ((f (Function.update x i (x i + h₂)) - f x) / h₂)
                linarith
          _ ≤ η / 2 + 1 / ((n : ℝ) + 1) + η / 2 := by
                have h1' : |(f (Function.update x i (x i + h₁)) - f x) / h₁ - D q₁ x| < η / 2 := by
                  rwa [abs_sub_comm]
                have h2' : |D q₂ x - (f (Function.update x i (x i + h₂)) - f x) / h₂| < η / 2 :=
                  hq₂_c
                linarith [h1'.le, hq_bd, h2'.le]
          _ ≤ ε + η := by linarith
      have hcf_map : Cauchy (Filter.map (fun h : ℝ => (f (Function.update x i (x i + h)) - f x) / h)
          (𝓝[≠] 0)) := by
        rw [Metric.cauchy_iff]
        refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
        obtain ⟨δ, hδ_pos, _, hbd⟩ := hcauchy (ε / 2) (half_pos hε)
        refine ⟨(fun h : ℝ => (f (Function.update x i (x i + h)) - f x) / h) ''
          (Metric.ball (0 : ℝ) δ \ {0}), ?_, ?_⟩
        · exact Filter.image_mem_map (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hδ_pos) {0})
        · rintro _ ⟨h₁, ⟨hb₁, hn₁⟩, rfl⟩ _ ⟨h₂, ⟨hb₂, hn₂⟩, rfl⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb₁ hb₂
          rw [Real.dist_eq]
          exact (hbd h₁ h₂ hn₁ hn₂ hb₁ hb₂).trans_lt (half_lt_self hε)
      obtain ⟨d, hd⟩ := CompleteSpace.complete hcf_map
      have hhd : HasDerivAt (fun h : ℝ => f (Function.update x i (x i + h))) d 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        refine Filter.Tendsto.congr (fun h => ?_) hd
        simp [div_eq_inv_mul]
      have hsub_d : HasDerivAt (fun t : ℝ => t - x i) 1 (x i) :=
        ((hasDerivAt_id (x i)).sub (hasDerivAt_const (x i) (x i))).congr_deriv (sub_zero 1)
      have hhd' : HasDerivAt (fun h : ℝ => f (Function.update x i (x i + h))) d (x i - x i) := by
        simpa [sub_self] using hhd
      have hcomp := HasDerivAt.comp (h := fun t : ℝ => t - x i)
        (h₂ := fun h : ℝ => f (Function.update x i (x i + h))) (x i) hhd' hsub_d
      have hfn : (fun t : ℝ => f (Function.update x i (x i + (t - x i)))) =
          fun t : ℝ => f (Function.update x i t) := funext fun t => by simp
      rw [Function.comp_def, hfn, mul_one] at hcomp
      exact hcomp.differentiableAt
  rw [heq]; exact hC_meas

lemma measurableSet_isolated_slice {m : ℕ} (i : Fin m) {Q : Set (Fin m → ℝ)}
    (hQ : IsOpen Q) {h : (Fin m → ℝ) → ℝ} (hh : ContinuousOn h Q) :
    MeasurableSet {x ∈ Q | h x = 0 ∧ ∃ ε > 0, ∀ s : ℝ,
      Function.update x i s ∈ Q → h (Function.update x i s) = 0 → |s - x i| < ε → s = x i} := by
  classical
  let g : (Fin m → ℝ) → ℝ := fun x => if x ∈ Q then h x else 0
  have hg_meas : Measurable g := by
    refine measurable_of_isOpen fun U hU => ?_
    have h2 : g ⁻¹' U = (Q ∩ h ⁻¹' U) ∪ (Qᶜ ∩ (fun _ => (0 : ℝ)) ⁻¹' U) := by
      ext x; by_cases hx : x ∈ Q <;> simp [g, hx]
    rw [h2]
    exact (hh.isOpen_inter_preimage hQ hU).measurableSet.union
      (hQ.measurableSet.compl.inter (measurable_const hU.measurableSet))
  let C : Set (Fin m → ℝ) :=
    Q ∩ {x | g x = 0} ∩
      ⋃ p : ℚ, ⋃ q : ℚ,
        {x | (p : ℝ) < x i ∧ x i < (q : ℝ)} ∩
          ⋂ r : ℕ, ⋃ j : ℕ, ⋂ s : ℚ,
            {x | (p : ℝ) + 1 / ((r : ℝ) + 1) ≤ (s : ℝ) →
                 (s : ℝ) ≤ (q : ℝ) - 1 / ((r : ℝ) + 1) →
                 1 / ((r : ℝ) + 1) ≤ |(s : ℝ) - x i| →
                 Function.update x i (s : ℝ) ∈ Q →
                 1 / ((j : ℝ) + 1) ≤ |g (Function.update x i (s : ℝ))|}
  have hC_meas : MeasurableSet C := by
    refine (hQ.measurableSet.inter (measurableSet_eq_fun hg_meas measurable_const)).inter ?_
    refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => ?_
    refine ((measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)).inter ?_
    refine MeasurableSet.iInter fun r => MeasurableSet.iUnion fun j => MeasurableSet.iInter fun s => ?_
    have hupd : Measurable (fun x : Fin m → ℝ => Function.update x i (s : ℝ)) :=
      measurable_pi_lambda _ fun k => by
        by_cases hki : k = i
        · subst hki; simp [measurable_const]
        · simpa [hki] using measurable_pi_apply k
    by_cases hspq : (p : ℝ) + 1 / ((r : ℝ) + 1) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (q : ℝ) - 1 / ((r : ℝ) + 1)
    · have heq_s : {x : Fin m → ℝ | (p : ℝ) + 1 / ((r : ℝ) + 1) ≤ (s : ℝ) →
          (s : ℝ) ≤ (q : ℝ) - 1 / ((r : ℝ) + 1) →
          1 / ((r : ℝ) + 1) ≤ |(s : ℝ) - x i| →
          Function.update x i (s : ℝ) ∈ Q →
          1 / ((j : ℝ) + 1) ≤ |g (Function.update x i (s : ℝ))|} =
          {x | 1 / ((r : ℝ) + 1) ≤ |(s : ℝ) - x i|}ᶜ ∪
            ((fun x : Fin m → ℝ => Function.update x i (s : ℝ)) ⁻¹' Q)ᶜ ∪
            {x | 1 / ((j : ℝ) + 1) ≤ |g (Function.update x i (s : ℝ))|} := by
        ext x
        simp only [one_div] at hspq
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, hspq.1, hspq.2,
          one_div, imp_iff_not_or, not_le]
        tauto
      rw [heq_s]
      have hupd_pre : MeasurableSet ((fun x : Fin m → ℝ => Function.update x i (s : ℝ)) ⁻¹' Q) :=
        hupd hQ.measurableSet
      exact ((measurableSet_le measurable_const
        (measurable_const.sub (measurable_pi_apply i)).abs).compl.union
        hupd_pre.compl).union
        (measurableSet_le measurable_const (hg_meas.comp hupd).abs)
    · have heq_s : {x : Fin m → ℝ | (p : ℝ) + 1 / ((r : ℝ) + 1) ≤ (s : ℝ) →
          (s : ℝ) ≤ (q : ℝ) - 1 / ((r : ℝ) + 1) →
          1 / ((r : ℝ) + 1) ≤ |(s : ℝ) - x i| →
          Function.update x i (s : ℝ) ∈ Q →
          1 / ((j : ℝ) + 1) ≤ |g (Function.update x i (s : ℝ))|} = univ := by
        ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro h1 h2; exact False.elim (hspq ⟨h1, h2⟩)
      rw [heq_s]; exact MeasurableSet.univ
  have heq : {x ∈ Q | h x = 0 ∧ ∃ ε > 0, ∀ s : ℝ,
      Function.update x i s ∈ Q → h (Function.update x i s) = 0 → |s - x i| < ε → s = x i} = C := by
    ext x; constructor
    · rintro ⟨hxQ, hxh, ε, hε, huniq⟩
      have hupd_Q : ∀ᶠ t : ℝ in 𝓝 (x i), Function.update x i t ∈ Q := by
        have hc : Continuous (fun t : ℝ => Function.update x i t) :=
          continuous_pi fun j => by
            by_cases hji : j = i
            · subst hji
              have : (fun t : ℝ => Function.update x j t j) = id :=
                funext fun t => Function.update_self j t x
              rw [this]; exact continuous_id
            · have : (fun t : ℝ => Function.update x i t j) = fun _ => x j :=
                funext fun t => Function.update_of_ne hji t x
              rw [this]; exact continuous_const
        have h0 : Function.update x i (x i) = x := by simp
        exact hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact hQ.mem_nhds hxQ)
      obtain ⟨δ, hδ_pos, hδ_Q⟩ := Metric.mem_nhds_iff.mp hupd_Q
      let ε' := min ε δ
      have hε'_pos : 0 < ε' := lt_min hε hδ_pos
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self (x i) hε'_pos)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (x i) hε'_pos)
      refine ⟨⟨hxQ, by simp [g, hxQ, hxh]⟩, mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨q, ⟨hp2, hq1⟩, ?_⟩⟩⟩
      refine mem_iInter.mpr fun r => ?_
      let K : Set ℝ := {s : ℝ | (p : ℝ) + 1 / ((r : ℝ) + 1) ≤ s ∧
        s ≤ (q : ℝ) - 1 / ((r : ℝ) + 1) ∧ 1 / ((r : ℝ) + 1) ≤ |s - x i|}
      have hK_compact : IsCompact K := by
        refine (isCompact_Icc (a := (p : ℝ)) (b := (q : ℝ))).of_isClosed_subset ?_ ?_
        · exact (isClosed_le continuous_const continuous_id).inter
            ((isClosed_le continuous_id continuous_const).inter
              (isClosed_le continuous_const (continuous_id.sub continuous_const).abs))
        · intro s ⟨h1, h2, _⟩
          have hr_pos : 0 < 1 / ((r : ℝ) + 1) := by positivity
          exact ⟨by linarith, by linarith⟩
      have hK_pos : ∀ s ∈ K, 0 < |h (Function.update x i s)| := by
        intro s ⟨h1, h2, h3⟩
        have hr_pos : 0 < 1 / ((r : ℝ) + 1) := by positivity
        have habs : |s - x i| < ε' := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hs_Q : Function.update x i s ∈ Q :=
          hδ_Q (by rw [Metric.mem_ball, Real.dist_eq]; exact habs.trans_le (min_le_right _ _))
        have hs_ne : s ≠ x i := by
          intro h0; rw [h0, sub_self, abs_zero] at h3; linarith
        exact abs_pos.mpr fun h0 => hs_ne (huniq s hs_Q h0 (habs.trans_le (min_le_left _ _)))
      by_cases hKne : K.Nonempty
      · have hcontK : ContinuousOn (fun s : ℝ => |h (Function.update x i s)|) K := by
          refine ContinuousOn.abs (hh.comp ?_ ?_)
          · exact (continuous_pi fun j => by
              by_cases hji : j = i
              · subst hji
                have : (fun t : ℝ => Function.update x j t j) = id :=
                  funext fun t => Function.update_self j t x
                rw [this]; exact continuous_id
              · have : (fun t : ℝ => Function.update x i t j) = fun _ => x j :=
                  funext fun t => Function.update_of_ne hji t x
                rw [this]; exact continuous_const).continuousOn
          · intro s ⟨h1, h2, _⟩
            have hr_pos : 0 < 1 / ((r : ℝ) + 1) := by positivity
            have habs : |s - x i| < ε' := abs_lt.mpr ⟨by linarith, by linarith⟩
            exact hδ_Q (by rw [Metric.mem_ball, Real.dist_eq]; exact habs.trans_le (min_le_right _ _))
        obtain ⟨s₀, hs₀K, hs₀min⟩ := hK_compact.exists_isMinOn hKne hcontK
        obtain ⟨j, hj⟩ := exists_nat_gt (1 / |h (Function.update x i s₀)|)
        refine mem_iUnion.mpr ⟨j, mem_iInter.mpr fun s => ?_⟩
        intro hs1 hs2 hs3 hsQ
        have hmin_le := hs₀min ⟨hs1, hs2, hs3⟩
        have hj_le : 1 / ((j : ℝ) + 1) ≤ |h (Function.update x i s₀)| := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_lt_iff₀ (hK_pos s₀ hs₀K)).mp (show 1 / |h (Function.update x i s₀)| < (j : ℝ) + 1 by linarith)
          linarith
        simpa [g, hsQ] using hj_le.trans hmin_le
      · refine mem_iUnion.mpr ⟨0, mem_iInter.mpr fun s => ?_⟩
        intro hs1 hs2 hs3 _
        exact False.elim (hKne ⟨s, hs1, hs2, hs3⟩)
    · rintro ⟨⟨hxQ, hxg⟩, hU⟩
      have hxh : h x = 0 := by simpa [g, hxQ] using hxg
      obtain ⟨p, hp⟩ := mem_iUnion.mp hU
      obtain ⟨q, ⟨hp_lt, hq_lt⟩, hI⟩ := mem_iUnion.mp hp
      let ε := min (x i - (p : ℝ)) ((q : ℝ) - x i)
      have hε_pos : 0 < ε := lt_min (sub_pos.mpr hp_lt) (sub_pos.mpr hq_lt)
      refine ⟨hxQ, hxh, ε, hε_pos, fun s hsQ hsh hlt => ?_⟩
      by_contra hne
      have hsp : (p : ℝ) < s := by linarith [(abs_lt.mp hlt).1, min_le_left (x i - (p : ℝ)) ((q : ℝ) - x i)]
      have hsq : s < (q : ℝ) := by linarith [(abs_lt.mp hlt).2, min_le_right (x i - (p : ℝ)) ((q : ℝ) - x i)]
      have hgap : 0 < min (min (s - (p : ℝ)) ((q : ℝ) - s)) |s - x i| :=
        lt_min (lt_min (sub_pos.mpr hsp) (sub_pos.mpr hsq)) (abs_pos.mpr (sub_ne_zero.mpr hne))
      obtain ⟨r, hr⟩ := exists_nat_gt (1 / min (min (s - (p : ℝ)) ((q : ℝ) - s)) |s - x i|)
      have hr_lt : 1 / ((r : ℝ) + 1) < min (min (s - (p : ℝ)) ((q : ℝ) - s)) |s - x i| := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hgap).mp (show 1 / _ < (r : ℝ) + 1 by linarith)
        linarith
      obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hI r)
      have hupd_c : ContinuousAt (fun t : ℝ => h (Function.update x i t)) s := by
        have hc : Continuous (fun t : ℝ => Function.update x i t) :=
          continuous_pi fun k => by
            by_cases hki : k = i
            · subst hki
              have : (fun t : ℝ => Function.update x k t k) = id :=
                funext fun t => Function.update_self k t x
              rw [this]; exact continuous_id
            · have : (fun t : ℝ => Function.update x i t k) = fun _ => x k :=
                funext fun t => Function.update_of_ne hki t x
              rw [this]; exact continuous_const
        exact ContinuousAt.comp (g := h) (f := fun t : ℝ => Function.update x i t)
          (hh.continuousAt (hQ.mem_nhds hsQ)) hc.continuousAt
      have hev_Q : ∀ᶠ t : ℝ in 𝓝 s, Function.update x i t ∈ Q := by
        have hc : Continuous (fun t : ℝ => Function.update x i t) :=
          continuous_pi fun k => by
            by_cases hki : k = i
            · subst hki
              have : (fun t : ℝ => Function.update x k t k) = id :=
                funext fun t => Function.update_self k t x
              rw [this]; exact continuous_id
            · have : (fun t : ℝ => Function.update x i t k) = fun _ => x k :=
                funext fun t => Function.update_of_ne hki t x
              rw [this]; exact continuous_const
        exact hc.continuousAt.preimage_mem_nhds (hQ.mem_nhds hsQ)
      have hev_l : ∀ᶠ t : ℝ in 𝓝 s, (p : ℝ) + 1 / ((r : ℝ) + 1) < t :=
        Ioi_mem_nhds (by linarith [hr_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))])
      have hev_r : ∀ᶠ t : ℝ in 𝓝 s, t < (q : ℝ) - 1 / ((r : ℝ) + 1) :=
        Iio_mem_nhds (by linarith [hr_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))])
      have hev_a : ∀ᶠ t : ℝ in 𝓝 s, 1 / ((r : ℝ) + 1) < |t - x i| :=
        (continuous_id.sub continuous_const).abs.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (hr_lt.trans_le (min_le_right _ _)))
      have hev_h : ∀ᶠ t : ℝ in 𝓝 s, |h (Function.update x i t)| < 1 / ((j : ℝ) + 1) := by
        have h0 : |h (Function.update x i s)| = 0 := by simp [hsh]
        exact hupd_c.abs.preimage_mem_nhds (by
          rw [h0]; exact Iio_mem_nhds (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity))
      obtain ⟨ρ', hρ'_pos, hρ'_sub⟩ := Metric.mem_nhds_iff.mp
        (hev_Q.and (hev_l.and (hev_r.and (hev_a.and hev_h))))
      obtain ⟨sq, hsq1, hsq2⟩ := exists_rat_btwn (show s - ρ' < s + ρ' by linarith)
      obtain ⟨hsQ', h1', h2', h3', h4'⟩ := hρ'_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      have hge := mem_iInter.mp hj sq h1'.le h2'.le h3'.le hsQ'
      have hge' : 1 / ((j : ℝ) + 1) ≤ |h (Function.update x i (sq : ℝ))| := by
        simpa [g, hsQ'] using hge
      linarith
  rw [heq]; exact hC_meas

lemma volume_eq_zero_of_no_common_partials
    {m : ℕ} (hm : 1 ≤ m) {c : Fin m → ℝ} {ρ : ℝ} (_hρ : 0 < ρ)
    {f_a f_b : (Fin m → ℝ) → ℝ} {K : NNReal}
    (hfa_lip : LipschitzOnWith K f_a {x | ∀ i, x i ∈ Ioo (c i - ρ) (c i + ρ)})
    (hfb_lip : LipschitzOnWith K f_b {x | ∀ i, x i ∈ Ioo (c i - ρ) (c i + ρ)})
    {E : Set (Fin m → ℝ)}
    (hE_sub : E ⊆ {x | ∀ i, x i ∈ Ioo (c i - ρ) (c i + ρ)})
    (hE_eq : ∀ x ∈ E, f_a x = f_b x)
    (hno : ∀ x ∈ E, ¬ ∀ i : Fin m, ∃ d : ℝ,
      HasDerivAt (fun t : ℝ => f_a (Function.update x i (x i + t))) d 0 ∧
      HasDerivAt (fun t : ℝ => f_b (Function.update x i (x i + t))) d 0) :
    volume E = 0 := by
  let Q : Set (Fin m → ℝ) := {x | ∀ i, x i ∈ Ioo (c i - ρ) (c i + ρ)}
  have hQ_open : IsOpen Q := by
    have : Q = ⋂ i : Fin m, (fun x : Fin m → ℝ => x i) ⁻¹' Ioo (c i - ρ) (c i + ρ) := by
      ext x; simp [Q]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  let h : (Fin m → ℝ) → ℝ := fun x => f_a x - f_b x
  have hh_cont : ContinuousOn h Q := hfa_lip.continuousOn.sub hfb_lip.continuousOn
  let BadA (i : Fin m) : Set (Fin m → ℝ) :=
    {x ∈ Q | ¬ DifferentiableAt ℝ (fun t => f_a (Function.update x i t)) (x i)}
  let BadB (i : Fin m) : Set (Fin m → ℝ) :=
    {x ∈ Q | ¬ DifferentiableAt ℝ (fun t => f_b (Function.update x i t)) (x i)}
  let BadIso (i : Fin m) : Set (Fin m → ℝ) :=
    {x ∈ Q | h x = 0 ∧ ∃ ε > 0, ∀ s : ℝ,
      Function.update x i s ∈ Q → h (Function.update x i s) = 0 → |s - x i| < ε → s = x i}
  have hE_cov : E ⊆ ⋃ i : Fin m, (BadA i ∪ BadB i ∪ BadIso i) := by
    intro x hx
    have hxQ : x ∈ Q := hE_sub hx
    have hxh : h x = 0 := sub_eq_zero.mpr (hE_eq x hx)
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    refine hno x hx fun i => ?_
    have hi := hnot i
    simp only [mem_union, not_or] at hi
    have hda : DifferentiableAt ℝ (fun t => f_a (Function.update x i t)) (x i) := by
      by_contra hnd; exact hi.1.1 ⟨hxQ, hnd⟩
    have hdb : DifferentiableAt ℝ (fun t => f_b (Function.update x i t)) (x i) := by
      by_contra hnd; exact hi.1.2 ⟨hxQ, hnd⟩
    have hniso : ∀ ε > 0, ∃ s : ℝ, Function.update x i s ∈ Q ∧
        h (Function.update x i s) = 0 ∧ |s - x i| < ε ∧ s ≠ x i := by
      by_contra hno_acc
      push Not at hno_acc
      exact hi.2 ⟨hxQ, hxh, hno_acc⟩
    let d_a := deriv (fun t => f_a (Function.update x i t)) (x i)
    let d_b := deriv (fun t => f_b (Function.update x i t)) (x i)
    have hda' : HasDerivAt (fun t : ℝ => f_a (Function.update x i (x i + t))) d_a 0 := by
      have hadd_d : HasDerivAt (fun t : ℝ => x i + t) 1 0 :=
        ((hasDerivAt_const (0 : ℝ) (x i)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (zero_add 1)
      have hda0 : HasDerivAt (fun t : ℝ => f_a (Function.update x i t)) d_a (x i + 0) := by
        rw [add_zero]; exact hda.hasDerivAt
      simpa [Function.comp_def, mul_one] using hda0.comp (0 : ℝ) hadd_d
    have hdb' : HasDerivAt (fun t : ℝ => f_b (Function.update x i (x i + t))) d_b 0 := by
      have hadd_d : HasDerivAt (fun t : ℝ => x i + t) 1 0 :=
        ((hasDerivAt_const (0 : ℝ) (x i)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (zero_add 1)
      have hdb0 : HasDerivAt (fun t : ℝ => f_b (Function.update x i t)) d_b (x i + 0) := by
        rw [add_zero]; exact hdb.hasDerivAt
      simpa [Function.comp_def, mul_one] using hdb0.comp (0 : ℝ) hadd_d
    have hdh : HasDerivAt (fun t : ℝ => h (Function.update x i (x i + t))) (d_a - d_b) 0 :=
      hda'.sub hdb'
    have hseq : ∃ s : ℕ → ℝ, (∀ n, s n ≠ 0) ∧ Tendsto s atTop (𝓝 0) ∧
        ∀ n, h (Function.update x i (x i + s n)) = 0 := by
      have hex_n : ∀ n : ℕ, ∃ t : ℝ, Function.update x i t ∈ Q ∧
          h (Function.update x i t) = 0 ∧ |t - x i| < 1 / ((n : ℝ) + 1) ∧ t ≠ x i :=
        fun n => hniso _ (by positivity)
      choose t ht using hex_n
      refine ⟨fun n => t n - x i, fun n => sub_ne_zero.mpr (ht n).2.2.2, ?_, fun n => ?_⟩
      · exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => (ht n).2.2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
      · simpa using (ht n).2.1
    obtain ⟨s, hs_ne, hs_tend, hs_zero⟩ := hseq
    have hslope := hdh.tendsto_slope_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tend
        (Eventually.of_forall fun n => hs_ne n))
    have hzero_slope : ∀ n : ℕ, (s n)⁻¹ •
        (h (Function.update x i (x i + s n)) - h (Function.update x i (x i + 0))) = 0 := by
      intro n
      have h0_eq : Function.update x i (x i + 0) = x := by simp
      rw [hs_zero n, h0_eq, hxh, sub_self, smul_zero]
    have hdiff_0 : d_a - d_b = 0 :=
      tendsto_nhds_unique hslope (by
        have hconst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
        exact hconst.congr fun n => by
          simp only [Function.comp_apply, zero_add]
          exact (hzero_slope n).symm)
    exact ⟨d_a, hda', (sub_eq_zero.mp hdiff_0) ▸ hdb'⟩
  -- Each BadA i, BadB i, BadIso i has volume 0 by Fubini!
  cases m with
  | zero => omega
  | succ m' =>
    have hslice_zero : ∀ (i : Fin (m' + 1)) (A : Set (Fin (m' + 1) → ℝ)),
        MeasurableSet A →
        (∀ y : Fin m' → ℝ, volume {t : ℝ | (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y) ∈ A} = 0) →
        volume A = 0 := by
      intro i A hAm hslice
      let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) i
      have hprod : volume A = (volume.prod volume) (e.symm ⁻¹' A) := by
        exact (hmp.symm.measure_preimage hAm.nullMeasurableSet).symm
      rw [hprod, Measure.prod_apply_symm (hAm.preimage e.symm.measurable)]
      have hzero_y : ∀ y : Fin m' → ℝ,
          volume ((fun x : ℝ => (x, y)) ⁻¹' (e.symm ⁻¹' A)) = 0 := fun y => hslice y
      rw [lintegral_congr hzero_y, lintegral_zero]
    have hBad_lip_zero : ∀ (i : Fin (m' + 1)) {f : (Fin (m' + 1) → ℝ) → ℝ},
        LipschitzOnWith K f Q →
        volume {x ∈ Q | ¬ DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)} = 0 := by
      intro i f hf
      have hAm : MeasurableSet {x ∈ Q | ¬ DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)} := by
        have heq_d : {x ∈ Q | ¬ DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)} =
            Q \ {x ∈ Q | DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)} := by
          ext x; simp only [mem_ofPred_eq, Set.mem_sdiff]; tauto
        rw [heq_d]
        exact hQ_open.measurableSet.diff (measurableSet_diffAt_slice i hQ_open hf.continuousOn)
      refine hslice_zero i _ hAm ?_
      intro y
      let ψ : ℝ → Fin (m' + 1) → ℝ := fun t =>
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y)
      by_cases hy : ∀ j : Fin m', y j ∈ Ioo (c (i.succAbove j) - ρ) (c (i.succAbove j) + ρ)
      · have hψ_Q : ∀ t : ℝ, ψ t ∈ Q ↔ t ∈ Ioo (c i - ρ) (c i + ρ) := by
          intro t; constructor
          · intro ht; simpa [ψ] using ht i
          · intro ht k
            refine i.succAboveCases ?_ ?_ k
            · simpa [ψ] using ht
            · intro j; simpa [ψ] using hy j
        have hψ_upd : ∀ t s : ℝ, Function.update (ψ t) i s = ψ s := by
          intro t s; ext k
          refine i.succAboveCases ?_ ?_ k <;> simp [ψ]
        have hψ_lip : LipschitzOnWith K (f ∘ ψ) (Ioo (c i - ρ) (c i + ρ)) := by
          refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
          have := hf.dist_le_mul (ψ s) ((hψ_Q s).mpr hs) (ψ t) ((hψ_Q t).mpr ht)
          have hdist : dist (ψ s) (ψ t) = dist s t := by
            refine le_antisymm ?_ ?_
            · refine (dist_pi_le_iff dist_nonneg).mpr fun k => ?_
              refine i.succAboveCases ?_ ?_ k
              · simp [ψ]
              · intro j; simp [ψ]
            · simpa [ψ] using dist_le_pi_dist (ψ s) (ψ t) i
          simpa [hdist] using this
        have hae := ae_differentiableAt_of_lipschitzOn_Ioo hψ_lip
        rw [MeasureTheory.ae_iff] at hae
        refine measure_mono_null (fun t ht => ?_) hae
        simp only [mem_ofPred_eq, Classical.not_imp] at ht ⊢
        refine ⟨(hψ_Q t).mp ht.1, ?_⟩
        have heq_f : (fun s => f (Function.update (ψ t) i s)) = f ∘ ψ :=
          funext fun s => congrArg f (hψ_upd t s)
        have hψi : ψ t i = t := by simp [ψ]
        intro hd
        apply ht.2
        change DifferentiableAt ℝ (fun s => f (Function.update (ψ t) i s)) (ψ t i)
        rwa [heq_f, hψi]
      · refine measure_mono_null (fun t ht => ?_) measure_empty
        exfalso; apply hy; intro j
        simpa [ψ] using ht.1 (i.succAbove j)
    have hBadIso_zero : ∀ i : Fin (m' + 1), volume (BadIso i) = 0 := by
      intro i
      refine hslice_zero i _ (measurableSet_isolated_slice i hQ_open hh_cont) ?_
      intro y
      let ψ : ℝ → Fin (m' + 1) → ℝ := fun t =>
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y)
      let Sy : Set ℝ := {t : ℝ | ψ t ∈ Q ∧ h (ψ t) = 0}
      refine (countable_isolated_points_real Sy).measure_zero volume |>
        measure_mono_null fun t ht => ?_
      have hψ_upd : ∀ s : ℝ, Function.update (ψ t) i s = ψ s := by
        intro s; ext k; refine i.succAboveCases ?_ ?_ k <;> simp [ψ]
      have hψi : ψ t i = t := by simp [ψ]
      refine ⟨⟨ht.1, ht.2.1⟩, ?_⟩
      obtain ⟨ε, hε, huniq⟩ := ht.2.2
      exact ⟨ε, hε, fun s hs hlt => by
        have h := huniq s (by rw [hψ_upd]; exact hs.1) (by rw [hψ_upd]; exact hs.2)
          (by change |s - (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y) i| < ε
              simpa [ψ] using hlt)
        simpa [ψ] using h⟩
    refine measure_mono_null hE_cov ?_
    exact measure_iUnion_null fun i =>
      measure_union_null (measure_union_null (hBad_lip_zero i hfa_lip) (hBad_lip_zero i hfb_lip))
        (hBadIso_zero i)

/-! ### Section 9: Nullity of equidistance bisectors and main theorem -/

lemma bisector_null_of_compact
    {m : ℕ} (hm : 2 ≤ m) {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {a b : M} (hab : a ≠ b) :
    (Measure.hausdorffMeasure (m : ℝ) : Measure M) {x | dist x a = dist x b} = 0 := by
  let E := EuclideanSpace ℝ (Fin m)
  let Bis : Set M := {x | dist x a = dist x b ∧ x ≠ a ∧ x ≠ b}
  have hsing : (Measure.hausdorffMeasure (m : ℝ) : Measure M) ({a, b} : Set M) = 0 := by
    have hnull : NullSingletonClass (Measure.hausdorffMeasure (m : ℝ) : Measure M) :=
      Measure.nullSingletonClass_hausdorff M (by positivity : (0 : ℝ) < m)
    exact measure_union_null (hnull.measure_singleton a) (hnull.measure_singleton b)
  suffices hBis : (Measure.hausdorffMeasure (m : ℝ) : Measure M) Bis = 0 by
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hBis hsing)
    by_cases hxa : x = a
    · exact Or.inr (Or.inl hxa)
    · by_cases hxb : x = b
      · exact Or.inr (Or.inr hxb)
      · exact Or.inl ⟨hx, hxa, hxb⟩
  -- Cover M by finitely many small chart boxes where Bis has null measure
  have hloc : ∀ z : M, ∃ W : Set M, IsOpen W ∧ z ∈ W ∧
      (Measure.hausdorffMeasure (m : ℝ) : Measure M) (W ∩ Bis) = 0 := by
    intro z
    obtain ⟨mc⟩ := exists_manifoldChartData m M z
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_r, hρ₁_sub, K, hK⟩ := chart_symm_lipschitzOn_ball mc
    let e := chartAt E z
    let x₀ : E := e z
    let U : Set M := e.source ∩ e ⁻¹' Metric.ball x₀ mc.data.r
    -- Pick a box Q in (Fin m → ℝ) centered at (equiv x₀) whose image lies in ball x₀ ρ₁
    let c : Fin m → ℝ := fun i => x₀ i
    let ρ : ℝ := ρ₁ / (√(m : ℝ) + 1)
    have hρ_pos : 0 < ρ := by positivity
    let Q : Set (Fin m → ℝ) := {y | ∀ i, y i ∈ Ioo (c i - ρ) (c i + ρ)}
    let toE : (Fin m → ℝ) ≃L[ℝ] E := (EuclideanSpace.equiv (Fin m) ℝ).symm
    have hQ_sub : toE '' Q ⊆ Metric.ball x₀ ρ₁ := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin m, ‖(toE y - x₀) i‖ ^ 2 ≤ (m : ℝ) * ρ ^ 2 := by
        calc ∑ i : Fin m, ‖(toE y - x₀) i‖ ^ 2
            ≤ ∑ _i : Fin m, ρ ^ 2 := Finset.sum_le_sum fun i _ => by
              have hi := hy i
              have : |y i - c i| ≤ ρ := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
              have hsq' : |y i - c i| ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
              change |y i - x₀ i| ^ 2 ≤ ρ ^ 2
              exact hsq'
          _ = (m : ℝ) * ρ ^ 2 := by simp
      calc √(∑ i : Fin m, ‖(toE y - x₀) i‖ ^ 2)
          ≤ √((m : ℝ) * ρ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(m : ℝ) * ρ := by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hρ_pos.le]
        _ < (√(m : ℝ) + 1) * ρ := mul_lt_mul_of_pos_right (lt_add_one _) hρ_pos
        _ = ρ₁ := by dsimp [ρ]; exact mul_div_cancel₀ ρ₁ (by positivity)
    have hQ_open : IsOpen Q := by
      have : Q = ⋂ i : Fin m, (fun y : Fin m → ℝ => y i) ⁻¹' Ioo (c i - ρ) (c i + ρ) := by
        ext y; simp [Q]
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
    let W : Set M := e.source ∩ e ⁻¹' (toE '' Q)
    have hW_open : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source
      (toE.toHomeomorph.isOpenMap Q hQ_open)
    have hzW : z ∈ W := ⟨mem_chart_source E z, ⟨c, fun i => ⟨by linarith, by linarith⟩, by
      ext i; change c i = x₀ i; rfl⟩⟩
    have hW_sub_U : W ⊆ U := fun x hx =>
      ⟨hx.1, Metric.ball_subset_ball hρ₁_r (hQ_sub hx.2)⟩
    let φ : E → M := e.symm
    let f_a : (Fin m → ℝ) → ℝ := fun y => dist (φ (toE y)) a
    let f_b : (Fin m → ℝ) → ℝ := fun y => dist (φ (toE y)) b
    have hK_Q : LipschitzOnWith K φ (toE '' Q) := hK.mono hQ_sub
    let Kf : NNReal := K * ⟨√(m : ℝ), Real.sqrt_nonneg _⟩
    have htoE_lip : ∀ y₁ y₂ : Fin m → ℝ, dist (toE y₁) (toE y₂) ≤ √(m : ℝ) * dist y₁ y₂ := by
      intro y₁ y₂
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin m, ‖(toE y₁ - toE y₂) i‖ ^ 2 ≤ (m : ℝ) * dist y₁ y₂ ^ 2 := by
        calc ∑ i : Fin m, ‖(toE y₁ - toE y₂) i‖ ^ 2
            ≤ ∑ _i : Fin m, dist y₁ y₂ ^ 2 := Finset.sum_le_sum fun i _ => by
              have hi : ‖(toE y₁ - toE y₂) i‖ ≤ dist y₁ y₂ := by
                have h := dist_le_pi_dist y₁ y₂ i
                change |y₁ i - y₂ i| ≤ dist y₁ y₂
                simpa [Real.dist_eq] using h
              exact pow_le_pow_left₀ (norm_nonneg _) hi 2
          _ = (m : ℝ) * dist y₁ y₂ ^ 2 := by simp
      calc √(∑ i : Fin m, ‖(toE y₁ - toE y₂) i‖ ^ 2)
          ≤ √((m : ℝ) * dist y₁ y₂ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = √(m : ℝ) * dist y₁ y₂ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq dist_nonneg]
    have hfa_lip : LipschitzOnWith Kf f_a Q := by
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
      have h1 : dist (f_a y₁) (f_a y₂) ≤ dist (φ (toE y₁)) (φ (toE y₂)) := by
        simpa [Real.dist_eq, f_a] using abs_dist_sub_le (φ (toE y₁)) (φ (toE y₂)) a
      have h2 := hK_Q.dist_le_mul (toE y₁) ⟨y₁, hy₁, rfl⟩ (toE y₂) ⟨y₂, hy₂, rfl⟩
      calc dist (f_a y₁) (f_a y₂)
          ≤ (K : ℝ) * dist (toE y₁) (toE y₂) := h1.trans h2
        _ ≤ (K : ℝ) * (√(m : ℝ) * dist y₁ y₂) := mul_le_mul_of_nonneg_left (htoE_lip y₁ y₂) K.2
        _ = (Kf : ℝ) * dist y₁ y₂ := by change _ = ((K : ℝ) * √(m : ℝ)) * dist y₁ y₂; ring
    have hfb_lip : LipschitzOnWith Kf f_b Q := by
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
      have h1 : dist (f_b y₁) (f_b y₂) ≤ dist (φ (toE y₁)) (φ (toE y₂)) := by
        simpa [Real.dist_eq, f_b] using abs_dist_sub_le (φ (toE y₁)) (φ (toE y₂)) b
      have h2 := hK_Q.dist_le_mul (toE y₁) ⟨y₁, hy₁, rfl⟩ (toE y₂) ⟨y₂, hy₂, rfl⟩
      calc dist (f_b y₁) (f_b y₂)
          ≤ (K : ℝ) * dist (toE y₁) (toE y₂) := h1.trans h2
        _ ≤ (K : ℝ) * (√(m : ℝ) * dist y₁ y₂) := mul_le_mul_of_nonneg_left (htoE_lip y₁ y₂) K.2
        _ = (Kf : ℝ) * dist y₁ y₂ := by change _ = ((K : ℝ) * √(m : ℝ)) * dist y₁ y₂; ring
    let EB : Set (Fin m → ℝ) := {y ∈ Q | φ (toE y) ∈ Bis}
    have hno_common : ∀ y ∈ EB, ¬ ∀ i : Fin m, ∃ d : ℝ,
        HasDerivAt (fun t : ℝ => f_a (Function.update y i (y i + t))) d 0 ∧
        HasDerivAt (fun t : ℝ => f_b (Function.update y i (y i + t))) d 0 := by
      intro y ⟨hyQ, hbis⟩ hpart
      let xE : E := toE y
      let x : M := φ xE
      have hxE_ball : xE ∈ Metric.ball x₀ mc.data.r :=
        Metric.ball_subset_ball hρ₁_r (hQ_sub ⟨y, hyQ, rfl⟩)
      have hxE_Ω : xE ∈ e.target := hρ₁_sub (hQ_sub ⟨y, hyQ, rfl⟩)
      have hxU : x ∈ U := ⟨e.map_target hxE_Ω, by simpa [x, φ, e.right_inv hxE_Ω] using hxE_ball⟩
      have hex_eq : e x = xE := e.right_inv hxE_Ω
      have hda_eq : dist x a = dist x b := hbis.1
      have hxa : a ≠ x := hbis.2.1.symm
      have hxb : b ≠ x := hbis.2.2.symm
      obtain ⟨hd_pos, γ, hγ0, hγd, hγ_min⟩ := exists_unit_speed_minimizer (m := m) hxa
      obtain ⟨hd_pos', η, hη0, hηd, hη_min⟩ := exists_unit_speed_minimizer (m := m) hxb
      let d := dist a x
      have hd_eq : dist b x = d := by rw [dist_comm b x, ← hda_eq, dist_comm x a]
      rw [hd_eq] at hηd hη_min
      -- γ, η are continuous on [0, d], so near d they stay in U
      have hγ_cont : ContinuousOn γ (Icc 0 d) := by
        refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
        simpa [Real.dist_eq] using (hγ_min s hs t ht).le
      have hη_cont : ContinuousOn η (Icc 0 d) := by
        refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
        simpa [Real.dist_eq] using (hη_min s hs t ht).le
      have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hγ_ev : ∀ᶠ t in 𝓝[Icc 0 d] d, γ t ∈ U :=
        (hγ_cont.continuousWithinAt (right_mem_Icc.mpr hd_pos.le)).preimage_mem_nhdsWithin
          (hU_open.mem_nhds (hγd.symm ▸ hxU))
      have hη_ev : ∀ᶠ t in 𝓝[Icc 0 d] d, η t ∈ U :=
        (hη_cont.continuousWithinAt (right_mem_Icc.mpr hd_pos.le)).preimage_mem_nhdsWithin
          (hU_open.mem_nhds (hηd.symm ▸ hxU))
      obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hγ_ev.and hη_ev)
      let ε₁ := min (ε₀ / 2) (d / 2)
      have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε₀_pos) (half_pos hd_pos)
      -- For every ε ∈ (0, ε₁], γ(d - ε) = η(d - ε) by matching arriving velocities and backward uniqueness
      have hagree : ∀ ε, 0 < ε → ε ≤ ε₁ → γ (d - ε) = η (d - ε) := by
        intro ε hε_pos hε_le
        have hde_mem : d - ε ∈ Icc 0 d := ⟨by linarith [hε_le.trans (min_le_right _ _)], by linarith⟩
        have hde_ball : d - ε ∈ Metric.ball d ε₀ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          linarith [hε_le.trans (min_le_left _ _)]
        obtain ⟨hpU, hqU⟩ := hε₀_sub ⟨hde_ball, hde_mem⟩
        let p := γ (d - ε)
        let q := η (d - ε)
        let yp := e p
        let yq := e q
        have hpx_dist : dist p x = ε := by
          rw [← hγd, hγ_min (d - ε) hde_mem d (right_mem_Icc.mpr hd_pos.le),
            abs_of_neg (by linarith)]; ring
        have hqx_dist : dist q x = ε := by
          rw [← hηd, hη_min (d - ε) hde_mem d (right_mem_Icc.mpr hd_pos.le),
            abs_of_neg (by linarith)]; ring
        have hpx_ne : xE ≠ yp := fun h => by
          have : x = p := e.injOn hxU.1 hpU.1 (hex_eq.trans h)
          rw [this, dist_self] at hpx_dist; linarith
        have hqx_ne : xE ≠ yq := fun h => by
          have : x = q := e.injOn hxU.1 hqU.1 (hex_eq.trans h)
          rw [this, dist_self] at hqx_dist; linarith
        let vp := mc.data.invMap yp xE
        let vq := mc.data.invMap yq xE
        have hgn_p : gNorm mc.G yp vp = ε := by
          have h1 := (mc.hed_of_U p hpU x hxU).1
          rw [edist_dist, hex_eq] at h1
          have := (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (gNorm_nonneg _ _ _)).mp h1
          linarith [hpx_dist]
        have hgn_q : gNorm mc.G yq vq = ε := by
          have h1 := (mc.hed_of_U q hqU x hxU).1
          rw [edist_dist, hex_eq] at h1
          have := (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (gNorm_nonneg _ _ _)).mp h1
          linarith [hqx_dist]
        -- Compute partials of f_a and f_b via upper support functions Φ_a, Φ_b
        have hsupp : ∀ (a₀ p₀ : M) (hp₀U : p₀ ∈ U) (hp₀_ne : xE ≠ e p₀)
            (hdp : dist a₀ p₀ + dist p₀ x = dist x a₀)
            (hdist_p : gNorm mc.G (e p₀) (mc.data.invMap (e p₀) xE) = ε)
            (i : Fin m) (di : ℝ)
            (hdi : HasDerivAt (fun t : ℝ => dist (φ (toE (Function.update y i (y i + t)))) a₀) di 0),
            di = (1 / ε) * ⟪mc.G xE (mc.data.vel (e p₀, mc.data.invMap (e p₀) xE) 1),
              EuclideanSpace.single i (1 : ℝ)⟫ := by
          intro a₀ p₀ hp₀U hp₀_ne hdp hdist_p i di hdi
          let Φ : E → ℝ := fun w => dist a₀ p₀ + gNorm mc.G (e p₀) (mc.data.invMap (e p₀) w)
          have hqV := (mc.data.hr_sub_V (e p₀) hp₀U.2 xE hxE_ball).1
          have hΦ_d := (hasFDerivAt_gNorm_invMap mc.hG_pos mc.hG_sym mc.data hp₀U.2
            (e.map_source hp₀U.1) hqV hp₀_ne).const_add (dist a₀ p₀)
          rw [hdist_p] at hΦ_d
          have hline : HasDerivAt (fun t : ℝ => toE (Function.update y i (y i + t)))
              (EuclideanSpace.single i (1 : ℝ)) 0 := by
            have heq_l : (fun t : ℝ => toE (Function.update y i (y i + t))) =
                fun t : ℝ => xE + t • EuclideanSpace.single i (1 : ℝ) := by
              ext t j
              by_cases hji : j = i
              · subst hji
                change Function.update y j (y j + t) j = xE j + t * (EuclideanSpace.single j (1 : ℝ)).ofLp j
                rw [Function.update_self, show (EuclideanSpace.single j (1 : ℝ)).ofLp j = 1 by
                  simp [EuclideanSpace.single], mul_one]; rfl
              · change Function.update y i (y i + t) j = xE j + t * (EuclideanSpace.single i (1 : ℝ)).ofLp j
                rw [Function.update_of_ne hji, show (EuclideanSpace.single i (1 : ℝ)).ofLp j = 0 by
                  simp [EuclideanSpace.single, hji], mul_zero, add_zero]; rfl
            rw [heq_l]
            exact ((hasDerivAt_const (0 : ℝ) xE).add
              ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))).congr_deriv
                (by simp)
          have hΦ_1d : HasDerivAt (fun t : ℝ => Φ (toE (Function.update y i (y i + t))))
              ((1 / ε) * ⟪mc.G xE (mc.data.vel (e p₀, mc.data.invMap (e p₀) xE) 1),
                EuclideanSpace.single i (1 : ℝ)⟫) 0 := by
            have h0_eq : toE (Function.update y i (y i + 0)) = xE := by
              ext j; by_cases hji : j = i
              · subst hji; simp [toE, xE]
              · simp [toE, xE]
            have hc := (h0_eq.symm ▸ hΦ_d).comp_hasDerivAt 0 hline
            exact hc.congr_deriv (by
              rw [h0_eq]; simp [smul_apply, innerSL_apply_apply, smul_eq_mul])
          have hmin : IsLocalMin (fun t : ℝ =>
              Φ (toE (Function.update y i (y i + t))) -
                dist (φ (toE (Function.update y i (y i + t)))) a₀) 0 := by
            have hval0 : Φ (toE (Function.update y i (y i + 0))) -
                dist (φ (toE (Function.update y i (y i + 0)))) a₀ = 0 := by
              have h0_eq : toE (Function.update y i (y i + 0)) = xE := by
                ext j; by_cases hji : j = i
                · subst hji; simp [toE, xE]
                · simp [toE, xE]
              have hd_px : dist p₀ x = gNorm mc.G (e p₀) (mc.data.invMap (e p₀) xE) := by
                have h1 := (mc.hed_of_U p₀ hp₀U x hxU).1
                rw [edist_dist, hex_eq] at h1
                exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (gNorm_nonneg _ _ _)).mp h1
              change dist a₀ p₀ + gNorm mc.G (e p₀) (mc.data.invMap (e p₀)
                (toE (Function.update y i (y i + 0)))) -
                dist (φ (toE (Function.update y i (y i + 0)))) a₀ = 0
              rw [h0_eq, ← hd_px, show φ xE = x from rfl, hdp]
              ring
            filter_upwards [hline.continuousAt.preimage_mem_nhds
              (show Metric.ball x₀ ρ₁ ∈ 𝓝 (toE (Function.update y i (y i + 0))) by
                have h0_eq : toE (Function.update y i (y i + 0)) = xE := by
                  ext j; by_cases hji : j = i
                  · subst hji; simp [toE, xE]
                  · simp [toE, xE]
                rw [h0_eq]; exact Metric.isOpen_ball.mem_nhds (hQ_sub ⟨y, hyQ, rfl⟩))] with t ht
            have htΩ : toE (Function.update y i (y i + t)) ∈ e.target := hρ₁_sub ht
            have htU : φ (toE (Function.update y i (y i + t))) ∈ U :=
              ⟨e.map_target htΩ, by
                simpa [φ, e.right_inv htΩ] using Metric.ball_subset_ball hρ₁_r ht⟩
            have hdt : dist p₀ (φ (toE (Function.update y i (y i + t)))) =
                gNorm mc.G (e p₀) (mc.data.invMap (e p₀) (toE (Function.update y i (y i + t)))) := by
              have h1 := (mc.hed_of_U p₀ hp₀U _ htU).1
              rw [edist_dist, show e (φ (toE (Function.update y i (y i + t)))) =
                toE (Function.update y i (y i + t)) from e.right_inv htΩ] at h1
              exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (gNorm_nonneg _ _ _)).mp h1
            have htri := dist_triangle a₀ p₀ (φ (toE (Function.update y i (y i + t))))
            rw [hval0]
            dsimp [Φ]
            rw [← hdt, dist_comm _ a₀]
            linarith
          have h0 := hmin.hasDerivAt_eq_zero (hΦ_1d.sub hdi)
          linarith
        have hdp_sum : dist a p + dist p x = dist x a := by
          have h1 : dist a p = d - ε := by
            rw [← hγ0, hγ_min 0 (left_mem_Icc.mpr hd_pos.le) (d - ε) hde_mem,
              abs_of_nonpos (by linarith [hde_mem.1])]; ring
          rw [h1, hpx_dist, dist_comm x a]; ring
        have hdq_sum : dist b q + dist q x = dist x b := by
          have h1 : dist b q = d - ε := by
            rw [← hη0, hη_min 0 (left_mem_Icc.mpr hd_pos.le) (d - ε) hde_mem,
              abs_of_nonpos (by linarith [hde_mem.1])]; ring
          rw [h1, hqx_dist, dist_comm x b, hd_eq]; ring
        have hinner_eq : ∀ i : Fin m,
            ⟪mc.G xE (mc.data.vel (yp, vp) 1 - mc.data.vel (yq, vq) 1),
              EuclideanSpace.single i (1 : ℝ)⟫ = 0 := by
          intro i
          obtain ⟨di, hda, hdb⟩ := hpart i
          have h1 := hsupp a p hpU hpx_ne hdp_sum hgn_p i di hda
          have h2 := hsupp b q hqU hqx_ne hdq_sum hgn_q i di hdb
          have heq : ⟪mc.G xE (mc.data.vel (yp, vp) 1), EuclideanSpace.single i (1 : ℝ)⟫ =
              ⟪mc.G xE (mc.data.vel (yq, vq) 1), EuclideanSpace.single i (1 : ℝ)⟫ := by
            have := h1.symm.trans h2
            exact mul_left_cancel₀ (one_div_ne_zero hε_pos.ne') this
          rw [map_sub, inner_sub_left, heq, sub_self]
        have hG_zero : mc.G xE (mc.data.vel (yp, vp) 1 - mc.data.vel (yq, vq) 1) = 0 := by
          ext i
          have := hinner_eq i
          simpa [EuclideanSpace.inner_single_right] using this
        have hvel_eq : mc.data.vel (yp, vp) 1 = mc.data.vel (yq, vq) 1 := by
          by_contra hne
          have hpos_v := mc.hG_pos xE hxE_Ω _ (sub_ne_zero.mpr hne)
          rw [hG_zero, inner_zero_left] at hpos_v
          exact lt_irrefl 0 hpos_v
        have hpδ := Metric.ball_subset_ball mc.data.hr_le_δ hpU.2
        have hqδ := Metric.ball_subset_ball mc.data.hr_le_δ hqU.2
        have hvpδ := mc.data.hball_sub_δ yp hpU.2 vp
          (mc.data.hinv_lt yp hpU.2 xE (mc.data.hr_sub_V yp hpU.2 xE hxE_ball).1).le
        have hvqδ := mc.data.hball_sub_δ yq hqU.2 vq
          (mc.data.hinv_lt yq hqU.2 xE (mc.data.hr_sub_V yq hqU.2 xE hxE_ball).1).le
        have hexp_eq : mc.data.expMap (yp, vp) = mc.data.expMap (yq, vq) := by
          rw [mc.data.hright_inv yp hpU.2 xE (mc.data.hr_sub_V yp hpU.2 xE hxE_ball).1,
            mc.data.hright_inv yq hqU.2 xE (mc.data.hr_sub_V yq hqU.2 xE hxE_ball).1]
        have hyp_eq : yp = yq :=
          geod_backward_unique e.open_target mc.hG_smooth mc.hG_pos mc.data
            hpδ hqδ hvpδ hvqδ hexp_eq hvel_eq
        exact e.injOn hpU.1 hqU.1 hyp_eq
      -- Propagate γ(t) = η(t) down to t = 0 via local nonbranching!
      let S : Set ℝ := {t ∈ Icc 0 d | ∀ s ∈ Icc t d, γ s = η s}
      have hd_S : d ∈ S := ⟨right_mem_Icc.mpr hd_pos.le, fun s hs => by
        have hsd : s = d := le_antisymm hs.2 hs.1
        rw [hsd, hγd, hηd]⟩
      have hS_ne : S.Nonempty := ⟨d, hd_S⟩
      have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
      let t₀ := sInf S
      have ht₀_Icc : t₀ ∈ Icc 0 d :=
        ⟨le_csInf hS_ne fun _ ht => ht.1.1, csInf_le hS_bdd hd_S⟩
      have ht₀_eq : ∀ s ∈ Icc t₀ d, γ s = η s := by
        intro s hs
        rcases hs.1.eq_or_lt with ht0_eq_s | hgt
        · rw [← ht0_eq_s]
          rcases ht₀_Icc.2.eq_or_lt with ht0_eq_d | ht0_lt_d
          · rw [ht0_eq_d, hγd, hηd]
          · have hne : (𝓝[Ioc t₀ d] t₀).NeBot := by
              have hmem : t₀ ∈ closure (Ioc t₀ d) := by
                rw [closure_Ioc ht0_lt_d.ne]
                exact left_mem_Icc.mpr ht0_lt_d.le
              exact mem_closure_iff_nhdsWithin_neBot.mp hmem
            have h1 : Tendsto γ (𝓝[Ioc t₀ d] t₀) (𝓝 (γ t₀)) :=
              (hγ_cont.continuousWithinAt ht₀_Icc).mono
                (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀_Icc.1 le_rfl))
            have h2 : Tendsto η (𝓝[Ioc t₀ d] t₀) (𝓝 (η t₀)) :=
              (hη_cont.continuousWithinAt ht₀_Icc).mono
                (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀_Icc.1 le_rfl))
            have heq_f : γ =ᶠ[𝓝[Ioc t₀ d] t₀] η := by
              filter_upwards [self_mem_nhdsWithin] with u hu
              obtain ⟨x, hxS, hxu⟩ := exists_lt_of_csInf_lt hS_ne hu.1
              exact hxS.2 u ⟨hxu.le, hu.2⟩
            exact tendsto_nhds_unique (h1.congr' heq_f) h2
        · obtain ⟨x, hxS, hxs⟩ := exists_lt_of_csInf_lt hS_ne hgt
          exact hxS.2 s ⟨hxs.le, hs.2⟩
      have ht₀_S : t₀ ∈ S := ⟨ht₀_Icc, ht₀_eq⟩
      have hde1_S : d - ε₁ ∈ S := ⟨⟨by linarith [min_le_right (ε₀ / 2) (d / 2)], by linarith⟩,
        fun s hs => by
          rcases hs.2.eq_or_lt with hsd | hlt
          · rw [hsd, hγd, hηd]
          · have := hagree (d - s) (by linarith) (by linarith [hs.1])
            simpa using this⟩
      have ht₀_lt_d : t₀ < d := by
        have := csInf_le hS_bdd hde1_S
        linarith
      have ht₀_eq0 : t₀ = 0 := by
        by_contra hne
        have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_S.1.1 (Ne.symm hne)
        obtain ⟨mc₀⟩ := exists_manifoldChartData m M (γ t₀)
        let e₀ := chartAt E (γ t₀)
        let U₀ := e₀.source ∩ e₀ ⁻¹' Metric.ball (e₀ (γ t₀)) mc₀.data.r
        have hU₀_open : IsOpen U₀ :=
          e₀.continuousOn.isOpen_inter_preimage e₀.open_source Metric.isOpen_ball
        have hγ_t0 : ∀ᶠ t in 𝓝[Icc 0 d] t₀, γ t ∈ U₀ :=
          (hγ_cont.continuousWithinAt ht₀_S.1).preimage_mem_nhdsWithin
            (hU₀_open.mem_nhds ⟨mem_chart_source E _, Metric.mem_ball_self mc₀.data.hr⟩)
        have hη_t0 : ∀ᶠ t in 𝓝[Icc 0 d] t₀, η t ∈ U₀ :=
          (hη_cont.continuousWithinAt ht₀_S.1).preimage_mem_nhdsWithin
            (hU₀_open.mem_nhds ((ht₀_eq t₀ ⟨le_rfl, ht₀_lt_d.le⟩) ▸
              ⟨mem_chart_source E _, Metric.mem_ball_self mc₀.data.hr⟩))
        obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hγ_t0.and hη_t0)
        let δ := min (δ₀ / 2) (min t₀ (d - t₀))
        have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (lt_min ht₀_pos (sub_pos.mpr ht₀_lt_d))
        have hp_mem : t₀ + δ ∈ Icc 0 d :=
          ⟨by linarith, by linarith [min_le_right t₀ (d - t₀), min_le_right (δ₀ / 2) (min t₀ (d - t₀))]⟩
        have haU : γ (t₀ + δ) ∈ U₀ := (hδ₀_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
          linarith [min_le_left (δ₀ / 2) (min t₀ (d - t₀))], hp_mem⟩).1
        have hbU : γ t₀ ∈ U₀ := ⟨mem_chart_source E _, Metric.mem_ball_self mc₀.data.hr⟩
        have hplus_eq : γ (t₀ + δ) = η (t₀ + δ) := ht₀_eq (t₀ + δ) ⟨by linarith, hp_mem.2⟩
        have ht0_eq_η : γ t₀ = η t₀ := ht₀_eq t₀ ⟨le_rfl, ht₀_lt_d.le⟩
        have hseg_S : t₀ - δ ∈ S := by
          refine ⟨⟨by linarith [min_le_left t₀ (d - t₀), min_le_right (δ₀ / 2) (min t₀ (d - t₀))],
            by linarith⟩, fun s hs => ?_⟩
          by_cases hge : t₀ ≤ s
          · exact ht₀_eq s ⟨hge, hs.2⟩
          · push Not at hge
            let δ' := t₀ - s
            have hδ'_pos : 0 < δ' := sub_pos.mpr hge
            have hδ'_le : δ' ≤ δ := by linarith [hs.1]
            have hs_mem : s ∈ Icc 0 d :=
              ⟨by linarith [min_le_left t₀ (d - t₀), min_le_right (δ₀ / 2) (min t₀ (d - t₀))],
                hge.le.trans ht₀_lt_d.le⟩
            have hcU : γ s ∈ U₀ := (hδ₀_sub ⟨by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
              linarith [min_le_left (δ₀ / 2) (min t₀ (d - t₀))], hs_mem⟩).1
            have hdU : η s ∈ U₀ := (hδ₀_sub ⟨by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
              linarith [min_le_left (δ₀ / 2) (min t₀ (d - t₀))], hs_mem⟩).2
            exact mc₀.hnonbranch (γ (t₀ + δ)) haU (γ t₀) hbU (γ s) hcU (η s) hdU
              (fun h => by
                have h0 := hγ_min (t₀ + δ) hp_mem t₀ ht₀_S.1
                rw [h, dist_self, show t₀ + δ - t₀ = δ by ring, abs_of_pos hδ_pos] at h0
                linarith)
              (by
                rw [edist_dist, edist_dist, hγ_min t₀ ht₀_S.1 s hs_mem,
                  ht0_eq_η, hη_min t₀ ht₀_S.1 s hs_mem])
              (by
                rw [edist_dist, edist_dist, edist_dist,
                  ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
                  hγ_min (t₀ + δ) hp_mem s hs_mem,
                  hγ_min (t₀ + δ) hp_mem t₀ ht₀_S.1,
                  hγ_min t₀ ht₀_S.1 s hs_mem]
                congr 1; rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring)
              (by
                rw [hplus_eq, ht0_eq_η, edist_dist, edist_dist, edist_dist,
                  ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
                  hη_min (t₀ + δ) hp_mem s hs_mem,
                  hη_min (t₀ + δ) hp_mem t₀ ht₀_S.1,
                  hη_min t₀ ht₀_S.1 s hs_mem]
                congr 1; rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring)
        linarith [csInf_le hS_bdd hseg_S]
      have h0_eq : γ 0 = η 0 := ht₀_eq 0 ⟨ht₀_eq0.le, hd_pos.le⟩
      exact hab (hγ0.symm.trans (h0_eq.trans hη0))
    have hvol_EB : volume EB = 0 :=
      volume_eq_zero_of_no_common_partials (by omega) hρ_pos hfa_lip hfb_lip
        (fun _ hy => hy.1) (fun _ hy => hy.2.1) hno_common
    have himg_eq : W ∩ Bis = φ '' (toE '' EB) := by
      ext x; constructor
      · rintro ⟨⟨hx_src, y, hyQ, hy_eq⟩, hxbis⟩
        refine ⟨toE y, ⟨y, ⟨hyQ, ?_⟩, rfl⟩, ?_⟩
        · simpa [φ, hy_eq, e.left_inv hx_src] using hxbis
        · simp [φ, hy_eq, e.left_inv hx_src]
      · rintro ⟨_, ⟨y, ⟨hyQ, hbis⟩, rfl⟩, rfl⟩
        have hmem_ball : toE y ∈ Metric.ball x₀ ρ₁ := hQ_sub ⟨y, hyQ, rfl⟩
        have hmem_Ω : toE y ∈ e.target := hρ₁_sub hmem_ball
        refine ⟨⟨e.map_target hmem_Ω, ⟨y, hyQ, ?_⟩⟩, hbis⟩
        exact (e.right_inv hmem_Ω).symm
    obtain ⟨C, hC_ne, hle⟩ := hausdorffMeasure_image_le_volume (hK.mono (s := toE '' EB) (by
      rintro x ⟨y, hy, rfl⟩; exact hQ_sub ⟨y, hy.1, rfl⟩))
    have heq_img : EuclideanSpace.equiv (Fin m) ℝ '' (toE '' EB) = EB := by
      ext y; simp [toE]
    rw [heq_img, hvol_EB, mul_zero] at hle
    exact ⟨W, hW_open, hzW, le_antisymm (himg_eq ▸ hle) bot_le⟩
  choose W hW_open hzW hW_null using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW_open
    (fun z _ => mem_iUnion.mpr ⟨z, hzW z⟩)
  refine measure_mono_null (fun x hx => ?_)
    ((measure_biUnion_null_iff t.countable_toSet).mpr fun z _ => hW_null z)
  obtain ⟨z, hzt, hxW⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact mem_iUnion₂.mpr ⟨z, hzt, hxW, hx⟩

end ManifoldH2

theorem OMA.solution : OMA.R_mo_437584_R1.H2 := by
  intro m M _ _ _ _ _ _ _ _ _ _ hm
  refine ⟨isFiniteMeasure_hausdorffMeasure_of_compact, fun a b hab => ?_⟩
  rw [MeasureTheory.ae_iff]
  simpa [Classical.not_not] using bisector_null_of_compact hm hab
