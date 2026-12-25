-- Credit: @longvvy
import OMAReductions.R_wp_nearby_lagrangian_conjecture_R1

namespace OMA.R_wp_nearby_lagrangian_conjecture_R1_H1_R1

section Manifold1DSec
open Manifold Bundle Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle

namespace HeliumNearbyLag1D

open OMA.S_wp_nearby_lagrangian_conjecture

/-- Canonical continuous linear equivalence identifying `Model 1 = EuclideanSpace ℝ (Fin 1)` with `ℝ`. -/
private noncomputable def model1Equiv : Model 1 ≃L[ℝ] ℝ :=
  let toF : Model 1 →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invF : ℝ →ₗ[ℝ] Model 1 :=
    { toFun := fun r => (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => r)
      map_add' := fun a b => by ext i; simp
      map_smul' := fun c a => by ext i; simp }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := toF
      invFun := invF
      left_inv := fun v => by ext i; fin_cases i; rfl
      right_inv := fun _ => rfl }

@[simp] lemma model1Equiv_apply (v : Model 1) : model1Equiv v = v 0 := rfl
@[simp] lemma model1Equiv_symm_apply (r : ℝ) (i : Fin 1) : (model1Equiv.symm r) i = r := rfl

lemma model1Equiv_norm (v : Model 1) : ‖model1Equiv v‖ = ‖v‖ := by
  rw [model1Equiv_apply, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, Fin.sum_univ_one]
  rw [Real.sqrt_sq_eq_abs]
  simp

/-- Real coordinate of a point `z` in the chart centered at `x`. -/
private noncomputable def chartCoord {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    (x z : Q) : ℝ :=
  model1Equiv (chartAt (Model 1) x z)

/-- Inverse of `chartCoord x`, sending `r : ℝ` into `Q`. -/
private noncomputable def chartCoordInv {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    (x : Q) (r : ℝ) : Q :=
  (chartAt (Model 1) x).symm (model1Equiv.symm r)

/-- Open target of `chartCoord x` as a subset of `ℝ`. -/
private def chartTargetR {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q] (x : Q) : Set ℝ :=
  model1Equiv.symm ⁻¹' (chartAt (Model 1) x).target

lemma isOpen_chartTargetR {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q] (x : Q) :
    IsOpen (chartTargetR x) :=
  (chartAt (Model 1) x).open_target.preimage model1Equiv.symm.continuous

lemma chartCoord_mem_chartTargetR {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    {x z : Q} (hz : z ∈ (chartAt (Model 1) x).source) :
    chartCoord x z ∈ chartTargetR x := by
  show model1Equiv.symm (model1Equiv (chartAt (Model 1) x z)) ∈ (chartAt (Model 1) x).target
  rw [model1Equiv.symm_apply_apply]
  exact (chartAt (Model 1) x).map_source hz

lemma chartCoordInv_mem_source {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    {x : Q} {r : ℝ} (hr : r ∈ chartTargetR x) :
    chartCoordInv x r ∈ (chartAt (Model 1) x).source :=
  (chartAt (Model 1) x).map_target hr

lemma chartCoordInv_chartCoord {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    {x z : Q} (hz : z ∈ (chartAt (Model 1) x).source) :
    chartCoordInv x (chartCoord x z) = z := by
  show (chartAt (Model 1) x).symm (model1Equiv.symm (model1Equiv (chartAt (Model 1) x z))) = z
  rw [model1Equiv.symm_apply_apply, (chartAt (Model 1) x).left_inv hz]

lemma chartCoord_chartCoordInv {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    {x : Q} {r : ℝ} (hr : r ∈ chartTargetR x) :
    chartCoord x (chartCoordInv x r) = r := by
  simp [chartCoordInv, chartCoord, (chartAt (Model 1) x).right_inv hr, model1Equiv.apply_symm_apply]

lemma continuousAt_chartCoordInv {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    {x : Q} {r : ℝ} (hr : r ∈ chartTargetR x) :
    ContinuousAt (chartCoordInv x) r :=
  ((chartAt (Model 1) x).symm.continuousAt hr).comp model1Equiv.symm.continuousAt

lemma continuousAt_chartCoord {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    {x z : Q} (hz : z ∈ (chartAt (Model 1) x).source) :
    ContinuousAt (chartCoord x) z :=
  model1Equiv.continuousAt.comp ((chartAt (Model 1) x).continuousAt hz)

/-- A smooth `1`-periodic covering parametrization of a compact connected `1`-manifold `Q`. -/
private structure CircleParam (Q : Type) [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    [IsManifold (𝓡 1) ∞ Q] where
  toFun : ℝ → Q
  smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ toFun
  periodic : ∀ t : ℝ, toFun (t + 1) = toFun t
  surj : Function.Surjective toFun
  injOn : InjOn toFun (Ico 0 1)
  localDeriv_ne_zero : ∀ t : ℝ, deriv (fun s => chartCoord (toFun t) (toFun s)) t ≠ 0

lemma CircleParam.periodic_int {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    [IsManifold (𝓡 1) ∞ Q] (q : CircleParam Q) (u : ℝ) (n : ℤ) :
    q.toFun (u + n) = q.toFun u := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have : u + ↑(k + 1 : ℤ) = (u + ↑(k : ℤ)) + 1 := by push_cast; ring
    rw [this, q.periodic, ih]
  | pred k ih =>
    have : (u + ↑(-(k : ℤ) - 1)) + 1 = u + ↑(-(k : ℤ)) := by push_cast; ring
    have hp := q.periodic (u + ↑(-(k : ℤ) - 1))
    rw [this] at hp
    exact hp.symm.trans ih

lemma CircleParam.eq_of_eq_mod_one {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    [IsManifold (𝓡 1) ∞ Q] (q : CircleParam Q) {s t : ℝ} (h : q.toFun s = q.toFun t) :
    ∃ k : ℤ, s = t + k := by
  set fs := Int.floor s
  set ft := Int.floor t
  have hs_mem : s - fs ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩
  have ht_mem : t - ft ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  have heq : q.toFun (s - fs) = q.toFun (t - ft) := by
    have h1 : s - fs = s + ↑(-fs) := by push_cast; ring
    have h2 : t - ft = t + ↑(-ft) := by push_cast; ring
    rw [h1, h2, q.periodic_int, q.periodic_int, h]
  have hfrac : s - fs = t - ft := q.injOn hs_mem ht_mem heq
  exact ⟨fs - ft, by push_cast; linarith⟩

/-- Smoothness of a `1`-dimensional chart transition map on the overlap. -/
private lemma contDiffAt_chartTransition {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q] {x y : Q} {r : ℝ}
    (hr : r ∈ chartTargetR x) (hry : chartCoordInv x r ∈ (chartAt (Model 1) y).source) :
    ContDiffAt ℝ ∞ (fun t => chartCoord y (chartCoordInv x t)) r := by
  have hinv : ContMDiffAt 𝓘(ℝ, Model 1) (𝓡 1) ∞ (extChartAt (𝓡 1) x).symm (model1Equiv.symm r) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 1) x).contMDiffAt
      (by simpa [extChartAt_target] using (chartAt (Model 1) x).open_target.mem_nhds hr)
  have hfwd : ContMDiffAt (𝓡 1) 𝓘(ℝ, Model 1) ∞ (extChartAt (𝓡 1) y) (chartCoordInv x r) :=
    contMDiffAt_extChartAt' (I := 𝓡 1) hry
  have hcomp : ContMDiffAt 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) ∞
      (extChartAt (𝓡 1) y ∘ (extChartAt (𝓡 1) x).symm) (model1Equiv.symm r) :=
    hfwd.comp (model1Equiv.symm r) (by simpa [extChartAt_coe_symm, chartCoordInv] using hinv)
  have hca : ContDiffAt ℝ ∞ (extChartAt (𝓡 1) y ∘ (extChartAt (𝓡 1) x).symm) (model1Equiv.symm r) :=
    contMDiffAt_iff_contDiffAt.mp hcomp
  simpa [Function.comp_def, chartCoord, chartCoordInv, extChartAt_coe, extChartAt_coe_symm] using
    (model1Equiv.contDiff.contDiffAt.comp _ hca).comp r model1Equiv.symm.contDiff.contDiffAt

/-- Derivative of a `1`-dimensional smooth chart transition is nonzero everywhere on the overlap. -/
private lemma chartTransition_deriv_ne_zero {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q] {x y z : Q}
    (hzx : z ∈ (chartAt (Model 1) x).source) (hzy : z ∈ (chartAt (Model 1) y).source) :
    deriv (fun r => chartCoord y (chartCoordInv x r)) (chartCoord x z) ≠ 0 := by
  let f := fun r => chartCoord y (chartCoordInv x r)
  let g := fun r => chartCoord x (chartCoordInv y r)
  set r₀ := chartCoord x z
  set s₀ := chartCoord y z
  have hf_r₀ : f r₀ = s₀ := by simp [f, r₀, s₀, chartCoordInv_chartCoord hzx]
  have hr₀_mem : r₀ ∈ chartTargetR x := chartCoord_mem_chartTargetR hzx
  have hs₀_mem : s₀ ∈ chartTargetR y := chartCoord_mem_chartTargetR hzy
  have hf_diff : DifferentiableAt ℝ f r₀ :=
    (contDiffAt_chartTransition hr₀_mem (by rw [show chartCoordInv x r₀ = z from chartCoordInv_chartCoord hzx]; exact hzy)).differentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ g s₀ :=
    (contDiffAt_chartTransition hs₀_mem (by rw [show chartCoordInv y s₀ = z from chartCoordInv_chartCoord hzy]; exact hzx)).differentiableAt (by simp)
  have hfg : ∀ᶠ r in 𝓝 r₀, g (f r) = r := by
    have h1 : chartTargetR x ∈ 𝓝 r₀ := (isOpen_chartTargetR x).mem_nhds hr₀_mem
    have h2 : chartCoordInv x ⁻¹' (chartAt (Model 1) y).source ∈ 𝓝 r₀ :=
      (continuousAt_chartCoordInv hr₀_mem).preimage_mem_nhds
        ((chartAt (Model 1) y).open_source.mem_nhds
          (by rw [show chartCoordInv x r₀ = z from chartCoordInv_chartCoord hzx]; exact hzy))
    filter_upwards [h1, h2] with r hr1 hr2
    show chartCoord x (chartCoordInv y (chartCoord y (chartCoordInv x r))) = r
    rw [chartCoordInv_chartCoord hr2, chartCoord_chartCoordInv hr1]
  have hd : deriv (g ∘ f) r₀ = deriv id r₀ := Filter.EventuallyEq.deriv_eq hfg
  rw [deriv_comp r₀ (by rwa [hf_r₀]) hf_diff, deriv_id] at hd
  intro h0
  rw [h0, mul_zero] at hd
  exact zero_ne_one hd

/-- `chartCoord x ∘ φ` is `ContDiffAt ℝ ∞` whenever `φ` is `ContMDiffOn` on an open set. -/
private lemma contDiffAt_chartCoord_comp {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q] {φ : ℝ → Q} {I : Set ℝ} {x : Q} {t : ℝ}
    (hI : IsOpen I) (hφ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ φ I)
    (ht : t ∈ I) (hφt : φ t ∈ (chartAt (Model 1) x).source) :
    ContDiffAt ℝ ∞ (fun s => chartCoord x (φ s)) t := by
  have hca : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ φ t := hφ.contMDiffAt (hI.mem_nhds ht)
  have hch : ContMDiffAt (𝓡 1) 𝓘(ℝ, Model 1) ∞ (chartAt (Model 1) x) (φ t) := by
    simpa [extChartAt_coe] using contMDiffAt_extChartAt' (I := 𝓡 1) (n := ∞) hφt
  have htot : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => chartCoord x (φ s)) t :=
    model1Equiv.contDiff.contDiffAt.contMDiffAt.comp t (hch.comp t hca)
  exact contMDiffAt_iff_contDiffAt.mp htot

/-- `chartCoordInv x ∘ σ` is `ContMDiffAt` into `Q`. -/
private lemma contMDiffAt_chartCoordInv_comp {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q] {σ : ℝ → ℝ} {x : Q} {t : ℝ}
    (hσ : ContDiffAt ℝ ∞ σ t) (hmem : σ t ∈ chartTargetR x) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => chartCoordInv x (σ s)) t := by
  have hinv : ContMDiffAt 𝓘(ℝ, Model 1) (𝓡 1) ∞ (chartAt (Model 1) x).symm (model1Equiv.symm (σ t)) := by
    simpa [extChartAt_coe_symm] using
      (contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) x).contMDiffAt
        (by simpa [extChartAt_target] using (chartAt (Model 1) x).open_target.mem_nhds hmem)
  have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) ∞ (fun s => model1Equiv.symm (σ s)) t :=
    contMDiffAt_iff_contDiffAt.mpr (model1Equiv.symm.contDiff.contDiffAt.comp t hσ)
  exact hinv.comp t hs

/-- If `f` is differentiable near `x` and `deriv f` is `C^∞` at `x`, then `f` is `C^∞` at `x`. -/
private lemma contDiffAt_of_deriv_smooth {f : ℝ → ℝ} {x : ℝ}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hds : ContDiffAt ℝ ∞ (deriv f) x) : ContDiffAt ℝ ∞ f x := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing x with
  | zero => exact contDiffAt_zero.mpr ⟨{y | DifferentiableAt ℝ f y}, hd, fun y hy => hy.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f y),
      ⟨{y | DifferentiableAt ℝ f y}, hd, fun y hy => by
        have h : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f y)) y :=
          (hy.hasDerivAt.hasFDerivAt).congr_fderiv (by ext; simp)
        exact h⟩,
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt.comp x
        ((contDiffAt_infty.mp hds) n)⟩

/-- Helper for affine chain rule of `deriv`. -/
private lemma deriv_comp_affine {f : ℝ → ℝ} {ε c t : ℝ}
    (hf : DifferentiableAt ℝ f (ε * t + c)) :
    deriv (fun s => f (ε * s + c)) t = deriv f (ε * t + c) * ε := by
  have hl : HasDerivAt (fun s : ℝ => ε * s + c) ε t := by
    simpa using ((hasDerivAt_id t).const_mul ε).add_const c
  change deriv (f ∘ fun s => ε * s + c) t = _
  rw [deriv_comp t hf hl.differentiableAt, hl.deriv]

/-- A smooth positive Riemannian metric on a `1`-manifold given in chart coordinates. -/
private structure Metric1D (Q : Type) [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    [IsManifold (𝓡 1) ∞ Q] where
  g : Q → ℝ → ℝ
  smooth : ∀ x₀ r, r ∈ chartTargetR x₀ → ContDiffAt ℝ ∞ (g x₀) r
  pos : ∀ x₀ r, r ∈ chartTargetR x₀ → 0 < g x₀ r
  trans : ∀ x₀ x₁ r, r ∈ chartTargetR x₀ → chartCoordInv x₀ r ∈ (chartAt (Model 1) x₁).source →
    g x₀ r = g x₁ (chartCoord x₁ (chartCoordInv x₀ r)) *
      (deriv (fun t => chartCoord x₁ (chartCoordInv x₀ t)) r)^2

/-- Build a smooth positive Riemannian metric on any compact T2 smooth `1`-manifold. -/
private lemma exists_metric1D (Q : Type) [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q] : Nonempty (Metric1D Q) := by
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 1) isClosed_univ
    (fun x : Q => (chartAt (Model 1) x).source)
    (fun x => (chartAt (Model 1) x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩)
  have hfin_cov : ∃ S : Finset Q, ∀ x : Q, (∀ i ∉ S, ρ i x = 0) ∧ ∑ i ∈ S, ρ i x = 1 := by
    have hloc : ∀ x : Q, ∃ U ∈ 𝓝 x, ∃ s : Finset Q, ∀ y ∈ U, ∀ i ∉ s, ρ i y = 0 := by
      intro x
      obtain ⟨U, hU_nhds, hfin⟩ := ρ.locallyFinite x
      refine ⟨U, hU_nhds, hfin.toFinset, fun y hy i hi => ?_⟩
      by_contra hne
      apply hi
      rw [Set.Finite.mem_toFinset]
      exact ⟨y, hne, hy⟩
    choose U hU_nhds s hs using hloc
    obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (U x))
      (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU_nhds x)⟩)
    classical
    refine ⟨F.biUnion s, fun x => ?_⟩
    have hzero : ∀ i ∉ F.biUnion s, ρ i x = 0 := by
      intro i hi
      rcases mem_iUnion₂.mp (hF_cov (mem_univ x)) with ⟨y, hyF, hxy⟩
      exact hs y x (interior_subset hxy) i (fun his => hi (Finset.mem_biUnion.mpr ⟨y, hyF, his⟩))
    refine ⟨hzero, ?_⟩
    have hsum1 : ∑ᶠ i : Q, ρ i x = 1 := ρ.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_support_subset (f := fun i => ρ i x) (s := F.biUnion s) (fun i hi => by
      simp only [Finset.mem_coe]
      by_contra hni; exact hi (hzero i hni))] at hsum1
    exact hsum1
  obtain ⟨S, hS⟩ := hfin_cov
  let gTerm : Q → Q → ℝ → ℝ := fun x₀ i r =>
    ρ i (chartCoordInv x₀ r) * (deriv (fun t => chartCoord i (chartCoordInv x₀ t)) r)^2
  let gLoc : Q → ℝ → ℝ := fun x₀ r => ∑ i ∈ S, gTerm x₀ i r
  refine ⟨⟨gLoc, ?_, ?_, ?_⟩⟩
  · intro x₀ r hr
    refine ContDiffAt.sum fun i _ => ?_
    by_cases hmem : chartCoordInv x₀ r ∈ (chartAt (Model 1) i).source
    · have hρ_sm : ContDiffAt ℝ ∞ (fun t => ρ i (chartCoordInv x₀ t)) r := by
        have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (ρ i) (chartCoordInv x₀ r) := (ρ i).contMDiff.contMDiffAt
        have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (chartCoordInv x₀) r :=
          contMDiffAt_chartCoordInv_comp contDiffAt_id hr
        exact contMDiffAt_iff_contDiffAt.mp (h1.comp r h2)
      have htr_sm := contDiffAt_chartTransition hr hmem
      have hd_sm : ContDiffAt ℝ ∞ (fun t => deriv (fun u => chartCoord i (chartCoordInv x₀ u)) t) r :=
        (htr_sm.fderiv_right (by simp)).clm_apply contDiffAt_const
      exact hρ_sm.mul (hd_sm.pow 2)
    · have hnot_tsupp : chartCoordInv x₀ r ∉ tsupport (ρ i) := fun h => hmem (hρ_sub i h)
      have hpre := (continuousAt_chartCoordInv hr).preimage_mem_nhds
        ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hnot_tsupp)
      exact contDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [hpre] with t ht
        have hρ0 : ρ i (chartCoordInv x₀ t) = 0 := by
          by_contra hne; exact ht (subset_tsupport (ρ i) hne)
        show gTerm x₀ i t = 0
        simp [gTerm, hρ0])
  · intro x₀ r hr
    set z := chartCoordInv x₀ r
    have hzx₀ : z ∈ (chartAt (Model 1) x₀).source := chartCoordInv_mem_source hr
    have hex : ∃ i ∈ S, 0 < ρ i z := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_nonpos hall, (hS z).2]
    obtain ⟨i₀, hi₀S, hρpos⟩ := hex
    have hzi₀ : z ∈ (chartAt (Model 1) i₀).source := hρ_sub i₀ (subset_tsupport (ρ i₀) (ne_of_gt hρpos))
    have hterm_pos : 0 < gTerm x₀ i₀ r :=
      mul_pos hρpos (sq_pos_of_ne_zero (by simpa [z, chartCoord_chartCoordInv hr] using chartTransition_deriv_ne_zero hzx₀ hzi₀))
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := fun i => gTerm x₀ i r)
      (fun i _ => mul_nonneg (ρ.nonneg i z) (sq_nonneg _)) hi₀S)
  · intro x₀ x₁ r hr hmem₁
    set z := chartCoordInv x₀ r
    set s := chartCoord x₁ z
    have hs : s ∈ chartTargetR x₁ := chartCoord_mem_chartTargetR hmem₁
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hzi : z ∈ (chartAt (Model 1) i).source
    · have hψ_diff : DifferentiableAt ℝ (fun t => chartCoord x₁ (chartCoordInv x₀ t)) r :=
        (contDiffAt_chartTransition hr hmem₁).differentiableAt (by simp)
      have hφ_diff : DifferentiableAt ℝ (fun u => chartCoord i (chartCoordInv x₁ u)) s :=
        (contDiffAt_chartTransition hs (by rw [show chartCoordInv x₁ s = z from chartCoordInv_chartCoord hmem₁]; exact hzi)).differentiableAt (by simp)
      have hev : (fun t => chartCoord i (chartCoordInv x₀ t)) =ᶠ[𝓝 r]
          (fun t => chartCoord i (chartCoordInv x₁ (chartCoord x₁ (chartCoordInv x₀ t)))) := by
        filter_upwards [(continuousAt_chartCoordInv hr).preimage_mem_nhds
          ((chartAt (Model 1) x₁).open_source.mem_nhds hmem₁)] with t ht
        rw [chartCoordInv_chartCoord ht]
      have hd : deriv (fun t => chartCoord i (chartCoordInv x₀ t)) r =
          deriv (fun u => chartCoord i (chartCoordInv x₁ u)) s *
            deriv (fun t => chartCoord x₁ (chartCoordInv x₀ t)) r := by
        rw [hev.deriv_eq]; exact deriv_comp r hφ_diff hψ_diff
      simp only [gTerm, show chartCoordInv x₁ s = z from chartCoordInv_chartCoord hmem₁]
      rw [hd]; ring
    · have hρ0 : ρ i z = 0 := by
        by_contra hne; exact hzi (hρ_sub i (subset_tsupport (ρ i) hne))
      simp [gTerm, z, s, chartCoordInv_chartCoord hmem₁, hρ0]

/-- Unit-speed condition with respect to a Riemannian metric `M : Metric1D Q`. -/
private def IsUnitSpeedOn {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    [IsManifold (𝓡 1) ∞ Q] (M : Metric1D Q) (φ : ℝ → Q) (I : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ φ I ∧
    ∀ (x₀ : Q) (t : ℝ), t ∈ I → φ t ∈ (chartAt (Model 1) x₀).source →
      M.g x₀ (chartCoord x₀ (φ t)) * (deriv (fun s => chartCoord x₀ (φ s)) t)^2 = 1

private lemma unitSpeed_comp_affine {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    [IsManifold (𝓡 1) ∞ Q] {M : Metric1D Q} {φ : ℝ → Q} {I : Set ℝ} {ε c : ℝ}
    (hI : IsOpen I) (hε : ε = 1 ∨ ε = -1) (hφ : IsUnitSpeedOn M φ I) :
    IsUnitSpeedOn M (fun t => φ (ε * t + c)) ((fun t => ε * t + c) ⁻¹' I) := by
  have hε_sq : ε^2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have haff : ContDiff ℝ ∞ (fun t : ℝ => ε * t + c) := (contDiff_const.mul contDiff_id).add contDiff_const
  refine ⟨hφ.1.comp haff.contMDiff.contMDiffOn (fun _ h => h), fun x₀ t ht hmem => ?_⟩
  have hd1 : DifferentiableAt ℝ (fun s => chartCoord x₀ (φ s)) (ε * t + c) :=
    (contDiffAt_chartCoord_comp hI hφ.1 ht hmem).differentiableAt (by simp)
  rw [deriv_comp_affine hd1, mul_pow, hε_sq, mul_one]
  exact hφ.2 x₀ (ε * t + c) ht hmem

/-- Existence of a local unit-speed chart around any point `y ∈ Q`. -/
private lemma exists_localUnitSpeed {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    [IsManifold (𝓡 1) ∞ Q] (M : Metric1D Q) (y : Q) :
    ∃ (δ : ℝ) (ψ : ℝ → Q),
      0 < δ ∧ ψ 0 = y ∧ IsUnitSpeedOn M ψ (Ioo (-δ) δ) ∧
      InjOn ψ (Ioo (-δ) δ) ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → IsOpen (ψ '' Ioo (-ε) ε) := by
  set r₀ := chartCoord y y
  have hr₀ : r₀ ∈ chartTargetR y := chartCoord_mem_chartTargetR (mem_chart_source _ y)
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp (isOpen_chartTargetR y) r₀ hr₀
  let I_r : Set ℝ := Ioo (r₀ - η / 2) (r₀ + η / 2)
  have hIcc_sub : Icc (r₀ - η / 2) (r₀ + η / 2) ⊆ chartTargetR y := fun r hr =>
    hη_sub (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]))
  have hIoo_sub : I_r ⊆ chartTargetR y := Subset.trans Ioo_subset_Icc_self hIcc_sub
  let spd : ℝ → ℝ := fun r => Real.sqrt (M.g y r)
  have hspd_pos : ∀ r ∈ Icc (r₀ - η / 2) (r₀ + η / 2), 0 < spd r :=
    fun r hr => Real.sqrt_pos.mpr (M.pos y r (hIcc_sub hr))
  have hspd_sm : ∀ r ∈ I_r, ContDiffAt ℝ ∞ spd r := fun r hr =>
    (Real.contDiffAt_sqrt (ne_of_gt (M.pos y r (hIoo_sub hr)))).comp r (M.smooth y r (hIoo_sub hr))
  have hspd_cont : ContinuousOn spd (Icc (r₀ - η / 2) (r₀ + η / 2)) := fun r hr =>
    ((Real.contDiffAt_sqrt (ne_of_gt (M.pos y r (hIcc_sub hr)))).comp r
      (M.smooth y r (hIcc_sub hr))).continuousAt.continuousWithinAt
  let σ : ℝ → ℝ := fun r => ∫ u in r₀..r, spd u
  have hσ_r₀ : σ r₀ = 0 := intervalIntegral.integral_same
  have hσ_deriv : ∀ r ∈ I_r, HasDerivAt σ (spd r) r := by
    intro r hr
    have hint : IntervalIntegrable spd volume r₀ r :=
      (hspd_cont.mono (fun u hu => by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hr.1, hr.2])).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (fun u hu => (hspd_sm u hu).continuousAt.continuousWithinAt) r hr)
      (hspd_sm r hr).continuousAt
  have hσ_strictMono : StrictMonoOn σ I_r :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun r hr => (hσ_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr => by rw [interior_Ioo] at hr; rw [(hσ_deriv r hr).deriv]; exact hspd_pos r (Ioo_subset_Icc_self hr))
  have hσ_cont : ContinuousOn σ I_r := fun r hr => (hσ_deriv r hr).continuousAt.continuousWithinAt
  have hσ_sm : ∀ r ∈ I_r, ContDiffAt ℝ ∞ σ r := fun r hr => by
    have hev : deriv σ =ᶠ[𝓝 r] spd := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu; exact (hσ_deriv u hu).deriv
    exact contDiffAt_of_deriv_smooth
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun u hu => (hσ_deriv u hu).differentiableAt)
      ((hspd_sm r hr).congr_of_eventuallyEq hev)
  have hσ_open : IsOpen (σ '' I_r) := by
    rw [Metric.isOpen_iff]
    rintro _ ⟨r, hr, rfl⟩
    set a := (r₀ - η / 2 + r) / 2
    set b := (r + (r₀ + η / 2)) / 2
    have ha_mem : a ∈ I_r := ⟨by dsimp [a]; linarith [hr.1], by dsimp [a]; linarith [hr.1, hr.2]⟩
    have hb_mem : b ∈ I_r := ⟨by dsimp [b]; linarith [hr.1, hr.2], by dsimp [b]; linarith [hr.2]⟩
    have hlo : σ a < σ r := hσ_strictMono ha_mem hr (by dsimp [a]; linarith [hr.1])
    have hhi : σ r < σ b := hσ_strictMono hr hb_mem (by dsimp [b]; linarith [hr.2])
    refine ⟨min (σ r - σ a) (σ b - σ r), lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi), fun s hs => ?_⟩
    have hsa : |s - σ r| < σ r - σ a ∧ |s - σ r| < σ b - σ r := by
      simpa [Real.dist_eq] using Metric.mem_ball.mp hs
    have h1 : σ a ≤ s := by linarith [(abs_lt.mp hsa.1).1]
    have h2 : s ≤ σ b := by linarith [(abs_lt.mp hsa.2).2]
    obtain ⟨r', hr'mem, hr'eq⟩ := intermediate_value_Icc (by dsimp [a, b]; linarith [hr.1, hr.2] : a ≤ b)
      (hσ_cont.mono (fun u hu => ⟨lt_of_lt_of_le ha_mem.1 hu.1, lt_of_le_of_lt hu.2 hb_mem.2⟩)) ⟨h1, h2⟩
    exact ⟨r', ⟨lt_of_lt_of_le ha_mem.1 hr'mem.1, lt_of_le_of_lt hr'mem.2 hb_mem.2⟩, hr'eq⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hσ_open 0 ⟨r₀, ⟨by linarith, by linarith⟩, hσ_r₀⟩
  have hIoo_δ : Ioo (-δ) δ ⊆ σ '' I_r := fun s hs =>
    hδ_sub (Metric.mem_ball.mpr (by simpa [Real.dist_eq, abs_lt] using hs))
  let σInv : ℝ → ℝ := Function.invFunOn σ I_r
  have hσInv_mem : ∀ s ∈ Ioo (-δ) δ, σInv s ∈ I_r := fun s hs => Function.invFunOn_mem (hIoo_δ hs)
  have hσ_σInv : ∀ s ∈ Ioo (-δ) δ, σ (σInv s) = s := fun s hs => Function.invFunOn_eq (hIoo_δ hs)
  have hσInv_σ : ∀ r ∈ I_r, σInv (σ r) = r := fun r hr => hσ_strictMono.injOn.leftInvOn_invFunOn hr
  have hσInv_0 : σInv 0 = r₀ := by simpa [hσ_r₀] using hσInv_σ r₀ ⟨by linarith, by linarith⟩
  have hσInv_cont : ∀ s ∈ Ioo (-δ) δ, ContinuousAt σInv s := by
    intro s hs; rw [Metric.continuousAt_iff]; intro ε hε
    set r := σInv s; have hr := hσInv_mem s hs
    set a' := (max (r₀ - η / 2) (r - ε / 2) + r) / 2
    set b' := (r + min (r₀ + η / 2) (r + ε / 2)) / 2
    have ha'_lt : a' < r := by dsimp [a']; linarith [max_lt hr.1 (by linarith : r - ε / 2 < r)]
    have hb'_lt : r < b' := by dsimp [b']; linarith [lt_min hr.2 (by linarith : r < r + ε / 2)]
    have ha'_mem : a' ∈ I_r := ⟨by dsimp [a']; linarith [le_max_left (r₀ - η / 2) (r - ε / 2), hr.1], by linarith [hr.2]⟩
    have hb'_mem : b' ∈ I_r := ⟨by linarith [hr.1], by dsimp [b']; linarith [min_le_left (r₀ + η / 2) (r + ε / 2), hr.2]⟩
    have hlo : σ a' < s := by rw [← hσ_σInv s hs]; exact hσ_strictMono ha'_mem hr ha'_lt
    have hhi : s < σ b' := by rw [← hσ_σInv s hs]; exact hσ_strictMono hr hb'_mem hb'_lt
    refine ⟨min (min (s - σ a') (σ b' - s)) (min (s + δ) (δ - s)),
      lt_min (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)) (lt_min (by linarith [hs.1]) (by linarith [hs.2])),
      fun s' hs' => ?_⟩
    rw [Real.dist_eq, lt_min_iff, lt_min_iff, lt_min_iff] at hs'
    rcases hs' with ⟨⟨hd1, hd2⟩, hd3, hd4⟩
    have hs'_I : s' ∈ Ioo (-δ) δ :=
      ⟨by linarith [(abs_lt.mp hd3).1], by linarith [(abs_lt.mp hd4).2]⟩
    have hlt1 : a' < σInv s' := by
      by_contra hle; push Not at hle
      have := hσ_strictMono.monotoneOn (hσInv_mem s' hs'_I) ha'_mem hle
      rw [hσ_σInv s' hs'_I] at this
      linarith [(abs_lt.mp hd1).1]
    have hlt2 : σInv s' < b' := by
      by_contra hle; push Not at hle
      have := hσ_strictMono.monotoneOn hb'_mem (hσInv_mem s' hs'_I) hle
      rw [hσ_σInv s' hs'_I] at this
      linarith [(abs_lt.mp hd2).2]
    rw [Real.dist_eq, abs_lt]
    constructor <;> dsimp [a', b'] at hlt1 hlt2 <;>
      linarith [le_max_right (r₀ - η / 2) (r - ε / 2), min_le_right (r₀ + η / 2) (r + ε / 2)]
  have hσInv_sm : ∀ s ∈ Ioo (-δ) δ, ContDiffAt ℝ ∞ σInv s := by
    intro s hs
    have hr : σInv s ∈ I_r := hσInv_mem s hs
    have hderiv_ne : deriv σ (σInv s) ≠ 0 := by
      rw [(hσ_deriv (σInv s) hr).deriv]; exact ne_of_gt (hspd_pos (σInv s) (Ioo_subset_Icc_self hr))
    have hlef : ∀ᶠ s' in 𝓝 s, σ (σInv s') = s' := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'; exact hσ_σInv s' hs'
    have hinv_sm : ContDiffAt ℝ ∞ σInv s := by
      let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv σ (σInv s)) hderiv_ne)
      have hhf : HasStrictFDerivAt σ (L : ℝ →L[ℝ] ℝ) (σInv s) := by
        have h1 : HasStrictFDerivAt σ (fderiv ℝ σ (σInv s)) (σInv s) :=
          (hσ_sm (σInv s) hr).hasStrictFDerivAt (by simp)
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
        have hv : (fderiv ℝ σ (σInv s)) v = v * deriv σ (σInv s) := by
          rw [show (fderiv ℝ σ (σInv s)) v = v • fderiv ℝ σ (σInv s) 1 by rw [← map_smul, smul_eq_mul, mul_one], smul_eq_mul]
          rfl
        rw [hv]; simp [L, ContinuousLinearEquiv.unitsEquivAut_apply]
      have hloc_sm : ContDiffAt ℝ ∞ (hhf.localInverse σ L (σInv s)) (σ (σInv s)) :=
        (hσ_sm (σInv s) hr).to_localInverse hhf.hasFDerivAt (by simp)
      rw [hσ_σInv s hs] at hloc_sm
      have hev_eq : σInv =ᶠ[𝓝 s] hhf.localInverse σ L (σInv s) := by
        have hev_left : ∀ᶠ r in 𝓝 (σInv s), hhf.localInverse σ L (σInv s) (σ r) = r :=
          hhf.eventually_left_inverse
        filter_upwards [hlef, (hσInv_cont s hs).preimage_mem_nhds hev_left] with s' hs' hl'
        have h := hl'
        change hhf.localInverse σ L (σInv s) (σ (σInv s')) = σInv s' at h
        rw [hs'] at h
        exact h.symm
      exact hloc_sm.congr_of_eventuallyEq hev_eq
    exact hinv_sm
  let ψ : ℝ → Q := fun s => chartCoordInv y (σInv s)
  have hψ_0 : ψ 0 = y := by simp [ψ, hσInv_0, r₀, chartCoordInv_chartCoord (mem_chart_source _ y)]
  have hψ_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ ψ (Ioo (-δ) δ) := fun s hs =>
    (contMDiffAt_chartCoordInv_comp (hσInv_sm s hs) (hIoo_sub (hσInv_mem s hs))).contMDiffWithinAt
  have hψ_unit : IsUnitSpeedOn M ψ (Ioo (-δ) δ) := by
    refine ⟨hψ_sm, fun x₀ s hs hmem => ?_⟩
    have hψs_y : ψ s ∈ (chartAt (Model 1) y).source := chartCoordInv_mem_source (hIoo_sub (hσInv_mem s hs))
    have hderiv_σInv : deriv σInv s = (spd (σInv s))⁻¹ := by
      have h1 := hσ_deriv (σInv s) (hσInv_mem s hs)
      have h2 := (hσInv_sm s hs).differentiableAt (by simp)
      have hev : (σ ∘ σInv) =ᶠ[𝓝 s] id := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'; exact hσ_σInv s' hs'
      have hc := hev.deriv_eq
      rw [deriv_comp s h1.differentiableAt h2, h1.deriv, deriv_id] at hc
      exact eq_inv_of_mul_eq_one_right hc
    have hval_y : M.g y (chartCoord y (ψ s)) * (deriv (fun t => chartCoord y (ψ t)) s)^2 = 1 := by
      have hev : (fun t => chartCoord y (ψ t)) =ᶠ[𝓝 s] σInv := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        exact chartCoord_chartCoordInv (hIoo_sub (hσInv_mem t ht))
      rw [chartCoord_chartCoordInv (hIoo_sub (hσInv_mem s hs)), hev.deriv_eq, hderiv_σInv,
          inv_pow, Real.sq_sqrt (le_of_lt (M.pos y (σInv s) (hIoo_sub (hσInv_mem s hs))))]
      exact mul_inv_cancel₀ (ne_of_gt (M.pos y (σInv s) (hIoo_sub (hσInv_mem s hs))))
    have htr_eq := M.trans y x₀ (chartCoord y (ψ s)) (chartCoord_mem_chartTargetR hψs_y)
      (by rwa [chartCoordInv_chartCoord hψs_y])
    rw [chartCoordInv_chartCoord hψs_y] at htr_eq
    have hev : (fun t => chartCoord x₀ (ψ t)) =ᶠ[𝓝 s]
        (fun t => chartCoord x₀ (chartCoordInv y (chartCoord y (ψ t)))) := by
      have hcont := (hψ_sm.contMDiffAt (isOpen_Ioo.mem_nhds hs)).continuousAt
      filter_upwards [hcont.preimage_mem_nhds ((chartAt (Model 1) y).open_source.mem_nhds hψs_y)] with t ht
      rw [chartCoordInv_chartCoord ht]
    have hd_ψ := (contDiffAt_chartCoord_comp isOpen_Ioo hψ_sm hs hψs_y).differentiableAt (by simp)
    have hd_tr : DifferentiableAt ℝ (fun t => chartCoord x₀ (chartCoordInv y t)) (chartCoord y (ψ s)) :=
      (contDiffAt_chartTransition (chartCoord_mem_chartTargetR hψs_y)
        (by rwa [chartCoordInv_chartCoord hψs_y])).differentiableAt (by simp)
    rw [hev.deriv_eq, show (fun t => chartCoord x₀ (chartCoordInv y (chartCoord y (ψ t)))) =
        (fun t => chartCoord x₀ (chartCoordInv y t)) ∘ (fun t => chartCoord y (ψ t)) from rfl,
      deriv_comp s hd_tr hd_ψ]
    calc M.g x₀ (chartCoord x₀ (ψ s)) *
          (deriv (fun r => chartCoord x₀ (chartCoordInv y r)) (chartCoord y (ψ s)) *
            deriv (fun t => chartCoord y (ψ t)) s)^2
        = (M.g x₀ (chartCoord x₀ (ψ s)) *
            (deriv (fun r => chartCoord x₀ (chartCoordInv y r)) (chartCoord y (ψ s)))^2) *
          (deriv (fun t => chartCoord y (ψ t)) s)^2 := by ring
      _ = M.g y (chartCoord y (ψ s)) * (deriv (fun t => chartCoord y (ψ t)) s)^2 := by rw [← htr_eq]
      _ = 1 := hval_y
  have hψ_inj : InjOn ψ (Ioo (-δ) δ) := fun s₁ hs₁ s₂ hs₂ h => by
    have := congrArg (chartCoord y) h
    rw [chartCoord_chartCoordInv (hIoo_sub (hσInv_mem s₁ hs₁)),
        chartCoord_chartCoordInv (hIoo_sub (hσInv_mem s₂ hs₂))] at this
    rw [← hσ_σInv s₁ hs₁, ← hσ_σInv s₂ hs₂, this]
  have hψ_open : ∀ ε : ℝ, 0 < ε → ε ≤ δ → IsOpen (ψ '' Ioo (-ε) ε) := by
    intro ε _ hεδ
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨s, hs, rfl⟩
    have hsδ : s ∈ Ioo (-δ) δ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsrc : ψ s ∈ (chartAt (Model 1) y).source := chartCoordInv_mem_source (hIoo_sub (hσInv_mem s hsδ))
    have h1 := (chartAt (Model 1) y).open_source.mem_nhds hsrc
    have h2 : chartCoord y ⁻¹' I_r ∈ 𝓝 (ψ s) :=
      (continuousAt_chartCoord hsrc).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by rw [chartCoord_chartCoordInv (hIoo_sub (hσInv_mem s hsδ))]; exact hσInv_mem s hsδ))
    have h3 : (fun w => σ (chartCoord y w)) ⁻¹' Ioo (-ε) ε ∈ 𝓝 (ψ s) :=
      ((hσ_sm (chartCoord y (ψ s)) (by rw [chartCoord_chartCoordInv (hIoo_sub (hσInv_mem s hsδ))]; exact hσInv_mem s hsδ)).continuousAt.comp
        (continuousAt_chartCoord hsrc)).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by change σ (chartCoord y (chartCoordInv y (σInv s))) ∈ Ioo (-ε) ε; rw [chartCoord_chartCoordInv (hIoo_sub (hσInv_mem s hsδ)), hσ_σInv s hsδ]; exact hs))
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    exact ⟨σ (chartCoord y w), hw3, by show chartCoordInv y (σInv (σ (chartCoord y w))) = w; rw [hσInv_σ _ hw2, chartCoordInv_chartCoord hw1]⟩
  exact ⟨δ, ψ, hδ_pos, hψ_0, hψ_unit, hψ_inj, hψ_open⟩

/-- Local uniqueness of unit-speed curves matching position and velocity at `s₀`. -/
private lemma unitSpeed_eq_locally {Q : Type} [TopologicalSpace Q] [ChartedSpace (Model 1) Q]
    [IsManifold (𝓡 1) ∞ Q] {M : Metric1D Q} {φ₁ φ₂ : ℝ → Q} {I₁ I₂ : Set ℝ} {s₀ : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (h₁ : IsUnitSpeedOn M φ₁ I₁) (h₂ : IsUnitSpeedOn M φ₂ I₂)
    (hs₁ : s₀ ∈ I₁) (hs₂ : s₀ ∈ I₂) (heq : φ₁ s₀ = φ₂ s₀)
    (hd_eq : deriv (fun s => chartCoord (φ₁ s₀) (φ₁ s)) s₀ = deriv (fun s => chartCoord (φ₁ s₀) (φ₂ s)) s₀) :
    ∀ᶠ s in 𝓝 s₀, φ₁ s = φ₂ s ∧
      deriv (fun t => chartCoord (φ₁ s) (φ₁ t)) s = deriv (fun t => chartCoord (φ₁ s) (φ₂ t)) s := by
  set y := φ₁ s₀
  have hy : y ∈ (chartAt (Model 1) y).source := mem_chart_source _ y
  set r₀ := chartCoord y y
  have hr₀ : r₀ ∈ chartTargetR y := chartCoord_mem_chartTargetR hy
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp (isOpen_chartTargetR y) r₀ hr₀
  let I_r : Set ℝ := Ioo (r₀ - η / 2) (r₀ + η / 2)
  have hIoo_sub : I_r ⊆ chartTargetR y := fun r hr =>
    hη_sub (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]))
  let spd : ℝ → ℝ := fun r => Real.sqrt (M.g y r)
  have hspd_cont : ContinuousOn spd I_r := fun r hr =>
    ((Real.contDiffAt_sqrt (ne_of_gt (M.pos y r (hIoo_sub hr)))).comp r (M.smooth y r (hIoo_sub hr))).continuousAt.continuousWithinAt
  let σ : ℝ → ℝ := fun r => ∫ u in r₀..r, spd u
  have hσ_deriv : ∀ r ∈ I_r, HasDerivAt σ (spd r) r := fun r hr =>
    intervalIntegral.integral_hasDerivAt_right
      ((hspd_cont.mono (fun u hu => by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hr.1, hr.2])).intervalIntegrable)
      (hspd_cont.stronglyMeasurableAtFilter isOpen_Ioo (μ := volume) r hr)
      (hspd_cont.continuousAt (isOpen_Ioo.mem_nhds hr))
  have hσ_inj : InjOn σ I_r :=
    (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun r hr => (hσ_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr => by rw [interior_Ioo] at hr; rw [(hσ_deriv r hr).deriv]; exact Real.sqrt_pos.mpr (M.pos y r (hIoo_sub hr)))).injOn
  let f₁ : ℝ → ℝ := fun s => chartCoord y (φ₁ s)
  let f₂ : ℝ → ℝ := fun s => chartCoord y (φ₂ s)
  have hgood : ∀ᶠ s in 𝓝 s₀,
      s ∈ I₁ ∧ s ∈ I₂ ∧ φ₁ s ∈ (chartAt (Model 1) y).source ∧ φ₂ s ∈ (chartAt (Model 1) y).source ∧
      f₁ s ∈ I_r ∧ f₂ s ∈ I_r := by
    have hc1 := (h₁.1.contMDiffAt (hI₁.mem_nhds hs₁)).continuousAt
    have hc2 := (h₂.1.contMDiffAt (hI₂.mem_nhds hs₂)).continuousAt
    have hy2 : φ₂ s₀ ∈ (chartAt (Model 1) y).source := by rwa [← heq]
    filter_upwards [hI₁.mem_nhds hs₁, hI₂.mem_nhds hs₂,
      hc1.preimage_mem_nhds ((chartAt (Model 1) y).open_source.mem_nhds hy),
      hc2.preimage_mem_nhds ((chartAt (Model 1) y).open_source.mem_nhds hy2),
      ((continuousAt_chartCoord hy).comp hc1).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by change f₁ s₀ ∈ I_r; simp [f₁, y, r₀]; constructor <;> linarith)),
      ((continuousAt_chartCoord hy2).comp hc2).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by change f₂ s₀ ∈ I_r; simp [f₂, ← heq, y, r₀]; constructor <;> linarith))]
      with s h1s h2s h3s h4s h5s h6s
    exact ⟨h1s, h2s, h3s, h4s, h5s, h6s⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hgood
  have hI_δ : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
      s ∈ I₁ ∧ s ∈ I₂ ∧ φ₁ s ∈ (chartAt (Model 1) y).source ∧ φ₂ s ∈ (chartAt (Model 1) y).source ∧
      f₁ s ∈ I_r ∧ f₂ s ∈ I_r := fun s hs =>
    hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hd1 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), HasDerivAt (fun u => σ (f₁ u)) (spd (f₁ s) * deriv f₁ s) s := fun s hs =>
    (hσ_deriv (f₁ s) (hI_δ s hs).2.2.2.2.1).comp s
      (((contDiffAt_chartCoord_comp hI₁ h₁.1 (hI_δ s hs).1 (hI_δ s hs).2.2.1).differentiableAt (by simp)).hasDerivAt)
  have hd2 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), HasDerivAt (fun u => σ (f₂ u)) (spd (f₂ s) * deriv f₂ s) s := fun s hs =>
    (hσ_deriv (f₂ s) (hI_δ s hs).2.2.2.2.2).comp s
      (((contDiffAt_chartCoord_comp hI₂ h₂.1 (hI_δ s hs).2.1 (hI_δ s hs).2.2.2.1).differentiableAt (by simp)).hasDerivAt)
  have hsgn_const : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), spd (f₁ s) * deriv f₁ s = spd (f₂ s) * deriv f₂ s := by
    have hg_cont : ContinuousOn (fun s => spd (f₁ s) * deriv f₁ s - spd (f₂ s) * deriv f₂ s) (Ioo (s₀ - δ) (s₀ + δ)) := by
      intro s hs
      have hp := hI_δ s hs
      have hcf1 := contDiffAt_chartCoord_comp hI₁ h₁.1 hp.1 hp.2.2.1
      have hcf2 := contDiffAt_chartCoord_comp hI₂ h₂.1 hp.2.1 hp.2.2.2.1
      exact (((hspd_cont.continuousAt (isOpen_Ioo.mem_nhds hp.2.2.2.2.1)).comp hcf1.continuousAt |>.mul
        ((hcf1.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const)).sub
        ((hspd_cont.continuousAt (isOpen_Ioo.mem_nhds hp.2.2.2.2.2)).comp hcf2.continuousAt |>.mul
        ((hcf2.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const))).continuousWithinAt
    have hd_val : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
        (spd (f₁ s) * deriv f₁ s)^2 = 1 ∧ (spd (f₂ s) * deriv f₂ s)^2 = 1 := fun s hs =>
      ⟨by rw [mul_pow, Real.sq_sqrt (le_of_lt (M.pos y (f₁ s) (hIoo_sub (hI_δ s hs).2.2.2.2.1)))]; exact h₁.2 y s (hI_δ s hs).1 (hI_δ s hs).2.2.1,
       by rw [mul_pow, Real.sq_sqrt (le_of_lt (M.pos y (f₂ s) (hIoo_sub (hI_δ s hs).2.2.2.2.2)))]; exact h₂.2 y s (hI_δ s hs).2.1 (hI_δ s hs).2.2.2.1⟩
    have hclopen : IsClopen ({s : Ioo (s₀ - δ) (s₀ + δ) | spd (f₁ s.1) * deriv f₁ s.1 - spd (f₂ s.1) * deriv f₂ s.1 = 0}) := by
      refine ⟨isClosed_singleton.preimage hg_cont.restrict, ?_⟩
      have : {s : Ioo (s₀ - δ) (s₀ + δ) | spd (f₁ s.1) * deriv f₁ s.1 - spd (f₂ s.1) * deriv f₂ s.1 = 0} =
          (fun s : Ioo (s₀ - δ) (s₀ + δ) => spd (f₁ s.1) * deriv f₁ s.1 - spd (f₂ s.1) * deriv f₂ s.1) ⁻¹' Ioo (-1) 1 := by
        ext ⟨s, hs⟩; simp only [mem_setOf_eq, mem_preimage, mem_Ioo]
        rcases sq_eq_one_iff.mp (hd_val s hs).1 with h1 | h1 <;>
        rcases sq_eq_one_iff.mp (hd_val s hs).2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
      rw [this]; exact isOpen_Ioo.preimage hg_cont.restrict
    haveI : ConnectedSpace (Ioo (s₀ - δ) (s₀ + δ)) := isConnected_iff_connectedSpace.mp (isConnected_Ioo (by linarith))
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exfalso
      have : (⟨s₀, by linarith, by linarith⟩ : Ioo (s₀ - δ) (s₀ + δ)) ∈
          {s : Ioo (s₀ - δ) (s₀ + δ) | spd (f₁ s.1) * deriv f₁ s.1 - spd (f₂ s.1) * deriv f₂ s.1 = 0} :=
        sub_eq_zero.mpr (by dsimp [f₁, f₂]; rw [← heq, hd_eq])
      rw [hemp] at this; exact this
    · intro s hs
      exact sub_eq_zero.mp (by
        have : (⟨s, hs⟩ : Ioo (s₀ - δ) (s₀ + δ)) ∈
            {s : Ioo (s₀ - δ) (s₀ + δ) | spd (f₁ s.1) * deriv f₁ s.1 - spd (f₂ s.1) * deriv f₂ s.1 = 0} := by
          rw [huniv]; trivial
        exact this)
  have hconst : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), σ (f₁ s) - σ (f₂ s) = σ (f₁ s₀) - σ (f₂ s₀) := fun s hs =>
    (convex_Ioo (s₀ - δ) (s₀ + δ)).is_const_of_fderivWithin_eq_zero
      (f := fun s => σ (f₁ s) - σ (f₂ s))
      (fun u hu => ((hd1 u hu).sub (hd2 u hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hd : HasDerivAt (fun s => σ (f₁ s) - σ (f₂ s)) (spd (f₁ u) * deriv f₁ u - spd (f₂ u) * deriv f₂ u) u :=
          (hd1 u hu).sub (hd2 u hu)
        rw [hsgn_const u hu, sub_self] at hd
        rw [fderivWithin_of_isOpen isOpen_Ioo hu, hd.hasFDerivAt.fderiv]
        ext; simp)
      hs ⟨by linarith, by linarith⟩
  have heq_on : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), φ₁ s = φ₂ s := fun s hs => by
    have hp := hI_δ s hs
    have hσeq : σ (f₁ s) = σ (f₂ s) := by
      have := hconst s hs
      have h0 : σ (f₁ s₀) - σ (f₂ s₀) = 0 := by simp [f₁, f₂, y, heq]
      linarith
    have hf_eq := hσ_inj hp.2.2.2.2.1 hp.2.2.2.2.2 hσeq
    rw [← chartCoordInv_chartCoord hp.2.2.1, ← chartCoordInv_chartCoord hp.2.2.2.1]
    exact congrArg (chartCoordInv y) hf_eq
  filter_upwards [isOpen_Ioo.mem_nhds (show s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) by constructor <;> linarith)] with s hs
  refine ⟨heq_on s hs, Filter.EventuallyEq.deriv_eq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact congrArg (chartCoord (φ₁ s)) (heq_on t ht)

/-- Global uniqueness of unit-speed curves on any preconnected open overlap. -/
private lemma unitSpeed_eq_on {Q : Type} [TopologicalSpace Q] [T2Space Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q] {M : Metric1D Q}
    {φ₁ φ₂ : ℝ → Q} {I₁ I₂ : Set ℝ} {s₀ : ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (h₁ : IsUnitSpeedOn M φ₁ I₁) (h₂ : IsUnitSpeedOn M φ₂ I₂)
    (hs₀ : s₀ ∈ I₁ ∩ I₂) (heq : φ₁ s₀ = φ₂ s₀)
    (hd_eq : deriv (fun s => chartCoord (φ₁ s₀) (φ₁ s)) s₀ = deriv (fun s => chartCoord (φ₁ s₀) (φ₂ s)) s₀)
    {s : ℝ} (hs : s ∈ I₁ ∩ I₂) (hconn : IsPreconnected (I₁ ∩ I₂)) : φ₁ s = φ₂ s := by
  let P : ℝ → Prop := fun t =>
    φ₁ t = φ₂ t ∧ deriv (fun u => chartCoord (φ₁ t) (φ₁ u)) t = deriv (fun u => chartCoord (φ₁ t) (φ₂ u)) t
  have hA_open : IsOpen ({t : ↥(I₁ ∩ I₂) | P t.1}) := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, ht1, ht2⟩ ⟨hteq, htd⟩
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds
      (unitSpeed_eq_locally hI₁ hI₂ h₁ h₂ ht1 ht2 hteq htd)
  have hA_closed : IsClosed ({t : ↥(I₁ ∩ I₂) | P t.1}) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨t, ht1, ht2⟩ hnot
    by_cases hteq : φ₁ t = φ₂ t
    · have hd_ne : deriv (fun u => chartCoord (φ₁ t) (φ₁ u)) t ≠
          deriv (fun u => chartCoord (φ₁ t) (φ₂ u)) t := fun h => hnot ⟨hteq, h⟩
      set y := φ₁ t
      have hy1 : φ₁ t ∈ (chartAt (Model 1) y).source := mem_chart_source _ _
      have hy2 : φ₂ t ∈ (chartAt (Model 1) y).source := by rw [← hteq]; exact hy1
      have hc1 := (h₁.1.contMDiffAt (hI₁.mem_nhds ht1)).continuousAt
      have hc2 := (h₂.1.contMDiffAt (hI₂.mem_nhds ht2)).continuousAt
      have hcd1 := contDiffAt_chartCoord_comp hI₁ h₁.1 ht1 hy1
      have hcd2 := contDiffAt_chartCoord_comp hI₂ h₂.1 ht2 hy2
      have hcont_d1 : ContinuousAt (deriv (fun u => chartCoord y (φ₁ u))) t :=
        (hcd1.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const
      have hcont_d2 : ContinuousAt (deriv (fun u => chartCoord y (φ₂ u))) t :=
        (hcd2.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const
      have hev_ne : ∀ᶠ u in 𝓝 t,
          deriv (fun w => chartCoord y (φ₁ w)) u ≠ deriv (fun w => chartCoord y (φ₂ w)) u :=
        ((hcont_d1.sub hcont_d2).eventually_ne (sub_ne_zero.mpr hd_ne)).mono fun u hu h => hu (sub_eq_zero.mpr h)
      have hpre : {u | ¬ P u} ∈ 𝓝 t := by
        filter_upwards [hev_ne, hI₁.mem_nhds ht1, hI₂.mem_nhds ht2,
          hc1.preimage_mem_nhds ((chartAt (Model 1) y).open_source.mem_nhds hy1),
          hc2.preimage_mem_nhds ((chartAt (Model 1) y).open_source.mem_nhds hy2)] with u hne hu1 hu2 huy1 huy2 hPu
        apply hne
        have h1u := (h₁.1.contMDiffAt (hI₁.mem_nhds hu1)).continuousAt
        have h2u := (h₂.1.contMDiffAt (hI₂.mem_nhds hu2)).continuousAt
        have heq1 : (fun w => chartCoord y (φ₁ w)) =ᶠ[𝓝 u]
            (fun w => chartCoord y (chartCoordInv (φ₁ u) (chartCoord (φ₁ u) (φ₁ w)))) := by
          filter_upwards [h1u.preimage_mem_nhds ((chartAt (Model 1) (φ₁ u)).open_source.mem_nhds (mem_chart_source _ _))] with w hw
          rw [chartCoordInv_chartCoord hw]
        have heq2 : (fun w => chartCoord y (φ₂ w)) =ᶠ[𝓝 u]
            (fun w => chartCoord y (chartCoordInv (φ₁ u) (chartCoord (φ₁ u) (φ₂ w)))) := by
          filter_upwards [h2u.preimage_mem_nhds ((chartAt (Model 1) (φ₁ u)).open_source.mem_nhds (by rw [hPu.1]; exact mem_chart_source _ _))] with w hw
          rw [chartCoordInv_chartCoord hw]
        have hdt := (contDiffAt_chartTransition (chartCoord_mem_chartTargetR (mem_chart_source (Model 1) (φ₁ u)))
          (by rw [chartCoordInv_chartCoord (mem_chart_source (Model 1) (φ₁ u))]; exact huy1)).differentiableAt (by simp)
        have hd1u := (contDiffAt_chartCoord_comp hI₁ h₁.1 hu1 (mem_chart_source (Model 1) (φ₁ u))).differentiableAt (by simp)
        have hd2u := (contDiffAt_chartCoord_comp hI₂ h₂.1 hu2
          (show φ₂ u ∈ (chartAt (Model 1) (φ₁ u)).source by rw [← hPu.1]; exact mem_chart_source (Model 1) (φ₁ u))).differentiableAt (by simp)
        rw [heq1.deriv_eq, heq2.deriv_eq]
        change deriv ((fun t => chartCoord y (chartCoordInv (φ₁ u) t)) ∘ (fun w => chartCoord (φ₁ u) (φ₁ w))) u =
               deriv ((fun t => chartCoord y (chartCoordInv (φ₁ u) t)) ∘ (fun w => chartCoord (φ₁ u) (φ₂ w))) u
        have hdt2 : DifferentiableAt ℝ (fun t => chartCoord y (chartCoordInv (φ₁ u) t)) (chartCoord (φ₁ u) (φ₂ u)) := by
          rwa [← hPu.1]
        rw [deriv_comp u hdt hd1u, deriv_comp u hdt2 hd2u, hPu.1, show deriv (fun s => chartCoord (φ₂ u) (φ₁ s)) u = deriv (fun s => chartCoord (φ₂ u) (φ₂ s)) u from by simpa [hPu.1] using hPu.2]
      exact (continuous_subtype_val.continuousAt (x := (⟨t, ht1, ht2⟩ : ↥(I₁ ∩ I₂)))).preimage_mem_nhds hpre
    · have hc1 := (h₁.1.contMDiffAt (hI₁.mem_nhds ht1)).continuousAt
      have hc2 := (h₂.1.contMDiffAt (hI₂.mem_nhds ht2)).continuousAt
      obtain ⟨U, V, hUo, hVo, htU, htV, hdisj⟩ := t2_separation hteq
      have hpre : {u | ¬ P u} ∈ 𝓝 t := by
        filter_upwards [hc1.preimage_mem_nhds (hUo.mem_nhds htU), hc2.preimage_mem_nhds (hVo.mem_nhds htV)] with u huU huV hPu
        exact Set.disjoint_left.mp hdisj huU (hPu.1 ▸ huV)
      exact (continuous_subtype_val.continuousAt (x := (⟨t, ht1, ht2⟩ : ↥(I₁ ∩ I₂)))).preimage_mem_nhds hpre
  have : ConnectedSpace ↥(I₁ ∩ I₂) := isConnected_iff_connectedSpace.mp ⟨⟨s₀, hs₀⟩, hconn⟩
  rcases isClopen_iff.mp ⟨hA_closed, hA_open⟩ with hemp | huniv
  · exfalso
    have : (⟨s₀, hs₀⟩ : ↥(I₁ ∩ I₂)) ∈ {t : ↥(I₁ ∩ I₂) | P t.1} := ⟨heq, hd_eq⟩
    rw [hemp] at this; exact this
  · exact ((show (⟨s, hs⟩ : ↥(I₁ ∩ I₂)) ∈ {t : ↥(I₁ ∩ I₂) | P t.1} by rw [huniv]; trivial)).1

/-- Every compact connected T2 smooth `1`-manifold admits a smooth `1`-periodic covering
parametrization `CircleParam Q`. -/
theorem exists_circleParam (Q : Type) [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
    [ConnectedSpace Q] [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q] :
    Nonempty (CircleParam Q) := by
  obtain ⟨M⟩ := exists_metric1D Q
  obtain ⟨x₀⟩ := (inferInstance : Nonempty Q)
  obtain ⟨δ₀, φ₀, hδ₀_pos, hφ₀_0, hφ₀_unit, hφ₀_inj, _⟩ := exists_localUnitSpeed M x₀
  let IsExt : (ℝ → Q) → ℝ → ℝ → Prop := fun φ a b =>
    a < 0 ∧ 0 < b ∧ IsUnitSpeedOn M φ (Ioo a b) ∧ φ 0 = x₀ ∧
      deriv (fun s => chartCoord x₀ (φ s)) 0 = deriv (fun s => chartCoord x₀ (φ₀ s)) 0
  let dom : Set ℝ := {t : ℝ | ∃ φ a b, IsExt φ a b ∧ t ∈ Ioo a b}
  have hdom_eq : ∀ {φ₁ a₁ b₁ φ₂ a₂ b₂ t}, IsExt φ₁ a₁ b₁ → IsExt φ₂ a₂ b₂ →
      t ∈ Ioo a₁ b₁ → t ∈ Ioo a₂ b₂ → φ₁ t = φ₂ t := fun h1 h2 ht1 ht2 =>
    unitSpeed_eq_on isOpen_Ioo isOpen_Ioo h1.2.2.1 h2.2.2.1
      ⟨⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩⟩
      (h1.2.2.2.1.trans h2.2.2.2.1.symm)
      (by rw [h1.2.2.2.1, h1.2.2.2.2, h2.2.2.2.2])
      ⟨ht1, ht2⟩ ((convex_Ioo _ _).inter (convex_Ioo _ _)).isPreconnected
  have hdom_open : IsOpen dom := isOpen_iff_mem_nhds.mpr fun _ ⟨φ, a, b, hExt, ht⟩ =>
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun _ hs => ⟨φ, a, b, hExt, hs⟩
  have hExt₀ : IsExt φ₀ (-δ₀) δ₀ := ⟨by linarith, hδ₀_pos, hφ₀_unit, hφ₀_0, rfl⟩
  have hdom_0 : Ioo (-δ₀) δ₀ ⊆ dom := fun _ ht => ⟨φ₀, -δ₀, δ₀, hExt₀, ht⟩
  classical
  let γ : ℝ → Q := fun t => if ht : t ∈ dom then ht.choose t else x₀
  have hγ_eq : ∀ {φ a b t}, IsExt φ a b → t ∈ Ioo a b → γ t = φ t := fun hExt ht => by
    have hmem : _ ∈ dom := ⟨_, _, _, hExt, ht⟩
    rw [show γ _ = hmem.choose _ from dif_pos hmem]
    rcases hmem.choose_spec with ⟨_, _, hExt', ht'⟩
    exact hdom_eq hExt' hExt ht' ht
  have hγ_unit_on : ∀ {a b}, Ioo a b ⊆ dom → a < 0 → 0 < b → IsExt γ a b := by
    intro a b hsub ha hb
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ (Ioo a b) := fun t ht => by
      rcases hsub ht with ⟨φ, _, _, hExt, ht'⟩
      have hev : γ =ᶠ[𝓝 t] φ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht') fun _ hs => hγ_eq hExt hs
      exact ((hExt.2.2.1.1.contMDiffAt (isOpen_Ioo.mem_nhds ht')).congr_of_eventuallyEq hev).contMDiffWithinAt
    have hunit : IsUnitSpeedOn M γ (Ioo a b) := ⟨hsm, fun x t ht _ => by
      rcases hsub ht with ⟨φ, _, _, hExt, ht'⟩
      have hev : γ =ᶠ[𝓝 t] φ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht') fun _ hs => hγ_eq hExt hs
      rw [hγ_eq hExt ht', Filter.EventuallyEq.deriv_eq (hev.mono fun _ hs => congrArg (chartCoord x) hs)]
      exact hExt.2.2.1.2 x t ht' (by rwa [← hγ_eq hExt ht'])⟩
    have hev0 : γ =ᶠ[𝓝 0] φ₀ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, hδ₀_pos⟩) fun _ hs => hγ_eq hExt₀ hs
    exact ⟨ha, hb, hunit, by rw [hγ_eq hExt₀ ⟨by linarith, hδ₀_pos⟩, hφ₀_0],
      Filter.EventuallyEq.deriv_eq (hev0.mono fun _ hs => congrArg (chartCoord x₀) hs)⟩
  have extend_at : ∀ {a b t₁ δ : ℝ} {ψ : ℝ → Q},
      IsExt γ a b → t₁ ∈ Ioo a b → 0 < δ → IsUnitSpeedOn M ψ (Ioo (-δ) δ) →
      ∀ s₁ ∈ Ioo (-δ) δ, ψ s₁ = γ t₁ →
      ∃ φ, IsExt φ (min a (t₁ - δ + |s₁|)) (max b (t₁ + δ - |s₁|)) := by
    intro a b t₁ δ ψ hExt ht₁ hδ hψ s₁ hs₁ heq
    have hsq1 := hExt.2.2.1.2 (γ t₁) t₁ ht₁ (mem_chart_source _ _)
    have hsq2 := hψ.2 (γ t₁) s₁ hs₁ (by rw [heq]; exact mem_chart_source _ _)
    have hgpos := M.pos (γ t₁) (chartCoord (γ t₁) (γ t₁)) (chartCoord_mem_chartTargetR (mem_chart_source _ _))
    rw [heq] at hsq2
    have hsqd := mul_left_cancel₀ (ne_of_gt hgpos) (hsq2.trans hsq1.symm)
    have hdf := (contDiffAt_chartCoord_comp isOpen_Ioo hψ.1 hs₁ (by rw [heq]; exact mem_chart_source _ _)).differentiableAt (by simp)
    obtain ⟨ε, hε_mem, hd_match⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        deriv (fun t => chartCoord (γ t₁) (ψ (ε * t + (s₁ - ε * t₁)))) t₁ =
        deriv (fun t => chartCoord (γ t₁) (γ t)) t₁ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqd with hp | hn
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [deriv_comp_affine (f := fun s => chartCoord (γ t₁) (ψ s)) (ε := 1) (c := s₁ - 1 * t₁) (by rwa [show 1 * t₁ + (s₁ - 1 * t₁) = s₁ by ring])]
        have h1 : deriv (fun s => chartCoord (γ t₁) (ψ s)) (1 * t₁ + (s₁ - 1 * t₁)) =
            deriv (fun s => chartCoord (γ t₁) (ψ s)) s₁ := by congr 1; ring
        rw [h1, mul_one, hp]
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [deriv_comp_affine (f := fun s => chartCoord (γ t₁) (ψ s)) (ε := -1) (c := s₁ - (-1) * t₁) (by rwa [show (-1) * t₁ + (s₁ - (-1) * t₁) = s₁ by ring])]
        have h1 : deriv (fun s => chartCoord (γ t₁) (ψ s)) ((-1) * t₁ + (s₁ - (-1) * t₁)) =
            deriv (fun s => chartCoord (γ t₁) (ψ s)) s₁ := by congr 1; ring
        rw [h1, hn]; ring
    let ψ_sh : ℝ → Q := fun t => ψ (ε * t + (s₁ - ε * t₁))
    have hsub : Ioo (t₁ - δ + |s₁|) (t₁ + δ - |s₁|) ⊆ (fun t => ε * t + (s₁ - ε * t₁)) ⁻¹' Ioo (-δ) δ := by
      intro t ht; show -δ < ε * t + (s₁ - ε * t₁) ∧ ε * t + (s₁ - ε * t₁) < δ
      have habs : |t - t₁| < δ - |s₁| := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [show ε * t + (s₁ - ε * t₁) = s₁ + ε * (t - t₁) by ring]
      exact abs_lt.mp (calc |s₁ + ε * (t - t₁)| ≤ |s₁| + |ε * (t - t₁)| := abs_add_le _ _
        _ = |s₁| + |t - t₁| := by rw [abs_mul]; rcases hε_mem with rfl | rfl <;> simp
        _ < δ := by linarith)
    have haff := unitSpeed_comp_affine isOpen_Ioo hε_mem hψ (c := s₁ - ε * t₁)
    have hψ_sh_unit : IsUnitSpeedOn M ψ_sh (Ioo (t₁ - δ + |s₁|) (t₁ + δ - |s₁|)) :=
      ⟨haff.1.mono hsub, fun x t ht hmem => haff.2 x t (hsub ht) hmem⟩
    have ht₁_sh : t₁ ∈ Ioo (t₁ - δ + |s₁|) (t₁ + δ - |s₁|) := by
      have := abs_lt.mpr hs₁; exact ⟨by linarith, by linarith⟩
    have hoverlap : ∀ t ∈ Ioo a b ∩ Ioo (t₁ - δ + |s₁|) (t₁ + δ - |s₁|), γ t = ψ_sh t := fun t ht =>
      unitSpeed_eq_on isOpen_Ioo isOpen_Ioo hExt.2.2.1 hψ_sh_unit ⟨ht₁, ht₁_sh⟩
        (by dsimp [ψ_sh]; rw [show ε * t₁ + (s₁ - ε * t₁) = s₁ by ring]; exact heq.symm) hd_match.symm ht
        ((convex_Ioo _ _).inter (convex_Ioo _ _)).isPreconnected
    let gl : ℝ → Q := fun t => if t ∈ Ioo a b then γ t else ψ_sh t
    have hgl_eq1 : ∀ t ∈ Ioo a b, gl t = γ t := fun _ ht => if_pos ht
    have hgl_eq2 : ∀ t ∈ Ioo (t₁ - δ + |s₁|) (t₁ + δ - |s₁|), gl t = ψ_sh t := fun t ht => by
      by_cases h : t ∈ Ioo a b
      · change (if t ∈ Ioo a b then γ t else ψ_sh t) = ψ_sh t
        rw [if_pos h]; exact hoverlap t ⟨h, ht⟩
      · exact if_neg h
    have hgl_cov : ∀ t ∈ Ioo (min a (t₁ - δ + |s₁|)) (max b (t₁ + δ - |s₁|)),
        t ∈ Ioo a b ∨ t ∈ Ioo (t₁ - δ + |s₁|) (t₁ + δ - |s₁|) := fun t ht => by
      by_cases h1 : t ∈ Ioo a b
      · exact Or.inl h1
      · right; constructor
        · by_contra hle; push Not at hle; apply h1
          have ha_lt : a < t := by
            rcases le_or_gt a (t₁ - δ + |s₁|) with h | h
            · linarith [ht.1, min_eq_left h]
            · linarith [ht.1, min_eq_right (le_of_lt h)]
          exact ⟨ha_lt, by linarith [ht₁.2, ht₁_sh.1]⟩
        · by_contra hge; push Not at hge; apply h1
          have ht_lt_b : t < b := by
            rcases le_or_gt b (t₁ + δ - |s₁|) with h | h
            · linarith [ht.2, max_eq_right h]
            · linarith [ht.2, max_eq_left (le_of_lt h)]
          exact ⟨by linarith [ht₁.1, ht₁_sh.2], ht_lt_b⟩
    have hgl_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ gl (Ioo (min a (t₁ - δ + |s₁|)) (max b (t₁ + δ - |s₁|))) := fun t ht => by
      rcases hgl_cov t ht with h1 | h2
      · exact ((hExt.2.2.1.1.contMDiffAt (isOpen_Ioo.mem_nhds h1)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h1) fun _ hs => hgl_eq1 _ hs)).contMDiffWithinAt
      · exact ((hψ_sh_unit.1.contMDiffAt (isOpen_Ioo.mem_nhds h2)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h2) fun _ hs => hgl_eq2 _ hs)).contMDiffWithinAt
    have hgl_unit : IsUnitSpeedOn M gl (Ioo (min a (t₁ - δ + |s₁|)) (max b (t₁ + δ - |s₁|))) :=
      ⟨hgl_sm, fun x t ht _ => by
        rcases hgl_cov t ht with h1 | h2
        · have hev : gl =ᶠ[𝓝 t] γ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h1) fun _ hs => hgl_eq1 _ hs
          rw [hgl_eq1 t h1, Filter.EventuallyEq.deriv_eq (hev.mono fun _ hs => congrArg (chartCoord x) hs)]
          exact hExt.2.2.1.2 x t h1 (by rwa [← hgl_eq1 t h1])
        · have hev : gl =ᶠ[𝓝 t] ψ_sh := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h2) fun _ hs => hgl_eq2 _ hs
          rw [hgl_eq2 t h2, Filter.EventuallyEq.deriv_eq (hev.mono fun _ hs => congrArg (chartCoord x) hs)]
          exact hψ_sh_unit.2 x t h2 (by rwa [← hgl_eq2 t h2])⟩
    have hev0 : gl =ᶠ[𝓝 0] γ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hExt.1, hExt.2.1⟩) fun _ hs => hgl_eq1 _ hs
    exact ⟨gl, lt_of_le_of_lt (min_le_left _ _) hExt.1, lt_of_lt_of_le hExt.2.1 (le_max_left _ _),
      hgl_unit, by rw [hgl_eq1 0 ⟨hExt.1, hExt.2.1⟩, hExt.2.2.2.1],
      by rw [Filter.EventuallyEq.deriv_eq (hev0.mono fun _ hs => congrArg (chartCoord x₀) hs), hExt.2.2.2.2]⟩
  -- Completeness: dom = univ
  have hdom_univ : dom = univ := by
    have hpos : ∀ t : ℝ, 0 ≤ t → t ∈ dom := by
      intro t ht; by_contra hnot
      let S_bad : Set ℝ := {u : ℝ | 0 ≤ u ∧ u ∉ dom}
      have hne : S_bad.Nonempty := ⟨t, ht, hnot⟩
      have hbdd : BddBelow S_bad := ⟨0, fun _ hu => hu.1⟩
      set b := sInf S_bad
      have hb_ge : δ₀ ≤ b := le_csInf hne fun u hu => by
        by_contra hlt; push Not at hlt; exact hu.2 (hdom_0 ⟨by linarith [hu.1], hlt⟩)
      have hI_sub : Ioo (-δ₀) b ⊆ dom := fun u hu => by
        by_cases hneg : u < 0
        · exact hdom_0 ⟨hu.1, by linarith⟩
        · push Not at hneg; by_contra hunot; linarith [csInf_le hbdd ⟨hneg, hunot⟩, hu.2]
      have hExt_b := hγ_unit_on hI_sub (by linarith) (by linarith)
      have : (𝓝[<] b).NeBot := nhdsLT_neBot b
      obtain ⟨y, _, hy_cl⟩ := isCompact_univ.exists_mapClusterPt (f := 𝓝[<] b) (u := γ)
        (Filter.tendsto_principal.mpr (Eventually.of_forall fun _ => trivial))
      obtain ⟨δ, ψ, hδ_pos, hψ_0, hψ_unit, _, hψ_open⟩ := exists_localUnitSpeed M y
      have hV_mem := (hψ_open (δ / 2) (by linarith) (by linarith)).mem_nhds ⟨0, ⟨by linarith, by linarith⟩, hψ_0⟩
      obtain ⟨t₁, h1, h2⟩ := ((mapClusterPt_iff_frequently.mp hy_cl) _ hV_mem).and_eventually
        (Ioo_mem_nhdsLT (max_lt (by linarith) (by linarith) : max (-δ₀) (b - δ / 4) < b)) |>.exists
      rcases h1 with ⟨s₁, hs₁, hψs₁⟩
      obtain ⟨φ, hExt_new⟩ := extend_at hExt_b ⟨lt_of_le_of_lt (le_max_left _ _) h2.1, h2.2⟩ hδ_pos hψ_unit s₁
        ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩ hψs₁
      have hb_mem : b ∈ dom := ⟨φ, _, _, hExt_new, ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith),
        lt_of_lt_of_le (by have : |s₁| < δ / 2 := abs_lt.mpr ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
                           linarith [lt_of_le_of_lt (le_max_right _ _) h2.1]) (le_max_right _ _)⟩⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hdom_open b hb_mem
      obtain ⟨u, huS, hult⟩ := exists_lt_of_csInf_lt hne (by linarith : b < b + r)
      exact huS.2 (hr_sub (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [csInf_le hbdd huS])))
    have hneg : ∀ t : ℝ, t ≤ 0 → t ∈ dom := by
      intro t ht; by_contra hnot
      let S_bad : Set ℝ := {u : ℝ | u ≤ 0 ∧ u ∉ dom}
      have hne : S_bad.Nonempty := ⟨t, ht, hnot⟩
      have hbdd : BddAbove S_bad := ⟨0, fun _ hu => hu.1⟩
      set a := sSup S_bad
      have ha_le : a ≤ -δ₀ := csSup_le hne fun u hu => by
        by_contra hgt; push Not at hgt; exact hu.2 (hdom_0 ⟨hgt, by linarith [hu.1]⟩)
      have hI_sub : Ioo a δ₀ ⊆ dom := fun u hu => by
        by_cases hp : 0 < u
        · exact hdom_0 ⟨by linarith, hu.2⟩
        · push Not at hp; by_contra hunot; linarith [le_csSup hbdd ⟨hp, hunot⟩, hu.1]
      have hExt_a := hγ_unit_on hI_sub (by linarith) hδ₀_pos
      have : (𝓝[>] a).NeBot := nhdsGT_neBot a
      obtain ⟨y, _, hy_cl⟩ := isCompact_univ.exists_mapClusterPt (f := 𝓝[>] a) (u := γ)
        (Filter.tendsto_principal.mpr (Eventually.of_forall fun _ => trivial))
      obtain ⟨δ, ψ, hδ_pos, hψ_0, hψ_unit, _, hψ_open⟩ := exists_localUnitSpeed M y
      have hV_mem := (hψ_open (δ / 2) (by linarith) (by linarith)).mem_nhds ⟨0, ⟨by linarith, by linarith⟩, hψ_0⟩
      obtain ⟨t₁, h1, h2⟩ := ((mapClusterPt_iff_frequently.mp hy_cl) _ hV_mem).and_eventually
        (Ioo_mem_nhdsGT (lt_min (by linarith) (by linarith) : a < min δ₀ (a + δ / 4))) |>.exists
      rcases h1 with ⟨s₁, hs₁, hψs₁⟩
      obtain ⟨φ, hExt_new⟩ := extend_at hExt_a ⟨h2.1, lt_of_lt_of_le h2.2 (min_le_left _ _)⟩ hδ_pos hψ_unit s₁
        ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩ hψs₁
      have ha_mem : a ∈ dom := ⟨φ, _, _, hExt_new, ⟨lt_of_le_of_lt (min_le_right _ _) (by
          have : |s₁| < δ / 2 := abs_lt.mpr ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
          linarith [lt_of_lt_of_le h2.2 (min_le_right _ _)]),
        lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hdom_open a ha_mem
      obtain ⟨u, huS, hugt⟩ := exists_lt_of_lt_csSup hne (by linarith : a - r < a)
      exact huS.2 (hr_sub (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_csSup hbdd huS])))
    ext t; simp only [mem_univ, iff_true]
    exact (le_total 0 t).elim (hpos t) (hneg t)
  have hγ_unit : IsUnitSpeedOn M γ univ := ⟨fun t _ => by
    rcases (hdom_univ.symm ▸ mem_univ t) with ⟨φ, _, _, hExt, htab⟩
    exact ((hExt.2.2.1.1.contMDiffAt (isOpen_Ioo.mem_nhds htab)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htab) fun _ hs => hγ_eq hExt hs)).contMDiffWithinAt,
    fun x t _ _ => by
      rcases (hdom_univ.symm ▸ mem_univ t) with ⟨φ, _, _, hExt, htab⟩
      have hev : (fun s => chartCoord x (γ s)) =ᶠ[𝓝 t] (fun s => chartCoord x (φ s)) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htab) fun _ hs => congrArg (chartCoord x) (hγ_eq hExt hs)
      rw [hγ_eq hExt htab, hev.deriv_eq]
      exact hExt.2.2.1.2 x t htab (by rwa [← hγ_eq hExt htab])⟩
  have hno_refl : ∀ {a b : ℝ}, (∀ u : ℝ, γ (a + u) = γ (b - u)) → False := by
    intro a b hrefl
    set m := (a + b) / 2
    have hsym : ∀ u : ℝ, γ (m + u) = γ (m - u) := fun u => by
      convert hrefl (u + (b - a) / 2) using 2 <;> ring
    have hd_m := (contDiffAt_chartCoord_comp isOpen_univ hγ_unit.1 (t := m) trivial (mem_chart_source (Model 1) (γ m))).differentiableAt (by simp)
    have hdl := deriv_comp_affine (f := fun t => chartCoord (γ m) (γ t)) (ε := 1) (c := m) (t := 0) (by simpa using hd_m)
    have hdr := deriv_comp_affine (f := fun t => chartCoord (γ m) (γ t)) (ε := -1) (c := m) (t := 0) (by simpa using hd_m)
    have hev : (fun u => chartCoord (γ m) (γ (1 * u + m))) = (fun u => chartCoord (γ m) (γ ((-1) * u + m))) :=
      funext fun u => congrArg (chartCoord (γ m)) (by convert hsym u using 2 <;> ring)
    have hdeq : deriv (fun t => chartCoord (γ m) (γ t)) m = -deriv (fun t => chartCoord (γ m) (γ t)) m := by
      have := congrArg (fun f => deriv f 0) hev
      rw [hdl, hdr] at this; simpa using this
    have hu := hγ_unit.2 (γ m) m trivial (mem_chart_source _ _)
    rw [show deriv (fun t => chartCoord (γ m) (γ t)) m = 0 by linarith] at hu; norm_num at hu
  have hγ_per_of_eq : ∀ {t₁ t₂ : ℝ}, γ t₁ = γ t₂ → ∀ s : ℝ, γ (t₁ + s) = γ (t₂ + s) := by
    intro t₁ t₂ heq
    set z := γ t₁
    have hsq1 := hγ_unit.2 z t₁ trivial (mem_chart_source _ _)
    have hsq2 := hγ_unit.2 z t₂ trivial (by rw [← heq]; exact mem_chart_source _ _)
    have hgpos := M.pos z (chartCoord z z) (chartCoord_mem_chartTargetR (mem_chart_source _ _))
    rw [show γ t₂ = z from heq.symm] at hsq2
    have hsqd := mul_left_cancel₀ (ne_of_gt hgpos) (hsq1.trans hsq2.symm)
    have hd1 := (contDiffAt_chartCoord_comp isOpen_univ hγ_unit.1 (t := t₁) trivial (mem_chart_source (Model 1) z)).differentiableAt (by simp)
    have hd2 := (contDiffAt_chartCoord_comp isOpen_univ hγ_unit.1 (t := t₂) trivial (by rw [← heq]; exact mem_chart_source (Model 1) z)).differentiableAt (by simp)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqd with hp | hn
    · have h1 := unitSpeed_comp_affine isOpen_univ (Or.inl rfl) hγ_unit (c := t₁)
      have h2 := unitSpeed_comp_affine isOpen_univ (Or.inl rfl) hγ_unit (c := t₂)
      intro s
      have := unitSpeed_eq_on (s₀ := 0) isOpen_univ isOpen_univ h1 h2 ⟨trivial, trivial⟩
        (by simpa using heq) (by
          rw [show γ (1 * 0 + t₁) = z by simp [z],
              deriv_comp_affine (f := fun u => chartCoord z (γ u)) (by simpa using hd1),
              deriv_comp_affine (f := fun u => chartCoord z (γ u)) (by simpa using hd2)]
          simpa using hp) (s := s) ⟨trivial, trivial⟩ (by simpa using isPreconnected_univ)
      simpa [add_comm] using this
    · exfalso
      have h1 := unitSpeed_comp_affine isOpen_univ (Or.inl rfl) hγ_unit (c := t₁)
      have h2 := unitSpeed_comp_affine isOpen_univ (Or.inr rfl) hγ_unit (c := t₂)
      refine hno_refl (a := t₁) (b := t₂) fun s => ?_
      have := unitSpeed_eq_on (s₀ := 0) isOpen_univ isOpen_univ h1 h2 ⟨trivial, trivial⟩
        (by simpa using heq) (by
          rw [show γ (1 * 0 + t₁) = z by simp [z],
              deriv_comp_affine (f := fun u => chartCoord z (γ u)) (by simpa using hd1),
              deriv_comp_affine (f := fun u => chartCoord z (γ u)) (by simpa using hd2)]
          simp only [zero_add, one_mul, mul_one, mul_neg, neg_mul, neg_zero]
          linarith) (s := s) ⟨trivial, trivial⟩ (by simpa using isPreconnected_univ)
      simpa [add_comm, sub_eq_add_neg] using this
  -- Non-injectivity via compactness and local unit-speed charts
  have hnon_inj : ∃ p : ℝ, 0 < p ∧ γ p = γ 0 := by
    choose δL ψL hδL_pos hψL_0 hψL_unit _ hψL_open using exists_localUnitSpeed M
    obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun y => ψL y '' Ioo (-δL y / 2) (δL y / 2))
      (fun y => by simpa only [neg_div] using hψL_open y (δL y / 2) (by linarith [hδL_pos y]) (by linarith [hδL_pos y]))
      (fun y _ => mem_iUnion.mpr ⟨y, 0, ⟨by linarith [hδL_pos y], by linarith [hδL_pos y]⟩, hψL_0 y⟩)
    have hF_ne : F.Nonempty := by
      rcases mem_iUnion₂.mp (hF_cov (mem_univ x₀)) with ⟨y, hyF, _⟩; exact ⟨y, hyF⟩
    set D : ℝ := F.sup' hF_ne δL
    have hD_pos : 0 < D := lt_of_lt_of_le (hδL_pos hF_ne.choose) (Finset.le_sup' δL hF_ne.choose_spec)
    choose f hfF hfmem using fun k : Fin (F.card + 1) =>
      show ∃ y ∈ F, γ (↑k * (3 * D)) ∈ ψL y '' Ioo (-δL y / 2) (δL y / 2) from
        let ⟨y, hyF, hm⟩ := mem_iUnion₂.mp (hF_cov (mem_univ (γ (↑k * (3 * D))))); ⟨y, hyF, hm⟩
    have hnot_inj : ¬ Function.Injective f := fun hinj => by
      have := Fintype.card_le_of_injective (fun k => (⟨f k, hfF k⟩ : F)) (fun _ _ h => hinj (congrArg Subtype.val h))
      simp at this
    obtain ⟨k₁, k₂, hfk, hk_ne⟩ := Function.not_injective_iff.mp hnot_inj
    wlog hlt : (k₁ : ℕ) < (k₂ : ℕ) generalizing k₁ k₂
    · exact this k₂ k₁ hfk.symm hk_ne.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hk_ne (Fin.ext h.symm)))
    set y := f k₁
    have hδ_le : δL y ≤ D := Finset.le_sup' δL (hfF k₁)
    obtain ⟨s₁, hs₁, hψ1⟩ := hfmem k₁
    have hmem2 : γ (↑k₂ * (3 * D)) ∈ ψL y '' Ioo (-δL y / 2) (δL y / 2) := by
      have := hfmem k₂; rwa [← hfk] at this
    obtain ⟨s₂, hs₂, hψ2⟩ := hmem2
    set t₁ := (↑(k₁ : ℕ) : ℝ) * (3 * D)
    set t₂ := (↑(k₂ : ℕ) : ℝ) * (3 * D)
    have hgap : 3 * D ≤ t₂ - t₁ := by
      have h1 : (1 : ℝ) ≤ (↑(k₂ : ℕ) : ℝ) - (↑(k₁ : ℕ) : ℝ) := by
        have hsub : 1 ≤ (k₂ : ℕ) - (k₁ : ℕ) := Nat.sub_pos_of_lt hlt
        have hc : (1 : ℝ) ≤ ↑((k₂ : ℕ) - (k₁ : ℕ)) := by exact_mod_cast hsub
        rwa [Nat.cast_sub (le_of_lt hlt)] at hc
      nlinarith
    have hs₁_in : s₁ ∈ Ioo (-δL y) (δL y) := ⟨by linarith [hs₁.1, hδL_pos y], by linarith [hs₁.2, hδL_pos y]⟩
    have hs₂_in : s₂ ∈ Ioo (-δL y) (δL y) := ⟨by linarith [hs₂.1, hδL_pos y], by linarith [hs₂.2, hδL_pos y]⟩
    have hsq1 := hγ_unit.2 (ψL y s₁) t₁ trivial (by rw [← hψ1]; exact mem_chart_source _ _)
    have hsq2 := (hψL_unit y).2 (ψL y s₁) s₁ hs₁_in (mem_chart_source _ _)
    have hgpos := M.pos (ψL y s₁) (chartCoord (ψL y s₁) (ψL y s₁)) (chartCoord_mem_chartTargetR (mem_chart_source _ _))
    have hsq1' : M.g (ψL y s₁) (chartCoord (ψL y s₁) (ψL y s₁)) * deriv (fun s => chartCoord (ψL y s₁) (γ s)) t₁ ^ 2 = 1 := by
      have h := hsq1; rw [hψ1.symm] at h; exact h
    have hsqd := mul_left_cancel₀ (ne_of_gt hgpos) (hsq2.trans hsq1'.symm)
    have hdf1 := (contDiffAt_chartCoord_comp isOpen_Ioo (hψL_unit y).1 hs₁_in (mem_chart_source _ _)).differentiableAt (by simp)
    have hdf2 := (contDiffAt_chartCoord_comp isOpen_univ hγ_unit.1 trivial (by rw [← hψ1]; exact mem_chart_source _ _)).differentiableAt (by simp)
    obtain ⟨ε, hε_mem, hd_eq⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        deriv (fun h => chartCoord (ψL y s₁) (ψL y (ε * h + s₁))) 0 =
        deriv (fun h => chartCoord (ψL y s₁) (γ (1 * h + t₁))) 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqd with hp | hn
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [deriv_comp_affine (f := fun s => chartCoord (ψL y s₁) (ψL y s)) (by simpa using hdf1),
            deriv_comp_affine (f := fun s => chartCoord (ψL y s₁) (γ s)) (by simpa using hdf2)]
        simpa using hp
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [deriv_comp_affine (f := fun s => chartCoord (ψL y s₁) (ψL y s)) (by simpa using hdf1),
            deriv_comp_affine (f := fun s => chartCoord (ψL y s₁) (γ s)) (by simpa using hdf2)]
        simp only [mul_one, mul_neg, neg_mul, one_mul, zero_add, neg_zero, zero_mul]; linarith
    have hε_sq : ε^2 = 1 := by rcases hε_mem with rfl | rfl <;> norm_num
    set h := ε * (s₂ - s₁)
    have hpre_I : (fun u => ε * u + s₁) ⁻¹' Ioo (-δL y) (δL y) =
        if ε = 1 then Ioo (-δL y - s₁) (δL y - s₁) else Ioo (s₁ - δL y) (s₁ + δL y) := by
      ext u; rcases hε_mem with rfl | rfl
      · simp only [↓reduceIte, mem_preimage, mem_Ioo, one_mul]
        exact ⟨fun hm => ⟨by linarith [hm.1], by linarith [hm.2]⟩, fun hm => ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, mem_preimage, mem_Ioo, neg_mul, one_mul]
        exact ⟨fun hm => ⟨by linarith [hm.2], by linarith [hm.1]⟩, fun hm => ⟨by linarith [hm.2], by linarith [hm.1]⟩⟩
    have hI_conn : IsPreconnected ((fun u => ε * u + s₁) ⁻¹' Ioo (-δL y) (δL y)) := by
      rw [hpre_I]; split_ifs <;> exact (convex_Ioo _ _).isPreconnected
    have h0_mem : (0 : ℝ) ∈ (fun u => ε * u + s₁) ⁻¹' Ioo (-δL y) (δL y) := by
      show -δL y < ε * 0 + s₁ ∧ ε * 0 + s₁ < δL y; simpa using hs₁_in
    have hh_mem : h ∈ (fun u => ε * u + s₁) ⁻¹' Ioo (-δL y) (δL y) := by
      show -δL y < ε * (ε * (s₂ - s₁)) + s₁ ∧ ε * (ε * (s₂ - s₁)) + s₁ < δL y
      rw [show ε * (ε * (s₂ - s₁)) + s₁ = s₂ by rw [← mul_assoc, ← sq, hε_sq]; ring]; exact hs₂_in
    have heq_t : ψL y s₂ = γ (h + t₁) := by
      have := unitSpeed_eq_on (isOpen_Ioo.preimage ((continuous_const.mul continuous_id).add continuous_const))
        isOpen_univ (unitSpeed_comp_affine isOpen_Ioo hε_mem (hψL_unit y) (c := s₁))
        (unitSpeed_comp_affine isOpen_univ (Or.inl rfl) hγ_unit (c := t₁))
        ⟨h0_mem, trivial⟩ (by simpa using hψ1) (by simpa [hψ1] using hd_eq)
        ⟨hh_mem, trivial⟩ (by rw [inter_univ]; exact hI_conn)
      have hl : ε * h + s₁ = s₂ := by show ε * (ε * (s₂ - s₁)) + s₁ = s₂; rw [← mul_assoc, ← sq, hε_sq]; ring
      simpa [hl, add_comm] using this
    have hh_abs : |h| < δL y := by
      rw [abs_mul, show |ε| = 1 by rcases hε_mem with rfl | rfl <;> simp, one_mul, abs_lt]
      constructor <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
    refine ⟨t₂ - (h + t₁), by linarith [(abs_lt.mp hh_abs).2], ?_⟩
    simpa [sub_eq_add_neg, add_comm, add_left_comm] using (hγ_per_of_eq (heq_t.symm.trans hψ2) (-(h + t₁))).symm
  -- Minimal period T > 0, periodicity, injectivity on [0, T), surjectivity
  let P_per : Set ℝ := {p : ℝ | 0 < p ∧ γ p = γ 0}
  have hP_lb : ∀ p ∈ P_per, δ₀ ≤ p := fun p ⟨hp_pos, hpeq⟩ => by
    by_contra hlt; push Not at hlt
    have := hφ₀_inj ⟨by linarith, hlt⟩ ⟨by linarith, hδ₀_pos⟩
      (by rw [← hγ_eq hExt₀ ⟨by linarith, hlt⟩, ← hγ_eq hExt₀ ⟨by linarith, hδ₀_pos⟩, hpeq])
    linarith
  set T := sInf P_per
  have hT_pos : 0 < T := lt_of_lt_of_le hδ₀_pos (le_csInf hnon_inj hP_lb)
  have hT_eq0 : γ T = γ 0 := by
    have hcl : IsClosed P_per := by
      have : P_per = Ici δ₀ ∩ γ ⁻¹' {γ 0} := by
        ext p; exact ⟨fun hp => ⟨hP_lb p hp, hp.2⟩, fun ⟨hge, heq⟩ => ⟨lt_of_lt_of_le hδ₀_pos hge, heq⟩⟩
      rw [this]; exact isClosed_Ici.inter (isClosed_singleton.preimage (contMDiffOn_univ.mp hγ_unit.1 |>.continuous))
    exact (hcl.csInf_mem hnon_inj ⟨δ₀, hP_lb⟩).2
  have hγ_per : ∀ s : ℝ, γ (s + T) = γ s := fun s => by simpa [add_comm] using hγ_per_of_eq hT_eq0 s
  have hγ_inj : InjOn γ (Ico 0 T) := fun s₁ hs₁ s₂ hs₂ heq => by
    by_contra hne
    wlog hlt : s₁ < s₂ generalizing s₁ s₂
    · exact this s₂ hs₂ s₁ hs₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hp : s₂ - s₁ ∈ P_per := ⟨by linarith, by simpa [sub_eq_add_neg, add_comm] using (hγ_per_of_eq heq (-s₁)).symm⟩
    linarith [csInf_le ⟨δ₀, hP_lb⟩ hp, hs₁.1, hs₂.2]
  have hγ_surj : Function.Surjective γ := by
    have hrange_closed : IsClosed (range γ) := by
      have hper_int : ∀ u (k : ℤ), γ (u + k * T) = γ u := fun u k => by
        induction k using Int.induction_on with
        | zero => simp
        | succ m ih => rw [show u + ↑(m + 1 : ℤ) * T = (u + ↑(m : ℤ) * T) + T by push_cast; ring, hγ_per, ih]
        | pred m ih =>
          have hp := hγ_per (u + ↑(-(m : ℤ) - 1) * T)
          rw [show (u + ↑(-(m : ℤ) - 1) * T) + T = u + ↑(-(m : ℤ)) * T by push_cast; ring] at hp
          exact hp.symm.trans ih
      have hreq : range γ = γ '' Icc 0 T := by
        ext y; constructor
        · rintro ⟨t, rfl⟩
          set n := Int.floor (t / T)
          exact ⟨t - n * T,
            ⟨by have := (le_div_iff₀ hT_pos).mp (Int.floor_le (t / T)); linarith,
             by have := (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (t / T)); linarith⟩,
            by rw [show t - n * T = t + ↑(-n) * T by push_cast; ring, hper_int]⟩
        · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
      rw [hreq]; exact (isCompact_Icc.image (contMDiffOn_univ.mp hγ_unit.1 |>.continuous)).isClosed
    have hrange_open : IsOpen (range γ) := isOpen_iff_mem_nhds.mpr <| by
      rintro _ ⟨t, rfl⟩
      obtain ⟨δ, ψ, hδ_pos, hψ_0, hψ_unit, _, hψ_open⟩ := exists_localUnitSpeed M (γ t)
      have hsq1 := hγ_unit.2 (γ t) t trivial (mem_chart_source _ _)
      have hsq2 := hψ_unit.2 (γ t) 0 ⟨by linarith, hδ_pos⟩ (by rw [hψ_0]; exact mem_chart_source _ _)
      have hgpos := M.pos (γ t) (chartCoord (γ t) (γ t)) (chartCoord_mem_chartTargetR (mem_chart_source _ _))
      rw [hψ_0] at hsq2
      have hsqd := mul_left_cancel₀ (ne_of_gt hgpos) (hsq2.trans hsq1.symm)
      have hdf1 := (contDiffAt_chartCoord_comp isOpen_Ioo hψ_unit.1 ⟨by linarith, hδ_pos⟩ (by rw [hψ_0]; exact mem_chart_source _ _)).differentiableAt (by simp)
      have hdf2 := (contDiffAt_chartCoord_comp isOpen_univ hγ_unit.1 (t := t) trivial (mem_chart_source (Model 1) (γ t))).differentiableAt (by simp)
      obtain ⟨ε, hε_mem, hd_eq⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
          deriv (fun s => chartCoord (γ t) (ψ (ε * s + 0))) 0 =
          deriv (fun s => chartCoord (γ t) (γ (1 * s + t))) 0 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqd with hp | hn
        · refine ⟨1, Or.inl rfl, ?_⟩
          rw [deriv_comp_affine (f := fun u => chartCoord (γ t) (ψ u)) (by simpa using hdf1),
              deriv_comp_affine (f := fun u => chartCoord (γ t) (γ u)) (by simpa using hdf2)]; simpa using hp
        · refine ⟨-1, Or.inr rfl, ?_⟩
          rw [deriv_comp_affine (f := fun u => chartCoord (γ t) (ψ u)) (by simpa using hdf1),
              deriv_comp_affine (f := fun u => chartCoord (γ t) (γ u)) (by simpa using hdf2)]
          simp only [mul_one, mul_neg, neg_mul, one_mul, zero_add, neg_zero, zero_mul]; linarith
      have heq_I : (fun u => ε * u + 0) ⁻¹' Ioo (-δ) δ = Ioo (-δ) δ := by
        ext u; rcases hε_mem with rfl | rfl <;> simp [and_comm]
      have hε_sq : ε^2 = 1 := by rcases hε_mem with rfl | rfl <;> norm_num
      refine Filter.mem_of_superset ((hψ_open δ hδ_pos le_rfl).mem_nhds ⟨0, ⟨by linarith, hδ_pos⟩, hψ_0⟩) ?_
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨ε * s + t, ?_⟩
      have := unitSpeed_eq_on (by rw [heq_I]; exact isOpen_Ioo) isOpen_univ
        (unitSpeed_comp_affine isOpen_Ioo hε_mem hψ_unit (c := 0))
        (unitSpeed_comp_affine isOpen_univ (Or.inl rfl) hγ_unit (c := t))
        ⟨by rw [heq_I]; exact ⟨by linarith, hδ_pos⟩, trivial⟩
        (by simp [hψ_0]) (by rw [show ψ (ε * 0 + 0) = γ t by simpa using hψ_0]; simpa using hd_eq)
        (s := ε * s) ⟨by rw [heq_I]; rcases hε_mem with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2], trivial⟩
        (by rw [heq_I, inter_univ]; exact (convex_Ioo _ _).isPreconnected)
      have hl : ε * (ε * s) + 0 = s := by rw [← mul_assoc, ← sq, hε_sq]; ring
      simpa [hl] using this.symm
    rcases isClopen_iff.mp ⟨hrange_closed, hrange_open⟩ with hemp | huniv
    · exfalso; have : γ 0 ∈ range γ := ⟨0, rfl⟩; rw [hemp] at this; exact this
    · intro y; rw [← mem_range, huniv]; trivial
  refine ⟨⟨fun t => γ (T * t),
    (contMDiffOn_univ.mp hγ_unit.1).comp ((contDiff_const.mul contDiff_id).contMDiff),
    fun t => by rw [show T * (t + 1) = T * t + T by ring, hγ_per],
    fun y => let ⟨u, hu⟩ := hγ_surj y; ⟨u / T, by dsimp; rw [mul_div_cancel₀ _ (ne_of_gt hT_pos), hu]⟩,
    fun s₁ hs₁ s₂ hs₂ h => mul_left_cancel₀ (ne_of_gt hT_pos)
      (hγ_inj ⟨by nlinarith [hs₁.1], by nlinarith [hs₁.2]⟩ ⟨by nlinarith [hs₂.1], by nlinarith [hs₂.2]⟩ h),
    fun t => by
      have hd_γ := (contDiffAt_chartCoord_comp isOpen_univ hγ_unit.1 (t := T * t) trivial (mem_chart_source (Model 1) (γ (T * t)))).differentiableAt (by simp)
      rw [show (fun s => chartCoord (γ (T * t)) (γ (T * s))) =
          (fun s => chartCoord (γ (T * t)) (γ (T * s + 0))) by funext s; simp,
        deriv_comp_affine (f := fun u => chartCoord (γ (T * t)) (γ u)) (ε := T) (c := 0) (by simpa using hd_γ)]
      refine mul_ne_zero (fun h0 => ?_) (ne_of_gt hT_pos)
      have hu := hγ_unit.2 (γ (T * t)) (T * t) trivial (mem_chart_source _ _)
      rw [show deriv (fun u => chartCoord (γ (T * t)) (γ u)) (T * t) = 0 by simpa using h0] at hu
      norm_num at hu⟩⟩

end HeliumNearbyLag1D
end Manifold1DSec

section CotangentCoverSec
open Manifold Bundle Set Filter Topology
open scoped Manifold ContDiff Bundle

namespace HeliumNearbyLag1D.Cotangent

open OMA.S_wp_nearby_lagrangian_conjecture

/-- Exact canonical formula for `symplectic` in the extended chart at `z`:
`symplectic z v w = a.2 b.1 - b.2 a.1`, where `a, b` are the chart pushforwards of `v, w`! -/
lemma symplectic_eq_chart {n : ℕ} {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q]
    (z : Cotangent n Q) (v w : TangentSpace (CotModel n) z) :
    let c := extChartAt (CotModel n) z
    let a := mfderiv (CotModel n) 𝓘(ℝ, Model n × DualModel n) c z v
    let b := mfderiv (CotModel n) 𝓘(ℝ, Model n × DualModel n) c z w
    symplectic z v w = a.2 b.1 - b.2 a.1 := by
  intro c a b
  -- Step 1: On c.target, pullback u x = x.2 u.1!
  have hpull_eq : ∀ (u : Model n × DualModel n) (x : Model n × DualModel n), x ∈ c.target →
      liouville (c.symm x) (mfderiv 𝓘(ℝ, Model n × DualModel n) (CotModel n) c.symm x u) = x.2 u.1 := by
    intro u x hx
    unfold liouville
    -- Base projection composed with c.symm equals (chartAt z.1).symm ∘ Prod.fst
    have hproj_eq : (fun y : Model n × DualModel n => (c.symm y).1) =
        (fun y : Model n × DualModel n => (chartAt (Model n) z.1).symm y.1) := by
      funext y
      simp only [c, FiberBundle.chartedSpace_chartAt, mfld_simps]
      rfl
    have hc_symm_diff : MDifferentiableAt 𝓘(ℝ, Model n × DualModel n) (CotModel n) c.symm x :=
      ((contMDiffOn_extChartAt_symm (I := CotModel n) (n := ∞) (x := z)).contMDiffAt
        ((isOpen_extChartAt_target (I := CotModel n) z).mem_nhds hx)).mdifferentiableAt (by simp)
    have hproj_diff : MDifferentiableAt (CotModel n) (𝓡 n) (fun w : Cotangent n Q => w.1) (c.symm x) :=
      (contMDiff_proj (n := ∞) (IB := 𝓡 n) (F := DualModel n)
        (E := fun y : Q => TangentSpace (𝓡 n) y →L[ℝ] Bundle.Trivial Q ℝ y)).mdifferentiable (by simp) |>.mdifferentiableAt
    have hcomp_app : mfderiv (CotModel n) (𝓡 n) (fun w : Cotangent n Q => w.1) (c.symm x)
        (mfderiv 𝓘(ℝ, Model n × DualModel n) (CotModel n) c.symm x u) =
        mfderiv 𝓘(ℝ, Model n × DualModel n) (𝓡 n) (fun y : Model n × DualModel n => (c.symm y).1) x u :=
      congrArg (fun L => L u) (mfderiv_comp x hproj_diff hc_symm_diff).symm
    change (c.symm x).2 (mfderiv (CotModel n) (𝓡 n) (fun w : Cotangent n Q => w.1) (c.symm x)
      (mfderiv 𝓘(ℝ, Model n × DualModel n) (CotModel n) c.symm x u)) = x.2 u.1
    rw [hcomp_app]
    -- The base coordinate of c.symm x lies in the chart source at z.1
    have hx_src : (c.symm x).1 ∈ (chartAt (Model n) z.1).source := by
      have hm : c.symm x ∈ c.source := c.map_target hx
      simp only [c, FiberBundle.chartedSpace_chartAt, mfld_simps] at hm
      exact hm.1.1
    -- Compute (c (c.symm x)).2 using hom_trivializationAt
    have hright : c (c.symm x) = x := c.right_inv hx
    have hc_snd : (c (c.symm x)).2 =
        (c.symm x).2.comp
          ((trivializationAt (Model n) (TangentSpace (𝓡 n)) z.1).symmL ℝ (c.symm x).1) := by
      change (trivializationAt (DualModel n)
        (fun y : Q => TangentSpace (𝓡 n) y →L[ℝ] Bundle.Trivial Q ℝ y) z.1 (c.symm x)).2 = _
      rw [hom_trivializationAt, Bundle.Trivialization.continuousLinearMap_apply]
      ext v
      have htr : trivializationAt ℝ (Bundle.Trivial Q ℝ) z.1 = Bundle.Trivial.trivialization Q ℝ :=
        Bundle.Trivial.eq_trivialization Q ℝ _
      simp only [Bundle.Trivialization.continuousLinearMapAt_apply, ContinuousLinearMap.comp_apply,
        htr, Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
    have hsymmL_eq : (trivializationAt (Model n) (TangentSpace (𝓡 n)) z.1).symmL ℝ (c.symm x).1 u.1 =
        mfderiv 𝓘(ℝ, Model n × DualModel n) (𝓡 n) (fun y : Model n × DualModel n => (c.symm y).1) x u := by
      rw [hproj_eq]
      have hsub : (fun y : Model n × DualModel n => (chartAt (Model n) z.1).symm y.1) =
          (extChartAt (𝓡 n) z.1).symm ∘ Prod.fst := by
        funext y; simp
      rw [hsub]
      have hx1 : x.1 ∈ (extChartAt (𝓡 n) z.1).target := by
        simp only [c, FiberBundle.chartedSpace_chartAt, mfld_simps] at hx ⊢
        exact hx.1.1
      have hd1 : MDifferentiableAt 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) z.1).symm x.1 :=
        ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (x := z.1)).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 n) z.1).mem_nhds hx1)).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt 𝓘(ℝ, Model n × DualModel n) 𝓘(ℝ, Model n) Prod.fst x :=
        ((contDiff_fst.contMDiff (n := ∞)).mdifferentiable (by simp)).mdifferentiableAt
      rw [mfderiv_comp x hd1 hd2]
      have hfst : mfderiv 𝓘(ℝ, Model n × DualModel n) 𝓘(ℝ, Model n) Prod.fst x u = u.1 := by
        rw [mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]; rfl
      change (trivializationAt (Model n) (TangentSpace (𝓡 n)) z.1).symmL ℝ (c.symm x).1 u.1 =
        mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) z.1).symm x.1 (mfderiv 𝓘(ℝ, Model n × DualModel n) 𝓘(ℝ, Model n) Prod.fst x u)
      rw [hfst]
      have hsymm_eq : mfderiv 𝓘(ℝ, Model n) (𝓡 n) (extChartAt (𝓡 n) z.1).symm x.1 u.1 =
          (trivializationAt (Model n) (TangentSpace (𝓡 n)) z.1).symmL ℝ
            ((extChartAt (𝓡 n) z.1).symm x.1) u.1 := by
        have hy_src : (extChartAt (𝓡 n) z.1).symm x.1 ∈ (chartAt (Model n) z.1).source := by
          have := (extChartAt (𝓡 n) z.1).map_target hx1; simpa [extChartAt_source] using this
        rw [TangentBundle.symmL_trivializationAt (I := 𝓡 n) hy_src,
            (extChartAt (𝓡 n) z.1).right_inv hx1, show range (𝓡 n) = univ by simp, mfderivWithin_univ]
        rfl
      have hy_eq : (extChartAt (𝓡 n) z.1).symm x.1 = (c.symm x).1 := by
        simpa [extChartAt_coe_symm] using (congrFun hproj_eq x).symm
      rw [← hy_eq, hsymm_eq]
    rw [← hsymmL_eq]
    change ((c.symm x).2.comp
      ((trivializationAt (Model n) (TangentSpace (𝓡 n)) z.1).symmL ℝ (c.symm x).1)) u.1 = x.2 u.1
    rw [← hc_snd, hright]
  -- Step 2: Differentiate linear map x ↦ x.2 u.1 at c z!
  have hfderiv : ∀ u : Model n × DualModel n, ∀ v' : Model n × DualModel n,
      fderiv ℝ (fun x : Model n × DualModel n =>
        liouville (c.symm x) (mfderiv 𝓘(ℝ, Model n × DualModel n) (CotModel n) c.symm x u)) (c z) v' =
      v'.2 u.1 := by
    intro u v'
    have hnhds : c.target ∈ 𝓝 (c z) :=
      (isOpen_extChartAt_target (I := CotModel n) z).mem_nhds (mem_extChartAt_target (I := CotModel n) z)
    have hev : (fun x : Model n × DualModel n =>
        liouville (c.symm x) (mfderiv 𝓘(ℝ, Model n × DualModel n) (CotModel n) c.symm x u)) =ᶠ[𝓝 (c z)]
        (fun x : Model n × DualModel n => x.2 u.1) := by
      filter_upwards [hnhds] with x hx
      exact hpull_eq u x hx
    rw [hev.fderiv_eq]
    have hlin : (fun x : Model n × DualModel n => x.2 u.1) =
        ((ContinuousLinearMap.apply ℝ ℝ u.1).comp (ContinuousLinearMap.snd ℝ (Model n) (DualModel n))) := by
      funext x; rfl
    rw [hlin, ContinuousLinearMap.fderiv]
    rfl
  unfold symplectic
  exact congrArg₂ Sub.sub (hfderiv b a) (hfderiv a b)

/-- Canonical `1`-dimensional linear equivalence `Model 1 ≃L[ℝ] ℝ`. -/
private noncomputable def m1E : Model 1 ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => v 0
      invFun := fun r => (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => r)
      left_inv := fun v => by ext i; fin_cases i; rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Smooth covering map `ℝ × ℝ → Cotangent 1 Q` induced by a `1`-periodic parametrization `q : ℝ → Q`. -/
private noncomputable def cotCover {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    (q : ℝ → Q) (qp : ℝ × ℝ) : Cotangent 1 Q :=
  let a : ℝ := m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 (1 : ℝ))
  ⟨q qp.1, (qp.2 / a) • (m1E.toContinuousLinearMap : TangentSpace (𝓡 1) (q qp.1) →L[ℝ] Bundle.Trivial Q ℝ (q qp.1))⟩

lemma cotCover_periodic_int {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    {q : ℝ → Q} (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hper : ∀ t : ℝ, q (t + 1) = q t) (t p : ℝ) (k : ℤ) :
    cotCover q (t + k, p) = cotCover q (t, p) := by
  have hpi : ∀ u : ℝ, ∀ m : ℤ, q (u + m) = q u := fun u m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ r ih => rw [show u + ↑(r + 1 : ℤ) = (u + ↑(r : ℤ)) + 1 by push_cast; ring, hper, ih]
    | pred r ih =>
      have hp := hper (u + ↑(-(r : ℤ) - 1))
      rw [show u + ↑(-(r : ℤ) - 1) + 1 = u + ↑(-(r : ℤ)) by push_cast; ring] at hp
      exact hp.symm.trans ih
  have hqt : q (t + k) = q t := hpi t k
  have hshift : (fun s : ℝ => q (s + k)) = q := funext fun s => hpi s k
  have hmf : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q (t + k) (1 : ℝ) =
      cast (congrArg (TangentSpace (𝓡 1)) hqt.symm) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ)) := by
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + (k : ℝ)) t = ContinuousLinearMap.id ℝ ℝ := by
      rw [mfderiv_eq_fderiv]; exact (hasFDerivAt_id t |>.add_const (k : ℝ)).fderiv
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) q (t + k) := (hq_sm.mdifferentiable (by simp)).mdifferentiableAt
    have hadd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + (k : ℝ)) t :=
      ((contDiff_id.add contDiff_const).contMDiff (n := ∞)).mdifferentiable (by simp) |>.mdifferentiableAt
    have hc := mfderiv_comp t hd hadd
    have hc1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => q (s + k)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q (t + k) (1 : ℝ) := by
      have h := congrArg (fun L => L (1 : ℝ)) hc
      rw [h1] at h
      exact h
    rw [← hc1]
    have hcongr : ∀ (f g : ℝ → Q) (h : f = g),
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f t (1 : ℝ) =
          cast (congrArg (TangentSpace (𝓡 1)) (congrFun h t).symm) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) g t (1 : ℝ)) := by
      rintro f _ rfl; rfl
    exact hcongr (fun s => q (s + k)) q hshift
  -- Both base and fiber agree (TangentSpace (𝓡 1) x is definitionally Model 1)
  refine TotalSpace.ext hqt ?_
  have hcast_id : ∀ (x y : Q) (h : x = y) (v : Model 1),
      cast (congrArg (TangentSpace (𝓡 1)) h) v = v := by
    rintro x _ rfl v; rfl
  have ha_eq : m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q (t + k) (1 : ℝ)) = m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ)) := by
    exact congrArg m1E (hmf.trans (hcast_id _ _ hqt.symm _))
  have hf_eq : ∀ (x y : Q) (h : x = y) (c : ℝ),
      HEq ((c • (m1E.toContinuousLinearMap : TangentSpace (𝓡 1) x →L[ℝ] Bundle.Trivial Q ℝ x)))
          ((c • (m1E.toContinuousLinearMap : TangentSpace (𝓡 1) y →L[ℝ] Bundle.Trivial Q ℝ y))) := by
    rintro x _ rfl c; rfl
  change HEq ((p / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q (t + k) 1)) • (m1E.toContinuousLinearMap : TangentSpace (𝓡 1) (q (t + k)) →L[ℝ] Bundle.Trivial Q ℝ (q (t + k))))
             ((p / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1)) • (m1E.toContinuousLinearMap : TangentSpace (𝓡 1) (q t) →L[ℝ] Bundle.Trivial Q ℝ (q t)))
  rw [show m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q (t + k) 1) = m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1) from ha_eq]

/-- Exact formula for `cotCover q` inside the extended chart at ANY point `z₀ : Cotangent 1 Q`! -/
lemma extChartAt_cotCover {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    {q : ℝ → Q} (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0)
    (z₀ : Cotangent 1 Q) {t p : ℝ} (ht : q t ∈ (chartAt (Model 1) z₀.1).source) :
    let f : ℝ → ℝ := fun s => m1E (chartAt (Model 1) z₀.1 (q s))
    cotCover q (t, p) ∈ (extChartAt (CotModel 1) z₀).source ∧
    extChartAt (CotModel 1) z₀ (cotCover q (t, p)) =
      (m1E.symm (f t), (p / deriv f t) • (m1E.toContinuousLinearMap : DualModel 1)) := by
  intro f
  have hsrc : cotCover q (t, p) ∈ (extChartAt (CotModel 1) z₀).source := by
    simp only [extChartAt_source, FiberBundle.chartedSpace_chartAt, mfld_simps, cotCover]
    refine ⟨⟨ht, trivial⟩, ?_⟩
    simp [hom_trivializationAt, ht]
  refine ⟨hsrc, ?_⟩
  have hfst : (extChartAt (CotModel 1) z₀ (cotCover q (t, p))).1 = m1E.symm (f t) := by
    simp only [extChartAt_coe, FiberBundle.chartedSpace_chartAt, mfld_simps, cotCover, f, m1E.symm_apply_apply]
    rfl
  have hsnd : (extChartAt (CotModel 1) z₀ (cotCover q (t, p))).2 =
      (p / deriv f t) • (m1E.toContinuousLinearMap : DualModel 1) := by
    ext v
    change (trivializationAt (DualModel 1)
      (fun y : Q => TangentSpace (𝓡 1) y →L[ℝ] Bundle.Trivial Q ℝ y) z₀.1 (cotCover q (t, p))).2 v = _
    rw [hom_trivializationAt, Bundle.Trivialization.continuousLinearMap_apply]
    simp only [Bundle.Trivialization.continuousLinearMapAt_apply, ContinuousLinearMap.comp_apply]
    rw [Bundle.Trivialization.coe_linearMapAt_of_mem _ (by change q t ∈ (trivializationAt ℝ (Bundle.Trivial Q ℝ) z₀.1).baseSet; exact trivial)]
    change (cotCover q (t, p)).2 ((trivializationAt (Model 1) (TangentSpace (𝓡 1)) z₀.1).symmL ℝ (q t) v) =
      (p / deriv f t) * m1E v
    -- Relate symmL ℝ (q t) (m1E.symm (deriv f t)) to mfderiv q t 1!
    have hq_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) q t := (hq_sm.mdifferentiable (by simp)).mdifferentiableAt
    have hc_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) z₀.1) (q t) :=
      ((contMDiffOn_extChartAt (I := 𝓡 1) (n := ∞) (x := z₀.1)).contMDiffAt
        ((chartAt (Model 1) z₀.1).open_source.mem_nhds ht)).mdifferentiableAt (by simp)
    have hft_mem : (extChartAt (𝓡 1) z₀.1) (q t) ∈ (extChartAt (𝓡 1) z₀.1).target :=
      (extChartAt (𝓡 1) z₀.1).map_source (by simpa [extChartAt_source] using ht)
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, Model 1) (𝓡 1) (extChartAt (𝓡 1) z₀.1).symm (extChartAt (𝓡 1) z₀.1 (q t)) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) (x := z₀.1)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 1) z₀.1).mem_nhds hft_mem)).mdifferentiableAt (by simp)
    have hdf_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) z₀.1 ∘ q) t (1 : ℝ) = m1E.symm (deriv f t) := by
      have hf_eq : f = m1E ∘ (extChartAt (𝓡 1) z₀.1 ∘ q) := funext fun s => by simp [f, extChartAt_coe]
      have hcomp_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) z₀.1 ∘ q) t := hc_md.comp t hq_md
      have hfd : HasDerivAt f (m1E (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) z₀.1 ∘ q) t (1 : ℝ))) t := by
        rw [hf_eq]
        have h1 : HasFDerivAt (extChartAt (𝓡 1) z₀.1 ∘ q) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) z₀.1 ∘ q) t) t :=
          hcomp_md.hasMFDerivAt.hasFDerivAt
        have h2 : HasFDerivAt (m1E ∘ (extChartAt (𝓡 1) z₀.1 ∘ q))
            (m1E.toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) z₀.1 ∘ q) t)) t :=
          m1E.hasFDerivAt.comp t h1
        exact h2.hasDerivAt.congr_deriv rfl
      rw [hfd.deriv]; exact (m1E.symm_apply_apply _).symm
    have hsymm_q : (trivializationAt (Model 1) (TangentSpace (𝓡 1)) z₀.1).symmL ℝ (q t) (m1E.symm (deriv f t)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ) := by
      rw [← hdf_eq]
      have h1 : (trivializationAt (Model 1) (TangentSpace (𝓡 1)) z₀.1).symmL ℝ (q t) =
          mfderiv 𝓘(ℝ, Model 1) (𝓡 1) (extChartAt (𝓡 1) z₀.1).symm (extChartAt (𝓡 1) z₀.1 (q t)) := by
        rw [TangentBundle.symmL_trivializationAt (I := 𝓡 1) ht, show range (𝓡 1) = univ by simp, mfderivWithin_univ]
      rw [h1]
      have hcomp_eq := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t hsymm_md (hc_md.comp t hq_md))
      change _ = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ)
      have hev : (extChartAt (𝓡 1) z₀.1).symm ∘ (extChartAt (𝓡 1) z₀.1 ∘ q) =ᶠ[𝓝 t] q := by
        filter_upwards [hq_md.continuousAt.preimage_mem_nhds ((chartAt (Model 1) z₀.1).open_source.mem_nhds ht)] with s hs
        exact (extChartAt (𝓡 1) z₀.1).left_inv (by simpa [extChartAt_source] using hs)
      have hmf : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ((extChartAt (𝓡 1) z₀.1).symm ∘ (extChartAt (𝓡 1) z₀.1 ∘ q)) t (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ) :=
        congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 1) (q t) => L (1 : ℝ))
          (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) hev)
      exact hcomp_eq.symm.trans hmf
    -- Show deriv f t ≠ 0 using chart transition from chartAt (q t)
    have hderiv_ne : deriv f t ≠ 0 := by
      have hg_ne := hq_dne t
      have hq_src : q t ∈ (chartAt (Model 1) (q t)).source := mem_chart_source _ _
      have hev : f =ᶠ[𝓝 t] (fun r => m1E (extChartAt (𝓡 1) z₀.1 ((extChartAt (𝓡 1) (q t)).symm (m1E.symm (m1E (chartAt (Model 1) (q t) (q r))))))) := by
        filter_upwards [hq_md.continuousAt.preimage_mem_nhds ((chartAt (Model 1) (q t)).open_source.mem_nhds hq_src)] with r hr
        simp [f, extChartAt_coe, extChartAt_coe_symm, m1E.symm_apply_apply, (chartAt (Model 1) (q t)).left_inv hr]
      have htr_diff : DifferentiableAt ℝ (fun u => m1E (extChartAt (𝓡 1) z₀.1 ((extChartAt (𝓡 1) (q t)).symm (m1E.symm u))))
          (m1E (chartAt (Model 1) (q t) (q t))) := by
        have h1 : ContMDiffAt 𝓘(ℝ, Model 1) (𝓡 1) ∞ (extChartAt (𝓡 1) (q t)).symm (extChartAt (𝓡 1) (q t) (q t)) :=
          (contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) (x := q t)).contMDiffAt
            ((isOpen_extChartAt_target (I := 𝓡 1) (q t)).mem_nhds ((extChartAt (𝓡 1) (q t)).map_source (by simpa [extChartAt_source] using hq_src)))
        have h2 : ContMDiffAt (𝓡 1) 𝓘(ℝ, Model 1) ∞ (extChartAt (𝓡 1) z₀.1) (q t) :=
          (contMDiffOn_extChartAt (I := 𝓡 1) (n := ∞) (x := z₀.1)).contMDiffAt
            ((chartAt (Model 1) z₀.1).open_source.mem_nhds ht)
        have h2' : ContMDiffAt (𝓡 1) 𝓘(ℝ, Model 1) ∞ (extChartAt (𝓡 1) z₀.1) ((extChartAt (𝓡 1) (q t)).symm (extChartAt (𝓡 1) (q t) (q t))) := by
          rwa [(extChartAt (𝓡 1) (q t)).left_inv (by simpa [extChartAt_source] using hq_src)]
        have hc : ContDiffAt ℝ ∞ (extChartAt (𝓡 1) z₀.1 ∘ (extChartAt (𝓡 1) (q t)).symm) (extChartAt (𝓡 1) (q t) (q t)) :=
          contMDiffAt_iff_contDiffAt.mp (h2'.comp (extChartAt (𝓡 1) (q t) (q t)) h1)
        have hc' : ContDiffAt ℝ ∞ (m1E ∘ extChartAt (𝓡 1) z₀.1 ∘ (extChartAt (𝓡 1) (q t)).symm) (m1E.symm (m1E (chartAt (Model 1) (q t) (q t)))) := by
          rw [m1E.symm_apply_apply]; exact m1E.contDiff.contDiffAt.comp _ hc
        exact (hc'.comp (m1E (chartAt (Model 1) (q t) (q t))) m1E.symm.contDiff.contDiffAt).differentiableAt (by simp)
      have hg_diff : DifferentiableAt ℝ (fun r => m1E (chartAt (Model 1) (q t) (q r))) t := by
        have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, Model 1) ∞ (extChartAt (𝓡 1) (q t)) (q t) :=
          (contMDiffOn_extChartAt (I := 𝓡 1) (n := ∞) (x := q t)).contMDiffAt
            ((chartAt (Model 1) (q t)).open_source.mem_nhds hq_src)
        exact (m1E.contDiff.contDiffAt.comp t (contMDiffAt_iff_contDiffAt.mp (h1.comp t hq_sm.contMDiffAt))).differentiableAt (by simp)
      have htr_ne : deriv (fun u => m1E (extChartAt (𝓡 1) z₀.1 ((extChartAt (𝓡 1) (q t)).symm (m1E.symm u))))
          (m1E (chartAt (Model 1) (q t) (q t))) ≠ 0 := by
        have hinv_d : DifferentiableAt ℝ (fun u => m1E (extChartAt (𝓡 1) (q t) ((extChartAt (𝓡 1) z₀.1).symm (m1E.symm u))))
            (m1E (extChartAt (𝓡 1) z₀.1 (q t))) := by
          have h1 : ContMDiffAt 𝓘(ℝ, Model 1) (𝓡 1) ∞ (extChartAt (𝓡 1) z₀.1).symm (extChartAt (𝓡 1) z₀.1 (q t)) :=
            (contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) (x := z₀.1)).contMDiffAt
              ((isOpen_extChartAt_target (I := 𝓡 1) z₀.1).mem_nhds hft_mem)
          have h2 : ContMDiffAt (𝓡 1) 𝓘(ℝ, Model 1) ∞ (extChartAt (𝓡 1) (q t)) (q t) :=
            (contMDiffOn_extChartAt (I := 𝓡 1) (n := ∞) (x := q t)).contMDiffAt
              ((chartAt (Model 1) (q t)).open_source.mem_nhds hq_src)
          have h2' : ContMDiffAt (𝓡 1) 𝓘(ℝ, Model 1) ∞ (extChartAt (𝓡 1) (q t)) ((extChartAt (𝓡 1) z₀.1).symm (extChartAt (𝓡 1) z₀.1 (q t))) := by
            rwa [(extChartAt (𝓡 1) z₀.1).left_inv (by simpa [extChartAt_source] using ht)]
          have hc : ContDiffAt ℝ ∞ (extChartAt (𝓡 1) (q t) ∘ (extChartAt (𝓡 1) z₀.1).symm) (extChartAt (𝓡 1) z₀.1 (q t)) :=
            contMDiffAt_iff_contDiffAt.mp (h2'.comp (extChartAt (𝓡 1) z₀.1 (q t)) h1)
          have hc' : ContDiffAt ℝ ∞ (m1E ∘ extChartAt (𝓡 1) (q t) ∘ (extChartAt (𝓡 1) z₀.1).symm) (m1E.symm (m1E (extChartAt (𝓡 1) z₀.1 (q t)))) := by
            rw [m1E.symm_apply_apply]; exact m1E.contDiff.contDiffAt.comp _ hc
          exact (hc'.comp (m1E (extChartAt (𝓡 1) z₀.1 (q t))) m1E.symm.contDiff.contDiffAt).differentiableAt (by simp)
        have hcomp_id : (fun u => m1E (extChartAt (𝓡 1) (q t) ((extChartAt (𝓡 1) z₀.1).symm (m1E.symm
            (m1E (extChartAt (𝓡 1) z₀.1 ((extChartAt (𝓡 1) (q t)).symm (m1E.symm u)))))))) =ᶠ[𝓝 (m1E (chartAt (Model 1) (q t) (q t)))] id := by
          have h0 : (extChartAt (𝓡 1) (q t)).symm (m1E.symm (m1E (chartAt (Model 1) (q t) (q t)))) = q t := by
            simp [extChartAt_coe_symm, m1E.symm_apply_apply, (chartAt (Model 1) (q t)).left_inv hq_src]
          have h1' : (extChartAt (𝓡 1) (q t)).target ∈ 𝓝 (m1E.symm (m1E (chartAt (Model 1) (q t) (q t)))) :=
            (isOpen_extChartAt_target (I := 𝓡 1) (q t)).mem_nhds (by simpa [m1E.symm_apply_apply] using (extChartAt (𝓡 1) (q t)).map_source (by simpa [extChartAt_source] using hq_src))
          have h2' : ((extChartAt (𝓡 1) (q t)).symm ∘ m1E.symm) ⁻¹' (extChartAt (𝓡 1) z₀.1).source ∈ 𝓝 (m1E (chartAt (Model 1) (q t) (q t))) :=
            (((contMDiffOn_extChartAt_symm (I := 𝓡 1) (n := ∞) (x := q t)).continuousOn.continuousAt
              ((isOpen_extChartAt_target (I := 𝓡 1) (q t)).mem_nhds (by simpa [m1E.symm_apply_apply] using (extChartAt (𝓡 1) (q t)).map_source (by simpa [extChartAt_source] using hq_src)))).comp
              m1E.symm.continuousAt).preimage_mem_nhds ((isOpen_extChartAt_source (I := 𝓡 1) z₀.1).mem_nhds (by simpa [h0, extChartAt_source] using ht))
          filter_upwards [m1E.symm.continuousAt.preimage_mem_nhds h1', h2'] with u hu1 hu2
          have hu2' : (extChartAt (𝓡 1) (q t)).symm (m1E.symm u) ∈ (extChartAt (𝓡 1) z₀.1).source := hu2
          show m1E (extChartAt (𝓡 1) (q t) ((extChartAt (𝓡 1) z₀.1).symm (m1E.symm
            (m1E (extChartAt (𝓡 1) z₀.1 ((extChartAt (𝓡 1) (q t)).symm (m1E.symm u))))))) = u
          rw [m1E.symm_apply_apply, (extChartAt (𝓡 1) z₀.1).left_inv hu2',
            (extChartAt (𝓡 1) (q t)).right_inv hu1, m1E.apply_symm_apply]
        have hd := hcomp_id.deriv_eq
        have hdc := deriv_comp (m1E (chartAt (Model 1) (q t) (q t)))
          (h₂ := fun u => m1E (extChartAt (𝓡 1) (q t) ((extChartAt (𝓡 1) z₀.1).symm (m1E.symm u))))
          (h := fun u => m1E (extChartAt (𝓡 1) z₀.1 ((extChartAt (𝓡 1) (q t)).symm (m1E.symm u))))
          (by simpa [extChartAt_coe, m1E.symm_apply_apply, (chartAt (Model 1) (q t)).left_inv hq_src] using hinv_d) htr_diff
        change deriv ((fun u => m1E (extChartAt (𝓡 1) (q t) ((extChartAt (𝓡 1) z₀.1).symm (m1E.symm u)))) ∘
          (fun u => m1E (extChartAt (𝓡 1) z₀.1 ((extChartAt (𝓡 1) (q t)).symm (m1E.symm u))))) _ = deriv id _ at hd
        rw [deriv_id, hdc] at hd
        intro h0; rw [h0, mul_zero] at hd; norm_num at hd
      have hdc2 := deriv_comp t
        (h₂ := fun u => m1E (extChartAt (𝓡 1) z₀.1 ((extChartAt (𝓡 1) (q t)).symm (m1E.symm u))))
        (h := fun r => m1E (chartAt (Model 1) (q t) (q r))) htr_diff hg_diff
      rw [hev.deriv_eq]; exact (hdc2.symm ▸ mul_ne_zero htr_ne hg_ne)
    -- Also show a = m1E (mfderiv q t 1) ≠ 0
    have ha_ne : m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1) ≠ 0 := fun h0 => by
      have hm0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1 = 0 := m1E.injective (h0.trans (map_zero m1E).symm)
      have hcomp_0 : m1E (mfderiv (𝓡 1) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) z₀.1) (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1)) = 0 := by
        rw [hm0]; exact (congrArg m1E (map_zero (mfderiv (𝓡 1) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) z₀.1) (q t)))).trans (map_zero m1E)
      have happ := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t hc_md hq_md)
      have hc0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) z₀.1 ∘ q) t (1 : ℝ) = 0 :=
        m1E.injective (by
          have h0' : mfderiv (𝓡 1) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) z₀.1) (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ)) = 0 :=
            (congrArg (mfderiv (𝓡 1) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) z₀.1) (q t)) hm0).trans (map_zero _)
          exact (congrArg m1E (happ.trans h0')).trans (map_zero m1E))
      rw [hdf_eq] at hc0
      have hd0 : deriv f t = 0 :=
        (m1E.apply_symm_apply (deriv f t)).symm.trans
          ((congrArg (fun x : Model 1 => m1E x) hc0).trans (map_zero m1E))
      exact hderiv_ne hd0
    -- Decompose v = (m1E v / deriv f t) • m1E.symm (deriv f t)
    have hv_eq : v = (m1E v / deriv f t) • m1E.symm (deriv f t) :=
      m1E.injective (by rw [map_smul, m1E.apply_symm_apply, smul_eq_mul, div_mul_cancel₀ _ hderiv_ne])
    have hL_eq : (cotCover q (t, p)).2 ((trivializationAt (Model 1) (TangentSpace (𝓡 1)) z₀.1).symmL ℝ (q t) v) =
        (m1E v / deriv f t) * p := by
      conv_lhs => rw [hv_eq]
      rw [map_smul (f := (trivializationAt (Model 1) (TangentSpace (𝓡 1)) z₀.1).symmL ℝ (q t))]
      have hsm := (cotCover q (t, p)).2.map_smul (m1E v / deriv f t)
        ((trivializationAt (Model 1) (TangentSpace (𝓡 1)) z₀.1).symmL ℝ (q t) (m1E.symm (deriv f t)))
      refine hsm.trans ?_
      rw [hsymm_q]
      change (m1E v / deriv f t) * ((p / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1)) * m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1)) = _
      field_simp [ha_ne]
    exact hL_eq.trans (by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm])
  exact Prod.ext hfst hsnd

/-- `cotCover q` is `ContMDiff ∞`! -/
lemma cotCover_contMDiff {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    {q : ℝ → Q} (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (CotModel 1) ∞ (cotCover q) := by
  intro ⟨t₀, p₀⟩
  let z₀ := cotCover q (t₀, p₀)
  let c₀ := extChartAt (CotModel 1) z₀
  let f : ℝ → ℝ := fun s => m1E (chartAt (Model 1) z₀.1 (q s))
  have hf_sm : ContDiffAt ℝ ∞ f t₀ := by
    have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, Model 1) ∞ (extChartAt (𝓡 1) z₀.1) z₀.1 :=
      contMDiffAt_extChartAt (I := 𝓡 1)
    exact m1E.contDiff.contDiffAt.comp t₀ (contMDiffAt_iff_contDiffAt.mp (h1.comp t₀ hq_sm.contMDiffAt))
  have hdf_ne : deriv f t₀ ≠ 0 := hq_dne t₀
  have hq_cont : ContinuousAt q t₀ := hq_sm.continuous.continuousAt
  have hev : (c₀ ∘ cotCover q) =ᶠ[𝓝 (t₀, p₀)]
      fun qp : ℝ × ℝ => (m1E.symm (f qp.1), (qp.2 / deriv f qp.1) • (m1E.toContinuousLinearMap : DualModel 1)) := by
    filter_upwards [(hq_cont.comp continuousAt_fst).preimage_mem_nhds
      ((chartAt (Model 1) z₀.1).open_source.mem_nhds (mem_chart_source _ _))] with ⟨t, p⟩ ht
    exact (extChartAt_cotCover hq_sm hq_dne z₀ ht).2
  have hsm_rhs : ContDiffAt ℝ ∞
      (fun qp : ℝ × ℝ => (m1E.symm (f qp.1), (qp.2 / deriv f qp.1) • (m1E.toContinuousLinearMap : DualModel 1))) (t₀, p₀) := by
    have h1 : ContDiffAt ℝ ∞ (fun qp : ℝ × ℝ => m1E.symm (f qp.1)) (t₀, p₀) := by
      have hfp : ContDiffAt ℝ ∞ (f ∘ Prod.fst) (t₀, p₀) :=
        hf_sm.comp (t₀, p₀) (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffAt
      exact m1E.symm.contDiff.contDiffAt.comp (t₀, p₀) hfp
    have hdf_sm : ContDiffAt ℝ ∞ (deriv f) t₀ := by
      have := hf_sm.fderiv_right (m := ∞) (by simp)
      exact this.clm_apply contDiffAt_const
    have h2 : ContDiffAt ℝ ∞ (fun qp : ℝ × ℝ => (qp.2 / deriv f qp.1) • (m1E.toContinuousLinearMap : DualModel 1)) (t₀, p₀) := by
      have hdp : ContDiffAt ℝ ∞ (deriv f ∘ Prod.fst) (t₀, p₀) :=
        hdf_sm.comp (t₀, p₀) (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contDiffAt
      exact (contDiff_snd.contDiffAt.div hdp hdf_ne).smul contDiffAt_const
    exact h1.prodMk h2
  have hsm_comp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Model 1 × DualModel 1) ∞ (c₀ ∘ cotCover q) (t₀, p₀) :=
    contMDiffAt_iff_contDiffAt.mpr (hsm_rhs.congr_of_eventuallyEq hev)
  have hc_inv : ContMDiffAt 𝓘(ℝ, Model 1 × DualModel 1) (CotModel 1) ∞ c₀.symm (c₀ z₀) :=
    (contMDiffOn_extChartAt_symm (I := CotModel 1) z₀).contMDiffAt
      ((isOpen_extChartAt_target (I := CotModel 1) z₀).mem_nhds (mem_extChartAt_target (I := CotModel 1) z₀))
  have hev2 : (c₀.symm ∘ (c₀ ∘ cotCover q)) =ᶠ[𝓝 (t₀, p₀)] cotCover q := by
    filter_upwards [(hq_cont.comp continuousAt_fst).preimage_mem_nhds
      ((chartAt (Model 1) z₀.1).open_source.mem_nhds (mem_chart_source _ _))] with ⟨t, p⟩ ht
    exact c₀.left_inv (extChartAt_cotCover hq_sm hq_dne z₀ ht).1
  exact (hc_inv.comp (t₀, p₀) hsm_comp).congr_of_eventuallyEq hev2.symm

/-- **Exact Liouville Pullback**: `cotCover q` pulls back `liouville` to `p dq`! -/
theorem liouville_cotCover {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    {q : ℝ → Q} (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0)
    (qp u : ℝ × ℝ) :
    liouville (cotCover q qp) (mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) qp u) = qp.2 * u.1 := by
  unfold liouville
  have hproj : MDifferentiableAt (CotModel 1) (𝓡 1) (fun w : Cotangent 1 Q => w.1) (cotCover q qp) :=
    (contMDiff_proj (n := ∞) (IB := 𝓡 1) (F := DualModel 1)
      (E := fun y : Q => TangentSpace (𝓡 1) y →L[ℝ] Bundle.Trivial Q ℝ y)).mdifferentiable (by simp) |>.mdifferentiableAt
  have hcc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) qp :=
    ((cotCover_contMDiff hq_sm hq_dne).mdifferentiable (by simp)).mdifferentiableAt
  have hcomp_app : mfderiv (CotModel 1) (𝓡 1) (fun w : Cotangent 1 Q => w.1) (cotCover q qp)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) qp u) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ((fun w : Cotangent 1 Q => w.1) ∘ cotCover q) qp u :=
    congrArg (fun L => L u) (mfderiv_comp qp hproj hcc).symm
  change (cotCover q qp).2 (mfderiv (CotModel 1) (𝓡 1) (fun w : Cotangent 1 Q => w.1) (cotCover q qp)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) qp u)) = qp.2 * u.1
  rw [hcomp_app]
  have hcomp_eq : (fun w : Cotangent 1 Q => w.1) ∘ cotCover q = q ∘ Prod.fst := rfl
  rw [hcomp_eq, mfderiv_comp qp ((hq_sm.mdifferentiable (by simp)).mdifferentiableAt)
    (((contDiff_fst.contMDiff (n := ∞)).mdifferentiable (by simp)).mdifferentiableAt)]
  have hfst : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst qp u = u.1 := by
    rw [mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]; rfl
  change (cotCover q qp).2 (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst qp u)) = qp.2 * u.1
  rw [hfst]
  have hmul : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 u.1 = u.1 • mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 (1 : ℝ) := by
    have hsm := (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1).map_smul u.1 (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 (u.1 • (1 : ℝ)) = _ at hsm
    simpa [smul_eq_mul] using hsm
  rw [hmul, show (cotCover q qp).2 (u.1 • mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 (1 : ℝ)) =
      u.1 * (cotCover q qp).2 (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 (1 : ℝ)) from by
    exact (cotCover q qp).2.map_smul u.1 (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 (1 : ℝ))]
  change u.1 * ((qp.2 / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 1)) * m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 1)) = qp.2 * u.1
  have ha_ne : m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 1) ≠ 0 := fun h0 => by
    have hm0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 1 = 0 := m1E.injective (h0.trans (map_zero m1E).symm)
    have hq_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 := (hq_sm.mdifferentiable (by simp)).mdifferentiableAt
    have hc_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) (q qp.1)) (q qp.1) :=
      ((contMDiffOn_extChartAt (I := 𝓡 1) (n := ∞) (x := q qp.1)).contMDiffAt
        ((chartAt (Model 1) (q qp.1)).open_source.mem_nhds (mem_chart_source _ _))).mdifferentiableAt (by simp)
    have hf_d : HasDerivAt (fun s => m1E (chartAt (Model 1) (q qp.1) (q s)))
        (m1E (mfderiv (𝓡 1) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) (q qp.1)) (q qp.1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q qp.1 1))) qp.1 := by
      have hc := m1E.hasFDerivAt.comp qp.1 ((hc_md.comp qp.1 hq_md).hasMFDerivAt.hasFDerivAt)
      have happ := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp qp.1 hc_md hq_md)
      exact hc.hasDerivAt.congr_deriv (congrArg m1E happ)
    rw [hm0, map_zero] at hf_d
    exact hq_dne qp.1 hf_d.deriv
  field_simp [ha_ne]

/-- **Exact Symplectic Pullback**: `cotCover q` pulls back `symplectic` to `dp ∧ dq` (`u.2 * w.1 - w.2 * u.1`)! -/
theorem symplectic_cotCover {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    {q : ℝ → Q} (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0)
    (qp u w : ℝ × ℝ) :
    symplectic (cotCover q qp)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) qp u)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) qp w) =
      u.2 * w.1 - w.2 * u.1 := by
  let z₀ := cotCover q qp
  let c₀ := extChartAt (CotModel 1) z₀
  rw [symplectic_eq_chart z₀]
  have hcc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) qp :=
    ((cotCover_contMDiff hq_sm hq_dne).mdifferentiable (by simp)).mdifferentiableAt
  have hc₀ : MDifferentiableAt (CotModel 1) 𝓘(ℝ, Model 1 × DualModel 1) c₀ z₀ :=
    (contMDiffAt_extChartAt (I := CotModel 1) (n := ∞)).mdifferentiableAt (by simp)
  have hcomp_eq : ∀ v : ℝ × ℝ,
      mfderiv (CotModel 1) 𝓘(ℝ, Model 1 × DualModel 1) c₀ z₀ (mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) qp v) =
      fderiv ℝ (c₀ ∘ cotCover q) qp v := fun v => by
    have h := congrArg (fun L => L v) (mfderiv_comp qp hc₀ hcc).symm
    change mfderiv (CotModel 1) 𝓘(ℝ, Model 1 × DualModel 1) c₀ z₀ (mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) qp v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Model 1 × DualModel 1) (c₀ ∘ cotCover q) qp v at h
    rwa [mfderiv_eq_fderiv] at h
  rw [hcomp_eq u, hcomp_eq w]
  let f : ℝ → ℝ := fun s => m1E (chartAt (Model 1) z₀.1 (q s))
  have hf_sm : ContDiffAt ℝ ∞ f qp.1 := by
    have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, Model 1) ∞ (extChartAt (𝓡 1) z₀.1) z₀.1 := contMDiffAt_extChartAt (I := 𝓡 1)
    exact m1E.contDiff.contDiffAt.comp qp.1 (contMDiffAt_iff_contDiffAt.mp (h1.comp qp.1 hq_sm.contMDiffAt))
  have hdf_ne : deriv f qp.1 ≠ 0 := hq_dne qp.1
  have hq_cont : ContinuousAt q qp.1 := hq_sm.continuous.continuousAt
  have hev : (c₀ ∘ cotCover q) =ᶠ[𝓝 qp]
      fun x : ℝ × ℝ => (m1E.symm (f x.1), (x.2 / deriv f x.1) • (m1E.toContinuousLinearMap : DualModel 1)) := by
    filter_upwards [(hq_cont.comp continuousAt_fst).preimage_mem_nhds
      ((chartAt (Model 1) z₀.1).open_source.mem_nhds (mem_chart_source _ _))] with ⟨t, p⟩ ht
    exact (extChartAt_cotCover hq_sm hq_dne z₀ ht).2
  rw [hev.fderiv_eq]
  have hf1 : HasFDerivAt (fun x : ℝ × ℝ => m1E.symm (f x.1))
      (m1E.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f qp.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) qp := by
    have hd : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (deriv f qp.1)) qp.1 :=
      ((hf_sm.differentiableAt (by simp)).hasDerivAt).hasFDerivAt
    exact m1E.symm.hasFDerivAt.comp qp (hd.comp qp hasFDerivAt_fst)
  have hdf_sm : ContDiffAt ℝ ∞ (deriv f) qp.1 := (hf_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hdf_d : HasFDerivAt (fun x : ℝ × ℝ => deriv f x.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv f) qp.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) qp := by
    have h1 : HasFDerivAt (deriv f) (ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv f) qp.1)) qp.1 :=
      ((hdf_sm.differentiableAt (by simp)).hasDerivAt).hasFDerivAt
    exact h1.comp qp hasFDerivAt_fst
  have hdiv : HasFDerivAt (fun x : ℝ × ℝ => x.2 / deriv f x.1)
      (((deriv f qp.1) ^ 2)⁻¹ •
        ((deriv f qp.1) • ContinuousLinearMap.snd ℝ ℝ ℝ -
          qp.2 • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv f) qp.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))) qp := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := qp)).mul ((hasDerivAt_inv hdf_ne).comp_hasFDerivAt qp hdf_d)
    have heq : (fun x : ℝ × ℝ => x.2 / deriv f x.1) = fun x => x.2 * (deriv f x.1)⁻¹ :=
      funext fun x => div_eq_mul_inv _ _
    rw [heq]
    have hL : qp.2 • (-(deriv f qp.1 ^ 2)⁻¹ • (ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv f) qp.1) ∘SL ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (deriv f qp.1)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ =
        ((deriv f qp.1) ^ 2)⁻¹ •
          ((deriv f qp.1) • ContinuousLinearMap.snd ℝ ℝ ℝ -
            qp.2 • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (deriv f) qp.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) := by
      apply ContinuousLinearMap.ext; intro v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp [hdf_ne]; ring
    exact h.congr_fderiv hL
  have hf2 := hdiv.smul_const (m1E.toContinuousLinearMap : DualModel 1)
  rw [(hf1.prodMk hf2).fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply, sub_apply,
    smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
    m1E.apply_symm_apply]
  field_simp [hdf_ne]
  ring

private lemma m1E_linear_apply (α : DualModel 1) (v : Model 1) :
    α v = α (m1E.symm 1) * m1E v := by
  have hv : v = (m1E v) • m1E.symm (1 : ℝ) :=
    m1E.injective (by simp [map_smul, m1E.apply_symm_apply])
  conv_lhs => rw [hv, map_smul, smul_eq_mul, mul_comm]

private lemma mfderiv_q_ne_zero {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    {q : ℝ → Q} (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0) (t : ℝ) :
    m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ)) ≠ 0 := fun h0 => by
  have hm0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ) = 0 := m1E.injective (h0.trans (map_zero m1E).symm)
  have hq_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) q t := (hq_sm.mdifferentiable (by simp)).mdifferentiableAt
  have hc_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) (q t)) (q t) :=
    ((contMDiffOn_extChartAt (I := 𝓡 1) (n := ∞) (x := q t)).contMDiffAt
      ((chartAt (Model 1) (q t)).open_source.mem_nhds (mem_chart_source _ _))).mdifferentiableAt (by simp)
  have h1 : HasFDerivAt (extChartAt (𝓡 1) (q t) ∘ q) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) (q t) ∘ q) t) t :=
    (hc_md.comp t hq_md).hasMFDerivAt.hasFDerivAt
  have hf_d : HasDerivAt (fun s => m1E (chartAt (Model 1) (q t) (q s)))
      (m1E (mfderiv (𝓡 1) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) (q t)) (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ)))) t := by
    have hcomp : HasFDerivAt (m1E ∘ (extChartAt (𝓡 1) (q t) ∘ q))
        (m1E.toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 1) (extChartAt (𝓡 1) (q t) ∘ q) t)) t :=
      m1E.hasFDerivAt.comp t h1
    have happ := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t hc_md hq_md)
    exact hcomp.hasDerivAt.congr_deriv (congrArg m1E happ)
  rw [hm0, map_zero] at hf_d
  exact hq_dne t hf_d.deriv

/-- `cotCover q` is surjective whenever `q` is surjective. -/
lemma cotCover_surj {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    {q : ℝ → Q} (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_surj : Function.Surjective q)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0) :
    Function.Surjective (cotCover q) := fun ⟨x, α⟩ => by
  obtain ⟨t, rfl⟩ := hq_surj x
  have ha := mfderiv_q_ne_zero hq_sm hq_dne t
  refine ⟨(t, α (m1E.symm 1) * m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ))), TotalSpace.ext rfl ?_⟩
  refine heq_of_eq (ContinuousLinearMap.ext fun v => ?_)
  change ((α (m1E.symm 1) * m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1)) / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1)) * m1E v = α v
  have h1 : α (m1E.symm 1) * m1E v = α v := (m1E_linear_apply α v).symm
  have hdiv : m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ)) / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t (1 : ℝ)) = 1 :=
    div_self ha
  calc ((α (m1E.symm 1) * m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1)) / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1)) * m1E v
      = α (m1E.symm 1) * m1E v * (m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1) / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1)) := by ring
    _ = α (m1E.symm 1) * m1E v * 1 := congrArg (fun x => α (m1E.symm 1) * m1E v * x) hdiv
    _ = α (m1E.symm 1) * m1E v := mul_one _
    _ = α v := h1

/-- Exact fiber characterization of `cotCover q`. -/
lemma cotCover_eq_iff {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    {q : ℝ → Q} (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_per : ∀ t, q (t + 1) = q t)
    (hq_inj : ∀ s₁ ∈ Ico (0 : ℝ) 1, ∀ s₂ ∈ Ico (0 : ℝ) 1, q s₁ = q s₂ → s₁ = s₂)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0)
    {t₁ p₁ t₂ p₂ : ℝ} :
    cotCover q (t₁, p₁) = cotCover q (t₂, p₂) ↔ (∃ k : ℤ, t₁ = t₂ + k) ∧ p₁ = p₂ := by
  have hpi : ∀ u (m : ℤ), q (u + m) = q u := fun u m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ r ih => rw [show u + ↑(r + 1 : ℤ) = (u + ↑(r : ℤ)) + 1 by push_cast; ring, hq_per, ih]
    | pred r ih =>
      have hp := hq_per (u + ↑(-(r : ℤ) - 1))
      rw [show u + ↑(-(r : ℤ) - 1) + 1 = u + ↑(-(r : ℤ)) by push_cast; ring] at hp
      exact hp.symm.trans ih
  constructor
  · intro heq
    have hqeq : q t₁ = q t₂ := congrArg TotalSpace.proj heq
    set n₁ := Int.floor t₁; set n₂ := Int.floor t₂
    have hf1 : t₁ - n₁ ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t₁), by linarith [Int.lt_floor_add_one t₁]⟩
    have hf2 : t₂ - n₂ ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t₂), by linarith [Int.lt_floor_add_one t₂]⟩
    have hfeq : t₁ - n₁ = t₂ - n₂ := hq_inj _ hf1 _ hf2 (by
      rw [show t₁ - ↑n₁ = t₁ + ↑(-n₁) by push_cast; ring, show t₂ - ↑n₂ = t₂ + ↑(-n₂) by push_cast; ring, hpi, hpi, hqeq])
    have hk : ∃ k : ℤ, t₁ = t₂ + k := ⟨n₁ - n₂, by push_cast; linarith⟩
    rcases hk with ⟨k, rfl⟩
    rw [cotCover_periodic_int hq_sm hq_per t₂ p₁ k] at heq
    have hp : (cotCover q (t₂, p₁)).2 (m1E.symm 1) = (cotCover q (t₂, p₂)).2 (m1E.symm 1) := by
      exact congrArg (fun L => L (m1E.symm 1)) (eq_of_heq (TotalSpace.ext_iff.mp heq).2)
    change (p₁ / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t₂ 1)) * 1 = (p₂ / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t₂ 1)) * 1 at hp
    have ha := mfderiv_q_ne_zero hq_sm hq_dne t₂
    exact ⟨⟨k, rfl⟩, by rw [mul_one, mul_one] at hp; exact (div_left_inj' ha).mp hp⟩
  · rintro ⟨⟨k, rfl⟩, hp⟩
    rw [hp]
    exact cotCover_periodic_int hq_sm hq_per t₂ p₂ k

/-- `cotCover q (t, p)` lies in the zero section iff `p = 0`. -/
lemma cotCover_mem_zeroSection_iff {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    {q : ℝ → Q} (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0)
    (t p : ℝ) :
    cotCover q (t, p) ∈ range (Bundle.zeroSection (DualModel 1)
      (fun x : Q => TangentSpace (𝓡 1) x →L[ℝ] Bundle.Trivial Q ℝ x)) ↔ p = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have hx1 : x = q t := congrArg TotalSpace.proj hx
    subst hx1
    have hx2 : (0 : TangentSpace (𝓡 1) (q t) →L[ℝ] Bundle.Trivial Q ℝ (q t)) = (cotCover q (t, p)).2 :=
      eq_of_heq (TotalSpace.ext_iff.mp hx).2
    have h0 : (p / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1)) * m1E (m1E.symm 1) = 0 := by
      have := congrArg (fun L : TangentSpace (𝓡 1) (q t) →L[ℝ] Bundle.Trivial Q ℝ (q t) => L (m1E.symm 1)) hx2.symm
      exact this
    rw [m1E.apply_symm_apply, mul_one] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right (mfderiv_q_ne_zero hq_sm hq_dne t)
  · rintro rfl
    refine ⟨q t, TotalSpace.ext rfl (heq_of_eq (ContinuousLinearMap.ext fun v => ?_))⟩
    change (0 : ℝ) = (0 / m1E (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q t 1)) * m1E v; simp

/-- Smooth local inverse of `cotCover q` around any `(t₀, p₀)`. -/
lemma cotCover_localInv {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    {q : ℝ → Q} (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0)
    (t₀ p₀ : ℝ) :
    ∃ (U : Set (Cotangent 1 Q)) (locInv : Cotangent 1 Q → ℝ × ℝ),
      IsOpen U ∧ cotCover q (t₀, p₀) ∈ U ∧
      ContMDiffAt (CotModel 1) 𝓘(ℝ, ℝ × ℝ) ∞ locInv (cotCover q (t₀, p₀)) ∧
      (∀ z ∈ U, ContMDiffAt (CotModel 1) 𝓘(ℝ, ℝ × ℝ) ∞ locInv z) ∧
      (∀ z ∈ U, cotCover q (locInv z) = z) ∧
      locInv (cotCover q (t₀, p₀)) = (t₀, p₀) ∧
      (∀ᶠ qp in 𝓝 (t₀, p₀), locInv (cotCover q qp) = qp) := by
  let z₀ := cotCover q (t₀, p₀)
  let c₀ := extChartAt (CotModel 1) z₀
  let f : ℝ → ℝ := fun s => m1E (chartAt (Model 1) z₀.1 (q s))
  have hf_sm : ContDiffAt ℝ ∞ f t₀ :=
    m1E.contDiff.contDiffAt.comp t₀ (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_extChartAt (I := 𝓡 1) (n := ∞) (x := z₀.1)).contMDiffAt
        ((chartAt (Model 1) z₀.1).open_source.mem_nhds (mem_chart_source _ _))).comp t₀ hq_sm.contMDiffAt))
  have hdf_ne : deriv f t₀ ≠ 0 := hq_dne t₀
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f t₀) hdf_ne)
  have hhf : HasStrictFDerivAt f (L : ℝ →L[ℝ] ℝ) t₀ := by
    refine (hf_sm.hasStrictFDerivAt (by simp)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have hv : (fderiv ℝ f t₀) v = v * deriv f t₀ := by
      rw [show (fderiv ℝ f t₀) v = v • fderiv ℝ f t₀ 1 by rw [← map_smul, smul_eq_mul, mul_one], smul_eq_mul]; rfl
    rw [hv]; simp [L, ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm]
  let fInv : ℝ → ℝ := hhf.localInverse f L t₀
  have hfInv_sm : ContDiffAt ℝ ∞ fInv (f t₀) := hf_sm.to_localInverse hhf.hasFDerivAt (by simp)
  let ψ : Model 1 × DualModel 1 → ℝ × ℝ :=
    fun w => (fInv (m1E w.1), w.2 (m1E.symm 1) * deriv f (fInv (m1E w.1)))
  let locInv : Cotangent 1 Q → ℝ × ℝ := ψ ∘ c₀
  have hψ_sm : ContDiffAt ℝ ∞ ψ (c₀ z₀) := by
    have hc0_fst : m1E (c₀ z₀).1 = f t₀ := by
      rw [(extChartAt_cotCover hq_sm hq_dne z₀ (mem_chart_source _ _)).2, m1E.apply_symm_apply]
    have h1 : ContDiffAt ℝ ∞ (fun w : Model 1 × DualModel 1 => fInv (m1E w.1)) (c₀ z₀) :=
      ContDiffAt.comp (g := fInv) (f := fun w : Model 1 × DualModel 1 => m1E w.1) (c₀ z₀)
        (by rwa [hc0_fst]) (m1E.contDiff.contDiffAt.comp (c₀ z₀) contDiff_fst.contDiffAt)
    have hdf_sm : ContDiffAt ℝ ∞ (deriv f) t₀ := (hf_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hft0 : fInv (m1E (c₀ z₀).1) = t₀ := by rw [hc0_fst]; exact hhf.localInverse_apply_image
    have h2 : ContDiffAt ℝ ∞ (fun w : Model 1 × DualModel 1 => w.2 (m1E.symm 1)) (c₀ z₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ (m1E.symm 1)).comp (ContinuousLinearMap.snd ℝ (Model 1) (DualModel 1))).contDiff.contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun w : Model 1 × DualModel 1 => deriv f (fInv (m1E w.1))) (c₀ z₀) :=
      ContDiffAt.comp (g := deriv f) (f := fun w : Model 1 × DualModel 1 => fInv (m1E w.1)) (c₀ z₀)
        (by rwa [hft0]) h1
    exact h1.prodMk (h2.mul h3)
  have hgood_z : ∀ᶠ z in 𝓝 z₀,
      z ∈ c₀.source ∧
      ContMDiffAt (CotModel 1) 𝓘(ℝ, ℝ × ℝ) ∞ locInv z ∧
      cotCover q (locInv z) = z := by
    have hc0_fst : m1E (c₀ z₀).1 = f t₀ := by
      rw [(extChartAt_cotCover hq_sm hq_dne z₀ (mem_chart_source _ _)).2, m1E.apply_symm_apply]
    have hft0 : fInv (m1E (c₀ z₀).1) = t₀ := by rw [hc0_fst]; exact hhf.localInverse_apply_image
    have hψ_nhds : ∀ᶠ w in 𝓝 (c₀ z₀), ContDiffAt ℝ ∞ ψ w := by
      have hf_sm_n : ∀ᶠ y in 𝓝 (f t₀), ContDiffAt ℝ ∞ f (fInv y) := by
        have hc : ContinuousAt fInv (f t₀) := hfInv_sm.continuousAt
        have hft : fInv (f t₀) = t₀ := hhf.localInverse_apply_image
        have h1 : ∀ᶠ r in 𝓝 t₀, q r ∈ (chartAt (Model 1) z₀.1).source :=
          hq_sm.continuous.continuousAt.preimage_mem_nhds ((chartAt (Model 1) z₀.1).open_source.mem_nhds (mem_chart_source _ _))
        filter_upwards [hc.preimage_mem_nhds (by rwa [hft])] with y hy
        exact m1E.contDiff.contDiffAt.comp (fInv y) (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_extChartAt (I := 𝓡 1) (n := ∞) (x := z₀.1)).contMDiffAt
            ((chartAt (Model 1) z₀.1).open_source.mem_nhds hy)).comp (fInv y) hq_sm.contMDiffAt))
      have hfInv_nhds : ∀ᶠ y in 𝓝 (f t₀), ContDiffAt ℝ ∞ fInv y := by
        let e := hhf.toOpenPartialHomeomorph f
        have hft : fInv (f t₀) = t₀ := hhf.localInverse_apply_image
        have he_mem : f t₀ ∈ e.target := e.map_source hhf.mem_toOpenPartialHomeomorph_source
        have hopen_t : e.target ∈ 𝓝 (f t₀) := e.open_target.mem_nhds he_mem
        have hderiv_n : ∀ᶠ y in 𝓝 (f t₀), deriv f (fInv y) ≠ 0 := by
          have hdf_c : ContinuousAt (deriv f) (fInv (f t₀)) := by
            rw [hft]; exact ((hf_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
          have hc : ContinuousAt (fun y => deriv f (fInv y)) (f t₀) :=
            hdf_c.comp hfInv_sm.continuousAt
          exact hc.eventually_ne (by rwa [hft])
        have hleft_open : ∃ V, IsOpen V ∧ t₀ ∈ V ∧ ∀ r ∈ V, fInv (f r) = r := by
          obtain ⟨V, hVs, hVo, hVm⟩ := mem_nhds_iff.mp hhf.eventually_left_inverse; exact ⟨V, hVo, hVm, hVs⟩
        obtain ⟨V, hVo, hVm, hVeq⟩ := hleft_open
        filter_upwards [hf_sm_n, hderiv_n, hopen_t, hhf.eventually_right_inverse,
          (e.continuousOn_symm.continuousAt hopen_t).preimage_mem_nhds
            (by rw [show e.symm (f t₀) = t₀ from hft]; exact hVo.mem_nhds hVm)] with y hfy hdy hyt hry hVy
        have hfInv_eq : fInv =ᶠ[𝓝 y] e.symm := by
          filter_upwards [e.open_target.mem_nhds hyt,
            (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hyt)).preimage_mem_nhds (hVo.mem_nhds hVy)] with u hu hVu
          have := hVeq (e.symm u) hVu
          change fInv (f (e.symm u)) = e.symm u at this
          rw [show f (e.symm u) = u from e.right_inv hu] at this
          exact this
        have hsy : e.symm y = fInv y := hfInv_eq.eq_of_nhds.symm
        let Ly : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f (fInv y)) hdy)
        have hhy : HasStrictFDerivAt f (Ly : ℝ →L[ℝ] ℝ) (fInv y) := by
          refine (hfy.hasStrictFDerivAt (by simp)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
          have hv : (fderiv ℝ f (fInv y)) v = v * deriv f (fInv y) := by
            rw [show (fderiv ℝ f (fInv y)) v = v • fderiv ℝ f (fInv y) 1 by rw [← map_smul, smul_eq_mul, mul_one], smul_eq_mul]; rfl
          rw [hv]; simp [Ly, ContinuousLinearEquiv.unitsEquivAut_apply]
        have hloc := hfy.to_localInverse hhy.hasFDerivAt (by simp)
        rw [hry] at hloc
        have heq_l : fInv =ᶠ[𝓝 y] hhy.localInverse f Ly (fInv y) := by
          have hc_y : ContinuousAt fInv y := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hyt)).congr hfInv_eq.symm
          filter_upwards [hfInv_eq, e.open_target.mem_nhds hyt,
            hc_y.preimage_mem_nhds hhy.eventually_left_inverse] with u hu hut hl
          have h : hhy.localInverse f Ly (fInv y) (f (fInv u)) = fInv u := hl
          rw [show f (fInv u) = f (e.symm u) by rw [hu], show f (e.symm u) = u from e.right_inv hut] at h
          exact h.symm
        exact hloc.congr_of_eventuallyEq heq_l
      have hm1_c : ContinuousAt (fun w' : Model 1 × DualModel 1 => m1E w'.1) (c₀ z₀) :=
        m1E.continuous.continuousAt.comp continuousAt_fst
      filter_upwards [hm1_c.preimage_mem_nhds (by change _ ∈ 𝓝 (m1E (c₀ z₀).1); rw [hc0_fst]; exact hfInv_nhds),
        hm1_c.preimage_mem_nhds (by change _ ∈ 𝓝 (m1E (c₀ z₀).1); rw [hc0_fst]; exact hf_sm_n)] with w hw1 hw2
      have hw1' : ContDiffAt ℝ ∞ fInv (m1E w.1) := hw1
      have hw2' : ContDiffAt ℝ ∞ f (fInv (m1E w.1)) := hw2
      have h1 : ContDiffAt ℝ ∞ (fun w' : Model 1 × DualModel 1 => fInv (m1E w'.1)) w :=
        hw1'.comp w (m1E.contDiff.contDiffAt.comp w (contDiff_fst (E := Model 1) (F := DualModel 1)).contDiffAt)
      have h2 : ContDiffAt ℝ ∞ (fun w' : Model 1 × DualModel 1 => w'.2 (m1E.symm 1)) w :=
        ((ContinuousLinearMap.apply ℝ ℝ (m1E.symm 1)).comp (ContinuousLinearMap.snd ℝ (Model 1) (DualModel 1))).contDiff.contDiffAt
      have h3 : ContDiffAt ℝ ∞ (fun w' : Model 1 × DualModel 1 => deriv f (fInv (m1E w'.1))) w := by
        have hd_sm : ContDiffAt ℝ ∞ (deriv f) (fInv (m1E w.1)) := (hw2'.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        exact hd_sm.comp w h1
      exact h1.prodMk (h2.mul h3)
    have hf_right : ∀ᶠ w in 𝓝 (c₀ z₀), f (fInv (m1E w.1)) = m1E w.1 := by
      have hm1_c : ContinuousAt (fun w' : Model 1 × DualModel 1 => m1E w'.1) (c₀ z₀) :=
        m1E.continuous.continuousAt.comp continuousAt_fst
      exact hm1_c.preimage_mem_nhds (by change _ ∈ 𝓝 (m1E (c₀ z₀).1); rw [hc0_fst]; exact hhf.eventually_right_inverse)
    have hq_in : ∀ᶠ w in 𝓝 (c₀ z₀), q (fInv (m1E w.1)) ∈ (chartAt (Model 1) z₀.1).source :=
      (hq_sm.continuous.continuousAt.comp (hψ_sm.continuousAt.fst)).preimage_mem_nhds
        ((chartAt (Model 1) z₀.1).open_source.mem_nhds (by change q (fInv (m1E (c₀ z₀).1)) ∈ _; rw [hft0]; exact mem_chart_source _ _))
    have hdf_ne_w : ∀ᶠ w in 𝓝 (c₀ z₀), deriv f (fInv (m1E w.1)) ≠ 0 := by
      have hc : ContinuousAt (deriv f) (fInv (m1E (c₀ z₀).1)) := by
        rw [hft0]; exact ((hf_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
      have harg : ContinuousAt (fun w' : Model 1 × DualModel 1 => fInv (m1E w'.1)) (c₀ z₀) := hψ_sm.continuousAt.fst
      have hne0 : deriv f (fInv (m1E (c₀ z₀).1)) ≠ 0 := by rw [hft0]; exact hdf_ne
      exact (hc.comp (f := fun w' : Model 1 × DualModel 1 => fInv (m1E w'.1)) harg).eventually_ne hne0
    have hc0_cont : ContinuousAt c₀ z₀ :=
      ((contMDiffOn_extChartAt (I := CotModel 1) (n := ∞) (x := z₀)).contMDiffAt
        ((chartAt (ModelProd (Model 1) (DualModel 1)) z₀).open_source.mem_nhds (mem_chart_source _ _))).continuousAt
    filter_upwards [(isOpen_extChartAt_source (I := CotModel 1) z₀).mem_nhds (mem_extChartAt_source (I := CotModel 1) z₀),
      hc0_cont.preimage_mem_nhds hψ_nhds,
      hc0_cont.preimage_mem_nhds hf_right,
      hc0_cont.preimage_mem_nhds hq_in,
      hc0_cont.preimage_mem_nhds hdf_ne_w] with z hzs hψs hfr hqi hdn
    refine ⟨hzs, ?_, ?_⟩
    · have hcz : ContMDiffAt (CotModel 1) 𝓘(ℝ, Model 1 × DualModel 1) ∞ c₀ z :=
        (contMDiffOn_extChartAt (I := CotModel 1) (n := ∞) (x := z₀)).contMDiffAt
          ((chartAt _ z₀).open_source.mem_nhds (by simpa [extChartAt_source] using hzs))
      exact (contMDiffAt_iff_contDiffAt.mpr (show ContDiffAt ℝ ∞ ψ (c₀ z) from hψs)).comp z hcz
    · have hcz := extChartAt_cotCover hq_sm hq_dne z₀ (t := (locInv z).1) (p := (locInv z).2) hqi
      have heq : c₀ (cotCover q (locInv z)) = c₀ z := by
        rw [hcz.2]
        refine Prod.ext ?_ ?_
        · exact m1E.injective (by
            have hfr' : f (fInv (m1E (c₀ z).1)) = m1E (c₀ z).1 := hfr
            simpa [f, m1E.apply_symm_apply, locInv, ψ] using hfr')
        · ext v
          change ((c₀ z).2 (m1E.symm 1) * deriv f (locInv z).1 / deriv f (locInv z).1) * m1E v = (c₀ z).2 v
          have hdn' : deriv f (locInv z).1 ≠ 0 := hdn
          field_simp [hdn']; exact (m1E_linear_apply (c₀ z).2 v).symm
      exact c₀.injOn hcz.1 hzs heq
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.mp hgood_z
  refine ⟨U, locInv, hU_open, hU_mem, (hU_sub hU_mem).2.1, fun z hz => (hU_sub hz).2.1,
    fun z hz => (hU_sub hz).2.2, ?_, ?_⟩
  · have hz := (extChartAt_cotCover hq_sm hq_dne z₀ (t := t₀) (p := p₀) (mem_chart_source _ _)).2
    have h1 : fInv (m1E (c₀ z₀).1) = t₀ := by rw [hz, m1E.apply_symm_apply]; exact hhf.localInverse_apply_image
    refine Prod.ext h1 ?_
    change (c₀ z₀).2 (m1E.symm 1) * deriv f (fInv (m1E (c₀ z₀).1)) = p₀
    rw [h1, hz]
    change ((p₀ / deriv f t₀) * m1E (m1E.symm 1)) * deriv f t₀ = p₀
    rw [m1E.apply_symm_apply, mul_one, div_mul_cancel₀ _ hdf_ne]
  · filter_upwards [(hq_sm.continuous.continuousAt.comp continuousAt_fst).preimage_mem_nhds
      ((chartAt (Model 1) z₀.1).open_source.mem_nhds (mem_chart_source _ _)),
      continuousAt_fst.preimage_mem_nhds hhf.eventually_left_inverse,
      continuousAt_fst.preimage_mem_nhds
        (((hf_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt.eventually_ne hdf_ne)]
      with ⟨t, p⟩ hqt hfl hdn
    have hz := (extChartAt_cotCover hq_sm hq_dne z₀ (t := t) (p := p) hqt).2
    refine Prod.ext (by change fInv (m1E (c₀ (cotCover q (t, p))).1) = t; rw [hz, m1E.apply_symm_apply]; exact hfl) ?_
    change (c₀ (cotCover q (t, p))).2 (m1E.symm 1) * deriv f (fInv (m1E (c₀ (cotCover q (t, p))).1)) = p
    rw [hz, m1E.apply_symm_apply]
    have hfl' : fInv (f t) = t := hfl
    rw [hfl']
    change ((p / deriv f t) * m1E (m1E.symm 1)) * deriv f t = p
    have hdn' : deriv f t ≠ 0 := hdn
    rw [m1E.apply_symm_apply, mul_one]; field_simp [hdn']

private lemma lift_exact_integral_zero {Q L : Type}
    [TopologicalSpace Q] [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    [TopologicalSpace L] [ChartedSpace (Model 1) L] [IsManifold (𝓡 1) ∞ L]
    {q : ℝ → Q}
    (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0)
    {ℓ : ℝ → L}
    (hℓ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ ℓ)
    (hℓ_per : ∀ t, ℓ (t + 1) = ℓ t)
    {e : L → Cotangent 1 Q}
    (he_sm : ContMDiff (𝓡 1) (CotModel 1) ∞ e)
    {g : L → ℝ}
    (hg_sm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g)
    (hg_eq : ∀ (x : L) (v : TangentSpace (𝓡 1) x),
      liouville (e x) (mfderiv (𝓡 1) (CotModel 1) e x v) = mfderiv (𝓡 1) 𝓘(ℝ, ℝ) g x v)
    {γ : ℝ → ℝ × ℝ}
    (hγ_sm : ContDiff ℝ ∞ γ)
    (hγ_cov : ∀ s : ℝ, cotCover q (γ s) = e (ℓ s)) :
    ∫ s in (0 : ℝ)..1, (γ s).2 * deriv (fun u => (γ u).1) s = 0 := by
  have hne_inf : (∞ : WithTop ℕ∞) ≠ 0 := by norm_num
  have hcc_sm := cotCover_contMDiff hq_sm hq_dne
  have hg_d : ∀ s : ℝ, HasDerivAt (fun u => g (ℓ u)) ((γ s).2 * deriv (fun u => (γ u).1) s) s := fun s => by
    have hℓ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) ℓ s := (hℓ_sm.mdifferentiable hne_inf).mdifferentiableAt
    have he_md : MDifferentiableAt (𝓡 1) (CotModel 1) e (ℓ s) := (he_sm.mdifferentiable hne_inf).mdifferentiableAt
    have hg_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) g (ℓ s) := (hg_sm.mdifferentiable hne_inf).mdifferentiableAt
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ s := (hγ_sm.contMDiff.mdifferentiable hne_inf).mdifferentiableAt
    have hcc_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) (γ s) :=
      (hcc_sm.mdifferentiable hne_inf).mdifferentiableAt
    have h1 := hg_eq (ℓ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ℓ s (1 : ℝ))
    have hR : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) g (ℓ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ℓ s (1 : ℝ)) = deriv (fun u => g (ℓ u)) s := by
      have hcomp := congrArg (fun F => F (1 : ℝ)) (mfderiv_comp s hg_md hℓ_md).symm
      change _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ ℓ) s (1 : ℝ) at hcomp
      exact hcomp.trans (congrArg (fun F : ℝ →L[ℝ] ℝ => F (1 : ℝ)) (mfderiv_eq_fderiv (f := g ∘ ℓ) (x := s)))
    have hL : liouville (e (ℓ s)) (mfderiv (𝓡 1) (CotModel 1) e (ℓ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ℓ s (1 : ℝ))) =
        (γ s).2 * deriv (fun u => (γ u).1) s := by
      have hcomp_e := congrArg (fun F => F (1 : ℝ)) (mfderiv_comp s he_md hℓ_md).symm
      have hcomp_c := congrArg (fun F => F (1 : ℝ)) (mfderiv_comp s hcc_md hγ_md).symm
      have hceq : e ∘ ℓ = cotCover q ∘ γ := funext fun u => (hγ_cov u).symm
      have hval := hγ_cov s
      have hli := liouville_cotCover hq_sm hq_dne (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ s (1 : ℝ))
      have hgfst : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ s (1 : ℝ)).1 = deriv (fun u => (γ u).1) s := by
        have hd : HasDerivAt γ (deriv γ s) s := (hγ_sm.differentiable hne_inf s).hasDerivAt
        have hf : HasDerivAt (fun u => (γ u).1) (deriv γ s).1 s := hd.fst
        have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ s (1 : ℝ) = deriv γ s := by
          rw [mfderiv_eq_fderiv]; rfl
        rw [hm, hf.deriv]
      rw [hgfst] at hli
      have hvec_eq : mfderiv (𝓡 1) (CotModel 1) e (ℓ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ℓ s (1 : ℝ)) =
          cast (congrArg (TangentSpace (CotModel 1)) hval.symm)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ s (1 : ℝ))) := by
        have hc_e : mfderiv (𝓡 1) (CotModel 1) e (ℓ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ℓ s (1 : ℝ)) =
            mfderiv 𝓘(ℝ, ℝ) (CotModel 1) (e ∘ ℓ) s (1 : ℝ) := hcomp_e
        have hc_c : mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ s (1 : ℝ)) =
            mfderiv 𝓘(ℝ, ℝ) (CotModel 1) (cotCover q ∘ γ) s (1 : ℝ) := hcomp_c
        rw [hc_e, hc_c]
        have hc : ∀ (f₁ f₂ : ℝ → Cotangent 1 Q) (hf : f₁ = f₂),
            mfderiv 𝓘(ℝ, ℝ) (CotModel 1) f₁ s (1 : ℝ) =
              cast (congrArg (TangentSpace (CotModel 1)) (congrFun hf s).symm) (mfderiv 𝓘(ℝ, ℝ) (CotModel 1) f₂ s (1 : ℝ)) := by
          rintro f₁ _ rfl; rfl
        exact hc _ _ hceq
      have hli_congr : ∀ (z₁ z₂ : Cotangent 1 Q) (hz : z₁ = z₂) (v : TangentSpace (CotModel 1) z₂),
          liouville z₁ (cast (congrArg (TangentSpace (CotModel 1)) hz.symm) v) = liouville z₂ v := by
        rintro z₁ _ rfl v; rfl
      rw [hvec_eq]
      exact (hli_congr (e (ℓ s)) (cotCover q (γ s)) hval.symm _).trans hli
    have hdg : DifferentiableAt ℝ (fun u => g (ℓ u)) s :=
      (contMDiffAt_iff_contDiffAt.mp (hg_sm.comp hℓ_sm).contMDiffAt).differentiableAt hne_inf
    rw [← hL, h1, hR]; exact hdg.hasDerivAt
  have hcont : Continuous (fun s => (γ s).2 * deriv (fun u => (γ u).1) s) :=
    hγ_sm.snd.continuous.mul (hγ_sm.fst.continuous_deriv (by norm_num))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg_d s) (hcont.intervalIntegrable 0 1)]
  rw [show (1 : ℝ) = 0 + 1 by ring, hℓ_per 0, sub_self]

/-- Smooth lift of an exact Lagrangian embedding `e : L → Cotangent 1 Q` to a curve `γ : ℝ → ℝ × ℝ`
satisfying `cotCover q (γ s) = e (ℓ s)`, `γ (s + 1) = γ s + (w, 0)` for some `w : ℤ`,
cylinder injectivity, immersion, and zero exactness integral `∫₀¹ p q' = 0`! -/
theorem lift_exactLagrangian {Q L : Type}
    [TopologicalSpace Q] [T2Space Q] [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    [TopologicalSpace L] [T2Space L] [ChartedSpace (Model 1) L] [IsManifold (𝓡 1) ∞ L]
    {q : ℝ → Q}
    (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_per : ∀ t, q (t + 1) = q t)
    (hq_surj : Function.Surjective q)
    (hq_inj : ∀ s₁ ∈ Ico (0 : ℝ) 1, ∀ s₂ ∈ Ico (0 : ℝ) 1, q s₁ = q s₂ → s₁ = s₂)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0)
    {ℓ : ℝ → L}
    (hℓ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ ℓ)
    (hℓ_per : ∀ t, ℓ (t + 1) = ℓ t)
    (hℓ_surj : Function.Surjective ℓ)
    (hℓ_inj : ∀ s₁ ∈ Ico (0 : ℝ) 1, ∀ s₂ ∈ Ico (0 : ℝ) 1, ℓ s₁ = ℓ s₂ → s₁ = s₂)
    (hℓ_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (ℓ t) (ℓ s))) t ≠ 0)
    {e : L → Cotangent 1 Q}
    (he : IsExactLagrangian e) :
    ∃ (γ : ℝ → ℝ × ℝ) (w : ℤ),
      ContDiff ℝ ∞ γ ∧
      (∀ s, cotCover q (γ s) = e (ℓ s)) ∧
      (∀ s, γ (s + 1) = γ s + ((w : ℝ), 0)) ∧
      (∀ s₁ s₂ (k : ℤ), γ s₁ = γ s₂ + ((k : ℝ), 0) → ∃ m : ℤ, s₁ = s₂ + m) ∧
      (∀ s, deriv (fun u => (γ u).1) s ≠ 0 ∨ deriv (fun u => (γ u).2) s ≠ 0) ∧
      (∫ s in (0 : ℝ)..1, (γ s).2 * deriv (fun u => (γ u).1) s = 0) := by
  have he_sm : ContMDiff (𝓡 1) (CotModel 1) ∞ e := he.1
  have he_inj : Function.Injective e := he.2.1.injective
  have he_imm : ∀ x, Function.Injective (mfderiv (𝓡 1) (CotModel 1) e x) := he.2.2.1
  obtain ⟨g, hg_sm, hg_eq⟩ := he.2.2.2.2
  have hpath_sm : ContMDiff 𝓘(ℝ, ℝ) (CotModel 1) ∞ (e ∘ ℓ) := he_sm.comp hℓ_sm
  -- Step 1: Every point s₀ ∈ ℝ has a local smooth lift α on an open ball (s₀ - δ, s₀ + δ)
  have hloc : ∀ s₀ : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∃ α : ℝ → ℝ × ℝ,
      ContDiffOn ℝ ∞ α (Ioo (s₀ - δ) (s₀ + δ)) ∧
      ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), cotCover q (α s) = e (ℓ s) := by
    intro s₀
    obtain ⟨⟨t₀, p₀⟩, htp⟩ := cotCover_surj hq_sm hq_surj hq_dne (e (ℓ s₀))
    obtain ⟨U, locInv, hUo, hUm, _, hloc_sm, hloc_r, _, _⟩ := cotCover_localInv hq_sm hq_dne t₀ p₀
    rw [htp] at hUm
    have hpre : (e ∘ ℓ) ⁻¹' U ∈ 𝓝 s₀ := hpath_sm.continuous.continuousAt.preimage_mem_nhds (hUo.mem_nhds hUm)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨δ, hδ_pos, locInv ∘ e ∘ ℓ, fun s hs => ?_, fun s hs => ?_⟩
    · have hmem : e (ℓ s) ∈ U := hδ_sub (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]))
      exact (contMDiffAt_iff_contDiffAt.mp ((hloc_sm _ hmem).comp s hpath_sm.contMDiffAt)).contDiffWithinAt
    · exact hloc_r _ (hδ_sub (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])))
  -- Step 2: Uniqueness of continuous lifts on any connected interval (up to constant (k, 0))
  have huniq : ∀ {a b : ℝ} {α₁ α₂ : ℝ → ℝ × ℝ},
      ContinuousOn α₁ (Ioo a b) → ContinuousOn α₂ (Ioo a b) →
      (∀ s ∈ Ioo a b, cotCover q (α₁ s) = cotCover q (α₂ s)) →
      ∀ s₀ ∈ Ioo a b, ∃ k : ℤ, ∀ s ∈ Ioo a b, α₁ s = α₂ s + ((k : ℝ), 0) := by
    intro a b α₁ α₂ hc1 hc2 heq s₀ hs₀
    obtain ⟨⟨k₀, hk₀⟩, hp₀⟩ := (cotCover_eq_iff hq_sm hq_per hq_inj hq_dne).mp (heq s₀ hs₀)
    refine ⟨k₀, ?_⟩
    let A : Set ↥(Ioo a b) := {s | α₁ s.1 = α₂ s.1 + ((k₀ : ℝ), 0)}
    have hA_cl : IsClosed A := isClosed_eq (continuousOn_iff_continuous_restrict.mp hc1) ((continuousOn_iff_continuous_restrict.mp hc2).add continuous_const)
    have hA_op : IsOpen A := isOpen_iff_mem_nhds.mpr fun ⟨s, hs⟩ hAs => by
      have hdiff_c : ContinuousAt (fun u : ℝ => (α₁ u).1 - (α₂ u).1) s :=
        ((hc1.continuousAt (isOpen_Ioo.mem_nhds hs)).fst).sub ((hc2.continuousAt (isOpen_Ioo.mem_nhds hs)).fst)
      have hev_r : ∀ᶠ u in 𝓝 s, |(α₁ u).1 - (α₂ u).1 - (k₀ : ℝ)| < 1 / 2 :=
        ((hdiff_c.sub continuousAt_const).abs).eventually (isOpen_Iio.mem_nhds
          (by have : (α₁ s).1 = (α₂ s).1 + k₀ := congrArg Prod.fst hAs; norm_num [this]))
      filter_upwards [(continuous_subtype_val.continuousAt (x := ⟨s, hs⟩)).preimage_mem_nhds hev_r] with ⟨u, hu⟩ hlt
      obtain ⟨⟨k, hk⟩, hp⟩ := (cotCover_eq_iff hq_sm hq_per hq_inj hq_dne).mp (heq u hu)
      have hkeq : k = k₀ := by
        have : |(k : ℝ) - k₀| < 1 / 2 := by simpa [hk] using hlt
        have h1 : (k : ℝ) - k₀ < 1 := by linarith [(abs_lt.mp this).2]
        have h2 : -1 < (k : ℝ) - k₀ := by linarith [(abs_lt.mp this).1]
        have : k - k₀ < 1 := by exact_mod_cast h1
        have : -1 < k - k₀ := by exact_mod_cast h2
        omega
      exact Prod.ext (by simp [hk, hkeq]) (by simp [hp])
    have : ConnectedSpace ↥(Ioo a b) := isConnected_iff_connectedSpace.mp ⟨⟨s₀, hs₀⟩, (convex_Ioo a b).isPreconnected⟩
    rcases isClopen_iff.mp ⟨hA_cl, hA_op⟩ with hemp | huniv
    · exfalso; have : (⟨s₀, hs₀⟩ : ↥(Ioo a b)) ∈ A := Prod.ext hk₀ (by simp [hp₀]); rw [hemp] at this; exact this
    · intro s hs; exact show (⟨s, hs⟩ : ↥(Ioo a b)) ∈ A by rw [huniv]; trivial
  -- Step 3: Uniform Lebesgue radius on [0, 1] and step-by-step lift over [0, 1]
  choose δL hδL_pos αL hαL_sm hαL_eq using hloc
  obtain ⟨r, hr_pos, hr_sub⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun s => isOpen_Ioo (a := s - δL s) (b := s + δL s))
    (fun s _ => mem_iUnion.mpr ⟨s, by linarith [hδL_pos s], by linarith [hδL_pos s]⟩)
  set N : ℕ := Nat.ceil (2 / r) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  set h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < r / 2 := by
    have h1 : 2 / r ≤ Nat.ceil (2 / r) := Nat.le_ceil _
    have h2 : 2 / r < (N : ℝ) := by dsimp [N]; push_cast; linarith
    dsimp [h]; rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < N) (by norm_num : (0 : ℝ) < 2)]
    have h3 : 2 < (N : ℝ) * r := (div_lt_iff₀ hr_pos).mp h2
    linarith
  -- For each integer j ∈ [0, N], lift on open interval ((j - 1/2)h, (j + 3/2)h)!
  have hstep : ∀ j : ℕ, j ≤ N → ∃ α : ℝ → ℝ × ℝ,
      ContDiffOn ℝ ∞ α (Ioo ((j : ℝ) * h - h / 2) ((j : ℝ) * h + 3 * h / 2)) ∧
      ∀ s ∈ Ioo ((j : ℝ) * h - h / 2) ((j : ℝ) * h + 3 * h / 2), cotCover q (α s) = e (ℓ s) := by
    intro j hj
    set c : ℝ := min ((j : ℝ) * h) 1
    have hc_mem : c ∈ Icc (0 : ℝ) 1 := ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
    have hc_eq : c = (j : ℝ) * h := min_eq_left (by
      have : (j : ℝ) ≤ N := by exact_mod_cast hj
      dsimp [h]; rw [mul_one_div]; exact div_le_one_of_le₀ this (by positivity))
    obtain ⟨s₀, hs₀⟩ := hr_sub c hc_mem
    refine ⟨αL s₀, (hαL_sm s₀).mono fun s hs => hs₀ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, hc_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])),
      fun s hs => hαL_eq s₀ s (hs₀ (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, hc_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])))⟩
  have hbuild : ∀ j : ℕ, j ≤ N → ∃ β : ℝ → ℝ × ℝ,
      ContDiffOn ℝ ∞ β (Ioo (-h / 2) ((j : ℝ) * h + 3 * h / 2)) ∧
      ∀ s ∈ Ioo (-h / 2) ((j : ℝ) * h + 3 * h / 2), cotCover q (β s) = e (ℓ s) := by
    intro j
    induction j with
    | zero => intro hj; obtain ⟨α, h1, h2⟩ := hstep 0 hj; exact ⟨α, by simpa [neg_div] using h1, by simpa [neg_div] using h2⟩
    | succ m ih =>
      intro hm
      obtain ⟨β, hβ_sm, hβ_eq⟩ := ih (by omega)
      obtain ⟨α, hα_sm, hα_eq⟩ := hstep (m + 1) hm
      have hov_open : ∀ s, s ∈ Ioo ((m + 1 : ℕ) * h - h / 2) ((m : ℝ) * h + 3 * h / 2) →
          s ∈ Ioo (-h / 2) ((m : ℝ) * h + 3 * h / 2) ∧
          s ∈ Ioo (((m + 1 : ℕ) : ℝ) * h - h / 2) (((m + 1 : ℕ) : ℝ) * h + 3 * h / 2) := fun s hs =>
        ⟨⟨by push_cast at hs; linarith [hs.1, (show 0 ≤ (m : ℝ) * h by positivity)], hs.2⟩,
         ⟨hs.1, by push_cast at hs ⊢; linarith [hs.2]⟩⟩
      set mid : ℝ := (m : ℝ) * h + h
      have hmid_in : mid ∈ Ioo (((m + 1 : ℕ) : ℝ) * h - h / 2) ((m : ℝ) * h + 3 * h / 2) := by
        push_cast; constructor <;> linarith
      obtain ⟨k, hk⟩ := huniq (hβ_sm.continuousOn.mono fun s hs => (hov_open s hs).1)
        (hα_sm.continuousOn.mono fun s hs => (hov_open s hs).2)
        (fun s hs => (hβ_eq s (hov_open s hs).1).trans (hα_eq s (hov_open s hs).2).symm) mid hmid_in
      let α' : ℝ → ℝ × ℝ := fun s => α s + ((k : ℝ), 0)
      have hα'_sm : ContDiffOn ℝ ∞ α' (Ioo (((m + 1 : ℕ) : ℝ) * h - h / 2) (((m + 1 : ℕ) : ℝ) * h + 3 * h / 2)) :=
        hα_sm.add contDiffOn_const
      have hα'_eq : ∀ s ∈ Ioo (((m + 1 : ℕ) : ℝ) * h - h / 2) (((m + 1 : ℕ) : ℝ) * h + 3 * h / 2),
          cotCover q (α' s) = e (ℓ s) := fun s hs => by
        have h1 := cotCover_periodic_int hq_sm hq_per (α s).1 (α s).2 k
        simpa [α', Prod.add_def] using h1.trans (hα_eq s hs)
      let β' : ℝ → ℝ × ℝ := fun s => if s < mid then β s else α' s
      refine ⟨β', fun s hs => ?_, fun s hs => ?_⟩
      · by_cases hlt : s < mid
        · have hev : β' =ᶠ[𝓝 s] β := by
            filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hlt] with u hu
            exact if_pos hu
          have hs_in : s ∈ Ioo (-h / 2) ((m : ℝ) * h + 3 * h / 2) := ⟨hs.1, by dsimp [mid] at hlt; linarith⟩
          exact ((hβ_sm.contDiffAt (isOpen_Ioo.mem_nhds hs_in)).congr_of_eventuallyEq hev).contDiffWithinAt
        · by_cases hgt : mid < s
          · have hev : β' =ᶠ[𝓝 s] α' := by
              filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hgt] with u hu
              exact if_neg (not_lt.mpr hu.le)
            have hs_in : s ∈ Ioo (((m + 1 : ℕ) : ℝ) * h - h / 2) (((m + 1 : ℕ) : ℝ) * h + 3 * h / 2) :=
              ⟨by dsimp [mid] at hgt; push_cast; linarith, hs.2⟩
            exact ((hα'_sm.contDiffAt (isOpen_Ioo.mem_nhds hs_in)).congr_of_eventuallyEq hev).contDiffWithinAt
          · have hsmid : s = mid := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
            subst hsmid
            have hev : β' =ᶠ[𝓝 mid] β := by
              filter_upwards [isOpen_Ioo.mem_nhds hmid_in] with u hu
              dsimp [β']; split_ifs with h1
              · rfl
              · exact (hk u hu).symm
            exact ((hβ_sm.contDiffAt (isOpen_Ioo.mem_nhds (hov_open mid hmid_in).1)).congr_of_eventuallyEq hev).contDiffWithinAt
      · dsimp [β']; split_ifs with h1
        · exact hβ_eq s ⟨hs.1, by push_cast at hs; linarith [h1]⟩
        · exact hα'_eq s ⟨by push_cast; linarith [le_of_not_gt h1], hs.2⟩
  -- Step 4: Extend β from (-h/2, 1 + 3h/2) to all of ℝ via γ (s + n) = γ s + (n * w, 0)!
  obtain ⟨β, hβ_sm, hβ_eq⟩ := hbuild N le_rfl
  have hN_h : (N : ℝ) * h = 1 := mul_one_div_cancel (by positivity : (N : ℝ) ≠ 0)
  rw [hN_h] at hβ_sm hβ_eq
  obtain ⟨⟨w, hw⟩, hp_w⟩ := (cotCover_eq_iff hq_sm hq_per hq_inj hq_dne).mp
    ((hβ_eq 1 ⟨by linarith, by linarith⟩).trans (by rw [show (1 : ℝ) = 0 + 1 by ring, hℓ_per]; exact (hβ_eq 0 ⟨by linarith, by linarith⟩).symm))
  have hβ_per_ov : ∀ s ∈ Ioo (-h / 2) (3 * h / 2), β (s + 1) = β s + ((w : ℝ), 0) := by
    obtain ⟨k, hk⟩ := huniq (a := -h / 2) (b := 3 * h / 2)
      (hβ_sm.continuousOn.comp (continuous_id.add continuous_const).continuousOn (fun s hs => by
        change s + 1 ∈ Ioo (-h / 2) (1 + 3 * h / 2); exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      (hβ_sm.continuousOn.mono fun s hs => ⟨hs.1, by linarith [hs.2]⟩)
      (fun s hs => by
        change cotCover q (β (s + 1)) = cotCover q (β s)
        rw [hβ_eq (s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩, hℓ_per, hβ_eq s ⟨hs.1, by linarith [hs.2]⟩])
      0 ⟨by linarith, by linarith⟩
    have hkw : k = w := by
      have h1 := congrArg Prod.fst (hk 0 ⟨by linarith, by linarith⟩)
      change (β (0 + 1)).1 = (β 0).1 + ↑k at h1
      rw [zero_add] at h1
      have hw' : (β 1).1 = (β 0).1 + ↑w := hw
      have : (k : ℝ) = (w : ℝ) := by linarith [hw', h1]
      exact_mod_cast this
    intro s hs; rw [← hkw]; exact hk s hs
  let γ : ℝ → ℝ × ℝ := fun s => β (s - Int.floor s) + ((Int.floor s : ℝ) * w, 0)
  have hγ_eq_β : ∀ s ∈ Ioo (-h / 2) (1 + 3 * h / 2), γ s = β s := fun s hs => by
    dsimp only [γ, Int.fract]
    by_cases hlt0 : s < 0
    · have hh_le1 : h ≤ 1 := by dsimp [h]; exact div_le_one_of_le₀ (by exact_mod_cast hN_pos) (by positivity)
      have hfl : ⌊s⌋ = -1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hs.1, hh_le1], by push_cast; linarith [hlt0]⟩
      rw [hfl]; simp only [Int.cast_neg, Int.cast_one, sub_neg_eq_add, neg_mul, one_mul]
      have hsub := hβ_per_ov s ⟨hs.1, by linarith⟩
      rw [hsub]; exact Prod.ext (by dsimp; ring) (by dsimp; ring)
    · by_cases hlt1 : s < 1
      · have hfl : ⌊s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith [hlt1]⟩
        rw [hfl]; simp
      · have hh_le : h ≤ 1 / 2 := by
          have hN2 : 2 ≤ N := by have : 0 < Nat.ceil (2 / r) := Nat.ceil_pos.mpr (by positivity); omega
          dsimp [h]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN2)
        have hfl : ⌊s⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith [hs.2, hh_le]⟩
        rw [hfl]; simp only [Int.cast_one, one_mul]
        have := hβ_per_ov (s - 1) ⟨by linarith, by linarith [hs.2]⟩
        rw [sub_add_cancel] at this
        exact this.symm
  have hγ_per : ∀ s : ℝ, γ (s + 1) = γ s + ((w : ℝ), 0) := fun s => by
    dsimp only [γ]; rw [Int.floor_add_one, show s + 1 - ↑(⌊s⌋ + 1) = s - ⌊s⌋ by push_cast; ring]
    exact Prod.ext (by dsimp; push_cast; ring) (by dsimp; ring)
  have hγ_per_int : ∀ u (m : ℤ), γ (u + m) = γ u + ((m : ℝ) * w, 0) := fun u m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ r ih =>
      have hst := hγ_per (u + (r : ℝ))
      have ih' : γ (u + (r : ℝ)) = γ u + ((r : ℝ) * w, 0) := by simpa using ih
      rw [show u + (((r : ℤ) + 1 : ℤ) : ℝ) = u + (r : ℝ) + 1 by push_cast; ring, hst, ih']
      exact Prod.ext (by dsimp; push_cast; ring) (by dsimp; ring)
    | pred r ih =>
      have hp := hγ_per (u + ((-(r : ℤ) - 1 : ℤ) : ℝ))
      have ih' : γ (u - (r : ℝ)) = γ u + ((-(r : ℝ)) * w, 0) := by simpa [sub_eq_add_neg] using ih
      rw [show u + ((-(r : ℤ) - 1 : ℤ) : ℝ) + 1 = u - (r : ℝ) by push_cast; ring, ih'] at hp
      have h := congrArg (fun p : ℝ × ℝ => p - ((w : ℝ), 0)) hp
      simp only [add_sub_cancel_right] at h
      rw [show u + ↑(-(r : ℤ) - 1) = u + ((-(r : ℤ) - 1 : ℤ) : ℝ) from rfl, h.symm]
      exact Prod.ext (by dsimp; push_cast; ring) (by dsimp; ring)
  have hγ_sm : ContDiff ℝ ∞ γ := by
    rw [contDiff_iff_contDiffAt]; intro s
    set n := Int.floor s
    have hsn : s - n ∈ Ioo (-h / 2) (1 + 3 * h / 2) :=
      ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
    have hev : γ =ᶠ[𝓝 s] fun u => β (u - n) + ((n : ℝ) * w, 0) := by
      filter_upwards [(continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hsn)] with u hu
      have := hγ_eq_β (u - n) hu
      have h1 := hγ_per_int (u - n) n
      rw [sub_add_cancel, this] at h1; exact h1
    exact (((hβ_sm.contDiffAt (isOpen_Ioo.mem_nhds hsn)).comp s (contDiff_id.sub contDiff_const).contDiffAt).add contDiffAt_const).congr_of_eventuallyEq hev
  have hγ_cov : ∀ s : ℝ, cotCover q (γ s) = e (ℓ s) := fun s => by
    set n := Int.floor s
    have hsn : s - n ∈ Ioo (-h / 2) (1 + 3 * h / 2) :=
      ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
    have h1 := cotCover_periodic_int hq_sm hq_per (β (s - n)).1 (β (s - n)).2 (n * w)
    have hℓpi : ∀ u (m : ℤ), ℓ (u + m) = ℓ u := fun u m => by
      induction m using Int.induction_on with
      | zero => simp
      | succ r ih => rw [show u + ↑(r + 1 : ℤ) = (u + ↑(r : ℤ)) + 1 by push_cast; ring, hℓ_per, ih]
      | pred r ih =>
        have hp := hℓ_per (u + ↑(-(r : ℤ) - 1))
        rw [show u + ↑(-(r : ℤ) - 1) + 1 = u + ↑(-(r : ℤ)) by push_cast; ring] at hp
        exact hp.symm.trans ih
    have hγ_s : γ s = ((β (s - n)).1 + ↑(n * w), (β (s - n)).2) := by
      dsimp only [γ]
      exact Prod.ext (by show (β (s - ↑n)).1 + (↑n : ℝ) * (↑w : ℝ) = _; push_cast; ring)
        (by show (β (s - ↑n)).2 + 0 = _; ring)
    rw [hγ_s, h1, hβ_eq (s - n) hsn, show s - ↑n = s + ↑(-n) by push_cast; ring, hℓpi]
  have hγ_inj : ∀ s₁ s₂ (k : ℤ), γ s₁ = γ s₂ + ((k : ℝ), 0) → ∃ m : ℤ, s₁ = s₂ + m := fun s₁ s₂ k hk => by
    have heq_e : e (ℓ s₁) = e (ℓ s₂) := by
      rw [← hγ_cov s₁, ← hγ_cov s₂, hk]
      simpa [Prod.add_def] using cotCover_periodic_int hq_sm hq_per (γ s₂).1 (γ s₂).2 k
    have heq_ℓ := he_inj heq_e
    set n₁ := Int.floor s₁; set n₂ := Int.floor s₂
    have hℓpi : ∀ u (m : ℤ), ℓ (u + m) = ℓ u := fun u m => by
      induction m using Int.induction_on with
      | zero => simp
      | succ r ih => rw [show u + ↑(r + 1 : ℤ) = (u + ↑(r : ℤ)) + 1 by push_cast; ring, hℓ_per, ih]
      | pred r ih =>
        have hp := hℓ_per (u + ↑(-(r : ℤ) - 1))
        rw [show u + ↑(-(r : ℤ) - 1) + 1 = u + ↑(-(r : ℤ)) by push_cast; ring] at hp
        exact hp.symm.trans ih
    have hfeq := hℓ_inj (s₁ - n₁) ⟨sub_nonneg.mpr (Int.floor_le s₁), by linarith [Int.lt_floor_add_one s₁]⟩
      (s₂ - n₂) ⟨sub_nonneg.mpr (Int.floor_le s₂), by linarith [Int.lt_floor_add_one s₂]⟩
      (by rw [show s₁ - ↑n₁ = s₁ + ↑(-n₁) by push_cast; ring, show s₂ - ↑n₂ = s₂ + ↑(-n₂) by push_cast; ring, hℓpi, hℓpi, heq_ℓ])
    exact ⟨n₁ - n₂, by push_cast; linarith⟩
  have hγ_imm : ∀ s : ℝ, deriv (fun u => (γ u).1) s ≠ 0 ∨ deriv (fun u => (γ u).2) s ≠ 0 := fun s => by
    by_contra h0; push Not at h0
    have hdγ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ s (1 : ℝ) = 0 := by
      have h1 := (hγ_sm.fst.differentiable (by simp) s).hasDerivAt
      have h2 := (hγ_sm.snd.differentiable (by simp) s).hasDerivAt
      have hp := h1.prodMk h2
      rw [mfderiv_eq_fderiv, hp.hasFDerivAt.fderiv]
      change (1 : ℝ) • (deriv (fun u => (γ u).1) s, deriv (fun u => (γ u).2) s) = 0
      rw [one_smul, h0.1, h0.2]; rfl
    have hL := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp s ((cotCover_contMDiff hq_sm hq_dne).mdifferentiable (by simp) |>.mdifferentiableAt)
      ((hγ_sm.contMDiff.mdifferentiable (by simp)).mdifferentiableAt))
    have hR := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp s ((he_sm.mdifferentiable (by simp)).mdifferentiableAt)
      ((hℓ_sm.mdifferentiable (by simp)).mdifferentiableAt))
    have hceq : cotCover q ∘ γ = e ∘ ℓ := funext hγ_cov
    rw [hceq] at hL
    have hzero : mfderiv (𝓡 1) (CotModel 1) e (ℓ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ℓ s (1 : ℝ)) = 0 := by
      have := hR.symm.trans hL
      change mfderiv (𝓡 1) (CotModel 1) e (ℓ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ℓ s (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ s (1 : ℝ)) at this
      rw [this, hdγ]; exact map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) (γ s))
    have hℓ0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) ℓ s (1 : ℝ) = 0 :=
      he_imm (ℓ s) (hzero.trans (map_zero (mfderiv (𝓡 1) (CotModel 1) e (ℓ s))).symm)
    exact mfderiv_q_ne_zero hℓ_sm hℓ_dne s (by rw [hℓ0]; exact map_zero m1E)
  have hγ_exact : ∫ s in (0 : ℝ)..1, (γ s).2 * deriv (fun u => (γ u).1) s = 0 :=
    lift_exact_integral_zero hq_sm hq_dne hℓ_sm hℓ_per he_sm hg_sm hg_eq hγ_sm hγ_cov
  exact ⟨γ, w, hγ_sm, hγ_cov, hγ_per, hγ_inj, hγ_imm, hγ_exact⟩

/-- Descend a `1`-periodic compactly supported Hamiltonian isotopy on `ℝ × ℝ` to
`HamiltonianIsotopic` on `Cotangent 1 Q`! -/
theorem hamiltonianIsotopic_of_cover {Q : Type}
    [TopologicalSpace Q] [T2Space Q] [ChartedSpace (Model 1) Q] [IsManifold (𝓡 1) ∞ Q]
    {q : ℝ → Q}
    (hq_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q)
    (hq_per : ∀ t, q (t + 1) = q t)
    (hq_surj : Function.Surjective q)
    (hq_inj : ∀ s₁ ∈ Ico (0 : ℝ) 1, ∀ s₂ ∈ Ico (0 : ℝ) 1, q s₁ = q s₂ → s₁ = s₂)
    (hq_dne : ∀ t : ℝ, deriv (fun s => m1E (chartAt (Model 1) (q t) (q s))) t ≠ 0)
    {S : Set (Cotangent 1 Q)} {S₀ : Set (ℝ × ℝ)}
    (hS : cotCover q '' S₀ = S)
    {R : ℝ} {H : ℝ × (ℝ × ℝ) → ℝ} {flow : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    (hR : 0 < R)
    (hH_sm : ContDiff ℝ ∞ H)
    (hflow_sm : ContDiff ℝ ∞ flow)
    (hH_per : ∀ t q0 p0, H (t, (q0 + 1, p0)) = H (t, (q0, p0)))
    (hH_supp : ∀ t q0 p0, R ≤ |p0| → H (t, (q0, p0)) = 0)
    (hflow_0 : ∀ x, flow (0, x) = x)
    (hflow_per : ∀ t q0 p0, flow (t, (q0 + 1, p0)) = flow (t, (q0, p0)) + (1, 0))
    (hflow_inv : ∀ t, ∃ inv : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ inv ∧
      (∀ x, inv (flow (t, x)) = x) ∧ (∀ x, flow (t, inv x) = x) ∧
      (∀ q0 p0, inv (q0 + 1, p0) = inv (q0, p0) + (1, 0)))
    (hHam : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x w : ℝ × ℝ),
      (deriv (fun s => flow (s, x)) t).2 * w.1 - w.2 * (deriv (fun s => flow (s, x)) t).1 =
        -(fderiv ℝ (fun y => H (t, y)) (flow (t, x)) w))
    (hend : (fun x => flow (1, x)) '' S₀ = {x : ℝ × ℝ | x.2 = 0}) :
    HamiltonianIsotopic S
      (range (Bundle.zeroSection (DualModel 1)
        (fun x : Q => TangentSpace (𝓡 1) x →L[ℝ] Bundle.Trivial Q ℝ x))) := by
  have hH_pi : ∀ t u p (k : ℤ), H (t, (u + k, p)) = H (t, (u, p)) := fun t u p k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih => rw [show u + ↑(m + 1 : ℤ) = (u + ↑(m : ℤ)) + 1 by push_cast; ring, hH_per, ih]
    | pred m ih =>
      have hp := hH_per t (u + ↑(-(m : ℤ) - 1)) p
      rw [show u + ↑(-(m : ℤ) - 1) + 1 = u + ↑(-(m : ℤ)) by push_cast; ring] at hp
      exact hp.symm.trans ih
  have hf_pi : ∀ t u p (k : ℤ), flow (t, (u + k, p)) = flow (t, (u, p)) + ((k : ℝ), 0) := fun t u p k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have h1 := hflow_per t (u + (m : ℝ)) p
      have h2 : u + ((m + 1 : ℤ) : ℝ) = (u + (m : ℝ)) + 1 := by push_cast; ring
      have ih' : flow (t, (u + (m : ℝ), p)) = flow (t, (u, p)) + ((m : ℝ), 0) := by simpa using ih
      rw [h2, h1, ih']
      exact Prod.ext (by dsimp; push_cast; ring) (by dsimp; ring)
    | pred m ih =>
      have hp := hflow_per t (u + ((-(m : ℤ) - 1 : ℤ) : ℝ)) p
      have ih' : flow (t, (u + ((-(m : ℤ) : ℤ) : ℝ), p)) = flow (t, (u, p)) + ((-(m : ℤ) : ℝ), 0) := by simpa using ih
      rw [show u + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = u + ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring, ih'] at hp
      have h := congrArg (fun q : ℝ × ℝ => q - ((1 : ℝ), 0)) hp
      simp only [add_sub_cancel_right] at h
      rw [show u + ((-(m : ℤ) - 1 : ℤ) : ℝ) = u + (-(m : ℤ) - 1 : ℤ) from rfl, h.symm]
      exact Prod.ext (by dsimp; push_cast; ring) (by dsimp; ring)
  have hsurj := cotCover_surj hq_sm hq_surj hq_dne
  let HQ : ℝ × Cotangent 1 Q → ℝ := fun tz => H (tz.1, (hsurj tz.2).choose)
  let flowQ : ℝ × Cotangent 1 Q → Cotangent 1 Q := fun tz => cotCover q (flow (tz.1, (hsurj tz.2).choose))
  have hHQ_eq : ∀ t qp, HQ (t, cotCover q qp) = H (t, qp) := fun t ⟨u, p⟩ => by
    obtain ⟨⟨k, hk⟩, hp⟩ := (cotCover_eq_iff hq_sm hq_per hq_inj hq_dne).mp (hsurj (cotCover q (u, p))).choose_spec
    dsimp [HQ]; rw [show (hsurj (cotCover q (u, p))).choose = (u + k, p) from Prod.ext hk hp, hH_pi]
  have hflowQ_eq : ∀ t qp, flowQ (t, cotCover q qp) = cotCover q (flow (t, qp)) := fun t ⟨u, p⟩ => by
    obtain ⟨⟨k, hk⟩, hp⟩ := (cotCover_eq_iff hq_sm hq_per hq_inj hq_dne).mp (hsurj (cotCover q (u, p))).choose_spec
    dsimp [flowQ]; rw [show (hsurj (cotCover q (u, p))).choose = (u + k, p) from Prod.ext hk hp, hf_pi]
    simpa [Prod.add_def] using cotCover_periodic_int hq_sm hq_per (flow (t, (u, p))).1 (flow (t, (u, p))).2 k
  have hcc_sm := cotCover_contMDiff hq_sm hq_dne
  have hHQ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (CotModel 1)) 𝓘(ℝ, ℝ) ∞ HQ := fun ⟨t₀, z₀⟩ => by
    obtain ⟨⟨u₀, p₀⟩, hup⟩ := hsurj z₀
    obtain ⟨U, locInv, hUo, hUm, _, hloc_sm, hloc_r, _, _⟩ := cotCover_localInv hq_sm hq_dne u₀ p₀
    rw [hup] at hUm
    have hev : HQ =ᶠ[𝓝 (t₀, z₀)] fun tz => H (tz.1, locInv tz.2) := by
      filter_upwards [(continuousAt_snd).preimage_mem_nhds (hUo.mem_nhds hUm)] with ⟨t, z⟩ hz
      have := hHQ_eq t (locInv z); rwa [hloc_r z hz] at this
    exact ((hH_sm.contMDiff.contMDiffAt.comp (t₀, z₀)
      (ContMDiffAt.prodMk_space (I := 𝓘(ℝ, ℝ).prod (CotModel 1)) contMDiffAt_fst
        ((hloc_sm z₀ hUm).comp (t₀, z₀) contMDiffAt_snd))).congr_of_eventuallyEq hev)
  have hflowQ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (CotModel 1)) (CotModel 1) ∞ flowQ := fun ⟨t₀, z₀⟩ => by
    obtain ⟨⟨u₀, p₀⟩, hup⟩ := hsurj z₀
    obtain ⟨U, locInv, hUo, hUm, _, hloc_sm, hloc_r, _, _⟩ := cotCover_localInv hq_sm hq_dne u₀ p₀
    rw [hup] at hUm
    have hev : flowQ =ᶠ[𝓝 (t₀, z₀)] fun tz => cotCover q (flow (tz.1, locInv tz.2)) := by
      filter_upwards [(continuousAt_snd).preimage_mem_nhds (hUo.mem_nhds hUm)] with ⟨t, z⟩ hz
      have := hflowQ_eq t (locInv z); rwa [hloc_r z hz] at this
    exact ((hcc_sm.contMDiffAt.comp (t₀, z₀) (hflow_sm.contMDiff.contMDiffAt.comp (t₀, z₀)
      (ContMDiffAt.prodMk_space (I := 𝓘(ℝ, ℝ).prod (CotModel 1)) contMDiffAt_fst
        ((hloc_sm z₀ hUm).comp (t₀, z₀) contMDiffAt_snd)))).congr_of_eventuallyEq hev)
  refine ⟨HQ, flowQ, hHQ_sm, hflowQ_sm, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨cotCover q '' (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R), (isCompact_Icc.prod isCompact_Icc).image hcc_sm.continuous, ?_⟩
    intro t _ z hz
    obtain ⟨⟨u, p⟩, rfl⟩ := hsurj z
    rw [hHQ_eq]
    by_cases hp : R ≤ |p|
    · exact hH_supp t u p hp
    · exfalso; apply hz
      refine ⟨(u - Int.floor u, p), ⟨⟨sub_nonneg.mpr (Int.floor_le u), by linarith [Int.lt_floor_add_one u]⟩, abs_le.mp (le_of_not_ge hp)⟩, ?_⟩
      rw [show u - ↑⌊u⌋ = u + ↑(-⌊u⌋) by push_cast; ring, cotCover_periodic_int hq_sm hq_per]
  · intro z; obtain ⟨qp, rfl⟩ := hsurj z; rw [hflowQ_eq, hflow_0]
  · intro t _
    obtain ⟨inv, hinv_sm, hL, hR', hinv_per⟩ := hflow_inv t
    have hinv_pi : ∀ u p (k : ℤ), inv (u + k, p) = inv (u, p) + ((k : ℝ), 0) := fun u p k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        have h1 := hinv_per (u + (m : ℝ)) p
        have h2 : u + ((m + 1 : ℤ) : ℝ) = (u + (m : ℝ)) + 1 := by push_cast; ring
        have ih' : inv (u + (m : ℝ), p) = inv (u, p) + ((m : ℝ), 0) := by simpa using ih
        rw [h2, h1, ih']
        exact Prod.ext (by dsimp; push_cast; ring) (by dsimp; ring)
      | pred m ih =>
        have hp := hinv_per (u + ((-(m : ℤ) - 1 : ℤ) : ℝ)) p
        have ih' : inv (u + ((-(m : ℤ) : ℤ) : ℝ), p) = inv (u, p) + ((-(m : ℤ) : ℝ), 0) := by simpa using ih
        rw [show u + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = u + ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring, ih'] at hp
        have h := congrArg (fun q : ℝ × ℝ => q - ((1 : ℝ), 0)) hp
        simp only [add_sub_cancel_right] at h
        rw [show u + ((-(m : ℤ) - 1 : ℤ) : ℝ) = u + (-(m : ℤ) - 1 : ℤ) from rfl, h.symm]
        exact Prod.ext (by dsimp; push_cast; ring) (by dsimp; ring)
    let invQ : Cotangent 1 Q → Cotangent 1 Q := fun z => cotCover q (inv (hsurj z).choose)
    have hinvQ_eq : ∀ qp, invQ (cotCover q qp) = cotCover q (inv qp) := fun ⟨u, p⟩ => by
      obtain ⟨⟨k, hk⟩, hp⟩ := (cotCover_eq_iff hq_sm hq_per hq_inj hq_dne).mp (hsurj (cotCover q (u, p))).choose_spec
      dsimp [invQ]; rw [show (hsurj (cotCover q (u, p))).choose = (u + k, p) from Prod.ext hk hp, hinv_pi]
      simpa [Prod.add_def] using cotCover_periodic_int hq_sm hq_per (inv (u, p)).1 (inv (u, p)).2 k
    have hinvQ_sm : ContMDiff (CotModel 1) (CotModel 1) ∞ invQ := fun z₀ => by
      obtain ⟨⟨u₀, p₀⟩, hup⟩ := hsurj z₀
      obtain ⟨U, locInv, hUo, hUm, _, hloc_sm, hloc_r, _, _⟩ := cotCover_localInv hq_sm hq_dne u₀ p₀
      rw [hup] at hUm
      have hev : invQ =ᶠ[𝓝 z₀] fun z => cotCover q (inv (locInv z)) := by
        filter_upwards [hUo.mem_nhds hUm] with z hz
        have := hinvQ_eq (locInv z); rwa [hloc_r z hz] at this
      exact (hcc_sm.contMDiffAt.comp z₀ (hinv_sm.contMDiff.contMDiffAt.comp z₀ (hloc_sm z₀ hUm))).congr_of_eventuallyEq hev
    refine ⟨{
      toFun := fun z => flowQ (t, z)
      invFun := invQ
      left_inv := fun z => by obtain ⟨qp, rfl⟩ := hsurj z; dsimp only; rw [hflowQ_eq, hinvQ_eq, hL]
      right_inv := fun z => by obtain ⟨qp, rfl⟩ := hsurj z; dsimp only; rw [hinvQ_eq, hflowQ_eq, hR']
      contMDiff_toFun := hflowQ_sm.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hinvQ_sm }, fun _ => rfl⟩
  · intro t ht z w
    obtain ⟨x, rfl⟩ := hsurj z
    set y := flow (t, x)
    obtain ⟨U, locInv, hUo, hUm, hloc_sm0, _, hloc_r, hloc_0, _⟩ := cotCover_localInv hq_sm hq_dne y.1 y.2
    let w₀ : ℝ × ℝ := mfderiv (CotModel 1) 𝓘(ℝ, ℝ × ℝ) locInv (cotCover q y) (cast (congrArg (TangentSpace (CotModel 1)) (hflowQ_eq t x)) w)
    have hw_eq : mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) y w₀ =
        cast (congrArg (TangentSpace (CotModel 1)) (hflowQ_eq t x)) w := by
      have hcc_md := ((hcc_sm.mdifferentiable (by simp)).mdifferentiableAt (x := y))
      have hloc_md := hloc_sm0.mdifferentiableAt (by simp)
      have hcc_md' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) (locInv (cotCover q y)) := by rwa [hloc_0]
      have hcomp := congrArg (fun L => L (cast (congrArg (TangentSpace (CotModel 1)) (hflowQ_eq t x)) w)) (mfderiv_comp (cotCover q y) hcc_md' hloc_md).symm
      rw [hloc_0] at hcomp
      have hev : cotCover q ∘ locInv =ᶠ[𝓝 (cotCover q y)] id := by
        filter_upwards [hUo.mem_nhds hUm] with u hu; exact hloc_r u hu
      have hid : mfderiv (CotModel 1) (CotModel 1) (cotCover q ∘ locInv) (cotCover q y)
            (cast (congrArg (TangentSpace (CotModel 1)) (hflowQ_eq t x)) w) =
          cast (congrArg (TangentSpace (CotModel 1)) (hflowQ_eq t x)) w := by
        have h := Filter.EventuallyEq.mfderiv_eq (I := CotModel 1) (I' := CotModel 1) hev
        rw [mfderiv_id] at h
        exact congrArg (fun L => L (cast (congrArg (TangentSpace (CotModel 1)) (hflowQ_eq t x)) w)) h
      exact hcomp.trans hid
    have hvel_eq : mfderiv 𝓘(ℝ, ℝ) (CotModel 1) (fun s => flowQ (s, cotCover q x)) t (1 : ℝ) =
        cast (congrArg (TangentSpace (CotModel 1)) (hflowQ_eq t x).symm)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) y (deriv (fun s => flow (s, x)) t)) := by
      have hfeq : (fun s => flowQ (s, cotCover q x)) = cotCover q ∘ (fun s => flow (s, x)) :=
        funext fun s => hflowQ_eq s x
      have hf_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s => flow (s, x)) t :=
        ((hflow_sm.comp (contDiff_id.prodMk (contDiff_const (c := x)))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      have hcc_md := ((hcc_sm.mdifferentiable (by simp)).mdifferentiableAt (x := y))
      have hcomp := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t hcc_md hf_md)
      have hdv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s => flow (s, x)) t (1 : ℝ) = deriv (fun s => flow (s, x)) t := by
        rw [mfderiv_eq_fderiv]; rfl
      change mfderiv 𝓘(ℝ, ℝ) (CotModel 1) (cotCover q ∘ fun s => flow (s, x)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (CotModel 1) (cotCover q) (flow (t, x))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s => flow (s, x)) t (1 : ℝ)) at hcomp
      rw [hdv] at hcomp
      have hcongr : ∀ (f₁ f₂ : ℝ → Cotangent 1 Q) (hf : f₁ = f₂),
          mfderiv 𝓘(ℝ, ℝ) (CotModel 1) f₁ t (1 : ℝ) =
            cast (congrArg (TangentSpace (CotModel 1)) (congrFun hf t).symm) (mfderiv 𝓘(ℝ, ℝ) (CotModel 1) f₂ t (1 : ℝ)) := by
        rintro f₁ _ rfl; rfl
      exact (hcongr _ _ hfeq).trans (by
        have hc : ∀ (z₁ z₂ : Cotangent 1 Q) (hz : z₁ = z₂) (v₁ : TangentSpace (CotModel 1) z₁) (v₂ : TangentSpace (CotModel 1) z₂),
            v₁ = v₂ → cast (congrArg (TangentSpace (CotModel 1)) hz) v₁ = cast (congrArg (TangentSpace (CotModel 1)) hz) v₂ := by
          intro _ _ _ _ _ h; rw [h]
        exact congrArg (cast _) hcomp)
    have hsymp_congr : ∀ (z₁ z₂ : Cotangent 1 Q) (hz : z₁ = z₂)
        (v : TangentSpace (CotModel 1) z₂) (u : TangentSpace (CotModel 1) z₁),
        symplectic z₁ (cast (congrArg (TangentSpace (CotModel 1)) hz.symm) v) u =
          symplectic z₂ v (cast (congrArg (TangentSpace (CotModel 1)) hz) u) := by
      rintro z₁ _ rfl v u; rfl
    have hH_congr : ∀ (z₁ z₂ : Cotangent 1 Q) (hz : z₁ = z₂) (u : TangentSpace (CotModel 1) z₁),
        mfderiv (CotModel 1) 𝓘(ℝ, ℝ) (fun a => HQ (t, a)) z₁ u =
          mfderiv (CotModel 1) 𝓘(ℝ, ℝ) (fun a => HQ (t, a)) z₂ (cast (congrArg (TangentSpace (CotModel 1)) hz) u) := by
      rintro z₁ _ rfl u; rfl
    have hlhs : symplectic (flowQ (t, cotCover q x)) (mfderiv 𝓘(ℝ, ℝ) (CotModel 1) (fun s => flowQ (s, cotCover q x)) t 1) w =
        (deriv (fun s => flow (s, x)) t).2 * w₀.1 - w₀.2 * (deriv (fun s => flow (s, x)) t).1 := by
      have h1 := congrArg (fun v => symplectic (flowQ (t, cotCover q x)) v w) hvel_eq
      exact h1.trans (by
        rw [hsymp_congr _ _ (hflowQ_eq t x), ← hw_eq]
        dsimp only [y]
        exact symplectic_cotCover hq_sm hq_dne (flow (t, x)) (deriv (fun s => flow (s, x)) t) w₀)
    have hrhs : (mfderiv (CotModel 1) 𝓘(ℝ, ℝ) (fun a => HQ (t, a)) (flowQ (t, cotCover q x)) w : ℝ) =
        fderiv ℝ (fun y => H (t, y)) y w₀ := by
      rw [hH_congr _ _ (hflowQ_eq t x), ← hw_eq]
      have hH_md : MDifferentiableAt (CotModel 1) 𝓘(ℝ, ℝ) (fun a => HQ (t, a)) (cotCover q y) :=
        ((hHQ_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)).mdifferentiableAt
      have hcc_md := ((hcc_sm.mdifferentiable (by simp)).mdifferentiableAt (x := y))
      have hc := congrArg (fun L => L w₀) (mfderiv_comp y hH_md hcc_md).symm
      have heq_f : (fun a => HQ (t, a)) ∘ cotCover q = fun a => H (t, a) := funext (hHQ_eq t)
      rw [heq_f, mfderiv_eq_fderiv] at hc
      exact hc
    exact hlhs.trans ((hHam t ht x w₀).trans (congrArg Neg.neg hrhs.symm))
  · rw [← hS, ← Set.image_comp,
        show (fun z => flowQ (1, z)) ∘ cotCover q = cotCover q ∘ (fun x => flow (1, x)) from funext (hflowQ_eq 1),
        Set.image_comp, hend]
    ext z; constructor
    · rintro ⟨⟨u, p⟩, hp, rfl⟩
      exact (cotCover_mem_zeroSection_iff hq_sm hq_dne u p).mpr hp
    · intro hz
      obtain ⟨⟨u, p⟩, rfl⟩ := hsurj z
      exact ⟨(u, p), (cotCover_mem_zeroSection_iff hq_sm hq_dne u p).mp hz, rfl⟩

end HeliumNearbyLag1D.Cotangent
end CotangentCoverSec

def H1 : Prop :=
  ∀ (γ : ℝ → ℝ × ℝ) (w : ℤ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ →
    (∀ t, γ (t + 1) = γ t + ((w : ℝ), 0)) →
    (∀ t₁ t₂ (k : ℤ), γ t₁ = γ t₂ + ((k : ℝ), 0) → ∃ m : ℤ, t₁ = t₂ + m) →
    (∀ t, deriv (fun s => (γ s).1) t ≠ 0 ∨ deriv (fun s => (γ s).2) t ≠ 0) →
    (∫ t in (0 : ℝ)..1, (γ t).2 * deriv (fun s => (γ s).1) t = 0) →
    |w| = 1 ∧
      (w = 1 →
        let tm : ℝ × ℝ → ℝ × ℝ := fun ts =>
          γ ts.1 + ts.2 • (-(deriv (fun s => (γ s).2) ts.1), deriv (fun s => (γ s).1) ts.1)
        ∃ (δ M : ℝ) (Upos Uneg : Set (ℝ × ℝ)),
          0 < δ ∧ 0 < M ∧
          IsOpen Upos ∧ IsOpen Uneg ∧ Disjoint Upos Uneg ∧
          IsConnected Upos ∧ IsConnected Uneg ∧
          Upos ∪ Uneg = (Set.range γ)ᶜ ∧
          (∀ t₁ t₂ s₁ s₂, |s₁| < δ → |s₂| < δ →
            tm (t₁, s₁) = tm (t₂, s₂) → (∃ k : ℤ, t₁ = t₂ + k) ∧ s₁ = s₂) ∧
          tm '' (Set.univ ×ˢ Set.Ioo 0 δ) ⊆ Upos ∧
          tm '' (Set.univ ×ˢ Set.Ioo (-δ) 0) ⊆ Uneg ∧
          (∀ t : ℝ, |(γ t).2| ≤ M) ∧
          ((∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Upos) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Uneg) ∨
           (∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Uneg) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Upos)))

def H2 : Prop :=
  ∀ (γ : ℝ → ℝ × ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ →
    (∀ t, γ (t + 1) = γ t + (1, 0)) →
    (∫ t in (0 : ℝ)..1, (γ t).2 * deriv (fun s => (γ s).1) t = 0) →
    (∃ (Φ Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ) (R₀ : ℝ),
      0 < R₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φinv ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t x, Φinv (t, Φ (t, x)) = x) ∧
      (∀ t x, Φ (t, Φinv (t, x)) = x) ∧
      (∀ t q p, Φ (t, (q + 1, p)) = Φ (t, (q, p)) + (1, 0)) ∧
      (∀ t q p, R₀ ≤ |p| → Φ (t, (q, p)) = (q, p)) ∧
      (fun x => Φ (1, x)) '' Set.range γ = {x : ℝ × ℝ | x.2 = 0}) →
    ∃ (H : ℝ × (ℝ × ℝ) → ℝ) (Ψ Ψinv : ℝ × (ℝ × ℝ) → ℝ × ℝ) (R : ℝ),
      0 < R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψinv ∧
      (∀ t q p, H (t, (q + 1, p)) = H (t, (q, p))) ∧
      (∀ t q p, R ≤ |p| → H (t, (q, p)) = 0) ∧
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t x, Ψinv (t, Ψ (t, x)) = x) ∧
      (∀ t x, Ψ (t, Ψinv (t, x)) = x) ∧
      (∀ t q p, Ψ (t, (q + 1, p)) = Ψ (t, (q, p)) + (1, 0)) ∧
      (∀ t q p, R ≤ |p| → Ψ (t, (q, p)) = (q, p)) ∧
      (∀ t x w,
        (deriv (fun s => Ψ (s, x)) t).2 * w.1 - w.2 * (deriv (fun s => Ψ (s, x)) t).1 =
          -(fderiv ℝ (fun y => H (t, y)) (Ψ (t, x)) w)) ∧
      (fun x => Ψ (1, x)) '' Set.range γ = {x : ℝ × ℝ | x.2 = 0}

def H3 : Prop :=
  ∀ (γ : ℝ → ℝ × ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ →
    (∀ t, γ (t + 1) = γ t + (1, 0)) →
    (∀ t₁ t₂ (k : ℤ), γ t₁ = γ t₂ + ((k : ℝ), 0) → ∃ m : ℤ, t₁ = t₂ + m) →
    (∀ t, deriv (fun s => (γ s).1) t ≠ 0 ∨ deriv (fun s => (γ s).2) t ≠ 0) →
    (let tm : ℝ × ℝ → ℝ × ℝ := fun ts =>
       γ ts.1 + ts.2 • (-(deriv (fun s => (γ s).2) ts.1), deriv (fun s => (γ s).1) ts.1)
     ∃ (δ M : ℝ) (Upos Uneg : Set (ℝ × ℝ)),
       0 < δ ∧ 0 < M ∧
       IsOpen Upos ∧ IsOpen Uneg ∧ Disjoint Upos Uneg ∧
       IsConnected Upos ∧ IsConnected Uneg ∧
       Upos ∪ Uneg = (Set.range γ)ᶜ ∧
       (∀ t₁ t₂ s₁ s₂, |s₁| < δ → |s₂| < δ →
         tm (t₁, s₁) = tm (t₂, s₂) → (∃ k : ℤ, t₁ = t₂ + k) ∧ s₁ = s₂) ∧
       tm '' (Set.univ ×ˢ Set.Ioo 0 δ) ⊆ Upos ∧
       tm '' (Set.univ ×ˢ Set.Ioo (-δ) 0) ⊆ Uneg ∧
       (∀ t : ℝ, |(γ t).2| ≤ M) ∧
       ((∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Upos) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Uneg) ∨
        (∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Uneg) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Upos))) →
    ∃ (Φ Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ) (R : ℝ),
      0 < R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φinv ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t x, Φinv (t, Φ (t, x)) = x) ∧
      (∀ t x, Φ (t, Φinv (t, x)) = x) ∧
      (∀ t q p, Φ (t, (q + 1, p)) = Φ (t, (q, p)) + (1, 0)) ∧
      (∀ t q p, R ≤ |p| → Φ (t, (q, p)) = (q, p)) ∧
      (fun x => Φ (1, x)) '' Set.range γ = {x : ℝ × ℝ | x.2 = 0}

theorem main : H1 → H2 → H3 → OMA.R_wp_nearby_lagrangian_conjecture_R1.H1 := by
  intro h1 h2 h3 Q L _ _ _ _ _ _ _ _ _ _ _ _ e _ hexact
  obtain ⟨qP⟩ := HeliumNearbyLag1D.exists_circleParam Q
  obtain ⟨ℓP⟩ := HeliumNearbyLag1D.exists_circleParam L
  have hq_inj : ∀ s₁ ∈ Set.Ico (0 : ℝ) 1, ∀ s₂ ∈ Set.Ico (0 : ℝ) 1, qP.toFun s₁ = qP.toFun s₂ → s₁ = s₂ :=
    fun _ hs₁ _ hs₂ heq => qP.injOn hs₁ hs₂ heq
  have hℓ_inj : ∀ s₁ ∈ Set.Ico (0 : ℝ) 1, ∀ s₂ ∈ Set.Ico (0 : ℝ) 1, ℓP.toFun s₁ = ℓP.toFun s₂ → s₁ = s₂ :=
    fun _ hs₁ _ hs₂ heq => ℓP.injOn hs₁ hs₂ heq
  obtain ⟨γ₀, w, hγ₀_sm, hγ₀_cov, hγ₀_per, hγ₀_inj, hγ₀_imm, hγ₀_int⟩ :=
    HeliumNearbyLag1D.Cotangent.lift_exactLagrangian
      qP.smooth qP.periodic qP.surj hq_inj qP.localDeriv_ne_zero
      ℓP.smooth ℓP.periodic ℓP.surj hℓ_inj ℓP.localDeriv_ne_zero
      hexact
  have hw_abs : |w| = 1 := (h1 γ₀ w hγ₀_sm hγ₀_per hγ₀_inj hγ₀_imm hγ₀_int).1
  have hcov_range : HeliumNearbyLag1D.Cotangent.cotCover qP.toFun '' Set.range γ₀ = Set.range e := by
    ext z; constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨ℓP.toFun s, (hγ₀_cov s).symm⟩
    · rintro ⟨x, rfl⟩; obtain ⟨s, rfl⟩ := ℓP.surj x
      exact ⟨γ₀ s, ⟨s, rfl⟩, hγ₀_cov s⟩
  have hex_pos : ∃ γ : ℝ → ℝ × ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ ∧
      (∀ s, γ (s + 1) = γ s + (1, 0)) ∧
      (∀ s₁ s₂ (k : ℤ), γ s₁ = γ s₂ + ((k : ℝ), 0) → ∃ m : ℤ, s₁ = s₂ + m) ∧
      (∀ s, deriv (fun u => (γ u).1) s ≠ 0 ∨ deriv (fun u => (γ u).2) s ≠ 0) ∧
      (∫ s in (0 : ℝ)..1, (γ s).2 * deriv (fun u => (γ u).1) s = 0) ∧
      HeliumNearbyLag1D.Cotangent.cotCover qP.toFun '' Set.range γ = Set.range e := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hw_abs with hw1 | hwm1
    · refine ⟨γ₀, hγ₀_sm, fun s => by simpa [hw1] using hγ₀_per s, hγ₀_inj, hγ₀_imm, hγ₀_int, hcov_range⟩
    · refine ⟨fun s => γ₀ (-s), hγ₀_sm.comp contDiff_neg, ?_, ?_, ?_, ?_, ?_⟩
      · intro s
        have hp := hγ₀_per (-(s + 1))
        rw [show -(s + 1) + 1 = -s by ring, hwm1] at hp
        have h' : γ₀ (-s) = γ₀ (-(s + 1)) + (-1, 0) := by simpa using hp
        ext
        · have := congrArg Prod.fst h'; dsimp at this ⊢; linarith
        · have := congrArg Prod.snd h'; dsimp at this ⊢; linarith
      · intro s₁ s₂ k h
        obtain ⟨m, hm⟩ := hγ₀_inj (-s₁) (-s₂) k h
        exact ⟨-m, by push_cast; linarith⟩
      · intro s
        have hd1 : deriv (fun u => (γ₀ (-u)).1) s = -deriv (fun u => (γ₀ u).1) (-s) := by
          have hs := ((hγ₀_sm.fst.differentiable (by simp) (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).deriv
          rw [show (fun x => (γ₀ x).1) ∘ Neg.neg = fun u => (γ₀ (-u)).1 from rfl] at hs
          simpa using hs
        have hd2 : deriv (fun u => (γ₀ (-u)).2) s = -deriv (fun u => (γ₀ u).2) (-s) := by
          have hs := ((hγ₀_sm.snd.differentiable (by simp) (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).deriv
          rw [show (fun x => (γ₀ x).2) ∘ Neg.neg = fun u => (γ₀ (-u)).2 from rfl] at hs
          simpa using hs
        rw [hd1, hd2]
        rcases hγ₀_imm (-s) with h | h
        · left; exact neg_ne_zero.mpr h
        · right; exact neg_ne_zero.mpr h
      · let f : ℝ → ℝ := fun u => (γ₀ u).2 * deriv (fun v => (γ₀ v).1) u
        have hf_per : Function.Periodic f 1 := fun u => by
          have hp2 : (γ₀ (u + 1)).2 = (γ₀ u).2 := by
            have := congrArg Prod.snd (hγ₀_per u); simpa using this
          have hp1 : deriv (fun v => (γ₀ v).1) (u + 1) = deriv (fun v => (γ₀ v).1) u := by
            have heq : (fun v => (γ₀ (v + 1)).1) = fun v => (γ₀ v).1 + (w : ℝ) :=
              funext fun v => by simpa using congrArg Prod.fst (hγ₀_per v)
            have hc := ((hγ₀_sm.fst.differentiable (by simp) (u + 1)).hasDerivAt.comp u
              ((hasDerivAt_id u).add_const 1)).deriv
            rw [show ((fun x => (γ₀ x).1) ∘ fun x => id x + 1) = fun v => (γ₀ (v + 1)).1 from rfl, heq, mul_one] at hc
            have hr := ((hγ₀_sm.fst.differentiable (by simp) u).hasDerivAt.add_const (w : ℝ)).deriv
            exact hc.symm.trans hr
          dsimp [f]; rw [hp2, hp1]
        have heq_int : (fun s => (γ₀ (-s)).2 * deriv (fun u => (γ₀ (-u)).1) s) = fun s => -f (-s) := by
          funext s
          have hd1 : deriv (fun u => (γ₀ (-u)).1) s = -deriv (fun u => (γ₀ u).1) (-s) := by
            have hs := ((hγ₀_sm.fst.differentiable (by simp) (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).deriv
            rw [show (fun x => (γ₀ x).1) ∘ Neg.neg = fun u => (γ₀ (-u)).1 from rfl] at hs
            simpa using hs
          rw [hd1]; dsimp [f]; ring
        rw [heq_int, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg f,
          neg_zero, neg_eq_zero]
        simpa [f] using (hf_per.intervalIntegral_add_eq (-1) 0).trans (by rw [zero_add]; exact hγ₀_int)
      · have hrange : Set.range (fun s => γ₀ (-s)) = Set.range γ₀ := by
          ext x; constructor
          · rintro ⟨s, rfl⟩; exact ⟨-s, rfl⟩
          · rintro ⟨s, rfl⟩; exact ⟨-s, by simp⟩
        rw [hrange, hcov_range]
  obtain ⟨γ, hγ_sm, hγ_per, hγ_inj, hγ_imm, hγ_int, hγ_cov⟩ := hex_pos
  have hsep := (h1 γ 1 hγ_sm (fun s => by simpa using hγ_per s) hγ_inj hγ_imm hγ_int).2 rfl
  have hsm_iso := h3 γ hγ_sm hγ_per hγ_inj hγ_imm hsep
  obtain ⟨H, Ψ, Ψinv, R, hR, hH_sm, hΨ_sm, hΨinv_sm, hH_per, hH_supp,
      hΨ_0, hleft, hright, hper, _, hHam, hend⟩ := h2 γ hγ_sm hγ_per hγ_int hsm_iso
  refine HeliumNearbyLag1D.Cotangent.hamiltonianIsotopic_of_cover
    qP.smooth qP.periodic qP.surj hq_inj qP.localDeriv_ne_zero
    hγ_cov hR hH_sm hΨ_sm hH_per hH_supp hΨ_0 hper ?_ ?_ hend
  · intro t
    refine ⟨fun x => Ψinv (t, x), hΨinv_sm.comp (contDiff_const.prodMk contDiff_id),
      hleft t, hright t, ?_⟩
    intro q0 p0
    have ha := hper t (Ψinv (t, (q0, p0))).1 (Ψinv (t, (q0, p0))).2
    rw [hright t (q0, p0)] at ha
    have hb := congrArg (fun z => Ψinv (t, z)) ha
    rw [hleft t] at hb
    change Ψinv (t, (q0 + 1, p0)) = Ψinv (t, (q0, p0)) + (1, 0)
    rw [show (q0 + 1, p0) = (q0, p0) + (1, 0) from Prod.ext rfl (add_zero _).symm,
      show Ψinv (t, (q0, p0)) + (1, 0) = ((Ψinv (t, (q0, p0))).1 + 1, (Ψinv (t, (q0, p0))).2) from
        Prod.ext rfl (add_zero _)]
    exact hb.symm
  · intro t _ x w
    exact hHam t x w

end OMA.R_wp_nearby_lagrangian_conjecture_R1_H1_R1
