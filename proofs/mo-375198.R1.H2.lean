import OMAReductions.R_mo_375198_R1

-- Credit: @longvvy
/-!
# Vertical minimal torus from a simple closed geodesic

Given a simple closed geodesic `γ : Circle → S` on `(S, g)`:
1. `Prod.map γ id : Circle × Circle → S × Circle` is a smooth embedding as the product
   of two smooth embeddings.
2. In angle coordinates `(θ, φ)`, the tangent vectors `v = (γ'(θ), 0)` and `w = (0, e_φ)`
   satisfy `⟨v, v⟩ = g(γ'(θ), γ'(θ))`, `⟨w, w⟩ = 1`, `⟨v, w⟩ = 0`, so the area integrand is
   independent of `φ` and equals the speed of `γ`, giving `torusArea g (γ × id) = 2π · L(γ)`.
3. For any smooth variation `F(t, (u, z))` of `γ × id`, the discriminant
   `Δ = ⟨v, v⟩⟨w, w⟩ - ⟨v, w⟩²` is smooth and strictly positive on a compact box
   `[-ε, ε] × [0, 2π] × [0, 2π]`. Differentiating under the integral sign at `t = 0` yields
   `∂_t √Δ = ∂_t √(g(∂_θ F₁, ∂_θ F₁)) + √(g(γ'(θ), γ'(θ))) · ∂_φ ψ(θ, φ)`
   where `ψ(θ, φ) = ⟨∂_t F₂(0, θ, φ), i e^{iφ}⟩_ℝ` is `2π`-periodic in `φ`.
   The first term integrates to `0` over `θ` by the geodesic hypothesis on `γ`, and the
   second term integrates to `0` over `φ` by the fundamental theorem of calculus.
-/

namespace OMA.P_mo_375198_R1_H2

open OMA.S_mo_375198 OMA.R_mo_375198_R1 Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

section Helpers

private lemma contMDiff_fromAngles :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) TorusModel ∞ fromAngles :=
  ((contMDiff_circleExp (m := ∞)).comp (contDiff_fst (n := ∞)).contMDiff).prodMk
    ((contMDiff_circleExp (m := ∞)).comp (contDiff_snd (n := ∞)).contMDiff)

private lemma hasDerivAt_circleExp_coe (θ : ℝ) :
    HasDerivAt (fun x : ℝ => (Circle.exp x : ℂ)) (Complex.I * Complex.exp (θ * Complex.I)) θ := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I θ := by
    have := (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    simpa using this
  have h2 := (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ h1
  have hfun : (fun x : ℝ => (Circle.exp x : ℂ)) =
      Complex.exp ∘ (fun x : ℝ => (x : ℂ) * Complex.I) := by
    funext x; rfl
  have hval : Complex.exp ((θ : ℂ) * Complex.I) * Complex.I =
      Complex.I * Complex.exp ((θ : ℂ) * Complex.I) := mul_comm _ _
  rw [hfun, ← hval]
  exact h2

private lemma hasDerivAt_circleExp_tangent (φ : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.I * Complex.exp (x * Complex.I))
      (-Complex.exp (φ * Complex.I)) φ := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I φ := by
    have := (Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const Complex.I
    simpa using this
  have h2 := ((Complex.hasDerivAt_exp ((φ : ℂ) * Complex.I)).comp φ h1).const_mul Complex.I
  have hval : Complex.I * (Complex.exp ((φ : ℂ) * Complex.I) * Complex.I) =
      -Complex.exp ((φ : ℂ) * Complex.I) := by
    calc Complex.I * (Complex.exp ((φ : ℂ) * Complex.I) * Complex.I)
        = (Complex.I * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by ring
      _ = (-1) * Complex.exp ((φ : ℂ) * Complex.I) := by rw [Complex.I_mul_I]
      _ = -Complex.exp ((φ : ℂ) * Complex.I) := by ring
  rw [← hval]
  exact h2

private lemma contMDiff_circleCoe :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  exact contMDiff_coe_sphere (E := ℂ) (m := ∞) (n := 1)

private lemma mfderiv_circleExp_coe (θ : ℝ) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ 1) =
    Complex.I * Complex.exp (θ * Complex.I) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ :=
    (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp θ) :=
    contMDiff_circleCoe.mdifferentiableAt (by simp)
  have hcomp := DFunLike.congr_fun (mfderiv_comp θ h2 h1) (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) θ 1 =
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp θ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ 1) at hcomp
  rw [← hcomp, mfderiv_eq_fderiv]
  have hd : HasDerivAt (fun x : ℝ => (Circle.exp x : ℂ))
      (Complex.I * Complex.exp (θ * Complex.I)) θ := hasDerivAt_circleExp_coe θ
  change fderiv ℝ (fun x : ℝ => (Circle.exp x : ℂ)) θ 1 = _
  rw [hd.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply]
  exact one_smul ℝ (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))

private lemma norm_circleExp_tangent (θ : ℝ) :
    @inner ℝ ℂ _ (Complex.I * Complex.exp (θ * Complex.I))
      (Complex.I * Complex.exp (θ * Complex.I)) = 1 := by
  rw [real_inner_self_eq_norm_sq]
  have h1 : ‖Complex.I * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_pow]

/-- At any point, the differential of a smooth immersion `Circle → S` is injective. -/
private lemma mfderiv_injective_of_isImmersionAt
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    {γ : Circle → S} {u : Circle}
    (hγ : IsImmersionAt (𝓡 1) (𝓡 2) ∞ γ u) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 2) γ u) := by
  rcases hγ with ⟨F, _, _, h⟩
  let r : S → Circle := h.domChart.symm ∘ Prod.fst ∘ h.equiv.symm ∘ h.codChart
  have hdom_mem : h.domChart ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle :=
    h.domChart_mem_maximalAtlas
  have hcod_mem : h.codChart ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S :=
    h.codChart_mem_maximalAtlas
  have hu : u ∈ h.domChart.source := h.mem_domChart_source
  have hγu : γ u ∈ h.codChart.source := h.mem_codChart_source
  have hwritten := h.writtenInCharts
  have hmem_ext : ∀ x ∈ h.domChart.source, h.domChart x ∈ (h.domChart.extend (𝓡 1)).target := by
    intro x hx
    simp [h.domChart.map_source hx]
  have hrf_eq : ∀ᶠ x in nhds u, r (γ x) = x := by
    filter_upwards [h.domChart.open_source.mem_nhds hu] with x hx
    have hw := hwritten (hmem_ext x hx)
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq] at hw
    have hleft : h.domChart.symm (h.domChart x) = x := h.domChart.left_inv hx
    rw [hleft] at hw
    change h.domChart.symm (h.equiv.symm (h.codChart (γ x))).1 = x
    rw [hw, h.equiv.symm_apply_apply, hleft]
  have hcod_md : MDifferentiableAt (𝓡 2) (𝓡 2) h.codChart (γ u) :=
    ((contMDiffOn_of_mem_maximalAtlas hcod_mem (γ u) hγu).contMDiffAt
      (h.codChart.open_source.mem_nhds hγu)).mdifferentiableAt (by simp)
  have hlin_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (Prod.fst ∘ h.equiv.symm) (h.codChart (γ u)) :=
    ((contDiff_fst (n := ∞)).comp (h.equiv.symm.contDiff (n := ∞))).contMDiff.mdifferentiableAt
      (by simp)
  have hdom_target : (Prod.fst ∘ h.equiv.symm) (h.codChart (γ u)) ∈ h.domChart.target := by
    have hut : h.domChart u ∈ h.domChart.target := h.domChart.map_source hu
    have hw := hwritten (hmem_ext u hu)
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq] at hw
    rw [h.domChart.left_inv hu] at hw
    change (h.equiv.symm (h.codChart (γ u))).1 ∈ h.domChart.target
    rw [hw, h.equiv.symm_apply_apply]
    exact hut
  have hdom_inv_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1)
      h.domChart.symm ((Prod.fst ∘ h.equiv.symm) (h.codChart (γ u))) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hdom_mem _ hdom_target).contMDiffAt
      (h.domChart.open_target.mem_nhds hdom_target)).mdifferentiableAt (by simp)
  have hr_md : MDifferentiableAt (𝓡 2) (𝓡 1) r (γ u) :=
    hdom_inv_md.comp (γ u) (hlin_md.comp (γ u) hcod_md)
  have hγ_md : MDifferentiableAt (𝓡 1) (𝓡 2) γ u := by
    have hγ_eq : ∀ᶠ x in nhds u, γ x = h.codChart.symm (h.equiv (h.domChart x, 0)) := by
      filter_upwards [h.domChart.open_source.mem_nhds hu] with x hx
      have hw := hwritten (hmem_ext x hx)
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, id_eq] at hw
      rw [h.domChart.left_inv hx] at hw
      have hmem : γ x ∈ h.codChart.source := h.source_subset_preimage_source hx
      rw [← hw, h.codChart.left_inv hmem]
    have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) h.domChart u :=
      ((contMDiffOn_of_mem_maximalAtlas hdom_mem u hu).contMDiffAt
        (h.domChart.open_source.mem_nhds hu)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 2)
        (fun z => h.equiv (z, 0)) (h.domChart u) :=
      ((h.equiv.contDiff (n := ∞)).comp
        ((contDiff_id (n := ∞)).prodMk contDiff_const)).contMDiff.mdifferentiableAt (by simp)
    have hγu_t : h.equiv (h.domChart u, 0) ∈ h.codChart.target := by
      have hw := hwritten (hmem_ext u hu)
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, id_eq] at hw
      rw [h.domChart.left_inv hu] at hw
      rw [← hw]
      exact h.codChart.map_source hγu
    have h3 : MDifferentiableAt (𝓡 2) (𝓡 2) h.codChart.symm (h.equiv (h.domChart u, 0)) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hcod_mem _ hγu_t).contMDiffAt
        (h.codChart.open_target.mem_nhds hγu_t)).mdifferentiableAt (by simp)
    exact (h3.comp u (h2.comp u h1)).congr_of_eventuallyEq hγ_eq
  have hcomp : (mfderiv (𝓡 2) (𝓡 1) r (γ u)).comp (mfderiv (𝓡 1) (𝓡 2) γ u) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 1) u) := by
    rw [← mfderiv_comp u hr_md hγ_md]
    have hev : (r ∘ γ) =ᶠ[nhds u] id := hrf_eq
    rw [hev.mfderiv_eq, mfderiv_id]
  intro v w hvw
  have h1 := congrArg (mfderiv (𝓡 2) (𝓡 1) r (γ u)) hvw
  have hv : mfderiv (𝓡 2) (𝓡 1) r (γ u) (mfderiv (𝓡 1) (𝓡 2) γ u v) = v :=
    DFunLike.congr_fun hcomp v
  have hw : mfderiv (𝓡 2) (𝓡 1) r (γ u) (mfderiv (𝓡 1) (𝓡 2) γ u w) = w :=
    DFunLike.congr_fun hcomp w
  rwa [hv, hw] at h1

private lemma curve_speed_sq_pos
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) {γ : Circle → S}
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) (θ : ℝ) :
    let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
    0 < g.inner (γ (Circle.exp θ)) v v := by
  intro v
  have hne : v ≠ 0 := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ :=
      (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 1) (𝓡 2) γ (Circle.exp θ) :=
      hγ.contMDiff.mdifferentiableAt (by simp)
    have hv_eq : v = mfderiv (𝓡 1) (𝓡 2) γ (Circle.exp θ)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ 1) :=
      DFunLike.congr_fun (mfderiv_comp θ h2 h1) 1
    have hce_ne : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ 1 ≠ 0 := by
      intro h0
      have hmap := mfderiv_circleExp_coe θ
      rw [h0, map_zero] at hmap
      have hnorm : ‖Complex.I * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
      have h0' : Complex.I * Complex.exp ((θ : ℂ) * Complex.I) = 0 := hmap.symm
      rw [h0', norm_zero] at hnorm
      exact zero_ne_one hnorm
    intro hv0
    rw [hv_eq] at hv0
    have himm_at : IsImmersionAt (𝓡 1) (𝓡 2) ∞ γ (Circle.exp θ) := by
      rcases hγ.isImmersion with ⟨F, nF, sF, hFimm⟩
      exact ⟨F, nF, sF, hFimm (Circle.exp θ)⟩
    have hinj := mfderiv_injective_of_isImmersionAt himm_at
    exact hce_ne (hinj (by simpa using hv0))
  exact g.pos (γ (Circle.exp θ)) v hne

/-- Pullback of a smooth Riemannian metric along a smooth map from a normed space is smooth. -/
private lemma contDiff_metric_pullback
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → S} (hp : ContMDiff 𝓘(ℝ, E) (𝓡 2) ∞ p) (e₁ e₂ : E) :
    ContDiff ℝ ∞ (fun x : E =>
      g.inner (p x)
        (mfderiv 𝓘(ℝ, E) (𝓡 2) p x e₁)
        (mfderiv 𝓘(ℝ, E) (𝓡 2) p x e₂)) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  rw [← contMDiffAt_iff_contDiffAt]
  let G : E → Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ := fun x =>
    (trivializationAt (Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ)
      (fun y : S => TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ) (p x₀)
      ⟨p x, g.inner (p x)⟩).2
  let L : E → E →L[ℝ] Coordinates :=
    inTangentCoordinates 𝓘(ℝ, E) (𝓡 2) id p (mfderiv 𝓘(ℝ, E) (𝓡 2) p) x₀
  have hg_sec : ContMDiffAt (𝓡 2) 𝓘(ℝ, Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) ∞
      (fun y => (trivializationAt (Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ)
        (fun z : S => TangentSpace (𝓡 2) z →L[ℝ] TangentSpace (𝓡 2) z →L[ℝ] ℝ) (p x₀)
        ⟨y, g.inner y⟩).2) (p x₀) := by
    have := g.contMDiff (p x₀)
    rwa [contMDiffAt_section] at this
  have hg_comp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) ∞ G x₀ :=
    hg_sec.comp x₀ (hp x₀)
  have hD : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] Coordinates) ∞ L x₀ :=
    ContMDiffAt.mfderiv_const (hp x₀) (by simp)
  have hv₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Coordinates) ∞ (fun x => L x e₁) x₀ :=
    hD.clm_apply contMDiffAt_const
  have hv₂ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Coordinates) ∞ (fun x => L x e₂) x₀ :=
    hD.clm_apply contMDiffAt_const
  have hcomb : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => G x (L x e₁) (L x e₂)) x₀ :=
    (hg_comp.clm_apply hv₁).clm_apply hv₂
  refine hcomb.congr_of_eventuallyEq ?_
  have hp_mem : ∀ᶠ x in nhds x₀, p x ∈ (chartAt Coordinates (p x₀)).source :=
    (hp.continuous.continuousAt).preimage_mem_nhds
      ((chartAt Coordinates (p x₀)).open_source.mem_nhds (mem_chart_source _ (p x₀)))
  filter_upwards [hp_mem] with x hx
  have hx' : p x ∈ (trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S)) (p x₀)).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hx
  have hx'' : p x ∈ (trivializationAt (Coordinates →L[ℝ] ℝ)
      (fun y : S => TangentSpace (𝓡 2) y →L[ℝ] ℝ) (p x₀)).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hx', Set.mem_univ _⟩
  have htriv : p x ∈ (trivializationAt ℝ (Bundle.Trivial S ℝ) (p x₀)).baseSet := Set.mem_univ _
  have hsymm : ∀ u : TangentSpace (𝓡 2) (p x),
      (trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S)) (p x₀)).symmL ℝ (p x)
        ((trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S)) (p x₀)).continuousLinearMapAt ℝ
          (p x) u) = u :=
    fun u => (trivializationAt Coordinates (TangentSpace (𝓡 2) (M := S)) (p x₀)).symmL_continuousLinearMapAt hx' u
  have hT : ∀ r : ℝ,
      (trivializationAt ℝ (Bundle.Trivial S ℝ) (p x₀)).continuousLinearMapAt ℝ (p x) r = r :=
    fun r => Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (trivializationAt ℝ (Bundle.Trivial S ℝ) (p x₀)) htriv r
  have hE : ∀ e : E,
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := E)) x₀).symmL ℝ x e = e := by
    intro e
    rw [TangentBundle.symmL_model_space]
    rfl
  dsimp only [G, L]
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    inTangentCoordinates, ContinuousLinearMap.comp_apply, id_eq, hsymm, hE]
  have hR : (trivializationAt (Coordinates →L[ℝ] ℝ)
      (fun y : S => TangentSpace (𝓡 2) y →L[ℝ] ℝ) (p x₀)).continuousLinearMapAt ℝ (p x)
      (g.inner (p x) (mfderiv 𝓘(ℝ, E) (𝓡 2) p x e₁)) =
      ((trivializationAt (Coordinates →L[ℝ] ℝ)
        (fun y : S => TangentSpace (𝓡 2) y →L[ℝ] ℝ) (p x₀))
        ⟨p x, g.inner (p x) (mfderiv 𝓘(ℝ, E) (𝓡 2) p x e₁)⟩).2 :=
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx'' _
  rw [hR]
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, hsymm]
  exact (hT _).symm

/-- Differentiate under a set integral over a compact set of finite measure
for a function that is `C^1` on an open neighborhood of `{0} × s`. -/
private lemma hasDerivAt_setIntegral_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {s : Set E} (hs : IsCompact s)
    {f : ℝ × E → ℝ} {U : Set (ℝ × E)} (hU_open : IsOpen U)
    (hf : ∀ p ∈ U, ContDiffAt ℝ 1 f p)
    (hsub0 : ({0} : Set ℝ) ×ˢ s ⊆ U) :
    HasDerivAt (fun t => ∫ a in s, f (t, a) ∂μ)
      (∫ a in s, fderiv ℝ f (0, a) (1, 0) ∂μ) 0 := by
  have hμ : μ s < ⊤ := hs.measure_lt_top
  obtain ⟨u, v, hu_open, hv_open, hu0, hvs, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hs hU_open hsub0
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hu_open 0 (hu0 rfl)
  let δ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hK_sub : Icc (-δ) δ ×ˢ s ⊆ U := by
    intro ⟨t, a⟩ ⟨ht, ha⟩
    apply huv
    refine ⟨hε_sub ?_, hvs ha⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    dsimp only [δ] at ht
    constructor <;> linarith [ht.1, ht.2, hε_pos]
  have hK_compact : IsCompact (Icc (-δ) δ ×ˢ s) := isCompact_Icc.prod hs
  let df : ℝ × E → ℝ := fun p => fderiv ℝ f p (1, 0)
  have hf_cont_U : ContinuousOn f U :=
    fun p hp => (hf p hp).continuousAt.continuousWithinAt
  have hdf_cont_U : ContinuousOn df U := by
    intro p hp
    have hfd := (hf p hp).fderiv_right (m := 0) (by norm_num)
    exact (hfd.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hdf_cont_K : ContinuousOn df (Icc (-δ) δ ×ˢ s) := hdf_cont_U.mono hK_sub
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hdf_cont_K
  let ball_s : Set ℝ := Metric.ball 0 δ
  have hball_nhds : ball_s ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 hδ_pos
  have hball_sub_Icc : ball_s ⊆ Icc (-δ) δ := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict s)
    (F := fun t a => f (t, a)) (F' := fun t a => df (t, a))
    (bound := fun _ => M) hball_nhds
  refine (hres ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hball_nhds] with t ht
    have hct : ContinuousOn (fun a => f (t, a)) s :=
      (hf_cont_U.mono hK_sub).comp (continuousOn_const.prodMk continuousOn_id)
        (fun a ha => ⟨hball_sub_Icc ht, ha⟩)
    exact hct.aestronglyMeasurable hs.measurableSet
  · have hc0 : ContinuousOn (fun a => f (0, a)) s :=
      (hf_cont_U.mono hK_sub).comp (continuousOn_const.prodMk continuousOn_id)
        (fun a ha => ⟨⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩, ha⟩)
    exact hc0.integrableOn_compact hs
  · have hc' : ContinuousOn (fun a => df (0, a)) s :=
      hdf_cont_K.comp (continuousOn_const.prodMk continuousOn_id)
        (fun a ha => ⟨⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩, ha⟩)
    exact hc'.aestronglyMeasurable hs.measurableSet
  · filter_upwards [ae_restrict_mem hs.measurableSet] with a ha t ht
    exact hM (t, a) ⟨hball_sub_Icc ht, ha⟩
  · exact integrableOn_const (hs := hμ.ne)
  · filter_upwards [ae_restrict_mem hs.measurableSet] with a ha t ht
    have hmemU : (t, a) ∈ U := hK_sub ⟨hball_sub_Icc ht, ha⟩
    have hfd : HasFDerivAt f (fderiv ℝ f (t, a)) (t, a) :=
      ((hf (t, a) hmemU).differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun r : ℝ => (r, a)) (1, (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t a)
    exact hfd.comp_hasDerivAt t hline

/-- A smooth map `ℝ × (ℝ × ℝ) → M` whose slice at `t = 0` is independent of a coordinate `e`
has vanishing directional derivative along `e` at `t = 0`. -/
private lemma mfderiv_eq_zero_of_const_along
    {M : Type*} [TopologicalSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 2) ∞ M]
    {f : ℝ × (ℝ × ℝ) → M} (hf : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) ∞ f)
    {p₀ : ℝ × (ℝ × ℝ)} {e : ℝ × (ℝ × ℝ)}
    (hconst : ∀ s : ℝ, f (p₀ + s • e) = f p₀) :
    mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) f p₀ e = 0 := by
  let line : ℝ → ℝ × (ℝ × ℝ) := fun s => p₀ + s • e
  have hline_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) line 0 :=
    (contDiff_const.add ((contDiff_id (n := ∞)).smul contDiff_const)).contMDiff.mdifferentiableAt
      (by simp)
  have hf_md : MDifferentiableAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) f (line 0) :=
    hf.mdifferentiableAt (by simp)
  have hline_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) line 0 1 = e := by
    rw [mfderiv_eq_fderiv]
    have hd : HasDerivAt line e 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p₀
      simpa [line] using this
    rw [hd.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply ℝ e 1 ▸ one_smul ℝ e
  have hcomp := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hf_md hline_md) (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (f ∘ line) 0 1 =
    mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) f (line 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) line 0 1) at hcomp
  have hline0 : line 0 = p₀ := by simp [line]
  rw [hline_d] at hcomp
  have hconst_fn : f ∘ line = fun _ => f p₀ := funext hconst
  rw [hconst_fn, mfderiv_const] at hcomp
  simp only [zero_apply] at hcomp
  rw [← hline0]
  exact hcomp.symm

/-- Nonnegative differentiable function vanishing at `x` has zero directional derivative at `x`. -/
private lemma fderiv_eq_zero_of_nonneg_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {v : E}
    (hf : DifferentiableAt ℝ f x)
    (hnonneg : ∀ y, 0 ≤ f y) (hzero : f x = 0) :
    fderiv ℝ f x v = 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa using this
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hfx.comp_hasDerivAt (0 : ℝ) hline
  have hmin : IsLocalMin (fun t : ℝ => f (x + t • v)) 0 :=
    Filter.Eventually.of_forall (fun t => by simp [hzero, hnonneg])
  exact hmin.hasDerivAt_eq_zero hd

private lemma productInner_left
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle) (v : TangentSpace (𝓡 2) p.1) :
    productInner g p ((v, (0 : TangentSpace (𝓡 1) p.2)) : TangentSpace SurfaceCircleModel p)
      ((v, (0 : TangentSpace (𝓡 1) p.2)) : TangentSpace SurfaceCircleModel p) =
      g.inner p.1 v v := by
  dsimp only [productInner]
  have hz : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2) 0 = 0 := map_zero _
  exact congrArg (g.inner p.1 v v + ·) (by rw [hz]; exact inner_zero_left 0) |>.trans (add_zero _)

private lemma productInner_right
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle) (w : TangentSpace (𝓡 1) p.2) :
    productInner g p (((0 : TangentSpace (𝓡 2) p.1), w) : TangentSpace SurfaceCircleModel p)
      (((0 : TangentSpace (𝓡 2) p.1), w) : TangentSpace SurfaceCircleModel p) =
      @inner ℝ ℂ _ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 w)
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 w) := by
  dsimp only [productInner]
  have hg0 : g.inner p.1 (0 : TangentSpace (𝓡 2) p.1) (0 : TangentSpace (𝓡 2) p.1) = 0 :=
    map_zero _
  exact congrArg (· + _) hg0 |>.trans (zero_add _)

private lemma productInner_cross
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle)
    (v : TangentSpace (𝓡 2) p.1) (w : TangentSpace (𝓡 1) p.2) :
    productInner g p ((v, (0 : TangentSpace (𝓡 1) p.2)) : TangentSpace SurfaceCircleModel p)
      (((0 : TangentSpace (𝓡 2) p.1), w) : TangentSpace SurfaceCircleModel p) = 0 := by
  dsimp only [productInner]
  have hg0 : g.inner p.1 v (0 : TangentSpace (𝓡 2) p.1) = 0 := map_zero _
  have hc0 : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2) 0 = 0 := map_zero _
  exact congrArg₂ (· + ·) hg0 (by rw [hc0]; exact inner_zero_left _) |>.trans (add_zero 0)

/-- Area formula for the vertical torus `Prod.map γ id`. -/
lemma torusArea_prodMap_id
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) {γ : Circle → S}
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) :
    torusArea g (Prod.map γ id) = 2 * Real.pi *
      ∫ θ in Icc 0 (2 * Real.pi),
        let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
        Real.sqrt (g.inner (γ (Circle.exp θ)) v v) := by
  let speed : ℝ → ℝ := fun θ =>
    let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
    Real.sqrt (g.inner (γ (Circle.exp θ)) v v)
  have hspeed_cont : Continuous speed := by
    have hγexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ ∘ Circle.exp) :=
      hγ.contMDiff.comp (contMDiff_circleExp (m := ∞))
    exact (contDiff_metric_pullback g hγexp 1 1).continuous.sqrt
  have hEq : ∀ a : ℝ × ℝ,
      (let p := Prod.map γ id (fromAngles a)
       let D := mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (Prod.map γ id ∘ fromAngles) a
       let v := D (1, 0)
       let w := D (0, 1)
       Real.sqrt (productInner g p v v * productInner g p w w - productInner g p v w ^ 2)) =
      speed a.1 := by
    intro ⟨θ, φ⟩
    have hcomp_eq : Prod.map γ (id : Circle → Circle) ∘ fromAngles =
        Prod.map (γ ∘ Circle.exp) Circle.exp := rfl
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => γ (Circle.exp q.1)) (θ, φ) :=
      ((hγ.contMDiff.comp (contMDiff_circleExp (m := ∞))).comp
        (contDiff_fst (n := ∞)).contMDiff).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun q : ℝ × ℝ => Circle.exp q.2) (θ, φ) :=
      ((contMDiff_circleExp (m := ∞)).comp (contDiff_snd (n := ∞)).contMDiff).mdifferentiableAt
        (by simp)
    have hprod : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel
        (Prod.map γ (id : Circle → Circle) ∘ fromAngles) (θ, φ) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => γ (Circle.exp q.1)) (θ, φ)).prod
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun q : ℝ × ℝ => Circle.exp q.2) (θ, φ)) :=
      mfderiv_prodMk h1 h2
    have h1_d : ∀ u : ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => γ (Circle.exp q.1)) (θ, φ) u =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ u.1 := by
      intro u
      have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst (θ, φ) :=
        (contDiff_fst (n := ∞)).contMDiff.mdifferentiableAt (by simp)
      have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ :=
        (hγ.contMDiff.comp (contMDiff_circleExp (m := ∞))).mdifferentiableAt (by simp)
      have hc := DFunLike.congr_fun (mfderiv_comp (θ, φ) hg hf) u
      change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ((γ ∘ Circle.exp) ∘ Prod.fst) (θ, φ) u =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.fst (θ, φ) u) at hc
      have hfd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) (θ, φ) u = u.1 := by
        rw [mfderiv_eq_fderiv, (hasFDerivAt_fst (𝕜 := ℝ)).fderiv]; rfl
      rw [hfd] at hc
      exact hc
    have h2_d : ∀ u : ℝ × ℝ,
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun q : ℝ × ℝ => Circle.exp q.2) (θ, φ) u =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp φ u.2 := by
      intro u
      have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd (θ, φ) :=
        (contDiff_snd (n := ∞)).contMDiff.mdifferentiableAt (by simp)
      have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp φ :=
        (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
      have hc := DFunLike.congr_fun (mfderiv_comp (θ, φ) hg hf) u
      change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (Circle.exp ∘ Prod.snd) (θ, φ) u =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp φ
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd (θ, φ) u) at hc
      have hfd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℝ × ℝ → ℝ) (θ, φ) u = u.2 := by
        rw [mfderiv_eq_fderiv, (hasFDerivAt_snd (𝕜 := ℝ)).fderiv]; rfl
      rw [hfd] at hc
      exact hc
    dsimp only [speed]
    have hv_eq : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel
        (Prod.map γ (id : Circle → Circle) ∘ fromAngles) (θ, φ) (1, 0) =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1, 0) := by
      rw [hprod]
      change (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => γ (Circle.exp q.1)) (θ, φ) (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun q : ℝ × ℝ => Circle.exp q.2) (θ, φ) (1, 0)) = _
      rw [h1_d, h2_d]
      exact Prod.ext rfl (map_zero _)
    have hw_eq : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel
        (Prod.map γ (id : Circle → Circle) ∘ fromAngles) (θ, φ) (0, 1) =
        (0, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp φ 1) := by
      rw [hprod]
      change (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => γ (Circle.exp q.1)) (θ, φ) (0, 1),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun q : ℝ × ℝ => Circle.exp q.2) (θ, φ) (0, 1)) = _
      rw [h1_d, h2_d]
      exact Prod.ext (map_zero _) rfl
    let pt : S × Circle := (γ (Circle.exp θ), Circle.exp φ)
    let vt : TangentSpace (𝓡 2) pt.1 := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
    let wt : TangentSpace (𝓡 1) pt.2 := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp φ 1
    have hv_eq' : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel
        (Prod.map γ (id : Circle → Circle) ∘ fromAngles) (θ, φ) (1, 0) =
        ((vt, (0 : TangentSpace (𝓡 1) pt.2)) : TangentSpace SurfaceCircleModel pt) := hv_eq
    have hw_eq' : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel
        (Prod.map γ (id : Circle → Circle) ∘ fromAngles) (θ, φ) (0, 1) =
        (((0 : TangentSpace (𝓡 2) pt.1), wt) : TangentSpace SurfaceCircleModel pt) := hw_eq
    change Real.sqrt (productInner g pt _ _ * productInner g pt _ _ -
        productInner g pt _ _ ^ 2) = _
    rw [hv_eq', hw_eq', productInner_left g pt vt, productInner_right g pt wt,
      productInner_cross g pt vt wt]
    have hwt : @inner ℝ ℂ _ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) pt.2 wt)
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) pt.2 wt) = 1 := by
      dsimp only [pt, wt]
      rw [mfderiv_circleExp_coe φ, norm_circleExp_tangent φ]
    rw [hwt]
    ring_nf
    rfl
  unfold torusArea
  simp_rw [hEq]
  have hint : IntegrableOn (fun a : ℝ × ℝ => speed a.1)
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hspeed_cont.comp continuous_fst).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [integral_const_mul]

/-- Smooth variation of `Prod.map γ id` has zero first variation of `torusArea`. -/
lemma hasDerivAt_torusArea_zero
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) {γ : Circle → S}
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    (hγCrit : ∀ Γ : ℝ × Circle → S,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ Γ →
      (∀ u, Γ (0, u) = γ u) →
      HasDerivAt
        (fun t => ∫ θ in Icc 0 (2 * Real.pi),
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (t, u)) ∘ Circle.exp) θ 1
          Real.sqrt (g.inner (Γ (t, Circle.exp θ)) v v)) 0 0)
    (F : ℝ × (Circle × Circle) → S × Circle)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod TorusModel) SurfaceCircleModel ∞ F)
    (hF0 : ∀ x, F (0, x) = Prod.map γ id x) :
    HasDerivAt (fun t => torusArea g (fun x => F (t, x))) 0 0 := by
  let S₁ : Set ℝ := Icc 0 (2 * Real.pi)
  let S₀ : Set (ℝ × ℝ) := S₁ ×ˢ S₁
  have hS₁_compact : IsCompact S₁ := isCompact_Icc
  have hS₀_compact : IsCompact S₀ := hS₁_compact.prod hS₁_compact
  -- Lift F to angle coordinates ℝ × (ℝ × ℝ)
  let F₁ : ℝ × (ℝ × ℝ) → S := fun p => (F (p.1, fromAngles p.2)).1
  let F₂ : ℝ × (ℝ × ℝ) → Circle := fun p => (F (p.1, fromAngles p.2)).2
  let z : ℝ × (ℝ × ℝ) → ℂ := fun p => (F₂ p : ℂ)
  have hlift_md : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓘(ℝ, ℝ).prod TorusModel) ∞
      (fun p : ℝ × (ℝ × ℝ) => (p.1, fromAngles p.2)) :=
    (contDiff_fst (n := ∞)).contMDiff.prodMk (contMDiff_fromAngles.comp (contDiff_snd (n := ∞)).contMDiff)
  have hF₁_md : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) ∞ F₁ :=
    contMDiff_fst.comp (hF.comp hlift_md)
  have hF₂_md : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 1) ∞ F₂ :=
    contMDiff_snd.comp (hF.comp hlift_md)
  have hz_smooth : ContDiff ℝ ∞ z := by
    have hmd : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℂ) ∞ z :=
      contMDiff_circleCoe.comp hF₂_md
    exact contMDiff_iff_contDiff.mp hmd
  let et : ℝ × (ℝ × ℝ) := (1, (0, 0))
  let eθ : ℝ × (ℝ × ℝ) := (0, (1, 0))
  let eφ : ℝ × (ℝ × ℝ) := (0, (0, 1))
  -- Metric components in angle coordinates
  let a : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    g.inner (F₁ p) (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p eθ)
      (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p eθ)
  let b : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    g.inner (F₁ p) (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p eφ)
      (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p eφ)
  let c : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    g.inner (F₁ p) (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p eθ)
      (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ p eφ)
  let dzθ : ℝ × (ℝ × ℝ) → ℂ := fun p => fderiv ℝ z p eθ
  let dzφ : ℝ × (ℝ × ℝ) → ℂ := fun p => fderiv ℝ z p eφ
  let u₁ : ℝ × (ℝ × ℝ) → ℝ := fun p => a p + @inner ℝ ℂ _ (dzθ p) (dzθ p)
  let u₂ : ℝ × (ℝ × ℝ) → ℝ := fun p => b p + @inner ℝ ℂ _ (dzφ p) (dzφ p)
  let u₁₂ : ℝ × (ℝ × ℝ) → ℝ := fun p => c p + @inner ℝ ℂ _ (dzθ p) (dzφ p)
  let Δ : ℝ × (ℝ × ℝ) → ℝ := fun p => u₁ p * u₂ p - (u₁₂ p) ^ 2
  have ha_smooth : ContDiff ℝ ∞ a := contDiff_metric_pullback g hF₁_md eθ eθ
  have hb_smooth : ContDiff ℝ ∞ b := contDiff_metric_pullback g hF₁_md eφ eφ
  have hc_smooth : ContDiff ℝ ∞ c := contDiff_metric_pullback g hF₁_md eθ eφ
  have hdzθ_smooth : ContDiff ℝ ∞ dzθ :=
    (hz_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdzφ_smooth : ContDiff ℝ ∞ dzφ :=
    (hz_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hu₁_smooth : ContDiff ℝ ∞ u₁ := ha_smooth.add (hdzθ_smooth.inner ℝ hdzθ_smooth)
  have hu₂_smooth : ContDiff ℝ ∞ u₂ := hb_smooth.add (hdzφ_smooth.inner ℝ hdzφ_smooth)
  have hu₁₂_smooth : ContDiff ℝ ∞ u₁₂ := hc_smooth.add (hdzθ_smooth.inner ℝ hdzφ_smooth)
  have hΔ_smooth : ContDiff ℝ ∞ Δ := (hu₁_smooth.mul hu₂_smooth).sub (hu₁₂_smooth.pow 2)
  -- Helper: relate slice mfderiv to full mfderiv on ℝ × (ℝ × ℝ)
  have hslice_F₁ : ∀ (t : ℝ) (α : ℝ × ℝ) (v : ℝ × ℝ),
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((fun x => F (t, x)) ∘ fromAngles) α v).1 =
      mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ (t, α) (0, v) := by
    intro t α v
    have hi : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) (fun q => (t, q)) α :=
      (contDiff_const.prodMk (contDiff_id (n := ∞))).contMDiff.mdifferentiableAt (by simp)
    have hF1_d : MDifferentiableAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ (t, α) :=
      hF₁_md.mdifferentiableAt (by simp)
    have hcomp1 := DFunLike.congr_fun (mfderiv_comp α hF1_d hi) v
    change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (F₁ ∘ fun q => (t, q)) α v =
      mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ (t, α)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) (fun q => (t, q)) α v) at hcomp1
    have hi_d : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) (fun q => (t, q)) α v = (0, v) := by
      rw [mfderiv_eq_fderiv]
      have hfd : HasFDerivAt (fun q : ℝ × ℝ => (t, q))
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) α :=
        (hasFDerivAt_const t α).prodMk (hasFDerivAt_id α)
      rw [hfd.fderiv]
      rfl
    rw [hi_d] at hcomp1
    have hfst : MDifferentiableAt SurfaceCircleModel (𝓡 2) Prod.fst (F (t, fromAngles α)) :=
      mdifferentiableAt_fst
    have hslice : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel
        ((fun x => F (t, x)) ∘ fromAngles) α :=
      (hF.comp (contMDiff_const.prodMk contMDiff_fromAngles)).mdifferentiableAt (by simp)
    have hcomp2 := DFunLike.congr_fun (mfderiv_comp α hfst hslice) v
    change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Prod.fst ∘ ((fun x => F (t, x)) ∘ fromAngles)) α v =
      mfderiv SurfaceCircleModel (𝓡 2) (Prod.fst : S × Circle → S) (F (t, fromAngles α))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((fun x => F (t, x)) ∘ fromAngles) α v) at hcomp2
    have hfst_d : mfderiv SurfaceCircleModel (𝓡 2) (Prod.fst : S × Circle → S)
        (F (t, fromAngles α)) = ContinuousLinearMap.fst ℝ Coordinates (EuclideanSpace ℝ (Fin 1)) :=
      mfderiv_fst
    rw [hfst_d] at hcomp2
    exact hcomp2.symm.trans hcomp1
  have hslice_z : ∀ (t : ℝ) (α : ℝ × ℝ) (v : ℝ × ℝ),
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (F (t, fromAngles α)).2
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((fun x => F (t, x)) ∘ fromAngles) α v).2 =
      fderiv ℝ z (t, α) (0, v) := by
    intro t α v
    have hslice : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel
        ((fun x => F (t, x)) ∘ fromAngles) α :=
      (hF.comp (contMDiff_const.prodMk contMDiff_fromAngles)).mdifferentiableAt (by simp)
    have hsnd : MDifferentiableAt SurfaceCircleModel (𝓡 1) (Prod.snd : S × Circle → Circle)
        (F (t, fromAngles α)) := mdifferentiableAt_snd
    have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (F (t, fromAngles α)).2 :=
      contMDiff_circleCoe.mdifferentiableAt (by simp)
    have hcomp1 := DFunLike.congr_fun (mfderiv_comp α (hcoe.comp _ hsnd) hslice) v
    have hcomp2 := DFunLike.congr_fun (mfderiv_comp (F (t, fromAngles α)) hcoe hsnd)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((fun x => F (t, x)) ∘ fromAngles) α v)
    simp only [ContinuousLinearMap.comp_apply] at hcomp1 hcomp2
    have hsnd_d : mfderiv SurfaceCircleModel (𝓡 1) (Prod.snd : S × Circle → Circle)
        (F (t, fromAngles α)) = ContinuousLinearMap.snd ℝ Coordinates (EuclideanSpace ℝ (Fin 1)) :=
      mfderiv_snd
    rw [hsnd_d] at hcomp2
    refine (hcomp2.symm.trans hcomp1.symm).trans ?_
    rw [mfderiv_eq_fderiv]
    have hline : HasFDerivAt (fun q : ℝ × ℝ => (t, q)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) α :=
      (hasFDerivAt_const t α).prodMk (hasFDerivAt_id α)
    have hzd : HasFDerivAt z (fderiv ℝ z (t, α)) (t, α) :=
      (hz_smooth.differentiable (by simp) (t, α)).hasFDerivAt
    have hc := (hzd.comp α hline).fderiv
    change fderiv ℝ (z ∘ fun q => (t, q)) α v = fderiv ℝ z (t, α) (0, v)
    rw [hc]
    rfl
  -- Identify torusArea integrand with √Δ
  have harea_eq : ∀ t : ℝ, torusArea g (fun x => F (t, x)) =
      ∫ α in S₀, Real.sqrt (Δ (t, α)) := by
    intro t
    unfold torusArea
    congr 1
    ext α
    have hv1 := hslice_F₁ t α (1, 0)
    have hw1 := hslice_F₁ t α (0, 1)
    have hv2 := hslice_z t α (1, 0)
    have hw2 := hslice_z t α (0, 1)
    dsimp only [productInner, Δ, u₁, u₂, u₁₂, a, b, c, dzθ, dzφ, eθ, eφ, F₁]
    rw [hv1, hw1, hv2, hw2]
  -- Initial values at t = 0
  have hF₁_zero : ∀ θ φ : ℝ, F₁ (0, (θ, φ)) = γ (Circle.exp θ) := by
    intro θ φ
    simp [F₁, hF0, fromAngles]
  have hz_zero : ∀ θ φ : ℝ, z (0, (θ, φ)) = (Circle.exp φ : ℂ) := by
    intro θ φ
    simp [z, F₂, hF0, fromAngles]
  have hF₁_eθ_zero : ∀ θ φ : ℝ,
      mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ ((0 : ℝ), (θ, φ)) eθ =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1 := by
    intro θ φ
    let ι : ℝ → ℝ × (ℝ × ℝ) := fun r => (0, (r, φ))
    have hι_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ι θ :=
      (contDiff_const.prodMk ((contDiff_id (n := ∞)).prodMk contDiff_const)).contMDiff.mdifferentiableAt
        (by simp)
    have hF₁_d : MDifferentiableAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ (ι θ) :=
      hF₁_md.mdifferentiableAt (by simp)
    have hι_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ι θ 1 = eθ := by
      rw [mfderiv_eq_fderiv]
      have hd : HasDerivAt ι eθ θ :=
        (hasDerivAt_const θ (0 : ℝ)).prodMk ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ φ))
      rw [hd.hasFDerivAt.fderiv]
      exact ContinuousLinearMap.toSpanSingleton_apply ℝ eθ 1 ▸ one_smul ℝ eθ
    have hcomp := DFunLike.congr_fun (mfderiv_comp θ hF₁_d hι_md) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (F₁ ∘ ι) θ 1 =
      mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ (ι θ)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ι θ 1) at hcomp
    rw [hι_d] at hcomp
    have hfeq : F₁ ∘ ι = γ ∘ Circle.exp := funext (fun r => hF₁_zero r φ)
    rw [hfeq] at hcomp
    exact hcomp.symm
  have hF₁_eφ_zero : ∀ θ φ : ℝ,
      mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ ((0 : ℝ), (θ, φ)) eφ = 0 := by
    intro θ φ
    apply mfderiv_eq_zero_of_const_along hF₁_md
    intro s
    have : ((0 : ℝ), (θ, φ)) + s • eφ = ((0 : ℝ), (θ, φ + s)) := by
      simp [eφ]
    rw [this, hF₁_zero, hF₁_zero]
  have ha_zero : ∀ θ φ : ℝ,
      a ((0 : ℝ), (θ, φ)) =
        g.inner (γ (Circle.exp θ))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1) := by
    intro θ φ
    change g.inner (F₁ ((0 : ℝ), (θ, φ)))
      (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ ((0 : ℝ), (θ, φ)) eθ)
      (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ ((0 : ℝ), (θ, φ)) eθ) = _
    rw [hF₁_eθ_zero θ φ, hF₁_zero θ φ]
  have ha_pos : ∀ θ φ : ℝ, 0 < a ((0 : ℝ), (θ, φ)) := by
    intro θ φ
    rw [ha_zero θ φ]
    exact curve_speed_sq_pos g hγ θ
  have hb_zero : ∀ θ φ : ℝ, b ((0 : ℝ), (θ, φ)) = 0 := by
    intro θ φ
    change g.inner (F₁ ((0 : ℝ), (θ, φ)))
      (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ ((0 : ℝ), (θ, φ)) eφ)
      (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ ((0 : ℝ), (θ, φ)) eφ) = 0
    rw [hF₁_eφ_zero θ φ, map_zero]
  have hc_zero : ∀ θ φ : ℝ, c ((0 : ℝ), (θ, φ)) = 0 := by
    intro θ φ
    change g.inner (F₁ ((0 : ℝ), (θ, φ)))
      (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ ((0 : ℝ), (θ, φ)) eθ)
      (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ ((0 : ℝ), (θ, φ)) eφ) = 0
    rw [hF₁_eφ_zero θ φ, map_zero]
  have hdzθ_zero : ∀ θ φ : ℝ, dzθ ((0 : ℝ), (θ, φ)) = 0 := by
    intro θ φ
    dsimp only [dzθ]
    have hline : HasDerivAt (fun s : ℝ => ((0 : ℝ), (θ + s, φ))) eθ (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        (((hasDerivAt_id (0 : ℝ)).const_add θ).prodMk (hasDerivAt_const (0 : ℝ) φ))
    have hzd : HasFDerivAt z (fderiv ℝ z ((0 : ℝ), (θ, φ))) ((0 : ℝ), (θ + 0, φ)) := by
      simpa using (hz_smooth.differentiable (by simp) ((0 : ℝ), (θ, φ))).hasFDerivAt
    have hd : HasDerivAt (z ∘ fun s : ℝ => ((0 : ℝ), (θ + s, φ)))
        (fderiv ℝ z ((0 : ℝ), (θ, φ)) eθ) (0 : ℝ) :=
      hzd.comp_hasDerivAt (0 : ℝ) hline
    have hconst : (z ∘ fun s : ℝ => ((0 : ℝ), (θ + s, φ))) = fun _ => (Circle.exp φ : ℂ) :=
      funext (fun s => hz_zero (θ + s) φ)
    rw [hconst] at hd
    exact hd.unique (hasDerivAt_const (0 : ℝ) _)
  have hdzφ_zero : ∀ θ φ : ℝ, dzφ ((0 : ℝ), (θ, φ)) = Complex.I * Complex.exp (φ * Complex.I) := by
    intro θ φ
    dsimp only [dzφ]
    have hline : HasDerivAt (fun s : ℝ => ((0 : ℝ), (θ, s))) eφ φ :=
      (hasDerivAt_const φ (0 : ℝ)).prodMk ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ))
    have hzd : HasFDerivAt z (fderiv ℝ z ((0 : ℝ), (θ, φ))) ((0 : ℝ), (θ, φ)) :=
      (hz_smooth.differentiable (by simp) ((0 : ℝ), (θ, φ))).hasFDerivAt
    have hd : HasDerivAt (z ∘ fun s : ℝ => ((0 : ℝ), (θ, s)))
        (fderiv ℝ z ((0 : ℝ), (θ, φ)) eφ) φ :=
      hzd.comp_hasDerivAt φ hline
    have hfeq : (z ∘ fun s : ℝ => ((0 : ℝ), (θ, s))) = fun s => (Circle.exp s : ℂ) :=
      funext (fun s => hz_zero θ s)
    rw [hfeq] at hd
    exact hd.unique (hasDerivAt_circleExp_coe φ)
  have hu₁_zero : ∀ θ φ : ℝ, u₁ ((0 : ℝ), (θ, φ)) = a ((0 : ℝ), (θ, φ)) := by
    intro θ φ; simp [u₁, hdzθ_zero]
  have hu₂_zero : ∀ θ φ : ℝ, u₂ ((0 : ℝ), (θ, φ)) = 1 := by
    intro θ φ
    change b ((0 : ℝ), (θ, φ)) + @inner ℝ ℂ _ (dzφ ((0 : ℝ), (θ, φ))) (dzφ ((0 : ℝ), (θ, φ))) = 1
    rw [hb_zero, hdzφ_zero, norm_circleExp_tangent, zero_add]
  have hu₁₂_zero : ∀ θ φ : ℝ, u₁₂ ((0 : ℝ), (θ, φ)) = 0 := by
    intro θ φ; simp [u₁₂, hc_zero, hdzθ_zero]
  have hΔ_zero : ∀ θ φ : ℝ, Δ ((0 : ℝ), (θ, φ)) = a ((0 : ℝ), (θ, φ)) := by
    intro θ φ; simp [Δ, hu₁_zero, hu₂_zero, hu₁₂_zero]
  have hΔ_pos : ∀ θ φ : ℝ, 0 < Δ ((0 : ℝ), (θ, φ)) := by
    intro θ φ; rw [hΔ_zero]; exact ha_pos θ φ
  -- Differentiate torusArea under the integral sign at t = 0
  let UΔ : Set (ℝ × (ℝ × ℝ)) := {p | 0 < Δ p}
  have hUΔ_open : IsOpen UΔ := isOpen_lt continuous_const hΔ_smooth.continuous
  have hsqrtΔ_diff : ∀ p ∈ UΔ, ContDiffAt ℝ 1 (fun q => Real.sqrt (Δ q)) p := by
    intro p hp
    exact (Real.contDiffAt_sqrt (ne_of_gt hp)).comp p (hΔ_smooth.contDiffAt.of_le (by simp))
  have hUΔ_sub : ({0} : Set ℝ) ×ˢ S₀ ⊆ UΔ := by
    rintro ⟨t, ⟨θ, φ⟩⟩ ⟨ht, _⟩
    simp only [mem_singleton_iff] at ht
    subst ht
    exact hΔ_pos θ φ
  have hderiv_area : HasDerivAt (fun t => torusArea g (fun x => F (t, x)))
      (∫ α in S₀, fderiv ℝ (fun q => Real.sqrt (Δ q)) ((0 : ℝ), α) et) 0 := by
    simp_rw [harea_eq]
    exact hasDerivAt_setIntegral_of_contDiffAt hS₀_compact hUΔ_open hsqrtΔ_diff hUΔ_sub
  -- Decompose the integrand derivative into Term 1 (geodesic) + Term 2 (FTC)
  let e : ℝ → ℂ := fun φ => Complex.I * Complex.exp (φ * Complex.I)
  let V : ℝ × ℝ → ℂ := fun α => fderiv ℝ z ((0 : ℝ), α) et
  let ψ : ℝ × ℝ → ℝ := fun α => @inner ℝ ℂ _ (e α.2) (V α)
  let term1 : ℝ × ℝ → ℝ := fun α => fderiv ℝ (fun q => Real.sqrt (a q)) ((0 : ℝ), α) et
  let term2 : ℝ × ℝ → ℝ := fun α => Real.sqrt (a ((0 : ℝ), α)) * deriv (fun φ' => ψ (α.1, φ')) α.2
  have hV_smooth : ContDiff ℝ ∞ V :=
    ((hz_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk (contDiff_id (n := ∞)))
  have he_smooth : ContDiff ℝ ∞ e :=
    contDiff_const.mul (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    (he_smooth.comp (contDiff_snd (n := ∞))).inner ℝ hV_smooth
  -- Orthogonality: ⟨exp(iφ), V(θ, φ)⟩ = 0 from |z(t, θ, φ)|² = 1
  have hV_orth : ∀ θ φ : ℝ, @inner ℝ ℂ _ (Complex.exp (φ * Complex.I)) (V (θ, φ)) = 0 := by
    intro θ φ
    have hnorm1 : ∀ t : ℝ, @inner ℝ ℂ _ (z (t, (θ, φ))) (z (t, (θ, φ))) = 1 := by
      intro t
      rw [real_inner_self_eq_norm_sq]
      change ‖(F₂ (t, (θ, φ)) : ℂ)‖ ^ 2 = 1
      rw [Circle.norm_coe, one_pow]
    have hline : HasFDerivAt (fun t : ℝ => (t, (θ, φ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)) (0 : ℝ) :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (θ, φ) (0 : ℝ))
    have hzd_f : HasFDerivAt z (fderiv ℝ z ((0 : ℝ), (θ, φ))) ((0 : ℝ), (θ, φ)) :=
      (hz_smooth.differentiable (by simp) ((0 : ℝ), (θ, φ))).hasFDerivAt
    have hzd : HasDerivAt (fun t : ℝ => z (t, (θ, φ))) (V (θ, φ)) (0 : ℝ) := by
      have h := (hzd_f.comp (0 : ℝ) hline).hasDerivAt
      exact h.congr_deriv (by change fderiv ℝ z ((0 : ℝ), (θ, φ)) (1, (0, 0)) = _; rfl)
    have hnd := hzd.inner ℝ hzd
    have hconst : (fun t : ℝ => @inner ℝ ℂ _ (z (t, (θ, φ))) (z (t, (θ, φ)))) = fun _ => 1 :=
      funext hnorm1
    rw [hconst] at hnd
    have h0 := hnd.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    have hz0' : z ((0 : ℝ), (θ, φ)) = Complex.exp (φ * Complex.I) := by
      rw [hz_zero]; rfl
    rw [hz0'] at h0
    have hsym : @inner ℝ ℂ _ (V (θ, φ)) (Complex.exp (φ * Complex.I)) =
        @inner ℝ ℂ _ (Complex.exp (φ * Complex.I)) (V (θ, φ)) := real_inner_comm _ _
    linarith [h0, hsym]
  -- ∂_φ ψ(θ, φ) = ⟨e φ, ∂_t ∂_φ z(0, θ, φ)⟩ via symmetry of mixed partials
  have hderiv_ψ : ∀ θ φ : ℝ,
      deriv (fun φ' => ψ (θ, φ')) φ =
        @inner ℝ ℂ _ (e φ) (fderiv ℝ dzφ ((0 : ℝ), (θ, φ)) et) := by
    intro θ φ
    have hline : HasFDerivAt (fun φ' : ℝ => ((0 : ℝ), (θ, φ')))
        ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) φ :=
      (hasFDerivAt_const (0 : ℝ) φ).prodMk
        ((hasFDerivAt_const θ φ).prodMk (hasFDerivAt_id φ))
    have hd1 : HasFDerivAt (fun q => fderiv ℝ z q et)
        (fderiv ℝ (fun q => fderiv ℝ z q et) ((0 : ℝ), (θ, φ))) ((0 : ℝ), (θ, φ)) :=
      (((hz_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable
        (by simp) ((0 : ℝ), (θ, φ))).hasFDerivAt
    have hVd' : HasDerivAt (fun φ' => V (θ, φ'))
        (fderiv ℝ (fun q => fderiv ℝ z q et) ((0 : ℝ), (θ, φ)) eφ) φ := by
      have h := (hd1.comp φ hline).hasDerivAt
      exact h.congr_deriv (by change fderiv ℝ (fun q => fderiv ℝ z q et) ((0 : ℝ), (θ, φ)) (0, (0, 1)) = _; rfl)
    have hψd : HasDerivAt (fun φ' => @inner ℝ ℂ _ (e φ') (V (θ, φ')))
        (@inner ℝ ℂ _ (e φ) (fderiv ℝ (fun q => fderiv ℝ z q et) ((0 : ℝ), (θ, φ)) eφ) +
         @inner ℝ ℂ _ (-Complex.exp (φ * Complex.I)) (V (θ, φ))) φ :=
      (hasDerivAt_circleExp_tangent φ).inner ℝ hVd'
    rw [inner_neg_left, hV_orth θ φ, neg_zero, add_zero] at hψd
    have hsymm : fderiv ℝ (fun q => fderiv ℝ z q et) ((0 : ℝ), (θ, φ)) eφ =
        fderiv ℝ (fun q => fderiv ℝ z q eφ) ((0 : ℝ), (θ, φ)) et := by
      have hfd : HasFDerivAt (fderiv ℝ z) (fderiv ℝ (fderiv ℝ z) ((0 : ℝ), (θ, φ))) ((0 : ℝ), (θ, φ)) :=
        ((hz_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _).hasFDerivAt
      have h1 : fderiv ℝ (fun q => fderiv ℝ z q et) ((0 : ℝ), (θ, φ)) eφ =
          fderiv ℝ (fderiv ℝ z) ((0 : ℝ), (θ, φ)) eφ et := by
        have hcomp := hfd.clm_apply (hasFDerivAt_const et ((0 : ℝ), (θ, φ)))
        rw [hcomp.fderiv]
        simp
      have h2 : fderiv ℝ (fun q => fderiv ℝ z q eφ) ((0 : ℝ), (θ, φ)) et =
          fderiv ℝ (fderiv ℝ z) ((0 : ℝ), (θ, φ)) et eφ := by
        have hcomp := hfd.clm_apply (hasFDerivAt_const eφ ((0 : ℝ), (θ, φ)))
        rw [hcomp.fderiv]
        simp
      rw [h1, h2]
      exact (hz_smooth.contDiffAt.isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact (WithTop.coe_le_coe.mpr le_top))).eq eφ et
    rw [hψd.deriv, hsymm]
  -- Pointwise decomposition of ∂_t √Δ at t = 0
  have hpointwise : ∀ θ φ : ℝ,
      fderiv ℝ (fun q => Real.sqrt (Δ q)) ((0 : ℝ), (θ, φ)) et = term1 (θ, φ) + term2 (θ, φ) := by
    intro θ φ
    let p : ℝ × (ℝ × ℝ) := ((0 : ℝ), (θ, φ))
    have hap : 0 < a p := ha_pos θ φ
    have hΔp : 0 < Δ p := hΔ_pos θ φ
    -- Vanishing t-derivatives of b and ‖dzθ‖² at p
    have hdb0 : fderiv ℝ b p et = 0 :=
      fderiv_eq_zero_of_nonneg_eq_zero (hb_smooth.differentiable (by simp) p)
        (fun q => by
          by_cases hv : mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ q eφ = 0
          · simp [b, hv]
          · exact (g.pos (F₁ q) _ hv).le)
        (hb_zero θ φ)
    have hdzθ_sq0 : fderiv ℝ (fun q => @inner ℝ ℂ _ (dzθ q) (dzθ q)) p et = 0 :=
      fderiv_eq_zero_of_nonneg_eq_zero
        ((hdzθ_smooth.inner ℝ hdzθ_smooth).differentiable (by simp) p)
        (fun q => real_inner_self_nonneg)
        (by change @inner ℝ ℂ _ (dzθ ((0 : ℝ), (θ, φ))) (dzθ ((0 : ℝ), (θ, φ))) = 0; rw [hdzθ_zero]; simp)
    have hline_t : HasFDerivAt (fun t : ℝ => (t, (θ, φ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)) (0 : ℝ) :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (θ, φ) (0 : ℝ))
    have htd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f : ℝ × (ℝ × ℝ) → F}, DifferentiableAt ℝ f p →
        HasDerivAt (fun t : ℝ => f (t, (θ, φ))) (fderiv ℝ f p et) (0 : ℝ) := by
      intro F _ _ f hf
      have h := (hf.hasFDerivAt.comp (0 : ℝ) hline_t).hasDerivAt
      exact h.congr_deriv (by change fderiv ℝ f p (1, (0, 0)) = fderiv ℝ f p et; rfl)
    -- t-derivative of u₁, u₂, u₁₂, Δ at p
    have hdu₁ : HasDerivAt (fun t : ℝ => u₁ (t, (θ, φ))) (fderiv ℝ a p et) (0 : ℝ) := by
      have ha_d := htd (ha_smooth.differentiable (by simp) p)
      have hz_d := htd ((hdzθ_smooth.inner ℝ hdzθ_smooth).differentiable (by simp) p)
      rw [hdzθ_sq0] at hz_d
      exact (ha_d.add hz_d).congr_deriv (add_zero _)
    have hdu₂ : HasDerivAt (fun t : ℝ => u₂ (t, (θ, φ)))
        (2 * deriv (fun φ' => ψ (θ, φ')) φ) (0 : ℝ) := by
      have hb_d := htd (hb_smooth.differentiable (by simp) p)
      rw [hdb0] at hb_d
      have hdzφ_d := htd (hdzφ_smooth.differentiable (by simp) p)
      have hnd := hdzφ_d.inner ℝ hdzφ_d
      have hdzφp : dzφ p = e φ := hdzφ_zero θ φ
      have hcomm : @inner ℝ ℂ _ (fderiv ℝ dzφ p et) (e φ) = @inner ℝ ℂ _ (e φ) (fderiv ℝ dzφ p et) :=
        real_inner_comm _ _
      rw [hdzφp, hcomm] at hnd
      have hdp : @inner ℝ ℂ _ (e φ) (fderiv ℝ dzφ p et) = deriv (fun φ' => ψ (θ, φ')) φ :=
        (hderiv_ψ θ φ).symm
      rw [hdp] at hnd
      exact (hb_d.add hnd).congr_deriv (by ring)
    have hdu₁₂ : HasDerivAt (fun t : ℝ => u₁₂ (t, (θ, φ))) (fderiv ℝ u₁₂ p et) (0 : ℝ) :=
      htd (hu₁₂_smooth.differentiable (by simp) p)
    have hdΔ : HasDerivAt (fun t : ℝ => Δ (t, (θ, φ)))
        (fderiv ℝ a p et + a p * (2 * deriv (fun φ' => ψ (θ, φ')) φ)) (0 : ℝ) := by
      have h1 := (hdu₁.mul hdu₂).sub (hdu₁₂.pow 2)
      refine h1.congr_deriv ?_
      change _ = _
      have h10 : u₁ p = a p := hu₁_zero θ φ
      have h20 : u₂ p = 1 := hu₂_zero θ φ
      have h120 : u₁₂ p = 0 := hu₁₂_zero θ φ
      dsimp only [p] at h10 h20 h120 ⊢
      rw [h10, h20, h120]
      ring
    have hdsqrtΔ : HasDerivAt (fun t : ℝ => Real.sqrt (Δ (t, (θ, φ))))
        ((fderiv ℝ a p et + a p * (2 * deriv (fun φ' => ψ (θ, φ')) φ)) / (2 * Real.sqrt (Δ p)))
        (0 : ℝ) :=
      ((Real.hasDerivAt_sqrt (ne_of_gt hΔp)).comp (0 : ℝ) hdΔ).congr_deriv (by ring)
    have hdsqrtΔ_eq : HasDerivAt (fun t : ℝ => Real.sqrt (Δ (t, (θ, φ))))
        (fderiv ℝ (fun q => Real.sqrt (Δ q)) p et) (0 : ℝ) :=
      htd ((hsqrtΔ_diff p hΔp).differentiableAt (by norm_num))
    have hdsqrta : HasDerivAt (fun t : ℝ => Real.sqrt (a (t, (θ, φ))))
        (fderiv ℝ a p et / (2 * Real.sqrt (a p))) (0 : ℝ) :=
      ((Real.hasDerivAt_sqrt (ne_of_gt hap)).comp (0 : ℝ)
        (htd (ha_smooth.differentiable (by simp) p))).congr_deriv (by ring)
    have hdsqrta_eq : HasDerivAt (fun t : ℝ => Real.sqrt (a (t, (θ, φ)))) (term1 (θ, φ)) (0 : ℝ) := by
      have hcd_a : ContDiffAt ℝ 1 (fun q => Real.sqrt (a q)) p :=
        (Real.contDiffAt_sqrt (ne_of_gt hap)).comp p (ha_smooth.contDiffAt.of_le (by norm_num))
      exact htd (hcd_a.differentiableAt (by norm_num))
    have hEqΔ : fderiv ℝ (fun q => Real.sqrt (Δ q)) p et =
        (fderiv ℝ a p et + a p * (2 * deriv (fun φ' => ψ (θ, φ')) φ)) / (2 * Real.sqrt (Δ p)) :=
      hdsqrtΔ_eq.unique hdsqrtΔ
    have hEqa : term1 (θ, φ) = fderiv ℝ a p et / (2 * Real.sqrt (a p)) :=
      hdsqrta_eq.unique hdsqrta
    change fderiv ℝ (fun q => Real.sqrt (Δ q)) p et = term1 (θ, φ) + term2 (θ, φ)
    rw [hEqΔ, hEqa]
    dsimp only [term2]
    change _ = _ + Real.sqrt (a p) * deriv (fun φ' => ψ (θ, φ')) φ
    have hΔeq : Δ p = a p := hΔ_zero θ φ
    rw [hΔeq]
    have hsq_pos : 0 < Real.sqrt (a p) := Real.sqrt_pos.mpr hap
    have hsq_sq : Real.sqrt (a p) * Real.sqrt (a p) = a p := Real.mul_self_sqrt hap.le
    field_simp [ne_of_gt hsq_pos]
    rw [Real.sq_sqrt hap.le]
    ring
  -- Integrability of term1 and term2 on S₀
  have hterm1_cont : ContinuousOn term1 S₀ := by
    let Ua : Set (ℝ × (ℝ × ℝ)) := {q | 0 < a q}
    have hfd_cont : ContinuousOn (fun q => fderiv ℝ (fun r => Real.sqrt (a r)) q et) Ua := by
      intro q hq
      have hcd : ContDiffAt ℝ 1 (fun r => Real.sqrt (a r)) q :=
        (Real.contDiffAt_sqrt (ne_of_gt hq)).comp q (ha_smooth.contDiffAt.of_le (by simp))
      exact ((hcd.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
    exact hfd_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun α _ => ha_pos α.1 α.2)
  have hterm2_cont : Continuous term2 := by
    have h1 : Continuous (fun α : ℝ × ℝ => Real.sqrt (a ((0 : ℝ), α))) :=
      (ha_smooth.continuous.comp (continuous_const.prodMk continuous_id)).sqrt
    have h2 : Continuous (fun α : ℝ × ℝ => deriv (fun φ' => ψ (α.1, φ')) α.2) := by
      have heq : (fun α : ℝ × ℝ => deriv (fun φ' => ψ (α.1, φ')) α.2) =
          fun α => fderiv ℝ ψ α (0, 1) := by
        ext α
        have hd := (hψ_smooth.differentiable (by simp) α).hasFDerivAt.comp_hasDerivAt α.2
          ((hasDerivAt_const α.2 α.1).prodMk (hasDerivAt_id α.2))
        exact hd.deriv
      rw [heq]
      exact ((hψ_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    exact h1.mul h2
  have hterm1_int : IntegrableOn term1 S₀ (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hterm1_cont.integrableOn_compact hS₀_compact
  have hterm2_int : IntegrableOn term2 S₀ (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hterm2_cont.continuousOn.integrableOn_compact hS₀_compact
  -- Term 1 integrates to 0 by the geodesic hypothesis
  have hI1 : ∫ α in S₀, term1 α = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hterm1_int]
    have hswap : ∫ θ in S₁, ∫ φ in S₁, term1 (θ, φ) = ∫ φ in S₁, ∫ θ in S₁, term1 (θ, φ) := by
      have hint_r : Integrable term1 ((volume.restrict S₁).prod (volume.restrict S₁)) := by
        rwa [Measure.prod_restrict]
      exact integral_integral_swap hint_r
    rw [hswap]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun φ _ => ?_)
    let Γφ : ℝ × Circle → S := fun q => (F (q.1, (q.2, Circle.exp φ))).1
    have hΓφ_md : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ Γφ :=
      contMDiff_fst.comp (hF.comp (contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const)))
    have hΓφ_0 : ∀ u, Γφ (0, u) = γ u := fun u => by simp [Γφ, hF0]
    have hcrit := hγCrit Γφ hΓφ_md hΓφ_0
    let aφ : ℝ × ℝ → ℝ := fun q => a (q.1, (q.2, φ))
    have haφ_smooth : ContDiff ℝ ∞ aφ :=
      ha_smooth.comp ((contDiff_fst (n := ∞)).prodMk ((contDiff_snd (n := ∞)).prodMk contDiff_const))
    have hUaφ_open : IsOpen {q : ℝ × ℝ | 0 < aφ q} :=
      isOpen_lt continuous_const haφ_smooth.continuous
    have hdiff_aφ : ∀ q ∈ {q : ℝ × ℝ | 0 < aφ q}, ContDiffAt ℝ 1 (fun r => Real.sqrt (aφ r)) q :=
      fun q hq => (Real.contDiffAt_sqrt (ne_of_gt hq)).comp q (haφ_smooth.contDiffAt.of_le (by simp))
    have hsub_aφ : ({0} : Set ℝ) ×ˢ S₁ ⊆ {q : ℝ × ℝ | 0 < aφ q} := by
      rintro ⟨t, θ⟩ ⟨ht, _⟩
      simp only [mem_singleton_iff] at ht
      subst ht
      exact ha_pos θ φ
    have hdaφ := hasDerivAt_setIntegral_of_contDiffAt (μ := volume) hS₁_compact hUaφ_open hdiff_aφ hsub_aφ
    -- Identify Γφ length integrand with √(aφ (t, θ))
    have hlen_eq : ∀ t : ℝ,
        (∫ θ in S₁,
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γφ (t, u)) ∘ Circle.exp) θ 1
          Real.sqrt (g.inner (Γφ (t, Circle.exp θ)) v v)) =
        ∫ θ in S₁, Real.sqrt (aφ (t, θ)) := by
      intro t
      congr 1
      ext θ
      have hv_eq : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γφ (t, u)) ∘ Circle.exp) θ 1 =
          mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ (t, (θ, φ)) eθ := by
        let ι : ℝ → ℝ × (ℝ × ℝ) := fun r => (t, (r, φ))
        have hι_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ι θ :=
          (contDiff_const.prodMk ((contDiff_id (n := ∞)).prodMk contDiff_const)).contMDiff.mdifferentiableAt
            (by simp)
        have hF₁_d : MDifferentiableAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ (ι θ) :=
          hF₁_md.mdifferentiableAt (by simp)
        have hι_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ι θ 1 = eθ := by
          rw [mfderiv_eq_fderiv]
          have hd : HasDerivAt ι eθ θ :=
            (hasDerivAt_const θ t).prodMk ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ φ))
          rw [hd.hasFDerivAt.fderiv]
          exact ContinuousLinearMap.toSpanSingleton_apply ℝ eθ 1 ▸ one_smul ℝ eθ
        have hcomp := DFunLike.congr_fun (mfderiv_comp θ hF₁_d hι_md) (1 : ℝ)
        change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (F₁ ∘ ι) θ 1 =
          mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓡 2) F₁ (ι θ)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ι θ 1) at hcomp
        rw [hι_d] at hcomp
        exact hcomp
      change Real.sqrt (g.inner (F₁ (t, (θ, φ))) _ _) = Real.sqrt (a (t, (θ, φ)))
      rw [hv_eq]
    rw [show (fun t => ∫ θ in S₁, Real.sqrt (aφ (t, θ))) =
        (fun t => ∫ θ in S₁,
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γφ (t, u)) ∘ Circle.exp) θ 1
          Real.sqrt (g.inner (Γφ (t, Circle.exp θ)) v v)) from funext (fun t => (hlen_eq t).symm)] at hdaφ
    have hzero := hdaφ.unique hcrit
    have heq_integrand : ∀ θ : ℝ,
        term1 (θ, φ) = fderiv ℝ (fun r => Real.sqrt (aφ r)) ((0 : ℝ), θ) (1, 0) := by
      intro θ
      have h1 : HasDerivAt (fun t : ℝ => Real.sqrt (a (t, (θ, φ)))) (term1 (θ, φ)) (0 : ℝ) := by
        have hcd : ContDiffAt ℝ 1 (fun q => Real.sqrt (a q)) ((0 : ℝ), (θ, φ)) :=
          (Real.contDiffAt_sqrt (ne_of_gt (ha_pos θ φ))).comp ((0 : ℝ), (θ, φ))
            (ha_smooth.contDiffAt.of_le (by norm_num))
        have hl := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) (θ, φ) (0 : ℝ))
        have h := ((hcd.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : ℝ) hl).hasDerivAt
        exact h.congr_deriv (by change fderiv ℝ _ ((0 : ℝ), (θ, φ)) (1, (0, 0)) = _; rfl)
      have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (aφ (t, θ)))
          (fderiv ℝ (fun r => Real.sqrt (aφ r)) ((0 : ℝ), θ) (1, 0)) (0 : ℝ) := by
        have hl := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) θ (0 : ℝ))
        have h := (((hdiff_aφ ((0 : ℝ), θ) (ha_pos θ φ)).differentiableAt
          (by norm_num)).hasFDerivAt.comp (0 : ℝ) hl).hasDerivAt
        exact h.congr_deriv (by change fderiv ℝ _ ((0 : ℝ), θ) (1, 0) = _; rfl)
      exact h1.unique h2
    simp_rw [heq_integrand]
    exact hzero
  -- Term 2 integrates to 0 by FTC and 2π-periodicity of ψ
  have hI2 : ∫ α in S₀, term2 α = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hterm2_int]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun θ _ => ?_)
    dsimp only [term2]
    have haz : ∀ y : ℝ, a ((0 : ℝ), (θ, y)) = a ((0 : ℝ), (θ, 0)) := fun y => by
      rw [ha_zero, ha_zero]
    simp_rw [haz]
    rw [integral_const_mul]
    suffices hftc : ∫ φ in S₁, deriv (fun φ' => ψ (θ, φ')) φ = 0 by rw [hftc, mul_zero]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hψθ_diff : ∀ φ : ℝ, HasDerivAt (fun φ' => ψ (θ, φ')) (deriv (fun φ' => ψ (θ, φ')) φ) φ := by
      intro φ
      have hd := (hψ_smooth.differentiable (by simp) (θ, φ)).hasFDerivAt.comp_hasDerivAt φ
        ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ))
      exact hd.deriv ▸ hd
    have hψθ_cont : Continuous (fun φ => deriv (fun φ' => ψ (θ, φ')) φ) := by
      have heq : (fun φ => deriv (fun φ' => ψ (θ, φ')) φ) =
          fun φ => fderiv ℝ ψ (θ, φ) (0, 1) := by
        ext φ
        have hd := (hψ_smooth.differentiable (by simp) (θ, φ)).hasFDerivAt.comp_hasDerivAt φ
          ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ))
        exact hd.deriv
      rw [heq]
      exact ((hψ_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.comp
        (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hψθ_diff φ)
      (hψθ_cont.intervalIntegrable 0 (2 * Real.pi))]
    -- 2π-periodicity of ψ(θ, ·)
    have hper_e : e (2 * Real.pi) = e 0 := by
      dsimp only [e]
      have h2p : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        push_cast
        exact Complex.exp_two_pi_mul_I
      rw [h2p]
      simp
    have hper_V : V (θ, 2 * Real.pi) = V (θ, 0) := by
      have hz_eq : (fun t : ℝ => z (t, (θ, 2 * Real.pi))) = fun t => z (t, (θ, 0)) := by
        ext t
        have hce : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
          apply Subtype.ext
          change Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (0 * Complex.I)
          simp [Complex.exp_two_pi_mul_I]
        simp [z, F₂, fromAngles, hce]
      have h1 : HasDerivAt (fun t : ℝ => z (t, (θ, 2 * Real.pi))) (V (θ, 2 * Real.pi)) (0 : ℝ) := by
        have hl := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) (θ, 2 * Real.pi) (0 : ℝ))
        have hf := (hz_smooth.differentiable (by simp) ((0 : ℝ), (θ, 2 * Real.pi))).hasFDerivAt
        exact (hf.comp (0 : ℝ) hl).hasDerivAt.congr_deriv
          (by change fderiv ℝ z ((0 : ℝ), (θ, 2 * Real.pi)) (1, (0, 0)) = _; rfl)
      have h2 : HasDerivAt (fun t : ℝ => z (t, (θ, (0 : ℝ)))) (V (θ, (0 : ℝ))) (0 : ℝ) := by
        have hl := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) (θ, (0 : ℝ)) (0 : ℝ))
        have hf := (hz_smooth.differentiable (by simp) ((0 : ℝ), (θ, (0 : ℝ)))).hasFDerivAt
        exact (hf.comp (0 : ℝ) hl).hasDerivAt.congr_deriv
          (by change fderiv ℝ z ((0 : ℝ), (θ, (0 : ℝ))) (1, (0, 0)) = _; rfl)
      rw [hz_eq] at h1
      exact h1.unique h2
    simp [ψ, hper_e, hper_V]
  have hzero_int : ∫ α in S₀, fderiv ℝ (fun q => Real.sqrt (Δ q)) ((0 : ℝ), α) et = 0 := by
    have heq : (fun α : ℝ × ℝ => fderiv ℝ (fun q => Real.sqrt (Δ q)) ((0 : ℝ), α) et) =
        fun α => term1 α + term2 α := funext (fun α => hpointwise α.1 α.2)
    have ht1 : IntegrableOn term1 S₀ volume := by rwa [Measure.volume_eq_prod]
    have ht2 : IntegrableOn term2 S₀ volume := by rwa [Measure.volume_eq_prod]
    rw [heq, integral_add ht1 ht2, hI1, hI2, add_zero]
  rwa [hzero_int] at hderiv_area

end Helpers

end

end OMA.P_mo_375198_R1_H2

theorem OMA.solution : OMA.R_mo_375198_R1.H2 := by
  intro S _ _ _ _ _ _ g γ hγEmb hγCrit
  refine ⟨⟨hγEmb.prodMap Manifold.IsSmoothEmbedding.id, ?_⟩, ?_⟩
  · exact OMA.P_mo_375198_R1_H2.hasDerivAt_torusArea_zero g hγEmb hγCrit
  · exact OMA.P_mo_375198_R1_H2.torusArea_prodMap_id g hγEmb
