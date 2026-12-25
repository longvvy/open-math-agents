import OMAReductions.R_mo_485683_R1_H3_R1

-- Credit: @longvvy

open OMA.S_mo_485683
open scoped InnerProductSpace

private theorem agreeOnRationals {X : Type} [TopologicalSpace X] [T2Space X]
    {f g : ℝ → X} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q : ℚ, f q = g q) (t : ℝ) : f t = g t :=
  congrFun (Rat.denseRange_cast.equalizer hf hg (funext h)) t

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem extendUnitary (u : ℚ → E ≃ₗᵢ[ℂ] E)
    (hz : ∀ v, u 0 v = v) (ha : ∀ p q v, u (p + q) v = u p (u q v))
    (hc : ∀ v, ContinuousAt (fun q => u q v) 0) :
    ∃ U : ℝ → E ≃ₗᵢ[ℂ] E, (∀ q : ℚ, U q = u q) ∧
      (∀ s t, U (s + t) = (U t).trans (U s)) ∧
      (∀ t, (U t).symm = U (-t)) ∧ ∀ v, Continuous (fun t => U t v) := by
  have huc (v : E) : UniformContinuous (fun q => u q v) := by
    refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc v) ε hε
    refine ⟨δ, hδ, fun p q hpq => ?_⟩
    have h := hd (x := p - q) (by rwa [dist_zero_right, ← dist_eq_norm])
    change dist (u (p - q) v) (u 0 v) < ε at h
    rw [hz, ← (u q).isometry.dist_eq, ← ha, add_comm q, sub_add_cancel] at h
    exact h
  let i := Rat.isDenseEmbedding_coe_real.isDenseInducing
  let F (t : ℝ) (v : E) := i.extend (fun q => u q v) t
  have rat (q : ℚ) (v : E) : F q v = u q v := i.extend_eq (huc v).continuous q
  have cont (v : E) : Continuous (fun t => F t v) :=
    (uniformContinuous_uniformly_extend Rat.isUniformEmbedding_coe_real.isUniformInducing
      Rat.denseRange_cast (huc v)).continuous
  have zero (v : E) : F 0 v = v := by simpa only [Rat.cast_zero, hz] using rat 0 v
  have add (s t : ℝ) (v : E) : F (s + t) v = F s (F t v) := by
    refine agreeOnRationals ((cont v).comp (continuous_id.add continuous_const))
      (cont (F t v)) ?_ s
    intro p
    change F ((p : ℝ) + t) v = F p (F t v)
    rw [rat]
    refine agreeOnRationals ((cont v).comp (continuous_const.add continuous_id))
      ((u p).continuous.comp (cont v)) ?_ t
    intro q
    change F ((p : ℝ) + (q : ℝ)) v = u p (F q v)
    rw [← Rat.cast_add, rat, rat, ha]
  let U (t : ℝ) : E ≃ₗᵢ[ℂ] E :=
    { toFun := F t
      invFun := F (-t)
      left_inv := fun v => by change F (-t) (F t v) = v; rw [← add, neg_add_cancel, zero]
      right_inv := fun v => by change F t (F (-t) v) = v; rw [← add, add_neg_cancel, zero]
      map_add' := fun v w => agreeOnRationals (cont (v + w)) ((cont v).add (cont w))
        (fun q => by simp only [Pi.add_apply, rat, map_add]) t
      map_smul' := fun c v => agreeOnRationals (cont (c • v)) (continuous_const.smul (cont v))
        (fun q => by
          change F q (c • v) = c • F q v
          rw [rat, rat, map_smul]) t
      norm_map' := fun v => agreeOnRationals (cont v).norm continuous_const
        (fun q => by simp only [rat, LinearIsometryEquiv.norm_map]) t }
  exact ⟨U, fun q => LinearIsometryEquiv.ext (rat q),
    fun s t => LinearIsometryEquiv.ext (add s t),
    fun _ => LinearIsometryEquiv.ext (fun _ => rfl), cont⟩

private theorem strongClosure (K : VonNeumannAlgebra E) (a : ℝ → E →L[ℂ] E)
    (hc : ∀ v, Continuous (fun t => a t v)) (hr : ∀ q : ℚ, a q ∈ K)
    (t : ℝ) : a t ∈ K := by
  change a t ∈ (K : Set (E →L[ℂ] E))
  rw [← K.centralizer_centralizer, Set.mem_centralizer_iff]
  intro S hS
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  refine agreeOnRationals (S.continuous.comp (hc v)) (hc (S v)) ?_ t
  intro q
  have h := (Set.mem_centralizer_iff.mp hS (a q) (hr q)).symm
  exact DFunLike.congr_fun h v

private theorem liftAction {A : Type} [Semiring A] [StarRing A] [Algebra ℂ A]
    (K : VonNeumannAlgebra E) (ρ : A ≃⋆ₐ[ℂ] K.toStarSubalgebra)
    (u : ℚ → E ≃ₗᵢ[ℂ] E) (d : ℚ → A ≃⋆ₐ[ℂ] A)
    (hz : ∀ v, u 0 v = v) (ha : ∀ p q v, u (p + q) v = u p (u q v))
    (hc : ∀ v, ContinuousAt (fun q => u q v) 0)
    (hd : ∀ q T, (u q).conjStarAlgEquiv (ρ T : E →L[ℂ] E) = (ρ (d q T) : E →L[ℂ] E)) :
    ∃ b : ℝ → A →⋆ₐ[ℂ] A, (∀ q : ℚ, ∀ T, b q T = d q T) ∧
      (∀ s t T, b (s + t) T = b s (b t T)) ∧
      ∀ T v, Continuous (fun t => (ρ (b t T) : E →L[ℂ] E) v) := by
  obtain ⟨U, rat, add, inv, cont⟩ := extendUnitary u hz ha hc
  have joint : Continuous (fun p : ℝ × E => U p.1 p.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1 (fun t => (U t).isometry.lipschitz) cont
  let a (t : ℝ) : A →⋆ₐ[ℂ] (E →L[ℂ] E) :=
    (U t).conjStarAlgEquiv.toStarAlgHom.comp (K.toStarSubalgebra.subtype.comp ρ.toStarAlgHom)
  have ar (q : ℚ) (T : A) : a q T = (ρ (d q T) : E →L[ℂ] E) := by
    change (U q).conjStarAlgEquiv (ρ T : E →L[ℂ] E) = _
    rw [rat, hd]
  have ac (T : A) (v : E) : Continuous (fun t => a t T v) := by
    change Continuous (fun t => (U t).conjStarAlgEquiv (ρ T : E →L[ℂ] E) v)
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, inv]
    exact joint.comp (continuous_id.prodMk
      ((ρ T : E →L[ℂ] E).continuous.comp ((cont v).comp continuous_neg)))
  have mem (t : ℝ) (T : A) : a t T ∈ K.toStarSubalgebra := by
    apply strongClosure K (fun s => a s T) (ac T) _ t
    intro q
    rw [ar]
    exact (ρ (d q T)).property
  let b (t : ℝ) := ρ.symm.toStarAlgHom.comp ((a t).codRestrict K.toStarSubalgebra (mem t))
  have hb (t : ℝ) (T : A) : (ρ (b t T) : E →L[ℂ] E) = a t T := by
    change (ρ (ρ.symm ⟨a t T, mem t T⟩) : E →L[ℂ] E) = _
    rw [ρ.apply_symm_apply]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro q T
    apply ρ.injective
    apply Subtype.ext
    exact (hb q T).trans (ar q T)
  · intro s t T
    apply ρ.injective
    apply Subtype.ext
    change (ρ (b (s + t) T) : E →L[ℂ] E) = (ρ (b s (b t T)) : E →L[ℂ] E)
    rw [hb, hb]
    change (U (s + t)).conjStarAlgEquiv (ρ T : E →L[ℂ] E) =
      (U s).conjStarAlgEquiv (ρ (b t T) : E →L[ℂ] E)
    rw [hb, add]
    rfl
  · intro T v
    simp only [hb]
    exact ac T v

end

theorem OMA.solution : OMA.R_mo_485683_R1_H3_R1.H4 := by
  intro G _ N E _ _ _ K ρ j u d hj hz ha hc hd
  obtain ⟨b, br, ba, bc⟩ := liftAction K ρ u d hz ha hc hd
  refine ⟨b, br, ba, ?_⟩
  intro T v w
  have h (t : ℝ) :
      ⟪basisVector v, (b t T : Op G ℕ) (basisVector w)⟫_ℂ =
      ⟪j (basisVector v), (ρ (b t T) : E →L[ℂ] E) (j (basisVector w))⟫_ℂ := by
    rw [← hj, j.inner_map_map]
  simp only [h]
  exact (continuous_const.inner (𝕜 := ℂ) (bc T (j (basisVector w)))).continuousAt
