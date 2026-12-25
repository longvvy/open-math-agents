import OMAReductions.R_mo_473127_R1

-- Credit: @longvvy
open MeasureTheory OMA.S_mo_473127
open scoped ENNReal ContDiff

private lemma partial_cont {d : ℕ} {u : E d → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin d) :
    Continuous (partialDerivative u i) :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

-- Test against compactly supported functions to identify each weak derivative.
private lemma weak_eq_partial {d : ℕ} {U : Set (E d)} (ho : IsOpen U)
    {u : E d → ℝ} {g : E d → Fin d → ℝ} (hg : IsWeakGradient U u g)
    (hu : IsTestFunction U u) (i : Fin d) :
    ∀ᵐ x ∂volume.restrict U, g x i = partialDerivative u i x := by
  have hD := partial_cont hu.1 i
  have hloc := (hg.2.1 i).sub (hD.locallyIntegrable.locallyIntegrableOn U)
  rw [ae_restrict_iff' ho.measurableSet]
  suffices h : ∀ᵐ x ∂volume, x ∈ U →
      ((fun y => g y i) - partialDerivative u i) x = 0 by
    simpa only [Pi.sub_apply, sub_eq_zero] using h
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
  intro φ hφ hK hsub
  have hgi : Integrable (fun x => g x i * φ x) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
    · exact ((hg.2.1 i).integrableOn_compact_subset hsub hK).mul_continuousOn
        hφ.continuous.continuousOn hK
    · intro x hx
      exact subset_tsupport φ (right_ne_zero_of_mul (Function.mem_support.mp hx))
  have hDi : Integrable (fun x => partialDerivative u i x * φ x) :=
    (hD.mul hφ.continuous).integrable_of_hasCompactSupport hK.mul_left
  have hparts : (∫ x, u x * partialDerivative φ i x) =
      -(∫ x, partialDerivative u i x * φ x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := u) (g := φ) (v := coordinateVector i) hDi
      ((hu.1.continuous.mul (partial_cont hφ i)).integrable_of_hasCompactSupport
        hu.2.1.mul_right)
      ((hu.1.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hu.2.1.mul_right)
      (fun x _ => hu.1.differentiable (by simp) x)
      (fun x _ => hφ.differentiable (by simp) x)
  have hw := hg.2.2 i φ ⟨hφ, hK, hsub⟩
  have h₁ : ∀ x, x ∉ U → u x * partialDerivative φ i x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@hu.2.2 x) hx), zero_mul]
  have h₂ : ∀ x, x ∉ U → g x i * φ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@hsub x) hx), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂, hparts, neg_inj] at hw
  simp only [Pi.sub_apply, smul_eq_mul, mul_comm (φ _), sub_mul]
  rw [integral_sub hgi hDi, sub_eq_zero]
  exact hw.symm

private lemma energy_vanishes {d : ℕ} (hd : 2 < d) {U : Set (E d)}
    {A : E d → Matrix (Fin d) (Fin d) ℝ} (hp : UniformlyPositive U A)
    (hA : ∀ i j, MemW1p U (d : ℝ≥0∞) (fun x => A x i j))
    {u : E d → ℝ} (ht : IsTestFunction U u)
    (he : (∫ x in U, ∑ i, ∑ j, A x i j * partialDerivative u i x *
      partialDerivative u j x) = 0) (k : Fin d) :
    partialDerivative u k =ᵐ[volume.restrict U] (fun _ => 0) := by
  let Q := fun x => ∑ i, ∑ j, A x i j * partialDerivative u i x * partialDerivative u j x
  have hQ : Integrable Q (volume.restrict U) := by
    have hd' : 1 ≤ (d : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ d by omega)
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    have h := ((hA i j).1.locallyIntegrable hd').integrable_smul_right_of_hasCompactSupport
      ((partial_cont ht.1 i).mul (partial_cont ht.1 j))
      (ht.2.1.fderiv_apply ℝ (coordinateVector i)).mul_right
    simpa only [smul_eq_mul, Pi.mul_apply, mul_assoc] using! h
  obtain ⟨c, hc, hp⟩ := hp
  have hl : ∀ᵐ x ∂volume.restrict U, c * (partialDerivative u k x)^2 ≤ Q x := by
    filter_upwards [hp] with x hx
    exact le_trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => (partialDerivative u i x)^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ k)) hc.le)
      (hx (fun i => partialDerivative u i x))
  have hn : 0 ≤ᵐ[volume.restrict U] Q := by
    filter_upwards [hl] with x hx using (mul_nonneg hc.le (sq_nonneg _)).trans hx
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hQ).mp he
  filter_upwards [hl, hz] with x hx hzero
  change Q x = 0 at hzero
  rw [hzero] at hx
  exact by_contra fun h => (mul_pos hc (sq_pos_of_ne_zero h)).not_ge hx

theorem OMA.solution : OMA.R_mo_473127_R1.H1 := by
  intro d hd U ho hc A hp hA u hu ht hv
  obtain ⟨g, hg, _, hw⟩ := hu.2
  have hgrad := ae_all_iff.mpr (weak_eq_partial ho hg ht)
  have he : (∫ x in U, ∑ i, ∑ j, A x i j * partialDerivative u i x *
      partialDerivative u j x) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (hw u ht)
    filter_upwards [hgrad] with x hx
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hx j, mul_right_comm]
  have hD : U.EqOn (fderiv ℝ u) 0 := by
    intro x hx
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact Measure.eqOn_open_of_ae_eq (energy_vanishes hd hp hA ht he i) ho
      (partial_cont ht.1 i).continuousOn continuousOn_const hx
  obtain ⟨V, hV, ⟨y, hy⟩, hVU, hz⟩ := hv
  have hy0 : u y = 0 := Measure.eqOn_open_of_ae_eq (g := fun _ => 0) hz hV
    ht.1.continuous.continuousOn continuousOn_const hy
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact (ho.is_const_of_fderiv_eq_zero hc.isPreconnected
    (ht.1.differentiable (by simp)).differentiableOn hD hx (hVU hy)).trans hy0
