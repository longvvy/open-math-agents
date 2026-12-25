import OMAReductions.R_mo_485683_R1_H3_R1
import Mathlib

-- Credit: @longvvy

open scoped InnerProductSpace

private lemma isClosed_vonNeumann {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (N : VonNeumannAlgebra E) :
    IsClosed (N.toStarSubalgebra : Set (E →L[ℂ] E)) := by
  have hEq : (N.toStarSubalgebra : Set (E →L[ℂ] E)) =
      ⋂ S ∈ Set.centralizer (N : Set (E →L[ℂ] E)), {T : E →L[ℂ] E | S * T = T * S} := by
    ext T
    conv_lhs => rw [VonNeumannAlgebra.coe_toStarSubalgebra, ← N.centralizer_centralizer]
    simp only [Set.mem_centralizer_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hEq]
  refine isClosed_biInter fun S _ => ?_
  exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

theorem OMA.solution : OMA.R_mo_485683_R1_H3_R1.H3 := by
  intro E _ _ _ N a T hT
  have _ : IsClosed (N.toStarSubalgebra : Set (E →L[ℂ] E)) := isClosed_vonNeumann N
  have hnonneg : (0 : E →L[ℂ] E) ≤ (T : E →L[ℂ] E) := by
    change ((T : E →L[ℂ] E) - 0).IsPositive
    simpa using hT
  let S : E →L[ℂ] E := cfc Real.sqrt (T : E →L[ℂ] E)
  have hSmem : S ∈ N.toStarSubalgebra :=
    cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) Real.sqrt T.property
  let s : N.toStarSubalgebra := ⟨S, hSmem⟩
  have hT_eq : T = star s * s := by
    apply Subtype.ext
    change (T : E →L[ℂ] E) = star (cfc Real.sqrt (T : E →L[ℂ] E)) * cfc Real.sqrt (T : E →L[ℂ] E)
    have hcont : ContinuousOn Real.sqrt (spectrum ℝ (T : E →L[ℂ] E)) :=
      Real.continuous_sqrt.continuousOn
    rw [← cfc_star Real.sqrt (T : E →L[ℂ] E),
        ← cfc_mul (R := ℝ) (fun x => star (Real.sqrt x)) Real.sqrt (T : E →L[ℂ] E)
          (by simpa using hcont) hcont]
    have hcongr : cfc (fun x : ℝ => star (Real.sqrt x) * Real.sqrt x) (T : E →L[ℂ] E) =
        cfc (id : ℝ → ℝ) (T : E →L[ℂ] E) := by
      refine cfc_congr fun x hx => ?_
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hnonneg hx
      simp [Real.mul_self_sqrt hx0]
    rw [hcongr, cfc_id ℝ (T : E →L[ℂ] E) hT.isSelfAdjoint]
  have haT : (a T : E →L[ℂ] E) = star (a s : E →L[ℂ] E) * (a s : E →L[ℂ] E) := by
    rw [hT_eq, map_mul, map_star]
    rfl
  rw [haT]
  exact (ContinuousLinearMap.nonneg_iff_isPositive _).mp (star_mul_self_nonneg (a s : E →L[ℂ] E))
