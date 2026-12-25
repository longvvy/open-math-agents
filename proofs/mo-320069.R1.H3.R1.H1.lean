-- Credit: @longvvy
import OMAReductions.R_mo_320069_R1_H3_R1

namespace OMA.P_mo_320069_R1_H3_R1_H1

open OMA.S_mo_320069 RealInnerProductSpace

private lemma isEdge_of_isSym {d : ℕ} {V : Finset (E d)}
    {g : E d ≃ₗᵢ[ℝ] E d} (hg : IsSym V g) {u v : E d}
    (huv : IsEdge V u v) : IsEdge V (g u) (g v) := by
  rcases huv with ⟨hu, hv, hne, c, hcu, hlt⟩
  refine ⟨(hg u).mp hu, (hg v).mp hv, fun h => hne (g.injective h), g c, ?_, ?_⟩
  · simpa only [LinearIsometryEquiv.inner_map_map] using hcu
  · intro w hw hwu hwv
    have hgw : g.symm w ∈ V := by
      have h1 : g (g.symm w) ∈ V := by simpa using hw
      exact (hg (g.symm w)).mpr h1
    have hgw_u : g.symm w ≠ u := fun h => hwu (by rw [← h, g.apply_symm_apply])
    have hgw_v : g.symm w ≠ v := fun h => hwv (by rw [← h, g.apply_symm_apply])
    have h1 := hlt (g.symm w) hgw hgw_u hgw_v
    have h2 : ⟪g c, w⟫ = ⟪c, g.symm w⟫ := by
      simpa only [g.apply_symm_apply] using g.inner_map_map c (g.symm w)
    rw [h2, g.inner_map_map]
    exact h1

private lemma isSym_symm {d : ℕ} {V : Finset (E d)}
    {g : E d ≃ₗᵢ[ℝ] E d} (hg : IsSym V g) : IsSym V g.symm := by
  intro w
  constructor
  · intro hw
    have h1 : g (g.symm w) ∈ V := by simpa using hw
    exact (hg (g.symm w)).mpr h1
  · intro hw
    have h1 := (hg (g.symm w)).mp hw
    simpa using h1

end OMA.P_mo_320069_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_320069_R1_H3_R1.H1 := by
  intro d n G v hv_inj hedge g hg
  classical
  set V : Finset (OMA.S_mo_320069.E d) := Finset.univ.image v
  have hmem_fwd : ∀ i : Fin n, ∃ j : Fin n, v j = g (v i) := by
    intro i
    have h1 : g (v i) ∈ V := (hg (v i)).mp (Finset.mem_image_of_mem v (Finset.mem_univ i))
    rcases Finset.mem_image.mp h1 with ⟨j, -, hj⟩
    exact ⟨j, hj⟩
  have hmem_inv : ∀ j : Fin n, ∃ i : Fin n, v i = g.symm (v j) := by
    intro j
    have h1 : g.symm (v j) ∈ V :=
      (OMA.P_mo_320069_R1_H3_R1_H1.isSym_symm hg (v j)).mp
        (Finset.mem_image_of_mem v (Finset.mem_univ j))
    rcases Finset.mem_image.mp h1 with ⟨i, -, hi⟩
    exact ⟨i, hi⟩
  let toFun : Fin n → Fin n := fun i => Classical.choose (hmem_fwd i)
  let invFun : Fin n → Fin n := fun j => Classical.choose (hmem_inv j)
  have hto : ∀ i : Fin n, v (toFun i) = g (v i) := fun i => Classical.choose_spec (hmem_fwd i)
  have hinv : ∀ j : Fin n, v (invFun j) = g.symm (v j) := fun j => Classical.choose_spec (hmem_inv j)
  let e : Fin n ≃ Fin n :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun i => hv_inj (by rw [hinv, hto, g.symm_apply_apply])
      right_inv := fun j => hv_inj (by rw [hto, hinv, g.apply_symm_apply]) }
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, fun i => (hto i).symm⟩
  intro i j
  change G.Adj (toFun i) (toFun j) ↔ G.Adj i j
  rw [← hedge (toFun i) (toFun j), ← hedge i j, hto i, hto j]
  constructor
  · intro h
    have h' := OMA.P_mo_320069_R1_H3_R1_H1.isEdge_of_isSym
      (OMA.P_mo_320069_R1_H3_R1_H1.isSym_symm hg) h
    simpa only [g.symm_apply_apply] using h'
  · exact OMA.P_mo_320069_R1_H3_R1_H1.isEdge_of_isSym hg
