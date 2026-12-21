import OMAReductions.R_mo_514260_R1
import Mathlib

-- Step mo-514260.R1.H1: hypothesis H1 of reduction mo-514260.R1 (hypomorphisms preserve degrees)
-- Credit: @longvvy

/-!
Kelly-style counting.  Writing `e(.)` for the number of edges, `e(G - v) = e(G) - deg v`
(`card_edgeFinset_induce_compl_singleton` + `card_edgeFinset_deleteIncidenceSet`).  Summing over
all `v` and using the handshake lemma gives `sum_v e(G - v) + 2 e(G) = n e(G)`.  A hypomorphism
matches the cards edge-count by edge-count, so `e(G) = e(H)` as soon as `n >= 3`, and then
`deg v = e(G) - e(G - v) = e(H) - e(H - f v) = deg (f v)`.
-/

universe u

namespace OMA.R_mo_514260_R1.Proofs

private lemma degree_le_edges {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.degree v ≤ G.edgeFinset.card :=
  G.degree_le_card_edgeFinset v

private lemma sum_cards {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, (G.edgeFinset.card - G.degree v) + 2 * G.edgeFinset.card =
      Fintype.card V * G.edgeFinset.card := by
  have h : ∑ v : V, ((G.edgeFinset.card - G.degree v) + G.degree v) =
      ∑ _v : V, G.edgeFinset.card :=
    Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (degree_le_edges G v))
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at h
  simpa [Finset.sum_const, Finset.card_univ, mul_comm] using h

private lemma card_delete_eq {V W : Type u} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (f : V ≃ W)
    (hf : ∀ v : V, Nonempty (G.induce {w | w ≠ v} ≃g H.induce {w | w ≠ f v})) (v : V) :
    G.edgeFinset.card - G.degree v = H.edgeFinset.card - H.degree (f v) := by
  obtain ⟨φ⟩ := hf v
  have h1 := φ.card_edgeFinset_eq
  have a1 : (G.induce {w | w ≠ v}).edgeFinset.card = (G.deleteIncidenceSet v).edgeFinset.card :=
    SimpleGraph.card_edgeFinset_induce_compl_singleton G v
  have a2 : (H.induce {w | w ≠ f v}).edgeFinset.card =
      (H.deleteIncidenceSet (f v)).edgeFinset.card :=
    SimpleGraph.card_edgeFinset_induce_compl_singleton H (f v)
  rw [← SimpleGraph.card_edgeFinset_deleteIncidenceSet, ←
    SimpleGraph.card_edgeFinset_deleteIncidenceSet, ← a1, ← a2]
  exact h1

end OMA.R_mo_514260_R1.Proofs

theorem OMA.solution : OMA.R_mo_514260_R1.H1 := by
  intro V W _ _ _ _ G H _ _ f h3 hf v
  classical
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr f
  have hsum := OMA.R_mo_514260_R1.Proofs.sum_cards G
  have hsum' := OMA.R_mo_514260_R1.Proofs.sum_cards H
  have hreidx : ∑ w : W, (H.edgeFinset.card - H.degree w) =
      ∑ v : V, (H.edgeFinset.card - H.degree (f v)) :=
    (Equiv.sum_comp f (fun w => H.edgeFinset.card - H.degree w)).symm
  have hS : ∑ v : V, (G.edgeFinset.card - G.degree v) =
      ∑ v : V, (H.edgeFinset.card - H.degree (f v)) :=
    Finset.sum_congr rfl (fun u _ => OMA.R_mo_514260_R1.Proofs.card_delete_eq G H f hf u)
  rw [hreidx, ← hS] at hsum'
  rw [← hc] at hsum'
  have hE : G.edgeFinset.card = H.edgeFinset.card := by
    have hm : (Fintype.card V - 2) * G.edgeFinset.card =
        (Fintype.card V - 2) * H.edgeFinset.card := by
      rw [Nat.sub_mul, Nat.sub_mul]; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hm
  have hv := OMA.R_mo_514260_R1.Proofs.card_delete_eq G H f hf v
  have d1 := OMA.R_mo_514260_R1.Proofs.degree_le_edges G v
  have d2 := OMA.R_mo_514260_R1.Proofs.degree_le_edges H (f v)
  omega
