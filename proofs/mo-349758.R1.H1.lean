import OMAReductions.R_mo_349758_R1
import Mathlib

-- Step mo-349758.R1.H1: hypothesis H1 of reduction mo-349758.R1 (greedy bound chi <= Delta + 1)
-- Credit: @longvvy

/-!
Greedy colouring: for every finset `s` of vertices there is a map `f : V → Fin (Δ + 1)` that is a
proper colouring on `s`.  Induct on `s`; to add a vertex `a`, the coloured neighbours of `a` use at
most `deg a ≤ Δ` colours, so one of the `Δ + 1` colours is free for `a`.
-/

namespace OMA.R_mo_349758_R1.Proofs

open SimpleGraph

private lemma greedy_aux {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) :
    ∃ f : V → Fin (G.maxDegree + 1), ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → f u ≠ f v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨f, hf⟩ := ih
    have hcard : (Finset.image f (G.neighborFinset a ∩ s)).card < Fintype.card (Fin (G.maxDegree + 1)) := by
      calc (Finset.image f (G.neighborFinset a ∩ s)).card
          ≤ (G.neighborFinset a ∩ s).card := Finset.card_image_le
        _ ≤ (G.neighborFinset a).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree a := (G.card_neighborFinset_eq_degree a)
        _ ≤ G.maxDegree := G.degree_le_maxDegree a
        _ < Fintype.card (Fin (G.maxDegree + 1)) := by simp
    obtain ⟨c, hc⟩ : ∃ c : Fin (G.maxDegree + 1), c ∉ Finset.image f (G.neighborFinset a ∩ s) := by
      by_contra hcon
      have hcon : ∀ x : Fin (G.maxDegree + 1), x ∈ Finset.image f (G.neighborFinset a ∩ s) :=
        fun x => by_contra fun h => hcon ⟨x, h⟩
      have : Finset.image f (G.neighborFinset a ∩ s) = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true]; exact hcon x
      rw [this, Finset.card_univ] at hcard
      exact lt_irrefl _ hcard
    refine ⟨Function.update f a c, ?_⟩
    have key : ∀ v ∈ s, G.Adj a v → c ≠ f v := by
      intro v hv hav hcv
      apply hc
      rw [Finset.mem_image]
      exact ⟨v, by simp [hav, hv], hcv.symm⟩
    intro u hu v hv huv
    rw [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact absurd huv (G.loopless.irrefl _)
    · have hne : u ≠ v := fun h => ha (h ▸ hv)
      simp only [Function.update_self, Function.update_of_ne hne.symm]
      exact key v hv huv
    · have hne : v ≠ u := fun h => ha (h ▸ hu)
      simp only [Function.update_self, Function.update_of_ne hne.symm]
      exact (key u hu huv.symm).symm
    · have hne1 : u ≠ a := fun h => ha (h ▸ hu)
      have hne2 : v ≠ a := fun h => ha (h ▸ hv)
      simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
      exact hf u hu v hv huv

end OMA.R_mo_349758_R1.Proofs

theorem OMA.solution : OMA.R_mo_349758_R1.H1 := by
  intro V _ _ G _
  obtain ⟨f, hf⟩ := OMA.R_mo_349758_R1.Proofs.greedy_aux G Finset.univ
  exact ⟨SimpleGraph.Coloring.mk f (fun {u v} huv => hf u (Finset.mem_univ _) v (Finset.mem_univ _) huv)⟩
