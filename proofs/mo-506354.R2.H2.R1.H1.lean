import OMAReductions.R_mo_506354_R2_H2_R1

-- Credit: @longvvy
/-!
# Maximal range-disjoint subfamily for `mo-506354.R2.H2.R1.H1`

A point-countable uncountable family `T ⊆ (Fin n → X)` admits an uncountable
subfamily `U ⊆ T` whose members have pairwise disjoint ranges: apply Zorn's
lemma to the poset of pairwise range-disjoint subfamilies of `T`; if a
maximal one `U` were countable, the union of its ranges would be countable,
so by point-countability only countably many rows of `T` could meet it,
leaving a row outside `U` that strictly extends `U`.
-/

namespace OMA.P_mo_506354_R2_H2_R1_H1

open Set

theorem solution : OMA.R_mo_506354_R2_H2_R1.H1 := by
  intro X n T hT hfib
  have hn : n ≠ 0 := by
    intro h0
    subst h0
    exact hT (Set.to_countable T)
  let Disj (U : Set (Fin n → X)) : Prop :=
    U ⊆ T ∧ ∀ f ∈ U, ∀ g ∈ U, f ≠ g → ∀ i j, f i ≠ g j
  let S : Set (Set (Fin n → X)) := {U | Disj U}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · exact sUnion_subset fun s hs => (hc hs).1
    · intro f hf g hg hne i j
      obtain ⟨s₁, hs₁, hfs₁⟩ := hf
      obtain ⟨s₂, hs₂, hgs₂⟩ := hg
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2 f (h12 hfs₁) g hgs₂ hne i j
      · exact (hc hs₁).2 f hfs₁ g (h21 hgs₂) hne i j
  obtain ⟨U, hU, hmax⟩ := zorn_subset S hchain
  refine ⟨U, hU.1, ?_, hU.2⟩
  intro hUc
  let R : Set X := ⋃ f ∈ U, range f
  have hRc : R.Countable := hUc.biUnion fun f _ => countable_range f
  let Bad : Set (Fin n → X) := ⋃ x ∈ R, ⋃ i : Fin n, {g ∈ T | g i = x}
  have hBadc : Bad.Countable :=
    hRc.biUnion fun x _ => countable_iUnion fun i => hfib i x
  have hne_diff : (T \ Bad).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    exact hT (hBadc.mono h)
  obtain ⟨g, hgT, hgBad⟩ := hne_diff
  have hgU : g ∉ U := by
    intro hmem
    have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    apply hgBad
    refine mem_biUnion (mem_biUnion hmem (mem_range_self i0)) ?_
    exact mem_iUnion.mpr ⟨i0, hgT, rfl⟩
  have hdisj_g : ∀ f ∈ U, ∀ i j, f i ≠ g j := by
    intro f hf i j heq
    apply hgBad
    refine mem_biUnion (mem_biUnion hf ⟨i, rfl⟩) ?_
    exact mem_iUnion.mpr ⟨j, hgT, heq.symm⟩
  have hU' : insert g U ∈ S := by
    refine ⟨insert_subset hgT hU.1, ?_⟩
    intro a ha b hb hab i j
    rcases ha with rfl | haU <;> rcases hb with rfl | hbU
    · exact (hab rfl).elim
    · exact (hdisj_g b hbU j i).symm
    · exact hdisj_g a haU i j
    · exact hU.2 a haU b hbU hab i j
  have hsub : insert g U ⊆ U := hmax hU' (subset_insert g U)
  exact hgU (hsub (mem_insert g U))

end OMA.P_mo_506354_R2_H2_R1_H1

theorem OMA.solution : OMA.R_mo_506354_R2_H2_R1.H1 :=
  OMA.P_mo_506354_R2_H2_R1_H1.solution
