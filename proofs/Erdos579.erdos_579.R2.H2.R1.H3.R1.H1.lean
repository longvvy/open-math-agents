import OMAReductions.R_Erdos579_erdos_579_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @longvvy

/-! Proof of the 4-core peeling lemma `OMA.R_Erdos579_erdos_579_R2_H2_R1_H3_R1.H1`. -/

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R2_H2_R1_H3_R1.H1 := by
  classical
  intro n G A
  have hpeel :
      ∃ (A' : Finset (Fin n)) (c : Fin n → Fin 4),
        A' ⊆ A ∧
        (∀ x ∈ A', 4 ≤ (A'.filter (fun a => G.Adj x a)).card) ∧
        (∀ x ∈ A \ A', ∀ y ∈ A \ A', G.Adj x y → c x ≠ c y) := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases h : ∀ x ∈ A, 4 ≤ (A.filter (fun a => G.Adj x a)).card
      · refine ⟨A, fun _ => 0, Finset.Subset.rfl, h, ?_⟩
        intro x hx
        simp at hx
      · push Not at h
        obtain ⟨v, hvA, hvdeg⟩ := h
        let B := A.erase v
        have hBA : B ⊂ A := Finset.erase_ssubset hvA
        obtain ⟨A', c, hA'B, hdeg', hcol'⟩ := ih B hBA
        have hA'A : A' ⊆ A := hA'B.trans (Finset.erase_subset v A)
        let N := (B \ A').filter (fun a => G.Adj v a)
        have hNsub : N ⊆ A.filter (fun a => G.Adj v a) := by
          intro a ha
          simp only [N, Finset.mem_filter, Finset.mem_sdiff] at ha ⊢
          exact ⟨Finset.mem_of_mem_erase ha.1.1, ha.2⟩
        let used := N.image c
        have hused_lt : used.card < (Finset.univ : Finset (Fin 4)).card := by
          have h1 : used.card ≤ N.card := Finset.card_image_le
          have h2 : N.card ≤ (A.filter (fun a => G.Adj v a)).card := Finset.card_le_card hNsub
          have h3 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
          omega
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        let c' : Fin n → Fin 4 := Function.update c v k
        refine ⟨A', c', hA'A, hdeg', ?_⟩
        intro x hx y hy hxy
        have hmem : ∀ z ∈ A \ A', z = v ∨ z ∈ B \ A' := by
          intro z hz
          simp only [B, Finset.mem_sdiff, Finset.mem_erase] at hz ⊢
          by_cases hzv : z = v
          · left; exact hzv
          · right; exact ⟨⟨hzv, hz.1⟩, hz.2⟩
        rcases hmem x hx with hx | hxB <;> rcases hmem y hy with hy | hyB
        · rw [hx, hy] at hxy
          exact (G.loopless.irrefl _ hxy).elim
        · have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyB).1).1
          rw [hx] at hxy ⊢
          simp only [c', Function.update_self, Function.update_of_ne hyv]
          intro heq
          exact hk (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyB, hxy⟩, heq.symm⟩)
        · have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxB).1).1
          rw [hy] at hxy ⊢
          simp only [c', Function.update_self, Function.update_of_ne hxv]
          intro heq
          exact hk (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxB, hxy.symm⟩, heq⟩)
        · have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxB).1).1
          have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyB).1).1
          simp only [c', Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hcol' x hxB y hyB hxy
  obtain ⟨A', c, hA'A, hdeg, hcol⟩ := hpeel
  refine ⟨A', hA'A, ?_, hdeg⟩
  let I : Fin 4 → Finset (Fin n) := fun k => (A \ A').filter (fun x => c x = k)
  have hpart : (A \ A').card = ∑ k : Fin 4, (I k).card := by
    simpa [I] using Finset.card_eq_sum_card_fiberwise (f := c) (s := A \ A') (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  rw [hpart]
  calc
    ∑ k : Fin 4, (I k).card ≤ ∑ _k : Fin 4, G.indepNum := by
      apply Finset.sum_le_sum
      intro k _
      have hind : G.IsIndepSet (I k : Set (Fin n)) := by
        rw [SimpleGraph.isIndepSet_iff]
        intro x hx y hy _ hxy
        simp only [I, Finset.mem_coe, Finset.mem_filter] at hx hy
        exact hcol x hx.1 y hy.1 hxy (hx.2.trans hy.2.symm)
      exact hind.card_le_indepNum
    _ = 4 * G.indepNum := by simp
