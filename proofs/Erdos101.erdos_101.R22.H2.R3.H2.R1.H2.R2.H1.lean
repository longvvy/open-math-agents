import OMAReductions.R_Erdos101_erdos_101_R22_H2_R3_H2_R1_H2_R2

-- Credit: @longvvy

/-!
# Encoding 4-strip transversals by their extreme points

Every 4-point line meeting the four strips `(-∞, a)`, `[a, b)`, `[b, c)`, `[c, +∞)`
has distinct points `p₁` in the first strip and `p₄` in the fourth strip, so it is
uniquely determined as `line[ℝ, p₁, p₄]` with `(p₁, p₄) ∈ E`.
-/

namespace OMA.Proof.Erdos101_R22_H2_R3_H2_R1_H2_R2_H1

open EuclideanGeometry
open scoped Classical

private lemma line_eq_of_mem_of_ne {u v p q : ℝ²} (hp : p ∈ line[ℝ, u, v])
    (hq : q ∈ line[ℝ, u, v]) (hpq : p ≠ q) : line[ℝ, p, q] = line[ℝ, u, v] := by
  apply le_antisymm
  · exact affineSpan_le.mpr (Set.pair_subset hp hq)
  · have hdir : (line[ℝ, u, v]).direction = ℝ ∙ (u -ᵥ v) := by
      rw [direction_affineSpan, vectorSpan_pair]
    have hpq_dir : p -ᵥ q ∈ ℝ ∙ (u -ᵥ v) := by
      rw [← hdir]
      exact AffineSubspace.vsub_mem_direction hp hq
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hpq_dir
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hpq (vsub_eq_zero_iff_eq.mp hc.symm)
    have huv_dir : u -ᵥ v ∈ (line[ℝ, p, q]).direction := by
      have hp_mem : p ∈ line[ℝ, p, q] := mem_affineSpan ℝ (Set.mem_insert _ _)
      have hq_mem : q ∈ line[ℝ, p, q] :=
        mem_affineSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hpq_mem : p -ᵥ q ∈ (line[ℝ, p, q]).direction :=
        AffineSubspace.vsub_mem_direction hp_mem hq_mem
      have heq : u -ᵥ v = c⁻¹ • (p -ᵥ q) := by
        rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [heq]
      exact Submodule.smul_mem _ _ hpq_mem
    intro x hx
    have hu_mem : u ∈ line[ℝ, u, v] := mem_affineSpan ℝ (Set.mem_insert _ _)
    have hxu_dir : x -ᵥ u ∈ ℝ ∙ (u -ᵥ v) := by
      rw [← hdir]
      exact AffineSubspace.vsub_mem_direction hx hu_mem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hxu_dir
    have hxp_dir : x -ᵥ p ∈ (line[ℝ, p, q]).direction := by
      have hp_u : p -ᵥ u ∈ (line[ℝ, p, q]).direction := by
        have hpu : p -ᵥ u ∈ ℝ ∙ (u -ᵥ v) := by
          rw [← hdir]
          exact AffineSubspace.vsub_mem_direction hp hu_mem
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hpu
        rw [← hs]
        exact Submodule.smul_mem _ _ huv_dir
      have hxu : x -ᵥ u ∈ (line[ℝ, p, q]).direction := by
        rw [← ht]
        exact Submodule.smul_mem _ _ huv_dir
      have hsub : x -ᵥ p = (x -ᵥ u) - (p -ᵥ u) := by
        rw [vsub_sub_vsub_cancel_right]
      rw [hsub]
      exact Submodule.sub_mem _ hxu hp_u
    have hp_mem : p ∈ line[ℝ, p, q] := mem_affineSpan ℝ (Set.mem_insert _ _)
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hxp_dir hp_mem

theorem solution_H1 : OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1_H2_R2.H1 := by
  intro T f a b c hab hbc
  dsimp only
  let E := (T ×ˢ T).filter (fun e => f e.1 < a ∧ c ≤ f e.2 ∧
    (∃ p ∈ T, p ∈ line[ℝ, e.1, e.2] ∧ a ≤ f p ∧ f p < b) ∧
    (∃ p ∈ T, p ∈ line[ℝ, e.1, e.2] ∧ b ≤ f p ∧ f p < c))
  let S : Set (AffineSubspace ℝ ℝ²) :=
    {L ∈ linesWithPointsFor 4 (T : Set ℝ²) |
      (∃ p ∈ T, p ∈ L ∧ f p < a) ∧
      (∃ p ∈ T, p ∈ L ∧ a ≤ f p ∧ f p < b) ∧
      (∃ p ∈ T, p ∈ L ∧ b ≤ f p ∧ f p < c) ∧
      (∃ p ∈ T, p ∈ L ∧ c ≤ f p)}
  let img := E.image (fun e => line[ℝ, e.1, e.2])
  have hsub : S ⊆ (img : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    rcases hL with ⟨hL_lines, ⟨p₁, hp₁T, hp₁L, hp₁a⟩, ⟨p₂, hp₂T, hp₂L, hp₂ab⟩,
      ⟨p₃, hp₃T, hp₃L, hp₃bc⟩, ⟨p₄, hp₄T, hp₄L, hp₄c⟩⟩
    obtain ⟨⟨u, hu, v, hv, huv, rfl⟩, -⟩ := hL_lines
    have hp14 : p₁ ≠ p₄ := by
      intro h
      rw [h] at hp₁a
      linarith
    have hline : line[ℝ, p₁, p₄] = line[ℝ, u, v] := line_eq_of_mem_of_ne hp₁L hp₄L hp14
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr ⟨(p₁, p₄), ?_, hline⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁T, hp₄T⟩, hp₁a, hp₄c, ?_, ?_⟩
    · exact ⟨p₂, hp₂T, hline ▸ hp₂L, hp₂ab⟩
    · exact ⟨p₃, hp₃T, hline ▸ hp₃L, hp₃bc⟩
  have hcard : S.ncard ≤ E.card := by
    calc
      S.ncard ≤ (img : Set (AffineSubspace ℝ ℝ²)).ncard :=
        Set.ncard_le_ncard hsub img.finite_toSet
      _ = img.card := Set.ncard_coe_finset img
      _ ≤ E.card := Finset.card_image_le
  exact Nat.cast_le.mpr hcard

end OMA.Proof.Erdos101_R22_H2_R3_H2_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1_H2_R2.H1 :=
  OMA.Proof.Erdos101_R22_H2_R3_H2_R1_H2_R2_H1.solution_H1
