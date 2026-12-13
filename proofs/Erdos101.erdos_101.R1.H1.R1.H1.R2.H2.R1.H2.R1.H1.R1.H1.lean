import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @longvvy

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1`

Each line `L ∈ G'` belongs to `linesWithPointsFor 4 T`, so `L` is a 1-dimensional affine
subspace in `ℝ²`. Every ordered pair `(p, q)` of distinct points in `V ∩ L` uniquely
determines `L = affineSpan ℝ {p, q}`. Since each `L ∈ G'` contains at least 3 points of `V`,
it contributes at least `3 * 2 = 6` disjoint ordered pairs in `V.offDiag`, yielding
`6 * G'.card ≤ V.card * (V.card - 1)`.
-/

open EuclideanGeometry

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ affineSpan ℝ ({a, b} : Set ℝ²)) (hq : q ∈ affineSpan ℝ ({a, b} : Set ℝ²)) :
    affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) := by
  have hle : affineSpan ℝ ({p, q} : Set ℝ²) ≤ affineSpan ℝ ({a, b} : Set ℝ²) :=
    affineSpan_le.mpr (Set.insert_subset_iff.mpr ⟨hp, Set.singleton_subset_iff.mpr hq⟩)
  have hdir_le : (affineSpan ℝ ({p, q} : Set ℝ²)).direction ≤
      (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
    AffineSubspace.direction_le hle
  have hfin_pq : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]
  have hfin_ab : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℝ²)).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hab)]
  have hdir_eq : (affineSpan ℝ ({p, q} : Set ℝ²)).direction =
      (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hfin_pq.trans hfin_ab.symm)
  exact AffineSubspace.ext_of_direction_eq hdir_eq
    ⟨p, mem_affineSpan ℝ (Set.mem_insert p _), hp⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro T V G' hlines hcard
  let pairs (L : AffineSubspace ℝ ℝ²) : Finset (ℝ² × ℝ²) :=
    (V.filter (fun p => p ∈ L)).offDiag
  have hsub : G'.biUnion pairs ⊆ V.offDiag := by
    intro xy hxy
    rcases Finset.mem_biUnion.mp hxy with ⟨L, _, hLxy⟩
    rcases Finset.mem_offDiag.mp hLxy with ⟨hx, hy, hne⟩
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1, hne⟩
  have hdisj : (G' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro xy h1 h2
    rcases Finset.mem_offDiag.mp h1 with ⟨hx1, hy1, hxy⟩
    rcases Finset.mem_offDiag.mp h2 with ⟨hx2, hy2, _⟩
    have hL₁_mem := hlines L₁ hL₁
    have hL₂_mem := hlines L₂ hL₂
    rcases hL₁_mem.1 with ⟨a₁, _, b₁, _, hab₁, rfl⟩
    rcases hL₂_mem.1 with ⟨a₂, _, b₂, _, hab₂, rfl⟩
    have e1 := affineSpan_pair_eq_of_mem hab₁ hxy (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hy1).2
    have e2 := affineSpan_pair_eq_of_mem hab₂ hxy (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hy2).2
    exact hne (e1.symm.trans e2)
  have hsum_le : ∑ L ∈ G', (pairs L).card ≤ V.offDiag.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hterm : ∀ L ∈ G', 6 ≤ (pairs L).card := by
    intro L hL
    have hc := hcard L hL
    dsimp [pairs]
    rw [Finset.offDiag_card, ← Nat.mul_sub_one]
    have hc1 : 2 ≤ (V.filter (fun p => p ∈ L)).card - 1 := by omega
    exact le_trans (by norm_num) (Nat.mul_le_mul hc hc1)
  have hleft : 6 * G'.card ≤ ∑ L ∈ G', (pairs L).card := by
    calc 6 * G'.card = ∑ _L ∈ G', 6 := by simp [mul_comm]
      _ ≤ ∑ L ∈ G', (pairs L).card := Finset.sum_le_sum hterm
  have hoff : V.offDiag.card = V.card * (V.card - 1) := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one]
  omega
