import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Triangle removal in the four-point line shadow graph

Given a nonempty family `F` of four-point lines on `T` where every active vertex lies
on at least `|T| / k` lines, double counting yields `|F| ≥ (3 / (4 * k ^ 2)) * |T| ^ 2`.
Picking one triangle per line gives a `3 / (4 * k ^ 2)`-far-from-triangle-free graph,
and subtracting at most `4 * |F| ≤ 4 * |T| ^ 2` collinear triangles yields cubically
many triangles supported by three distinct lines in `F`.
-/

-- Credit: @longvvy

namespace OMA.Proof.Erdos101_R3_H2_R10_H2_R3_H3_R2_H2_R1_H1

open EuclideanGeometry Finset SimpleGraph
open scoped Classical

private abbrev PlaneLine := AffineSubspace ℝ ℝ²

private noncomputable def pts (T : Finset ℝ²) (L : PlaneLine) : Finset ℝ² :=
  T.filter (fun a => a ∈ L)

private def shadowGraph (T : Finset ℝ²) (F : Finset PlaneLine) : SimpleGraph T where
  Adj a b := a.val ≠ b.val ∧ ∃ L ∈ F, a.val ∈ L ∧ b.val ∈ L
  symm := ⟨fun _ _ ⟨hne, L, hL, ha, hb⟩ => ⟨hne.symm, L, hL, hb, ha⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private lemma four_of_mem {T : Finset ℝ²} {L : PlaneLine}
    (h : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) : (pts T L).card = 4 := by
  have e : (↑(pts T L) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext x
    simp [pts, and_comm]
  rw [← Set.ncard_coe_finset, e]
  exact h.2

private lemma determines {T : Finset ℝ²} {L : PlaneLine}
    (h : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) : line[ℝ, a, b] = L := by
  obtain ⟨p, _, q, _, _, rfl⟩ := h.1
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hne

private lemma card_lines_le {T : Finset ℝ²} {F : Finset PlaneLine}
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    F.card ≤ T.card ^ 2 := by
  have hsub : F ⊆ (T ×ˢ T).image (fun p => line[ℝ, p.1, p.2]) := by
    intro L hL
    have hc : 1 < (pts T L).card := by rw [four_of_mem (hF L hL)]; decide
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hc
    rw [pts, mem_filter] at ha hb
    exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha.1, hb.1⟩,
      determines (hF L hL) ha.2 hb.2 hab⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, ← sq]

private lemma many_lines {k : ℕ} (hk : 0 < k) {T : Finset ℝ²} {F : Finset PlaneLine}
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (hne : F.Nonempty)
    (hdeg : ∀ p ∈ T, 0 < (F.filter (fun L => p ∈ L)).card →
      T.card ≤ k * (F.filter (fun L => p ∈ L)).card) :
    3 * T.card ^ 2 ≤ 4 * k ^ 2 * F.card := by
  let deg : ℝ² → ℕ := fun p => (F.filter (fun L => p ∈ L)).card
  let active := T.filter (fun p => 0 < deg p)
  obtain ⟨L₀, hL₀⟩ := hne
  have hL₀_pos : 0 < (pts T L₀).card := by rw [four_of_mem (hF L₀ hL₀)]; decide
  obtain ⟨p₀, hp₀⟩ := card_pos.mp hL₀_pos
  rw [pts, mem_filter] at hp₀
  have hp₀_deg_pos : 0 < deg p₀ := card_pos.mpr ⟨L₀, mem_filter.mpr ⟨hL₀, hp₀.2⟩⟩
  have hp₀_deg : T.card ≤ k * deg p₀ := hdeg p₀ hp₀.1 hp₀_deg_pos
  let F₀ := F.filter (fun L => p₀ ∈ L)
  have hdisj : (F₀ : Set PlaneLine).PairwiseDisjoint (fun L => (pts T L).erase p₀) := by
    intro L hL M hM hLM
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hqL hqM
    obtain ⟨hq_ne, hqL'⟩ := mem_erase.mp hqL
    obtain ⟨_, hqM'⟩ := mem_erase.mp hqM
    rw [pts, mem_filter] at hqL' hqM'
    have hL' : L ∈ F ∧ p₀ ∈ L := mem_filter.mp hL
    have hM' : M ∈ F ∧ p₀ ∈ M := mem_filter.mp hM
    have heq := (determines (hF L hL'.1) hL'.2 hqL'.2 hq_ne.symm).symm.trans
      (determines (hF M hM'.1) hM'.2 hqM'.2 hq_ne.symm)
    exact hLM heq
  have hsub_act : F₀.biUnion (fun L => (pts T L).erase p₀) ⊆ active := by
    intro q hq
    obtain ⟨L, hL, hqL⟩ := mem_biUnion.mp hq
    obtain ⟨_, hq_pts⟩ := mem_erase.mp hqL
    rw [pts, mem_filter] at hq_pts
    have hLF : L ∈ F := (mem_filter.mp hL).1
    exact mem_filter.mpr ⟨hq_pts.1, card_pos.mpr ⟨L, mem_filter.mpr ⟨hLF, hq_pts.2⟩⟩⟩
  have hact_lb : 3 * deg p₀ ≤ active.card := by
    calc
      3 * deg p₀ = ∑ _L ∈ F₀, 3 := by simp [deg, F₀, mul_comm]
      _ = ∑ L ∈ F₀, ((pts T L).erase p₀).card := by
        apply sum_congr rfl
        intro L hL
        have hLF : L ∈ F := (mem_filter.mp hL).1
        have hp₀_mem : p₀ ∈ pts T L := mem_filter.mpr ⟨hp₀.1, (mem_filter.mp hL).2⟩
        rw [card_erase_of_mem hp₀_mem, four_of_mem (hF L hLF)]
      _ = (F₀.biUnion (fun L => (pts T L).erase p₀)).card := (card_biUnion hdisj).symm
      _ ≤ active.card := card_le_card hsub_act
  have hT_act : 3 * T.card ≤ k * active.card := by
    calc
      3 * T.card ≤ 3 * (k * deg p₀) := Nat.mul_le_mul_left 3 hp₀_deg
      _ = k * (3 * deg p₀) := by ring
      _ ≤ k * active.card := Nat.mul_le_mul_left k hact_lb
  have hinc : ∑ p ∈ T, deg p = 4 * F.card := by
    calc
      ∑ p ∈ T, deg p = ∑ p ∈ T, ∑ L ∈ F, (if p ∈ L then 1 else 0) := by
        apply sum_congr rfl
        intro p _
        simp [deg, sum_boole]
      _ = ∑ L ∈ F, ∑ p ∈ T, (if p ∈ L then 1 else 0) := sum_comm
      _ = ∑ L ∈ F, (pts T L).card := by
        apply sum_congr rfl
        intro L _
        simp [pts, sum_boole]
      _ = ∑ _L ∈ F, 4 := sum_congr rfl (fun L hL => four_of_mem (hF L hL))
      _ = 4 * F.card := by simp [mul_comm]
  have hsum_act : active.card * T.card ≤ k * (4 * F.card) := by
    calc
      active.card * T.card = ∑ _p ∈ active, T.card := by simp
      _ ≤ ∑ p ∈ active, k * deg p := by
        apply sum_le_sum
        intro p hp
        exact hdeg p (mem_filter.mp hp).1 (mem_filter.mp hp).2
      _ = k * ∑ p ∈ active, deg p := by rw [← mul_sum]
      _ ≤ k * ∑ p ∈ T, deg p := by
        apply Nat.mul_le_mul_left k
        exact sum_le_sum_of_subset (filter_subset _ _)
      _ = k * (4 * F.card) := by rw [hinc]
  calc
    3 * T.card ^ 2 = (3 * T.card) * T.card := by ring
    _ ≤ (k * active.card) * T.card := Nat.mul_le_mul_right T.card hT_act
    _ = k * (active.card * T.card) := by ring
    _ ≤ k * (k * (4 * F.card)) := Nat.mul_le_mul_left k hsum_act
    _ = 4 * k ^ 2 * F.card := by ring

private lemma far_shadow {k : ℕ} (hk : 0 < k) {T : Finset ℝ²} {F : Finset PlaneLine}
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (hne : F.Nonempty)
    (hdeg : ∀ p ∈ T, 0 < (F.filter (fun L => p ∈ L)).card →
      T.card ≤ k * (F.filter (fun L => p ∈ L)).card) :
    (shadowGraph T F).FarFromTriangleFree (3 / (4 * (k : ℝ) ^ 2)) := by
  have pick : ∀ L ∈ F, ∃ t : Finset T, t.card = 3 ∧ ∀ x ∈ t, x.val ∈ L := by
    intro L hL
    have hc : (T.attach.filter fun x => x.val ∈ L).card = 4 := by
      rw [filter_attach (fun x => x ∈ L), card_map, card_attach]
      exact four_of_mem (hF L hL)
    obtain ⟨t, ht, h3⟩ := exists_subset_card_eq (show 3 ≤ _ from (by decide : 3 ≤ 4).trans hc.ge)
    exact ⟨t, h3, fun x hx => (mem_filter.mp (ht hx)).2⟩
  choose! tri size onLine using pick
  have unique : ∀ L ∈ F, ∀ M ∈ F, ∀ x ∈ tri L, x ∈ tri M →
      ∀ y ∈ tri L, y ∈ tri M → x ≠ y → L = M := by
    intro L hL M hM x hx hx' y hy hy' hxy
    have ne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    exact (determines (hF L hL) (onLine L hL x hx) (onLine L hL y hy) ne).symm.trans
      (determines (hF M hM) (onLine M hM x hx') (onLine M hM y hy') ne)
  refine farFromTriangleFree_of_disjoint_triangles (F.image tri) ?_ ?_ ?_
  · intro t ht
    obtain ⟨L, hL, rfl⟩ := mem_image.mp ht
    refine mem_cliqueFinset_iff.mpr ⟨?_, size L hL⟩
    intro x hx y hy hxy
    have ne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    exact ⟨ne, L, hL, onLine L hL x hx, onLine L hL y hy⟩
  · intro t ht s hs hts x hx y hy
    obtain ⟨L, hL, rfl⟩ := mem_image.mp ht
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hs
    by_contra hxy
    exact hts (congrArg tri (unique L hL M hM x hx.1 hx.2 y hy.1 hy.2 hxy))
  · have inj : Set.InjOn tri F := by
      intro L hL M hM he
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
        (show 1 < (tri L).card by rw [size L hL]; decide)
      exact unique L hL M hM x hx (he ▸ hx) y hy (he ▸ hy) hxy
    rw [card_image_of_injOn inj, Fintype.card_coe, Nat.cast_pow]
    have hmany : (3 : ℝ) * (T.card : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * (F.card : ℝ) := by
      exact_mod_cast many_lines hk hF hne hdeg
    have hk_pos : (0 : ℝ) < 4 * (k : ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    linarith only [hmany]

theorem solution_H1 : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2_H2_R1.H1 := by
  intro k hk
  let u : ℝ := 3 / (4 * (k : ℝ) ^ 2)
  have hu : 0 < u := by positivity
  let δ := triangleRemovalBound u
  have hδ : 0 < δ := triangleRemovalBound_pos hu
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / δ)
  obtain ⟨b, hb⟩ := exists_nat_gt (2 / δ)
  refine ⟨b, M, ?_⟩
  intro T F hTM _ hF hne hdeg
  let Good := (T ×ˢ (T ×ˢ T)).filter (fun t =>
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
    ∃ A ∈ F, ∃ B ∈ F, ∃ D ∈ F,
      A ≠ B ∧ B ≠ D ∧ D ≠ A ∧
      t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B ∧ t.2.2 ∈ D ∧ t.1 ∈ D)
  let forgetOrder : ℝ² × ℝ² × ℝ² → Finset T := fun q =>
    T.attach.filter fun x => x.val = q.1 ∨ x.val = q.2.1 ∨ x.val = q.2.2
  let collin := F.biUnion (fun L => (T.attach.filter (fun x => x.val ∈ L)).powersetCard 3)
  have hcover : (shadowGraph T F).cliqueFinset 3 ⊆ Good.image forgetOrder ∪ collin := by
    intro s hs
    obtain ⟨a, b', c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨hab_ne, A, hAF, haA, hbA⟩ := hab
    obtain ⟨hbc_ne, B, hBF, hbB, hcB⟩ := hbc
    obtain ⟨hca_ne, D, hDF, hcD, haD⟩ := hac.symm
    apply mem_union.mpr
    by_cases hdist : A ≠ B ∧ B ≠ D ∧ D ≠ A
    · left
      refine mem_image.mpr ⟨(a.val, b'.val, c.val), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨a.property, mem_product.mpr ⟨b'.property, c.property⟩⟩,
          hab_ne, hbc_ne, hca_ne, A, hAF, B, hBF, D, hDF, hdist.1, hdist.2.1, hdist.2.2,
          haA, hbA, hbB, hcB, hcD, haD⟩
      · ext x
        simp [forgetOrder]
    · right
      have hsame : (a.val ∈ A ∧ b'.val ∈ A ∧ c.val ∈ A) ∨
          (a.val ∈ B ∧ b'.val ∈ B ∧ c.val ∈ B) := by
        by_cases hAB : A = B
        · left; exact ⟨haA, hbA, hAB ▸ hcB⟩
        · by_cases hBD : B = D
          · right; exact ⟨hBD ▸ haD, hbB, hcB⟩
          · have hDA : D = A := by tauto
            left; exact ⟨haA, hbA, hDA ▸ hcD⟩
      have hbc' : b' ≠ c := fun h => hbc_ne (congrArg Subtype.val h)
      have hab' : a ≠ b' := fun h => hab_ne (congrArg Subtype.val h)
      have hca' : a ≠ c := fun h => hca_ne (congrArg Subtype.val h).symm
      rcases hsame with ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩
      · refine mem_biUnion.mpr ⟨A, hAF, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
        · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hbc']
          · simp [hab', hca']
      · refine mem_biUnion.mpr ⟨B, hBF, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
        · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hbc']
          · simp [hab', hca']
  have hcollin : collin.card ≤ 4 * T.card ^ 2 := by
    refine card_biUnion_le.trans ?_
    calc
      ∑ L ∈ F, ((T.attach.filter (fun x => x.val ∈ L)).powersetCard 3).card
          = ∑ _L ∈ F, 4 := by
            apply sum_congr rfl
            intro L hL
            have hc : (T.attach.filter (fun x => x.val ∈ L)).card = 4 := by
              rw [filter_attach (fun x => x ∈ L), card_map, card_attach]
              exact four_of_mem (hF L hL)
            rw [card_powersetCard, hc]
            decide
      _ = 4 * F.card := by simp [mul_comm]
      _ ≤ 4 * T.card ^ 2 := Nat.mul_le_mul_left 4 (card_lines_le hF)
  have hupper : ((shadowGraph T F).cliqueFinset 3).card ≤ Good.card + 4 * T.card ^ 2 :=
    (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le hcollin))
  have hlow := (far_shadow hk hF hne hdeg).le_card_cliqueFinset
  rw [Fintype.card_coe] at hlow
  have hhigh : (((shadowGraph T F).cliqueFinset 3).card : ℝ) ≤
      (Good.card : ℝ) + 4 * (T.card : ℝ) ^ 2 := by exact_mod_cast hupper
  have hTn : 8 ≤ (T.card : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (hM.le.trans (Nat.cast_le.mpr hTM))
  have hTsq : 8 * (T.card : ℝ) ^ 2 ≤ δ * (T.card : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right hTn (sq_nonneg (T.card : ℝ))
    linarith
  change δ * (T.card : ℝ) ^ 3 ≤ _ at hlow
  have hhalf : (δ / 2) * (T.card : ℝ) ^ 3 ≤ (Good.card : ℝ) := by
    linarith only [hlow, hhigh, hTsq]
  have hb_real : (2 : ℝ) ≤ (b : ℝ) * δ :=
    (div_le_iff₀ hδ).mp hb.le
  have hgoalR : (T.card : ℝ) ^ 3 ≤ (b : ℝ) * (Good.card : ℝ) := by
    have h1 : (T.card : ℝ) ^ 3 ≤ (b : ℝ) * ((δ / 2) * (T.card : ℝ) ^ 3) := by
      have hnn : 0 ≤ (T.card : ℝ) ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_right hb_real hnn
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg b))
  exact_mod_cast hgoalR

end OMA.Proof.Erdos101_R3_H2_R10_H2_R3_H3_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2_H2_R1.H1 :=
  OMA.Proof.Erdos101_R3_H2_R10_H2_R3_H3_R2_H2_R1_H1.solution_H1
