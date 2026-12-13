import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-! Triangle removal on three labeled copies of the sample. -/

-- Credit: @longvvy

open EuclideanGeometry Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

namespace CommonSecants

noncomputable section

abbrev PlaneLine := AffineSubspace ℝ ℝ²

def secants (S : Finset ℝ²) := S.offDiag.image fun p => line[ℝ, p.1, p.2]

def common (S : Finset ℝ²) (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ) :=
  secants (S.filter fun p => f p < t) ∩ secants (S.filter fun p => t < f p)

def det (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

def good (S : Finset ℝ²) (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ) :=
  (S ×ˢ S ×ˢ S).filter fun q =>
    f q.1 < t ∧ f q.2.1 < t ∧ t < f q.2.2 ∧ det q.1 q.2.1 q.2.2 ≠ 0 ∧
    line[ℝ, q.1, q.2.1] ∈ common S f t ∧
    line[ℝ, q.1, q.2.2] ∈ common S f t ∧
    line[ℝ, q.2.1, q.2.2] ∈ common S f t

lemma onLine {a b c : ℝ²} (hne : a ≠ b) (h : det a b c = 0) :
    c ∈ line[ℝ, a, b] := by
  unfold det at h
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have coord : ∃ i : Fin 2, b i - a i ≠ 0 := by
    by_contra! he
    exact hne (by ext i; exact (sub_eq_zero.mp (he i)).symm)
  obtain ⟨i, hi⟩ := coord
  refine ⟨(c i - a i) / (b i - a i), ?_⟩
  ext j
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith only [h]

variable {S : Finset ℝ²} {f : ℝ² →ₗ[ℝ] ℝ} {t : ℝ}

structure Witness (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ) (q : S × S × S) (l : PlaneLine) : Prop where
  left₁ : f q.1.val < t
  left₂ : f q.2.1.val < t
  right : t < f q.2.2.val
  ne : q.1.val ≠ q.2.1.val
  ab : line[ℝ, q.1.val, q.2.1.val] = l
  ac : line[ℝ, q.1.val, q.2.2.val] = l
  bc : line[ℝ, q.2.1.val, q.2.2.val] = l

lemma selectOne (l : common S f t) : ∃ q : S × S × S, Witness f t q l.val := by
  obtain ⟨hl, hr⟩ := mem_inter.mp l.property
  obtain ⟨⟨a, b⟩, hab, e⟩ := mem_image.mp hl
  obtain ⟨⟨c, d⟩, hcd, e'⟩ := mem_image.mp hr
  obtain ⟨ha, hb, hn⟩ := mem_offDiag.mp hab
  obtain ⟨haS, ha'⟩ := mem_filter.mp ha
  obtain ⟨hbS, hb'⟩ := mem_filter.mp hb
  obtain ⟨hcS, hc'⟩ := mem_filter.mp (mem_offDiag.mp hcd).1
  change line[ℝ, a, b] = l.val at e
  change line[ℝ, c, d] = l.val at e'
  have hc : c ∈ line[ℝ, a, b] := by
    rw [e, ← e']
    exact left_mem_affineSpan_pair ..
  refine ⟨(⟨a, haS⟩, ⟨b, hbS⟩, ⟨c, hcS⟩), ha', hb', hc', hn, e, ?_, ?_⟩
  · exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a b) hc
      (ne_of_apply_ne f (ha'.trans hc').ne)).trans e
  · exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ a b) hc
      (ne_of_apply_ne f (hb'.trans hc').ne)).trans e

structure Selection (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ) (T : Finset (S × S × S)) : Prop where
  valid : ∀ q ∈ T, Witness f t q line[ℝ, q.1.val, q.2.1.val]
  support : ∀ q ∈ T, line[ℝ, q.1.val, q.2.1.val] ∈ common S f t
  unique : ∀ q ∈ T, ∀ r ∈ T,
    line[ℝ, q.1.val, q.2.1.val] = line[ℝ, r.1.val, r.2.1.val] → q = r

lemma selectAll (S : Finset ℝ²) (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ) :
    ∃ T : Finset (S × S × S), Selection f t T ∧ T.card = (common S f t).card := by
  choose pick hp using (selectOne (S := S) (f := f) (t := t))
  have inj : Function.Injective pick := by
    intro l m he
    apply Subtype.ext
    rw [← (hp l).ab, ← (hp m).ab, he]
  refine ⟨(common S f t).attach.image pick, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨l, _, rfl⟩ := mem_image.mp hq
    rw [(hp l).ab]
    exact hp l
  · intro q hq
    obtain ⟨l, _, rfl⟩ := mem_image.mp hq
    rw [(hp l).ab]
    exact l.property
  · intro q hq r hr
    obtain ⟨l, _, rfl⟩ := mem_image.mp hq
    obtain ⟨m, _, rfl⟩ := mem_image.mp hr
    rw [(hp l).ab, (hp m).ab]
    exact fun he => congrArg pick (Subtype.ext he)
  · rw [card_image_of_injective _ inj, card_attach]

variable {T : Finset (S × S × S)}

lemma disjoint (h : Selection f t T) : ExplicitDisjoint T where
  inj₀ := by
    intro a b c a' h₁ h₂
    exact congrArg Prod.fst (h.unique _ h₁ _ h₂
      ((h.valid _ h₁).bc.symm.trans (h.valid _ h₂).bc))
  inj₁ := by
    intro a b c b' h₁ h₂
    exact congrArg (fun q : S × S × S => q.2.1) (h.unique _ h₁ _ h₂
      ((h.valid _ h₁).ac.symm.trans (h.valid _ h₂).ac))
  inj₂ := by
    intro a b c c' h₁ h₂
    exact congrArg (fun q : S × S × S => q.2.2) (h.unique _ h₁ _ h₂ rfl)

def values (q : S × S × S) : ℝ² × ℝ² × ℝ² := (q.1.val, q.2.1.val, q.2.2.val)

lemma values_injective : Function.Injective (values (S := S)) := by
  rintro ⟨a, b, c⟩ ⟨x, y, z⟩ he
  obtain ⟨ha, hb, hc⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  exact Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb) (Subtype.ext hc))

-- A collinear triangle has the same supporting line on its first two edges,
-- so both edges came from the very same selected triple.
lemma count (h : Selection f t T) :
    ((graph T).cliqueFinset 3).card ≤ (good S f t).card + T.card := by
  let U := (univ : Finset (S × S × S)).filter fun q => values q ∈ good S f t
  have bound : U.card ≤ (good S f t).card := by
    apply card_le_card_of_injOn values
    · exact fun _ hq => (mem_filter.mp hq).2
    · exact values_injective.injOn
  have cover : (graph T).cliqueFinset 3 ⊆ (U ∪ T).map toTriangle := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a, b, c, he, hab, hac, hbc⟩ := graph_triple hxy hxz hyz
    obtain ⟨c', h₁⟩ := Graph.in₀₁_iff.mp hab
    obtain ⟨b', h₂⟩ := Graph.in₀₂_iff.mp hac
    obtain ⟨a', h₃⟩ := Graph.in₁₂_iff.mp hbc
    have p := h.valid _ h₁
    have r := h.valid _ h₂
    have w := h.valid _ h₃
    refine mem_map.mpr ⟨(a, b, c), mem_union.mpr ?_, he.trans (by ext v; simp)⟩
    by_cases hd : det a.val b.val c.val = 0
    · right
      have e : line[ℝ, a.val, c.val] = line[ℝ, a.val, b.val] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..)
          (onLine p.ne hd) (ne_of_apply_ne f (p.left₁.trans r.right).ne)
      have eq := h.unique _ h₁ _ h₂ (e.symm.trans r.ac)
      have ec : c' = c := congrArg (fun q : S × S × S => q.2.2) eq
      exact ec ▸ h₁
    · left
      refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_product.mpr
        ⟨a.property, mem_product.mpr ⟨b.property, c.property⟩⟩, p.left₁, p.left₂,
          r.right, hd, h.support (a, b, c') h₁, ?_, ?_⟩⟩
      · exact r.ac.symm ▸ h.support _ h₂
      · exact w.bc.symm ▸ h.support _ h₃
  refine (card_le_card cover).trans ?_
  rw [card_map]
  exact (card_union_le _ _).trans (Nat.add_le_add_right bound _)

lemma few (S : Finset ℝ²) (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ) :
    (common S f t).card ≤ S.card ^ 2 := by
  unfold common secants
  refine (card_le_card (inter_subset_left ..)).trans (card_image_le.trans ?_)
  rw [offDiag_card, sq]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (card_filter_le ..) (card_filter_le ..))

end

end CommonSecants

open CommonSecants

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H2_R1.H1 := by
  intro ε hε
  let δ := triangleRemovalBound (ε / 9)
  have hδ : 0 < δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine ⟨δ / 2, by positivity, N, ?_⟩
  intro S f t hS _ _ _ _ _ hd
  change ε * (S.card : ℝ) ^ 2 ≤ (common S f t).card at hd
  change δ / 2 * (S.card : ℝ) ^ 3 ≤ ((good S f t).card : ℝ)
  obtain ⟨T, h, size⟩ := selectAll S f t
  let _ := CommonSecants.disjoint h
  have far : (graph T).FarFromTriangleFree (ε / 9) := by
    apply TripartiteFromTriangles.farFromTriangleFree
    rw [size, Fintype.card_coe, Nat.cast_pow, Nat.cast_add, Nat.cast_add]
    linarith only [hd]
  have low := far.le_card_cliqueFinset
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Nat.cast_add, Nat.cast_add] at low
  have upper := CommonSecants.count h
  rw [size] at upper
  have high : (((graph T).cliqueFinset 3).card : ℝ) ≤
      (good S f t).card + (S.card : ℝ) ^ 2 := by
    exact_mod_cast upper.trans (Nat.add_le_add_left (few S f t) _)
  have hn : 2 ≤ (S.card : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (hN.le.trans (Nat.cast_le.mpr hS))
  have bound := mul_le_mul_of_nonneg_right hn (sq_nonneg (S.card : ℝ))
  change δ * ((S.card : ℝ) + (S.card + S.card : ℝ)) ^ 3 ≤ _ at low
  linarith only [low, high, bound, sq_nonneg (S.card : ℝ)]
