import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-! Triangle removal for transversal secants in four ordered strips. -/

-- Credit: @longvvy

open EuclideanGeometry Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

namespace TransversalSecants

noncomputable section

-- Project dense pairs onto their first coordinate and count the rich neighbors there.
lemma manyPairs {W A B : Finset ℝ²} (hA : A ⊆ W) (R : ℝ² → ℝ² → Prop)
    {δ : ℝ} (hd : 0 < δ) (hn : 0 < (W.card : ℝ))
    (h : δ * (W.card : ℝ) ^ 2 ≤ (((A ×ˢ A).filter fun pq => pq.1 ≠ pq.2 ∧
      δ * (W.card : ℝ) ≤ (B.filter (fun s => R pq.1 s ∧ R pq.2 s)).card).card : ℝ)) :
    δ ^ 2 * (W.card : ℝ) ^ 2 ≤ (((A ×ˢ B).filter fun ps => R ps.1 ps.2).card : ℝ) := by
  let D := (A ×ˢ A).filter fun pq => pq.1 ≠ pq.2 ∧
    δ * (W.card : ℝ) ≤ (B.filter (fun s => R pq.1 s ∧ R pq.2 s)).card
  let P := D.image Prod.fst
  let E := (A ×ˢ B).filter fun ps => R ps.1 ps.2
  have sub : D ⊆ P ×ˢ W := fun pq hpq => mem_product.mpr
    ⟨mem_image_of_mem _ hpq, hA (mem_product.mp (mem_filter.mp hpq).1).2⟩
  have hp : δ * (W.card : ℝ) ≤ P.card := by
    apply le_of_mul_le_mul_right _ hn
    rw [mul_assoc, ← sq]
    apply h.trans
    have e := card_le_card sub
    rw [card_product] at e
    exact_mod_cast e
  have pa : P ⊆ A := by
    intro p hP
    obtain ⟨pq, hD, rfl⟩ := mem_image.mp hP
    exact (mem_product.mp (mem_filter.mp hD).1).1
  have fib (p : ℝ²) (hP : p ∈ P) :
      δ * (W.card : ℝ) ≤ ((E.filter fun ps => ps.1 = p).card : ℝ) := by
    obtain ⟨pq, hD, rfl⟩ := mem_image.mp hP
    apply (mem_filter.mp hD).2.2.trans
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun s => (pq.1, s))
    · intro s hs
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨pa hP, (mem_filter.mp hs).1⟩, (mem_filter.mp hs).2.1⟩, rfl⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  have maps : Set.MapsTo Prod.fst (E : Set (ℝ² × ℝ²)) (A : Set ℝ²) :=
    fun _ he => (mem_product.mp (mem_filter.mp he).1).1
  calc
    _ = δ * (W.card : ℝ) * (δ * W.card) := by ring
    _ ≤ (P.card : ℝ) * (δ * W.card) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = ∑ _p ∈ P, δ * (W.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ P, ((E.filter fun ps => ps.1 = p).card : ℝ) := sum_le_sum fib
    _ ≤ ∑ p ∈ A, ((E.filter fun ps => ps.1 = p).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg pa (by intros; positivity)
    _ = (E.card : ℝ) := by rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]

abbrev PlaneLine := AffineSubspace ℝ ℝ²

def col (p s u : ℝ²) : Prop :=
  (s 0 - p 0) * (u 1 - p 1) = (s 1 - p 1) * (u 0 - p 0)

lemma onLine {p s u : ℝ²} (hps : p 0 < s 0) (h : col p s u) :
    u ∈ line[ℝ, p, s] := by
  unfold col at h
  have hn := sub_ne_zero.mpr hps.ne'
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(u 0 - p 0) / (s 0 - p 0), ?_⟩
  ext j
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith only [h]

def rich (W : Finset ℝ²) (a b c : ℝ) (p s : ℝ²) : Prop :=
  (∃ q ∈ W, a ≤ q 0 ∧ q 0 < b ∧ col p s q) ∧
  (∃ r ∈ W, b ≤ r 0 ∧ r 0 < c ∧ col p s r)

def pairs (W : Finset ℝ²) (a b c : ℝ) :=
  ((W.filter fun p => p 0 < a) ×ˢ (W.filter fun s => c ≤ s 0)).filter
    fun ps => rich W a b c ps.1 ps.2

def lines (W : Finset ℝ²) (a b c : ℝ) :=
  (pairs W a b c).image fun ps => line[ℝ, ps.1, ps.2]

def edge (W : Finset ℝ²) (a b c : ℝ) (x y : ℝ²) : Prop :=
  ∃ p ∈ W, ∃ q ∈ W, ∃ r ∈ W, ∃ s ∈ W,
    p 0 < a ∧ a ≤ q 0 ∧ q 0 < b ∧ b ≤ r 0 ∧ r 0 < c ∧ c ≤ s 0 ∧
    col p s q ∧ col p s r ∧ col p s x ∧ col p s y

def good (W : Finset ℝ²) (a b c : ℝ) :=
  ((W ×ˢ W) ×ˢ W).filter fun t =>
    let x := t.1.1
    let y := t.1.2
    let z := t.2
    x 0 < a ∧ a ≤ y 0 ∧ y 0 < b ∧ c ≤ z 0 ∧
    ¬ col x z y ∧ edge W a b c x y ∧ edge W a b c y z ∧ edge W a b c x z

lemma line_cap {S : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hlarge
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlarge)
  apply h (P : Set ℝ²) (Finset.coe_subset.mpr (hP.trans (Finset.filter_subset ..)))
    P.finite_toSet (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hP hp)).2
  exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩

variable {W : Finset ℝ²} {a b c : ℝ}

lemma multiplicity (hw : NonCollinearFor 5 (W : Set ℝ²)) (hac : a < c) (b : ℝ) :
    (pairs W a b c).card ≤ (lines W a b c).card * 12 := by
  let f := fun ps : ℝ² × ℝ² => line[ℝ, ps.1, ps.2]
  have maps : Set.MapsTo f ↑(pairs W a b c) ↑(lines W a b c) :=
    fun _ h => mem_image_of_mem f h
  rw [card_eq_sum_card_fiberwise maps]
  refine (sum_le_sum (g := fun _ => 12) ?_).trans (by simp)
  intro L hL
  obtain ⟨⟨x, y⟩, _, rfl⟩ := mem_image.mp hL
  let U := W.filter fun p => p ∈ line[ℝ, x, y]
  have sub : ((pairs W a b c).filter fun ps => f ps = line[ℝ, x, y]) ⊆ U.offDiag := by
    rintro ⟨p, s⟩ h
    obtain ⟨hps, he⟩ := mem_filter.mp h
    obtain ⟨hp, hs⟩ := mem_product.mp (mem_filter.mp hps).1
    obtain ⟨hpW, hpa⟩ := mem_filter.mp hp
    obtain ⟨hsW, hcs⟩ := mem_filter.mp hs
    change line[ℝ, p, s] = line[ℝ, x, y] at he
    refine mem_offDiag.mpr ⟨mem_filter.mpr ⟨hpW, ?_⟩, mem_filter.mpr ⟨hsW, ?_⟩,
      ne_of_apply_ne (fun z : ℝ² => z 0) ((hpa.trans hac).trans_le hcs).ne⟩
    · rw [← he]; exact left_mem_affineSpan_pair ..
    · rw [← he]; exact right_mem_affineSpan_pair ..
  apply (card_le_card sub).trans
  rw [offDiag_card]
  have hu : U.card ≤ 4 := line_cap hw x y
  interval_cases U.card <;> decide

lemma few (W : Finset ℝ²) (a b c : ℝ) : (lines W a b c).card ≤ W.card ^ 2 := by
  unfold lines pairs
  refine card_image_le.trans ((card_filter_le ..).trans ?_)
  rw [card_product, sq]
  exact Nat.mul_le_mul (card_filter_le ..) (card_filter_le ..)

structure Witness (a b c : ℝ) (t : W × W × W) (L : PlaneLine) : Prop where
  left : t.1.val 0 < a
  mid₁ : a ≤ t.2.1.val 0
  mid₂ : t.2.1.val 0 < b
  right : c ≤ t.2.2.val 0
  xy : line[ℝ, t.1.val, t.2.1.val] = L
  xz : line[ℝ, t.1.val, t.2.2.val] = L
  yz : line[ℝ, t.2.1.val, t.2.2.val] = L
  exy : edge W a b c t.1.val t.2.1.val
  exz : edge W a b c t.1.val t.2.2.val
  eyz : edge W a b c t.2.1.val t.2.2.val

lemma selectOne (hbc : b < c) (L : lines W a b c) :
    ∃ t : W × W × W, Witness a b c t L.val := by
  obtain ⟨⟨p, s⟩, hps, he⟩ := mem_image.mp L.property
  change line[ℝ, p, s] = L.val at he
  obtain ⟨hm, ⟨q, hq, haq, hqb, hcol⟩, r, hr, hbr, hrc, hcol'⟩ := mem_filter.mp hps
  obtain ⟨hp, hs⟩ := mem_product.mp hm
  obtain ⟨hpW, hpa⟩ := mem_filter.mp hp
  obtain ⟨hsW, hcs⟩ := mem_filter.mp hs
  have hpq : p 0 < q 0 := hpa.trans_le haq
  have hqs : q 0 < s 0 := (hqb.trans hbc).trans_le hcs
  have hqL := onLine (hpq.trans hqs) hcol
  have edges (x y : ℝ²) (hx : col p s x) (hy : col p s y) : edge W a b c x y :=
    ⟨p, hpW, q, hq, r, hr, s, hsW, hpa, haq, hqb, hbr, hrc, hcs, hcol, hcol', hx, hy⟩
  have cp : col p s p := by simp [col]
  have cs : col p s s := mul_comm _ _
  refine ⟨(⟨p, hpW⟩, ⟨q, hq⟩, ⟨s, hsW⟩), hpa, haq, hqb, hcs, ?_, he, ?_,
    edges p q cp hcol, edges p s cp cs, edges q s hcol cs⟩
  · exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p s)
      hqL (ne_of_apply_ne (fun z : ℝ² => z 0) hpq.ne)).trans he
  · exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hqL (right_mem_affineSpan_pair ℝ p s)
      (ne_of_apply_ne (fun z : ℝ² => z 0) hqs.ne)).trans he

structure Selection (a b c : ℝ) (T : Finset (W × W × W)) : Prop where
  valid : ∀ t ∈ T, Witness a b c t line[ℝ, t.1.val, t.2.2.val]
  unique : ∀ t ∈ T, ∀ u ∈ T,
    line[ℝ, t.1.val, t.2.2.val] = line[ℝ, u.1.val, u.2.2.val] → t = u

lemma selectAll (W : Finset ℝ²) (a : ℝ) (hbc : b < c) :
    ∃ T : Finset (W × W × W), Selection a b c T ∧ T.card = (lines W a b c).card := by
  choose pick hp using (selectOne (W := W) (a := a) hbc)
  have inj : Function.Injective pick := by
    intro l m he
    apply Subtype.ext
    rw [← (hp l).xz, ← (hp m).xz, he]
  refine ⟨(lines W a b c).attach.image pick, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨l, _, rfl⟩ := mem_image.mp ht
    rw [(hp l).xz]
    exact hp l
  · intro t ht u hu
    obtain ⟨l, _, rfl⟩ := mem_image.mp ht
    obtain ⟨m, _, rfl⟩ := mem_image.mp hu
    rw [(hp l).xz, (hp m).xz]
    exact fun he => congrArg pick (Subtype.ext he)
  · rw [card_image_of_injective _ inj, card_attach]

variable {T : Finset (W × W × W)}

lemma disjoint (h : Selection a b c T) : ExplicitDisjoint T where
  inj₀ := by
    intro x y z x' h₁ h₂
    exact congrArg Prod.fst (h.unique _ h₁ _ h₂
      ((h.valid _ h₁).yz.symm.trans (h.valid _ h₂).yz))
  inj₁ := by
    intro x y z y' h₁ h₂
    exact congrArg (fun t : W × W × W => t.2.1) (h.unique _ h₁ _ h₂ rfl)
  inj₂ := by
    intro x y z z' h₁ h₂
    exact congrArg (fun t : W × W × W => t.2.2) (h.unique _ h₁ _ h₂
      ((h.valid _ h₁).xy.symm.trans (h.valid _ h₂).xy))

def values (t : W × W × W) : (ℝ² × ℝ²) × ℝ² := ((t.1.val, t.2.1.val), t.2.2.val)

lemma values_injective : Function.Injective (values (W := W)) := by
  rintro ⟨p, q, s⟩ ⟨x, y, z⟩ he
  obtain ⟨hpq, hs⟩ := Prod.mk.inj he
  obtain ⟨hp, hq⟩ := Prod.mk.inj hpq
  exact Prod.ext (Subtype.ext hp) (Prod.ext (Subtype.ext hq) (Subtype.ext hs))

-- For a collinear clique, the xy and xz edges determine the same selected line.
lemma count (hbc : b < c) (h : Selection a b c T) :
    ((graph T).cliqueFinset 3).card ≤ (good W a b c).card + T.card := by
  let U := (univ : Finset (W × W × W)).filter fun t => values t ∈ good W a b c
  have bound : U.card ≤ (good W a b c).card := by
    apply card_le_card_of_injOn values
    · exact fun _ ht => (mem_filter.mp ht).2
    · exact values_injective.injOn
  have cover : (graph T).cliqueFinset 3 ⊆ (U ∪ T).map toTriangle := by
    intro s hs
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨x, y, z, he, hxy, hxz, hyz⟩ := graph_triple huv huw hvw
    obtain ⟨z', h₁⟩ := Graph.in₀₁_iff.mp hxy
    obtain ⟨y', h₂⟩ := Graph.in₀₂_iff.mp hxz
    obtain ⟨x', h₃⟩ := Graph.in₁₂_iff.mp hyz
    have p := h.valid _ h₁
    have r := h.valid _ h₂
    have q := h.valid _ h₃
    refine mem_map.mpr ⟨(x, y, z), mem_union.mpr ?_, he.trans (by ext v; simp)⟩
    by_cases hd : col x.val z.val y.val
    · right
      have lxy : x.val 0 < y.val 0 := p.left.trans_le p.mid₁
      have lxz : x.val 0 < z.val 0 := (lxy.trans (p.mid₂.trans hbc)).trans_le r.right
      have e : line[ℝ, x.val, y.val] = line[ℝ, x.val, z.val] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..)
          (onLine lxz hd) (ne_of_apply_ne (fun t : ℝ² => t 0) lxy.ne)
      have eq := h.unique _ h₁ _ h₂ (p.xy.symm.trans e)
      have ez : z' = z := congrArg (fun t : W × W × W => t.2.2) eq
      exact ez ▸ h₁
    · left
      exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_product.mpr ⟨x.property, y.property⟩, z.property⟩, p.left, p.mid₁, p.mid₂,
          r.right, hd, p.exy, q.eyz, r.exz⟩⟩
  refine (card_le_card cover).trans ?_
  rw [card_map]
  exact (card_union_le _ _).trans (Nat.add_le_add_right bound _)

end

end TransversalSecants

open TransversalSecants

lemma TransversalSecants.finish {W : Finset ℝ²} {a b c δ : ℝ}
    (hw : NonCollinearFor 5 (W : Set ℝ²)) (hab : a < b) (hbc : b < c)
    (hd : 0 < δ) (hp : δ ^ 2 * (W.card : ℝ) ^ 2 ≤ (pairs W a b c).card)
    (hn : 2 / triangleRemovalBound (δ ^ 2 / 108) < (W.card : ℝ)) :
    triangleRemovalBound (δ ^ 2 / 108) / 2 * (W.card : ℝ) ^ 3 ≤ (good W a b c).card := by
  let κ := triangleRemovalBound (δ ^ 2 / 108)
  have hk : 0 < κ := triangleRemovalBound_pos (by positivity)
  change 2 / κ < (W.card : ℝ) at hn
  change κ / 2 * (W.card : ℝ) ^ 3 ≤ ((good W a b c).card : ℝ)
  have hm : ((pairs W a b c).card : ℝ) ≤ (lines W a b c).card * (12 : ℝ) := by
    exact_mod_cast multiplicity hw (hab.trans hbc) b
  obtain ⟨T, ht, size⟩ := selectAll W a hbc
  let _ := TransversalSecants.disjoint ht
  have far : (graph T).FarFromTriangleFree (δ ^ 2 / 108) := by
    apply TripartiteFromTriangles.farFromTriangleFree
    rw [size, Fintype.card_coe, Nat.cast_pow, Nat.cast_add, Nat.cast_add]
    linarith only [hp, hm]
  have low := far.le_card_cliqueFinset
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Nat.cast_add, Nat.cast_add] at low
  have upper := TransversalSecants.count hbc ht
  rw [size] at upper
  have high : (((graph T).cliqueFinset 3).card : ℝ) ≤
      (good W a b c).card + (W.card : ℝ) ^ 2 := by
    exact_mod_cast upper.trans (Nat.add_le_add_left (few W a b c) _)
  have bound := mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp hn.le) (sq_nonneg (W.card : ℝ))
  change κ * ((W.card : ℝ) + (W.card + W.card : ℝ)) ^ 3 ≤ _ at low
  linarith only [low, high, bound, sq_nonneg (W.card : ℝ)]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro δ hd
  let κ := triangleRemovalBound (δ ^ 2 / 108)
  have hk : 0 < κ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / κ)
  refine ⟨κ / 2, by positivity, N, ?_⟩
  intro W hW hw a b c hab hbc A B passes rich' col' edge' triangles h
  have hn : 2 / κ < (W.card : ℝ) := hN.trans_le (Nat.cast_le.mpr hW)
  have hp : δ ^ 2 * (W.card : ℝ) ^ 2 ≤ (pairs W a b c).card := by
    refine manyPairs (B := B) (filter_subset (fun p : ℝ² => p 0 < a) W)
      (rich W a b c) hd (lt_trans (by positivity) hn) ?_
    refine h.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro pq hpq
    obtain ⟨hm, hne, hf⟩ := mem_filter.mp hpq
    refine mem_filter.mpr ⟨hm, hne, hf.trans (Nat.cast_le.mpr (card_le_card ?_))⟩
    intro s hs
    exact mem_filter.mpr (mem_filter.mp hs)
  refine (TransversalSecants.finish hw hab hbc hd hp hn).trans
    (Nat.cast_le.mpr (card_le_card ?_))
  intro t ht
  exact mem_filter.mpr (mem_filter.mp ht)
