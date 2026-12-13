import OMAReductions.R_mo_510284_R1

-- Step mo-510284.R1.H1: hypothesis H1 of reduction mo-510284.R1
-- Credit: @longvvy

/-!
# Row-transition automaton characterization of rectangle polyomino tilings

We prove `OMA.R_mo_510284_R1.H1`: for any finite tile `p` contained in `[-r, r]²` and any
rectangle of positive width `w ≤ h`, `p` tiles `rectangle (w, h)` if and only if there is a
sequence of bounded row-occupation masks `mask 0 = ∅, ..., mask h = ∅` inside `rectangle (w, 2*r)`
such that each row `j < h` is filled by a disjoint tiled batch `add j ⊆ rectangle (w, 2*r + 1)`
leaving `mask (j + 1)` shifted up by one row.
-/

namespace MO510284H1

open OMA.S_mo_510284 RectangleFrontier
open scoped Classical

private def vshift (v : ℤ) (z : Cell) : Cell := (z.1, z.2 + v)

private lemma mem_image_vshift {v : ℤ} {s : Finset Cell} {z : Cell} :
    z ∈ s.image (vshift v) ↔ vshift (-v) z ∈ s := by
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    simpa [vshift] using hw
  · intro hz
    exact Finset.mem_image.mpr ⟨vshift (-v) z, hz, by rcases z with ⟨x, y⟩; simp [vshift]⟩

private lemma vshift_place (sw fx fy : Bool) (o : Cell) (v : ℤ) (z : Cell) :
    vshift v (place sw fx fy o z) = place sw fx fy (o.1, o.2 + v) z := by
  rcases o with ⟨ox, oy⟩
  rcases z with ⟨zx, zy⟩
  cases sw <;> cases fx <;> cases fy <;> simp [vshift, place] <;> omega

private lemma tiles_vshift {p a : Finset Cell} (h : Tiles p a) (v : ℤ) :
    Tiles p (a.image (vshift v)) := by
  obtain ⟨pieces, rfl, hsep, hform⟩ := h
  refine ⟨pieces.image (fun s => s.image (vshift v)), ?_, ?_, ?_⟩
  · ext z
    rw [Finset.mem_biUnion, mem_image_vshift, Finset.mem_biUnion]
    constructor
    · rintro ⟨s, hs, hzs⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨t, ht, mem_image_vshift.mp hzs⟩
    · rintro ⟨t, ht, hzt⟩
      exact ⟨t.image (vshift v), Finset.mem_image_of_mem _ ht, mem_image_vshift.mpr hzt⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hs₁
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hs₂
    have htne : t₁ ≠ t₂ := fun heq => hne (heq ▸ rfl)
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    exact Finset.disjoint_left.mp (hsep t₁ ht₁ t₂ ht₂ htne)
      (mem_image_vshift.mp hz₁) (mem_image_vshift.mp hz₂)
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨sw, fx, fy, o, rfl⟩ := hform t ht
    refine ⟨sw, fx, fy, (o.1, o.2 + v), ?_⟩
    rw [Finset.image_image]
    exact Finset.image_congr fun z _ => vshift_place sw fx fy o v z

private lemma tiles_empty (p : Finset Cell) : Tiles p ∅ :=
  ⟨∅, by simp, by simp, by simp⟩

private lemma tiles_of_empty_tile {region : Finset Cell} (h : Tiles ∅ region) :
    region = ∅ := by
  obtain ⟨pieces, rfl, _, hform⟩ := h
  ext z
  simp only [Finset.mem_biUnion, id_eq, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro a ha hz
  obtain ⟨sw, fx, fy, o, rfl⟩ := hform a ha
  simp at hz

private lemma tiles_union_disjoint {p a b : Finset Cell}
    (ha : Tiles p a) (hb : Tiles p b) (hd : Disjoint a b) : Tiles p (a ∪ b) := by
  obtain ⟨fa, rfl, hsepa, hforma⟩ := ha
  obtain ⟨fb, rfl, hsepb, hformb⟩ := hb
  have hsub_a : ∀ s ∈ fa, s ⊆ fa.biUnion id := fun s hs => Finset.subset_biUnion_of_mem id hs
  have hsub_b : ∀ t ∈ fb, t ⊆ fb.biUnion id := fun t ht => Finset.subset_biUnion_of_mem id ht
  refine ⟨fa ∪ fb, ?_, ?_, ?_⟩
  · rw [Finset.union_biUnion]
  · intro s hs t ht hne
    rcases Finset.mem_union.mp hs with hsa | hsb <;>
      rcases Finset.mem_union.mp ht with hta | htb
    · exact hsepa s hsa t hta hne
    · exact Disjoint.mono (hsub_a s hsa) (hsub_b t htb) hd
    · exact (Disjoint.mono (hsub_a t hta) (hsub_b s hsb) hd).symm
    · exact hsepb s hsb t htb hne
  · intro s hs
    rcases Finset.mem_union.mp hs with hsa | hsb
    · exact hforma s hsa
    · exact hformb s hsb

private lemma piece_y_span {p a : Finset Cell} {r : ℕ}
    (hext : ∀ z ∈ p, |z.1| ≤ (r : ℤ) ∧ |z.2| ≤ (r : ℤ))
    (hcong : ∃ sw fx fy o, a = p.image (place sw fx fy o))
    {c₁ c₂ : Cell} (hc₁ : c₁ ∈ a) (hc₂ : c₂ ∈ a) :
    c₁.2 - c₂.2 ≤ 2 * (r : ℤ) := by
  obtain ⟨sw, fx, fy, ⟨ox, oy⟩, rfl⟩ := hcong
  obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hc₁
  obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hc₂
  have h1 := hext z₁ hz₁
  have h2 := hext z₂ hz₂
  have h1x := abs_le.mp h1.1
  have h1y := abs_le.mp h1.2
  have h2x := abs_le.mp h2.1
  have h2y := abs_le.mp h2.2
  cases sw <;> cases fx <;> cases fy <;> simp [place] <;> omega

private lemma rect_succ_eq (w k : ℕ) :
    rectangle (w, k) ∪ (rectangle (w, 1)).image (vshift (k : ℤ)) = rectangle (w, k + 1) := by
  ext z
  simp only [Finset.mem_union, mem_rect, mem_image_vshift, vshift]
  omega

private lemma tiles_of_accept {p : Finset Cell} {r w h : ℕ}
    (mask : ℕ → Finset Cell) (h0 : mask 0 = ∅) (hh : mask h = ∅)
    (hstep : ∀ j < h, mask j ⊆ rectangle (w, 2 * r) ∧ mask (j + 1) ⊆ rectangle (w, 2 * r) ∧
      ∃ add ⊆ rectangle (w, 2 * r + 1), Tiles p add ∧ Disjoint (mask j) add ∧
        mask j ∪ add = rectangle (w, 1) ∪ (mask (j + 1)).image (fun c : Cell => (c.1, c.2 + 1))) :
    Tiles p (rectangle (w, h)) := by
  have hind : ∀ k ≤ h, Tiles p (rectangle (w, k) ∪ (mask k).image (vshift (k : ℤ))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hr0 : rectangle (w, 0) = ∅ := by
        ext z; simp only [mem_rect, Finset.notMem_empty, iff_false]; omega
      rw [hr0, h0, Finset.image_empty, Finset.empty_union]
      exact tiles_empty p
    | succ k ih =>
      intro hk1
      have hk : k < h := by omega
      obtain ⟨_, _, add, hadd_sub, hadd_tiles, hdisj, heq⟩ := hstep k hk
      have hA_tiles : Tiles p (add.image (vshift (k : ℤ))) := tiles_vshift hadd_tiles (k : ℤ)
      have hdisj_all :
          Disjoint (rectangle (w, k) ∪ (mask k).image (vshift (k : ℤ)))
            (add.image (vshift (k : ℤ))) := by
        refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
          have h1 := mem_rect.mp hz₁
          have h2 := mem_rect.mp (hadd_sub (mem_image_vshift.mp hz₂))
          simp only [vshift] at h2
          omega
        · refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
          exact Finset.disjoint_left.mp hdisj
            (mem_image_vshift.mp hz₁) (mem_image_vshift.mp hz₂)
      have hunion_tiles := tiles_union_disjoint (ih (by omega)) hA_tiles hdisj_all
      have hset :
          (rectangle (w, k) ∪ (mask k).image (vshift (k : ℤ))) ∪ add.image (vshift (k : ℤ)) =
            rectangle (w, k + 1) ∪ (mask (k + 1)).image (vshift ((k + 1 : ℕ) : ℤ)) := by
        rw [Finset.union_assoc, ← Finset.image_union, heq, Finset.image_union,
          ← Finset.union_assoc, rect_succ_eq]
        congr 1
        rw [Finset.image_image]
        refine Finset.image_congr fun z _ => ?_
        rcases z with ⟨x, y⟩
        exact Prod.ext rfl (by simp only [Function.comp_apply, vshift, Nat.cast_add, Nat.cast_one]; omega)
      rwa [hset] at hunion_tiles
  have hfull := hind h le_rfl
  rw [hh, Finset.image_empty, Finset.union_empty] at hfull
  exact hfull

private lemma accept_of_tiles {p : Finset Cell} {r w h : ℕ}
    (hext : ∀ z ∈ p, |z.1| ≤ (r : ℤ) ∧ |z.2| ≤ (r : ℤ))
    (hp : p.Nonempty) (htiled : Tiles p (rectangle (w, h))) :
    ∃ mask : ℕ → Finset Cell, mask 0 = ∅ ∧ mask h = ∅ ∧
      ∀ j < h, mask j ⊆ rectangle (w, 2 * r) ∧ mask (j + 1) ⊆ rectangle (w, 2 * r) ∧
        ∃ add ⊆ rectangle (w, 2 * r + 1), Tiles p add ∧ Disjoint (mask j) add ∧
          mask j ∪ add = rectangle (w, 1) ∪
            (mask (j + 1)).image (fun c : Cell => (c.1, c.2 + 1)) := by
  obtain ⟨pieces, hcover, hsep, hform⟩ := htiled
  have hpiece_sub : ∀ a ∈ pieces, a ⊆ rectangle (w, h) := fun a ha => by
    rw [← hcover]
    exact Finset.subset_biUnion_of_mem id ha
  have hpiece_ne : ∀ a ∈ pieces, a.Nonempty := fun a ha => by
    obtain ⟨sw, fx, fy, o, rfl⟩ := hform a ha
    exact hp.image _
  let minRow (a : Finset Cell) : ℕ :=
    if ha : a.Nonempty then (a.image (fun c : Cell => c.2.toNat)).min' (ha.image _) else 0
  have hminRow_le : ∀ a ∈ pieces, ∀ c ∈ a, (minRow a : ℤ) ≤ c.2 := by
    intro a ha c hc
    have hne := hpiece_ne a ha
    have hrect := mem_rect.mp (hpiece_sub a ha hc)
    have hle : minRow a ≤ c.2.toNat := by
      simp only [minRow, dif_pos hne]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hc)
    omega
  have hminRow_att : ∀ a ∈ pieces, ∃ c₀ ∈ a, c₀.2 = (minRow a : ℤ) := by
    intro a ha
    have hne := hpiece_ne a ha
    have hmem : minRow a ∈ a.image (fun c : Cell => c.2.toNat) := by
      simp only [minRow, dif_pos hne]
      exact Finset.min'_mem _ _
    obtain ⟨c₀, hc₀, heq⟩ := Finset.mem_image.mp hmem
    have hrect := mem_rect.mp (hpiece_sub a ha hc₀)
    exact ⟨c₀, hc₀, by omega⟩
  let Plt (j : ℕ) : Finset (Finset Cell) := pieces.filter (fun a => minRow a < j)
  let Peq (j : ℕ) : Finset (Finset Cell) := pieces.filter (fun a => minRow a = j)
  let mask (j : ℕ) : Finset Cell :=
    (((Plt j).biUnion id).filter (fun c => (j : ℤ) ≤ c.2)).image (vshift (-(j : ℤ)))
  let add (j : ℕ) : Finset Cell :=
    ((Peq j).biUnion id).image (vshift (-(j : ℤ)))
  have hmem_mask : ∀ j z, z ∈ mask j ↔
      (j : ℤ) ≤ (vshift (j : ℤ) z).2 ∧
        ∃ a ∈ pieces, minRow a < j ∧ vshift (j : ℤ) z ∈ a := by
    intro j z
    simp only [mask, mem_image_vshift, neg_neg, Finset.mem_filter, Finset.mem_biUnion,
      id_eq, Plt]
    constructor
    · rintro ⟨⟨a, ⟨ha, hlt⟩, hza⟩, hge⟩
      exact ⟨hge, a, ha, hlt, hza⟩
    · rintro ⟨hge, a, ha, hlt, hza⟩
      exact ⟨⟨a, ⟨ha, hlt⟩, hza⟩, hge⟩
  have hmem_add : ∀ j z, z ∈ add j ↔
      ∃ a ∈ pieces, minRow a = j ∧ vshift (j : ℤ) z ∈ a := by
    intro j z
    simp only [add, mem_image_vshift, neg_neg, Finset.mem_biUnion, id_eq, Peq, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, heq⟩, hza⟩
      exact ⟨a, ha, heq, hza⟩
    · rintro ⟨a, ha, heq, hza⟩
      exact ⟨a, ⟨ha, heq⟩, hza⟩
  have hmask_sub : ∀ j, mask j ⊆ rectangle (w, 2 * r) := by
    intro j z hz
    obtain ⟨hge, a, ha, hlt, hza⟩ := (hmem_mask j z).mp hz
    have hrect := mem_rect.mp (hpiece_sub a ha hza)
    obtain ⟨c₀, hc₀, hc₀eq⟩ := hminRow_att a ha
    have hspan := piece_y_span hext (hform a ha) hza hc₀
    simp only [vshift] at hge hrect hspan
    refine mem_rect.mpr ?_
    omega
  refine ⟨mask, ?_, ?_, ?_⟩
  · ext z
    simp only [hmem_mask, Finset.notMem_empty, iff_false]
    rintro ⟨_, _, _, hlt, _⟩
    omega
  · ext z
    simp only [hmem_mask, Finset.notMem_empty, iff_false]
    rintro ⟨hge, a, ha, _, hza⟩
    have hrect := mem_rect.mp (hpiece_sub a ha hza)
    omega
  · intro j hj
    refine ⟨hmask_sub j, hmask_sub (j + 1), add j, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨a, ha, heq, hza⟩ := (hmem_add j z).mp hz
      have hrect := mem_rect.mp (hpiece_sub a ha hza)
      have hge := hminRow_le a ha _ hza
      obtain ⟨c₀, hc₀, hc₀eq⟩ := hminRow_att a ha
      have hspan := piece_y_span hext (hform a ha) hza hc₀
      simp only [vshift] at hrect hge hspan
      refine mem_rect.mpr ?_
      omega
    · refine tiles_vshift ?_ (-(j : ℤ))
      refine ⟨Peq j, rfl, ?_, ?_⟩
      · intro a ha b hb hne
        exact hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
      · intro a ha
        exact hform a (Finset.mem_filter.mp ha).1
    · refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
      obtain ⟨_, a₁, ha₁, hlt, hza₁⟩ := (hmem_mask j z).mp hz₁
      obtain ⟨a₂, ha₂, heq, hza₂⟩ := (hmem_add j z).mp hz₂
      have hne : a₁ ≠ a₂ := fun h => by subst h; omega
      exact Finset.disjoint_left.mp (hsep a₁ ha₁ a₂ ha₂ hne) hza₁ hza₂
    · ext z
      have hmem_next : z ∈ (mask (j + 1)).image (fun c : Cell => (c.1, c.2 + 1)) ↔
          ((j + 1 : ℕ) : ℤ) ≤ (vshift (j : ℤ) z).2 ∧
            ∃ a ∈ pieces, minRow a < j + 1 ∧ vshift (j : ℤ) z ∈ a := by
        have himg : (mask (j + 1)).image (fun c : Cell => (c.1, c.2 + 1)) =
            (mask (j + 1)).image (vshift 1) := rfl
        rw [himg, mem_image_vshift, hmem_mask]
        have hsh : vshift ((j + 1 : ℕ) : ℤ) (vshift (-1) z) = vshift (j : ℤ) z := by
          rcases z with ⟨x, y⟩
          exact Prod.ext rfl (by simp only [vshift, Nat.cast_add, Nat.cast_one]; omega)
        rw [hsh]
      simp only [Finset.mem_union, hmem_mask, hmem_add, mem_rect, hmem_next]
      constructor
      · rintro (⟨hge, a, ha, hlt, hza⟩ | ⟨a, ha, heq, hza⟩)
        · have hrect := mem_rect.mp (hpiece_sub a ha hza)
          simp only [vshift] at hge hrect ⊢
          by_cases hz0 : z.2 = 0
          · left; omega
          · right; exact ⟨by omega, a, ha, by omega, hza⟩
        · have hrect := mem_rect.mp (hpiece_sub a ha hza)
          have hge := hminRow_le a ha _ hza
          simp only [vshift] at hrect hge ⊢
          by_cases hz0 : z.2 = 0
          · left; omega
          · right; exact ⟨by omega, a, ha, by omega, hza⟩
      · rintro (hrect1 | ⟨hge1, a, ha, hlt1, hza⟩)
        · have hcz : vshift (j : ℤ) z ∈ rectangle (w, h) := by
            refine mem_rect.mpr ?_
            simp only [vshift]
            omega
          rw [← hcover] at hcz
          obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp hcz
          have hminle := hminRow_le a ha _ hza
          simp only [vshift] at hminle
          by_cases hlt : minRow a < j
          · left; exact ⟨by simp only [vshift]; omega, a, ha, hlt, hza⟩
          · right; exact ⟨a, ha, by omega, hza⟩
        · by_cases hlt : minRow a < j
          · left; exact ⟨by simp only [vshift] at hge1 ⊢; omega, a, ha, hlt, hza⟩
          · right; exact ⟨a, ha, by omega, hza⟩

end MO510284H1

theorem OMA.solution : OMA.R_mo_510284_R1.H1 := by
  intro p r hext
  dsimp only
  intro w h hw hwh
  rcases p.eq_empty_or_nonempty with rfl | hp
  · constructor
    · rintro ⟨mask, h0, _, hstep⟩
      obtain ⟨_, _, add, _, hadd_tiles, _, heq⟩ := hstep 0 (by omega)
      have hadd_empty : add = ∅ := MO510284H1.tiles_of_empty_tile hadd_tiles
      rw [h0, hadd_empty, Finset.empty_union] at heq
      have hmem : ((0 : ℤ), (0 : ℤ)) ∈ OMA.S_mo_510284.rectangle (w, 1) :=
        RectangleFrontier.mem_rect.mpr (by dsimp; omega)
      have hmem' : ((0 : ℤ), (0 : ℤ)) ∈ (∅ : Finset OMA.S_mo_510284.Cell) := by
        rw [heq]
        exact Finset.mem_union_left _ hmem
      simp at hmem'
    · intro ht
      have hemp := MO510284H1.tiles_of_empty_tile ht
      have hmem : ((0 : ℤ), (0 : ℤ)) ∈ OMA.S_mo_510284.rectangle (w, h) :=
        RectangleFrontier.mem_rect.mpr (by dsimp; omega)
      rw [hemp] at hmem
      simp at hmem
  · constructor
    · rintro ⟨mask, h0, hh, hstep⟩
      exact MO510284H1.tiles_of_accept mask h0 hh hstep
    · intro ht
      exact MO510284H1.accept_of_tiles hext hp ht
