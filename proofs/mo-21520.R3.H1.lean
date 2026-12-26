import OMAReductions.R_mo_21520_R3
import Mathlib

-- Credit: @longvvy
/-!
# Proof of mo-21520.R3.H1 (Kupavskii–Shubin Theorem 1.1(ii))

We formalize the uniform case of Andrey Kupavskii and Yakov Shubin,
"A unified complete t-intersection theorem for multiply intersecting families"
(arXiv:2612.36093), for all `r ≥ 2`, `1 ≤ t ≤ k ≤ n`, and `2*k + 3 ≤ n + t + r`.

Working with complements `D_m = [m] \ X` for a uniformly random `k`-set `X`,
every step is expressed as an exact finite count over `Finset` and `Equiv.Perm`
with no measure theory or real analysis:
- Shifting and downset closure (`admissible_rightShift_downset`).
- Base case `t ≤ m ≤ t + r` (`base_bound`).
- Consecutive Frankl family comparison and monotonicity (`B_diff_eq`, `B_monotone_of_gt`).
- Random projection coupling via permutations (`perm_expectation`, `mixed_claim`).
- Pure prefixes, minimal marked-set deletion, admissibility (`pure_of_complete`,
  `survive_pure`, `admissible_H`), double-counting gain bound (`gain_double_count`),
  and the projection lemma (`projection_lemma`).
- Strong induction on `m` yields `OMA.solution`.
-/

namespace MO21520R3H1

open OMA.S_mo_21520

/-! ### 1. Basic definitions and set operations -/

def admissible (r t m : ℕ) (G : Finset (Finset (Fin m))) : Prop :=
  ∀ a : Fin r → Finset (Fin m), (∀ j, a j ∈ G) → (Finset.univ.biUnion a).card ≤ m - t

def isRightShifted {m : ℕ} (G : Finset (Finset (Fin m))) : Prop :=
  ∀ A ∈ G, ∀ x y : Fin m, x < y → x ∈ A → y ∉ A → insert y (A.erase x) ∈ G

def isDownset {m : ℕ} (G : Finset (Finset (Fin m))) : Prop :=
  ∀ A ∈ G, ∀ B, B ⊆ A → B ∈ G

def proj {m n : ℕ} (hm : m ≤ n) (X : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun x => Fin.castLE hm x ∈ X

def suff {N m : ℕ} (X : Finset (Fin m)) : Finset (Fin (m - N)) :=
  Finset.univ.filter fun z => ⟨N + z.val, by omega⟩ ∈ X

def embedPrefix {N m : ℕ} (hNm : N ≤ m) (P : Finset (Fin N)) : Finset (Fin m) :=
  P.map (Fin.castLEEmb hNm)

def embedSuffixEmb (N m : ℕ) (hNm : N ≤ m) : Fin (m - N) ↪ Fin m where
  toFun z := ⟨N + z.val, by omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

lemma embedSuffixEmb_apply {N m : ℕ} (hNm : N ≤ m) (z : Fin (m - N)) :
    embedSuffixEmb N m hNm z = ⟨N + z.val, by omega⟩ := rfl

lemma embedSuffixEmb_val {N m : ℕ} (hNm : N ≤ m) (z : Fin (m - N)) :
    (embedSuffixEmb N m hNm z).val = N + z.val := rfl

def embedSuffix {N m : ℕ} (hNm : N ≤ m) (A : Finset (Fin (m - N))) : Finset (Fin m) :=
  A.map (embedSuffixEmb N m hNm)

def joinSet {N m : ℕ} (hNm : N ≤ m) (P : Finset (Fin N)) (A : Finset (Fin (m - N))) :
    Finset (Fin m) :=
  embedPrefix hNm P ∪ embedSuffix hNm A

def restrictS {N m n : ℕ} (hmn : m ≤ n) (s : Finset (Fin (n - N))) : Finset (Fin (m - N)) :=
  Finset.univ.filter fun z => Fin.castLE (by omega) z ∈ s

def prefixFam {N m : ℕ} (hNm : N ≤ m) (G : Finset (Finset (Fin m))) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun P => embedPrefix hNm P ∈ G

lemma mem_proj {m n : ℕ} (hm : m ≤ n) {X : Finset (Fin n)} {x : Fin m} :
    x ∈ proj hm X ↔ Fin.castLE hm x ∈ X := by
  simp [proj]

lemma mem_suff {N m : ℕ} {X : Finset (Fin m)} {z : Fin (m - N)} :
    z ∈ suff (N := N) X ↔ ⟨N + z.val, by omega⟩ ∈ X := by
  simp [suff]

lemma mem_embedPrefix {N m : ℕ} (hNm : N ≤ m) {P : Finset (Fin N)} {x : Fin m} :
    x ∈ embedPrefix hNm P ↔ ∃ h : x.val < N, ⟨x.val, h⟩ ∈ P := by
  simp only [embedPrefix, Finset.mem_map, Fin.coe_castLEEmb]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.isLt, ha⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x.val, h⟩, hx, Fin.ext rfl⟩

lemma mem_embedSuffix {N m : ℕ} (hNm : N ≤ m) {A : Finset (Fin (m - N))} {x : Fin m} :
    x ∈ embedSuffix hNm A ↔ ∃ h : N ≤ x.val, ⟨x.val - N, by omega⟩ ∈ A := by
  simp only [embedSuffix, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨by rw [embedSuffixEmb_val]; omega, ?_⟩
    have : (⟨(embedSuffixEmb N m hNm a).val - N, by rw [embedSuffixEmb_val]; omega⟩ : Fin (m - N)) = a :=
      Fin.ext (show (embedSuffixEmb N m hNm a).val - N = a.val by rw [embedSuffixEmb_val]; omega)
    rwa [this]
  · rintro ⟨h, hx⟩
    have hlt : x.val - N < m - N := by omega
    exact ⟨⟨x.val - N, hlt⟩, hx, Fin.ext (show (embedSuffixEmb N m hNm ⟨x.val - N, hlt⟩).val = x.val by
      rw [embedSuffixEmb_val]; dsimp; omega)⟩

lemma disjoint_embedPrefix_embedSuffix {N m : ℕ} (hNm : N ≤ m)
    (P : Finset (Fin N)) (A : Finset (Fin (m - N))) :
    Disjoint (embedPrefix hNm P) (embedSuffix hNm A) := by
  rw [Finset.disjoint_left]
  intro x hp hs
  obtain ⟨h1, _⟩ := (mem_embedPrefix hNm).mp hp
  obtain ⟨h2, _⟩ := (mem_embedSuffix hNm).mp hs
  omega

lemma card_joinSet {N m : ℕ} (hNm : N ≤ m) (P : Finset (Fin N)) (A : Finset (Fin (m - N))) :
    (joinSet hNm P A).card = P.card + A.card := by
  unfold joinSet
  rw [Finset.card_union_of_disjoint (disjoint_embedPrefix_embedSuffix hNm P A),
    embedPrefix, Finset.card_map, embedSuffix, Finset.card_map]

lemma proj_joinSet {N m : ℕ} (hNm : N ≤ m) (P : Finset (Fin N)) (A : Finset (Fin (m - N))) :
    proj hNm (joinSet hNm P A) = P := by
  ext x
  simp only [mem_proj, joinSet, Finset.mem_union, mem_embedPrefix hNm, mem_embedSuffix hNm]
  constructor
  · rintro (⟨h, hx⟩ | ⟨h, _⟩)
    · simpa using hx
    · have := x.isLt; simp at h; omega
  · intro hx
    exact Or.inl ⟨x.isLt, by simpa using hx⟩

lemma suff_joinSet {N m : ℕ} (hNm : N ≤ m) (P : Finset (Fin N)) (A : Finset (Fin (m - N))) :
    suff (N := N) (joinSet hNm P A) = A := by
  ext z
  simp only [mem_suff, joinSet, Finset.mem_union, mem_embedPrefix hNm, mem_embedSuffix hNm]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, hz⟩)
    · omega
    · have : (⟨N + z.val - N, by omega⟩ : Fin (m - N)) = z := Fin.ext (by dsimp; omega)
      rwa [this] at hz
  · intro hz
    refine Or.inr ⟨Nat.le_add_right N z.val, ?_⟩
    have : (⟨N + z.val - N, by omega⟩ : Fin (m - N)) = z := Fin.ext (by dsimp; omega)
    rwa [this]

lemma joinSet_proj_suff {N m : ℕ} (hNm : N ≤ m) (X : Finset (Fin m)) :
    joinSet hNm (proj hNm X) (suff (N := N) X) = X := by
  ext x
  simp only [joinSet, Finset.mem_union, mem_embedPrefix hNm, mem_embedSuffix hNm,
    mem_proj, mem_suff]
  by_cases h : x.val < N
  · constructor
    · rintro (⟨_, hx⟩ | ⟨h', _⟩)
      · exact hx
      · omega
    · intro hx
      exact Or.inl ⟨h, hx⟩
  · have h' : N ≤ x.val := by omega
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, hx⟩)
      · omega
      · have : (⟨N + (x.val - N), by omega⟩ : Fin m) = x := Fin.ext (by dsimp; omega)
        rwa [this] at hx
    · intro hx
      refine Or.inr ⟨h', ?_⟩
      have : (⟨N + (x.val - N), by omega⟩ : Fin m) = x := Fin.ext (by dsimp; omega)
      rwa [this]

lemma joinSet_empty {N m : ℕ} (hNm : N ≤ m) (P : Finset (Fin N)) :
    joinSet hNm P ∅ = embedPrefix hNm P := by
  simp [joinSet, embedSuffix]

lemma joinSet_subset_joinSet {N m : ℕ} (hNm : N ≤ m)
    {P Q : Finset (Fin N)} {A B : Finset (Fin (m - N))} :
    joinSet hNm P A ⊆ joinSet hNm Q B ↔ P ⊆ Q ∧ A ⊆ B := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx
      have : Fin.castLE hNm x ∈ joinSet hNm Q B :=
        h (Finset.mem_union_left _ ((mem_embedPrefix hNm).mpr ⟨x.isLt, hx⟩))
      rw [← mem_proj hNm, proj_joinSet] at this
      exact this
    · intro z hz
      have hmem : (⟨N + z.val, by omega⟩ : Fin m) ∈ joinSet hNm Q B :=
        h (Finset.mem_union_right _ ((mem_embedSuffix hNm).mpr ⟨Nat.le_add_right N z.val, by
          have : (⟨N + z.val - N, by omega⟩ : Fin (m - N)) = z := Fin.ext (by dsimp; omega)
          rwa [this]⟩))
      rw [← mem_suff (N := N), suff_joinSet] at hmem
      exact hmem
  · rintro ⟨hPQ, hAB⟩ x hx
    rcases Finset.mem_union.mp hx with hp | hs
    · obtain ⟨h1, h2⟩ := (mem_embedPrefix hNm).mp hp
      exact Finset.mem_union_left _ ((mem_embedPrefix hNm).mpr ⟨h1, hPQ h2⟩)
    · obtain ⟨h1, h2⟩ := (mem_embedSuffix hNm).mp hs
      exact Finset.mem_union_right _ ((mem_embedSuffix hNm).mpr ⟨h1, hAB h2⟩)

lemma proj_comp {m₁ m₂ n : ℕ} (h12 : m₁ ≤ m₂) (h2n : m₂ ≤ n) (X : Finset (Fin n)) :
    proj h12 (proj h2n X) = proj (h12.trans h2n) X := by
  ext x
  simp [proj]

lemma card_proj_add_card_suff {N m : ℕ} (hNm : N ≤ m) (X : Finset (Fin m)) :
    (proj hNm X).card + (suff (N := N) X).card = X.card := by
  rw [← card_joinSet hNm, joinSet_proj_suff hNm X]

lemma biUnion_card_eq_proj_add_suff {N m r : ℕ} (hNm : N ≤ m) (a : Fin r → Finset (Fin m)) :
    (Finset.univ.biUnion a).card =
      (Finset.univ.biUnion fun j => proj hNm (a j)).card +
      (Finset.univ.biUnion fun j => suff (N := N) (a j)).card := by
  rw [← card_proj_add_card_suff hNm (Finset.univ.biUnion a)]
  congr 1
  · congr 1; ext x; simp [mem_proj]
  · congr 1; ext z; simp [mem_suff]

lemma card_initial_fin {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun x : Fin n => x.val < m).card = m := by
  have hmap : (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) =
      Finset.univ.filter fun x : Fin n => x.val < m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castLEEmb, Finset.mem_filter]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.isLt, fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma card_final_fin {R l : ℕ} (hl : l ≤ R) :
    (Finset.univ.filter fun x : Fin R => R ≤ x.val + l).card = l := by
  have hcomp : (Finset.univ.filter fun x : Fin R => R ≤ x.val + l) =
      (Finset.univ.filter fun x : Fin R => x.val < R - l)ᶜ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt]; omega
  rw [hcomp, Finset.card_compl, Fintype.card_fin, card_initial_fin (by omega : R - l ≤ R)]
  omega

lemma proj_le_card {m₁ m₂ n : ℕ} (h12 : m₁ ≤ m₂) (h2n : m₂ ≤ n) (X : Finset (Fin n)) :
    (proj (h12.trans h2n) X).card ≤ (proj h2n X).card := by
  rw [← proj_comp h12 h2n X, ← card_proj_add_card_suff h12 (proj h2n X)]
  omega

lemma proj_cast_eq {m₁ m₂ n : ℕ} (heq : m₁ = m₂) (h1 : m₁ ≤ n) (h2 : m₂ ≤ n) (X : Finset (Fin n)) :
    (proj h1 X).card = (proj h2 X).card := by
  subst heq; rfl

lemma card_proj_succ {m n : ℕ} (hm : m + 1 ≤ n) (X : Finset (Fin n)) :
    (proj hm X).card =
      (proj (Nat.le_of_succ_le hm) X).card + if ⟨m, hm⟩ ∈ X then 1 else 0 := by
  by_cases hmem : ⟨m, hm⟩ ∈ X
  · rw [if_pos hmem]
    let j : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have heq : proj hm X =
        insert j ((proj (Nat.le_of_succ_le hm) X).map (Fin.castLEEmb (Nat.le_succ m))) := by
      ext z; simp only [mem_proj, Finset.mem_insert, Finset.mem_map, Fin.coe_castLEEmb]
      by_cases hz : z.val = m
      · have : z = j := Fin.ext hz; subst z; simpa [j] using hmem
      · constructor
        · intro hzm; exact Or.inr ⟨⟨z.val, by omega⟩, hzm, Fin.ext rfl⟩
        · rintro (rfl | ⟨w, hw, rfl⟩)
          · exact (hz rfl).elim
          · exact hw
    rw [heq, Finset.card_insert_of_notMem (by
      intro h; obtain ⟨w, _, hw⟩ := Finset.mem_map.mp h
      have := congrArg Fin.val hw; dsimp [j] at this; have := w.isLt; omega),
      Finset.card_map]
  · rw [if_neg hmem, add_zero]
    have heq : proj hm X =
        (proj (Nat.le_of_succ_le hm) X).map (Fin.castLEEmb (Nat.le_succ m)) := by
      ext z; simp only [mem_proj, Finset.mem_map, Fin.coe_castLEEmb]
      constructor
      · intro hzm
        have hne : z.val ≠ m := fun he => hmem (by
          have : (⟨m, hm⟩ : Fin n) = Fin.castLE hm z := Fin.ext he.symm
          rwa [this])
        exact ⟨⟨z.val, by omega⟩, hzm, Fin.ext rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact hw
    rw [heq, Finset.card_map]

lemma restrictS_card_add_ge {N m n : ℕ} (hNm : N ≤ m) (hmn : m ≤ n) (s : Finset (Fin (n - N))) :
    s.card ≤ (restrictS (N := N) hmn s).card + (n - m) := by
  let S₁ : Finset (Fin (n - N)) := s.filter fun z => z.val < m - N
  let S₂ : Finset (Fin (n - N)) := s.filter fun z => m - N ≤ z.val
  have hpart : s.card = S₁.card + S₂.card := by
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : S₁ ∪ S₂ = s := by
      ext z; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      by_cases h : z.val < m - N <;> simp [h, show m - N ≤ z.val ↔ ¬z.val < m - N by omega]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h1 : S₁.card = (restrictS (N := N) hmn s).card := by
    refine Finset.card_bij (fun z hz => ⟨z.val, (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).1⟩
    · intro z₁ _ z₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro w hw
      exact ⟨Fin.castLE (by omega) w, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hw).2, w.isLt⟩, Fin.ext rfl⟩
  have h2 : S₂.card ≤ n - m := by
    have hsub : S₂ ⊆ Finset.univ.filter fun z : Fin (n - N) => m - N ≤ z.val :=
      Finset.filter_subset_filter _ (Finset.subset_univ s)
    refine (Finset.card_le_card hsub).trans ?_
    have hcard := card_final_fin (R := n - N) (l := n - m) (by omega)
    have heq : (Finset.univ.filter fun z : Fin (n - N) => m - N ≤ z.val) =
        (Finset.univ.filter fun z : Fin (n - N) => n - N ≤ z.val + (n - m)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, hcard]
  omega

/-! ### 2. Weights and Frankl family sizes -/

def pi (n k m i : ℕ) : ℕ :=
  if i ≤ n - k then (n - m).choose (n - k - i) else 0

def wt (n k m : ℕ) (G : Finset (Finset (Fin m))) : ℕ :=
  ∑ P ∈ G, pi n k m P.card

def franklWt (n k r t j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j + 1), (t + r * j).choose i * pi n k (t + r * j) i

lemma card_proj_eq {n k m : ℕ} (hm : m ≤ n) (hk : k ≤ n) (P : Finset (Fin m)) :
    (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter fun X => proj hm X = P).card =
      pi n k m P.card := by
  by_cases hP : P.card ≤ n - k
  · rw [pi, if_pos hP]
    let ell := n - k - P.card
    let S := (Finset.univ : Finset (Fin (n - m))).powersetCard ell
    have hcard : S.card = (n - m).choose ell := by
      simp [S, Finset.card_powersetCard]
    rw [← hcard]
    refine Finset.card_bij (fun X _ => suff (N := m) X) ?_ ?_ ?_
    · intro X hX
      obtain ⟨hXD, hproj⟩ := Finset.mem_filter.mp hX
      have hXc := (Finset.mem_powersetCard.mp hXD).2
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      have hadd := card_proj_add_card_suff hm X
      rw [hproj, hXc] at hadd; omega
    · intro X₁ hX₁ X₂ hX₂ heq
      have hp1 := (Finset.mem_filter.mp hX₁).2
      have hp2 := (Finset.mem_filter.mp hX₂).2
      rw [← joinSet_proj_suff hm X₁, ← joinSet_proj_suff hm X₂, hp1, hp2, heq]
    · intro A hA
      have hAc := (Finset.mem_powersetCard.mp hA).2
      refine ⟨joinSet hm P A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, proj_joinSet hm P A⟩, suff_joinSet hm P A⟩
      rw [card_joinSet hm, hAc]; omega
  · rw [pi, if_neg hP, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro X hX hproj
    have hXc := (Finset.mem_powersetCard.mp hX).2
    have hadd := card_proj_add_card_suff hm X
    rw [hproj, hXc] at hadd; omega

lemma wt_eq_card_filter {n k m : ℕ} (hm : m ≤ n) (hk : k ≤ n) (G : Finset (Finset (Fin m))) :
    wt n k m G =
      (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter fun X => proj hm X ∈ G).card := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter
    ((Finset.univ : Finset (Fin n)).powersetCard (n - k)) G (proj hm)]
  exact Finset.sum_congr rfl fun P _ => (card_proj_eq hm hk P).symm

lemma wt_univ_filter_card_le {n k m j : ℕ} :
    wt n k m (Finset.univ.filter fun P : Finset (Fin m) => P.card ≤ j) =
      ∑ i ∈ Finset.range (j + 1), m.choose i * pi n k m i := by
  unfold wt
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun P : Finset (Fin m) => P.card ≤ j)
    (t := Finset.range (j + 1)) (g := Finset.card) (by
      intro P hP; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hP).2))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc ∑ P ∈ (Finset.univ.filter fun P : Finset (Fin m) => P.card ≤ j).filter (fun P => P.card = i),
        pi n k m P.card
      = ∑ _P ∈ (Finset.univ : Finset (Fin m)).powersetCard i, pi n k m i := by
        refine Finset.sum_congr ?_ (fun P hP => by rw [(Finset.mem_powersetCard.mp hP).2])
        ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard, Finset.subset_univ]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hle, h⟩⟩
    _ = m.choose i * pi n k m i := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

lemma franklWt_eq_card_filter {n k r t j : ℕ} (hbound : t + r * j ≤ n) (hk : k ≤ n) :
    franklWt n k r t j =
      (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
        fun X => (proj hbound X).card ≤ j).card := by
  rw [franklWt, ← wt_univ_filter_card_le, wt_eq_card_filter hbound hk]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma franklWt_eq_card_frankl {n k r t j : ℕ} (hr : 1 ≤ r) (hbound : t + r * j ≤ n) (hk : k ≤ n) :
    franklWt n k r t j = (frankl n k r t j).card := by
  rw [franklWt_eq_card_filter hbound hk]
  refine Finset.card_bij (fun X _ => Xᶜ) ?_ ?_ ?_
  · intro X hX
    obtain ⟨hXD, hle⟩ := Finset.mem_filter.mp hX
    have hXc := (Finset.mem_powersetCard.mp hXD).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, hXc]; omega
    · let B : Finset (Fin n) := Finset.univ.filter fun x => x.val < t + r * j
      have hB : B.card = t + r * j := card_initial_fin hbound
      have hpart := OMA.R_mo_21520_R3.card_filter_mem_add_not_mem B Xᶜ
      have h1 : B.filter (fun x => x ∈ Xᶜ) = Xᶜ.filter (fun x => x.val < t + r * j) := by
        ext x; simp [B, and_comm]
      have h2 : (B.filter fun x => x ∉ Xᶜ).card = (proj hbound X).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩)
          ?_ ?_ ?_
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          simp only [Finset.mem_compl, not_not] at hx'
          exact (mem_proj hbound).mpr hx'
        · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro y hy
          exact ⟨Fin.castLE hbound y, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, by simp [(mem_proj hbound).mp hy]⟩,
            Fin.ext rfl⟩
      rw [h1, h2, hB] at hpart
      have hri : (r - 1) * j + j = r * j := by rw [← Nat.succ_mul]; congr 1; omega
      omega
  · intro X₁ _ X₂ _ h; simpa using congrArg Compl.compl h
  · intro A hA
    obtain ⟨hAP, hAge⟩ := Finset.mem_filter.mp hA
    have hAc := (Finset.mem_powersetCard.mp hAP).2
    refine ⟨Aᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩,
      compl_compl A⟩
    · rw [Finset.card_compl, Fintype.card_fin, hAc]
    · let B : Finset (Fin n) := Finset.univ.filter fun x => x.val < t + r * j
      have hB : B.card = t + r * j := card_initial_fin hbound
      have hpart := OMA.R_mo_21520_R3.card_filter_mem_add_not_mem B A
      have h1 : B.filter (fun x => x ∈ A) = A.filter (fun x => x.val < t + r * j) := by
        ext x; simp [B, and_comm]
      have h2 : (B.filter fun x => x ∉ A).card = (proj hbound Aᶜ).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩)
          ?_ ?_ ?_
        · intro x hx
          exact (mem_proj hbound).mpr (Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2)
        · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro y hy
          exact ⟨Fin.castLE hbound y, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩,
             Finset.mem_compl.mp ((mem_proj hbound).mp hy)⟩, Fin.ext rfl⟩
      rw [h1, h2, hB] at hpart
      have hri : (r - 1) * j + j = r * j := by rw [← Nat.succ_mul]; congr 1; omega
      omega

lemma admissible_of_multiInter {n k r t : ℕ} (hk : k ≤ n)
    {F : Finset (Finset (Fin n))} (hu : ∀ A ∈ F, A.card = k) (hi : multiInter r t F) :
    admissible r t n (F.image fun A => Aᶜ) ∧ wt n k n (F.image fun A => Aᶜ) = F.card := by
  refine ⟨?_, ?_⟩
  · intro a ha
    have hpre : ∀ j, ∃ A ∈ F, Aᶜ = a j := fun j => Finset.mem_image.mp (ha j)
    choose b hb he using hpre
    have hinter := hi b hb
    have hcomp : (Finset.univ.biUnion a)ᶜ = Finset.univ.filter fun x : Fin n => ∀ j, x ∈ b j := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_univ, true_and,
        not_exists, Finset.mem_filter]
      refine forall_congr' fun j => ?_
      rw [← he j, Finset.mem_compl, not_not]
    have hpart : (Finset.univ.biUnion a).card + (Finset.univ.biUnion a)ᶜ.card = n := by
      rw [Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_univ (Finset.univ.biUnion a)
      rw [Fintype.card_fin] at this; omega
    rw [hcomp] at hpart; omega
  · rw [wt_eq_card_filter le_rfl hk]
    refine Finset.card_bij (fun X _ => Xᶜ) ?_ ?_ ?_
    · intro X hX
      have hXG := (Finset.mem_filter.mp hX).2
      have hproj : proj le_rfl X = X := by ext x; simp [proj]
      rw [hproj] at hXG
      obtain ⟨A, hA, hAX⟩ := Finset.mem_image.mp hXG
      have : Xᶜ = A := by rw [← hAX, compl_compl]
      rwa [this]
    · intro X₁ _ X₂ _ h; simpa using congrArg Compl.compl h
    · intro A hA
      have hproj : proj le_rfl Aᶜ = Aᶜ := by ext x; simp [proj]
      refine ⟨Aᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩,
        compl_compl A⟩
      · rw [Finset.card_compl, Fintype.card_fin, hu A hA]
      · rw [hproj]; exact Finset.mem_image_of_mem _ hA

lemma wt_eq_of_card_filter_eq {n k m : ℕ} {G G₀ : Finset (Finset (Fin m))}
    (h : ∀ s, (G.filter fun A => A.card = s).card = (G₀.filter fun A => A.card = s).card) :
    wt n k m G = wt n k m G₀ := by
  have expand (H : Finset (Finset (Fin m))) :
      wt n k m H = ∑ s ∈ Finset.range (m + 1), (H.filter fun A => A.card = s).card * pi n k m s := by
    unfold wt
    rw [← Finset.sum_fiberwise_of_maps_to (s := H) (t := Finset.range (m + 1)) (g := Finset.card)
      (by intro A _; have := Finset.card_le_univ A; rw [Fintype.card_fin] at this
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le this))]
    refine Finset.sum_congr rfl fun s _ => ?_
    calc ∑ A ∈ H.filter (fun A => A.card = s), pi n k m A.card
        = ∑ _A ∈ H.filter (fun A => A.card = s), pi n k m s :=
          Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
      _ = (H.filter fun A => A.card = s).card * pi n k m s := by
          rw [Finset.sum_const, smul_eq_mul]
  rw [expand G, expand G₀]
  exact Finset.sum_congr rfl fun s _ => by rw [h s]

/-! ### 3. Right shifting and downset closure -/

private lemma shift_admissible {m r t : ℕ} {G H : Finset (Finset (Fin m))} {x y : Fin m}
    (hxy : x ≠ y) (hG : admissible r t m G)
    (rule : ∀ A ∈ H,
      (A ∈ G ∧ (x ∈ A → y ∉ A → insert y (A.erase x) ∈ G)) ∨
      (A ∉ G ∧ y ∈ A ∧ x ∉ A ∧ insert x (A.erase y) ∈ G)) :
    admissible r t m H := by
  classical
  intro b hb
  by_cases same : ∀ i, b i ∈ G
  · exact hG b same
  obtain ⟨j, hj⟩ := not_forall.mp same
  let a : Fin r → Finset (Fin m) := fun i =>
    if b i ∈ G then
      if x ∈ b i ∧ y ∉ b i then insert y ((b i).erase x) else b i
    else insert x ((b i).erase y)
  have old (i : Fin r) : a i ∈ G := by
    rcases rule _ (hb i) with ⟨hi, hmove⟩ | ⟨hi, _, _, hmove⟩
    · simp only [a, if_pos hi]
      split_ifs with h
      · exact hmove h.1 h.2
      · exact hi
    · simpa only [a, if_neg hi] using hmove
  have hy_in_b (i : Fin r) (hi : b i ∉ G) : y ∈ b i ∧ x ∉ b i := by
    rcases rule _ (hb i) with ⟨h, _⟩ | ⟨_, hy, hx, _⟩
    · exact (hi h).elim
    · exact ⟨hy, hx⟩
  let U := Finset.univ.biUnion b
  let V := Finset.univ.biUnion a
  have hmem_other {z : Fin m} (hzx : z ≠ x) (hzy : z ≠ y) : z ∈ U ↔ z ∈ V := by
    simp only [U, V, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine exists_congr fun i => ?_
    simp only [a]; split_ifs <;> simp [hzx, hzy]
  have hx_in_V : x ∈ V :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [a, hj]⟩
  have hy_in_U : y ∈ U :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (hy_in_b j hj).1⟩
  have hxy_le : (if x ∈ U then 1 else 0) + (if y ∈ U then 1 else 0) ≤
      (if x ∈ V then 1 else 0) + (if y ∈ V then 1 else 0) := by
    rw [if_pos hx_in_V, if_pos hy_in_U]
    by_cases hxU : x ∈ U
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hxU
      have hmi : b i ∈ G := by_contra fun h => (hy_in_b i h).2 hi
      have hyV : y ∈ V := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
        by_cases hyi : y ∈ b i <;> simp [a, hmi, hi, hyi, hxy.symm]⟩
      rw [if_pos hxU, if_pos hyV]
    · rw [if_neg hxU]; omega
  have hrest : (U.filter fun z => z ≠ x ∧ z ≠ y) = (V.filter fun z => z ≠ x ∧ z ≠ y) := by
    ext z; simp only [Finset.mem_filter]
    exact and_congr_left fun h => hmem_other h.1 h.2
  have hsplit (S : Finset (Fin m)) :
      S.card = (S.filter fun z => z ≠ x ∧ z ≠ y).card +
        (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
    have hdisj1 : Disjoint (S.filter fun z => z ≠ x ∧ z ≠ y) (S.filter fun z => z = x) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2
    have hdisj2 : Disjoint (S.filter (fun z => z ≠ x ∧ z ≠ y) ∪ S.filter fun z => z = x)
        (S.filter fun z => z = y) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2,
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => hxy (h1.symm.trans h2)⟩
    have hunion : (S.filter fun z => z ≠ x ∧ z ≠ y) ∪ (S.filter fun z => z = x) ∪
        (S.filter fun z => z = y) = S := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hzx : z = x
      · subst hzx; simp [hxy]
      · by_cases hzy : z = y
        · subst hzy; simp [hxy.symm]
        · simp [hzx, hzy]
    have hcx : (S.filter fun z => z = x).card = if x ∈ S then 1 else 0 := by
      by_cases hx : x ∈ S <;> simp [Finset.filter_eq', hx]
    have hcy : (S.filter fun z => z = y).card = if y ∈ S then 1 else 0 := by
      by_cases hy : y ∈ S <;> simp [Finset.filter_eq', hy]
    calc S.card = ((S.filter fun z => z ≠ x ∧ z ≠ y) ∪ (S.filter fun z => z = x) ∪
            (S.filter fun z => z = y)).card := by rw [hunion]
      _ = (S.filter fun z => z ≠ x ∧ z ≠ y).card + (S.filter fun z => z = x).card +
            (S.filter fun z => z = y).card := by
          rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
      _ = _ := by rw [hcx, hcy]
  have hle : U.card ≤ V.card := by rw [hsplit U, hsplit V, hrest]; omega
  exact hle.trans (hG a old)

lemma admissible_rightShift_downset {m r t : ℕ} (G₀ : Finset (Finset (Fin m)))
    (hadm : admissible r t m G₀) :
    ∃ G : Finset (Finset (Fin m)),
      admissible r t m G ∧ isRightShifted G ∧ isDownset G ∧
      ∀ n k : ℕ, wt n k m G₀ ≤ wt n k m G := by
  classical
  let sizeEq (G : Finset (Finset (Fin m))) : Prop :=
    ∀ s, (G.filter fun A => A.card = s).card = (G₀.filter fun A => A.card = s).card
  let pool := Finset.univ.filter fun G : Finset (Finset (Fin m)) =>
    admissible r t m G ∧ sizeEq G
  have h0 : G₀ ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm, fun _ => rfl⟩
  let wtR (G : Finset (Finset (Fin m))) : ℕ := ∑ A ∈ G, ∑ z ∈ A, (m - z.val)
  obtain ⟨G₁, hG₁, hmin⟩ := pool.exists_min_image wtR ⟨G₀, h0⟩
  obtain ⟨hG₁_adm, hG₁_sz⟩ := (Finset.mem_filter.mp hG₁).2
  have hG₁_shift : isRightShifted G₁ := by
    intro A₀ hA₀ x y hxy hx₀ hy₀
    by_contra hmiss
    let movable (A : Finset (Fin m)) : Prop := x ∈ A ∧ y ∉ A ∧ insert y (A.erase x) ∉ G₁
    let f (A : Finset (Fin m)) : Finset (Fin m) := if movable A then insert y (A.erase x) else A
    let G₂ := G₁.image f
    have hinv {A : Finset (Fin m)} (hx : x ∈ A) (hy : y ∉ A) :
        insert x ((insert y (A.erase x)).erase y) = A := by
      have hy' : y ∉ A.erase x := fun h => hy (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert hy', Finset.insert_erase hx]
    have hinj : Set.InjOn f G₁ := by
      intro A hA B hB heq
      dsimp only [f] at heq
      split_ifs at heq with ha hb hb
      · rw [← hinv ha.1 ha.2.1, ← hinv hb.1 hb.2.1, heq]
      · exact (ha.2.2 (heq ▸ hB)).elim
      · exact (hb.2.2 (heq.symm ▸ hA)).elim
      · exact heq
    have hf_card (A : Finset (Fin m)) : (f A).card = A.card := by
      dsimp only [f]
      split_ifs with hm
      · have hy' : y ∉ A.erase x := fun h => hm.2.1 (Finset.mem_of_mem_erase h)
        have hpos := Finset.card_pos.mpr ⟨x, hm.1⟩
        rw [Finset.card_insert_of_notMem hy', Finset.card_erase_of_mem hm.1]; omega
      · rfl
    have hG₂_sz : sizeEq G₂ := by
      intro s
      rw [← hG₁_sz s]
      refine (Finset.card_bij (fun A _ => f A) ?_ ?_ ?_).symm
      · intro A hA
        obtain ⟨hAG, hAc⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hAG, (hf_card A).trans hAc⟩
      · intro A hA B hB h
        exact hinj (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 h
      · intro B hB
        obtain ⟨hBG, hBc⟩ := Finset.mem_filter.mp hB
        obtain ⟨A, hAG, rfl⟩ := Finset.mem_image.mp hBG
        exact ⟨A, Finset.mem_filter.mpr ⟨hAG, (hf_card A).symm.trans hBc⟩, rfl⟩
    have hG₂_adm : admissible r t m G₂ := by
      refine shift_admissible hxy.ne hG₁_adm ?_
      intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      dsimp only [f]
      split_ifs with hm
      · refine Or.inr ⟨hm.2.2, Finset.mem_insert_self y _, ?_, by rwa [hinv hm.1 hm.2.1]⟩
        simp [hxy.ne]
      · refine Or.inl ⟨hA, fun hx hy => ?_⟩
        by_contra hn; exact hm ⟨hx, hy, hn⟩
    have hlt_one (A : Finset (Fin m)) (hm : movable A) :
        (∑ z ∈ f A, (m - z.val)) < ∑ z ∈ A, (m - z.val) := by
      have hy' : y ∉ A.erase x := fun h => hm.2.1 (Finset.mem_of_mem_erase h)
      dsimp only [f]
      rw [if_pos hm, Finset.sum_insert hy']
      have hsum := Finset.sum_erase_add A (fun z => m - z.val) hm.1
      have hxv : x.val < y.val := hxy
      have hyv : y.val < m := y.isLt
      omega
    have hlt : wtR G₂ < wtR G₁ := by
      dsimp only [wtR, G₂]
      rw [Finset.sum_image hinj]
      refine Finset.sum_lt_sum (fun A _ => ?_) ⟨A₀, hA₀, hlt_one A₀ ⟨hx₀, hy₀, hmiss⟩⟩
      by_cases hm : movable A
      · exact (hlt_one A hm).le
      · simp [f, hm]
    exact (not_lt_of_ge (hmin G₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG₂_adm, hG₂_sz⟩))) hlt
  let G := G₁.biUnion Finset.powerset
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hpre : ∀ j, ∃ A ∈ G₁, a j ⊆ A := fun j => by
      obtain ⟨A, hA, hsub⟩ := Finset.mem_biUnion.mp (ha j)
      exact ⟨A, hA, Finset.mem_powerset.mp hsub⟩
    choose b hb hsub using hpre
    exact (Finset.card_le_card (Finset.biUnion_mono fun j _ => hsub j)).trans (hG₁_adm b hb)
  · intro B hB x y hxy hx hy
    obtain ⟨A, hA, hBA⟩ := Finset.mem_biUnion.mp hB
    have hBA' : B ⊆ A := Finset.mem_powerset.mp hBA
    by_cases hyA : y ∈ A
    · refine Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_powerset.mpr ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hze
      · exact hyA
      · exact hBA' (Finset.mem_of_mem_erase hze)
    · refine Finset.mem_biUnion.mpr ⟨insert y (A.erase x), hG₁_shift A hA x y hxy (hBA' hx) hyA,
        Finset.mem_powerset.mpr ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with hzy | hze
      · subst hzy; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase_of_ne_of_mem
          (Finset.mem_erase.mp hze).1 (hBA' (Finset.mem_erase.mp hze).2))
  · intro A hA B hBA
    obtain ⟨C, hC, hAC⟩ := Finset.mem_biUnion.mp hA
    exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_powerset.mpr (hBA.trans (Finset.mem_powerset.mp hAC))⟩
  · intro n k
    rw [← wt_eq_of_card_filter_eq hG₁_sz]
    refine Finset.sum_le_sum_of_subset fun A hA => ?_
    exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_powerset.mpr (Finset.Subset.refl A)⟩

lemma rightShift_drop_one {N m : ℕ} (hNm : N ≤ m) {G : Finset (Finset (Fin m))}
    (hshift : isRightShifted G) {P : Finset (Fin N)} {A : Finset (Fin (m - N))}
    {x : Fin N} {y : Fin (m - N)} (hx : x ∈ P) (hy : y ∈ A)
    (hmem : joinSet hNm P (A.erase y) ∈ G) :
    joinSet hNm (P.erase x) A ∈ G := by
  let x' : Fin m := Fin.castLE hNm x
  let y' : Fin m := embedSuffixEmb N m hNm y
  have hxy : x' < y' := show x.val < (embedSuffixEmb N m hNm y).val by rw [embedSuffixEmb_val]; have := x.isLt; omega
  have hx' : x' ∈ joinSet hNm P (A.erase y) :=
    Finset.mem_union_left _ ((mem_embedPrefix hNm).mpr ⟨x.isLt, hx⟩)
  have hy' : y' ∉ joinSet hNm P (A.erase y) := by
    intro h
    rcases Finset.mem_union.mp h with hp | hs
    · obtain ⟨h1, _⟩ := (mem_embedPrefix hNm).mp hp; dsimp [y'] at h1; rw [embedSuffixEmb_val] at h1; omega
    · obtain ⟨_, h2⟩ := (mem_embedSuffix hNm).mp hs
      have hye : (⟨y'.val - N, by dsimp [y']; rw [embedSuffixEmb_val]; omega⟩ : Fin (m - N)) = y :=
        Fin.ext (by dsimp [y']; rw [embedSuffixEmb_val]; omega)
      rw [hye] at h2
      exact Finset.notMem_erase y A h2
  have hres := hshift _ hmem x' y' hxy hx' hy'
  have heq : joinSet hNm (P.erase x) A = insert y' ((joinSet hNm P (A.erase y)).erase x') := by
    ext z
    simp only [joinSet, Finset.mem_union, mem_embedPrefix hNm, mem_embedSuffix hNm,
      Finset.mem_insert, Finset.mem_erase]
    by_cases hzN : z.val < N
    · have hzy : z ≠ y' := fun h => by
        have := congrArg Fin.val h; dsimp [y'] at this; rw [embedSuffixEmb_val] at this; omega
      have hzx_iff : z = x' ↔ (⟨z.val, hzN⟩ : Fin N) = x := by
        simp only [Fin.ext_iff, x', Fin.val_castLE]
      constructor
      · rintro (⟨_, hzP⟩ | ⟨h', _⟩)
        · exact Or.inr ⟨fun h => hzP.1 (hzx_iff.mp h), Or.inl ⟨hzN, hzP.2⟩⟩
        · omega
      · rintro (h | ⟨hne, ⟨_, hzP⟩ | ⟨h', _⟩⟩)
        · exact (hzy h).elim
        · exact Or.inl ⟨hzN, ⟨fun h => hne (hzx_iff.mpr h), hzP⟩⟩
        · omega
    · have hzN' : N ≤ z.val := by omega
      have hzx : z ≠ x' := fun h => by
        have := congrArg Fin.val h; dsimp [x'] at this; have := x.isLt; omega
      constructor
      · rintro (⟨h', _⟩ | ⟨_, hzA⟩)
        · omega
        · by_cases he : z.val - N = y.val
          · exact Or.inl (Fin.ext (show z.val = y'.val by dsimp [y']; rw [embedSuffixEmb_val]; omega))
          · exact Or.inr ⟨hzx, Or.inr ⟨hzN', ⟨fun h => he (congrArg Fin.val h), hzA⟩⟩⟩
      · rintro (rfl | ⟨_, ⟨h', _⟩ | ⟨_, hzA⟩⟩)
        · refine Or.inr ⟨by dsimp [y']; rw [embedSuffixEmb_val]; omega, ?_⟩
          have : (⟨y'.val - N, by dsimp [y']; rw [embedSuffixEmb_val]; omega⟩ : Fin (m - N)) = y :=
            Fin.ext (show y'.val - N = y.val by dsimp [y']; rw [embedSuffixEmb_val]; omega)
          rwa [this]
        · omega
        · exact Or.inr ⟨hzN', hzA.2⟩
  rwa [heq]

lemma rightShift_initial {N m : ℕ} (hNm : N ≤ m) {G : Finset (Finset (Fin m))}
    (hshift : isRightShifted G) (hdown : isDownset G)
    {P : Finset (Fin N)} {a : ℕ} (ha : a ≤ m - N)
    (hinit : joinSet hNm P (Finset.univ.filter fun z : Fin (m - N) => z.val < a) ∈ G)
    {A : Finset (Fin (m - N))} (hA : A.card ≤ a) :
    joinSet hNm P A ∈ G := by
  let S₀ : Finset (Fin (m - N)) := Finset.univ.filter fun z => z.val < a
  have hS₀ : S₀.card = a := card_initial_fin ha
  have hcomp : a - A.card ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨E, hEsub, hEc⟩ := Finset.exists_subset_card_eq hcomp
  let B := A ∪ E
  have hBc : B.card = a := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hEsub), hEc]; omega
  suffices hB : joinSet hNm P B ∈ G by
    exact hdown _ hB _ ((joinSet_subset_joinSet hNm).mpr ⟨Finset.Subset.refl P, Finset.subset_union_left⟩)
  suffices ∀ d : ℕ, ∀ C : Finset (Fin (m - N)), C.card = a → (C \ S₀).card = d →
      joinSet hNm P C ∈ G from this (B \ S₀).card B hBc rfl
  intro d
  induction d with
  | zero =>
    intro C hCc hdiff
    have hsub : C ⊆ S₀ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
    have hCS : C = S₀ := Finset.eq_of_subset_of_card_le hsub (by rw [hS₀, hCc])
    rwa [hCS]
  | succ k ih =>
    intro C hCc hdiff
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (C \ S₀).card)
    obtain ⟨hyC, hyS⟩ := Finset.mem_sdiff.mp hy
    have hya : a ≤ y.val := by
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hyS
      exact hyS
    have hne2 : (S₀ \ C).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      have := Finset.eq_of_subset_of_card_le h (by rw [hS₀, hCc])
      subst this; exact hyS (by simp [S₀, hyC])
    obtain ⟨x, hx⟩ := hne2
    obtain ⟨hxS, hxC⟩ := Finset.mem_sdiff.mp hx
    have hxa : x.val < a := (Finset.mem_filter.mp hxS).2
    have hxy : x < y := show x.val < y.val by omega
    let C' := insert x (C.erase y)
    have hC'c : C'.card = a := by
      have hx' : x ∉ C.erase y := fun h => hxC (Finset.mem_of_mem_erase h)
      have hpos := Finset.card_pos.mpr ⟨y, hyC⟩
      rw [Finset.card_insert_of_notMem hx', Finset.card_erase_of_mem hyC, hCc]; omega
    have hC'diff : C' \ S₀ = (C \ S₀).erase y := by
      ext z; simp only [C', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hzy, hzC⟩, hzS⟩
        · exact (hzS hxS).elim
        · exact ⟨hzy, hzC, hzS⟩
      · rintro ⟨hzy, hzC, hzS⟩
        exact ⟨Or.inr ⟨hzy, hzC⟩, hzS⟩
    have hC'k : (C' \ S₀).card = k := by
      rw [hC'diff, Finset.card_erase_of_mem hy, hdiff]; omega
    have hC'mem := ih C' hC'c hC'k
    let x' : Fin m := embedSuffixEmb N m hNm x
    let y' : Fin m := embedSuffixEmb N m hNm y
    have hxy' : x' < y' := show (embedSuffixEmb N m hNm x).val < (embedSuffixEmb N m hNm y).val by
      rw [embedSuffixEmb_val, embedSuffixEmb_val]; omega
    have hx' : x' ∈ joinSet hNm P C' :=
      Finset.mem_union_right _ ((mem_embedSuffix hNm).mpr ⟨by dsimp [x']; rw [embedSuffixEmb_val]; omega, by
        have hxe : (⟨x'.val - N, by dsimp [x']; rw [embedSuffixEmb_val]; omega⟩ : Fin (m - N)) = x :=
          Fin.ext (by dsimp [x']; rw [embedSuffixEmb_val]; omega)
        rw [hxe]; exact Finset.mem_insert_self x (C.erase y)⟩)
    have hy' : y' ∉ joinSet hNm P C' := by
      intro h
      rcases Finset.mem_union.mp h with hp | hs
      · obtain ⟨h1, _⟩ := (mem_embedPrefix hNm).mp hp; dsimp [y'] at h1; rw [embedSuffixEmb_val] at h1; omega
      · obtain ⟨_, h2⟩ := (mem_embedSuffix hNm).mp hs
        have hye : (⟨y'.val - N, by dsimp [y']; rw [embedSuffixEmb_val]; omega⟩ : Fin (m - N)) = y :=
          Fin.ext (by dsimp [y']; rw [embedSuffixEmb_val]; omega)
        rw [hye] at h2
        rcases Finset.mem_insert.mp h2 with he | he
        · exact hxy.ne' he
        · exact Finset.notMem_erase y C he
    have hres := hshift _ hC'mem x' y' hxy' hx' hy'
    have heq : joinSet hNm P C = insert y' ((joinSet hNm P C').erase x') := by
      ext z
      simp only [joinSet, Finset.mem_union, mem_embedPrefix hNm, mem_embedSuffix hNm,
        Finset.mem_insert, Finset.mem_erase]
      by_cases hzN : z.val < N
      · have hzx : z ≠ x' := fun h => by
          have := congrArg Fin.val h; dsimp [x'] at this; rw [embedSuffixEmb_val] at this; omega
        have hzy : z ≠ y' := fun h => by
          have := congrArg Fin.val h; dsimp [y'] at this; rw [embedSuffixEmb_val] at this; omega
        simp [hzN, show ¬(N ≤ z.val) by omega, hzx, hzy]
      · have hzN' : N ≤ z.val := by omega
        constructor
        · rintro (⟨h', _⟩ | ⟨_, hzC⟩)
          · omega
          · by_cases he : z.val - N = y.val
            · exact Or.inl (Fin.ext (by dsimp [y']; rw [embedSuffixEmb_val]; omega))
            · have hzx : z ≠ x' := fun h => by
                have := congrArg Fin.val h; dsimp [x'] at this; rw [embedSuffixEmb_val] at this
                exact hxC (by
                  have : (⟨z.val - N, by omega⟩ : Fin (m - N)) = x := Fin.ext (by dsimp; omega)
                  rwa [← this])
              exact Or.inr ⟨hzx, Or.inr ⟨hzN', Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨fun h => he (congrArg Fin.val h), hzC⟩)⟩⟩
        · rintro (rfl | ⟨hzx, ⟨h', _⟩ | ⟨_, hzC'⟩⟩)
          · refine Or.inr ⟨by dsimp [y']; rw [embedSuffixEmb_val]; omega, ?_⟩
            have hye : (⟨y'.val - N, by dsimp [y']; rw [embedSuffixEmb_val]; omega⟩ : Fin (m - N)) = y :=
              Fin.ext (by dsimp [y']; rw [embedSuffixEmb_val]; omega)
            rwa [hye]
          · omega
          · rcases Finset.mem_insert.mp hzC' with hxe | hce
            · exact (hzx (Fin.ext (by
                have := congrArg Fin.val hxe; dsimp [x'] at this ⊢; rw [embedSuffixEmb_val]; omega))).elim
            · exact Or.inr ⟨hzN', (Finset.mem_erase.mp hce).2⟩
    rwa [heq]

/-! ### 4. Base case `t ≤ m ≤ t + r` -/

lemma base_bound {n k r t m : ℕ} (hr : 2 ≤ r) (_ht : 1 ≤ t) (htm : t ≤ m)
    (hmr : m ≤ t + r) (hmn : m ≤ n) (hk : k ≤ n)
    (G : Finset (Finset (Fin m))) (hadm : admissible r t m G) :
    ∃ j : ℕ, t + r * j ≤ m ∧ wt n k m G ≤ franklWt n k r t j := by
  let U : Finset (Fin m) := G.biUnion id
  by_cases hU : U.card ≤ m - t
  · refine ⟨0, by simp [htm], ?_⟩
    have hcomp : t ≤ (Finset.univ \ U).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hTsub, hTc⟩ := Finset.exists_subset_card_eq hcomp
    let T' : Finset (Fin n) := T.map (Fin.castLEEmb hmn)
    have hT'c : T'.card = t := by rw [Finset.card_map, hTc]
    rw [wt_eq_card_filter hmn hk, franklWt]
    simp only [mul_zero, add_zero]
    let D₀ := ((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
      fun X => Disjoint X T'
    have hsub : ((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
        (fun X => proj hmn X ∈ G) ⊆ D₀ := by
      intro X hX
      obtain ⟨hXD, hXG⟩ := Finset.mem_filter.mp hX
      refine Finset.mem_filter.mpr ⟨hXD, Finset.disjoint_left.mpr ?_⟩
      intro x hxX hxT'
      obtain ⟨y, hyT, rfl⟩ := Finset.mem_map.mp hxT'
      have hyU : y ∈ U := Finset.mem_biUnion.mpr ⟨proj hmn X, hXG, (mem_proj hmn).mpr hxX⟩
      exact (Finset.mem_sdiff.mp (hTsub hyT)).2 hyU
    have hD₀c : D₀.card = pi n k t 0 := by
      rw [pi, if_pos (Nat.zero_le _), Nat.sub_zero]
      have hcomp_c : (Finset.univ \ T').card = n - t := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T'), Finset.card_univ,
          Fintype.card_fin, hT'c]
      rw [← hcomp_c, ← Finset.card_powersetCard]
      congr 1; ext X
      simp only [D₀, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_sdiff, and_comm]
    exact (Finset.card_le_card hsub).trans (by
      rw [hD₀c]; simp)
  · push Not at hU
    have hm_eq : m = t + r := by
      by_contra hne
      have hle : m - t + 1 ≤ r := by omega
      obtain ⟨V, hVsub, hVc⟩ := Finset.exists_subset_card_eq hU
      have hneG : G.Nonempty := by
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
        obtain ⟨A, hA, _⟩ := Finset.mem_biUnion.mp (hVsub hv)
        exact ⟨A, hA⟩
      obtain ⟨A₀, hA₀⟩ := hneG
      let e := V.orderEmbOfFin hVc
      let a : Fin r → Finset (Fin m) := fun i =>
        if h : i.val < m - t + 1 then
          Classical.choose (Finset.mem_biUnion.mp (hVsub (V.orderEmbOfFin_mem hVc ⟨i.val, h⟩)))
        else A₀
      have ha_mem (i : Fin r) : a i ∈ G := by
        dsimp only [a]; split_ifs with h
        · exact (Classical.choose_spec (Finset.mem_biUnion.mp
            (hVsub (V.orderEmbOfFin_mem hVc ⟨i.val, h⟩)))).1
        · exact hA₀
      have hV_in : V ⊆ Finset.univ.biUnion a := by
        intro v hv
        have hv_range : v ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hv
        obtain ⟨j, rfl⟩ := hv_range
        refine Finset.mem_biUnion.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [a]; rw [dif_pos j.isLt]
        exact (Classical.choose_spec (Finset.mem_biUnion.mp
          (hVsub (V.orderEmbOfFin_mem hVc j)))).2
      have := hadm a ha_mem
      have := Finset.card_le_card hV_in
      omega
    subst hm_eq
    refine ⟨1, by simp, ?_⟩
    rw [wt_eq_card_filter hmn hk, franklWt_eq_card_filter (by omega : t + r * 1 ≤ n) hk]
    refine Finset.card_le_card fun X hX => ?_
    obtain ⟨hXD, hXG⟩ := Finset.mem_filter.mp hX
    refine Finset.mem_filter.mpr ⟨hXD, ?_⟩
    by_contra hgt
    push Not at hgt
    have hpeq : (proj (by omega : t + r * 1 ≤ n) X).card = (proj hmn X).card :=
      proj_cast_eq (by omega) _ hmn X
    have hA_card : 2 ≤ (proj hmn X).card := by omega
    by_cases hbig : r + 1 ≤ (proj hmn X).card
    · have := hadm (fun _ => proj hmn X) (fun _ => hXG)
      have hsub : proj hmn X ⊆ Finset.univ.biUnion fun _ : Fin r => proj hmn X := by
        intro z hz; exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hz⟩
      have := Finset.card_le_card hsub; omega
    · let d := r + 1 - (proj hmn X).card
      have hd_le : d ≤ r - 1 := by omega
      have hrem : d ≤ (U \ proj hmn X).card := by
        have hsub : proj hmn X ⊆ U := fun z hz => Finset.mem_biUnion.mpr ⟨proj hmn X, hXG, hz⟩
        rw [Finset.card_sdiff_of_subset hsub]; omega
      obtain ⟨W, hWsub, hWc⟩ := Finset.exists_subset_card_eq hrem
      let e := W.orderEmbOfFin hWc
      let a : Fin r → Finset (Fin (t + r)) := fun i =>
        if h : i.val < d then
          Classical.choose (Finset.mem_biUnion.mp (hWsub.trans Finset.sdiff_subset (W.orderEmbOfFin_mem hWc ⟨i.val, h⟩)))
        else proj hmn X
      have ha_mem (i : Fin r) : a i ∈ G := by
        dsimp only [a]; split_ifs with h
        · exact (Classical.choose_spec (Finset.mem_biUnion.mp
            (hWsub.trans Finset.sdiff_subset (W.orderEmbOfFin_mem hWc ⟨i.val, h⟩)))).1
        · exact hXG
      have hAW : proj hmn X ∪ W ⊆ Finset.univ.biUnion a := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · refine Finset.mem_biUnion.mpr ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          simp [a, show ¬(r - 1 < d) by omega, h1]
        · have hz_range : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact h2
          obtain ⟨j, rfl⟩ := hz_range
          refine Finset.mem_biUnion.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [a]; rw [dif_pos j.isLt]
          exact (Classical.choose_spec (Finset.mem_biUnion.mp
            (hWsub.trans Finset.sdiff_subset (W.orderEmbOfFin_mem hWc j)))).2
      have hdisj : Disjoint (proj hmn X) W := Finset.disjoint_sdiff.mono_right hWsub
      have hcard_union : (proj hmn X ∪ W).card = r + 1 := by
        rw [Finset.card_union_of_disjoint hdisj, hWc]; omega
      have := (Finset.card_le_card hAW).trans (hadm a ha_mem)
      omega

/-! ### 5. Binomial monotonicity and consecutive Frankl family comparison -/

lemma choose_antitone_right {R b a : ℕ} (hbal : R ≤ 2 * b + 1) (hba : b ≤ a) :
    R.choose a ≤ R.choose b := by
  induction hba with
  | refl => exact le_rfl
  | @step c hbc ih =>
    refine le_trans ?_ ih
    have h := Nat.choose_succ_right_eq R c
    by_cases hc : R < c + 1
    · rw [Nat.choose_eq_zero_of_lt hc]; exact Nat.zero_le _
    · have hrc : R - c ≤ c + 1 := by
        have hbc' : b ≤ c := hbc
        have h2 : R ≤ 2 * c + 1 := by omega
        omega
      have hmul : R.choose (c + 1) * (c + 1) ≤ R.choose c * (c + 1) := by
        rw [h]; exact Nat.mul_le_mul_left _ hrc
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos c)

lemma pi_mono_le {n k N d i : ℕ} (hbal : n - N ≤ 2 * (n - k - d) + 1)
    (hd : d ≤ n - k) (hi : i ≤ d) :
    pi n k N i ≤ pi n k N d := by
  rw [pi, pi, if_pos (by omega), if_pos hd]
  exact choose_antitone_right hbal (by omega)

lemma balance_ineq {n k r t d : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d)
    (hcond : 2 * k + 3 ≤ n + t + r) (_hdmax : d ≤ n - k) :
    n - (t + r * (d - 1)) ≤ 2 * (n - k - d) + 1 := by
  have h1 : (r - 2) * (d - 2) ≥ 0 := Nat.zero_le _
  have hprod : r * (d - 1) + 4 = (r - 2) * (d - 2) + r + 2 * d := by
    zify [show 2 ≤ r by omega, show 2 ≤ d by omega, show 1 ≤ d by omega]
    ring
  omega

def ws (n k r t d s : ℕ) : ℕ :=
  let N := t + r * (d - 1)
  if s < r then
    if d + 1 ≤ n - k then (n - N - s - 1).choose (n - k - d - 1) else 0
  else
    if d ≤ n - k then (n - N - r).choose (n - k - d) else 0

lemma sum_ws_eq_pi {n k r t d : ℕ} (hd : 1 ≤ d) (hbound : t + r * d ≤ n) :
    ∑ s ∈ Finset.range (r + 1), ws n k r t d s = pi n k (t + r * (d - 1)) d := by
  let N := t + r * (d - 1)
  have hNr : N + r = t + r * d := by
    dsimp [N]
    have : r * (d - 1) + r = r * d := by rw [← Nat.mul_succ]; congr 1; omega
    omega
  by_cases hdmax : d ≤ n - k
  · rw [pi, if_pos hdmax]
    by_cases hdeq : d = n - k
    · subst hdeq
      rw [Finset.sum_range_succ]
      have h0 : ∑ s ∈ Finset.range r, ws n k r t (n - k) s = 0 :=
        Finset.sum_eq_zero fun s hs => by simp [ws, Finset.mem_range.mp hs]
      rw [h0, zero_add]; simp [ws]
    · have hdl : d + 1 ≤ n - k := by omega
      let M := n - N
      let l := n - k - d
      have hl : 1 ≤ l := by omega
      have hMr : r ≤ M := by omega
      have pascal (j : ℕ) (hj : j ≤ r) :
          (∑ s ∈ Finset.range j, (M - s - 1).choose (l - 1)) + (M - j).choose l = M.choose l := by
        induction j with
        | zero => simp
        | succ a ih =>
          rw [Finset.sum_range_succ, add_assoc]
          have hsub : M - a = (M - (a + 1)) + 1 := by omega
          have hsub' : M - a - 1 = M - (a + 1) := by omega
          have hl' : l = (l - 1) + 1 := by omega
          have hp : (M - (a + 1)).choose (l - 1) + (M - (a + 1)).choose l = (M - a).choose l := by
            conv_rhs => rw [hsub, hl']
            rw [Nat.choose_succ_succ]
            rw [show (l - 1).succ = l by omega]
          rw [hsub', hp]
          exact ih (by omega)
      rw [Finset.sum_range_succ]
      have hsum : ∑ s ∈ Finset.range r, ws n k r t d s =
          ∑ s ∈ Finset.range r, (M - s - 1).choose (l - 1) :=
        Finset.sum_congr rfl fun s hs => by simp [ws, Finset.mem_range.mp hs, hdl, M, l, N]
      have hlast : ws n k r t d r = (M - r).choose l := by simp [ws, hdmax, M, l, N]
      rw [hsum, hlast]
      exact pascal r le_rfl
  · rw [pi, if_neg hdmax]
    exact Finset.sum_eq_zero fun s _ => by
      unfold ws
      split_ifs <;> first | rfl | omega

lemma card_filter_le_d_and_gt_d {n k r t d : ℕ} (hd : 1 ≤ d) (hbound : t + r * d ≤ n) (hk : k ≤ n)
    (Q : Finset (Fin (t + r * (d - 1))) → Prop) [DecidablePred Q] :
    let N := t + r * (d - 1)
    let hNn : N ≤ n := by have := Nat.mul_le_mul_left r (show d - 1 ≤ d by omega); omega
    (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
      fun X => Q (proj hNn X) ∧ (proj hNn X).card ≤ d ∧ d < (proj hbound X).card).card =
    ∑ s ∈ Finset.range r,
      (((Finset.univ : Finset (Fin (N + s))).powersetCard d).filter
        fun E => Q (proj (by omega : N ≤ N + s) E)).card * ws n k r t d s := by
  intro N hNn
  have hNr : N + r = t + r * d := by
    dsimp [N]
    have : r * (d - 1) + r = r * d := by rw [← Nat.mul_succ]; congr 1; omega
    omega
  -- Define the fiber set S_s for each s < r
  let fiber (s : ℕ) : Finset (Finset (Fin n)) :=
    if hs : s < r then
      ((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter fun X =>
        Q (proj hNn X) ∧ (proj (by omega : N + s ≤ n) X).card = d ∧ ⟨N + s, by omega⟩ ∈ X
    else ∅
  have hdisj : Set.PairwiseDisjoint (Finset.range r : Set ℕ) fiber := by
    intro s₁ hs₁ s₂ hs₂ hne
    have h1r : s₁ < r := Finset.mem_range.mp hs₁
    have h2r : s₂ < r := Finset.mem_range.mp hs₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro X hX1 hX2
    dsimp only [fiber] at hX1 hX2
    rw [dif_pos h1r] at hX1; rw [dif_pos h2r] at hX2
    obtain ⟨_, _, hc1, hm1⟩ := Finset.mem_filter.mp hX1
    obtain ⟨_, _, hc2, hm2⟩ := Finset.mem_filter.mp hX2
    have contra {a b : ℕ} (ha : a < r) (hb : b < r) (hlt : a < b)
        (hca : (proj (by omega : N + a ≤ n) X).card = d)
        (hcb : (proj (by omega : N + b ≤ n) X).card = d)
        (hma : ⟨N + a, by omega⟩ ∈ X) : False := by
      have hsucc : (proj (by omega : N + a + 1 ≤ n) X).card = d + 1 := by
        rw [card_proj_succ (by omega : N + a + 1 ≤ n) X, if_pos hma, hca]
      have hle := proj_le_card (by omega : N + a + 1 ≤ N + b) (by omega : N + b ≤ n) X
      have hcmp : (proj ((by omega : N + a + 1 ≤ N + b).trans (by omega : N + b ≤ n)) X).card =
          (proj (by omega : N + a + 1 ≤ n) X).card := rfl
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact contra h1r h2r hlt hc1 hc2 hm1
    · exact contra h2r h1r hgt hc2 hc1 hm2
  have hunion : (Finset.range r).biUnion fiber =
      ((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
        fun X => Q (proj hNn X) ∧ (proj hNn X).card ≤ d ∧ d < (proj hbound X).card := by
    ext X
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨s, hsr, hX⟩
      dsimp only [fiber] at hX; rw [dif_pos hsr] at hX
      obtain ⟨hXD, hQ, hcs, hms⟩ := Finset.mem_filter.mp hX
      refine ⟨hXD, hQ, ?_, ?_⟩
      · have := proj_le_card (by omega : N ≤ N + s) (by omega : N + s ≤ n) X
        exact (show (proj hNn X).card ≤ (proj (by omega : N + s ≤ n) X).card from this).trans hcs.le
      · have hsucc : (proj (by omega : N + s + 1 ≤ n) X).card = d + 1 := by
          rw [card_proj_succ (by omega : N + s + 1 ≤ n) X, if_pos hms, hcs]
        have hle_m : (proj (by omega : N + s + 1 ≤ n) X).card ≤ (proj hbound X).card :=
          proj_le_card (by omega : N + s + 1 ≤ t + r * d) hbound X
        exact (by omega : d < (proj hbound X).card)
    · rintro ⟨hXD, hQ, hlow, hhigh⟩
      have hNr : N + r = t + r * d := by
        dsimp [N]; have : r * (d - 1) + r = r * d := by rw [← Nat.mul_succ]; congr 1; omega
        omega
      let bad := (Finset.range r).filter fun s =>
        ∃ h : s < r, d < (proj (by omega : N + s + 1 ≤ n) X).card
      have hrpos : 1 ≤ r := by
        by_contra hr0; have : r = 0 := by omega
        have heq : (proj hbound X).card = (proj hNn X).card :=
          proj_cast_eq (by omega) hbound hNn X
        omega
      have hne : bad.Nonempty := by
        refine ⟨r - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩⟩
        have heq : (proj (by omega : N + (r - 1) + 1 ≤ n) X).card = (proj hbound X).card :=
          proj_cast_eq (by omega) _ hbound X
        omega
      let s := bad.min' hne
      have hs_mem := bad.min'_mem hne
      have hsr : s < r := Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1
      have hs_gt : d < (proj (by omega : N + s + 1 ≤ n) X).card := (Finset.mem_filter.mp hs_mem).2.choose_spec
      have hs_le : (proj (by omega : N + s ≤ n) X).card ≤ d := by
        by_cases hs0 : s = 0
        · have heq : (proj (by omega : N + s ≤ n) X).card = (proj hNn X).card :=
            proj_cast_eq (by omega) _ hNn X
          omega
        · by_contra hgt; push Not at hgt
          have hprev : s - 1 ∈ bad := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, by
              have heq : (proj (by omega : N + (s - 1) + 1 ≤ n) X).card =
                  (proj (by omega : N + s ≤ n) X).card := proj_cast_eq (by omega) _ _ X
              omega⟩
          have := bad.min'_le (s - 1) hprev
          omega
      have hstep := card_proj_succ (by omega : N + s + 1 ≤ n) X
      refine ⟨s, hsr, ?_⟩
      dsimp only [fiber]; rw [dif_pos hsr]
      refine Finset.mem_filter.mpr ⟨hXD, hQ, ?_, ?_⟩
      · split_ifs at hstep <;> omega
      · by_contra hnm; rw [if_neg hnm] at hstep; omega
  rw [← hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsr : s < r := Finset.mem_range.mp hs
  dsimp only [fiber]; rw [dif_pos hsr]
  have h_eq : (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter fun X =>
        Q (proj hNn X) ∧ (proj (by omega : N + s ≤ n) X).card = d ∧ ⟨N + s, by omega⟩ ∈ X).card =
      (((Finset.univ : Finset (Fin (N + s))).powersetCard d).filter
        fun E => Q (proj (by omega : N ≤ N + s) E)).card * ws n k r t d s := by
      have hNs_le : N + s ≤ n := by omega
      have hNss_le : N + s + 1 ≤ n := by omega
      let Es := ((Finset.univ : Finset (Fin (N + s))).powersetCard d).filter
        fun E => Q (proj (by omega : N ≤ N + s) E)
      have hfilt_eq : (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter fun X =>
            Q (proj hNn X) ∧ (proj hNs_le X).card = d ∧ ⟨N + s, hNss_le⟩ ∈ X) =
          (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter fun X =>
            ⟨N + s, hNss_le⟩ ∈ X).filter fun X => proj hNs_le X ∈ Es := by
        ext X; simp only [Es, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          proj_comp]
        tauto
      rw [hfilt_eq, ← Finset.sum_card_fiberwise_eq_card_filter
        (t := Es) (g := proj hNs_le)]
      calc ∑ E ∈ Es, ((((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
              fun X => ⟨N + s, hNss_le⟩ ∈ X).filter fun X => proj hNs_le X = E).card
          = ∑ _E ∈ Es, ws n k r t d s := by
            refine Finset.sum_congr rfl fun E hE => ?_
            have hEc : E.card = d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2
            let E' : Finset (Fin (N + s + 1)) :=
              insert ⟨N + s, Nat.lt_succ_self (N + s)⟩ (E.map (Fin.castLEEmb (Nat.le_succ (N + s))))
            have hE' : E'.card = d + 1 := by
              rw [Finset.card_insert_of_notMem (by
                intro h; obtain ⟨w, _, hw⟩ := Finset.mem_map.mp h
                have := congrArg Fin.val hw; dsimp at this; have := w.isLt; omega),
                Finset.card_map, hEc]
            have hset : ((((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
                fun X => ⟨N + s, hNss_le⟩ ∈ X).filter fun X => proj hNs_le X = E) =
                ((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
                  fun X => proj hNss_le X = E' := by
              ext X; simp only [Finset.mem_filter, E']
              constructor
              · rintro ⟨⟨hXD, hms⟩, hproj⟩
                refine ⟨hXD, ?_⟩
                ext z; simp only [mem_proj, Finset.mem_insert, Finset.mem_map, Fin.coe_castLEEmb]
                by_cases hz : z.val = N + s
                · have hz_eq : z = ⟨N + s, Nat.lt_succ_self _⟩ := Fin.ext hz
                  rw [hz_eq]; simpa using hms
                · constructor
                  · intro hzm
                    refine Or.inr ⟨⟨z.val, by omega⟩, ?_, Fin.ext rfl⟩
                    rw [← hproj, mem_proj]; exact hzm
                  · rintro (rfl | ⟨w, hw, rfl⟩)
                    · exact (hz rfl).elim
                    · rw [← hproj, mem_proj] at hw; exact hw
              · rintro ⟨hXD, hproj⟩
                refine ⟨⟨hXD, ?_⟩, ?_⟩
                · have : (⟨N + s, Nat.lt_succ_self (N + s)⟩ : Fin (N + s + 1)) ∈ proj hNss_le X := by
                    rw [hproj]; exact Finset.mem_insert_self _ _
                  exact (mem_proj _).mp this
                · ext w
                  have hmem : Fin.castLE (Nat.le_succ (N + s)) w ∈ proj hNss_le X ↔
                      Fin.castLE (Nat.le_succ (N + s)) w ∈
                        insert ⟨N + s, Nat.lt_succ_self (N + s)⟩
                          (E.map (Fin.castLEEmb (Nat.le_succ (N + s)))) := by rw [hproj]
                  have hne : Fin.castLE (Nat.le_succ (N + s)) w ≠ ⟨N + s, Nat.lt_succ_self _⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; have := w.isLt; omega
                  simp only [mem_proj, Finset.mem_insert, hne, false_or, Finset.mem_map,
                    Fin.coe_castLEEmb, Fin.castLE_inj, exists_eq_right] at hmem
                  simpa [mem_proj] using hmem
            rw [hset, card_proj_eq hNss_le hk E', hE', pi, ws, if_pos hsr]
            by_cases hdl : d + 1 ≤ n - k
            · rw [if_pos hdl, if_pos hdl]
              congr 1; omega
            · rw [if_neg hdl, if_neg hdl]
        _ = Es.card * ws n k r t d s := by rw [Finset.sum_const, smul_eq_mul]
  exact h_eq

lemma B_diff_eq {n k r t d : ℕ} (hd : 1 ≤ d) (hbound : t + r * d ≤ n) (hk : k ≤ n) :
    let N := t + r * (d - 1)
    (franklWt n k r t (d - 1) : ℤ) - (franklWt n k r t d : ℤ) =
      (∑ s ∈ Finset.range r, (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (N.choose d : ℤ))) -
      (ws n k r t d r : ℤ) * (N.choose d : ℤ) := by
  intro N
  have hNn : N ≤ n := by have := Nat.mul_le_mul_left r (show d - 1 ≤ d by omega); omega
  let D := (Finset.univ : Finset (Fin n)).powersetCard (n - k)
  let W := D.filter fun X => (proj hNn X).card ≤ d
  let U := D.filter fun X => (proj hNn X).card ≤ d - 1
  let V := D.filter fun X => (proj hbound X).card ≤ d
  have hUW : U ⊆ W := fun X hX => by
    obtain ⟨hXD, hle⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_filter.mpr ⟨hXD, hle.trans (Nat.sub_le d 1)⟩
  have hVW : V ⊆ W := fun X hX => by
    obtain ⟨hXD, hle⟩ := Finset.mem_filter.mp hX
    have := proj_le_card (by have := Nat.mul_le_mul_left r (show d - 1 ≤ d by omega); omega : N ≤ t + r * d) hbound X
    exact Finset.mem_filter.mpr ⟨hXD, (show (proj hNn X).card ≤ (proj hbound X).card from this).trans hle⟩
  have hU : U.card = franklWt n k r t (d - 1) := (franklWt_eq_card_filter hNn hk).symm
  have hV : V.card = franklWt n k r t d := (franklWt_eq_card_filter hbound hk).symm
  have hWV : (W \ V).card = ∑ s ∈ Finset.range r, (N + s).choose d * ws n k r t d s := by
    have heq : W \ V = D.filter fun X => True ∧ (proj hNn X).card ≤ d ∧ d < (proj hbound X).card := by
      ext X; simp only [W, V, Finset.mem_sdiff, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, Nat.lt_of_not_ge fun hle => h3 ⟨h1, hle⟩⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun ⟨_, hle⟩ => (not_lt_of_ge hle) h3⟩
    rw [heq, card_filter_le_d_and_gt_d hd hbound hk (fun _ => True)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.filter_true, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hWU : (W \ U).card = N.choose d * pi n k N d := by
    have heq : W \ U = D.filter fun X => proj hNn X ∈ (Finset.univ : Finset (Fin N)).powersetCard d := by
      ext X; simp only [W, U, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨hXD, hle⟩, hnot⟩
        exact ⟨hXD, Nat.le_antisymm hle (by
          have : ¬(proj hNn X).card ≤ d - 1 := fun h => hnot ⟨hXD, h⟩; omega)⟩
      · rintro ⟨hXD, hcard⟩; exact ⟨⟨hXD, hcard.le⟩, fun ⟨_, h⟩ => by omega⟩
    rw [heq, ← wt_eq_card_filter hNn hk]
    calc ∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard d, pi n k N P.card
        = ∑ _P ∈ (Finset.univ : Finset (Fin N)).powersetCard d, pi n k N d :=
          Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_powersetCard.mp hP).2]
      _ = N.choose d * pi n k N d := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hdiff_nat : (U.card : ℤ) - (V.card : ℤ) = ((W \ V).card : ℤ) - ((W \ U).card : ℤ) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hUW
    have h2 := Finset.card_sdiff_add_card_eq_card hVW
    omega
  rw [← hU, ← hV, hdiff_nat, hWV, hWU, ← sum_ws_eq_pi hd hbound, Finset.sum_range_succ]
  push_cast
  rw [mul_add, Finset.mul_sum, ← sub_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  · exact Finset.sum_congr rfl fun s _ => by ring
  · exact mul_comm _ _

/-! ### 6. Monotonicity of consecutive Frankl family sizes (Lemma `lemma_order`) -/

lemma ws_ratio_ge_one {n k r t d s : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hs1 : 1 ≤ s) (hsr : s < r) (hbound : t + r * d ≤ n)
    (hbal : n - (t + r * (d - 1)) ≤ 2 * (n - k - d) + 1)
    (hwr : 0 < ws n k r t d r) (hl1 : 1 ≤ n - k - d) :
    ws n k r t d r ≤ ws n k r t d s := by
  let N := t + r * (d - 1)
  let M := n - N
  let l := n - k - d
  have hNr : N + r = t + r * d := by
    dsimp [N]; have : r * (d - 1) + r = r * d := by rw [← Nat.mul_succ]; congr 1; omega
    omega
  have hdmax : d ≤ n - k := by
    unfold ws at hwr; rw [if_neg (lt_irrefl r)] at hwr
    split_ifs at hwr with h
    · exact h
    · omega
  have hdl : d + 1 ≤ n - k := by omega
  have hl_le : l ≤ M - r := by
    unfold ws at hwr; rw [if_neg (lt_irrefl r), if_pos hdmax] at hwr
    by_contra hgt; push Not at hgt
    rw [Nat.choose_eq_zero_of_lt (by omega : n - N - r < n - k - d)] at hwr
    omega
  simp only [ws, if_pos hsr, if_pos hdl, if_neg (lt_irrefl r), if_pos hdmax]
  change (M - r).choose l ≤ (M - s - 1).choose (l - 1)
  have h1 : (M - r).choose l ≤ (M - s - 1).choose l := Nat.choose_le_choose l (by omega)
  have h2 : (M - s - 1).choose l ≤ (M - s - 1).choose (l - 1) := by
    have heq := Nat.choose_succ_right_eq (M - s - 1) (l - 1)
    rw [show l - 1 + 1 = l by omega] at heq
    have hmul : (M - s - 1).choose l * l ≤ (M - s - 1).choose (l - 1) * l := by
      rw [heq]; exact Nat.mul_le_mul_left _ (by omega : M - s - 1 - (l - 1) ≤ l)
    exact Nat.le_of_mul_le_mul_right hmul (by omega : 0 < l)
  exact h1.trans h2

lemma ws_ratio_step_le {n k r t d s : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d)
    (hs1 : 1 ≤ s) (hsr : s < r) (hbound : t + r * d ≤ n)
    (hbal : n - (t + r * (d - 1)) ≤ 2 * (n - k - d) + 1)
    (hwr : 0 < ws n k r t d r) (hl1 : 1 ≤ n - k - d) :
    ws n k r t (d - 1) s * ws n k r t d r ≤ ws n k r t d s * ws n k r t (d - 1) r := by
  let N := t + r * (d - 1)
  let M := n - N
  let l := n - k - d
  have hNr : N + r = t + r * d := by
    dsimp [N]; have : r * (d - 1) + r = r * d := by rw [← Nat.mul_succ]; congr 1; omega
    omega
  have hN' : t + r * (d - 1 - 1) + r = N := by
    dsimp [N]; have : r * (d - 2) + r = r * (d - 1) := by rw [← Nat.mul_succ]; congr 1; omega
    rw [show d - 1 - 1 = d - 2 by omega]; omega
  have hdmax : d ≤ n - k := by
    unfold ws at hwr; rw [if_neg (lt_irrefl r)] at hwr
    split_ifs at hwr with h
    · exact h
    · omega
  have hdl : d + 1 ≤ n - k := by omega
  have hl_le : l ≤ M - r := by
    unfold ws at hwr; rw [if_neg (lt_irrefl r), if_pos hdmax] at hwr
    by_contra hgt; push Not at hgt
    rw [Nat.choose_eq_zero_of_lt (by omega : n - N - r < n - k - d)] at hwr
    omega
  have hd1 : d - 1 ≤ n - k := by omega
  have hd1l : d - 1 + 1 ≤ n - k := by omega
  simp only [ws, if_pos hsr, if_pos hdl, if_pos hd1l, if_neg (lt_irrefl r), if_pos hdmax, if_pos hd1]
  have hgoal : (M + r - s - 1).choose l * (M - r).choose l ≤
      (M - s - 1).choose (l - 1) * M.choose (l + 1) := by
    have ratio_eq (M₀ l₀ : ℕ) (h1 : 1 ≤ l₀) (h2 : l₀ ≤ M₀ - r) :
        (((M₀ - s - 1).choose (l₀ - 1) : ℚ) / ((M₀ - r).choose l₀ : ℚ)) =
          ((l₀ : ℚ) / ((M₀ - s - l₀ : ℕ) : ℚ)) *
            ∏ i ∈ Finset.Ico (s + 1) r, ((M₀ - i : ℕ) : ℚ) / ((M₀ - i - l₀ : ℕ) : ℚ) := by
      have step_prod (a : ℕ) (ha1 : s + 1 ≤ a) (ha2 : a ≤ r) :
          (((M₀ - (s + 1)).choose l₀ : ℚ) / ((M₀ - a).choose l₀ : ℚ)) =
            ∏ i ∈ Finset.Ico (s + 1) a, ((M₀ - i : ℕ) : ℚ) / ((M₀ - i - l₀ : ℕ) : ℚ) := by
        induction a with
        | zero => omega
        | succ b ih =>
          by_cases hb : b < s + 1
          · have heq : b + 1 = s + 1 := by omega
            rw [heq]
            have hpos : 0 < (M₀ - (s + 1)).choose l₀ := Nat.choose_pos (by omega)
            rw [Finset.Ico_self, Finset.prod_empty, div_self (Nat.cast_ne_zero (R := ℚ) |>.mpr (ne_of_gt hpos))]
          · have hb1 : s + 1 ≤ b := by omega
            rw [Finset.prod_Ico_succ_top hb1, ← ih hb1 (by omega)]
            have hpos_b : (0 : ℚ) < ((M₀ - b).choose l₀ : ℚ) :=
              Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            have hpos_b1 : (0 : ℚ) < ((M₀ - (b + 1)).choose l₀ : ℚ) :=
              Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            have hpos_d : (0 : ℚ) < ((M₀ - b - l₀ : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
            have hch : (M₀ - b).choose l₀ * (M₀ - b - l₀) =
                (M₀ - (b + 1)).choose l₀ * (M₀ - b) := by
              have hsub : M₀ - b = (M₀ - (b + 1)) + 1 := by omega
              have hfact1 : (M₀ - b).choose l₀ * l₀.factorial * (M₀ - b - l₀).factorial = (M₀ - b).factorial :=
                Nat.choose_mul_factorial_mul_factorial (by omega)
              have hfact2 : (M₀ - (b + 1)).choose l₀ * l₀.factorial * (M₀ - (b + 1) - l₀).factorial = (M₀ - (b + 1)).factorial :=
                Nat.choose_mul_factorial_mul_factorial (by omega)
              have hmb : (M₀ - b).factorial = (M₀ - b) * (M₀ - (b + 1)).factorial := by
                rw [hsub, Nat.factorial_succ]
              have hmd : (M₀ - b - l₀).factorial = (M₀ - b - l₀) * (M₀ - (b + 1) - l₀).factorial := by
                have : M₀ - b - l₀ = (M₀ - (b + 1) - l₀) + 1 := by omega
                rw [this, Nat.factorial_succ]
              have hne : 0 < l₀.factorial * (M₀ - (b + 1) - l₀).factorial :=
                Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
              apply Nat.eq_of_mul_eq_mul_right hne
              calc (M₀ - b).choose l₀ * (M₀ - b - l₀) * (l₀.factorial * (M₀ - (b + 1) - l₀).factorial)
                  = (M₀ - b).choose l₀ * l₀.factorial * ((M₀ - b - l₀) * (M₀ - (b + 1) - l₀).factorial) := by ring
                _ = (M₀ - b).choose l₀ * l₀.factorial * (M₀ - b - l₀).factorial := by rw [← hmd]
                _ = (M₀ - b).factorial := hfact1
                _ = (M₀ - b) * (M₀ - (b + 1)).factorial := hmb
                _ = (M₀ - b) * ((M₀ - (b + 1)).choose l₀ * l₀.factorial * (M₀ - (b + 1) - l₀).factorial) := by rw [← hfact2]
                _ = (M₀ - (b + 1)).choose l₀ * (M₀ - b) * (l₀.factorial * (M₀ - (b + 1) - l₀).factorial) := by ring
            have hchQ : (((M₀ - b).choose l₀ : ℕ) : ℚ) * ((M₀ - b - l₀ : ℕ) : ℚ) =
                (((M₀ - (b + 1)).choose l₀ : ℕ) : ℚ) * ((M₀ - b : ℕ) : ℚ) := by exact_mod_cast hch
            field_simp
            have : (((M₀ - (s + 1)).choose l₀ : ℕ) : ℚ) *
                (((M₀ - b).choose l₀ : ℕ) : ℚ) * ((M₀ - b - l₀ : ℕ) : ℚ) =
                (((M₀ - (s + 1)).choose l₀ : ℕ) : ℚ) *
                (((M₀ - (b + 1)).choose l₀ : ℕ) : ℚ) * ((M₀ - b : ℕ) : ℚ) := by
              rw [mul_assoc, hchQ, ← mul_assoc]
            exact this
      have hfirst : (((M₀ - s - 1).choose (l₀ - 1) : ℕ) : ℚ) / (((M₀ - (s + 1)).choose l₀ : ℕ) : ℚ) =
          (l₀ : ℚ) / ((M₀ - s - l₀ : ℕ) : ℚ) := by
        rw [show M₀ - (s + 1) = M₀ - s - 1 by omega]
        have hpos1 : (0 : ℚ) < ((M₀ - s - 1).choose l₀ : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hpos2 : (0 : ℚ) < ((M₀ - s - l₀ : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
        have hch := Nat.choose_succ_right_eq (M₀ - s - 1) (l₀ - 1)
        rw [show l₀ - 1 + 1 = l₀ by omega, show M₀ - s - 1 - (l₀ - 1) = M₀ - s - l₀ by omega] at hch
        have hchQ : (((M₀ - s - 1).choose l₀ : ℕ) : ℚ) * (l₀ : ℚ) =
            (((M₀ - s - 1).choose (l₀ - 1) : ℕ) : ℚ) * ((M₀ - s - l₀ : ℕ) : ℚ) := by
          exact_mod_cast hch
        field_simp; linarith
      have hpos_mid : (((M₀ - (s + 1)).choose l₀ : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      rw [← step_prod r (by omega) le_rfl, ← hfirst]
      field_simp
    have hq_lhs := ratio_eq (M + r) (l + 1) (by omega) (by omega)
    have hq_rhs := ratio_eq M l hl1 hl_le
    have hfirst_le : ((l + 1 : ℕ) : ℚ) / ((M + r - s - (l + 1) : ℕ) : ℚ) ≤
        (l : ℚ) / ((M - s - l : ℕ) : ℚ) := by
      have hd1_pos : (0 : ℚ) < ((M + r - s - (l + 1) : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have hd2_pos : (0 : ℚ) < ((M - s - l : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ hd1_pos hd2_pos]
      have hnat : (l + 1) * (M - s - l) ≤ l * (M + r - s - (l + 1)) := by
        have hrm : M - s ≤ r * l := by
          have : 2 * l ≤ r * l := Nat.mul_le_mul_right l hr
          omega
        have hsM : s ≤ M := by omega
        have hsMr : s ≤ M + r := by omega
        have hlMs : l ≤ M - s := by omega
        have hlMsr : l + 1 ≤ M + r - s := by omega
        zify [hsM, hsMr, hlMs, hlMsr] at hrm ⊢
        nlinarith
      exact_mod_cast hnat
    have hprod_le : ∏ i ∈ Finset.Ico (s + 1) r, ((M + r - i : ℕ) : ℚ) / ((M + r - i - (l + 1) : ℕ) : ℚ) ≤
        ∏ i ∈ Finset.Ico (s + 1) r, ((M - i : ℕ) : ℚ) / ((M - i - l : ℕ) : ℚ) := by
      refine Finset.prod_le_prod (fun i _ => by positivity) (fun i hi => ?_)
      have hir : i < r := (Finset.mem_Ico.mp hi).2
      have his : s + 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hd1_pos : (0 : ℚ) < ((M + r - i - (l + 1) : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have hd2_pos : (0 : ℚ) < ((M - i - l : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ hd1_pos hd2_pos]
      have hnat : (M + r - i) * (M - i - l) ≤ (M - i) * (M + r - i - (l + 1)) := by
        have hrm : M - i ≤ r * l := by
          have : 2 * l ≤ r * l := Nat.mul_le_mul_right l hr
          omega
        zify [show i ≤ M by omega, show i ≤ M + r by omega, show l ≤ M - i by omega,
              show l + 1 ≤ M + r - i by omega]
        nlinarith
      exact_mod_cast hnat
    have hratio_le : (((M + r - s - 1).choose l : ℕ) : ℚ) / (((M + r - r).choose (l + 1) : ℕ) : ℚ) ≤
        (((M - s - 1).choose (l - 1) : ℕ) : ℚ) / (((M - r).choose l : ℕ) : ℚ) := by
      have hq_lhs' : (((M + r - s - 1).choose l : ℕ) : ℚ) / (((M + r - r).choose (l + 1) : ℕ) : ℚ) =
          (((l + 1 : ℕ) : ℚ) / ((M + r - s - (l + 1) : ℕ) : ℚ)) *
            ∏ i ∈ Finset.Ico (s + 1) r, ((M + r - i : ℕ) : ℚ) / ((M + r - i - (l + 1) : ℕ) : ℚ) := by
        simpa using hq_lhs
      rw [hq_lhs', hq_rhs]
      exact mul_le_mul hfirst_le hprod_le (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    rw [show M + r - r = M by omega] at hratio_le
    have hden1 : (0 : ℚ) < ((M.choose (l + 1) : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hden2 : (0 : ℚ) < (((M - r).choose l : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [div_le_div_iff₀ hden1 hden2] at hratio_le
    exact_mod_cast hratio_le
  convert hgoal using 2 <;> congr 1 <;> omega

lemma choose_ratio_eq_prod (a b s : ℕ) (hba : b ≤ a) :
    (((a + s).choose b : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) =
      ∏ i ∈ Finset.range s, (1 + (b : ℚ) / ((a - b + i + 1 : ℕ) : ℚ)) := by
  induction s with
  | zero =>
    have hpos : (a.choose b : ℕ) ≠ 0 := ne_of_gt (Nat.choose_pos hba)
    rw [Finset.range_zero, Finset.prod_empty, add_zero, div_self (Nat.cast_ne_zero (R := ℚ) |>.mpr hpos)]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hpos1 : (0 : ℚ) < ((a.choose b : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hba)
    have hpos2 : (0 : ℚ) < (((a + k).choose b : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpos3 : (0 : ℚ) < ((a - b + k + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hch : (a + k + 1).choose b * (a - b + k + 1) = (a + k).choose b * (a + k + 1) := by
      have hf1 : (a + k + 1).choose b * b.factorial * (a - b + k + 1).factorial = (a + k + 1).factorial := by
        rw [show a - b + k + 1 = a + k + 1 - b by omega]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      have hf2 : (a + k).choose b * b.factorial * (a - b + k).factorial = (a + k).factorial := by
        rw [show a - b + k = a + k - b by omega]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      have hne : 0 < b.factorial * (a - b + k).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hne
      calc (a + k + 1).choose b * (a - b + k + 1) * (b.factorial * (a - b + k).factorial)
          = (a + k + 1).choose b * b.factorial * ((a - b + k + 1) * (a - b + k).factorial) := by ring
        _ = (a + k + 1).choose b * b.factorial * (a - b + k + 1).factorial := by rw [← Nat.factorial_succ]
        _ = (a + k + 1).factorial := hf1
        _ = (a + k + 1) * (a + k).factorial := Nat.factorial_succ _
        _ = (a + k + 1) * ((a + k).choose b * b.factorial * (a - b + k).factorial) := by rw [hf2]
        _ = (a + k).choose b * (a + k + 1) * (b.factorial * (a - b + k).factorial) := by ring
    have hchQ : (((a + k + 1).choose b : ℕ) : ℚ) * ((a - b + k + 1 : ℕ) : ℚ) =
        (((a + k).choose b : ℕ) : ℚ) * ((a + k + 1 : ℕ) : ℚ) := by exact_mod_cast hch
    rw [show a + (k + 1) = a + k + 1 by omega]
    field_simp
    have : ((a - b + k + 1 : ℕ) : ℚ) + (b : ℚ) = ((a + k + 1 : ℕ) : ℚ) := by
      exact_mod_cast (show (a - b + k + 1) + b = a + k + 1 by omega)
    rw [this]; linarith

lemma B_step_gt {n k r t d : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hd : 2 ≤ d)
    (hk : k ≤ n) (hbound : t + r * d ≤ n) (hcond : 2 * k + 3 ≤ n + t + r)
    (hgt : franklWt n k r t (d - 1) < franklWt n k r t d) :
    franklWt n k r t (d - 2) < franklWt n k r t (d - 1) := by
  let N := t + r * (d - 1)
  have hN_ge_d : d ≤ N := by
    dsimp [N]; have : 2 * (d - 1) ≤ r * (d - 1) := Nat.mul_le_mul_right (d - 1) hr; omega
  have hN_pos : 0 < N.choose d := Nat.choose_pos hN_ge_d
  have hdiff := B_diff_eq (n := n) (k := k) (r := r) (t := t) (d := d) (by omega) hbound hk
  have hlt_z : (franklWt n k r t (d - 1) : ℤ) - (franklWt n k r t d : ℤ) < 0 := by omega
  rw [hdiff] at hlt_z
  have hsum_nonneg : 0 ≤ ∑ s ∈ Finset.range r,
      (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (N.choose d : ℤ)) := by
    refine Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) ?_
    have := Nat.choose_le_choose d (Nat.le_add_right N s)
    exact sub_nonneg.mpr (by exact_mod_cast this)
  have hwr_pos : 0 < ws n k r t d r := by
    by_contra h0; push Not at h0
    have : ws n k r t d r = 0 := by omega
    rw [this] at hlt_z; simp at hlt_z
    exact (not_lt_of_ge hsum_nonneg) hlt_z
  have hdmax : d ≤ n - k := by
    unfold ws at hwr_pos; rw [if_neg (lt_irrefl r)] at hwr_pos
    split_ifs at hwr_pos with h
    · exact h
    · omega
  have hbal := balance_ineq hr hd hcond hdmax
  have hrise : ∑ s ∈ Finset.Ico 1 r,
      ((ws n k r t d s : ℚ) / (ws n k r t d r : ℚ)) *
        ((((N + s).choose d : ℚ) / (N.choose d : ℚ)) - 1) < 1 := by
    have hlt_q : (∑ s ∈ Finset.range r,
        (ws n k r t d s : ℚ) * (((N + s).choose d : ℚ) - (N.choose d : ℚ))) <
        (ws n k r t d r : ℚ) * (N.choose d : ℚ) := by
      have : ((∑ s ∈ Finset.range r,
          (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (N.choose d : ℤ))) : ℤ) <
          (ws n k r t d r : ℤ) * (N.choose d : ℤ) := by linarith
      exact_mod_cast this
    have hsum_eq : ∑ s ∈ Finset.range r,
        (ws n k r t d s : ℚ) * (((N + s).choose d : ℚ) - (N.choose d : ℚ)) =
        ∑ s ∈ Finset.Ico 1 r,
          (ws n k r t d s : ℚ) * (((N + s).choose d : ℚ) - (N.choose d : ℚ)) := by
      have hsplit : Finset.range r = insert 0 (Finset.Ico 1 r) := by
        ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]; simp
    rw [hsum_eq] at hlt_q
    have hdenom : (0 : ℚ) < (ws n k r t d r : ℚ) * (N.choose d : ℚ) :=
      mul_pos (Nat.cast_pos.mpr hwr_pos) (Nat.cast_pos.mpr hN_pos)
    calc ∑ s ∈ Finset.Ico 1 r,
          ((ws n k r t d s : ℚ) / (ws n k r t d r : ℚ)) *
            ((((N + s).choose d : ℚ) / (N.choose d : ℚ)) - 1)
        = (∑ s ∈ Finset.Ico 1 r,
            (ws n k r t d s : ℚ) * (((N + s).choose d : ℚ) - (N.choose d : ℚ))) /
            ((ws n k r t d r : ℚ) * (N.choose d : ℚ)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hwne : (ws n k r t d r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwr_pos.ne'
          have hNne : (N.choose d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
          field_simp
      _ < 1 := (div_lt_one hdenom).mpr hlt_q
  have hl1 : 1 ≤ n - k - d := by
    have hNr : N + r = t + r * d := by
      dsimp [N]; have : r * (d - 1) + r = r * d := by rw [← Nat.mul_succ]; congr 1; omega
      omega
    omega
  have hrt : r ≤ t := by
    have hlow : ((r - 1 : ℕ) : ℚ) * ((d : ℚ) / ((N - d + 1 : ℕ) : ℚ)) ≤
        ∑ s ∈ Finset.Ico 1 r,
          ((ws n k r t d s : ℚ) / (ws n k r t d r : ℚ)) *
            ((((N + s).choose d : ℚ) / (N.choose d : ℚ)) - 1) := by
      calc ((r - 1 : ℕ) : ℚ) * ((d : ℚ) / ((N - d + 1 : ℕ) : ℚ))
          = ∑ _s ∈ Finset.Ico 1 r, (1 : ℚ) * ((d : ℚ) / ((N - d + 1 : ℕ) : ℚ)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, one_mul]
        _ ≤ ∑ s ∈ Finset.Ico 1 r,
            ((ws n k r t d s : ℚ) / (ws n k r t d r : ℚ)) *
              ((((N + s).choose d : ℚ) / (N.choose d : ℚ)) - 1) := by
            refine Finset.sum_le_sum fun s hs => ?_
            obtain ⟨hs1, hsr⟩ := Finset.mem_Ico.mp hs
            have hw1 : (1 : ℚ) ≤ (ws n k r t d s : ℚ) / (ws n k r t d r : ℚ) := by
              rw [le_div_iff₀ (Nat.cast_pos.mpr hwr_pos), one_mul]
              exact_mod_cast ws_ratio_ge_one hr (by omega) hs1 hsr hbound hbal hwr_pos hl1
            have hc1 : (d : ℚ) / ((N - d + 1 : ℕ) : ℚ) ≤
                (((N + s).choose d : ℚ) / (N.choose d : ℚ)) - 1 := by
              have hmono : ((N + 1).choose d : ℚ) / (N.choose d : ℚ) ≤
                  ((N + s).choose d : ℚ) / (N.choose d : ℚ) := by
                refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
                exact_mod_cast Nat.choose_le_choose d (by omega : N + 1 ≤ N + s)
              have hval : ((N + 1).choose d : ℚ) / (N.choose d : ℚ) =
                  1 + (d : ℚ) / ((N - d + 1 : ℕ) : ℚ) := by
                have := choose_ratio_eq_prod N d 1 hN_ge_d
                simpa [Finset.range_one] using this
              linarith
            exact mul_le_mul hw1 hc1 (by positivity) (by positivity)
    have hlt1 : ((r - 1 : ℕ) : ℚ) * ((d : ℚ) / ((N - d + 1 : ℕ) : ℚ)) < 1 :=
      lt_of_le_of_lt hlow hrise
    have hden_pos : (0 : ℚ) < ((N - d + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [mul_div_assoc', div_lt_one hden_pos] at hlt1
    have hnat : (r - 1) * d < N - d + 1 := by exact_mod_cast hlt1
    have hNr : N + r = t + r * d := by
      dsimp [N]; have : r * (d - 1) + r = r * d := by rw [← Nat.mul_succ]; congr 1; omega
      omega
    have hrd : (r - 1) * d + d = r * d := by rw [← Nat.succ_mul]; congr 1; omega
    omega
  let N' := t + r * (d - 1 - 1)
  have hN'_ge : d - 1 ≤ N' := by
    have hsub : d - 1 - 1 = d - 2 := by omega
    have hm : 2 * (d - 2) ≤ r * (d - 2) := Nat.mul_le_mul_right (d - 2) hr
    dsimp [N']; rw [hsub]; omega
  have hN'_pos : 0 < N'.choose (d - 1) := Nat.choose_pos hN'_ge
  have hbound' : t + r * (d - 1) ≤ n := by
    have := Nat.mul_le_mul_left r (show d - 1 ≤ d by omega); omega
  have hwr'_pos : 0 < ws n k r t (d - 1) r := by
    have hd1 : d - 1 ≤ n - k := by omega
    unfold ws; rw [if_neg (lt_irrefl r), if_pos hd1]
    have hNr : N + r = t + r * d := by
      dsimp [N]; have : r * (d - 1) + r = r * d := by rw [← Nat.mul_succ]; congr 1; omega
      omega
    have hl_le : n - k - d ≤ n - N - r := by
      unfold ws at hwr_pos; rw [if_neg (lt_irrefl r), if_pos hdmax] at hwr_pos
      by_contra hgt; push Not at hgt
      rw [Nat.choose_eq_zero_of_lt (by omega : n - N - r < n - k - d)] at hwr_pos
      omega
    exact Nat.choose_pos (by
      have : t + r * (d - 1 - 1) + r = N := by
        dsimp [N]; have : r * (d - 2) + r = r * (d - 1) := by rw [← Nat.mul_succ]; congr 1; omega
        rw [show d - 1 - 1 = d - 2 by omega]; omega
      omega)
  have hrise' : ∑ s ∈ Finset.Ico 1 r,
      ((ws n k r t (d - 1) s : ℚ) / (ws n k r t (d - 1) r : ℚ)) *
        ((((N' + s).choose (d - 1) : ℚ) / (N'.choose (d - 1) : ℚ)) - 1) < 1 := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun s hs => ?_) hrise
    obtain ⟨hs1, hsr⟩ := Finset.mem_Ico.mp hs
    have hw_le : (ws n k r t (d - 1) s : ℚ) / (ws n k r t (d - 1) r : ℚ) ≤
        (ws n k r t d s : ℚ) / (ws n k r t d r : ℚ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hwr'_pos) (Nat.cast_pos.mpr hwr_pos)]
      exact_mod_cast ws_ratio_step_le hr hd hs1 hsr hbound hbal hwr_pos hl1
    have hc_le : ((N' + s).choose (d - 1) : ℚ) / (N'.choose (d - 1) : ℚ) ≤
        ((N + s).choose d : ℚ) / (N.choose d : ℚ) := by
      rw [choose_ratio_eq_prod N' (d - 1) s hN'_ge, choose_ratio_eq_prod N d s hN_ge_d]
      refine Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
      refine add_le_add le_rfl ?_
      have hd1p : (0 : ℚ) < ((N' - (d - 1) + i + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have hd2p : (0 : ℚ) < ((N - d + i + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ hd1p hd2p]
      have hnat : (d - 1) * (N - d + i + 1) ≤ d * (N' - (d - 1) + i + 1) := by
        have hN_eq : N - d = (r - 1) * (d - 1) + (t - 1) := by
          dsimp [N]
          have : r * (d - 1) = (r - 1) * (d - 1) + (d - 1) := by rw [← Nat.succ_mul]; congr 1; omega
          omega
        have hN'_eq : N' - (d - 1) = (r - 1) * (d - 2) + (t - 1) := by
          dsimp [N']
          rw [show d - 1 - 1 = d - 2 by omega]
          have : r * (d - 2) = (r - 1) * (d - 2) + (d - 2) := by rw [← Nat.succ_mul]; congr 1; omega
          omega
        rw [hN_eq, hN'_eq]
        zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 1 ≤ r by omega, show 1 ≤ t by omega,
              show r ≤ t by omega]
        nlinarith
      exact_mod_cast hnat
    have hnonneg : 0 ≤ (((N' + s).choose (d - 1) : ℚ) / (N'.choose (d - 1) : ℚ)) - 1 := by
      have : (1 : ℚ) ≤ ((N' + s).choose (d - 1) : ℚ) / (N'.choose (d - 1) : ℚ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hN'_pos), one_mul]
        exact_mod_cast Nat.choose_le_choose (d - 1) (Nat.le_add_right N' s)
      linarith
    exact mul_le_mul hw_le (by linarith) hnonneg (by positivity)
  have hdiff' := B_diff_eq (n := n) (k := k) (r := r) (t := t) (d := d - 1) (by omega) hbound' hk
  have hden' : (0 : ℚ) < (ws n k r t (d - 1) r : ℚ) * (N'.choose (d - 1) : ℚ) :=
    mul_pos (Nat.cast_pos.mpr hwr'_pos) (Nat.cast_pos.mpr hN'_pos)
  have hsum_lt : ∑ s ∈ Finset.range r,
      (ws n k r t (d - 1) s : ℚ) * (((N' + s).choose (d - 1) : ℚ) - (N'.choose (d - 1) : ℚ)) <
      (ws n k r t (d - 1) r : ℚ) * (N'.choose (d - 1) : ℚ) := by
    have hsplit : Finset.range r = insert 0 (Finset.Ico 1 r) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [add_zero, sub_self, mul_zero, zero_add]
    have heq : (∑ s ∈ Finset.Ico 1 r,
          (ws n k r t (d - 1) s : ℚ) * (((N' + s).choose (d - 1) : ℚ) - (N'.choose (d - 1) : ℚ))) /
          ((ws n k r t (d - 1) r : ℚ) * (N'.choose (d - 1) : ℚ)) =
        ∑ s ∈ Finset.Ico 1 r,
          ((ws n k r t (d - 1) s : ℚ) / (ws n k r t (d - 1) r : ℚ)) *
            ((((N' + s).choose (d - 1) : ℚ) / (N'.choose (d - 1) : ℚ)) - 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hwne : (ws n k r t (d - 1) r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwr'_pos.ne'
      have hNne : (N'.choose (d - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN'_pos.ne'
      field_simp
    exact (div_lt_one hden').mp (heq.symm ▸ hrise')
  have hsum_lt_z : (∑ s ∈ Finset.range r,
      (ws n k r t (d - 1) s : ℤ) * (((N' + s).choose (d - 1) : ℤ) - (N'.choose (d - 1) : ℤ))) <
      (ws n k r t (d - 1) r : ℤ) * (N'.choose (d - 1) : ℤ) := by exact_mod_cast hsum_lt
  have hsub_eq : d - 1 - 1 = d - 2 := by omega
  rw [hsub_eq] at hdiff'
  dsimp only [N'] at hsum_lt_z
  rw [hsub_eq] at hsum_lt_z
  omega

lemma B_monotone_of_gt {n k r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hk : k ≤ n)
    (hcond : 2 * k + 3 ≤ n + t + r) :
    ∀ d : ℕ, 1 ≤ d → t + r * d ≤ n →
      franklWt n k r t (d - 1) < franklWt n k r t d →
      ∀ j < d, franklWt n k r t j ≤ franklWt n k r t (d - 1) := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ a ih =>
    intro _ hbound hgt j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hja | rfl
    · have ha1 : 1 ≤ a := by omega
      have hbound' : t + r * a ≤ n := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left r (Nat.le_succ a)) t) hbound
      have hgt' := B_step_gt hr ht (show 2 ≤ a + 1 by omega) hk hbound hcond hgt
      rw [show a + 1 - 2 = a - 1 by omega, show a + 1 - 1 = a by omega] at hgt'
      exact (ih ha1 hbound' hgt' j hja).trans hgt'.le
    · exact le_rfl

/-! ### 7. Permutation expectation and completion claim -/

lemma exists_perm_image_eq {R : ℕ} {s₁ s₂ : Finset (Fin R)} (h : s₁.card = s₂.card) :
    ∃ σ : Equiv.Perm (Fin R), s₁.image σ = s₂ := by
  have hc : (s₁ᶜ : Finset (Fin R)).card = (s₂ᶜ : Finset (Fin R)).card := by
    rw [Finset.card_compl, Finset.card_compl, h]
  let e1 : s₁ ≃ s₂ := Finset.equivOfCardEq h
  let e2 : (s₁ᶜ : Finset (Fin R)) ≃ (s₂ᶜ : Finset (Fin R)) := Finset.equivOfCardEq hc
  let σ : Equiv.Perm (Fin R) :=
    { toFun := fun x => if hx : x ∈ s₁ then (e1 ⟨x, hx⟩).val else (e2 ⟨x, Finset.mem_compl.mpr hx⟩).val
      invFun := fun y => if hy : y ∈ s₂ then (e1.symm ⟨y, hy⟩).val else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).val
      left_inv := fun x => by
        by_cases hx : x ∈ s₁
        · simp [hx, (e1 ⟨x, hx⟩).property]
        · have hy : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).val ∉ s₂ :=
            Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).property
          simp [hx, hy]
      right_inv := fun y => by
        by_cases hy : y ∈ s₂
        · simp [hy, (e1.symm ⟨y, hy⟩).property]
        · have hx : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).val ∉ s₁ :=
            Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).property
          simp [hy, hx] }
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [σ, Equiv.coe_fn_mk, dif_pos hx]
    exact (e1 ⟨x, hx⟩).property
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).property, ?_⟩
    simp [σ, (e1.symm ⟨y, hy⟩).property]

lemma card_perm_image_eq_const {R : ℕ} {T s₁ s₂ : Finset (Fin R)}
    (h1 : s₁.card = T.card) (h2 : s₂.card = T.card) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin R) => T.image π = s₁).card =
    (Finset.univ.filter fun π : Equiv.Perm (Fin R) => T.image π = s₂).card := by
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq (h1.trans h2.symm)
  refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
  · intro π hπ
    have heq := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    calc T.image (σ * π) = (T.image π).image σ := by rw [Finset.image_image]; rfl
      _ = s₁.image σ := by rw [heq]
      _ = s₂ := hσ
  · intro π₁ _ π₂ _ h; exact mul_left_cancel h
  · intro π hπ
    have heq := (Finset.mem_filter.mp hπ).2
    refine ⟨σ⁻¹ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left σ π⟩
    have hσ' : s₂.image (⇑(σ⁻¹ : Equiv.Perm (Fin R))) = s₁ := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [← hσ] at hw; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        simpa using hz
      · intro hx
        exact ⟨σ x, by rw [← hσ]; exact Finset.mem_image_of_mem σ hx, by simp⟩
    have h1' : T.image (⇑(σ⁻¹ * π)) = (T.image (⇑π)).image (⇑(σ⁻¹ : Equiv.Perm (Fin R))) := by
      ext x; simp only [Finset.mem_image, Equiv.Perm.mul_apply]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨π a, ⟨a, ha, rfl⟩, h⟩,
             fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩⟩
    rw [h1', heq, hσ']

lemma perm_expectation {R l : ℕ} (hl : l ≤ R) (T : Finset (Fin R)) (hT : T.card = l)
    (Q : Finset (Fin R) → Prop) [DecidablePred Q] :
    R.choose l * (Finset.univ.filter fun π : Equiv.Perm (Fin R) => Q (T.image π)).card =
      R.factorial * (((Finset.univ : Finset (Fin R)).powersetCard l).filter Q).card := by
  let S := (Finset.univ : Finset (Fin R)).powersetCard l
  have hSc : S.card = R.choose l := by simp [S, Finset.card_powersetCard]
  have hfib_sum (F : Finset (Fin R) → Prop) [DecidablePred F] :
      (Finset.univ.filter fun π : Equiv.Perm (Fin R) => F (T.image π)).card =
      ∑ s ∈ S.filter F, (Finset.univ.filter fun π : Equiv.Perm (Fin R) => T.image π = s).card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Equiv.Perm (Fin R)))) (t := S.filter F)
      (g := fun π : Equiv.Perm (Fin R) => T.image π)
    rw [h]; congr 1; ext π
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, Finset.card_image_of_injective _ π.injective, hT]
  obtain ⟨s₀, hs₀⟩ := Finset.powersetCard_nonempty.mpr
    (by simpa [Fintype.card_fin] using hl : l ≤ (Finset.univ : Finset (Fin R)).card)
  let c := (Finset.univ.filter fun π : Equiv.Perm (Fin R) => T.image π = s₀).card
  have hconst (s : Finset (Fin R)) (hs : s ∈ S) :
      (Finset.univ.filter fun π : Equiv.Perm (Fin R) => T.image π = s).card = c :=
    card_perm_image_eq_const ((Finset.mem_powersetCard.mp hs).2.trans hT.symm)
      ((Finset.mem_powersetCard.mp hs₀).2.trans hT.symm)
  have htotal : R.factorial = R.choose l * c := by
    have h1 := hfib_sum (fun _ => True)
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    rw [h1, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hSc]
  have hQ := hfib_sum Q
  rw [Finset.sum_congr rfl fun s hs => hconst s (Finset.mem_filter.mp hs).1,
    Finset.sum_const, smul_eq_mul] at hQ
  rw [hQ, htotal]; ring

lemma completion_claim {N m r t : ℕ} (hNm : N ≤ m) {G : Finset (Finset (Fin m))}
    (hadm : admissible r t m G) (hshift : isRightShifted G)
    (a₀ : Fin r → Finset (Fin m)) (ha₀ : ∀ j, a₀ j ∈ G)
    (hbad : N - t < (Finset.univ.biUnion fun j => proj hNm (a₀ j)).card) :
    (∑ j, (proj hNm (a₀ j)).card) + (Finset.univ.biUnion fun j => suff (N := N) (a₀ j)).card ≤ m - t := by
  by_contra hgt; push Not at hgt
  let pool := Finset.univ.filter fun a : Fin r → Finset (Fin m) =>
    (∀ j, a j ∈ G) ∧
    Finset.univ.biUnion (fun j => proj hNm (a j)) = Finset.univ.biUnion (fun j => proj hNm (a₀ j)) ∧
    m - t < (∑ j, (proj hNm (a j)).card) + (Finset.univ.biUnion fun j => suff (N := N) (a j)).card
  have h0 : a₀ ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀, rfl, hgt⟩
  obtain ⟨a, ha, hmin⟩ := pool.exists_min_image (fun a => ∑ j, (proj hNm (a j)).card) ⟨a₀, h0⟩
  obtain ⟨haG, haU, haGt⟩ := (Finset.mem_filter.mp ha).2
  by_cases hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (proj hNm (a i)) (proj hNm (a j))
  · have hsum_eq : ∑ j, (proj hNm (a j)).card = (Finset.univ.biUnion fun j => proj hNm (a j)).card :=
      (Finset.card_biUnion fun i _ j _ hij => hdisj i j hij).symm
    have hcard := biUnion_card_eq_proj_add_suff hNm a
    have hbound := hadm a haG
    omega
  · push Not at hdisj
    obtain ⟨i, j, hij, hnd⟩ := hdisj
    obtain ⟨x, hxi, hxj⟩ := Finset.not_disjoint_iff.mp hnd
    have hsuff_lt : (Finset.univ.biUnion fun u => suff (N := N) (a u)).card < m - N := by
      by_contra hge; push Not at hge
      have hcard := biUnion_card_eq_proj_add_suff hNm a
      have hbound := hadm a haG
      rw [haU] at hcard; omega
    obtain ⟨y, hy⟩ : ∃ y : Fin (m - N), y ∉ Finset.univ.biUnion fun u => suff (N := N) (a u) := by
      by_contra hall; push Not at hall
      have : Finset.univ.biUnion (fun u => suff (N := N) (a u)) = Finset.univ :=
        Finset.eq_univ_of_forall hall
      rw [this, Finset.card_univ, Fintype.card_fin] at hsuff_lt; omega
    have hya : ∀ u : Fin r, y ∉ suff (N := N) (a u) := fun u hu =>
      hy (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩)
    let ai' := joinSet hNm ((proj hNm (a i)).erase x) (insert y (suff (N := N) (a i)))
    have hai'_mem : ai' ∈ G := by
      have horig : joinSet hNm (proj hNm (a i)) ((insert y (suff (N := N) (a i))).erase y) ∈ G := by
        rw [Finset.erase_insert (hya i), joinSet_proj_suff hNm]; exact haG i
      exact rightShift_drop_one hNm hshift hxi (Finset.mem_insert_self y _) horig
    let b := Function.update a i ai'
    have hbG (u : Fin r) : b u ∈ G := by
      by_cases hu : u = i
      · subst hu; simpa [b] using hai'_mem
      · simpa [b, hu] using haG u
    have hb_proj (u : Fin r) : proj hNm (b u) = if u = i then (proj hNm (a i)).erase x else proj hNm (a u) := by
      by_cases hu : u = i
      · subst hu; simp [b, ai', proj_joinSet]
      · simp [b, hu]
    have hb_suff (u : Fin r) : suff (N := N) (b u) = if u = i then insert y (suff (N := N) (a i)) else suff (N := N) (a u) := by
      by_cases hu : u = i
      · subst hu; simp [b, ai', suff_joinSet]
      · simp [b, hu]
    have hbU : Finset.univ.biUnion (fun u => proj hNm (b u)) = Finset.univ.biUnion (fun u => proj hNm (a u)) := by
      ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hb_proj]
      constructor
      · rintro ⟨u, hu⟩
        split_ifs at hu with h
        · exact ⟨i, Finset.mem_of_mem_erase hu⟩
        · exact ⟨u, hu⟩
      · rintro ⟨u, hu⟩
        by_cases hz : z = x
        · subst hz; exact ⟨j, by rw [if_neg hij.symm]; exact hxj⟩
        · by_cases hui : u = i
          · subst hui; exact ⟨u, by rw [if_pos rfl]; exact Finset.mem_erase_of_ne_of_mem hz hu⟩
          · exact ⟨u, by rw [if_neg hui]; exact hu⟩
    have hb_sum : (∑ u, (proj hNm (b u)).card) + 1 = ∑ u, (proj hNm (a u)).card := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
          ← Finset.sum_erase_add _ (fun u => (proj hNm (a u)).card) (Finset.mem_univ i)]
      have hrest : ∑ u ∈ Finset.univ.erase i, (proj hNm (b u)).card =
          ∑ u ∈ Finset.univ.erase i, (proj hNm (a u)).card :=
        Finset.sum_congr rfl fun u hu => by rw [hb_proj, if_neg (Finset.mem_erase.mp hu).1]
      rw [hrest, hb_proj, if_pos rfl]
      have hpos := Finset.card_erase_add_one hxi
      omega
    have hb_suff_u : Finset.univ.biUnion (fun u => suff (N := N) (b u)) =
        insert y (Finset.univ.biUnion fun u => suff (N := N) (a u)) := by
      ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hb_suff, Finset.mem_insert]
      constructor
      · rintro ⟨u, hu⟩
        split_ifs at hu with h
        · rcases Finset.mem_insert.mp hu with rfl | h2
          · exact Or.inl rfl
          · exact Or.inr ⟨i, h2⟩
        · exact Or.inr ⟨u, hu⟩
      · rintro (hze | ⟨u, hu⟩)
        · exact ⟨i, by rw [if_pos rfl, hze]; exact Finset.mem_insert_self y _⟩
        · by_cases hui : u = i
          · subst hui; exact ⟨u, by rw [if_pos rfl]; exact Finset.mem_insert_of_mem hu⟩
          · exact ⟨u, by rw [if_neg hui]; exact hu⟩
    have hb_suff_card : (Finset.univ.biUnion fun u => suff (N := N) (b u)).card =
        (Finset.univ.biUnion fun u => suff (N := N) (a u)).card + 1 := by
      rw [hb_suff_u, Finset.card_insert_of_notMem hy]
    have hb_mem : b ∈ pool := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hbG, hbU.trans haU, by omega⟩
    have := hmin b hb_mem
    omega

/-! ### 8. Random projection, pure prefixes, deletion, admissibility, and projection lemma -/

def segZ {R : ℕ} (d : ℕ) (ℓ : ℕ → ℕ) (π : Equiv.Perm (Fin R)) (i : ℕ) : Finset (Fin R) :=
  (if d ≤ i then
    Finset.univ.filter fun z : Fin R => z.val < ℓ i
  else
    Finset.univ.filter fun z : Fin R => R ≤ z.val + ℓ i).image π

def suffixY {N m n : ℕ} (hmn : m ≤ n) (d : ℕ) (ℓ : ℕ → ℕ)
    (π : Equiv.Perm (Fin (n - N))) (i : ℕ) : Finset (Fin (m - N)) :=
  restrictS (N := N) hmn (segZ d ℓ π i)

lemma card_segZ_base {R d : ℕ} {ℓ : ℕ → ℕ} {i : ℕ} (hℓ : ℓ i ≤ R) :
    (if d ≤ i then
      Finset.univ.filter fun z : Fin R => z.val < ℓ i
    else
      Finset.univ.filter fun z : Fin R => R ≤ z.val + ℓ i).card = ℓ i := by
  split_ifs with h
  · exact card_initial_fin hℓ
  · exact card_final_fin hℓ

lemma segZ_cover {R d : ℕ} {ℓ : ℕ → ℕ} (π : Equiv.Perm (Fin R))
    {i j : ℕ} (hi : d ≤ i) (hj : j < d) (hsum : R ≤ ℓ i + ℓ j) :
    segZ d ℓ π i ∪ segZ d ℓ π j = Finset.univ := by
  ext y
  simp only [segZ, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, if_pos hi, if_neg (not_le_of_gt hj), iff_true]
  let z := π.symm y
  by_cases hz : z.val < ℓ i
  · exact Or.inl ⟨z, hz, π.apply_symm_apply y⟩
  · exact Or.inr ⟨z, by omega, π.apply_symm_apply y⟩

lemma segZ_disjoint_or_cover {R d : ℕ} {ℓ : ℕ → ℕ} (π : Equiv.Perm (Fin R))
    {i j : ℕ} (hi : d ≤ i) (hj : j < d) :
    Disjoint (segZ d ℓ π i) (segZ d ℓ π j) ∨ segZ d ℓ π i ∪ segZ d ℓ π j = Finset.univ := by
  by_cases hsum : R ≤ ℓ i + ℓ j
  · exact Or.inr (segZ_cover π hi hj hsum)
  · left
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [segZ, if_pos hi, if_neg (not_le_of_gt hj), Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hy1 hy2
    obtain ⟨z1, hz1, rfl⟩ := hy1
    obtain ⟨z2, hz2, heq⟩ := hy2
    have : z2 = z1 := π.injective heq
    subst this; omega

lemma suffixY_sum_expectation {n k N m d : ℕ} (hNm : N ≤ m) (hmn : m ≤ n) (hk : k ≤ n)
    (G : Finset (Finset (Fin m))) :
    let R := n - N
    let ℓ := fun i : ℕ => n - k - i
    let possible := fun i : ℕ => i ≤ n - k ∧ ℓ i ≤ R
    let H0 := fun π : Equiv.Perm (Fin R) =>
      Finset.univ.filter fun P : Finset (Fin N) =>
        possible P.card ∧ joinSet hNm P (suffixY hmn d ℓ π P.card) ∈ G
    ∑ π : Equiv.Perm (Fin R), wt n k N (H0 π) = R.factorial * wt n k m G := by
  intro R ℓ possible H0
  have hswap : ∑ π : Equiv.Perm (Fin R), wt n k N (H0 π) =
      ∑ P : Finset (Fin N),
        pi n k N P.card * (Finset.univ.filter fun π : Equiv.Perm (Fin R) =>
          possible P.card ∧ joinSet hNm P (suffixY hmn d ℓ π P.card) ∈ G).card := by
    simp only [wt, H0]
    conv_lhs => arg 2; ext π; rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hswap, wt_eq_card_filter hmn hk]
  have hfib' : (∑ P : Finset (Fin N),
      ((((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter fun X => proj hmn X ∈ G).filter
        (fun X => proj (hNm.trans hmn) X = P)).card) =
      (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter fun X => proj hmn X ∈ G).card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (s := ((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter fun X => proj hmn X ∈ G)
      (t := (Finset.univ : Finset (Finset (Fin N)))) (g := proj (hNm.trans hmn))
    rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at h
    exact h
  rw [← hfib', Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases hpos : possible P.card
  · have hpi : pi n k N P.card = R.choose (ℓ P.card) := by rw [pi, if_pos hpos.1]
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin R) =>
          possible P.card ∧ joinSet hNm P (suffixY hmn d ℓ π P.card) ∈ G) =
        Finset.univ.filter fun π : Equiv.Perm (Fin R) =>
          joinSet hNm P (restrictS hmn (segZ d ℓ π P.card)) ∈ G := by
      ext π; simp [hpos, suffixY]
    rw [hpi, hfilt]
    let T : Finset (Fin R) :=
      if d ≤ P.card then Finset.univ.filter fun z => z.val < ℓ P.card
      else Finset.univ.filter fun z => R ≤ z.val + ℓ P.card
    have hT : T.card = ℓ P.card := card_segZ_base hpos.2
    have hexp := perm_expectation hpos.2 T hT (fun s => joinSet hNm P (restrictS hmn s) ∈ G)
    change R.choose (ℓ P.card) * (Finset.univ.filter fun π : Equiv.Perm (Fin R) =>
      joinSet hNm P (restrictS hmn (T.image π)) ∈ G).card = _
    rw [hexp]
    congr 1
    refine Finset.card_bij (fun A _ => joinSet (hNm.trans hmn) P A) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAP, hAG⟩ := Finset.mem_filter.mp hA
      have hAc := (Finset.mem_powersetCard.mp hAP).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, proj_joinSet _ P A⟩
      · rw [card_joinSet, hAc]; dsimp [ℓ]; have := hpos.1; omega
      · have hpm : proj hmn (joinSet (hNm.trans hmn) P A) = joinSet hNm P (restrictS hmn A) := by
          ext x; simp only [mem_proj, joinSet, Finset.mem_union, mem_embedPrefix, mem_embedSuffix,
            restrictS, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hx : x.val < N
          · simp [hx, show ¬(N ≤ x.val) by omega]
          · simp [hx, show N ≤ x.val by omega]
        rw [hpm]; exact hAG
    · intro _ _ _ _ h; simpa [suff_joinSet] using congrArg (suff (N := N)) h
    · intro X hX
      obtain ⟨hX', hprojN⟩ := Finset.mem_filter.mp hX
      obtain ⟨hXD, hXG⟩ := Finset.mem_filter.mp hX'
      have hXc := (Finset.mem_powersetCard.mp hXD).2
      let A := suff (N := N) X
      have hAc : A.card = ℓ P.card := by
        have := card_proj_add_card_suff (hNm.trans hmn) X
        rw [hprojN, hXc] at this; dsimp [A, ℓ]; omega
      have hjoin : joinSet (hNm.trans hmn) P A = X := by
        rw [← hprojN]; exact joinSet_proj_suff (hNm.trans hmn) X
      have hpm : joinSet hNm P (restrictS hmn A) = proj hmn X := by
        rw [← hjoin]
        ext x; simp only [mem_proj, joinSet, Finset.mem_union, mem_embedPrefix, mem_embedSuffix,
          restrictS, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x.val < N
        · simp [hx, show ¬(N ≤ x.val) by omega]
        · simp [hx, show N ≤ x.val by omega]
      exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩,
        hpm ▸ hXG⟩, hjoin⟩
  · have hfilt_empty : (Finset.univ.filter fun π : Equiv.Perm (Fin R) =>
        possible P.card ∧ joinSet hNm P (suffixY hmn d ℓ π P.card) ∈ G) = ∅ := by
      ext π; simp [hpos]
    rw [hfilt_empty, Finset.card_empty, mul_zero]
    have hzero : (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
        fun X => proj hmn X ∈ G).filter (fun X => proj (hNm.trans hmn) X = P) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro X hX
      obtain ⟨hX', hproj⟩ := Finset.mem_filter.mp hX
      have hXc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX').1).2
      have hadd := card_proj_add_card_suff (hNm.trans hmn) X
      have hsuff := Finset.card_le_univ (suff (N := N) X)
      rw [Fintype.card_fin] at hsuff; rw [hproj, hXc] at hadd
      exact hpos ⟨by omega, by dsimp [ℓ, R]; omega⟩
    rw [hzero, Finset.card_empty, mul_zero]

lemma mixed_claim {n k r t N m d : ℕ} (hr : 2 ≤ r) (hNm : N ≤ m) (hmn : m ≤ n)
    (hcond : 2 * k + 3 ≤ n + t + r) {G : Finset (Finset (Fin m))}
    (hadm : admissible r t m G) (hshift : isRightShifted G)
    (π : Equiv.Perm (Fin (n - N)))
    (P : Fin r → Finset (Fin N)) (hPG : ∀ j, P j ∈ prefixFam hNm G)
    (hbad : N - t < (Finset.univ.biUnion P).card)
    {u v : Fin r}
    (hu_pos : (P u).card ≤ n - k ∧ n - k - (P u).card ≤ n - N)
    (hv_pos : (P v).card ≤ n - k ∧ n - k - (P v).card ≤ n - N)
    (hu_mem : joinSet hNm (P u) (suffixY hmn d (fun i => n - k - i) π (P u).card) ∈ G)
    (hv_mem : joinSet hNm (P v) (suffixY hmn d (fun i => n - k - i) π (P v).card) ∈ G)
    (hu_large : d ≤ (P u).card) (hv_small : (P v).card < d) : False := by
  let ℓ := fun i : ℕ => n - k - i
  have huv : u ≠ v := fun h => by subst h; omega
  have hPu_ne : (P u).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : d = 0 := by rw [h] at hu_large; simp at hu_large; omega
    omega
  let P'' : Fin r → Finset (Fin N) := fun j =>
    if j = u ∨ j = v ∨ (P j).Nonempty then P j else P u
  have hP''_u : P'' u = P u := by simp [P'']
  have hP''_v : P'' v = P v := by simp [P'']
  have hP''_pos (j : Fin r) (hju : j ≠ u) (hjv : j ≠ v) : 1 ≤ (P'' j).card := by
    dsimp [P'']; split_ifs with h
    · rcases h with rfl | rfl | hne
      · exact (hju rfl).elim
      · exact (hjv rfl).elim
      · exact Finset.card_pos.mpr hne
    · exact Finset.card_pos.mpr hPu_ne
  have hP''_U : Finset.univ.biUnion P'' = Finset.univ.biUnion P := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P'']
    constructor
    · rintro ⟨j, hj⟩; split_ifs at hj <;> exact ⟨_, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by rw [if_pos (Or.inr (Or.inr ⟨x, hj⟩))]; exact hj⟩
  let a : Fin r → Finset (Fin m) := fun j =>
    if j = u then joinSet hNm (P u) (suffixY hmn d ℓ π (P u).card)
    else if j = v then joinSet hNm (P v) (suffixY hmn d ℓ π (P v).card)
    else embedPrefix hNm (P'' j)
  have haG (j : Fin r) : a j ∈ G := by
    dsimp [a]; split_ifs with h1 h2
    · exact hu_mem
    · exact hv_mem
    · have hmem : P'' j ∈ prefixFam hNm G := by dsimp [P'']; split_ifs <;> exact hPG _
      exact (Finset.mem_filter.mp hmem).2
  have ha_proj (j : Fin r) : proj hNm (a j) = P'' j := by
    dsimp [a]; split_ifs with h1 h2
    · subst h1; rw [proj_joinSet, hP''_u]
    · subst h2; rw [proj_joinSet, hP''_v]
    · rw [← joinSet_empty hNm, proj_joinSet]
  have ha_bad : N - t < (Finset.univ.biUnion fun j => proj hNm (a j)).card := by
    simpa only [ha_proj, hP''_U] using hbad
  have hcomp := completion_claim hNm hadm hshift a haG ha_bad
  have hsum_proj : (P u).card + (P v).card + (r - 2) ≤ ∑ j, (proj hNm (a j)).card := by
    let rest := (Finset.univ.erase u).erase v
    have hrest_c : rest.card = r - 2 := by
      have hv_in : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hsplit : ∑ j, (proj hNm (a j)).card =
        (proj hNm (a u)).card + (proj hNm (a v)).card + ∑ j ∈ rest, (proj hNm (a j)).card := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
      have hv_in : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← Finset.sum_erase_add (Finset.univ.erase u) _ hv_in]
      ring
    rw [hsplit, ha_proj, ha_proj, hP''_u, hP''_v]
    have hrest_ge : rest.card ≤ ∑ j ∈ rest, (proj hNm (a j)).card := by
      calc rest.card = ∑ _j ∈ rest, 1 := by simp
        _ ≤ ∑ j ∈ rest, (proj hNm (a j)).card := Finset.sum_le_sum fun j hj => by
            have hjv := (Finset.mem_erase.mp hj).1
            have hju := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            rw [ha_proj]; exact hP''_pos j hju hjv
    omega
  have hsuff_sub : suffixY hmn d ℓ π (P u).card ∪ suffixY hmn d ℓ π (P v).card ⊆
      Finset.univ.biUnion fun j => suff (N := N) (a j) := by
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, by simp [a, suff_joinSet, h1]⟩
    · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, by simp [a, huv.symm, suff_joinSet, h2]⟩
  have hsuff_card := Finset.card_le_card hsuff_sub
  rcases segZ_disjoint_or_cover (d := d) (ℓ := ℓ) π hu_large hv_small with hdisj | hcov
  · have hcard_u : (segZ d ℓ π (P u).card).card = ℓ (P u).card := by
      rw [segZ, Finset.card_image_of_injective _ π.injective, card_segZ_base hu_pos.2]
    have hcard_v : (segZ d ℓ π (P v).card).card = ℓ (P v).card := by
      rw [segZ, Finset.card_image_of_injective _ π.injective, card_segZ_base hv_pos.2]
    have hunion_eq : suffixY hmn d ℓ π (P u).card ∪ suffixY hmn d ℓ π (P v).card =
        restrictS hmn (segZ d ℓ π (P u).card ∪ segZ d ℓ π (P v).card) := by
      ext z; simp [suffixY, restrictS]
    have hrest := restrictS_card_add_ge hNm hmn (segZ d ℓ π (P u).card ∪ segZ d ℓ π (P v).card)
    rw [Finset.card_union_of_disjoint hdisj, hcard_u, hcard_v, ← hunion_eq] at hrest
    have hpu_k : (P u).card ≤ n - k := hu_pos.1
    have hpv_k : (P v).card ≤ n - k := hv_pos.1
    have hle_sum : (P u).card + (P v).card + (r - 2) +
        (suffixY hmn d ℓ π (P u).card ∪ suffixY hmn d ℓ π (P v).card).card ≤ m - t := by
      have : (P u).card + (P v).card + (r - 2) +
          (suffixY hmn d ℓ π (P u).card ∪ suffixY hmn d ℓ π (P v).card).card ≤
          (∑ j, (proj hNm (a j)).card) + (Finset.univ.biUnion fun j => suff (N := N) (a j)).card :=
        Nat.add_le_add hsum_proj hsuff_card
      exact this.trans hcomp
    have hmt_le : m ≤ n := hmn
    have hℓu : ℓ (P u).card = n - k - (P u).card := rfl
    have hℓv : ℓ (P v).card = n - k - (P v).card := rfl
    rw [hℓu, hℓv] at hrest
    omega
  · have hunionY : suffixY hmn d ℓ π (P u).card ∪ suffixY hmn d ℓ π (P v).card = Finset.univ := by
      ext z; simp only [suffixY, restrictS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have : Fin.castLE (by omega) z ∈ segZ d ℓ π (P u).card ∪ segZ d ℓ π (P v).card := by
        rw [hcov]; exact Finset.mem_univ _
      exact Finset.mem_union.mp this
    rw [hunionY, Finset.card_univ, Fintype.card_fin] at hsuff_card
    have := biUnion_card_eq_proj_add_suff hNm a
    have := hadm a haG
    omega

lemma rho_dist_eq {n k r t N m d s : ℕ} (hNm : N ≤ m) (hmn : m ≤ n)
    (hN_eq : N = t + r * (d - 1)) (hm_eq : m = N + r)
    (hpos_d : d ≤ n - k ∧ n - k - d ≤ n - N) (hs : s ≤ r) :
    let R := n - N
    let ℓ := fun i : ℕ => n - k - i
    let rho : Equiv.Perm (Fin R) → ℕ := fun π =>
      if h : (suffixY hmn d ℓ π d).Nonempty then ((suffixY hmn d ℓ π d).min' h).val else r
    pi n k N d * (Finset.univ.filter fun π : Equiv.Perm (Fin R) => rho π = s).card =
    R.factorial * ws n k r t d s := by
  intro R ℓ rho
  have hℓd : ℓ d = n - k - d := rfl
  let T : Finset (Fin R) := Finset.univ.filter fun z : Fin R => z.val < ℓ d
  have hT : T.card = ℓ d := card_initial_fin hpos_d.2
  have hpi : pi n k N d = R.choose (ℓ d) := by rw [pi, if_pos hpos_d.1]
  have hseg (π : Equiv.Perm (Fin R)) : segZ d ℓ π d = T.image π := by
    dsimp only [segZ, T]; rw [if_pos le_rfl]
  let Qrho (A : Finset (Fin R)) : Prop :=
    (∀ z : Fin (m - N), z.val < s → z ∉ restrictS hmn A) ∧
    (if h : s < r then ⟨s, by omega⟩ ∈ restrictS hmn A else True)
  have hrho_eq (π : Equiv.Perm (Fin R)) : rho π = s ↔ Qrho (T.image π) := by
    have hsuf : suffixY hmn d ℓ π d = restrictS hmn (T.image π) := by
      dsimp only [suffixY]; rw [hseg π]
    dsimp only [rho, Qrho]; rw [hsuf]
    constructor
    · intro heq
      split_ifs at heq with hne
      · have hmin_val : ((restrictS hmn (T.image π)).min' hne).val = s := heq
        have hsr : s < r := by rw [← hmin_val]; have := ((restrictS hmn (T.image π)).min' hne).isLt; omega
        refine ⟨fun z hz hm => by
          have hlt : z < (restrictS hmn (T.image π)).min' hne := by
            change z.val < ((restrictS hmn (T.image π)).min' hne).val
            rw [hmin_val]; exact hz
          exact (not_le_of_gt hlt) ((restrictS hmn (T.image π)).min'_le z hm), ?_⟩
        rw [dif_pos hsr]
        have hmem_min := (restrictS hmn (T.image π)).min'_mem hne
        have heq_fin : ((restrictS hmn (T.image π)).min' hne) = ⟨s, by omega⟩ := Fin.ext hmin_val
        rwa [heq_fin] at hmem_min
      · have hempty : restrictS hmn (T.image π) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst heq
        exact ⟨fun _ _ => by simp [hempty], by simp⟩
    · rintro ⟨hmiss, hmem⟩
      by_cases hsr : s < r
      · rw [dif_pos hsr] at hmem
        have hne : (restrictS hmn (T.image π)).Nonempty := ⟨⟨s, by omega⟩, hmem⟩
        rw [dif_pos hne]
        refine le_antisymm ((restrictS hmn (T.image π)).min'_le ⟨s, by omega⟩ hmem) ?_
        by_contra hlt; push Not at hlt
        exact hmiss _ hlt ((restrictS hmn (T.image π)).min'_mem hne)
      · have hsr' : s = r := by omega
        subst hsr'
        have hempty : ¬ (restrictS hmn (T.image π)).Nonempty := by
          rintro ⟨z, hz⟩; exact hmiss z (by have := z.isLt; omega) hz
        rw [dif_neg hempty]
  have hfilt_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin R) => rho π = s) =
      Finset.univ.filter fun π : Equiv.Perm (Fin R) => Qrho (T.image π) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrho_eq]
  rw [hfilt_eq, hpi, perm_expectation hpos_d.2 T hT Qrho]
  congr 1
  by_cases hsr : s < r
  · by_cases hdl : d + 1 ≤ n - k
    · simp only [ws, if_pos hsr, if_pos hdl]
      let S₀ : Finset (Fin R) := Finset.univ.filter fun z => s < z.val
      have hS₀ : S₀.card = R - s - 1 := by
        have : S₀ = (Finset.univ.filter fun z : Fin R => z.val < s + 1)ᶜ := by
          ext z; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt]; omega
        rw [this, Finset.card_compl, Fintype.card_fin, card_initial_fin (by omega)]; omega
      have hch : (S₀.powersetCard (ℓ d - 1)).card = (n - (t + r * (d - 1)) - s - 1).choose (n - k - d - 1) := by
        rw [Finset.card_powersetCard, hS₀]; dsimp [R, ℓ]; rw [hN_eq]
      rw [← hch]
      refine Finset.card_bij (fun A _ => A.erase ⟨s, by omega⟩) ?_ ?_ ?_
      · intro A hA
        obtain ⟨hAP, hmiss, hmem⟩ := Finset.mem_filter.mp hA
        rw [dif_pos hsr] at hmem
        have hAc := (Finset.mem_powersetCard.mp hAP).2
        have hsA : (⟨s, by omega⟩ : Fin R) ∈ A := (Finset.mem_filter.mp hmem).2
        refine Finset.mem_powersetCard.mpr ⟨fun z hz => ?_, by rw [Finset.card_erase_of_mem hsA, hAc]⟩
        obtain ⟨hne, hzA⟩ := Finset.mem_erase.mp hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hle; push Not at hle
        have hlt : z.val < s := lt_of_le_of_ne hle (fun he => hne (Fin.ext he))
        exact hmiss ⟨z.val, by omega⟩ hlt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA⟩)
      · intro A₁ hA1 A₂ hA2 heq
        have h1m := (Finset.mem_filter.mp hA1).2.2; rw [dif_pos hsr] at h1m
        have h2m := (Finset.mem_filter.mp hA2).2.2; rw [dif_pos hsr] at h2m
        have h1 : (⟨s, by omega⟩ : Fin R) ∈ A₁ := (Finset.mem_filter.mp h1m).2
        have h2 : (⟨s, by omega⟩ : Fin R) ∈ A₂ := (Finset.mem_filter.mp h2m).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro B hB
        obtain ⟨hBs, hBc⟩ := Finset.mem_powersetCard.mp hB
        have hsB : (⟨s, by omega⟩ : Fin R) ∉ B := fun h => by
          have := (Finset.mem_filter.mp (hBs h)).2; dsimp at this; omega
        refine ⟨insert ⟨s, by omega⟩ B, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hsB, hBc]; omega⟩,
           fun z hz hm => by
             have h := (Finset.mem_filter.mp hm).2
             rcases Finset.mem_insert.mp h with he | hB'
             · have := congrArg Fin.val he; dsimp at this; omega
             · have := (Finset.mem_filter.mp (hBs hB')).2; dsimp at this; omega,
           by rw [dif_pos hsr]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩⟩,
          Finset.erase_insert hsB⟩
    · simp only [ws, if_pos hsr, if_neg hdl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro A hA ⟨_, hmem⟩
      rw [dif_pos hsr] at hmem
      have hAc := (Finset.mem_powersetCard.mp hA).2
      have := Finset.card_pos.mpr ⟨(⟨s, by omega⟩ : Fin R), (Finset.mem_filter.mp hmem).2⟩
      omega
  · have hsr' : s = r := by omega
    subst s
    simp only [ws, if_neg (lt_irrefl r), if_pos hpos_d.1, Qrho, dif_neg (lt_irrefl r)]
    let S₀ : Finset (Fin R) := Finset.univ.filter fun z => r ≤ z.val
    have hS₀ : S₀.card = R - r := by
      have : S₀ = (Finset.univ.filter fun z : Fin R => z.val < r)ᶜ := by
        ext z; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt]
      rw [this, Finset.card_compl, Fintype.card_fin, card_initial_fin (by omega)]
    have hch : (S₀.powersetCard (ℓ d)).card = (n - (t + r * (d - 1)) - r).choose (n - k - d) := by
      rw [Finset.card_powersetCard, hS₀]; dsimp [R, ℓ]; rw [hN_eq]
    rw [← hch]; congr 1; ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, S₀,
      restrictS, Finset.mem_univ, and_true]
    rw [and_comm (a := A.card = n - k - d)]
    refine and_congr_left fun _ => ?_
    constructor
    · intro hmiss z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt; push Not at hlt
      exact hmiss ⟨z.val, by omega⟩ hlt hz
    · intro hsub z hz hm
      have := (Finset.mem_filter.mp (hsub hm)).2
      dsimp at this; omega

lemma gain_double_count_eq {N d s r : ℕ} (hdN : d ≤ N) (hsr : s < r)
    (Pure : Finset (Finset (Fin N)))
    (allowedT : Finset (Finset (Fin N)))
    (hallow_mem : ∀ T : Finset (Fin N), T.card ≤ s ∧ T.card ≤ r - 1 → T ∈ allowedT)
    (hallow_ne : allowedT.Nonempty)
    (delCount : Finset (Fin N) → ℕ)
    (hdelCount : ∀ T, delCount T = (((Finset.univ : Finset (Fin N)).powersetCard d).filter fun E => E \ T ∈ Pure).card) :
    allowedT.inf' hallow_ne delCount * (N + s).choose d ≤
      (((Finset.univ : Finset (Fin (N + s))).powersetCard d).filter
        fun E => proj (Nat.le_add_right N s) E ∈ Pure).card * N.choose d := by
  let B := allowedT.inf' hallow_ne delCount
  let G := (((Finset.univ : Finset (Fin (N + s))).powersetCard d).filter
      fun E => proj (Nat.le_add_right N s) E ∈ Pure).card
  let Qs := (Finset.univ : Finset (Fin (N + s))).powersetCard N
  let pairs := Qs.biUnion fun Q =>
    ((Q.powersetCard d).filter fun E => proj (Nat.le_add_right N s) E ∈ Pure).image fun E => (Q, E)
  have hlow : B * (N + s).choose N ≤ pairs.card := by
    have hcard_p : pairs.card = ∑ Q ∈ Qs,
        ((Q.powersetCard d).filter fun E => proj (Nat.le_add_right N s) E ∈ Pure).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun Q _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro Q₁ _ Q₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj h2).1.symm
    rw [hcard_p]
    calc B * (N + s).choose N
        = ∑ _Q ∈ Qs, B := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_comm]
      _ ≤ ∑ Q ∈ Qs, ((Q.powersetCard d).filter fun E => proj (Nat.le_add_right N s) E ∈ Pure).card := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          have hQc : Q.card = N := (Finset.mem_powersetCard.mp hQ).2
          let QN := proj (Nat.le_add_right N s) Q
          let T := (Finset.univ : Finset (Fin N)) \ QN
          let Qrem := suff (N := N) Q
          have hT_card : T.card = Qrem.card := by
            have hadd := card_proj_add_card_suff (Nat.le_add_right N s) Q
            rw [hQc] at hadd
            have hTs : T.card = N - QN.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
            have hQN_le : QN.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ QN
            dsimp only [Qrem, QN] at *; omega
          have hT_allowed : T ∈ allowedT := by
            have := Finset.card_le_univ Qrem
            rw [Fintype.card_fin] at this
            exact hallow_mem T ⟨by omega, by omega⟩
          refine (Finset.inf'_le delCount hT_allowed).trans ?_
          rw [hdelCount T]
          let e := T.equivOfCardEq hT_card
          let φ (x : Fin N) : Fin (N + s) :=
            if hx : x ∈ T then embedSuffixEmb N (N + s) (Nat.le_add_right N s) (e ⟨x, hx⟩).val
            else Fin.castLE (Nat.le_add_right N s) x
          have hφ_inj : Function.Injective φ := by
            intro x₁ x₂ heq
            dsimp [φ] at heq
            split_ifs at heq with h1 h2 h2
            · have := (embedSuffixEmb N (N + s) (Nat.le_add_right N s)).injective heq
              exact congrArg Subtype.val (e.injective (Subtype.ext this))
            · have := congrArg Fin.val heq; rw [embedSuffixEmb_val, Fin.val_castLE] at this; have := x₂.isLt; omega
            · have := congrArg Fin.val heq; rw [embedSuffixEmb_val, Fin.val_castLE] at this; have := x₁.isLt; omega
            · exact Fin.castLE_injective (Nat.le_add_right N s) heq
          have hφ_mem (x : Fin N) : φ x ∈ Q := by
            dsimp [φ]; split_ifs with hx
            · exact (mem_suff (N := N)).mp (e ⟨x, hx⟩).property
            · have : x ∈ QN := by
                by_contra hn; exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hn⟩)
              exact (mem_proj _).mp this
          have hφ_proj (P : Finset (Fin N)) : proj (Nat.le_add_right N s) (P.image φ) = P \ T := by
            ext y; simp only [mem_proj, Finset.mem_image, Finset.mem_sdiff]
            constructor
            · rintro ⟨x, hx, heq⟩
              dsimp [φ] at heq
              split_ifs at heq with hT
              · have := congrArg Fin.val heq; rw [embedSuffixEmb_val, Fin.val_castLE] at this; have := y.isLt; omega
              · have hxy : x = y := Fin.castLE_injective (Nat.le_add_right N s) heq
                subst hxy; exact ⟨hx, hT⟩
            · rintro ⟨hyP, hyT⟩; exact ⟨y, hyP, by simp [φ, hyT]⟩
          refine Finset.card_le_card_of_injOn (fun P => P.image φ) ?_ ?_
          · intro P hP
            obtain ⟨hPc, hPp⟩ := Finset.mem_filter.mp hP
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨fun z hz => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz; exact hφ_mem x,
               by rw [Finset.card_image_of_injective _ hφ_inj, (Finset.mem_powersetCard.mp hPc).2]⟩,
              by rw [hφ_proj]; exact hPp⟩
          · intro _ _ _ _ h; exact Finset.image_injective hφ_inj h
  have hhigh : pairs.card = G * (N + s - d).choose (N - d) := by
    let Es := ((Finset.univ : Finset (Fin (N + s))).powersetCard d).filter
      fun E => proj (Nat.le_add_right N s) E ∈ Pure
    have hcard_p : pairs.card = ∑ E ∈ Es, (Qs.filter fun Q => E ⊆ Q).card := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := pairs) (t := Es) (g := Prod.snd)
      have hall : ∀ p ∈ pairs, p.2 ∈ Es := by
        intro p hp
        obtain ⟨Q, _, hp'⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp hp'
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE').1).2⟩,
          (Finset.mem_filter.mp hE').2⟩
      rw [Finset.filter_true_of_mem hall] at hfib
      rw [← hfib]
      refine Finset.sum_congr rfl fun E hE => ?_
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨Q, hQ, hp'⟩ := Finset.mem_biUnion.mp hp1
        obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp hp'
        dsimp at hp2; subst hp2
        exact Finset.mem_filter.mpr ⟨hQ, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE').1).1⟩
      · intro p₁ hp1 p₂ hp2 heq
        exact Prod.ext heq ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm)
      · intro Q hQ
        obtain ⟨hQQ, hEQ⟩ := Finset.mem_filter.mp hQ
        refine ⟨(Q, E), Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Q, hQQ,
          Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨hEQ, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2⟩,
            (Finset.mem_filter.mp hE).2⟩, rfl⟩⟩, rfl⟩, rfl⟩
    rw [hcard_p]
    calc ∑ E ∈ Es, (Qs.filter fun Q => E ⊆ Q).card
        = ∑ _E ∈ Es, (N + s - d).choose (N - d) := by
          refine Finset.sum_congr rfl fun E hE => ?_
          have hEc : E.card = d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2
          have hcomp : (Finset.univ \ E).card = N + s - d := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, Fintype.card_fin, hEc]
          rw [← hcomp, ← Finset.card_powersetCard]
          refine Finset.card_bij (fun Q _ => Q \ E) ?_ ?_ ?_
          · intro Q hQ
            obtain ⟨hQQ, hEQ⟩ := Finset.mem_filter.mp hQ
            exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ Q) Finset.Subset.rfl,
              by rw [Finset.card_sdiff_of_subset hEQ, (Finset.mem_powersetCard.mp hQQ).2, hEc]⟩
          · intro Q₁ hQ1 Q₂ hQ2 heq
            have h1 := (Finset.mem_filter.mp hQ1).2
            have h2 := (Finset.mem_filter.mp hQ2).2
            rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
          · intro A hA
            obtain ⟨hAs, hAc⟩ := Finset.mem_powersetCard.mp hA
            have hdisj_AE : Disjoint A E := Finset.disjoint_left.mpr fun x hxA hxE =>
              (Finset.mem_sdiff.mp (hAs hxA)).2 hxE
            refine ⟨A ∪ E, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj_AE, hAc, hEc]; omega⟩,
              Finset.subset_union_right⟩,
              Finset.union_sdiff_cancel_right hdisj_AE⟩
      _ = G * (N + s - d).choose (N - d) := by simp [G, Es]
  have hmul := hlow.trans (le_of_eq hhigh)
  have hbinom : (N + s - d).choose (N - d) * (N + s).choose d = (N + s).choose N * N.choose d := by
    have h1 : (N + s - d).choose (N - d) * (N - d).factorial * s.factorial = (N + s - d).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show N - d ≤ N + s - d by omega)
      rwa [show N + s - d - (N - d) = s by omega] at this
    have h2 : (N + s).choose d * d.factorial * (N + s - d).factorial = (N + s).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have h3 : (N + s).choose N * N.factorial * s.factorial = (N + s).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show N ≤ N + s by omega)
      rwa [show N + s - N = s by omega] at this
    have h4 : N.choose d * d.factorial * (N - d).factorial = N.factorial :=
      Nat.choose_mul_factorial_mul_factorial hdN
    have hpos : 0 < d.factorial * (N - d).factorial * s.factorial :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (N + s - d).choose (N - d) * (N + s).choose d * (d.factorial * (N - d).factorial * s.factorial)
        = (N + s).choose d * d.factorial * ((N + s - d).choose (N - d) * (N - d).factorial * s.factorial) := by ring
      _ = (N + s).choose d * d.factorial * (N + s - d).factorial := by rw [h1]
      _ = (N + s).factorial := h2
      _ = (N + s).choose N * N.factorial * s.factorial := h3.symm
      _ = (N + s).choose N * (N.choose d * d.factorial * (N - d).factorial) * s.factorial := by rw [h4]
      _ = (N + s).choose N * N.choose d * (d.factorial * (N - d).factorial * s.factorial) := by ring
  have hposN : 0 < (N + s).choose N := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ hposN
  calc (N + s).choose N * (B * (N + s).choose d)
      = (B * (N + s).choose N) * (N + s).choose d := by ring
    _ ≤ (G * (N + s - d).choose (N - d)) * (N + s).choose d := Nat.mul_le_mul_right _ hmul
    _ = G * ((N + s - d).choose (N - d) * (N + s).choose d) := by ring
    _ = G * ((N + s).choose N * N.choose d) := by rw [hbinom]
    _ = (N + s).choose N * (G * N.choose d) := by ring

lemma combine_gain_cost {n k r t N d R : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N)
    (hN_eq : N = t + r * (d - 1)) (hbound : t + r * d ≤ n) (hk : k ≤ n)
    (Bnum Gnum : ℕ → ℕ) (S1 S0 wG : ℕ)
    (hBnum_mono : ∀ {s₁ s₂}, s₁ ≤ s₂ → Bnum s₂ ≤ Bnum s₁)
    (hBnum_le_C : Bnum r ≤ N.choose d)
    (hgain_exp : S1 = R.factorial * wG + R.factorial * ∑ s ∈ Finset.range r, Gnum s * ws n k r t d s)
    (hcost_exp : (S1 : ℤ) - (S0 : ℤ) ≤
      (R.factorial : ℤ) * ∑ s ∈ Finset.range (r + 1), (Bnum s : ℤ) * (ws n k r t d s : ℤ))
    (hdc : ∀ s < r, Bnum s * (N + s).choose d ≤ Gnum s * N.choose d) :
    (R.factorial : ℤ) * ((wG : ℤ) -
      max 0 ((franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ))) ≤ (S0 : ℤ) := by
  let C := N.choose d
  have hC_pos : 0 < C := Nat.choose_pos hdN
  have hgain_z : (C : ℤ) * ((S1 : ℤ) - (R.factorial : ℤ) * (wG : ℤ)) ≥
      (R.factorial : ℤ) * ∑ s ∈ Finset.range r,
        (Bnum s : ℤ) * (ws n k r t d s : ℤ) * ((N + s).choose d : ℤ) := by
    have h1 : (S1 : ℤ) = (R.factorial : ℤ) * (wG : ℤ) +
        (R.factorial : ℤ) * ∑ s ∈ Finset.range r, (Gnum s : ℤ) * (ws n k r t d s : ℤ) := by
      have hc := congrArg (Nat.cast (R := ℤ)) hgain_exp
      push_cast at hc; exact hc
    rw [h1]
    have hsub : (R.factorial : ℤ) * (wG : ℤ) +
        (R.factorial : ℤ) * ∑ s ∈ Finset.range r, (Gnum s : ℤ) * (ws n k r t d s : ℤ) -
        (R.factorial : ℤ) * (wG : ℤ) =
        (R.factorial : ℤ) * ∑ s ∈ Finset.range r, (Gnum s : ℤ) * (ws n k r t d s : ℤ) := by ring
    rw [hsub]
    calc (C : ℤ) * ((R.factorial : ℤ) * ∑ s ∈ Finset.range r, (Gnum s : ℤ) * (ws n k r t d s : ℤ))
        = (R.factorial : ℤ) * ∑ s ∈ Finset.range r, (ws n k r t d s : ℤ) * ((Gnum s : ℤ) * (C : ℤ)) := by
          rw [mul_left_comm, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≥ (R.factorial : ℤ) * ∑ s ∈ Finset.range r,
          (ws n k r t d s : ℤ) * ((Bnum s : ℤ) * ((N + s).choose d : ℤ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) (Nat.cast_nonneg _)
          have hsc : (Bnum s : ℤ) * ((N + s).choose d : ℤ) ≤ (Gnum s : ℤ) * (C : ℤ) := by
            have := Nat.cast_le (α := ℤ).mpr (hdc s (Finset.mem_range.mp hs))
            push_cast at this; exact this
          exact mul_le_mul_of_nonneg_left hsc (Nat.cast_nonneg _)
      _ = (R.factorial : ℤ) * ∑ s ∈ Finset.range r,
          (Bnum s : ℤ) * (ws n k r t d s : ℤ) * ((N + s).choose d : ℤ) := by
          congr 1; refine Finset.sum_congr rfl fun s _ => by ring
  have hmain_z : (C : ℤ) * ((S0 : ℤ) - (R.factorial : ℤ) * (wG : ℤ)) ≥
      (R.factorial : ℤ) * (Bnum r : ℤ) *
        ((franklWt n k r t (d - 1) : ℤ) - (franklWt n k r t d : ℤ)) := by
    have hcost_C : (C : ℤ) * ((S1 : ℤ) - (S0 : ℤ)) ≤
        (R.factorial : ℤ) * ((∑ s ∈ Finset.range r, (Bnum s : ℤ) * (ws n k r t d s : ℤ) * (C : ℤ)) +
          (Bnum r : ℤ) * (ws n k r t d r : ℤ) * (C : ℤ)) := by
      have h := mul_le_mul_of_nonneg_left hcost_exp (Nat.cast_nonneg C)
      rw [Finset.sum_range_succ] at h
      have heq : (C : ℤ) * ((R.factorial : ℤ) * ((∑ s ∈ Finset.range r, (Bnum s : ℤ) * (ws n k r t d s : ℤ)) +
          (Bnum r : ℤ) * (ws n k r t d r : ℤ))) =
          (R.factorial : ℤ) * ((∑ s ∈ Finset.range r, (Bnum s : ℤ) * (ws n k r t d s : ℤ) * (C : ℤ)) +
          (Bnum r : ℤ) * (ws n k r t d r : ℤ) * (C : ℤ)) := by
        rw [mul_left_comm, mul_add, Finset.mul_sum]
        refine congrArg ((R.factorial : ℤ) * ·) (congrArg₂ (· + ·) ?_ (by ring))
        exact Finset.sum_congr rfl fun s _ => by ring
      linarith
    have hsub_z : (C : ℤ) * ((S0 : ℤ) - (R.factorial : ℤ) * (wG : ℤ)) ≥
        (R.factorial : ℤ) * ((∑ s ∈ Finset.range r,
          (Bnum s : ℤ) * (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (C : ℤ))) -
          (Bnum r : ℤ) * (ws n k r t d r : ℤ) * (C : ℤ)) := by
      have hdiff_s : ∑ s ∈ Finset.range r,
          (Bnum s : ℤ) * (ws n k r t d s : ℤ) * ((N + s).choose d : ℤ) -
          ∑ s ∈ Finset.range r, (Bnum s : ℤ) * (ws n k r t d s : ℤ) * (C : ℤ) =
          ∑ s ∈ Finset.range r,
          (Bnum s : ℤ) * (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (C : ℤ)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
      calc (R.factorial : ℤ) * ((∑ s ∈ Finset.range r,
          (Bnum s : ℤ) * (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (C : ℤ))) -
          (Bnum r : ℤ) * (ws n k r t d r : ℤ) * (C : ℤ))
          = (R.factorial : ℤ) * (∑ s ∈ Finset.range r, (Bnum s : ℤ) * (ws n k r t d s : ℤ) * ((N + s).choose d : ℤ)) -
            (R.factorial : ℤ) * ((∑ s ∈ Finset.range r, (Bnum s : ℤ) * (ws n k r t d s : ℤ) * (C : ℤ)) +
              (Bnum r : ℤ) * (ws n k r t d r : ℤ) * (C : ℤ)) := by
              rw [← hdiff_s]; ring
        _ ≤ (C : ℤ) * ((S1 : ℤ) - (R.factorial : ℤ) * (wG : ℤ)) -
            (C : ℤ) * ((S1 : ℤ) - (S0 : ℤ)) := sub_le_sub hgain_z hcost_C
        _ = (C : ℤ) * ((S0 : ℤ) - (R.factorial : ℤ) * (wG : ℤ)) := by ring
    have hB_mono : (∑ s ∈ Finset.range r,
        (Bnum s : ℤ) * (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (C : ℤ))) ≥
        (Bnum r : ℤ) * ∑ s ∈ Finset.range r,
          (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (C : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      have h1 : (Bnum r : ℤ) ≤ (Bnum s : ℤ) :=
        Nat.cast_le.mpr (hBnum_mono (Finset.mem_range.mp hs).le)
      have h2 : 0 ≤ (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (C : ℤ)) :=
        mul_nonneg (Nat.cast_nonneg _)
          (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.choose_le_choose d (Nat.le_add_right N s))))
      calc (Bnum r : ℤ) * ((ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (C : ℤ)))
          ≤ (Bnum s : ℤ) * ((ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (C : ℤ))) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = (Bnum s : ℤ) * (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (C : ℤ)) := by ring
    have hBd := B_diff_eq (n := n) (k := k) (r := r) (t := t) (d := d) hd hbound hk
    rw [← hN_eq] at hBd
    calc (R.factorial : ℤ) * (Bnum r : ℤ) *
            ((franklWt n k r t (d - 1) : ℤ) - (franklWt n k r t d : ℤ))
        = (R.factorial : ℤ) * ((Bnum r : ℤ) *
            ((∑ s ∈ Finset.range r, (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (C : ℤ))) -
            (ws n k r t d r : ℤ) * (C : ℤ))) := by rw [hBd]; ring
      _ ≤ (R.factorial : ℤ) * ((∑ s ∈ Finset.range r,
          (Bnum s : ℤ) * (ws n k r t d s : ℤ) * (((N + s).choose d : ℤ) - (C : ℤ))) -
          (Bnum r : ℤ) * (ws n k r t d r : ℤ) * (C : ℤ)) :=
          mul_le_mul_of_nonneg_left (by
            have : (Bnum r : ℤ) * (ws n k r t d r : ℤ) * (C : ℤ) =
                (Bnum r : ℤ) * ((ws n k r t d r : ℤ) * (C : ℤ)) := by ring
            rw [this, mul_sub]
            exact sub_le_sub_right hB_mono _) (Nat.cast_nonneg _)
      _ ≤ _ := hsub_z
  have hmin_le : (C : ℤ) * (-max 0 ((franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ))) ≤
      (Bnum r : ℤ) * ((franklWt n k r t (d - 1) : ℤ) - (franklWt n k r t d : ℤ)) := by
    have hB_le : (Bnum r : ℤ) ≤ (C : ℤ) := Nat.cast_le.mpr hBnum_le_C
    by_cases hsign : (franklWt n k r t d : ℤ) ≤ (franklWt n k r t (d - 1) : ℤ)
    · rw [max_eq_left (by omega : (franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ) ≤ 0)]
      simp only [neg_zero, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by omega)
    · rw [max_eq_right (by omega : 0 ≤ (franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ))]
      nlinarith
  have hC_ineq : (C : ℤ) * ((R.factorial : ℤ) * (-max 0 ((franklWt n k r t d : ℤ) -
      (franklWt n k r t (d - 1) : ℤ)))) ≤
      (C : ℤ) * ((S0 : ℤ) - (R.factorial : ℤ) * (wG : ℤ)) := by
    calc (C : ℤ) * ((R.factorial : ℤ) * (-max 0 ((franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ))))
        = (R.factorial : ℤ) * ((C : ℤ) * (-max 0 ((franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ)))) := by ring
      _ ≤ (R.factorial : ℤ) * ((Bnum r : ℤ) * ((franklWt n k r t (d - 1) : ℤ) - (franklWt n k r t d : ℤ))) :=
          mul_le_mul_of_nonneg_left hmin_le (Nat.cast_nonneg _)
      _ = (R.factorial : ℤ) * (Bnum r : ℤ) * ((franklWt n k r t (d - 1) : ℤ) - (franklWt n k r t d : ℤ)) := by ring
      _ ≤ _ := hmain_z
  have hcancel := le_of_mul_le_mul_left hC_ineq (Nat.cast_pos.mpr hC_pos : (0 : ℤ) < C)
  linarith

/-! ### 9. Projection lemma (Sections 4–6 of Kupavskii–Shubin) -/

lemma projection_lemma {n k r t m : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hk : k ≤ n)
    (hcond : 2 * k + 3 ≤ n + t + r) (htrm : t + r < m) (hmn : m ≤ n)
    (G₀ : Finset (Finset (Fin m))) (hadm₀ : admissible r t m G₀) :
    let d := (m - t - 1) / r + 1
    let N := t + r * (d - 1)
    ∃ H : Finset (Finset (Fin N)),
      admissible r t N H ∧
      (m < N + r → wt n k m G₀ ≤ wt n k N H) ∧
      (m = N + r → (wt n k m G₀ : ℤ) ≤ (wt n k N H : ℤ) +
        max 0 ((franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ))) := by
  intro d N
  have hd2 : 2 ≤ d := by
    dsimp [d]
    have : 1 ≤ (m - t - 1) / r := Nat.div_pos (by omega) (by omega)
    omega
  have hNm : N < m := by
    have hdiv := Nat.div_mul_le_self (m - t - 1) r
    have hmul : r * (d - 1) = r * ((m - t - 1) / r) := by dsimp [d]
    have hmul' : r * ((m - t - 1) / r) ≤ m - t - 1 := by rwa [mul_comm]
    dsimp only [N]; omega
  have hmle : m ≤ N + r := by
    have hmod := Nat.div_add_mod (m - t - 1) r
    have hlt := Nat.mod_lt (m - t - 1) (by omega : 0 < r)
    have hmul : r * (d - 1) = r * ((m - t - 1) / r) := by dsimp [d]
    dsimp only [N]; omega
  have hNn : N ≤ n := by omega
  obtain ⟨G, hadm, hshift, hdown, hwt_le⟩ := admissible_rightShift_downset G₀ hadm₀
  let R := n - N
  let ℓ := fun i : ℕ => n - k - i
  let possible := fun i : ℕ => i ≤ n - k ∧ ℓ i ≤ R
  let H0 : Equiv.Perm (Fin R) → Finset (Finset (Fin N)) := fun π =>
    Finset.univ.filter fun P : Finset (Fin N) =>
      possible P.card ∧ joinSet hNm.le P (suffixY hmn d ℓ π P.card) ∈ G
  have hH0_sub (π : Equiv.Perm (Fin R)) : H0 π ⊆ prefixFam hNm.le G := by
    intro P hP
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← joinSet_empty hNm.le]
    exact hdown _ (Finset.mem_filter.mp hP).2.2 _
      ((joinSet_subset_joinSet hNm.le).mpr ⟨Finset.Subset.rfl, Finset.empty_subset _⟩)
  have hH0_exp := suffixY_sum_expectation (d := d) hNm.le hmn hk G
  by_cases heasy : m < N + r ∨ ¬ possible d
  · have hH0_adm (π : Equiv.Perm (Fin R)) : admissible r t N (H0 π) := by
      intro P hP
      by_contra hbad; push Not at hbad
      have hPG (j : Fin r) : P j ∈ prefixFam hNm.le G := hH0_sub π (hP j)
      have hlarge_ex : ∃ u : Fin r, d ≤ (P u).card := by
        by_contra hall; push Not at hall
        have hsum : ∑ j : Fin r, (P j).card ≤ r * (d - 1) := by
          calc ∑ j : Fin r, (P j).card ≤ ∑ _j : Fin r, (d - 1) :=
                Finset.sum_le_sum fun j _ => by have := hall j; omega
            _ = r * (d - 1) := by simp
        have hU : (Finset.univ.biUnion P).card ≤ ∑ j : Fin r, (P j).card := Finset.card_biUnion_le
        have hNt : N - t = r * (d - 1) := by dsimp [N]; omega
        omega
      obtain ⟨u, hu_large⟩ := hlarge_ex
      have hno_small : ∀ v : Fin r, d ≤ (P v).card := by
        intro v; by_contra hvs; push Not at hvs
        have hu_m := (Finset.mem_filter.mp (hP u)).2
        have hv_m := (Finset.mem_filter.mp (hP v)).2
        exact mixed_claim hr hNm.le hmn hcond hadm hshift π P hPG hbad
          hu_m.1 hv_m.1 hu_m.2 hv_m.2 hu_large hvs
      let a : Fin r → Finset (Fin m) := fun j => embedPrefix hNm.le (P j)
      have haG (j : Fin r) : a j ∈ G := (Finset.mem_filter.mp (hPG j)).2
      have ha_proj (j : Fin r) : proj hNm.le (a j) = P j := by
        dsimp [a]; rw [← joinSet_empty hNm.le, proj_joinSet]
      have hcomp := completion_claim hNm.le hadm hshift a haG (by simpa [ha_proj] using hbad)
      have hsum_ge : r * d ≤ ∑ j : Fin r, (proj hNm.le (a j)).card := by
        calc r * d = ∑ _j : Fin r, d := by simp
          _ ≤ ∑ j : Fin r, (P j).card := Finset.sum_le_sum fun j _ => hno_small j
          _ = ∑ j : Fin r, (proj hNm.le (a j)).card := Finset.sum_congr rfl fun j _ => by rw [ha_proj]
      have hmt : m - t ≤ r * d := by
        dsimp [N] at hmle
        have : r * (d - 1) + r = r * d := by rw [← Nat.mul_succ]; congr 1
        omega
      rcases heasy with hlt | hnpos
      · have : m - t < r * d := by
          dsimp [N] at hlt
          have : r * (d - 1) + r = r * d := by rw [← Nat.mul_succ]; congr 1
          omega
        omega
      · have heq_d : ∀ j : Fin r, (P j).card = d := by
          have hsum_eq : ∑ j : Fin r, (P j).card = r * d := by
            have heq' : ∑ j : Fin r, (proj hNm.le (a j)).card = ∑ j : Fin r, (P j).card :=
              Finset.sum_congr rfl fun j _ => by rw [ha_proj]
            omega
          intro j
          by_contra hne
          have hgt : d < (P j).card := by have := hno_small j; omega
          have := Finset.sum_lt_sum (fun i _ => hno_small i) ⟨j, Finset.mem_univ j, hgt⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
          omega
        have := (Finset.mem_filter.mp (hP ⟨0, by omega⟩)).2.1
        rw [heq_d ⟨0, by omega⟩] at this
        exact hnpos this
    obtain ⟨π₀, _, hmax⟩ := (Finset.univ : Finset (Equiv.Perm (Fin R))).exists_max_image
      (fun π => wt n k N (H0 π)) ⟨Equiv.refl _, Finset.mem_univ _⟩
    have hsum_le : ∑ π : Equiv.Perm (Fin R), wt n k N (H0 π) ≤ R.factorial * wt n k N (H0 π₀) := by
      calc ∑ π : Equiv.Perm (Fin R), wt n k N (H0 π)
          ≤ ∑ _π : Equiv.Perm (Fin R), wt n k N (H0 π₀) :=
            Finset.sum_le_sum fun π _ => hmax π (Finset.mem_univ _)
        _ = R.factorial * wt n k N (H0 π₀) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    have hle_wt : wt n k m G ≤ wt n k N (H0 π₀) :=
      Nat.le_of_mul_le_mul_left (hH0_exp.symm.trans_le hsum_le) (Nat.factorial_pos R)
    refine ⟨H0 π₀, hH0_adm π₀, fun _ => (hwt_le n k).trans hle_wt, fun _ => ?_⟩
    have := (hwt_le n k).trans hle_wt
    have := le_max_left (0 : ℤ) ((franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ))
    omega
  push Not at heasy
  have hm_eq : m = N + r := by omega
  have hpos_d : possible d := heasy.2
  have hNr : N + r = t + r * d := by
    dsimp [N]; have : r * (d - 1) + r = r * d := by rw [← Nat.mul_succ]; congr 1
    omega
  have hm_trd : m = t + r * d := hm_eq.trans hNr
  have hbal : R ≤ 2 * (n - k - d) + 1 := balance_ineq hr hd2 hcond hpos_d.1
  have hcover_d (π : Equiv.Perm (Fin R)) {j : ℕ} (hj : j < d) (hjp : possible j) :
      suffixY hmn d ℓ π d ∪ suffixY hmn d ℓ π j = Finset.univ := by
    ext z; simp only [suffixY, restrictS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have hsum : R ≤ ℓ d + ℓ j := by dsimp [ℓ]; omega
    have hmem : Fin.castLE (by omega) z ∈ segZ d ℓ π d ∪ segZ d ℓ π j := by
      rw [segZ_cover π le_rfl hj hsum]; exact Finset.mem_univ _
    exact Finset.mem_union.mp hmem
  let isPure (P : Finset (Fin N)) : Prop :=
    P.card ≤ d ∧ ∀ A : Finset (Fin (m - N)), joinSet hNm.le P A ∈ G ↔ A.card ≤ d - P.card
  let Pure : Finset (Finset (Fin N)) := Finset.univ.filter isPure
  have hPure_sub : Pure ⊆ prefixFam hNm.le G := by
    intro P hP
    have hp := (Finset.mem_filter.mp hP).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← joinSet_empty hNm.le]
    exact (hp.2 ∅).mpr (by simp)
  have pure_of_complete (P : Fin r → Finset (Fin N))
      (hPG : ∀ j, P j ∈ prefixFam hNm.le G)
      (hbad : N - t < (Finset.univ.biUnion P).card)
      (hcomp : ∀ j, P j ∈ Pure ∨
        ∀ A : Finset (Fin (m - N)), A.card ≤ d - (P j).card → joinSet hNm.le (P j) A ∈ G) :
      ∀ j, P j ∈ Pure := by
    have hall_ext (j : Fin r) (A : Finset (Fin (m - N))) (hA : A.card ≤ d - (P j).card) :
        joinSet hNm.le (P j) A ∈ G := by
      rcases hcomp j with hp | hext
      · exact ((Finset.mem_filter.mp hp).2.2 A).mpr hA
      · exact hext A hA
    have extend_other (j : Fin r) (Aj : Finset (Fin (m - N))) (hAj : joinSet hNm.le (P j) Aj ∈ G) :
        (P j).card + Aj.card ≤ d := by
      let goodA (A : Fin r → Finset (Fin (m - N))) : Prop :=
        A j = Aj ∧
        (∀ i, i ≠ j → (A i).card ≤ d - (P i).card) ∧
        (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂))
      let A₀ : Fin r → Finset (Fin (m - N)) := fun i => if i = j then Aj else ∅
      have hA0 : goodA A₀ := ⟨by simp [A₀], fun i hi => by simp [A₀, hi],
        fun i₁ i₂ hne => by
          dsimp [A₀]; split_ifs with h1 h2
          · exact (hne (h1.trans h2.symm)).elim
          · exact Finset.disjoint_empty_right _
          · exact Finset.disjoint_empty_left _
          · exact Finset.disjoint_empty_left _⟩
      let poolA := Finset.univ.filter goodA
      obtain ⟨A, hA_mem, hmaxA⟩ := poolA.exists_max_image (fun A => ∑ i : Fin r, (A i).card)
        ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA0⟩⟩
      obtain ⟨hAj_eq, hA_le, hA_disj⟩ := (Finset.mem_filter.mp hA_mem).2
      let a : Fin r → Finset (Fin m) := fun i => joinSet hNm.le (P i) (A i)
      have haG (i : Fin r) : a i ∈ G := by
        by_cases hi : i = j
        · subst hi; simpa [a, hAj_eq] using hAj
        · exact hall_ext i (A i) (hA_le i hi)
      have hcc := completion_claim hNm.le hadm hshift a haG (by simpa [a, proj_joinSet] using hbad)
      have hsuff_sum : (Finset.univ.biUnion fun i => suff (N := N) (a i)).card = ∑ i : Fin r, (A i).card := by
        simp only [a, suff_joinSet]
        exact Finset.card_biUnion fun i₁ _ i₂ _ hne => hA_disj i₁ i₂ hne
      have hproj_sum : ∑ i : Fin r, (proj hNm.le (a i)).card = ∑ i : Fin r, (P i).card :=
        Finset.sum_congr rfl fun i _ => by simp [a, proj_joinSet]
      rw [hproj_sum, hsuff_sum] at hcc
      have hmt : m - t = r * d := by omega
      rw [hmt] at hcc
      have hfull (i : Fin r) (hi : i ≠ j) : d ≤ (P i).card + (A i).card := by
        by_contra hlt; push Not at hlt
        have hA_lt : (A i).card < d - (P i).card := by omega
        have hunion_lt : (Finset.univ.biUnion A).card < m - N := by
          rw [Finset.card_biUnion fun i₁ _ i₂ _ h => hA_disj i₁ i₂ h]
          have := hadm a haG
          have hcard_a := biUnion_card_eq_proj_add_suff hNm.le a
          have hproj_u : (Finset.univ.biUnion fun u => proj hNm.le (a u)).card > N - t := by
            simpa [a, proj_joinSet] using hbad
          have hsuff_u : (Finset.univ.biUnion fun u => suff (N := N) (a u)).card =
              (Finset.univ.biUnion A).card := by simp [a, suff_joinSet]
          omega
        obtain ⟨y, hy⟩ : ∃ y : Fin (m - N), y ∉ Finset.univ.biUnion A := by
          by_contra hall; push Not at hall
          have : Finset.univ.biUnion A = Finset.univ := Finset.eq_univ_of_forall hall
          rw [this, Finset.card_univ, Fintype.card_fin] at hunion_lt; omega
        have hy_out (u : Fin r) : y ∉ A u := fun h => hy (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, h⟩)
        let A' := Function.update A i (insert y (A i))
        have hA'_good : goodA A' := by
          refine ⟨by simp [A', hi.symm, hAj_eq], fun u hu => ?_, fun u₁ u₂ hne => ?_⟩
          · by_cases hui : u = i
            · subst hui; simp [A', Finset.card_insert_of_notMem (hy_out u)]; omega
            · simpa [A', hui] using hA_le u hu
          · by_cases h1 : u₁ = i
            · subst h1; simp only [A', Function.update_self, Function.update_of_ne hne.symm]
              exact Finset.disjoint_insert_left.mpr ⟨hy_out u₂, hA_disj u₁ u₂ hne⟩
            · by_cases h2 : u₂ = i
              · subst h2; simp only [A', Function.update_self, Function.update_of_ne hne]
                exact Finset.disjoint_insert_right.mpr ⟨hy_out u₁, hA_disj u₁ u₂ hne⟩
              · simp only [A', Function.update_of_ne h1, Function.update_of_ne h2]
                exact hA_disj u₁ u₂ hne
        have hsum_inc : ∑ u : Fin r, (A u).card < ∑ u : Fin r, (A' u).card := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
              ← Finset.sum_erase_add _ (fun u => (A' u).card) (Finset.mem_univ i)]
          have hrest : ∑ u ∈ Finset.univ.erase i, (A' u).card =
              ∑ u ∈ Finset.univ.erase i, (A u).card :=
            Finset.sum_congr rfl fun u hu => by simp [A', (Finset.mem_erase.mp hu).1]
          rw [hrest]; simp [A', Finset.card_insert_of_notMem (hy_out i)]
        exact (not_lt_of_ge (hmaxA A' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'_good⟩))) hsum_inc
      have htot : ∑ i : Fin r, ((P i).card + (A i).card) ≤ r * d := by
        rw [Finset.sum_add_distrib]; exact hcc
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hAj_eq] at htot
      have hrest : (r - 1) * d ≤ ∑ i ∈ Finset.univ.erase j, ((P i).card + (A i).card) := by
        calc (r - 1) * d = ∑ _i ∈ Finset.univ.erase j, d := by simp
          _ ≤ ∑ i ∈ Finset.univ.erase j, ((P i).card + (A i).card) :=
              Finset.sum_le_sum fun i hi => hfull i (Finset.mem_erase.mp hi).1
      have hrd : (r - 1) * d + d = r * d := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    intro j
    have hPj_le : (P j).card ≤ d := by
      have h := extend_other j ∅ (by rw [joinSet_empty]; exact (Finset.mem_filter.mp (hPG j)).2)
      simpa using h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPj_le, fun A => ?_⟩
    exact ⟨fun hA => by have := extend_other j A hA; omega, hall_ext j A⟩
  have complete_of_subset_pure {P Q : Finset (Fin N)} (hQ : Q ∈ Pure) (hPQ : P ⊆ Q) :
      ∀ A : Finset (Fin (m - N)), A.card ≤ d - P.card → joinSet hNm.le P A ∈ G := by
    obtain ⟨_, hQpure⟩ := (Finset.mem_filter.mp hQ).2
    suffices ∀ c : ℕ, ∀ R : Finset (Fin N), R ⊆ Q → (Q \ R).card = c →
        ∀ A : Finset (Fin (m - N)), A.card ≤ d - R.card → joinSet hNm.le R A ∈ G from
      this (Q \ P).card P hPQ rfl
    intro c
    induction c with
    | zero =>
      intro R hRQ hdiff A hA
      have hsub : Q ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
      have hR : R = Q := Finset.eq_of_subset_of_card_le hRQ (Finset.card_le_card hsub)
      subst hR; exact (hQpure A).mpr hA
    | succ s ih =>
      intro R hRQ hdiff A hA
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Q \ R).card)
      obtain ⟨hxQ, hxR⟩ := Finset.mem_sdiff.mp hx
      let R' := insert x R
      have hR'Q : R' ⊆ Q := Finset.insert_subset hxQ hRQ
      have hR'diff : (Q \ R').card = s := by
        have heq : Q \ R' = (Q \ R).erase x := by
          ext z; simp [R', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, and_left_comm]
        rw [heq, Finset.card_erase_of_mem hx, hdiff]; omega
      have hR'c : R'.card = R.card + 1 := Finset.card_insert_of_notMem hxR
      by_cases hAle : A.card ≤ d - R'.card
      · have hmem := ih R' hR'Q hR'diff A hAle
        exact hdown _ hmem _ ((joinSet_subset_joinSet hNm.le).mpr ⟨Finset.subset_insert x R, Finset.Subset.rfl⟩)
      · have hA_pos : 0 < A.card := by omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hA_pos
        have hmem := ih R' hR'Q hR'diff (A.erase y) (by rw [Finset.card_erase_of_mem hy]; omega)
        have hres := rightShift_drop_one hNm.le hshift (Finset.mem_insert_self x R) hy hmem
        rwa [Finset.erase_insert hxR] at hres
  have pure_of_sub_pure (P : Fin r → Finset (Fin N))
      (hbad : N - t < (Finset.univ.biUnion P).card)
      (hsub : ∀ j, ∃ Q ∈ Pure, P j ⊆ Q) :
      ∀ j, P j ∈ Pure := by
    refine pure_of_complete P ?_ hbad fun j => Or.inr (by
      obtain ⟨Q, hQ, hPQ⟩ := hsub j
      exact complete_of_subset_pure hQ hPQ)
    intro j
    obtain ⟨Q, hQ, hPQ⟩ := hsub j
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hQm := (Finset.mem_filter.mp (hPure_sub hQ)).2
    exact hdown _ hQm _ (by rw [← joinSet_empty hNm.le, ← joinSet_empty hNm.le]; exact (joinSet_subset_joinSet hNm.le).mpr ⟨hPQ, Finset.Subset.rfl⟩)
  let H1 : Equiv.Perm (Fin R) → Finset (Finset (Fin N)) := fun π => H0 π ∪ Pure
  let rho : Equiv.Perm (Fin R) → ℕ := fun π =>
    if h : (suffixY hmn d ℓ π d).Nonempty then ((suffixY hmn d ℓ π d).min' h).val else r
  have hrho_le (π : Equiv.Perm (Fin R)) : rho π ≤ r := by
    dsimp [rho]; split_ifs with h
    · have := ((suffixY hmn d ℓ π d).min' h).isLt; omega
    · exact le_rfl
  have hrho_miss (π : Equiv.Perm (Fin R)) (z : Fin (m - N)) (hz : z.val < rho π) :
      z ∉ suffixY hmn d ℓ π d := by
    dsimp [rho] at hz; split_ifs at hz with h
    · intro hmem
      have hle := (suffixY hmn d ℓ π d).min'_le z hmem
      exact (not_le_of_gt hz) hle
    · rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h]
  let delCount (T : Finset (Fin N)) : ℕ :=
    (((Finset.univ : Finset (Fin N)).powersetCard d).filter fun E => E \ T ∈ Pure).card
  let allowedT (s : ℕ) : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun T : Finset (Fin N) => T.card ≤ s ∧ T.card < r
  have hallow_ne (s : ℕ) : (allowedT s).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Finset.card_empty]; exact ⟨Nat.zero_le s, by omega⟩⟩⟩
  let Bnum (s : ℕ) : ℕ := (allowedT s).inf' (hallow_ne s) delCount
  have hBnum_exists (s : ℕ) : ∃ T ∈ allowedT s, delCount T = Bnum s := by
    obtain ⟨T, hT, hmin⟩ := (allowedT s).exists_min_image delCount (hallow_ne s)
    exact ⟨T, hT, le_antisymm (Finset.le_inf' (hallow_ne s) delCount hmin) (Finset.inf'_le delCount hT)⟩
  have hBnum_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : Bnum s₂ ≤ Bnum s₁ := by
    obtain ⟨T, hT, hTeq⟩ := hBnum_exists s₁
    rw [← hTeq]
    refine Finset.inf'_le delCount ?_
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans h, h2⟩
  have hBnum_le_C (s : ℕ) : Bnum s ≤ N.choose d := by
    obtain ⟨T, _, hT⟩ := hBnum_exists s
    rw [← hT]
    exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_powersetCard])
  let chosenT (π : Equiv.Perm (Fin R)) : Finset (Fin N) := Classical.choose (hBnum_exists (rho π))
  have hchosenT_mem (π : Equiv.Perm (Fin R)) : chosenT π ∈ allowedT (rho π) :=
    (Classical.choose_spec (hBnum_exists (rho π))).1
  have hchosenT_cnt (π : Equiv.Perm (Fin R)) : delCount (chosenT π) = Bnum (rho π) :=
    (Classical.choose_spec (hBnum_exists (rho π))).2
  let cands (T E : Finset (Fin N)) : Finset (Finset (Fin N)) :=
    Pure.filter fun P => E \ T ⊆ P ∧ P ⊆ E
  let delOf (T E : Finset (Fin N)) : Finset (Fin N) :=
    if h : (cands T E).Nonempty then
      Classical.choose ((cands T E).exists_max_image Finset.card h)
    else ∅
  have hdelOf_mem (T E : Finset (Fin N)) (hE : E \ T ∈ Pure) (hsub : E \ T ⊆ E) :
      delOf T E ∈ cands T E ∧ ∀ Q ∈ cands T E, Q.card ≤ (delOf T E).card := by
    have hne : (cands T E).Nonempty := ⟨E \ T, Finset.mem_filter.mpr ⟨hE, Finset.Subset.rfl, hsub⟩⟩
    have hspec := Classical.choose_spec ((cands T E).exists_max_image Finset.card hne)
    simp only [delOf, dif_pos hne]
    exact ⟨hspec.1, hspec.2⟩
  let Dels (π : Equiv.Perm (Fin R)) : Finset (Finset (Fin N)) :=
    (((Finset.univ : Finset (Fin N)).powersetCard d).filter fun E => E \ chosenT π ∈ Pure).image
      (delOf (chosenT π))
  let H (π : Equiv.Perm (Fin R)) : Finset (Finset (Fin N)) := H1 π \ Dels π
  have hH_adm (π : Equiv.Perm (Fin R)) : admissible r t N (H π) := by
    let T := chosenT π
    have hT_le_rho : T.card ≤ rho π := (Finset.mem_filter.mp (hchosenT_mem π)).2.1
    have hT_lt_r : T.card < r := (Finset.mem_filter.mp (hchosenT_mem π)).2.2
    intro P hP
    by_contra hbad; push Not at hbad
    have hPG (j : Fin r) : P j ∈ prefixFam hNm.le G := by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (hP j)).1 with h0 | hp
      · exact hH0_sub π h0
      · exact hPure_sub hp
    have hall_pure : ∀ j, P j ∈ Pure := by
      refine pure_of_complete P hPG hbad fun j => ?_
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp (hP j)).1 with h0 | hp
      · by_cases hlarge : d ≤ (P j).card
        · refine Or.inr fun A hA => ?_
          have : A = ∅ := Finset.card_eq_zero.mp (by omega)
          subst this; rw [joinSet_empty]; exact (Finset.mem_filter.mp (hPG j)).2
        · have hsmall : (P j).card < d := by omega
          have hother_le (i : Fin r) (hi : i ≠ j) : (P i \ T).card ≤ d - 1 := by
            by_cases hip : P i ∈ Pure
            · have hPid : (P i).card ≤ d := (Finset.mem_filter.mp hip).2.1
              by_cases heq : (P i).card = d
              · by_cases hdisj : Disjoint (P i) T
                · exfalso
                  have hET : P i \ T = P i := Finset.sdiff_eq_self_of_disjoint hdisj
                  have hE_mem : P i ∈ ((Finset.univ : Finset (Fin N)).powersetCard d).filter fun E => E \ T ∈ Pure :=
                    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, heq⟩, by rwa [hET]⟩
                  have hdel := hdelOf_mem T (P i) (by rwa [hET]) Finset.sdiff_subset
                  have hPi_cand : P i ∈ cands T (P i) := Finset.mem_filter.mpr ⟨hip, Finset.sdiff_subset, Finset.Subset.rfl⟩
                  have hcard_eq : (delOf T (P i)).card = (P i).card :=
                    le_antisymm (Finset.card_le_card (Finset.mem_filter.mp hdel.1).2.2) (hdel.2 _ hPi_cand)
                  have heq_del : delOf T (P i) = P i :=
                    Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hdel.1).2.2 hcard_eq.ge
                  exact (Finset.mem_sdiff.mp (hP i)).2 (Finset.mem_image.mpr ⟨P i, hE_mem, heq_del⟩)
                · obtain ⟨x, hxi, hxT⟩ := Finset.not_disjoint_iff.mp hdisj
                  have hss : P i \ T ⊂ P i :=
                    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun he =>
                      (Finset.mem_sdiff.mp (he.symm ▸ hxi)).2 hxT⟩
                  have := Finset.card_lt_card hss
                  omega
              · exact (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
            · have hi0 : P i ∈ H0 π := (Finset.mem_union.mp (Finset.mem_sdiff.mp (hP i)).1).resolve_right hip
              have hjm := (Finset.mem_filter.mp h0).2
              have him := (Finset.mem_filter.mp hi0).2
              have his : (P i).card < d := by
                by_contra hge; push Not at hge
                exact mixed_claim hr hNm.le hmn hcond hadm hshift π P hPG hbad
                  him.1 hjm.1 him.2 hjm.2 hge hsmall
              exact (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
          have hbad_bound : r * (d - 1) < (P j).card + T.card + (r - 1) * (d - 1) := by
            have hsub : Finset.univ.biUnion P ⊆ P j ∪ T ∪ (Finset.univ.erase j).biUnion (fun i => P i \ T) := by
              intro x hx
              obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
              by_cases hij : i = j
              · subst hij; exact Finset.mem_union_left _ (Finset.mem_union_left _ hxi)
              · by_cases hxT : x ∈ T
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxT)
                · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, Finset.mem_sdiff.mpr ⟨hxi, hxT⟩⟩)
            have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le))
            have hsum_le : ∑ i ∈ Finset.univ.erase j, (P i \ T).card ≤ (r - 1) * (d - 1) := by
              calc ∑ i ∈ Finset.univ.erase j, (P i \ T).card
                  ≤ ∑ _i ∈ Finset.univ.erase j, (d - 1) :=
                    Finset.sum_le_sum fun i hi => hother_le i (Finset.mem_erase.mp hi).1
                _ = (r - 1) * (d - 1) := by simp
            have hNt : N - t = r * (d - 1) := by dsimp [N]; omega
            omega
          have hgap : d - (P j).card ≤ T.card := by
            have : (r - 1) * (d - 1) + (d - 1) = r * (d - 1) := by rw [← Nat.succ_mul]; congr 1; omega
            omega
          have hinit_sub : (Finset.univ.filter fun z : Fin (m - N) => z.val < T.card) ⊆
              suffixY hmn d ℓ π (P j).card := by
            intro z hz
            have hzm : z.val < rho π := lt_of_lt_of_le (Finset.mem_filter.mp hz).2 hT_le_rho
            have hmiss := hrho_miss π z hzm
            have hcov := hcover_d π hsmall (Finset.mem_filter.mp h0).2.1
            have : z ∈ suffixY hmn d ℓ π d ∪ suffixY hmn d ℓ π (P j).card := by
              rw [hcov]; exact Finset.mem_univ z
            exact (Finset.mem_union.mp this).resolve_left hmiss
          have hinit_mem : joinSet hNm.le (P j) (Finset.univ.filter fun z : Fin (m - N) => z.val < T.card) ∈ G :=
            hdown _ (Finset.mem_filter.mp h0).2.2 _ ((joinSet_subset_joinSet hNm.le).mpr ⟨Finset.Subset.rfl, hinit_sub⟩)
          refine Or.inr fun A hA => ?_
          exact rightShift_initial hNm.le hshift hdown (by omega) hinit_mem (hA.trans hgap)
      · exact Or.inl hp
    let owner (x : Fin N) : Option (Fin r) :=
      if h : ∃ j : Fin r, x ∈ P j then some (Classical.choose h) else none
    let P' : Fin r → Finset (Fin N) := fun j =>
      (P j).filter fun x => x ∉ T ∨ owner x = some j
    have hP'_sub (j : Fin r) : P' j ⊆ P j := Finset.filter_subset _ _
    have hP'_disjT {i j : Fin r} (hij : i ≠ j) : Disjoint (P' i ∩ T) (P' j ∩ T) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have ho1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).1).2.resolve_left (not_not.mpr (Finset.mem_inter.mp hx1).2)
      have ho2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).1).2.resolve_left (not_not.mpr (Finset.mem_inter.mp hx2).2)
      exact hij (Option.some.inj (ho1.symm.trans ho2))
    have hP'_U : Finset.univ.biUnion P' = Finset.univ.biUnion P := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j, hP'_sub j hj⟩
      · rintro ⟨j, hj⟩
        by_cases hxT : x ∈ T
        · have hex : ∃ i : Fin r, x ∈ P i := ⟨j, hj⟩
          refine ⟨Classical.choose hex, Finset.mem_filter.mpr
            ⟨Classical.choose_spec hex, Or.inr (by simp [owner, dif_pos hex])⟩⟩
        · exact ⟨j, Finset.mem_filter.mpr ⟨hj, Or.inl hxT⟩⟩
    have hP'_bad : N - t < (Finset.univ.biUnion P').card := by rwa [hP'_U]
    have hP'_pure : ∀ j, P' j ∈ Pure :=
      pure_of_sub_pure P' hP'_bad fun j => ⟨P j, hall_pure j, hP'_sub j⟩
    let I : Finset (Fin r) := Finset.univ.filter fun i => (P' i).card = d
    let J : Finset (Fin r) := Finset.univ.filter fun j => Disjoint (P' j) T
    have hI_eq_P {i : Fin r} (hi : i ∈ I) : P' i = P i := by
      have h1 : (P' i).card = d := (Finset.mem_filter.mp hi).2
      have h2 : (P i).card ≤ d := (Finset.mem_filter.mp (hall_pure i)).2.1
      exact Finset.eq_of_subset_of_card_le (hP'_sub i) (by omega)
    have hI_not_disj {i : Fin r} (hi : i ∈ I) : ¬ Disjoint (P' i) T := by
      intro hdisj
      have hPi : P' i = P i := hI_eq_P hi
      have hcd : (P i).card = d := hPi ▸ (Finset.mem_filter.mp hi).2
      have hET : P i \ T = P i := Finset.sdiff_eq_self_of_disjoint (hPi ▸ hdisj)
      have hE_mem : P i ∈ ((Finset.univ : Finset (Fin N)).powersetCard d).filter fun E => E \ T ∈ Pure :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcd⟩, by rw [hET]; exact hall_pure i⟩
      have hdel := hdelOf_mem T (P i) (by rw [hET]; exact hall_pure i) Finset.sdiff_subset
      have hPi_cand : P i ∈ cands T (P i) := Finset.mem_filter.mpr ⟨hall_pure i, Finset.sdiff_subset, Finset.Subset.rfl⟩
      have hcard_eq : (delOf T (P i)).card = (P i).card :=
        le_antisymm (Finset.card_le_card (Finset.mem_filter.mp hdel.1).2.2) (hdel.2 _ hPi_cand)
      have heq_del : delOf T (P i) = P i :=
        Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hdel.1).2.2 hcard_eq.ge
      exact (Finset.mem_sdiff.mp (hP i)).2 (Finset.mem_image.mpr ⟨P i, hE_mem, heq_del⟩)
    have hIJ_disj : Disjoint I J := Finset.disjoint_left.mpr fun _ hi hj => hI_not_disj hi (Finset.mem_filter.mp hj).2
    let Z (j : Fin r) : Finset (Fin N) :=
      T.filter fun x => ∀ Q ∈ Pure, ¬ insert x (P' j) ⊆ Q
    have hZ_lt {j : Fin r} (hj : j ∈ J) : (Z j).card < d - (P j).card := by
      have hPj_d : (P j).card ≤ d := (Finset.mem_filter.mp (hall_pure j)).2.1
      have hZP_disj : Disjoint (Z j) (P j) := by
        rw [Finset.disjoint_left]
        intro x hxZ hxP
        exact (Finset.mem_filter.mp hxZ).2 (P j) (hall_pure j)
          (Finset.insert_subset hxP (hP'_sub j))
      by_contra hge; push Not at hge
      obtain ⟨U, hUZ, hUc⟩ := Finset.exists_subset_card_eq hge
      let E := P j ∪ U
      have hEc : E.card = d := by
        rw [Finset.card_union_of_disjoint (hZP_disj.symm.mono_right hUZ), hUc]; omega
      have hP'j_eq : P' j = P j \ T := by
        ext x; simp only [P', Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxP, hxt | ho⟩
          · exact ⟨hxP, hxt⟩
          · exact ⟨hxP, fun hxT => Finset.disjoint_left.mp (Finset.mem_filter.mp hj).2
              (Finset.mem_filter.mpr ⟨hxP, Or.inr ho⟩) hxT⟩
        · rintro ⟨hxP, hxT⟩; exact ⟨hxP, Or.inl hxT⟩
      have hET : E \ T = P' j := by
        rw [hP'j_eq]
        ext x; simp only [E, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxP | hxU, hxT⟩
          · exact ⟨hxP, hxT⟩
          · exact (hxT (Finset.mem_filter.mp (hUZ hxU)).1).elim
        · rintro ⟨hxP, hxT⟩; exact ⟨Or.inl hxP, hxT⟩
      have hE_mem : E ∈ ((Finset.univ : Finset (Fin N)).powersetCard d).filter fun E => E \ T ∈ Pure :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hEc⟩, hET ▸ hP'_pure j⟩
      have hdel := hdelOf_mem T E (hET ▸ hP'_pure j) Finset.sdiff_subset
      have hPj_cand : P j ∈ cands T E :=
        Finset.mem_filter.mpr ⟨hall_pure j, hET ▸ hP'_sub j, Finset.subset_union_left⟩
      have hdel_sub_Pj : delOf T E ⊆ P j := by
        intro x hx
        rcases Finset.mem_union.mp ((Finset.mem_filter.mp hdel.1).2.2 hx) with hxP | hxU
        · exact hxP
        · exfalso
          exact (Finset.mem_filter.mp (hUZ hxU)).2 (delOf T E) (Finset.mem_filter.mp hdel.1).1
            (Finset.insert_subset hx (hET ▸ (Finset.mem_filter.mp hdel.1).2.1))
      have hcard_eq : (delOf T E).card = (P j).card :=
        le_antisymm (Finset.card_le_card hdel_sub_Pj) (hdel.2 _ hPj_cand)
      have heq_del : delOf T E = P j := Finset.eq_of_subset_of_card_le hdel_sub_Pj hcard_eq.ge
      exact (Finset.mem_sdiff.mp (hP j)).2 (Finset.mem_image.mpr ⟨E, hE_mem, heq_del⟩)
    have hZ_union_lt : (J.biUnion Z).card < I.card := by
      have hsum_Z : (J.biUnion Z).card ≤ ∑ j ∈ Finset.univ \ I, (d - 1 - (P' j).card) := by
        calc (J.biUnion Z).card ≤ ∑ j ∈ J, (Z j).card := Finset.card_biUnion_le
          _ ≤ ∑ j ∈ J, (d - 1 - (P' j).card) := Finset.sum_le_sum fun j hj => by
              have := hZ_lt hj; have := Finset.card_le_card (hP'_sub j); omega
          _ ≤ ∑ j ∈ Finset.univ \ I, (d - 1 - (P' j).card) :=
              Finset.sum_le_sum_of_subset fun j hj =>
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.disjoint_left.mp hIJ_disj.symm hj⟩
      have htotal_eq : (∑ j ∈ Finset.univ \ I, (d - 1 - (P' j).card)) + (∑ j : Fin r, (P' j).card) =
          r * (d - 1) + I.card := by
        have hpart : ∑ j : Fin r, (P' j).card =
            (∑ j ∈ I, (P' j).card) + (∑ j ∈ Finset.univ \ I, (P' j).card) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff)]
          congr 1; ext j; simp
        have hI_sum : ∑ j ∈ I, (P' j).card = I.card * d := by
          calc ∑ j ∈ I, (P' j).card = ∑ _j ∈ I, d := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
            _ = I.card * d := by simp
        have hrest_sum : (∑ j ∈ Finset.univ \ I, (d - 1 - (P' j).card)) +
            (∑ j ∈ Finset.univ \ I, (P' j).card) = (r - I.card) * (d - 1) := by
          rw [← Finset.sum_add_distrib]
          calc ∑ j ∈ Finset.univ \ I, (d - 1 - (P' j).card + (P' j).card)
              = ∑ _j ∈ Finset.univ \ I, (d - 1) := Finset.sum_congr rfl fun j hj => by
                  have h1 : (P' j).card ≤ d := (Finset.mem_filter.mp (hP'_pure j)).2.1
                  have h2 : (P' j).card ≠ d := fun he => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩)
                  omega
            _ = (r - I.card) * (d - 1) := by
                rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ I),
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hI_le : I.card ≤ r := by simpa [Fintype.card_fin] using Finset.card_le_univ I
        zify [hI_le, show 1 ≤ d by omega] at hrest_sum hI_sum hpart ⊢
        linarith
      have hbad_sum : r * (d - 1) < ∑ j : Fin r, (P' j).card := by
        have hNt : N - t = r * (d - 1) := by dsimp [N]; omega
        exact lt_of_lt_of_le (hNt ▸ hP'_bad) Finset.card_biUnion_le
      omega
    have hex_i : ∃ i ∈ I, Disjoint (P' i ∩ T) (J.biUnion Z) := by
      by_contra hall; push Not at hall
      have hcard_ge : I.card ≤ (J.biUnion Z).card := by
        have hZ_pos : 0 < (J.biUnion Z).card := by
          obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
          obtain ⟨x, _, hx⟩ := Finset.not_disjoint_iff.mp (hall i₁ hi₁)
          exact Finset.card_pos.mpr ⟨x, hx⟩
        let f (i : Fin r) : Fin N :=
          if hi : i ∈ I then Classical.choose (Finset.not_disjoint_iff.mp (hall i hi))
          else Classical.choose (Finset.card_pos.mp hZ_pos)
        refine Finset.card_le_card_of_injOn f (fun i hi => by
          have hi' : i ∈ I := Finset.mem_coe.mp hi
          dsimp only [f]; rw [dif_pos hi']
          exact (Classical.choose_spec (Finset.not_disjoint_iff.mp (hall i hi'))).2) ?_
        intro i₁ hi₁ i₂ hi₂ heq
        have hi₁' : i₁ ∈ I := Finset.mem_coe.mp hi₁
        have hi₂' : i₂ ∈ I := Finset.mem_coe.mp hi₂
        by_contra hne
        have h1' : f i₁ ∈ P' i₁ ∩ T := by
          dsimp only [f]; rw [dif_pos hi₁']
          exact (Classical.choose_spec (Finset.not_disjoint_iff.mp (hall i₁ hi₁'))).1
        have h2' : f i₁ ∈ P' i₂ ∩ T := by
          rw [heq]; dsimp only [f]; rw [dif_pos hi₂']
          exact (Classical.choose_spec (Finset.not_disjoint_iff.mp (hall i₂ hi₂'))).1
        exact Finset.disjoint_left.mp (hP'_disjT hne) h1' h2'
      omega
    obtain ⟨i₀, hi₀, hi₀_disj⟩ := hex_i
    have hPi_T_le_J : (P' i₀ ∩ T).card ≤ J.card := by
      let others := (Finset.univ \ J).erase i₀
      have hsum_T : (P' i₀ ∩ T).card + ∑ k ∈ others, (P' k ∩ T).card ≤ T.card := by
        have hdisj_all : Set.PairwiseDisjoint ((insert i₀ others : Finset (Fin r)) : Set (Fin r))
            (fun k => P' k ∩ T) :=
          fun a _ b _ hab => hP'_disjT hab
        have hsub : (insert i₀ others).biUnion (fun k => P' k ∩ T) ⊆ T := by
          intro x hx; obtain ⟨k, _, hkx⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hkx).2
        have hc := Finset.card_le_card hsub
        rw [Finset.card_biUnion hdisj_all, Finset.sum_insert (by simp [others])] at hc
        exact hc
      have hothers_ge : others.card ≤ ∑ k ∈ others, (P' k ∩ T).card := by
        calc others.card = ∑ _k ∈ others, 1 := by simp
          _ ≤ ∑ k ∈ others, (P' k ∩ T).card := Finset.sum_le_sum fun k hk => by
              have hkJ : k ∉ J := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hk).2).2
              have hnd : ¬ Disjoint (P' k) T := fun h => hkJ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
              exact Finset.card_pos.mpr (Finset.not_disjoint_iff.mp hnd |> fun ⟨x, h1, h2⟩ => ⟨x, Finset.mem_inter.mpr ⟨h1, h2⟩⟩)
      have hothers_c : others.card = r - J.card - 1 := by
        have hi₀_in : i₀ ∈ Finset.univ \ J :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, Finset.disjoint_left.mp hIJ_disj hi₀⟩
        rw [Finset.card_erase_of_mem hi₀_in, Finset.card_sdiff_of_subset (Finset.subset_univ J),
          Finset.card_univ, Fintype.card_fin]
      have hJ_le : J.card ≤ r - 1 := by
        have hi₀_not : i₀ ∉ J := Finset.disjoint_left.mp hIJ_disj hi₀
        have := Finset.card_le_card (show J ⊆ Finset.univ.erase i₀ from fun j hj => Finset.mem_erase.mpr ⟨fun he => hi₀_not (he ▸ hj), Finset.mem_univ j⟩)
        simpa [Finset.card_erase_of_mem (Finset.mem_univ i₀)] using this
      omega
    obtain ⟨J₀, hJ₀_sub, hJ₀_c⟩ := Finset.exists_subset_card_eq hPi_T_le_J
    let e := (P' i₀ ∩ T).equivOfCardEq hJ₀_c.symm
    let Q : Fin r → Finset (Fin N) := fun k =>
      if k = i₀ then P' i₀ \ T
      else if hk : k ∈ J₀ then insert (e.symm ⟨k, hk⟩).val (P' k)
      else P' k
    have hQ_sub : ∀ k, ∃ S ∈ Pure, Q k ⊆ S := by
      intro k; dsimp [Q]
      split_ifs with h1 h2
      · exact ⟨P' i₀, hP'_pure i₀, Finset.sdiff_subset⟩
      · have hx : (e.symm ⟨k, h2⟩).val ∈ P' i₀ ∩ T := (e.symm ⟨k, h2⟩).property
        have hx_notZ : (e.symm ⟨k, h2⟩).val ∉ Z k := fun hz =>
          Finset.disjoint_left.mp hi₀_disj hx (Finset.mem_biUnion.mpr ⟨k, hJ₀_sub h2, hz⟩)
        have hTmem : (e.symm ⟨k, h2⟩).val ∈ T := (Finset.mem_inter.mp hx).2
        by_contra hno; push Not at hno
        exact hx_notZ (Finset.mem_filter.mpr ⟨hTmem, hno⟩)
      · exact ⟨P' k, hP'_pure k, Finset.Subset.rfl⟩
    have hQ_U : Finset.univ.biUnion Q = Finset.univ.biUnion P' := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩; dsimp [Q] at hk
        split_ifs at hk with h1 h2
        · exact ⟨i₀, (Finset.mem_sdiff.mp hk).1⟩
        · rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact ⟨i₀, (Finset.mem_inter.mp (e.symm ⟨k, h2⟩).property).1⟩
          · exact ⟨k, hk'⟩
        · exact ⟨k, hk⟩
      · rintro ⟨k, hk⟩
        by_cases hki : k = i₀
        · subst k
          by_cases hxT : x ∈ T
          · let y := e ⟨x, Finset.mem_inter.mpr ⟨hk, hxT⟩⟩
            have hyi : y.val ≠ i₀ := fun he =>
              Finset.disjoint_left.mp hIJ_disj hi₀ (he ▸ hJ₀_sub y.property)
            refine ⟨y.val, ?_⟩
            dsimp only [Q]; rw [if_neg hyi, dif_pos y.property]
            exact Finset.mem_insert.mpr (Or.inl (by
              show x = (e.symm y).val
              rw [e.symm_apply_apply]))
          · exact ⟨i₀, by dsimp only [Q]; rw [if_pos rfl]; exact Finset.mem_sdiff.mpr ⟨hk, hxT⟩⟩
        · refine ⟨k, ?_⟩
          dsimp [Q]; rw [if_neg hki]; split_ifs with h2
          · exact Finset.mem_insert_of_mem hk
          · exact hk
    have hQ_pure : ∀ k, Q k ∈ Pure := pure_of_sub_pure Q (by rwa [hQ_U]) hQ_sub
    have hPi_sdiff_pure : P i₀ \ T ∈ Pure := by
      have := hQ_pure i₀
      simp only [Q, if_true, hI_eq_P hi₀] at this
      exact this
    have hcd : (P i₀).card = d := by rw [← hI_eq_P hi₀]; exact (Finset.mem_filter.mp hi₀).2
    have hE_mem : P i₀ ∈ ((Finset.univ : Finset (Fin N)).powersetCard d).filter fun E => E \ T ∈ Pure :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcd⟩, hPi_sdiff_pure⟩
    have hdel := hdelOf_mem T (P i₀) hPi_sdiff_pure Finset.sdiff_subset
    have hPi_cand : P i₀ ∈ cands T (P i₀) :=
      Finset.mem_filter.mpr ⟨hall_pure i₀, Finset.sdiff_subset, Finset.Subset.rfl⟩
    have hcard_eq : (delOf T (P i₀)).card = (P i₀).card :=
      le_antisymm (Finset.card_le_card (Finset.mem_filter.mp hdel.1).2.2) (hdel.2 _ hPi_cand)
    have heq_del : delOf T (P i₀) = P i₀ :=
      Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hdel.1).2.2 hcard_eq.ge
    exact (Finset.mem_sdiff.mp (hP i₀)).2 (Finset.mem_image.mpr ⟨P i₀, hE_mem, heq_del⟩)
  let Gnum (s : ℕ) : ℕ :=
    (((Finset.univ : Finset (Fin (N + s))).powersetCard d).filter
      fun E => proj (by omega : N ≤ N + s) E ∈ Pure).card
  have gain_double_count (s : ℕ) (hsr : s < r) :
      Bnum s * (N + s).choose d ≤ Gnum s * N.choose d :=
    gain_double_count_eq
      (by dsimp [N]; have : 2 * (d - 1) ≤ r * (d - 1) := Nat.mul_le_mul_right (d - 1) hr; omega)
      hsr Pure (allowedT s) (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, by omega⟩)
      (hallow_ne s) delCount (fun _ => rfl)
  have hgain_exp : ∑ π : Equiv.Perm (Fin R), wt n k N (H1 π) =
      R.factorial * wt n k m G + R.factorial * ∑ s ∈ Finset.range r, Gnum s * ws n k r t d s := by
    have hpart (π : Equiv.Perm (Fin R)) :
        wt n k N (H1 π) = wt n k N (H0 π) + wt n k N (Pure \ H0 π) := by
      have hunion : H1 π = H0 π ∪ (Pure \ H0 π) := by ext P; simp [H1]
      have hdisj : Disjoint (H0 π) (Pure \ H0 π) := Finset.disjoint_sdiff
      simp only [wt, hunion, Finset.sum_union hdisj]
    simp_rw [hpart, Finset.sum_add_distrib]
    rw [hH0_exp]
    congr 1
    have hswap : ∑ π : Equiv.Perm (Fin R), wt n k N (Pure \ H0 π) =
        ∑ P ∈ Pure, pi n k N P.card * (Finset.univ.filter fun π : Equiv.Perm (Fin R) =>
          P ∉ H0 π).card := by
      have hsdiff (π : Equiv.Perm (Fin R)) : Pure \ H0 π = Pure.filter fun P => P ∉ H0 π := by
        ext P; simp only [Finset.mem_sdiff, Finset.mem_filter]
      simp only [wt, hsdiff, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hswap]
    have hcard_gain : ∑ s ∈ Finset.range r, Gnum s * ws n k r t d s =
        (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
          fun X => proj hNn X ∈ Pure ∧ (proj hNn X).card ≤ d ∧ d < (proj (hm_trd ▸ hmn) X).card).card :=
      (card_filter_le_d_and_gt_d (by omega) (hm_trd ▸ hmn) hk (fun E => E ∈ Pure)).symm
    have hfib_gain : (∑ P ∈ Pure,
        ((((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
          fun X => proj hNn X ∈ Pure ∧ (proj hNn X).card ≤ d ∧ d < (proj (hm_trd ▸ hmn) X).card).filter
          (fun X => proj hNn X = P)).card) =
        (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
          fun X => proj hNn X ∈ Pure ∧ (proj hNn X).card ≤ d ∧ d < (proj (hm_trd ▸ hmn) X).card).card := by
      let Sgain := ((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
          fun X => proj hNn X ∈ Pure ∧ (proj hNn X).card ≤ d ∧ d < (proj (hm_trd ▸ hmn) X).card
      have h := Finset.sum_card_fiberwise_eq_card_filter (s := Sgain) (t := Pure) (g := proj hNn)
      exact h.trans (congrArg Finset.card (Finset.filter_true_of_mem fun X hX => (Finset.mem_filter.mp hX).2.1))
    rw [hcard_gain, ← hfib_gain, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hPp := (Finset.mem_filter.mp hP).2
    by_cases hpos : possible P.card
    · have hpi : pi n k N P.card = R.choose (ℓ P.card) := by rw [pi, if_pos hpos.1]
      have hcond_eq (π : Equiv.Perm (Fin R)) :
          P ∉ H0 π ↔ d < P.card + (suffixY hmn d ℓ π P.card).card := by
        simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and, hpos, hPp.2]; omega
      let T : Finset (Fin R) :=
        if d ≤ P.card then Finset.univ.filter fun z => z.val < ℓ P.card
        else Finset.univ.filter fun z => R ≤ z.val + ℓ P.card
      have hT : T.card = ℓ P.card := card_segZ_base hpos.2
      have hfilt_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin R) => P ∉ H0 π) =
          Finset.univ.filter fun π : Equiv.Perm (Fin R) => d < P.card + (restrictS hmn (T.image π)).card := by
        ext π
        have hseg : segZ d ℓ π P.card = T.image π := by
          by_cases h : d ≤ P.card <;> simp only [segZ, T, h, if_true, if_false]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcond_eq, suffixY, hseg]
      rw [hpi, hfilt_eq, perm_expectation hpos.2 T hT (fun s => d < P.card + (restrictS hmn s).card)]
      congr 1
      refine Finset.card_bij (fun A _ => joinSet hNn P A) ?_ ?_ ?_
      · intro A hA
        obtain ⟨hAP, hgt⟩ := Finset.mem_filter.mp hA
        have hAc := (Finset.mem_powersetCard.mp hAP).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [card_joinSet, hAc]; dsimp [ℓ]; have := hpos.1; omega⟩,
           by rw [proj_joinSet]; exact hP, by rw [proj_joinSet]; exact hPp.1, ?_⟩, proj_joinSet _ P A⟩
        have hpm : (proj (hm_trd ▸ hmn) (joinSet hNn P A)).card = P.card + (restrictS hmn A).card := by
          have : proj (hm_trd ▸ hmn) (joinSet hNn P A) = joinSet (by omega : N ≤ t + r * d) P (restrictS (by omega : t + r * d ≤ n) A) := by
            ext x; simp only [mem_proj, joinSet, Finset.mem_union, mem_embedPrefix, mem_embedSuffix,
              restrictS, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hx : x.val < N
            · simp [hx, show ¬(N ≤ x.val) by omega]
            · simp [hx, show N ≤ x.val by omega]
          rw [this, card_joinSet]; congr 1
          refine Finset.card_bij (fun z _ => ⟨z.val, by omega⟩) ?_ ?_ ?_
          · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
          · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro z hz; exact ⟨⟨z.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, Fin.ext rfl⟩
        rw [hpm]; exact hgt
      · intro _ _ _ _ h; simpa [suff_joinSet] using congrArg (suff (N := N)) h
      · intro X hX
        obtain ⟨hX', hprojN⟩ := Finset.mem_filter.mp hX
        obtain ⟨hXD, _, _, hgt⟩ := Finset.mem_filter.mp hX'
        have hXc := (Finset.mem_powersetCard.mp hXD).2
        let A := suff (N := N) X
        have hAc : A.card = ℓ P.card := by
          have := card_proj_add_card_suff hNn X; rw [hprojN, hXc] at this; dsimp [A, ℓ]; omega
        have hjoin : joinSet hNn P A = X := by rw [← hprojN]; exact joinSet_proj_suff hNn X
        refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, ?_⟩, hjoin⟩
        have hpm : (proj (hm_trd ▸ hmn) X).card = P.card + (restrictS hmn A).card := by
          rw [← hjoin]
          have : proj (hm_trd ▸ hmn) (joinSet hNn P A) = joinSet (by omega : N ≤ t + r * d) P (restrictS (by omega : t + r * d ≤ n) A) := by
            ext x; simp only [mem_proj, joinSet, Finset.mem_union, mem_embedPrefix, mem_embedSuffix,
              restrictS, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hx : x.val < N
            · simp [hx, show ¬(N ≤ x.val) by omega]
            · simp [hx, show N ≤ x.val by omega]
          rw [this, card_joinSet]; congr 1
          refine Finset.card_bij (fun z _ => ⟨z.val, by omega⟩) ?_ ?_ ?_
          · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
          · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro z hz; exact ⟨⟨z.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, Fin.ext rfl⟩
        omega
    · have hpi0 : pi n k N P.card = 0 := by
        by_cases h1 : P.card ≤ n - k
        · rw [pi, if_pos h1]; exact Nat.choose_eq_zero_of_lt (by dsimp [possible, ℓ, R] at hpos; omega)
        · rw [pi, if_neg h1]
      have hzero : (((Finset.univ : Finset (Fin n)).powersetCard (n - k)).filter
          fun X => proj hNn X ∈ Pure ∧ (proj hNn X).card ≤ d ∧ d < (proj (hm_trd ▸ hmn) X).card).filter
          (fun X => proj hNn X = P) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro X hX
        obtain ⟨hX', hproj⟩ := Finset.mem_filter.mp hX
        have hXc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX').1).2
        have hadd := card_proj_add_card_suff hNn X
        have hsuff := Finset.card_le_univ (suff (N := N) X)
        rw [Fintype.card_fin] at hsuff; rw [hproj, hXc] at hadd
        exact hpos ⟨by omega, by dsimp [ℓ, R]; omega⟩
      rw [hpi0, zero_mul, hzero, Finset.card_empty, mul_zero]
  have hrho_dist (s : ℕ) (hs : s ≤ r) :
      pi n k N d * (Finset.univ.filter fun π : Equiv.Perm (Fin R) => rho π = s).card =
      R.factorial * ws n k r t d s :=
    rho_dist_eq hNm.le hmn rfl hm_eq hpos_d hs
  have hcost_exp : ∑ π : Equiv.Perm (Fin R), (wt n k N (H1 π) : ℤ) -
      ∑ π : Equiv.Perm (Fin R), (wt n k N (H π) : ℤ) ≤
      (R.factorial : ℤ) * ∑ s ∈ Finset.range (r + 1), (Bnum s : ℤ) * (ws n k r t d s : ℤ) := by
    have hone (π : Equiv.Perm (Fin R)) : wt n k N (H1 π) ≤ wt n k N (H π) + Bnum (rho π) * pi n k N d := by
      have hpart : wt n k N (H1 π) = wt n k N (H π) + wt n k N (H1 π ∩ Dels π) := by
        change ∑ P ∈ H1 π, pi n k N P.card =
          (∑ P ∈ H1 π \ Dels π, pi n k N P.card) + ∑ P ∈ H1 π ∩ Dels π, pi n k N P.card
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
      rw [hpart]
      refine Nat.add_le_add_left ?_ _
      calc wt n k N (H1 π ∩ Dels π)
          ≤ ∑ P ∈ Dels π, pi n k N P.card := Finset.sum_le_sum_of_subset Finset.inter_subset_right
        _ ≤ ∑ _P ∈ Dels π, pi n k N d := Finset.sum_le_sum fun P hP => by
            obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hP
            have hET := (Finset.mem_filter.mp hE).2
            have hdel := hdelOf_mem (chosenT π) E hET Finset.sdiff_subset
            have hPd : (delOf (chosenT π) E).card ≤ d :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hdel.1).1).2.1
            exact pi_mono_le hbal hpos_d.1 hPd
        _ = (Dels π).card * pi n k N d := by simp
        _ ≤ Bnum (rho π) * pi n k N d := Nat.mul_le_mul_right _ (Finset.card_image_le.trans (hchosenT_cnt π).le)
    have hsum_nat : ∑ π : Equiv.Perm (Fin R), wt n k N (H1 π) ≤
        (∑ π : Equiv.Perm (Fin R), wt n k N (H π)) +
        R.factorial * ∑ s ∈ Finset.range (r + 1), Bnum s * ws n k r t d s := by
      calc ∑ π : Equiv.Perm (Fin R), wt n k N (H1 π)
          ≤ ∑ π : Equiv.Perm (Fin R), (wt n k N (H π) + Bnum (rho π) * pi n k N d) :=
            Finset.sum_le_sum fun π _ => hone π
        _ = (∑ π : Equiv.Perm (Fin R), wt n k N (H π)) +
            ∑ π : Equiv.Perm (Fin R), Bnum (rho π) * pi n k N d := Finset.sum_add_distrib
        _ = (∑ π : Equiv.Perm (Fin R), wt n k N (H π)) +
            R.factorial * ∑ s ∈ Finset.range (r + 1), Bnum s * ws n k r t d s := by
            refine congrArg ((∑ π : Equiv.Perm (Fin R), wt n k N (H π)) + ·) ?_
            rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (r + 1)) (g := rho)
              (fun π _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hrho_le π)))]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            calc ∑ π ∈ Finset.univ.filter (fun π => rho π = s), Bnum (rho π) * pi n k N d
                = ∑ _π ∈ Finset.univ.filter (fun π => rho π = s), Bnum s * pi n k N d :=
                  Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
              _ = Bnum s * (pi n k N d * (Finset.univ.filter fun π => rho π = s).card) := by
                  rw [Finset.sum_const, smul_eq_mul]; ring
              _ = Bnum s * (R.factorial * ws n k r t d s) := by rw [hrho_dist s hsr]
              _ = R.factorial * (Bnum s * ws n k r t d s) := by ring
    have hsum_z : (∑ π : Equiv.Perm (Fin R), (wt n k N (H1 π) : ℤ)) ≤
        (∑ π : Equiv.Perm (Fin R), (wt n k N (H π) : ℤ)) +
        (R.factorial : ℤ) * ∑ s ∈ Finset.range (r + 1), (Bnum s : ℤ) * (ws n k r t d s : ℤ) := by
      have hcast := Nat.cast_le (α := ℤ).mpr hsum_nat
      push_cast at hcast
      exact hcast
    exact sub_le_iff_le_add'.mpr hsum_z
  have havg : (R.factorial : ℤ) * ((wt n k m G : ℤ) -
      max 0 ((franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ))) ≤
      ∑ π : Equiv.Perm (Fin R), (wt n k N (H π) : ℤ) := by
    have hcost_cast : ((∑ π : Equiv.Perm (Fin R), wt n k N (H1 π) : ℕ) : ℤ) -
        ((∑ π : Equiv.Perm (Fin R), wt n k N (H π) : ℕ) : ℤ) ≤
        (R.factorial : ℤ) * ∑ s ∈ Finset.range (r + 1), (Bnum s : ℤ) * (ws n k r t d s : ℤ) := by
      simpa only [Nat.cast_sum] using hcost_exp
    have hres := combine_gain_cost (n := n) (k := k) (r := r) (t := t) (N := N) (d := d) (R := R)
      (by omega)
      (by dsimp [N]; have : 2 * (d - 1) ≤ r * (d - 1) := Nat.mul_le_mul_right (d - 1) hr; omega)
      rfl (hm_trd ▸ hmn) hk Bnum Gnum
      (∑ π : Equiv.Perm (Fin R), wt n k N (H1 π))
      (∑ π : Equiv.Perm (Fin R), wt n k N (H π))
      (wt n k m G)
      (fun h => hBnum_mono h) (hBnum_le_C r) hgain_exp hcost_cast gain_double_count
    simpa only [Nat.cast_sum] using hres
  obtain ⟨π₀, _, hmax⟩ := (Finset.univ : Finset (Equiv.Perm (Fin R))).exists_max_image
    (fun π => wt n k N (H π)) ⟨Equiv.refl _, Finset.mem_univ _⟩
  have hsum_le : (∑ π : Equiv.Perm (Fin R), (wt n k N (H π) : ℤ)) ≤
      (R.factorial : ℤ) * (wt n k N (H π₀) : ℤ) := by
    calc ∑ π : Equiv.Perm (Fin R), (wt n k N (H π) : ℤ)
        ≤ ∑ _π : Equiv.Perm (Fin R), (wt n k N (H π₀) : ℤ) :=
          Finset.sum_le_sum fun π _ => by exact_mod_cast hmax π (Finset.mem_univ _)
      _ = (R.factorial : ℤ) * (wt n k N (H π₀) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfinal := le_of_mul_le_mul_left (havg.trans hsum_le)
    (by exact_mod_cast Nat.factorial_pos R : (0 : ℤ) < R.factorial)
  refine ⟨H π₀, hH_adm π₀, fun h => by omega, fun _ => ?_⟩
  have := (show (wt n k m G₀ : ℤ) ≤ (wt n k m G : ℤ) by exact_mod_cast hwt_le n k)
  linarith

/-! ### 10. Strong induction on `m` and main theorem -/

lemma main_induction {n k r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hk : k ≤ n)
    (hcond : 2 * k + 3 ≤ n + t + r) :
    ∀ m : ℕ, t ≤ m → m ≤ n →
      ∀ G : Finset (Finset (Fin m)), admissible r t m G →
        ∃ j : ℕ, t + r * j ≤ m ∧ wt n k m G ≤ franklWt n k r t j := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro htm hmn G hadm
    by_cases hbase : m ≤ t + r
    · exact base_bound hr ht htm hbase hmn hk G hadm
    · push Not at hbase
      let d := (m - t - 1) / r + 1
      let N := t + r * (d - 1)
      have hd2 : 2 ≤ d := by
        have : 1 ≤ (m - t - 1) / r := Nat.div_pos (by omega) (by omega)
        omega
      have hNm : N < m := by
        have hdiv := Nat.div_mul_le_self (m - t - 1) r
        have hmul : r * (d - 1) = r * ((m - t - 1) / r) := by dsimp [d]
        have hmul' : r * ((m - t - 1) / r) ≤ m - t - 1 := by rwa [mul_comm]
        dsimp only [N]; omega
      obtain ⟨H, hH_adm, hlt_case, heq_case⟩ := projection_lemma hr ht hk hcond hbase hmn G hadm
      obtain ⟨j, hjb, hwt_H⟩ := ih N hNm (by dsimp [N]; omega) (hNm.le.trans hmn) H hH_adm
      have hNr : N + r = t + r * d := by
        dsimp [N]; have : r * (d - 1) + r = r * d := by
          calc r * (d - 1) + r = r * ((d - 1) + 1) := by ring
            _ = r * d := by rw [Nat.sub_add_cancel (by omega)]
        omega
      have hj_lt_d : j < d := by
        by_contra hge; push Not at hge
        have : r * d ≤ r * j := Nat.mul_le_mul_left r hge
        omega
      have hmle : m ≤ N + r := by
        have hmod := Nat.div_add_mod (m - t - 1) r
        have hlt := Nat.mod_lt (m - t - 1) (by omega : 0 < r)
        have hmul : r * (d - 1) = r * ((m - t - 1) / r) := by dsimp [d]
        dsimp only [N]; rw [hmul]; omega
      rcases lt_or_eq_of_le hmle with hlt | heq
      · exact ⟨j, hjb.trans hNm.le, (hlt_case hlt).trans hwt_H⟩
      · have hm_trd : m = t + r * d := heq.trans hNr
        by_cases hBd : franklWt n k r t d ≤ franklWt n k r t (d - 1)
        · have hbound_z := heq_case heq
          rw [max_eq_left (by omega : (franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ) ≤ 0), add_zero] at hbound_z
          have hwt_m : wt n k m G ≤ wt n k N H := by exact_mod_cast hbound_z
          exact ⟨j, hjb.trans hNm.le, hwt_m.trans hwt_H⟩
        · push Not at hBd
          have hmono := B_monotone_of_gt hr ht hk hcond d (by omega) (hm_trd ▸ hmn) hBd j hj_lt_d
          have hbound_z := heq_case heq
          rw [max_eq_right (by omega : 0 ≤ (franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ))] at hbound_z
          have hwt_H_z : (wt n k N H : ℤ) ≤ (franklWt n k r t (d - 1) : ℤ) := by
            exact_mod_cast hwt_H.trans hmono
          change (wt n k m G : ℤ) ≤ (wt n k N H : ℤ) +
            ((franklWt n k r t d : ℤ) - (franklWt n k r t (d - 1) : ℤ)) at hbound_z
          exact ⟨d, hm_trd.symm.le, by omega⟩

end MO21520R3H1

theorem OMA.solution : OMA.R_mo_21520_R3.H1 := by
  intro n k r t hr ht htk hkn hcond F hu hi
  obtain ⟨hadm, hwt⟩ := MO21520R3H1.admissible_of_multiInter hkn hu hi
  obtain ⟨j, hjb, hle⟩ := MO21520R3H1.main_induction hr ht hkn hcond n (htk.trans hkn) le_rfl _ hadm
  refine ⟨j, hjb, ?_⟩
  rw [← hwt, ← MO21520R3H1.franklWt_eq_card_frankl (by omega) hjb hkn]
  exact hle
