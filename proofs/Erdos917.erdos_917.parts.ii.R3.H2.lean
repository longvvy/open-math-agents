import OMAReductions.R_Erdos917_erdos_917_parts_ii_R3

-- Proof of Erdos917.erdos_917.parts.ii.R3.H2
-- Credit: @longvvy

/-!
# Explicit lower bound for 6-critical graphs

For every `n ≥ 40`, we construct a 6-critical simple graph on `Fin n` whose edge count satisfies
`n^2 - 10 * n - 72 ≤ 4 * e`:
- For even `m ≥ 6`, take the Dirac join `C_p + C_q` of two odd cycles `p, q ≥ 3` with
  `p + q = m` and `|p - q| ≤ 2`. It is 6-critical and has `p * q + p + q` edges, so
  `m^2 + 4 * m - 4 ≤ 4 * e`.
- For odd `n ≥ 41`, apply a single Hajós sum to the even 6-critical graph on `m = n - 5 ≥ 36`
  vertices and `K_6`. It is 6-critical and has `e(H) + 14` edges, so
  `n^2 - 6 * n + 57 ≤ 4 * e`.
-/

namespace Erdos917H2Proof

open SimpleGraph Finset

section General

private lemma colorable_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (f : G →g H) (h : H.Colorable k) : G.Colorable k := by
  obtain ⟨c⟩ := h
  exact ⟨c.comp f⟩

private lemma isKCritical_of_colorable {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hnot : ¬ G.Colorable (k - 1))
    (hcol : G.Colorable k)
    (hnoiso : ∀ v : V, ∃ u : V, G.Adj v u)
    (hedge : ∀ a b : V, G.Adj a b → (G.deleteEdges {s(a, b)}).Colorable (k - 1)) :
    Erdos917.IsKCritical G k := by
  have hchr : G.chromaticNumber = k := by
    apply le_antisymm
    · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
    · rw [SimpleGraph.le_chromaticNumber_iff_not_colorable (by omega)]
      exact hnot
  refine ⟨⟨hchr, ?_⟩, ?_⟩
  · intro v
    unfold SimpleGraph.Subgraph.IsCriticalVertex SimpleGraph.Subgraph.IsCriticalVerts
    have htop_ge : (k : ℕ∞) ≤ (⊤ : G.Subgraph).coe.chromaticNumber := by
      rw [SimpleGraph.le_chromaticNumber_iff_not_colorable (by omega)]
      intro hc
      apply hnot
      exact colorable_of_hom
        { toFun := fun x => ⟨x, trivial⟩
          map_rel' := fun h => h } hc
    obtain ⟨u, hvu⟩ := hnoiso v
    obtain ⟨c⟩ := hedge v u hvu
    have hdel : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable (k - 1) := by
      refine ⟨Coloring.mk (fun x => c x.1) ?_⟩
      intro x y hxy
      have hne_x : x.1 ≠ v := by
        intro hx
        exact x.2.2 (by simp [hx])
      have hne_y : y.1 ≠ v := by
        intro hy
        exact y.2.2 (by simp [hy])
      have hadj : G.Adj x.1 y.1 :=
        (by simpa [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj] using hxy :
          ¬ x.1 = v ∧ ¬ y.1 = v ∧ G.Adj x.1 y.1).2.2
      have hne_e : s(x.1, y.1) ≠ s(v, u) := by
        intro he
        have hv : v ∈ s(x.1, y.1) := he ▸ Sym2.mem_mk_left v u
        rcases Sym2.mem_iff.mp hv with h | h
        · exact hne_x h.symm
        · exact hne_y h.symm
      exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simpa using hne_e⟩)
    have hdel_le : ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber ≤ (k - 1 : ℕ) :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mpr hdel
    have hlt : ((k - 1 : ℕ) : ℕ∞) < (k : ℕ∞) := by
      exact_mod_cast Nat.sub_lt hk Nat.one_pos
    exact lt_of_le_of_lt hdel_le (lt_of_lt_of_le hlt htop_ge)
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      unfold SimpleGraph.IsCriticalEdge SimpleGraph.IsCriticalEdges
      rw [hchr]
      have hab : G.Adj a b := G.mem_edgeSet.mp he
      have hle : (G.deleteEdges {s(a, b)}).chromaticNumber ≤ (k - 1 : ℕ) :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mpr (hedge a b hab)
      have hlt : ((k - 1 : ℕ) : ℕ∞) < (k : ℕ∞) := by
        exact_mod_cast Nat.sub_lt hk Nat.one_pos
      exact lt_of_le_of_lt hle hlt

private def graphTransport {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun x h => G.loopless.irrefl (e.symm x) h⟩

private lemma edgeSet_ncard_transport {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    (graphTransport G e).edgeSet.ncard = G.edgeSet.ncard := by
  have heq : (graphTransport G e).edgeSet = Sym2.map e '' G.edgeSet := by
    ext x
    induction x using Sym2.ind with
    | _ a b =>
      constructor
      · intro h
        have h' : G.Adj (e.symm a) (e.symm b) := by
          simpa [SimpleGraph.mem_edgeSet, graphTransport] using h
        refine ⟨s(e.symm a, e.symm b), h', ?_⟩
        simp [Sym2.map_mk]
      · rintro ⟨y, hy, hyx⟩
        induction y using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet]
          have hmap : s(e u, e v) = s(a, b) := by
            simpa [Sym2.map_mk] using hyx
          have hsym : s(u, v) = s(e.symm a, e.symm b) := by
            have := congrArg (Sym2.map e.symm) hmap
            simpa [Sym2.map_mk] using this
          have hmem : s(e.symm a, e.symm b) ∈ G.edgeSet := hsym ▸ hy
          exact G.mem_edgeSet.mp hmem
  rw [heq]
  exact Set.ncard_image_of_injective G.edgeSet (Sym2.map.injective e.injective)

private lemma isKCritical_transport {V W : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (e : V ≃ W)
    (hnot : ¬ G.Colorable (k - 1))
    (hcol : G.Colorable k)
    (hnoiso : ∀ v : V, ∃ u : V, G.Adj v u)
    (hedge : ∀ a b : V, G.Adj a b → (G.deleteEdges {s(a, b)}).Colorable (k - 1)) :
    Erdos917.IsKCritical (graphTransport G e) k := by
  apply isKCritical_of_colorable _ k hk
  · intro hc
    apply hnot
    exact colorable_of_hom
      { toFun := e
        map_rel' := fun h => by
          change G.Adj (e.symm (e _)) (e.symm (e _))
          simpa using h } hc
  · exact colorable_of_hom
      { toFun := e.symm
        map_rel' := fun h => h } hcol
  · intro w
    obtain ⟨u, hu⟩ := hnoiso (e.symm w)
    exact ⟨e u, by
      change G.Adj (e.symm w) (e.symm (e u))
      simpa using hu⟩
  · intro a b hab
    obtain ⟨c⟩ := hedge (e.symm a) (e.symm b) hab
    refine ⟨Coloring.mk (fun w => c (e.symm w)) ?_⟩
    intro x y hxy
    have hx := (SimpleGraph.deleteEdges_adj.mp hxy).1
    have hne := (SimpleGraph.deleteEdges_adj.mp hxy).2
    have hne' : s(e.symm x, e.symm y) ≠ s(e.symm a, e.symm b) := by
      intro heq
      apply hne
      simp only [Set.mem_singleton_iff]
      have := congrArg (Sym2.map e) heq
      simpa [Sym2.map_mk] using this
    exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hx, by simpa using hne'⟩)

end General

section OddCycles

private lemma mod_add_sub_eq {p a b : ℕ} (ha : a < p) (hb : b < p) :
    (a + p - b) % p = if b ≤ a then a - b else a + p - b := by
  split_ifs with h
  · have : a + p - b = (a - b) + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private def cycleAdj (p : ℕ) (i j : Fin p) : Prop :=
  (i.val + 1) % p = j.val ∨ (j.val + 1) % p = i.val

private instance instDecidableRelCycleAdj (p : ℕ) : DecidableRel (cycleAdj p) :=
  fun i j => inferInstanceAs (Decidable ((i.val + 1) % p = j.val ∨ (j.val + 1) % p = i.val))

private lemma cycleAdj_symm {p : ℕ} {i j : Fin p} (h : cycleAdj p i j) : cycleAdj p j i :=
  h.symm

private lemma cycleAdj_irrefl {p : ℕ} (hp : 3 ≤ p) (i : Fin p) : ¬ cycleAdj p i i := by
  have hi : i.val < p := i.isLt
  intro h
  rcases h with h | h <;> {
    by_cases hlt : i.val + 1 < p
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have : i.val + 1 = p := by omega
      rw [this, Nat.mod_self] at h; omega
  }

private lemma cycle_not_two_colorable {p : ℕ} (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (c : Fin p → Fin 2) (hc : ∀ i j, cycleAdj p i j → c i ≠ c j) : False := by
  have hind : ∀ k : ℕ, (hk : k < p) →
      c ⟨k, hk⟩ = if k % 2 = 0 then c ⟨0, by omega⟩ else c ⟨0, by omega⟩ + 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk
      have hkp : k < p := by omega
      have hstep : cycleAdj p ⟨k, hkp⟩ ⟨k + 1, hk⟩ := Or.inl (by
        change (k + 1) % p = k + 1
        exact Nat.mod_eq_of_lt hk)
      have hne := hc ⟨k, hkp⟩ ⟨k + 1, hk⟩ hstep
      rw [ih hkp] at hne
      have h0 : (c ⟨0, by omega⟩).val = 0 ∨ (c ⟨0, by omega⟩).val = 1 := by omega
      have h1 : (c ⟨k + 1, hk⟩).val = 0 ∨ (c ⟨k + 1, hk⟩).val = 1 := by omega
      have h0' : c ⟨0, by omega⟩ = 0 ∨ c ⟨0, by omega⟩ = 1 := by
        rcases h0 with h0 | h0
        · left; exact Fin.ext h0
        · right; exact Fin.ext h0
      have h1' : c ⟨k + 1, hk⟩ = 0 ∨ c ⟨k + 1, hk⟩ = 1 := by
        rcases h1 with h1 | h1
        · left; exact Fin.ext h1
        · right; exact Fin.ext h1
      by_cases hk2 : k % 2 = 0
      · have hs2 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hk2, ↓reduceIte] at hne
        simp only [hs2, ↓reduceIte]
        rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;> simp_all
      · have hs2 : (k + 1) % 2 = 0 := by omega
        simp only [hk2, ↓reduceIte] at hne
        simp only [hs2, ↓reduceIte]
        rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;> simp_all
  have hlast := hind (p - 1) (by omega)
  have heven : (p - 1) % 2 = 0 := by omega
  simp only [heven, ↓reduceIte] at hlast
  have hwrap : cycleAdj p ⟨p - 1, by omega⟩ ⟨0, by omega⟩ := Or.inl (by
    change (p - 1 + 1) % p = 0
    rw [show p - 1 + 1 = p by omega, Nat.mod_self])
  exact hc ⟨p - 1, by omega⟩ ⟨0, by omega⟩ hwrap hlast

private def cycle3Color (p : ℕ) (i : Fin p) : Fin 3 :=
  if i.val = p - 1 then 2 else if i.val % 2 = 0 then 0 else 1

private lemma cycle3Color_valid {p : ℕ} (hp : 3 ≤ p) {i j : Fin p} (h : cycleAdj p i j) :
    cycle3Color p i ≠ cycle3Color p j := by
  have step : ∀ a b : Fin p, (a.val + 1) % p = b.val → cycle3Color p a ≠ cycle3Color p b := by
    intro a b hab
    unfold cycle3Color
    by_cases ha : a.val = p - 1
    · have hb : b.val = 0 := by
        rw [ha, show p - 1 + 1 = p by omega, Nat.mod_self] at hab
        exact hab.symm
      have hp1 : 0 ≠ p - 1 := by omega
      simp only [ha, hb, hp1, ↓reduceIte]
      decide
    · have hbval : b.val = a.val + 1 := by
        have : (a.val + 1) % p = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [this] at hab
        exact hab.symm
      by_cases hb : b.val = p - 1
      · simp only [ha, hb, ↓reduceIte]
        split_ifs <;> decide
      · simp only [ha, hb, ↓reduceIte]
        have hpar : a.val % 2 ≠ b.val % 2 := by omega
        split_ifs <;> first | decide | omega
  rcases h with h | h
  · exact step i j h
  · exact (step j i h).symm

private def path2Color (p : ℕ) (b i : Fin p) : Fin 2 :=
  ⟨((i.val + p - b.val) % p) % 2, Nat.mod_lt _ (by omega)⟩

private lemma mod_succ_dist {p : ℕ} (hp : 3 ≤ p) (b u v : Fin p)
    (huv : (u.val + 1) % p = v.val) (hvb : v ≠ b) :
    (v.val + p - b.val) % p = (u.val + p - b.val) % p + 1 := by
  have hu : u.val < p := u.isLt
  have hv : v.val < p := v.isLt
  have hb : b.val < p := b.isLt
  have hne : v.val ≠ b.val := fun he => hvb (Fin.ext he)
  have hvv : v.val = if u.val + 1 < p then u.val + 1 else 0 := by
    split_ifs with h1
    · rw [Nat.mod_eq_of_lt h1] at huv
      exact huv.symm
    · have : u.val + 1 = p := by omega
      rw [this, Nat.mod_self] at huv
      exact huv.symm
  rw [mod_add_sub_eq hv hb, mod_add_sub_eq hu hb]
  split_ifs at hvv ⊢ <;> omega

private lemma path2Color_valid_of_ne_target {p : ℕ} (hp : 3 ≤ p) (b : Fin p)
    {i j : Fin p} (h : cycleAdj p i j)
    (hi : i ≠ b) (hj : j ≠ b) :
    path2Color p b i ≠ path2Color p b j := by
  have step : ∀ u v : Fin p, (u.val + 1) % p = v.val → v ≠ b →
      path2Color p b u ≠ path2Color p b v := by
    intro u v huv hvb
    have hdu := mod_succ_dist hp b u v huv hvb
    unfold path2Color
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    rw [hdu] at this
    omega
  rcases h with h | h
  · exact step i j h hj
  · exact (step j i h hi).symm

private lemma path2Color_valid_delete_edge {p : ℕ} (hp : 3 ≤ p) {a b : Fin p}
    (hab : (a.val + 1) % p = b.val)
    {i j : Fin p} (h : cycleAdj p i j) (hne : s(i, j) ≠ s(a, b)) :
    path2Color p b i ≠ path2Color p b j := by
  have step : ∀ u v : Fin p, (u.val + 1) % p = v.val → s(u, v) ≠ s(a, b) →
      path2Color p b u ≠ path2Color p b v := by
    intro u v huv hne'
    have hvb : v ≠ b := by
      intro hv
      subst hv
      have hu : u.val < p := u.isLt
      have ha : a.val < p := a.isLt
      have hua : u = a := by
        apply Fin.ext
        by_cases h1 : u.val + 1 < p
        · rw [Nat.mod_eq_of_lt h1] at huv
          by_cases h2 : a.val + 1 < p
          · rw [Nat.mod_eq_of_lt h2] at hab; omega
          · have : a.val + 1 = p := by omega
            rw [this, Nat.mod_self] at hab; omega
        · have : u.val + 1 = p := by omega
          rw [this, Nat.mod_self] at huv
          by_cases h2 : a.val + 1 < p
          · rw [Nat.mod_eq_of_lt h2] at hab; omega
          · omega
      subst hua
      exact hne' rfl
    have hdu := mod_succ_dist hp b u v huv hvb
    unfold path2Color
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    rw [hdu] at this
    omega
  rcases h with h | h
  · exact step i j h hne
  · exact (step j i h (by rwa [Sym2.eq_swap])).symm

private lemma cycle_neighbors_card {p : ℕ} (hp : 3 ≤ p) (i : Fin p) :
    ((univ : Finset (Fin p)).filter (cycleAdj p i)).card = 2 := by
  let j1 : Fin p := ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩
  let j2 : Fin p := ⟨(i.val + p - 1) % p, Nat.mod_lt _ (by omega)⟩
  have hi : i.val < p := i.isLt
  have hne : j1 ≠ j2 := by
    intro h
    have hv : (i.val + 1) % p = (i.val + p - 1) % p := congrArg Fin.val h
    rw [mod_add_sub_eq (by omega) (by omega)] at hv
    by_cases h1 : i.val + 1 < p
    · rw [Nat.mod_eq_of_lt h1] at hv
      split_ifs at hv <;> omega
    · have : i.val + 1 = p := by omega
      rw [this, Nat.mod_self] at hv
      split_ifs at hv <;> omega
  have heq : (univ : Finset (Fin p)).filter (cycleAdj p i) = {j1, j2} := by
    ext x
    have hxlt : x.val < p := x.isLt
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, cycleAdj]
    constructor
    · intro hx
      rcases hx with hx | hx
      · left; exact Fin.ext hx.symm
      · right
        apply Fin.ext
        change x.val = (i.val + p - 1) % p
        rw [mod_add_sub_eq (by omega) (by omega)]
        by_cases h1 : x.val + 1 < p
        · rw [Nat.mod_eq_of_lt h1] at hx
          split_ifs <;> omega
        · have : x.val + 1 = p := by omega
          rw [this, Nat.mod_self] at hx
          split_ifs <;> omega
    · rintro (rfl | rfl)
      · left; rfl
      · right
        change ((i.val + p - 1) % p + 1) % p = i.val
        rw [mod_add_sub_eq (by omega) (by omega)]
        split_ifs with h1
        · have : i.val - 1 + 1 = i.val := by omega
          rw [this, Nat.mod_eq_of_lt hi]
        · have hi0 : i.val = 0 := by omega
          have : i.val + p - 1 + 1 = p := by omega
          rw [this, Nat.mod_self, hi0]
  rw [heq, card_pair hne]

end OddCycles

section DiracJoin

private def diracAdj (p q : ℕ) : Fin p ⊕ Fin q → Fin p ⊕ Fin q → Prop
  | Sum.inl i, Sum.inl j => cycleAdj p i j
  | Sum.inr i, Sum.inr j => cycleAdj q i j
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True

private def diracJoin (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) : SimpleGraph (Fin p ⊕ Fin q) where
  Adj := diracAdj p q
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact cycleAdj_symm h
    · exact trivial
    · exact trivial
    · exact cycleAdj_symm h⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl i => exact cycleAdj_irrefl hp i h
    | inr i => exact cycleAdj_irrefl hq i h⟩

private instance instDecidableRelDiracJoin (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    DecidableRel (diracJoin p q hp hq).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [diracJoin, diracAdj] <;> infer_instance

private lemma diracJoin_not_five_colorable {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) :
    ¬ (diracJoin p q hp hq).Colorable 5 := by
  intro ⟨c⟩
  let L : Finset (Fin 5) := univ.image (fun i : Fin p => c (Sum.inl i))
  let R : Finset (Fin 5) := univ.image (fun j : Fin q => c (Sum.inr j))
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro col hL hR
    obtain ⟨i, -, hi⟩ := mem_image.mp hL
    obtain ⟨j, -, hj⟩ := mem_image.mp hR
    exact c.valid (show (diracJoin p q hp hq).Adj (Sum.inl i) (Sum.inr j) from trivial)
      (hi.trans hj.symm)
  have hcardL : 3 ≤ L.card := by
    by_contra hlt
    push Not at hlt
    have hsub : Fintype.card L ≤ Fintype.card (Fin 2) := by
      simp only [Fintype.card_coe, Fintype.card_fin]
      omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hsub
    apply cycle_not_two_colorable hp hp_odd
      (fun i => f ⟨c (Sum.inl i), mem_image_of_mem _ (mem_univ i)⟩)
    intro i j hij heq
    have h := f.injective heq
    exact c.valid (show (diracJoin p q hp hq).Adj (Sum.inl i) (Sum.inl j) from hij)
      (congrArg Subtype.val h)
  have hcardR : 3 ≤ R.card := by
    by_contra hlt
    push Not at hlt
    have hsub : Fintype.card R ≤ Fintype.card (Fin 2) := by
      simp only [Fintype.card_coe, Fintype.card_fin]
      omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hsub
    apply cycle_not_two_colorable hq hq_odd
      (fun j => f ⟨c (Sum.inr j), mem_image_of_mem _ (mem_univ j)⟩)
    intro i j hij heq
    have h := f.injective heq
    exact c.valid (show (diracJoin p q hp hq).Adj (Sum.inr i) (Sum.inr j) from hij)
      (congrArg Subtype.val h)
  have hunion : (L ∪ R).card ≤ 5 := by
    simpa using card_le_univ (L ∪ R)
  rw [card_union_of_disjoint hdisj] at hunion
  omega

private lemma diracJoin_six_colorable {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (diracJoin p q hp hq).Colorable 6 := by
  let f : Fin p ⊕ Fin q → Fin 6
    | Sum.inl i => ⟨(cycle3Color p i).val, by omega⟩
    | Sum.inr j => ⟨(cycle3Color q j).val + 3, by omega⟩
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      intro heq
      have h : cycleAdj p i j := hxy
      have := congrArg Fin.val heq
      dsimp [f] at this
      exact cycle3Color_valid hp h (Fin.ext this)
    | inr j =>
      intro heq
      have := congrArg Fin.val heq
      dsimp [f] at this
      omega
  | inr i =>
    cases y with
    | inl j =>
      intro heq
      have := congrArg Fin.val heq
      dsimp [f] at this
      omega
    | inr j =>
      intro heq
      have h : cycleAdj q i j := hxy
      have := congrArg Fin.val heq
      dsimp [f] at this
      exact cycle3Color_valid hq h (Fin.ext (by omega))

private lemma diracJoin_no_isolated {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    ∀ v : Fin p ⊕ Fin q, ∃ u : Fin p ⊕ Fin q, (diracJoin p q hp hq).Adj v u := by
  intro v
  cases v with
  | inl _ => exact ⟨Sum.inr ⟨0, by omega⟩, trivial⟩
  | inr _ => exact ⟨Sum.inl ⟨0, by omega⟩, trivial⟩

private lemma diracJoin_del_left_colorable {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    {i j : Fin p} (hij : cycleAdj p i j) :
    ((diracJoin p q hp hq).deleteEdges {s(Sum.inl i, Sum.inl j)}).Colorable 5 := by
  have ⟨a, b, hab, hsym⟩ : ∃ a b : Fin p, (a.val + 1) % p = b.val ∧ s(a, b) = s(i, j) := by
    rcases hij with h | h
    · exact ⟨i, j, h, rfl⟩
    · exact ⟨j, i, h, Sym2.eq_swap⟩
  let f : Fin p ⊕ Fin q → Fin 5
    | Sum.inl u => ⟨(path2Color p b u).val, by omega⟩
    | Sum.inr v => ⟨(cycle3Color q v).val + 2, by omega⟩
  refine ⟨Coloring.mk f ?_⟩
  intro u v huv
  have ⟨hadj, hne⟩ := SimpleGraph.deleteEdges_adj.mp huv
  cases u with
  | inl u' =>
    cases v with
    | inl v' =>
      have h' : cycleAdj p u' v' := hadj
      have hne_ab : s(u', v') ≠ s(a, b) := by
        intro heq
        apply hne
        simp only [Set.mem_singleton_iff]
        have h1 : s((Sum.inl u' : Fin p ⊕ Fin q), Sum.inl v') =
            s((Sum.inl a : Fin p ⊕ Fin q), Sum.inl b) := by
          have := congrArg (Sym2.map (Sum.inl : Fin p → Fin p ⊕ Fin q)) heq
          simpa [Sym2.map_mk] using this
        have h2 : s((Sum.inl a : Fin p ⊕ Fin q), Sum.inl b) =
            s((Sum.inl i : Fin p ⊕ Fin q), Sum.inl j) := by
          have := congrArg (Sym2.map (Sum.inl : Fin p → Fin p ⊕ Fin q)) hsym
          simpa [Sym2.map_mk] using this
        exact h1.trans h2
      intro heq
      have := congrArg Fin.val heq
      dsimp [f] at this
      exact path2Color_valid_delete_edge hp hab h' hne_ab (Fin.ext this)
    | inr v' =>
      intro heq
      have := congrArg Fin.val heq
      dsimp [f] at this
      omega
  | inr u' =>
    cases v with
    | inl v' =>
      intro heq
      have := congrArg Fin.val heq
      dsimp [f] at this
      omega
    | inr v' =>
      intro heq
      have h' : cycleAdj q u' v' := hadj
      have := congrArg Fin.val heq
      dsimp [f] at this
      exact cycle3Color_valid hq h' (Fin.ext (by omega))

private lemma diracJoin_del_right_colorable {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    {i j : Fin q} (hij : cycleAdj q i j) :
    ((diracJoin p q hp hq).deleteEdges {s(Sum.inr i, Sum.inr j)}).Colorable 5 := by
  have ⟨a, b, hab, hsym⟩ : ∃ a b : Fin q, (a.val + 1) % q = b.val ∧ s(a, b) = s(i, j) := by
    rcases hij with h | h
    · exact ⟨i, j, h, rfl⟩
    · exact ⟨j, i, h, Sym2.eq_swap⟩
  let f : Fin p ⊕ Fin q → Fin 5
    | Sum.inl u => ⟨(cycle3Color p u).val, by omega⟩
    | Sum.inr v => ⟨(path2Color q b v).val + 3, by omega⟩
  refine ⟨Coloring.mk f ?_⟩
  intro u v huv
  have ⟨hadj, hne⟩ := SimpleGraph.deleteEdges_adj.mp huv
  cases u with
  | inl u' =>
    cases v with
    | inl v' =>
      intro heq
      have h' : cycleAdj p u' v' := hadj
      have := congrArg Fin.val heq
      dsimp [f] at this
      exact cycle3Color_valid hp h' (Fin.ext this)
    | inr v' =>
      intro heq
      have := congrArg Fin.val heq
      dsimp [f] at this
      omega
  | inr u' =>
    cases v with
    | inl v' =>
      intro heq
      have := congrArg Fin.val heq
      dsimp [f] at this
      omega
    | inr v' =>
      have h' : cycleAdj q u' v' := hadj
      have hne_ab : s(u', v') ≠ s(a, b) := by
        intro heq
        apply hne
        simp only [Set.mem_singleton_iff]
        have h1 : s((Sum.inr u' : Fin p ⊕ Fin q), Sum.inr v') =
            s((Sum.inr a : Fin p ⊕ Fin q), Sum.inr b) := by
          have := congrArg (Sym2.map (Sum.inr : Fin q → Fin p ⊕ Fin q)) heq
          simpa [Sym2.map_mk] using this
        have h2 : s((Sum.inr a : Fin p ⊕ Fin q), Sum.inr b) =
            s((Sum.inr i : Fin p ⊕ Fin q), Sum.inr j) := by
          have := congrArg (Sym2.map (Sum.inr : Fin q → Fin p ⊕ Fin q)) hsym
          simpa [Sym2.map_mk] using this
        exact h1.trans h2
      intro heq
      have := congrArg Fin.val heq
      dsimp [f] at this
      exact path2Color_valid_delete_edge hq hab h' hne_ab (Fin.ext (by omega))

private lemma diracJoin_del_cross_colorable {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (i : Fin p) (j : Fin q) :
    ((diracJoin p q hp hq).deleteEdges {s(Sum.inl i, Sum.inr j)}).Colorable 5 := by
  let f : Fin p ⊕ Fin q → Fin 5
    | Sum.inl u => if u = i then 0 else ⟨(path2Color p i u).val + 1, by omega⟩
    | Sum.inr v => if v = j then 0 else ⟨(path2Color q j v).val + 3, by omega⟩
  refine ⟨Coloring.mk f ?_⟩
  intro u v huv
  have ⟨hadj, hne⟩ := SimpleGraph.deleteEdges_adj.mp huv
  cases u with
  | inl u' =>
    cases v with
    | inl v' =>
      have h' : cycleAdj p u' v' := hadj
      by_cases hu : u' = i <;> by_cases hv : v' = i
      · subst hu hv; exact (cycleAdj_irrefl hp _ h').elim
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        change 0 = (path2Color p i v').val + 1 at this
        omega
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        change (path2Color p i u').val + 1 = 0 at this
        omega
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        exact path2Color_valid_of_ne_target hp i h' hu hv (Fin.ext (by omega))
    | inr v' =>
      by_cases hu : u' = i <;> by_cases hv : v' = j
      · subst hu hv; exact (hne (by simp)).elim
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        change 0 = (path2Color q j v').val + 3 at this
        omega
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        change (path2Color p i u').val + 1 = 0 at this
        omega
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        omega
  | inr u' =>
    cases v with
    | inl v' =>
      by_cases hu : u' = j <;> by_cases hv : v' = i
      · subst hu hv; exact (hne (by simp [Sym2.eq_swap])).elim
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        change 0 = (path2Color p i v').val + 1 at this
        omega
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        change (path2Color q j u').val + 3 = 0 at this
        omega
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        omega
    | inr v' =>
      have h' : cycleAdj q u' v' := hadj
      by_cases hu : u' = j <;> by_cases hv : v' = j
      · subst hu hv; exact (cycleAdj_irrefl hq _ h').elim
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        change 0 = (path2Color q j v').val + 3 at this
        omega
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        change (path2Color q j u').val + 3 = 0 at this
        omega
      · intro heq
        have := congrArg Fin.val heq
        simp only [f, hu, hv, ↓reduceIte] at this
        exact path2Color_valid_of_ne_target hq j h' hu hv (Fin.ext (by omega))

private lemma diracJoin_edge_critical {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    ∀ x y : Fin p ⊕ Fin q, (diracJoin p q hp hq).Adj x y →
      ((diracJoin p q hp hq).deleteEdges {s(x, y)}).Colorable 5 := by
  intro x y hxy
  cases x with
  | inl i =>
    cases y with
    | inl j => exact diracJoin_del_left_colorable hp hq hxy
    | inr j => exact diracJoin_del_cross_colorable hp hq i j
  | inr i =>
    cases y with
    | inl j =>
      rw [Sym2.eq_swap]
      exact diracJoin_del_cross_colorable hp hq j i
    | inr j => exact diracJoin_del_right_colorable hp hq hxy

private lemma diracJoin_edge_ncard {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (diracJoin p q hp hq).edgeSet.ncard = p * q + p + q := by
  let G := diracJoin p q hp hq
  have hdeg_l : ∀ i : Fin p, G.degree (Sum.inl i) = 2 + q := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inl i) =
        ((univ : Finset (Fin p)).filter (cycleAdj p i)).map Function.Embedding.inl ∪
        (univ : Finset (Fin q)).map Function.Embedding.inr := by
      ext x
      cases x with
      | inl j =>
        simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_map, mem_filter, mem_univ,
          true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.inl.injEq,
          reduceCtorEq, exists_false, or_false, exists_eq_right]
        rfl
      | inr j =>
        simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_map, mem_filter, mem_univ,
          true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply, reduceCtorEq,
          and_false, exists_false, false_or, Sum.inr.injEq, exists_eq]
        exact Iff.rfl
    rw [hset, card_union_of_disjoint]
    · rw [card_map, card_map, cycle_neighbors_card hp i, card_fin]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx1 hx2
      obtain ⟨_, -, rfl⟩ := hx1
      obtain ⟨_, -, h⟩ := hx2
      cases h
  have hdeg_r : ∀ j : Fin q, G.degree (Sum.inr j) = 2 + p := by
    intro j
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inr j) =
        (univ : Finset (Fin p)).map Function.Embedding.inl ∪
        ((univ : Finset (Fin q)).filter (cycleAdj q j)).map Function.Embedding.inr := by
      ext x
      cases x with
      | inl i =>
        simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_map, mem_filter, mem_univ,
          true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.inl.injEq,
          reduceCtorEq, and_false, exists_false, or_false, exists_eq]
        exact Iff.rfl
      | inr i =>
        simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_map, mem_filter, mem_univ,
          true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply, reduceCtorEq,
          exists_false, false_or, Sum.inr.injEq, exists_eq_right]
        rfl
    rw [hset, card_union_of_disjoint]
    · rw [card_map, card_map, cycle_neighbors_card hq j, card_fin]; omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx1 hx2
      obtain ⟨_, -, rfl⟩ := hx1
      obtain ⟨_, -, h⟩ := hx2
      cases h
  have hsum : ∑ v : Fin p ⊕ Fin q, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [hdeg_l, hdeg_r, sum_const, card_fin, smul_eq_mul] at hsum
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [hncard]
  linarith

end DiracJoin

section HajosSum

private def hajosAdj {V : Type*} (H : SimpleGraph V) (u v : V) :
    V ⊕ Fin 5 → V ⊕ Fin 5 → Prop
  | Sum.inl a, Sum.inl b => H.Adj a b ∧ s(a, b) ≠ s(u, v)
  | Sum.inr i, Sum.inr j => i ≠ j
  | Sum.inl a, Sum.inr i => (a = u ∧ i ≠ 0) ∨ (a = v ∧ i = 0)
  | Sum.inr i, Sum.inl a => (a = u ∧ i ≠ 0) ∨ (a = v ∧ i = 0)

private def hajosGraph {V : Type*} (H : SimpleGraph V) (u v : V) :
    SimpleGraph (V ⊕ Fin 5) where
  Adj := hajosAdj H u v
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl a => exact H.loopless.irrefl a h.1
    | inr i => exact h rfl⟩

private lemma hajos_not_five_colorable {V : Type*} {H : SimpleGraph V} {u v : V}
    (huv : H.Adj u v) (hnot : ¬ H.Colorable 5) :
    ¬ (hajosGraph H u v).Colorable 5 := by
  intro ⟨c⟩
  let S : Finset (Fin 5) :=
    (univ : Finset (Fin 4)).image (fun k : Fin 4 => c (Sum.inr k.succ))
  have hinj : Function.Injective (fun k : Fin 4 => c (Sum.inr k.succ)) := by
    intro k1 k2 heq
    by_contra hne
    have hne' : k1.succ ≠ k2.succ := fun h => hne (Fin.succ_injective _ h)
    exact c.valid (show (hajosGraph H u v).Adj (Sum.inr k1.succ) (Sum.inr k2.succ) from hne') heq
  have hScard : S.card = 4 := by
    rw [card_image_of_injective _ hinj, card_fin]
  have hu_not_S : c (Sum.inl u) ∉ S := by
    intro hmem
    obtain ⟨k, -, hk⟩ := mem_image.mp hmem
    have hadj : (hajosGraph H u v).Adj (Sum.inl u) (Sum.inr k.succ) :=
      Or.inl ⟨rfl, Fin.succ_ne_zero k⟩
    exact c.valid hadj hk.symm
  have h0_not_S : c (Sum.inr 0) ∉ S := by
    intro hmem
    obtain ⟨k, -, hk⟩ := mem_image.mp hmem
    have hadj : (hajosGraph H u v).Adj (Sum.inr 0) (Sum.inr k.succ) :=
      (Fin.succ_ne_zero k).symm
    exact c.valid hadj hk.symm
  have hcu_eq_c0 : c (Sum.inl u) = c (Sum.inr 0) := by
    by_contra hne
    have hsub : insert (c (Sum.inl u)) (insert (c (Sum.inr 0)) S) ⊆ (univ : Finset (Fin 5)) :=
      subset_univ _
    have hc1 := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne, hu_not_S]),
        card_insert_of_notMem h0_not_S, hScard, card_fin] at hc1
    omega
  have hcuv : c (Sum.inl u) ≠ c (Sum.inl v) := by
    rw [hcu_eq_c0]
    have hadj : (hajosGraph H u v).Adj (Sum.inl v) (Sum.inr 0) := Or.inr ⟨rfl, rfl⟩
    exact (c.valid hadj).symm
  apply hnot
  refine ⟨Coloring.mk (fun a => c (Sum.inl a)) ?_⟩
  intro a b hab
  by_cases he : s(a, b) = s(u, v)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcuv
    · exact hcuv.symm
  · exact c.valid (show (hajosGraph H u v).Adj (Sum.inl a) (Sum.inl b) from ⟨hab, he⟩)

private lemma hajos_eq_of_del_uv {V : Type*} {H : SimpleGraph V} {u v : V}
    (huv : H.Adj u v) (hnot : ¬ H.Colorable 5)
    (c : (H.deleteEdges {s(u, v)}).Coloring (Fin 5)) : c u = c v := by
  by_contra hne
  apply hnot
  refine ⟨Coloring.mk c ?_⟩
  intro a b hab
  by_cases he : s(a, b) = s(u, v)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact fun h => hne h.symm
  · exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using he⟩)

private lemma hajos_ne_of_del_other {V : Type*} {H : SimpleGraph V} {u v a b : V}
    (huv : H.Adj u v) (hne_e : s(a, b) ≠ s(u, v))
    (c : (H.deleteEdges {s(a, b)}).Coloring (Fin 5)) : c u ≠ c v := by
  exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨huv, by simpa using hne_e.symm⟩)

private lemma hajos_six_colorable {V : Type*} {H : SimpleGraph V} {u v : V}
    (hdel_uv : (H.deleteEdges {s(u, v)}).Colorable 5) :
    (hajosGraph H u v).Colorable 6 := by
  obtain ⟨c⟩ := hdel_uv
  let f : V ⊕ Fin 5 → Fin 6
    | Sum.inl a => (c a).castSucc
    | Sum.inr i =>
      if h : i = 0 then Fin.last 5
      else ((c u).succAbove (i.pred h)).castSucc
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have h' : H.Adj a b ∧ s(a, b) ≠ s(u, v) := hxy
      intro heq
      have hce : c a = c b := Fin.castSucc_injective 5 heq
      exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨h'.1, by simpa using h'.2⟩) hce
    | inr i =>
      have h' : (a = u ∧ i ≠ 0) ∨ (a = v ∧ i = 0) := hxy
      rcases h' with ⟨ha, hi⟩ | ⟨ha, hi⟩
      · simp only [f, ha, hi, ↓reduceDIte]
        intro heq
        exact Fin.succAbove_ne (c u) (i.pred hi) (Fin.castSucc_injective 5 heq).symm
      · simp only [f, ha, hi, ↓reduceDIte]
        exact (Fin.castSucc_lt_last (c v)).ne
  | inr i =>
    cases y with
    | inl a =>
      have h' : (a = u ∧ i ≠ 0) ∨ (a = v ∧ i = 0) := hxy
      rcases h' with ⟨ha, hi⟩ | ⟨ha, hi⟩
      · simp only [f, ha, hi, ↓reduceDIte]
        intro heq
        exact Fin.succAbove_ne (c u) (i.pred hi) (Fin.castSucc_injective 5 heq)
      · simp only [f, ha, hi, ↓reduceDIte]
        exact (Fin.castSucc_lt_last (c v)).ne.symm
    | inr j =>
      have h' : i ≠ j := hxy
      by_cases hi : i = 0
      · have hj : j ≠ 0 := by intro hj; exact h' (hi.trans hj.symm)
        simp only [f, hi, hj, ↓reduceDIte]
        exact (Fin.castSucc_lt_last _).ne.symm
      · by_cases hj : j = 0
        · simp only [f, hi, hj, ↓reduceDIte]
          exact (Fin.castSucc_lt_last _).ne
        · simp only [f, hi, hj, ↓reduceDIte]
          intro heq
          have hpred := Fin.succAbove_right_injective (Fin.castSucc_injective 5 heq)
          have : i = j := by
            rw [← Fin.succ_pred i hi, ← Fin.succ_pred j hj, hpred]
          exact h' this

private lemma hajos_no_isolated {V : Type*} {H : SimpleGraph V} {u v : V}
    (huv : H.Adj u v) (hnoiso : ∀ a : V, ∃ b : V, H.Adj a b) :
    ∀ x : V ⊕ Fin 5, ∃ y : V ⊕ Fin 5, (hajosGraph H u v).Adj x y := by
  intro x
  cases x with
  | inl a =>
    by_cases ha : a = u
    · exact ⟨Sum.inr 1, show (a = u ∧ (1 : Fin 5) ≠ 0) ∨ (a = v ∧ (1 : Fin 5) = 0) from
        Or.inl ⟨ha, by decide⟩⟩
    · by_cases hb : a = v
      · exact ⟨Sum.inr 0, show (a = u ∧ (0 : Fin 5) ≠ 0) ∨ (a = v ∧ (0 : Fin 5) = 0) from
          Or.inr ⟨hb, rfl⟩⟩
      · obtain ⟨b, hab⟩ := hnoiso a
        refine ⟨Sum.inl b, show H.Adj a b ∧ s(a, b) ≠ s(u, v) from ⟨hab, ?_⟩⟩
        intro he
        have ham : a ∈ s(u, v) := he ▸ Sym2.mem_mk_left a b
        rcases Sym2.mem_iff.mp ham with rfl | rfl
        · exact ha rfl
        · exact hb rfl
  | inr i =>
    by_cases hi : i = 0
    · subst hi
      exact ⟨Sum.inl v, show (v = u ∧ (0 : Fin 5) ≠ 0) ∨ (v = v ∧ (0 : Fin 5) = 0) from
        Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨Sum.inl u, show (u = u ∧ i ≠ 0) ∨ (u = v ∧ i = 0) from Or.inl ⟨rfl, hi⟩⟩

private lemma hajos_color_from_palette {V : Type*} {H : SimpleGraph V} {u v : V}
    (c : V → Fin 5)
    (e : Sym2 (V ⊕ Fin 5))
    (hcH : ∀ a b, H.Adj a b → s(a, b) ≠ s(u, v) → s(Sum.inl a, Sum.inl b) ≠ e → c a ≠ c b)
    (g : Fin 5 → Fin 5)
    (h0v : s(Sum.inl v, Sum.inr 0) ≠ e → c v ≠ g 0)
    (hiu : ∀ i : Fin 5, i ≠ 0 → s(Sum.inl u, Sum.inr i) ≠ e → c u ≠ g i)
    (hij : ∀ i j : Fin 5, i ≠ j → s(Sum.inr i, Sum.inr j) ≠ e → g i ≠ g j) :
    ((hajosGraph H u v).deleteEdges {e}).Colorable 5 := by
  let f : V ⊕ Fin 5 → Fin 5
    | Sum.inl a => c a
    | Sum.inr i => g i
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  have ⟨hadj, hne⟩ := SimpleGraph.deleteEdges_adj.mp hxy
  have hne' : s(x, y) ≠ e := by simpa using hne
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have h' : H.Adj a b ∧ s(a, b) ≠ s(u, v) := hadj
      exact hcH a b h'.1 h'.2 hne'
    | inr i =>
      have h' : (a = u ∧ i ≠ 0) ∨ (a = v ∧ i = 0) := hadj
      rcases h' with ⟨rfl, hi⟩ | ⟨rfl, rfl⟩
      · exact hiu i hi hne'
      · exact h0v hne'
  | inr i =>
    cases y with
    | inl a =>
      have h' : (a = u ∧ i ≠ 0) ∨ (a = v ∧ i = 0) := hadj
      rcases h' with ⟨rfl, hi⟩ | ⟨rfl, rfl⟩
      · exact (hiu i hi (by rwa [Sym2.eq_swap])).symm
      · exact (h0v (by rwa [Sym2.eq_swap])).symm
    | inr j =>
      have h' : i ≠ j := hadj
      exact hij i j h' hne'

private lemma hajos_edge_critical {V : Type*} {H : SimpleGraph V} {u v : V}
    (huv : H.Adj u v) (hnot : ¬ H.Colorable 5)
    (hedge : ∀ a b : V, H.Adj a b → (H.deleteEdges {s(a, b)}).Colorable 5) :
    ∀ x y : V ⊕ Fin 5, (hajosGraph H u v).Adj x y →
      ((hajosGraph H u v).deleteEdges {s(x, y)}).Colorable 5 := by
  have del_u_inr (i : Fin 5) (hi : i ≠ 0) :
      ((hajosGraph H u v).deleteEdges {s(Sum.inl u, Sum.inr i)}).Colorable 5 := by
    obtain ⟨c⟩ := hedge u v huv
    have hc_eq : c u = c v := hajos_eq_of_del_uv huv hnot c
    let k : Fin 4 := i.pred hi
    have hks : k.succ = i := Fin.succ_pred i hi
    let g : Fin 5 → Fin 5 := fun j =>
      if hj : j = 0 then (c u).succAbove k
      else if j.pred hj = k then c u
      else (c u).succAbove (j.pred hj)
    apply hajos_color_from_palette c s(Sum.inl u, Sum.inr i)
      (fun a b hab hne _ => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using hne⟩))
      g
    · intro _
      simp only [g, ↓reduceDIte]
      rw [← hc_eq]
      exact (Fin.succAbove_ne (c u) k).symm
    · intro j hj hne
      simp only [g, hj, ↓reduceDIte]
      by_cases hjk : j.pred hj = k
      · exfalso
        apply hne
        have : j = i := by rw [← Fin.succ_pred j hj, hjk, hks]
        rw [this]
      · simp only [hjk, ↓reduceIte]
        exact (Fin.succAbove_ne (c u) (j.pred hj)).symm
    · intro j1 j2 hne _
      by_cases h1 : j1 = 0
      · have h2 : j2 ≠ 0 := fun h => hne (h1.trans h.symm)
        simp only [g, h1, h2, ↓reduceDIte]
        by_cases h2k : j2.pred h2 = k
        · simp only [h2k, ↓reduceIte]
          exact Fin.succAbove_ne (c u) k
        · simp only [h2k, ↓reduceIte]
          intro heq
          exact h2k (Fin.succAbove_right_injective heq).symm
      · by_cases h2 : j2 = 0
        · simp only [g, h1, h2, ↓reduceDIte]
          by_cases h1k : j1.pred h1 = k
          · simp only [h1k, ↓reduceIte]
            exact (Fin.succAbove_ne (c u) k).symm
          · simp only [h1k, ↓reduceIte]
            intro heq
            exact h1k (Fin.succAbove_right_injective heq)
        · simp only [g, h1, h2, ↓reduceDIte]
          have hpn : j1.pred h1 ≠ j2.pred h2 := by
            intro hp
            exact hne (by rw [← Fin.succ_pred j1 h1, ← Fin.succ_pred j2 h2, hp])
          by_cases h1k : j1.pred h1 = k
          · have h2k : j2.pred h2 ≠ k := fun h => hpn (h1k.trans h.symm)
            simp only [h1k, h2k, ↓reduceIte]
            exact (Fin.succAbove_ne (c u) (j2.pred h2)).symm
          · by_cases h2k : j2.pred h2 = k
            · simp only [h1k, h2k, ↓reduceIte]
              exact Fin.succAbove_ne (c u) (j1.pred h1)
            · simp only [h1k, h2k, ↓reduceIte]
              intro heq
              exact hpn (Fin.succAbove_right_injective heq)
  have del_0_inr (i : Fin 5) (hi : i ≠ 0) :
      ((hajosGraph H u v).deleteEdges {s(Sum.inr 0, Sum.inr i)}).Colorable 5 := by
    obtain ⟨c⟩ := hedge u v huv
    have hc_eq : c u = c v := hajos_eq_of_del_uv huv hnot c
    let k : Fin 4 := i.pred hi
    have hks : k.succ = i := Fin.succ_pred i hi
    let g : Fin 5 → Fin 5 := fun j =>
      if hj : j = 0 then (c u).succAbove k
      else (c u).succAbove (j.pred hj)
    apply hajos_color_from_palette c s(Sum.inr 0, Sum.inr i)
      (fun a b hab hne _ => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using hne⟩))
      g
    · intro _
      simp only [g, ↓reduceDIte]
      rw [← hc_eq]
      exact (Fin.succAbove_ne (c u) k).symm
    · intro j hj _
      simp only [g, hj, ↓reduceDIte]
      exact (Fin.succAbove_ne (c u) (j.pred hj)).symm
    · intro j1 j2 hne hne_e
      by_cases h1 : j1 = 0
      · have h2 : j2 ≠ 0 := fun h => hne (h1.trans h.symm)
        have h2i : j2 ≠ i := by
          intro h; apply hne_e; rw [h1, h]
        simp only [g, h1, h2, ↓reduceDIte]
        intro heq
        have hpk := Fin.succAbove_right_injective heq
        exact h2i (by rw [← Fin.succ_pred j2 h2, ← hpk, hks])
      · by_cases h2 : j2 = 0
        · have h1i : j1 ≠ i := by
            intro h; apply hne_e; rw [h, h2, Sym2.eq_swap]
          simp only [g, h1, h2, ↓reduceDIte]
          intro heq
          have hpk := Fin.succAbove_right_injective heq
          exact h1i (by rw [← Fin.succ_pred j1 h1, hpk, hks])
        · simp only [g, h1, h2, ↓reduceDIte]
          intro heq
          have hp := Fin.succAbove_right_injective heq
          exact hne (by rw [← Fin.succ_pred j1 h1, ← Fin.succ_pred j2 h2, hp])
  have del_inr_inr (i j : Fin 5) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
      ((hajosGraph H u v).deleteEdges {s(Sum.inr i, Sum.inr j)}).Colorable 5 := by
    obtain ⟨c⟩ := hedge u v huv
    have hc_eq : c u = c v := hajos_eq_of_del_uv huv hnot c
    let k1 : Fin 4 := i.pred hi
    let k2 : Fin 4 := j.pred hj
    have hk1 : k1.succ = i := Fin.succ_pred i hi
    have hk2 : k2.succ = j := Fin.succ_pred j hj
    have hk_ne : k1 ≠ k2 := fun h => hij (by rw [← hk1, ← hk2, h])
    let g : Fin 5 → Fin 5 := fun l =>
      if hl : l = 0 then (c u).succAbove k1
      else if l.pred hl = k1 then (c u).succAbove k2
      else (c u).succAbove (l.pred hl)
    apply hajos_color_from_palette c s(Sum.inr i, Sum.inr j)
      (fun a b hab hne _ => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using hne⟩))
      g
    · intro _
      simp only [g, ↓reduceDIte]
      rw [← hc_eq]
      exact (Fin.succAbove_ne (c u) k1).symm
    · intro l hl _
      simp only [g, hl, ↓reduceDIte]
      split_ifs
      · exact (Fin.succAbove_ne (c u) k2).symm
      · exact (Fin.succAbove_ne (c u) (l.pred hl)).symm
    · intro l1 l2 hne hne_e
      by_cases h1 : l1 = 0
      · have h2 : l2 ≠ 0 := fun h => hne (h1.trans h.symm)
        simp only [g, h1, h2, ↓reduceDIte]
        by_cases h2k : l2.pred h2 = k1
        · simp only [h2k, ↓reduceIte]
          intro heq
          exact hk_ne (Fin.succAbove_right_injective heq)
        · simp only [h2k, ↓reduceIte]
          intro heq
          exact h2k (Fin.succAbove_right_injective heq).symm
      · by_cases h2 : l2 = 0
        · simp only [g, h1, h2, ↓reduceDIte]
          by_cases h1k : l1.pred h1 = k1
          · simp only [h1k, ↓reduceIte]
            intro heq
            exact hk_ne (Fin.succAbove_right_injective heq).symm
          · simp only [h1k, ↓reduceIte]
            intro heq
            exact h1k (Fin.succAbove_right_injective heq)
        · simp only [g, h1, h2, ↓reduceDIte]
          have hpn : l1.pred h1 ≠ l2.pred h2 := fun hp =>
            hne (by rw [← Fin.succ_pred l1 h1, ← Fin.succ_pred l2 h2, hp])
          by_cases h1k : l1.pred h1 = k1
          · have h2k : l2.pred h2 ≠ k1 := fun h => hpn (h1k.trans h.symm)
            simp only [h1k, h2k, ↓reduceIte]
            intro heq
            have hp := Fin.succAbove_right_injective heq
            apply hne_e
            have hl1 : l1 = i := by rw [← Fin.succ_pred l1 h1, h1k, hk1]
            have hl2 : l2 = j := by rw [← Fin.succ_pred l2 h2, ← hp, hk2]
            rw [hl1, hl2]
          · by_cases h2k : l2.pred h2 = k1
            · simp only [h1k, h2k, ↓reduceIte]
              intro heq
              have hp := Fin.succAbove_right_injective heq
              apply hne_e
              have hl1 : l1 = j := by rw [← Fin.succ_pred l1 h1, hp, hk2]
              have hl2 : l2 = i := by rw [← Fin.succ_pred l2 h2, h2k, hk1]
              rw [hl1, hl2, Sym2.eq_swap]
            · simp only [h1k, h2k, ↓reduceIte]
              intro heq
              exact hpn (Fin.succAbove_right_injective heq)
  have del_v_0 :
      ((hajosGraph H u v).deleteEdges {s(Sum.inl v, Sum.inr 0)}).Colorable 5 := by
    obtain ⟨c⟩ := hedge u v huv
    let g : Fin 5 → Fin 5 := fun j =>
      if hj : j = 0 then c u else (c u).succAbove (j.pred hj)
    apply hajos_color_from_palette c s(Sum.inl v, Sum.inr 0)
      (fun a b hab hne _ => c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using hne⟩))
      g
    · intro h; exact (h rfl).elim
    · intro i hi _
      simp only [g, hi, ↓reduceDIte]
      exact (Fin.succAbove_ne (c u) (i.pred hi)).symm
    · intro i j hne _
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun h => hne (hi.trans h.symm)
        simp only [g, hi, hj, ↓reduceDIte]
        exact (Fin.succAbove_ne (c u) (j.pred hj)).symm
      · by_cases hj : j = 0
        · simp only [g, hi, hj, ↓reduceDIte]
          exact Fin.succAbove_ne (c u) (i.pred hi)
        · simp only [g, hi, hj, ↓reduceDIte]
          intro heq
          have hp := Fin.succAbove_right_injective heq
          exact hne (by rw [← Fin.succ_pred i hi, ← Fin.succ_pred j hj, hp])
  intro x y hxy
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have h' : H.Adj a b ∧ s(a, b) ≠ s(u, v) := hxy
      obtain ⟨c⟩ := hedge a b h'.1
      have hc_ne : c u ≠ c v := hajos_ne_of_del_other huv h'.2 c
      let g : Fin 5 → Fin 5 := fun j =>
        if hj : j = 0 then c u else (c u).succAbove (j.pred hj)
      apply hajos_color_from_palette c s(Sum.inl a, Sum.inl b)
        (fun a' b' hab' _ hne_e => by
          have hne_ab : s(a', b') ≠ s(a, b) := by
            intro heq
            apply hne_e
            have := congrArg (Sym2.map (Sum.inl : V → V ⊕ Fin 5)) heq
            simpa [Sym2.map_mk] using this
          exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hab', by simpa using hne_ab⟩))
        g
      · intro _; simp only [g, ↓reduceDIte]; exact hc_ne.symm
      · intro i hi _
        simp only [g, hi, ↓reduceDIte]
        exact (Fin.succAbove_ne (c u) (i.pred hi)).symm
      · intro i j hne _
        by_cases hi : i = 0
        · have hj : j ≠ 0 := fun h => hne (hi.trans h.symm)
          simp only [g, hi, hj, ↓reduceDIte]
          exact (Fin.succAbove_ne (c u) (j.pred hj)).symm
        · by_cases hj : j = 0
          · simp only [g, hi, hj, ↓reduceDIte]
            exact Fin.succAbove_ne (c u) (i.pred hi)
          · simp only [g, hi, hj, ↓reduceDIte]
            intro heq
            have hp := Fin.succAbove_right_injective heq
            exact hne (by rw [← Fin.succ_pred i hi, ← Fin.succ_pred j hj, hp])
    | inr i =>
      have h' : (a = u ∧ i ≠ 0) ∨ (a = v ∧ i = 0) := hxy
      rcases h' with ⟨rfl, hi⟩ | ⟨rfl, rfl⟩
      · exact del_u_inr i hi
      · exact del_v_0
  | inr i =>
    cases y with
    | inl a =>
      have h' : (a = u ∧ i ≠ 0) ∨ (a = v ∧ i = 0) := hxy
      rw [Sym2.eq_swap]
      rcases h' with ⟨rfl, hi⟩ | ⟨rfl, rfl⟩
      · exact del_u_inr i hi
      · exact del_v_0
    | inr j =>
      have h' : i ≠ j := hxy
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun h => h' (hi.trans h.symm)
        rw [hi]
        exact del_0_inr j hj
      · by_cases hj : j = 0
        · rw [hj, Sym2.eq_swap]
          exact del_0_inr i hi
        · exact del_inr_inr i j hi hj h'

private lemma hajos_edge_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : H.Adj u v) :
    (hajosGraph H u v).edgeSet.ncard = H.edgeSet.ncard + 14 := by
  classical
  let G := hajosGraph H u v
  have hdeg_u : G.degree (Sum.inl u) = H.degree u + 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inl u) =
        ((H.neighborFinset u).erase v).map Function.Embedding.inl ∪
        ((univ : Finset (Fin 5)).erase 0).map Function.Embedding.inr := by
      ext x
      cases x with
      | inl b =>
        simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_map, mem_erase,
          Function.Embedding.inl_apply, Function.Embedding.inr_apply, Sum.inl.injEq,
          reduceCtorEq, and_false, exists_false, or_false, exists_eq_right]
        change (H.Adj u b ∧ s(u, b) ≠ s(u, v)) ↔ (b ≠ v ∧ H.Adj u b)
        constructor
        · intro ⟨hab, hne⟩
          exact ⟨fun hbv => hne (by rw [hbv]), hab⟩
        · intro ⟨hbv, hab⟩
          refine ⟨hab, ?_⟩
          intro he
          rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨h, _⟩
          · exact hbv h
          · exact H.loopless.irrefl u (h ▸ huv)
      | inr i =>
        have hne_uv : u ≠ v := H.ne_of_adj huv
        simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_map, mem_erase, mem_univ,
          and_true, Function.Embedding.inl_apply, Function.Embedding.inr_apply, reduceCtorEq,
          and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right]
        change ((u = u ∧ i ≠ 0) ∨ (u = v ∧ i = 0)) ↔ i ≠ 0
        simp [hne_uv]
    rw [hset, card_union_of_disjoint]
    · rw [card_map, card_map,
          card_erase_of_mem ((SimpleGraph.mem_neighborFinset H u v).mpr huv),
          card_erase_of_mem (mem_univ (0 : Fin 5)), card_fin]
      have hpos : 1 ≤ (H.neighborFinset u).card :=
        card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr huv⟩
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx1 hx2
      obtain ⟨_, -, rfl⟩ := hx1
      obtain ⟨_, -, h⟩ := hx2
      cases h
  have hdeg_v : G.degree (Sum.inl v) = H.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inl v) =
        ((H.neighborFinset v).erase u).map Function.Embedding.inl ∪
        {Sum.inr 0} := by
      ext x
      cases x with
      | inl b =>
        simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_map, mem_erase,
          Function.Embedding.inl_apply, mem_singleton, Sum.inl.injEq, reduceCtorEq,
          or_false, exists_eq_right]
        change (H.Adj v b ∧ s(v, b) ≠ s(u, v)) ↔ (b ≠ u ∧ H.Adj v b)
        constructor
        · intro ⟨hab, hne⟩
          exact ⟨fun hbu => hne (by rw [hbu, Sym2.eq_swap]), hab⟩
        · intro ⟨hbu, hab⟩
          refine ⟨hab, ?_⟩
          intro he
          rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨_, h⟩
          · exact H.loopless.irrefl v (h ▸ huv.symm)
          · exact hbu h
      | inr i =>
        have hne_vu : v ≠ u := (H.ne_of_adj huv).symm
        simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_map, mem_erase,
          Function.Embedding.inl_apply, mem_singleton, reduceCtorEq, and_false,
          exists_false, false_or, Sum.inr.injEq]
        change ((v = u ∧ i ≠ 0) ∨ (v = v ∧ i = 0)) ↔ i = 0
        simp [hne_vu]
    rw [hset, card_union_of_disjoint]
    · rw [card_map, card_singleton,
          card_erase_of_mem ((SimpleGraph.mem_neighborFinset H v u).mpr huv.symm)]
      have hpos : 1 ≤ (H.neighborFinset v).card :=
        card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr huv.symm⟩
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_map, Function.Embedding.inl_apply, mem_singleton] at hx1 hx2
      obtain ⟨_, -, rfl⟩ := hx1
      cases hx2
  have hdeg_other : ∀ a : V, a ≠ u → a ≠ v → G.degree (Sum.inl a) = H.degree a := by
    intro a hau hav
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (Sum.inl a) =
        (H.neighborFinset a).map Function.Embedding.inl := by
      ext x
      cases x with
      | inl b =>
        simp only [SimpleGraph.mem_neighborFinset, mem_map, Function.Embedding.inl_apply,
          Sum.inl.injEq, exists_eq_right]
        change (H.Adj a b ∧ s(a, b) ≠ s(u, v)) ↔ H.Adj a b
        constructor
        · exact And.left
        · intro hab
          refine ⟨hab, ?_⟩
          intro he
          have ham : a ∈ s(u, v) := he ▸ Sym2.mem_mk_left a b
          rcases Sym2.mem_iff.mp ham with rfl | rfl
          · exact hau rfl
          · exact hav rfl
      | inr i =>
        simp only [SimpleGraph.mem_neighborFinset, mem_map, Function.Embedding.inl_apply,
          reduceCtorEq, and_false, exists_false, iff_false]
        change ¬ ((a = u ∧ i ≠ 0) ∨ (a = v ∧ i = 0))
        simp [hau, hav]
    rw [hset, card_map]
  have hdeg_inr : ∀ i : Fin 5, G.degree (Sum.inr i) = 5 := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hi : i = 0
    · subst hi
      have hset : G.neighborFinset (Sum.inr 0) =
          {Sum.inl v} ∪ ((univ : Finset (Fin 5)).erase 0).map Function.Embedding.inr := by
        ext x
        cases x with
        | inl a =>
          simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_singleton, mem_map,
            Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false, or_false,
            Sum.inl.injEq]
          change ((a = u ∧ (0 : Fin 5) ≠ 0) ∨ (a = v ∧ (0 : Fin 5) = 0)) ↔ a = v
          simp
        | inr j =>
          simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_singleton, mem_map,
            mem_erase, mem_univ, and_true, Function.Embedding.inr_apply, reduceCtorEq,
            false_or, Sum.inr.injEq, exists_eq_right]
          change ((0 : Fin 5) ≠ j) ↔ j ≠ 0
          exact ne_comm
      rw [hset, card_union_of_disjoint]
      · rw [card_singleton, card_map, card_erase_of_mem (mem_univ (0 : Fin 5)), card_fin]
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_singleton, mem_map, Function.Embedding.inr_apply] at hx1 hx2
        obtain ⟨_, -, h⟩ := hx2
        rw [hx1] at h
        cases h
    · have hset : G.neighborFinset (Sum.inr i) =
          {Sum.inl u} ∪ ((univ : Finset (Fin 5)).erase i).map Function.Embedding.inr := by
        ext x
        cases x with
        | inl a =>
          simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_singleton, mem_map,
            Function.Embedding.inr_apply, reduceCtorEq, and_false, exists_false, or_false,
            Sum.inl.injEq]
          change ((a = u ∧ i ≠ 0) ∨ (a = v ∧ i = 0)) ↔ a = u
          simp [hi]
        | inr j =>
          simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_singleton, mem_map,
            mem_erase, mem_univ, and_true, Function.Embedding.inr_apply, reduceCtorEq,
            false_or, Sum.inr.injEq, exists_eq_right]
          change i ≠ j ↔ j ≠ i
          exact ne_comm
      rw [hset, card_union_of_disjoint]
      · rw [card_singleton, card_map, card_erase_of_mem (mem_univ i), card_fin]
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_singleton, mem_map, Function.Embedding.inr_apply] at hx1 hx2
        obtain ⟨_, -, h⟩ := hx2
        rw [hx1] at h
        cases h
  have hsumG : ∑ x : V ⊕ Fin 5, G.degree x = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsumH : ∑ a : V, H.degree a = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsumG
  have hleft : ∑ a : V, G.degree (Sum.inl a) = (∑ a : V, H.degree a) + 3 := by
    have hterm : ∀ a : V, G.degree (Sum.inl a) = H.degree a + if a = u then 3 else 0 := by
      intro a
      by_cases ha : a = u
      · subst ha; simp [hdeg_u]
      · by_cases hb : a = v
        · subst hb; simp [hdeg_v, ha]
        · simp [hdeg_other a ha hb, ha]
    simp_rw [hterm]
    rw [sum_add_distrib, sum_ite_eq']
    simp
  have hright : ∑ i : Fin 5, G.degree (Sum.inr i) = 25 := by
    simp [hdeg_inr]
  rw [hleft, hright, hsumH] at hsumG
  have hncG : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  have hncH : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [hncG, hncH]
  omega

end HajosSum

section Constructions

private lemma exists_odd_split (m : ℕ) (hm : 6 ≤ m) (heven : m % 2 = 0) :
    ∃ p q : ℕ, 3 ≤ p ∧ 3 ≤ q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ p + q = m ∧
      m ^ 2 + 4 * m ≤ 4 * (p * q + p + q) + 4 := by
  by_cases h4 : m % 4 = 2
  · refine ⟨m / 2, m / 2, by omega, by omega, by omega, by omega, by omega, ?_⟩
    have : m = 2 * (m / 2) := by omega
    nlinarith
  · refine ⟨m / 2 - 1, m / 2 + 1, by omega, by omega, by omega, by omega, by omega, ?_⟩
    set t := m / 2 with ht_def
    have ht : 3 ≤ t := by omega
    have hmt : m = 2 * t := by omega
    zify [show 1 ≤ t by omega]
    rw [hmt]
    push_cast
    nlinarith

private lemma exists_even_graph (m : ℕ) (hm : 6 ≤ m) (heven : m % 2 = 0) :
    ∃ G : SimpleGraph (Fin m), Erdos917.IsKCritical G 6 ∧
      m ^ 2 + 4 * m ≤ 4 * G.edgeSet.ncard + 4 := by
  obtain ⟨p, q, hp, hq, hp_odd, hq_odd, hsum, hbound⟩ := exists_odd_split m hm heven
  let e : Fin p ⊕ Fin q ≃ Fin m := finSumFinEquiv.trans (finCongr hsum)
  refine ⟨graphTransport (diracJoin p q hp hq) e, ?_, ?_⟩
  · exact isKCritical_transport (by omega) e
      (diracJoin_not_five_colorable hp hq hp_odd hq_odd)
      (diracJoin_six_colorable hp hq)
      (diracJoin_no_isolated hp hq)
      (diracJoin_edge_critical hp hq)
  · rw [edgeSet_ncard_transport, diracJoin_edge_ncard hp hq]
    exact hbound

private lemma exists_odd_graph (n : ℕ) (hn : 11 ≤ n) (hodd : n % 2 = 1) :
    ∃ G : SimpleGraph (Fin n), Erdos917.IsKCritical G 6 ∧
      n ^ 2 - 6 * n + 57 ≤ 4 * G.edgeSet.ncard := by
  let m := n - 5
  have hm : 6 ≤ m := by omega
  have heven : m % 2 = 0 := by omega
  obtain ⟨p, q, hp, hq, hp_odd, hq_odd, hsum, hbound⟩ := exists_odd_split m hm heven
  let H := diracJoin p q hp hq
  let u : Fin p ⊕ Fin q := Sum.inl ⟨0, by omega⟩
  let v : Fin p ⊕ Fin q := Sum.inl ⟨1, by omega⟩
  have huv : H.Adj u v := show cycleAdj p ⟨0, by omega⟩ ⟨1, by omega⟩ from Or.inl (by
    change (0 + 1) % p = 1
    exact Nat.mod_eq_of_lt (by omega))
  let e : (Fin p ⊕ Fin q) ⊕ Fin 5 ≃ Fin n :=
    (Equiv.sumCongr (finSumFinEquiv.trans (finCongr hsum)) (Equiv.refl (Fin 5))).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  refine ⟨graphTransport (hajosGraph H u v) e, ?_, ?_⟩
  · exact isKCritical_transport (by omega) e
      (hajos_not_five_colorable huv (diracJoin_not_five_colorable hp hq hp_odd hq_odd))
      (hajos_six_colorable (diracJoin_edge_critical hp hq u v huv))
      (hajos_no_isolated huv (diracJoin_no_isolated hp hq))
      (hajos_edge_critical huv (diracJoin_not_five_colorable hp hq hp_odd hq_odd)
        (diracJoin_edge_critical hp hq))
  · rw [edgeSet_ncard_transport, hajos_edge_ncard H u v huv, diracJoin_edge_ncard hp hq]
    have hm_eq : m + 5 = n := by omega
    zify [show 6 * n ≤ n ^ 2 by nlinarith] at *
    nlinarith

end Constructions

end Erdos917H2Proof

theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R3.H2 := by
  intro n hn
  by_cases heven : n % 2 = 0
  · obtain ⟨G, hG, hbound⟩ := Erdos917H2Proof.exists_even_graph n (by omega) heven
    have hle : G.edgeSet.ncard ≤ Erdos917.f 6 n := Erdos917.edgeSet_ncard_le_f hG
    have hb : (n : ℝ) ^ 2 + 4 * (n : ℝ) ≤ 4 * (G.edgeSet.ncard : ℝ) + 4 := by
      exact_mod_cast hbound
    have hle' : (G.edgeSet.ncard : ℝ) ≤ (Erdos917.f 6 n : ℝ) := by
      exact_mod_cast hle
    have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · have hodd : n % 2 = 1 := by omega
    obtain ⟨G, hG, hbound⟩ := Erdos917H2Proof.exists_odd_graph n (by omega) hodd
    have hle : G.edgeSet.ncard ≤ Erdos917.f 6 n := Erdos917.edgeSet_ncard_le_f hG
    have hb : (n : ℝ) ^ 2 - 6 * (n : ℝ) + 57 ≤ 4 * (G.edgeSet.ncard : ℝ) := by
      have hcast : ((n ^ 2 - 6 * n + 57 : ℕ) : ℝ) ≤ 4 * (G.edgeSet.ncard : ℝ) := by
        exact_mod_cast hbound
      have hsub : 6 * n ≤ n ^ 2 := by nlinarith
      rw [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_mul] at hcast
      push_cast at hcast
      exact hcast
    have hle' : (G.edgeSet.ncard : ℝ) ≤ (Erdos917.f 6 n : ℝ) := by
      exact_mod_cast hle
    have hn' : (40 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
