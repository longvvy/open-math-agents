import OMAReductions.R_arxiv_1809_05975_R1_H2_R1
import Mathlib

-- Credit: @longvvy

/-!
Proof of Dirac's theorem (1952): every finite connected simple graph of minimum degree at least
`3` has a `K_4` minor.

We prove by strong induction on `Fintype.card V` the slightly stronger statement:
any finite connected simple graph `G` on at least `4` vertices that has an edge `ab` such that
every vertex `v ∉ {a, b}` has degree at least `3` contains a `K_4` minor.

* Base case `|V| = 4`: the two vertices outside `{a, b}` each have degree `3`, so `G` is `K_4`.
* Cut-vertex `x`: take a component `C` of `G - x` avoiding `{a, b}` and apply IH to `G[C ∪ {x}]`
  with an edge from `x` into `C`.
* 2-cut `{x, y}` in a 2-connected graph: take a component `C` of `G - {x, y}` avoiding `{a, b}`
  and another component `D`. Apply IH to `G[C ∪ {x, y}]` with edge `xy` added, and lift by
  absorbing `D` into the branch set containing `x` (if any).
* 3-connected graph:
  - If some `v ∉ {a, b}` is adjacent to both `a` and `b`, let `C` be a component of
    `G - {a, b, v}`; 3-connectivity forces `C` to have neighbors to all three of `a, b, v`,
    giving the `K_4` minor `({a}, {b}, {v}, C)`.
  - Otherwise, contracting the edge `ab` preserves the degree of every vertex outside `{a, b}`,
    so IH applies to `G / ab` and its `K_4` minor lifts directly to `G`.
-/

section DiracK4Minor

open OMA.S_arxiv_1809_05975

private lemma mk_connected' {V : Type} {G : SimpleGraph V} (v : V)
    (h : ∀ u w : V, G.Reachable u w) : G.Connected :=
  letI : Nonempty V := ⟨v⟩
  ⟨h⟩

private lemma connected_induce_singleton' {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  refine mk_connected' ⟨v, Set.mem_singleton v⟩ (fun a b => ?_)
  have hab : a = b := Subtype.ext (by rw [Set.mem_singleton_iff.1 a.2, Set.mem_singleton_iff.1 b.2])
  subst hab
  exact SimpleGraph.Reachable.refl _

private lemma hasCompleteMinor_of_induce' {V : Type} {G : SimpleGraph V} {s : Set V} {t : ℕ}
    (h : HasCompleteMinor (G.induce s) t) : HasCompleteMinor G t := by
  obtain ⟨B, hB, hdisj, hadj⟩ := h
  refine ⟨fun i => Subtype.val '' B i, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hB i).1.image Subtype.val, ?_⟩
    have hc := (hB i).2
    let f : ((G.induce s).induce (B i)) →g (G.induce (Subtype.val '' B i)) :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        map_rel' := fun h => h }
    obtain ⟨x0⟩ := hc.nonempty
    refine mk_connected' (f x0) ?_
    rintro ⟨a, ⟨a', ha', rfl⟩⟩ ⟨b, ⟨b', hb', rfl⟩⟩
    exact (hc ⟨a', ha'⟩ ⟨b', hb'⟩).map f
  · intro i j hij
    exact Set.disjoint_image_of_injective Subtype.val_injective (hdisj i j hij)
  · intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := hadj i j hij
    exact ⟨u.1, ⟨u, hu, rfl⟩, v.1, ⟨v, hv, rfl⟩, huv⟩

/-- If `C` is a set of vertices and a walk starts in `C` and ends outside `C`, then some edge of
the walk crosses from `C` to `Cᶜ`. -/
private lemma walk_exit_set {V : Type} {G : SimpleGraph V} {C : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ C) (hv : v ∉ C) :
    ∃ x ∈ C, ∃ y ∉ C, G.Adj x y := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ C
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hab⟩

/-- Connectedness of the vertex set of a connected component of `G.induce s`. -/
private lemma connected_comp_set {V : Type} (G : SimpleGraph V) (s : Set V)
    (K : (G.induce s).ConnectedComponent) :
    let C : Set V := {v | ∃ hv : v ∈ s, (G.induce s).connectedComponentMk ⟨v, hv⟩ = K}
    (G.induce C).Connected := by
  intro C
  obtain ⟨⟨c0, hc0⟩, hK0⟩ := K.nonempty_supp
  refine mk_connected' ⟨c0, hc0, hK0⟩ ?_
  rintro ⟨u, hu, hKu⟩ ⟨v, hv, hKv⟩
  have hr : (G.induce s).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
    SimpleGraph.ConnectedComponent.eq.1 (hKu.trans hKv.symm)
  obtain ⟨p⟩ := hr
  have hmem : ∀ {a b : s} (q : (G.induce s).Walk a b),
      (G.induce s).connectedComponentMk a = K →
      ∀ w : s, w ∈ q.support → w.1 ∈ C := by
    intro a b q ha w hw
    induction q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact ⟨w.2, ha⟩
    | @cons x y z hxy r ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hwr
      · exact ⟨w.2, ha⟩
      · exact ih ((SimpleGraph.ConnectedComponent.eq.2 hxy.reachable.symm).trans ha) hwr
  have hwalk : ∀ {a b : s} (q : (G.induce s).Walk a b)
      (ha : a.1 ∈ C) (hb : b.1 ∈ C),
      (∀ w, w ∈ q.support → w.1 ∈ C) →
      (G.induce C).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b q ha hb hq
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy r ih =>
      have hy : y.1 ∈ C := hq y (by simp)
      have hstep : (G.induce C).Adj ⟨x.1, ha⟩ ⟨y.1, hy⟩ := hxy
      exact hstep.reachable.trans (ih hy hb (fun w hw => hq w (by simp [hw])))
  exact hwalk p ⟨hu, hKu⟩ ⟨hv, hKv⟩ (hmem p hKu)

/-- A connected component `C` of `G.induce s` has no edges to any vertex of `s \ C`. -/
private lemma comp_set_closed {V : Type} {G : SimpleGraph V} {s : Set V}
    {K : (G.induce s).ConnectedComponent} {x y : V}
    (hx : ∃ h : x ∈ s, (G.induce s).connectedComponentMk ⟨x, h⟩ = K)
    (hxy : G.Adj x y) (hys : y ∈ s) :
    ∃ h : y ∈ s, (G.induce s).connectedComponentMk ⟨y, h⟩ = K := by
  obtain ⟨hxs, hKx⟩ := hx
  refine ⟨hys, ?_⟩
  have hr : (G.induce s).Adj ⟨x, hxs⟩ ⟨y, hys⟩ := hxy
  exact (SimpleGraph.ConnectedComponent.eq.2 hr.reachable.symm).trans hKx

/-- If `G.induce s` is disconnected and `G.Adj a b`, there is a connected component of
`G.induce s` disjoint from `{a, b}`. -/
private lemma exists_comp_avoiding_edge {V : Type} {G : SimpleGraph V} {s : Set V}
    (hne : s.Nonempty) (hdisc : ¬ (G.induce s).Connected) {a b : V} (hab : G.Adj a b) :
    ∃ K : (G.induce s).ConnectedComponent,
      a ∉ {v | ∃ hv : v ∈ s, (G.induce s).connectedComponentMk ⟨v, hv⟩ = K} ∧
      b ∉ {v | ∃ hv : v ∈ s, (G.induce s).connectedComponentMk ⟨v, hv⟩ = K} := by
  classical
  have : Nonempty s := hne.to_subtype
  have hpair : ∃ u v : s, ¬ (G.induce s).Reachable u v := by
    by_contra h
    push Not at h
    exact hdisc ⟨h⟩
  obtain ⟨u, v, huv⟩ := hpair
  let Ku := (G.induce s).connectedComponentMk u
  let Kv := (G.induce s).connectedComponentMk v
  have hneK : Ku ≠ Kv := fun heq => huv (SimpleGraph.ConnectedComponent.eq.1 heq)
  by_cases ha : a ∈ s
  · let Ka := (G.induce s).connectedComponentMk ⟨a, ha⟩
    have hK : ∃ K, K ≠ Ka := by
      by_cases h1 : Ku = Ka
      · exact ⟨Kv, fun h2 => hneK (h1.trans h2.symm)⟩
      · exact ⟨Ku, h1⟩
    obtain ⟨K, hK⟩ := hK
    refine ⟨K, ?_, ?_⟩
    · rintro ⟨ha', hKa⟩
      exact hK hKa.symm
    · rintro ⟨hb', hKb⟩
      have hr : (G.induce s).Adj ⟨a, ha⟩ ⟨b, hb'⟩ := hab
      have heq : Ka = K := (SimpleGraph.ConnectedComponent.eq.2 hr.reachable).trans hKb
      exact hK heq.symm
  · by_cases hb : b ∈ s
    · let Kb := (G.induce s).connectedComponentMk ⟨b, hb⟩
      have hK : ∃ K, K ≠ Kb := by
        by_cases h1 : Ku = Kb
        · exact ⟨Kv, fun h2 => hneK (h1.trans h2.symm)⟩
        · exact ⟨Ku, h1⟩
      obtain ⟨K, hK⟩ := hK
      refine ⟨K, ?_, ?_⟩
      · rintro ⟨ha', _⟩; exact ha ha'
      · rintro ⟨hb', hKb⟩; exact hK hKb.symm
    · exact ⟨Ku, fun ⟨ha', _⟩ => ha ha', fun ⟨hb', _⟩ => hb hb'⟩

/-- In a connected graph, any nonempty component `C` of `G - {x}` has a neighbor to `x`. -/
private lemma comp_has_neighbor_cut1 {V : Type} {G : SimpleGraph V} (hG : G.Connected) (x : V)
    (K : (G.induce ({x}ᶜ : Set V)).ConnectedComponent) :
    let C : Set V := {v | ∃ hv : v ∈ ({x}ᶜ : Set V), (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩ = K}
    ∃ c ∈ C, G.Adj c x := by
  intro C
  obtain ⟨⟨c0, hc0⟩, hK0⟩ := K.nonempty_supp
  obtain ⟨p⟩ := hG c0 x
  have hxnot : x ∉ C := fun ⟨hx, _⟩ => hx rfl
  have hc0C : c0 ∈ C := ⟨hc0, hK0⟩
  obtain ⟨c, hc, y, hy, hcy⟩ := walk_exit_set p hc0C hxnot
  have hyx : y = x := by
    by_contra hne
    exact hy (comp_set_closed hc hcy hne)
  exact ⟨c, hc, hyx ▸ hcy⟩

/-- In a 2-connected graph, any nonempty component `C` of `G - {x, y}` has a neighbor to `x`. -/
private lemma comp_has_neighbor_cut2 {V : Type} {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    (h2conn : (G.induce ({y}ᶜ : Set V)).Connected)
    (K : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    let C : Set V := {v | ∃ hv : v ∈ ({x, y}ᶜ : Set V),
      (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩ = K}
    ∃ c ∈ C, G.Adj c x := by
  intro C
  obtain ⟨⟨c0, hc0⟩, hK0⟩ := K.nonempty_supp
  have hc0y : c0 ∈ ({y}ᶜ : Set V) := fun h => hc0 (Or.inr h)
  have hxy' : x ∈ ({y}ᶜ : Set V) := hxy
  obtain ⟨p⟩ := h2conn ⟨c0, hc0y⟩ ⟨x, hxy'⟩
  let C' : Set ({y}ᶜ : Set V) := {w | w.1 ∈ C}
  have hc0' : (⟨c0, hc0y⟩ : ({y}ᶜ : Set V)) ∈ C' := ⟨hc0, hK0⟩
  have hxnot : (⟨x, hxy'⟩ : ({y}ᶜ : Set V)) ∉ C' := fun ⟨hx, _⟩ => hx (Or.inl rfl)
  obtain ⟨c, hc, z, hz, hcz⟩ := walk_exit_set p hc0' hxnot
  have hzx : z.1 = x := by
    by_contra hne
    have hzs : z.1 ∈ ({x, y}ᶜ : Set V) := by
      rintro (h | h)
      · exact hne h
      · exact z.2 h
    exact hz (comp_set_closed hc hcz hzs)
  exact ⟨c.1, hc, hzx ▸ hcz⟩

/-- In a 3-connected graph, any nonempty component `C` of `G - {a, b, v}` has a neighbor to `a`. -/
private lemma comp_has_neighbor_cut3 {V : Type} {G : SimpleGraph V} {a b v : V}
    (hab : a ≠ b) (hav : a ≠ v)
    (h3conn : (G.induce ({b, v}ᶜ : Set V)).Connected)
    (K : (G.induce ({a, b, v}ᶜ : Set V)).ConnectedComponent) :
    let C : Set V := {u | ∃ hu : u ∈ ({a, b, v}ᶜ : Set V),
      (G.induce ({a, b, v}ᶜ : Set V)).connectedComponentMk ⟨u, hu⟩ = K}
    ∃ c ∈ C, G.Adj c a := by
  intro C
  obtain ⟨⟨c0, hc0⟩, hK0⟩ := K.nonempty_supp
  have hc0bv : c0 ∈ ({b, v}ᶜ : Set V) := by
    rintro (rfl | rfl)
    · exact hc0 (Or.inr (Or.inl rfl))
    · exact hc0 (Or.inr (Or.inr rfl))
  have habv : a ∈ ({b, v}ᶜ : Set V) := by
    rintro (rfl | rfl)
    · exact hab rfl
    · exact hav rfl
  obtain ⟨p⟩ := h3conn ⟨c0, hc0bv⟩ ⟨a, habv⟩
  let C' : Set ({b, v}ᶜ : Set V) := {w | w.1 ∈ C}
  have hc0' : (⟨c0, hc0bv⟩ : ({b, v}ᶜ : Set V)) ∈ C' := ⟨hc0, hK0⟩
  have hanot : (⟨a, habv⟩ : ({b, v}ᶜ : Set V)) ∉ C' := fun ⟨ha, _⟩ => ha (Or.inl rfl)
  obtain ⟨c, hc, z, hz, hcz⟩ := walk_exit_set p hc0' hanot
  have hza : z.1 = a := by
    by_contra hne
    have hzs : z.1 ∈ ({a, b, v}ᶜ : Set V) := by
      rintro (h | h | h)
      · exact hne h
      · exact z.2 (Or.inl h)
      · exact z.2 (Or.inr h)
    exact hz (comp_set_closed hc hcz hzs)
  exact ⟨c.1, hc, hza ▸ hcz⟩

/-- Stronger induction hypothesis for Dirac's theorem. -/
private def HasAlmostMinDeg3 (V : Type) [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧
  G.Connected ∧
  ∃ a b : V, G.Adj a b ∧ ∀ v : V, v ≠ a → v ≠ b → 3 ≤ (G.neighborSet v).ncard

/-- Base case: `|V| = 4` with an edge `ab` and the other two vertices of degree `≥ 3` gives `K_4`. -/
private lemma dirac_base_four {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 4) {a b : V} (hab : G.Adj a b)
    (hdeg : ∀ v : V, v ≠ a → v ≠ b → 3 ≤ (G.neighborSet v).ncard) :
    HasCompleteMinor G 4 := by
  classical
  have hcard_rest : ((Finset.univ.erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.ne.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  obtain ⟨c, d, hcd, hset⟩ := Finset.card_eq_two.1 hcard_rest
  have hc_mem : c ∈ (Finset.univ.erase a).erase b := hset ▸ Finset.mem_insert_self c {d}
  have hd_mem : d ∈ (Finset.univ.erase a).erase b :=
    hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
  have hcb : c ≠ b := (Finset.mem_erase.1 hc_mem).1
  have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc_mem).2).1
  have hdb : d ≠ b := (Finset.mem_erase.1 hd_mem).1
  have hda : d ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hd_mem).2).1
  have full_adj : ∀ x : V, 3 ≤ (G.neighborSet x).ncard → ∀ y : V, y ≠ x → G.Adj x y := by
    intro x hx y hyx
    have hsub : G.neighborSet x ⊆ ({x}ᶜ : Set V) := fun z hz hzx => G.loopless.irrefl x (hzx ▸ hz)
    have hcard_c : (({x}ᶜ : Set V)).ncard = 3 := by
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, hcard]
    have heq : G.neighborSet x = ({x}ᶜ : Set V) :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_c]; exact hx)
    have hy : y ∈ G.neighborSet x := heq ▸ hyx
    exact hy
  have hc_adj : ∀ y, y ≠ c → G.Adj c y := full_adj c (hdeg c hca hcb)
  have hd_adj : ∀ y, y ≠ d → G.Adj d y := full_adj d (hdeg d hda hdb)
  let f : Fin 4 → V := ![a, b, c, d]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
    all_goals first
      | exact absurd hij hab.ne
      | exact absurd hij hab.ne.symm
      | exact absurd hij hca.symm
      | exact absurd hij hca
      | exact absurd hij hcb.symm
      | exact absurd hij hcb
      | exact absurd hij hda.symm
      | exact absurd hij hda
      | exact absurd hij hdb.symm
      | exact absurd hij hdb
      | exact absurd hij hcd
      | exact absurd hij hcd.symm
  have hf_adj : ∀ i j : Fin 4, i ≠ j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f]
    all_goals first
      | exact absurd rfl hij
      | exact hab
      | exact hab.symm
      | exact (hc_adj a hca.symm).symm
      | exact (hc_adj b hcb.symm).symm
      | exact hc_adj a hca.symm
      | exact hc_adj b hcb.symm
      | exact hc_adj d hcd.symm
      | exact (hd_adj a hda.symm).symm
      | exact (hd_adj b hdb.symm).symm
      | exact hd_adj a hda.symm
      | exact hd_adj b hdb.symm
      | exact hd_adj c hcd
  refine ⟨fun i => {f i}, ?_, ?_, ?_⟩
  · intro i
    exact ⟨Set.singleton_nonempty _, connected_induce_singleton' G _⟩
  · intro i j hij
    exact Set.disjoint_singleton.2 (fun h => hij (hf_inj h))
  · intro i j hij
    exact ⟨f i, Set.mem_singleton _, f j, Set.mem_singleton _, hf_adj i j hij⟩

/-- Main strong induction proving Dirac's theorem in its strengthened form. -/
private lemma dirac_strong :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      HasAlmostMinDeg3 V G →
      HasCompleteMinor G 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    intro V _ G hcard ⟨hge4, hconn, a, b, hab, hdeg⟩
    by_cases h4 : n = 4
    · exact dirac_base_four G (hcard.trans h4) hab hdeg
    have hge5 : 5 ≤ Fintype.card V := by omega
    -- Case 1: G has a cut-vertex x.
    by_cases hcut1 : ∃ x : V, ¬ (G.induce ({x}ᶜ : Set V)).Connected
    · obtain ⟨x, hdisc⟩ := hcut1
      have hne_x : ({x}ᶜ : Set V).Nonempty := by
        have : 1 ≤ ({x}ᶜ : Set V).ncard := by
          rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]; omega
        exact Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨K, haK, hbK⟩ := exists_comp_avoiding_edge hne_x hdisc hab
      let C : Set V := {v | ∃ hv : v ∈ ({x}ᶜ : Set V),
        (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩ = K}
      have hC_conn : (G.induce C).Connected := connected_comp_set G ({x}ᶜ) K
      obtain ⟨y, hyC, hyx⟩ := comp_has_neighbor_cut1 hconn x K
      -- There is a vertex outside C ∪ {x}, because G - {x} is disconnected.
      have hex_out : ∃ w : V, w ∉ C ∪ {x} := by
        obtain ⟨⟨w, hwx⟩, hwK⟩ : ∃ w : ({x}ᶜ : Set V), (G.induce ({x}ᶜ : Set V)).connectedComponentMk w ≠ K := by
          by_contra h
          push Not at h
          apply hdisc
          refine mk_connected' ⟨y, hyC.1⟩ ?_
          intro u v
          exact SimpleGraph.ConnectedComponent.eq.1 ((h u).trans (h v).symm)
        refine ⟨w, ?_⟩
        rintro (⟨_, hwK'⟩ | rfl)
        · exact hwK hwK'
        · exact hwx rfl
      let S : Set V := C ∪ {x}
      let H : SimpleGraph S := G.induce S
      have hcard_lt : Fintype.card S < n := by
        rw [← hcard]
        obtain ⟨w, hw⟩ := hex_out
        have : S ⊂ Set.univ := Set.ssubset_univ_iff.2 (fun h => hw (by show w ∈ S; rw [h]; trivial))
        simpa [Set.ncard_eq_toFinset_card'] using Set.card_lt_card this
      have hdeg_H : ∀ v : S, v.1 ∈ C → 3 ≤ (H.neighborSet v).ncard := by
        intro v hvC
        have hsub : G.neighborSet v.1 ⊆ Subtype.val '' H.neighborSet v := by
          intro u hu
          by_cases hux : u = x
          · exact ⟨⟨x, Or.inr rfl⟩, hux ▸ hu, hux.symm⟩
          · have huC : u ∈ C := comp_set_closed hvC hu hux
            exact ⟨⟨u, Or.inl huC⟩, hu, rfl⟩
        calc 3 ≤ (G.neighborSet v.1).ncard := hdeg v.1 (fun h => haK (h ▸ hvC)) (fun h => hbK (h ▸ hvC))
          _ ≤ (Subtype.val '' H.neighborSet v).ncard := Set.ncard_le_ncard hsub
          _ = (H.neighborSet v).ncard := Set.ncard_image_of_injective _ Subtype.val_injective
      have hS_ge4 : 4 ≤ Fintype.card S := by
        let y' : S := ⟨y, Or.inl hyC⟩
        have hsub : H.neighborSet y' ⊆ ({y'}ᶜ : Set S) := fun z hz hzy => H.loopless.irrefl y' (hzy ▸ hz)
        have h1 : 3 ≤ ({y'}ᶜ : Set S).ncard := (hdeg_H y' hyC).trans (Set.ncard_le_ncard hsub)
        rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card] at h1
        omega
      have hH_conn : H.Connected := by
        refine mk_connected' ⟨x, Or.inr rfl⟩ ?_
        have to_x : ∀ u : S, H.Reachable u ⟨x, Or.inr rfl⟩ := by
          rintro ⟨u, huC | rfl⟩
          · have hr : (G.induce C).Reachable ⟨u, huC⟩ ⟨y, hyC⟩ := hC_conn ⟨u, huC⟩ ⟨y, hyC⟩
            let incl : (G.induce C) →g H :=
              { toFun := fun z => ⟨z.1, Or.inl z.2⟩
                map_rel' := fun h => h }
            have hr' : H.Reachable ⟨u, Or.inl huC⟩ ⟨y, Or.inl hyC⟩ := hr.map incl
            have hstep : H.Adj ⟨y, Or.inl hyC⟩ ⟨x, Or.inr rfl⟩ := hyx
            exact hr'.trans hstep.reachable
          · exact SimpleGraph.Reachable.refl _
        intro u v
        exact (to_x u).trans (to_x v).symm
      have hH_almost : HasAlmostMinDeg3 S H := by
        refine ⟨hS_ge4, hH_conn, ⟨x, Or.inr rfl⟩, ⟨y, Or.inl hyC⟩, hyx.symm, ?_⟩
        intro v hvx _
        rcases v.2 with hvC | hvx'
        · exact hdeg_H v hvC
        · exact absurd (Subtype.ext (Set.mem_singleton_iff.1 hvx')) hvx
      exact hasCompleteMinor_of_induce' (ih (Fintype.card S) hcard_lt S H rfl hH_almost)
    push Not at hcut1
    -- Case 2: G is 2-connected and has a 2-cut {x, y}.
    by_cases hcut2 : ∃ x y : V, ¬ (G.induce ({x, y}ᶜ : Set V)).Connected
    · obtain ⟨x, y, hdisc⟩ := hcut2
      have hxy : x ≠ y := by
        rintro rfl
        have : ({x, x}ᶜ : Set V) = {x}ᶜ := by simp
        rw [this] at hdisc
        exact hdisc (hcut1 x)
      have hne_xy : ({x, y}ᶜ : Set V).Nonempty := by
        have h1 : ({x, y} : Set V).ncard ≤ 2 := by
          calc ({x, y} : Set V).ncard ≤ ({y} : Set V).ncard + 1 := Set.ncard_insert_le x {y}
            _ = 2 := by simp
        have h2 : 1 ≤ ({x, y}ᶜ : Set V).ncard := by
          rw [Set.ncard_compl, Nat.card_eq_fintype_card]; omega
        exact Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨K, haK, hbK⟩ := exists_comp_avoiding_edge hne_xy hdisc hab
      let C : Set V := {v | ∃ hv : v ∈ ({x, y}ᶜ : Set V),
        (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩ = K}
      have hC_conn : (G.induce C).Connected := connected_comp_set G ({x, y}ᶜ) K
      obtain ⟨xc, hxcC, hxcx⟩ := comp_has_neighbor_cut2 hxy (hcut1 y) K
      -- Pick a second connected component K2 ≠ K.
      have hex_K2 : ∃ K2 : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent, K2 ≠ K := by
        by_contra h
        push Not at h
        apply hdisc
        refine mk_connected' ⟨xc, hxcC.1⟩ ?_
        intro u v
        exact SimpleGraph.ConnectedComponent.eq.1 ((h _).trans (h _).symm)
      obtain ⟨K2, hK2_ne⟩ := hex_K2
      let D : Set V := {v | ∃ hv : v ∈ ({x, y}ᶜ : Set V),
        (G.induce ({x, y}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩ = K2}
      have hD_conn : (G.induce D).Connected := connected_comp_set G ({x, y}ᶜ) K2
      obtain ⟨xd, hxdD, hxdx⟩ := comp_has_neighbor_cut2 hxy (hcut1 y) K2
      have hC_ny : ∃ c ∈ C, G.Adj c y := by
        obtain ⟨p⟩ := hcut1 x ⟨xc, fun h => hxcC.1 (Or.inl h)⟩ ⟨y, hxy.symm⟩
        let C' : Set ({x}ᶜ : Set V) := {w | w.1 ∈ C}
        have hstart : (⟨xc, fun h => hxcC.1 (Or.inl h)⟩ : ({x}ᶜ : Set V)) ∈ C' := hxcC
        have hend : (⟨y, hxy.symm⟩ : ({x}ᶜ : Set V)) ∉ C' := fun ⟨hy', _⟩ => hy' (Or.inr rfl)
        obtain ⟨u, hu, z, hz, huz⟩ := walk_exit_set p hstart hend
        have hzy : z.1 = y := by
          by_contra hne
          have hzs : z.1 ∈ ({x, y}ᶜ : Set V) := by
            rintro (h | h)
            · exact z.2 h
            · exact hne h
          exact hz (comp_set_closed hu huz hzs)
        exact ⟨u.1, hu, hzy ▸ huz⟩
      have hD_ny : ∃ d ∈ D, G.Adj d y := by
        obtain ⟨p⟩ := hcut1 x ⟨xd, fun h => hxdD.1 (Or.inl h)⟩ ⟨y, hxy.symm⟩
        let D' : Set ({x}ᶜ : Set V) := {w | w.1 ∈ D}
        have hstart : (⟨xd, fun h => hxdD.1 (Or.inl h)⟩ : ({x}ᶜ : Set V)) ∈ D' := hxdD
        have hend : (⟨y, hxy.symm⟩ : ({x}ᶜ : Set V)) ∉ D' := fun ⟨hy', _⟩ => hy' (Or.inr rfl)
        obtain ⟨u, hu, z, hz, huz⟩ := walk_exit_set p hstart hend
        have hzy : z.1 = y := by
          by_contra hne
          have hzs : z.1 ∈ ({x, y}ᶜ : Set V) := by
            rintro (h | h)
            · exact z.2 h
            · exact hne h
          exact hz (comp_set_closed hu huz hzs)
        exact ⟨u.1, hu, hzy ▸ huz⟩
      obtain ⟨yc', hyc'C, hyc'y⟩ := hC_ny
      obtain ⟨yd', hyd'D, hyd'y⟩ := hD_ny
      let S : Set V := C ∪ {x, y}
      have hD_disj_S : Disjoint D S := by
        refine Set.disjoint_left.2 ?_
        rintro w ⟨hw, hwK2⟩ (⟨_, hwK⟩ | rfl | rfl)
        · exact hK2_ne (hwK2.symm.trans hwK)
        · exact hw (Or.inl rfl)
        · exact hw (Or.inr rfl)
      let H : SimpleGraph S :=
        { Adj := fun u v => G.Adj u.1 v.1 ∨ (u.1 = x ∧ v.1 = y) ∨ (u.1 = y ∧ v.1 = x)
          symm := ⟨fun _ _ h => by
            rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl h.symm
            · exact Or.inr (Or.inr ⟨h2, h1⟩)
            · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
          loopless := ⟨fun u h => by
            rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact G.loopless.irrefl u.1 h
            · exact hxy (h1.symm.trans h2)
            · exact hxy (h2.symm.trans h1)⟩ }
      have hcard_lt : Fintype.card S < n := by
        rw [← hcard]
        have : S ⊂ Set.univ := Set.ssubset_univ_iff.2 (fun h =>
          Set.disjoint_left.1 hD_disj_S hxdD (h.symm ▸ Set.mem_univ xd))
        simpa [Set.ncard_eq_toFinset_card'] using Set.card_lt_card this
      have hdeg_H : ∀ v : S, v.1 ∈ C → 3 ≤ (H.neighborSet v).ncard := by
        intro v hvC
        have hsub : G.neighborSet v.1 ⊆ Subtype.val '' H.neighborSet v := by
          intro u hu
          by_cases huxy : u ∈ ({x, y} : Set V)
          · exact ⟨⟨u, Or.inr huxy⟩, Or.inl hu, rfl⟩
          · have huC : u ∈ C := comp_set_closed hvC hu huxy
            exact ⟨⟨u, Or.inl huC⟩, Or.inl hu, rfl⟩
        calc 3 ≤ (G.neighborSet v.1).ncard := hdeg v.1 (fun h => haK (h ▸ hvC)) (fun h => hbK (h ▸ hvC))
          _ ≤ (Subtype.val '' H.neighborSet v).ncard := Set.ncard_le_ncard hsub
          _ = (H.neighborSet v).ncard := Set.ncard_image_of_injective _ Subtype.val_injective
      have hS_ge4 : 4 ≤ Fintype.card S := by
        let c' : S := ⟨xc, Or.inl hxcC⟩
        have hsub : H.neighborSet c' ⊆ ({c'}ᶜ : Set S) := fun z hz hzc => H.loopless.irrefl c' (hzc ▸ hz)
        have h1 : 3 ≤ ({c'}ᶜ : Set S).ncard := (hdeg_H c' hxcC).trans (Set.ncard_le_ncard hsub)
        rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card] at h1
        omega
      let xS : S := ⟨x, Or.inr (Or.inl rfl)⟩
      let yS : S := ⟨y, Or.inr (Or.inr rfl)⟩
      have hH_conn : H.Connected := by
        refine mk_connected' xS ?_
        have to_x : ∀ u : S, H.Reachable u xS := by
          rintro ⟨u, huC | rfl | rfl⟩
          · have hr : (G.induce C).Reachable ⟨u, huC⟩ ⟨xc, hxcC⟩ := hC_conn ⟨u, huC⟩ ⟨xc, hxcC⟩
            let incl : (G.induce C) →g H :=
              { toFun := fun z => ⟨z.1, Or.inl z.2⟩
                map_rel' := fun h => Or.inl h }
            have hstep : H.Adj ⟨xc, Or.inl hxcC⟩ xS := Or.inl hxcx
            exact (hr.map incl).trans hstep.reachable
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (show H.Adj yS xS from Or.inr (Or.inr ⟨rfl, rfl⟩))
        intro u v
        exact (to_x u).trans (to_x v).symm
      have hH_almost : HasAlmostMinDeg3 S H := by
        refine ⟨hS_ge4, hH_conn, xS, yS, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
        intro v hvx hvy
        rcases v.2 with hvC | hvx' | hvy'
        · exact hdeg_H v hvC
        · exact absurd (Subtype.ext hvx') hvx
        · exact absurd (Subtype.ext (Set.mem_singleton_iff.1 hvy')) hvy
      obtain ⟨B, hB, hBdisj, hBadj⟩ := ih (Fintype.card S) hcard_lt S H rfl hH_almost
      -- Lift B from H to G by absorbing D into the branch set containing xS (if any).
      let B' : Fin 4 → Set V := fun i =>
        if xS ∈ B i then (Subtype.val '' B i) ∪ D else Subtype.val '' B i
      have h_mem_sub : ∀ {i : Fin 4} {u : S}, u ∈ B i → u.1 ∈ B' i := by
        intro i u hu
        dsimp only [B']
        split_ifs
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact ⟨u, hu, rfl⟩
      refine ⟨B', ?_, ?_, ?_⟩
      · intro i
        refine ⟨?_, ?_⟩
        · obtain ⟨u, hu⟩ := (hB i).1
          exact ⟨u.1, h_mem_sub hu⟩
        · by_cases hxBi : xS ∈ B i
          · -- B' i = (Subtype.val '' B i) ∪ D, and xS ∈ B i.
            have hD_sub : D ⊆ B' i := by
              intro w hw; dsimp only [B']; rw [if_pos hxBi]; exact Or.inr hw
            have hx_mem : x ∈ B' i := h_mem_sub hxBi
            have hxd_mem : xd ∈ B' i := hD_sub hxdD
            have h_xd_to_x : (G.induce (B' i)).Adj ⟨xd, hxd_mem⟩ ⟨x, hx_mem⟩ := hxdx
            -- Every vertex in B' i is reachable from x in G.induce (B' i).
            let inclD : (G.induce D) →g (G.induce (B' i)) :=
              { toFun := fun z => ⟨z.1, hD_sub z.2⟩
                map_rel' := fun h => h }
            have h_from_D : ∀ w : V, (hw : w ∈ D) →
                (G.induce (B' i)).Reachable ⟨w, hD_sub hw⟩ ⟨x, hx_mem⟩ := by
              intro w hw
              exact ((hD_conn ⟨w, hw⟩ ⟨xd, hxdD⟩).map inclD).trans h_xd_to_x.reachable
            have h_edge_lift : ∀ u v : S, (hu : u ∈ B i) → (hv : v ∈ B i) →
                H.Adj u v → (G.induce (B' i)).Reachable ⟨u.1, h_mem_sub hu⟩ ⟨v.1, h_mem_sub hv⟩ := by
              intro u v hu hv huv
              rcases huv with huv | ⟨hux, hvy⟩ | ⟨huy, hvx⟩
              · exact SimpleGraph.Adj.reachable (show (G.induce (B' i)).Adj _ _ from huv)
              · -- u = xS, v = yS; route x → xd → yd' → y through D!
                have h1 : (G.induce (B' i)).Adj ⟨u.1, h_mem_sub hu⟩ ⟨xd, hxd_mem⟩ :=
                  show G.Adj u.1 xd by rw [hux]; exact hxdx.symm
                have h2 : (G.induce (B' i)).Reachable ⟨xd, hxd_mem⟩ ⟨yd', hD_sub hyd'D⟩ :=
                  (hD_conn ⟨xd, hxdD⟩ ⟨yd', hyd'D⟩).map inclD
                have h3 : (G.induce (B' i)).Adj ⟨yd', hD_sub hyd'D⟩ ⟨v.1, h_mem_sub hv⟩ :=
                  show G.Adj yd' v.1 by rw [hvy]; exact hyd'y
                exact h1.reachable.trans (h2.trans h3.reachable)
              · have h1 : (G.induce (B' i)).Adj ⟨u.1, h_mem_sub hu⟩ ⟨yd', hD_sub hyd'D⟩ :=
                  show G.Adj u.1 yd' by rw [huy]; exact hyd'y.symm
                have h2 : (G.induce (B' i)).Reachable ⟨yd', hD_sub hyd'D⟩ ⟨xd, hxd_mem⟩ :=
                  (hD_conn ⟨yd', hyd'D⟩ ⟨xd, hxdD⟩).map inclD
                have h3 : (G.induce (B' i)).Adj ⟨xd, hxd_mem⟩ ⟨v.1, h_mem_sub hv⟩ :=
                  show G.Adj xd v.1 by rw [hvx]; exact hxdx
                exact h1.reachable.trans (h2.trans h3.reachable)
            have h_walk_lift : ∀ {u v : B i} (p : (H.induce (B i)).Walk u v),
                (G.induce (B' i)).Reachable ⟨u.1.1, h_mem_sub u.2⟩ ⟨v.1.1, h_mem_sub v.2⟩ := by
              intro u v p
              induction p with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons u1 u2 u3 h12 _ ihp =>
                exact (h_edge_lift u1.1 u2.1 u1.2 u2.2 h12).trans ihp
            refine mk_connected' ⟨x, hx_mem⟩ ?_
            have to_x : ∀ z : B' i, (G.induce (B' i)).Reachable z ⟨x, hx_mem⟩ := by
              rintro ⟨z, hz⟩
              dsimp only [B'] at hz
              rw [if_pos hxBi] at hz
              rcases hz with ⟨u, hu, rfl⟩ | hzD
              · obtain ⟨p⟩ := (hB i).2 ⟨u, hu⟩ ⟨xS, hxBi⟩
                exact h_walk_lift p
              · exact h_from_D z hzD
            intro p q
            exact (to_x p).trans (to_x q).symm
          · -- xS ∉ B i, so B' i = Subtype.val '' B i and no edge in B i is {x, y}.
            have hB'_eq : B' i = Subtype.val '' B i := by dsimp only [B']; rw [if_neg hxBi]
            let incl : (H.induce (B i)) →g (G.induce (B' i)) :=
              { toFun := fun z => ⟨z.1.1, h_mem_sub z.2⟩
                map_rel' := fun {u v} h => by
                  rcases h with h | ⟨hux, _⟩ | ⟨_, hvx⟩
                  · exact h
                  · exact absurd (show u.1 = xS from Subtype.ext hux) (fun heq => hxBi (heq ▸ u.2))
                  · exact absurd (show v.1 = xS from Subtype.ext hvx) (fun heq => hxBi (heq ▸ v.2)) }
            obtain ⟨u0, hu0⟩ := (hB i).1
            refine mk_connected' ⟨u0.1, h_mem_sub hu0⟩ ?_
            rintro ⟨p, hp⟩ ⟨q, hq⟩
            rw [hB'_eq] at hp hq
            obtain ⟨p', hp', rfl⟩ := hp
            obtain ⟨q', hq', rfl⟩ := hq
            exact ((hB i).2 ⟨p', hp'⟩ ⟨q', hq'⟩).map incl
      · intro i j hij
        refine Set.disjoint_left.2 ?_
        intro w hwi hwj
        dsimp only [B'] at hwi hwj
        by_cases hxi : xS ∈ B i <;> by_cases hxj : xS ∈ B j
        · exact Set.disjoint_left.1 (hBdisj i j hij) hxi hxj
        · rw [if_pos hxi] at hwi; rw [if_neg hxj] at hwj
          obtain ⟨v, hv, rfl⟩ := hwj
          rcases hwi with ⟨u, hu, heq⟩ | hwD
          · exact Set.disjoint_left.1 (hBdisj i j hij) hu (Subtype.ext heq ▸ hv)
          · exact Set.disjoint_left.1 hD_disj_S hwD v.2
        · rw [if_neg hxi] at hwi; rw [if_pos hxj] at hwj
          obtain ⟨u, hu, rfl⟩ := hwi
          rcases hwj with ⟨v, hv, heq⟩ | hwD
          · exact Set.disjoint_left.1 (hBdisj i j hij) hu (Subtype.ext heq.symm ▸ hv)
          · exact Set.disjoint_left.1 hD_disj_S hwD u.2
        · rw [if_neg hxi] at hwi; rw [if_neg hxj] at hwj
          obtain ⟨u, hu, rfl⟩ := hwi
          obtain ⟨v, hv, heq⟩ := hwj
          exact Set.disjoint_left.1 (hBdisj i j hij) hu (Subtype.ext heq ▸ hv)
      · intro i j hij
        obtain ⟨u, hu, v, hv, huv⟩ := hBadj i j hij
        rcases huv with huv | ⟨hux, hvy⟩ | ⟨huy, hvx⟩
        · exact ⟨u.1, h_mem_sub hu, v.1, h_mem_sub hv, huv⟩
        · have hxBi : xS ∈ B i := (show u = xS from Subtype.ext hux) ▸ hu
          have hyd'_mem : yd' ∈ B' i := by dsimp only [B']; rw [if_pos hxBi]; exact Or.inr hyd'D
          exact ⟨yd', hyd'_mem, v.1, h_mem_sub hv, by rw [hvy]; exact hyd'y⟩
        · have hxBj : xS ∈ B j := (show v = xS from Subtype.ext hvx) ▸ hv
          have hyd'_mem : yd' ∈ B' j := by dsimp only [B']; rw [if_pos hxBj]; exact Or.inr hyd'D
          exact ⟨u.1, h_mem_sub hu, yd', hyd'_mem, by rw [huy]; exact hyd'y.symm⟩
    push Not at hcut2
    -- Case 3: G is 3-connected.
    -- Case 3a: Some vertex v ∉ {a, b} is adjacent to both a and b (triangle {a, b, v}).
    by_cases htri : ∃ v : V, v ≠ a ∧ v ≠ b ∧ G.Adj a v ∧ G.Adj b v
    · obtain ⟨v, hva, hvb, hav, hbv⟩ := htri
      have hex_w : ∃ w : V, w ∈ ({a, b, v}ᶜ : Set V) := by
        have hlt : ({a, b, v} : Set V).ncard < (Set.univ : Set V).ncard := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
          have h1 : ({a, b, v} : Set V).ncard ≤ 3 := by
            calc ({a, b, v} : Set V).ncard
                ≤ ({b, v} : Set V).ncard + 1 := Set.ncard_insert_le a {b, v}
              _ ≤ ({v} : Set V).ncard + 1 + 1 := Nat.add_le_add_right (Set.ncard_insert_le b {v}) 1
              _ = 3 := by simp
          omega
        by_contra h
        push Not at h
        have heq : ({a, b, v} : Set V) = Set.univ :=
          Set.eq_univ_of_forall (fun u => by
            by_contra hu
            exact h u hu)
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨w, hw⟩ := hex_w
      let K := (G.induce ({a, b, v}ᶜ : Set V)).connectedComponentMk ⟨w, hw⟩
      let C : Set V := {u | ∃ hu : u ∈ ({a, b, v}ᶜ : Set V),
        (G.induce ({a, b, v}ᶜ : Set V)).connectedComponentMk ⟨u, hu⟩ = K}
      have hC_conn : (G.induce C).Connected := connected_comp_set G ({a, b, v}ᶜ) K
      have h_na : ∃ c ∈ C, G.Adj c a :=
        comp_has_neighbor_cut3 hab.ne hva.symm (hcut2 b v) K
      have h_nb : ∃ c ∈ C, G.Adj c b := by
        obtain ⟨p⟩ := hcut2 a v ⟨w, fun h => by
          rcases h with rfl | rfl
          · exact hw (Or.inl rfl)
          · exact hw (Or.inr (Or.inr rfl))⟩
          ⟨b, by rintro (rfl | rfl); exact hab.ne.symm rfl; exact hvb.symm rfl⟩
        obtain ⟨u, hu, z, hz, huz⟩ := walk_exit_set p (C := {q | q.1 ∈ C}) ⟨hw, rfl⟩
          (fun ⟨hb', _⟩ => hb' (Or.inr (Or.inl rfl)))
        have hzb : z.1 = b := by
          by_contra hne
          have hzs : z.1 ∈ ({a, b, v}ᶜ : Set V) := by
            rintro (h | h | h)
            · exact z.2 (Or.inl h)
            · exact hne h
            · exact z.2 (Or.inr h)
          exact hz (comp_set_closed hu huz hzs)
        exact ⟨u.1, hu, hzb ▸ huz⟩
      have h_nv : ∃ c ∈ C, G.Adj c v := by
        obtain ⟨p⟩ := hcut2 a b ⟨w, fun h => by
          rcases h with rfl | rfl
          · exact hw (Or.inl rfl)
          · exact hw (Or.inr (Or.inl rfl))⟩
          ⟨v, by rintro (rfl | rfl); exact hva rfl; exact hvb rfl⟩
        obtain ⟨u, hu, z, hz, huz⟩ := walk_exit_set p (C := {q | q.1 ∈ C}) ⟨hw, rfl⟩
          (fun ⟨hv', _⟩ => hv' (Or.inr (Or.inr rfl)))
        have hzv : z.1 = v := by
          by_contra hne
          have hzs : z.1 ∈ ({a, b, v}ᶜ : Set V) := by
            rintro (h | h | h)
            · exact z.2 (Or.inl h)
            · exact z.2 (Or.inr h)
            · exact hne h
          exact hz (comp_set_closed hu huz hzs)
        exact ⟨u.1, hu, hzv ▸ huz⟩
      obtain ⟨ca, hcaC, hcaa⟩ := h_na
      obtain ⟨cb, hcbC, hcbb⟩ := h_nb
      obtain ⟨cv, hcvC, hcvv⟩ := h_nv
      let B : Fin 4 → Set V := ![{a}, {b}, {v}, C]
      refine ⟨B, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact ⟨Set.singleton_nonempty a, connected_induce_singleton' G a⟩
        · exact ⟨Set.singleton_nonempty b, connected_induce_singleton' G b⟩
        · exact ⟨Set.singleton_nonempty v, connected_induce_singleton' G v⟩
        · exact ⟨⟨w, hw, rfl⟩, hC_conn⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [B]
        all_goals first
          | exact absurd rfl hij
          | exact Set.disjoint_singleton.2 hab.ne
          | exact Set.disjoint_singleton.2 hab.ne.symm
          | exact Set.disjoint_singleton.2 hva.symm
          | exact Set.disjoint_singleton.2 hva
          | exact Set.disjoint_singleton.2 hvb.symm
          | exact Set.disjoint_singleton.2 hvb
          | exact Set.disjoint_singleton_left.2 (fun ⟨ha', _⟩ => ha' (Or.inl rfl))
          | exact Set.disjoint_singleton_left.2 (fun ⟨hb', _⟩ => hb' (Or.inr (Or.inl rfl)))
          | exact Set.disjoint_singleton_left.2 (fun ⟨hv', _⟩ => hv' (Or.inr (Or.inr rfl)))
          | exact Set.disjoint_singleton_right.2 (fun ⟨ha', _⟩ => ha' (Or.inl rfl))
          | exact Set.disjoint_singleton_right.2 (fun ⟨hb', _⟩ => hb' (Or.inr (Or.inl rfl)))
          | exact Set.disjoint_singleton_right.2 (fun ⟨hv', _⟩ => hv' (Or.inr (Or.inr rfl)))
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [B]
        all_goals first
          | exact absurd rfl hij
          | exact ⟨a, rfl, b, rfl, hab⟩
          | exact ⟨b, rfl, a, rfl, hab.symm⟩
          | exact ⟨a, rfl, v, rfl, hav⟩
          | exact ⟨v, rfl, a, rfl, hav.symm⟩
          | exact ⟨b, rfl, v, rfl, hbv⟩
          | exact ⟨v, rfl, b, rfl, hbv.symm⟩
          | exact ⟨a, rfl, ca, hcaC, hcaa.symm⟩
          | exact ⟨ca, hcaC, a, rfl, hcaa⟩
          | exact ⟨b, rfl, cb, hcbC, hcbb.symm⟩
          | exact ⟨cb, hcbC, b, rfl, hcbb⟩
          | exact ⟨v, rfl, cv, hcvC, hcvv.symm⟩
          | exact ⟨cv, hcvC, v, rfl, hcvv⟩
    -- Case 3b: No vertex outside {a, b} is adjacent to both a and b.
    -- Contract the edge ab onto a, forming H on W = {v : V // v ≠ b}.
    push Not at htri
    let W := {v : V // v ≠ b}
    let aW : W := ⟨a, hab.ne⟩
    let π : V → W := fun v => if hv : v = b then aW else ⟨v, hv⟩
    let H : SimpleGraph W :=
      { Adj := fun u v => u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 = a ∧ G.Adj b v.1) ∨ (v.1 = a ∧ G.Adj b u.1))
        symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
          · exact Or.inr (Or.inl ⟨h1, h2⟩)⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
    have hπ_adj : ∀ {x y : V}, G.Adj x y → π x = π y ∨ H.Adj (π x) (π y) := by
      intro x y hxy
      by_cases heq : π x = π y
      · exact Or.inl heq
      · refine Or.inr ⟨heq, ?_⟩
        by_cases hx : x = b
        · have hy : y ≠ b := by rw [← hx]; exact hxy.ne.symm
          simp only [π, dif_pos hx, dif_neg hy, aW]
          exact Or.inr (Or.inl ⟨trivial, hx ▸ hxy⟩)
        · by_cases hy : y = b
          · simp only [π, dif_neg hx, dif_pos hy, aW]
            exact Or.inr (Or.inr ⟨trivial, hy ▸ hxy.symm⟩)
          · simp only [π, dif_neg hx, dif_neg hy]
            exact Or.inl hxy
    have hcard_W : Fintype.card W = Fintype.card V - 1 := by
      have h1 : Fintype.card {x : V // x = b} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, h1]
    have hW_lt : Fintype.card W < n := by omega
    have hW_ge4 : 4 ≤ Fintype.card W := by omega
    have hH_conn : H.Connected := by
      have hwalk : ∀ {x y : V}, G.Walk x y → H.Reachable (π x) (π y) := by
        intro x y p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x1 x2 x3 h12 _ ihp =>
          rcases hπ_adj h12 with heq | hadj
          · exact heq ▸ ihp
          · exact hadj.reachable.trans ihp
      refine mk_connected' aW ?_
      intro u v
      have hu : π u.1 = u := by simp [π, u.2]
      have hv : π v.1 = v := by simp [π, v.2]
      obtain ⟨p⟩ := hconn u.1 v.1
      exact hu ▸ hv ▸ hwalk p
    have hex_z : ∃ z : W, H.Adj aW z := by
      have hne_W : ∃ w : W, w ≠ aW := by
        by_contra h
        push Not at h
        have : Fintype.card W ≤ 1 := by
          have : Subsingleton W := ⟨fun x y => (h x).trans (h y).symm⟩
          exact Fintype.card_le_one_iff_subsingleton.2 this
        omega
      obtain ⟨w, hw⟩ := hne_W
      obtain ⟨p⟩ := hH_conn aW w
      cases p with
      | nil => exact absurd rfl hw
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨z, haz⟩ := hex_z
    have hdeg_H : ∀ v : W, v ≠ aW → 3 ≤ (H.neighborSet v).ncard := by
      intro v hvaW
      have hv_ne_a : v.1 ≠ a := fun h => hvaW (Subtype.ext h)
      have hmaps : ∀ u ∈ G.neighborSet v.1, π u ∈ H.neighborSet v := by
        intro u hu
        have hvπ : π v.1 = v := by simp [π, v.2]
        rcases hπ_adj hu with heq | hadj
        · exfalso
          rw [hvπ] at heq
          by_cases hub : u = b
          · subst hub; simp only [π, dif_pos rfl] at heq; exact hvaW heq
          · simp only [π, dif_neg hub] at heq
            exact G.loopless.irrefl u (by have hvu : v.1 = u := congrArg Subtype.val heq; rw [hvu] at hu; exact hu)
        · rwa [hvπ] at hadj
      have hinj : Set.InjOn π (G.neighborSet v.1) := by
        intro u1 hu1 u2 hu2 heq
        by_cases h1b : u1 = b <;> by_cases h2b : u2 = b
        · exact h1b.trans h2b.symm
        · simp only [π, dif_pos h1b, dif_neg h2b, aW] at heq
          have hu2a : u2 = a := (congrArg Subtype.val heq).symm
          rw [h1b] at hu1; rw [hu2a] at hu2
          exact absurd hu1.symm (htri v.1 hv_ne_a v.2 hu2.symm)
        · simp only [π, dif_neg h1b, dif_pos h2b, aW] at heq
          have hu1a : u1 = a := congrArg Subtype.val heq
          rw [hu1a] at hu1; rw [h2b] at hu2
          exact absurd hu2.symm (htri v.1 hv_ne_a v.2 hu1.symm)
        · simp only [π, dif_neg h1b, dif_neg h2b] at heq
          exact congrArg Subtype.val heq
      calc 3 ≤ (G.neighborSet v.1).ncard := hdeg v.1 hv_ne_a v.2
        _ = (π '' G.neighborSet v.1).ncard := (hinj.ncard_image).symm
        _ ≤ (H.neighborSet v).ncard := Set.ncard_le_ncard (Set.image_subset_iff.2 hmaps)
    have hH_almost : HasAlmostMinDeg3 W H :=
      ⟨hW_ge4, hH_conn, aW, z, haz, fun v hv _ => hdeg_H v hv⟩
    obtain ⟨B, hB, hBdisj, hBadj⟩ := ih (Fintype.card W) hW_lt W H rfl hH_almost
    -- Lift B from H = G / ab to G via π ⁻¹' (B i).
    let B' : Fin 4 → Set V := fun i => π ⁻¹' B i
    refine ⟨B', ?_, ?_, ?_⟩
    · intro i
      obtain ⟨u0, hu0⟩ := (hB i).1
      have hne : (B' i).Nonempty := ⟨u0.1, by show π u0.1 ∈ B i; simpa [π, u0.2] using hu0⟩
      refine ⟨hne, ?_⟩
      -- Any H-edge inside B i lifts to a G-walk inside B' i.
      have h_edge_lift : ∀ {x y : V} (hx : x ∈ B' i) (hy : y ∈ B' i),
          (π x = π y ∨ H.Adj (π x) (π y)) →
          (G.induce (B' i)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hx hy hrel
        rcases hrel with heq | ⟨_, h⟩
        · by_cases hxy : x = y
          · subst hxy; exact SimpleGraph.Reachable.refl _
          · by_cases hxb : x = b
            · have hyb : y ≠ b := by rw [← hxb]; exact Ne.symm hxy
              simp only [π, dif_pos hxb, dif_neg hyb, aW] at heq
              have hya : y = a := (congrArg Subtype.val heq).symm
              exact SimpleGraph.Adj.reachable (show G.Adj x y by rw [hxb, hya]; exact hab.symm)
            · have hyb : y = b := by
                by_contra hyb'
                simp only [π, dif_neg hxb, dif_neg hyb'] at heq
                exact hxy (congrArg Subtype.val heq)
              simp only [π, dif_neg hxb, dif_pos hyb, aW] at heq
              have hxa : x = a := congrArg Subtype.val heq
              exact SimpleGraph.Adj.reachable (show G.Adj x y by rw [hxa, hyb]; exact hab)
        · -- Extract a G-edge between fibers of π x and π y inside B' i.
          have hb_mem : aW ∈ B i → b ∈ B' i := fun ha => by
            show π b ∈ B i; simpa [π, aW] using ha
          have h_fiber : ∀ {z : V} (hz : z ∈ B' i),
              (G.induce (B' i)).Reachable ⟨z, hz⟩ ⟨(π z).1, by
                show π (π z).1 ∈ B i
                have hz' : π z ∈ B i := hz
                simpa [π, (π z).2] using hz'⟩ := by
            intro z hz
            by_cases hzb : z = b
            · exact SimpleGraph.Adj.reachable (show G.Adj z (π z).1 by
                simp only [π, dif_pos hzb, aW]; rw [hzb]; exact hab.symm)
            · have hsubeq : (⟨z, hz⟩ : B' i) = ⟨(π z).1, by
                  show π (π z).1 ∈ B i
                  have hz' : π z ∈ B i := hz
                  simpa [π, (π z).2] using hz'⟩ :=
                Subtype.ext (by simp [π, hzb])
              exact hsubeq ▸ SimpleGraph.Reachable.refl _
          have hx' : (π x).1 ∈ B' i := by
            show π (π x).1 ∈ B i; have hx0 : π x ∈ B i := hx; simpa [π, (π x).2] using hx0
          have hy' : (π y).1 ∈ B' i := by
            show π (π y).1 ∈ B i; have hy0 : π y ∈ B i := hy; simpa [π, (π y).2] using hy0
          have hmid : (G.induce (B' i)).Reachable ⟨(π x).1, hx'⟩ ⟨(π y).1, hy'⟩ := by
            rcases h with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact SimpleGraph.Adj.reachable (show G.Adj (π x).1 (π y).1 from hG)
            · have haBi : aW ∈ B i := (Subtype.ext h1 : π x = aW) ▸ hx
              have h1' : (G.induce (B' i)).Adj ⟨(π x).1, hx'⟩ ⟨b, hb_mem haBi⟩ :=
                show G.Adj (π x).1 b by rw [h1]; exact hab
              have h2' : (G.induce (B' i)).Adj ⟨b, hb_mem haBi⟩ ⟨(π y).1, hy'⟩ := h2
              exact h1'.reachable.trans h2'.reachable
            · have haBi : aW ∈ B i := (Subtype.ext h1 : π y = aW) ▸ hy
              have h1' : (G.induce (B' i)).Adj ⟨(π x).1, hx'⟩ ⟨b, hb_mem haBi⟩ := h2.symm
              have h2' : (G.induce (B' i)).Adj ⟨b, hb_mem haBi⟩ ⟨(π y).1, hy'⟩ :=
                show G.Adj b (π y).1 by rw [h1]; exact hab.symm
              exact h1'.reachable.trans h2'.reachable
          exact (h_fiber hx).trans (hmid.trans (h_fiber hy).symm)
      have h_walk_lift : ∀ {u v : B i} (p : (H.induce (B i)).Walk u v),
          (G.induce (B' i)).Reachable
            ⟨u.1.1, by show π u.1.1 ∈ B i; simp [π, u.1.2, u.2]⟩
            ⟨v.1.1, by show π v.1.1 ∈ B i; simp [π, v.1.2, v.2]⟩ := by
        intro u v p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u1 u2 u3 h12 _ ihp =>
          have h1' : u1.1.1 ∈ B' i := by show π u1.1.1 ∈ B i; simp [π, u1.1.2, u1.2]
          have h2' : u2.1.1 ∈ B' i := by show π u2.1.1 ∈ B i; simp [π, u2.1.2, u2.2]
          have hrel : H.Adj (π u1.1.1) (π u2.1.1) := by simpa [π, u1.1.2, u2.1.2] using h12
          exact (h_edge_lift h1' h2' (Or.inr hrel)).trans ihp
      refine mk_connected' ⟨u0.1, by show π u0.1 ∈ B i; simpa [π, u0.2] using hu0⟩ ?_
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have hx_π : π x ∈ B i := hx
      have hy_π : π y ∈ B i := hy
      have hx1 : (π x).1 ∈ B' i := by show π (π x).1 ∈ B i; simpa [π, (π x).2] using hx_π
      have hy1 : (π y).1 ∈ B' i := by show π (π y).1 ∈ B i; simpa [π, (π y).2] using hy_π
      have hfx : (G.induce (B' i)).Reachable ⟨x, hx⟩ ⟨(π x).1, hx1⟩ :=
        h_edge_lift hx hx1 (Or.inl (by simp [π, (π x).2]))
      have hfy : (G.induce (B' i)).Reachable ⟨y, hy⟩ ⟨(π y).1, hy1⟩ :=
        h_edge_lift hy hy1 (Or.inl (by simp [π, (π y).2]))
      obtain ⟨p⟩ := (hB i).2 ⟨π x, hx_π⟩ ⟨π y, hy_π⟩
      exact hfx.trans ((h_walk_lift p).trans hfy.symm)
    · intro i j hij
      exact (hBdisj i j hij).preimage π
    · intro i j hij
      obtain ⟨u, hu, v, hv, _, hrel⟩ := hBadj i j hij
      rcases hrel with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨u.1, by show π u.1 ∈ B i; simpa [π, u.2] using hu,
               v.1, by show π v.1 ∈ B j; simpa [π, v.2] using hv, hG⟩
      · have haBi : aW ∈ B i := (Subtype.ext h1 : u = aW) ▸ hu
        exact ⟨b, by show π b ∈ B i; simpa [π, aW] using haBi,
               v.1, by show π v.1 ∈ B j; simpa [π, v.2] using hv, h2⟩
      · have haBj : aW ∈ B j := (Subtype.ext h1 : v = aW) ▸ hv
        exact ⟨u.1, by show π u.1 ∈ B i; simpa [π, u.2] using hu,
               b, by show π b ∈ B j; simpa [π, aW] using haBj, h2.symm⟩

end DiracK4Minor

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1.H1 := by
  intro V _ G _ hconn hdeg
  classical
  have hdeg_ncard : ∀ v : V, 3 ≤ (G.neighborSet v).ncard := by
    intro v
    have heq : (G.neighborSet v).ncard = (Finset.univ.filter (fun u => G.Adj v u)).card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext u
      simp [SimpleGraph.mem_neighborSet]
    rw [heq]
    exact hdeg v
  obtain ⟨a⟩ := hconn.nonempty
  have h_ex_b : ∃ b : V, G.Adj a b := by
    have hne : (G.neighborSet a).Nonempty := Set.nonempty_of_ncard_ne_zero (by have := hdeg_ncard a; omega)
    exact hne
  obtain ⟨b, hab⟩ := h_ex_b
  have hge4 : 4 ≤ Fintype.card V := by
    have hsub : G.neighborSet a ⊆ ({a}ᶜ : Set V) := fun z hz hza => G.loopless.irrefl a (hza ▸ hz)
    have h1 : 3 ≤ ({a}ᶜ : Set V).ncard := (hdeg_ncard a).trans (Set.ncard_le_ncard hsub)
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card] at h1
    omega
  exact dirac_strong (Fintype.card V) V G rfl ⟨hge4, hconn, a, b, hab, fun v _ _ => hdeg_ncard v⟩
