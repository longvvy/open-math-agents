import OMAReductions.R_Erdos626_erdos_626_variants_h_even_conjecture_R3

-- Proof of Erdos626.erdos_626.variants.h_even_conjecture.R3.H1
-- Credit: @longvvy

/-!
# Finite Moore bound for greedy colouring

If every vertex in a nonempty set `T ⊆ Fin n` has at least `d + 1` neighbours in `T`, and `G` has
egirth strictly greater than `2k`, then the BFS layers in `T` rooted at any `r ∈ T` satisfy
`|layer 1| ≥ d + 1` and `|layer (m + 1)| ≥ d * |layer m|` for `1 ≤ m < k`.
Thus `d^k < (d + 1) * d^(k - 1) ≤ |layer k| ≤ n`, contradicting `n ≤ d^k`.
-/

namespace OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3

private lemma first_inter {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b v : V}
    (p : G.Walk a v) (q : G.Walk b v) :
    ∃ (x : V) (hxp : x ∈ p.support) (_hxq : x ∈ q.support),
      ∀ y ∈ (p.takeUntil x hxp).support, y ∈ q.support → y = x := by
  induction p with
  | nil =>
    exact ⟨_, SimpleGraph.Walk.start_mem_support _, SimpleGraph.Walk.end_mem_support q,
      fun y hy _ => by simpa using hy⟩
  | @cons a c v h p' ih =>
    by_cases ha : a ∈ q.support
    · refine ⟨a, SimpleGraph.Walk.start_mem_support _, ha, fun y hy _ => ?_⟩
      simpa [SimpleGraph.Walk.takeUntil] using hy
    · obtain ⟨x, hxp', hxq, hmin⟩ := ih q
      have hne : a ≠ x := fun heq => ha (heq ▸ hxq)
      refine ⟨x, List.mem_cons_of_mem a hxp', hxq, fun y hy hyq => ?_⟩
      rw [SimpleGraph.Walk.takeUntil_cons hxp' hne] at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (ha hyq).elim
      · exact hmin y hy' hyq

private lemma no_distinct_paths {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hno : ∀ v (w : G.Walk v v), w.IsCycle → 2 * k < w.length)
    {u v : V} (p q : G.Walk u v) (hp : p.IsPath) (hq : q.IsPath)
    (hlen : p.length + q.length ≤ 2 * k) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons h q' =>
      have hnd := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact (hnd.1 (SimpleGraph.Walk.end_mem_support q')).elim
  | @cons u a v h₁ p' ih =>
    cases q with
    | nil =>
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact (hnd.1 (SimpleGraph.Walk.end_mem_support p')).elim
    | @cons _ b _ h₂ q' =>
      have hp' : p'.IsPath := hp.of_cons
      have hq' : q'.IsPath := hq.of_cons
      have hu_p' : u ∉ p'.support := by
        have hnd := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hu_q' : u ∉ q'.support := by
        have hnd := hq.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      by_cases hab : a = b
      · subst hab
        have hlen' : p'.length + q'.length ≤ 2 * k := by
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega
        exact congrArg (SimpleGraph.Walk.cons h₁) (ih q' hp' hq' hlen')
      · exfalso
        obtain ⟨x, hxp, hxq, hmin⟩ := first_inter p' q'
        let p₁ : G.Walk a x := p'.takeUntil x hxp
        let q₁ : G.Walk b x := q'.takeUntil x hxq
        let c₁ : G.Walk u x := SimpleGraph.Walk.cons h₁ p₁
        let c₂ : G.Walk u x := SimpleGraph.Walk.cons h₂ q₁
        let c : G.Walk u u := c₁.append c₂.reverse
        have hp₁ : p₁.IsPath := hp'.takeUntil hxp
        have hq₁ : q₁.IsPath := hq'.takeUntil hxq
        have hp₁_sub : ∀ y ∈ p₁.support, y ∈ p'.support :=
          fun y hy => SimpleGraph.Walk.support_takeUntil_subset_support p' hxp hy
        have hq₁_sub : ∀ y ∈ q₁.support, y ∈ q'.support :=
          fun y hy => SimpleGraph.Walk.support_takeUntil_subset_support q' hxq hy
        have hu_p₁ : u ∉ p₁.support := fun h => hu_p' (hp₁_sub u h)
        have hu_q₁ : u ∉ q₁.support := fun h => hu_q' (hq₁_sub u h)
        have hc₁ : c₁.IsPath := SimpleGraph.Walk.IsPath.cons hp₁ hu_p₁
        have hc₂ : c₂.IsPath := SimpleGraph.Walk.IsPath.cons hq₁ hu_q₁
        have hc_ne : c ≠ SimpleGraph.Walk.nil := by
          intro h
          have : c.length = 0 := by simp [h]
          simp only [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
            c₁, c₂, SimpleGraph.Walk.length_cons] at this
          omega
        have hrev_tail_eq : c₂.reverse.support.tail = q₁.support.reverse.tail ++ [u] := by
          have hne_q : q₁.support.reverse ≠ [] := by simp
          rw [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons, List.reverse_cons]
          exact List.tail_append_of_ne_nil hne_q
        have hrev_nd : q₁.support.reverse.Nodup := List.nodup_reverse.mpr hq₁.support_nodup
        have hx_not_rev_tail : x ∉ q₁.support.reverse.tail := by
          have hlast : q₁.support.getLast (SimpleGraph.Walk.support_ne_nil q₁) = x :=
            SimpleGraph.Walk.getLast_support q₁
          have hcons : q₁.support.reverse = x :: q₁.support.reverse.tail := by
            cases hr : q₁.support.reverse with
            | nil => exact absurd hr (by simp)
            | cons hd tl =>
              have hhd : x = hd := by
                have := congrArg List.head? hr
                rw [List.head?_reverse,
                  List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil q₁), hlast] at this
                exact Option.some.inj this
              subst hhd
              rfl
          rw [hcons] at hrev_nd
          exact (List.nodup_cons.mp hrev_nd).1
        have hnd_tail : c.support.tail.Nodup := by
          rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.cons_append,
            List.tail_cons, hrev_tail_eq]
          rw [List.nodup_append]
          refine ⟨hp₁.support_nodup, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hrev_nd.tail, List.nodup_singleton u, ?_⟩
            intro y hy z hz heq
            subst heq
            rw [List.mem_singleton] at hz
            subst hz
            exact hu_q₁ (List.mem_reverse.mp (List.mem_of_mem_tail hy))
          · intro y hyp z hzr heq
            subst heq
            rcases List.mem_append.mp hzr with hyq | hyu
            · have hy_eq : y = x :=
                hmin y hyp (hq₁_sub y (List.mem_reverse.mp (List.mem_of_mem_tail hyq)))
              exact hx_not_rev_tail (hy_eq ▸ hyq)
            · rw [List.mem_singleton] at hyu
              subst hyu
              exact hu_p₁ hyp
        have htrail : c.IsTrail := by
          rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_append, List.nodup_append]
          refine ⟨hc₁.isTrail.edges_nodup, hc₂.reverse.isTrail.edges_nodup, ?_⟩
          intro e he₁ f hf₂ heq
          subst heq
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hf₂
          induction e using Sym2.ind with
          | _ y z =>
            have hy₁ := SimpleGraph.Walk.fst_mem_support_of_mem_edges c₁ he₁
            have hz₁ := SimpleGraph.Walk.snd_mem_support_of_mem_edges c₁ he₁
            have hy₂ := SimpleGraph.Walk.fst_mem_support_of_mem_edges c₂ hf₂
            have hz₂ := SimpleGraph.Walk.snd_mem_support_of_mem_edges c₂ hf₂
            have hne_yz : y ≠ z := (SimpleGraph.Walk.adj_of_mem_edges c₁ he₁).ne
            have hmem_ux : ∀ t ∈ c₁.support, t ∈ c₂.support → t = u ∨ t = x := by
              intro t ht₁ ht₂
              rcases List.mem_cons.mp ht₁ with rfl | ht₁'
              · exact Or.inl rfl
              · rcases List.mem_cons.mp ht₂ with rfl | ht₂'
                · exact Or.inl rfl
                · exact Or.inr (hmin t ht₁' (hq₁_sub t ht₂'))
            have hux_eq : s(y, z) = s(u, x) := by
              rcases hmem_ux y hy₁ hy₂ with rfl | rfl <;>
              rcases hmem_ux z hz₁ hz₂ with rfl | rfl
              · exact absurd rfl hne_yz
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl hne_yz
            rw [hux_eq] at he₁ hf₂
            have hxa : x = a := by
              rw [SimpleGraph.Walk.edges_cons] at he₁
              rcases List.mem_cons.mp he₁ with h | h
              · rcases Sym2.eq_iff.mp h with ⟨_, hxa⟩ | ⟨hxu, _⟩
                · exact hxa
                · exact absurd (by simp [hxu] : u ∈ p₁.support) hu_p₁
              · exact absurd (SimpleGraph.Walk.fst_mem_support_of_mem_edges p₁ h) hu_p₁
            have hxb : x = b := by
              rw [SimpleGraph.Walk.edges_cons] at hf₂
              rcases List.mem_cons.mp hf₂ with h | h
              · rcases Sym2.eq_iff.mp h with ⟨_, hxb⟩ | ⟨hxu, _⟩
                · exact hxb
                · exact absurd (by simp [hxu] : u ∈ q₁.support) hu_q₁
              · exact absurd (SimpleGraph.Walk.fst_mem_support_of_mem_edges q₁ h) hu_q₁
            exact hab (hxa.symm.trans hxb)
        have hcyc : c.IsCycle :=
          { edges_nodup := htrail.edges_nodup
            ne_nil := hc_ne
            support_nodup := hnd_tail }
        have hgt := hno u c hcyc
        have hle₁ : p₁.length ≤ p'.length := SimpleGraph.Walk.length_takeUntil_le_length p' hxp
        have hle₂ : q₁.length ≤ q'.length := SimpleGraph.Walk.length_takeUntil_le_length q' hxq
        simp only [c, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
          c₁, c₂, SimpleGraph.Walk.length_cons] at hgt
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega

private lemma getVert_concat_length {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (h : G.Adj b c) : (p.concat h).getVert p.length = b := by
  induction p with
  | nil => rfl
  | cons _ p' ih => exact ih h

private lemma no_short_cycle_of_egirth {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hg : ((2 * k : ℕ) : ℕ∞) < G.egirth) {v : V} (w : G.Walk v v) (hw : w.IsCycle) :
    2 * k < w.length := by
  have hle : G.egirth ≤ (w.length : ℕ∞) := SimpleGraph.le_egirth.mp (le_refl G.egirth) v w hw
  exact_mod_cast lt_of_lt_of_le hg hle

end OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3.H1 := by
  classical
  intro k n d hk hn G hg T hT
  by_contra hbad
  push Not at hbad
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hn0 : n = 0 := by
      have : 0 ^ k = 0 := zero_pow (by omega)
      omega
    subst hn0
    obtain ⟨r, _⟩ := hT
    exact r.elim0
  have hno : ∀ v (w : G.Walk v v), w.IsCycle → 2 * k < w.length :=
    fun v w hw => OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3.no_short_cycle_of_egirth hg w hw
  obtain ⟨r, hr⟩ := hT
  let layer (m : ℕ) : Finset (Fin n) :=
    Finset.univ.filter fun v =>
      ∃ p : G.Walk r v, p.IsPath ∧ p.length = m ∧ ∀ x ∈ p.support, x ∈ T
  have hmem_layer {m v} : v ∈ layer m ↔
      ∃ p : G.Walk r v, p.IsPath ∧ p.length = m ∧ ∀ x ∈ p.support, x ∈ T := by
    simp [layer]
  have hlayer_sub_T {m} : layer m ⊆ T := by
    intro v hv
    obtain ⟨p, _, _, hpT⟩ := hmem_layer.mp hv
    exact hpT v (SimpleGraph.Walk.end_mem_support p)
  have hlayer1 : d + 1 ≤ (layer 1).card := by
    have hsub : T.filter (G.Adj r) ⊆ layer 1 := by
      intro u hu
      obtain ⟨huT, hru⟩ := Finset.mem_filter.mp hu
      refine hmem_layer.mpr ⟨SimpleGraph.Walk.cons hru .nil, ?_, by simp, ?_⟩
      · exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simpa using hru.ne)
      · intro x hx
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption
    exact (Nat.succ_le_of_lt (hbad r hr)).trans (Finset.card_le_card hsub)
  have hstep : ∀ m, 1 ≤ m → m < k → d * (layer m).card ≤ (layer (m + 1)).card := by
    intro m hm hmk
    let child (v : Fin n) : Finset (Fin n) := (T.filter (G.Adj v)) \ layer (m - 1)
    have hchild_card : ∀ v ∈ layer m, d ≤ (child v).card := by
      intro v hv
      obtain ⟨p, hp, hplen, hpT⟩ := hmem_layer.mp hv
      let w := p.getVert (m - 1)
      have hsub : (T.filter (G.Adj v)).erase w ⊆ child v := by
        intro u hu
        obtain ⟨hne_w, huF⟩ := Finset.mem_erase.mp hu
        obtain ⟨huT, hvu⟩ := Finset.mem_filter.mp huF
        refine Finset.mem_sdiff.mpr ⟨huF, ?_⟩
        intro hu_prev
        obtain ⟨q, hq, hqlen, _⟩ := hmem_layer.mp hu_prev
        have hv_not_q : v ∉ q.support := by
          intro hvq
          let q₁ := q.takeUntil v hvq
          have hq₁_le : q₁.length ≤ m - 1 :=
            (SimpleGraph.Walk.length_takeUntil_le_length q hvq).trans (by omega)
          have heq : q₁ = p :=
            OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3.no_distinct_paths
              hno q₁ p (hq.takeUntil hvq) hp (by omega)
          have := congrArg SimpleGraph.Walk.length heq
          omega
        let q' : G.Walk r v := q.concat hvu.symm
        have hq' : q'.IsPath := hq.concat hv_not_q hvu.symm
        have hq'len : q'.length = m := by
          simp only [q', SimpleGraph.Walk.length_concat, hqlen]
          omega
        have heq : q' = p :=
          OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3.no_distinct_paths
            hno q' p hq' hp (by omega)
        have hget : q'.getVert (m - 1) = u := by
          have : q'.getVert q.length = u :=
            OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3.getVert_concat_length q hvu.symm
          simpa [hqlen] using this
        rw [heq] at hget
        exact hne_w hget.symm
      have hdeg := hbad v (hlayer_sub_T hv)
      have hcard_erase : (T.filter (G.Adj v)).card - 1 ≤ ((T.filter (G.Adj v)).erase w).card :=
        Finset.pred_card_le_card_erase
      have hle1 : d ≤ (T.filter (G.Adj v)).card - 1 := by omega
      exact hle1.trans (hcard_erase.trans (Finset.card_le_card hsub))
    have hnot_mem_p : ∀ {v u} (p : G.Walk r v), p.IsPath → p.length = m →
        (∀ x ∈ p.support, x ∈ T) → G.Adj v u → u ∉ layer (m - 1) → u ∉ p.support := by
      intro v u p hp hplen hpT hvu hu_not_prev hup
      let p₁ := p.takeUntil u hup
      have hsplit : p₁.append (p.dropUntil u hup) = p := SimpleGraph.Walk.take_spec p hup
      have hp₂_eq : p.dropUntil u hup = SimpleGraph.Walk.cons hvu.symm .nil := by
        refine OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3.no_distinct_paths
          hno (p.dropUntil u hup) _ (hp.dropUntil hup)
          (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simpa using hvu.ne.symm)) ?_
        have := SimpleGraph.Walk.length_dropUntil_le_length p hup
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
        omega
      have hp₁len : p₁.length = m - 1 := by
        have : p₁.length + (p.dropUntil u hup).length = p.length := by
          rw [← SimpleGraph.Walk.length_append, hsplit]
        simp only [hp₂_eq, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
        omega
      exact hu_not_prev (hmem_layer.mpr ⟨p₁, hp.takeUntil hup, hp₁len,
        fun x hx => hpT x (SimpleGraph.Walk.support_takeUntil_subset_support p hup hx)⟩)
    have hdisj : Set.PairwiseDisjoint (↑(layer m) : Set (Fin n)) child := by
      intro v₁ hv₁ v₂ hv₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      obtain ⟨p₁, hp₁, hp₁len, hp₁T⟩ := hmem_layer.mp hv₁
      obtain ⟨p₂, hp₂, hp₂len, hp₂T⟩ := hmem_layer.mp hv₂
      obtain ⟨hu₁F, hu_not_prev⟩ := Finset.mem_sdiff.mp hu₁
      obtain ⟨hu₂F, _⟩ := Finset.mem_sdiff.mp hu₂
      obtain ⟨_, hv₁u⟩ := Finset.mem_filter.mp hu₁F
      obtain ⟨_, hv₂u⟩ := Finset.mem_filter.mp hu₂F
      have hu_not_p₁ := hnot_mem_p p₁ hp₁ hp₁len hp₁T hv₁u hu_not_prev
      have hu_not_p₂ := hnot_mem_p p₂ hp₂ hp₂len hp₂T hv₂u hu_not_prev
      have heq : p₁.concat hv₁u = p₂.concat hv₂u :=
        OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3.no_distinct_paths
          hno (p₁.concat hv₁u) (p₂.concat hv₂u) (hp₁.concat hu_not_p₁ hv₁u)
          (hp₂.concat hu_not_p₂ hv₂u) (by simp [hp₁len, hp₂len]; omega)
      have hv₁_eq : (p₁.concat hv₁u).getVert m = v₁ := by
        have := OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3.getVert_concat_length p₁ hv₁u
        simpa [hp₁len] using this
      have hv₂_eq : (p₂.concat hv₂u).getVert m = v₂ := by
        have := OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R3.getVert_concat_length p₂ hv₂u
        simpa [hp₂len] using this
      rw [heq] at hv₁_eq
      exact hne (hv₁_eq.symm.trans hv₂_eq)
    have hbiU_sub : (layer m).biUnion child ⊆ layer (m + 1) := by
      intro u hu
      obtain ⟨v, hv, huc⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨p, hp, hplen, hpT⟩ := hmem_layer.mp hv
      obtain ⟨huF, hu_not_prev⟩ := Finset.mem_sdiff.mp huc
      obtain ⟨huT, hvu⟩ := Finset.mem_filter.mp huF
      have hu_not_p := hnot_mem_p p hp hplen hpT hvu hu_not_prev
      refine hmem_layer.mpr ⟨p.concat hvu, hp.concat hu_not_p hvu, by simp [hplen], ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.support_concat] at hx
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hpT x hx'
      · rw [List.mem_singleton] at hx'
        subst hx'
        exact huT
    calc
      d * (layer m).card = ∑ _v ∈ layer m, d := by simp [mul_comm]
      _ ≤ ∑ v ∈ layer m, (child v).card := Finset.sum_le_sum hchild_card
      _ = ((layer m).biUnion child).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (layer (m + 1)).card := Finset.card_le_card hbiU_sub
  have hind : ∀ m, 1 ≤ m → m ≤ k → (d + 1) * d ^ (m - 1) ≤ (layer m).card := by
    intro m hm hmk
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simpa using hlayer1
      · have ih' := ih (by omega) (by omega)
        have hs := hstep (m + 1) (by omega) (by omega)
        have hpow : (d + 1) * d ^ (m + 1) = d * ((d + 1) * d ^ m) := by ring
        calc
          (d + 1) * d ^ (m + 1 + 1 - 1) = d * ((d + 1) * d ^ (m + 1 - 1)) := by
            simpa using hpow
          _ ≤ d * (layer (m + 1)).card := Nat.mul_le_mul_left d ih'
          _ ≤ (layer (m + 1 + 1)).card := hs
  have hlarge : (d + 1) * d ^ (k - 1) ≤ n := by
    calc
      (d + 1) * d ^ (k - 1) ≤ (layer k).card := hind k hk (le_refl k)
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hpow_eq : d * d ^ (k - 1) = d ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ, mul_comm]
  have hpow_pos : 0 < d ^ (k - 1) := Nat.pow_pos (by omega)
  have hstrict : d ^ k < (d + 1) * d ^ (k - 1) := by
    rw [add_mul, one_mul, hpow_eq]
    omega
  omega
