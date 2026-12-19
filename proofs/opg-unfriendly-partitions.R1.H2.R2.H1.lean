import OMAReductions.R_opg_unfriendly_partitions_R1_H2_R2
-- Credit: @longvvy

/-!
We strengthen the prescribed-colour compactness argument from the reduction.
No finite recolouring off the boundary should increase the cut. Flip all
exceptional vertices with only finitely many opposite neighbours at once.
The gain possible from a finite repair is now bounded by twice the number
of previously cut edges incident to those vertices. A best finite repair
therefore exists, and preserves all infinite sets of opposite neighbours.
-/

namespace UnfriendlyFiniteBoundary

open OMA.UnfriendlyBoundary

variable {V : Type} {G : SimpleGraph V} {F : Set V}

/-- A finite set of free vertices together with a finite set of edges
containing their stars. Extra edges are allowed. -/
structure Region (G : SimpleGraph V) (F : Set V) where
  verts : Finset V
  edges : Finset (Sym2 V)
  free : ∀ v ∈ verts, v ∉ F
  valid : ∀ e ∈ edges, e ∈ G.edgeSet
  covers : ∀ v ∈ verts, ∀ w, G.Adj v w → s(v, w) ∈ edges

def emptyRegion (G : SimpleGraph V) (F : Set V) : Region G F :=
  ⟨∅, ∅, by simp, by simp, by simp⟩

def Region.Change (P : Region G F) (c d : V → Bool) : Prop :=
  ∀ v ∉ P.verts, d v = c v

def mono (c : V → Bool) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun v w => if c v = c w then 1 else 0, by
    intro v w
    simp only [eq_comm (a := c v) (b := c w)]⟩

def cost (E : Finset (Sym2 V)) (c : V → Bool) : ℤ :=
  ∑ e ∈ E, mono c e

theorem cost_continuous (E : Finset (Sym2 V)) : Continuous (cost E) := by
  apply continuous_finsetSum (f := fun e c => mono c e)
  intro e _
  induction e using Sym2.ind with
  | h v w =>
    let f (p : Bool × Bool) : ℤ := if p.1 = p.2 then 1 else 0
    have proj : Continuous (fun c : V → Bool => (c v, c w)) :=
      (continuous_apply v).prodMk (continuous_apply w)
    exact (continuous_of_discreteTopology (f := f)).comp proj

/-- The gain of a change can be computed on any larger set of edges. -/
theorem gain_enlarge {P : Region G F} {c d : V → Bool} (hd : P.Change c d)
    {E : Finset (Sym2 V)} (sub : P.edges ⊆ E) (valid : ∀ e ∈ E, e ∈ G.edgeSet) :
    cost P.edges c - cost P.edges d = cost E c - cost E d := by
  unfold cost
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_subset sub
  intro e he hn
  have ha := valid e he
  clear he
  induction e using Sym2.ind with
  | h v w =>
    change G.Adj v w at ha
    have hv := hd v (fun h => hn (P.covers v h w ha))
    have hw := hd w (fun h => hn (by rw [Sym2.eq_swap]; exact P.covers w h v ha.symm))
    simp [mono, hv, hw]

def Stable (G : SimpleGraph V) (F : Set V) (c : V → Bool) : Prop :=
  ∀ (P : Region G F) (d : V → Bool), P.Change c d → cost P.edges c ≤ cost P.edges d

/-- Compactness, imposing optimality against every finite change. -/
theorem stable_extension (G : SimpleGraph V) (F : Set V) (seed : V → Bool) :
    ∃ c, Set.EqOn c seed F ∧ Stable G F c := by
  classical
  let C : Set (V → Bool) := ⋂ v : F, {c | c v = seed v}
  have closedC : IsClosed C :=
    isClosed_iInter fun v => isClosed_eq (continuous_apply (v : V)) continuous_const
  have seedC : seed ∈ C := Set.mem_iInter.mpr fun _ => rfl
  let patch (P : Region G F) (d c : V → Bool) (v : V) :=
    if v ∈ P.verts then d v else c v
  have cont (P : Region G F) (d : V → Bool) : Continuous (patch P d) := by
    apply continuous_pi
    intro v
    by_cases h : v ∈ P.verts
    · simpa only [patch, if_pos h] using
        (continuous_const : Continuous (fun _ : V → Bool => d v))
    · simpa only [patch, if_neg h] using (continuous_apply (A := fun _ : V => Bool) v)
  let K (P : Region G F) := C ∩ ⋂ d : V → Bool,
    {c | cost P.edges c ≤ cost P.edges (patch P d c)}
  have closed (P : Region G F) : IsClosed (K P) :=
    closedC.inter (isClosed_iInter fun d =>
      isClosed_le (cost_continuous P.edges) ((cost_continuous P.edges).comp (cont P d)))
  have finite (S : Finset (Region G F)) : (⋂ P ∈ S, K P).Nonempty := by
    let E := S.biUnion Region.edges
    have valid (e) (he : e ∈ E) : e ∈ G.edgeSet := by
      obtain ⟨P, _, hp⟩ := Finset.mem_biUnion.mp he
      exact P.valid e hp
    obtain ⟨c, hc, best⟩ := closedC.isCompact.exists_isMinOn ⟨seed, seedC⟩
      (cost_continuous E).continuousOn
    refine ⟨c, Set.mem_iInter₂.mpr fun P hp => ⟨hc, Set.mem_iInter.mpr fun d => ?_⟩⟩
    have hpatch : patch P d c ∈ C := by
      refine Set.mem_iInter.mpr fun v => ?_
      have hv : (v : V) ∉ P.verts := fun h => P.free v h v.prop
      change patch P d c v = seed v
      rw [show patch P d c v = c v from if_neg hv]
      exact Set.mem_iInter.mp hc v
    have hd : P.Change c (patch P d c) := fun _ h => if_neg h
    have sub : P.edges ⊆ E := fun e he => Finset.mem_biUnion.mpr ⟨P, hp, he⟩
    change cost P.edges c ≤ cost P.edges (patch P d c)
    rw [← sub_nonpos, gain_enlarge hd sub valid, sub_nonpos]
    exact best hpatch
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty closed finite
  have all := Set.mem_iInter.mp hc
  refine ⟨c, fun v hv => Set.mem_iInter.mp (all (emptyRegion G F)).1 ⟨v, hv⟩, ?_⟩
  intro P d hd
  have heq : patch P d c = d := by
    funext v
    by_cases h : v ∈ P.verts
    · exact if_pos h
    · exact (if_neg h).trans (hd v h).symm
  have h : cost P.edges c ≤ cost P.edges (patch P d c) := Set.mem_iInter.mp (all P).2 d
  rwa [heq] at h

/-- A bounded integral gain has a maximizer. Any further improvement
would also be a finite change of the original colouring. -/
theorem best_repair (c : V → Bool) (M : ℤ)
    (bound : ∀ (P : Region G F) (d : V → Bool), P.Change c d →
      cost P.edges c - cost P.edges d ≤ M) :
    ∃ (P : Region G F) (d : V → Bool), P.Change c d ∧ Stable G F d := by
  classical
  let A (z : ℤ) := ∃ (P : Region G F) (d : V → Bool), P.Change c d ∧
    cost P.edges c - cost P.edges d = z
  have bdd : ∃ m, ∀ z, A z → z ≤ m := by
    refine ⟨M, ?_⟩
    rintro _ ⟨P, d, hd, rfl⟩
    exact bound P d hd
  have ne : ∃ z, A z := ⟨_, emptyRegion G F, c, fun _ _ => rfl, rfl⟩
  obtain ⟨_, ⟨P, d, hd, rfl⟩, best⟩ := Int.exists_greatest_of_bdd bdd ne
  refine ⟨P, d, hd, ?_⟩
  intro Q u hu
  let R : Region G F :=
    { verts := P.verts ∪ Q.verts
      edges := P.edges ∪ Q.edges
      free := fun v h => (Finset.mem_union.mp h).elim (P.free v) (Q.free v)
      valid := fun e h => (Finset.mem_union.mp h).elim (P.valid e) (Q.valid e)
      covers := by
        intro v hv w adj
        rcases Finset.mem_union.mp hv with h | h
        · exact Finset.mem_union_left _ (P.covers v h w adj)
        · exact Finset.mem_union_right _ (Q.covers v h w adj) }
  have hcu : R.Change c u := fun v hv =>
    (hu v (fun h => hv (Finset.mem_union_right _ h))).trans
      (hd v (fun h => hv (Finset.mem_union_left _ h)))
  have hbest := best _ ⟨R, u, hcu, rfl⟩
  have hp : P.edges ⊆ R.edges := Finset.subset_union_left
  have hq : Q.edges ⊆ R.edges := Finset.subset_union_right
  rw [gain_enlarge hd hp R.valid] at hbest
  rw [← sub_nonpos, gain_enlarge hu hq R.valid]
  omega

def Happy (G : SimpleGraph V) (c : V → Bool) (v : V) : Prop :=
  Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
    Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}

/-- On a finite star the cost comparison for a single flip counts exactly
the two classes of neighbours. -/
theorem Stable.happy {c : V → Bool} (h : Stable G F c) (v : V) (hv : v ∉ F)
    (fin : (G.neighborSet v).Finite) : Happy G c v := by
  classical
  let N := fin.toFinset
  have mem (w : V) : w ∈ N ↔ G.Adj v w := fin.mem_toFinset
  let P : Region G F :=
    { verts := {v}
      edges := N.map (Sym2.mkEmbedding v)
      free := by simpa using hv
      valid := by
        intro e he
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp he
        exact (mem w).mp hw
      covers := by
        intro a ha w aw
        obtain rfl := Finset.mem_singleton.mp ha
        exact Finset.mem_map.mpr ⟨w, (mem w).mpr aw, rfl⟩ }
  let d := Function.update c v (!c v)
  have hd : P.Change c d := fun w hw =>
    Function.update_of_ne (fun h => hw (Finset.mem_singleton.mpr h)) _ _
  have cmp := h P d hd
  change (∑ e ∈ N.map (Sym2.mkEmbedding v), mono c e) ≤
    ∑ e ∈ N.map (Sym2.mkEmbedding v), mono d e at cmp
  rw [Finset.sum_map, Finset.sum_map] at cmp
  have flip (w : V) (hw : w ∈ N) : mono d (Sym2.mkEmbedding v w) =
      if c w ≠ c v then 1 else 0 := by
    have ne : w ≠ v := (G.ne_of_adj ((mem w).mp hw)).symm
    change (if d v = d w then (1 : ℤ) else 0) = _
    simp only [d, Function.update_self, Function.update_of_ne ne]
    cases c w <;> cases c v <;> decide
  have same (w : V) : mono c (Sym2.mkEmbedding v w) =
      if c w = c v then 1 else 0 := by
    change (if c v = c w then (1 : ℤ) else 0) = _
    simp only [eq_comm (a := c v) (b := c w)]
  rw [Finset.sum_congr rfl flip] at cmp
  simp only [same, Finset.sum_boole] at cmp
  have card (p : V → Prop) [DecidablePred p] :
      Cardinal.mk {w : V // G.Adj v w ∧ p w} = ((N.filter p).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight (fun w => by simp [mem]))
  unfold Happy
  rw [card (fun w => c w = c v), card (fun w => c w ≠ c v)]
  exact_mod_cast cmp

def opposite (G : SimpleGraph V) (c : V → Bool) (v : V) : Set V :=
  {w | G.Adj v w ∧ c w ≠ c v}

theorem happy_of_infinite [Countable V] {c : V → Bool} {v : V}
    (h : (opposite G c v).Infinite) : Happy G c v := by
  let _ : Infinite {w : V // G.Adj v w ∧ c w ≠ c v} := h.to_subtype
  exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)

open scoped Classical

noncomputable def toggle (A : Set V) (c : V → Bool) (v : V) : Bool :=
  if v ∈ A then !(c v) else c v

def oldCut (G : SimpleGraph V) (c : V → Bool) (A : Set V) : Set (Sym2 V) :=
  ⋃ v ∈ A, (fun w => s(v, w)) '' opposite G c v

theorem mono_bounds (c : V → Bool) (e : Sym2 V) : 0 ≤ mono c e ∧ mono c e ≤ 1 := by
  induction e using Sym2.ind with
  | h v w =>
    by_cases h : c v = c w <;> simp [mono, h]

/-- Only old cut edges touching the flipped set can increase the gain
from the same recolouring. An individual edge costs at most two units. -/
theorem edge_bound (G : SimpleGraph V) (c d : V → Bool) (A : Set V)
    (T : Finset (Sym2 V)) (ht : ∀ e ∈ oldCut G c A, e ∈ T)
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    mono (toggle A c) e - mono d e ≤
      mono c e - mono (toggle A d) e + (if e ∈ T then (2 : ℤ) else 0) := by
  classical
  by_cases ht' : e ∈ T
  · rw [if_pos ht']
    have := mono_bounds (toggle A c) e
    have := mono_bounds d e
    have := mono_bounds c e
    have := mono_bounds (toggle A d) e
    omega
  rw [if_neg ht', add_zero]
  induction e using Sym2.ind with
  | h v w =>
    change G.Adj v w at he
    have left (hv : v ∈ A) : c w = c v := by
      by_contra h
      exact ht' (ht _ (Set.mem_iUnion₂.mpr ⟨v, hv, w, ⟨he, h⟩, rfl⟩))
    have right (hw : w ∈ A) : c v = c w := by
      by_contra h
      exact ht' (ht _ (Set.mem_iUnion₂.mpr ⟨w, hw, v, ⟨he.symm, h⟩, Sym2.eq_swap⟩))
    by_cases hv : v ∈ A
    · by_cases hw : w ∈ A
      · simp [mono, toggle, hv, hw]
      · simp only [mono, Sym2.lift_mk, toggle, if_pos hv, if_neg hw, left hv]
        cases c v <;> cases d v <;> cases d w <;> decide
    · by_cases hw : w ∈ A
      · simp only [mono, Sym2.lift_mk, toggle, if_neg hv, if_pos hw, right hw]
        cases c w <;> cases d v <;> cases d w <;> decide
      · simp [mono, toggle, hv, hw]

theorem repair_after_toggle {c : V → Bool} (hc : Stable G F c) {A : Set V}
    (fin : A.Finite) (few : ∀ v ∈ A, (opposite G c v).Finite) :
    ∃ (P : Region G F) (d : V → Bool), P.Change (toggle A c) d ∧ Stable G F d := by
  have hT : (oldCut G c A).Finite := fin.biUnion fun v hv => (few v hv).image _
  let T := hT.toFinset
  apply best_repair _ (2 * (T.card : ℤ))
  intro P d hd
  have back : P.Change c (toggle A d) := by
    intro v hv
    unfold toggle
    rw [hd v hv]
    by_cases h : v ∈ A <;> simp [toggle, h]
  have hs := hc P _ back
  have hsum := Finset.sum_le_sum (s := P.edges) fun e he =>
    edge_bound G c d A T (fun _ h => hT.mem_toFinset.mpr h) e (P.valid e he)
  have count : (∑ e ∈ P.edges, if e ∈ T then (2 : ℤ) else 0) ≤ 2 * (T.card : ℤ) := by
    have sub : P.edges.filter (· ∈ T) ⊆ T := fun _ h => (Finset.mem_filter.mp h).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card sub) (by decide)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  unfold cost at hs ⊢
  omega

/-- Allow finitely many infinite-degree vertices on the prescribed
boundary to change sides, making them and all free vertices happy. -/
theorem finite_exceptions [Countable V] (G : SimpleGraph V) (F B : Set V)
    (seed : V → Bool) (free : ∀ v ∉ F, (G.neighborSet v).Finite)
    (sub : B ⊆ F) (inf : ∀ v ∈ B, (G.neighborSet v).Infinite) (fin : B.Finite) :
    ∃ d, Set.EqOn d seed (F \ B) ∧ (∀ v ∈ B, Happy G d v) ∧ ∀ v ∉ F, Happy G d v := by
  obtain ⟨c, fix, stable⟩ := stable_extension G F seed
  let A := {v ∈ B | (opposite G c v).Finite}
  have small : A.Finite := fin.subset (fun _ h => h.1)
  obtain ⟨P, d, hd, best⟩ := repair_after_toggle stable small (fun _ h => h.2)
  have onF (v) (hv : v ∈ F) : d v = toggle A c v :=
    hd v (fun h => P.free v h hv)
  have far (w) (hw : w ∉ A ∪ (P.verts : Set V)) : d w = c w := by
    rw [hd w (fun h => hw (Or.inr h))]
    exact if_neg (fun h => hw (Or.inl h))
  refine ⟨d, ?_, ?_, fun v hv => best.happy v hv (free v hv)⟩
  · intro v hv
    have ha : v ∉ A := fun h => hv.2 h.1
    rw [onF v hv.1]
    exact (if_neg ha).trans (fix hv.1)
  intro v hv
  apply happy_of_infinite
  have changed := small.union P.verts.finite_toSet
  by_cases ha : v ∈ A
  · have many := ((inf v hv).sdiff ha.2).sdiff changed
    apply many.mono
    rintro w ⟨⟨adj, h⟩, hw⟩
    have same : c w = c v := Classical.byContradiction fun ne => h ⟨adj, ne⟩
    refine ⟨adj, ?_⟩
    rw [far w hw, same, onF v (sub hv)]
    simp [toggle, ha]
  · have many : (opposite G c v).Infinite := fun h => ha ⟨hv, h⟩
    apply (many.sdiff changed).mono
    rintro w ⟨⟨adj, ne⟩, hw⟩
    refine ⟨adj, ?_⟩
    rw [far w hw, onF v (sub hv)]
    simpa only [toggle, if_neg ha] using ne

end UnfriendlyFiniteBoundary

open UnfriendlyFiniteBoundary OMA.UnfriendlyBoundary

/-- Adapt the witness construction of `mixed_degree` in the reduction.
The high-degree witnesses avoid B, and the low-degree witnesses are
assigned only to vertices whose colours remain prescribed. -/
theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R1_H2_R2.H1 := by
  classical
  intro V _ _ G _ B _ hB
  let I := {v : V | (G.neighborSet v).Infinite}
  let high (v : V) := {w : V | G.Adj v w ∧ w ∈ I}
  let low (v : V) := {w : V | G.Adj v w ∧
    ∀ y z : V, G.Adj w y → G.Adj w z → y ≠ v → z ≠ v → y = z}
  have sub : B ⊆ I := fun _ h => h.1
  let H (v : V) := if (high v).Infinite then high v \ B else Set.univ
  have hH (v : V) : (H v).Infinite := by
    unfold H
    split
    · rename_i h
      exact h.sdiff hB
    · exact Set.infinite_univ
  obtain ⟨b, splitH⟩ := split_sets H hH
  obtain ⟨f, inj, mem⟩ := injection_witnesses low
  let req (q : V × ℕ) := q.1 ∈ I \ B ∧ (low q.1).Infinite
  let W := {w : V | ∃ q, req q ∧ f q = w}
  have witness (q : V × ℕ) (hq : req q) : f q ∈ low q.1 := mem q.1 q.2 hq.2
  have disj (w : V) (hw : w ∈ W) : w ∉ I := by
    obtain ⟨q, hq, rfl⟩ := hw
    exact fun inf => inf (low_finite (witness q hq))
  let seed (w : V) := if h : w ∈ W then !(b (Classical.choose h).1) else b w
  have free (v : V) (hv : v ∉ I ∪ W) : (G.neighborSet v).Finite := by
    by_contra h
    exact hv (Or.inl h)
  obtain ⟨c, fixed, exceptional, good⟩ := finite_exceptions G (I ∪ W) B seed free
    (fun _ h => Or.inl (sub h)) (fun _ h => sub h) hB
  have ch (v : V) (hv : v ∈ I \ B) : c v = b v := by
    have nw : v ∉ W := fun h => disj v h hv.1
    rw [fixed (show v ∈ (I ∪ W) \ B from ⟨Or.inl hv.1, hv.2⟩)]
    simp [seed, nw]
  have cw (q : V × ℕ) (hq : req q) : c (f q) = !(b q.1) := by
    have hw : f q ∈ W := ⟨q, hq, rfl⟩
    have nb : f q ∉ B := fun h => disj _ hw (sub h)
    rw [fixed (show f q ∈ (I ∪ W) \ B from ⟨Or.inr hw, nb⟩)]
    simp only [seed, dif_pos hw]
    rw [inj (Classical.choose_spec hw).2]
  refine ⟨c, fun v => ?_⟩
  by_cases vb : v ∈ B
  · exact exceptional v vb
  by_cases vi : v ∈ I
  · apply happy_of_infinite
    have cv := ch v ⟨vi, vb⟩
    by_cases hi : (high v).Infinite
    · have both := splitH v (!(b v))
      simp only [H, if_pos hi] at both
      apply both.mono
      rintro w ⟨⟨⟨adj, iw⟩, nb⟩, bw⟩
      refine ⟨adj, ?_⟩
      rw [ch w ⟨iw, nb⟩, cv, bw]
      simp
    · have lo : (low v).Infinite := fun h => vb ⟨vi, not_not.mp hi, h⟩
      let g (n : ℕ) := f (v, n)
      have ig : Function.Injective g := fun _ _ eq => congrArg Prod.snd (inj eq)
      apply (Set.infinite_range_of_injective ig).mono
      rintro w ⟨n, rfl⟩
      have rq : req (v, n) := ⟨⟨vi, vb⟩, lo⟩
      refine ⟨(witness (v, n) rq).1, ?_⟩
      change c (f (v, n)) ≠ c v
      rw [cw (v, n) rq, cv]
      simp
  by_cases vw : v ∈ W
  · obtain ⟨q, hq, rfl⟩ := vw
    apply low_happy (witness q hq) c
    rw [cw q hq, ch q.1 hq.1]
    simp
  · exact good v (fun h => h.elim vi vw)
