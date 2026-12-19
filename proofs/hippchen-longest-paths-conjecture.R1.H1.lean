import OMAReductions.R_hippchen_longest_paths_conjecture_R1

-- Credit: @longvvy

/-!
Intersection of two longest paths through connectivity six.

Each shared vertex cuts a path into segments. An Arc stores the two boundary
words (empty at a free end) and the multiset of interior vertices. This lets
us check disjointness and length at the same time when we rearrange segments.
Ban rules out a bridge after deleting specified vertices. Safe strengthens
this to short paths meeting both sets, so induction can choose which of two
interchangeable segments to avoid. The finite orders are reduced by reversal
and exchange, then each proposed splice is checked using the Arc lemmas.

Number the open segments first along P and then along Q. Write a for
their multisets and e for their arcs. In each splice, f and g are the
two arcs obtained by crossing the bridge in opposite directions.
The operations l and rt extend them on the left and right. The variants
ls and rs mark segments used in both paths. Each route visits every
common vertex once. The two routes together also count each endpoint
of the bridge twice, contradicting maximality.

For five common vertices we also cut across segments of the same path.
When the first common vertex is the same in both orders, the first segments
have equal size by exchange. They cannot both be empty, since that vertex
has a neighbor outside the common set. In orders 03412 and 03421 this lets
us isolate the first segment. In 02143 we isolate segments 0, 3, 6, 9.
If all others are empty, the end of each path can absorb the interior of a
segment from the other, forcing 3 and 9 empty. We then separate 0 from 6.
-/

open SimpleGraph OMA.S_hippchen_longest_paths_conjecture

namespace PathExchange
variable {V : Type} {G : SimpleGraph V} {u v w : List V} {a b c : V}
variable {s t r : Multiset V} {L : ℕ}

/-- A chain with specified boundary words, recording only the interior in the multiset. -/
def Arc (G : SimpleGraph V) (u v : List V) (s : Multiset V) : Prop :=
  ∃ l : List V, (l : Multiset V) = s ∧ (u ++ l ++ v).IsChain G.Adj

theorem Arc.rev (h : Arc G u v s) : Arc G v.reverse u.reverse s := by
  obtain ⟨l, rfl, h⟩ := h
  refine ⟨l.reverse, Multiset.coe_reverse _, ?_⟩
  have hr : (u ++ l ++ v).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (h.imp fun _ _ he => he.symm)
  simpa only [List.reverse_append, List.append_assoc] using hr

theorem Arc.j (h : Arc G u [b] s) (g : Arc G [b] w t) :
    Arc G u w (s + {b} + t) := by
  obtain ⟨l, rfl, hl⟩ := h
  obtain ⟨k, rfl, hk⟩ := g
  refine ⟨l ++ [b] ++ k, rfl, ?_⟩
  rw [List.append_assoc] at hk
  have := hl.append_overlap hk (by simp)
  simpa only [List.append_assoc] using this

def Bound (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ s : Multiset V, Arc G [] [] s → s.Nodup → s.card ≤ L

theorem realize {l : List V} (h : (a :: l).IsChain G.Adj) :
    ∃ b, ∃ p : G.Walk a b, p.support = a :: l := by
  induction l generalizing a with
  | nil => exact ⟨_, .nil, rfl⟩
  | cons b l ih =>
    obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp h
    obtain ⟨c, p, hp⟩ := ih ht
    exact ⟨c, p.cons hab, by rw [Walk.support_cons, hp]⟩

variable {n k : ℕ} {J : SimpleGraph (Fin n)} {x y : Fin n}

theorem longest_bound {p : J.Walk x y} (hp : IsLongestPath J p) :
    Bound J p.support.length := by
  rintro _ ⟨l, rfl, hl⟩ hn
  rw [Multiset.coe_nodup] at hn
  change l.length ≤ _
  simp only [List.nil_append, List.append_nil] at hl
  cases l with
  | nil => exact Nat.zero_le _
  | cons a l =>
    obtain ⟨b, q, he⟩ := realize hl
    have hq : q.IsPath := by rwa [Walk.isPath_def, he]
    rw [← he, Walk.length_support, Walk.length_support]
    exact Nat.add_le_add_right (hp.2 _ _ q hq) _

/-- No path from an interior in A to one in B avoiding the specified vertices. -/
def Ban (G : SimpleGraph V) (A B S : Multiset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ p : G.Walk x y, p.IsPath → (∀ z ∈ p.support, z ∉ S) → False

theorem Ban.symm (h : Ban G s t r) : Ban G t s r := by
  intro x hx y hy p hp ha
  apply h y hy x hx p.reverse hp.reverse
  simpa only [Walk.support_reverse, List.mem_reverse] using ha

theorem Ban.remove {D : Multiset V} (h : Ban G s t (r + D)) (g : Ban G s D r) :
    Ban G s t r := by
  classical
  intro x hx y hy p hp ha
  apply h x hx y hy p hp
  intro z hz he
  have hd := (Multiset.mem_add.mp he).resolve_left (ha z hz)
  exact g x hx z hd _ (hp.takeUntil hz)
    (fun i hi => ha i (p.support_takeUntil_subset_support hz hi))

theorem Ban.cut {A B : Multiset (Fin n)} {S : Finset (Fin n)}
    (h : Ban J A B S.val) (hc : (J.induce (S : Set (Fin n))ᶜ).Connected)
    (hn : (A + B + S.val).Nodup) (ha : A ≠ 0) (hb : B ≠ 0) : False := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero ha
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hb
  have hd : ∀ {z}, z ∈ A + B → z ∉ S.val := Multiset.disjoint_left.mp (Multiset.nodup_add.mp hn).2.2
  let X : ↥((S : Set (Fin n))ᶜ) := ⟨x, hd (Multiset.mem_add.mpr (.inl hx))⟩
  let Y : ↥((S : Set (Fin n))ᶜ) := ⟨y, hd (Multiset.mem_add.mpr (.inr hy))⟩
  obtain ⟨p, hp⟩ := hc.exists_isPath X Y
  let f : J.induce (S : Set (Fin n))ᶜ ↪g J := Embedding.induce _
  apply h (f.toHom X) hx (f.toHom Y) hy (p.map f.toHom) (hp.map f.injective)
  rw [Walk.support_map]
  intro z hz
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
  exact a.property

variable {A B S D : Multiset V} {u' v' : List V}

theorem front {l k : List V} (h : l.IsChain G.Adj) (he : ∃ t, k ++ t = l) :
    k.IsChain G.Adj := by
  obtain ⟨t, rfl⟩ := he
  exact h.left_of_append

theorem Arc.split (h : Arc G u v A) (ha : a ∈ A) :
    ∃ l r, A = l + {a} + r ∧ Arc G u [a] l ∧ Arc G [a] v r := by
  obtain ⟨k, rfl, hk⟩ := h
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (Multiset.mem_coe.mp ha)
  refine ⟨l, r, ?_, ⟨l, rfl, ?_⟩, ⟨r, rfl, ?_⟩⟩
  · change (↑(l ++ a :: r) : Multiset V) = ↑(l ++ [a] ++ r)
    rw [List.append_assoc]; rfl
  · apply front hk
    exact ⟨r ++ v, by simp [List.append_assoc]⟩
  · apply hk.suffix
    exact ⟨u ++ l, by simp [List.append_assoc]⟩

theorem middle_word {p : G.Walk a b} (hne : a ≠ b) :
    ∃ l, p.support = [a] ++ l ++ [b] := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons h q =>
    refine ⟨q.support.dropLast, ?_⟩
    simp only [Walk.support_cons, List.cons_append]
    congr 1
    simp

/-- Trim a connection until only its two ends touch the selected segments. -/
theorem exclude (ha : Arc G u v A) (hb : Arc G u' v' B) (hn : (A + B + S).Nodup)
    (h : ∀ (x y : V) (l r m t z : Multiset V),
      A = l + {x} + r → B = m + {y} + t →
      Arc G u [x] l → Arc G [x] v r → Arc G u' [y] m → Arc G [y] v' t →
      Arc G [x] [y] z → (A + B + S + z).Nodup → False) : Ban G A B S := by
  classical
  intro i hi j hj p hp hs
  let W (d : ℕ) := ∃ a ∈ A, ∃ b ∈ B, ∃ q : G.Walk a b,
    q.IsPath ∧ (∀ x ∈ q.support, x ∉ S) ∧ q.length = d
  have hw : ∃ d, W d := ⟨_, i, hi, j, hj, p, hp, hs, rfl⟩
  obtain ⟨x, hx, y, hy, q, hq, ho, he⟩ := Nat.find_spec hw
  have hmin : ∀ d, W d → q.length ≤ d := fun _ hd => he ▸ Nat.find_min' hw hd
  have hd := (Multiset.nodup_add.mp (Multiset.nodup_add.mp hn).1).2.2
  have hne : x ≠ y := fun e => Multiset.disjoint_left.mp hd hx (e.symm ▸ hy)
  obtain ⟨w, hwq⟩ := middle_word (p := q) hne
  obtain ⟨l, r, hl, h1, h2⟩ := ha.split hx
  obtain ⟨m, t, hm, h3, h4⟩ := hb.split hy
  refine h x y l r m t w hl hm h1 h2 h3 h4 ⟨w, rfl, hwq ▸ q.isChain_adj_support⟩ ?_
  have hnd := hq.support_nodup
  rw [hwq, List.nodup_append', List.nodup_append'] at hnd
  refine Multiset.nodup_add.mpr ⟨hn, Multiset.coe_nodup.mpr hnd.1.2.1, ?_⟩
  apply Multiset.disjoint_left.mpr
  intro a ha' hw'
  have hwa := Multiset.mem_coe.mp hw'
  have hqa : a ∈ q.support := by simp [hwq, hwa]
  rcases Multiset.mem_add.mp ha' with hab | hs'
  · rcases Multiset.mem_add.mp hab with ha' | hb'
    · have hx' : a ≠ x := fun e => hnd.1.2.2 (by simp [e]) hwa
      exact (Walk.length_dropUntil_lt_length hqa hx').not_ge
        (hmin _ ⟨a, ha', y, hy, _, hq.dropUntil hqa,
          fun i hi => ho i (q.support_dropUntil_subset_support hqa hi), rfl⟩)
    · have hy' : a ≠ y := fun e => hnd.2.2 (List.mem_append.mpr (.inr hwa)) (by simp [e])
      exact (Walk.length_takeUntil_lt_length hqa hy').not_ge
        (hmin _ ⟨x, hx, a, hb', _, hq.takeUntil hqa,
          fun i hi => ho i (q.support_takeUntil_subset_support hqa hi), rfl⟩)
  · exact ho a hqa hs'

theorem score (h : Bound G L) (hn : S.Nodup) (hp : Arc G [] [] A)
    (D : Multiset V) (he : A + D = S) : A.card ≤ L := by
  subst S
  exact h _ hp (Multiset.nodup_add.mp hn).1

theorem reorder (hn : S.Nodup) (he : A = S) : A.Nodup := he.symm ▸ hn

theorem excess {P Q : Multiset V} (h : Bound G L) (hn : S.Nodup)
    (hp : P.card = L) (hq : Q.card = L) (h1 : Arc G [] [] A) (h2 : Arc G [] [] B)
    (U W : Multiset V) (hu : A + U = S) (hw : B + W = S)
    (x y : V) (Z : Multiset V) (he : A + B = P + Q + {x} + {y} + Z + Z) : False := by
  have ha := score h hn h1 U hu
  have hb := score h hn h2 W hw
  have hc := congrArg Multiset.card he
  simp only [Multiset.card_add, Multiset.card_singleton] at hc
  omega

def Row (G : SimpleGraph V) (u : List V) : List V → Multiset V → Prop
  | [], s => Arc G u [] s
  | a :: l, s => ∃ b t, s = b + t ∧ Arc G u [a] b ∧ Row G [a] l t

theorem peel (f : V → Bool) {l k : List V} (h : l.filter f = a :: k) :
    ∃ i j, l = i ++ a :: j ∧ i.filter f = [] ∧ f a = true ∧ j.filter f = k := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : f b = true
    · simp [hb] at h
      exact ⟨[], l, by simp [h.1], rfl, h.1 ▸ hb, h.2⟩
    · simp [hb] at h
      obtain ⟨i,j,he,hi,hf,hj⟩ := ih h
      exact ⟨b :: i,j,by simp [he],by simp [hb,hi],hf,hj⟩

def outside (f : V → Bool) (l : List V) := l.filter fun a => !(f a)

theorem row_of_chain (f : V → Bool) {l k : List V} (h : l.filter f = k)
    (hc : (u ++ l).IsChain G.Adj) : Row G u k (outside f l) := by
  induction k generalizing u l with
  | nil =>
    have he : outside f l = l := List.filter_eq_self.mpr fun a ha =>
      by simp [List.filter_eq_nil_iff.mp h a ha]
    rw [he]
    exact ⟨l, rfl, by simpa using hc⟩
  | cons a k ih =>
    obtain ⟨i,j,rfl,hi,hf,hj⟩ := peel f h
    have he : outside f i = i := List.filter_eq_self.mpr fun b hb =>
      by simp [List.filter_eq_nil_iff.mp hi b hb]
    refine ⟨i, outside f j, ?_, ⟨i,rfl,front hc ⟨j, by simp⟩⟩, ih hj ?_⟩
    · simp only [outside, List.filter_append, List.filter_cons, hf, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, ← Multiset.coe_add]
      exact congrArg (fun l : List V => (l : Multiset V) + ↑(outside f j)) he
    · exact hc.suffix ⟨u ++ i, by simp⟩

theorem split_mass (f : V → Bool) (l : List V) :
    (↑(outside f l) : Multiset V) + ↑(l.filter f) = ↑l := by
  induction l with
  | nil => simp [outside]
  | cons a l ih =>
    change (↑(outside f (a :: l)) : Multiset V) + ↑((a :: l).filter f) = ↑([a] ++ l)
    unfold outside at *
    rw [← Multiset.coe_add, ← ih]
    cases hf : f a <;> simp only [List.filter_cons, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    · change (↑([a] ++ l.filter (fun a => !(f a))) : Multiset V) + _ = _
      rw [← Multiset.coe_add, add_assoc]
    · change _ + (↑([a] ++ l.filter f) : Multiset V) = _
      rw [← Multiset.coe_add, add_left_comm]

/-- Deleting all other shared vertices leaves a way out of every shared vertex. -/
theorem exit_edge (hk : IsKConnected J k) (I : Finset (Fin n)) (h : I.card < k)
    (v : Fin n) (hv : v ∈ I.val) : ∃ u, u ∉ I.val ∧ J.Adj v u := by
  have hu : I.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact h.trans hk.1
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
  let S := I.erase v
  let x : ↥((S : Set (Fin n))ᶜ) := ⟨v, Finset.notMem_erase _ _⟩
  let y : ↥((S : Set (Fin n))ᶜ) := ⟨t, fun e => ht (Finset.mem_of_mem_erase e)⟩
  have hxy : x ≠ y := fun e => ht ((show v = t from congrArg Subtype.val e) ▸ hv)
  obtain ⟨w⟩ := (hk.2 S (Finset.card_erase_le.trans_lt h)).preconnected x y
  have adj : J.Adj v w.snd.val := w.adj_snd (w.not_nil_of_ne hxy)
  exact ⟨_, fun hu => w.snd.property (Finset.mem_erase.mpr ⟨adj.ne.symm, hu⟩), adj⟩

/-- A longest chain starting at a must already contain every neighbor of a. -/
theorem full_start (hb : Bound G L) (hn : S.Nodup) (hl : S.card = L)
    (ha : Arc G [a] [] A) (he : {a} + A = S) (had : G.Adj a b) : b ∈ S := by
  by_contra hm
  have step : Arc G [] [a] {b} := ⟨[b], rfl, by simpa using had.symm⟩
  have h : Arc G [] [] ({b} + S) := by
    rw [← he, ← add_assoc]
    exact step.j ha
  have hs := hb _ h (by simpa using And.intro hm hn)
  rw [Multiset.card_add, Multiset.card_singleton, hl] at hs
  omega

/-- Two maximal chains with the same initial vertex cannot have all their
common vertices in S if this vertex has a neighbor outside S. -/
theorem common_start {P Q : Multiset V} (hb : Bound G L) (hn : (P + Q + S).Nodup)
    (hp : (P + S).card = L) (hq : (Q + S).card = L)
    (ha : Arc G [a] [] A) (hc : Arc G [a] [] B)
    (he : {a} + A = P + S) (hf : {a} + B = Q + S)
    (hx : ∃ u, u ∉ S ∧ G.Adj a u) : False := by
  obtain ⟨b, hout, had⟩ := hx
  have np : (P + S).Nodup := (Multiset.nodup_add.mp
    (reorder hn (show P + S + Q = _ by ac_rfl))).1
  have nq : (Q + S).Nodup := (Multiset.nodup_add.mp
    (reorder hn (show Q + S + P = _ by ac_rfl))).1
  have bp := (Multiset.mem_add.mp (full_start hb np hp ha he had)).resolve_right hout
  have bq := (Multiset.mem_add.mp (full_start hb nq hq hc hf had)).resolve_right hout
  exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp (Multiset.nodup_add.mp hn).1).2.2 bp bq

theorem Arc.trim (h : Arc G [a] v A) : Arc G [] v A := by
  obtain ⟨l, rfl, hl⟩ := h
  exact ⟨l, rfl, hl.suffix ⟨[a], by simp⟩⟩

def Case (G : SimpleGraph (Fin n)) (L : ℕ) (l k : List (Fin n)) : Prop :=
  ∀ P Q : Multiset (Fin n), Row G [] l P → Row G [] k Q →
    Row G [] l.reverse P → Row G [] k.reverse Q →
    ∀ I : Finset (Fin n), I.val = ↑l → I.val = ↑k →
    (P + Q + I.val).Nodup → (P + I.val).card = L → (Q + I.val).card = L →
    P ≠ 0 → Q ≠ 0 → Bound G L → (G.induce (I : Set (Fin n))ᶜ).Connected →
    (∀ v ∈ I.val, ∃ u, u ∉ I.val ∧ G.Adj v u) → False

theorem Case.swap {l d : List (Fin n)} (h : Case J L d l) : Case J L l d := by
  intro p q a b c e I i j hn hp hq np nq hb hc
  rw [add_comm p q] at hn
  exact h q p b a e c I j i hn hq hp nq np hb hc

theorem Case.rev {l d : List (Fin n)} (h : Case J L l.reverse d) : Case J L l d := by
  intro p q a b c e I i j hn hp hq np nq hb hc
  exact h p q c b (by rwa [List.reverse_reverse]) e I
    (by rwa [Multiset.coe_reverse]) j hn hp hq np nq hb hc

theorem case_apply {a b c d : Fin n} {p : J.Walk a b} {q : J.Walk c d}
    (hp : IsLongestPath J p) (hq : IsLongestPath J q) (hk : IsKConnected J k)
    (hl : k ≤ p.length)
    (caseset : ∀ l t : List (Fin n), l.length < k → t.Perm l → Case J p.support.length l t) :
    k ≤ (p.support.toFinset ∩ q.support.toFinset).card := by
  classical
  let I := p.support.toFinset ∩ q.support.toFinset
  by_contra! h
  let f (x : Fin n) := decide (x ∈ I)
  let P : Multiset (Fin n) := ↑(outside f p.support)
  let Q : Multiset (Fin n) := ↑(outside f q.support)
  have fi (l : List (Fin n)) (hn : l.Nodup) (hi : I ⊆ l.toFinset) :
      I.val = ↑(l.filter f) := by
    have he : (l.filter f).toFinset = I := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, f, decide_eq_true_eq]
      exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (hi hx), hx⟩⟩
    rw [← he, List.toFinset_val, List.dedup_eq_self.mpr (hn.filter _)]
  have ip := fi p.support hp.1.support_nodup Finset.inter_subset_left
  have iq := fi q.support hq.1.support_nodup Finset.inter_subset_right
  have ep : P + I.val = ↑p.support := ip.symm ▸ split_mass f p.support
  have eq : Q + I.val = ↑q.support := iq.symm ▸ split_mass f q.support
  have np : (P + I.val).Nodup := ep.symm ▸ Multiset.coe_nodup.mpr hp.1.support_nodup
  have nq : (Q + I.val).Nodup := eq.symm ▸ Multiset.coe_nodup.mpr hq.1.support_nodup
  have nd : (P + Q + I.val).Nodup := by
    rw [add_assoc, Multiset.nodup_add]
    refine ⟨(Multiset.nodup_add.mp np).1, nq, Multiset.disjoint_left.mpr ?_⟩
    intro x hx hy
    rw [eq] at hy
    have hz : x ∈ p.support := Multiset.mem_coe.mp (ep ▸ Multiset.mem_add.mpr (.inl hx) : x ∈ (↑p.support : Multiset (Fin n)))
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp np).2.2 hx
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, List.mem_toFinset.mpr (Multiset.mem_coe.mp hy)⟩)
  have lp : (P + I.val).card = p.support.length := by rw [ep]; rfl
  have lq : (Q + I.val).card = p.support.length := by
    rw [eq]
    change q.support.length = _
    rw [Walk.length_support, Walk.length_support,
      le_antisymm (hp.2 _ _ q hq.1) (hq.2 _ _ p hp.1)]
  have nz (s : Multiset (Fin n)) (e : (s + I.val).card = p.support.length) : s ≠ 0 := by
    intro he
    rw [he, zero_add, Walk.length_support] at e
    change I.card = _ at e
    change I.card < k at h
    omega
  have rev (l : List (Fin n)) (ch : l.IsChain J.Adj) :
      Row J [] (l.filter f).reverse (outside f l) := by
    have hr : l.reverse.IsChain J.Adj := List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)
    have hh := row_of_chain (u := []) f (l := l.reverse) rfl hr
    unfold outside at *
    simpa only [List.filter_reverse, Multiset.coe_reverse] using hh
  have lt : (p.support.filter f).length < k := by
    change I.card < k at h
    change I.val.card < k at h
    rw [ip] at h
    exact h
  exact caseset _ _ lt (Multiset.coe_eq_coe.mp (iq.symm.trans ip)) P Q
    (row_of_chain f rfl p.isChain_adj_support) (row_of_chain f rfl q.isChain_adj_support)
    (rev _ p.isChain_adj_support) (rev _ q.isChain_adj_support)
    I ip iq nd lp lq (nz _ lp) (nz _ lq) (longest_bound hp) (hk.2 I h) (exit_edge hk I h)

theorem Ban.add (hd : Disjoint B D) (h : Ban G A B (S + D)) (g : Ban G A D (S + B)) :
    Ban G A (B + D) S := by
  classical
  intro i hi j hj p hp hs
  let W (d : ℕ) := ∃ y ∈ B + D, ∃ q : G.Walk i y, q.IsPath ∧
    (∀ x ∈ q.support, x ∉ S) ∧ q.length = d
  have hw : ∃ d, W d := ⟨_, j,hj,p,hp,hs,rfl⟩
  obtain ⟨y, hy, q, hq, ho, he⟩ := Nat.find_spec hw
  have last (v) (hv : v ∈ q.support) (hm : v ∈ B + D) : v = y := by
    by_contra hn
    have hle := Nat.find_min' hw (show W (q.takeUntil v hv).length from
      ⟨v,hm,_,hq.takeUntil hv,fun z hz => ho z (q.support_takeUntil_subset_support hv hz),rfl⟩)
    rw [← he] at hle
    exact (Walk.length_takeUntil_lt_length hv hn).not_ge hle
  rcases Multiset.mem_add.mp hy with hy | hy
  · apply h i hi y hy q hq
    intro z hz hm
    have hD := (Multiset.mem_add.mp hm).resolve_left (ho z hz)
    exact Multiset.disjoint_left.mp hd hy (last z hz (Multiset.mem_add.mpr (.inr hD)) ▸ hD)
  · apply g i hi y hy q hq
    intro z hz hm
    have hB := (Multiset.mem_add.mp hm).resolve_left (ho z hz)
    exact Multiset.disjoint_left.mp hd.symm hy (last z hz (Multiset.mem_add.mpr (.inl hB)) ▸ hB)

/-- A bridge obstruction conditional on all three multisets being disjoint and simple. -/
def Apart (G : SimpleGraph V) (A B S : Multiset V) : Prop :=
  (A + B + S).Nodup → Ban G A B S

theorem Apart.flip (h : Apart G B A S) : Apart G A B S := by
  intro hn
  exact (h (by rwa [add_comm B A])).symm

theorem Apart.pair (h : Apart G A B (S + D)) (g : Apart G A D (S + B)) :
    Apart G A (B + D) S := by
  intro hn
  have hd := (Multiset.nodup_add.mp (Multiset.nodup_add.mp
    (Multiset.nodup_add.mp hn).1).2.1).2.2
  exact Ban.add hd (h (reorder hn (by ac_rfl))) (g (reorder hn (by ac_rfl)))

theorem list_step (x : V) (l : List V) :
    (↑(x :: l) : Multiset V) = {x} + ↑l := rfl

variable {d : ℕ}

def Miss (p : G.Walk a b) (A : Multiset V) : Prop := ∀ z ∈ p.support, z ∉ A

theorem Miss.plus {p : G.Walk a b} (h : Miss p A) (g : Miss p B) : Miss p (A + B) :=
  fun z hz hm => (Multiset.mem_add.mp hm).elim (h z hz) (g z hz)

/-- Short paths avoiding S cannot meet both A and B. -/
def Safe (G : SimpleGraph V) (S : Multiset V) (d : ℕ) (A B : Multiset V) : Prop :=
  ∀ ⦃a b⦄ (p : G.Walk a b), p.IsPath → Miss p S → p.length < d → Miss p A ∨ Miss p B

theorem Safe.zero : Safe G S 0 A B := fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim

theorem Safe.ban (h : ∀ d, Safe G S d A B) : Ban G A B S := by
  intro x hx y hy p hp hm
  rcases h _ p hp hm (lt_add_one _) with g|g
  · exact g _ p.start_mem_support hx
  · exact g _ p.end_mem_support hy

theorem Safe.other {C : Multiset V} (h : Safe G S d A B) {p : G.Walk a b}
    (hp : p.IsPath) (hm : Miss p S) (hd : p.length < d + 1)
    (ha : a ∈ C) (hn : (C + (A + B)).Nodup) : Miss p A ∨ Miss p B := by
  have hh := Multiset.disjoint_left.mp (Multiset.nodup_add.mp hn).2.2 ha
  cases p with
  | nil =>
    left
    intro z hz h'
    have he : z = a := by simpa using hz
    exact hh (Multiset.mem_add.mpr (.inl (he ▸ h')))
  | cons e p =>
    rw [Walk.length_cons] at hd
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hp
    unfold Miss at hm ⊢
    rw [Walk.support_cons] at hm ⊢
    have hp' : p.IsPath := by rw [Walk.isPath_def]; exact hp.2
    rcases h p hp' (fun z hz => hm z (List.mem_cons_of_mem _ hz)) (by omega) with g|g
    · left
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact fun ha => hh (Multiset.mem_add.mpr (.inl ha))
      · exact g z hz
    · right
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact fun hb => hh (Multiset.mem_add.mpr (.inr hb))
      · exact g z hz

theorem Safe.step (ih : Safe G S d A B)
    (h : ∀ ⦃a b⦄ (p : G.Walk a b), p.IsPath → Miss p S → p.length < d + 1 →
      a ∈ A + B → Miss p A ∨ Miss p B) : Safe G S (d+1) A B := by
  intro a b p hp hm hd
  by_cases ha : a ∈ A + B
  · exact h p hp hm hd ha
  cases p with
  | nil =>
    left
    intro z hz h'
    have he : z = a := by simpa using hz
    exact ha (Multiset.mem_add.mpr (.inl (he ▸ h')))
  | cons e p =>
    rw [Walk.length_cons] at hd
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hp
    unfold Miss at hm ⊢
    rw [Walk.support_cons] at hm ⊢
    have hp' : p.IsPath := by rw [Walk.isPath_def]; exact hp.2
    rcases ih p hp' (fun z hz => hm z (List.mem_cons_of_mem _ hz)) (by omega) with g|g
    · left
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact fun h' => ha (Multiset.mem_add.mpr (.inl h'))
      · exact g z hz
    · right
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact fun h' => ha (Multiset.mem_add.mpr (.inr h'))
      · exact g z hz

theorem Ban.blocks {p : G.Walk a b} (h : Ban G A B S) (hp : p.IsPath) (hm : Miss p S) :
    Miss p A ∨ Miss p B := by
  classical
  unfold Miss
  by_contra! hf
  obtain ⟨⟨x,hx,hA⟩,⟨y,hy,hB⟩⟩ := hf
  let l := p.takeUntil x hx
  let r := p.dropUntil x hx
  have hs : y ∈ l.support ∨ y ∈ r.support :=
    (Walk.mem_support_append_iff _ _).mp (by rwa [show l.append r = p from p.take_spec hx])
  rcases hs with hy'|hy'
  · apply h.symm y hB x hA _ ((hp.takeUntil hx).dropUntil hy')
    exact fun z hz => hm z (p.support_takeUntil_subset_support hx
      (l.support_dropUntil_subset_support hy' hz))
  · apply h x hA y hB _ ((hp.dropUntil hx).takeUntil hy')
    exact fun z hz => hm z (p.support_dropUntil_subset_support hx
      (r.support_takeUntil_subset_support hy' hz))

theorem partND {C : Multiset V} (hn : S.Nodup) (D : Multiset V)
    (e : C + D = S) : C.Nodup := (Multiset.nodup_add.mp (reorder hn e)).1

theorem match_size (hb : Bound G L) (hn : S.Nodup)
    {P Q : Multiset V} (hp : P.card = L) (hq : Q.card = L)
    (a b : Multiset V) (ha : Arc G [] [] A) (hc : Arc G [] [] B)
    (d e : Multiset V) (he : A + d = S) (hf : B + e = S)
    (h1 : A + a = P + b) (h2 : B + b = Q + a) : a.card = b.card := by
  have sa := score hb hn ha d he
  have sb := score hb hn hc e hf
  have u := congrArg Multiset.card h1
  have v := congrArg Multiset.card h2
  simp only [Multiset.card_add] at u v
  omega

theorem closed {I : Finset (Fin n)} {A B : Multiset (Fin n)}
    (h : ∀ d, Safe J I.val d A B) (hc : (J.induce (I : Set (Fin n))ᶜ).Connected)
    (hn : (A+B+I.val).Nodup) (he : A.card = B.card) : A = 0 := by
  by_contra ha
  apply (Safe.ban h).cut hc hn ha
  intro hb
  rw [hb, Multiset.card_zero] at he
  exact ha (Multiset.card_eq_zero.mp he)

private lemma selectSide {M : Multiset V → Prop} {p : G.Walk a b} (ha : M A)
    (hb : M B) (he : A.card = B.card) (hm : Miss p A ∨ Miss p B) :
    ∃ D, M D ∧ D.card = A.card ∧ D ≤ A+B ∧ Miss p D := by
  rcases hm with h|h
  · exact ⟨A,ha,rfl,Multiset.le_add_right _ _,h⟩
  · exact ⟨B,hb,he.symm,Multiset.le_add_left _ _,h⟩

/- A marked route counts its ordinary pieces in A and the pieces used
by both routes in T. Start at the bridge and grow the route at either end.
The doubled pieces include the common vertices and the bridge itself. -/
variable {T U W P Q : Multiset V}

private def Link (G : SimpleGraph V) (u v : List V) (A T : Multiset V) : Prop :=
  Arc G u v (A + T)

private lemma Link.rev (h : Link G u v A T) : Link G v.reverse u.reverse A T :=
  Arc.rev h

private lemma Link.l (h : Link G [a] v A T) (g : Arc G u [a] B) :
    Link G u v (B+A) ({a}+T) := by
  unfold Link at *
  convert g.j h using 1
  ac_rfl

private lemma Link.rt (h : Link G u [a] A T) (g : Arc G [a] v B) :
    Link G u v (A+B) (T+{a}) := by
  unfold Link at *
  convert h.j g using 1
  ac_rfl

private lemma Link.ls (h : Link G [a] v A T) (g : Arc G u [a] B) :
    Link G u v A (B+{a}+T) := by
  unfold Link at *
  convert g.j h using 1
  ac_rfl

private lemma Link.rs (h : Link G u [a] A T) (g : Arc G [a] v B) :
    Link G u v A (T+{a}+B) := by
  unfold Link at *
  convert h.j g using 1
  ac_rfl

private def Routes (G : SimpleGraph V) (R C E : Multiset V) : Prop :=
  ∃ A B, A + B + C = R ∧ Link G [] [] A (C+E) ∧ Link G [] [] B (C+E)

private lemma routes {R C E : Multiset V} (p : Link G [] [] A U) (q : Link G [] [] B W)
    (h : A+B+C = R) (hp : U = C+E) (hq : W = C+E) : Routes G R C E :=
  ⟨A, B, h, hp ▸ p, hq ▸ q⟩

/-- C is counted twice in the length test, even when the cut is subdivided. -/
private def Cut (G : SimpleGraph V) (C A B S : Multiset V) : Prop :=
  ∀ {L}, Bound G L → (A+B+S).card + C.card = L+L → Apart G A B S

private lemma Cut.left (h : Cut G T A D (S+B)) (g : Cut G T B D (S+A)) :
    Cut G T (A+B) D S := by
  intro L hb he
  apply Apart.flip
  apply Apart.pair
  · exact Apart.flip (h hb (by rw [show A+D+(S+B) = A+B+D+S by ac_rfl]; exact he))
  · exact Apart.flip (g hb (by rw [show B+D+(S+A) = A+B+D+S by ac_rfl]; exact he))

private lemma Cut.right (h : Cut G T A B (S+D)) (g : Cut G T A D (S+B)) :
    Cut G T A (B+D) S := by
  intro L hb he
  exact Apart.pair (h hb (by rw [show A+B+(S+D) = A+(B+D)+S by ac_rfl]; exact he))
    (g hb (by rw [show A+D+(S+B) = A+(B+D)+S by ac_rfl]; exact he))

private lemma Cut.run (h : Cut G T A B S) (hb : Bound G L)
    (hp : (P+T).card = L) (hq : (Q+T).card = L)
    (he : A+B+S = P+Q+T) : Apart G A B S := by
  apply h hb
  rw [he]
  simp only [Multiset.card_add] at hp hq ⊢
  omega

private lemma overfull {E R : Multiset V} (hb : Bound G L) (hn : (R+E).Nodup)
    (he : R.card + T.card + 2 = L+L) (g : Routes G R T E) (hE : 2 ≤ E.card) : False := by
  obtain ⟨p, q, rfl, hp, hq⟩ := g
  have h1 := score hb hn hp q (by ac_rfl)
  have h2 := score hb hn hq p (by ac_rfl)
  simp only [Multiset.card_add] at he h1 h2
  omega

private lemma splice (ha : Arc G u v A) (hb : Arc G u' v' B)
    (h : ∀ (p q E : Multiset V), Link G u v' p E → Link G u' v q E →
      Routes G (p+q+S) T E) : Cut G T A B S := by
  intro L bound he hn
  apply exclude ha hb hn
  intro x y l r m t z ex ey fl fr gl gr br nz
  let E : Multiset V := {x} + {y} + z
  have f : Link G u v' (l+t) E := by
    unfold Link E
    convert (fl.j br).j gr using 1
    ac_rfl
  have g : Link G u' v (m+r) E := by
    unfold Link E
    convert (gl.j br.rev).j fr using 1
    ac_rfl
  apply overfull bound _ _ (h _ _ _ f g)
  · simp only [E, Multiset.card_add, Multiset.card_singleton]; omega
  · apply reorder nz
    rw [ex, ey]
    unfold E
    ac_rfl
  · rw [ex, ey] at he
    simp only [Multiset.card_add, Multiset.card_singleton] at he ⊢
    omega


private lemma Cut.same (hb : Bound G L) (hp : (A+T).card = L) (he : A.card = B.card)
    (h : Cut G T A B T) : Apart G A B T := by
  exact Cut.run h hb hp (show (B+T).card = L by rwa [Multiset.card_add, ← he, ← Multiset.card_add]) rfl

private lemma Cut.triple {X Y : Multiset V}
    (h : Cut G T A (B+(D+X)) (S+Y)) (g : Cut G T A Y (S+(B+(D+X)))) :
    Cut G T A (B+(D+(X+Y))) S := by
  rw [← add_assoc D X Y, ← add_assoc B]
  exact Cut.right h g

/- Each interchangeable group offers two pieces of equal size. On a short path
meeting one group, induction selects a missed side of each other group.
The remaining inputs are the cuts for these choices. -/


/- A short certificate for reordering a sum. A step proving S = A + R
extracts A and leaves R. Take from the left or right subtree with ml or mr,
combine extractions with mpair, and finish the equality with mj. -/
section
variable {X Y Z : Multiset V}

private lemma mi : A = A := rfl
private lemma ms : A+B = B+A := add_comm _ _
private lemma ml (h : A = X+Y) : A+B = X+(Y+B) := by rw [h, add_assoc]
private lemma mr (h : B = X+Y) : A+B = X+(A+Y) := by rw [h, add_left_comm]
private lemma mpair (h : S = A+X) (g : X = B+Y) : S = (A+B)+Y := by rw [h, g, add_assoc]
private lemma mj (h : S = A+X) (g : B = X) : A+B = S := by rw [h, g]
private lemma mkj (h : S = B+X) (g : A = X) : A+B = S := by rw [h, g, add_comm]
private lemma mm (h : A = X) (g : B = Y) : A+B = X+Y := by rw [h,g]

end

section
variable {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 : Multiset V}

private lemma p0 : (d0+(d1+d2)) = (d1+(d0+d2)) := (mr mi)
private lemma p1 : ((d0+d1)+d2) = (d0+(d1+d2)) := (ml mi)
private lemma p2 : ((((d0+d1)+d2)+d3)+d4) = ((d2+d0)+((d1+d3)+d4)) := (ml (ml (mpair ms mi)))
private lemma p3 : (d0+(d1+d2)) = (d2+(d0+d1)) := (mr ms)
private lemma p4 : ((d0+d1)+d2) = (d1+(d0+d2)) := (ml ms)
private lemma p5 : ((((d0+d1)+d2)+d3)+d4) = (d0+(((d1+d2)+d3)+d4)) := (ml (ml p1))
private lemma p6 : ((d0+(d1+d2))+d3) = (d1+((d0+d2)+d3)) := (ml p0)
private lemma p7 : ((d0+(d1+(d2+d3)))+d4) = (d2+((d0+(d1+d3))+d4)) := (ml (mr p0))
private lemma p8 : (d0+(d1+(d2+(d3+d4)))) = ((d3+(d2+(d1+d0)))+d4) := (mj (ml (mr p3)) (mj (ml p3) (mj p4 mi)))
private lemma p9 : ((((d0+d1)+d2)+d3)+d4) = (d1+(((d0+d2)+d3)+d4)) := (ml (ml p4))
private lemma p10 : (((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7) = ((((d0+d2)+d4)+d6)+(((d1+d3)+d5)+d7)) := (mkj p3 (mkj p4 (mkj p3 (mkj p4 (mkj p3 (mkj p4 mi))))))
private lemma p11 : (d0+(d1+(d2+(d3+d4)))) = (d4+(d0+(d1+(d2+d3)))) := (mr (mr p3))
private lemma p12 : (((d0+d1)+d2)+d3) = (d0+((d1+d2)+d3)) := (ml p1)
private lemma p13 : ((d0+(d1+d2))+(d3+(d4+d5))) = ((((d0+d3)+d1)+d4)+(d2+d5)) := (mpair (mpair (mpair p1 p0) p1) p0)
private lemma p14 : ((d0+d1)+d2) = ((d0+d2)+d1) := (mpair p1 ms)
private lemma p15 : (((d0+(d1+(d2+d3)))+d4)+(d5+(d6+(d7+d8)))) = ((((((d0+d5)+d1)+d6)+d2)+d7)+((d3+d4)+d8)) := (mpair (mpair (mpair (mpair (mpair p12 p0) p12) p0) p12) p0)
private lemma p16 : (((((((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7)+d8)+d9)+d10)+(((((d11+d12)+d13)+d14)+d15)+d16)) = (((d11+(d2+(d4+(d6+(d8+d10)))))+(d0+(d12+(d13+(d14+(d15+d16))))))+(d1+(d3+(d5+(d7+d9))))) := (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p6 p0) (ml p6)) p0) (ml p6)) p0) (ml p6)) p0) (ml p6)) ms) p4) (mj (mpair (mpair (mpair (mpair mi mi) mi) mi) mi) mi))
private lemma p17 : (d0+(d1+(d2+d3))) = (d2+(d0+(d1+d3))) := (mr p0)
private lemma p18 : (((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7) = ((d6+(d4+(d2+d0)))+(d7+(d5+(d3+d1)))) := (mkj p0 (mkj p1 (mkj p0 (mkj p1 (mkj p0 (mkj p1 mi))))))
private lemma p19 : ((d0+(d1+d2))+d3) = (d2+((d0+d1)+d3)) := (ml p3)
private lemma p20 : ((d0+(d1+(d2+d3)))+d4) = (d3+((d0+(d1+d2))+d4)) := (ml (mr p3))
private lemma p21 : ((d0+d1)+d2) = ((d2+d0)+d1) := (mpair ms mi)
private lemma p22 : ((((((d0+d1)+d2)+d3)+d4)+d5)+d6) = (d0+(((((d1+d2)+d3)+d4)+d5)+d6)) := (ml (ml p5))
private lemma p23 : ((d0+d1)+d2) = ((d1+d0)+d2) := (mm ms mi)
private lemma p24 : (((((((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7)+d8)+d9)+d10)+d11) = (((d11+(d2+(d4+(d6+(d8+d10)))))+(d1+(d3+(d5+(d7+d9)))))+d0) := (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p0) p1) p0) p1) p0) p1) p0) p1) ms) mi))
private lemma p25 : (d0+(((d1+d2)+d3)+d4)) = (d2+(d0+((d1+d3)+d4))) := (mr (ml p4))
private lemma p26 : (d0+(((d1+(d2+d3))+d4)+d5)) = (d2+(d0+(((d1+d3)+d4)+d5))) := (mr (ml p6))
private lemma p27 : (d0+((d1+d2)+d3)) = (d2+(d0+(d1+d3))) := (mr p4)
private lemma p28 : (d0+(d1+d2)) = ((d1+d0)+d2) := (mj p4 mi)
private lemma p29 : (((((((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7)+d8)+d9)+d10)+d11) = (((d0+(d11+(d4+(d6+(d8+d10)))))+(d1+(d3+(d5+(d7+d9)))))+d2) := (mkj (ml p6) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair p1 p0)) ms) p0) p1) p0) p1) p0) p1) ms) mi))
private lemma p30 : (((((((d0+d1)+d2)+d3)+d4)+d5)+((d6+(d7+(d8+(d9+d10))))+d11))+d12) = ((d0+d10)+((d12+(d7+(d6+(d11+(d1+(d2+(d3+(d4+d5))))))))+(d9+d8))) := (mkj (mr p1) (mkj (mpair (mpair (mr p6) (mpair (mr p1) (mpair (mr p3) (mpair p3 p4)))) p0) (mj (mpair (mpair (mpair (mpair mi mi) mi) mi) mi) mi)))
private lemma p31 : (d0+(d1+(d2+d3))) = ((d0+(d1+d2))+d3) := (mj p1 (mj p1 mi))
private lemma p32 : (((((((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7)+d8)+d9)+d10)+(d11+(d12+d13))) = (((d0+(d12+(d4+(d6+(d8+d10)))))+(d11+(d2+d13)))+(d1+(d3+(d5+(d7+d9))))) := (mkj (ml (mpair p0 (mpair p6 p3))) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p12 p0) p4) p0) p1) p0) p1) p0) p1) ms) mi))
private lemma p33 : (((((((d0+d1)+d2)+d3)+d4)+d5)+(d6+(d7+(d8+(d9+(d10+d11))))))+d12) = ((d0+d11)+((((d12+(d10+(d9+d8)))+(d1+(d2+(d3+(d4+d5)))))+d7)+d6)) := (mkj (mr p5) (mkj (mpair p3 (mpair p3 (mpair (mr p19) (mpair p27 (mpair p0 p4))))) (mj (mpair (mpair (mpair (mpair mi mi) mi) mi) mi) mi)))
private lemma p34 : (d0+(d1+(d2+d3))) = (d3+(d2+(d1+d0))) := (mj (mr p3) (mj p3 ms))
private lemma p35 : (d0+(((((d1+d2)+d3)+d4)+d5)+d6)) = (d1+(d0+((((d2+d3)+d4)+d5)+d6))) := (mr (ml p5))
private lemma p36 : (((((d0+d1)+d2)+d3)+d4)+d5) = ((d2+d0)+(((d1+d3)+d4)+d5)) := (ml p2)
private lemma p37 : ((d0+d1)+(d2+d3)) = ((d1+d3)+(d0+d2)) := (mpair p4 p3)
private lemma p38 : (((d0+d1)+(d2+d3))+d4) = ((d2+d0)+((d1+d3)+d4)) := (ml (mpair p0 p1))
private lemma p39 : ((((((d0+d1)+d2)+d3)+d4)+d5)+d6) = (d1+(((((d0+d2)+d3)+d4)+d5)+d6)) := (ml (ml p9))
private lemma p40 : ((d0+d1)+((d2+d3)+d4)) = ((((d3+d1)+d2)+d0)+d4) := (mj (ml (mpair ms p4)) p23)
private lemma p41 : ((d0+(d1+(d2+(d3+d4))))+d5) = (d3+((d0+(d1+(d2+d4)))+d5)) := (ml (mr p17))
private lemma p42 : (((((d0+d1)+d2)+d3)+d4)+d5) = (((d0+d2)+d4)+((d1+d3)+d5)) := (mkj p3 (mkj p4 (mkj p3 (mkj p4 mi))))
private lemma p43 : ((((d0+d1)+d2)+d3)+d4) = ((d3+d0)+((d1+d2)+d4)) := (ml (mpair ms p1))
private lemma p44 : (((((((d0+d1)+d2)+d3)+d4)+d5)+(d6+(d7+(d8+(d9+(d10+d11))))))+d12) = ((d0+d11)+((((d12+(d10+(d9+d8)))+(d7+(d6+d5)))+(d4+(d3+d2)))+d1)) := (mkj (mr p5) (mj (mpair (mpair (mpair (mpair (mpair p1 p3) p11) (mr p3)) p3) p11) (mj (mr p3) (mj p3 p34))))
private lemma p45 : (((((((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7)+d8)+d9)+d10)+d11) = (((d0+(d2+(d4+(d11+(d8+d10)))))+(d1+(d3+(d5+(d7+d9)))))+d6) := (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair p13 p1) p0)) ms) p0) p6) ms) ms) mi)
private lemma p46 : (((((((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7)+d8)+d9)+d10)+d11) = (((d0+(d2+(d4+(d6+(d11+d10)))))+(d1+(d3+(d5+(d7+d9)))))+d8) := (mj (mpair (mpair (mpair (ml (mpair (mpair (mpair (mpair p13 p1) p0) p1) p0)) ms) ms) ms) mi)
private lemma p47 : (((((d0+d1)+d2)+d3)+d4)+d5) = ((d1+(d2+(d3+(d4+d5))))+d0) := (mj (mpair (mpair (mpair p21 mi) mi) mi) mi)
private lemma p48 : (d0+(((d1+d2)+d3)+d4)) = (d1+(d0+((d2+d3)+d4))) := (mr p12)
private lemma p49 : (((d0+d1)+(d2+(d3+d4)))+(d5+d6)) = (((d0+d5)+d3)+((d1+(d2+d4))+d6)) := (mpair (mpair p12 p0) p7)
private lemma p50 : (((((d0+(d1+d2))+d3)+d4)+d5)+d6) = (((d3+d0)+((d4+d1)+d6))+(d2+d5)) := (mpair p36 (mpair p2 ms))
private lemma p51 : ((d0+d1)+(d2+d3)) = ((d3+d1)+(d0+d2)) := (mpair p3 p4)
private lemma p52 : (((d0+(d1+d2))+d3)+d4) = (d2+(((d0+d1)+d3)+d4)) := (ml p19)
private lemma p53 : (((d0+d1)+d2)+d3) = (d1+((d0+d2)+d3)) := (ml p4)
private lemma p54 : (d0+((d1+d2)+d3)) = (d1+(d0+(d2+d3))) := (mr p1)
private lemma p55 : (d0+(d1+(d2+d3))) = (d3+(d0+(d1+d2))) := (mr p3)
private lemma p56 : (((((d0+(d1+(d2+d3)))+d4)+d5)+d6)+d7) = (((d4+d0)+((d5+d1)+((d6+d2)+d7)))+d3) := (mpair p36 (mpair p2 (mpair (ml p21) ms)))
private lemma p57 : ((d0+(d1+d2))+d3) = ((d3+d1)+(d0+d2)) := (mpair ms p0)
private lemma p58 : (d0+((((d1+d2)+d3)+d4)+d5)) = (d1+(d0+(((d2+d3)+d4)+d5))) := (mr p5)
private lemma p59 : (d0+(d1+d2)) = (d2+(d0+d1)) := (mj p0 ms)
private lemma p60 : ((((d0+(d1+d2))+d3)+d4)+d5) = (d1+((((d0+d2)+d3)+d4)+d5)) := (ml (ml p6))
private lemma p61 : ((d0+(d1+(d2+(d3+d4))))+d5) = (d4+((d0+(d1+(d2+d3)))+d5)) := (ml p11)
private lemma p62 : ((d0+d1)+(d2+d3)) = ((d0+d3)+(d1+d2)) := (mpair p1 p3)
private lemma p63 : ((((d0+(d1+d2))+d3)+d4)+d5) = ((d0+(d3+(d4+(d1+d5))))+d2) := (mj (mpair (mpair (mpair p1 (mpair p7 ms)) mi) mi) mi)
private lemma p64 : (d0+(((((d1+d2)+d3)+d4)+d5)+d6)) = (d2+(d0+((((d1+d3)+d4)+d5)+d6))) := (mr (ml p9))
private lemma p65 : (d0+(d1+d2)) = (d2+(d1+d0)) := (mj p3 ms)
private lemma p66 : ((d0+(d1+(d2+d3)))+(d4+d5)) = (((d1+d4)+d2)+((d0+d3)+d5)) := (mpair (mpair p6 p0) p6)
private lemma p67 : (((((d0+d1)+d2)+d3)+d4)+d5) = (((d2+d0)+d5)+((d1+d3)+d4)) := (mpair p36 ms)
private lemma p68 : ((((d0+d1)+d2)+d3)+d4) = ((d0+(d4+(d3+d2)))+d1) := (mj (mpair (mpair p14 p3) ms) mi)
private lemma p69 : (d0+(d1+d2)) = ((d0+d1)+d2) := (mj p1 mi)
private lemma p70 : (d0+((d1+(d2+d3))+d4)) = (d2+(d0+((d1+d3)+d4))) := (mr p6)
private lemma p71 : ((((d0+(d1+d2))+(d3+d4))+(d5+d6))+(d7+d8)) = (((((d1+d3)+d5)+d7)+(((d2+d4)+d6)+d8))+d0) := (mkj (ml p37) (mkj (ml p37) (mkj (ml p37) ms)))
private lemma p72 : (d0+((d1+(d2+d3))+d4)) = (d3+(d0+((d1+d2)+d4))) := (mr p19)
private lemma p73 : (d0+(((d1+(d2+(d3+d4)))+d5)+d6)) = (d3+(d0+(((d1+(d2+d4))+d5)+d6))) := (mr (ml p7))
private lemma p74 : (d0+(d1+(d2+d3))) = ((d0+(d1+d3))+d2) := (mj p1 (mj p1 ms))
private lemma p75 : ((d0+(d1+(d2+d3)))+d4) = ((((d0+d4)+d1)+d2)+d3) := (mpair (mpair p14 mi) mi)
private lemma p76 : (((d0+(d1+d2))+d3)+(d4+(d5+d6))) = ((((d0+d4)+d1)+d5)+((d2+d3)+d6)) := (mpair (mpair (mpair p12 p0) p12) p0)
private lemma p77 : (((((d0+(d1+d2))+d3)+d4)+d5)+d6) = ((((d6+d0)+d3)+d1)+((d2+d4)+d5)) := (mpair (mpair (mpair ms p5) p53) p12)
private lemma p78 : (((((((d0+d1)+d2)+d3)+d4)+d5)+(d6+(d7+(d8+(d9+(d10+d11))))))+d12) = ((d0+d11)+(((d12+(d10+(d9+(d8+(d7+d6)))))+(d3+(d4+d5)))+(d1+d2))) := (mkj p48 (mj (mpair (mpair (mpair (mpair (mpair p1 p17) p3) p17) p17) p3) (mj (mr p11) (mj p11 p34))))
private lemma p79 : (((d0+d1)+d2)+d3) = ((d3+(d2+d1))+d0) := (mkj p1 (mkj p1 ms))
private lemma p80 : ((d0+(d1+(d2+(d3+(d4+d5)))))+d6) = (d4+((d0+(d1+(d2+(d3+d5))))+d6)) := (ml (mr (mr p17)))
private lemma p81 : ((((d0+d1)+d2)+d3)+d4) = ((d0+(d4+(d2+d3)))+d1) := (mj (mpair (mpair p14 p0) ms) mi)
private lemma p82 : ((d0+(d1+(d2+d3)))+d4) = (((d0+(d2+d4))+d1)+d3) := (mpair (mpair p1 (mpair p6 ms)) mi)
private lemma p83 : (((d0+d1)+d2)+d3) = ((d3+(d1+d2))+d0) := (mkj p1 (mkj p4 ms))
private lemma p84 : (((((((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7)+d8)+d9)+d10)+d11) = (((d0+(d2+(d11+(d6+(d8+d10)))))+(d1+(d3+(d5+(d7+d9)))))+d4) := (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml p13) ms) p0) p6) p0) p6) ms) ms) mi)
private lemma p85 : (((d0+d1)+d2)+((d3+d4)+d5)) = ((d1+d4)+((d0+d2)+(d3+d5))) := (mpair p53 p27)
private lemma p86 : ((((((d0+(d1+(d2+d3)))+d4)+d5)+d6)+d7)+d8) = ((((((d4+d0)+d8)+d1)+d5)+d2)+((d3+d6)+d7)) := (mpair (mpair (mpair (mpair (ml p36) ms) p5) p53) p12)
private lemma p87 : (((((((d0+d1)+d2)+d3)+d4)+d5)+(d6+(d7+(d8+(d9+(d10+d11))))))+d12) = ((d0+d11)+((((d12+(d10+(d9+(d8+(d7+d6)))))+(d5+(d4+d3)))+d2)+d1)) := (mkj p58 (mj (mpair (mpair (mpair (mpair p62 p3) p11) p55) p3) (mj (mr p11) (mj p11 p34))))
private lemma p88 : (((((((d0+d1)+((d2+d3)+d4))+d5)+d6)+d7)+d8)+d9) = ((((((d1+(d3+(d5+(d7+d9))))+d0)+d2)+d6)+d8)+d4) := (mj (mpair (mpair (mpair (mpair (mpair (ml p36) p67) p12) p4) p1) ms) mi)
private lemma p89 : (d0+(d1+(d2+d3))) = ((d2+(d1+d0))+d3) := (mj p19 p28)
private lemma p90 : (d0+(((((((d1+d2)+d3)+d4)+d5)+d6)+d7)+d8)) = (d1+(d0+((((((d2+d3)+d4)+d5)+d6)+d7)+d8))) := (mr (ml p22))
private lemma p91 : (((d0+d1)+(d2+(d3+d4)))+d5) = ((((d0+d2)+d5)+d3)+(d1+d4)) := (mpair (mpair (ml (mpair p1 p0)) ms) p0)
private lemma p92 : (((((d0+d1)+d2)+d3)+d4)+((((d5+d6)+d7)+d8)+d9)) = ((d1+d6)+((((d0+d2)+d3)+d4)+(((d5+d7)+d8)+d9))) := (mpair (ml p9) (mr p9))
private lemma p93 : (((d0+(d1+d2))+(d3+d4))+d5) = ((d3+d1)+(((d0+d2)+d4)+d5)) := (ml (mpair p0 p6))
private lemma p94 : (((((d0+d1)+((d2+d3)+((d4+d5)+d6)))+d7)+d8)+d9) = ((((((d1+(d3+(d5+(d7+d9))))+d0)+d2)+d4)+d8)+d6) := (mj (mpair (mpair (mpair (ml p36) p50) p1) ms) mi)
private lemma p95 : ((((d0+d1)+d2)+d3)+d4) = ((d2+(d3+(d4+d1)))+d0) := (mj (mpair (mpair (mpair ms p55) mi) mi) mi)
private lemma p96 : (((((d0+d1)+d2)+d3)+d4)+d5) = ((d0+(d3+(d2+(d5+d4))))+d1) := (mj (mpair (mpair (mpair p14 p0) mi) ms) mi)
private lemma p97 : ((d0+d1)+((d2+d3)+((d4+d5)+d6))) = (((((d5+(d3+d1))+d4)+d2)+d0)+d6) := (mj (ml (mpair ms p52)) p40)
private lemma p98 : (d0+(d1+(d2+d3))) = (d2+(d0+(d1+d3))) := (mj p0 (mj p0 mi))
private lemma p99 : (d0+((((((((d1+d2)+d3)+d4)+d5)+d6)+d7)+d8)+d9)) = (d1+(d0+(((((((d2+d3)+d4)+d5)+d6)+d7)+d8)+d9))) := (mr (ml (ml p22)))
private lemma p100 : (((((d0+d1)+d2)+d3)+d4)+d5) = ((d2+(d3+(d4+(d5+d0))))+d1) := (mj (mpair (mpair (mpair (mpair p61 ms) mi) mi) mi) mi)
private lemma p101 : ((((d0+d1)+d2)+d3)+d4) = ((d1+(d4+(d2+d3)))+d0) := (mj (mpair (mpair p21 p0) ms) mi)
private lemma p102 : ((d0+(d1+d2))+d3) = ((d0+(d1+d3))+d2) := (mpair p1 p14)
private lemma p103 : (((d0+d1)+d2)+d3) = ((d3+(d2+d0))+d1) := (mkj p1 (mkj p1 mi))
private lemma p104 : (((((((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7)+d8)+d9)+d10)+(d11+d12)) = (((d11+(d8+(d6+(d4+(d2+d0)))))+(d10+d12))+(d9+(d7+(d5+(d3+d1))))) := (mkj (ml p62) (mkj p4 (mkj p0 (mkj p1 p18))))
private lemma p105 : (((((((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7)+d8)+d9)+d10)+(d11+(d12+(d13+(d14+(d15+d16)))))) = (((d0+(d2+(d4+(d6+(d8+d11)))))+(d16+(d15+(d14+(d13+(d12+d10))))))+(d1+(d3+(d5+(d7+d9))))) := (mj (mpair (mpair (mpair (mpair (mpair p15 p12) p0) p12) ms) (mr (mr p11))) (mm mi (mj p11 p34)))
private lemma p106 : ((d0+d1)+d2) = (d1+(d0+d2)) := (mkj p3 ms)
private lemma p107 : ((((d0+d1)+d2)+d3)+(((d4+d5)+d6)+d7)) = ((d1+d5)+(((d0+d2)+d3)+((d4+d6)+d7))) := (mpair p9 p25)
private lemma p108 : (d0+((d1+(d2+(d3+d4)))+d5)) = (d3+(d0+((d1+(d2+d4))+d5))) := (mr p7)
private lemma p109 : (((((((((((d0+d1)+d2)+d3)+d4)+d5)+d6)+d7)+d8)+d9)+d10)+d11) = (((d0+(d2+(d4+(d6+(d8+d11)))))+(d1+(d3+(d5+(d7+d9)))))+d10) := (mj (mpair (ml (mpair (mpair (mpair (mpair (mpair (mpair p13 p1) p0) p1) p0) p1) ms)) ms) mi)
private lemma p110 : (((d0+(d1+d2))+d3)+d4) = (d1+(((d0+d2)+d3)+d4)) := (ml p6)
private lemma p111 : ((d0+d1)+(d2+d3)) = ((d3+d0)+(d1+d2)) := (mpair p3 p1)
private lemma p112 : ((d0+(d1+(d2+d3)))+(d4+(d5+d6))) = (((((d1+d4)+d0)+d5)+d2)+(d3+d6)) := (mpair (mpair (mpair (mpair p6 p0) p1) p0) p1)
private lemma p113 : ((((d0+(d1+d2))+d3)+d4)+d5) = (((d3+d0)+((d4+d2)+d5))+d1) := (mpair p2 (mpair (ml (mpair ms ms)) ms))
private lemma p114 : (((d0+d1)+d2)+d3) = (d0+(d1+(d2+d3))) := (mj (mpair (mpair mi mi) mi) mi)

end

set_option maxHeartbeats 4500000 in
private lemma family4 {I : Finset (Fin n)} {P Q : Multiset (Fin n)}
    {a0 b0 a1 b1 a2 b2 a3 b3 : Multiset (Fin n)}
    {M0 M1 M2 M3 : Multiset (Fin n) → Prop}
    (hb : Bound J L) (hc : (J.induce (I : Set (Fin n))ᶜ).Connected)
    (hn : (P+Q+I.val).Nodup) (hp : (P+I.val).card = L) (np : P ≠ 0)
    (E0 : a0.card = b0.card) (u0 : M0 a0) (v0 : M0 b0)
    (E1 : a1.card = b1.card) (u1 : M1 a1) (v1 : M1 b1)
    (E2 : a2.card = b2.card) (u2 : M2 a2) (v2 : M2 b2)
    (E3 : a3.card = b3.card) (u3 : M3 a3) (v3 : M3 b3)
    (pa : P = a0+a1+a2+a3) (qb : Q = b0+b1+b2+b3)
    (t0 : ∀ {r1 r2 r3}, M1 r1 → M2 r2 → M3 r3 →
      Cut J (I.val+r1+r2+r3) a0 b0 (I.val+r1+r2+r3))
    (t1 : ∀ {r0 r2 r3}, M0 r0 → M2 r2 → M3 r3 →
      Cut J (I.val+r0+r2+r3) a1 b1 (I.val+r0+r2+r3))
    (t2 : ∀ {r0 r1 r3}, M0 r0 → M1 r1 → M3 r3 →
      Cut J (I.val+r0+r1+r3) a2 b2 (I.val+r0+r1+r3))
    (t3 : ∀ {r0 r1 r2}, M0 r0 → M1 r1 → M2 r2 →
      Cut J (I.val+r0+r1+r2) a3 b3 (I.val+r0+r1+r2)) : False := by
  subst P Q
  have H (d : ℕ) : Safe J I.val d a0 b0 ∧
      Safe J I.val d a1 b1 ∧
      Safe J I.val d a2 b2 ∧
      Safe J I.val d a3 b3 := by
    induction d with
    | zero => exact ⟨Safe.zero, Safe.zero, Safe.zero, Safe.zero⟩
    | succ d ih =>
      obtain ⟨g0, g1, g2, g3⟩ := ih
      refine ⟨Safe.step g0 ?_, Safe.step g1 ?_, Safe.step g2 ?_, Safe.step g3 ?_⟩
      · intro x y p h h₀ hd hx
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a2+b2+a3+b3+I.val) (mkj (mpair (ml (mpair (mpair p85 p4) p3)) ms) (mj (mpair p1 p0) mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a1+b1+a3+b3+I.val) (mkj (mpair (ml (mpair (mpair p107 p4) p3)) ms) (mj (mpair p1 p0) mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a1+b1+a2+b2+I.val) (mj (ml (mpair (mpair p5 p48) p37)) (mm (mkj p3 (mkj p4 mi)) mi))))
        have lp : (a0+(I.val+r1+r2+r3)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c1, c2, c3]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a0+b0+(I.val+(a1+b1)+(a2+b2)+(a3+b3))).Nodup := reorder hn (mj (ml (mpair p5 p48)) (mkj (ml p37) (mkj (ml p37) ms)))
        exact (Cut.same hb lp E0 (t0 f1 f2 f3)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (le_rfl) l1) l2) l3)) hw)).blocks h (((h₀.plus h1).plus h2).plus h3)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a2+b2+a3+b3+I.val) (mkj (mpair (ml (mpair (mpair p85 p4) p3)) ms) (mj p37 mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a0+b0+a3+b3+I.val) (mkj (mpair (ml (mpair (mpair (mpair p5 p48) p4) p3)) ms) (mj (mpair p1 p0) mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a0+b0+a2+b2+I.val) (mj (ml (mpair p107 p37)) (mm (mkj p3 (mkj p4 mi)) mi))))
        have lp : (a1+(I.val+r0+r2+r3)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c2, c3]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a1+b1+(I.val+(a0+b0)+(a2+b2)+(a3+b3))).Nodup := reorder hn (mj (ml p107) (mkj (ml p37) (mkj (ml p37) ms)))
        exact (Cut.same hb lp E1 (t1 f0 f2 f3)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (le_rfl) l0) l2) l3)) hw)).blocks h (((h₀.plus h0).plus h2).plus h3)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a1+b1+a3+b3+I.val) (mj (ml (mpair p85 (mpair p12 p54))) (mm (mkj p3 (mkj p4 mi)) mi))))
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a0+b0+a3+b3+I.val) (mj (ml (mpair p85 p85)) (mm (mkj p3 (mkj p4 mi)) mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a0+b0+a1+b1+I.val) (mj (ml (mpair p85 p37)) (mm (mkj p3 (mkj p4 mi)) mi))))
        have lp : (a2+(I.val+r0+r1+r3)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c1, c3]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a2+b2+(I.val+(a0+b0)+(a1+b1)+(a3+b3))).Nodup := reorder hn (mj (ml p85) (mkj (ml p37) (mkj (ml p37) ms)))
        exact (Cut.same hb lp E2 (t2 f0 f1 f3)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (le_rfl) l0) l1) l3)) hw)).blocks h (((h₀.plus h0).plus h1).plus h3)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a1+b1+a2+b2+I.val) (mj (ml (mpair p37 (mpair p12 p54))) (mm (mkj p3 (mkj p4 mi)) mi))))
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a0+b0+a2+b2+I.val) (mj (ml (mpair p37 p85)) (mm (mkj p3 (mkj p4 mi)) mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a0+b0+a1+b1+I.val) (mj (ml (mpair p37 p37)) (mm (mkj p3 (mkj p4 mi)) mi))))
        have lp : (a3+(I.val+r0+r1+r2)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c1, c2]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a3+b3+(I.val+(a0+b0)+(a1+b1)+(a2+b2))).Nodup := reorder hn (mj (ml p37) (mkj (ml p37) (mkj (ml p37) ms)))
        exact (Cut.same hb lp E3 (t3 f0 f1 f2)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (le_rfl) l0) l1) l2)) hw)).blocks h (((h₀.plus h0).plus h1).plus h2)
  have Z0 := closed (fun d => (H d).1) hc (partND hn (a1+b1+a2+b2+a3+b3) (mj (mpair (ml (mpair p5 p48)) ms) p42)) E0
  have Z1 := closed (fun d => (H d).2.1) hc (partND hn (a0+b0+a2+b2+a3+b3) (mj (mpair (ml p107) ms) p42)) E1
  have Z2 := closed (fun d => (H d).2.2.1) hc (partND hn (a0+b0+a1+b1+a3+b3) (mj (mpair (ml p85) ms) p42)) E2
  have Z3 := closed (fun d => (H d).2.2.2) hc (partND hn (a0+b0+a1+b1+a2+b2) (mj (mpair (ml p37) ms) p42)) E3
  exact np (by simp [Z0, Z1, Z2, Z3])

set_option maxHeartbeats 4500000 in
private lemma family5 {I : Finset (Fin n)} {P Q : Multiset (Fin n)}
    {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 : Multiset (Fin n)}
    {M0 M1 M2 M3 M4 : Multiset (Fin n) → Prop}
    (hb : Bound J L) (hc : (J.induce (I : Set (Fin n))ᶜ).Connected)
    (hn : (P+Q+I.val).Nodup) (hp : (P+I.val).card = L) (np : P ≠ 0)
    (E0 : a0.card = b0.card) (u0 : M0 a0) (v0 : M0 b0)
    (E1 : a1.card = b1.card) (u1 : M1 a1) (v1 : M1 b1)
    (E2 : a2.card = b2.card) (u2 : M2 a2) (v2 : M2 b2)
    (E3 : a3.card = b3.card) (u3 : M3 a3) (v3 : M3 b3)
    (E4 : a4.card = b4.card) (u4 : M4 a4) (v4 : M4 b4)
    (pa : P = a0+a1+a2+a3+a4) (qb : Q = b0+b1+b2+b3+b4)
    (t0 : ∀ {r1 r2 r3 r4}, M1 r1 → M2 r2 → M3 r3 → M4 r4 →
      Cut J (I.val+r1+r2+r3+r4) a0 b0 (I.val+r1+r2+r3+r4))
    (t1 : ∀ {r0 r2 r3 r4}, M0 r0 → M2 r2 → M3 r3 → M4 r4 →
      Cut J (I.val+r0+r2+r3+r4) a1 b1 (I.val+r0+r2+r3+r4))
    (t2 : ∀ {r0 r1 r3 r4}, M0 r0 → M1 r1 → M3 r3 → M4 r4 →
      Cut J (I.val+r0+r1+r3+r4) a2 b2 (I.val+r0+r1+r3+r4))
    (t3 : ∀ {r0 r1 r2 r4}, M0 r0 → M1 r1 → M2 r2 → M4 r4 →
      Cut J (I.val+r0+r1+r2+r4) a3 b3 (I.val+r0+r1+r2+r4))
    (t4 : ∀ {r0 r1 r2 r3}, M0 r0 → M1 r1 → M2 r2 → M3 r3 →
      Cut J (I.val+r0+r1+r2+r3) a4 b4 (I.val+r0+r1+r2+r3)) : False := by
  subst P Q
  have H (d : ℕ) : Safe J I.val d a0 b0 ∧
      Safe J I.val d a1 b1 ∧
      Safe J I.val d a2 b2 ∧
      Safe J I.val d a3 b3 ∧
      Safe J I.val d a4 b4 := by
    induction d with
    | zero => exact ⟨Safe.zero, Safe.zero, Safe.zero, Safe.zero, Safe.zero⟩
    | succ d ih =>
      obtain ⟨g0, g1, g2, g3, g4⟩ := ih
      refine ⟨Safe.step g0 ?_, Safe.step g1 ?_, Safe.step g2 ?_, Safe.step g3 ?_, Safe.step g4 ?_⟩
      · intro x y p h h₀ hd hx
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a2+b2+a3+b3+a4+b4+I.val) (mkj (mpair (ml (mpair (mpair (mpair (mpair p107 p53) p27) p4) p3)) ms) (mj (mpair p1 p0) mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a1+b1+a3+b3+a4+b4+I.val) (mkj (mpair (ml (mpair (mpair (mpair (mpair p92 p53) p27) p4) p3)) ms) (mj (mpair p1 p0) mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a1+b1+a2+b2+a4+b4+I.val) (mj (ml (mpair (mpair (ml p5) p58) p85)) (mm p42 mi))))
        obtain ⟨r4, f4, c4, l4, h4⟩ := selectSide u4 v4 E4
          (g4.other h h₀ hd hx (partND hn (a1+b1+a2+b2+a3+b3+I.val) (mj (ml (mpair (mpair (ml p5) p58) p37)) (mm p42 mi))))
        have lp : (a0+(I.val+r1+r2+r3+r4)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c1, c2, c3, c4]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a0+b0+(I.val+(a1+b1)+(a2+b2)+(a3+b3)+(a4+b4))).Nodup := reorder hn (mj (ml (mpair (ml p5) p58)) p71)
        exact (Cut.same hb lp E0 (t0 f1 f2 f3 f4)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) l1) l2) l3) l4)) hw)).blocks h ((((h₀.plus h1).plus h2).plus h3).plus h4)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a2+b2+a3+b3+a4+b4+I.val) (mkj (mpair (ml (mpair (mpair (mpair (mpair p107 p53) p27) p4) p3)) ms) (mj p37 mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a0+b0+a3+b3+a4+b4+I.val) (mkj (mpair (ml (mpair (mpair (mpair (mpair (mpair (ml p5) p58) p53) p27) p4) p3)) ms) (mj (mpair p1 p0) mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a0+b0+a2+b2+a4+b4+I.val) (mj (ml (mpair p92 p85)) (mm p42 mi))))
        obtain ⟨r4, f4, c4, l4, h4⟩ := selectSide u4 v4 E4
          (g4.other h h₀ hd hx (partND hn (a0+b0+a2+b2+a3+b3+I.val) (mj (ml (mpair p92 p37)) (mm p42 mi))))
        have lp : (a1+(I.val+r0+r2+r3+r4)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c2, c3, c4]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a1+b1+(I.val+(a0+b0)+(a2+b2)+(a3+b3)+(a4+b4))).Nodup := reorder hn (mj (ml p92) p71)
        exact (Cut.same hb lp E1 (t1 f0 f2 f3 f4)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) l0) l2) l3) l4)) hw)).blocks h ((((h₀.plus h0).plus h2).plus h3).plus h4)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a1+b1+a3+b3+a4+b4+I.val) (mj (ml (mpair p107 (mpair p5 p48))) (mm p42 mi))))
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a0+b0+a3+b3+a4+b4+I.val) (mj (ml (mpair p107 p107)) (mm p42 mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a4+b4+I.val) (mj (ml (mpair p107 p85)) (mm p42 mi))))
        obtain ⟨r4, f4, c4, l4, h4⟩ := selectSide u4 v4 E4
          (g4.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a3+b3+I.val) (mj (ml (mpair p107 p37)) (mm p42 mi))))
        have lp : (a2+(I.val+r0+r1+r3+r4)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c1, c3, c4]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a2+b2+(I.val+(a0+b0)+(a1+b1)+(a3+b3)+(a4+b4))).Nodup := reorder hn (mj (ml p107) p71)
        exact (Cut.same hb lp E2 (t2 f0 f1 f3 f4)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) l0) l1) l3) l4)) hw)).blocks h ((((h₀.plus h0).plus h1).plus h3).plus h4)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a1+b1+a2+b2+a4+b4+I.val) (mj (ml (mpair p85 (mpair p5 p48))) (mm p42 mi))))
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a0+b0+a2+b2+a4+b4+I.val) (mj (ml (mpair p85 p107)) (mm p42 mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a4+b4+I.val) (mj (ml (mpair p85 p85)) (mm p42 mi))))
        obtain ⟨r4, f4, c4, l4, h4⟩ := selectSide u4 v4 E4
          (g4.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a2+b2+I.val) (mj (ml (mpair p85 p37)) (mm p42 mi))))
        have lp : (a3+(I.val+r0+r1+r2+r4)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c1, c2, c4]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a3+b3+(I.val+(a0+b0)+(a1+b1)+(a2+b2)+(a4+b4))).Nodup := reorder hn (mj (ml p85) p71)
        exact (Cut.same hb lp E3 (t3 f0 f1 f2 f4)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) l0) l1) l2) l4)) hw)).blocks h ((((h₀.plus h0).plus h1).plus h2).plus h4)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a1+b1+a2+b2+a3+b3+I.val) (mj (ml (mpair p37 (mpair p5 p48))) (mm p42 mi))))
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a0+b0+a2+b2+a3+b3+I.val) (mj (ml (mpair p37 p107)) (mm p42 mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a3+b3+I.val) (mj (ml (mpair p37 p85)) (mm p42 mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a2+b2+I.val) (mj (ml (mpair p37 p37)) (mm p42 mi))))
        have lp : (a4+(I.val+r0+r1+r2+r3)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c1, c2, c3]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a4+b4+(I.val+(a0+b0)+(a1+b1)+(a2+b2)+(a3+b3))).Nodup := reorder hn (mj (ml p37) p71)
        exact (Cut.same hb lp E4 (t4 f0 f1 f2 f3)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) l0) l1) l2) l3)) hw)).blocks h ((((h₀.plus h0).plus h1).plus h2).plus h3)
  have Z0 := closed (fun d => (H d).1) hc (partND hn (a1+b1+a2+b2+a3+b3+a4+b4) (mj (mpair (ml (mpair (ml p5) p58)) ms) p10)) E0
  have Z1 := closed (fun d => (H d).2.1) hc (partND hn (a0+b0+a2+b2+a3+b3+a4+b4) (mj (mpair (ml p92) ms) p10)) E1
  have Z2 := closed (fun d => (H d).2.2.1) hc (partND hn (a0+b0+a1+b1+a3+b3+a4+b4) (mj (mpair (ml p107) ms) p10)) E2
  have Z3 := closed (fun d => (H d).2.2.2.1) hc (partND hn (a0+b0+a1+b1+a2+b2+a4+b4) (mj (mpair (ml p85) ms) p10)) E3
  have Z4 := closed (fun d => (H d).2.2.2.2) hc (partND hn (a0+b0+a1+b1+a2+b2+a3+b3) (mj (mpair (ml p37) ms) p10)) E4
  exact np (by simp [Z0, Z1, Z2, Z3, Z4])

set_option maxHeartbeats 4500000 in
private lemma family6 {I : Finset (Fin n)} {P Q : Multiset (Fin n)}
    {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Multiset (Fin n)}
    {M0 M1 M2 M3 M4 M5 : Multiset (Fin n) → Prop}
    (hb : Bound J L) (hc : (J.induce (I : Set (Fin n))ᶜ).Connected)
    (hn : (P+Q+I.val).Nodup) (hp : (P+I.val).card = L) (np : P ≠ 0)
    (E0 : a0.card = b0.card) (u0 : M0 a0) (v0 : M0 b0)
    (E1 : a1.card = b1.card) (u1 : M1 a1) (v1 : M1 b1)
    (E2 : a2.card = b2.card) (u2 : M2 a2) (v2 : M2 b2)
    (E3 : a3.card = b3.card) (u3 : M3 a3) (v3 : M3 b3)
    (E4 : a4.card = b4.card) (u4 : M4 a4) (v4 : M4 b4)
    (E5 : a5.card = b5.card) (u5 : M5 a5) (v5 : M5 b5)
    (pa : P = a0+a1+a2+a3+a4+a5) (qb : Q = b0+b1+b2+b3+b4+b5)
    (t0 : ∀ {r1 r2 r3 r4 r5}, M1 r1 → M2 r2 → M3 r3 → M4 r4 → M5 r5 →
      Cut J (I.val+r1+r2+r3+r4+r5) a0 b0 (I.val+r1+r2+r3+r4+r5))
    (t1 : ∀ {r0 r2 r3 r4 r5}, M0 r0 → M2 r2 → M3 r3 → M4 r4 → M5 r5 →
      Cut J (I.val+r0+r2+r3+r4+r5) a1 b1 (I.val+r0+r2+r3+r4+r5))
    (t2 : ∀ {r0 r1 r3 r4 r5}, M0 r0 → M1 r1 → M3 r3 → M4 r4 → M5 r5 →
      Cut J (I.val+r0+r1+r3+r4+r5) a2 b2 (I.val+r0+r1+r3+r4+r5))
    (t3 : ∀ {r0 r1 r2 r4 r5}, M0 r0 → M1 r1 → M2 r2 → M4 r4 → M5 r5 →
      Cut J (I.val+r0+r1+r2+r4+r5) a3 b3 (I.val+r0+r1+r2+r4+r5))
    (t4 : ∀ {r0 r1 r2 r3 r5}, M0 r0 → M1 r1 → M2 r2 → M3 r3 → M5 r5 →
      Cut J (I.val+r0+r1+r2+r3+r5) a4 b4 (I.val+r0+r1+r2+r3+r5))
    (t5 : ∀ {r0 r1 r2 r3 r4}, M0 r0 → M1 r1 → M2 r2 → M3 r3 → M4 r4 →
      Cut J (I.val+r0+r1+r2+r3+r4) a5 b5 (I.val+r0+r1+r2+r3+r4)) : False := by
  subst P Q
  have H (d : ℕ) : Safe J I.val d a0 b0 ∧
      Safe J I.val d a1 b1 ∧
      Safe J I.val d a2 b2 ∧
      Safe J I.val d a3 b3 ∧
      Safe J I.val d a4 b4 ∧
      Safe J I.val d a5 b5 := by
    induction d with
    | zero => exact ⟨Safe.zero, Safe.zero, Safe.zero, Safe.zero, Safe.zero, Safe.zero⟩
    | succ d ih =>
      obtain ⟨g0, g1, g2, g3, g4, g5⟩ := ih
      refine ⟨Safe.step g0 ?_, Safe.step g1 ?_, Safe.step g2 ?_, Safe.step g3 ?_, Safe.step g4 ?_, Safe.step g5 ?_⟩
      · intro x y p h h₀ hd hx
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a2+b2+a3+b3+a4+b4+a5+b5+I.val) (mj (ml (mpair (mpair p22 p35) (mpair (ml p5) p58))) (mm p10 mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a1+b1+a3+b3+a4+b4+a5+b5+I.val) (mj (ml (mpair (mpair p22 p35) p92)) (mm p10 mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a1+b1+a2+b2+a4+b4+a5+b5+I.val) (mj (ml (mpair (mpair p22 p35) p107)) (mm p10 mi))))
        obtain ⟨r4, f4, c4, l4, h4⟩ := selectSide u4 v4 E4
          (g4.other h h₀ hd hx (partND hn (a1+b1+a2+b2+a3+b3+a5+b5+I.val) (mj (ml (mpair (mpair p22 p35) p85)) (mm p10 mi))))
        obtain ⟨r5, f5, c5, l5, h5⟩ := selectSide u5 v5 E5
          (g5.other h h₀ hd hx (partND hn (a1+b1+a2+b2+a3+b3+a4+b4+I.val) (mj (ml (mpair (mpair p22 p35) p37)) (mm p10 mi))))
        have lp : (a0+(I.val+r1+r2+r3+r4+r5)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c1, c2, c3, c4, c5]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a0+b0+(I.val+(a1+b1)+(a2+b2)+(a3+b3)+(a4+b4)+(a5+b5))).Nodup := reorder hn (mj (ml (mpair p22 p35)) (mkj (ml p37) p71))
        exact (Cut.same hb lp E0 (t0 f1 f2 f3 f4 f5)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) l1) l2) l3) l4) l5)) hw)).blocks h (((((h₀.plus h1).plus h2).plus h3).plus h4).plus h5)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a2+b2+a3+b3+a4+b4+a5+b5+I.val) (mj (ml (mpair (mpair p39 p64) (mpair (ml p5) p58))) (mm p10 mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a0+b0+a3+b3+a4+b4+a5+b5+I.val) (mj (ml (mpair (mpair p39 p64) p92)) (mm p10 mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a0+b0+a2+b2+a4+b4+a5+b5+I.val) (mj (ml (mpair (mpair p39 p64) p107)) (mm p10 mi))))
        obtain ⟨r4, f4, c4, l4, h4⟩ := selectSide u4 v4 E4
          (g4.other h h₀ hd hx (partND hn (a0+b0+a2+b2+a3+b3+a5+b5+I.val) (mj (ml (mpair (mpair p39 p64) p85)) (mm p10 mi))))
        obtain ⟨r5, f5, c5, l5, h5⟩ := selectSide u5 v5 E5
          (g5.other h h₀ hd hx (partND hn (a0+b0+a2+b2+a3+b3+a4+b4+I.val) (mj (ml (mpair (mpair p39 p64) p37)) (mm p10 mi))))
        have lp : (a1+(I.val+r0+r2+r3+r4+r5)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c2, c3, c4, c5]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a1+b1+(I.val+(a0+b0)+(a2+b2)+(a3+b3)+(a4+b4)+(a5+b5))).Nodup := reorder hn (mj (ml (mpair p39 p64)) (mkj (ml p37) p71))
        exact (Cut.same hb lp E1 (t1 f0 f2 f3 f4 f5)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) l0) l2) l3) l4) l5)) hw)).blocks h (((((h₀.plus h0).plus h2).plus h3).plus h4).plus h5)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a1+b1+a3+b3+a4+b4+a5+b5+I.val) (mj (ml (mpair p92 (mpair (ml p5) p58))) (mm p10 mi))))
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a0+b0+a3+b3+a4+b4+a5+b5+I.val) (mj (ml (mpair p92 p92)) (mm p10 mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a4+b4+a5+b5+I.val) (mj (ml (mpair p92 p107)) (mm p10 mi))))
        obtain ⟨r4, f4, c4, l4, h4⟩ := selectSide u4 v4 E4
          (g4.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a3+b3+a5+b5+I.val) (mj (ml (mpair p92 p85)) (mm p10 mi))))
        obtain ⟨r5, f5, c5, l5, h5⟩ := selectSide u5 v5 E5
          (g5.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a3+b3+a4+b4+I.val) (mj (ml (mpair p92 p37)) (mm p10 mi))))
        have lp : (a2+(I.val+r0+r1+r3+r4+r5)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c1, c3, c4, c5]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a2+b2+(I.val+(a0+b0)+(a1+b1)+(a3+b3)+(a4+b4)+(a5+b5))).Nodup := reorder hn (mj (ml p92) (mkj (ml p37) p71))
        exact (Cut.same hb lp E2 (t2 f0 f1 f3 f4 f5)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) l0) l1) l3) l4) l5)) hw)).blocks h (((((h₀.plus h0).plus h1).plus h3).plus h4).plus h5)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a1+b1+a2+b2+a4+b4+a5+b5+I.val) (mj (ml (mpair p107 (mpair (ml p5) p58))) (mm p10 mi))))
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a0+b0+a2+b2+a4+b4+a5+b5+I.val) (mj (ml (mpair p107 p92)) (mm p10 mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a4+b4+a5+b5+I.val) (mj (ml (mpair p107 p107)) (mm p10 mi))))
        obtain ⟨r4, f4, c4, l4, h4⟩ := selectSide u4 v4 E4
          (g4.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a2+b2+a5+b5+I.val) (mj (ml (mpair p107 p85)) (mm p10 mi))))
        obtain ⟨r5, f5, c5, l5, h5⟩ := selectSide u5 v5 E5
          (g5.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a2+b2+a4+b4+I.val) (mj (ml (mpair p107 p37)) (mm p10 mi))))
        have lp : (a3+(I.val+r0+r1+r2+r4+r5)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c1, c2, c4, c5]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a3+b3+(I.val+(a0+b0)+(a1+b1)+(a2+b2)+(a4+b4)+(a5+b5))).Nodup := reorder hn (mj (ml p107) (mkj (ml p37) p71))
        exact (Cut.same hb lp E3 (t3 f0 f1 f2 f4 f5)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) l0) l1) l2) l4) l5)) hw)).blocks h (((((h₀.plus h0).plus h1).plus h2).plus h4).plus h5)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a1+b1+a2+b2+a3+b3+a5+b5+I.val) (mj (ml (mpair p85 (mpair (ml p5) p58))) (mm p10 mi))))
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a0+b0+a2+b2+a3+b3+a5+b5+I.val) (mj (ml (mpair p85 p92)) (mm p10 mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a3+b3+a5+b5+I.val) (mj (ml (mpair p85 p107)) (mm p10 mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a2+b2+a5+b5+I.val) (mj (ml (mpair p85 p85)) (mm p10 mi))))
        obtain ⟨r5, f5, c5, l5, h5⟩ := selectSide u5 v5 E5
          (g5.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a2+b2+a3+b3+I.val) (mj (ml (mpair p85 p37)) (mm p10 mi))))
        have lp : (a4+(I.val+r0+r1+r2+r3+r5)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c1, c2, c3, c5]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a4+b4+(I.val+(a0+b0)+(a1+b1)+(a2+b2)+(a3+b3)+(a5+b5))).Nodup := reorder hn (mj (ml p85) (mkj (ml p37) p71))
        exact (Cut.same hb lp E4 (t4 f0 f1 f2 f3 f5)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) l0) l1) l2) l3) l5)) hw)).blocks h (((((h₀.plus h0).plus h1).plus h2).plus h3).plus h5)
      · intro x y p h h₀ hd hx
        obtain ⟨r0, f0, c0, l0, h0⟩ := selectSide u0 v0 E0
          (g0.other h h₀ hd hx (partND hn (a1+b1+a2+b2+a3+b3+a4+b4+I.val) (mj (ml (mpair p37 (mpair (ml p5) p58))) (mm p10 mi))))
        obtain ⟨r1, f1, c1, l1, h1⟩ := selectSide u1 v1 E1
          (g1.other h h₀ hd hx (partND hn (a0+b0+a2+b2+a3+b3+a4+b4+I.val) (mj (ml (mpair p37 p92)) (mm p10 mi))))
        obtain ⟨r2, f2, c2, l2, h2⟩ := selectSide u2 v2 E2
          (g2.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a3+b3+a4+b4+I.val) (mj (ml (mpair p37 p107)) (mm p10 mi))))
        obtain ⟨r3, f3, c3, l3, h3⟩ := selectSide u3 v3 E3
          (g3.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a2+b2+a4+b4+I.val) (mj (ml (mpair p37 p85)) (mm p10 mi))))
        obtain ⟨r4, f4, c4, l4, h4⟩ := selectSide u4 v4 E4
          (g4.other h h₀ hd hx (partND hn (a0+b0+a1+b1+a2+b2+a3+b3+I.val) (mj (ml (mpair p37 p37)) (mm p10 mi))))
        have lp : (a5+(I.val+r0+r1+r2+r3+r4)).card = L := by
          simp only [Multiset.card_add] at hp ⊢
          rw [c0, c1, c2, c3, c4]
          exact Eq.trans (by ac_rfl) hp
        have hw : (a5+b5+(I.val+(a0+b0)+(a1+b1)+(a2+b2)+(a3+b3)+(a4+b4))).Nodup := reorder hn (mj (ml p37) (mkj (ml p37) p71))
        exact (Cut.same hb lp E5 (t5 f0 f1 f2 f3 f4)
          (Multiset.nodup_of_le (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_rfl) l0) l1) l2) l3) l4)) hw)).blocks h (((((h₀.plus h0).plus h1).plus h2).plus h3).plus h4)
  have Z0 := closed (fun d => (H d).1) hc (partND hn (a1+b1+a2+b2+a3+b3+a4+b4+a5+b5) (mj (mpair (ml (mpair p22 p35)) ms) (mkj p3 (mkj p4 p10)))) E0
  have Z1 := closed (fun d => (H d).2.1) hc (partND hn (a0+b0+a2+b2+a3+b3+a4+b4+a5+b5) (mj (mpair (ml (mpair p39 p64)) ms) (mkj p3 (mkj p4 p10)))) E1
  have Z2 := closed (fun d => (H d).2.2.1) hc (partND hn (a0+b0+a1+b1+a3+b3+a4+b4+a5+b5) (mj (mpair (ml p92) ms) (mkj p3 (mkj p4 p10)))) E2
  have Z3 := closed (fun d => (H d).2.2.2.1) hc (partND hn (a0+b0+a1+b1+a2+b2+a4+b4+a5+b5) (mj (mpair (ml p107) ms) (mkj p3 (mkj p4 p10)))) E3
  have Z4 := closed (fun d => (H d).2.2.2.2.1) hc (partND hn (a0+b0+a1+b1+a2+b2+a3+b3+a5+b5) (mj (mpair (ml p85) ms) (mkj p3 (mkj p4 p10)))) E4
  have Z5 := closed (fun d => (H d).2.2.2.2.2) hc (partND hn (a0+b0+a1+b1+a2+b2+a3+b3+a4+b4) (mj (mpair (ml p37) ms) (mkj p3 (mkj p4 p10)))) E5
  exact np (by simp [Z0, Z1, Z2, Z3, Z4, Z5])

set_option maxHeartbeats 800000 in
theorem ex0_  : Case J L [] [] := by
  rintro a0 a1 e0 e1 _ _ I hi _ hn hp hq np nq bound hc _
  suffices h : Apart J a0 a1 I.val from (h hn).cut hc hn np nq
  intro nd
  apply exclude e0 e1 nd
  intro x y s t u v z ex ey fl fr gl gr br nz
  apply excess bound nz hp hq
    ((fl.j br).j gr)
    ((fr.rev.j br).j gl.rev)
    (u + t) (s + v) _ _ x y z
  all_goals
    rw [ex, ey, hi]
    simp only [Multiset.coe_nil, add_zero]
    ac_rfl


set_option maxHeartbeats 3000000 in
theorem dispatch0  (t : List (Fin n))
    (h : t.Perm []) : Case J L [] t := by
  have hm := List.mem_permutations'.mpr h
  change t ∈ [[]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst t
  exact ex0_

section
variable {w0 : Fin n}
variable {a0 a1 a2 a3 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [] a1)
variable (e2 : Arc J [] [w0] a2)
variable (e3 : Arc J [w0] [] a3)

include e0 e1 e2 e3 in
set_option maxHeartbeats 1200000 in
private lemma cut1_0_0_2 :
    Cut J ({w0}) a0 (a2+a3) (({w0})+a1) :=
  Cut.right
  (splice e0 e2 (fun _ _ _ f g =>
    routes (f.rt e3)
      (g.rev.l e1.rev)
      (mkj p54 (mj p62 ms))
      ms mi))
  (splice e0 e3.rev (fun _ _ _ f g =>
    routes (f.rt e2.rev)
      (g.rev.l e1.rev)
      (mkj p54 (mj p62 ms))
      ms mi))

include e0 e1 e2 e3 in
set_option maxHeartbeats 1200000 in
private lemma cut1_0_1_2 :
    Cut J ({w0}) a1 (a2+a3) (({w0})+a0) :=
  Cut.right
  (splice e1 e2.rev (fun _ _ _ f g =>
    routes (g.l e0)
      (f.rev.rt e3)
      (mkj p54 (mj (mpair p0 p4) mi))
      mi ms))
  (splice e1 e3 (fun _ _ _ f g =>
    routes (g.l e0)
      (f.l e2)
      (mkj p54 (mj (mpair p0 p4) ms))
      mi mi))

end

set_option maxHeartbeats 2000000 in
theorem ex1_0 (w0 : Fin n) : Case J L [w0] [w0] := by
  rintro _ _ ⟨a0, a1, rfl, e0, e1⟩ ⟨a2, a3, rfl, e2, e3⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  suffices h : Apart J (a0 + a1) (a2 + a3) I.val from (h hn).cut hc hn np nq
  refine Cut.run (T := I.val) ?_ bound hp hq rfl
  rw [hI]
  exact Cut.left
    (cut1_0_0_2 e0 e1 e2 e3)
    (cut1_0_1_2 e0 e1 e2 e3)


set_option maxHeartbeats 3000000 in
theorem dispatch1 (w0 : Fin n) (t : List (Fin n))
    (h : t.Perm [w0]) : Case J L [w0] t := by
  have hm := List.mem_permutations'.mpr h
  change t ∈ [[w0]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  exact ex1_0 w0

section
variable {w0 w1 : Fin n}
variable {a0 a1 a2 a3 a4 a5 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [] a2)
variable (e3 : Arc J [] [w0] a3)
variable (e4 : Arc J [w0] [w1] a4)
variable (e5 : Arc J [w1] [] a5)

include e0 e1 e2 e3 e4 e5 in
set_option maxHeartbeats 1200000 in
private lemma cut2_01_0_3 :
    Cut J ({w0}+({w1})) a0 (a3+(a4+a5)) (({w0}+({w1}))+(a1+a2)) :=
  Cut.right
  (splice e0 e3 (fun _ _ _ f g =>
    routes ((f.rt e4).rt e5)
      ((g.rev.l e1.rev).l e2.rev)
      (mkj p54 (mj (mpair (mpair p1 p17) p3) p65))
      (mkj p4 ms) p28))
  (Cut.right
  (splice e0 e4.rev (fun _ _ _ f g =>
    routes ((f.rt e1).rt e5)
      ((g.l e2.rev).rt e3.rev)
      (mkj p48 (mj (mpair (mpair p1 p48) p3) p106))
      (mkj p4 ms) (mkj p1 mi)))
  (splice e0 e5.rev (fun _ _ _ f g =>
    routes ((f.rt e4.rev).rt e3.rev)
      ((g.rev.l e1.rev).l e2.rev)
      (mkj p48 (mj (mpair p62 p3) p65))
      (mkj p1 ms) p28)))

include e0 e1 e2 e3 e4 e5 in
set_option maxHeartbeats 1200000 in
private lemma cut2_01_1_3 :
    Cut J ({w0}+({w1})) a1 (a3+(a4+a5)) ((({w0}+({w1}))+a0)+a2) :=
  Cut.right
  (splice e1 e3.rev (fun _ _ _ f g =>
    routes ((g.l e0).rt e5)
      ((f.l e4.rev).l e2.rev)
      (mkj p48 (mj (mpair (mpair p54 p4) p55) p59))
      (mkj p4 mi) p28))
  (Cut.right
  (splice e1 e4 (fun _ _ _ f g =>
    routes ((g.l e0).rt e5)
      ((f.rev.l e2.rev).rt e3.rev)
      (mkj p58 (mj (mpair (mpair p48 p4) p3) p106))
      (mkj p4 mi) (mkj p1 mi)))
  (splice e1 e5.rev (fun _ _ _ f g =>
    routes ((g.rev.l e4).l e0)
      ((f.rev.l e2.rev).rt e3.rev)
      (mkj p58 (mj (mpair p48 p51) p106))
      p69 (mkj p1 mi))))

include e0 e1 e2 e3 e4 e5 in
set_option maxHeartbeats 1200000 in
private lemma cut2_01_2_3 :
    Cut J ({w0}+({w1})) a2 (a3+(a4+a5)) ((({w0}+({w1}))+a0)+a1) :=
  Cut.right
  (splice e2 e3.rev (fun _ _ _ f g =>
    routes ((f.l e4).l e0)
      ((g.rev.rt e1).rt e5)
      (mkj p48 (mj (mpair p54 (mpair p17 p1)) (mkj p3 mi)))
      p69 (mkj p4 ms)))
  (Cut.right
  (splice e2 e4.rev (fun _ _ _ f g =>
    routes ((f.rev.l e0).rt e5)
      ((g.rev.rt e1.rev).rt e3.rev)
      (mj (mpair (mpair (mpair (mr p9) p1) p3) (mpair (mpair mi p4) ms)) mi)
      (mkj p4 mi) (mkj p1 ms)))
  (splice e2 e5 (fun _ _ _ f g =>
    routes ((g.l e4).l e0)
      ((f.l e1).l e3)
      (mkj p58 (mj (mpair p48 p51) p65))
      p69 p69)))

end

set_option maxHeartbeats 2000000 in
theorem ex2_01 (w0 w1 : Fin n) : Case J L [w0,w1] [w0,w1] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, a2, rfl, e1, e2⟩⟩ ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1})) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  suffices h : Apart J (a0 + (a1 + a2)) (a3 + (a4 + a5)) I.val from (h hn).cut hc hn np nq
  refine Cut.run (T := I.val) ?_ bound hp hq rfl
  rw [hI]
  exact Cut.left
    (cut2_01_0_3 e0 e1 e2 e3 e4 e5)
    (Cut.left
    (cut2_01_1_3 e0 e1 e2 e3 e4 e5)
    (cut2_01_2_3 e0 e1 e2 e3 e4 e5))


set_option maxHeartbeats 3000000 in
theorem dispatch2 (w0 w1 : Fin n) (t : List (Fin n))
    (h : t.Perm [w0,w1]) : Case J L [w0,w1] t := by
  have hm := List.mem_permutations'.mpr h
  change t ∈ [[w0,w1],
    [w1,w0]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ex2_01 w0 w1
  · exact Case.rev (ex2_01 w1 w0)

set_option maxHeartbeats 4000000 in
theorem ex3_012 (w0 w1 w2 : Fin n) : Case J L [w0,w1,w2] [w0,w1,w2] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, a3, rfl, e2, e3⟩⟩⟩ ⟨a4, _, rfl, e4, ⟨a5, _, rfl, e5, ⟨a6, a7, rfl, e6, e7⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a4.card := by
    exact match_size bound hs hl hr a0 a4
      (((e3.rev.j e2.rev).j e1.rev).j e4.rev)
      (((e0.j e5).j e6).j e7)
      (a0 + (a5 + (a6 + a7))) (a3 + (a2 + (a1 + a4)))
      (mkj (ml p62) (mkj p4 (mkj p0 (mkj p1 (mkj p0 (mkj p1 mi))))))
      (mj (mpair (mpair (mpair (mpair p49 p0) p7) ms) p3) p89)
      (mkj p12 (mm (mkj p0 (mkj p1 (mkj p0 (mkj p1 mi)))) mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair p57 p1) p0) p1) ms) mi))
  have E1 : a1.card = a5.card := by
    exact match_size bound hs hl hr a1 a5
      (((e0.j e5).j e2).j e3)
      (((e4.j e1).j e6).j e7)
      (a4 + (a1 + (a6 + a7))) (a0 + (a5 + (a2 + a3)))
      (mj (mpair (mpair (mpair (mpair p49 p0) p110) ms) p4) (mj p0 mi))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p6 p0) p110) p0) p7) ms) p3) (mj p1 ms))
      (mj (mpair (mpair (mpair p91 p6) ms) ms) mi)
      (mj (mpair (mpair (mpair p91 p6) ms) ms) mi)
  have E2 : a2.card = a6.card := by
    exact match_size bound hs hl hr a2 a6
      (((e0.j e1).j e6).j e3)
      (((e4.j e5).j e2).j e7)
      (a4 + (a5 + (a2 + a7))) (a0 + (a1 + (a6 + a3)))
      (mj (mpair (mpair (mpair p76 p41) ms) p4) p98)
      (mj (mpair (mpair (mpair (mpair p66 p0) (ml p7)) ms) p3) p74)
      (mj (mpair (mpair (mpair (ml p13) ms) ms) ms) mi)
      (mj (mpair (mpair (mpair (ml p13) ms) ms) ms) mi)
  have E3 : a3.card = a7.card := by
    exact match_size bound hs hl hr a3 a7
      (((e0.j e1).j e2).j e7)
      (((e3.rev.j e6.rev).j e5.rev).j e4.rev)
      (a3 + (a6 + (a5 + a4))) (a0 + (a1 + (a2 + a7)))
      (mj (mpair (mpair (mpair p76 p12) ms) p11) (mm mi p65))
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 p11)))) (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p4 mi))))))
      (mkj (ml p20) (mm (mkj p55 (mkj p19 (mkj p3 (mkj p4 mi)))) mi))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair ms p55) p7) p3) p6) ms) mi) mi)
  refine family4 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e4
    (M1 := Arc J [w0] [w1]) E1 e1 e5
    (M2 := Arc J [w1] [w2]) E2 e2 e6
    (M3 := Arc J [w2] []) E3 e3 e7
    (mj p12 p69) (mj p12 p69) ?_ ?_ ?_ ?_
  · intro r1 r2 r3 f1 f2 f3
    rw [hI]
    exact splice e0 e4 (fun _ _ _ f g =>
        routes (((f.rs f1).rs f2).rs f3)
          (((g.rev.ls f1.rev).ls f2.rev).ls f3.rev)
          mi
          (mkj p4 (mj (mpair (mpair (mpair (mpair ms p12) p4) p1) ms) mi)) p97)
  · intro r0 r2 r3 f0 f2 f3
    rw [hI]
    exact splice e1 e5 (fun _ _ _ f g =>
        routes (((g.ls f0).rs f2).rs f3)
          (((f.ls f0).rs f2).rs f3)
          p23
          (mkj p4 (mj (mpair (mpair (mpair p2 ms) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair p2 ms) p1) ms) mi)))
  · intro r0 r1 r3 f0 f1 f3
    rw [hI]
    exact splice e2 e6 (fun _ _ _ f g =>
        routes (((g.ls f1).ls f0).rs f3)
          (((f.ls f1).ls f0).rs f3)
          p23
          (mkj p4 (mkj (ml p52) (mj p2 p23))) (mkj p4 (mkj (ml p52) (mj p2 p23))))
  · intro r0 r1 r2 f0 f1 f2
    rw [hI]
    exact splice e3 e7 (fun _ _ _ f g =>
        routes (((g.ls f2).ls f1).ls f0)
          (((f.ls f2).ls f1).ls f0)
          p23
          (mj p36 (mj p2 p23)) (mj p36 (mj p2 p23)))


section
variable {w0 w1 w2 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [] a3)
variable (e4 : Arc J [] [w0] a4)
variable (e5 : Arc J [w0] [w2] a5)
variable (e6 : Arc J [w2] [w1] a6)
variable (e7 : Arc J [w1] [] a7)

include e0 e1 e2 e3 e4 e5 e6 e7 in
set_option maxHeartbeats 1200000 in
private lemma cut3_021_0_4 :
    Cut J ({w0}+({w1}+({w2}))) a0 (a4+(a5+a6)) ((({w0}+({w1}+({w2})))+(a1+(a2+a3)))+a7) :=
  Cut.right
  (splice e0 e4 (fun _ _ _ f g =>
    routes (((f.rt e5).rt e6).rt e7)
      (((g.rev.l e1.rev).l e2.rev).l e3.rev)
      (mkj p48 (mj (mpair (mpair (mpair p1 p17) p3) p3) p34))
      (mj (mpair p21 ms) mi) p89))
  (Cut.right
  (splice e0 e5.rev (fun _ _ _ f g =>
    routes (((f.rt e1).rt e6.rev).rt e3)
      (((g.rev.l e4).rt e2.rev).rt e7)
      (mkj p58 (mj (mpair (mpair (mpair p1 p58) p3) p25) (mkj p27 (mkj p0 ms))))
      (mj (mpair p21 mi) mi) (mkj p6 (mkj p4 mi))))
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((f.rt e2).rt e5.rev).rt e4.rev)
      (((g.l e3.rev).rt e1).rt e7)
      (mkj p58 (mj (mpair (mpair (mpair p1 (mr p60)) p3) p3) (mkj p3 (mkj p0 ms))))
      p83 (mkj p6 (mkj p1 mi)))))

include e0 e1 e2 e3 e4 e5 e6 e7 in
set_option maxHeartbeats 1200000 in
private lemma cut3_021_0_7 :
    Cut J ({w0}+({w1}+({w2}))) a0 a7 ((({w0}+({w1}+({w2})))+(a1+(a2+a3)))+(a4+(a5+a6))) :=
  splice e0 e7.rev (fun _ _ _ f g =>
    routes (((f.rt e6.rev).rt e5.rev).rt e4.rev)
      (((g.rev.l e1.rev).l e2.rev).l e3.rev)
      (mkj p54 (mkj (mpair p72 (mpair p27 (mpair p0 p4))) (mkj p0 (mkj p0 mi))))
      p83 p89)

include e0 e1 e2 e3 e4 e5 e6 e7 in
set_option maxHeartbeats 1200000 in
private lemma cut3_021_1_4 :
    Cut J ({w0}+({w1}+({w2}))) a1 (a4+(a5+a6)) (((({w0}+({w1}+({w2})))+a0)+(a2+a3))+a7) :=
  Cut.right
  (splice e1 e4.rev (fun _ _ _ f g =>
    routes (((g.l e0).rt e6.rev).rt e3)
      (((f.rev.rt e5).rt e2.rev).rt e7)
      (mj (mpair (mpair (mpair (mpair (mr p9) p4) p55) (mr p52)) (mpair (mpair (mpair mi ms) p4) ms)) mi)
      (mkj p19 (mkj p4 mi)) (mj (mpair p21 ms) mi)))
  (Cut.right
  (splice e1 e5 (fun _ _ _ f g =>
    routes (((g.l e0).rt e6.rev).rt e3)
      (((f.l e4).rt e2.rev).rt e7)
      (mj (mpair (mpair (mpair (mpair p64 p4) p3) (mr p52)) (mpair (mpair (mpair p3 mi) p4) ms)) mi)
      (mkj p19 (mkj p4 mi)) (mkj p6 (mkj p4 mi))))
  (splice e1 e6 (fun _ _ _ f g =>
    routes (((g.l e5).l e0).rt e7)
      (((f.rev.l e2.rev).l e3.rev).rt e4.rev)
      (mkj p35 (mj (mpair (mpair p58 p51) p27) (mkj p3 p65)))
      (mkj p6 p69) (mkj p1 p28))))

include e0 e1 e2 e3 e4 e5 e6 e7 in
set_option maxHeartbeats 1200000 in
private lemma cut3_021_1_7 :
    Cut J ({w0}+({w1}+({w2}))) a1 a7 (((({w0}+({w1}+({w2})))+a0)+(a2+a3))+(a4+(a5+a6))) :=
  splice e1 e7.rev (fun _ _ _ f g =>
    routes (((g.rev.l e6).l e5).l e0)
      (((f.rev.l e2.rev).l e3.rev).rt e4.rev)
      (mkj p48 (mj (mpair p54 (mpair (mr p17) (mpair p55 p4))) (mkj p3 p65)))
      (mj p1 p28) (mkj p1 p28))

include e0 e1 e2 e3 e4 e5 e6 e7 in
set_option maxHeartbeats 1200000 in
private lemma cut3_021_2_4 :
    Cut J ({w0}+({w1}+({w2}))) a2 (a4+(a5+a6)) ((((({w0}+({w1}+({w2})))+a0)+a1)+a3)+a7) :=
  Cut.right
  (splice e2 e4.rev (fun _ _ _ f g =>
    routes (((g.l e0).rt e6).rt e7)
      (((f.l e1).l e5.rev).l e3.rev)
      (mkj p35 (mj (mpair (mpair (mpair p58 p4) p55) p27) (mj p27 p65)))
      (mkj p6 (mkj p4 mi)) (mj p19 p69)))
  (Cut.right
  (splice e2 e5 (fun _ _ _ f g =>
    routes (((g.l e0).rt e6).rt e7)
      (((f.rev.l e3.rev).rt e1.rev).rt e4.rev)
      (mj (mpair (mpair (mpair (mpair (mr p39) p4) p3) p27) (mpair (mpair (mpair p27 mi) p4) ms)) mi)
      (mkj p6 (mkj p4 mi)) p103))
  (splice e2 e6.rev (fun _ _ _ f g =>
    routes (((g.rev.l e5).l e0).rt e7)
      (((f.rev.l e3.rev).rt e1.rev).rt e4.rev)
      (mj (mpair (mpair (mpair (mr p39) p51) p27) (mpair (mpair (mpair p27 mi) p4) ms)) mi)
      (mkj p6 p69) p103)))

include e0 e1 e2 e3 e4 e5 e6 e7 in
set_option maxHeartbeats 1200000 in
private lemma cut3_021_2_7 :
    Cut J ({w0}+({w1}+({w2}))) a2 a7 ((((({w0}+({w1}+({w2})))+a0)+a1)+a3)+(a4+(a5+a6))) :=
  splice e2 e7 (fun _ _ _ f g =>
    routes (((f.l e6).l e5).l e0)
      (((g.rev.l e3.rev).rt e1.rev).rt e4.rev)
      (mkj p58 (mkj (mpair (mpair (mpair p27 p4) p27) p17) (mj p0 p59)))
      (mj p1 p28) p103)

include e0 e1 e2 e3 e4 e5 e6 e7 in
set_option maxHeartbeats 1200000 in
private lemma cut3_021_3_4 :
    Cut J ({w0}+({w1}+({w2}))) a3 (a4+(a5+a6)) ((((({w0}+({w1}+({w2})))+a0)+a1)+a2)+a7) :=
  Cut.right
  (splice e3 e4.rev (fun _ _ _ f g =>
    routes (((f.l e6.rev).l e1).l e0)
      (((g.rev.rt e5).rt e2.rev).rt e7)
      (mkj p35 (mkj (mpair (mpair (mpair p4 p17) p25) p27) (mj p54 p59)))
      p31 (mj (mpair p21 ms) mi)))
  (Cut.right
  (splice e3 e5.rev (fun _ _ _ f g =>
    routes (((f.rev.l e0).rt e6).rt e7)
      (((g.rev.rt e2.rev).rt e1.rev).rt e4.rev)
      (mj (mpair (mpair (mpair (mpair (mr p39) p1) p3) p27) (mpair (mpair (mpair mi p4) p4) ms)) mi)
      (mkj p6 (mkj p4 mi)) p79))
  (splice e3 e6 (fun _ _ _ f g =>
    routes (((f.l e5).l e0).rt e7)
      (((g.rev.rt e2.rev).rt e1.rev).rt e4.rev)
      (mj (mpair (mpair (mpair (mr p39) p111) p27) (mpair (mpair (mpair mi p4) p4) ms)) mi)
      (mkj p6 p69) p79)))

include e0 e1 e2 e3 e4 e5 e6 e7 in
set_option maxHeartbeats 1200000 in
private lemma cut3_021_3_7 :
    Cut J ({w0}+({w1}+({w2}))) a3 a7 ((((({w0}+({w1}+({w2})))+a0)+a1)+a2)+(a4+(a5+a6))) :=
  splice e3 e7 (fun _ _ _ f g =>
    routes (((g.l e6).l e5).l e0)
      (((f.l e2).l e1).l e4)
      (mkj p58 (mkj (mpair p17 (mpair p25 (mpair p27 p1))) (mj p0 p59)))
      (mj p1 p28) p31)

end

set_option maxHeartbeats 2000000 in
theorem ex3_021 (w0 w1 w2 : Fin n) : Case J L [w0,w1,w2] [w0,w2,w1] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, a3, rfl, e2, e3⟩⟩⟩ ⟨a4, _, rfl, e4, ⟨a5, _, rfl, e5, ⟨a6, a7, rfl, e6, e7⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  suffices h : Apart J (a0 + (a1 + (a2 + a3))) (a4 + (a5 + (a6 + a7))) I.val from (h hn).cut hc hn np nq
  refine Cut.run (T := I.val) ?_ bound hp hq rfl
  rw [hI]
  exact Cut.left
    (Cut.triple
    (cut3_021_0_4 e0 e1 e2 e3 e4 e5 e6 e7)
    (cut3_021_0_7 e0 e1 e2 e3 e4 e5 e6 e7))
    (Cut.left
    (Cut.triple
    (cut3_021_1_4 e0 e1 e2 e3 e4 e5 e6 e7)
    (cut3_021_1_7 e0 e1 e2 e3 e4 e5 e6 e7))
    (Cut.left
    (Cut.triple
    (cut3_021_2_4 e0 e1 e2 e3 e4 e5 e6 e7)
    (cut3_021_2_7 e0 e1 e2 e3 e4 e5 e6 e7))
    (Cut.triple
    (cut3_021_3_4 e0 e1 e2 e3 e4 e5 e6 e7)
    (cut3_021_3_7 e0 e1 e2 e3 e4 e5 e6 e7))))


set_option maxHeartbeats 3000000 in
theorem dispatch3 (w0 w1 w2 : Fin n) (t : List (Fin n))
    (h : t.Perm [w0,w1,w2]) : Case J L [w0,w1,w2] t := by
  have hm := List.mem_permutations'.mpr h
  change t ∈ [[w0,w1,w2],
    [w1,w0,w2],
    [w1,w2,w0],
    [w0,w2,w1],
    [w2,w0,w1],
    [w2,w1,w0]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ex3_012 w0 w1 w2
  · exact Case.rev (Case.swap (Case.rev (Case.swap (ex3_021 w2 w1 w0))))
  · exact Case.swap (Case.rev (ex3_021 w0 w2 w1))
  · exact ex3_021 w0 w1 w2
  · exact Case.rev (ex3_021 w2 w1 w0)
  · exact Case.rev (ex3_012 w2 w1 w0)

set_option maxHeartbeats 4000000 in
theorem ex4_0123 (w0 w1 w2 w3 : Fin n) : Case J L [w0,w1,w2,w3] [w0,w1,w2,w3] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, a4, rfl, e3, e4⟩⟩⟩⟩ ⟨a5, _, rfl, e5, ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, a9, rfl, e8, e9⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3})))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a5.card := by
    exact match_size bound hs hl hr a0 a5
      ((((e4.rev.j e3.rev).j e2.rev).j e1.rev).j e5.rev)
      ((((e0.j e6).j e7).j e8).j e9)
      (a0 + (a6 + (a7 + (a8 + a9)))) (a4 + (a3 + (a2 + (a1 + a5))))
      (mkj (ml p62) (mkj p4 p18))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p49 p0) p7) p0) p7) ms) p3) p8)
      (mkj p12 (mm p18 mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p0) p1) p0) p1) ms) mi))
  have E1 : a1.card = a6.card := by
    exact match_size bound hs hl hr a1 a6
      ((((e0.j e6).j e2).j e3).j e4)
      ((((e5.j e1).j e7).j e8).j e9)
      (a5 + (a1 + (a7 + (a8 + a9)))) (a0 + (a6 + (a2 + (a3 + a4))))
      (mkj (ml (mpair p0 (mpair p6 p3))) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p12 p0) p4) p0) p1) p0) p1) ms) mi))
      (mkj (ml (mpair p1 (mpair p17 p4))) (mj (mpair (mpair (mpair p112 p0) p1) ms) mi))
      (mj (mpair (mpair (mpair (mpair (mpair p91 p6) p0) p6) ms) ms) mi)
      (mj (mpair (mpair (mpair (mpair (mpair p91 p6) p0) p6) ms) ms) mi)
  have E2 : a2.card = a7.card := by
    exact match_size bound hs hl hr a2 a7
      ((((e0.j e1).j e7).j e3).j e4)
      ((((e5.j e6).j e2).j e8).j e9)
      (a5 + (a6 + (a2 + (a8 + a9)))) (a0 + (a1 + (a7 + (a3 + a4))))
      (mj (mpair (mpair (mpair (mpair (mpair p76 p41) p0) p110) ms) p4) p98)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) (ml p7)) p0) p7) ms) p3) p74)
      (mj (mpair (mpair (mpair (mpair (mpair (ml p13) ms) p0) p6) ms) ms) mi)
      (mj (mpair (mpair (mpair (mpair (mpair (ml p13) ms) p0) p6) ms) ms) mi)
  have E3 : a3.card = a8.card := by
    exact match_size bound hs hl hr a3 a8
      ((((e0.j e1).j e2).j e8).j e4)
      ((((e5.j e6).j e7).j e3).j e9)
      (a5 + (a6 + (a7 + (a3 + a9)))) (a0 + (a1 + (a2 + (a8 + a4))))
      (mj (mpair (mpair (mpair p15 p80) ms) p4) (mj p0 p98))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) p6) p0) (ml p41)) ms) p3) (mj p1 p74))
      (mj (mpair (mpair (mpair (ml (mpair (mpair p13 p1) p0)) ms) ms) ms) mi)
      (mj (mpair (mpair (mpair (ml (mpair (mpair p13 p1) p0)) ms) ms) ms) mi)
  have E4 : a4.card = a9.card := by
    exact match_size bound hs hl hr a4 a9
      ((((e0.j e1).j e2).j e3).j e9)
      ((((e4.rev.j e8.rev).j e7.rev).j e6.rev).j e5.rev)
      (a4 + (a8 + (a7 + (a6 + a5)))) (a0 + (a1 + (a2 + (a3 + a9))))
      (mj (mpair (mpair (mpair p15 p12) ms) (mr p11)) (mm mi p34))
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 (mpair p1 (mr p11)))))) (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p4 mi))))))))
      (mj (mpair (ml (mpair (mpair (mpair (mpair p13 p1) p0) p1) ms)) ms) mi)
      (mkj (ml p61) (mkj p12 (mkj p6 (mkj p12 (mkj p6 (mj (mpair (mpair (mpair ms p3) p4) ms) mi))))))
  refine family5 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e5
    (M1 := Arc J [w0] [w1]) E1 e1 e6
    (M2 := Arc J [w1] [w2]) E2 e2 e7
    (M3 := Arc J [w2] [w3]) E3 e3 e8
    (M4 := Arc J [w3] []) E4 e4 e9
    (mj p5 (mj p12 p69)) (mj p5 (mj p12 p69)) ?_ ?_ ?_ ?_ ?_
  · intro r1 r2 r3 r4 f1 f2 f3 f4
    rw [hI]
    exact splice e0 e5 (fun _ _ _ f g =>
        routes ((((f.rs f1).rs f2).rs f3).rs f4)
          ((((g.rev.ls f1.rev).ls f2.rev).ls f3.rev).ls f4.rev)
          mi
          (mkj p4 (mj (mpair (mpair (mpair p77 p4) p1) ms) mi)) (mj (ml (mpair ms (ml (ml p20)))) p97))
  · intro r0 r2 r3 r4 f0 f2 f3 f4
    rw [hI]
    exact splice e1 e6 (fun _ _ _ f g =>
        routes ((((g.ls f0).rs f2).rs f3).rs f4)
          ((((f.ls f0).rs f2).rs f3).rs f4)
          p23
          (mkj p4 (mj (mpair (mpair (mpair (mpair p67 p12) p4) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair p67 p12) p4) p1) ms) mi)))
  · intro r0 r1 r3 r4 f0 f1 f3 f4
    rw [hI]
    exact splice e2 e7 (fun _ _ _ f g =>
        routes ((((g.ls f1).ls f0).rs f3).rs f4)
          ((((f.ls f1).ls f0).rs f3).rs f4)
          p23
          (mkj p4 (mj (mpair (mpair p50 p1) ms) mi)) (mkj p4 (mj (mpair (mpair p50 p1) ms) mi)))
  · intro r0 r1 r2 r4 f0 f1 f2 f4
    rw [hI]
    exact splice e3 e8 (fun _ _ _ f g =>
        routes ((((g.ls f2).ls f1).ls f0).rs f4)
          ((((f.ls f2).ls f1).ls f0).rs f4)
          p23
          (mkj p4 (mj p56 mi)) (mkj p4 (mj p56 mi)))
  · intro r0 r1 r2 r3 f0 f1 f2 f3
    rw [hI]
    exact splice e4 e9 (fun _ _ _ f g =>
        routes ((((g.ls f3).ls f2).ls f1).ls f0)
          ((((f.ls f3).ls f2).ls f1).ls f0)
          p23
          (mj (ml p36) (mj p36 (mj p2 p23))) (mj (ml p36) (mj p36 (mj p2 p23))))


section
variable {w0 w1 w2 w3 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [] a4)
variable (e5 : Arc J [] [w0] a5)
variable (e6 : Arc J [w0] [w1] a6)
variable (e7 : Arc J [w1] [w3] a7)
variable (e8 : Arc J [w3] [w2] a8)
variable (e9 : Arc J [w2] [] a9)

include e0 e1 e2 e3 e4 e7 e9 in
set_option maxHeartbeats 2400000 in
private lemma bundle4_0132_2_ :
    Cut J (({w0}+({w1}+({w2}+({w3}))))+a0+a1+a3) (a2+a4) (a7+a9) (({w0}+({w1}+({w2}+({w3}))))+a0+a1+a3) :=
  Cut.left
  (Cut.right
  (splice e2 e7 (fun _ _ _ f g =>
    routes ((((g.ls e1).ls e0).rs e3).rt e4)
      ((((f.ls e1).ls e0).rs e3.rev).rt e9)
      (mkj p54 (mj (mpair p4 p0) mi))
      (mj (mpair (mpair p50 p1) ms) mi) (mj (mpair (mpair p50 p4) ms) mi)))
  (splice e2 e9.rev (fun _ _ _ f g =>
    routes ((((g.rev.ls e3.rev).l e7).ls e1).ls e0)
      ((((f.ls e1).ls e0).rs e3).rt e4)
      (mkj p54 (mj p51 mi))
      (mj p36 (mj p2 (mj p53 p23))) (mj (mpair (mpair p50 p1) ms) mi))))
  (Cut.right
  (splice e4 e7.rev (fun _ _ _ f g =>
    routes ((((f.rev.ls e1).ls e0).rs e3.rev).rt e9)
      ((((g.ls e3).l e2).ls e1).ls e0)
      (mkj p54 (mj p62 ms))
      (mj (mpair (mpair p50 p4) ms) mi) (mj p36 (mj p2 (mj p12 p23)))))
  (splice e4 e9 (fun _ _ _ f g =>
    routes ((((g.ls e3.rev).l e7).ls e1).ls e0)
      ((((f.ls e3).l e2).ls e1).ls e0)
      (mkj p54 (mj p51 ms))
      (mj p36 (mj p2 (mj p53 p23))) (mj p36 (mj p2 (mj p12 p23))))))

end

set_option maxHeartbeats 4000000 in
theorem ex4_0132 (w0 w1 w2 w3 : Fin n) : Case J L [w0,w1,w2,w3] [w0,w1,w3,w2] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, a4, rfl, e3, e4⟩⟩⟩⟩ ⟨a5, _, rfl, e5, ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, a9, rfl, e8, e9⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3})))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a5.card := by
    exact match_size bound hs hl hr a0 a5
      ((((e4.rev.j e3.rev).j e2.rev).j e1.rev).j e5.rev)
      ((((e0.j e6).j e7).j e8).j e9)
      (a0 + (a6 + (a7 + (a8 + a9)))) (a4 + (a3 + (a2 + (a1 + a5))))
      (mkj (ml p62) (mkj p4 p18))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p49 p0) p7) p3) p7) ms) p3) p8)
      (mkj p12 (mm p18 mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p0) p1) p3) p1) ms) mi))
  have E1 : a1.card = a6.card := by
    exact match_size bound hs hl hr a1 a6
      ((((e0.j e6).j e2).j e3).j e4)
      ((((e5.j e1).j e7).j e8).j e9)
      (a5 + (a1 + (a7 + (a8 + a9)))) (a0 + (a6 + (a2 + (a3 + a4))))
      (mkj (ml (mpair p0 (mpair p6 p3))) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p12 p0) p4) p0) p1) p0) p1) ms) mi))
      (mkj (ml (mpair p1 (mpair p17 p4))) (mj (mpair (mpair (mpair p112 p3) p1) ms) mi))
      (mj (mpair (mpair (mpair (mpair (mpair p91 p6) p0) p6) ms) ms) mi)
      (mj (mpair (mpair (mpair (mpair (mpair p91 p6) p3) p6) ms) ms) mi)
  have E2 : (a2 + a4).card = (a7 + a9).card := by
    exact match_size bound hs hl hr (a2 + a4) (a7 + a9)
      ((((e0.j e1).j e7).j e3.rev).j e9)
      ((((e4.rev.j e8).j e2.rev).j e6.rev).j e5.rev)
      (a4 + (a8 + (a2 + (a6 + a5)))) (a0 + (a1 + (a7 + (a3 + a9))))
      (mj (mpair (mpair (mpair (mpair (mpair p76 p41) p3) p110) ms) p11) (mj p4 (mj p55 (mm mi ms))))
      (mkj (ml (mpair p1 (mpair p1 (mpair (mr p17) (mpair p6 p11))))) (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p12 (mkj p0 (mkj p4 mi))))))))
      (mj (mpair (mpair (mpair (mpair (mpair (ml p13) p0) p19) p110) p4) ms) mi)
      (mkj (ml (ml (mr (mr (mpair mi ms))))) (mkj p12 (mkj p6 (mkj p12 (mkj p6 (mkj p0 (mkj p6 (mkj p1 ms))))))))
  have E3 : a3.card = a8.card := by
    exact match_size bound hs hl hr a3 a8
      ((((e0.j e1).j e2).j e8.rev).j e4)
      ((((e5.j e6).j e7).j e3.rev).j e9)
      (a5 + (a6 + (a7 + (a3 + a9)))) (a0 + (a1 + (a2 + (a8 + a4))))
      (mj (mpair (mpair (mpair p15 p80) ms) p4) (mj p0 p98))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) p6) p3) (ml p41)) ms) p3) (mj p1 p74))
      (mj (mpair (mpair (mpair (ml (mpair (mpair p13 p1) p0)) ms) ms) ms) mi)
      (mj (mpair (mpair (mpair (ml (mpair (mpair p13 p1) p3)) ms) ms) ms) mi)
  refine family4 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e5
    (M1 := Arc J [w0] [w1]) E1 e1 e6
    (M2 := fun r => r = (a2+a4) ∨ r = (a7+a9)) E2 (.inl rfl) (.inr rfl)
    (M3 := Arc J [w2] [w3]) E3 e3 e8.rev
    (mj p12 p74) (mj p12 p74) ?_ ?_ ?_ ?_
  · intro r1 r2 r3 f1 f2 f3
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e0 e5 (fun _ _ _ f g =>
          routes ((((f.rs f1).rs e2).rs f3).rs e4)
            ((((g.rev.ls f1.rev).ls e2.rev).ls f3.rev).ls e4.rev)
            mi
            (mj (mpair (mpair (mpair (mpair p77 p6) p12) ms) mi) mi) (mj (ml (ml (mpair p3 (ml p20)))) p97))
    exact splice e0 e5 (fun _ _ _ f g =>
        routes ((((f.rs f1).rs e7).rs f3.rev).rs e9)
          ((((g.rs f1).rs e7).rs f3.rev).rs e9)
          mi
          (mj (mpair (mpair (mpair (mpair p77 p6) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair p77 p6) p53) ms) mi) mi))
  · intro r0 r2 r3 f0 f2 f3
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e1 e6 (fun _ _ _ f g =>
          routes ((((g.ls f0).rs e2).rs f3).rs e4)
            ((((f.ls f0).rs e2).rs f3).rs e4)
            p23
            (mj (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p12) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p12) ms) mi) mi))
    exact splice e1 e6 (fun _ _ _ f g =>
        routes ((((g.ls f0).rs e7).rs f3.rev).rs e9)
          ((((f.ls f0).rs e7).rs f3.rev).rs e9)
          p23
          (mj (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p53) ms) mi) mi))
  · intro r0 r1 r3 f0 f1 f3
    rw [hI]
    exact bundle4_0132_2_ f0 f1 e2 f3 e4 e7 e9
  · intro r0 r1 r2 f0 f1 f2
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e3 e8.rev (fun _ _ _ f g =>
          routes ((((g.ls e2).ls f1).ls f0).rs e4)
            ((((f.ls e2).ls f1).ls f0).rs e4)
            p23
            (mkj p19 (mj p56 mi)) (mkj p19 (mj p56 mi)))
    exact splice e3 e8.rev (fun _ _ _ f g =>
        routes ((((g.rev.ls e7).ls f1).ls f0).rs e9)
          ((((f.rev.ls e7).ls f1).ls f0).rs e9)
          p23
          (mkj p19 (mj (mpair p36 p113) mi)) (mkj p19 (mj (mpair p36 p113) mi)))


section
variable {w0 w1 w2 w3 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [] a4)
variable (e5 : Arc J [] [w0] a5)
variable (e6 : Arc J [w0] [w2] a6)
variable (e7 : Arc J [w2] [w1] a7)
variable (e8 : Arc J [w1] [w3] a8)
variable (e9 : Arc J [w3] [] a9)

include e0 e1 e2 e3 e4 e6 e8 in
set_option maxHeartbeats 2400000 in
private lemma bundle4_0213_1_ :
    Cut J (({w0}+({w1}+({w2}+({w3}))))+a0+a2+a4) (a1+a3) (a6+a8) (({w0}+({w1}+({w2}+({w3}))))+a0+a2+a4) :=
  Cut.left
  (Cut.right
  (splice e1 e6 (fun _ _ _ f g =>
    routes ((((g.ls e0).rs e2).rt e3).rs e4)
      ((((f.ls e0).rs e2.rev).rt e8).rs e4)
      (mkj p54 (mj (mpair p4 p0) mi))
      (mkj p4 (mj (mpair (mpair (mpair (mpair p2 ms) p1) ms) mi) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair p2 ms) p6) ms) mi) mi))))
  (splice e1 e8.rev (fun _ _ _ f g =>
    routes ((((g.rev.ls e2.rev).l e6).ls e0).rs e4)
      ((((f.ls e0).rs e2).rt e3).rs e4)
      (mkj p54 (mj p51 mi))
      (mkj p4 (mkj (ml (ml p20)) (mj p2 (mj p53 p23)))) (mkj p4 (mj (mpair (mpair (mpair (mpair p2 ms) p1) ms) mi) mi)))))
  (Cut.right
  (splice e3 e6.rev (fun _ _ _ f g =>
    routes ((((f.rev.ls e0).rs e2.rev).rt e8).rs e4)
      ((((g.ls e2).l e1).ls e0).rs e4)
      (mkj p54 (mj p62 ms))
      (mkj p4 (mj (mpair (mpair (mpair (mpair p2 ms) p6) ms) mi) mi)) (mkj p4 (mj (mpair p2 (mpair p12 (mpair (ml p21) ms))) mi))))
  (splice e3 e8 (fun _ _ _ f g =>
    routes ((((g.ls e2.rev).l e6).ls e0).rs e4)
      ((((f.ls e2).l e1).ls e0).rs e4)
      (mkj p54 (mj p51 ms))
      (mkj p4 (mkj (ml (ml p20)) (mj p2 (mj p53 p23)))) (mkj p4 (mj (mpair p2 (mpair p12 (mpair (ml p21) ms))) mi)))))

end

set_option maxHeartbeats 4000000 in
theorem ex4_0213 (w0 w1 w2 w3 : Fin n) : Case J L [w0,w1,w2,w3] [w0,w2,w1,w3] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, a4, rfl, e3, e4⟩⟩⟩⟩ ⟨a5, _, rfl, e5, ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, a9, rfl, e8, e9⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3})))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a5.card := by
    exact match_size bound hs hl hr a0 a5
      ((((e4.rev.j e3.rev).j e2.rev).j e1.rev).j e5.rev)
      ((((e0.j e6).j e7).j e8).j e9)
      (a0 + (a6 + (a7 + (a8 + a9)))) (a4 + (a3 + (a2 + (a1 + a5))))
      (mkj (ml p62) (mkj p4 p18))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p49 p17) p7) p0) p7) ms) p3) p8)
      (mkj p12 (mm p18 mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p17) p1) p0) p1) ms) mi))
  have E1 : (a1 + a3).card = (a6 + a8).card := by
    exact match_size bound hs hl hr (a1 + a3) (a6 + a8)
      ((((e0.j e6).j e2.rev).j e8).j e4)
      ((((e5.j e1).j e7.rev).j e3).j e9)
      (a5 + (a1 + (a7 + (a3 + a9)))) (a0 + (a6 + (a2 + (a8 + a4))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p49 p17) p110) p0) p41) ms) p19) (mj p0 (mj p1 (mj p0 mi))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p6 p0) p110) p0) p7) p0) (ml p7)) ms) p55) (mj p1 (mj p0 (mj p1 ms))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair p1 p0)) p0) p7) p110) p6) ms) ms) p3) mi)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair p1 p0)) p0) p6) p110) p6) ms) ms) p3) mi)
  have E2 : a2.card = a7.card := by
    exact match_size bound hs hl hr a2 a7
      ((((e0.j e1).j e7.rev).j e3).j e4)
      ((((e5.j e6).j e2.rev).j e8).j e9)
      (a5 + (a6 + (a2 + (a8 + a9)))) (a0 + (a1 + (a7 + (a3 + a4))))
      (mj (mpair (mpair (mpair (mpair (mpair p76 p41) p0) p110) ms) p4) p98)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p66 p17) (ml p7)) p0) p7) ms) p3) p74)
      (mj (mpair (mpair (mpair (mpair (mpair (ml p13) ms) p0) p6) ms) ms) mi)
      (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair (mpair p1 p0) p1) p17)) ms) p0) p6) ms) ms) mi)
  have E3 : a4.card = a9.card := by
    exact match_size bound hs hl hr a4 a9
      ((((e0.j e1).j e2).j e3).j e9)
      ((((e4.rev.j e8.rev).j e7.rev).j e6.rev).j e5.rev)
      (a4 + (a8 + (a7 + (a6 + a5)))) (a0 + (a1 + (a2 + (a3 + a9))))
      (mj (mpair (mpair (mpair p15 p12) ms) (mr p11)) (mm mi p34))
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 (mpair p1 (mr p11)))))) (mkj p6 (mkj p0 (mkj p6 (mkj p17 (mkj p6 (mkj p0 (mkj p4 mi))))))))
      (mj (mpair (ml (mpair (mpair (mpair (mpair p13 p1) p0) p1) ms)) ms) mi)
      (mkj (ml p61) (mkj p12 (mkj p6 (mkj p12 (mj (mpair (mpair (mpair (mpair ms p55) p4) p0) mi) mi)))))
  refine family4 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e5
    (M1 := fun r => r = (a1+a3) ∨ r = (a6+a8)) E1 (.inl rfl) (.inr rfl)
    (M2 := Arc J [w1] [w2]) E2 e2 e7.rev
    (M3 := Arc J [w3] []) E3 e4 e9
    (mj p12 (mj p12 p28)) (mj p12 (mj p12 p28)) ?_ ?_ ?_ ?_
  · intro r1 r2 r3 f1 f2 f3
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e0 e5 (fun _ _ _ f g =>
          routes ((((f.rs e1).rs f2).rs e3).rs f3)
            ((((g.rev.ls e1.rev).ls f2.rev).ls e3.rev).ls f3.rev)
            mi
            (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair (mpair ms p12) p6) p12) ms) p1) ms) mi)) (mj (ml (mpair ms (ml p20))) (mj (ml (ml (mpair p3 p19))) p40)))
    exact splice e0 e5 (fun _ _ _ f g =>
        routes ((((f.rs e6).rs f2.rev).rs e8).rs f3)
          ((((g.rev.ls e6.rev).ls f2).ls e8.rev).ls f3.rev)
          mi
          (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair (mpair ms p12) p6) p110) ms) p1) ms) mi)) (mj (ml (mpair ms (ml p20))) (mj (ml (ml (mpair p3 p6))) p40)))
  · intro r0 r2 r3 f0 f2 f3
    rw [hI]
    exact bundle4_0213_1_ f0 e1 f2 e3 f3 e6 e8
  · intro r0 r1 r3 f0 f1 f3
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e2 e7.rev (fun _ _ _ f g =>
          routes ((((g.ls e1).ls f0).rs e3).rs f3)
            ((((f.ls e1).ls f0).rs e3).rs f3)
            p23
            (mkj p4 (mj (mpair (mpair (mpair p2 (mpair p38 ms)) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair p2 (mpair p38 ms)) p1) ms) mi)))
    exact splice e2 e7.rev (fun _ _ _ f g =>
        routes ((((g.rev.ls e6).ls f0).rs e8).rs f3)
          ((((f.rev.ls e6).ls f0).rs e8).rs f3)
          p23
          (mkj p4 (mj (mpair (mpair (mpair p2 (mpair p93 ms)) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair p2 (mpair p93 ms)) p1) ms) mi)))
  · intro r0 r1 r2 f0 f1 f2
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e4 e9 (fun _ _ _ f g =>
          routes ((((g.ls e3).ls f2).ls e1).ls f0)
            ((((f.ls e3).ls f2).ls e1).ls f0)
            p23
            (mj p36 (mj (ml p38) (mj p43 p23))) (mj p36 (mj (ml p38) (mj p43 p23))))
    exact splice e4 e9 (fun _ _ _ f g =>
        routes ((((g.ls e8).ls f2.rev).ls e6).ls f0)
          ((((f.ls e8).ls f2.rev).ls e6).ls f0)
          p23
          (mj p36 (mkj (mpair p43 (mpair (ml p51) ms)) ms)) (mj p36 (mkj (mpair p43 (mpair (ml p51) ms)) ms)))


section
variable {w0 w1 w2 w3 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [] a4)
variable (e5 : Arc J [] [w0] a5)
variable (e6 : Arc J [w0] [w2] a6)
variable (e7 : Arc J [w2] [w3] a7)
variable (e8 : Arc J [w3] [w1] a8)
variable (e9 : Arc J [w1] [] a9)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_0231_0_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a0 (a5+(a6+a7)) ((({w0}+({w1}+({w2}+({w3}))))+(a1+(a2+(a3+a4))))+(a8+a9)) :=
  Cut.right
  (splice e0 e5 (fun _ _ _ f g =>
    routes ((((f.rt e6).rt e7).rt e8).rt e9)
      ((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev)
      (mkj p48 (mj (mpair (mpair (mpair (mpair p1 p17) p3) p17) p3) (mj p11 p34)))
      p101 p8))
  (Cut.right
  (splice e0 e6.rev (fun _ _ _ f g =>
    routes ((((f.rt e1).rt e2).rt e7).rt e4)
      ((((g.rev.l e5).rt e3).rt e8).rt e9)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p1 p58) p58) p3) p25) (mj (mpair (mpair (mpair p3 mi) mi) mi) mi)))
      (mj (mpair (mpair p21 mi) mi) mi) p81))
  (splice e0 e7 (fun _ _ _ f g =>
    routes ((((f.rt e8).rt e2).rt e6.rev).rt e5.rev)
      ((((g.l e3.rev).l e4.rev).rt e1).rt e9)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p1 p26) (mr p60)) p3) p3) (mkj p3 (mkj p0 p65))))
      (mkj p1 (mkj p6 (mkj p1 ms))) (mkj p6 (mkj p1 p28)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_0231_0_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a0 (a8+a9) ((({w0}+({w1}+({w2}+({w3}))))+(a1+(a2+(a3+a4))))+(a5+(a6+a7))) :=
  Cut.right
  (splice e0 e8 (fun _ _ _ f g =>
    routes ((((f.rt e1.rev).rt e6).rt e7).rt e4)
      ((((g.rev.l e5).rt e3.rev).rt e2.rev).rt e9)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair p70 p4) p73) p26) p3) (mkj p27 p114)))
      (mj (mpair (mpair p57 mi) mi) mi) p68))
  (splice e0 e9.rev (fun _ _ _ f g =>
    routes ((((f.rt e8.rev).rt e7.rev).rt e6.rev).rt e5.rev)
      ((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev)
      (mkj p48 (mj (mpair (mpair (mpair p62 p11) p55) p3) (mj p11 p34)))
      (mkj p1 (mj (mpair p21 ms) mi)) p8))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_0231_1_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a1 (a5+(a6+a7)) (((({w0}+({w1}+({w2}+({w3}))))+a0)+(a2+(a3+a4)))+(a8+a9)) :=
  Cut.right
  (splice e1 e5.rev (fun _ _ _ f g =>
    routes ((((g.l e0).rt e2).rt e7).rt e4)
      ((((f.rev.rt e6).rt e3).rt e8).rt e9)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p48 p4) p48) p55) p25) (mj (mpair (mpair (mpair mi ms) mi) mi) mi)))
      (mj p75 mi) p101))
  (Cut.right
  (splice e1 e6 (fun _ _ _ f g =>
    routes ((((g.l e0).rt e2).rt e7).rt e4)
      ((((f.l e5).rt e3).rt e8).rt e9)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p58 p4) p58) p3) p25) (mj (mpair (mpair (mpair p3 mi) mi) mi) mi)))
      (mj p75 mi) p81))
  (splice e1 e7 (fun _ _ _ f g =>
    routes ((((g.l e6).l e0).rt e8.rev).rt e4)
      ((((f.l e5).rt e3.rev).rt e2.rev).rt e9)
      (mj (mpair (mpair (mpair (mpair p64 p51) p70) (mr (ml p20))) (mpair (mpair (mpair (mpair p3 mi) p19) p4) ms)) mi)
      (mj p82 mi) p68)))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_0231_1_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a1 (a8+a9) (((({w0}+({w1}+({w2}+({w3}))))+a0)+(a2+(a3+a4)))+(a5+(a6+a7))) :=
  Cut.right
  (splice e1 e8 (fun _ _ _ f g =>
    routes ((((g.l e7).l e6).l e0).rt e9)
      ((((f.rev.l e2.rev).l e3.rev).l e4.rev).rt e5.rev)
      (mkj p58 (mj (mpair (mpair p48 (mpair p108 (mpair p72 p4))) p3) (mkj p3 p34)))
      (mkj p6 p31) (mkj p1 p89)))
  (splice e1 e9.rev (fun _ _ _ f g =>
    routes ((((g.rev.l e8).l e7).l e6).l e0)
      ((((f.rev.l e2.rev).l e3.rev).l e4.rev).rt e5.rev)
      (mkj p58 (mj (mpair p48 (mpair p108 (mpair p72 p51))) (mkj p3 p34)))
      (mj p1 (mj p6 p28)) (mkj p1 p89)))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_0231_2_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a2 (a5+(a6+a7)) ((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+(a3+a4))+(a8+a9)) :=
  Cut.right
  (splice e2 e5.rev (fun _ _ _ f g =>
    routes ((((g.l e0).rt e7).rt e8).rt e9)
      ((((f.l e1).l e6.rev).l e3.rev).l e4.rev)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p58 p4) p55) p70) p27) (mj p72 (mj p27 p65))))
      p81 (mj p20 (mj p19 p69))))
  (Cut.right
  (splice e2 e6 (fun _ _ _ f g =>
    routes ((((g.l e0).rt e7).rt e8).rt e9)
      ((((f.rev.l e3.rev).l e4.rev).rt e1.rev).rt e5.rev)
      (mkj (mr p22) (mj (mpair (mpair (mpair (mpair p35 p4) p3) p70) p27) (mkj p3 (mkj p0 p65))))
      p81 (mkj p1 (mkj p1 p28))))
  (splice e2 e7.rev (fun _ _ _ f g =>
    routes ((((g.rev.l e6).l e0).rt e8).rt e9)
      ((((f.rev.l e3.rev).l e4.rev).rt e1.rev).rt e5.rev)
      (mkj (mr p22) (mj (mpair (mpair (mpair p35 p51) p70) p27) (mkj p3 (mkj p0 p65))))
      (mkj p6 (mkj p19 p69)) (mkj p1 (mkj p1 p28)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_0231_2_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a2 (a8+a9) ((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+(a3+a4))+(a5+(a6+a7))) :=
  Cut.right
  (splice e2 e8.rev (fun _ _ _ f g =>
    routes ((((f.rev.l e7).l e6).l e0).rt e9)
      ((((g.rev.l e3.rev).l e4.rev).rt e1.rev).rt e5.rev)
      (mkj p35 (mj (mpair (mpair p58 (mpair p108 (mpair p72 p1))) p3) (mkj p3 (mkj p0 p65))))
      (mkj p6 p31) (mkj p1 (mkj p1 p28))))
  (splice e2 e9 (fun _ _ _ f g =>
    routes ((((f.l e8).l e7).l e6).l e0)
      ((((g.rev.l e3.rev).l e4.rev).rt e1.rev).rt e5.rev)
      (mkj p35 (mj (mpair p58 (mpair p108 (mpair p72 p111))) (mkj p3 (mkj p0 p65))))
      (mj p1 (mj p6 p28)) (mkj p1 (mkj p1 p28))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_0231_3_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a3 (a5+(a6+a7)) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a4)+(a8+a9)) :=
  Cut.right
  (splice e3 e5.rev (fun _ _ _ f g =>
    routes ((((g.l e0).rt e7.rev).rt e2.rev).rt e9)
      ((((f.l e6).l e1.rev).l e8).l e4.rev)
      (mkj (mr p22) (mkj (mpair p25 (mpair p70 (mpair (mr p9) (mpair p17 p1)))) (mkj p27 (mkj p27 p106))))
      p68 (mj p20 (mj p6 p69))))
  (Cut.right
  (splice e3 e6.rev (fun _ _ _ f g =>
    routes ((((f.rev.l e0).rt e7).rt e8).rt e9)
      ((((g.rev.l e4.rev).rt e2.rev).rt e1.rev).rt e5.rev)
      (mj (mpair (mpair (mpair (mpair (mpair (mr (ml p39)) p1) p3) p70) p27) (mpair (mpair (mpair (mpair p27 mi) p4) p4) ms)) mi)
      p81 (mkj p1 p103)))
  (splice e3 e7 (fun _ _ _ f g =>
    routes ((((g.l e6).l e0).rt e8).rt e9)
      ((((f.rev.l e4.rev).rt e2.rev).rt e1.rev).rt e5.rev)
      (mj (mpair (mpair (mpair (mpair (mr (ml p39)) p51) p70) p27) (mpair (mpair (mpair (mpair p27 mi) p4) p4) ms)) mi)
      (mkj p6 (mkj p19 p69)) (mkj p1 p103))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_0231_3_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a3 (a8+a9) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a4)+(a5+(a6+a7))) :=
  Cut.right
  (splice e3 e8.rev (fun _ _ _ f g =>
    routes ((((g.rev.l e7).l e6).l e0).rt e9)
      ((((f.rev.l e4.rev).rt e2.rev).rt e1.rev).rt e5.rev)
      (mkj (mr p22) (mkj (mpair (mpair (mpair (mpair p25 p1) p25) p25) p70) (mkj p3 (mj p0 p59))))
      (mkj p6 p31) (mkj p1 p103)))
  (splice e3 e9.rev (fun _ _ _ f g =>
    routes ((((f.l e6).l e0).rt e8.rev).rt e4)
      ((((g.rev.l e7).l e2).l e1).l e5)
      (mkj (mr p22) (mj (mpair (mpair (mpair p35 (mpair p108 p1)) p3) p27) (mj p17 (mj p54 p59))))
      (mj p82 mi) (mj p1 p31)))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_0231_4_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a4 (a5+(a6+a7)) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a3)+(a8+a9)) :=
  Cut.right
  (splice e4 e5.rev (fun _ _ _ f g =>
    routes ((((f.l e7).l e2).l e1).l e0)
      ((((g.rev.rt e6).rt e3).rt e8).rt e9)
      (mkj (mr p22) (mkj (mpair (mpair (mpair (mpair p4 p17) p25) p70) p27) (mj p48 (mj p54 p59))))
      (mj p1 p31) p101))
  (Cut.right
  (splice e4 e6.rev (fun _ _ _ f g =>
    routes ((((f.rev.l e0).rt e7.rev).rt e2.rev).rt e9)
      ((((g.rev.rt e3).rt e8).rt e1.rev).rt e5.rev)
      (mj (mpair (mpair (mpair (mpair (mpair (mr (ml p39)) p1) p3) (mr p9)) p72) (mpair (mpair (mpair (mpair mi p53) p4) p4) ms)) mi)
      p68 (mkj p1 p83)))
  (splice e4 e7.rev (fun _ _ _ f g =>
    routes ((((f.rev.l e6).l e0).rt e8).rt e9)
      ((((g.rev.rt e3.rev).rt e2.rev).rt e1.rev).rt e5.rev)
      (mj (mpair (mpair (mpair (mpair (mr (ml p39)) p111) p70) p27) (mpair (mpair (mpair (mpair mi p4) p4) p4) ms)) mi)
      (mkj p6 (mkj p19 p69)) (mkj p1 p79))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_0231_4_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a4 (a8+a9) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a3)+(a5+(a6+a7))) :=
  Cut.right
  (splice e4 e8 (fun _ _ _ f g =>
    routes ((((f.l e7).l e6).l e0).rt e9)
      ((((g.rev.rt e3.rev).rt e2.rev).rt e1.rev).rt e5.rev)
      (mj (mpair (mpair (mpair (mr p39) (mpair p108 (mpair p72 p1))) p3) (mpair (mpair (mpair (mpair mi p4) p4) p4) ms)) mi)
      (mkj p6 p31) (mkj p1 p79)))
  (splice e4 e9 (fun _ _ _ f g =>
    routes ((((g.l e8).l e7).l e6).l e0)
      ((((f.l e3).l e2).l e1).l e5)
      (mkj (mr p22) (mj (mpair p35 (mpair p108 (mpair p72 p51))) (mj p3 (mj p54 p59))))
      (mj p1 (mj p6 p28)) (mj p1 p31)))

end

set_option maxHeartbeats 2000000 in
theorem ex4_0231 (w0 w1 w2 w3 : Fin n) : Case J L [w0,w1,w2,w3] [w0,w2,w3,w1] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, a4, rfl, e3, e4⟩⟩⟩⟩ ⟨a5, _, rfl, e5, ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, a9, rfl, e8, e9⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3})))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  suffices h : Apart J (a0 + (a1 + (a2 + (a3 + a4)))) (a5 + (a6 + (a7 + (a8 + a9)))) I.val from (h hn).cut hc hn np nq
  refine Cut.run (T := I.val) ?_ bound hp hq rfl
  rw [hI]
  exact Cut.left
    (Cut.triple
    (cut4_0231_0_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_0231_0_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.left
    (Cut.triple
    (cut4_0231_1_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_0231_1_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.left
    (Cut.triple
    (cut4_0231_2_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_0231_2_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.left
    (Cut.triple
    (cut4_0231_3_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_0231_3_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.triple
    (cut4_0231_4_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_0231_4_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)))))


section
variable {w0 w1 w2 w3 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [] a4)
variable (e5 : Arc J [] [w0] a5)
variable (e6 : Arc J [w0] [w3] a6)
variable (e7 : Arc J [w3] [w2] a7)
variable (e8 : Arc J [w2] [w1] a8)
variable (e9 : Arc J [w1] [] a9)

include e0 e1 e2 e3 e4 e6 e9 in
set_option maxHeartbeats 2400000 in
private lemma bundle4_0321_1_ :
    Cut J (({w0}+({w1}+({w2}+({w3}))))+a0+a2+a3) (a1+a4) (a6+a9) (({w0}+({w1}+({w2}+({w3}))))+a0+a2+a3) :=
  Cut.left
  (Cut.right
  (splice e1 e6 (fun _ _ _ f g =>
    routes ((((g.ls e0).rs e2).rs e3).rt e4)
      ((((f.ls e0).rs e3.rev).rs e2.rev).rt e9)
      (mkj p54 (mj (mpair p4 p0) mi))
      (mj (mpair (mpair (mpair (mpair p67 p12) p4) p1) ms) mi) (mj (mpair (mpair (mpair (mpair p67 p52) ms) p4) ms) mi)))
  (splice e1 e9.rev (fun _ _ _ f g =>
    routes ((((g.rev.ls e2.rev).ls e3.rev).l e6).ls e0)
      ((((f.ls e0).rs e2).rs e3).rt e4)
      (mkj p54 (mj p51 mi))
      (mj p36 (mj (ml p52) p40)) (mj (mpair (mpair (mpair (mpair p67 p12) p4) p1) ms) mi))))
  (Cut.right
  (splice e4 e6.rev (fun _ _ _ f g =>
    routes ((((f.rev.ls e0).rs e3.rev).rs e2.rev).rt e9)
      ((((g.ls e3).ls e2).l e1).ls e0)
      (mkj p54 (mj p62 ms))
      (mj (mpair (mpair (mpair (mpair p67 p52) ms) p4) ms) mi) (mj p36 (mj p5 (mj p2 p23)))))
  (splice e4 e9 (fun _ _ _ f g =>
    routes ((((g.ls e2.rev).ls e3.rev).l e6).ls e0)
      ((((f.ls e3).ls e2).l e1).ls e0)
      (mkj p54 (mj p51 ms))
      (mj p36 (mj (ml p52) p40)) (mj p36 (mj p5 (mj p2 p23))))))

end

set_option maxHeartbeats 4000000 in
theorem ex4_0321 (w0 w1 w2 w3 : Fin n) : Case J L [w0,w1,w2,w3] [w0,w3,w2,w1] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, a4, rfl, e3, e4⟩⟩⟩⟩ ⟨a5, _, rfl, e5, ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, a9, rfl, e8, e9⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3})))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a5.card := by
    exact match_size bound hs hl hr a0 a5
      ((((e4.rev.j e3.rev).j e2.rev).j e1.rev).j e5.rev)
      ((((e0.j e6).j e7).j e8).j e9)
      (a0 + (a6 + (a7 + (a8 + a9)))) (a4 + (a3 + (a2 + (a1 + a5))))
      (mkj (ml p62) (mkj p4 p18))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p49 p55) p7) p3) p7) ms) p3) p8)
      (mkj p12 (mm p18 mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p55) p1) p3) p1) ms) mi))
  have E1 : (a1 + a4).card = (a6 + a9).card := by
    exact match_size bound hs hl hr (a1 + a4) (a6 + a9)
      ((((e0.j e6).j e3.rev).j e2.rev).j e9)
      ((((e4.rev.j e7).j e8).j e1.rev).j e5.rev)
      (a4 + (a7 + (a8 + (a1 + a5)))) (a0 + (a6 + (a3 + (a2 + a9))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p49 p55) (ml p7)) p3) p110) ms) p11) (mj p4 (mj p17 (mj p3 mi))))
      (mkj (ml (mpair p1 (mpair p17 (mpair p7 (mpair p6 p11))))) (mkj p6 (mkj p0 (mkj p12 (mkj p0 (mkj p19 (mkj p0 (mkj p4 mi))))))))
      (mkj (ml (ml (mr (mpair mi p3)))) (mkj p3 (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair p1 p0)) ms) p55) p4) p3) mi) mi)))
      (mkj (ml (ml (mr (mpair mi p3)))) (mkj p12 (mkj p6 (mkj p0 (mkj p6 (mj (mpair (mpair (mpair ms p3) p1) ms) mi))))))
  have E2 : a2.card = a8.card := by
    exact match_size bound hs hl hr a2 a8
      ((((e0.j e1).j e8.rev).j e3).j e4)
      ((((e5.j e6).j e7).j e2.rev).j e9)
      (a5 + (a6 + (a7 + (a2 + a9)))) (a0 + (a1 + (a8 + (a3 + a4))))
      (mj (mpair (mpair (mpair (mpair (mpair p76 p80) p0) p110) ms) p4) (mj p0 p98))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p66 p55) p6) p3) (ml p7)) ms) p3) p74)
      (mj (mpair (mpair (mpair (mpair (mpair (ml p13) ms) p0) p6) ms) ms) mi)
      (mj (mpair (mpair (mpair (ml (mpair (mpair (mpair (mpair (mpair p1 p0) p1) p55) p1) p3)) ms) ms) ms) mi)
  have E3 : a3.card = a7.card := by
    exact match_size bound hs hl hr a3 a7
      ((((e0.j e1).j e2).j e7.rev).j e4)
      ((((e5.j e6).j e3.rev).j e8).j e9)
      (a5 + (a6 + (a3 + (a8 + a9)))) (a0 + (a1 + (a2 + (a7 + a4))))
      (mj (mpair (mpair (mpair p15 p41) ms) p4) p98)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair p66 p55) (ml p41)) p3) p7) ms) p3) (mj p1 p74))
      (mj (mpair (mpair (mpair (ml (mpair (mpair p13 p1) p0)) ms) ms) ms) mi)
      (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair (mpair p1 p0) p1) p55)) ms) p3) p6) ms) ms) mi)
  refine family4 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e5
    (M1 := fun r => r = (a1+a4) ∨ r = (a6+a9)) E1 (.inl rfl) (.inr rfl)
    (M2 := Arc J [w1] [w2]) E2 e2 e8.rev
    (M3 := Arc J [w2] [w3]) E3 e3 e7.rev
    (mj p12 (mj p12 (mj p4 ms))) (mj p12 (mj p12 (mj ms ms))) ?_ ?_ ?_ ?_
  · intro r1 r2 r3 f1 f2 f3
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e0 e5 (fun _ _ _ f g =>
          routes ((((f.rs e1).rs f2).rs f3).rs e4)
            ((((g.rev.ls e1.rev).ls f2.rev).ls f3.rev).ls e4.rev)
            mi
            (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p5) p110) p5) p4) p12) ms) mi) mi) (mj (ml (ml (ml (mpair p3 p20)))) p97))
    exact splice e0 e5 (fun _ _ _ f g =>
        routes ((((f.rs e6).rs f3.rev).rs f2.rev).rs e9)
          ((((g.rs e6).rs f3.rev).rs f2.rev).rs e9)
          mi
          (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p5) p110) (ml p52)) ms) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p5) p110) (ml p52)) ms) p53) ms) mi) mi))
  · intro r0 r2 r3 f0 f2 f3
    rw [hI]
    exact bundle4_0321_1_ f0 e1 f2 f3 e4 e6 e9
  · intro r0 r1 r3 f0 f1 f3
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e2 e8.rev (fun _ _ _ f g =>
          routes ((((g.ls e1).ls f0).rs f3).rs e4)
            ((((f.ls e1).ls f0).rs f3).rs e4)
            p23
            (mkj p52 (mj (mpair (mpair p50 p1) ms) mi)) (mkj p52 (mj (mpair (mpair p50 p1) ms) mi)))
    exact splice e2 e8.rev (fun _ _ _ f g =>
        routes ((((g.rev.ls f3.rev).ls e6).ls f0).rs e9)
          ((((f.rev.ls f3.rev).ls e6).ls f0).rs e9)
          p23
          (mkj p52 (mkj (ml p60) (mj p36 (mj (ml (ml (mpair ms ms))) p23)))) (mkj p52 (mkj (ml p60) (mj p36 (mj (ml (ml (mpair ms ms))) p23)))))
  · intro r0 r1 r2 f0 f1 f2
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e3 e7.rev (fun _ _ _ f g =>
          routes ((((g.ls f2).ls e1).ls f0).rs e4)
            ((((f.ls f2).ls e1).ls f0).rs e4)
            p23
            (mkj p52 (mj p56 mi)) (mkj p52 (mj p56 mi)))
    exact splice e3 e7.rev (fun _ _ _ f g =>
        routes ((((g.rev.ls e6).ls f0).rs f2.rev).rs e9)
          ((((f.rev.ls e6).ls f0).rs f2.rev).rs e9)
          p23
          (mkj p52 (mj (mpair (mpair (mpair p36 (mpair (ml (ml (mpair ms p3))) ms)) p4) ms) mi)) (mkj p52 (mj (mpair (mpair (mpair p36 (mpair (ml (ml (mpair ms p3))) ms)) p4) ms) mi)))


section
variable {w0 w1 w2 w3 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [] a4)
variable (e5 : Arc J [] [w1] a5)
variable (e6 : Arc J [w1] [w0] a6)
variable (e7 : Arc J [w0] [w3] a7)
variable (e8 : Arc J [w3] [w2] a8)
variable (e9 : Arc J [w2] [] a9)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1032_0_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a0 (a5+(a6+a7)) ((({w0}+({w1}+({w2}+({w3}))))+(a1+(a2+(a3+a4))))+(a8+a9)) :=
  Cut.right
  (splice e0 e5 (fun _ _ _ f g =>
    routes ((((f.rt e6).rt e7).rt e8).rt e9)
      ((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev)
      (mkj p48 (mj (mpair (mpair (mpair (mpair p1 p17) p3) p17) p3) (mj p11 p34)))
      (mj (mpair (mpair p57 mi) ms) mi) p8))
  (Cut.right
  (splice e0 e6 (fun _ _ _ f g =>
    routes ((((f.rt e1).rt e2).rt e8.rev).rt e4)
      ((((g.l e5).rt e7).rt e3.rev).rt e9)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair p27 p4) p3) p108) p55) (mj (mpair (mpair (mpair mi p1) p1) ms) mi)))
      (mj (mpair (mpair p21 mi) mi) mi) (mj (mpair (mpair (mpair p6 ms) mi) ms) mi)))
  (splice e0 e7.rev (fun _ _ _ f g =>
    routes ((((f.rt e6.rev).rt e2).rt e8.rev).rt e4)
      ((((g.rev.l e1.rev).l e5).rt e3.rev).rt e9)
      (mkj p58 (mkj (mpair (mpair (mpair p27 (mpair p48 p4)) p26) p72) (mj (mpair (mpair (mpair mi ms) p1) ms) mi)))
      (mj (mpair (mpair p21 mi) mi) mi) (mj (mpair (mpair p6 p14) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1032_0_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a0 (a8+a9) ((({w0}+({w1}+({w2}+({w3}))))+(a1+(a2+(a3+a4))))+(a5+(a6+a7))) :=
  Cut.right
  (splice e0 e8 (fun _ _ _ f g =>
    routes ((((f.rt e3).rt e7.rev).rt e6.rev).rt e5.rev)
      ((((g.l e4.rev).rt e1).rt e2).rt e9)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair (mr (ml p20)) p4) p48) p48) p3) (mj (mpair (mpair (mpair mi mi) p3) ms) mi)))
      (mkj p6 p83) (mj (mpair (mpair (mpair p20 ms) mi) mi) mi)))
  (splice e0 e9.rev (fun _ _ _ f g =>
    routes ((((f.rt e8.rev).rt e7.rev).rt e6.rev).rt e5.rev)
      ((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev)
      (mkj p48 (mj (mpair (mpair (mpair p62 p11) p55) p3) (mj p11 p34)))
      (mkj p6 p83) p8))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1032_1_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a1 (a5+(a6+a7)) (((({w0}+({w1}+({w2}+({w3}))))+a0)+(a2+(a3+a4)))+(a8+a9)) :=
  Cut.right
  (splice e1 e5 (fun _ _ _ f g =>
    routes ((((f.l e0).rt e2).rt e8.rev).rt e4)
      ((((g.rt e6).rt e7).rt e3.rev).rt e9)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair p4 p17) p3) p108) p55) (mkj p72 (mkj p3 p106))))
      (mj p75 mi) (mj (mpair (mpair p57 mi) ms) mi)))
  (Cut.right
  (splice e1 e6.rev (fun _ _ _ f g =>
    routes ((((g.l e0).rt e2).rt e8.rev).rt e4)
      ((((f.rev.l e5).rt e7).rt e3.rev).rt e9)
      (mkj p35 (mkj (mpair (mpair (mpair (mpair p27 p1) p3) p108) p55) (mkj p72 (mkj p3 p106))))
      (mj p75 mi) (mj (mpair (mpair (mpair p6 ms) mi) ms) mi)))
  (splice e1 e7 (fun _ _ _ f g =>
    routes ((((g.l e0).rt e2).rt e8.rev).rt e4)
      ((((f.l e6).l e5).rt e3.rev).rt e9)
      (mkj p35 (mkj (mpair (mpair (mpair p27 p111) p108) p55) (mkj p72 (mkj p3 p106))))
      (mj p75 mi) (mj (mpair (mpair p6 p14) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1032_1_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a1 (a8+a9) (((({w0}+({w1}+({w2}+({w3}))))+a0)+(a2+(a3+a4)))+(a5+(a6+a7))) :=
  Cut.right
  (splice e1 e8 (fun _ _ _ f g =>
    routes ((((g.l e7).l e0).rt e2).rt e9)
      ((((f.rev.l e3.rev).l e4.rev).rt e6.rev).rt e5.rev)
      (mkj p58 (mj (mpair (mpair (mpair p48 (mpair (mr p20) p4)) p48) p3) (mkj p17 (mkj p3 p65))))
      (mj (mpair (mpair p1 (mpair p19 ms)) mi) mi) (mkj p6 (mkj p1 p28))))
  (splice e1 e9 (fun _ _ _ f g =>
    routes ((((g.l e8).l e7).l e0).rt e5.rev)
      ((((f.l e6).l e2.rev).l e3.rev).l e4.rev)
      (mkj p58 (mj (mpair (mpair p48 (mpair (mr p20) p51)) p17) (mj p72 (mj p27 p59))))
      (mkj p6 (mj p1 p28)) p8))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1032_2_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a2 (a5+(a6+a7)) ((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+(a3+a4))+(a8+a9)) :=
  Cut.right
  (splice e2 e5.rev (fun _ _ _ f g =>
    routes ((((g.l e6.rev).l e0).rt e8.rev).rt e4)
      ((((f.rev.rt e1.rev).rt e7).rt e3.rev).rt e9)
      (mj (mpair (mpair (mpair (mpair p64 (mpair p17 p4)) p70) (mr p52)) (mpair (mpair (mpair (mpair mi p9) ms) p4) ms)) mi)
      (mj (mpair p102 mi) mi) (mj (mpair (mpair p57 mi) ms) mi)))
  (Cut.right
  (splice e2 e6 (fun _ _ _ f g =>
    routes ((((g.l e1).l e0).rt e8.rev).rt e4)
      ((((f.l e5).rt e7).rt e3.rev).rt e9)
      (mkj (mr p22) (mkj (mpair (mpair (mpair (mpair p27 p1) p3) p70) p55) (mkj p27 (mkj p3 p59))))
      (mj (mpair p102 mi) mi) (mj (mpair (mpair (mpair p6 ms) mi) ms) mi)))
  (splice e2 e7 (fun _ _ _ f g =>
    routes ((((f.l e6.rev).l e0).rt e8).rt e9)
      ((((g.rev.l e3.rev).l e4.rev).rt e1).rt e5.rev)
      (mkj (mr p22) (mj (mpair (mpair (mpair p35 p111) p70) p27) (mkj p3 (mkj p0 p65))))
      (mj (mpair p102 ms) mi) (mkj p6 (mkj p1 p28)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1032_2_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a2 (a8+a9) ((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+(a3+a4))+(a5+(a6+a7))) :=
  Cut.right
  (splice e2 e8 (fun _ _ _ f g =>
    routes ((((f.l e6.rev).l e0).rt e3).rt e4)
      ((((g.l e7).l e1.rev).l e5).rt e9)
      (mkj p35 (mkj (mpair (mpair p70 (mpair (mr p9) (mpair p72 p4))) p3) (mj (mpair (mpair p54 (mpair p3 mi)) mi) mi)))
      (mj (mpair p102 mi) mi) (mkj p7 (mj p6 p69))))
  (splice e2 e9.rev (fun _ _ _ f g =>
    routes ((((f.l e6.rev).l e0).rt e8.rev).rt e4)
      ((((g.rev.l e3.rev).l e7).l e1.rev).l e5)
      (mkj p35 (mj (mpair (mpair (mpair p58 (mpair p108 p1)) p3) p72) (mj p17 (mj p54 p65))))
      (mj (mpair p102 mi) mi) (mj p6 (mj p1 p28))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1032_3_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a3 (a5+(a6+a7)) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a4)+(a8+a9)) :=
  Cut.right
  (splice e3 e5.rev (fun _ _ _ f g =>
    routes ((((g.l e6.rev).l e0).rt e8).rt e9)
      ((((f.l e2).l e1).l e7.rev).l e4.rev)
      (mkj (mr p22) (mj (mpair (mpair (mpair p35 (mpair p17 p4)) p70) p27) (mj p27 (mj p3 p59))))
      (mj (mpair p102 ms) mi) (mj p20 p31)))
  (Cut.right
  (splice e3 e6.rev (fun _ _ _ f g =>
    routes ((((g.l e0).rt e8).rt e2.rev).rt e5.rev)
      ((((f.rev.l e1).l e7.rev).l e4.rev).rt e9)
      (mkj p90 (mkj (mpair (mpair (mr p9) (mpair p3 (mpair (mr p9) p1))) p72) (mkj p3 (mkj p27 p106))))
      p68 (mkj p7 (mj p19 p69))))
  (splice e3 e7 (fun _ _ _ f g =>
    routes ((((f.l e2).l e6.rev).l e0).rt e4)
      ((((g.l e1.rev).l e5).rt e8).rt e9)
      (mj (mpair (mpair (mpair (mr (ml p39)) (mpair p3 (mpair (mr p9) p1))) p25) (mpair (mpair (mpair p3 (mpair p27 mi)) p0) ms)) mi)
      (mkj p20 p31) (mj (mpair (mpair p6 p14) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1032_3_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a3 (a8+a9) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a4)+(a5+(a6+a7))) :=
  Cut.right
  (splice e3 e8.rev (fun _ _ _ f g =>
    routes ((((g.l e2).l e6.rev).l e0).rt e4)
      ((((f.rev.l e7).l e1.rev).l e5).rt e9)
      (mkj (mr p22) (mkj (mpair (mpair p70 (mpair p64 (mpair p72 p1))) p3) (mkj p27 (mj p54 p65))))
      (mkj p20 p31) (mkj p7 (mj p6 p69))))
  (splice e3 e9 (fun _ _ _ f g =>
    routes ((((g.l e2).l e6.rev).l e0).rt e4)
      ((((f.l e8).l e7).l e1.rev).l e5)
      (mkj (mr p22) (mkj (mpair p70 (mpair p64 (mpair p72 p111))) (mkj p27 (mj p54 p65))))
      (mkj p20 p31) (mj p6 (mj p1 p28))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1032_4_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a4 (a5+(a6+a7)) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a3)+(a8+a9)) :=
  Cut.right
  (splice e4 e5.rev (fun _ _ _ f g =>
    routes ((((f.l e8.rev).l e2).l e6.rev).l e0)
      ((((g.rev.rt e1.rev).rt e7).rt e3.rev).rt e9)
      (mj (mpair (mpair (mr p39) (mpair p17 (mpair (mr p9) (mpair p70 p1)))) (mpair (mpair (mpair (mpair mi p9) ms) p4) ms)) mi)
      (mj p1 p31) (mj (mpair (mpair p57 mi) ms) mi)))
  (Cut.right
  (splice e4 e6 (fun _ _ _ f g =>
    routes ((((f.rev.l e0).rt e8).rt e2.rev).rt e5.rev)
      ((((g.rev.rt e1.rev).rt e7).rt e3.rev).rt e9)
      (mkj p90 (mkj (mpair (mpair (mpair (mpair p4 (mr p39)) p3) p25) p72) (mkj p3 (mkj p27 p106))))
      p68 (mj (mpair (mpair p57 mi) ms) mi)))
  (splice e4 e7.rev (fun _ _ _ f g =>
    routes ((((g.l e8.rev).l e2).l e6.rev).l e0)
      ((((f.rev.l e1.rev).l e5).rt e3.rev).rt e9)
      (mj (mpair (mpair (mr (ml p39)) (mpair p3 (mpair (mr p9) (mpair p70 p4)))) (mpair (mpair (mpair p3 (mpair p25 mi)) p4) ms)) mi)
      (mj p1 p31) (mj (mpair (mpair p6 p14) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1032_4_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a4 (a8+a9) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a3)+(a5+(a6+a7))) :=
  Cut.right
  (splice e4 e8 (fun _ _ _ f g =>
    routes ((((g.l e3).l e2).l e6.rev).l e0)
      ((((f.l e7).l e1.rev).l e5).rt e9)
      (mkj (mr p22) (mkj (mpair (mpair p70 (mpair p64 (mpair p72 p1))) p3) (mj p48 (mj p3 p59))))
      (mj p1 p31) (mkj p7 (mj p6 p69))))
  (splice e4 e9 (fun _ _ _ f g =>
    routes ((((f.l e8.rev).l e2).l e6.rev).l e0)
      ((((g.rev.rt e3).rt e7.rev).rt e1).rt e5.rev)
      (mj (mpair (mpair (mr p39) (mpair p108 (mpair (mr p9) p111))) (mpair (mpair (mpair (mpair mi p4) p3) p4) ms)) mi)
      (mj p1 p31) (mkj p6 p83)))

end

set_option maxHeartbeats 2000000 in
theorem ex4_1032 (w0 w1 w2 w3 : Fin n) : Case J L [w0,w1,w2,w3] [w1,w0,w3,w2] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, a4, rfl, e3, e4⟩⟩⟩⟩ ⟨a5, _, rfl, e5, ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, a9, rfl, e8, e9⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3})))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  suffices h : Apart J (a0 + (a1 + (a2 + (a3 + a4)))) (a5 + (a6 + (a7 + (a8 + a9)))) I.val from (h hn).cut hc hn np nq
  refine Cut.run (T := I.val) ?_ bound hp hq rfl
  rw [hI]
  exact Cut.left
    (Cut.triple
    (cut4_1032_0_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_1032_0_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.left
    (Cut.triple
    (cut4_1032_1_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_1032_1_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.left
    (Cut.triple
    (cut4_1032_2_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_1032_2_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.left
    (Cut.triple
    (cut4_1032_3_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_1032_3_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.triple
    (cut4_1032_4_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_1032_4_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)))))


section
variable {w0 w1 w2 w3 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [] a4)
variable (e5 : Arc J [] [w1] a5)
variable (e6 : Arc J [w1] [w3] a6)
variable (e7 : Arc J [w3] [w0] a7)
variable (e8 : Arc J [w0] [w2] a8)
variable (e9 : Arc J [w2] [] a9)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1302_0_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a0 (a5+(a6+a7)) ((({w0}+({w1}+({w2}+({w3}))))+(a1+(a2+(a3+a4))))+(a8+a9)) :=
  Cut.right
  (splice e0 e5 (fun _ _ _ f g =>
    routes ((((f.rt e6).rt e7).rt e8).rt e9)
      ((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev)
      (mkj p48 (mj (mpair (mpair (mpair (mpair p1 p17) p3) p17) p3) (mj p11 p34)))
      (mj (mpair (mpair p57 p3) mi) mi) p8))
  (Cut.right
  (splice e0 e6 (fun _ _ _ f g =>
    routes ((((f.rt e7).rt e1).rt e2).rt e9)
      ((((g.rev.l e8.rev).l e3.rev).l e4.rev).rt e5.rev)
      (mkj p58 (mj (mpair (mpair (mpair p62 p48) p48) p72) (mkj p3 (mj p27 p59))))
      p95 (mkj p6 p89)))
  (splice e0 e7 (fun _ _ _ f g =>
    routes ((((f.rt e8).rt e3).rt e6.rev).rt e5.rev)
      ((((g.l e4.rev).rt e1).rt e2).rt e9)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p1 p26) (mr (ml (ml p7)))) p3) p3) (mkj p3 (mkj p17 (mkj p0 ms)))))
      p101 (mj (mpair (mpair (mpair p20 ms) mi) mi) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1302_0_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a0 (a8+a9) ((({w0}+({w1}+({w2}+({w3}))))+(a1+(a2+(a3+a4))))+(a5+(a6+a7))) :=
  Cut.right
  (splice e0 e8.rev (fun _ _ _ f g =>
    routes ((((f.rt e7.rev).rt e6.rev).rt e2).rt e9)
      ((((g.l e3.rev).l e4.rev).rt e1).rt e5.rev)
      (mkj p48 (mj (mpair (mpair (mpair (mpair p1 (mr p20)) p72) p26) p3) (mkj p3 (mkj p0 p65))))
      (mj (mpair (mpair p21 p3) mi) mi) (mkj p6 (mkj p1 p28))))
  (splice e0 e9.rev (fun _ _ _ f g =>
    routes ((((f.rt e8.rev).rt e7.rev).rt e6.rev).rt e5.rev)
      ((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev)
      (mkj p48 (mj (mpair (mpair (mpair p62 p11) p55) p3) (mj p11 p34)))
      (mj (mpair (mpair (mpair ms p17) mi) ms) mi) p8))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1302_1_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a1 (a5+(a6+a7)) (((({w0}+({w1}+({w2}+({w3}))))+a0)+(a2+(a3+a4)))+(a8+a9)) :=
  Cut.right
  (splice e1 e5 (fun _ _ _ f g =>
    routes ((((g.rev.l e6.rev).l e3).l e8).l e0)
      ((((f.l e7).l e4.rev).rt e2).rt e9)
      (mkj p58 (mj (mpair p48 (mpair p70 (mpair p26 (mpair p17 p4)))) (mkj p27 (mkj p54 p59))))
      (mj p1 (mj p6 p28)) (mkj p7 (mkj p6 p28))))
  (Cut.right
  (splice e1 e6.rev (fun _ _ _ f g =>
    routes ((((g.l e3).l e8).l e0).rt e5.rev)
      ((((f.l e7).l e4.rev).rt e2).rt e9)
      (mkj p35 (mkj (mpair (mpair (mpair (mr (ml (ml p20))) p111) p26) p72) (mkj p3 (mj p54 p65))))
      (mkj p6 p31) (mkj p7 (mkj p6 p28))))
  (splice e1 e7.rev (fun _ _ _ f g =>
    routes ((((g.l e0).rt e6).rt e3.rev).rt e9)
      ((((f.rev.l e4.rev).rt e8).rt e2.rev).rt e5.rev)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p58 p4) p3) p26) p72) (mkj p3 (mkj p54 p106))))
      (mj (mpair (mpair p14 mi) ms) mi) (mkj p6 (mkj p6 (mkj p1 mi))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1302_1_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a1 (a8+a9) (((({w0}+({w1}+({w2}+({w3}))))+a0)+(a2+(a3+a4)))+(a5+(a6+a7))) :=
  Cut.right
  (splice e1 e8 (fun _ _ _ f g =>
    routes ((((g.l e0).rt e6).rt e3.rev).rt e9)
      ((((f.l e7).l e4.rev).rt e2.rev).rt e5.rev)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p48 p4) p108) p26) p3) (mkj p17 (mkj p54 p59))))
      (mj (mpair (mpair p14 mi) ms) mi) (mkj p6 (mkj p6 p28))))
  (splice e1 e9 (fun _ _ _ f g =>
    routes ((((g.l e8).l e0).rt e6).rt e4)
      ((((f.l e7).l e3).l e2).l e5)
      (mkj p58 (mj (mpair (mpair (mpair p48 p51) (mr p17)) p72) (mj p17 (mj p54 p59))))
      (mj p82 mi) (mj p6 (mj p6 p28))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1302_2_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a2 (a5+(a6+a7)) ((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+(a3+a4))+(a8+a9)) :=
  Cut.right
  (splice e2 e5.rev (fun _ _ _ f g =>
    routes ((((g.rev.l e8).l e0).rt e6).rt e4)
      ((((f.rev.rt e1.rev).rt e7.rev).rt e3.rev).rt e9)
      (mj (mpair (mpair (mpair (mpair p64 (mpair p70 p4)) p17) (mr p52)) (mpair (mpair (mpair (mpair mi p9) ms) p4) ms)) mi)
      (mj p82 mi) (mj (mpair (mpair p57 mi) ms) mi)))
  (Cut.right
  (splice e2 e6 (fun _ _ _ f g =>
    routes ((((f.rev.l e3).l e8).l e0).rt e5.rev)
      ((((g.l e1).l e7).l e4.rev).rt e9)
      (mkj (mr p22) (mkj (mpair (mpair (mr (ml p52)) (mpair p3 (mpair (mr p9) p4))) p72) (mkj p3 (mj p54 p65))))
      (mkj p6 p31) (mkj p7 (mj p19 p69))))
  (splice e2 e7.rev (fun _ _ _ f g =>
    routes ((((g.l e0).rt e3).rt e6.rev).rt e5.rev)
      ((((f.rev.l e4.rev).rt e1.rev).rt e8).rt e9)
      (mj (mpair (mpair (mpair (mpair (mpair (mr p39) p4) (mr p60)) p3) p3) (mpair (mpair (mpair (mpair p27 mi) p4) p0) ms)) mi)
      p81 (mkj p7 p103))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1302_2_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a2 (a8+a9) ((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+(a3+a4))+(a5+(a6+a7))) :=
  Cut.right
  (splice e2 e8 (fun _ _ _ f g =>
    routes ((((g.l e0).rt e3).rt e6.rev).rt e5.rev)
      ((((f.l e1).l e7).l e4.rev).rt e9)
      (mkj p35 (mkj (mpair (mpair (mr p52) (mpair (mr p20) (mpair (mr p9) p1))) p3) (mkj p17 (mkj p3 p106))))
      p81 (mkj p7 (mj p19 p69))))
  (splice e2 e9.rev (fun _ _ _ f g =>
    routes ((((f.rev.l e8).l e0).rt e6).rt e4)
      ((((g.rev.l e3.rev).l e7.rev).l e1.rev).l e5)
      (mkj p35 (mj (mpair (mpair (mpair p58 p111) (mr p17)) p72) (mj p17 (mj p54 p65))))
      (mj p82 mi) (mj p6 (mj p1 p28))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1302_3_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a3 (a5+(a6+a7)) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a4)+(a8+a9)) :=
  Cut.right
  (splice e3 e5 (fun _ _ _ f g =>
    routes ((((f.l e8).l e0).rt e6).rt e4)
      ((((g.rt e7).rt e1).rt e2).rt e9)
      (mj (mpair (mpair (mpair (mpair (mr p39) (mpair p70 p1)) p17) p25) (mpair (mpair (mpair (mpair mi ms) p53) p4) ms)) mi)
      (mj p82 mi) p95))
  (Cut.right
  (splice e3 e6 (fun _ _ _ f g =>
    routes ((((g.l e2.rev).l e8).l e0).rt e4)
      ((((f.rev.l e7.rev).l e1.rev).l e5).rt e9)
      (mkj p90 (mkj (mpair (mpair p27 (mpair p64 p111)) p55) (mkj p27 (mj p54 p65))))
      (mkj p20 (mj p1 p28)) (mkj p7 (mj p6 p69))))
  (splice e3 e7.rev (fun _ _ _ f g =>
    routes ((((g.l e0).rt e6.rev).rt e2).rt e9)
      ((((f.rev.l e4.rev).rt e8.rev).rt e1).rt e5.rev)
      (mj (mpair (mpair (mpair (mpair (mpair (mr (ml p39)) p4) p3) (mr p9)) p72) (mpair (mpair (mpair (mpair p25 mi) p4) p4) ms)) mi)
      (mj (mpair (mpair p14 p3) mi) mi) (mkj p6 p103))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1302_3_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a3 (a8+a9) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a4)+(a5+(a6+a7))) :=
  Cut.right
  (splice e3 e8.rev (fun _ _ _ f g =>
    routes ((((f.rev.l e0).rt e2.rev).rt e6).rt e4)
      ((((g.rev.l e7.rev).l e1.rev).l e5).rt e9)
      (mkj (mr p22) (mkj (mpair (mpair p70 (mpair p64 (mpair p72 p4))) p3) (mkj p27 (mkj p3 p106))))
      (mj (mpair (mpair p14 p0) mi) mi) (mkj p7 (mj p6 p69))))
  (splice e3 e9 (fun _ _ _ f g =>
    routes ((((g.l e8).l e0).rt e6.rev).rt e5.rev)
      ((((f.l e2).l e1).l e7).l e4.rev)
      (mkj (mr p22) (mj (mpair (mpair (mpair p35 p51) (mr p17)) p17) (mj p27 (mj p3 p59))))
      (mkj p6 (mkj p19 p69)) (mj p20 p31)))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1302_4_5 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a4 (a5+(a6+a7)) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a3)+(a8+a9)) :=
  Cut.right
  (splice e4 e5.rev (fun _ _ _ f g =>
    routes ((((g.l e6.rev).l e3).l e8).l e0)
      ((((f.rev.rt e7).rt e1).rt e2).rt e9)
      (mj (mpair (mpair (mr p39) (mpair p70 (mpair p25 (mpair p17 p4)))) (mpair (mpair (mpair (mpair mi ms) p53) p4) ms)) mi)
      (mj p1 (mj p6 p28)) p95))
  (Cut.right
  (splice e4 e6.rev (fun _ _ _ f g =>
    routes ((((f.l e3).l e8).l e0).rt e5.rev)
      ((((g.rev.rt e7).rt e1).rt e2).rt e9)
      (mj (mpair (mpair (mpair (mr (ml p39)) (mpair p26 (mpair (mr p9) p1))) p27) (mpair (mpair (mpair (mpair mi ms) p53) p4) ms)) mi)
      (mkj p6 p31) p95))
  (splice e4 e7 (fun _ _ _ f g =>
    routes ((((f.rev.l e0).rt e6.rev).rt e2).rt e9)
      ((((g.rev.rt e3.rev).rt e8.rev).rt e1).rt e5.rev)
      (mj (mpair (mpair (mpair (mpair (mpair (mr (ml p39)) p1) p3) (mr p9)) p72) (mpair (mpair (mpair (mpair mi p53) p4) p4) ms)) mi)
      (mj (mpair (mpair p14 p3) mi) mi) (mkj p6 p79))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 in
set_option maxHeartbeats 1200000 in
private lemma cut4_1302_4_8 :
    Cut J ({w0}+({w1}+({w2}+({w3})))) a4 (a8+a9) (((((({w0}+({w1}+({w2}+({w3}))))+a0)+a1)+a2)+a3)+(a5+(a6+a7))) :=
  Cut.right
  (splice e4 e8.rev (fun _ _ _ f g =>
    routes ((((f.rev.l e0).rt e6.rev).rt e2).rt e9)
      ((((g.rev.rt e3).rt e7).rt e1).rt e5.rev)
      (mj (mpair (mpair (mpair (mpair (mpair (mr p39) p1) p108) (mr p9)) p3) (mpair (mpair (mpair (mpair mi p4) p3) p4) ms)) mi)
      (mj (mpair (mpair p14 p3) mi) mi) (mkj p6 p83)))
  (splice e4 e9 (fun _ _ _ f g =>
    routes ((((f.l e6).l e2.rev).l e8).l e0)
      ((((g.rev.rt e3).rt e7).rt e1).rt e5.rev)
      (mj (mpair (mpair (mr p39) (mpair p3 (mpair p25 (mpair (mr p17) p1)))) (mpair (mpair (mpair (mpair mi p4) p3) p4) ms)) mi)
      (mj p1 (mj p6 p69)) (mkj p6 p83)))

end

set_option maxHeartbeats 2000000 in
theorem ex4_1302 (w0 w1 w2 w3 : Fin n) : Case J L [w0,w1,w2,w3] [w1,w3,w0,w2] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, a4, rfl, e3, e4⟩⟩⟩⟩ ⟨a5, _, rfl, e5, ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, a9, rfl, e8, e9⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3})))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  suffices h : Apart J (a0 + (a1 + (a2 + (a3 + a4)))) (a5 + (a6 + (a7 + (a8 + a9)))) I.val from (h hn).cut hc hn np nq
  refine Cut.run (T := I.val) ?_ bound hp hq rfl
  rw [hI]
  exact Cut.left
    (Cut.triple
    (cut4_1302_0_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_1302_0_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.left
    (Cut.triple
    (cut4_1302_1_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_1302_1_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.left
    (Cut.triple
    (cut4_1302_2_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_1302_2_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.left
    (Cut.triple
    (cut4_1302_3_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_1302_3_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9))
    (Cut.triple
    (cut4_1302_4_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (cut4_1302_4_8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9)))))


set_option maxHeartbeats 3000000 in
theorem dispatch4 (w0 w1 w2 w3 : Fin n) (t : List (Fin n))
    (h : t.Perm [w0,w1,w2,w3]) : Case J L [w0,w1,w2,w3] t := by
  have hm := List.mem_permutations'.mpr h
  change t ∈ [[w0,w1,w2,w3],
    [w1,w0,w2,w3],
    [w1,w2,w0,w3],
    [w1,w2,w3,w0],
    [w0,w2,w1,w3],
    [w2,w0,w1,w3],
    [w2,w1,w0,w3],
    [w2,w1,w3,w0],
    [w0,w2,w3,w1],
    [w2,w0,w3,w1],
    [w2,w3,w0,w1],
    [w2,w3,w1,w0],
    [w0,w1,w3,w2],
    [w1,w0,w3,w2],
    [w1,w3,w0,w2],
    [w1,w3,w2,w0],
    [w0,w3,w1,w2],
    [w3,w0,w1,w2],
    [w3,w1,w0,w2],
    [w3,w1,w2,w0],
    [w0,w3,w2,w1],
    [w3,w0,w2,w1],
    [w3,w2,w0,w1],
    [w3,w2,w1,w0]] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ex4_0123 w0 w1 w2 w3
  · exact Case.rev (Case.swap (Case.rev (Case.swap (ex4_0132 w3 w2 w1 w0))))
  · exact Case.swap (Case.rev (Case.swap (Case.rev (Case.swap (ex4_0231 w3 w0 w2 w1)))))
  · exact Case.swap (Case.rev (ex4_0321 w0 w3 w2 w1))
  · exact ex4_0213 w0 w1 w2 w3
  · exact Case.rev (Case.swap (Case.rev (Case.swap (ex4_0231 w3 w2 w1 w0))))
  · exact Case.rev (Case.swap (Case.rev (Case.swap (ex4_0321 w3 w2 w1 w0))))
  · exact Case.swap (Case.rev (ex4_0231 w0 w3 w1 w2))
  · exact ex4_0231 w0 w1 w2 w3
  · exact Case.rev (ex4_1302 w3 w2 w1 w0)
  · exact Case.rev (ex4_1032 w3 w2 w1 w0)
  · exact Case.swap (Case.rev (ex4_0132 w0 w1 w3 w2))
  · exact ex4_0132 w0 w1 w2 w3
  · exact ex4_1032 w0 w1 w2 w3
  · exact ex4_1302 w0 w1 w2 w3
  · exact Case.swap (Case.rev (Case.swap (ex4_0231 w0 w1 w2 w3)))
  · exact Case.swap (ex4_0231 w0 w3 w1 w2)
  · exact Case.rev (ex4_0321 w3 w2 w1 w0)
  · exact Case.rev (ex4_0231 w3 w2 w1 w0)
  · exact Case.rev (ex4_0213 w3 w2 w1 w0)
  · exact ex4_0321 w0 w1 w2 w3
  · exact Case.swap (Case.swap (Case.rev (Case.swap (ex4_0231 w3 w0 w2 w1))))
  · exact Case.rev (ex4_0132 w3 w2 w1 w0)
  · exact Case.rev (ex4_0123 w3 w2 w1 w0)

set_option maxHeartbeats 4000000 in
theorem ex5_01234 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w1,w2,w3,w4] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e5.rev.j e4.rev).j e3.rev).j e2.rev).j e1.rev).j e6.rev)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0 + (a7 + (a8 + (a9 + (a10 + a11))))) (a5 + (a4 + (a3 + (a2 + (a1 + a6)))))
      p104
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p0) p7) p0) p7) p0) p7) ms) p3) (mj p61 p8))
      (mkj p12 (mm (mkj p0 (mkj p1 p18)) mi))
      p24
  have E1 : a1.card = a7.card := by
    exact match_size bound hs hl hr a1 a7
      (((((e0.j e7).j e2).j e3).j e4).j e5)
      (((((e6.j e1).j e8).j e9).j e10).j e11)
      (a6 + (a1 + (a8 + (a9 + (a10 + a11))))) (a0 + (a7 + (a2 + (a3 + (a4 + a5)))))
      p32
      (mkj (ml (mpair p1 (mpair p17 p4))) (mj (mpair (mpair (mpair (mpair (mpair p112 p0) p1) p0) p1) ms) mi))
      p29
      p29
  have E2 : a2.card = a8.card := by
    exact match_size bound hs hl hr a2 a8
      (((((e0.j e1).j e8).j e3).j e4).j e5)
      (((((e6.j e7).j e2).j e9).j e10).j e11)
      (a6 + (a7 + (a2 + (a9 + (a10 + a11))))) (a0 + (a1 + (a8 + (a3 + (a4 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p76 p41) p0) p110) p0) p110) ms) p4) p98)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) (ml p7)) p0) p7) p0) p7) ms) p3) p74)
      p84
      p84
  have E3 : a3.card = a9.card := by
    exact match_size bound hs hl hr a3 a9
      (((((e0.j e1).j e2).j e9).j e4).j e5)
      (((((e6.j e7).j e8).j e3).j e10).j e11)
      (a6 + (a7 + (a8 + (a3 + (a10 + a11))))) (a0 + (a1 + (a2 + (a9 + (a4 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p80) p0) p110) ms) p4) (mj p0 p98))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) p6) p0) (ml p41)) p0) p7) ms) p3) (mj p1 p74))
      p45
      p45
  have E4 : a4.card = a10.card := by
    exact match_size bound hs hl hr a4 a10
      (((((e0.j e1).j e2).j e3).j e10).j e5)
      (((((e6.j e7).j e8).j e9).j e4).j e11)
      (a6 + (a7 + (a8 + (a9 + (a4 + a11))))) (a0 + (a1 + (a2 + (a3 + (a10 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p12) p0) (ml (mr (mr (mr p17))))) ms) p4) (mj p0 (mj p0 p98)))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) p6) p0) p6) p0) (ml p80)) ms) p3) (mj p1 (mj p1 p74)))
      p46
      p46
  have E5 : a5.card = a11.card := by
    exact match_size bound hs hl hr a5 a11
      (((((e0.j e1).j e2).j e3).j e4).j e11)
      (((((e5.rev.j e10.rev).j e9.rev).j e8.rev).j e7.rev).j e6.rev)
      (a5 + (a10 + (a9 + (a8 + (a7 + a6))))) (a0 + (a1 + (a2 + (a3 + (a4 + a11)))))
      p105
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 (mpair p1 (mpair p1 (mr (mr p11)))))))) (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p4 mi))))))))))
      p109
      (mkj (ml (ml (mr p11))) (mkj p12 (mkj p6 (mkj p12 (mkj p6 (mkj p12 (mkj p6 (mj (mpair (mpair (mpair ms p3) p4) ms) mi))))))))
  refine family6 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e6
    (M1 := Arc J [w0] [w1]) E1 e1 e7
    (M2 := Arc J [w1] [w2]) E2 e2 e8
    (M3 := Arc J [w2] [w3]) E3 e3 e9
    (M4 := Arc J [w3] [w4]) E4 e4 e10
    (M5 := Arc J [w4] []) E5 e5 e11
    (mj (ml p5) (mj p5 (mj p12 p69))) (mj (ml p5) (mj p5 (mj p12 p69))) ?_ ?_ ?_ ?_ ?_ ?_
  · intro r1 r2 r3 r4 r5 f1 f2 f3 f4 f5
    rw [hI]
    exact splice e0 e6 (fun _ _ _ f g =>
        routes (((((f.rs f1).rs f2).rs f3).rs f4).rs f5)
          (((((g.rev.ls f1.rev).ls f2.rev).ls f3.rev).ls f4.rev).ls f5.rev)
          mi
          (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml p5)) p9) p5) p53) p12) p4) p1) ms) mi)) (mj (ml (mpair ms (ml (ml (ml p61))))) (mj (ml (mpair ms (ml (ml p20)))) p97)))
  · intro r0 r2 r3 r4 r5 f0 f2 f3 f4 f5
    rw [hI]
    exact splice e1 e7 (fun _ _ _ f g =>
        routes (((((g.ls f0).rs f2).rs f3).rs f4).rs f5)
          (((((f.ls f0).rs f2).rs f3).rs f4).rs f5)
          p23
          (mkj p4 (mj (mpair (mpair (mpair p86 p4) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair p86 p4) p1) ms) mi)))
  · intro r0 r1 r3 r4 r5 f0 f1 f3 f4 f5
    rw [hI]
    exact splice e2 e8 (fun _ _ _ f g =>
        routes (((((g.ls f1).ls f0).rs f3).rs f4).rs f5)
          (((((f.ls f1).ls f0).rs f3).rs f4).rs f5)
          p23
          (mkj p4 p88) (mkj p4 p88))
  · intro r0 r1 r2 r4 r5 f0 f1 f2 f4 f5
    rw [hI]
    exact splice e3 e9 (fun _ _ _ f g =>
        routes (((((g.ls f2).ls f1).ls f0).rs f4).rs f5)
          (((((f.ls f2).ls f1).ls f0).rs f4).rs f5)
          p23
          (mkj p4 p94) (mkj p4 p94))
  · intro r0 r1 r2 r3 r5 f0 f1 f2 f3 f5
    rw [hI]
    exact splice e4 e10 (fun _ _ _ f g =>
        routes (((((g.ls f3).ls f2).ls f1).ls f0).rs f5)
          (((((f.ls f3).ls f2).ls f1).ls f0).rs f5)
          p23
          (mkj p4 (mj (mpair (ml p36) p56) mi)) (mkj p4 (mj (mpair (ml p36) p56) mi)))
  · intro r0 r1 r2 r3 r4 f0 f1 f2 f3 f4
    rw [hI]
    exact splice e5 e11 (fun _ _ _ f g =>
        routes (((((g.ls f4).ls f3).ls f2).ls f1).ls f0)
          (((((f.ls f4).ls f3).ls f2).ls f1).ls f0)
          p23
          (mj (ml (ml p36)) (mj (ml p36) (mj p36 (mj p2 p23)))) (mj (ml (ml p36)) (mj (ml p36) (mj p36 (mj p2 p23)))))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w1] a7)
variable (e8 : Arc J [w1] [w2] a8)
variable (e9 : Arc J [w2] [w4] a9)
variable (e10 : Arc J [w4] [w3] a10)
variable (e11 : Arc J [w3] [] a11)

include e0 e1 e2 e3 e4 e5 e9 e11 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_01243_3_ :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a1+a2+a4) (a3+a5) (a9+a11) (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a1+a2+a4) :=
  Cut.left
  (Cut.right
  (splice e3 e9 (fun _ _ _ f g =>
    routes (((((g.ls e2).ls e1).ls e0).rs e4).rt e5)
      (((((f.ls e2).ls e1).ls e0).rs e4.rev).rt e11)
      (mkj p54 (mj (mpair p4 p0) mi))
      p94 (mj (mpair (mpair (mpair (ml p36) p50) p4) ms) mi)))
  (splice e3 e11.rev (fun _ _ _ f g =>
    routes (((((g.rev.ls e4.rev).l e9).ls e2).ls e1).ls e0)
      (((((f.ls e2).ls e1).ls e0).rs e4).rt e5)
      (mkj p54 (mj p51 mi))
      (mj (ml p36) (mj p36 (mj p2 (mj p53 p23)))) p94)))
  (Cut.right
  (splice e5 e9.rev (fun _ _ _ f g =>
    routes (((((f.rev.ls e2).ls e1).ls e0).rs e4.rev).rt e11)
      (((((g.ls e4).l e3).ls e2).ls e1).ls e0)
      (mkj p54 (mj p62 ms))
      (mj (mpair (mpair (mpair (ml p36) p50) p4) ms) mi) (mj (ml p36) (mj p36 (mj p2 (mj p12 p23))))))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((g.ls e4.rev).l e9).ls e2).ls e1).ls e0)
      (((((f.ls e4).l e3).ls e2).ls e1).ls e0)
      (mkj p54 (mj p51 ms))
      (mj (ml p36) (mj p36 (mj p2 (mj p53 p23)))) (mj (ml p36) (mj p36 (mj p2 (mj p12 p23)))))))

end

set_option maxHeartbeats 4000000 in
theorem ex5_01243 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w1,w2,w4,w3] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e5.rev.j e4.rev).j e3.rev).j e2.rev).j e1.rev).j e6.rev)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0 + (a7 + (a8 + (a9 + (a10 + a11))))) (a5 + (a4 + (a3 + (a2 + (a1 + a6)))))
      p104
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p0) p7) p0) p7) p3) p7) ms) p3) (mj p61 p8))
      (mkj p12 (mm (mkj p0 (mkj p1 p18)) mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p0) p1) p0) p1) p3) p1) ms) mi))
  have E1 : a1.card = a7.card := by
    exact match_size bound hs hl hr a1 a7
      (((((e0.j e7).j e2).j e3).j e4).j e5)
      (((((e6.j e1).j e8).j e9).j e10).j e11)
      (a6 + (a1 + (a8 + (a9 + (a10 + a11))))) (a0 + (a7 + (a2 + (a3 + (a4 + a5)))))
      p32
      (mkj (ml (mpair p1 (mpair p17 p4))) (mj (mpair (mpair (mpair (mpair (mpair p112 p0) p1) p3) p1) ms) mi))
      p29
      (mkj p110 (mj (mpair (mpair (mpair (mpair (mpair (mpair p91 p1) p0) p1) p3) p1) ms) mi))
  have E2 : a2.card = a8.card := by
    exact match_size bound hs hl hr a2 a8
      (((((e0.j e1).j e8).j e3).j e4).j e5)
      (((((e6.j e7).j e2).j e9).j e10).j e11)
      (a6 + (a7 + (a2 + (a9 + (a10 + a11))))) (a0 + (a1 + (a8 + (a3 + (a4 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p76 p41) p0) p110) p0) p110) ms) p4) p98)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) (ml p7)) p0) p7) p3) p7) ms) p3) p74)
      p84
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml p13) ms) p0) p6) p3) p6) ms) ms) mi)
  have E3 : (a3 + a5).card = (a9 + a11).card := by
    exact match_size bound hs hl hr (a3 + a5) (a9 + a11)
      (((((e0.j e1).j e2).j e9).j e4.rev).j e11)
      (((((e5.rev.j e10).j e3.rev).j e8.rev).j e7.rev).j e6.rev)
      (a5 + (a10 + (a3 + (a8 + (a7 + a6))))) (a0 + (a1 + (a2 + (a9 + (a4 + a11)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p80) p3) p110) ms) (mr p11)) (mj p4 (mj p11 (mm mi p65))))
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 (mpair (mr (mr p17)) (mpair p6 (mr p11))))))) (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p12 (mkj p0 (mkj p4 mi))))))))))
      (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair p13 p1) p0)) p0) p19) p110) p4) ms) mi)
      (mkj (ml (ml (mr (mr (mr (mpair mi ms)))))) (mkj p12 (mkj p6 (mkj p12 (mkj p6 (mkj p12 (mkj p6 (mkj p0 (mkj p6 (mkj p1 ms))))))))))
  have E4 : a4.card = a10.card := by
    exact match_size bound hs hl hr a4 a10
      (((((e0.j e1).j e2).j e3).j e10.rev).j e5)
      (((((e6.j e7).j e8).j e9).j e4.rev).j e11)
      (a6 + (a7 + (a8 + (a9 + (a4 + a11))))) (a0 + (a1 + (a2 + (a3 + (a10 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p12) p0) (ml (mr (mr (mr p17))))) ms) p4) (mj p0 (mj p0 p98)))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) p6) p0) p6) p3) (ml p80)) ms) p3) (mj p1 (mj p1 p74)))
      p46
      (mj (mpair (mpair (mpair (ml (mpair (mpair (mpair (mpair p13 p1) p0) p1) p3)) ms) ms) ms) mi)
  refine family5 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e6
    (M1 := Arc J [w0] [w1]) E1 e1 e7
    (M2 := Arc J [w1] [w2]) E2 e2 e8
    (M3 := fun r => r = (a3+a5) ∨ r = (a9+a11)) E3 (.inl rfl) (.inr rfl)
    (M4 := Arc J [w3] [w4]) E4 e4 e10.rev
    (mj p5 (mj p12 p74)) (mj p5 (mj p12 p74)) ?_ ?_ ?_ ?_ ?_
  · intro r1 r2 r3 r4 f1 f2 f3 f4
    rw [hI]
    rcases f3 with rfl|rfl
    · exact splice e0 e6 (fun _ _ _ f g =>
          routes (((((f.rs f1).rs f2).rs e3).rs f4).rs e5)
            (((((g.rev.ls f1.rev).ls f2.rev).ls e3.rev).ls f4.rev).ls e5.rev)
            mi
            (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml p5)) p9) p5) p53) p12) p6) p12) ms) mi) mi) (mj (ml (ml (mpair p3 (ml (ml p61))))) (mj (ml (mpair ms (ml (ml p20)))) p97)))
    exact splice e0 e6 (fun _ _ _ f g =>
        routes (((((f.rs f1).rs f2).rs e9).rs f4.rev).rs e11)
          (((((g.rs f1).rs f2).rs e9).rs f4.rev).rs e11)
          mi
          (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml p5)) p9) p5) p53) p12) p6) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml p5)) p9) p5) p53) p12) p6) p53) ms) mi) mi))
  · intro r0 r2 r3 r4 f0 f2 f3 f4
    rw [hI]
    rcases f3 with rfl|rfl
    · exact splice e1 e7 (fun _ _ _ f g =>
          routes (((((g.ls f0).rs f2).rs e3).rs f4).rs e5)
            (((((f.ls f0).rs f2).rs e3).rs f4).rs e5)
            p23
            (mj (mpair (mpair (mpair (mpair p86 p6) p12) ms) mi) mi) (mj (mpair (mpair (mpair (mpair p86 p6) p12) ms) mi) mi))
    exact splice e1 e7 (fun _ _ _ f g =>
        routes (((((g.ls f0).rs f2).rs e9).rs f4.rev).rs e11)
          (((((f.ls f0).rs f2).rs e9).rs f4.rev).rs e11)
          p23
          (mj (mpair (mpair (mpair (mpair p86 p6) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair p86 p6) p53) ms) mi) mi))
  · intro r0 r1 r3 r4 f0 f1 f3 f4
    rw [hI]
    rcases f3 with rfl|rfl
    · exact splice e2 e8 (fun _ _ _ f g =>
          routes (((((g.ls f1).ls f0).rs e3).rs f4).rs e5)
            (((((f.ls f1).ls f0).rs e3).rs f4).rs e5)
            p23
            (mj (mpair (mpair (mpair (mpair (mpair (mpair (ml p36) p67) p12) p6) p12) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (ml p36) p67) p12) p6) p12) ms) mi) mi))
    exact splice e2 e8 (fun _ _ _ f g =>
        routes (((((g.ls f1).ls f0).rs e9).rs f4.rev).rs e11)
          (((((f.ls f1).ls f0).rs e9).rs f4.rev).rs e11)
          p23
          (mj (mpair (mpair (mpair (mpair (mpair (mpair (ml p36) p67) p12) p6) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (ml p36) p67) p12) p6) p53) ms) mi) mi))
  · intro r0 r1 r2 r4 f0 f1 f2 f4
    rw [hI]
    exact bundle5_01243_3_ f0 f1 f2 e3 f4 e5 e9 e11
  · intro r0 r1 r2 r3 f0 f1 f2 f3
    rw [hI]
    rcases f3 with rfl|rfl
    · exact splice e4 e10.rev (fun _ _ _ f g =>
          routes (((((g.ls e3).ls f2).ls f1).ls f0).rs e5)
            (((((f.ls e3).ls f2).ls f1).ls f0).rs e5)
            p23
            (mkj p19 (mj (mpair (ml p36) p56) mi)) (mkj p19 (mj (mpair (ml p36) p56) mi)))
    exact splice e4 e10.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls e9).ls f2).ls f1).ls f0).rs e11)
          (((((f.rev.ls e9).ls f2).ls f1).ls f0).rs e11)
          p23
          (mkj p19 (mj (mpair (ml p36) (mpair p36 p113)) mi)) (mkj p19 (mj (mpair (ml p36) (mpair p36 p113)) mi)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w1] a7)
variable (e8 : Arc J [w1] [w3] a8)
variable (e9 : Arc J [w3] [w2] a9)
variable (e10 : Arc J [w2] [w4] a10)
variable (e11 : Arc J [w4] [] a11)

include e0 e1 e2 e3 e4 e5 e8 e10 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_01324_2_ :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a1+a3+a5) (a2+a4) (a8+a10) (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a1+a3+a5) :=
  Cut.left
  (Cut.right
  (splice e2 e8 (fun _ _ _ f g =>
    routes (((((g.ls e1).ls e0).rs e3).rt e4).rs e5)
      (((((f.ls e1).ls e0).rs e3.rev).rt e10).rs e5)
      (mkj p54 (mj (mpair p4 p0) mi))
      (mkj p4 (mj (mpair (mpair (mpair p50 p1) ms) mi) mi)) (mkj p4 (mj (mpair (mpair (mpair p50 p6) ms) mi) mi))))
  (splice e2 e10.rev (fun _ _ _ f g =>
    routes (((((g.rev.ls e3.rev).l e8).ls e1).ls e0).rs e5)
      (((((f.ls e1).ls e0).rs e3).rt e4).rs e5)
      (mkj p54 (mj p51 mi))
      (mkj p4 (mj (mpair p36 (mpair p2 (mpair p110 (mpair (ml p21) ms)))) mi)) (mkj p4 (mj (mpair (mpair (mpair p50 p1) ms) mi) mi)))))
  (Cut.right
  (splice e4 e8.rev (fun _ _ _ f g =>
    routes (((((f.rev.ls e1).ls e0).rs e3.rev).rt e10).rs e5)
      (((((g.ls e3).l e2).ls e1).ls e0).rs e5)
      (mkj p54 (mj p62 ms))
      (mkj p4 (mj (mpair (mpair (mpair p50 p6) ms) mi) mi)) (mkj p4 (mj (mpair p36 (mpair p2 (mpair p12 (mpair (ml p21) ms)))) mi))))
  (splice e4 e10 (fun _ _ _ f g =>
    routes (((((g.ls e3.rev).l e8).ls e1).ls e0).rs e5)
      (((((f.ls e3).l e2).ls e1).ls e0).rs e5)
      (mkj p54 (mj p51 ms))
      (mkj p4 (mj (mpair p36 (mpair p2 (mpair p110 (mpair (ml p21) ms)))) mi)) (mkj p4 (mj (mpair p36 (mpair p2 (mpair p12 (mpair (ml p21) ms)))) mi)))))

end

set_option maxHeartbeats 4000000 in
theorem ex5_01324 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w1,w3,w2,w4] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e5.rev.j e4.rev).j e3.rev).j e2.rev).j e1.rev).j e6.rev)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0 + (a7 + (a8 + (a9 + (a10 + a11))))) (a5 + (a4 + (a3 + (a2 + (a1 + a6)))))
      p104
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p0) p7) p17) p7) p0) p7) ms) p3) (mj p61 p8))
      (mkj p12 (mm (mkj p0 (mkj p1 p18)) mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p0) p1) p17) p1) p0) p1) ms) mi))
  have E1 : a1.card = a7.card := by
    exact match_size bound hs hl hr a1 a7
      (((((e0.j e7).j e2).j e3).j e4).j e5)
      (((((e6.j e1).j e8).j e9).j e10).j e11)
      (a6 + (a1 + (a8 + (a9 + (a10 + a11))))) (a0 + (a7 + (a2 + (a3 + (a4 + a5)))))
      p32
      (mkj (ml (mpair p1 (mpair p17 p4))) (mj (mpair (mpair (mpair (mpair (mpair p112 p17) p1) p0) p1) ms) mi))
      p29
      (mkj p110 (mj (mpair (mpair (mpair (mpair (mpair (mpair p91 p1) p17) p1) p0) p1) ms) mi))
  have E2 : (a2 + a4).card = (a8 + a10).card := by
    exact match_size bound hs hl hr (a2 + a4) (a8 + a10)
      (((((e0.j e1).j e8).j e3.rev).j e10).j e5)
      (((((e6.j e7).j e2).j e9.rev).j e4).j e11)
      (a6 + (a7 + (a2 + (a9 + (a4 + a11))))) (a0 + (a1 + (a8 + (a3 + (a10 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p76 p41) p17) p110) p0) p80) ms) p19) (mj p0 (mj p0 (mj p1 (mj p0 mi)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) (ml p7)) p0) p7) p0) (ml p41)) ms) p55) (mj p1 (mj p1 (mj p0 (mj p1 ms)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml p13) p0) p7) p110) p6) ms) ms) p3) mi)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml p13) p0) p6) p110) p6) ms) ms) p3) mi)
  have E3 : a3.card = a9.card := by
    exact match_size bound hs hl hr a3 a9
      (((((e0.j e1).j e2).j e9.rev).j e4).j e5)
      (((((e6.j e7).j e8).j e3.rev).j e10).j e11)
      (a6 + (a7 + (a8 + (a3 + (a10 + a11))))) (a0 + (a1 + (a2 + (a9 + (a4 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p80) p0) p110) ms) p4) (mj p0 p98))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) p6) p17) (ml p41)) p0) p7) ms) p3) (mj p1 p74))
      p45
      (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair p13 p1) p17)) ms) p0) p6) ms) ms) mi)
  have E4 : a5.card = a11.card := by
    exact match_size bound hs hl hr a5 a11
      (((((e0.j e1).j e2).j e3).j e4).j e11)
      (((((e5.rev.j e10.rev).j e9.rev).j e8.rev).j e7.rev).j e6.rev)
      (a5 + (a10 + (a9 + (a8 + (a7 + a6))))) (a0 + (a1 + (a2 + (a3 + (a4 + a11)))))
      p105
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 (mpair p1 (mpair p1 (mr (mr p11)))))))) (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p6 (mkj p17 (mkj p6 (mkj p0 (mkj p4 mi))))))))))
      p109
      (mkj (ml (ml (mr p11))) (mkj p12 (mkj p6 (mkj p12 (mkj p6 (mkj p12 (mj (mpair (mpair (mpair (mpair ms p55) p4) p0) mi) mi)))))))
  refine family5 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e6
    (M1 := Arc J [w0] [w1]) E1 e1 e7
    (M2 := fun r => r = (a2+a4) ∨ r = (a8+a10)) E2 (.inl rfl) (.inr rfl)
    (M3 := Arc J [w2] [w3]) E3 e3 e9.rev
    (M4 := Arc J [w4] []) E4 e5 e11
    (mj p5 (mj p12 (mj p12 p28))) (mj p5 (mj p12 (mj p12 p28))) ?_ ?_ ?_ ?_ ?_
  · intro r1 r2 r3 r4 f1 f2 f3 f4
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e0 e6 (fun _ _ _ f g =>
          routes (((((f.rs f1).rs e2).rs f3).rs e4).rs f4)
            (((((g.rev.ls f1.rev).ls e2.rev).ls f3.rev).ls e4.rev).ls f4.rev)
            mi
            (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p77 p6) p12) ms) p1) ms) mi)) (mj (ml (mpair ms (ml (ml p61)))) (mj (ml (ml (mpair p3 (ml p20)))) p97)))
    exact splice e0 e6 (fun _ _ _ f g =>
        routes (((((f.rs f1).rs e8).rs f3.rev).rs e10).rs f4)
          (((((g.rev.ls f1.rev).ls e8.rev).ls f3).ls e10.rev).ls f4.rev)
          mi
          (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p77 p6) p110) ms) p1) ms) mi)) (mj (ml (mpair ms (ml (ml p61)))) (mj (ml (ml (mpair p3 (ml p7)))) p97)))
  · intro r0 r2 r3 r4 f0 f2 f3 f4
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e1 e7 (fun _ _ _ f g =>
          routes (((((g.ls f0).rs e2).rs f3).rs e4).rs f4)
            (((((f.ls f0).rs e2).rs f3).rs e4).rs f4)
            p23
            (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p12) ms) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p12) ms) p1) ms) mi)))
    exact splice e1 e7 (fun _ _ _ f g =>
        routes (((((g.ls f0).rs e8).rs f3.rev).rs e10).rs f4)
          (((((f.ls f0).rs e8).rs f3.rev).rs e10).rs f4)
          p23
          (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p110) ms) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p110) ms) p1) ms) mi)))
  · intro r0 r1 r3 r4 f0 f1 f3 f4
    rw [hI]
    exact bundle5_01324_2_ f0 f1 e2 f3 e4 f4 e8 e10
  · intro r0 r1 r2 r4 f0 f1 f2 f4
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e3 e9.rev (fun _ _ _ f g =>
          routes (((((g.ls e2).ls f1).ls f0).rs e4).rs f4)
            (((((f.ls e2).ls f1).ls f0).rs e4).rs f4)
            p23
            (mkj p4 (mj (mpair (mpair (mpair p36 (mpair p2 (mpair p38 ms))) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair p36 (mpair p2 (mpair p38 ms))) p1) ms) mi)))
    exact splice e3 e9.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls e8).ls f1).ls f0).rs e10).rs f4)
          (((((f.rev.ls e8).ls f1).ls f0).rs e10).rs f4)
          p23
          (mkj p4 (mj (mpair (mpair (mpair p36 (mpair p2 (mpair p93 ms))) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair p36 (mpair p2 (mpair p93 ms))) p1) ms) mi)))
  · intro r0 r1 r2 r3 f0 f1 f2 f3
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e5 e11 (fun _ _ _ f g =>
          routes (((((g.ls e4).ls f3).ls e2).ls f1).ls f0)
            (((((f.ls e4).ls f3).ls e2).ls f1).ls f0)
            p23
            (mj (ml p36) (mj p36 (mj (ml p38) (mj p43 p23)))) (mj (ml p36) (mj p36 (mj (ml p38) (mj p43 p23)))))
    exact splice e5 e11 (fun _ _ _ f g =>
        routes (((((g.ls e10).ls f3.rev).ls e8).ls f1).ls f0)
          (((((f.ls e10).ls f3.rev).ls e8).ls f1).ls f0)
          p23
          (mj (ml p36) (mj p36 (mkj (mpair p43 (mpair (ml p51) ms)) ms))) (mj (ml p36) (mj p36 (mkj (mpair p43 (mpair (ml p51) ms)) ms))))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w1] a7)
variable (e8 : Arc J [w1] [w3] a8)
variable (e9 : Arc J [w3] [w4] a9)
variable (e10 : Arc J [w4] [w2] a10)
variable (e11 : Arc J [w2] [] a11)

include e0 e1 e2 e3 e4 e5 e8 e10 e11 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_01342_2_ :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a1+a4) (a2+(a3+a5)) (a8+(a10+a11)) (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a1+a4) :=
  Cut.left
  (Cut.right
  (splice e2 e8 (fun _ _ _ f g =>
    routes (((((g.ls e1).ls e0).rt e3).rs e4).rt e5)
      (((((f.ls e1).ls e0).rs e4).rt e10).rt e11)
      (mkj p54 (mj (mpair (mpair p4 p54) p0) (mkj p3 mi)))
      (mj (mpair (mpair (mpair p50 p1) p1) ms) mi) (mj (mpair (mpair (mpair p50 p6) ms) ms) mi)))
  (Cut.right
  (splice e2 e10 (fun _ _ _ f g =>
    routes (((((g.ls e4).l e8).ls e1).ls e0).rt e11)
      (((((f.ls e1).ls e0).rt e3).rs e4).rt e5)
      (mj (mpair (mpair (mpair p27 p4) p3) (mpair (mpair mi p0) ms)) mi)
      (mkj (ml (ml (ml p7))) (mj p36 (mj p2 (mj p12 p23)))) (mj (mpair (mpair (mpair p50 p1) p1) ms) mi)))
  (splice e2 e11.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e10).ls e4).l e8).ls e1).ls e0)
      (((((f.ls e1).ls e0).rt e3).rs e4).rt e5)
      (mj (mpair (mpair p27 p51) (mpair (mpair mi p0) ms)) mi)
      (mj p36 (mj p2 (mj p110 (mj (ml (mpair ms ms)) mi)))) (mj (mpair (mpair (mpair p50 p1) p1) ms) mi)))))
  (Cut.left
  (Cut.right
  (splice e3 e8 (fun _ _ _ f g =>
    routes (((((g.ls e1).ls e0).rs e4).rt e10).rt e11)
      (((((f.l e2).ls e1).ls e0).rs e4).rt e5)
      (mkj p48 (mj (mpair (mpair p4 p17) p3) p106))
      (mj (mpair (mpair (mpair p50 p6) ms) ms) mi) (mj (mpair (mpair (mpair p36 (mpair p2 (mpair p12 ms))) p1) ms) mi)))
  (Cut.right
  (splice e3 e10.rev (fun _ _ _ f g =>
    routes (((((f.rev.ls e4).l e8).ls e1).ls e0).rt e11)
      (((((g.l e2).ls e1).ls e0).rs e4).rt e5)
      (mj (mpair (mpair (mpair p27 p1) p3) (mpair (mpair p27 mi) ms)) mi)
      (mkj (ml (ml (ml p7))) (mj p36 (mj p2 (mj p12 p23)))) (mj (mpair (mpair (mpair p36 (mpair p2 (mpair p12 ms))) p1) ms) mi)))
  (splice e3 e11 (fun _ _ _ f g =>
    routes (((((f.l e10).ls e4).l e8).ls e1).ls e0)
      (((((g.l e2).ls e1).ls e0).rs e4).rt e5)
      (mj (mpair (mpair p27 p111) (mpair (mpair p27 mi) ms)) mi)
      (mj p36 (mj p2 (mj p110 (mj (ml (mpair ms ms)) mi)))) (mj (mpair (mpair (mpair p36 (mpair p2 (mpair p12 ms))) p1) ms) mi)))))
  (Cut.right
  (splice e5 e8.rev (fun _ _ _ f g =>
    routes (((((f.rev.ls e1).ls e0).rs e4.rev).rt e3.rev).rt e11)
      (((((g.ls e4.rev).l e10.rev).l e2).ls e1).ls e0)
      (mkj p48 (mj (mpair (mpair p1 p27) p55) p59))
      (mj (mpair (mpair (mpair p50 p19) ms) ms) mi) (mj p36 (mj p2 (mj p12 (mj p53 p23))))))
  (Cut.right
  (splice e5 e10 (fun _ _ _ f g =>
    routes (((((f.ls e4).l e8).ls e1).ls e0).rt e11)
      (((((g.ls e4).l e3).l e2).ls e1).ls e0)
      (mkj p58 (mj (mpair (mpair p27 p1) p3) p59))
      (mkj (ml (ml (ml p7))) (mj p36 (mj p2 (mj p12 p23)))) (mj p36 (mj p2 (mj p12 (mj p12 p23))))))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((g.l e10).ls e4).l e8).ls e1).ls e0)
      (((((f.ls e4).l e3).l e2).ls e1).ls e0)
      (mkj p58 (mj (mpair p27 p51) p59))
      (mj p36 (mj p2 (mj p110 (mj (ml (mpair ms ms)) mi)))) (mj p36 (mj p2 (mj p12 (mj p12 p23)))))))))

end

set_option maxHeartbeats 4000000 in
theorem ex5_01342 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w1,w3,w4,w2] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e5.rev.j e4.rev).j e3.rev).j e2.rev).j e1.rev).j e6.rev)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0 + (a7 + (a8 + (a9 + (a10 + a11))))) (a5 + (a4 + (a3 + (a2 + (a1 + a6)))))
      p104
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p0) p7) p17) p7) p3) p7) ms) p3) (mj p61 p8))
      (mkj p12 (mm (mkj p0 (mkj p1 p18)) mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p0) p1) p17) p1) p3) p1) ms) mi))
  have E1 : a1.card = a7.card := by
    exact match_size bound hs hl hr a1 a7
      (((((e0.j e7).j e2).j e3).j e4).j e5)
      (((((e6.j e1).j e8).j e9).j e10).j e11)
      (a6 + (a1 + (a8 + (a9 + (a10 + a11))))) (a0 + (a7 + (a2 + (a3 + (a4 + a5)))))
      p32
      (mkj (ml (mpair p1 (mpair p17 p4))) (mj (mpair (mpair (mpair (mpair (mpair p112 p17) p1) p3) p1) ms) mi))
      p29
      (mkj p110 (mj (mpair (mpair (mpair (mpair (mpair (mpair p91 p1) p17) p1) p3) p1) ms) mi))
  have E2 : (a2 + (a3 + a5)).card = (a8 + (a10 + a11)).card := by
    exact match_size bound hs hl hr (a2 + (a3 + a5)) (a8 + (a10 + a11))
      (((((e0.j e1).j e8).j e4).j e10).j e11)
      (((((e5.rev.j e9.rev).j e3.rev).j e2.rev).j e7.rev).j e6.rev)
      (a5 + (a9 + (a3 + (a2 + (a7 + a6))))) (a0 + (a1 + (a8 + (a4 + (a10 + a11)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p76 p41) p17) (ml p7)) p3) p80) ms) p11) (mj p19 (mj p55 (mj p4 (mm mi ms)))))
      (mkj (ml (mpair p1 (mpair p1 (mpair (mr p17) (mpair p7 p11))))) (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p12 (mkj p0 (mkj p12 (mkj p0 (mkj p4 mi))))))))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml p13) p0) p7) (ml p7)) p19) p0) p4) ms) mi)
      (mkj (ml (ml (mr (mr (mpair mi ms))))) (mkj p12 (mkj p6 (mkj p12 (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p6 (mkj p1 ms))))))))))
  have E3 : a4.card = a9.card := by
    exact match_size bound hs hl hr a4 a9
      (((((e0.j e1).j e2).j e3).j e9).j e5)
      (((((e6.j e7).j e8).j e4).j e10).j e11)
      (a6 + (a7 + (a8 + (a4 + (a10 + a11))))) (a0 + (a1 + (a2 + (a3 + (a9 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p12) p0) p80) ms) p4) (mj p0 p98))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) p6) p17) (ml p80)) p3) p7) ms) p3) (mj p1 (mj p1 p74)))
      p46
      (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair p13 p1) p17)) ms) p3) p6) ms) ms) mi)
  refine family4 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e6
    (M1 := Arc J [w0] [w1]) E1 e1 e7
    (M2 := fun r => r = (a2+(a3+a5)) ∨ r = (a8+(a10+a11))) E2 (.inl rfl) (.inr rfl)
    (M3 := Arc J [w3] [w4]) E3 e4 e9
    (mj p12 (mj p1 p74)) (mj p12 p74) ?_ ?_ ?_ ?_
  · intro r1 r2 r3 f1 f2 f3
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e0 e6 (fun _ _ _ f g =>
          routes (((((f.rs f1).rs e2).rs e3).rs f3).rs e5)
            (((((g.rev.ls f1.rev).ls e2.rev).ls e3.rev).ls f3.rev).ls e5.rev)
            mi
            (mj (mpair (mpair (mpair (mpair (mpair (mpair p77 p6) p12) p6) p12) ms) mi) mi) (mj (ml (ml (mpair p55 (ml p61)))) (mj (ml (mpair ms (ml p20))) (mj (ml (mpair p3 p52)) p40))))
    exact splice e0 e6 (fun _ _ _ f g =>
        routes (((((f.rs f1).rs e8).rs f3).rs e10).rs e11)
          (((((g.rs f1).rs e8).rs f3).rs e10).rs e11)
          mi
          (mj (mpair (mpair (mpair (mpair (mpair (mpair p77 p6) p110) ms) p4) p0) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair p77 p6) p110) ms) p4) p0) mi) mi))
  · intro r0 r2 r3 f0 f2 f3
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e1 e7 (fun _ _ _ f g =>
          routes (((((g.ls f0).rs e2).rs e3).rs f3).rs e5)
            (((((f.ls f0).rs e2).rs e3).rs f3).rs e5)
            p23
            (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p12) p6) p12) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p12) p6) p12) ms) mi) mi))
    exact splice e1 e7 (fun _ _ _ f g =>
        routes (((((g.ls f0).rs e8).rs f3).rs e10).rs e11)
          (((((f.ls f0).rs e8).rs f3).rs e10).rs e11)
          p23
          (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p110) ms) p4) p0) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p67 p12) p6) p110) ms) p4) p0) mi) mi))
  · intro r0 r1 r3 f0 f1 f3
    rw [hI]
    exact bundle5_01342_2_ f0 f1 e2 e3 f3 e5 e8 e10 e11
  · intro r0 r1 r2 f0 f1 f2
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e4 e9 (fun _ _ _ f g =>
          routes (((((g.ls e3).ls e2).ls f1).ls f0).rs e5)
            (((((f.ls e3).ls e2).ls f1).ls f0).rs e5)
            p23
            (mj (mpair (mpair p36 (mpair p2 (mpair p38 (mpair p38 ms)))) mi) mi) (mj (mpair (mpair p36 (mpair p2 (mpair p38 (mpair p38 ms)))) mi) mi))
    exact splice e4 e9 (fun _ _ _ f g =>
        routes (((((g.ls e8).ls f1).ls f0).rs e10).rs e11)
          (((((f.ls e8).ls f1).ls f0).rs e10).rs e11)
          p23
          (mj (mpair (mpair (mpair (mpair p36 (mpair p2 (mpair p93 ms))) p4) p0) mi) mi) (mj (mpair (mpair (mpair (mpair p36 (mpair p2 (mpair p93 ms))) p4) p0) mi) mi))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w1] a7)
variable (e8 : Arc J [w1] [w4] a8)
variable (e9 : Arc J [w4] [w3] a9)
variable (e10 : Arc J [w3] [w2] a10)
variable (e11 : Arc J [w2] [] a11)

include e0 e1 e2 e3 e4 e5 e8 e11 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_01432_2_ :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a1+a3+a4) (a2+a5) (a8+a11) (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a1+a3+a4) :=
  Cut.left
  (Cut.right
  (splice e2 e8 (fun _ _ _ f g =>
    routes (((((g.ls e1).ls e0).rs e3).rs e4).rt e5)
      (((((f.ls e1).ls e0).rs e4.rev).rs e3.rev).rt e11)
      (mkj p54 (mj (mpair p4 p0) mi))
      p88 (mj (mpair (mpair (mpair (mpair (mpair (ml p36) p67) p52) ms) p4) ms) mi)))
  (splice e2 e11.rev (fun _ _ _ f g =>
    routes (((((g.rev.ls e3.rev).ls e4.rev).l e8).ls e1).ls e0)
      (((((f.ls e1).ls e0).rs e3).rs e4).rt e5)
      (mkj p54 (mj p51 mi))
      (mj (ml p36) (mj p36 (mj (ml p52) p40))) p88)))
  (Cut.right
  (splice e5 e8.rev (fun _ _ _ f g =>
    routes (((((f.rev.ls e1).ls e0).rs e4.rev).rs e3.rev).rt e11)
      (((((g.ls e4).ls e3).l e2).ls e1).ls e0)
      (mkj p54 (mj p62 ms))
      (mj (mpair (mpair (mpair (mpair (mpair (ml p36) p67) p52) ms) p4) ms) mi) (mj (ml p36) (mj p36 (mj p5 (mj p2 p23))))))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((g.ls e3.rev).ls e4.rev).l e8).ls e1).ls e0)
      (((((f.ls e4).ls e3).l e2).ls e1).ls e0)
      (mkj p54 (mj p51 ms))
      (mj (ml p36) (mj p36 (mj (ml p52) p40))) (mj (ml p36) (mj p36 (mj p5 (mj p2 p23)))))))

end

set_option maxHeartbeats 4000000 in
theorem ex5_01432 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w1,w4,w3,w2] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e5.rev.j e4.rev).j e3.rev).j e2.rev).j e1.rev).j e6.rev)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0 + (a7 + (a8 + (a9 + (a10 + a11))))) (a5 + (a4 + (a3 + (a2 + (a1 + a6)))))
      p104
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p0) p7) p55) p7) p3) p7) ms) p3) (mj p61 p8))
      (mkj p12 (mm (mkj p0 (mkj p1 p18)) mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p0) p1) p55) p1) p3) p1) ms) mi))
  have E1 : a1.card = a7.card := by
    exact match_size bound hs hl hr a1 a7
      (((((e0.j e7).j e2).j e3).j e4).j e5)
      (((((e6.j e1).j e8).j e9).j e10).j e11)
      (a6 + (a1 + (a8 + (a9 + (a10 + a11))))) (a0 + (a7 + (a2 + (a3 + (a4 + a5)))))
      p32
      (mkj (ml (mpair p1 (mpair p17 p4))) (mj (mpair (mpair (mpair (mpair (mpair p112 p55) p1) p3) p1) ms) mi))
      p29
      (mkj p110 (mj (mpair (mpair (mpair (mpair (mpair (mpair p91 p1) p55) p1) p3) p1) ms) mi))
  have E2 : (a2 + a5).card = (a8 + a11).card := by
    exact match_size bound hs hl hr (a2 + a5) (a8 + a11)
      (((((e0.j e1).j e8).j e4.rev).j e3.rev).j e11)
      (((((e5.rev.j e9).j e10).j e2.rev).j e7.rev).j e6.rev)
      (a5 + (a9 + (a10 + (a2 + (a7 + a6))))) (a0 + (a1 + (a8 + (a4 + (a3 + a11)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p76 p41) p55) (ml p7)) p3) p110) ms) (mr p11)) (mj p4 (mj (mr p17) (mj p55 (mm mi ms)))))
      (mkj (ml (mpair p1 (mpair p1 (mpair (mr p17) (mpair p7 (mpair p6 (mr p11))))))) (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p12 (mkj p0 (mkj p19 (mkj p0 (mkj p4 mi))))))))))
      (mkj (ml (ml (mr (mr (mpair mi p3))))) (mkj p3 (mj (mpair (mpair (mpair (mpair (mpair (ml p13) ms) p55) p4) p3) mi) mi)))
      (mkj (ml (ml (mr (mr (mpair mi p3))))) (mkj p12 (mkj p6 (mkj p12 (mkj p6 (mkj p0 (mkj p6 (mj (mpair (mpair (mpair ms p3) p1) ms) mi))))))))
  have E3 : a3.card = a10.card := by
    exact match_size bound hs hl hr a3 a10
      (((((e0.j e1).j e2).j e10.rev).j e4).j e5)
      (((((e6.j e7).j e8).j e9).j e3.rev).j e11)
      (a6 + (a7 + (a8 + (a9 + (a3 + a11))))) (a0 + (a1 + (a2 + (a10 + (a4 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 (ml (mr (mr (mr p17))))) p0) p110) ms) p4) (mj p0 (mj p0 p98)))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) p6) p55) p6) p3) (ml p41)) ms) p3) (mj p1 p74))
      p45
      (mj (mpair (mpair (mpair (ml (mpair (mpair (mpair (mpair p13 p1) p55) p1) p3)) ms) ms) ms) mi)
  have E4 : a4.card = a9.card := by
    exact match_size bound hs hl hr a4 a9
      (((((e0.j e1).j e2).j e3).j e9.rev).j e5)
      (((((e6.j e7).j e8).j e4.rev).j e10).j e11)
      (a6 + (a7 + (a8 + (a4 + (a10 + a11))))) (a0 + (a1 + (a2 + (a3 + (a9 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p12) p0) p80) ms) p4) (mj p0 p98))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p0) p6) p55) (ml p80)) p3) p7) ms) p3) (mj p1 (mj p1 p74)))
      p46
      (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair p13 p1) p55)) ms) p3) p6) ms) ms) mi)
  refine family5 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e6
    (M1 := Arc J [w0] [w1]) E1 e1 e7
    (M2 := fun r => r = (a2+a5) ∨ r = (a8+a11)) E2 (.inl rfl) (.inr rfl)
    (M3 := Arc J [w2] [w3]) E3 e3 e10.rev
    (M4 := Arc J [w3] [w4]) E4 e4 e9.rev
    (mj p5 (mj p12 (mj p12 (mj p4 ms)))) (mj p5 (mj p12 (mj p12 (mj ms ms)))) ?_ ?_ ?_ ?_ ?_
  · intro r1 r2 r3 r4 f1 f2 f3 f4
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e0 e6 (fun _ _ _ f g =>
          routes (((((f.rs f1).rs e2).rs f3).rs f4).rs e5)
            (((((g.rev.ls f1.rev).ls e2.rev).ls f3.rev).ls f4.rev).ls e5.rev)
            mi
            (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml p5)) p9) p5) p110) p5) p4) p12) ms) mi) mi) (mj (ml (ml (ml (mpair p3 (ml p61))))) (mj (ml (mpair ms (ml (ml p20)))) p97)))
    exact splice e0 e6 (fun _ _ _ f g =>
        routes (((((f.rs f1).rs e8).rs f4.rev).rs f3.rev).rs e11)
          (((((g.rs f1).rs e8).rs f4.rev).rs f3.rev).rs e11)
          mi
          (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml p5)) p9) p5) p110) (ml p52)) ms) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml p5)) p9) p5) p110) (ml p52)) ms) p53) ms) mi) mi))
  · intro r0 r2 r3 r4 f0 f2 f3 f4
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e1 e7 (fun _ _ _ f g =>
          routes (((((g.ls f0).rs e2).rs f3).rs f4).rs e5)
            (((((f.ls f0).rs e2).rs f3).rs f4).rs e5)
            p23
            (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml p36) ms) p5) p110) p5) p4) p12) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml p36) ms) p5) p110) p5) p4) p12) ms) mi) mi))
    exact splice e1 e7 (fun _ _ _ f g =>
        routes (((((g.ls f0).rs e8).rs f4.rev).rs f3.rev).rs e11)
          (((((f.ls f0).rs e8).rs f4.rev).rs f3.rev).rs e11)
          p23
          (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml p36) ms) p5) p110) (ml p52)) ms) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml p36) ms) p5) p110) (ml p52)) ms) p53) ms) mi) mi))
  · intro r0 r1 r3 r4 f0 f1 f3 f4
    rw [hI]
    exact bundle5_01432_2_ f0 f1 e2 f3 f4 e5 e8 e11
  · intro r0 r1 r2 r4 f0 f1 f2 f4
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e3 e10.rev (fun _ _ _ f g =>
          routes (((((g.ls e2).ls f1).ls f0).rs f4).rs e5)
            (((((f.ls e2).ls f1).ls f0).rs f4).rs e5)
            p23
            (mkj p52 p94) (mkj p52 p94))
    exact splice e3 e10.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls f4.rev).ls e8).ls f1).ls f0).rs e11)
          (((((f.rev.ls f4.rev).ls e8).ls f1).ls f0).rs e11)
          p23
          (mkj p52 (mj (mpair (ml p36) (mpair p36 (mpair (ml (ml (mpair ms p3))) (mpair (ml (mpair ms ms)) ms)))) mi)) (mkj p52 (mj (mpair (ml p36) (mpair p36 (mpair (ml (ml (mpair ms p3))) (mpair (ml (mpair ms ms)) ms)))) mi)))
  · intro r0 r1 r2 r3 f0 f1 f2 f3
    rw [hI]
    rcases f2 with rfl|rfl
    · exact splice e4 e9.rev (fun _ _ _ f g =>
          routes (((((g.ls f3).ls e2).ls f1).ls f0).rs e5)
            (((((f.ls f3).ls e2).ls f1).ls f0).rs e5)
            p23
            (mkj p52 (mj (mpair (ml p36) p56) mi)) (mkj p52 (mj (mpair (ml p36) p56) mi)))
    exact splice e4 e9.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls e8).ls f1).ls f0).rs f3.rev).rs e11)
          (((((f.rev.ls e8).ls f1).ls f0).rs f3.rev).rs e11)
          p23
          (mkj p52 (mj (mpair (mpair (mpair (ml p36) (mpair p36 (mpair (ml (ml (mpair ms p3))) ms))) p4) ms) mi)) (mkj p52 (mj (mpair (mpair (mpair (ml p36) (mpair p36 (mpair (ml (ml (mpair ms p3))) ms))) p4) ms) mi)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w2] a7)
variable (e8 : Arc J [w2] [w1] a8)
variable (e9 : Arc J [w1] [w4] a9)
variable (e10 : Arc J [w4] [w3] a10)
variable (e11 : Arc J [w3] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_0_1 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a1+(a2+a4)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a3+(a6+a9)))+(a5+(a7+(a8+(a10+a11))))) :=
  Cut.right
  (splice e0 e1.rev (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.l e2.rev).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      (mkj p48 (mkj (mpair (mpair p70 (mpair p55 (mpair p48 p51))) p54) (mj (mpair (mpair (mpair (mpair mi p0) p0) mi) mi) mi)))
      (mj (mpair (mpair (mpair p21 p0) mi) ms) mi) (mkj p1 p8)))
  (Cut.right
  (splice e0 e2 (fun _ _ _ f g =>
    routes (((((f.rt e7.rev).rt e1).rt e9).rt e10).rt e11)
      (((((g.l e8).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      (mkj p58 (mkj (mpair (mpair p26 (mpair p3 (mpair p48 (mpair p108 p4)))) p48) (mj (mpair (mpair (mpair (mpair mi p6) ms) mi) mi) mi)))
      (mj (mpair (mpair (mpair (mpair ms p17) mi) mi) ms) mi) (mkj p1 p8)))
  (splice e0 e4 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e3.rev).rt e8).rt e1.rev).rt e6.rev)
      (((((g.rev.l e7.rev).l e2).l e9.rev).l e5.rev).rt e11)
      (mkj p58 (mkj (mpair (mpair p26 (mpair (mr (ml p52)) (mpair p3 (mpair p70 p4)))) (mr p20)) (mkj p25 (mkj p3 (mkj p17 (mkj p0 mi))))))
      (mkj p1 (mkj p1 p79)) (mkj p41 (mj p20 (mj p6 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_0_5 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a5+(a7+a8)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a3+(a6+a9)))+(a1+(a2+a4)))+(a10+a11)) :=
  Cut.right
  (splice e0 e5.rev (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e3.rev).rt e8).rt e1.rev).rt e6.rev)
      (((((g.rt e7).rt e2.rev).rt e9).rt e4.rev).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p70) p58) p55) p26) p58) (mkj p27 (mj (mpair (mpair (mpair mi ms) p0) mi) mi))))
      (mkj p1 (mkj p1 p79)) (mj (mpair (mpair (mpair p21 p0) mi) ms) mi)))
  (Cut.right
  (splice e0 e7.rev (fun _ _ _ f g =>
    routes (((((f.rt e1).rt e8.rev).rt e3).rt e10.rev).rt e5)
      (((((g.rev.l e6).rt e2.rev).rt e9).rt e4.rev).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p1 (mr p60)) p3) p58) p70) p3) (mkj p3 (mkj p55 (mkj p27 p106)))))
      p47 p96))
  (splice e0 e8 (fun _ _ _ f g =>
    routes (((((f.rt e1.rev).rt e7).rt e3).rt e10.rev).rt e5)
      (((((g.rev.l e6).rt e2.rev).rt e9).rt e4.rev).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p1 (mr p60)) p3) p58) p70) p3) (mkj p3 (mkj p55 (mkj p27 p106)))))
      (mj (mpair (mpair (mpair p57 mi) mi) mi) mi) p96)))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_0_10 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a10+a11) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a3+(a6+a9)))+(a1+(a2+a4)))+(a5+(a7+a8))) :=
  Cut.right
  (splice e0 e10 (fun _ _ _ f g =>
    routes (((((f.rt e4).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.l e5.rev).rt e1).rt e2).rt e3).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair (mpair p70 p4) p26) p26) p58) p3) (mj (mpair (mpair (mpair (mpair mi p4) p4) p3) ms) mi)))
      (mkj p1 (mkj p6 p83)) p100))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p62 (mr p52)) p11) p55) p25) (mj p3 (mj p11 (mj p0 p65)))))
      (mkj p1 (mkj p6 p83)) (mj p61 p8)))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_3_1 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a1+(a2+a4)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a6+a9))+(a5+(a7+(a8+(a10+a11))))) :=
  Cut.right
  (splice e3 e1.rev (fun _ _ _ f g =>
    routes (((((g.l e8).l e7).l e0).rt e10.rev).rt e5)
      (((((f.rev.l e6).rt e2.rev).rt e9).rt e4.rev).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair (mpair p26 p1) p17) p25) p3) (mr (mr p11))) (mkj p17 (mkj p11 (mj p0 p59)))))
      (mj (mpair (mpair p1 (mpair p6 p14)) mi) mi) p96))
  (Cut.right
  (splice e3 e2.rev (fun _ _ _ f g =>
    routes (((((f.l e7).l e0).rt e9).rt e10).rt e11)
      (((((g.rev.l e4.rev).l e5.rev).rt e8).rt e1.rev).rt e6.rev)
      (mkj p35 (mkj (mpair (mpair (mpair (mpair p26 p51) p108) p3) p70) (mj (mpair (mpair (mpair p54 (mpair p17 mi)) mi) mi) mi)))
      (mj (mpair p82 ms) mi) (mkj p1 (mkj p1 (mkj p1 p28)))))
  (splice e3 e4.rev (fun _ _ _ f g =>
    routes (((((g.l e9).l e8).l e7).l e0).rt e11)
      (((((f.rev.l e10).l e5.rev).rt e2.rev).rt e1.rev).rt e6.rev)
      (mkj p35 (mkj (mpair (mpair (mpair (mpair p26 (mpair (mr (ml p41)) p1)) p3) p3) p70) (mkj p11 (mj p54 (mj p17 p65)))))
      (mkj p41 (mj p1 (mj p6 p69))) (mkj p1 (mkj p1 (mkj p1 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_3_5 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a5+(a7+a8)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a6+a9))+(a1+(a2+a4)))+(a10+a11)) :=
  Cut.right
  (splice e3 e5.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e10).l e9).l e8).l e7).l e0)
      (((((f.l e2).l e1).l e6).rt e4.rev).rt e11)
      (mkj p35 (mj (mpair p58 (mpair p17 (mpair p3 (mpair p25 (mpair p17 p4))))) (mkj p3 (mkj p11 (mj p0 p59)))))
      (mj p1 (mj p6 (mj p1 p28))) (mj (mpair (mpair p1 p102) ms) mi)))
  (Cut.right
  (splice e3 e7.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e4.rev).l e5.rev).rt e2.rev).rt e1.rev).rt e6.rev)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mr p39) p1) p3) (mr (ml p52))) p70) p27) (mpair (mpair (mpair (mpair p3 (mpair p11 mi)) p3) ms) ms)) mi)
      p96 (mkj p1 (mkj p1 (mkj p1 p28)))))
  (splice e3 e8 (fun _ _ _ f g =>
    routes (((((f.l e7).l e0).rt e9).rt e10).rt e11)
      (((((g.rev.l e4.rev).l e5.rev).rt e2.rev).rt e1.rev).rt e6.rev)
      (mj (mpair (mpair (mpair (mpair (mpair (mr p39) p111) (mr (ml p52))) p70) p27) (mpair (mpair (mpair (mpair p3 (mpair p11 mi)) p3) ms) ms)) mi)
      (mj (mpair p82 ms) mi) (mkj p1 (mkj p1 (mkj p1 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_3_10 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a10+a11) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a6+a9))+(a1+(a2+a4)))+(a5+(a7+a8))) :=
  Cut.right
  (splice e3 e10 (fun _ _ _ f g =>
    routes (((((g.l e9).l e8).l e7).l e0).rt e11)
      (((((f.rev.l e4.rev).l e5.rev).rt e2.rev).rt e1.rev).rt e6.rev)
      (mj (mpair (mpair (mpair p64 (mpair p108 (mpair p72 (mpair (mr (ml p52)) p4)))) p3) (mpair (mpair (mpair (mpair p3 (mpair p11 mi)) p3) ms) ms)) mi)
      (mkj p41 (mj p1 (mj p6 p69))) (mkj p1 (mkj p1 (mkj p1 p28)))))
  (splice e3 e11.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e10).l e9).l e8).l e7).l e0)
      (((((f.rev.l e4.rev).l e5.rev).rt e2.rev).rt e1.rev).rt e6.rev)
      (mj (mpair (mpair p64 (mpair p108 (mpair p72 (mpair (mr (ml p52)) p51)))) (mpair (mpair (mpair (mpair p3 (mpair p11 mi)) p3) ms) ms)) mi)
      (mj p1 (mj p6 (mj p1 p28))) (mkj p1 (mkj p1 (mkj p1 p28)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_6_1 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a6 (a1+(a2+a4)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a3)+a9)+(a5+(a7+(a8+(a10+a11))))) :=
  Cut.right
  (splice e6 e1.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e0).rt e8.rev).rt e3).rt e10.rev).rt e5)
      (((((f.rt e7).rt e2.rev).rt e9).rt e4.rev).rt e11)
      (mkj p35 (mkj (mpair (mpair (mpair (mpair (mpair p1 p108) p17) p25) p3) (mr p11)) (mkj p17 (mkj p55 (mkj p27 p106)))))
      (mj (mpair p75 mi) mi) (mj (mpair (mpair (mpair p21 p0) mi) ms) mi)))
  (Cut.right
  (splice e6 e2.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e0).rt e8).rt e9).rt e10).rt e11)
      (((((f.rev.l e1).l e7.rev).l e3.rev).l e4.rev).l e5.rev)
      (mkj (mr p22) (mkj (mpair p26 (mpair p3 (mpair (mr p9) (mpair p70 p111)))) (mj (mpair (mpair (mpair (mpair p54 mi) p0) mi) mi) mi)))
      p96 (mj p61 (mj p20 (mj p19 p69)))))
  (splice e6 e4.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e10).l e9).l e8).l e7).l e0)
      (((((g.l e5.rev).rt e1).rt e2).rt e3).rt e11)
      (mkj (mr p22) (mkj (mpair (mpair (mpair (mpair (mpair p26 p4) p27) p3) p25) (mr p11)) (mj p54 (mj p17 (mj p17 p59)))))
      (mj p1 (mj p6 (mj p1 p28))) p100)))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_6_5 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a6 (a5+(a7+a8)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a3)+a9)+(a1+(a2+a4)))+(a10+a11)) :=
  Cut.right
  (splice e6 e5.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e10.rev).l e3).l e8.rev).l e1).l e0)
      (((((g.rt e7).rt e2.rev).rt e9).rt e4.rev).rt e11)
      (mj (mpair (mpair (mr p39) (mpair p26 (mpair p55 (mpair p64 (mpair p70 p1))))) (mpair (mpair (mpair (mpair (mpair mi ms) p6) p53) p4) ms)) mi)
      (mj p1 (mj p1 p31)) (mj (mpair (mpair (mpair p21 p0) mi) ms) mi)))
  (Cut.right
  (splice e6 e7.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e0).rt e8).rt e9).rt e10).rt e11)
      (((((f.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      (mkj p90 (mj (mpair (mpair (mpair (mpair (mpair (mr p22) p4) p3) (mr p9)) p70) p27) (mj p3 (mj p11 (mj p0 p65)))))
      p96 (mj p61 p8)))
  (splice e6 e8.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e0).rt e2).rt e3).rt e10.rev).rt e5)
      (((((f.rt e7.rev).rt e1).rt e9).rt e4.rev).rt e11)
      (mkj p90 (mkj (mpair (mpair (mpair (mpair p62 p26) (mr p9)) (mr p52)) p72) (mkj p3 (mkj p3 (mkj p27 p106)))))
      (mj (mpair p75 mi) mi) (mj (mpair (mpair (mpair (mpair ms p17) mi) mi) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_6_10 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a6 (a10+a11) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a3)+a9)+(a1+(a2+a4)))+(a5+(a7+a8))) :=
  Cut.right
  (splice e6 e10 (fun _ _ _ f g =>
    routes (((((f.rev.l e4.rev).l e9).l e8).l e7).l e0)
      (((((g.l e5.rev).rt e1).rt e2).rt e3).rt e11)
      (mkj (mr p22) (mkj (mpair (mpair (mpair (mpair (mpair p70 p4) p26) p26) p64) p3) (mj p48 (mj p17 (mj p3 p59)))))
      (mj p1 (mj p6 (mj p1 p28))) p100))
  (splice e6 e11.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e10).l e9).l e8).l e7).l e0)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      (mkj (mr p22) (mj (mpair p35 (mpair p108 (mpair p72 (mpair (mr p9) p111)))) (mj p3 (mj p11 (mj p0 p65)))))
      (mj p1 (mj p6 (mj p1 p28))) (mj p61 p8)))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_9_1 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a9 (a1+(a2+a4)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a3)+a6)+(a5+(a7+(a8+(a10+a11))))) :=
  Cut.right
  (splice e9 e1.rev (fun _ _ _ f g =>
    routes (((((g.l e8).l e7).l e0).rt e10).rt e11)
      (((((f.l e2.rev).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      (mkj p35 (mkj (mpair (mpair p70 (mpair p55 (mpair (mr p9) p111))) p27) (mj (mpair (mpair p0 (mpair p0 (mpair p0 mi))) mi) mi)))
      (mj (mpair (mpair p1 (mpair p6 p14)) ms) mi) (mkj p1 p8)))
  (Cut.right
  (splice e9 e2 (fun _ _ _ f g =>
    routes (((((g.l e8).l e7).l e0).rt e10).rt e11)
      (((((f.rev.l e3.rev).l e4.rev).l e5.rev).rt e1.rev).rt e6.rev)
      (mkj (mr p22) (mkj (mpair (mpair (mpair p26 (mpair p3 (mpair (mr p9) p1))) p3) p27) (mj (mpair (mpair p0 (mpair p0 (mpair p0 mi))) mi) mi)))
      (mj (mpair (mpair p1 (mpair p6 p14)) ms) mi) (mkj p1 (mkj p1 p89))))
  (splice e9 e4 (fun _ _ _ f g =>
    routes (((((f.l e8).l e7).l e0).rt e10).rt e11)
      (((((g.rev.l e5.rev).rt e3.rev).rt e2.rev).rt e1.rev).rt e6.rev)
      (mkj (mr p22) (mkj (mpair (mpair (mpair (mpair (mpair p26 p4) p64) p3) p3) p27) (mj (mpair (mpair p0 (mpair p0 (mpair p0 mi))) mi) mi)))
      (mj (mpair (mpair p1 (mpair p6 p14)) ms) mi) (mkj p1 (mkj p1 p103)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_9_5 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a9 (a5+(a7+a8)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a3)+a6)+(a1+(a2+a4)))+(a10+a11)) :=
  Cut.right
  (splice e9 e5.rev (fun _ _ _ f g =>
    routes (((((f.l e8).l e7).l e0).rt e10).rt e11)
      (((((g.rt e4.rev).rt e3.rev).rt e2.rev).rt e1.rev).rt e6.rev)
      (mj (mpair (mpair (mpair (mpair (mr p39) (mpair p17 p111)) p17) p3) (mpair (mpair (mpair (mpair (mpair mi p55) p53) p3) ms) ms)) mi)
      (mj (mpair (mpair p1 (mpair p6 p14)) ms) mi) (mkj p1 (mkj p1 p79))))
  (Cut.right
  (splice e9 e7.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e8.rev).rt e3).rt e10.rev).rt e5)
      (((((g.l e2).l e1).l e6).rt e4.rev).rt e11)
      (mkj p90 (mj (mpair (mpair (mpair (mpair (mpair (mr p22) p1) p3) p58) p70) p3) (mkj p3 (mkj p11 (mj p0 p59)))))
      (mj (mpair p75 mi) mi) (mj (mpair (mpair p1 p102) ms) mi)))
  (splice e9 e8.rev (fun _ _ _ f g =>
    routes (((((g.l e2.rev).l e7).l e0).rt e10).rt e11)
      (((((f.rev.l e3.rev).l e4.rev).l e5.rev).rt e1.rev).rt e6.rev)
      (mj (mpair (mpair (mpair (mpair (mr (ml p39)) (mpair p3 (mpair p73 p4))) p70) p27) (mpair (mpair (mpair p3 (mpair p55 (mpair p25 mi))) ms) ms)) mi)
      (mj (mpair (mpair p1 (mpair p6 p14)) ms) mi) (mkj p1 (mkj p1 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02143_9_10 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a9 (a10+a11) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a3)+a6)+(a1+(a2+a4)))+(a5+(a7+a8))) :=
  Cut.right
  (splice e9 e10.rev (fun _ _ _ f g =>
    routes (((((f.l e8).l e7).l e0).rt e4.rev).rt e11)
      (((((g.rev.l e5.rev).rt e3.rev).rt e2.rev).rt e1.rev).rt e6.rev)
      (mj (mpair (mpair (mpair (mpair (mr p39) (mpair p108 (mpair p72 p1))) (mr (ml p20))) p3) (mpair (mpair (mpair (mpair (mpair p3 mi) p53) p3) ms) ms)) mi)
      (mj (mpair (mpair p1 (mpair p6 p14)) ms) mi) (mkj p1 (mkj p1 p103))))
  (splice e9 e11.rev (fun _ _ _ f g =>
    routes (((((f.l e8).l e7).l e0).rt e10.rev).rt e5)
      (((((g.rev.l e4).l e3).l e2).l e1).l e6)
      (mkj (mr p22) (mj (mpair (mpair (mpair p35 (mpair p108 (mpair p72 p1))) p3) p3) (mj p27 (mj p17 (mj p17 p59)))))
      (mj (mpair (mpair p1 (mpair p6 p14)) mi) mi) (mj p1 (mj p1 p31))))

end

set_option maxHeartbeats 2000000 in
theorem ex5_02143 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w2,w1,w4,w3] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc out
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e6.j e1).j e2).j e3).j e4).j e5)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0+a7+a8+a9+a10+a11) (a6+a1+a2+a3+a4+a5)
      p16
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p17) p7) p0) p7) p3) p7) ms) p3) p47)
      p24
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p17) p1) p0) p1) p3) p1) ms) mi))
  have N : a0 ≠ 0 := by
    intro h0
    have h6 : a6 = 0 := Multiset.card_eq_zero.mp (E.symm.trans (by rw [h0, Multiset.card_zero]))
    apply common_start bound hn hp hq
      ((((e1.j e2).j e3).j e4).j e5)
      ((((e7.j e8).j e9).j e10).j e11) _ _
      (out w0 (by rw [hi]; simp))
    · rw [h0, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
    · rw [h6, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
  have na : (a0 + (a3 + (a6 + a9))) ≠ 0 := by
    intro he
    have hh := congrArg Multiset.card he
    simp only [Multiset.card_add, Multiset.card_zero] at hh
    exact N (Multiset.card_eq_zero.mp (by omega))
  have nb : (a1 + (a2 + (a4 + (a5 + (a7 + (a8 + (a10 + a11))))))) ≠ 0 := by
    intro he
    have hh := congrArg Multiset.card he
    simp only [Multiset.card_add, Multiset.card_zero] at hh
    have z5 : a5 = 0 := Multiset.card_eq_zero.mp (by omega)
    have z11 : a11 = 0 := Multiset.card_eq_zero.mp (by omega)
    -- The two paths now end at w4 and w3. Append the opposite interior.
    have z9 : a9 = 0 := by
      have hl := score bound hn (((((e0.j e1).j e2).j e3).j e4).j e9.trim.rev)
        (a6+a7+a8+a10+a11) (by
          rw [hi, z5]
          simp only [list_step, Multiset.coe_nil, add_zero]
          ac_rfl)
      rw [hi, z5] at hp
      simp only [list_step, Multiset.coe_nil, add_zero, Multiset.card_add] at hp hl
      exact Multiset.card_eq_zero.mp (by omega)
    have z3 : a3 = 0 := by
      have hl := score bound hn (((((e6.j e7).j e8).j e9).j e10).j e3.trim.rev)
        (a0+a1+a2+a4+a5) (by
          rw [hi, z11]
          simp only [list_step, Multiset.coe_nil, add_zero]
          ac_rfl)
      rw [hi, z11] at hq
      simp only [list_step, Multiset.coe_nil, add_zero, Multiset.card_add] at hq hl
      exact Multiset.card_eq_zero.mp (by omega)
    have M : a6 ≠ 0 := by
      intro h6
      exact N (Multiset.card_eq_zero.mp (E.trans (by rw [h6, Multiset.card_zero])))
    have nd : (a0 + a6 + I.val).Nodup := partND hn (a3+a9+(a1 + (a2 + (a4 + (a5 + (a7 + (a8 + (a10 + a11)))))))) (by ac_rfl)
    have sep : Apart J a0 a6 (I.val + (a3+a9+(a1 + (a2 + (a4 + (a5 + (a7 + (a8 + (a10 + a11))))))))) := by
      refine Cut.run (T := I.val) ?_ bound hp hq (by ac_rfl)
      rw [hI]
      exact splice e0 e6 (fun _ _ _ f g =>
          routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
            (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
            (mkj p0 (mkj (mpair (mr (mr (mr p17))) (mpair (mr (mr p17)) (mpair p54 (mpair (mr p17) (mpair p17 p4))))) (mj (mpair (mpair (mpair (mpair mi p0) p0) mi) mi) mi)))
            (mj (mpair (mpair (mpair p21 p0) mi) ms) mi) (mj p61 p8))
    rw [z3, z9, he, add_zero, add_zero, add_zero] at sep
    exact (sep nd).cut hc nd N M
  have nd : ((a0 + (a3 + (a6 + a9))) + (a1 + (a2 + (a4 + (a5 + (a7 + (a8 + (a10 + a11))))))) + I.val).Nodup := reorder hn (by ac_rfl)
  suffices h : Apart J (a0 + (a3 + (a6 + a9))) (a1 + (a2 + (a4 + (a5 + (a7 + (a8 + (a10 + a11))))))) I.val from (h nd).cut hc nd na nb
  refine Cut.run (T := I.val) ?_ bound hp hq (by ac_rfl)
  rw [hI]
  exact Cut.left
    (Cut.triple
    (cut5_02143_0_1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_02143_0_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_02143_0_10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)))
    (Cut.left
    (Cut.triple
    (cut5_02143_3_1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_02143_3_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_02143_3_10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)))
    (Cut.left
    (Cut.triple
    (cut5_02143_6_1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_02143_6_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_02143_6_10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)))
    (Cut.triple
    (cut5_02143_9_1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_02143_9_5 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_02143_9_10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)))))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w2] a7)
variable (e8 : Arc J [w2] [w3] a8)
variable (e9 : Arc J [w3] [w1] a9)
variable (e10 : Arc J [w1] [w4] a10)
variable (e11 : Arc J [w4] [] a11)

include e0 e1 e2 e3 e4 e5 e7 e9 e10 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_02314_1_ :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a3+a5) (a1+(a2+a4)) (a7+(a9+a10)) (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a3+a5) :=
  Cut.left
  (Cut.right
  (splice e1 e7 (fun _ _ _ f g =>
    routes (((((g.ls e0).rt e2).rs e3).rt e4).rs e5)
      (((((f.ls e0).rs e3).rt e9).rt e10).rs e5)
      (mkj p54 (mj (mpair (mpair p4 p54) p0) (mkj p3 mi)))
      (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p2 ms) p1) p1) ms) mi) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p2 ms) p6) ms) p0) mi) mi))))
  (Cut.right
  (splice e1 e9 (fun _ _ _ f g =>
    routes (((((g.ls e3).l e7).ls e0).rt e10).rs e5)
      (((((f.ls e0).rt e2).rs e3).rt e4).rs e5)
      (mj (mpair (mpair (mpair p27 p4) p3) (mpair (mpair mi p0) ms)) mi)
      (mkj p4 (mj (mpair (mpair p2 (mpair p110 (mpair (ml p57) ms))) mi) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p2 ms) p1) p1) ms) mi) mi))))
  (splice e1 e10.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e9).ls e3).l e7).ls e0).rs e5)
      (((((f.ls e0).rt e2).rs e3).rt e4).rs e5)
      (mj (mpair (mpair p27 p51) (mpair (mpair mi p0) ms)) mi)
      (mkj p4 (mj (mpair p2 (mpair p110 (mpair (ml p57) p14))) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p2 ms) p1) p1) ms) mi) mi))))))
  (Cut.left
  (Cut.right
  (splice e2 e7 (fun _ _ _ f g =>
    routes (((((g.ls e0).rs e3).rt e9).rt e10).rs e5)
      (((((f.l e1).ls e0).rs e3).rt e4).rs e5)
      (mkj p48 (mj (mpair (mpair p4 p17) p3) p106))
      (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p2 ms) p6) ms) p0) mi) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair p2 (mpair p12 ms)) p1) ms) mi) mi))))
  (Cut.right
  (splice e2 e9.rev (fun _ _ _ f g =>
    routes (((((f.rev.ls e3).l e7).ls e0).rt e10).rs e5)
      (((((g.l e1).ls e0).rs e3).rt e4).rs e5)
      (mj (mpair (mpair (mpair p27 p1) p3) (mpair (mpair p27 mi) ms)) mi)
      (mkj p4 (mj (mpair (mpair p2 (mpair p110 (mpair (ml p57) ms))) mi) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair p2 (mpair p12 ms)) p1) ms) mi) mi))))
  (splice e2 e10 (fun _ _ _ f g =>
    routes (((((f.l e9).ls e3).l e7).ls e0).rs e5)
      (((((g.l e1).ls e0).rs e3).rt e4).rs e5)
      (mj (mpair (mpair p27 p111) (mpair (mpair p27 mi) ms)) mi)
      (mkj p4 (mj (mpair p2 (mpair p110 (mpair (ml p57) p14))) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair p2 (mpair p12 ms)) p1) ms) mi) mi))))))
  (Cut.right
  (splice e4 e7.rev (fun _ _ _ f g =>
    routes (((((f.rev.ls e0).rs e3.rev).rt e2.rev).rt e10).rs e5)
      (((((g.ls e3.rev).l e9.rev).l e1).ls e0).rs e5)
      (mkj p48 (mj (mpair (mpair p1 p27) p55) p59))
      (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p2 ms) p7) ms) p0) mi) mi)) (mkj p4 (mkj (ml (ml p61)) (mj p2 (mj p12 (mj p53 p23)))))))
  (Cut.right
  (splice e4 e9 (fun _ _ _ f g =>
    routes (((((f.ls e3).l e7).ls e0).rt e10).rs e5)
      (((((g.ls e3).l e2).l e1).ls e0).rs e5)
      (mkj p58 (mj (mpair (mpair p27 p1) p3) p59))
      (mkj p4 (mj (mpair (mpair p2 (mpair p110 (mpair (ml p57) ms))) mi) mi)) (mkj p4 (mj (mpair p2 (mpair p12 (mpair p12 (mpair (ml p21) ms)))) mi))))
  (splice e4 e10 (fun _ _ _ f g =>
    routes (((((g.l e9).ls e3).l e7).ls e0).rs e5)
      (((((f.ls e3).l e2).l e1).ls e0).rs e5)
      (mkj p58 (mj (mpair p27 p51) p59))
      (mkj p4 (mj (mpair p2 (mpair p110 (mpair (ml p57) p14))) mi)) (mkj p4 (mj (mpair p2 (mpair p12 (mpair p12 (mpair (ml p21) ms)))) mi)))))))

end

set_option maxHeartbeats 4000000 in
theorem ex5_02314 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w2,w3,w1,w4] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e5.rev.j e4.rev).j e3.rev).j e2.rev).j e1.rev).j e6.rev)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0 + (a7 + (a8 + (a9 + (a10 + a11))))) (a5 + (a4 + (a3 + (a2 + (a1 + a6)))))
      p104
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p17) p7) p17) p7) p0) p7) ms) p3) (mj p61 p8))
      (mkj p12 (mm (mkj p0 (mkj p1 p18)) mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p17) p1) p17) p1) p0) p1) ms) mi))
  have E1 : (a1 + (a2 + a4)).card = (a7 + (a9 + a10)).card := by
    exact match_size bound hs hl hr (a1 + (a2 + a4)) (a7 + (a9 + a10))
      (((((e0.j e7).j e3).j e9).j e10).j e5)
      (((((e6.j e1).j e2).j e8).j e4).j e11)
      (a6 + (a1 + (a2 + (a8 + (a4 + a11))))) (a0 + (a7 + (a3 + (a9 + (a10 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p17) (ml p7)) p17) p41) p0) p41) ms) p20) (mj p0 (mj p1 (mj p1 (mj p0 mi)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p6 p0) p110) p0) p110) p0) p7) p0) (ml p7)) ms) p11) (mj p1 (mj p0 (mj p1 p59))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair p1 p0)) p0) p7) (ml p7)) p7) p0) p6) ms) ms) p55) mi)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair p1 p0)) p0) p6) p0) p6) p110) p6) ms) ms) p55) mi)
  have E2 : a3.card = a8.card := by
    exact match_size bound hs hl hr a3 a8
      (((((e0.j e1).j e2).j e8).j e4).j e5)
      (((((e6.j e7).j e3).j e9).j e10).j e11)
      (a6 + (a7 + (a3 + (a9 + (a10 + a11))))) (a0 + (a1 + (a2 + (a8 + (a4 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p41) p0) p110) ms) p4) p98)
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 (mpair (mr p17) p4))))) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p17) p1) p17) p1) p0) p1) ms) mi))
      p45
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair (mpair p1 p0) p1) p17)) ms) p17) p6) p0) p6) ms) ms) mi)
  have E3 : a5.card = a11.card := by
    exact match_size bound hs hl hr a5 a11
      (((((e0.j e1).j e2).j e3).j e4).j e11)
      (((((e5.rev.j e10.rev).j e9.rev).j e8.rev).j e7.rev).j e6.rev)
      (a5 + (a10 + (a9 + (a8 + (a7 + a6))))) (a0 + (a1 + (a2 + (a3 + (a4 + a11)))))
      p105
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 (mpair p1 (mpair p1 (mr (mr p11)))))))) (mkj p6 (mkj p0 (mkj p6 (mkj p17 (mkj p6 (mkj p17 (mkj p6 (mkj p0 (mkj p4 mi))))))))))
      p109
      (mkj (ml (ml (mr p11))) (mkj p12 (mkj p6 (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair ms p11) p19) p0) p4) p3) mi) mi)))))
  refine family4 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e6
    (M1 := fun r => r = (a1+(a2+a4)) ∨ r = (a7+(a9+a10))) E1 (.inl rfl) (.inr rfl)
    (M2 := Arc J [w2] [w3]) E2 e3 e8
    (M3 := Arc J [w4] []) E3 e5 e11
    (mj p12 (mj p12 (mj p12 p28))) (mj p12 (mj p12 (mj p4 p69))) ?_ ?_ ?_ ?_
  · intro r1 r2 r3 f1 f2 f3
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e0 e6 (fun _ _ _ f g =>
          routes (((((f.rs e1).rs e2).rs f2).rs e4).rs f3)
            (((((g.rev.ls e1.rev).ls e2.rev).ls f2.rev).ls e4.rev).ls f3.rev)
            mi
            (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p12) p6) p12) p6) p12) ms) p1) ms) mi)) (mj (ml (mpair ms (ml p61))) (mj (ml (ml (mpair p55 p20))) (mj (ml (mpair ms p19)) (mj (ml p51) p23)))))
    exact splice e0 e6 (fun _ _ _ f g =>
        routes (((((f.rs e7).rs f2).rs e9).rs e10).rs f3)
          (((((g.rev.ls e7.rev).ls f2.rev).ls e9.rev).ls e10.rev).ls f3.rev)
          mi
          (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p12) p6) p110) ms) p6) p0) p1) ms) mi)) (mj (ml (mpair ms (ml p61))) (mj (ml (ml (mpair p55 p6))) (mj (ml (ml (mpair p3 p19))) p40))))
  · intro r0 r2 r3 f0 f2 f3
    rw [hI]
    exact bundle5_02314_1_ f0 e1 e2 f2 e4 f3 e7 e9 e10
  · intro r0 r1 r3 f0 f1 f3
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e3 e8 (fun _ _ _ f g =>
          routes (((((g.ls e2).ls e1).ls f0).rs e4).rs f3)
            (((((f.ls e2).ls e1).ls f0).rs e4).rs f3)
            p23
            (mkj p4 (mj (mpair (mpair (mpair p2 (mpair p38 (mpair p38 ms))) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair p2 (mpair p38 (mpair p38 ms))) p1) ms) mi)))
    exact splice e3 e8 (fun _ _ _ f g =>
        routes (((((g.ls e7).ls f0).rs e9).rs e10).rs f3)
          (((((f.ls e7).ls f0).rs e9).rs e10).rs f3)
          p23
          (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p2 (mpair p93 ms)) p6) p0) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p2 (mpair p93 ms)) p6) p0) p1) ms) mi)))
  · intro r0 r1 r2 f0 f1 f2
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e5 e11 (fun _ _ _ f g =>
          routes (((((g.ls e4).ls f2).ls e2).ls e1).ls f0)
            (((((f.ls e4).ls f2).ls e2).ls e1).ls f0)
            p23
            (mj p36 (mj (ml p38) (mj (ml p38) (mj p43 p23)))) (mj p36 (mj (ml p38) (mj (ml p38) (mj p43 p23)))))
    exact splice e5 e11 (fun _ _ _ f g =>
        routes (((((g.ls e10).ls e9).ls f2).ls e7).ls f0)
          (((((f.ls e10).ls e9).ls f2).ls e7).ls f0)
          p23
          (mj p36 (mj (ml p93) (mj (ml (mpair ms p6)) (mj p38 p23)))) (mj p36 (mj (ml p93) (mj (ml (mpair ms p6)) (mj p38 p23)))))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w2] a7)
variable (e8 : Arc J [w2] [w3] a8)
variable (e9 : Arc J [w3] [w4] a9)
variable (e10 : Arc J [w4] [w1] a10)
variable (e11 : Arc J [w1] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02341_0_1 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a1+(a2+a3)) (({w0}+({w1}+({w2}+({w3}+({w4})))))+(a4+(a5+(a6+(a7+(a8+(a9+(a10+a11)))))))) :=
  Cut.right
  (splice e0 e1.rev (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.l e2.rev).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      p30
      (mkj p6 (mj (mpair (mpair p21 mi) mi) mi)) (mkj p1 p8)))
  (Cut.right
  (splice e0 e2 (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e9).rt e10).rt e1.rev).rt e6.rev)
      (((((g.rev.l e7.rev).l e3.rev).l e4.rev).l e5.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair p26 (mpair p48 (mpair p3 (mpair p70 p4)))) (mr p61)) (mkj p54 (mkj p3 p114))))
      (mkj p1 (mkj p1 (mj (mpair p21 mi) mi))) (mkj p6 p8)))
  (splice e0 e3 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e2).rt e7.rev).rt e6.rev)
      (((((g.l e8.rev).l e4.rev).l e5.rev).rt e1).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair p26 (mpair p48 (mpair p73 p4))) p27) (mr p61)) (mkj p54 (mkj p54 (mkj p3 (mkj p3 mi))))))
      (mkj p1 (mkj p6 p83)) (mkj p6 (mkj p1 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02341_0_4 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a4+(a5+a6)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a7+(a8+(a9+(a10+a11))))) :=
  Cut.right
  (splice e0 e4 (fun _ _ _ f g =>
    routes (((((f.rt e9.rev).rt e8.rev).rt e7.rev).rt e1).rt e11)
      (((((g.l e3).l e2).l e10).l e5.rev).rt e6.rev)
      (mkj p48 (mj (mpair (mpair (mpair (mpair (mpair p1 (mr p41)) p108) p70) p48) p72) (mkj p55 (mj p3 (mj p3 p59)))))
      (mkj p6 (mkj p1 p79)) (mkj p1 (mj p20 p31))))
  (Cut.right
  (splice e0 e5.rev (fun _ _ _ f g =>
    routes (((((f.rt e9.rev).rt e8.rev).rt e2.rev).rt e1.rev).rt e6.rev)
      (((((g.rt e7).rt e3).rt e4).rt e10).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair (mpair p4 p26) (mr (ml p52))) p27) (mr p41)) (mr p20)) (mkj p3 (mj (mpair (mpair (mpair mi p3) ms) ms) mi))))
      (mkj p1 (mkj p1 p79)) (mkj p6 (mj (mpair (mpair p21 mi) mi) mi))))
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p33
      (mkj p6 (mj (mpair (mpair p21 mi) mi) mi)) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02341_0_7 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a7+(a8+a9)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a10+a11)) :=
  Cut.right
  (splice e0 e7.rev (fun _ _ _ f g =>
    routes (((((f.rt e1).rt e2).rt e8).rt e9).rt e5)
      (((((g.rev.l e6).rt e3).rt e4).rt e10).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p58) p58) p17) p3) p108) (mkj p55 (mkj p3 (mkj p17 (mkj p0 ms))))))
      p47 (mkj p6 (mj p75 mi))))
  (Cut.right
  (splice e0 e8 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e2).rt e7.rev).rt e6.rev)
      (((((g.l e3.rev).l e4.rev).l e5.rev).rt e1).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p62 p70) (mr p60)) p3) (mr p20)) (mkj p3 (mkj p54 p34))))
      (mkj p1 (mkj p6 p83)) (mkj p6 (mkj p1 p89))))
  (splice e0 e9 (fun _ _ _ f g =>
    routes (((((f.rt e4.rev).rt e8.rev).rt e7.rev).rt e1).rt e11)
      (((((g.l e3).l e2).l e10).l e5.rev).rt e6.rev)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p1 (mr p60)) p3) p3) p48) p55) (mkj p72 (mj p27 (mj p3 p59)))))
      (mkj p6 (mkj p1 p79)) (mkj p1 (mj p20 p31)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02341_0_10 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a10+a11) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a7+(a8+a9))) :=
  Cut.right
  (splice e0 e10 (fun _ _ _ f g =>
    routes (((((f.rt e1.rev).rt e7).rt e8).rt e9).rt e5)
      (((((g.rev.l e6).rt e4.rev).rt e3.rev).rt e2.rev).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p58) p70) p70) p27) p108) (mkj p3 (mkj p54 (mkj p0 (mkj p0 ms))))))
      (mj (mpair (mpair (mpair p57 mi) mi) mi) mi) (mkj p6 p68)))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p44
      (mkj p1 (mj (mpair (mpair p21 p3) ms) mi)) (mj p61 p8)))

end

set_option maxHeartbeats 2000000 in
theorem ex5_02341 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w2,w3,w4,w1] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc out
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e6.j e1).j e2).j e3).j e4).j e5)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0+a7+a8+a9+a10+a11) (a6+a1+a2+a3+a4+a5)
      p16
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p17) p7) p17) p7) p3) p7) ms) p3) p47)
      p24
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p17) p1) p17) p1) p3) p1) ms) mi))
  have N : a0 ≠ 0 := by
    intro h0
    have h6 : a6 = 0 := Multiset.card_eq_zero.mp (E.symm.trans (by rw [h0, Multiset.card_zero]))
    apply common_start bound hn hp hq
      ((((e1.j e2).j e3).j e4).j e5)
      ((((e7.j e8).j e9).j e10).j e11) _ _
      (out w0 (by rw [hi]; simp))
    · rw [h0, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
    · rw [h6, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
  have M : (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) ≠ 0 := by
    intro he
    apply nq
    apply Multiset.card_eq_zero.mp
    have hh := congrArg Multiset.card he
    simp only [Multiset.card_add, Multiset.card_zero] at hh ⊢
    omega
  have nd : (a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) + I.val).Nodup := reorder hn (by ac_rfl)
  suffices h : Apart J a0 (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) I.val from (h nd).cut hc nd N M
  refine Cut.run (T := I.val) ?_ bound hp hq (by ac_rfl)
  rw [hI]
  exact Cut.triple
    (cut5_02341_0_1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_02341_0_4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_02341_0_7 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_02341_0_10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w2] a7)
variable (e8 : Arc J [w2] [w4] a8)
variable (e9 : Arc J [w4] [w1] a9)
variable (e10 : Arc J [w1] [w3] a10)
variable (e11 : Arc J [w3] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02413_0_1 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a1+(a2+a3)) (({w0}+({w1}+({w2}+({w3}+({w4})))))+(a4+(a5+(a6+(a7+(a8+(a9+(a10+a11)))))))) :=
  Cut.right
  (splice e0 e1.rev (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.l e2.rev).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      p30
      (mj (mpair (mpair (mpair p21 p0) p3) mi) mi) (mkj p1 p8)))
  (Cut.right
  (splice e0 e2 (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e4.rev).rt e10.rev).rt e1.rev).rt e6.rev)
      (((((g.l e9).l e5.rev).rt e7).rt e3).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair p26 (mpair (mr (ml p80)) p4)) p73) p3) (mr p61)) (mkj p70 (mkj p3 (mkj p55 (mkj p0 mi))))))
      (mkj p1 (mkj p1 (mj (mpair p21 ms) mi))) (mkj p41 (mkj p7 (mkj p1 p28)))))
  (splice e0 e3 (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e1.rev).rt e7).rt e8).rt e5)
      (((((g.rev.l e6).rt e2.rev).rt e9.rev).rt e4.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair (mpair p73 p4) p3) (mr p80)) p54) (mr p61)) (mkj p54 (mj (mpair (mpair (mpair mi p19) ms) mi) mi))))
      (mj (mpair (mpair (mpair (mpair ms (mr p17)) p0) mi) mi) mi) p96)))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02413_0_4 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a4+(a5+a6)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a7+(a8+(a9+(a10+a11))))) :=
  Cut.right
  (splice e0 e4 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e3.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e8.rev).l e5.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair p17 (mpair p108 (mpair p26 (mpair p48 p4)))) (mr p61)) (mkj p3 (mkj p17 (mkj p0 (mkj p3 mi))))))
      (mkj p1 (mj (mpair (mpair (mpair ms p55) mi) ms) mi)) (mkj p41 p8)))
  (Cut.right
  (splice e0 e5.rev (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e3.rev).rt e7.rev).rt e6.rev)
      (((((g.rt e1).rt e2).rt e8).rt e4.rev).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair (mpair p4 p58) p58) p73) p27) (mr p61)) (mkj p3 (mkj p17 (mkj p0 (mkj p3 mi))))))
      (mkj p1 (mj (mpair (mpair (mpair ms p55) mi) ms) mi)) (mj (mpair (mpair (mpair p21 mi) mi) ms) mi)))
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p33
      (mj (mpair (mpair (mpair p21 p0) p3) mi) mi) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02413_0_7 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a7+(a8+a9)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a10+a11)) :=
  Cut.right
  (splice e0 e7.rev (fun _ _ _ f g =>
    routes (((((f.rt e1).rt e10).rt e3.rev).rt e8).rt e5)
      (((((g.rev.l e6).rt e2.rev).rt e9.rev).rt e4.rev).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p58) p70) (mr p9)) p17) p73) (mkj p27 (mkj p70 (mkj p3 (mkj p0 ms))))))
      (mj (mpair (mpair (mpair p21 mi) p0) mi) mi) p96))
  (Cut.right
  (splice e0 e8 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e1.rev).rt e7).rt e3).rt e11)
      (((((g.l e2).l e10.rev).l e4.rev).l e5.rev).rt e6.rev)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p62 p58) p3) p25) p55) (mkj (mr p20) (mj p72 (mj p27 p65)))))
      (mj (mpair (mpair (mpair (mpair ms p11) p0) mi) mi) mi) (mkj p1 (mj p20 (mj p19 p69)))))
  (splice e0 e9 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e4).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.l e5.rev).rt e1).rt e2).rt e3).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p1 p26) (mr p60)) p3) p3) p72) (mkj p3 (mj (mpair (mpair (mpair p3 mi) mi) mi) mi))))
      (mkj p1 p101) p100)))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02413_0_10 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a10+a11) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a7+(a8+a9))) :=
  Cut.right
  (splice e0 e10 (fun _ _ _ f g =>
    routes (((((f.rt e4).rt e8.rev).rt e2.rev).rt e1.rev).rt e6.rev)
      (((((g.l e9).l e5.rev).rt e7).rt e3).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair p73 (mpair (mr p20) p4)) p70) (mr (ml p52))) p3) (mj (mpair (mpair (mpair (mpair mi p6) ms) p4) mi) mi)))
      (mkj p1 (mkj p1 p83)) (mkj p41 (mkj p7 (mkj p1 p28)))))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p44
      (mkj p1 (mj (mpair (mpair (mpair ms p17) mi) ms) mi)) (mj p61 p8)))

end

set_option maxHeartbeats 2000000 in
theorem ex5_02413 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w2,w4,w1,w3] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc out
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e6.j e1).j e2).j e3).j e4).j e5)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0+a7+a8+a9+a10+a11) (a6+a1+a2+a3+a4+a5)
      p16
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p17) p7) p55) p7) p0) p7) ms) p3) p47)
      p24
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p17) p1) p55) p1) p0) p1) ms) mi))
  have N : a0 ≠ 0 := by
    intro h0
    have h6 : a6 = 0 := Multiset.card_eq_zero.mp (E.symm.trans (by rw [h0, Multiset.card_zero]))
    apply common_start bound hn hp hq
      ((((e1.j e2).j e3).j e4).j e5)
      ((((e7.j e8).j e9).j e10).j e11) _ _
      (out w0 (by rw [hi]; simp))
    · rw [h0, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
    · rw [h6, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
  have M : (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) ≠ 0 := by
    intro he
    apply nq
    apply Multiset.card_eq_zero.mp
    have hh := congrArg Multiset.card he
    simp only [Multiset.card_add, Multiset.card_zero] at hh ⊢
    omega
  have nd : (a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) + I.val).Nodup := reorder hn (by ac_rfl)
  suffices h : Apart J a0 (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) I.val from (h nd).cut hc nd N M
  refine Cut.run (T := I.val) ?_ bound hp hq (by ac_rfl)
  rw [hI]
  exact Cut.triple
    (cut5_02413_0_1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_02413_0_4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_02413_0_7 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_02413_0_10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w2] a7)
variable (e8 : Arc J [w2] [w4] a8)
variable (e9 : Arc J [w4] [w3] a9)
variable (e10 : Arc J [w3] [w1] a10)
variable (e11 : Arc J [w1] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02431_0_1 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a1+(a2+a3)) (({w0}+({w1}+({w2}+({w3}+({w4})))))+(a4+(a5+(a6+(a7+(a8+(a9+(a10+a11)))))))) :=
  Cut.right
  (splice e0 e1.rev (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.l e2.rev).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      p30
      (mkj p6 (mj (mpair (mpair p21 mi) ms) mi)) (mkj p1 p8)))
  (Cut.right
  (splice e0 e2 (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e9).rt e10).rt e1.rev).rt e6.rev)
      (((((g.rev.l e7.rev).l e3.rev).l e4.rev).l e5.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair p26 (mpair p48 (mpair p3 (mpair p70 p4)))) (mr p61)) (mkj p54 (mkj p3 p114))))
      (mkj p1 (mkj p1 (mj (mpair p21 ms) mi))) (mkj p6 p8)))
  (splice e0 e3 (fun _ _ _ f g =>
    routes (((((f.rt e9.rev).rt e8.rev).rt e7.rev).rt e1).rt e11)
      (((((g.l e2).l e10).l e4.rev).l e5.rev).rt e6.rev)
      (mkj p48 (mkj (mpair (mpair p26 (mpair p48 (mpair (mr (ml p80)) p51))) p54) (mkj (mr p20) (mkj p3 (mkj p0 (mkj p0 mi))))))
      (mkj p6 (mkj p1 p83)) (mkj p1 (mj p20 (mj p19 p69))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02431_0_4 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a4+(a5+a6)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a7+(a8+(a9+(a10+a11))))) :=
  Cut.right
  (splice e0 e4 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e2).rt e7.rev).rt e6.rev)
      (((((g.l e3).l e8.rev).l e5.rev).rt e1).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair p17 (mpair p108 (mpair (mr p52) p4))) p48) (mr p61)) (mkj p3 (mkj p17 (mkj p0 (mkj p3 mi))))))
      (mkj p1 (mkj p6 p79)) (mkj p6 (mkj p1 (mj p19 p69)))))
  (Cut.right
  (splice e0 e5.rev (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e3.rev).rt e2.rev).rt e1.rev).rt e6.rev)
      (((((g.rt e7).rt e8).rt e4.rev).rt e10).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair (mpair p4 p26) p26) p27) p108) p72) (mkj p3 (mj (mpair (mpair (mpair mi ms) p3) ms) mi))))
      (mkj p1 (mkj p1 p79)) (mkj p6 (mj (mpair (mpair p21 mi) ms) mi))))
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p33
      (mkj p6 (mj (mpair (mpair p21 mi) ms) mi)) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02431_0_7 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a7+(a8+a9)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a10+a11)) :=
  Cut.right
  (splice e0 e7.rev (fun _ _ _ f g =>
    routes (((((f.rt e1).rt e2).rt e3).rt e9.rev).rt e5)
      (((((g.rev.l e6).rt e8).rt e4.rev).rt e10).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair (mpair (mr (ml p20)) p4) p17) p26) p70) p27) (mkj p27 (mkj p3 p114))))
      p47 (mkj p6 (mj (mpair (mpair p14 mi) ms) mi))))
  (Cut.right
  (splice e0 e8 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e2).rt e7.rev).rt e6.rev)
      (((((g.l e3.rev).l e4.rev).l e5.rev).rt e1).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p62 p70) (mr p60)) p3) (mr p20)) (mkj p3 (mkj p54 p34))))
      (mkj p1 (mkj p6 p79)) (mkj p6 (mkj p1 p89))))
  (splice e0 e9 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e1.rev).rt e7).rt e8).rt e5)
      (((((g.rev.l e6).rt e4.rev).rt e3.rev).rt e2.rev).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p1 p26) p35) p27) p3) p108) (mkj p3 (mkj p54 (mkj p0 (mkj p0 ms))))))
      (mj (mpair (mpair (mpair (mpair ms (mr p17)) p0) mi) mi) mi) (mkj p6 p68))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_02431_0_10 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a10+a11) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a7+(a8+a9))) :=
  Cut.right
  (splice e0 e10 (fun _ _ _ f g =>
    routes (((((f.rt e1.rev).rt e7).rt e3).rt e9.rev).rt e5)
      (((((g.rev.l e6).rt e4).rt e8.rev).rt e2.rev).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p58) p70) (mr p9)) p72) p73) (mkj p3 (mkj p54 (mkj p3 (mkj p0 ms))))))
      (mj (mpair (mpair (mpair p57 mi) mi) mi) mi) (mkj p6 p81)))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p44
      (mkj p1 p101) (mj p61 p8)))

end

set_option maxHeartbeats 2000000 in
theorem ex5_02431 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w2,w4,w3,w1] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc out
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e6.j e1).j e2).j e3).j e4).j e5)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0+a7+a8+a9+a10+a11) (a6+a1+a2+a3+a4+a5)
      p16
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p17) p7) p55) p7) p3) p7) ms) p3) p47)
      p24
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p17) p1) p55) p1) p3) p1) ms) mi))
  have N : a0 ≠ 0 := by
    intro h0
    have h6 : a6 = 0 := Multiset.card_eq_zero.mp (E.symm.trans (by rw [h0, Multiset.card_zero]))
    apply common_start bound hn hp hq
      ((((e1.j e2).j e3).j e4).j e5)
      ((((e7.j e8).j e9).j e10).j e11) _ _
      (out w0 (by rw [hi]; simp))
    · rw [h0, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
    · rw [h6, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
  have M : (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) ≠ 0 := by
    intro he
    apply nq
    apply Multiset.card_eq_zero.mp
    have hh := congrArg Multiset.card he
    simp only [Multiset.card_add, Multiset.card_zero] at hh ⊢
    omega
  have nd : (a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) + I.val).Nodup := reorder hn (by ac_rfl)
  suffices h : Apart J a0 (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) I.val from (h nd).cut hc nd N M
  refine Cut.run (T := I.val) ?_ bound hp hq (by ac_rfl)
  rw [hI]
  exact Cut.triple
    (cut5_02431_0_1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_02431_0_4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_02431_0_7 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_02431_0_10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w3] a7)
variable (e8 : Arc J [w3] [w2] a8)
variable (e9 : Arc J [w2] [w1] a9)
variable (e10 : Arc J [w1] [w4] a10)
variable (e11 : Arc J [w4] [] a11)

include e0 e1 e2 e3 e4 e5 e7 e10 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_03214_1_ :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a2+a3+a5) (a1+a4) (a7+a10) (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a2+a3+a5) :=
  Cut.left
  (Cut.right
  (splice e1 e7 (fun _ _ _ f g =>
    routes (((((g.ls e0).rs e2).rs e3).rt e4).rs e5)
      (((((f.ls e0).rs e3.rev).rs e2.rev).rt e10).rs e5)
      (mkj p54 (mj (mpair p4 p0) mi))
      (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p67 p12) p4) p1) ms) mi) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p67 (ml p7)) ms) p6) ms) mi) mi))))
  (splice e1 e10.rev (fun _ _ _ f g =>
    routes (((((g.rev.ls e2.rev).ls e3.rev).l e7).ls e0).rs e5)
      (((((f.ls e0).rs e2).rs e3).rt e4).rs e5)
      (mkj p54 (mj p51 mi))
      (mkj p4 (mkj (ml (ml (ml p61))) (mj p36 (mj (ml p52) p40)))) (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p67 p12) p4) p1) ms) mi) mi)))))
  (Cut.right
  (splice e4 e7.rev (fun _ _ _ f g =>
    routes (((((f.rev.ls e0).rs e3.rev).rs e2.rev).rt e10).rs e5)
      (((((g.ls e3).ls e2).l e1).ls e0).rs e5)
      (mkj p54 (mj p62 ms))
      (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p67 (ml p7)) ms) p6) ms) mi) mi)) (mkj p4 (mj (mpair p36 (mpair p5 (mpair p2 (mpair (ml p21) ms)))) mi))))
  (splice e4 e10 (fun _ _ _ f g =>
    routes (((((g.ls e2.rev).ls e3.rev).l e7).ls e0).rs e5)
      (((((f.ls e3).ls e2).l e1).ls e0).rs e5)
      (mkj p54 (mj p51 ms))
      (mkj p4 (mkj (ml (ml (ml p61))) (mj p36 (mj (ml p52) p40)))) (mkj p4 (mj (mpair p36 (mpair p5 (mpair p2 (mpair (ml p21) ms)))) mi)))))

end

set_option maxHeartbeats 4000000 in
theorem ex5_03214 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w3,w2,w1,w4] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e5.rev.j e4.rev).j e3.rev).j e2.rev).j e1.rev).j e6.rev)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0 + (a7 + (a8 + (a9 + (a10 + a11))))) (a5 + (a4 + (a3 + (a2 + (a1 + a6)))))
      p104
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 (mr p17)) p7) p17) p7) p0) p7) ms) p3) (mj p61 p8))
      (mkj p12 (mm (mkj p0 (mkj p1 p18)) mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) (mr p17)) p1) p17) p1) p0) p1) ms) mi))
  have E1 : (a1 + a4).card = (a7 + a10).card := by
    exact match_size bound hs hl hr (a1 + a4) (a7 + a10)
      (((((e0.j e7).j e3.rev).j e2.rev).j e10).j e5)
      (((((e6.j e1).j e9.rev).j e8.rev).j e4).j e11)
      (a6 + (a1 + (a9 + (a8 + (a4 + a11))))) (a0 + (a7 + (a3 + (a2 + (a10 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 (mr p17)) (ml p7)) p17) p110) p0) p80) ms) p19) (mj p0 (mj p1 (mj p17 (mj p0 mi)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p6 p0) p110) p0) p41) p0) p7) p0) (ml p41)) ms) p55) (mj p1 (mj p0 (mj p6 (mj p1 ms)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair p1 p0)) p0) p41) (ml p7)) p7) p110) p6) ms) ms) p3) mi)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair p1 p0)) p0) p6) (ml p7)) p6) p110) p6) ms) ms) p3) mi)
  have E2 : a2.card = a9.card := by
    exact match_size bound hs hl hr a2 a9
      (((((e0.j e1).j e9.rev).j e3).j e4).j e5)
      (((((e6.j e7).j e8).j e2.rev).j e10).j e11)
      (a6 + (a7 + (a8 + (a2 + (a10 + a11))))) (a0 + (a1 + (a9 + (a3 + (a4 + a5)))))
      (mkj (ml (mpair p0 (mpair p0 (mpair p0 (mpair p7 p3))))) (mj (mpair (mpair (mpair (mpair (mpair (mpair p76 p4) p0) p1) p0) p1) ms) mi))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 (mr p17)) p6) p17) (ml p7)) p0) p7) ms) p3) p74)
      p84
      (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair (mpair (mpair (mpair p1 p0) p1) (mr p17)) p1) p17)) ms) p0) p6) ms) ms) mi)
  have E3 : a3.card = a8.card := by
    exact match_size bound hs hl hr a3 a8
      (((((e0.j e1).j e2).j e8.rev).j e4).j e5)
      (((((e6.j e7).j e3.rev).j e9).j e10).j e11)
      (a6 + (a7 + (a3 + (a9 + (a10 + a11))))) (a0 + (a1 + (a2 + (a8 + (a4 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p41) p0) p110) ms) p4) p98)
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 (mpair (mr p17) p4))))) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 (mr p17)) p1) p17) p1) p0) p1) ms) mi))
      p45
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair (mpair p1 p0) p1) (mr p17))) ms) p17) p6) p0) p6) ms) ms) mi)
  have E4 : a5.card = a11.card := by
    exact match_size bound hs hl hr a5 a11
      (((((e0.j e1).j e2).j e3).j e4).j e11)
      (((((e5.rev.j e10.rev).j e9.rev).j e8.rev).j e7.rev).j e6.rev)
      (a5 + (a10 + (a9 + (a8 + (a7 + a6))))) (a0 + (a1 + (a2 + (a3 + (a4 + a11)))))
      p105
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 (mpair p1 (mpair p1 (mr (mr p11)))))))) (mkj p6 (mkj p0 (mkj p6 (mkj (mr p17) (mkj p6 (mkj p17 (mkj p6 (mkj p0 (mkj p4 mi))))))))))
      p109
      (mkj (ml (ml (mr p11))) (mkj p12 (mkj p6 (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair ms p11) p19) p0) p4) p0) mi) mi)))))
  refine family5 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e6
    (M1 := fun r => r = (a1+a4) ∨ r = (a7+a10)) E1 (.inl rfl) (.inr rfl)
    (M2 := Arc J [w1] [w2]) E2 e2 e9.rev
    (M3 := Arc J [w2] [w3]) E3 e3 e8.rev
    (M4 := Arc J [w4] []) E4 e5 e11
    (mj p5 (mj p5 (mj p53 p28))) (mj p5 (mj p5 (mj p4 p28))) ?_ ?_ ?_ ?_ ?_
  · intro r1 r2 r3 r4 f1 f2 f3 f4
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e0 e6 (fun _ _ _ f g =>
          routes (((((f.rs e1).rs f2).rs f3).rs e4).rs f4)
            (((((g.rev.ls e1.rev).ls f2.rev).ls f3.rev).ls e4.rev).ls f4.rev)
            mi
            (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p5) p110) p5) p4) p12) ms) p1) ms) mi)) (mj (ml (mpair ms (ml (ml p61)))) (mj (ml (ml (ml (mpair p3 p20)))) p97)))
    exact splice e0 e6 (fun _ _ _ f g =>
        routes (((((f.rs e7).rs f3.rev).rs f2.rev).rs e10).rs f4)
          (((((g.rev.ls e7.rev).ls f3).ls f2).ls e10.rev).ls f4.rev)
          mi
          (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p5) p110) (ml (ml p7))) ms) p110) ms) p1) ms) mi)) (mj (ml (mpair ms (ml (ml p61)))) (mj (ml (ml (ml (mpair p3 p6)))) (mj (ml (ml (mpair ms p6))) p40))))
  · intro r0 r2 r3 r4 f0 f2 f3 f4
    rw [hI]
    exact bundle5_03214_1_ f0 e1 f2 f3 e4 f4 e7 e10
  · intro r0 r1 r3 r4 f0 f1 f3 f4
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e2 e9.rev (fun _ _ _ f g =>
          routes (((((g.ls e1).ls f0).rs f3).rs e4).rs f4)
            (((((f.ls e1).ls f0).rs f3).rs e4).rs f4)
            p23
            (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p36 (mpair (ml p38) ms)) p12) ms) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p36 (mpair (ml p38) ms)) p12) ms) p1) ms) mi)))
    exact splice e2 e9.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls f3.rev).ls e7).ls f0).rs e10).rs f4)
          (((((f.rev.ls f3.rev).ls e7).ls f0).rs e10).rs f4)
          p23
          (mkj p4 (mj (mpair (mpair (mpair p36 (mpair (ml (ml (mpair p0 p7))) (mpair (ml (mpair ms p6)) ms))) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair p36 (mpair (ml (ml (mpair p0 p7))) (mpair (ml (mpair ms p6)) ms))) p1) ms) mi)))
  · intro r0 r1 r2 r4 f0 f1 f2 f4
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e3 e8.rev (fun _ _ _ f g =>
          routes (((((g.ls f2).ls e1).ls f0).rs e4).rs f4)
            (((((f.ls f2).ls e1).ls f0).rs e4).rs f4)
            p23
            (mkj p4 (mj (mpair (mpair (mpair p36 (mpair (ml p38) (mpair p43 ms))) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair p36 (mpair (ml p38) (mpair p43 ms))) p1) ms) mi)))
    exact splice e3 e8.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls e7).ls f0).rs f2.rev).rs e10).rs f4)
          (((((f.rev.ls e7).ls f0).rs f2.rev).rs e10).rs f4)
          p23
          (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p36 (mpair (ml (ml (mpair p0 p7))) ms)) p110) ms) p1) ms) mi)) (mkj p4 (mj (mpair (mpair (mpair (mpair (mpair p36 (mpair (ml (ml (mpair p0 p7))) ms)) p110) ms) p1) ms) mi)))
  · intro r0 r1 r2 r3 f0 f1 f2 f3
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e5 e11 (fun _ _ _ f g =>
          routes (((((g.ls e4).ls f3).ls f2).ls e1).ls f0)
            (((((f.ls e4).ls f3).ls f2).ls e1).ls f0)
            p23
            (mj (ml p36) (mj (ml (ml p38)) (mj (ml p43) (mj p43 p23)))) (mj (ml p36) (mj (ml (ml p38)) (mj (ml p43) (mj p43 p23)))))
    exact splice e5 e11 (fun _ _ _ f g =>
        routes (((((g.ls e10).ls f2.rev).ls f3.rev).ls e7).ls f0)
          (((((f.ls e10).ls f2.rev).ls f3.rev).ls e7).ls f0)
          p23
          (mj (ml p36) (mkj (mpair (ml (mpair ms p110)) (mpair p43 (mpair (ml p51) ms))) ms)) (mj (ml p36) (mkj (mpair (ml (mpair ms p110)) (mpair p43 (mpair (ml p51) ms))) ms)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w3] a7)
variable (e8 : Arc J [w3] [w2] a8)
variable (e9 : Arc J [w2] [w4] a9)
variable (e10 : Arc J [w4] [w1] a10)
variable (e11 : Arc J [w1] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03241_0_1 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a1+(a2+a3)) (({w0}+({w1}+({w2}+({w3}+({w4})))))+(a4+(a5+(a6+(a7+(a8+(a9+(a10+a11)))))))) :=
  Cut.right
  (splice e0 e1.rev (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.l e2.rev).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      p30
      (mkj p6 (mj (mpair (mpair p21 p0) mi) mi)) (mkj p1 p8)))
  (Cut.right
  (splice e0 e2 (fun _ _ _ f g =>
    routes (((((f.rt e8.rev).rt e4).rt e10).rt e1.rev).rt e6.rev)
      (((((g.rev.l e7.rev).l e3).l e9.rev).l e5.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair p26 (mpair (mr (ml p80)) (mpair p3 (mpair p108 p4)))) (mr p61)) (mkj p70 (mkj p3 (mkj p55 (mkj p0 mi))))))
      (mkj p1 (mkj p1 (mj (mpair p21 mi) mi))) (mkj p6 (mj p20 (mj p6 p28)))))
  (splice e0 e3 (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e9).rt e10).rt e1.rev).rt e6.rev)
      (((((g.rev.l e7.rev).l e4.rev).l e5.rev).rt e2.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair p26 (mpair p48 (mpair p26 p4))) p3) (mr p61)) (mkj p54 (mkj p3 p114))))
      (mkj p1 (mkj p1 (mkj p19 (mkj p1 ms)))) (mkj p6 (mkj p6 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03241_0_4 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a4+(a5+a6)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a7+(a8+(a9+(a10+a11))))) :=
  Cut.right
  (splice e0 e4 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e2).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.l e3).l e9.rev).l e5.rev).rt e1).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair p17 (mpair (mr p41) (mpair (mr p52) p4))) p48) (mr p61)) (mkj p3 (mj (mpair (mpair (mpair mi p55) mi) ms) mi))))
      (mkj p1 p95) (mkj p6 (mkj p1 (mj p19 p69)))))
  (Cut.right
  (splice e0 e5.rev (fun _ _ _ f g =>
    routes (((((f.rt e4.rev).rt e8).rt e2.rev).rt e1.rev).rt e6.rev)
      (((((g.rt e7).rt e3.rev).rt e9).rt e10).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p27) p108) p26) p48) p3) (mj (mpair (mpair (mpair (mpair mi p0) mi) mi) mi) mi)))
      (mkj p1 (mkj p1 p79)) (mkj p6 (mj (mpair (mpair p21 p0) mi) mi))))
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p33
      (mkj p6 (mj (mpair (mpair p21 p0) mi) mi)) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03241_0_7 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a7+(a8+a9)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a10+a11)) :=
  Cut.right
  (splice e0 e7.rev (fun _ _ _ f g =>
    routes (((((f.rt e1).rt e2).rt e8.rev).rt e4).rt e5)
      (((((g.rev.l e6).rt e3.rev).rt e9).rt e10).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair (mpair (mr (ml p20)) p4) (mr (ml p52))) p55) p70) p27) (mj (mpair (mpair (mpair (mpair mi p12) p1) ms) mi) mi)))
      p47 (mkj p6 (mj (mpair (mpair p14 p0) mi) mi))))
  (Cut.right
  (splice e0 e8 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e4.rev).rt e7.rev).rt e1).rt e11)
      (((((g.l e3).l e2).l e10).l e5.rev).rt e6.rev)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p62 p26) p3) p48) p55) (mkj p72 (mj p27 (mj p3 p59)))))
      (mkj p6 (mkj p1 (mj (mpair p21 ms) mi))) (mkj p1 (mj p20 p31))))
  (splice e0 e9 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e2).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.l e3.rev).l e4.rev).l e5.rev).rt e1).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p1 p26) (mr (ml p60))) p3) p3) (mr p20)) (mkj p3 (mkj p54 p34))))
      (mkj p1 p95) (mkj p6 (mkj p1 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03241_0_10 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a10+a11) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a7+(a8+a9))) :=
  Cut.right
  (splice e0 e10 (fun _ _ _ f g =>
    routes (((((f.rt e1.rev).rt e7).rt e8).rt e9).rt e5)
      (((((g.rev.l e6).rt e4.rev).rt e3.rev).rt e2.rev).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p58) p70) p70) p27) p108) (mkj p3 (mkj p54 (mkj p0 (mkj p0 ms))))))
      (mj (mpair (mpair (mpair p57 mi) p0) mi) mi) (mkj p6 p68)))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p44
      (mkj p1 (mj (mpair (mpair p21 p3) mi) mi)) (mj p61 p8)))

end

set_option maxHeartbeats 2000000 in
theorem ex5_03241 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w3,w2,w4,w1] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc out
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e6.j e1).j e2).j e3).j e4).j e5)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0+a7+a8+a9+a10+a11) (a6+a1+a2+a3+a4+a5)
      p16
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 (mr p17)) p7) p17) p7) p3) p7) ms) p3) p47)
      p24
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) (mr p17)) p1) p17) p1) p3) p1) ms) mi))
  have N : a0 ≠ 0 := by
    intro h0
    have h6 : a6 = 0 := Multiset.card_eq_zero.mp (E.symm.trans (by rw [h0, Multiset.card_zero]))
    apply common_start bound hn hp hq
      ((((e1.j e2).j e3).j e4).j e5)
      ((((e7.j e8).j e9).j e10).j e11) _ _
      (out w0 (by rw [hi]; simp))
    · rw [h0, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
    · rw [h6, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
  have M : (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) ≠ 0 := by
    intro he
    apply nq
    apply Multiset.card_eq_zero.mp
    have hh := congrArg Multiset.card he
    simp only [Multiset.card_add, Multiset.card_zero] at hh ⊢
    omega
  have nd : (a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) + I.val).Nodup := reorder hn (by ac_rfl)
  suffices h : Apart J a0 (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) I.val from (h nd).cut hc nd N M
  refine Cut.run (T := I.val) ?_ bound hp hq (by ac_rfl)
  rw [hI]
  exact Cut.triple
    (cut5_03241_0_1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_03241_0_4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_03241_0_7 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_03241_0_10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w3] a7)
variable (e8 : Arc J [w3] [w4] a8)
variable (e9 : Arc J [w4] [w1] a9)
variable (e10 : Arc J [w1] [w2] a10)
variable (e11 : Arc J [w2] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03412_0_1 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a1+(a2+a3)) (({w0}+({w1}+({w2}+({w3}+({w4})))))+(a4+(a5+(a6+(a7+(a8+(a9+(a10+a11)))))))) :=
  Cut.right
  (splice e0 e1.rev (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.l e2.rev).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      p30
      (mj (mpair (mpair (mpair p21 p17) p3) mi) mi) (mkj p1 p8)))
  (Cut.right
  (splice e0 e2 (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e1.rev).rt e7).rt e8).rt e5)
      (((((g.rev.l e6).rt e9.rev).rt e4.rev).rt e3.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair (mpair p73 p4) (mr (ml p80))) p48) p3) (mr p61)) (mkj p54 (mj (mpair (mpair (mpair mi p19) ms) mi) mi))))
      (mj (mpair (mpair (mpair (mpair ms p17) p0) mi) mi) mi) (mj (mpair (mpair (mpair p14 mi) p3) ms) mi)))
  (splice e0 e3.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.l e4.rev).l e5.rev).rt e1).rt e2).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair p26 (mpair p48 p4)) p27) p3) (mr (mr p11))) (mkj p0 (mkj p0 (mkj p0 (mkj p0 mi))))))
      (mkj p1 (mj (mpair (mpair p57 mi) ms) mi)) (mkj p7 (mkj p6 (mkj p1 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03412_0_4 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a4+(a5+a6)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a7+(a8+(a9+(a10+a11))))) :=
  Cut.right
  (splice e0 e4 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e3).rt e7.rev).rt e6.rev)
      (((((g.l e8.rev).l e5.rev).rt e1).rt e2).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair p17 (mpair p108 p4)) p48) p48) (mr p61)) (mkj p3 (mkj p17 (mkj p0 (mkj p3 mi))))))
      (mkj p1 p95) (mkj p7 (mkj p6 (mkj p1 p28)))))
  (Cut.right
  (splice e0 e5.rev (fun _ _ _ f g =>
    routes (((((f.rt e8.rev).rt e3.rev).rt e10.rev).rt e1.rev).rt e6.rev)
      (((((g.rt e7).rt e4).rt e9).rt e2).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair (mpair p4 p26) p27) p108) p26) (mr p20)) (mkj p3 (mj (mpair (mpair (mpair mi p0) p4) ms) mi))))
      (mkj p1 (mkj p1 p79)) (mj (mpair (mpair (mpair p21 p17) p3) mi) mi)))
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p33
      (mj (mpair (mpair (mpair p21 p17) p3) mi) mi) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03412_0_7 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a7+(a8+a9)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a10+a11)) :=
  Cut.right
  (splice e0 e7.rev (fun _ _ _ f g =>
    routes (((((f.rt e1).rt e10).rt e3).rt e8).rt e5)
      (((((g.rev.l e6).rt e4).rt e9).rt e2).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p58) p70) (mr p9)) p17) p73) (mkj p27 (mkj p54 (mkj p3 (mkj p0 ms))))))
      p47 (mj (mpair (mpair (mpair p14 p17) p3) mi) mi)))
  (Cut.right
  (splice e0 e8 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e3).rt e7.rev).rt e6.rev)
      (((((g.l e4.rev).l e5.rev).rt e1).rt e2).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p62 p70) (mr (ml p52))) p3) (mr p20)) (mkj p3 (mkj p27 (mkj p0 p65)))))
      (mkj p1 p95) (mkj p7 (mkj p6 (mkj p1 p28)))))
  (splice e0 e9.rev (fun _ _ _ f g =>
    routes (((((f.rt e8.rev).rt e7.rev).rt e1).rt e10).rt e11)
      (((((g.l e2.rev).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p62 p3) p48) p17) p3) (mkj p11 (mj p55 (mj p3 p65)))))
      (mkj p7 (mkj p6 p79)) (mkj p1 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03412_0_10 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a10+a11) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a7+(a8+a9))) :=
  Cut.right
  (splice e0 e10 (fun _ _ _ f g =>
    routes (((((f.rt e3).rt e8).rt e9).rt e1.rev).rt e6.rev)
      (((((g.rev.l e7.rev).l e4.rev).l e5.rev).rt e2).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair p73 (mpair p26 (mpair p70 p4))) (mr p60)) p3) (mj (mpair (mpair (mpair (mpair mi p53) p0) ms) mi) mi)))
      (mkj p1 (mkj p1 (mj (mpair p21 mi) mi))) (mkj p7 (mkj p6 p89))))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p44
      (mkj p1 (mj (mpair (mpair p57 mi) ms) mi)) (mj p61 p8)))

end

set_option maxHeartbeats 2000000 in
theorem ex5_03412 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w3,w4,w1,w2] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc out
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e6.j e1).j e2).j e3).j e4).j e5)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0+a7+a8+a9+a10+a11) (a6+a1+a2+a3+a4+a5)
      p16
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 (mr p17)) p7) p55) p7) p0) p7) ms) p3) p47)
      p24
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) (mr p17)) p1) p55) p1) p0) p1) ms) mi))
  have N : a0 ≠ 0 := by
    intro h0
    have h6 : a6 = 0 := Multiset.card_eq_zero.mp (E.symm.trans (by rw [h0, Multiset.card_zero]))
    apply common_start bound hn hp hq
      ((((e1.j e2).j e3).j e4).j e5)
      ((((e7.j e8).j e9).j e10).j e11) _ _
      (out w0 (by rw [hi]; simp))
    · rw [h0, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
    · rw [h6, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
  have M : (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) ≠ 0 := by
    intro he
    apply nq
    apply Multiset.card_eq_zero.mp
    have hh := congrArg Multiset.card he
    simp only [Multiset.card_add, Multiset.card_zero] at hh ⊢
    omega
  have nd : (a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) + I.val).Nodup := reorder hn (by ac_rfl)
  suffices h : Apart J a0 (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) I.val from (h nd).cut hc nd N M
  refine Cut.run (T := I.val) ?_ bound hp hq (by ac_rfl)
  rw [hI]
  exact Cut.triple
    (cut5_03412_0_1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_03412_0_4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_03412_0_7 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_03412_0_10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w3] a7)
variable (e8 : Arc J [w3] [w4] a8)
variable (e9 : Arc J [w4] [w2] a9)
variable (e10 : Arc J [w2] [w1] a10)
variable (e11 : Arc J [w1] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03421_0_1 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a1+(a2+a3)) (({w0}+({w1}+({w2}+({w3}+({w4})))))+(a4+(a5+(a6+(a7+(a8+(a9+(a10+a11)))))))) :=
  Cut.right
  (splice e0 e1.rev (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.l e2.rev).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      p30
      (mkj p6 p101) (mkj p1 p8)))
  (Cut.right
  (splice e0 e2 (fun _ _ _ f g =>
    routes (((((f.rt e9.rev).rt e8.rev).rt e7.rev).rt e1).rt e11)
      (((((g.l e10).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      (mkj p48 (mkj (mpair (mpair p26 (mpair p48 (mpair p3 (mpair (mr p80) p4)))) p54) (mkj (mr p20) (mkj p3 (mkj p0 (mkj p0 mi))))))
      (mkj p6 (mkj p1 (mj (mpair p21 ms) mi))) (mkj p1 p8)))
  (splice e0 e3 (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e9).rt e10).rt e1.rev).rt e6.rev)
      (((((g.rev.l e7.rev).l e4.rev).l e5.rev).rt e2.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair p26 (mpair p48 (mpair p26 p4))) p3) (mr p61)) (mkj p54 (mkj p3 p114))))
      (mkj p1 (mkj p1 p83)) (mkj p6 (mkj p6 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03421_0_4 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a4+(a5+a6)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a7+(a8+(a9+(a10+a11))))) :=
  Cut.right
  (splice e0 e4.rev (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e9).rt e10).rt e1.rev).rt e6.rev)
      (((((g.l e5.rev).rt e7).rt e3.rev).rt e2.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair (mpair p17 p4) p70) (mr p52)) p25) (mr p61)) (mkj p3 (mkj p0 p114))))
      (mkj p1 (mkj p1 p83)) (mkj p6 (mkj p6 (mkj p6 (mkj p1 mi))))))
  (Cut.right
  (splice e0 e5.rev (fun _ _ _ f g =>
    routes (((((f.rt e8.rev).rt e3.rev).rt e10).rt e1.rev).rt e6.rev)
      (((((g.rt e7).rt e4).rt e9).rt e2.rev).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair (mpair p4 p26) p27) p108) p26) (mr p20)) (mkj p3 (mj (mpair (mpair (mpair mi p0) p4) ms) mi))))
      (mkj p1 (mkj p1 p79)) (mkj p6 p101)))
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p33
      (mkj p6 p101) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03421_0_7 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a7+(a8+a9)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a10+a11)) :=
  Cut.right
  (splice e0 e7.rev (fun _ _ _ f g =>
    routes (((((f.rt e1).rt e10.rev).rt e3).rt e8).rt e5)
      (((((g.rev.l e6).rt e4).rt e9).rt e2.rev).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p58) p70) (mr p9)) p17) p73) (mkj p27 (mkj p54 (mkj p3 (mkj p0 ms))))))
      p47 (mkj p6 p81)))
  (Cut.right
  (splice e0 e8.rev (fun _ _ _ f g =>
    routes (((((f.rt e7.rev).rt e1).rt e10.rev).rt e9.rev).rt e5)
      (((((g.rev.l e6).rt e4.rev).rt e3.rev).rt e2.rev).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p1 p27) p58) p70) p3) p108) (mkj p3 (mkj p54 (mkj p0 (mkj p0 ms))))))
      (mj (mpair (mpair (mpair (mpair ms (mr p17)) mi) mi) mi) mi) (mkj p6 p68)))
  (splice e0 e9 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e1.rev).rt e7).rt e8).rt e5)
      (((((g.rev.l e6).rt e4.rev).rt e3.rev).rt e2.rev).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p1 p26) p35) p27) p3) p108) (mkj p3 (mkj p54 (mkj p0 (mkj p0 ms))))))
      (mj (mpair (mpair (mpair (mpair ms p17) p0) mi) mi) mi) (mkj p6 p68))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_03421_0_10 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a10+a11) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a7+(a8+a9))) :=
  Cut.right
  (splice e0 e10 (fun _ _ _ f g =>
    routes (((((f.rt e2).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.l e3.rev).l e4.rev).l e5.rev).rt e1).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 (mr p60)) (mr p20)) p72) p27) (mr p20)) (mkj p3 (mkj p54 p34))))
      (mkj p1 (mj (mpair (mpair p21 mi) ms) mi)) (mkj p6 (mkj p1 p89))))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p44
      (mkj p1 (mj (mpair (mpair p21 mi) ms) mi)) (mj p61 p8)))

end

set_option maxHeartbeats 2000000 in
theorem ex5_03421 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w3,w4,w2,w1] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc out
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e6.j e1).j e2).j e3).j e4).j e5)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0+a7+a8+a9+a10+a11) (a6+a1+a2+a3+a4+a5)
      p16
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 (mr p17)) p7) p55) p7) p3) p7) ms) p3) p47)
      p24
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) (mr p17)) p1) p55) p1) p3) p1) ms) mi))
  have N : a0 ≠ 0 := by
    intro h0
    have h6 : a6 = 0 := Multiset.card_eq_zero.mp (E.symm.trans (by rw [h0, Multiset.card_zero]))
    apply common_start bound hn hp hq
      ((((e1.j e2).j e3).j e4).j e5)
      ((((e7.j e8).j e9).j e10).j e11) _ _
      (out w0 (by rw [hi]; simp))
    · rw [h0, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
    · rw [h6, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
  have M : (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) ≠ 0 := by
    intro he
    apply nq
    apply Multiset.card_eq_zero.mp
    have hh := congrArg Multiset.card he
    simp only [Multiset.card_add, Multiset.card_zero] at hh ⊢
    omega
  have nd : (a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) + I.val).Nodup := reorder hn (by ac_rfl)
  suffices h : Apart J a0 (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) I.val from (h nd).cut hc nd N M
  refine Cut.run (T := I.val) ?_ bound hp hq (by ac_rfl)
  rw [hI]
  exact Cut.triple
    (cut5_03421_0_1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_03421_0_4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_03421_0_7 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_03421_0_10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w4] a7)
variable (e8 : Arc J [w4] [w2] a8)
variable (e9 : Arc J [w2] [w3] a9)
variable (e10 : Arc J [w3] [w1] a10)
variable (e11 : Arc J [w1] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_04231_0_1 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a1+(a2+a3)) (({w0}+({w1}+({w2}+({w3}+({w4})))))+(a4+(a5+(a6+(a7+(a8+(a9+(a10+a11)))))))) :=
  Cut.right
  (splice e0 e1.rev (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.l e2.rev).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      p30
      (mkj p6 (mj (mpair (mpair p21 p3) mi) mi)) (mkj p1 p8)))
  (Cut.right
  (splice e0 e2 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e4).rt e7.rev).rt e1).rt e11)
      (((((g.l e10).l e3).l e8).l e5.rev).rt e6.rev)
      (mkj p48 (mkj (mpair (mpair p26 (mpair (mr (ml p41)) (mpair p3 (mpair (mr p80) p4)))) p70) (mkj (mr p20) (mkj p3 (mkj p17 (mkj p0 mi))))))
      (mkj p6 (mkj p1 (mj (mpair p21 mi) mi))) (mkj p1 (mj p20 (mj p6 p28)))))
  (splice e0 e3 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e2).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.l e9.rev).l e4.rev).l e5.rev).rt e1).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair p26 (mpair p48 (mpair (mr (ml p41)) p4))) p27) (mr p61)) (mkj p54 (mj (mpair (mpair (mpair mi p19) ms) ms) mi))))
      (mkj p1 (mj (mpair (mpair (mpair ms p17) mi) mi) mi)) (mkj p6 (mkj p1 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_04231_0_4 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a4+(a5+a6)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a7+(a8+(a9+(a10+a11))))) :=
  Cut.right
  (splice e0 e4 (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e9).rt e10).rt e1.rev).rt e6.rev)
      (((((g.rev.l e7.rev).l e5.rev).rt e3.rev).rt e2.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair p17 (mpair p70 p4)) (mr p52)) p25) (mr p61)) (mkj p3 (mkj p0 p114))))
      (mkj p1 (mkj p1 (mkj p6 (mkj p1 ms)))) (mkj p6 (mkj p6 (mkj p6 p28)))))
  (Cut.right
  (splice e0 e5.rev (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e9).rt e10).rt e1.rev).rt e6.rev)
      (((((g.rt e7).rt e4.rev).rt e3.rev).rt e2.rev).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair (mpair p4 p26) p27) (mr p52)) p25) (mr p61)) (mkj p3 (mkj p0 p114))))
      (mkj p1 (mkj p1 (mkj p6 (mkj p1 ms)))) (mkj p6 (mj (mpair (mpair p21 p3) ms) mi))))
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p33
      (mkj p6 (mj (mpair (mpair p21 p3) mi) mi)) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_04231_0_7 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a7+(a8+a9)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a10+a11)) :=
  Cut.right
  (splice e0 e7.rev (fun _ _ _ f g =>
    routes (((((f.rt e1).rt e10.rev).rt e9.rev).rt e8.rev).rt e5)
      (((((g.rev.l e6).rt e4.rev).rt e3.rev).rt e2.rev).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p58) p70) p55) p3) p108) (mkj p3 (mkj p54 (mkj p0 (mkj p0 ms))))))
      (mj (mpair (mpair (mpair p21 mi) p0) mi) mi) (mkj p6 p68)))
  (Cut.right
  (splice e0 e8 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e1.rev).rt e7).rt e5)
      (((((g.rev.l e6).rt e4.rev).rt e3.rev).rt e2.rev).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p62 p70) p58) p3) p108) (mkj p3 (mkj p54 (mkj p0 (mkj p0 ms))))))
      (mkj p61 (mkj p1 p83)) (mkj p6 p68)))
  (splice e0 e9 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e2).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.l e3.rev).l e4.rev).l e5.rev).rt e1).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p1 p26) (mr (ml p60))) p3) p3) (mr p20)) (mkj p3 (mkj p54 p34))))
      (mkj p1 (mj (mpair (mpair (mpair ms p17) mi) mi) mi)) (mkj p6 (mkj p1 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_04231_0_10 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a10+a11) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+a3)))+(a4+(a5+a6)))+(a7+(a8+a9))) :=
  Cut.right
  (splice e0 e10 (fun _ _ _ f g =>
    routes (((((f.rt e2).rt e9).rt e4).rt e7.rev).rt e6.rev)
      (((((g.l e3).l e8).l e5.rev).rt e1).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair p73 (mpair p108 (mpair (mr (ml p52)) p4))) p58) p3) (mj (mpair (mpair (mpair (mpair mi p1) p3) p1) ms) mi)))
      (mkj p1 (mj (mpair (mpair p21 mi) mi) mi)) (mkj p6 (mkj p1 (mj p19 p69)))))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p44
      (mkj p1 (mj (mpair (mpair p21 p0) mi) mi)) (mj p61 p8)))

end

set_option maxHeartbeats 2000000 in
theorem ex5_04231 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w4,w2,w3,w1] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc out
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e6.j e1).j e2).j e3).j e4).j e5)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0+a7+a8+a9+a10+a11) (a6+a1+a2+a3+a4+a5)
      p16
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p11) p7) p17) p7) p3) p7) ms) p3) p47)
      p24
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p11) p1) p17) p1) p3) p1) ms) mi))
  have N : a0 ≠ 0 := by
    intro h0
    have h6 : a6 = 0 := Multiset.card_eq_zero.mp (E.symm.trans (by rw [h0, Multiset.card_zero]))
    apply common_start bound hn hp hq
      ((((e1.j e2).j e3).j e4).j e5)
      ((((e7.j e8).j e9).j e10).j e11) _ _
      (out w0 (by rw [hi]; simp))
    · rw [h0, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
    · rw [h6, hi]
      simp only [list_step, Multiset.coe_nil, add_zero, zero_add]
      ac_rfl
  have M : (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) ≠ 0 := by
    intro he
    apply nq
    apply Multiset.card_eq_zero.mp
    have hh := congrArg Multiset.card he
    simp only [Multiset.card_add, Multiset.card_zero] at hh ⊢
    omega
  have nd : (a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) + I.val).Nodup := reorder hn (by ac_rfl)
  suffices h : Apart J a0 (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + a11)))))))))) I.val from (h nd).cut hc nd N M
  refine Cut.run (T := I.val) ?_ bound hp hq (by ac_rfl)
  rw [hI]
  exact Cut.triple
    (cut5_04231_0_1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_04231_0_4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (Cut.triple
    (cut5_04231_0_7 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_04231_0_10 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w0] a6)
variable (e7 : Arc J [w0] [w4] a7)
variable (e8 : Arc J [w4] [w3] a8)
variable (e9 : Arc J [w3] [w2] a9)
variable (e10 : Arc J [w2] [w1] a10)
variable (e11 : Arc J [w1] [] a11)

include e0 e1 e2 e3 e4 e5 e7 e11 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_04321_1_ :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a2+a3+a4) (a1+a5) (a7+a11) (({w0}+({w1}+({w2}+({w3}+({w4})))))+a0+a2+a3+a4) :=
  Cut.left
  (Cut.right
  (splice e1 e7 (fun _ _ _ f g =>
    routes (((((g.ls e0).rs e2).rs e3).rs e4).rt e5)
      (((((f.ls e0).rs e4.rev).rs e3.rev).rs e2.rev).rt e11)
      (mkj p54 (mj (mpair p4 p0) mi))
      (mj (mpair (mpair (mpair p86 p4) p1) ms) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml p36) ms) (ml (ml p20))) ms) p52) ms) p4) ms) mi)))
  (splice e1 e11.rev (fun _ _ _ f g =>
    routes (((((g.rev.ls e2.rev).ls e3.rev).ls e4.rev).l e7).ls e0)
      (((((f.ls e0).rs e2).rs e3).rs e4).rt e5)
      (mkj p54 (mj p51 mi))
      (mj (ml p36) (mj (ml (ml (ml p20))) p97)) (mj (mpair (mpair (mpair p86 p4) p1) ms) mi))))
  (Cut.right
  (splice e5 e7.rev (fun _ _ _ f g =>
    routes (((((f.rev.ls e0).rs e4.rev).rs e3.rev).rs e2.rev).rt e11)
      (((((g.ls e4).ls e3).ls e2).l e1).ls e0)
      (mkj p54 (mj p62 ms))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml p36) ms) (ml (ml p20))) ms) p52) ms) p4) ms) mi) (mj (ml p36) (mj (ml p5) (mj p36 (mj p2 p23))))))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((g.ls e2.rev).ls e3.rev).ls e4.rev).l e7).ls e0)
      (((((f.ls e4).ls e3).ls e2).l e1).ls e0)
      (mkj p54 (mj p51 ms))
      (mj (ml p36) (mj (ml (ml (ml p20))) p97)) (mj (ml p36) (mj (ml p5) (mj p36 (mj p2 p23)))))))

end

set_option maxHeartbeats 4000000 in
theorem ex5_04321 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w0,w4,w3,w2,w1] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : a0.card = a6.card := by
    exact match_size bound hs hl hr a0 a6
      (((((e5.rev.j e4.rev).j e3.rev).j e2.rev).j e1.rev).j e6.rev)
      (((((e0.j e7).j e8).j e9).j e10).j e11)
      (a0 + (a7 + (a8 + (a9 + (a10 + a11))))) (a5 + (a4 + (a3 + (a2 + (a1 + a6)))))
      p104
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p11) p7) p55) p7) p3) p7) ms) p3) (mj p61 p8))
      (mkj p12 (mm (mkj p0 (mkj p1 p18)) mi))
      (mkj p12 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p57 p1) p11) p1) p55) p1) p3) p1) ms) mi))
  have E1 : (a1 + a5).card = (a7 + a11).card := by
    exact match_size bound hs hl hr (a1 + a5) (a7 + a11)
      (((((e0.j e7).j e4.rev).j e3.rev).j e2.rev).j e11)
      (((((e5.rev.j e8).j e9).j e10).j e1.rev).j e6.rev)
      (a5 + (a8 + (a9 + (a10 + (a1 + a6))))) (a0 + (a7 + (a4 + (a3 + (a2 + a11)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p11) (ml p41)) p55) (ml p7)) p3) p110) ms) (mr p11)) (mj p4 (mj p17 (mj p17 (mj p3 mi)))))
      (mkj (ml (mpair p1 (mpair p17 (mpair p41 (mpair p7 (mpair p6 (mr p11))))))) (mkj p6 (mkj p0 (mkj p12 (mkj p0 (mkj p20 (mkj p0 (mkj p19 (mkj p0 (mkj p4 mi))))))))))
      (mkj (ml (ml (mr (mpair mi p55)))) (mkj p3 (mkj p7 (mj (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair p1 p0)) ms) p55) p19) p3) p4) ms) mi))))
      (mkj (ml (ml (mr (mpair mi p55)))) (mkj p12 (mkj p6 (mkj p0 (mkj p6 (mj (mpair (mpair (mpair (mpair (mpair ms p55) p1) p3) p1) ms) mi))))))
  have E2 : a2.card = a10.card := by
    exact match_size bound hs hl hr a2 a10
      (((((e0.j e1).j e10.rev).j e3).j e4).j e5)
      (((((e6.j e7).j e8).j e9).j e2.rev).j e11)
      (a6 + (a7 + (a8 + (a9 + (a2 + a11))))) (a0 + (a1 + (a10 + (a3 + (a4 + a5)))))
      (mkj (ml (mpair p0 (mpair p0 (mpair p0 (mpair p0 (mpair p7 p3)))))) (mj (mpair (mpair (mpair (mpair (mpair (mpair p76 p4) p0) p1) p0) p1) ms) mi))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p11) p6) p55) p6) p3) (ml p7)) ms) p3) p74)
      p84
      (mj (mpair (mpair (mpair (ml (mpair (mpair (mpair (mpair (mpair (mpair (mpair p1 p0) p1) p11) p1) p55) p1) p3)) ms) ms) ms) mi)
  have E3 : a3.card = a9.card := by
    exact match_size bound hs hl hr a3 a9
      (((((e0.j e1).j e2).j e9.rev).j e4).j e5)
      (((((e6.j e7).j e8).j e3.rev).j e10).j e11)
      (a6 + (a7 + (a8 + (a3 + (a10 + a11))))) (a0 + (a1 + (a2 + (a9 + (a4 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p80) p0) p110) ms) p4) (mj p0 p98))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p11) p6) p55) (ml p41)) p3) p7) ms) p3) (mj p1 p74))
      p45
      (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair (mpair (mpair (mpair p1 p0) p1) p11) p1) p55)) ms) p3) p6) ms) ms) mi)
  have E4 : a4.card = a8.card := by
    exact match_size bound hs hl hr a4 a8
      (((((e0.j e1).j e2).j e3).j e8.rev).j e5)
      (((((e6.j e7).j e4.rev).j e9).j e10).j e11)
      (a6 + (a7 + (a4 + (a9 + (a10 + a11))))) (a0 + (a1 + (a2 + (a3 + (a8 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p12) p0) p41) ms) p4) p98)
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 (mpair p1 (mpair (mr p17) p4)))))) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair p66 p11) p1) p55) p1) p3) p1) ms) mi))
      p46
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair (mpair p1 p0) p1) p11)) ms) p55) p6) p3) p6) ms) ms) mi)
  refine family5 bound hc hn hp np
    (M0 := Arc J [] [w0]) E0 e0 e6
    (M1 := fun r => r = (a1+a5) ∨ r = (a7+a11)) E1 (.inl rfl) (.inr rfl)
    (M2 := Arc J [w1] [w2]) E2 e2 e10.rev
    (M3 := Arc J [w2] [w3]) E3 e3 e9.rev
    (M4 := Arc J [w3] [w4]) E4 e4 e8.rev
    (mj p5 (mj p5 (mj p53 (mj p4 ms)))) (mj p5 (mj p5 (mj ms (mj ms ms)))) ?_ ?_ ?_ ?_ ?_
  · intro r1 r2 r3 r4 f1 f2 f3 f4
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e0 e6 (fun _ _ _ f g =>
          routes (((((f.rs e1).rs f2).rs f3).rs f4).rs e5)
            (((((g.rev.ls e1.rev).ls f2.rev).ls f3.rev).ls f4.rev).ls e5.rev)
            mi
            (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml p5)) p60) (ml p5)) p53) p5) p4) p12) ms) mi) mi) (mkj (mpair (ml (mpair ms (ml (ml p41)))) (mpair (ml (mpair ms (ml p7))) (mpair (ml (mpair ms p6)) (mpair p38 ms)))) ms))
    exact splice e0 e6 (fun _ _ _ f g =>
        routes (((((f.rs e7).rs f4.rev).rs f3.rev).rs f2.rev).rs e11)
          (((((g.rs e7).rs f4.rev).rs f3.rev).rs f2.rev).rs e11)
          mi
          (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml p5)) p60) (ml (ml (ml p20)))) ms) (ml p52)) ms) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml p5)) p60) (ml (ml (ml p20)))) ms) (ml p52)) ms) p53) ms) mi) mi))
  · intro r0 r2 r3 r4 f0 f2 f3 f4
    rw [hI]
    exact bundle5_04321_1_ f0 e1 f2 f3 f4 e5 e7 e11
  · intro r0 r1 r3 r4 f0 f1 f3 f4
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e2 e10.rev (fun _ _ _ f g =>
          routes (((((g.ls e1).ls f0).rs f3).rs f4).rs e5)
            (((((f.ls e1).ls f0).rs f3).rs f4).rs e5)
            p23
            (mkj (ml p52) p88) (mkj (ml p52) p88))
    exact splice e2 e10.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls f3.rev).ls f4.rev).ls e7).ls f0).rs e11)
          (((((f.rev.ls f3.rev).ls f4.rev).ls e7).ls f0).rs e11)
          p23
          (mkj (ml p52) (mkj (ml (ml p60)) (mj (ml p36) (mj (ml (ml (ml (mpair ms p3)))) p40)))) (mkj (ml p52) (mkj (ml (ml p60)) (mj (ml p36) (mj (ml (ml (ml (mpair ms p3)))) p40)))))
  · intro r0 r1 r2 r4 f0 f1 f2 f4
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e3 e9.rev (fun _ _ _ f g =>
          routes (((((g.ls f2).ls e1).ls f0).rs f4).rs e5)
            (((((f.ls f2).ls e1).ls f0).rs f4).rs e5)
            p23
            (mkj (ml p52) p94) (mkj (ml p52) p94))
    exact splice e3 e9.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls f4.rev).ls e7).ls f0).rs f2.rev).rs e11)
          (((((f.rev.ls f4.rev).ls e7).ls f0).rs f2.rev).rs e11)
          p23
          (mkj (ml p52) (mj (mpair (mpair (mpair (ml p36) (mpair (ml (ml (ml (mpair ms p55)))) (mpair (ml (mpair ms p19)) ms))) p4) ms) mi)) (mkj (ml p52) (mj (mpair (mpair (mpair (ml p36) (mpair (ml (ml (ml (mpair ms p55)))) (mpair (ml (mpair ms p19)) ms))) p4) ms) mi)))
  · intro r0 r1 r2 r3 f0 f1 f2 f3
    rw [hI]
    rcases f1 with rfl|rfl
    · exact splice e4 e8.rev (fun _ _ _ f g =>
          routes (((((g.ls f3).ls f2).ls e1).ls f0).rs e5)
            (((((f.ls f3).ls f2).ls e1).ls f0).rs e5)
            p23
            (mkj (ml p52) (mj (mpair (ml p36) p56) mi)) (mkj (ml p52) (mj (mpair (ml p36) p56) mi)))
    exact splice e4 e8.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls e7).ls f0).rs f3.rev).rs f2.rev).rs e11)
          (((((f.rev.ls e7).ls f0).rs f3.rev).rs f2.rev).rs e11)
          p23
          (mkj (ml p52) (mj (mpair (mpair (mpair (mpair (mpair (ml p36) (mpair (ml (ml (ml (mpair ms p55)))) ms)) p52) ms) p4) ms) mi)) (mkj (ml p52) (mj (mpair (mpair (mpair (mpair (mpair (ml p36) (mpair (ml (ml (ml (mpair ms p55)))) ms)) p52) ms) p4) ms) mi)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w1] a6)
variable (e7 : Arc J [w1] [w0] a7)
variable (e8 : Arc J [w0] [w2] a8)
variable (e9 : Arc J [w2] [w4] a9)
variable (e10 : Arc J [w4] [w3] a10)
variable (e11 : Arc J [w3] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e8 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_10243_0_3 :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+a1+(a3+a5)+a4) (a0+a2) (a6+a8) (({w0}+({w1}+({w2}+({w3}+({w4})))))+a1+(a3+a5)+a4) :=
  Cut.left
  (Cut.right
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rs e1.rev).rt e8).rs e3).rs e4).rs e5)
      (((((g.rev.ls e1.rev).l e2.rev).ls e3.rev).ls e4.rev).ls e5.rev)
      (mkj p54 (mj p62 ms))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p60) p53) p12) p12) p6) p12) ms) mi) mi) (mj (ml (ml (mpair p3 (ml p61)))) (mj (ml (mpair ms (ml p20))) (mj (ml (mpair ms p19)) (mj p53 p23))))))
  (splice e0 e8.rev (fun _ _ _ f g =>
    routes (((((f.rs e1).rt e2).rs e3).rs e4).rs e5)
      (((((g.ls e3.rev).ls e4.rev).ls e5.rev).rs e1).rt e6.rev)
      (mkj p54 (mj (mpair p1 p0) mi))
      (mj (mpair (mpair (mpair (mpair (mpair p77 p12) p6) p12) ms) mi) mi) (mkj (ml p60) (mkj p9 (mkj p5 (mj (ml (ml (mpair p3 p19))) p40)))))))
  (Cut.right
  (splice e2 e6.rev (fun _ _ _ f g =>
    routes (((((g.ls e1).l e0).rs e3).rs e4).rs e5)
      (((((f.ls e1).l e8.rev).ls e3.rev).ls e4.rev).ls e5.rev)
      (mkj p54 (mj (mpair p0 p4) ms))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (ml p5) p67) p12) p6) p12) ms) mi) mi) (mj (ml (ml (mpair p3 (ml p61)))) (mj (ml (mpair ms (ml p20))) (mj (ml (mpair ms p19)) (mj p12 p23))))))
  (splice e2 e8 (fun _ _ _ f g =>
    routes (((((f.ls e1).l e0).rs e3).rs e4).rs e5)
      (((((g.rev.ls e3.rev).ls e4.rev).ls e5.rev).rs e1).rt e6.rev)
      (mkj p54 (mj (mpair p0 p1) mi))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (ml p5) p67) p12) p6) p12) ms) mi) mi) (mkj (ml p60) (mkj p9 (mkj p5 (mj (ml (ml (mpair p3 p19))) p40)))))))

include e0 e1 e2 e4 e6 e8 e9 e11 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_10243_0_9 :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+a1+(a9+a11)+a4) (a0+a2) (a6+a8) (({w0}+({w1}+({w2}+({w3}+({w4})))))+a1+(a9+a11)+a4) :=
  Cut.left
  (Cut.right
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rs e1.rev).rt e8).rs e9).rs e4.rev).rs e11)
      (((((g.rs e1).rt e2).rs e9).rs e4.rev).rs e11)
      (mkj p54 (mj p62 mi))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p60) p53) p12) p12) p6) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair p77 p12) p6) p53) ms) mi) mi)))
  (splice e0 e8.rev (fun _ _ _ f g =>
    routes (((((f.rs e1).rt e2).rs e9).rs e4.rev).rs e11)
      (((((g.rev.ls e1.rev).l e6).rs e9).rs e4.rev).rs e11)
      (mkj p54 (mj (mpair p1 p0) ms))
      (mj (mpair (mpair (mpair (mpair (mpair p77 p12) p6) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (ml p60) p67) p12) p6) p53) ms) mi) mi))))
  (Cut.right
  (splice e2 e6.rev (fun _ _ _ f g =>
    routes (((((g.ls e1).l e0).rs e9).rs e4.rev).rs e11)
      (((((f.rev.rs e1.rev).rt e8).rs e9).rs e4.rev).rs e11)
      (mkj p54 (mj (mpair p0 p4) mi))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (ml p5) p67) p12) p6) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p60) p53) p12) p12) p6) p53) ms) mi) mi)))
  (splice e2 e8 (fun _ _ _ f g =>
    routes (((((f.ls e1).l e0).rs e9).rs e4.rev).rs e11)
      (((((g.ls e1.rev).l e6).rs e9).rs e4.rev).rs e11)
      (mkj p54 (mj (mpair p0 p1) ms))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (ml p5) p67) p12) p6) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (ml p60) p67) p12) p6) p53) ms) mi) mi))))

include e0 e1 e2 e3 e4 e5 e9 e11 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_10243_2_0 :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+(a0+a2)+a1+a4) (a3+a5) (a9+a11) (({w0}+({w1}+({w2}+({w3}+({w4})))))+(a0+a2)+a1+a4) :=
  Cut.left
  (Cut.right
  (splice e3 e9 (fun _ _ _ f g =>
    routes (((((g.ls e2).ls e1).ls e0).rs e4).rt e5)
      (((((f.ls e2).ls e1).ls e0).rs e4.rev).rt e11)
      (mkj p54 (mj (mpair p4 p0) mi))
      (mj (mpair (mpair (mpair (ml (ml p38)) (mpair (ml p43) (mpair p2 ms))) p1) ms) mi) (mj (mpair (mpair (mpair (ml (ml p38)) (mpair (ml p43) (mpair p2 ms))) p4) ms) mi)))
  (splice e3 e11.rev (fun _ _ _ f g =>
    routes (((((g.rev.ls e4.rev).l e9).ls e2).ls e1).ls e0)
      (((((f.ls e2).ls e1).ls e0).rs e4).rt e5)
      (mkj p54 (mj p51 mi))
      (mj (ml (ml p38)) (mj (ml p43) (mj p2 (mj p53 p23)))) (mj (mpair (mpair (mpair (ml (ml p38)) (mpair (ml p43) (mpair p2 ms))) p1) ms) mi))))
  (Cut.right
  (splice e5 e9.rev (fun _ _ _ f g =>
    routes (((((f.rev.ls e2).ls e1).ls e0).rs e4.rev).rt e11)
      (((((g.ls e4).l e3).ls e2).ls e1).ls e0)
      (mkj p54 (mj p62 ms))
      (mj (mpair (mpair (mpair (ml (ml p38)) (mpair (ml p43) (mpair p2 ms))) p4) ms) mi) (mj (ml (ml p38)) (mj (ml p43) (mj p2 (mj p12 p23))))))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((g.ls e4.rev).l e9).ls e2).ls e1).ls e0)
      (((((f.ls e4).l e3).ls e2).ls e1).ls e0)
      (mkj p54 (mj p51 ms))
      (mj (ml (ml p38)) (mj (ml p43) (mj p2 (mj p53 p23)))) (mj (ml (ml p38)) (mj (ml p43) (mj p2 (mj p12 p23)))))))

include e1 e3 e4 e5 e6 e8 e9 e11 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_10243_2_6 :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+(a6+a8)+a1+a4) (a3+a5) (a9+a11) (({w0}+({w1}+({w2}+({w3}+({w4})))))+(a6+a8)+a1+a4) :=
  Cut.left
  (Cut.right
  (splice e3 e9 (fun _ _ _ f g =>
    routes (((((g.rev.ls e4.rev).l e5.rev).rs e8.rev).rs e1).rs e6.rev)
      (((((f.ls e8).ls e1.rev).ls e6).rs e4.rev).rt e11)
      (mkj p54 (mj (mpair p0 p4) mi))
      (mkj p60 (mkj (ml p60) (mkj p53 (mkj p5 (mkj p53 (mkj p12 (mj p53 p23))))))) (mj (mpair (mpair (mpair (ml (ml p93)) (mpair (ml p43) (mpair p2 ms))) p4) ms) mi)))
  (splice e3 e11.rev (fun _ _ _ f g =>
    routes (((((f.rev.ls e4.rev).l e5.rev).rs e8.rev).rs e1).rs e6.rev)
      (((((g.rev.ls e4.rev).l e9).ls e8).ls e1.rev).ls e6)
      (mkj p54 (mj (mpair p0 p1) ms))
      (mkj p60 (mkj (ml p60) (mkj p53 (mkj p5 (mkj p53 (mkj p12 (mj p53 p23))))))) (mj (ml (ml p93)) (mj (ml p43) (mj p2 (mj p53 p23)))))))
  (Cut.right
  (splice e5 e9.rev (fun _ _ _ f g =>
    routes (((((g.rev.rs e4.rev).rt e3.rev).rs e8.rev).rs e1).rs e6.rev)
      (((((f.rev.ls e8).ls e1.rev).ls e6).rs e4.rev).rt e11)
      (mkj p54 (mj (mpair p4 p0) mi))
      (mkj p60 (mkj (ml p60) (mkj p53 (mkj p5 (mkj p53 (mj (mpair (mpair (mpair ms p19) ms) ms) mi)))))) (mj (mpair (mpair (mpair (ml (ml p93)) (mpair (ml p43) (mpair p2 ms))) p4) ms) mi)))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((g.rev.rs e4).rt e9.rev).rs e8.rev).rs e1).rs e6.rev)
      (((((f.ls e4).l e3).ls e8).ls e1.rev).ls e6)
      (mkj p54 (mj p37 ms))
      (mkj p60 (mkj (ml p60) (mkj p53 (mkj p5 (mkj p53 (mj (mpair (mpair (mpair ms p6) ms) ms) mi)))))) (mj (ml (ml p93)) (mj (ml p43) (mj p2 (mj p12 p23)))))))

end

set_option maxHeartbeats 4000000 in
theorem ex5_10243 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w1,w0,w2,w4,w3] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : (a0 + a2).card = (a6 + a8).card := by
    exact match_size bound hs hl hr (a0 + a2) (a6 + a8)
      (((((e5.rev.j e4.rev).j e3.rev).j e8.rev).j e1).j e6.rev)
      (((((e0.j e7.rev).j e2).j e9).j e10).j e11)
      (a0 + (a7 + (a2 + (a9 + (a10 + a11))))) (a5 + (a4 + (a3 + (a8 + (a1 + a6)))))
      (mkj (ml (mpair p1 (mpair p17 (mpair p6 p55)))) (mkj p6 (mkj p17 (mkj p12 (mkj p0 (mkj p4 (mkj p0 (mkj p1 (mkj p0 (mkj p1 mi))))))))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p0) p110) p0) p41) p3) p41) ms) p55) (mj p20 (mj p19 (mj p4 (mj p3 mi)))))
      (mkj (ml (ml (mpair mi p0))) (mkj p0 (mkj p7 (mkj p12 (mkj p6 (mm (mkj p0 (mkj p1 (mkj p0 (mkj p1 mi)))) mi))))))
      (mkj (ml (ml (mpair mi p0))) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p0 p6) p12) p6) ms) p0) p1) p3) p1) ms) mi))
  have E1 : a1.card = a7.card := by
    exact match_size bound hs hl hr a1 a7
      (((((e0.j e7.rev).j e2).j e3).j e4).j e5)
      (((((e6.j e1.rev).j e8).j e9).j e10).j e11)
      (a6 + (a1 + (a8 + (a9 + (a10 + a11))))) (a0 + (a7 + (a2 + (a3 + (a4 + a5)))))
      p32
      (mkj (ml (mpair p1 (mpair p17 p4))) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p6 p17) p1) p0) p1) p0) p1) p3) p1) ms) mi))
      p29
      (mkj p110 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair p1 p17)) ms) p0) p1) p0) p1) p3) p1) ms) mi))
  have E2 : (a3 + a5).card = (a9 + a11).card := by
    exact match_size bound hs hl hr (a3 + a5) (a9 + a11)
      (((((e0.j e1).j e2).j e9).j e4.rev).j e11)
      (((((e5.rev.j e10).j e3.rev).j e8.rev).j e7.rev).j e6.rev)
      (a5 + (a10 + (a3 + (a8 + (a7 + a6))))) (a0 + (a1 + (a2 + (a9 + (a4 + a11)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p80) p3) p110) ms) (mr p11)) (mj p4 (mj p11 (mm mi p65))))
      (mkj (ml (mpair p1 (mpair p1 (mpair p1 (mpair (mr (mr p17)) (mpair p6 (mr p11))))))) (mkj p6 (mkj p17 (mkj p6 (mkj p0 (mkj p6 (mkj p0 (mkj p12 (mkj p0 (mkj p4 mi))))))))))
      (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair p13 p1) p0)) p0) p19) p110) p4) ms) mi)
      (mkj (ml (ml (mr (mr (mr (mpair mi ms)))))) (mkj p12 (mkj p7 (mkj p12 (mkj p6 (mkj p12 (mkj p6 (mkj p0 (mkj p6 (mkj p1 ms))))))))))
  have E3 : a4.card = a10.card := by
    exact match_size bound hs hl hr a4 a10
      (((((e0.j e1).j e2).j e3).j e10.rev).j e5)
      (((((e6.j e7).j e8).j e9).j e4.rev).j e11)
      (a6 + (a7 + (a8 + (a9 + (a4 + a11))))) (a0 + (a1 + (a2 + (a3 + (a10 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p12) p0) (ml (mr (mr (mr p17))))) ms) p4) (mj p0 (mj p0 p98)))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p6 p17) p6) p0) p6) p0) p6) p3) (ml p80)) ms) p3) (mj p1 (mj p1 p74)))
      p46
      (mj (mpair (mpair (mpair (ml (mpair (mpair (mpair (mpair (mpair (mpair (mpair p1 p17) p1) p0) p1) p0) p1) p3)) ms) ms) ms) mi)
  refine family4 bound hc hn hp np
    (M0 := fun r => r = (a0+a2) ∨ r = (a6+a8)) E0 (.inl rfl) (.inr rfl)
    (M1 := Arc J [w0] [w1]) E1 e1 e7.rev
    (M2 := fun r => r = (a3+a5) ∨ r = (a9+a11)) E2 (.inl rfl) (.inr rfl)
    (M3 := Arc J [w3] [w4]) E3 e4 e10.rev
    (mj p5 (mj p53 p74)) (mj p5 (mj p53 p74)) ?_ ?_ ?_ ?_
  · intro r1 r2 r3 f1 f2 f3
    rw [hI]
    rcases f2 with rfl|rfl
    · exact bundle5_10243_0_3 e0 f1 e2 e3 f3 e5 e6 e8
    exact bundle5_10243_0_9 e0 f1 e2 f3 e6 e8 e9 e11
  · intro r0 r2 r3 f0 f2 f3
    rw [hI]
    rcases f0 with rfl|rfl
    · rcases f2 with rfl|rfl
      · exact splice e1 e7.rev (fun _ _ _ f g =>
            routes (((((g.ls e0).rs e2).rs e3).rs f3).rs e5)
              (((((f.ls e0).rs e2).rs e3).rs f3).rs e5)
              p23
              (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (ml p38)) ms) p5) p53) p12) p6) p12) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (ml p38)) ms) p5) p53) p12) p6) p12) ms) mi) mi))
      exact splice e1 e7.rev (fun _ _ _ f g =>
          routes (((((g.ls e0).rs e2).rs e9).rs f3.rev).rs e11)
            (((((f.ls e0).rs e2).rs e9).rs f3.rev).rs e11)
            p23
            (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (ml p38)) ms) p5) p53) p12) p6) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (ml p38)) ms) p5) p53) p12) p6) p53) ms) mi) mi))
    rcases f2 with rfl|rfl
    · exact splice e1 e7.rev (fun _ _ _ f g =>
          routes (((((g.ls e8.rev).ls e3.rev).ls f3.rev).ls e5.rev).rs e6.rev)
            (((((f.ls e8.rev).ls e3.rev).ls f3.rev).ls e5.rev).rs e6.rev)
            p23
            (mkj p60 (mkj (ml p60) (mj (ml (ml (mpair p3 (ml p20)))) p97))) (mkj p60 (mkj (ml p60) (mj (ml (ml (mpair p3 (ml p20)))) p97))))
    exact splice e1 e7.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls e6).rs e8).rs e9).rs f3.rev).rs e11)
          (((((f.rev.ls e6).rs e8).rs e9).rs f3.rev).rs e11)
          p23
          (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (ml p93)) ms) p5) p53) p12) p6) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (ml p93)) ms) p5) p53) p12) p6) p53) ms) mi) mi))
  · intro r0 r1 r3 f0 f1 f3
    rw [hI]
    rcases f0 with rfl|rfl
    · exact bundle5_10243_2_0 e0 f1 e2 e3 f3 e5 e9 e11
    exact bundle5_10243_2_6 f1 e3 f3 e5 e6 e8 e9 e11
  · intro r0 r1 r2 f0 f1 f2
    rw [hI]
    rcases f0 with rfl|rfl
    · rcases f2 with rfl|rfl
      · exact splice e4 e10.rev (fun _ _ _ f g =>
            routes (((((g.ls e3).ls e2).ls f1).ls e0).rs e5)
              (((((f.ls e3).ls e2).ls f1).ls e0).rs e5)
              p23
              (mkj p19 (mj (mpair (ml (ml p38)) (mpair (ml p43) (mpair p2 (mpair (ml p21) ms)))) mi)) (mkj p19 (mj (mpair (ml (ml p38)) (mpair (ml p43) (mpair p2 (mpair (ml p21) ms)))) mi)))
      exact splice e4 e10.rev (fun _ _ _ f g =>
          routes (((((g.rev.ls e9).ls e2).ls f1).ls e0).rs e11)
            (((((f.rev.ls e9).ls e2).ls f1).ls e0).rs e11)
            p23
            (mkj p19 (mj (mpair (ml (ml p38)) (mpair (ml p43) p113)) mi)) (mkj p19 (mj (mpair (ml (ml p38)) (mpair (ml p43) p113)) mi)))
    rcases f2 with rfl|rfl
    · exact splice e4 e10.rev (fun _ _ _ f g =>
          routes (((((g.rev.ls e5.rev).rs e3.rev).rs e8.rev).rs f1).rs e6.rev)
            (((((f.rev.ls e5.rev).rs e3.rev).rs e8.rev).rs f1).rs e6.rev)
            p23
            (mkj p60 (mkj (ml p60) (mkj p53 (mkj p5 (mkj p53 (mkj p12 (mkj p6 (mkj p12 p23)))))))) (mkj p60 (mkj (ml p60) (mkj p53 (mkj p5 (mkj p53 (mkj p12 (mkj p6 (mkj p12 p23)))))))))
    exact splice e4 e10.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls e9).ls e8).ls f1.rev).ls e6).rs e11)
          (((((f.rev.ls e9).ls e8).ls f1.rev).ls e6).rs e11)
          p23
          (mkj p19 (mj (mpair (ml (ml p93)) (mpair (ml p43) p113)) mi)) (mkj p19 (mj (mpair (ml (ml p93)) (mpair (ml p43) p113)) mi)))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w1] a6)
variable (e7 : Arc J [w1] [w0] a7)
variable (e8 : Arc J [w0] [w3] a8)
variable (e9 : Arc J [w3] [w4] a9)
variable (e10 : Arc J [w4] [w2] a10)
variable (e11 : Arc J [w2] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_0_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a6+(a7+a8)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+(a3+(a4+a5)))))+(a9+(a10+a11))) :=
  Cut.right
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p78
      (mj (mpair (mpair (mpair p57 mi) p0) ms) mi) (mj p61 p8)))
  (Cut.right
  (splice e0 e7 (fun _ _ _ f g =>
    routes (((((f.rt e1).rt e2).rt e3).rt e9).rt e5)
      (((((g.l e6).rt e8).rt e4).rt e10).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair (mpair p27 p4) p3) (mr p41)) (mr p17)) p55) (mj (mpair (mpair (mpair (mpair mi p1) p1) p1) ms) mi)))
      p47 (mj (mpair (mpair (mpair (mpair p6 ms) mi) p0) ms) mi)))
  (splice e0 e8.rev (fun _ _ _ f g =>
    routes (((((f.rt e7.rev).rt e2).rt e3).rt e9).rt e5)
      (((((g.rev.l e1.rev).l e6).rt e4).rt e10).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p62 p26) p26) p70) (mr p52)) (mj (mpair (mpair (mpair p3 (mpair p54 mi)) mi) mi) mi)))
      p47 (mj (mpair (mpair (mpair p6 p14) p0) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_0_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a9+(a10+a11)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+(a3+(a4+a5)))))+(a6+(a7+a8))) :=
  Cut.right
  (splice e0 e9 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e3).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.l e4.rev).l e5.rev).rt e1).rt e2).rt e11)
      (mkj p48 (mj (mpair (mpair (mpair (mpair (mpair p1 p17) p73) (mr p20)) p72) p27) (mkj p3 (mkj p17 (mkj p0 p65)))))
      (mkj p6 (mkj p1 (mkj p6 (mkj p1 ms)))) (mkj p7 (mkj p6 (mkj p1 p28)))))
  (Cut.right
  (splice e0 e10 (fun _ _ _ f g =>
    routes (((((f.rt e2.rev).rt e7).rt e8).rt e9).rt e5)
      (((((g.rev.l e1.rev).l e6).rt e4.rev).rt e3.rev).rt e11)
      (mkj p58 (mkj (mpair (mpair (mpair (mpair p26 (mpair p58 p4)) (mr (ml (ml p7)))) (mr p60)) p3) (mkj p25 (mkj p3 p114))))
      (mj (mpair (mpair (mpair (mpair ms p17) p0) mi) mi) mi) (mj (mpair (mpair (mpair p6 p14) p3) ms) mi)))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p87
      (mkj p6 (mkj p1 (mj (mpair p21 ms) mi))) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_1_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a1 (a6+(a7+a8)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a2+(a3+(a4+a5))))+(a9+(a10+a11))) :=
  Cut.right
  (splice e1 e6 (fun _ _ _ f g =>
    routes (((((f.l e0).rt e2).rt e3).rt e9).rt e5)
      (((((g.rt e7).rt e8).rt e4).rt e10).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p48 p1) p48) p48) p70) p25) (mj (mpair (mpair (mpair (mpair mi p0) ms) mi) mi) mi)))
      (mj (mpair p75 mi) mi) (mj (mpair (mpair (mpair p57 mi) p0) ms) mi)))
  (Cut.right
  (splice e1 e7.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e2).rt e3).rt e9).rt e5)
      (((((f.rev.l e6).rt e8).rt e4).rt e10).rt e11)
      (mkj p35 (mkj (mpair (mpair (mpair (mpair (mpair p27 p1) p3) (mr p41)) (mr p17)) p55) (mj (mpair (mpair (mpair (mpair p54 mi) p1) p1) ms) mi)))
      (mj (mpair p75 mi) mi) (mj (mpair (mpair (mpair (mpair p6 ms) mi) p0) ms) mi)))
  (splice e1 e8 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e2).rt e3).rt e9).rt e5)
      (((((f.l e7).l e6).rt e4).rt e10).rt e11)
      (mkj p35 (mkj (mpair (mpair (mpair (mpair p27 p111) (mr p41)) (mr p17)) p55) (mj (mpair (mpair (mpair (mpair p54 mi) p1) p1) ms) mi)))
      (mj (mpair p75 mi) mi) (mj (mpair (mpair (mpair p6 p14) p0) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_1_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a1 (a9+(a10+a11)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a2+(a3+(a4+a5))))+(a6+(a7+a8))) :=
  Cut.right
  (splice e1 e9 (fun _ _ _ f g =>
    routes (((((g.l e8).l e0).rt e2).rt e10.rev).rt e5)
      (((((f.l e7).l e6).rt e4.rev).rt e3.rev).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p48 (mpair (mr p20) p4)) p48) p17) (mr p52)) (mkj p3 (mkj p54 (mkj p0 p59)))))
      p63 (mj (mpair (mpair (mpair p6 p14) p3) ms) mi)))
  (Cut.right
  (splice e1 e10 (fun _ _ _ f g =>
    routes (((((g.l e9).l e8).l e0).rt e2).rt e11)
      (((((f.rev.l e3.rev).l e4.rev).l e5.rev).rt e7.rev).rt e6.rev)
      (mkj p35 (mj (mpair (mpair (mpair p58 (mpair (mr (ml p20)) (mpair p27 p4))) p48) p3) (mkj p17 (mkj p3 p34))))
      (mkj p7 (mkj p6 p31)) (mkj p6 (mkj p1 p89))))
  (splice e1 e11 (fun _ _ _ f g =>
    routes (((((g.l e10).l e9).l e8).l e0).rt e6.rev)
      (((((f.l e7).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      (mkj p35 (mj (mpair (mpair p58 (mpair (mr (ml p20)) (mpair p27 p51))) p17) (mj (mr p20) (mj p72 (mj p27 p59)))))
      (mkj p6 (mj p1 (mj p6 p28))) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_2_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a2 (a6+(a7+a8)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+(a3+(a4+a5)))+(a9+(a10+a11))) :=
  Cut.right
  (splice e2 e6.rev (fun _ _ _ f g =>
    routes (((((g.l e7.rev).l e0).rt e3).rt e9).rt e5)
      (((((f.rev.rt e1.rev).rt e8).rt e4).rt e10).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair p64 (mpair p17 p4)) p26) p70) (mr p52)) (mpair (mpair (mpair (mpair (mpair mi p9) ms) p4) p0) ms)) mi)
      (mj (mpair (mpair p102 mi) mi) mi) (mj (mpair (mpair (mpair p57 mi) p0) ms) mi)))
  (Cut.right
  (splice e2 e7 (fun _ _ _ f g =>
    routes (((((g.l e1).l e0).rt e3).rt e9).rt e5)
      (((((f.l e6).rt e8).rt e4).rt e10).rt e11)
      (mkj (mr p22) (mkj (mpair (mpair (mpair (mpair (mpair p27 p1) p3) p108) (mr p17)) p55) (mkj p72 (mkj p3 (mkj p3 p59)))))
      (mj (mpair (mpair p102 mi) mi) mi) (mj (mpair (mpair (mpair (mpair p6 ms) mi) p0) ms) mi)))
  (splice e2 e8 (fun _ _ _ f g =>
    routes (((((f.l e7.rev).l e0).rt e9).rt e10).rt e11)
      (((((g.rev.l e3.rev).l e4.rev).l e5.rev).rt e1).rt e6.rev)
      (mkj (mr p22) (mj (mpair (mpair (mpair (mpair p35 p111) p70) p70) p27) (mkj p3 (mkj p0 p34))))
      (mj (mpair (mpair p102 p0) ms) mi) (mkj p6 (mkj p1 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_2_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a2 (a9+(a10+a11)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+(a3+(a4+a5)))+(a6+(a7+a8))) :=
  Cut.right
  (splice e2 e9 (fun _ _ _ f g =>
    routes (((((f.l e7.rev).l e0).rt e4.rev).rt e3.rev).rt e11)
      (((((g.rev.l e10).l e5.rev).rt e8.rev).rt e1).rt e6.rev)
      (mkj p35 (mkj (mpair (mpair (mpair (mpair (mr (ml p20)) (mpair p17 p4)) (mr p20)) (mr p9)) p70) (mkj p3 (mj (mpair (mpair p54 (mpair p3 mi)) ms) mi))))
      (mj (mpair (mpair p102 p3) ms) mi) (mkj p6 (mkj p1 (mkj p6 p28)))))
  (Cut.right
  (splice e2 e10 (fun _ _ _ f g =>
    routes (((((f.l e7.rev).l e0).rt e3).rt e9).rt e5)
      (((((g.l e4).l e8).l e1.rev).l e6).rt e11)
      (mkj (mr p22) (mj (mpair (mpair (mpair (mpair p35 (mpair p73 p1)) (mr p60)) p27) (mr p52)) (mkj p3 (mj p17 (mj p54 p65)))))
      (mj (mpair (mpair p102 mi) mi) mi) (mkj p7 (mj p6 p31))))
  (splice e2 e11.rev (fun _ _ _ f g =>
    routes (((((f.l e7.rev).l e0).rt e3).rt e9).rt e5)
      (((((g.rev.l e10).l e4).l e8).l e1.rev).l e6)
      (mkj (mr p22) (mkj (mpair p26 (mpair p64 (mpair (mr p52) (mpair (mr (ml (ml p7))) p51)))) (mkj (mr p52) (mkj p3 (mkj p27 p59)))))
      (mj (mpair (mpair p102 mi) mi) mi) (mj p6 (mj p1 (mj p6 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_3_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a6+(a7+a8)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+(a4+a5))+(a9+(a10+a11))) :=
  Cut.right
  (splice e3 e6.rev (fun _ _ _ f g =>
    routes (((((g.l e7.rev).l e0).rt e9).rt e10).rt e11)
      (((((f.l e2).l e1).l e8.rev).l e4.rev).l e5.rev)
      (mkj (mr p22) (mj (mpair (mpair (mpair (mpair p35 (mpair p17 p4)) p70) p70) p27) (mj p72 (mj p27 (mj p3 p59)))))
      (mj (mpair (mpair p102 p0) ms) mi) (mj p61 (mj p20 p31))))
  (Cut.right
  (splice e3 e7.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e9).rt e10).rt e2.rev).rt e6.rev)
      (((((f.rev.l e1).l e8.rev).l e4.rev).l e5.rev).rt e11)
      (mkj p90 (mkj (mpair (mpair (mr (ml p52)) (mpair (mr p9) (mpair p3 (mpair (mr p9) p1)))) (mr p20)) (mkj p3 (mkj p27 (mkj p55 p106)))))
      (mkj p6 p81) (mkj p7 (mj p20 (mj p19 p69)))))
  (splice e3 e8 (fun _ _ _ f g =>
    routes (((((f.l e2).l e7.rev).l e0).rt e9).rt e5)
      (((((g.l e1.rev).l e6).rt e4).rt e10).rt e11)
      (mj (mpair (mpair (mpair (mpair (mr (ml p39)) (mpair p3 (mpair (mr p9) p1))) p70) (mr p52)) (mpair (mpair (mpair (mpair p3 (mpair p25 mi)) p4) p0) ms)) mi)
      (mj (mpair (mpair p1 p102) mi) mi) (mj (mpair (mpair (mpair p6 p14) p0) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_3_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a9+(a10+a11)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+(a4+a5))+(a6+(a7+a8))) :=
  Cut.right
  (splice e3 e9.rev (fun _ _ _ f g =>
    routes (((((f.l e2).l e7.rev).l e0).rt e4).rt e5)
      (((((g.rev.l e8).l e1.rev).l e6).rt e10).rt e11)
      (mkj (mr p22) (mkj (mpair (mpair (mpair p70 (mpair p64 (mpair p72 p4))) p17) p3) (mkj p72 (mkj p27 (mj p54 p65)))))
      (mj (mpair (mpair p1 p102) mi) mi) (mj (mpair (mpair p6 (mpair p1 (mpair p6 ms))) ms) mi)))
  (Cut.right
  (splice e3 e10.rev (fun _ _ _ f g =>
    routes (((((g.l e2).l e7.rev).l e0).rt e9).rt e5)
      (((((f.rev.l e4).l e8).l e1.rev).l e6).rt e11)
      (mkj p90 (mkj (mpair (mpair p26 (mpair (mr p39) (mpair (mr p52) (mpair (mr p60) p1)))) p3) (mkj p25 (mkj p3 (mj p54 p65)))))
      (mj (mpair (mpair p1 p102) mi) mi) (mkj p7 (mj p6 p31))))
  (splice e3 e11 (fun _ _ _ f g =>
    routes (((((g.l e2).l e7.rev).l e0).rt e9).rt e5)
      (((((f.l e10).l e4).l e8).l e1.rev).l e6)
      (mkj p90 (mkj (mpair p26 (mpair (mr p39) (mpair (mr p52) (mpair (mr p60) p111)))) (mkj p25 (mkj p3 (mj p54 p65)))))
      (mj (mpair (mpair p1 p102) mi) mi) (mj p6 (mj p1 (mj p6 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_4_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a4 (a6+(a7+a8)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a5)+(a9+(a10+a11))) :=
  Cut.right
  (splice e4 e6.rev (fun _ _ _ f g =>
    routes (((((g.l e7.rev).l e0).rt e9.rev).rt e3.rev).rt e11)
      (((((f.l e8).l e1.rev).l e2.rev).l e10).l e5.rev)
      (mkj p90 (mj (mpair (mpair (mpair (mpair (mr p22) (mpair p17 p4)) p70) (mr p9)) p72) (mj p25 (mj p27 (mj p27 p59)))))
      (mj (mpair (mpair p102 p3) ms) mi) (mj p61 (mj p7 (mj p6 p69)))))
  (Cut.right
  (splice e4 e7 (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e9).rt e10).rt e2.rev).rt e6.rev)
      (((((g.rev.l e5.rev).rt e1.rev).rt e8).rt e3.rev).rt e11)
      (mkj p99 (mkj (mpair (mpair (mpair (mpair (mpair (mr p9) p4) (mr p39)) p3) p25) (mr p20)) (mkj p3 (mkj p27 (mkj p55 p106)))))
      (mkj p6 p81) (mkj p7 (mkj p7 p103))))
  (splice e4 e8.rev (fun _ _ _ f g =>
    routes (((((g.l e3).l e2).l e7.rev).l e0).rt e5)
      (((((f.rev.l e1.rev).l e6).rt e9).rt e10).rt e11)
      (mj (mpair (mpair (mpair (mr (ml (ml p39))) (mpair p3 (mpair p64 (mpair (mr p9) p4)))) p25) (mpair (mpair (mpair (mpair p3 (mpair p27 mi)) p0) p0) ms)) mi)
      (mkj p61 (mj p1 p31)) (mj (mpair (mpair (mpair p6 p14) p0) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_4_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a4 (a9+(a10+a11)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a5)+(a6+(a7+a8))) :=
  Cut.right
  (splice e4 e9 (fun _ _ _ f g =>
    routes (((((g.l e3).l e2).l e7.rev).l e0).rt e5)
      (((((f.l e8).l e1.rev).l e6).rt e10).rt e11)
      (mkj p90 (mkj (mpair (mpair (mpair p70 (mpair (mr p39) (mpair p72 p1))) p17) p3) (mkj p27 (mj p48 (mj p3 p59)))))
      (mkj p61 (mj p1 p31)) (mj (mpair (mpair p6 (mpair p1 (mpair p6 ms))) ms) mi)))
  (Cut.right
  (splice e4 e10.rev (fun _ _ _ f g =>
    routes (((((f.l e3).l e2).l e7.rev).l e0).rt e5)
      (((((g.rev.l e9).l e8).l e1.rev).l e6).rt e11)
      (mkj p99 (mkj (mpair (mpair p26 (mpair (mr (ml p39)) (mpair (mr p52) (mpair p27 p4)))) p3) (mkj p27 (mj p48 (mj p3 p59)))))
      (mkj p61 (mj p1 p31)) (mkj p7 (mj p6 p31))))
  (splice e4 e11.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e2).l e7.rev).l e0).rt e9).rt e5)
      (((((g.rev.l e10.rev).l e3.rev).l e8).l e1.rev).l e6)
      (mkj p99 (mkj (mpair p26 (mpair (mr (ml p39)) (mpair (mr p52) (mpair p64 p51)))) (mkj p25 (mkj p3 (mj p54 p65)))))
      (mj (mpair (mpair p1 p102) mi) mi) (mj p6 (mj p1 (mj p6 p69))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_5_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a5 (a6+(a7+a8)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a4)+(a9+(a10+a11))) :=
  Cut.right
  (splice e5 e6.rev (fun _ _ _ f g =>
    routes (((((f.l e9).l e3).l e2).l e7.rev).l e0)
      (((((g.rev.rt e1.rev).rt e8).rt e4).rt e10).rt e11)
      (mj (mpair (mpair (mr (ml p39)) (mpair p17 (mpair p64 (mpair (mr p9) (mpair p70 p1))))) (mpair (mpair (mpair (mpair (mpair mi p9) ms) p4) p0) ms)) mi)
      (mj p1 (mj p1 p31)) (mj (mpair (mpair (mpair p57 mi) p0) ms) mi)))
  (Cut.right
  (splice e5 e7 (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e9.rev).rt e3.rev).rt e2.rev).rt e6.rev)
      (((((g.rev.rt e1.rev).rt e8).rt e4).rt e10).rt e11)
      (mkj p99 (mkj (mpair (mpair (mpair (mpair (mpair p4 (mr (ml p39))) p3) p25) p108) p72) (mkj p3 (mj (mpair (mpair (mpair p48 mi) ms) ms) mi))))
      (mkj p6 p68) (mj (mpair (mpair (mpair p57 mi) p0) ms) mi)))
  (splice e5 e8.rev (fun _ _ _ f g =>
    routes (((((g.l e9.rev).l e10.rev).l e2).l e7.rev).l e0)
      (((((f.rev.l e1.rev).l e6).rt e4.rev).rt e3.rev).rt e11)
      (mkj p99 (mkj (mpair (mpair (mpair (mpair p27 (mpair (mr p39) p1)) p25) p25) (mr p20)) (mj p48 (mj p3 (mj p0 p65)))))
      (mj p1 (mj p1 (mj p1 p28))) (mj (mpair (mpair (mpair p6 p14) p3) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_10342_5_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a5 (a9+(a10+a11)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a4)+(a6+(a7+a8))) :=
  Cut.right
  (splice e5 e9.rev (fun _ _ _ f g =>
    routes (((((g.l e4).l e3).l e2).l e7.rev).l e0)
      (((((f.rev.l e8).l e1.rev).l e6).rt e10).rt e11)
      (mkj p90 (mkj (mpair (mpair (mpair p70 (mpair (mr p39) (mpair p72 p1))) p17) p3) (mj p58 (mj p3 (mj p54 p59)))))
      (mj p1 (mj p1 p31)) (mj (mpair (mpair p6 (mpair p1 (mpair p6 ms))) ms) mi)))
  (Cut.right
  (splice e5 e10 (fun _ _ _ f g =>
    routes (((((g.l e9).l e3).l e2).l e7.rev).l e0)
      (((((f.l e4).l e8).l e1.rev).l e6).rt e11)
      (mkj p99 (mkj (mpair (mpair p26 (mpair (mr (ml p39)) (mpair (mr p52) (mpair (mr p9) p1)))) p3) (mj p58 (mj p27 (mj p54 p59)))))
      (mj p1 (mj p1 p31)) (mkj p7 (mj p6 p31))))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((f.l e9).l e3).l e2).l e7.rev).l e0)
      (((((g.rev.rt e10.rev).rt e4.rev).rt e8.rev).rt e1).rt e6.rev)
      (mkj p99 (mkj (mpair (mpair (mpair (mpair p37 p25) (mr p20)) p64) p70) (mj p58 (mj p27 (mj p54 p59)))))
      (mj p1 (mj p1 p31)) (mkj p6 (mkj p1 (mj (mpair p21 ms) mi))))))

end

set_option maxHeartbeats 2000000 in
theorem ex5_10342 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w1,w0,w3,w4,w2] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  suffices h : Apart J (a0 + (a1 + (a2 + (a3 + (a4 + a5))))) (a6 + (a7 + (a8 + (a9 + (a10 + a11))))) I.val from (h hn).cut hc hn np nq
  refine Cut.run (T := I.val) ?_ bound hp hq rfl
  rw [hI]
  exact Cut.left
    (Cut.triple
    (cut5_10342_0_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_10342_0_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_10342_1_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_10342_1_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_10342_2_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_10342_2_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_10342_3_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_10342_3_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_10342_4_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_10342_4_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.triple
    (cut5_10342_5_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_10342_5_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))))))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w1] a6)
variable (e7 : Arc J [w1] [w0] a7)
variable (e8 : Arc J [w0] [w4] a8)
variable (e9 : Arc J [w4] [w3] a9)
variable (e10 : Arc J [w3] [w2] a10)
variable (e11 : Arc J [w2] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e8 e11 in
set_option maxHeartbeats 2400000 in
private lemma bundle5_10432_0_ :
    Cut J (({w0}+({w1}+({w2}+({w3}+({w4})))))+a1+a3+a4) (a0+(a2+a5)) (a6+(a8+a11)) (({w0}+({w1}+({w2}+({w3}+({w4})))))+a1+a3+a4) :=
  Cut.left
  (Cut.right
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rs e1.rev).rt e8).rs e4.rev).rs e3.rev).rt e11)
      (((((g.rev.ls e1.rev).l e2.rev).ls e3.rev).ls e4.rev).l e5.rev)
      (mkj p54 (mj (mpair (mpair p1 p17) p3) p65))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p60) p53) p12) p52) ms) p4) ms) mi) (mj (ml (ml (ml p61))) (mj (ml (mpair ms (ml p20))) (mj (ml (mpair ms p19)) (mj p53 p23))))))
  (Cut.right
  (splice e0 e8.rev (fun _ _ _ f g =>
    routes (((((f.rs e1).rt e2).rs e3).rs e4).rt e5)
      (((((g.rev.ls e1.rev).l e6).rs e4.rev).rs e3.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair p27 p4) p3) (mkj p3 mi)))
      (mj (mpair (mpair (mpair (mpair p77 p12) p4) p1) ms) mi) (mj (mpair (mpair (mpair (mpair (mpair (ml p60) p67) p52) ms) p4) ms) mi)))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rs e3).rs e4).rt e8.rev).rs e1).rt e6.rev)
      (((((g.rev.ls e1.rev).l e2.rev).ls e3.rev).ls e4.rev).l e5.rev)
      (mkj p48 (mj (mpair p62 p3) p65))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml (ml p7))) p4) (ml p7)) ms) p19) p1) ms) mi) (mj (ml (ml (ml p61))) (mj (ml (mpair ms (ml p20))) (mj (ml (mpair ms p19)) (mj p53 p23))))))))
  (Cut.left
  (Cut.right
  (splice e2 e6.rev (fun _ _ _ f g =>
    routes (((((g.ls e1).l e0).rs e3).rs e4).rt e5)
      (((((f.rev.rs e1.rev).rt e8).rs e4.rev).rs e3.rev).rt e11)
      (mkj p48 (mj (mpair (mpair p54 p4) p0) (mkj p3 mi)))
      (mj (mpair (mpair (mpair (mpair (mpair (ml p5) p67) p12) p4) p1) ms) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p60) p53) p12) p52) ms) p4) ms) mi)))
  (Cut.right
  (splice e2 e8 (fun _ _ _ f g =>
    routes (((((f.ls e1).l e0).rs e4.rev).rs e3.rev).rt e11)
      (((((g.rev.ls e3.rev).ls e4.rev).l e5.rev).rs e1).rt e6.rev)
      (mkj p58 (mj (mpair (mpair p48 p1) p3) p106))
      (mj (mpair (mpair (mpair (mpair (mpair (ml p5) p67) p52) ms) p4) ms) mi) (mkj (ml p60) (mkj p9 (mkj p5 (mj (ml p52) p40))))))
  (splice e2 e11.rev (fun _ _ _ f g =>
    routes (((((f.ls e1).l e0).rs e3).rs e4).rt e5)
      (((((g.rev.ls e3.rev).ls e4.rev).l e8).ls e1.rev).l e6)
      (mkj p58 (mkj (mpair p27 p51) p106))
      (mj (mpair (mpair (mpair (mpair (mpair (ml p5) p67) p12) p4) p1) ms) mi) (mj (ml p60) (mj p36 (mj (ml p52) p40)))))))
  (Cut.right
  (splice e5 e6.rev (fun _ _ _ f g =>
    routes (((((f.ls e4).ls e3).l e2).ls e1).l e0)
      (((((g.rev.rs e1.rev).rt e8).rs e4.rev).rs e3.rev).rt e11)
      (mkj p48 (mj (mpair p54 (mpair p0 p1)) (mkj p3 mi)))
      (mj (ml p5) (mj p36 (mj p5 (mj p2 p23)))) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms p60) p53) p12) p52) ms) p4) ms) mi)))
  (Cut.right
  (splice e5 e8.rev (fun _ _ _ f g =>
    routes (((((g.ls e4).ls e3).l e2).ls e1).l e0)
      (((((f.rev.ls e1.rev).l e6).rs e4.rev).rs e3.rev).rt e11)
      (mkj p58 (mkj (mpair (mpair p27 p1) p3) p59))
      (mj (ml p5) (mj p36 (mj p5 (mj p2 p23)))) (mj (mpair (mpair (mpair (mpair (mpair (ml p60) p67) p52) ms) p4) ms) mi)))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((f.ls e4).ls e3).l e2).ls e1).l e0)
      (((((g.rev.rs e3).rs e4).rt e8.rev).rs e1).rt e6.rev)
      (mkj p58 (mkj (mpair p37 p3) p59))
      (mj (ml p5) (mj p36 (mj p5 (mj p2 p23)))) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair ms (ml (ml p7))) p4) (ml p7)) ms) p19) p1) ms) mi))))))

end

set_option maxHeartbeats 4000000 in
theorem ex5_10432 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w1,w0,w4,w3,w2] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  have hs := hn
  have hl := hp
  have hr := hq
  rw [hI] at hs hl hr
  have E0 : (a0 + (a2 + a5)).card = (a6 + (a8 + a11)).card := by
    exact match_size bound hs hl hr (a0 + (a2 + a5)) (a6 + (a8 + a11))
      (((((e6.j e1.rev).j e8).j e4.rev).j e3.rev).j e11)
      (((((e0.j e7.rev).j e2).j e10.rev).j e9.rev).j e5)
      (a0 + (a7 + (a2 + (a10 + (a9 + a5))))) (a6 + (a1 + (a8 + (a4 + (a3 + a11)))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p6 p17) p110) p0) p7) p55) (ml p41)) p3) (ml p7)) ms) p11) (mj p1 (mj p0 (mj p1 p65))))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p49 p0) p110) p0) p80) p0) p41) ms) p20) (mj p0 (mj p1 (mj p0 p28))))
      (mkj (ml (ml (mpair mi (mr (mpair mi p3))))) (mkj p55 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p0 p7) p12) p6) ms) p55) p4) p3) mi) mi)))
      (mkj (ml (ml (mpair mi (mr (mpair mi p3))))) (mkj p55 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p0 p6) p12) p6) ms) p0) p4) p0) mi) mi)))
  have E1 : a1.card = a7.card := by
    exact match_size bound hs hl hr a1 a7
      (((((e0.j e7.rev).j e2).j e3).j e4).j e5)
      (((((e6.j e1.rev).j e8).j e9).j e10).j e11)
      (a6 + (a1 + (a8 + (a9 + (a10 + a11))))) (a0 + (a7 + (a2 + (a3 + (a4 + a5)))))
      p32
      (mkj (ml (mpair p1 (mpair p17 p4))) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p6 p17) p1) p0) p1) p55) p1) p3) p1) ms) mi))
      p29
      (mkj p110 (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (mpair p1 p17)) ms) p0) p1) p55) p1) p3) p1) ms) mi))
  have E2 : a3.card = a10.card := by
    exact match_size bound hs hl hr a3 a10
      (((((e0.j e1).j e2).j e10.rev).j e4).j e5)
      (((((e6.j e7).j e8).j e9).j e3.rev).j e11)
      (a6 + (a7 + (a8 + (a9 + (a3 + a11))))) (a0 + (a1 + (a2 + (a10 + (a4 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 (ml (mr (mr (mr p17))))) p0) p110) ms) p4) (mj p0 (mj p0 p98)))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p6 p17) p6) p0) p6) p55) p6) p3) (ml p41)) ms) p3) (mj p1 p74))
      p45
      (mj (mpair (mpair (mpair (ml (mpair (mpair (mpair (mpair (mpair (mpair (mpair p1 p17) p1) p0) p1) p55) p1) p3)) ms) ms) ms) mi)
  have E3 : a4.card = a9.card := by
    exact match_size bound hs hl hr a4 a9
      (((((e0.j e1).j e2).j e3).j e9.rev).j e5)
      (((((e6.j e7).j e8).j e4.rev).j e10).j e11)
      (a6 + (a7 + (a8 + (a4 + (a10 + a11))))) (a0 + (a1 + (a2 + (a3 + (a9 + a5)))))
      (mj (mpair (mpair (mpair (mpair (mpair p15 p12) p0) p80) ms) p4) (mj p0 p98))
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair p6 p17) p6) p0) p6) p55) (ml p80)) p3) p7) ms) p3) (mj p1 (mj p1 p74)))
      p46
      (mj (mpair (mpair (mpair (mpair (mpair (ml (mpair (mpair (mpair (mpair (mpair p1 p17) p1) p0) p1) p55)) ms) p3) p6) ms) ms) mi)
  refine family4 bound hc hn hp np
    (M0 := fun r => r = (a0+(a2+a5)) ∨ r = (a6+(a8+a11))) E0 (.inl rfl) (.inr rfl)
    (M1 := Arc J [w0] [w1]) E1 e1 e7.rev
    (M2 := Arc J [w2] [w3]) E2 e3 e10.rev
    (M3 := Arc J [w3] [w4]) E3 e4 e9.rev
    (mj p5 (mj p53 (mj p12 (mj p4 ms)))) (mj p5 (mj p53 (mj p12 (mj ms ms)))) ?_ ?_ ?_ ?_
  · intro r1 r2 r3 f1 f2 f3
    rw [hI]
    exact bundle5_10432_0_ e0 f1 e2 f2 f3 e5 e6 e8 e11
  · intro r0 r2 r3 f0 f2 f3
    rw [hI]
    rcases f0 with rfl|rfl
    · exact splice e1 e7.rev (fun _ _ _ f g =>
          routes (((((g.ls e0).rs e2).rs f2).rs f3).rs e5)
            (((((f.ls e0).rs e2).rs f2).rs f3).rs e5)
            p23
            (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (ml p38)) ms) p5) p110) p5) p4) p12) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (ml p38)) ms) p5) p110) p5) p4) p12) ms) mi) mi))
    exact splice e1 e7.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls e6).rs e8).rs f3.rev).rs f2.rev).rs e11)
          (((((f.rev.ls e6).rs e8).rs f3.rev).rs f2.rev).rs e11)
          p23
          (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (ml p93)) ms) p5) p110) (ml p52)) ms) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (mpair (mpair (mpair (mpair (ml (ml p93)) ms) p5) p110) (ml p52)) ms) p53) ms) mi) mi))
  · intro r0 r1 r3 f0 f1 f3
    rw [hI]
    rcases f0 with rfl|rfl
    · exact splice e3 e10.rev (fun _ _ _ f g =>
          routes (((((g.ls e2).ls f1).ls e0).rs f3).rs e5)
            (((((f.ls e2).ls f1).ls e0).rs f3).rs e5)
            p23
            (mj (mpair (mpair (mpair (mpair (ml (ml p38)) (mpair (ml p43) (mpair (ml p38) ms))) p12) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (ml (ml p38)) (mpair (ml p43) (mpair (ml p38) ms))) p12) ms) mi) mi))
    exact splice e3 e10.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls f3.rev).ls e8).ls f1.rev).ls e6).rs e11)
          (((((f.rev.ls f3.rev).ls e8).ls f1.rev).ls e6).rs e11)
          p23
          (mj (mpair (mpair (ml (ml p93)) (mpair (ml p43) (mpair (ml (ml (mpair p0 p19))) (mpair (ml (mpair ms p4)) ms)))) mi) mi) (mj (mpair (mpair (ml (ml p93)) (mpair (ml p43) (mpair (ml (ml (mpair p0 p19))) (mpair (ml (mpair ms p4)) ms)))) mi) mi))
  · intro r0 r1 r2 f0 f1 f2
    rw [hI]
    rcases f0 with rfl|rfl
    · exact splice e4 e9.rev (fun _ _ _ f g =>
          routes (((((g.ls f2).ls e2).ls f1).ls e0).rs e5)
            (((((f.ls f2).ls e2).ls f1).ls e0).rs e5)
            p23
            (mj (mpair (mpair (ml (ml p38)) (mpair (ml p43) (mpair (ml p38) (mpair p43 ms)))) mi) mi) (mj (mpair (mpair (ml (ml p38)) (mpair (ml p43) (mpair (ml p38) (mpair p43 ms)))) mi) mi))
    exact splice e4 e9.rev (fun _ _ _ f g =>
        routes (((((g.rev.ls e8).ls f1.rev).ls e6).rs f2.rev).rs e11)
          (((((f.rev.ls e8).ls f1.rev).ls e6).rs f2.rev).rs e11)
          p23
          (mj (mpair (mpair (mpair (mpair (ml (ml p93)) (mpair (ml p43) (mpair (ml (ml (mpair p0 p19))) ms))) p53) ms) mi) mi) (mj (mpair (mpair (mpair (mpair (ml (ml p93)) (mpair (ml p43) (mpair (ml (ml (mpair p0 p19))) ms))) p53) ms) mi) mi))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w1] a6)
variable (e7 : Arc J [w1] [w2] a7)
variable (e8 : Arc J [w2] [w4] a8)
variable (e9 : Arc J [w4] [w0] a9)
variable (e10 : Arc J [w0] [w3] a10)
variable (e11 : Arc J [w3] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_0_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a6+(a7+a8)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+(a3+(a4+a5)))))+(a9+(a10+a11))) :=
  Cut.right
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p78
      (mj (mpair (mpair (mpair p57 p0) p3) mi) mi) (mj p61 p8)))
  (Cut.right
  (splice e0 e7 (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e4.rev).rt e10.rev).rt e1).rt e6.rev)
      (((((g.rev.l e9).l e5.rev).rt e2).rt e3).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p62 (mr (ml p41))) p108) p48) p3) (mkj p55 (mkj p70 (mkj p54 p59)))))
      (mkj p6 (mkj p1 (mj (mpair p21 ms) mi))) (mj (mpair (mpair (mpair p61 p14) mi) mi) mi)))
  (splice e0 e8 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e1).rt e7).rt e3).rt e11)
      (((((g.rev.l e10.rev).l e4.rev).l e5.rev).rt e2.rev).rt e6.rev)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p26) p58) p3) p26) p72) (mkj p3 (mkj p54 (mj p27 p59)))))
      (mj (mpair (mpair (mpair (mpair ms p11) mi) mi) mi) mi) (mkj p6 (mkj p6 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_0_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a9+(a10+a11)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+(a3+(a4+a5)))))+(a6+(a7+a8))) :=
  Cut.right
  (splice e0 e9 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e4).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.l e5.rev).rt e1).rt e2).rt e3).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair (mpair (mr (ml p61)) p4) p48) p48) p48) p55) (mj (mpair (mpair (mpair (mpair mi ms) mi) p3) ms) mi)))
      (mkj p6 p101) p100))
  (Cut.right
  (splice e0 e10.rev (fun _ _ _ f g =>
    routes (((((f.rt e9.rev).rt e4.rev).rt e3.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e8.rev).l e5.rev).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p27) (mr (ml p41))) p73) p108) p70) (mkj p3 (mj p72 (mj p3 p65)))))
      (mkj p6 (mj (mpair (mpair p21 p3) ms) mi)) (mkj p41 p8)))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p87
      (mkj p6 (mj (mpair (mpair (mpair ms p17) mi) ms) mi)) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_1_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a1 (a6+(a7+a8)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a2+(a3+(a4+a5))))+(a9+(a10+a11))) :=
  Cut.right
  (splice e1 e6 (fun _ _ _ f g =>
    routes (((((g.rev.l e7.rev).l e8.rev).l e4).l e10).l e0)
      (((((f.l e9).l e5.rev).rt e2).rt e3).rt e11)
      (mkj p58 (mj (mpair p48 (mpair p108 (mpair p73 (mpair p55 p51)))) (mkj p55 (mkj p70 (mkj p54 p59)))))
      (mj p1 (mj p7 p89)) (mj (mpair (mpair (mpair p61 p14) mi) mi) mi)))
  (Cut.right
  (splice e1 e7.rev (fun _ _ _ f g =>
    routes (((((g.l e8.rev).l e4).l e10).l e0).rt e6.rev)
      (((((f.l e9).l e5.rev).rt e2).rt e3).rt e11)
      (mkj p35 (mj (mpair (mpair p58 (mpair p73 (mpair (mr (ml (ml p7))) p51))) p3) (mkj p55 (mkj p70 (mkj p54 p59)))))
      (mkj p6 (mj p1 (mj p6 p28))) (mj (mpair (mpair (mpair p61 p14) mi) mi) mi)))
  (splice e1 e8.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e7.rev).l e3.rev).l e10).l e0).rt e5)
      (((((f.rev.l e2).l e6).rt e9.rev).rt e4.rev).rt e11)
      (mkj p35 (mj (mpair (mpair p58 (mpair p73 (mpair (mr p60) p51))) (mr p52)) (mj (mpair (mpair (mpair p3 (mpair p54 mi)) p0) mi) mi)))
      (mkj p61 (mj p1 p89)) (mj (mpair (mpair (mpair p6 (mpair p6 ms)) mi) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_1_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a1 (a9+(a10+a11)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a2+(a3+(a4+a5))))+(a6+(a7+a8))) :=
  Cut.right
  (splice e1 e9.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e7).rt e8).rt e4.rev).rt e11)
      (((((f.rev.l e5.rev).rt e10).rt e3.rev).rt e2.rev).rt e6.rev)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p48 p4) p108) p72) p73) p55) (mkj p27 (mkj p54 (mkj p54 p106)))))
      (mj (mpair p75 ms) mi) (mkj p6 (mkj p6 (mkj p6 (mkj p1 mi))))))
  (Cut.right
  (splice e1 e10 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e7).rt e8).rt e4.rev).rt e11)
      (((((f.l e9).l e5.rev).rt e3.rev).rt e2.rev).rt e6.rev)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p58 p4) p73) (mr p52)) (mr (ml (ml p7)))) p3) (mkj p27 (mkj p54 (mkj p54 p59)))))
      (mj (mpair p75 ms) mi) (mkj p6 (mkj p6 (mkj p6 p28)))))
  (splice e1 e11 (fun _ _ _ f g =>
    routes (((((g.l e10).l e0).rt e7).rt e8).rt e5)
      (((((f.l e9).l e4).l e3).l e2).l e6)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p58 p51) p108) p72) (mr (ml p20))) (mj p27 (mj p54 (mj p54 p59)))))
      p63 (mj p6 (mj p6 (mj p6 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_2_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a2 (a6+(a7+a8)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+(a3+(a4+a5)))+(a9+(a10+a11))) :=
  Cut.right
  (splice e2 e6.rev (fun _ _ _ f g =>
    routes (((((f.l e7.rev).l e8.rev).l e4).l e10).l e0)
      (((((g.l e1).l e9).l e5.rev).rt e3).rt e11)
      (mkj p35 (mj (mpair p58 (mpair p108 (mpair p73 (mpair p55 p111)))) (mkj p55 (mkj p70 (mj p27 p65)))))
      (mj p1 (mj p7 p89)) (mj (mpair (mpair p61 p102) mi) mi)))
  (Cut.right
  (splice e2 e7 (fun _ _ _ f g =>
    routes (((((f.rev.l e8.rev).l e4).l e10).l e0).rt e6.rev)
      (((((g.l e1).l e9).l e5.rev).rt e3).rt e11)
      (mkj (mr p22) (mj (mpair (mpair p35 (mpair p73 (mpair (mr (ml (ml p7))) p111))) p3) (mkj p55 (mkj p70 (mj p27 p65)))))
      (mkj p6 (mj p1 (mj p6 p28))) (mj (mpair (mpair p61 p102) mi) mi)))
  (splice e2 e8.rev (fun _ _ _ f g =>
    routes (((((g.l e4).l e10).l e0).rt e7.rev).rt e6.rev)
      (((((f.l e1).l e9).l e5.rev).rt e3).rt e11)
      (mkj (mr p22) (mj (mpair (mpair (mpair p35 (mpair p73 (mpair (mr (ml (ml p7))) p4))) p3) p3) (mkj p55 (mkj p70 (mj p27 p65)))))
      (mkj p6 (mkj p6 p31)) (mj (mpair (mpair p61 p102) mi) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_2_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a2 (a9+(a10+a11)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+(a3+(a4+a5)))+(a6+(a7+a8))) :=
  Cut.right
  (splice e2 e9 (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e7).rt e8).rt e4.rev).rt e11)
      (((((g.l e5.rev).rt e3).rt e10.rev).rt e1).rt e6.rev)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p58 p1) p108) p72) p73) p55) (mkj p27 (mkj p54 (mkj p3 (mkj p0 ms))))))
      (mj (mpair p75 ms) mi) (mkj p6 (mkj p1 (mkj p6 (mkj p1 mi))))))
  (Cut.right
  (splice e2 e10.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e7).rt e3).rt e4).rt e5)
      (((((g.rev.l e8.rev).l e9.rev).l e1.rev).l e6).rt e11)
      (mkj (mr p22) (mkj (mpair (mpair p26 (mpair p64 (mpair p27 (mpair p72 p4)))) p3) (mj (mpair (mpair (mpair (mpair p54 mi) ms) mi) mi) mi)))
      (mj (mpair p75 mi) mi) (mkj p41 (mj p6 (mj p1 p28)))))
  (splice e2 e11.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e10).l e0).rt e7).rt e8).rt e5)
      (((((g.rev.l e3.rev).l e4.rev).l e9.rev).l e1.rev).l e6)
      (mkj (mr p22) (mj (mpair (mpair (mpair (mpair p35 p111) p108) p72) (mr (ml p20))) (mj p27 (mj p54 (mj p3 p65)))))
      p63 (mj p6 (mj p1 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_3_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a6+(a7+a8)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+(a4+a5))+(a9+(a10+a11))) :=
  Cut.right
  (splice e3 e6.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e10).l e0).rt e7).rt e8).rt e5)
      (((((f.rev.rt e2.rev).rt e1.rev).rt e9.rev).rt e4.rev).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mr p39) (mpair p108 p4)) p17) p3) p72) (mpair (mpair (mpair (mpair (mpair mi p53) p53) p0) p4) ms)) mi)
      p63 (mj (mpair (mpair (mpair (mpair ms p17) p0) mi) ms) mi)))
  (Cut.right
  (splice e3 e7.rev (fun _ _ _ f g =>
    routes (((((f.l e8.rev).l e4).l e10).l e0).rt e6.rev)
      (((((g.l e2).l e1).l e9).l e5.rev).rt e11)
      (mkj p90 (mj (mpair (mpair (mr p22) (mpair p73 (mpair (mr p60) p111))) p3) (mkj p55 (mj p27 (mj p3 p59)))))
      (mkj p6 (mj p1 (mj p6 p28))) (mkj p41 (mj p20 p31))))
  (splice e3 e8 (fun _ _ _ f g =>
    routes (((((f.rev.l e4).l e10).l e0).rt e7.rev).rt e6.rev)
      (((((g.l e2).l e1).l e9).l e5.rev).rt e11)
      (mkj p90 (mj (mpair (mpair (mpair (mr p22) (mpair p73 (mpair (mr p60) p1))) p3) p3) (mkj p55 (mj p27 (mj p3 p59)))))
      (mkj p6 (mkj p6 p31)) (mkj p41 (mj p20 p31)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_3_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a9+(a10+a11)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+(a4+a5))+(a6+(a7+a8))) :=
  Cut.right
  (splice e3 e9.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e4).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((f.rev.l e5.rev).rt e2.rev).rt e1.rev).rt e10).rt e11)
      (mkj (mr p22) (mkj (mpair (mpair (mpair (mpair (mpair (mr p52) p1) (mr p9)) (mr p9)) p17) p3) (mkj p17 (mkj p17 (mkj p3 p106)))))
      (mkj p6 p81) (mkj p41 (mkj p1 p103))))
  (Cut.right
  (splice e3 e10 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e4).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((f.l e2).l e1).l e9).l e5.rev).rt e11)
      (mkj p90 (mkj (mpair (mpair (mr (ml p52)) (mpair p27 (mpair p64 (mpair (mr p9) p1)))) p3) (mkj p17 (mkj p17 (mkj p3 p106)))))
      (mkj p6 p81) (mkj p41 (mj p20 p31))))
  (splice e3 e11.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e4.rev).l e9.rev).l e0).rt e7.rev).rt e6.rev)
      (((((g.rev.l e10).l e1.rev).l e2.rev).l e8.rev).l e5.rev)
      (mkj p90 (mj (mpair (mpair (mpair (mr p22) (mpair p27 (mpair p26 p1))) p108) p70) (mj p25 (mj p27 (mj p27 p59)))))
      (mkj p6 (mkj p6 (mj p1 p28))) (mj p61 (mj p7 (mj p6 p69))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_4_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a4 (a6+(a7+a8)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a5)+(a9+(a10+a11))) :=
  Cut.right
  (splice e4 e6 (fun _ _ _ f g =>
    routes (((((f.l e10).l e0).rt e7).rt e8).rt e5)
      (((((g.rt e9).rt e1).rt e2).rt e3).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mr (ml p39)) (mpair p108 p1)) p17) p3) p27) (mpair (mpair (mpair (mpair (mpair mi p0) p9) p53) p4) ms)) mi)
      p63 (mj (mpair (mpair (mpair (mpair ms p11) mi) mi) mi) mi)))
  (Cut.right
  (splice e4 e7.rev (fun _ _ _ f g =>
    routes (((((f.l e10).l e0).rt e2).rt e8).rt e5)
      (((((g.rev.l e9.rev).l e1.rev).l e6).rt e3).rt e11)
      (mkj p99 (mkj (mpair (mpair (mpair p27 (mpair (mr p39) (mpair p70 p4))) (mr p9)) p72) (mkj p25 (mkj p3 (mkj p27 p59)))))
      p63 (mj (mpair (mpair p6 (mpair p1 (mpair p19 ms))) mi) mi)))
  (splice e4 e8 (fun _ _ _ f g =>
    routes (((((f.rev.l e9.rev).l e0).rt e3.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e5.rev).rt e2.rev).rt e1.rev).rt e10).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mr (ml (ml p39))) (mpair p26 p1)) p64) p3) p3) (mpair (mpair (mpair (mpair (mpair p27 mi) p4) p4) p0) ms)) mi)
      (mkj p6 (mkj p6 (mkj p6 p69))) (mkj p41 (mkj p1 p103)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_4_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a4 (a9+(a10+a11)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a5)+(a6+(a7+a8))) :=
  Cut.right
  (splice e4 e9.rev (fun _ _ _ f g =>
    routes (((((f.l e10).l e0).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e5.rev).rt e1).rt e2).rt e3).rt e11)
      (mkj p90 (mj (mpair (mpair (mpair (mpair (mr p22) (mpair p17 p1)) (mr p20)) p72) p27) (mkj p3 (mj (mpair (mpair (mpair p3 mi) p1) mi) mi))))
      (mkj p6 (mkj p6 (mkj p19 p69))) p100))
  (Cut.right
  (splice e4 e10.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e9.rev).l e0).rt e3.rev).rt e7.rev).rt e6.rev)
      (((((f.rev.l e1.rev).l e2.rev).l e8.rev).l e5.rev).rt e11)
      (mkj p99 (mj (mpair (mpair (mpair (mpair p90 (mpair p27 p4)) (mr p9)) p108) p70) (mkj p3 (mj p27 (mj p3 p65)))))
      (mkj p6 (mkj p6 (mkj p6 p69))) (mkj p41 p8)))
  (splice e4 e11 (fun _ _ _ f g =>
    routes (((((g.l e10).l e0).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((f.l e3).l e2).l e1).l e9).l e5.rev)
      (mkj p99 (mj (mpair (mpair (mpair (mpair p90 p51) (mr p20)) p72) p27) (mj p27 (mj p3 (mj p54 p59)))))
      (mkj p6 (mkj p6 (mkj p19 p69))) (mj p61 (mj p1 p31)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_5_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a5 (a6+(a7+a8)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a4)+(a9+(a10+a11))) :=
  Cut.right
  (splice e5 e6.rev (fun _ _ _ f g =>
    routes (((((g.l e7.rev).l e8.rev).l e4).l e10).l e0)
      (((((f.rev.rt e9).rt e1).rt e2).rt e3).rt e11)
      (mj (mpair (mpair (mr (ml p39)) (mpair p108 (mpair p25 (mpair p55 p51)))) (mpair (mpair (mpair (mpair (mpair mi p0) p9) p53) p4) ms)) mi)
      (mj p1 (mj p7 p89)) (mj (mpair (mpair (mpair (mpair ms p11) mi) mi) mi) mi)))
  (Cut.right
  (splice e5 e7 (fun _ _ _ f g =>
    routes (((((g.l e2.rev).l e8.rev).l e4).l e10).l e0)
      (((((f.l e9.rev).l e1.rev).l e6).rt e3).rt e11)
      (mj (mpair (mpair (mr (ml (ml p39))) (mpair p73 (mpair (mr p9) (mpair p3 (mpair (mr p9) p4))))) (mpair (mpair (mpair p3 (mpair p25 (mpair p17 mi))) p4) ms)) mi)
      (mj p1 (mj p7 p89)) (mj (mpair (mpair p6 (mpair p1 (mpair p19 ms))) mi) mi)))
  (splice e5 e8.rev (fun _ _ _ f g =>
    routes (((((f.l e4).l e10).l e0).rt e7.rev).rt e6.rev)
      (((((g.rev.rt e9).rt e1).rt e2).rt e3).rt e11)
      (mj (mpair (mpair (mpair (mpair (mr (ml (ml p39))) (mpair p73 (mpair (mr p9) p1))) p3) p3) (mpair (mpair (mpair (mpair (mpair mi p0) p9) p53) p4) ms)) mi)
      (mkj p6 (mkj p6 p31)) (mj (mpair (mpair (mpair (mpair ms p11) mi) mi) mi) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_12403_5_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a5 (a9+(a10+a11)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a4)+(a6+(a7+a8))) :=
  Cut.right
  (splice e5 e9 (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e4.rev).rt e3.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.rt e8.rev).rt e2.rev).rt e1.rev).rt e10).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mr (ml p39)) p1) p25) p25) p108) p70) (mpair (mpair (mpair (mpair (mpair mi p4) p4) p4) p0) ms)) mi)
      (mkj p6 p68) (mkj p41 (mkj p1 p79))))
  (Cut.right
  (splice e5 e10 (fun _ _ _ f g =>
    routes (((((f.l e9.rev).l e0).rt e3.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.rt e1).rt e2).rt e8).rt e4.rev).rt e11)
      (mkj p99 (mj (mpair (mpair (mpair (mpair p90 (mpair p27 p1)) (mr p9)) p108) p70) (mkj p3 (mkj p27 (mkj p3 (mkj p3 mi))))))
      (mkj p6 (mkj p6 (mkj p6 p69))) (mj (mpair (mpair (mpair p21 mi) mi) ms) mi)))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((g.l e4.rev).l e8).l e7).l e1).l e0)
      (((((f.l e9.rev).l e10.rev).l e3).l e2).l e6)
      (mkj p99 (mkj (mpair p26 (mpair (mr p39) (mpair p64 (mpair p3 p111)))) (mj p48 (mj p54 (mj p17 p65)))))
      (mj p1 (mj p1 (mj p1 p28))) (mj p6 (mj p6 (mj p6 p69))))))

end

set_option maxHeartbeats 2000000 in
theorem ex5_12403 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w1,w2,w4,w0,w3] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  suffices h : Apart J (a0 + (a1 + (a2 + (a3 + (a4 + a5))))) (a6 + (a7 + (a8 + (a9 + (a10 + a11))))) I.val from (h hn).cut hc hn np nq
  refine Cut.run (T := I.val) ?_ bound hp hq rfl
  rw [hI]
  exact Cut.left
    (Cut.triple
    (cut5_12403_0_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_12403_0_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_12403_1_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_12403_1_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_12403_2_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_12403_2_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_12403_3_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_12403_3_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_12403_4_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_12403_4_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.triple
    (cut5_12403_5_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_12403_5_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))))))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w1] a6)
variable (e7 : Arc J [w1] [w3] a7)
variable (e8 : Arc J [w3] [w0] a8)
variable (e9 : Arc J [w0] [w4] a9)
variable (e10 : Arc J [w4] [w2] a10)
variable (e11 : Arc J [w2] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_0_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a6+(a7+a8)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+(a3+(a4+a5)))))+(a9+(a10+a11))) :=
  Cut.right
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p78
      (mj (mpair (mpair (mpair p57 p17) mi) ms) mi) (mj p61 p8)))
  (Cut.right
  (splice e0 e7 (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e1).rt e2).rt e10.rev).rt e5)
      (((((g.l e6).rt e9).rt e4.rev).rt e3.rev).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p62 p48) p48) p108) (mr p52)) (mj (mpair (mpair (mpair (mpair p3 mi) p0) p4) mi) mi)))
      (mj (mpair (mpair (mpair (mpair ms (mr p17)) mi) mi) mi) mi) (mj (mpair (mpair (mpair (mpair p6 ms) mi) p3) ms) mi)))
  (splice e0 e8 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e3).rt e7.rev).rt e6.rev)
      (((((g.l e4.rev).l e5.rev).rt e1).rt e2).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p26) p26) (mr (ml (ml p7)))) p3) p3) (mkj p3 (mkj p17 (mkj p0 p65)))))
      (mkj p6 (mj (mpair (mpair p21 p3) mi) mi)) (mkj p7 (mkj p6 (mkj p1 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_0_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a9+(a10+a11)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+(a3+(a4+a5)))))+(a6+(a7+a8))) :=
  Cut.right
  (splice e0 e9.rev (fun _ _ _ f g =>
    routes (((((f.rt e8.rev).rt e7.rev).rt e2).rt e10.rev).rt e5)
      (((((g.rev.l e1.rev).l e6).rt e4.rev).rt e3.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair p70 (mpair p48 p4)) p73) p26) p55) (mkj p25 (mkj p3 (mkj p0 (mkj p0 mi))))))
      (mj (mpair (mpair (mpair p21 p17) mi) mi) mi) (mj (mpair (mpair (mpair p6 p14) p3) ms) mi)))
  (Cut.right
  (splice e0 e10 (fun _ _ _ f g =>
    routes (((((f.rt e3).rt e4).rt e9.rev).rt e1).rt e6.rev)
      (((((g.l e5.rev).rt e8.rev).rt e7.rev).rt e2).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 (mr (ml (ml p7)))) (mr (ml (ml p7)))) p27) p48) p70) (mkj p3 (mkj p54 (mkj p17 p106)))))
      (mkj p6 (mkj p1 (mj (mpair p21 mi) mi))) (mkj p7 (mkj p6 (mkj p6 (mkj p1 mi))))))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p87
      (mkj p6 (mj (mpair (mpair p57 p3) mi) mi)) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_1_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a1 (a6+(a7+a8)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a2+(a3+(a4+a5))))+(a9+(a10+a11))) :=
  Cut.right
  (splice e1 e6 (fun _ _ _ f g =>
    routes (((((g.rev.l e7.rev).l e3).l e10).l e9).l e0)
      (((((f.l e8).l e4.rev).l e5.rev).rt e2).rt e11)
      (mkj p58 (mj (mpair p48 (mpair p70 (mpair p70 (mpair p26 (mpair p17 p4))))) (mkj p27 (mkj p54 (mj p27 p59)))))
      (mj p1 (mj p20 (mj p6 p28))) (mkj p7 (mkj p6 p89))))
  (Cut.right
  (splice e1 e7.rev (fun _ _ _ f g =>
    routes (((((g.l e3).l e10).l e9).l e0).rt e6.rev)
      (((((f.l e8).l e4.rev).l e5.rev).rt e2).rt e11)
      (mkj p35 (mj (mpair (mpair p58 (mpair p26 (mpair p26 (mpair (mr p60) p4)))) p27) (mkj p27 (mkj p54 (mj p27 p59)))))
      (mkj p6 (mj p1 (mj p19 p69))) (mkj p7 (mkj p6 p89))))
  (splice e1 e8.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e7).rt e4).rt e10).rt e11)
      (((((f.l e9.rev).l e5.rev).rt e3.rev).rt e2.rev).rt e6.rev)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p58 p4) p3) p73) p108) p72) (mkj p3 (mkj p54 (mkj p54 p59)))))
      (mj (mpair (mpair (mpair p14 mi) p0) ms) mi) (mkj p6 (mkj p6 (mkj p6 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_1_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a1 (a9+(a10+a11)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a2+(a3+(a4+a5))))+(a6+(a7+a8))) :=
  Cut.right
  (splice e1 e9 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e7).rt e4).rt e10).rt e11)
      (((((f.rev.l e5.rev).rt e8.rev).rt e3.rev).rt e2.rev).rt e6.rev)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p48 p4) p108) p73) p17) p3) (mkj p17 (mkj p54 (mkj p54 p106)))))
      (mj (mpair (mpair (mpair p14 mi) p0) ms) mi) (mkj p6 (mkj p6 (mkj p6 (mkj p1 mi))))))
  (Cut.right
  (splice e1 e10 (fun _ _ _ f g =>
    routes (((((g.l e9).l e0).rt e7).rt e3.rev).rt e11)
      (((((f.l e8).l e4.rev).l e5.rev).rt e2.rev).rt e6.rev)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p58 (mpair p27 p4)) p108) p26) p3) (mkj p17 (mkj p54 (mj p27 p59)))))
      (mj (mpair (mpair (mpair p1 (mpair p20 ms)) mi) ms) mi) (mkj p6 (mkj p6 p89))))
  (splice e1 e11.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e7.rev).l e3).l e10).l e9).l e0)
      (((((f.l e8).l e4.rev).l e5.rev).rt e2.rev).rt e6.rev)
      (mkj p35 (mj (mpair p58 (mpair p27 (mpair p3 (mpair p70 (mpair (mr p17) p4))))) (mkj p17 (mkj p54 (mj p27 p59)))))
      (mj p1 (mj p20 (mj p6 p28))) (mkj p6 (mkj p6 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_2_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a2 (a6+(a7+a8)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+(a3+(a4+a5)))+(a9+(a10+a11))) :=
  Cut.right
  (splice e2 e6.rev (fun _ _ _ f g =>
    routes (((((f.l e7.rev).l e3).l e10).l e9).l e0)
      (((((g.l e1).l e8).l e4.rev).l e5.rev).rt e11)
      (mkj p35 (mj (mpair p58 (mpair p70 (mpair p70 (mpair p26 (mpair p17 p1))))) (mkj p27 (mj p72 (mj p27 p65)))))
      (mj p1 (mj p20 (mj p6 p28))) (mkj p7 (mj p20 (mj p19 p69)))))
  (Cut.right
  (splice e2 e7 (fun _ _ _ f g =>
    routes (((((f.rev.l e3).l e10).l e9).l e0).rt e6.rev)
      (((((g.l e1).l e8).l e4.rev).l e5.rev).rt e11)
      (mkj (mr p22) (mkj (mpair (mpair (mr (ml (ml p20))) (mpair (mr (ml p52)) (mpair p3 (mpair (mr p9) p4)))) (mr p20)) (mkj p3 (mj p54 (mj p17 p65)))))
      (mkj p6 (mj p1 (mj p19 p69))) (mkj p7 (mj p20 (mj p19 p69)))))
  (splice e2 e8.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e10.rev).rt e4.rev).rt e7.rev).rt e6.rev)
      (((((f.l e1).l e9.rev).l e5.rev).rt e3.rev).rt e11)
      (mkj (mr p22) (mj (mpair (mpair (mpair (mpair (mpair p35 p4) p73) (mr (ml (ml p7)))) p3) p3) (mkj p55 (mkj p70 (mj p27 p65)))))
      (mkj p6 (mj (mpair (mpair p14 mi) ms) mi)) (mkj p7 (mkj p7 (mj p19 p69))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_2_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a2 (a9+(a10+a11)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+(a3+(a4+a5)))+(a6+(a7+a8))) :=
  Cut.right
  (splice e2 e9 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e10.rev).rt e4.rev).rt e7.rev).rt e6.rev)
      (((((f.rev.l e5.rev).rt e1.rev).rt e8.rev).rt e3.rev).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p58 p4) p17) p73) p108) p70) (mkj p3 (mkj p70 (mkj p3 (mkj p0 ms))))))
      (mkj p6 (mj (mpair (mpair p14 mi) ms) mi)) (mkj p7 (mkj p7 p103))))
  (Cut.right
  (splice e2 e10 (fun _ _ _ f g =>
    routes (((((g.l e9).l e0).rt e3).rt e7.rev).rt e6.rev)
      (((((f.l e1).l e8).l e4.rev).l e5.rev).rt e11)
      (mkj (mr p22) (mj (mpair (mpair (mpair (mpair p35 (mpair p27 p4)) p26) p108) p70) (mkj p3 (mj p72 (mj p27 p65)))))
      (mkj p6 (mj (mpair (mpair p1 (mpair p19 ms)) mi) mi)) (mkj p7 (mj p20 (mj p19 p69)))))
  (splice e2 e11.rev (fun _ _ _ f g =>
    routes (((((f.l e7.rev).l e8.rev).l e0).rt e10.rev).rt e5)
      (((((g.rev.l e3.rev).l e4.rev).l e9).l e1.rev).l e6)
      (mkj (mr p22) (mj (mpair (mpair (mpair p35 (mpair (mr (ml p20)) (mpair (mr p52) p1))) p3) (mr (ml p20))) (mj p27 (mj p54 (mj p3 p65)))))
      (mj (mpair (mpair p1 (mpair p7 p14)) mi) mi) (mj p6 (mj p1 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_3_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a6+(a7+a8)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+(a4+a5))+(a9+(a10+a11))) :=
  Cut.right
  (splice e3 e6 (fun _ _ _ f g =>
    routes (((((g.rev.l e7).l e2.rev).l e10).l e9).l e0)
      (((((f.rev.l e1).l e8).l e4.rev).l e5.rev).rt e11)
      (mkj (mr p22) (mj (mpair p35 (mpair p70 (mpair p70 (mpair (mr p9) (mpair p17 p4))))) (mkj p27 (mj p72 (mj p27 p65)))))
      (mj p1 (mj p20 (mj p6 p69))) (mkj p7 (mj p20 (mj p19 p69)))))
  (Cut.right
  (splice e3 e7 (fun _ _ _ f g =>
    routes (((((g.rev.l e4.rev).l e9).l e0).rt e2).rt e11)
      (((((f.l e10).l e5.rev).rt e8).rt e1).rt e6.rev)
      (mkj p90 (mkj (mpair (mpair (mpair (mpair (mr (ml p52)) (mpair p73 p1)) p3) p64) p3) (mkj p55 (mkj p25 (mj p54 p65)))))
      (mkj p7 (mkj p6 (mj p1 p28))) (mkj p6 (mkj p1 (mkj p6 p28)))))
  (splice e3 e8.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e7.rev).rt e2).rt e10.rev).rt e5)
      (((((f.rev.l e4.rev).l e9).l e1.rev).l e6).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mr (ml p39)) p4) p3) (mr p9)) p108) (mr p52)) (mpair (mpair p3 (mpair p25 (mpair p17 (mpair p27 mi)))) ms)) mi)
      (mj (mpair (mpair (mpair p14 p17) mi) mi) mi) (mkj p7 (mj p6 (mj p1 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_3_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a9+(a10+a11)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+(a4+a5))+(a6+(a7+a8))) :=
  Cut.right
  (splice e3 e9 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e7.rev).rt e2).rt e10.rev).rt e5)
      (((((f.rev.l e4).l e8.rev).l e1.rev).l e6).rt e11)
      (mkj (mr p22) (mkj (mpair (mpair p70 (mpair p64 (mpair p72 (mpair p26 p1)))) p55) (mkj p25 (mkj p3 (mkj p27 p106)))))
      (mj (mpair (mpair (mpair p14 p17) mi) mi) mi) (mkj p7 (mj p6 p31))))
  (Cut.right
  (splice e3 e10.rev (fun _ _ _ f g =>
    routes (((((f.l e2).l e7.rev).l e8.rev).l e0).rt e5)
      (((((g.rev.l e4.rev).l e9).l e1.rev).l e6).rt e11)
      (mkj p90 (mkj (mpair (mpair p26 (mpair (mr p39) (mpair p27 (mpair p26 p4)))) p3) (mkj p27 (mj p54 p34))))
      (mkj p61 (mj p1 (mj p19 p69))) (mkj p7 (mj p6 (mj p1 p28)))))
  (splice e3 e11 (fun _ _ _ f g =>
    routes (((((g.l e10).l e9).l e0).rt e7.rev).rt e6.rev)
      (((((f.l e2).l e1).l e8).l e4.rev).l e5.rev)
      (mkj p90 (mj (mpair (mpair (mpair (mr p22) (mpair p27 p51)) (mr p17)) p17) (mj p72 (mj p27 (mj p3 p59)))))
      (mkj p6 (mkj p7 (mj p1 p28))) (mj p61 (mj p20 p31)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_4_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a4 (a6+(a7+a8)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a5)+(a9+(a10+a11))) :=
  Cut.right
  (splice e4 e6.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e9).l e0).rt e7).rt e3.rev).rt e11)
      (((((f.l e8.rev).l e1.rev).l e2.rev).l e10).l e5.rev)
      (mkj p90 (mkj (mpair p25 (mpair p108 (mpair (mr p9) (mpair (mr p9) (mpair p55 p1))))) (mkj p72 (mkj p25 (mkj p3 p59)))))
      (mj (mpair (mpair (mpair p1 (mpair p20 ms)) mi) ms) mi) (mj p61 (mj p7 (mj p6 p69)))))
  (Cut.right
  (splice e4 e7.rev (fun _ _ _ f g =>
    routes (((((f.l e3).l e10).l e9).l e0).rt e6.rev)
      (((((g.rev.l e5.rev).rt e8).rt e1).rt e2).rt e11)
      (mkj p99 (mkj (mpair (mpair (mpair (mpair (mpair (mr p9) p4) p3) p64) (mr p9)) (mr p20)) (mkj p3 (mj p54 (mj p17 p65)))))
      (mkj p6 (mj p1 (mj p19 p69))) (mkj p7 (mkj p6 p103))))
  (splice e4 e8 (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e7.rev).rt e2).rt e10.rev).rt e5)
      (((((g.rev.l e9).l e1.rev).l e6).rt e3.rev).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mr (ml (ml p39))) p1) p3) p64) p108) p25) (mpair (mpair (mpair p3 (mpair p25 (mpair p17 mi))) p4) ms)) mi)
      (mj (mpair (mpair (mpair p14 p17) mi) mi) mi) (mj (mpair (mpair p6 (mpair p1 (mpair p19 ms))) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_4_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a4 (a9+(a10+a11)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a5)+(a6+(a7+a8))) :=
  Cut.right
  (splice e4 e9 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e10).rt e3).rt e7.rev).rt e6.rev)
      (((((f.rev.l e5.rev).rt e8).rt e1).rt e2).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mr (ml p39)) p4) p17) (mr p9)) p108) p70) (mpair (mpair (mpair (mpair (mpair p25 mi) p4) p53) p4) ms)) mi)
      (mkj p6 (mj (mpair (mpair p14 p3) mi) mi)) (mkj p7 (mkj p6 p103))))
  (Cut.right
  (splice e4 e10.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e9).l e0).rt e3).rt e7.rev).rt e6.rev)
      (((((f.rev.l e5.rev).rt e8).rt e1).rt e2).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mr (ml (ml p39))) (mpair p27 p4)) (mr p9)) p108) p70) (mpair (mpair (mpair (mpair (mpair p25 mi) p4) p53) p4) ms)) mi)
      (mkj p6 (mj (mpair (mpair p1 (mpair p19 ms)) mi) mi)) (mkj p7 (mkj p6 p103))))
  (splice e4 e11 (fun _ _ _ f g =>
    routes (((((g.rev.l e9).l e0).rt e3).rt e7.rev).rt e6.rev)
      (((((f.l e8.rev).l e1.rev).l e2.rev).l e10).l e5.rev)
      (mkj p99 (mkj (mpair (mr p9) (mpair p3 (mpair (mr p9) (mpair (mr p9) (mpair (mr p20) p1))))) (mj (mpair (mpair (mpair p48 (mpair p3 mi)) mi) ms) mi)))
      (mkj p6 (mj (mpair (mpair p1 (mpair p19 ms)) mi) mi)) (mj p61 (mj p7 (mj p6 p69))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_5_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a5 (a6+(a7+a8)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a4)+(a9+(a10+a11))) :=
  Cut.right
  (splice e5 e6.rev (fun _ _ _ f g =>
    routes (((((g.l e7.rev).l e3).l e10).l e9).l e0)
      (((((f.rev.rt e4.rev).rt e8).rt e1).rt e2).rt e11)
      (mj (mpair (mpair (mr (ml p39)) (mpair p70 (mpair p70 (mpair (mr p9) (mpair p17 p4))))) (mpair (mpair (mpair (mpair (mpair mi p53) ms) p53) p4) ms)) mi)
      (mj p1 (mj p20 (mj p6 p28))) (mkj p7 (mkj p6 p79))))
  (Cut.right
  (splice e5 e7 (fun _ _ _ f g =>
    routes (((((f.l e9).l e0).rt e3.rev).rt e2.rev).rt e6.rev)
      (((((g.rev.rt e1.rev).rt e8.rev).rt e4).rt e10).rt e11)
      (mkj p99 (mkj (mpair (mpair (mpair (mpair (mpair p4 (mr (ml p39))) p3) p25) p108) p72) (mkj p3 (mkj p25 (mkj p27 p59)))))
      (mkj p6 (mkj p6 (mkj p6 p69))) (mj (mpair (mpair (mpair p57 mi) p0) ms) mi)))
  (splice e5 e8 (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e10).rt e3).rt e7.rev).rt e6.rev)
      (((((g.rev.rt e4).rt e9.rev).rt e1).rt e2).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mr (ml (ml p39))) p1) p73) p64) p3) p3) (mpair (mpair (mpair (mpair (mpair mi p4) p0) p53) p4) ms)) mi)
      (mkj p6 (mj (mpair (mpair p14 p3) mi) mi)) (mkj p7 (mkj p6 p83)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13042_5_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a5 (a9+(a10+a11)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a4)+(a6+(a7+a8))) :=
  Cut.right
  (splice e5 e9.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e10).rt e3).rt e7.rev).rt e6.rev)
      (((((g.rev.rt e4.rev).rt e8).rt e1).rt e2).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mpair (mr (ml p39)) p1) p17) (mr p9)) p108) p70) (mpair (mpair (mpair (mpair (mpair mi p53) p4) p53) p4) ms)) mi)
      (mkj p6 (mj (mpair (mpair p14 p3) mi) mi)) (mkj p7 (mkj p6 p79))))
  (Cut.right
  (splice e5 e10 (fun _ _ _ f g =>
    routes (((((f.l e9).l e0).rt e3).rt e7.rev).rt e6.rev)
      (((((g.rev.rt e4.rev).rt e8).rt e1).rt e2).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mr (ml (ml p39))) (mpair p27 p1)) (mr p9)) p108) p70) (mpair (mpair (mpair (mpair (mpair mi p53) p4) p53) p4) ms)) mi)
      (mkj p6 (mj (mpair (mpair p1 (mpair p19 ms)) mi) mi)) (mkj p7 (mkj p6 p79))))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((g.l e2).l e7.rev).l e4.rev).l e9).l e0)
      (((((f.l e10.rev).l e3.rev).l e8.rev).l e1.rev).l e6)
      (mkj p99 (mj (mpair p90 (mpair p27 (mpair p25 (mpair p108 (mpair (mr p9) p4))))) (mj p70 (mj p48 (mj p27 p59)))))
      (mj p1 (mj p20 (mj p19 p69))) (mj p6 (mj p1 (mj p6 p69))))))

end

set_option maxHeartbeats 2000000 in
theorem ex5_13042 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w1,w3,w0,w4,w2] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  suffices h : Apart J (a0 + (a1 + (a2 + (a3 + (a4 + a5))))) (a6 + (a7 + (a8 + (a9 + (a10 + a11))))) I.val from (h hn).cut hc hn np nq
  refine Cut.run (T := I.val) ?_ bound hp hq rfl
  rw [hI]
  exact Cut.left
    (Cut.triple
    (cut5_13042_0_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13042_0_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_13042_1_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13042_1_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_13042_2_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13042_2_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_13042_3_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13042_3_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_13042_4_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13042_4_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.triple
    (cut5_13042_5_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13042_5_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))))))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w1] a6)
variable (e7 : Arc J [w1] [w3] a7)
variable (e8 : Arc J [w3] [w4] a8)
variable (e9 : Arc J [w4] [w0] a9)
variable (e10 : Arc J [w0] [w2] a10)
variable (e11 : Arc J [w2] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_0_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a6+(a7+a8)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+(a3+(a4+a5)))))+(a9+(a10+a11))) :=
  Cut.right
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p78
      (mkj p7 (mkj p1 (mj (mpair p21 mi) mi))) (mj p61 p8)))
  (Cut.right
  (splice e0 e7 (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e9).rt e1).rt e2).rt e11)
      (((((g.rev.l e10.rev).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p62 p70) p48) p48) p72) (mkj p3 (mj p72 (mj p27 p59)))))
      (mkj p7 (mkj p6 p83)) (mkj p6 p8)))
  (splice e0 e8 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e3).rt e7.rev).rt e6.rev)
      (((((g.l e4.rev).l e5.rev).rt e1).rt e2).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p26) p26) (mr (ml (ml p7)))) p3) p3) (mkj p3 (mkj p17 (mkj p0 p65)))))
      (mkj p6 p95) (mkj p7 (mkj p6 (mkj p1 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_0_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a9+(a10+a11)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+(a3+(a4+a5)))))+(a6+(a7+a8))) :=
  Cut.right
  (splice e0 e9 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e2.rev).rt e7).rt e8).rt e5)
      (((((g.rev.l e1.rev).l e6).rt e4.rev).rt e3.rev).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair (mpair p70 (mpair p48 p4)) p73) p26) p55) (mj (mpair (mpair (mpair (mpair mi ms) p1) p0) ms) mi)))
      (mj (mpair (mpair (mpair p21 p0) mi) mi) mi) (mj (mpair (mpair (mpair p6 p14) p3) ms) mi)))
  (Cut.right
  (splice e0 e10.rev (fun _ _ _ f g =>
    routes (((((f.rt e9.rev).rt e8.rev).rt e7.rev).rt e2).rt e11)
      (((((g.l e3.rev).l e4.rev).l e5.rev).rt e1).rt e6.rev)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p27) (mr p20)) p72) p26) p3) (mkj p3 (mkj p0 p34))))
      (mj (mpair (mpair (mpair p21 p55) p3) mi) mi) (mkj p6 (mkj p1 p89))))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p87
      (mkj p6 (mj (mpair (mpair p57 mi) ms) mi)) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_1_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a1 (a6+(a7+a8)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a2+(a3+(a4+a5))))+(a9+(a10+a11))) :=
  Cut.right
  (splice e1 e6 (fun _ _ _ f g =>
    routes (((((g.rev.l e2.rev).l e3.rev).l e8.rev).l e9.rev).l e0)
      (((((f.rev.l e7.rev).l e4.rev).l e5.rev).rt e10).rt e11)
      (mkj p58 (mj (mpair p48 (mpair p70 (mpair p55 (mpair p26 (mpair p48 p4))))) (mkj p72 (mkj p27 (mj p27 p59)))))
      (mj p1 p8) (mkj p7 (mkj p1 p89))))
  (Cut.right
  (splice e1 e7.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e2.rev).l e10).l e0).rt e8).rt e5)
      (((((f.rev.l e6).rt e9.rev).rt e4.rev).rt e3.rev).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair p58 (mpair p73 (mpair p58 p4))) p3) (mr p52)) (mj (mpair (mpair (mpair (mpair p3 mi) p0) p4) mi) mi)))
      (mj (mpair (mpair p1 (mpair p6 p14)) mi) mi) (mj (mpair (mpair (mpair (mpair p6 ms) mi) p3) ms) mi)))
  (splice e1 e8.rev (fun _ _ _ f g =>
    routes (((((g.l e4).l e3).l e10).l e0).rt e6.rev)
      (((((f.l e9).l e5.rev).rt e7.rev).rt e2).rt e11)
      (mkj p35 (mkj (mpair (mpair (mpair (mpair (mr (ml (ml p61))) (mpair p26 p1)) p3) p26) p72) (mkj p3 (mj p54 (mj p3 p59)))))
      (mkj p6 (mj p1 p31)) (mkj p7 (mkj p6 (mkj p6 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_1_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a1 (a9+(a10+a11)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a2+(a3+(a4+a5))))+(a6+(a7+a8))) :=
  Cut.right
  (splice e1 e9.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e2).rt e3).rt e8).rt e5)
      (((((f.rev.l e4).l e7).l e6).rt e10).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p48 p4) p48) p48) (mr p20)) p25) (mkj p55 (mkj p3 (mj p17 p65)))))
      (mj (mpair p75 mi) mi) (mkj p7 (mkj p1 p31))))
  (Cut.right
  (splice e1 e10 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e2).rt e3).rt e8).rt e5)
      (((((f.l e9).l e4).l e7).l e6).rt e11)
      (mkj p35 (mkj (mpair (mpair p26 (mpair p26 (mpair (mr (ml (ml p41))) (mpair p27 p1)))) p3) (mj (mpair (mpair (mpair (mpair p54 mi) p1) p1) ms) mi)))
      (mj (mpair p75 mi) mi) (mkj p7 (mj p6 (mj p6 p28)))))
  (splice e1 e11 (fun _ _ _ f g =>
    routes (((((g.l e10).l e0).rt e7).rt e8).rt e5)
      (((((f.l e9).l e4).l e3).l e2).l e6)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p58 p51) p108) p72) (mr (ml p20))) (mj p27 (mj p54 (mj p54 p59)))))
      (mj (mpair p82 mi) mi) (mj p6 (mj p6 (mj p6 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_2_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a2 (a6+(a7+a8)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+(a3+(a4+a5)))+(a9+(a10+a11))) :=
  Cut.right
  (splice e2 e6.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e10).l e0).rt e7).rt e8).rt e5)
      (((((f.rev.rt e1.rev).rt e9.rev).rt e4.rev).rt e3.rev).rt e11)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p58 (mpair p108 p4)) p17) p3) (mr p20)) (mkj p55 (mj (mpair (mpair (mpair mi p1) ms) ms) mi))))
      (mj (mpair p82 mi) mi) (mj (mpair (mpair (mpair p57 mi) p3) ms) mi)))
  (Cut.right
  (splice e2 e7 (fun _ _ _ f g =>
    routes (((((g.rev.l e3.rev).l e8.rev).l e9.rev).l e0).rt e6.rev)
      (((((f.rev.l e4.rev).l e5.rev).rt e1.rev).rt e10).rt e11)
      (mkj (mr p22) (mj (mpair (mpair p35 (mpair p26 (mpair p3 (mpair p26 p4)))) p3) (mkj p55 (mkj p3 (mkj p0 p65)))))
      (mkj p6 (mj p1 p89)) (mkj p7 (mkj p1 (mkj p1 p28)))))
  (splice e2 e8.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e10).l e0).rt e4.rev).rt e7.rev).rt e6.rev)
      (((((f.l e1).l e9).l e5.rev).rt e3.rev).rt e11)
      (mkj (mr p22) (mj (mpair (mpair (mpair (mpair p35 (mpair p73 p4)) (mr (ml (ml p7)))) p3) p3) (mkj p55 (mkj p70 (mj p27 p65)))))
      (mkj p6 (mj (mpair p102 ms) mi)) (mkj p7 (mkj p7 (mj p19 p69))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_2_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a2 (a9+(a10+a11)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+(a3+(a4+a5)))+(a6+(a7+a8))) :=
  Cut.right
  (splice e2 e9.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e8).l e3).l e10).l e0).rt e6.rev)
      (((((g.l e1.rev).l e7.rev).l e4.rev).l e5.rev).rt e11)
      (mkj p35 (mj (mpair (mpair p58 (mpair p17 (mpair p26 (mpair (mr p20) p1)))) p70) (mkj p3 (mj p72 (mj p27 p65)))))
      (mkj p6 (mj p1 p31)) (mkj p7 p8)))
  (Cut.right
  (splice e2 e10 (fun _ _ _ f g =>
    routes (((((f.l e7.rev).l e8.rev).l e9.rev).l e0).rt e11)
      (((((g.rev.l e3.rev).l e4.rev).l e5.rev).rt e1).rt e6.rev)
      (mkj (mr p22) (mj (mpair (mpair p35 (mpair p27 (mpair (mr p20) (mpair p72 p1)))) p3) (mkj p3 (mkj p0 p34))))
      (mkj p7 (mj p1 p89)) (mkj p6 (mkj p1 p89))))
  (splice e2 e11.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e10).l e0).rt e7).rt e8).rt e5)
      (((((g.rev.l e3.rev).l e4.rev).l e9.rev).l e1.rev).l e6)
      (mkj (mr p22) (mj (mpair (mpair (mpair (mpair p35 p111) p108) p72) (mr (ml p20))) (mj p27 (mj p54 (mj p3 p65)))))
      (mj (mpair p82 mi) mi) (mj p6 (mj p1 p89)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_3_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a6+(a7+a8)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+(a4+a5))+(a9+(a10+a11))) :=
  Cut.right
  (splice e3 e6 (fun _ _ _ f g =>
    routes (((((f.l e10).l e0).rt e7).rt e8).rt e5)
      (((((g.rt e4).rt e9).rt e1).rt e2).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mr p39) (mpair p108 p1)) p17) p3) p72) (mpair (mpair (mpair (mpair (mpair mi p4) p0) p53) p4) ms)) mi)
      (mj (mpair p82 mi) mi) (mkj p7 (mkj p6 p83))))
  (Cut.right
  (splice e3 e7 (fun _ _ _ f g =>
    routes (((((g.l e2.rev).l e10).l e0).rt e8).rt e5)
      (((((f.rev.l e4.rev).l e9.rev).l e1.rev).l e6).rt e11)
      (mkj p90 (mkj (mpair (mpair p27 (mpair p64 (mpair p70 (mpair p26 p1)))) p72) (mkj p25 (mkj p3 (mj p54 p65)))))
      (mj (mpair (mpair p1 (mpair p6 p14)) mi) mi) (mkj p7 (mj p6 (mj p1 p28)))))
  (splice e3 e8.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e7).l e2.rev).l e10).l e0).rt e5)
      (((((f.rev.l e4.rev).l e9.rev).l e1.rev).l e6).rt e11)
      (mkj p90 (mkj (mpair (mpair p27 (mpair p64 (mpair p70 (mpair p26 p1)))) p72) (mkj p25 (mj p48 (mj p27 p59)))))
      (mkj p61 (mj p1 (mj p6 p69))) (mkj p7 (mj p6 (mj p1 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_3_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a9+(a10+a11)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+(a4+a5))+(a6+(a7+a8))) :=
  Cut.right
  (splice e3 e9.rev (fun _ _ _ f g =>
    routes (((((f.l e10).l e0).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e4.rev).l e5.rev).rt e1).rt e2).rt e11)
      (mkj (mr p22) (mj (mpair (mpair (mpair (mpair p35 (mpair p17 p1)) (mr p20)) p72) p27) (mkj p3 (mkj p27 (mkj p0 p65)))))
      (mkj p6 (mj (mpair p102 ms) mi)) (mkj p7 (mkj p6 (mkj p1 p28)))))
  (Cut.right
  (splice e3 e10.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e2.rev).rt e7).rt e8).rt e5)
      (((((g.rev.l e4.rev).l e9.rev).l e1.rev).l e6).rt e11)
      (mkj p90 (mkj (mpair (mpair p26 (mpair (mr p39) (mpair p27 (mpair p26 p4)))) p3) (mkj p27 (mkj p55 (mkj p3 p106)))))
      (mj (mpair (mpair (mpair p14 p0) mi) mi) mi) (mkj p7 (mj p6 (mj p1 p28)))))
  (splice e3 e11 (fun _ _ _ f g =>
    routes (((((g.rev.l e8.rev).l e9.rev).l e0).rt e2.rev).rt e6.rev)
      (((((f.l e10).l e1.rev).l e7.rev).l e4.rev).l e5.rev)
      (mkj p90 (mj (mpair (mpair (mpair (mr p22) (mpair p27 (mpair (mr p20) p4))) (mr p9)) p70) (mj (mr p52) (mj p25 (mj p27 p59)))))
      (mkj p6 (mkj p6 (mj p1 p28))) (mj p61 (mj p20 (mj p6 p69))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_4_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a4 (a6+(a7+a8)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a5)+(a9+(a10+a11))) :=
  Cut.right
  (splice e4 e6.rev (fun _ _ _ f g =>
    routes (((((g.l e7.rev).l e3).l e10).l e0).rt e5)
      (((((f.rev.rt e8).rt e9).rt e1).rt e2).rt e11)
      (mj (mpair (mpair (mpair (mr (ml p39)) (mpair p108 (mpair (mr p9) (mpair p17 p4)))) p25) (mpair (mpair (mpair (mpair (mpair mi ms) p0) p53) p4) ms)) mi)
      (mkj p61 (mj p1 (mj p6 p28))) (mkj p7 (mkj p6 p83))))
  (Cut.right
  (splice e4 e7.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e2.rev).l e10).l e0).rt e8).rt e5)
      (((((g.rev.l e9.rev).l e1.rev).l e6).rt e3.rev).rt e11)
      (mkj p99 (mkj (mpair (mpair (mpair p27 (mpair (mr p39) (mpair p70 p4))) (mr p9)) p72) (mkj p25 (mkj p3 (mj p54 p65)))))
      (mj (mpair (mpair p1 (mpair p6 p14)) mi) mi) (mj (mpair (mpair p6 (mpair p1 (mpair p19 ms))) ms) mi)))
  (splice e4 e8 (fun _ _ _ f g =>
    routes (((((g.l e7).l e2.rev).l e10).l e0).rt e5)
      (((((f.rev.l e9.rev).l e1.rev).l e6).rt e3.rev).rt e11)
      (mj (mpair (mpair (mpair (mr (ml (ml p39))) (mpair p73 (mpair (mr p39) p51))) p25) (mpair (mpair (mpair p3 (mpair p25 (mpair p17 mi))) p4) ms)) mi)
      (mkj p61 (mj p1 (mj p6 p69))) (mj (mpair (mpair p6 (mpair p1 (mpair p19 ms))) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_4_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a4 (a9+(a10+a11)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a5)+(a6+(a7+a8))) :=
  Cut.right
  (splice e4 e9.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e8.rev).rt e7.rev).rt e2).rt e11)
      (((((f.rev.l e5.rev).rt e3.rev).rt e10.rev).rt e1).rt e6.rev)
      (mkj p90 (mkj (mpair (mpair (mpair (mpair (mpair p25 p1) p25) p17) (mr p9)) p70) (mkj p3 (mkj p27 (mkj p17 p106)))))
      (mj (mpair (mpair (mpair p14 p55) p3) mi) mi) (mkj p6 (mkj p1 p103))))
  (Cut.right
  (splice e4 e10 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e8.rev).rt e3.rev).rt e2.rev).rt e6.rev)
      (((((f.l e7).l e1).l e9).l e5.rev).rt e11)
      (mkj p99 (mkj (mpair (mpair (mr p9) (mpair p27 (mpair p64 (mpair p108 p1)))) p3) (mkj p17 (mj (mpair (mpair (mpair p48 mi) ms) ms) mi))))
      (mkj p6 p68) (mkj p7 (mj p20 p31))))
  (splice e4 e11 (fun _ _ _ f g =>
    routes (((((g.l e10).l e0).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((f.l e3).l e2).l e1).l e9).l e5.rev)
      (mkj p99 (mj (mpair (mpair (mpair (mpair p90 p51) (mr p20)) p72) p27) (mj p27 (mj p3 (mj p54 p59)))))
      (mkj p6 (mj (mpair p102 ms) mi)) (mj p61 (mj p1 p31)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_5_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a5 (a6+(a7+a8)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a4)+(a9+(a10+a11))) :=
  Cut.right
  (splice e5 e6.rev (fun _ _ _ f g =>
    routes (((((f.l e8).l e7).l e2.rev).l e10).l e0)
      (((((g.rev.rt e1.rev).rt e9.rev).rt e4.rev).rt e3.rev).rt e11)
      (mj (mpair (mpair (mr (ml p39)) (mpair p108 (mpair p64 (mpair p17 p111)))) (mpair (mpair (mpair (mpair (mpair mi p9) p0) p4) p4) ms)) mi)
      (mj p1 (mj p6 p31)) (mj (mpair (mpair (mpair p57 mi) p3) ms) mi)))
  (Cut.right
  (splice e5 e7.rev (fun _ _ _ f g =>
    routes (((((f.l e8).l e3).l e10).l e0).rt e6.rev)
      (((((g.rev.rt e4).rt e9).rt e1).rt e2).rt e11)
      (mj (mpair (mpair (mpair (mr (ml (ml p39))) (mpair p73 (mpair p64 p111))) p3) (mpair (mpair (mpair (mpair (mpair mi p4) p0) p53) p4) ms)) mi)
      (mkj p6 (mj p1 p31)) (mkj p7 (mkj p6 p83))))
  (splice e5 e8.rev (fun _ _ _ f g =>
    routes (((((g.l e4).l e7).l e2.rev).l e10).l e0)
      (((((f.l e9.rev).l e1.rev).l e6).rt e3.rev).rt e11)
      (mj (mpair (mpair (mr (ml (ml p39))) (mpair p73 (mpair (mr p39) (mpair p3 (mpair p25 p4))))) (mpair (mpair (mpair p3 (mpair p25 (mpair p17 mi))) p4) ms)) mi)
      (mj p1 (mj p6 p31)) (mj (mpair (mpair p6 (mpair p1 (mpair p19 ms))) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_13402_5_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a5 (a9+(a10+a11)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a4)+(a6+(a7+a8))) :=
  Cut.right
  (splice e5 e9 (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e8.rev).rt e7.rev).rt e2).rt e11)
      (((((g.rev.rt e4.rev).rt e3.rev).rt e10.rev).rt e1).rt e6.rev)
      (mkj p90 (mkj (mpair (mpair (mpair (mpair (mpair p4 p25) p25) p17) (mr p9)) p70) (mkj p3 (mkj p27 (mkj p17 p106)))))
      (mj (mpair (mpair (mpair p14 p55) p3) mi) mi) (mkj p6 (mkj p1 p79))))
  (Cut.right
  (splice e5 e10.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e8.rev).rt e7.rev).rt e2).rt e11)
      (((((g.rev.rt e3).rt e4).rt e9).rt e1).rt e6.rev)
      (mkj p99 (mkj (mpair (mpair (mpair (mpair (mpair p4 p64) (mr p9)) p27) (mr p9)) p70) (mkj p3 (mkj p27 (mkj p17 p106)))))
      (mj (mpair (mpair (mpair p14 p55) p3) mi) mi) (mkj p6 (mkj p1 (mj (mpair p21 mi) mi)))))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((f.l e8).l e7).l e2.rev).l e10).l e0)
      (((((g.rev.rt e3).rt e4).rt e9).rt e1).rt e6.rev)
      (mj (mpair (mpair (mr (ml (ml p39))) (mpair p3 (mpair p64 (mpair p108 (mpair p72 p1))))) (mpair (mpair (mpair (mpair (mpair mi p9) p53) ms) p4) ms)) mi)
      (mj p1 (mj p6 p31)) (mkj p6 (mkj p1 (mj (mpair p21 mi) mi))))))

end

set_option maxHeartbeats 2000000 in
theorem ex5_13402 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w1,w3,w4,w0,w2] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  suffices h : Apart J (a0 + (a1 + (a2 + (a3 + (a4 + a5))))) (a6 + (a7 + (a8 + (a9 + (a10 + a11))))) I.val from (h hn).cut hc hn np nq
  refine Cut.run (T := I.val) ?_ bound hp hq rfl
  rw [hI]
  exact Cut.left
    (Cut.triple
    (cut5_13402_0_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13402_0_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_13402_1_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13402_1_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_13402_2_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13402_2_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_13402_3_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13402_3_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_13402_4_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13402_4_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.triple
    (cut5_13402_5_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_13402_5_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))))))


section
variable {w0 w1 w2 w3 w4 : Fin n}
variable {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Multiset (Fin n)}
variable (e0 : Arc J [] [w0] a0)
variable (e1 : Arc J [w0] [w1] a1)
variable (e2 : Arc J [w1] [w2] a2)
variable (e3 : Arc J [w2] [w3] a3)
variable (e4 : Arc J [w3] [w4] a4)
variable (e5 : Arc J [w4] [] a5)
variable (e6 : Arc J [] [w1] a6)
variable (e7 : Arc J [w1] [w4] a7)
variable (e8 : Arc J [w4] [w2] a8)
variable (e9 : Arc J [w2] [w0] a9)
variable (e10 : Arc J [w0] [w3] a10)
variable (e11 : Arc J [w3] [] a11)

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_0_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a6+(a7+a8)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+(a3+(a4+a5)))))+(a9+(a10+a11))) :=
  Cut.right
  (splice e0 e6 (fun _ _ _ f g =>
    routes (((((f.rt e7).rt e8).rt e9).rt e10).rt e11)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p78
      (mj (mpair (mpair (mpair p57 p55) p0) mi) mi) (mj p61 p8)))
  (Cut.right
  (splice e0 e7 (fun _ _ _ f g =>
    routes (((((f.rt e8).rt e2.rev).rt e1.rev).rt e10).rt e11)
      (((((g.rev.l e9).l e3.rev).l e4.rev).l e5.rev).rt e6.rev)
      (mkj p58 (mj (mpair (mpair (mpair (mpair p62 p26) p48) p108) p72) (mkj p3 (mj p72 (mj p27 p59)))))
      (mkj p41 (mkj p1 p79)) (mkj p6 p8)))
  (splice e0 e8 (fun _ _ _ f g =>
    routes (((((f.rt e9).rt e10).rt e4).rt e7.rev).rt e6.rev)
      (((((g.l e5.rev).rt e1).rt e2).rt e3).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p26) p26) (mr (ml (ml p41)))) p3) p3) (mkj p3 (mj (mpair (mpair (mpair p11 mi) mi) mi) mi))))
      (mkj p6 (mj (mpair (mpair p57 mi) mi) mi)) p100)))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_0_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a0 (a9+(a10+a11)) ((({w0}+({w1}+({w2}+({w3}+({w4})))))+(a1+(a2+(a3+(a4+a5)))))+(a6+(a7+a8))) :=
  Cut.right
  (splice e0 e9 (fun _ _ _ f g =>
    routes (((((f.rt e10).rt e4).rt e8).rt e2.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e7.rev).l e5.rev).rt e3).rt e11)
      (mkj p48 (mkj (mpair (mpair (mpair (mr (ml p61)) (mpair p108 (mpair p48 p4))) p26) p55) (mj (mpair (mpair (mpair (mpair mi ms) p4) p3) mi) mi)))
      (mkj p6 p101) (mkj p41 (mkj p7 p89))))
  (Cut.right
  (splice e0 e10.rev (fun _ _ _ f g =>
    routes (((((f.rt e9.rev).rt e3).rt e4).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e8).l e5.rev).rt e11)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p1 p27) p73) p73) p108) p70) (mkj p3 (mj p72 (mj p3 p65)))))
      (mkj p6 (mj (mpair (mpair p21 mi) mi) mi)) (mkj p41 p8)))
  (splice e0 e11.rev (fun _ _ _ f g =>
    routes (((((f.rt e10.rev).rt e9.rev).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((g.rev.l e1.rev).l e2.rev).l e3.rev).l e4.rev).l e5.rev)
      p87
      (mkj p6 (mj (mpair (mpair (mpair ms p17) mi) mi) mi)) (mj p61 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_1_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a1 (a6+(a7+a8)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a2+(a3+(a4+a5))))+(a9+(a10+a11))) :=
  Cut.right
  (splice e1 e6 (fun _ _ _ f g =>
    routes (((((g.rev.l e2.rev).l e8).l e4).l e10).l e0)
      (((((f.rev.l e7.rev).l e5.rev).rt e9.rev).rt e3).rt e11)
      (mkj p58 (mj (mpair p48 (mpair p108 (mpair p73 (mpair p55 (mpair p48 p4))))) (mj (mpair (mpair (mpair p25 (mpair p3 mi)) p0) mi) mi)))
      (mj p1 (mj p7 p89)) (mkj p41 (mkj p7 (mkj p1 p28)))))
  (Cut.right
  (splice e1 e7.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e2.rev).l e3.rev).l e10).l e0).rt e5)
      (((((f.rev.l e6).rt e9.rev).rt e8.rev).rt e4.rev).rt e11)
      (mkj p35 (mkj (mpair (mpair (mpair (mpair (mpair p27 p1) p70) p3) (mr p41)) p55) (mkj (mr p20) (mj p54 (mj p3 p65)))))
      (mkj p61 (mj p1 p89)) (mj (mpair (mpair (mpair (mpair p6 ms) mi) mi) ms) mi)))
  (splice e1 e8.rev (fun _ _ _ f g =>
    routes (((((g.l e3.rev).l e10).l e0).rt e7).rt e5)
      (((((f.l e9).l e2).l e6).rt e4.rev).rt e11)
      (mkj p35 (mkj (mpair (mpair (mpair p27 (mpair p26 (mpair p70 p1))) p73) p72) (mkj (mr p52) (mkj p3 (mj p54 p65)))))
      (mkj p61 (mkj p6 (mj p1 p28))) (mj (mpair (mpair p6 (mpair p6 p14)) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_1_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a1 (a9+(a10+a11)) (((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+(a2+(a3+(a4+a5))))+(a6+(a7+a8))) :=
  Cut.right
  (splice e1 e9.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e7).rt e8).rt e3).rt e11)
      (((((f.l e10.rev).l e4.rev).l e5.rev).rt e2.rev).rt e6.rev)
      (mkj p58 (mj (mpair (mpair (mpair (mpair (mpair p48 p4) p108) p72) p26) p55) (mkj p27 (mkj p54 (mj p27 p59)))))
      (mj (mpair (mpair (mpair p14 mi) p3) mi) mi) (mkj p6 (mkj p6 p89))))
  (Cut.right
  (splice e1 e10 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e7).rt e8).rt e3).rt e11)
      (((((f.rev.l e4.rev).l e5.rev).rt e9.rev).rt e2.rev).rt e6.rev)
      (mkj p35 (mj (mpair (mpair (mpair (mpair (mpair p58 p4) p73) (mr p52)) (mr p60)) p3) (mkj p27 (mkj p54 (mkj p3 p65)))))
      (mj (mpair (mpair (mpair p14 mi) p3) mi) mi) (mkj p6 (mkj p6 (mkj p1 p28)))))
  (splice e1 e11 (fun _ _ _ f g =>
    routes (((((g.l e10).l e0).rt e2).rt e8.rev).rt e5)
      (((((f.l e9).l e3.rev).l e4.rev).l e7).l e6)
      (mkj p35 (mj (mpair (mpair (mpair (mpair p58 p51) p48) (mr p20)) (mr p52)) (mj p70 (mj p27 (mj p27 p59)))))
      p63 (mj p6 p8))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_2_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a2 (a6+(a7+a8)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+(a3+(a4+a5)))+(a9+(a10+a11))) :=
  Cut.right
  (splice e2 e6.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e3.rev).l e10).l e0).rt e7).rt e5)
      (((((f.rev.rt e1.rev).rt e9.rev).rt e8.rev).rt e4.rev).rt e11)
      (mj (mpair (mpair (mpair (mpair p64 (mpair p108 (mpair p26 p4))) p17) (mr p52)) (mpair (mpair (mpair (mpair (mpair mi p9) p6) ms) p4) ms)) mi)
      (mkj p61 (mkj p6 (mj p1 p28))) (mj (mpair (mpair (mpair p57 mi) mi) ms) mi)))
  (Cut.right
  (splice e2 e7 (fun _ _ _ f g =>
    routes (((((g.rev.l e8).l e4).l e10).l e0).rt e6.rev)
      (((((f.rev.l e5.rev).rt e1.rev).rt e9.rev).rt e3).rt e11)
      (mj (mpair (mpair (mpair (mr p39) (mpair p73 (mpair (mr (ml (ml p7))) p51))) p3) (mpair (mpair (mpair (mpair (mpair p72 mi) p53) p0) p4) ms)) mi)
      (mkj p6 (mj p1 (mj p6 p28))) (mj (mpair (mpair (mpair (mpair p61 ms) p0) mi) mi) mi)))
  (splice e2 e8 (fun _ _ _ f g =>
    routes (((((f.rev.l e3.rev).l e10).l e0).rt e7).rt e5)
      (((((g.rev.l e9.rev).l e1.rev).l e6).rt e4.rev).rt e11)
      (mkj (mr p22) (mkj (mpair (mpair (mpair p27 (mpair (mr p9) (mpair p70 p4))) p73) p72) (mkj (mr p52) (mkj p3 (mj p54 p65)))))
      (mkj p61 (mkj p6 (mj p1 p28))) (mj (mpair (mpair p6 p102) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_2_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a2 (a9+(a10+a11)) ((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+(a3+(a4+a5)))+(a6+(a7+a8))) :=
  Cut.right
  (splice e2 e9.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e3).rt e4).rt e7.rev).rt e6.rev)
      (((((f.rev.l e8).l e5.rev).rt e1.rev).rt e10).rt e11)
      (mkj p35 (mkj (mpair (mpair (mpair (mpair (mr (ml p20)) (mpair (mr p20) p1)) (mr p9)) p17) p3) (mkj p17 (mkj p3 (mkj p55 p106)))))
      (mkj p6 (mj p75 mi)) (mkj p41 (mkj p1 (mkj p1 p28)))))
  (Cut.right
  (splice e2 e10 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e3).rt e4).rt e7.rev).rt e6.rev)
      (((((f.l e1).l e9).l e8).l e5.rev).rt e11)
      (mkj (mr p22) (mkj (mpair (mpair (mr (ml (ml p20))) (mpair (mr (ml p20)) (mpair p27 (mpair (mr p9) p1)))) p3) (mkj p17 (mkj p3 (mkj p55 p106)))))
      (mkj p6 (mj p75 mi)) (mkj p41 (mj p20 (mj p19 p69)))))
  (splice e2 e11 (fun _ _ _ f g =>
    routes (((((g.l e10).l e0).rt e8.rev).rt e7.rev).rt e6.rev)
      (((((f.l e1).l e9).l e3.rev).l e4.rev).l e5.rev)
      (mkj (mr p22) (mj (mpair (mpair (mpair (mpair p35 p51) (mr p20)) p72) p27) (mj (mr p20) (mj p72 (mj p27 p65)))))
      (mkj p6 (mj p82 mi)) (mj p61 (mj p20 (mj p19 p69))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_3_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a6+(a7+a8)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+(a4+a5))+(a9+(a10+a11))) :=
  Cut.right
  (splice e3 e6.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e10).l e0).rt e2).rt e8.rev).rt e5)
      (((((f.rev.rt e9).rt e1).rt e7).rt e4.rev).rt e11)
      (mkj (mr p22) (mkj (mpair (mpair (mpair (mpair (mpair p1 p70) p64) p17) p26) p72) (mkj p25 (mkj p3 (mkj p27 p59)))))
      p63 (mj (mpair (mpair (mpair (mpair ms p17) mi) mi) ms) mi)))
  (Cut.right
  (splice e3 e7 (fun _ _ _ f g =>
    routes (((((g.rev.l e10).l e0).rt e2).rt e8.rev).rt e5)
      (((((f.l e9.rev).l e1.rev).l e6).rt e4.rev).rt e11)
      (mkj p90 (mkj (mpair (mpair (mpair p27 (mpair p64 (mpair p70 p1))) p26) p72) (mkj p25 (mkj p3 (mkj p27 p59)))))
      p63 (mj (mpair (mpair p6 p102) ms) mi)))
  (splice e3 e8.rev (fun _ _ _ f g =>
    routes (((((g.rev.l e10).l e0).rt e2.rev).rt e7).rt e5)
      (((((f.l e9.rev).l e1.rev).l e6).rt e4.rev).rt e11)
      (mkj p90 (mkj (mpair (mpair (mpair p27 (mpair p64 (mpair p70 p1))) p26) p72) (mkj p25 (mkj p3 (mkj p27 p59)))))
      (mj (mpair (mpair (mpair p1 (mpair p7 ms)) p0) mi) mi) (mj (mpair (mpair p6 p102) ms) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_3_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a3 (a9+(a10+a11)) (((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+(a4+a5))+(a6+(a7+a8))) :=
  Cut.right
  (splice e3 e9 (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e2.rev).rt e7).rt e4.rev).rt e11)
      (((((g.l e8).l e5.rev).rt e10.rev).rt e1).rt e6.rev)
      (mkj (mr p22) (mkj (mpair (mpair (mpair (mpair (mr p52) (mpair (mr p20) p4)) p17) p64) p70) (mkj p3 (mkj p27 (mkj p3 p106)))))
      p96 (mkj p6 (mkj p1 (mkj p6 p28)))))
  (Cut.right
  (splice e3 e10 (fun _ _ _ f g =>
    routes (((((g.l e0).rt e4).rt e8).rt e2.rev).rt e6.rev)
      (((((f.l e9.rev).l e1.rev).l e7.rev).l e5.rev).rt e11)
      (mkj p90 (mkj (mpair (mpair (mr (ml p52)) (mpair p73 (mpair (mr p39) (mpair p27 p1)))) p3) (mkj p17 (mkj p25 (mkj p3 p106)))))
      (mkj p6 p81) (mkj p41 (mj p20 (mj p6 p69)))))
  (splice e3 e11.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e10).l e0).rt e2.rev).rt e7).rt e5)
      (((((g.rev.l e4.rev).l e8.rev).l e9.rev).l e1.rev).l e6)
      (mkj p90 (mj (mpair (mpair (mpair (mpair (mr p22) p111) (mr p9)) p108) (mr p52)) (mj p70 (mj p48 (mj p3 p65)))))
      (mj (mpair (mpair (mpair p1 (mpair p7 ms)) p0) mi) mi) (mj p6 (mj p1 (mj p1 p28))))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_4_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a4 (a6+(a7+a8)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a5)+(a9+(a10+a11))) :=
  Cut.right
  (splice e4 e6 (fun _ _ _ f g =>
    routes (((((f.l e10).l e0).rt e2).rt e8.rev).rt e5)
      (((((g.rt e7.rev).rt e1.rev).rt e9.rev).rt e3).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mr (ml p39)) (mpair p108 p1)) p64) p55) p25) (mpair (mpair (mpair (mpair (mpair mi ms) p53) p0) p4) ms)) mi)
      p63 (mj (mpair (mpair (mpair (mpair ms p11) p0) mi) mi) mi)))
  (Cut.right
  (splice e4 e7 (fun _ _ _ f g =>
    routes (((((f.l e10).l e0).rt e8).rt e2.rev).rt e6.rev)
      (((((g.rev.l e5.rev).rt e1.rev).rt e9.rev).rt e3).rt e11)
      (mj (mpair (mpair (mpair (mpair (mpair (mr (ml (ml p39))) (mpair p73 p1)) p3) p64) p3) (mpair (mpair (mpair (mpair (mpair p27 mi) p53) p0) p4) ms)) mi)
      (mkj p6 (mkj p6 (mkj p19 p69))) (mj (mpair (mpair (mpair (mpair p61 ms) p0) mi) mi) mi)))
  (splice e4 e8.rev (fun _ _ _ f g =>
    routes (((((f.l e3).l e9.rev).l e0).rt e7.rev).rt e6.rev)
      (((((g.rev.l e5.rev).rt e2.rev).rt e1.rev).rt e10).rt e11)
      (mj (mpair (mpair (mpair (mpair (mr (ml (ml p39))) (mpair p26 (mpair p64 p1))) p3) p3) (mpair (mpair (mpair (mpair (mpair p27 mi) p4) p4) p0) ms)) mi)
      (mkj p6 (mkj p20 p31)) (mkj p41 (mkj p1 p103)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_4_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a4 (a9+(a10+a11)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a5)+(a6+(a7+a8))) :=
  Cut.right
  (splice e4 e9.rev (fun _ _ _ f g =>
    routes (((((g.l e0).rt e7.rev).rt e2).rt e3).rt e11)
      (((((f.rev.l e8).l e5.rev).rt e10.rev).rt e1).rt e6.rev)
      (mkj p90 (mkj (mpair (mpair (mpair (mpair p25 (mpair (mr p20) p1)) p17) p64) p70) (mkj p3 (mkj p27 (mkj p27 p106)))))
      (mj (mpair (mpair (mpair p14 p55) mi) mi) mi) (mkj p6 (mkj p1 (mkj p6 p28)))))
  (Cut.right
  (splice e4 e10.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e3.rev).rt e2.rev).rt e7).rt e5)
      (((((g.rev.l e8.rev).l e9.rev).l e1.rev).l e6).rt e11)
      (mkj p99 (mkj (mpair (mpair p26 (mpair (mr (ml p39)) (mpair p27 (mpair p72 p4)))) p3) (mkj p27 (mkj p3 (mkj p27 p106)))))
      (mj (mpair (mpair (mpair p14 p17) p0) mi) mi) (mkj p41 (mj p6 p31))))
  (splice e4 e11 (fun _ _ _ f g =>
    routes (((((g.l e10).l e0).rt e8).rt e2.rev).rt e6.rev)
      (((((f.l e3).l e9.rev).l e1.rev).l e7.rev).l e5.rev)
      (mj (mpair (mpair (mpair (mpair (mpair (mr (ml (ml p39))) p51) (mr p20)) p64) p70) (mpair p25 (mpair p27 (mpair p25 (mpair p3 (mpair p3 mi)))))) mi)
      (mkj p6 (mkj p6 (mkj p19 p69))) (mj p61 (mj p6 p31)))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_5_6 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a5 (a6+(a7+a8)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a4)+(a9+(a10+a11))) :=
  Cut.right
  (splice e5 e6.rev (fun _ _ _ f g =>
    routes (((((g.l e2.rev).l e8).l e4).l e10).l e0)
      (((((f.rev.rt e7.rev).rt e1.rev).rt e9.rev).rt e3).rt e11)
      (mj (mpair (mpair (mr (ml p39)) (mpair p108 (mpair p25 (mpair p55 (mpair (mr p9) p4))))) (mpair (mpair (mpair (mpair (mpair mi ms) p53) p0) p4) ms)) mi)
      (mj p1 (mj p7 p89)) (mj (mpair (mpair (mpair (mpair ms p11) p0) mi) mi) mi)))
  (Cut.right
  (splice e5 e7.rev (fun _ _ _ f g =>
    routes (((((f.l e4).l e3).l e9.rev).l e0).rt e6.rev)
      (((((g.rev.rt e8).rt e2.rev).rt e1.rev).rt e10).rt e11)
      (mj (mpair (mpair (mpair (mr (ml (ml p39))) (mpair p26 (mpair p64 (mpair (mr p9) p1)))) p27) (mpair (mpair (mpair (mpair (mpair mi ms) p4) p4) p0) ms)) mi)
      (mkj p6 (mj p1 p31)) (mkj p41 (mkj p1 p79))))
  (splice e5 e8 (fun _ _ _ f g =>
    routes (((((f.l e4).l e10).l e0).rt e2.rev).rt e6.rev)
      (((((g.rev.rt e7.rev).rt e1.rev).rt e9.rev).rt e3).rt e11)
      (mkj p99 (mkj (mpair (mpair (mpair (mpair p37 (mr p39)) p70) (mr p9)) p72) (mkj p3 (mkj p25 (mj p54 p65)))))
      (mkj p6 (mkj p6 p31)) (mj (mpair (mpair (mpair (mpair ms p11) p0) mi) mi) mi))))

include e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 in
set_option maxHeartbeats 1200000 in
private lemma cut5_14203_5_9 :
    Cut J ({w0}+({w1}+({w2}+({w3}+({w4}))))) a5 (a9+(a10+a11)) ((((((({w0}+({w1}+({w2}+({w3}+({w4})))))+a0)+a1)+a2)+a3)+a4)+(a6+(a7+a8))) :=
  Cut.right
  (splice e5 e9 (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e7.rev).rt e2).rt e3).rt e11)
      (((((g.rev.rt e8.rev).rt e4.rev).rt e10.rev).rt e1).rt e6.rev)
      (mkj p90 (mkj (mpair (mpair (mpair (mpair (mpair p4 (mr p20)) p25) p17) p64) p70) (mkj p3 (mkj p27 (mkj p27 p106)))))
      (mj (mpair (mpair (mpair p14 p55) mi) mi) mi) (mkj p6 (mkj p1 (mj (mpair p21 ms) mi)))))
  (Cut.right
  (splice e5 e10.rev (fun _ _ _ f g =>
    routes (((((f.rev.l e0).rt e7.rev).rt e2).rt e3).rt e11)
      (((((g.rev.rt e4).rt e8).rt e9).rt e1).rt e6.rev)
      (mkj p99 (mkj (mpair (mpair (mpair (mpair (mpair p4 (mr p9)) (mr (ml p20))) p27) p64) p70) (mkj p3 (mkj p27 (mkj p27 p106)))))
      (mj (mpair (mpair (mpair p14 p55) mi) mi) mi) (mkj p6 (mkj p1 p83))))
  (splice e5 e11 (fun _ _ _ f g =>
    routes (((((f.l e7).l e2.rev).l e3.rev).l e10).l e0)
      (((((g.rev.rt e4).rt e8).rt e9).rt e1).rt e6.rev)
      (mj (mpair (mpair (mr (ml (ml p39))) (mpair p3 (mpair (mr p9) (mpair (mr p9) (mpair p108 p1))))) (mpair (mpair (mpair (mpair (mpair mi p53) p19) ms) p4) ms)) mi)
      (mj p1 (mj p7 (mj p6 p69))) (mkj p6 (mkj p1 p83)))))

end

set_option maxHeartbeats 2000000 in
theorem ex5_14203 (w0 w1 w2 w3 w4 : Fin n) : Case J L [w0,w1,w2,w3,w4] [w1,w4,w2,w0,w3] := by
  rintro _ _ ⟨a0, _, rfl, e0, ⟨a1, _, rfl, e1, ⟨a2, _, rfl, e2, ⟨a3, _, rfl, e3, ⟨a4, a5, rfl, e4, e5⟩⟩⟩⟩⟩ ⟨a6, _, rfl, e6, ⟨a7, _, rfl, e7, ⟨a8, _, rfl, e8, ⟨a9, _, rfl, e9, ⟨a10, a11, rfl, e10, e11⟩⟩⟩⟩⟩ _ _ I hi _ hn hp hq np nq bound hc _
  have hI : I.val = ({w0}+({w1}+({w2}+({w3}+({w4}))))) := by
    rw [hi]
    simp only [list_step, Multiset.coe_nil, add_zero]
  suffices h : Apart J (a0 + (a1 + (a2 + (a3 + (a4 + a5))))) (a6 + (a7 + (a8 + (a9 + (a10 + a11))))) I.val from (h hn).cut hc hn np nq
  refine Cut.run (T := I.val) ?_ bound hp hq rfl
  rw [hI]
  exact Cut.left
    (Cut.triple
    (cut5_14203_0_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_14203_0_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_14203_1_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_14203_1_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_14203_2_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_14203_2_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_14203_3_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_14203_3_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.left
    (Cut.triple
    (cut5_14203_4_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_14203_4_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))
    (Cut.triple
    (cut5_14203_5_6 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11)
    (cut5_14203_5_9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11))))))



/- Check the finite table by conjunction, so each entry is checked against
its own order without carrying the remaining disjunction into a case. -/
private def AllCases (J : SimpleGraph (Fin n)) (L : ℕ) (l : List (Fin n)) :
    List (List (Fin n)) → Prop
  | [] => True
  | t :: ts => Case J L l t ∧ AllCases J L l ts

private lemma byTable {l t : List (Fin n)} {ts : List (List (Fin n))}
    (hm : t ∈ ts) (h : AllCases J L l ts) : Case J L l t := by
  induction ts with
  | nil => simp at hm
  | cons u us ih =>
    change Case J L l u ∧ AllCases J L l us at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact ih hm h.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem dispatch5 (w0 w1 w2 w3 w4 : Fin n) (t : List (Fin n))
    (h : t.Perm [w0,w1,w2,w3,w4]) : Case J L [w0,w1,w2,w3,w4] t := by
  have hm := List.mem_permutations'.mpr h
  change t ∈ [[w0,w1,w2,w3,w4],
    [w1,w0,w2,w3,w4],
    [w1,w2,w0,w3,w4],
    [w1,w2,w3,w0,w4],
    [w1,w2,w3,w4,w0],
    [w0,w2,w1,w3,w4],
    [w2,w0,w1,w3,w4],
    [w2,w1,w0,w3,w4],
    [w2,w1,w3,w0,w4],
    [w2,w1,w3,w4,w0],
    [w0,w2,w3,w1,w4],
    [w2,w0,w3,w1,w4],
    [w2,w3,w0,w1,w4],
    [w2,w3,w1,w0,w4],
    [w2,w3,w1,w4,w0],
    [w0,w2,w3,w4,w1],
    [w2,w0,w3,w4,w1],
    [w2,w3,w0,w4,w1],
    [w2,w3,w4,w0,w1],
    [w2,w3,w4,w1,w0],
    [w0,w1,w3,w2,w4],
    [w1,w0,w3,w2,w4],
    [w1,w3,w0,w2,w4],
    [w1,w3,w2,w0,w4],
    [w1,w3,w2,w4,w0],
    [w0,w3,w1,w2,w4],
    [w3,w0,w1,w2,w4],
    [w3,w1,w0,w2,w4],
    [w3,w1,w2,w0,w4],
    [w3,w1,w2,w4,w0],
    [w0,w3,w2,w1,w4],
    [w3,w0,w2,w1,w4],
    [w3,w2,w0,w1,w4],
    [w3,w2,w1,w0,w4],
    [w3,w2,w1,w4,w0],
    [w0,w3,w2,w4,w1],
    [w3,w0,w2,w4,w1],
    [w3,w2,w0,w4,w1],
    [w3,w2,w4,w0,w1],
    [w3,w2,w4,w1,w0],
    [w0,w1,w3,w4,w2],
    [w1,w0,w3,w4,w2],
    [w1,w3,w0,w4,w2],
    [w1,w3,w4,w0,w2],
    [w1,w3,w4,w2,w0],
    [w0,w3,w1,w4,w2],
    [w3,w0,w1,w4,w2],
    [w3,w1,w0,w4,w2],
    [w3,w1,w4,w0,w2],
    [w3,w1,w4,w2,w0],
    [w0,w3,w4,w1,w2],
    [w3,w0,w4,w1,w2],
    [w3,w4,w0,w1,w2],
    [w3,w4,w1,w0,w2],
    [w3,w4,w1,w2,w0],
    [w0,w3,w4,w2,w1],
    [w3,w0,w4,w2,w1],
    [w3,w4,w0,w2,w1],
    [w3,w4,w2,w0,w1],
    [w3,w4,w2,w1,w0],
    [w0,w1,w2,w4,w3],
    [w1,w0,w2,w4,w3],
    [w1,w2,w0,w4,w3],
    [w1,w2,w4,w0,w3],
    [w1,w2,w4,w3,w0],
    [w0,w2,w1,w4,w3],
    [w2,w0,w1,w4,w3],
    [w2,w1,w0,w4,w3],
    [w2,w1,w4,w0,w3],
    [w2,w1,w4,w3,w0],
    [w0,w2,w4,w1,w3],
    [w2,w0,w4,w1,w3],
    [w2,w4,w0,w1,w3],
    [w2,w4,w1,w0,w3],
    [w2,w4,w1,w3,w0],
    [w0,w2,w4,w3,w1],
    [w2,w0,w4,w3,w1],
    [w2,w4,w0,w3,w1],
    [w2,w4,w3,w0,w1],
    [w2,w4,w3,w1,w0],
    [w0,w1,w4,w2,w3],
    [w1,w0,w4,w2,w3],
    [w1,w4,w0,w2,w3],
    [w1,w4,w2,w0,w3],
    [w1,w4,w2,w3,w0],
    [w0,w4,w1,w2,w3],
    [w4,w0,w1,w2,w3],
    [w4,w1,w0,w2,w3],
    [w4,w1,w2,w0,w3],
    [w4,w1,w2,w3,w0],
    [w0,w4,w2,w1,w3],
    [w4,w0,w2,w1,w3],
    [w4,w2,w0,w1,w3],
    [w4,w2,w1,w0,w3],
    [w4,w2,w1,w3,w0],
    [w0,w4,w2,w3,w1],
    [w4,w0,w2,w3,w1],
    [w4,w2,w0,w3,w1],
    [w4,w2,w3,w0,w1],
    [w4,w2,w3,w1,w0],
    [w0,w1,w4,w3,w2],
    [w1,w0,w4,w3,w2],
    [w1,w4,w0,w3,w2],
    [w1,w4,w3,w0,w2],
    [w1,w4,w3,w2,w0],
    [w0,w4,w1,w3,w2],
    [w4,w0,w1,w3,w2],
    [w4,w1,w0,w3,w2],
    [w4,w1,w3,w0,w2],
    [w4,w1,w3,w2,w0],
    [w0,w4,w3,w1,w2],
    [w4,w0,w3,w1,w2],
    [w4,w3,w0,w1,w2],
    [w4,w3,w1,w0,w2],
    [w4,w3,w1,w2,w0],
    [w0,w4,w3,w2,w1],
    [w4,w0,w3,w2,w1],
    [w4,w3,w0,w2,w1],
    [w4,w3,w2,w0,w1],
    [w4,w3,w2,w1,w0]] at hm
  exact byTable hm
    ⟨ex5_01234 w0 w1 w2 w3 w4,
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_01243 w4 w3 w2 w1 w0)))),
     Case.swap (Case.rev (Case.swap (Case.rev (Case.swap (ex5_01342 w4 w3 w0 w2 w1))))),
     Case.swap (Case.rev (Case.swap (Case.rev (Case.swap (ex5_02341 w4 w0 w3 w2 w1))))),
     Case.swap (Case.rev (ex5_04321 w0 w4 w3 w2 w1)),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_01324 w4 w3 w2 w1 w0)))),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_01342 w4 w3 w2 w1 w0)))),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_01432 w4 w3 w2 w1 w0)))),
     Case.swap (Case.rev (Case.swap (Case.rev (Case.swap (ex5_02431 w4 w0 w3 w1 w2))))),
     Case.swap (Case.rev (ex5_03421 w0 w4 w3 w1 w2)),
     ex5_02314 w0 w1 w2 w3 w4,
     Case.swap (Case.rev (Case.swap (Case.rev (Case.swap (ex5_02413 w4 w1 w3 w0 w2))))),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_03412 w4 w3 w2 w1 w0)))),
     Case.swap (Case.rev (Case.swap (Case.rev (Case.swap (ex5_03421 w4 w0 w1 w3 w2))))),
     Case.swap (Case.rev (ex5_02431 w0 w4 w1 w3 w2)),
     ex5_02341 w0 w1 w2 w3 w4,
     Case.swap (Case.rev (Case.swap (Case.rev (Case.swap (ex5_12403 w1 w4 w3 w0 w2))))),
     Case.swap (Case.rev (Case.swap (Case.rev (Case.swap (ex5_13402 w1 w4 w0 w3 w2))))),
     Case.swap (Case.rev (ex5_10432 w1 w0 w4 w3 w2)),
     Case.swap (Case.rev (ex5_01432 w0 w1 w4 w3 w2)),
     ex5_01324 w0 w1 w2 w3 w4,
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_02143 w4 w3 w2 w1 w0)))),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_02413 w4 w3 w2 w1 w0)))),
     Case.swap (Case.rev (Case.swap (Case.rev (Case.swap (ex5_03241 w4 w0 w2 w3 w1))))),
     Case.swap (Case.rev (ex5_04231 w0 w4 w2 w3 w1)),
     Case.swap (ex5_02314 w0 w3 w1 w2 w4),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_02341 w4 w3 w2 w1 w0)))),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_02431 w4 w3 w2 w1 w0)))),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_04231 w4 w3 w2 w1 w0)))),
     Case.swap (Case.rev (ex5_03241 w0 w4 w2 w1 w3)),
     ex5_03214 w0 w1 w2 w3 w4,
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_03241 w4 w3 w2 w1 w0)))),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_03421 w4 w3 w2 w1 w0)))),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_04321 w4 w3 w2 w1 w0)))),
     Case.swap (Case.rev (ex5_02341 w0 w4 w1 w2 w3)),
     ex5_03241 w0 w1 w2 w3 w4,
     Case.rev (ex5_14203 w4 w3 w2 w1 w0),
     Case.rev (ex5_12403 w4 w3 w2 w1 w0),
     Case.swap (Case.rev (ex5_10342 w1 w0 w4 w2 w3)),
     Case.swap (Case.rev (ex5_01342 w0 w1 w4 w2 w3)),
     ex5_01342 w0 w1 w2 w3 w4,
     ex5_10342 w0 w1 w2 w3 w4,
     ex5_13042 w0 w1 w2 w3 w4,
     ex5_13402 w0 w1 w2 w3 w4,
     Case.swap (Case.rev (Case.swap (ex5_02431 w0 w1 w2 w3 w4))),
     Case.swap (ex5_02413 w0 w3 w1 w4 w2),
     Case.swap (ex5_12403 w3 w0 w1 w4 w2),
     Case.rev (ex5_13402 w4 w3 w2 w1 w0),
     Case.rev (ex5_13042 w4 w3 w2 w1 w0),
     Case.swap (Case.rev (Case.swap (ex5_02413 w0 w1 w2 w3 w4))),
     ex5_03412 w0 w1 w2 w3 w4,
     Case.swap (ex5_13402 w3 w0 w4 w1 w2),
     Case.rev (ex5_10432 w4 w3 w2 w1 w0),
     Case.rev (ex5_10342 w4 w3 w2 w1 w0),
     Case.swap (Case.rev (ex5_02143 w0 w2 w1 w4 w3)),
     ex5_03421 w0 w1 w2 w3 w4,
     Case.swap (Case.rev (Case.swap (ex5_12403 w0 w1 w2 w3 w4))),
     Case.swap (Case.swap (Case.rev (Case.swap (ex5_10342 w3 w4 w0 w2 w1)))),
     Case.rev (ex5_10243 w4 w3 w2 w1 w0),
     Case.swap (Case.rev (ex5_01243 w0 w1 w2 w4 w3)),
     ex5_01243 w0 w1 w2 w3 w4,
     ex5_10243 w0 w1 w2 w3 w4,
     Case.swap (Case.rev (Case.swap (Case.rev (Case.swap (ex5_10342 w3 w4 w0 w2 w1))))),
     ex5_12403 w0 w1 w2 w3 w4,
     Case.swap (Case.rev (Case.swap (ex5_03421 w0 w1 w2 w3 w4))),
     ex5_02143 w0 w1 w2 w3 w4,
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_10342 w4 w3 w2 w1 w0)))),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_10432 w4 w3 w2 w1 w0)))),
     Case.swap (Case.rev (ex5_13402 w3 w0 w4 w1 w2)),
     Case.swap (Case.rev (ex5_03412 w0 w3 w4 w1 w2)),
     ex5_02413 w0 w1 w2 w3 w4,
     Case.swap (ex5_13042 w2 w0 w4 w1 w3),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_13402 w4 w3 w2 w1 w0)))),
     Case.swap (Case.rev (ex5_12403 w3 w0 w1 w4 w2)),
     Case.swap (Case.rev (ex5_02413 w0 w3 w1 w4 w2)),
     ex5_02431 w0 w1 w2 w3 w4,
     Case.swap (Case.rev (Case.swap (ex5_13402 w0 w1 w2 w3 w4))),
     Case.swap (Case.rev (Case.swap (ex5_13042 w0 w1 w2 w3 w4))),
     Case.swap (Case.rev (Case.swap (ex5_10342 w0 w1 w2 w3 w4))),
     Case.swap (Case.rev (Case.swap (ex5_01342 w0 w1 w2 w3 w4))),
     Case.swap (ex5_01342 w0 w1 w4 w2 w3),
     Case.swap (ex5_10342 w1 w0 w4 w2 w3),
     Case.rev (Case.swap (Case.rev (Case.swap (ex5_12403 w4 w3 w2 w1 w0)))),
     ex5_14203 w0 w1 w2 w3 w4,
     Case.swap (Case.rev (Case.swap (ex5_03241 w0 w1 w2 w3 w4))),
     Case.swap (ex5_02341 w0 w4 w1 w2 w3),
     Case.rev (ex5_04321 w4 w3 w2 w1 w0),
     Case.rev (ex5_03421 w4 w3 w2 w1 w0),
     Case.rev (ex5_03241 w4 w3 w2 w1 w0),
     Case.rev (ex5_03214 w4 w3 w2 w1 w0),
     Case.swap (ex5_03241 w0 w4 w2 w1 w3),
     Case.rev (ex5_04231 w4 w3 w2 w1 w0),
     Case.rev (ex5_02431 w4 w3 w2 w1 w0),
     Case.rev (ex5_02341 w4 w3 w2 w1 w0),
     Case.rev (ex5_02314 w4 w3 w2 w1 w0),
     ex5_04231 w0 w1 w2 w3 w4,
     Case.swap (Case.swap (Case.rev (Case.swap (ex5_03241 w4 w0 w2 w3 w1)))),
     Case.rev (ex5_02413 w4 w3 w2 w1 w0),
     Case.rev (ex5_02143 w4 w3 w2 w1 w0),
     Case.swap (Case.rev (ex5_01324 w0 w1 w3 w2 w4)),
     ex5_01432 w0 w1 w2 w3 w4,
     ex5_10432 w0 w1 w2 w3 w4,
     Case.swap (Case.swap (Case.rev (Case.swap (ex5_13402 w1 w4 w0 w3 w2)))),
     Case.swap (Case.swap (Case.rev (Case.swap (ex5_12403 w1 w4 w3 w0 w2)))),
     Case.swap (Case.rev (Case.swap (ex5_02341 w0 w1 w2 w3 w4))),
     Case.swap (ex5_02431 w0 w4 w1 w3 w2),
     Case.swap (Case.swap (Case.rev (Case.swap (ex5_03421 w4 w0 w1 w3 w2)))),
     Case.rev (ex5_03412 w4 w3 w2 w1 w0),
     Case.swap (Case.swap (Case.rev (Case.swap (ex5_02413 w4 w1 w3 w0 w2)))),
     Case.swap (Case.rev (Case.swap (ex5_02314 w0 w1 w2 w3 w4))),
     Case.swap (ex5_03421 w0 w4 w3 w1 w2),
     Case.swap (Case.swap (Case.rev (Case.swap (ex5_02431 w4 w0 w3 w1 w2)))),
     Case.rev (ex5_01432 w4 w3 w2 w1 w0),
     Case.rev (ex5_01342 w4 w3 w2 w1 w0),
     Case.rev (ex5_01324 w4 w3 w2 w1 w0),
     ex5_04321 w0 w1 w2 w3 w4,
     Case.swap (Case.swap (Case.rev (Case.swap (ex5_02341 w4 w0 w3 w2 w1)))),
     Case.swap (Case.swap (Case.rev (Case.swap (ex5_01342 w4 w3 w0 w2 w1)))),
     Case.rev (ex5_01243 w4 w3 w2 w1 w0),
     Case.rev (ex5_01234 w4 w3 w2 w1 w0),
     trivial⟩

end PathExchange

theorem OMA.solution : OMA.R_hippchen_longest_paths_conjecture_R1.H1 := by
  intro N k _ hk G hc a b c d p q hp hq hl _
  apply PathExchange.case_apply hp hq hc (by omega)
  intro l t he h
  rcases l with _ | ⟨w0, l⟩
  · exact PathExchange.dispatch0 t h
  rcases l with _ | ⟨w1, l⟩
  · exact PathExchange.dispatch1 w0 t h
  rcases l with _ | ⟨w2, l⟩
  · exact PathExchange.dispatch2 w0 w1 t h
  rcases l with _ | ⟨w3, l⟩
  · exact PathExchange.dispatch3 w0 w1 w2 t h
  rcases l with _ | ⟨w4, l⟩
  · exact PathExchange.dispatch4 w0 w1 w2 w3 t h
  rcases l with _ | ⟨w5, l⟩
  · exact PathExchange.dispatch5 w0 w1 w2 w3 w4 t h
  simp only [List.length_cons] at he
  omega
