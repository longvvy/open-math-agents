import OMAReductions.R_arxiv_2208_07335_R1
-- Credit: @longvvy

/- Two adjacent vertices of degree eight force three terminal cliques.
A rooted clique argument gives six-connectivity. Uncrossing separations
and rerouting five paths then produces the seven branch sets.
The exchange argument adapts A. Schrijver, A short proof of Mader's
S-paths theorem, J. Combin. Theory Ser. B 82 (2001), 319-321. -/

namespace W33
open OMA.S_arxiv_2208_07335
variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
private lemma matchColors (s : Finset V) (f g : V → Fin 7)
    (hf : Set.InjOn f s) (hg : Set.InjOn g s) :
    ∃ p : Equiv.Perm (Fin 7), ∀ x ∈ s, p (f x) = g x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert x s hx ih =>
    have hs : (s : Set V) ⊆ (↑(insert x s : Finset V) : Set V) :=
      fun _ h => Finset.mem_insert_of_mem h
    obtain ⟨p, hp⟩ := ih (hf.mono hs) (hg.mono hs)
    refine ⟨p.trans (Equiv.swap (p (f x)) (g x)), ?_⟩
    intro y hy
    change Equiv.swap _ _ (p (f y)) = g y
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Equiv.swap_apply_left _ _
    · have hne : y ≠ x := by rintro rfl; contradiction
      rw [Equiv.swap_apply_of_ne_of_ne, hp _ hy]
      · exact fun h => hne (hf (hs hy) (Finset.mem_insert_self _ _) (p.injective h))
      · rw [hp _ hy]
        exact fun h => hne (hg (hs hy) (Finset.mem_insert_self _ _) h)

private lemma properColor (crit : IsCritical8 G) (S : Set V) (z : V) (hz : z ∉ S) :
    ∃ c : V → Fin 7, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
  classical
  have hm : IsMinor (G.induce S) G := by
    refine ⟨fun x => {x.val}, fun x => ⟨_, rfl⟩, ?_, ?_, fun x y h => ⟨_, rfl, _, rfl, h⟩⟩
    · intro x
      refine { nonempty := ⟨⟨_, rfl⟩⟩, preconnected := ?_ }
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      change a = x.val at ha
      change b = x.val at hb
      subst a; subst b
      exact .refl _
    · exact fun _ _ h => Set.disjoint_singleton.mpr (fun e => h (Subtype.ext e))
  have hn : ¬ Nonempty ((G.induce S) ≃g G) := by
    rintro ⟨e⟩
    have he := Fintype.card_congr e.toEquiv
    have hlt := Fintype.card_lt_of_injective_not_surjective
      (Subtype.val : S → V) Subtype.val_injective (fun h => by
        obtain ⟨x,rfl⟩ := h z
        exact hz x.property)
    exact hlt.ne he
  obtain ⟨c⟩ := crit.2 _ _ hm hn
  refine ⟨fun x => if h : x ∈ S then c ⟨x,h⟩ else 0, ?_⟩
  intro x hx y hy h
  simp only [dif_pos hx, dif_pos hy]
  exact c.valid h

/-- In a contraction-critical graph, every component outside a clique touches
each vertex of the clique. Otherwise two colorings agree after relabeling. -/
private lemma touches (crit : IsCritical8 G) (K D : Set V)
    (cl : G.IsClique K) (hne : D.Nonempty) (hd : Disjoint K D)
    (boundary : ∀ x ∈ D, ∀ y ∉ D, G.Adj x y → y ∈ K)
    (z : V) (hz : z ∈ K) : ∃ x ∈ D, G.Adj x z := by
  classical
  by_contra! bad
  let T := K \ {z}
  obtain ⟨d,hd'⟩ := hne
  obtain ⟨f,hf⟩ := properColor crit (D ∪ T) z (by
    simp [T, Set.disjoint_left.mp hd hz])
  obtain ⟨g,hg⟩ := properColor crit Dᶜ d (by simpa)
  have out : ∀ {x}, x ∈ T → x ∈ Dᶜ := fun h => Set.disjoint_left.mp hd h.1
  obtain ⟨p,hp⟩ := matchColors T.toFinset f g (by
    simp only [Set.coe_toFinset]
    intro a ha b hb e
    by_contra h
    exact hf a (.inr ha) b (.inr hb) (cl ha.1 hb.1 h) e) (by
    simp only [Set.coe_toFinset]
    intro a ha b hb e
    by_contra h
    exact hg a (out ha) b (out hb) (cl ha.1 hb.1 h) e)
  let c := fun x => if x ∈ D then p (f x) else g x
  have inside : ∀ x ∈ D, ∀ y, G.Adj x y → c x ≠ c y := by
    intro x hx y h
    have hy : y ∈ D ∪ T := by
      by_cases hy : y ∈ D
      · exact .inl hy
      · exact .inr ⟨boundary x hx y hy h, fun e => bad x hx (by rwa [← show y = z from e])⟩
    have eq : c y = p (f y) := by
      unfold c
      split
      · rfl
      · exact (hp _ (Set.mem_toFinset.mpr (hy.resolve_left ‹y ∉ D›))).symm
    rw [eq, show c x = p (f x) by simp [c,hx]]
    exact p.injective.ne (hf _ (.inl hx) _ hy h)
  apply crit.1
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y h
  by_cases hx : x ∈ D
  · exact inside _ hx _ h
  by_cases hy : y ∈ D
  · exact (inside _ hy _ h.symm).symm
  simpa only [c, if_neg hx, if_neg hy] using hg _ hx _ hy h

/-- A six-clique together with a component of its complement yields a K₇ minor. -/
lemma noSix (crit : IsCritical8 G) (no7 : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (size : 10 ≤ Fintype.card V) (K : Set V) (cl : G.IsClique K) : K.ncard ≤ 5 := by
  classical
  by_contra! h
  obtain ⟨s, hs, h6⟩ := Finset.exists_subset_card_eq (s := K.toFinset) (n := 6)
    (by rw [← Set.ncard_eq_toFinset_card']; omega)
  have hcl : G.IsClique (s : Set V) :=
    fun _ ha _ hb hn => cl (Set.mem_toFinset.mp (hs ha)) (Set.mem_toFinset.mp (hs hb)) hn
  obtain ⟨x,hx⟩ : ∃ x, x ∉ s := by
    by_contra! hall
    have := Finset.card_le_card (show Finset.univ ⊆ s from fun a _ => hall a)
    rw [Finset.card_univ] at this
    omega
  let H := G.induce (↑s : Set V)ᶜ
  let C := H.connectedComponentMk ⟨x,hx⟩
  let D : Set V := Subtype.val '' C.supp
  have hd : Disjoint (s : Set V) D := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨a,_,rfl⟩
    exact a.property hy
  have hne : D.Nonempty := ⟨x, ⟨x,hx⟩, rfl, rfl⟩
  have bd : ∀ a ∈ D, ∀ b ∉ D, G.Adj a b → b ∈ (s : Set V) := by
    rintro _ ⟨a,ha,rfl⟩ b hb hab
    by_contra hn
    exact hb ⟨⟨b,hn⟩, C.mem_supp_of_adj_mem_supp ha hab, rfl⟩
  have conn : (G.induce D).Connected := by
    let f : H.induce C.supp →g G.induce D :=
      ⟨fun a => ⟨a.val.val, a.val, a.property, rfl⟩, fun {_ _} h => h⟩
    refine { nonempty := ⟨⟨x,⟨⟨x,hx⟩,rfl,rfl⟩⟩⟩, preconnected := ?_ }
    rintro ⟨_,a,ha,rfl⟩ ⟨_,b,hb,rfl⟩
    exact (C.maximal_connected_induce_supp.1.preconnected ⟨a,ha⟩ ⟨b,hb⟩).map f
  let W := Option ↥s
  let F : W → Set V := fun w => match w with
    | none => D
    | some a => {a.val}
  let e : Fin 7 ≃ W := (Fintype.equivFinOfCardEq (by simp [W,h6])).symm
  have cross := touches crit s D hcl hne hd bd
  apply no7
  refine ⟨F ∘ e, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Function.comp_apply]
    cases e i with
    | none => exact hne
    | some a => exact ⟨a.val,rfl⟩
  · intro i
    simp only [Function.comp_apply]
    cases e i with
    | none => exact conn
    | some a =>
      refine { nonempty := ⟨⟨a.val,rfl⟩⟩, preconnected := ?_ }
      rintro ⟨b,hb⟩ ⟨c,hc⟩
      change b = a.val at hb
      change c = a.val at hc
      subst b; subst c
      exact .refl _
  · intro i j hij
    have ne := e.injective.ne hij
    simp only [Function.comp_apply]
    revert ne
    generalize e i = a, e j = b
    rintro h
    cases a <;> cases b
    · exact (h rfl).elim
    · exact Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp hd (Subtype.property _))
    · exact Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp hd (Subtype.property _))
    · exact Set.disjoint_singleton.mpr (fun eq => h (congrArg some (Subtype.ext eq)))
  · intro i j hij
    have ne := e.injective.ne (show i ≠ j from hij)
    simp only [Function.comp_apply]
    revert ne
    generalize e i = a, e j = b
    rintro h
    cases a <;> cases b
    · exact (h rfl).elim
    · rename_i b
      obtain ⟨a, ha, hab⟩ := cross b b.property
      exact ⟨a,ha,b,rfl,hab⟩
    · rename_i a
      obtain ⟨b, hb, hba⟩ := cross a a.property
      exact ⟨a,rfl,b,hb,hba.symm⟩
    · rename_i a b
      exact ⟨a,rfl,b,rfl,hcl a.property b.property (fun eq => h (congrArg some (Subtype.ext eq)))⟩

/-- Contract disjoint stars. Any edges inside the fibers have to be incident
to one of the two centers, so the coloring pulls back off the centers. -/
private lemma starColor (crit : IsCritical8 G) (u v : V) (r : V → V)
    (fixed : ∀ x, r (r x) = r x) (step : ∀ x, x = r x ∨ G.Adj (r x) x)
    (moved : ∃ x, r x ≠ x)
    (indep : ∀ x, x ≠ u → x ≠ v → ∀ y, y ≠ u → y ≠ v → G.Adj x y → r x ≠ r y) :
    ∃ c : V → Fin 7, (∀ x y, r x = r y → c x = c y) ∧
      ∀ x, x ≠ u → x ≠ v → ∀ y, y ≠ u → y ≠ v → G.Adj x y → c x ≠ c y := by
  classical
  let W := {x : V // r x = x}
  let F := fun w : W => {x | r x = w.val}
  let H : SimpleGraph W :=
    { Adj := fun a b => a ≠ b ∧ ∃ x ∈ F a, ∃ y ∈ F b, G.Adj x y
      symm := ⟨fun _ _ ⟨h,x,hx,y,hy,he⟩ => ⟨h.symm,y,hy,x,hx,he.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hm : IsMinor H G := by
    refine ⟨F, fun w => ⟨w.val,w.property⟩, ?_, ?_, fun _ _ h => h.2⟩
    · intro w
      let z : F w := ⟨w.val,w.property⟩
      have reach : ∀ x : F w, (G.induce (F w)).Reachable z x := by
        rintro ⟨x,hx⟩
        change r x = w.val at hx
        rcases step x with h | h
        · rw [show (⟨x,hx⟩ : F w) = z from Subtype.ext (h.trans hx)]
        · rw [hx] at h
          exact SimpleGraph.Adj.reachable h
      exact { preconnected := fun x y => (reach x).symm.trans (reach y), nonempty := ⟨z⟩ }
    · intro a b h
      rw [Set.disjoint_left]
      intro x hx hy
      exact h (Subtype.ext ((show r x = a.val from hx).symm.trans hy))
  have hn : ¬ Nonempty (H ≃g G) := by
    rintro ⟨e⟩
    obtain ⟨z,hz⟩ := moved
    have hlt := Fintype.card_lt_of_injective_not_surjective
      (Subtype.val : W → V) Subtype.val_injective (fun h => by
        obtain ⟨x,rfl⟩ := h z
        exact hz x.property)
    exact hlt.ne (Fintype.card_congr e.toEquiv)
  obtain ⟨c⟩ := crit.2 W H hm hn
  let f := fun x => (⟨r x,fixed x⟩ : W)
  refine ⟨fun x => c (f x), fun x y h => congrArg c (show f x = f y from Subtype.ext h), ?_⟩
  intro x hx hx' y hy hy' h
  exact c.valid ⟨fun eq => indep x hx hx' y hy hy' h (congrArg Subtype.val eq), x,rfl,y,rfl,h⟩


private lemma missing (s : Set V) (hs : s.ncard = 8) (c : V → Fin 7)
    {x y a b : V} (hx : x ∈ s) (hy : y ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hxa : c x = c a) (hyb : c y = c b) :
    ∃ i : Fin 7, ∀ z ∈ s, i ≠ c z := by
  classical
  let t := (s.toFinset.erase x).erase y
  have ht : t.card = 6 := by
    unfold t
    rw [Finset.card_erase_of_mem (by simp [hy,hxy.symm]),
        Finset.card_erase_of_mem (by simp [hx]), ← Set.ncard_eq_toFinset_card', hs]
  by_contra! bad
  have hall : Finset.univ ⊆ t.image c := by
    intro i _
    obtain ⟨z,hz,rfl⟩ := bad i
    apply Finset.mem_image.mpr
    by_cases e : z = x
    · subst z
      exact ⟨a,by simp [t,ha,hax,hay],hxa.symm⟩
    by_cases f : z = y
    · subst z
      exact ⟨b,by simp [t,hb,hbx,hby],hyb.symm⟩
    exact ⟨z,by simp [t,hz,e,f],rfl⟩
  have hle : (Finset.univ : Finset (Fin 7)).card ≤ t.card :=
    (Finset.card_le_card hall).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Two nonedges, one common and the other on the u side, cannot be disjoint. -/
lemma noDouble (crit : IsCritical8 G) {u v x y a b : V}
    (uv : G.Adj u v) (du : (G.neighborSet u).ncard = 8) (dv : (G.neighborSet v).ncard = 8)
    (ux : G.Adj u x) (uy : G.Adj u y) (vx : G.Adj v x) (vy : G.Adj v y)
    (xy : x ≠ y) (nxy : ¬ G.Adj x y)
    (ua : G.Adj u a) (ub : G.Adj u b) (av : a ≠ v) (bv : b ≠ v)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
    (ab : a ≠ b) : G.Adj a b := by
  classical
  by_contra nab
  let r := fun z => if z = x ∨ z = y then v else if z = a ∨ z = b then u else z
  have ru : r u = u := by simp [r,ux.ne,uy.ne]
  have rv : r v = v := by simp [r,vx.ne,vy.ne,Ne.symm av,Ne.symm bv]
  have rx : r x = v := by simp [r]
  have ry : r y = v := by simp [r]
  have ra : r a = u := by simp [r,ax,ay]
  have rb : r b = u := by simp [r,bx,by']
  have fixed : ∀ z, r (r z) = r z := by
    intro z
    by_cases h : z = x ∨ z = y
    · rw [show r z = v by simp [r,h],rv]
    by_cases k : z = a ∨ z = b
    · rw [show r z = u by simp [r,h,k],ru]
    simp [r,h,k]
  have step : ∀ z, z = r z ∨ G.Adj (r z) z := by
    intro z
    unfold r
    split
    · rename_i h
      rcases h with rfl | rfl <;> exact .inr (by assumption)
    · split
      · rename_i h
        rcases h with rfl | rfl <;> exact .inr (by assumption)
      · exact .inl rfl
  have ind : ∀ z, z ≠ u → z ≠ v → ∀ w, w ≠ u → w ≠ v → G.Adj z w → r z ≠ r w := by
    intro z zu zv w wu wv h
    unfold r
    split_ifs
    all_goals first | exact uv.ne | exact uv.ne.symm | exact zu | exact zv | exact wu.symm |
      exact wv.symm | exact h.ne | skip
    all_goals
      intro _
      have h' := h.ne
      have hh := h.symm
      grind
  obtain ⟨c,eq,valid⟩ := starColor crit u v r fixed step ⟨x,by rw [rx]; exact vx.ne⟩ ind
  have cxy := eq x y (rx.trans ry.symm)
  have cab := eq a b (ra.trans rb.symm)
  -- Temporarily put the color of y at u, then color v and finally u.
  let f := fun z => if z = u then c y else c z
  obtain ⟨j,hj⟩ := missing (G.neighborSet v) dv f (x := x) (y := u) (a := y) (b := y)
    vx uv.symm vy vy ux.ne.symm xy.symm uy.ne.symm xy.symm uy.ne.symm
    (by simp [f,ux.ne.symm,cxy]) (by simp [f])
  let g := fun z => if z = v then j else c z
  obtain ⟨i,hi⟩ := missing (G.neighborSet u) du g (x := x) (y := a) (a := y) (b := b)
    ux ua uy ub ax.symm xy.symm ay.symm bx ab.symm
    (by simp [g,vx.ne.symm,vy.ne.symm,cxy]) (by simp [g,av,bv,cab])
  have good : ∀ z, z ≠ u → ∀ w, w ≠ u → G.Adj z w → g z ≠ g w := by
    intro z zu w wu h
    by_cases zv : z = v
    · subst z
      simpa [g,f,h.ne.symm,wu] using hj w h
    by_cases wv : w = v
    · subst w
      simpa [g,f,h.ne,zu] using (hj z h.symm).symm
    simpa [g,zv,wv] using valid z zu zv w wu wv h
  apply crit.1
  refine ⟨SimpleGraph.Coloring.mk (fun z => if z = u then i else g z) ?_⟩
  intro z w h
  by_cases zu : z = u
  · subst z
    simpa [h.ne.symm] using hi w h
  by_cases wu : w = u
  · subst w
    simpa [h.ne] using (hi z h.symm).symm
  simpa [zu,wu] using good z zu w wu h

/-- A clique inside an open neighborhood has at most four vertices. -/
private lemma localBound (crit : IsCritical8 G) (no7 : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (size : 10 ≤ Fintype.card V) (u : V) (s : Set V) (sub : s ⊆ G.neighborSet u)
    (cl : G.IsClique s) : s.ncard ≤ 4 := by
  have hu : u ∉ s := fun h => G.loopless.irrefl u (sub h)
  have h := noSix crit no7 size (insert u s) (cl.insert (fun _ hy _ => sub hy))
  rw [Set.ncard_insert_of_notMem hu] at h
  omega

lemma commonClique (crit : IsCritical8 G) (no7 : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (size : 10 ≤ Fintype.card V) {u v : V}
    (uv : G.Adj u v) (du : (G.neighborSet u).ncard = 8) (dv : (G.neighborSet v).ncard = 8) :
    G.IsClique (G.neighborSet u ∩ G.neighborSet v) := by
  intro x hx y hy xy
  by_contra nxy
  let T : Set V := {v,x,y}
  have sub : T ⊆ G.neighborSet u := by
    intro z hz
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact uv
    · exact hx.1
    · exact hy.1
  have ht : T.ncard ≤ 3 := by
    have h := Set.ncard_insert_le v ({x,y} : Set V)
    rw [Set.ncard_pair xy] at h
    exact h
  have cl : G.IsClique (G.neighborSet u \ T) := by
    intro a ha b hb ab
    have na := ha.2
    have nb := hb.2
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at na nb
    exact noDouble crit uv du dv hx.1 hy.1 hx.2 hy.2 xy nxy ha.1 hb.1
      na.1 nb.1 na.2.1 na.2.2 nb.2.1 nb.2.2 ab
  have h := localBound crit no7 size u _ Set.sdiff_subset cl
  have hcard := Set.ncard_sdiff_add_ncard_of_subset sub
  omega

def side (G : SimpleGraph V) (u v : V) : Set V :=
  G.neighborSet u \ insert v (G.neighborSet v)

private lemma splitSide (crit : IsCritical8 G) (no7 : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (size : 10 ≤ Fintype.card V)
    (ind : ∀ w : V, (G.neighborSet w).ncard = 8 →
      ∀ x ∈ G.neighborSet w, ∀ y ∈ G.neighborSet w, ∀ z ∈ G.neighborSet w,
        x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z)
    {u v : V} (uv : G.Adj u v) (du : (G.neighborSet u).ncard = 8)
    (dv : (G.neighborSet v).ncard = 8) :
    G.IsClique (side G u v) ∧ (side G u v).ncard = 4 ∧
    (G.neighborSet u ∩ G.neighborSet v).ncard = 3 := by
  let C := G.neighborSet u ∩ G.neighborSet v
  have hc := commonClique crit no7 size uv du dv
  have ha : G.IsClique (side G u v) := by
    intro x hx y hy hxy
    have nx : x ≠ v := fun e => hx.2 (.inl e)
    have ny : v ≠ y := fun e => hy.2 (.inl e.symm)
    rcases ind u du x hx.1 v uv y hy.1 nx ny hxy with h | h | h
    · exact (hx.2 (.inr h.symm)).elim
    · exact (hy.2 (.inr h)).elim
    · exact h
  have ba := localBound crit no7 size u (side G u v) (fun _ h => h.1) ha
  have sub : insert v C ⊆ G.neighborSet u := by
    rintro _ (rfl|h)
    · exact uv
    · exact h.1
  have bc := localBound crit no7 size u _ sub (hc.insert (fun _ h _ => h.2))
  have he : G.neighborSet u \ insert v C = side G u v := by
    ext x
    simp only [side, C, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_inter_iff]
    tauto
  have hn : v ∉ C := fun h => G.loopless.irrefl _ h.2
  have card := Set.ncard_sdiff_add_ncard_of_subset sub
  rw [he,Set.ncard_insert_of_notMem hn] at card
  rw [Set.ncard_insert_of_notMem hn] at bc
  change _ ∧ _ ∧ C.ncard = 3
  exact ⟨ha,by omega,by omega⟩

/-- A branch meets two of the three cliques. -/
def hitsTwo (A B C S : Set V) : Prop :=
  ((S ∩ A).Nonempty ∧ (S ∩ B).Nonempty) ∨
  ((S ∩ A).Nonempty ∧ (S ∩ C).Nonempty) ∨
  ((S ∩ B).Nonempty ∧ (S ∩ C).Nonempty)

/-- Five disjoint connected sets away from the edge, each linking two groups. -/
def linkage (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ f : Fin 5 → Set V,
    (∀ i, (G.induce (f i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧
    (∀ i, u ∉ f i ∧ v ∉ f i) ∧
    ∀ i, hitsTwo (side G u v) (side G v u) (G.neighborSet u ∩ G.neighborSet v) (f i)

omit [Fintype V] in
private lemma linkedMinor {u v : V} (uv : G.Adj u v) (ha : G.IsClique (side G u v))
    (hb : G.IsClique (side G v u)) (hc : G.IsClique (G.neighborSet u ∩ G.neighborSet v))
    (link : linkage G u v) : IsMinor (⊤ : SimpleGraph (Fin 7)) G := by
  classical
  obtain ⟨f,conn,disj,avoid,hits⟩ := link
  let W := Option (Option (Fin 5))
  let F : W → Set V := fun w => match w with
    | none => {u}
    | some none => {v}
    | some (some i) => f i
  let E := fun S T : Set V => ∃ x ∈ S, ∃ y ∈ T, G.Adj x y
  have rev : ∀ {S T}, E S T → E T S := by
    rintro S T ⟨x,hx,y,hy,h⟩
    exact ⟨y,hy,x,hx,h.symm⟩
  have meet : ∀ {i j : Fin 5}, i ≠ j → ∀ {T : Set V}, G.IsClique T →
      (f i ∩ T).Nonempty → (f j ∩ T).Nonempty → E (f i) (f j) := by
    rintro i j h T cl ⟨x,hx,xt⟩ ⟨y,hy,yt⟩
    exact ⟨x,hx,y,hy,cl xt yt (by rintro rfl; exact Set.disjoint_left.mp (disj i j h) hx hy)⟩
  have pair : ∀ i j, i ≠ j → E (f i) (f j) := by
    intro i j h
    rcases hits i with ⟨a,b⟩ | ⟨a,c⟩ | ⟨b,c⟩ <;>
      rcases hits j with ⟨a',b'⟩ | ⟨a',c'⟩ | ⟨b',c'⟩
    all_goals first | exact meet h ha a a' | exact meet h hb b b' | exact meet h hc c c'
  have left : ∀ i, E {u} (f i) := by
    intro i
    rcases hits i with ⟨⟨x,hx,h⟩,_⟩ | ⟨⟨x,hx,h⟩,_⟩ | ⟨_,⟨x,hx,h⟩⟩ <;>
      exact ⟨u,rfl,x,hx,h.1⟩
  have right : ∀ i, E {v} (f i) := by
    intro i
    rcases hits i with ⟨_,⟨x,hx,h⟩⟩ | ⟨_,⟨x,hx,h⟩⟩ | ⟨⟨x,hx,h⟩,_⟩
    · exact ⟨v,rfl,x,hx,h.1⟩
    · exact ⟨v,rfl,x,hx,h.2⟩
    · exact ⟨v,rfl,x,hx,h.1⟩
  have singleton : ∀ x : V, (G.induce {x}).Connected := by
    intro x
    refine { nonempty := ⟨⟨x,rfl⟩⟩, preconnected := ?_ }
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    change a = x at ha
    change b = x at hb
    subst a; subst b
    exact .refl _
  have cf : ∀ w, (G.induce (F w)).Connected := by
    rintro (_|(_|i))
    · exact singleton u
    · exact singleton v
    · exact conn i
  have df : ∀ i j : W, i ≠ j → Disjoint (F i) (F j) := by
    rintro (_|(_|i)) (_|(_|j)) h
    · exact (h rfl).elim
    · exact Set.disjoint_singleton.mpr uv.ne
    · exact Set.disjoint_singleton_left.mpr (avoid j).1
    · exact Set.disjoint_singleton.mpr uv.ne.symm
    · exact (h rfl).elim
    · exact Set.disjoint_singleton_left.mpr (avoid j).2
    · exact Set.disjoint_singleton_right.mpr (avoid i).1
    · exact Set.disjoint_singleton_right.mpr (avoid i).2
    · exact disj i j (by rintro rfl; exact h rfl)
  have ef : ∀ i j : W, i ≠ j → E (F i) (F j) := by
    rintro (_|(_|i)) (_|(_|j)) h
    · exact (h rfl).elim
    · exact ⟨u,rfl,v,rfl,uv⟩
    · exact left j
    · exact ⟨v,rfl,u,rfl,uv.symm⟩
    · exact (h rfl).elim
    · exact right j
    · exact rev (left i)
    · exact rev (right i)
    · exact pair i j (by rintro rfl; exact h rfl)
  let e : Fin 7 ≃ W := (Fintype.equivFinOfCardEq (by simp [W])).symm
  exact ⟨F ∘ e, fun i => Set.nonempty_coe_sort.mp (cf (e i)).nonempty, fun i => cf (e i),
    fun i j h => df _ _ (e.injective.ne h), fun i j h => ef _ _ (e.injective.ne h)⟩

/-- Necessary structure of any counterexample to H1. -/
theorem obstruction (crit : IsCritical8 G) (no7 : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (size : 10 ≤ Fintype.card V)
    (ind : ∀ w : V, (G.neighborSet w).ncard = 8 →
      ∀ x ∈ G.neighborSet w, ∀ y ∈ G.neighborSet w, ∀ z ∈ G.neighborSet w,
        x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z)
    {u v : V} (uv : G.Adj u v) (du : (G.neighborSet u).ncard = 8)
    (dv : (G.neighborSet v).ncard = 8) :
    G.IsClique (side G u v) ∧ (side G u v).ncard = 4 ∧
    G.IsClique (side G v u) ∧ (side G v u).ncard = 4 ∧
    G.IsClique (G.neighborSet u ∩ G.neighborSet v) ∧
    (G.neighborSet u ∩ G.neighborSet v).ncard = 3 ∧ ¬ linkage G u v := by
  obtain ⟨ha,ca,cc⟩ := splitSide crit no7 size ind uv du dv
  obtain ⟨hb,cb,_⟩ := splitSide crit no7 size ind uv.symm dv du
  have hc := commonClique crit no7 size uv du dv
  exact ⟨ha,ca,hb,cb,hc,cc,fun link => no7 (linkedMinor uv ha hb hc link)⟩

/-- The remaining sufficient path-packing statement for H1. -/
def FiveLinks : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    IsCritical8 H → (∀ w, 8 ≤ (H.neighborSet w).ncard) →
    ∀ u v : W, H.Adj u v →
    H.IsClique (side H u v) → (side H u v).ncard = 4 →
    H.IsClique (side H v u) → (side H v u).ncard = 4 →
    H.IsClique (H.neighborSet u ∩ H.neighborSet v) →
    (H.neighborSet u ∩ H.neighborSet v).ncard = 3 → linkage H u v

theorem reduceH1 (links : FiveLinks) : OMA.R_arxiv_2208_07335_R1.H1 := by
  intro W _ H crit no7 _ size mindeg ind u v uv du dv
  obtain ⟨ha,ca,hb,cb,hc,cc,contra⟩ := obstruction crit no7 size ind uv du dv
  exact contra (links W H crit mindeg u v uv ha ca hb cb hc cc)


end W33

namespace W34
open W33 OMA.S_arxiv_2208_07335
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Every separation has at least k vertices in the separator. -/
def Robust (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (D S : Set V), D.Nonempty → (D ∪ S)ᶜ.Nonempty →
    (∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∪ S) → k ≤ S.ncard

/-- Edges between different blocks in the surviving graph. -/
def outer (G : SimpleGraph V) (U : Set V) (p : V → V) : SimpleGraph V where
  Adj x y := x ∈ U ∧ y ∈ U ∧ p x ≠ p y ∧ G.Adj x y
  symm := ⟨fun _ _ ⟨a,b,c,d⟩ => ⟨b,a,c.symm,d.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

def ports (G : SimpleGraph V) (U T : Set V) (p : V → V) (i : V) : Set V :=
  {x | p x = i ∧ x ∈ U ∧ (x ∈ T ∨ ∃ y ∈ U, p x ≠ p y ∧ G.Adj x y)}

def region (J : SimpleGraph V) (U D : Set V) : Set V :=
  {x | x ∈ U ∧ ∃ d ∈ D ∩ U, J.Reachable d x}

/-- A partition certificate of cost at most four in the graph on L.
The holes are S, and p labels all the other blocks. -/
def Barrier (G : SimpleGraph V) (L A B C : Set V) : Prop :=
  ∃ (S : Set V) (p : V → V), S ⊆ L ∧
    S.ncard + ∑ i, (ports G (L \ S) (A ∪ B ∪ C) p i).ncard / 2 ≤ 4 ∧
    ∀ x ∈ L \ S, ∀ y ∈ L \ S, (outer G (L \ S) p).Reachable x y →
      ¬ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ A ∧ y ∈ C) ∨ (x ∈ B ∧ y ∈ C))

def heavy (F : V → Set V) (k : ℕ) : Set V :=
  {x | ∃ i, k ≤ (F i).ncard ∧ x ∈ F i}

lemma budget (F : V → Set V) :
    5 * (heavy F 2).ncard + (heavy F 4).ncard ≤ 15 * ∑ i, (F i).ncard / 2 := by
  classical
  let H := fun k i => if k ≤ (F i).ncard then F i else ∅
  have bd (k : ℕ) : (heavy F k).ncard ≤ ∑ i, (H k i).ncard := by
    have e : heavy F k = ⋃ i, H k i := by
      ext x
      simp [heavy,H]
    rw [e]
    simpa only [finsum_eq_sum_of_fintype] using Set.ncard_iUnion_le_of_finite (H k)
  refine (Nat.add_le_add (Nat.mul_le_mul_left 5 (bd 2)) (bd 4)).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold H
  split_ifs <;> try simp only [Set.ncard_empty]
  all_goals omega

lemma three {A B C T : Set V} (ab : Disjoint A B) (ac : Disjoint A C)
    (bc : Disjoint B C) (a : A ⊆ T) (b : B ⊆ T) (c : C ⊆ T) :
    A.ncard + B.ncard + C.ncard ≤ T.ncard := by
  have h := Set.ncard_le_ncard (Set.union_subset (Set.union_subset a b) c)
  rwa [Set.ncard_union_eq (Disjoint.union_left ac bc), Set.ncard_union_eq ab] at h

lemma count {t a b c x y z q r : ℕ}
    (del : a + b + c ≤ t) (ht : t ≤ 4)
    (ha : 5 ≤ t + x ∨ 4 ≤ x + a)
    (hb : 5 ≤ t + y ∨ 4 ≤ y + b)
    (hc : 4 ≤ t + z ∨ 3 ≤ z + c)
    (sum : x + y + z ≤ q) (cost : 5 * q + r ≤ 15 * (4 - t)) :
    t = 0 ∧ r ≤ 5 ∧ ((x ≤ 4 ∧ y ≤ 4) ∨ (x ≤ 4 ∧ z ≤ 3) ∨ (y ≤ 4 ∧ z ≤ 3)) := by
  omega

end W34

namespace W34
open W33 OMA.S_arxiv_2208_07335
variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {U T D : Set V} {p : V → V}

def Safe (G : SimpleGraph V) (U T D : Set V) (t k : ℕ) : Prop :=
  ∀ R X : Set V, R ⊆ U → R ∩ T ⊆ D → R.Nonempty → (U \ (R ∪ X)).Nonempty →
    (∀ x ∈ R, ∀ y ∈ U, G.Adj x y → y ∈ R ∪ X) → k ≤ t + X.ncard

omit [Fintype V] in
private lemma seed (G : SimpleGraph V) (U D : Set V) (p : V → V) :
    D ∩ U ⊆ region (outer G U p) U D :=
  fun x h => ⟨h.2,x,h,.refl _⟩

omit [Fintype V] in
private lemma advance {x y : V} (hx : x ∈ region (outer G U p) U D)
    (hy : y ∈ U) (h : p x ≠ p y) (e : G.Adj x y) : y ∈ region (outer G U p) U D := by
  obtain ⟨a,d,b,r⟩ := hx
  exact ⟨hy,d,b,r.trans (SimpleGraph.Adj.reachable (G := outer G U p) ⟨a,hy,h,e⟩)⟩

omit [Fintype V] in
private lemma apart {A B : Set V} {J : SimpleGraph V}
    (h : ∀ x ∈ U, ∀ y ∈ U, J.Reachable x y → x ∈ A → y ∈ B → False) :
    Disjoint (region J U A) (region J U B) := by
  rw [Set.disjoint_left]
  rintro x ⟨_,a,ha,r⟩ ⟨_,b,hb,s⟩
  exact h a ha.2 b hb.2 (r.trans s.symm) ha.1 hb.1

private lemma uniquePort {F : V → Set V} {i a b : V}
    (h : (F i).ncard < 2) (ha : a ∈ F i) (hb : b ∈ F i) : a = b := by
  by_contra ne
  have hn := Set.ncard_le_ncard (show ({a,b} : Set V) ⊆ F i from
    Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
  rw [Set.ncard_pair ne] at hn
  omega


/-- A region touching a block at its only port can absorb the entire block. -/
private lemma cutRegion {t k : ℕ} (safe : Safe G U T D t k)
    (pureD : region (outer G U p) U D ∩ T ⊆ D)
    (out : ∃ z ∈ U ∩ T, z ∉ region (outer G U p) U D) :
    let R := region (outer G U p) U D
    let F := ports G U T p
    k ≤ t + (R ∩ heavy F 2).ncard ∨
      ∀ x ∈ R, x ∈ F (p x) → x ∈ R ∩ heavy F 2 := by
  classical
  intro R F
  let I : Set V := {x | x ∈ U ∧ (F (p x)).ncard < 2 ∧
    ∃ a ∈ R, a ∈ F (p x)}
  have lift : ∀ x ∈ I, x ∈ F (p x) → x ∈ R := by
    rintro x ⟨_,h,a,ha,hb⟩ hx
    exact uniquePort (F := F) h hb hx ▸ ha
  by_cases h : I.Nonempty
  · left
    refine safe I _ (fun _ hx => hx.1) ?_ h ?_ ?_
    · rintro z ⟨hi,zt⟩
      exact pureD ⟨lift z hi ⟨rfl,hi.1,.inl zt⟩,zt⟩
    · obtain ⟨z,⟨hz,zt⟩,nz⟩ := out
      exact ⟨z,hz,fun e => e.elim (fun i => nz (lift z i ⟨rfl,hz,.inl zt⟩)) (fun i => nz i.1)⟩
    intro x hx y hy adj
    by_cases e : p x = p y
    · left
      exact ⟨hy,e ▸ hx.2⟩
    have xr := lift x hx ⟨rfl,hx.1,.inr ⟨y,hy,e,adj⟩⟩
    have yr := advance xr hy e adj
    have yp : y ∈ F (p y) := ⟨rfl,hy,.inr ⟨x,hx.1,Ne.symm e,adj.symm⟩⟩
    rcases lt_or_ge (F (p y)).ncard 2 with small | big
    · exact .inl ⟨hy,small,y,yr,yp⟩
    · exact .inr ⟨yr,p y,big,yp⟩
  right
  intro x hx xp
  exact ⟨hx,p x,le_of_not_gt (fun lt => h ⟨x,hx.1,lt,x,hx,xp⟩),xp⟩


private lemma smallBlock {k : ℕ} (safe : Safe G U T D 0 k) (hk : 4 ≤ k) (sub : T ⊆ U) (many : 4 ≤ T.ncard)
    (i : V) (small : (ports G U T p i).ncard < 4) :
    ∀ x ∈ U, p x = i → x ∈ ports G U T p i := by
  classical
  let F := ports G U T p i
  let I : Set V := {x | x ∈ U ∧ p x = i ∧ x ∉ F}
  intro x hx e
  by_contra n
  have h : k ≤ 0 + F.ncard := by
    refine safe I F (fun _ ha => ha.1) ?_ ⟨x,hx,e,n⟩ ?_ ?_
    · rintro a ⟨ha,at'⟩
      exact (ha.2.2 ⟨ha.2.1,ha.1,.inl at'⟩).elim
    · by_contra bad
      have hsub : T ⊆ F := by
        intro a ha
        by_contra af
        apply bad
        refine ⟨a,sub ha,?_⟩
        rintro (ai|f)
        · exact af ⟨ai.2.1,sub ha,.inl ha⟩
        · exact af f
      exact small.not_ge (many.trans (Set.ncard_le_ncard hsub))
    intro a ha b hb adj
    by_cases bf : b ∈ F
    · exact .inr bf
    left
    refine ⟨hb,?_,bf⟩
    by_contra ne
    exact ha.2.2 ⟨ha.2.1,ha.1,.inr ⟨b,hb,fun h => ne (h.symm.trans ha.2.1),adj⟩⟩
  change F.ncard < 4 at small
  omega

/-- A tight group can only occupy blocks with at least four ports. -/
private lemma tight {k : ℕ} (safe : Safe G U T D 0 k) (hk : 4 ≤ k) (sub : T ⊆ U) (many : 4 ≤ T.ncard)
    (deg : ∀ x ∈ U, 6 ≤ (G.neighborSet x ∩ U).ncard)
    (dt : D ⊆ T) (d4 : D.ncard ≤ 4) (dk : D.ncard < k)
    (pureD : region (outer G U p) U D ∩ T ⊆ D)
    (out : ∃ z ∈ U ∩ T, z ∉ region (outer G U p) U D)
    (le : (region (outer G U p) U D ∩ heavy (ports G U T p) 2).ncard ≤ D.ncard) :
    D ⊆ heavy (ports G U T p) 4 := by
  let F := ports G U T p
  let R := region (outer G U p) U D
  let X := R ∩ heavy F 2
  change X.ncard ≤ D.ncard at le
  have bd : ∀ x ∈ R, x ∈ F (p x) → x ∈ X :=
    (cutRegion safe pureD out).resolve_left (show ¬ k ≤ 0 + X.ncard by omega)
  have inc : D ⊆ R := fun _ h => seed G U D p ⟨h,sub (dt h)⟩
  have eq : D = X := Set.eq_of_subset_of_ncard_le
    (fun x h => bd x (inc h) ⟨rfl,sub (dt h),.inl (dt h)⟩) le
  intro x hx
  have xu := sub (dt hx)
  have xf : x ∈ F (p x) := ⟨rfl,xu,.inl (dt hx)⟩
  refine ⟨p x,?_,xf⟩
  by_contra! small
  have nb : insert x (G.neighborSet x ∩ U) ⊆ D ∪ F (p x) := by
    rintro y (rfl|⟨adj,yu⟩)
    · exact .inl hx
    by_cases e : p x = p y
    · exact .inr (smallBlock safe hk sub many _ small y yu e.symm)
    left
    rw [eq]
    exact bd y (advance (inc hx) yu e adj) ⟨rfl,yu,.inr ⟨x,xu,Ne.symm e,SimpleGraph.Adj.symm adj⟩⟩
  have h := Set.ncard_le_ncard nb
  rw [Set.ncard_insert_of_notMem (fun h => G.loopless.irrefl x h.1)] at h
  have meet : 1 ≤ (D ∩ F (p x)).ncard :=
    (Set.ncard_pos).mpr ⟨x,hx,xf⟩
  have sum := Set.ncard_union_add_ncard_inter D (F (p x))
  have := deg x xu
  change (F (p x)).ncard < 4 at small
  omega


private lemma outside {L S E : Set V} (es : E ⊆ L) (et : E ⊆ T)
    (large : S.ncard < E.ncard)
    (sep : Disjoint (region (outer G (L \ S) p) (L \ S) D)
      (region (outer G (L \ S) p) (L \ S) E)) :
    ∃ z ∈ (L \ S) ∩ T, z ∉ region (outer G (L \ S) p) (L \ S) D := by
  obtain ⟨z,hz,nz⟩ := Set.not_subset.mp (show ¬ E ⊆ S from
    fun h => large.not_ge (Set.ncard_le_ncard h))
  have zu : z ∈ L \ S := ⟨es hz,nz⟩
  exact ⟨z,⟨zu,et hz⟩,Set.disjoint_right.mp sep (seed G _ E p ⟨hz,zu⟩)⟩

private lemma lower {L S : Set V} {k : ℕ} (safe : Safe G (L \ S) T D S.ncard k)
    (pureD : region (outer G (L \ S) p) (L \ S) D ∩ T ⊆ D)
    (dl : D ⊆ L) (dt : D ⊆ T)
    (out : ∃ z ∈ (L \ S) ∩ T, z ∉ region (outer G (L \ S) p) (L \ S) D) :
    let X := region (outer G (L \ S) p) (L \ S) D ∩ heavy (ports G (L \ S) T p) 2
    k ≤ S.ncard + X.ncard ∨ D.ncard ≤ X.ncard + (D ∩ S).ncard := by
  intro X
  rcases cutRegion safe pureD out with h | h
  · exact .inl h
  right
  have sub : D ⊆ X ∪ (D ∩ S) := by
    intro x hx
    by_cases xs : x ∈ S
    · exact .inr ⟨hx,xs⟩
    have xu : x ∈ L \ S := ⟨dl hx,xs⟩
    exact .inl (h x (seed G _ D p ⟨hx,xu⟩) ⟨rfl,xu,.inl (dt hx)⟩)
  exact (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)

omit [Fintype V] in
private lemma regUnion {J : SimpleGraph V} {A B : Set V} :
    region J U (A ∪ B) = region J U A ∪ region J U B := by
  ext x
  simp only [region, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
  grind

omit [Fintype V] in
private lemma interDis {A B X : Set V} (h : Disjoint A B) :
    Disjoint (A ∩ X) (B ∩ X) :=
  h.mono Set.inter_subset_left Set.inter_subset_left

private lemma pairBound {A B Y : Set V} (ab : Disjoint A B)
    (ca : 3 ≤ A.ncard) (cb : 3 ≤ B.ncard)
    (a : A ⊆ Y) (b : B ⊆ Y) (small : Y.ncard ≤ 5) : False := by
  have h := Set.ncard_le_ncard (Set.union_subset a b)
  rw [Set.ncard_union_eq ab] at h
  omega


/-- The min-max certificate for fewer than five links is impossible. -/
theorem noBarrier {L A B C : Set V}
    (safe : ∀ S : Set V, S ⊆ L →
      Safe G (L \ S) (A ∪ B ∪ C) A S.ncard 5 ∧
      Safe G (L \ S) (A ∪ B ∪ C) B S.ncard 5 ∧
      Safe G (L \ S) (A ∪ B ∪ C) C S.ncard 4)
    (deg : ∀ x ∈ L, 6 ≤ (G.neighborSet x ∩ L).ncard)
    (a : A ⊆ L) (b : B ⊆ L) (c : C ⊆ L)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ca : A.ncard = 4) (cb : B.ncard = 4) (cc : C.ncard = 3) :
    ¬ Barrier G L A B C := by
  rintro ⟨S,p,sl,cost,sep⟩
  let T := A ∪ B ∪ C
  have at' : A ⊆ T := fun _ h => .inl (.inl h)
  have bt : B ⊆ T := fun _ h => .inl (.inr h)
  have ct : C ⊆ T := fun _ h => .inr h
  have st : S.ncard ≤ 4 := by omega
  obtain ⟨ha,hb,hc⟩ := safe S sl
  have rab : Disjoint (region (outer G (L \ S) p) (L \ S) A)
      (region (outer G (L \ S) p) (L \ S) B) :=
    apart fun x hx y hy r u v => sep x hx y hy r (.inl ⟨u,v⟩)
  have rac : Disjoint (region (outer G (L \ S) p) (L \ S) A)
      (region (outer G (L \ S) p) (L \ S) C) :=
    apart fun x hx y hy r u v => sep x hx y hy r (.inr (.inl ⟨u,v⟩))
  have rbc : Disjoint (region (outer G (L \ S) p) (L \ S) B)
      (region (outer G (L \ S) p) (L \ S) C) :=
    apart fun x hx y hy r u v => sep x hx y hy r (.inr (.inr ⟨u,v⟩))
  have oa := outside (G := G) (p := p) (D := A) (S := S) (Set.union_subset b c) (Set.union_subset bt ct)
    (by rw [Set.ncard_union_eq bc]; omega) (by rw [regUnion]; exact rab.union_right rac)
  have ob := outside (G := G) (p := p) (D := B) (S := S) (Set.union_subset a c) (Set.union_subset at' ct)
    (by rw [Set.ncard_union_eq ac]; omega) (by rw [regUnion]; exact rab.symm.union_right rbc)
  have oc := outside (G := G) (p := p) (D := C) (S := S) (Set.union_subset a b) (Set.union_subset at' bt)
    (by rw [Set.ncard_union_eq ab]; omega) (by rw [regUnion]; exact rac.symm.union_right rbc.symm)
  have pa : region (outer G (L \ S) p) (L \ S) A ∩ T ⊆ A := by
    rintro x ⟨hx,(xa|xb)|xc⟩
    · exact xa
    · exact (Set.disjoint_left.mp rab hx (seed G _ B p ⟨xb,hx.1⟩)).elim
    · exact (Set.disjoint_left.mp rac hx (seed G _ C p ⟨xc,hx.1⟩)).elim
  have pb : region (outer G (L \ S) p) (L \ S) B ∩ T ⊆ B := by
    rintro x ⟨hx,(xa|xb)|xc⟩
    · exact (Set.disjoint_right.mp rab hx (seed G _ A p ⟨xa,hx.1⟩)).elim
    · exact xb
    · exact (Set.disjoint_left.mp rbc hx (seed G _ C p ⟨xc,hx.1⟩)).elim
  have pc : region (outer G (L \ S) p) (L \ S) C ∩ T ⊆ C := by
    rintro x ⟨hx,(xa|xb)|xc⟩
    · exact (Set.disjoint_right.mp rac hx (seed G _ A p ⟨xa,hx.1⟩)).elim
    · exact (Set.disjoint_right.mp rbc hx (seed G _ B p ⟨xb,hx.1⟩)).elim
    · exact xc
  have la := lower ha pa a at' oa
  have lb := lower hb pb b bt ob
  have lc := lower hc pc c ct oc
  dsimp only at la lb lc
  rw [ca] at la
  rw [cb] at lb
  rw [cc] at lc
  have del := three (T := S) (interDis ab) (interDis ac) (interDis bc)
    Set.inter_subset_right Set.inter_subset_right Set.inter_subset_right
  have total := three (T := heavy (ports G (L \ S) T p) 2)
    (interDis rab) (interDis rac) (interDis rbc)
    Set.inter_subset_right Set.inter_subset_right Set.inter_subset_right
  have bounds := (budget (ports G (L \ S) T p)).trans
    (Nat.mul_le_mul_left 15 (show (∑ i, (ports G (L \ S) T p i).ncard / 2) ≤ 4 - S.ncard
      from Nat.le_sub_of_add_le (by rw [add_comm]; exact cost)))
  obtain ⟨zero,small,cases'⟩ := count del st la lb lc total bounds
  have nil : S = ∅ := (Set.ncard_eq_zero).mp zero
  subst S
  simp only [Set.sdiff_empty, Set.ncard_empty] at ha hb hc pa pb pc oa ob oc small cases'
  have tl : T ⊆ L := Set.union_subset (Set.union_subset a b) c
  have many : 4 ≤ T.ncard := ca ▸ Set.ncard_le_ncard at'
  have ta := tight ha (by decide) tl many deg at' ca.le (by omega) pa oa
  have tb := tight hb (by decide) tl many deg bt cb.le (by omega) pb ob
  have tc := tight hc (by decide) tl many deg ct (by omega) (by omega) pc oc
  rw [ca] at ta
  rw [cb] at tb
  rw [cc] at tc
  rcases cases' with ⟨x,y⟩ | ⟨x,z⟩ | ⟨y,z⟩
  · exact pairBound ab (by omega) (by omega) (ta x) (tb y) small
  · exact pairBound ac (by omega) (by omega) (ta x) (tc z) small
  · exact pairBound bc (by omega) (by omega) (tb y) (tc z) small

end W34

namespace W34
open OMA.S_arxiv_2208_07335
variable {V : Type} [Fintype V] {G : SimpleGraph V}

open W33

/-- The roots are the vertices of the separator. Each branch uses only
its own root and vertices on the inside of the separation. -/
def Rooted (G : SimpleGraph V) (D S : Set V) : Prop :=
  ∃ F : V → Set V, (∀ x ∈ S, x ∈ F x ∧ F x ⊆ insert x D ∧ (G.induce (F x)).Connected) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      Disjoint (F x) (F y) ∧ ∃ a ∈ F x, ∃ b ∈ F y, G.Adj a b

omit [Fintype V] in
private lemma liftReach {M N : Set V} (sub : M ⊆ N) (con : (G.induce M).Connected)
    {x y : V} (a : x ∈ M) (b : y ∈ M) :
    (G.induce N).Reachable ⟨x,sub a⟩ ⟨y,sub b⟩ := by
  let f : G.induce M →g G.induce N := ⟨fun z => ⟨z.val,sub z.property⟩,fun {_ _} h => h⟩
  exact (con.preconnected ⟨x,a⟩ ⟨y,b⟩).map f

/-- Color a quotient by disjoint connected sets indexed by a proper image. -/
private lemma quotientColor (crit : IsCritical8 G) {I : Type} (r : V → I)
    (U : Set V) (miss : ∃ x, x ∉ U)
    (F : V → Set V)
    (good : ∀ x ∈ U, x ∈ F x ∧ (G.induce (F x)).Connected)
    (dis : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Disjoint (F x) (F y))
    (cross : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → r x = r y → ∃ a ∈ F x, ∃ b ∈ F y, G.Adj a b) :
    ∃ g : I → Fin 7, ∀ x ∈ U, ∀ y ∈ U, r x ≠ r y →
      (∃ a ∈ F x, ∃ b ∈ F y, G.Adj a b) → g (r x) ≠ g (r y) := by
  classical
  let W := ↥(r '' U)
  let B : W → Set V := fun w => {z | ∃ x ∈ U, r x = w.val ∧ z ∈ F x}
  let H : SimpleGraph W :=
    { Adj := fun i j => i ≠ j ∧ ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b
      symm := ⟨fun _ _ ⟨ne,a,ha,b,hb,e⟩ => ⟨ne.symm,b,hb,a,ha,e.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have ne (w : W) : (B w).Nonempty := by
    obtain ⟨x,hx,e⟩ := w.property
    exact ⟨x,x,hx,e,(good x hx).1⟩
  have hm : IsMinor H G := by
    refine ⟨B,ne,?_,?_,fun _ _ h => h.2⟩
    · intro i
      refine { nonempty := Set.nonempty_coe_sort.mpr (ne i), preconnected := ?_ }
      rintro ⟨a,x,hx,rx,ax⟩ ⟨b,y,hy,ry,by'⟩
      have sx : F x ⊆ B i := fun _ h => ⟨x,hx,rx,h⟩
      have sy : F y ⊆ B i := fun _ h => ⟨y,hy,ry,h⟩
      by_cases eq : x = y
      · subst y
        exact liftReach sx (good x hx).2 ax by'
      obtain ⟨z,hz,t,ht,e⟩ := cross x hx y hy eq (rx.trans ry.symm)
      have step : (G.induce (B i)).Adj ⟨z,sx hz⟩ ⟨t,sy ht⟩ := e
      exact (liftReach sx (good x hx).2 ax hz).trans
        (step.reachable.trans (liftReach sy (good y hy).2 ht by'))
    · intro i j ij
      rw [Set.disjoint_left]
      rintro a ⟨x,hx,rx,ax⟩ ⟨y,hy,ry,ay⟩
      have xy : x ≠ y := by
        rintro rfl
        exact ij (Subtype.ext (rx.symm.trans ry))
      exact Set.disjoint_left.mp (dis x hx y hy xy) ax ay
  have hn : ¬ Nonempty (H ≃g G) := by
    rintro ⟨e⟩
    have hlt : (r '' U).ncard < (Set.univ : Set V).ncard :=
      (Set.ncard_image_le).trans_lt (Set.ncard_lt_ncard ⟨Set.subset_univ _,by
        obtain ⟨x,hx⟩ := miss
        exact fun h => hx (h (Set.mem_univ x))⟩)
    rw [Set.ncard_univ] at hlt
    exact hlt.ne (Nat.card_congr e.toEquiv)
  let _ : Fintype W := ((Set.toFinite U).image r).fintype
  obtain ⟨c⟩ := crit.2 W H hm hn
  refine ⟨fun z => if h : z ∈ r '' U then c ⟨z,h⟩ else 0,?_⟩
  rintro x hx y hy h ⟨a,ha,b,hb,e⟩
  simp only [dif_pos (Set.mem_image_of_mem r hx),dif_pos (Set.mem_image_of_mem r hy)]
  exact c.valid ⟨fun eq => h (congrArg Subtype.val eq),a,⟨x,hx,rfl,ha⟩,b,⟨y,hy,rfl,hb⟩,e⟩


/-- A separator cannot have a rooted clique model on just one side.
First color that side, then merge equally colored roots in the model. -/
theorem noRooted (crit : IsCritical8 G) {D S : Set V}
    (ds : Disjoint D S) (ne : D.Nonempty) (out : (D ∪ S)ᶜ.Nonempty)
    (bd : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∪ S) : ¬ Rooted G D S := by
  classical
  rintro ⟨F,hf,join⟩
  obtain ⟨z,hz⟩ := out
  obtain ⟨f,valid⟩ := properColor crit (D ∪ S) z hz
  let r : V → Fin 7 ⊕ V := fun x => if x ∈ S then .inl (f x) else .inr x
  let B := fun x => if x ∈ S then F x else ({x} : Set V)
  have good : ∀ x ∈ Dᶜ, x ∈ B x ∧ (G.induce (B x)).Connected := by
    intro x _
    let P : Set V → Prop := fun Z => x ∈ Z ∧ (G.induce Z).Connected
    by_cases hx : x ∈ S
    · have e : B x = F x := if_pos hx
      exact (congrArg P e).mpr ⟨(hf x hx).1,(hf x hx).2.2⟩
    have e : B x = {x} := if_neg hx
    apply (congrArg P e).mpr
    change x ∈ ({x} : Set V) ∧ (G.induce {x}).Connected
    refine ⟨rfl,{ nonempty := ⟨⟨x,rfl⟩⟩, preconnected := ?_ }⟩
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    change a = x at ha
    change b = x at hb
    subst a; subst b
    exact .refl _
  have dis : ∀ x ∈ Dᶜ, ∀ y ∈ Dᶜ, x ≠ y → Disjoint (B x) (B y) := by
    intro x hx y hy xy
    unfold B
    split_ifs with xs ys ys
    · exact (join x xs y ys xy).1
    · exact Set.disjoint_singleton_right.mpr fun h =>
        (show y = x ∨ y ∈ D from (hf x xs).2.1 h).elim (Ne.symm xy) hy
    · exact Set.disjoint_singleton_left.mpr fun h =>
        (show x = y ∨ x ∈ D from (hf y ys).2.1 h).elim xy hx
    · exact Set.disjoint_singleton.mpr xy
  have same (x y : V) (xy : x ≠ y) (e : r x = r y) :
      x ∈ S ∧ y ∈ S ∧ f x = f y := by
    unfold r at e
    split_ifs at e with a b b
    · exact ⟨a,b,Sum.inl.inj e⟩
    all_goals first | contradiction | exact (xy (Sum.inr.inj e)).elim
  have edge (x y : V) (xs : x ∈ S) (ys : y ∈ S) (xy : x ≠ y) :
      ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b := by
    simpa only [B,if_pos xs,if_pos ys] using (join x xs y ys xy).2
  have miss : ∃ x, x ∉ Dᶜ := by
    obtain ⟨d,h⟩ := ne
    exact ⟨d,fun n => n h⟩
  obtain ⟨g,hg⟩ := quotientColor crit r Dᶜ miss B good dis (by
    intro x _ y _ xy e
    obtain ⟨xs,ys,_⟩ := same x y xy e
    exact edge x y xs ys xy)
  have extS : S ⊆ Dᶜ := fun _ h => Set.disjoint_right.mp ds h
  have inj : Set.InjOn (fun i => g (.inl i)) (f '' S) := by
    rintro _ ⟨x,xs,rfl⟩ _ ⟨y,ys,rfl⟩ eq
    by_contra n
    have xy : x ≠ y := fun h => n (congrArg f h)
    have diff : r x ≠ r y := fun h => n (same _ _ xy h).2.2
    apply hg x (extS xs) y (extS ys) diff (edge x y xs ys xy)
    simpa only [r,if_pos xs,if_pos ys] using eq
  obtain ⟨p,hp⟩ := matchColors (f '' S).toFinset id (fun i => g (.inl i))
    (fun _ _ _ _ h => h) (by simpa only [Set.coe_toFinset] using inj)
  let c := fun x => if x ∈ D then p (f x) else g (r x)
  have inside : ∀ x ∈ D ∪ S, c x = p (f x) := by
    intro x hx
    by_cases xd : x ∈ D
    · simp [c,xd]
    have xs := hx.resolve_left xd
    simpa only [c,if_neg xd,r,if_pos xs,id] using
      (hp (f x) (Set.mem_toFinset.mpr (Set.mem_image_of_mem f xs))).symm
  have localD : ∀ x ∈ D, ∀ y, G.Adj x y → c x ≠ c y := by
    intro x hx y adj
    have hy := bd x hx y adj
    rw [inside x (.inl hx),inside y hy]
    exact p.injective.ne (valid _ (.inl hx) _ hy adj)
  apply crit.1
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y adj
  by_cases hx : x ∈ D
  · exact localD x hx y adj
  by_cases hy : y ∈ D
  · exact (localD y hy x adj.symm).symm
  simp only [c,if_neg hx,if_neg hy]
  apply hg x hx y hy _ ⟨x,(good x hx).1,y,(good y hy).1,adj⟩
  intro eq
  obtain ⟨xs,ys,e⟩ := same x y adj.ne eq
  exact valid x (.inr xs) y (.inr ys) adj e

end W34

namespace W34
variable {V : Type} [Fintype V] {G : SimpleGraph V} {L A B X Y : Set V}

def Routes (G : SimpleGraph V) (L A B : Set V) : Prop :=
  ∃ f : V → Set V,
    (∀ x ∈ A, x ∈ f x ∧ f x ⊆ L ∧ (G.induce (f x)).Connected ∧ (B ∩ f x).Nonempty) ∧
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (f x) (f y)

def Sep (G : SimpleGraph V) (L A B X Y : Set V) : Prop :=
  X ∪ Y = L ∧ A ⊆ X ∧ B ⊆ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → x ∈ Y ∨ y ∈ X

def Enough (G : SimpleGraph V) (L A B : Set V) : Prop :=
  ∀ X Y, Sep G L A B X Y → A.ncard ≤ (X ∩ Y).ncard

omit [Fintype V] in
private lemma single (G : SimpleGraph V) (x : V) : (G.induce {x}).Connected := by
  refine { nonempty := ⟨⟨x,rfl⟩⟩, preconnected := ?_ }
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  change a = x at ha
  change b = x at hb
  subst a; subst b
  exact .refl _

private lemma combine {J : Set V} (eq : X ∪ Y = L) (inter : X ∩ Y = J)
    (size : J.ncard = A.ncard) (left : Routes G X A J) (right : Routes G Y J B) :
    Routes G L A B := by
  classical
  obtain ⟨f,hf,df⟩ := left
  obtain ⟨g,hg,dg⟩ := right
  have sel : ∀ x, ∃ y, x ∈ A → y ∈ J ∩ f x := by
    intro x
    by_cases h : x ∈ A
    · obtain ⟨y,hy⟩ := (hf x h).2.2.2
      exact ⟨y,fun _ => hy⟩
    exact ⟨x,fun e => (h e).elim⟩
  choose r hr using sel
  have inj : Set.InjOn r A := by
    intro x hx y hy e
    by_contra n
    exact Set.disjoint_left.mp (df x hx y hy n) (hr x hx).2 (e.symm ▸ (hr y hy).2)
  have onto : r '' A = J := Set.eq_of_subset_of_ncard_le
    (by rintro _ ⟨x,hx,rfl⟩; exact (hr x hx).1) (by rw [inj.ncard_image,size])
  have cross : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (f x) (g (r y)) := by
    intro x hx y hy xy
    rw [Set.disjoint_left]
    intro z zf zg
    have j : z ∈ J := inter ▸ (show z ∈ X ∩ Y from
      ⟨(hf x hx).2.1 zf,(hg _ (hr y hy).1).2.1 zg⟩)
    rw [← onto] at j
    obtain ⟨a,ha,rfl⟩ := j
    have xa : x = a := by
      by_contra n
      exact Set.disjoint_left.mp (df x hx a ha n) zf (hr a ha).2
    subst a
    exact Set.disjoint_left.mp (dg _ (hr x hx).1 _ (hr y hy).1
      (fun e => xy (inj hx hy e))) (hg _ (hr x hx).1).1 zg
  refine ⟨fun x => f x ∪ g (r x),?_,?_⟩
  · intro x hx
    obtain ⟨fx,sf,cf,_⟩ := hf x hx
    obtain ⟨gx,sg,cg,z,bz,zg⟩ := hg _ (hr x hx).1
    exact ⟨.inl fx,eq ▸ Set.union_subset_union sf sg,
      SimpleGraph.induce_union_connected cf.preconnected cg.preconnected
        ⟨r x,(hr x hx).2,gx⟩,z,bz,.inr zg⟩
  · intro x hx y hy xy
    exact (Disjoint.union_right (df x hx y hy xy) (cross x hx y hy xy)).union_left
      ((cross y hy x hx xy.symm).symm.union_right
        (dg _ (hr x hx).1 _ (hr y hy).1 (fun e => xy (inj hx hy e))))

private lemma splitEnough (basic : Enough G L A B) (s : Sep G L A B X Y)
    (sz : (X ∩ Y).ncard = A.ncard) :
    Enough G X A (X ∩ Y) ∧ Enough G Y (X ∩ Y) B := by
  obtain ⟨eq,ax,by',bd⟩ := s
  constructor
  · rintro P Q ⟨pq,ap,iq,step⟩
    have t : Sep G L A B P (Q ∪ Y) := by
      refine ⟨by rw [← Set.union_assoc,pq,eq],ap,by grind,?_⟩
      intro x xp y yq adj
      have xx : x ∈ X := pq ▸ (show x ∈ P ∪ Q from .inl xp)
      rcases yq with yq|yy
      · exact (step x xp y yq adj).imp_left Or.inl
      rcases bd x xx y yy adj with xy|yx
      · exact .inl (.inr xy)
      exact (step x xp y (iq ⟨yx,yy⟩) adj).imp_left Or.inl
    exact (basic _ _ t).trans (Set.ncard_le_ncard (by grind))
  · rintro P Q ⟨pq,ip,bq,step⟩
    have t : Sep G L A B (X ∪ P) Q := by
      refine ⟨by rw [Set.union_assoc,pq,eq],by grind,bq,?_⟩
      intro x xp y yq adj
      have yy : y ∈ Y := pq ▸ (show y ∈ P ∪ Q from .inr yq)
      rcases xp with xx|xp
      · rcases bd x xx y yy adj with xy|yx
        · exact (step x (ip ⟨xx,xy⟩) y yq adj).imp_right Or.inr
        exact .inr (.inl yx)
      exact (step x xp y yq adj).imp_right Or.inr
    rw [sz]
    exact (basic _ _ t).trans (Set.ncard_le_ncard (by grind))


private lemma firstEdge (a : A ⊆ L) (b : B ⊆ L) (basic : Enough G L A B)
    (notSub : ¬ A ⊆ B) : ∃ x ∈ A, x ∉ B ∧ ∃ y ∈ L, y ∉ A ∧ G.Adj x y := by
  by_contra! bad
  let Y := (L \ A) ∪ B
  have s : Sep G L A B A Y := by
    unfold Y
    refine ⟨by grind,Set.Subset.rfl,Set.subset_union_right,?_⟩
    intro x xa y hy adj
    by_cases xb : x ∈ B
    · exact .inl (.inr xb)
    right
    by_contra ya
    exact bad x xa xb y (by grind) ya adj
  have eq := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (basic _ _ s)
  apply notSub
  intro x hx
  have h : x ∈ A ∩ Y := eq.symm ▸ hx
  exact h.2.resolve_left (fun e => e.2 hx)

omit [Fintype V] in
private lemma shift {x y : V} (hx : x ∈ A) (hy : y ∉ A) (edge : G.Adj x y) :
    Routes G (insert y A) A (insert y (A \ {x})) := by
  classical
  let f := fun z => if z = x then ({x} ∪ {y} : Set V) else {z}
  refine ⟨f,?_,?_⟩
  · intro z hz
    by_cases e : z = x
    · subst z
      apply (congrArg (fun Z : Set V => x ∈ Z ∧ Z ⊆ insert y A ∧ (G.induce Z).Connected ∧
        (insert y (A \ {x}) ∩ Z).Nonempty)
        (show f x = {x} ∪ {y} from if_pos rfl)).mpr
      exact ⟨.inl rfl,by grind,SimpleGraph.connected_induce_union
        (single G x).preconnected (single G y).preconnected rfl rfl edge,y,.inl rfl,.inr rfl⟩
    apply (congrArg (fun Z : Set V => z ∈ Z ∧ Z ⊆ insert y A ∧ (G.induce Z).Connected ∧
      (insert y (A \ {x}) ∩ Z).Nonempty)
      (show f z = {z} from if_neg e)).mpr
    exact ⟨rfl,by grind,single G z,z,.inr ⟨hz,e⟩,rfl⟩
  · intro z hz w hw zw
    rw [Set.disjoint_left]
    unfold f
    split_ifs <;> grind

/-- Vertex Menger for linking every member of A to B. Split on a proper tight
separation if possible, and otherwise move a source across an outgoing edge. -/
theorem menger {L A B : Set V} (a : A ⊆ L) (b : B ⊆ L) (basic : Enough G L A B) : Routes G L A B := by
  classical
  by_cases h : A ⊆ B
  · exact ⟨fun x => {x},fun x hx => ⟨rfl,Set.singleton_subset_iff.mpr (a hx),single G x,x,h hx,rfl⟩,
      fun _ _ _ _ n => Set.disjoint_singleton.mpr n⟩
  by_cases split : ∃ X Y, Sep G L A B X Y ∧ (X ∩ Y).ncard = A.ncard ∧ X ≠ L ∧ Y ≠ L
  · obtain ⟨X,Y,s,sz,nx,ny⟩ := split
    have xl : X ⊂ L := (show X ⊆ L by rw [← s.1]; exact Set.subset_union_left).ssubset_of_ne nx
    have yl : Y ⊂ L := (show Y ⊆ L by rw [← s.1]; exact Set.subset_union_right).ssubset_of_ne ny
    obtain ⟨l,r⟩ := splitEnough basic s sz
    have decX := Set.ncard_lt_ncard xl
    have decY := Set.ncard_lt_ncard yl
    exact combine s.1 rfl sz (menger s.2.1 Set.inter_subset_left l)
      (menger Set.inter_subset_right s.2.2.1 r)
  obtain ⟨x,hx,xb,y,yl,hy,edge⟩ := firstEdge a b basic h
  let M := L \ {x}
  let J := insert y (A \ {x})
  have xl := a hx
  have jm : J ⊆ M := by
    have := edge.ne
    unfold J M
    grind
  have bm : B ⊆ M := by unfold M; grind
  have sm : M ⊂ L := ⟨Set.sdiff_subset,fun sub => (sub xl).2 rfl⟩
  have sz : J.ncard = A.ncard := by
    unfold J
    rw [Set.ncard_insert_of_notMem (fun h => hy h.1)]
    have t := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hx)
    rwa [Set.ncard_singleton] at t
  have enough : Enough G M J B := by
    rintro P Q ⟨pq,jp,bq,bd⟩
    have xm : x ∉ M := fun h => h.2 rfl
    have qx : x ∉ Q := fun h => xm (pq ▸ (show x ∈ P ∪ Q from .inr h))
    have t : Sep G L A B (insert x P) (insert x Q) := by
      refine ⟨by unfold M at pq; grind,by unfold J at jp; grind,by grind,?_⟩
      rintro z (rfl|zp) w (rfl|wq) e
      · exact .inl (.inl rfl)
      · exact .inl (.inl rfl)
      · exact .inr (.inl rfl)
      exact (bd z zp w wq e).imp Or.inr Or.inr
    by_contra! lt
    have eq : (insert x P ∩ insert x Q).ncard = A.ncard := by
      have lo := basic _ _ t
      have u : insert x P ∩ insert x Q = insert x (P ∩ Q) := by grind
      rw [u,Set.ncard_insert_of_notMem (fun h => qx h.2)] at lo ⊢
      omega
    apply split
    refine ⟨_,_,t,eq,?_,?_⟩
    · intro e
      have sub : insert x Q ⊆ insert x P := by rw [e,← t.1]; exact Set.subset_union_right
      rw [Set.inter_eq_self_of_subset_right sub] at eq
      have le := basic L B ⟨Set.union_eq_self_of_subset_right b,a,Set.Subset.rfl,
        fun _ _ _ h _ => .inr (b h)⟩
      rw [Set.inter_eq_self_of_subset_right b] at le
      have lt' := Set.ncard_lt_ncard (show B ⊂ insert x Q from
        ⟨t.2.2.1,fun f => xb (f (.inl rfl))⟩)
      omega
    · intro e
      have sub : insert x P ⊆ insert x Q := by rw [e,← t.1]; exact Set.subset_union_left
      rw [Set.inter_eq_self_of_subset_left sub] at eq
      have lt' := Set.ncard_lt_ncard (show A ⊂ insert x P from
        ⟨t.2.1,fun f => hy (f (.inr (jp (.inl rfl))))⟩)
      omega
  have decM := Set.ncard_lt_ncard sm
  exact combine (X := insert y A) (Y := M) (J := J)
    (by unfold M; grind) (by have := edge.ne; unfold M J; grind) sz
    (shift hx hy edge) (menger jm bm enough)
termination_by L.ncard
decreasing_by all_goals assumption

end W34

namespace W34
open W33 OMA.S_arxiv_2208_07335
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- On the side containing the clique, a minimum separator links to it. -/
private lemma cliqueSide (crit : IsCritical8 G) {K : Set V} (cl : G.IsClique K)
    {D S : Set V} (ne : D.Nonempty) (ds : Disjoint D S) (out : (D ∪ S)ᶜ.Nonempty)
    (bd : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∪ S)
    (sub : K ⊆ D ∪ S) (le : S.ncard ≤ K.ncard) (mincut : Robust G S.ncard) : False := by
  have en : Enough G (D ∪ S) S K := by
    rintro X Y ⟨eq,sx,ky,step⟩
    by_contra! lt
    have nz : (Y \ X).Nonempty := by
      by_contra bad
      have i : K ⊆ X ∩ Y := fun x hx => ⟨by
        by_contra n
        exact bad ⟨x,ky hx,n⟩,ky hx⟩
      exact lt.not_ge (le.trans (Set.ncard_le_ncard i))
    apply lt.not_ge
    apply mincut (Y \ X) _ nz
    · obtain ⟨z,hz⟩ := out
      exact ⟨z,fun h => hz (eq ▸ (show z ∈ X ∪ Y from
        h.elim (fun a => .inr a.1) (fun a => .inl a.1)))⟩
    intro y hy x adj
    have mem : y ∈ D ∪ S := eq ▸ (show y ∈ X ∪ Y from .inr hy.1)
    have xd := bd y (mem.resolve_right (fun h => hy.2 (sx h))) x adj
    rw [← eq] at xd
    by_cases xx : x ∈ X
    · exact .inr ⟨xx,(step x xx y hy.1 adj.symm).resolve_right hy.2⟩
    exact .inl ⟨xd.resolve_left xx,xx⟩
  obtain ⟨f,hf,dis⟩ := menger Set.subset_union_right sub en
  apply noRooted crit ds ne out bd
  refine ⟨f,?_,?_⟩
  · intro x hx
    refine ⟨(hf x hx).1,?_,(hf x hx).2.2.1⟩
    intro y hy
    rcases (hf x hx).2.1 hy with yd | ys
    · exact .inr yd
    left
    by_contra n
    exact Set.disjoint_left.mp (dis y ys x hx n) (hf y ys).1 hy
  intro x hx y hy xy
  obtain ⟨a,ak,af⟩ := (hf x hx).2.2.2
  obtain ⟨b,bk,bf⟩ := (hf y hy).2.2.2
  have d := dis x hx y hy xy
  exact ⟨d,a,af,b,bf,cl ak bk (by rintro rfl; exact Set.disjoint_left.mp d af bf)⟩

/-- Criticality and a clique of size five suffice for the cut bound used here. -/
theorem cliqueConnectivity (crit : IsCritical8 G)
    (deg : ∀ x, 8 ≤ (G.neighborSet x).ncard)
    {K : Set V} (cl : G.IsClique K) (size : K.ncard = 5) : Robust G 6 := by
  suffices ∀ k : ℕ, k ≤ 6 → Robust G k from this 6 le_rfl
  intro k
  induction k with
  | zero => exact fun _ _ _ _ _ _ => Nat.zero_le _
  | succ k ih =>
    intro hk R S ne out bd
    specialize ih (by omega)
    have lb := ih R S ne out bd
    by_contra! lt
    have eq : S.ncard = k := by omega
    have mincut : Robust G S.ncard := eq.symm ▸ ih
    have le : S.ncard ≤ K.ncard := by omega
    let D := R \ S
    have dn : D.Nonempty := by
      by_contra bad
      obtain ⟨x,hx⟩ := ne
      have sub : G.neighborSet x ⊆ S := by
        intro y hy
        by_contra n
        exact bad ⟨y,(bd x hx y hy).resolve_right n,n⟩
      have := (deg x).trans (Set.ncard_le_ncard sub)
      omega
    have ds : Disjoint D S := Set.disjoint_sdiff_left
    have union : D ∪ S = R ∪ S := by unfold D; grind
    rw [← union] at out
    have step : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∪ S :=
      fun x hx y e => union.symm ▸ bd x hx.1 y e
    by_cases sub : K ⊆ D ∪ S
    · exact cliqueSide crit cl dn ds out step sub le mincut
    obtain ⟨z,zk,nz⟩ := Set.not_subset.mp sub
    let E := (D ∪ S)ᶜ
    have es : Disjoint E S := Set.disjoint_left.mpr (fun _ he hs => he (.inr hs))
    have rev : ∀ x ∈ E, ∀ y, G.Adj x y → y ∈ E ∪ S := by
      intro x hx y adj
      by_cases ys : y ∈ S
      · exact .inr ys
      exact .inl fun h => hx (step y (h.resolve_right ys) x adj.symm)
    have ke : K ⊆ E ∪ S := by
      intro x hx
      by_cases xs : x ∈ S
      · exact .inr xs
      left
      intro h
      have xd := h.resolve_right xs
      exact nz (step x xd z (cl hx zk (by rintro rfl; exact nz (.inl xd))))
    have eo : (E ∪ S)ᶜ.Nonempty := by
      obtain ⟨x,hx⟩ := dn
      exact ⟨x,fun h => h.elim (fun he => he (.inl hx)) (Set.disjoint_left.mp ds hx)⟩
    exact cliqueSide crit cl out es eo rev ke le mincut

end W34

namespace W34
variable {V : Type} [Fintype V] {G : SimpleGraph V} {L A B C X Y : Set V}

/-- Keep only edges that are not internal to the third group. -/
def trim (G : SimpleGraph V) (C : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ (x ∈ C ∧ y ∈ C)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

def StrictSide (G : SimpleGraph V) (L A B C : Set V) : Prop :=
  ∀ X Y, Sep G L A (B ∪ C) X Y → (X ∩ Y).ncard ≤ 4 → X = A ∧ A ⊆ Y

lemma strictOfSafe (h : Safe G L (A ∪ B ∪ C) A 0 5) (ca : A.ncard = 4) (big : 4 < (B ∪ C).ncard) :
    StrictSide G L A B C := by
  rintro X Y ⟨eq,ax,by',step⟩ small
  by_cases xy : X ⊆ Y
  · rw [Set.inter_eq_self_of_subset_left xy] at small
    exact ⟨(Set.eq_of_subset_of_ncard_le ax (small.trans_eq ca.symm)).symm,ax.trans xy⟩
  have ne : (X \ Y).Nonempty := Set.not_subset.mp xy
  have yl : Y ⊆ L := by rw [← eq]; exact Set.subset_union_right
  by_cases yx : Y ⊆ X
  · rw [Set.inter_eq_self_of_subset_right yx] at small
    exact (big.not_ge ((Set.ncard_le_ncard by').trans small)).elim
  have bd : 5 ≤ 0 + (X ∩ Y).ncard := by
    refine h (X \ Y) _ (by grind) (by grind) ne ?_ ?_
    · obtain ⟨z,hz,nz⟩ := Set.not_subset.mp yx
      exact ⟨z,yl hz,by grind⟩
    · intro x hx y hy adj
      rw [← eq] at hy
      by_cases yy : y ∈ Y
      · exact .inr ⟨(step x hx.1 y yy adj).resolve_left hx.2,yy⟩
      exact .inl ⟨hy.resolve_right yy,yy⟩
  omega

private lemma sepCost (s : Sep G L A B X Y) :
    (X ∩ Y).ncard + L.ncard = X.ncard + Y.ncard := by
  rw [add_comm,← s.1]
  exact Set.ncard_union_add_ncard_inter X Y

omit [Fintype V] in
private lemma uncross {P Q : Set V} (s : Sep G L A B X Y) (t : Sep G L A B P Q) :
    Sep G L A B (X ∩ P) (Y ∪ Q) ∧ Sep G L A B (X ∪ P) (Y ∩ Q) := by
  obtain ⟨eq,ax,by',d⟩ := s
  obtain ⟨eq',ap,bq,e⟩ := t
  constructor
  · refine ⟨by grind,by grind,by grind,?_⟩
    intro x hx y hy adj
    have f := @d x hx.1 y
    have g := @e x hx.2 y
    have xx : x ∈ L := by grind
    have yy : y ∈ L := by grind
    grind
  · refine ⟨by grind,by grind,by grind,?_⟩
    intro x hx y hy adj
    have f := @d x
    have g := @e x
    have xx : x ∈ L := by grind
    have yy : y ∈ L := by grind
    grind

private lemma balance {P Q : Set V} (s : Sep G L A B X Y) (t : Sep G L A B P Q) :
    ((X ∩ P) ∩ (Y ∪ Q)).ncard + ((X ∪ P) ∩ (Y ∩ Q)).ncard =
      (X ∩ Y).ncard + (P ∩ Q).ncard := by
  have := sepCost s
  have := sepCost t
  have := sepCost (uncross s t).1
  have := sepCost (uncross s t).2
  have := Set.ncard_union_add_ncard_inter X P
  have := Set.ncard_union_add_ncard_inter Y Q
  omega

omit [Fintype V] in
private lemma fullRight (s : Sep (trim G C) L A B X Y) (cy : C ⊆ Y) :
    Sep G L A (B ∪ C) X Y := by
  refine ⟨s.1,s.2.1,Set.union_subset s.2.2.1 cy,?_⟩
  intro x hx y hy adj
  by_cases c : x ∈ C
  · exact .inl (cy c)
  exact s.2.2.2 x hx y hy ⟨adj,fun h => c h.1⟩

def Witness (G : SimpleGraph V) (L A B C : Set V) (x : V) (P Q : Set V) : Prop :=
  Sep (trim G C) L A B P Q ∧ x ∈ P ∧ C \ {x} ⊆ Q ∧ (P ∩ Q).ncard ≤ 4

omit [Fintype V] in
private lemma leftCost (ca : A.ncard = 4) (sa : StrictSide G L A B C)
    (s : Sep (trim G C) L A B X Y) (cy : C ⊆ Y) : 4 ≤ (X ∩ Y).ncard := by
  by_contra! lt
  obtain ⟨rfl,ay⟩ := sa _ _ (fullRight s cy) lt.le
  rw [Set.inter_eq_self_of_subset_left ay,ca] at lt
  omega

private lemma allCost {X Y : Set V} (ca : A.ncard = 4) (cb : B.ncard = 4)
    (sa : StrictSide G L A B C) (sb : StrictSide G L B A C)
    (w : ∀ c ∈ C, ∃ P Q, Witness G L A B C c P Q)
    (s : Sep (trim G C) L A B X Y) : 4 ≤ (X ∩ Y).ncard := by
  classical
  by_cases cx : C ⊆ X
  · have rev : Sep (trim G C) L B A Y X := by
      refine ⟨by rw [Set.union_comm,s.1],s.2.2.1,s.2.1,?_⟩
      exact fun y hy x hx e => (s.2.2.2 x hx y hy e.symm).symm
    rw [Set.inter_comm]
    exact leftCost cb sb rev cx
  obtain ⟨c,hc,nc⟩ := Set.not_subset.mp cx
  obtain ⟨P,Q,t,cp,cq,low⟩ := w c hc
  have cy : C ⊆ Y ∪ Q := by
    intro z hz
    by_cases e : z = c
    · subst z
      exact .inl (((show c ∈ X ∪ Y from s.1.symm ▸ (show c ∈ L from
        t.1 ▸ (show c ∈ P ∪ Q from .inl cp)))).resolve_left nc)
    exact .inr (cq ⟨hz,e⟩)
  have dec : C \ (X ∪ P) ⊂ C \ X := ⟨by grind,fun h => (h ⟨hc,nc⟩).2 (.inr cp)⟩
  have smaller := Set.ncard_lt_ncard dec
  have lo := leftCost ca sa (uncross s t).1 cy
  have hi := allCost ca cb sa sb w (uncross s t).2
  have eq := balance s t
  omega
termination_by (C \ X).ncard
decreasing_by assumption


/-- Singleton source extensions which all fail give disjoint private blocks. -/
theorem privateBlocks (ca : A.ncard = 4) (cb : B.ncard = 4) (ac : Disjoint A C)
    (sa : StrictSide G L A B C) (sb : StrictSide G L B A C)
    (w : ∀ c ∈ C, ∃ P Q, Witness G L A B C c P Q) :
    ∃ P Q : V → Set V, (∀ c ∈ C, Witness G L A B C c (P c) (Q c) ∧ c ∉ Q c) ∧
      ∀ c ∈ C, ∀ d ∈ C, c ≠ d → P c ∩ P d = A ∧ A ⊆ Q c ∪ Q d := by
  classical
  have allw : ∀ c, ∃ P Q, c ∈ C → Witness G L A B C c P Q := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨p,q,h⟩ := w c hc
      exact ⟨p,q,fun _ => h⟩
    exact ⟨∅,∅,fun h => (hc h).elim⟩
  choose P Q h using allw
  refine ⟨P,Q,?_,?_⟩
  · intro c hc
    obtain ⟨s,cp,cq,le⟩ := h c hc
    refine ⟨h c hc,?_⟩
    intro q
    have cy : C ⊆ Q c := by grind
    exact Set.disjoint_left.mp ac ((sa _ _ (fullRight s cy) le).1 ▸ cp) hc
  intro c hc d hd cd
  obtain ⟨s,cp,cq,lc⟩ := h c hc
  obtain ⟨t,dp,dq,ld⟩ := h d hd
  have cy : C ⊆ Q c ∪ Q d := by grind
  have hi := allCost ca cb sa sb w (uncross s t).2
  have eq := balance s t
  exact sa _ _ (fullRight (uncross s t).1 cy) (by omega)

end W34

namespace W34
variable {V : Type} [Fintype V] {G : SimpleGraph V} {L A B C : Set V}

omit [Fintype V] in
private lemma closed {T : Set V} (cl : ∀ x ∈ T, ∀ y, G.Adj x y → y ∈ T)
    {x y : V} (h : G.Reachable x y) (hx : x ∈ T) : y ∈ T := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ e ih => exact cl _ ih _ e

private lemma sumBound (S : Set V) (p : V → V) (F : V → Set V)
    (sa : S ⊆ A) (ca : A.ncard = 4)
    (cost : ∀ c, (F c).ncard / 2 ≤ {x ∈ A \ S | p x = c}.ncard) :
    S.ncard + ∑ c, (F c).ncard / 2 ≤ 4 := by
  classical
  have sum : (A \ S).ncard = ∑ c, {x ∈ A \ S | p x = c}.ncard := by
    have e := Finset.card_eq_sum_card_fiberwise (f := p) (s := (A \ S).toFinset)
      (t := Finset.univ) (by simp)
    rw [Set.ncard_eq_toFinset_card',e]
    apply Finset.sum_congr rfl
    intro i _
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp
  have bd := Finset.sum_le_sum (s := Finset.univ) (fun c _ => cost c)
  rw [← sum] at bd
  have := Set.ncard_sdiff_add_ncard_of_subset sa
  omega

private lemma blockCost {S X Y : Set V} {p : V → V} {c : V}
    (size : A.ncard = 4) (ax : A ⊆ X) (le : (X ∩ Y).ncard ≤ 4)
    (assigned : ∀ x, x ∈ A \ Y → x ∈ A \ S ∧ p x = c)
    (bound : ports G (L \ S) (A ∪ B ∪ C) p c ⊆ insert c ((A \ Y) ∪ ((X ∩ Y) \ A))) :
    (ports G (L \ S) (A ∪ B ∪ C) p c).ncard / 2 ≤ {x ∈ A \ S | p x = c}.ncard := by
  have sub : A ∩ Y ⊆ X ∩ Y := fun _ h => ⟨ax h.1,h.2⟩
  have eq := Set.ncard_sdiff_add_ncard_of_subset sub
  rw [show (X ∩ Y) \ (A ∩ Y) = (X ∩ Y) \ A by grind] at eq
  have eq' := Set.ncard_sdiff_add_ncard_of_subset (show A ∩ Y ⊆ A from Set.inter_subset_left)
  rw [show A \ (A ∩ Y) = A \ Y by grind] at eq'
  have h := Set.ncard_le_ncard bound
  have := Set.ncard_insert_le c ((A \ Y) ∪ ((X ∩ Y) \ A))
  have := Set.ncard_union_le (A \ Y) ((X ∩ Y) \ A)
  have := Set.ncard_le_ncard (show A \ Y ⊆ {x ∈ A \ S | p x = c} from fun x => assigned x)
  omega


private lemma makeBarrier (al : A ⊆ L) (ac : Disjoint A C) (ab : Disjoint A B)
    (bc : Disjoint B C) (ca : A.ncard = 4) (P Q : V → Set V)
    (w : ∀ c ∈ C, Witness G L A B C c (P c) (Q c) ∧ c ∉ Q c)
    (pair : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → P c ∩ P d = A ∧ A ⊆ Q c ∪ Q d) :
    Barrier G L A B C := by
  classical
  let Z := fun c => P c \ (A ∩ Q c)
  have own (c : V) (hc : c ∈ C) : c ∈ Z c :=
    ⟨(w c hc).1.2.1,fun h => (w c hc).2 h.2⟩
  have uniq {c d x : V} (hc : c ∈ C) (hd : d ∈ C) (xc : x ∈ Z c) (xd : x ∈ Z d) :
      c = d := by
    by_contra n
    obtain ⟨e,h⟩ := pair c hc d hd n
    have xa : x ∈ A := e ▸ (show x ∈ P c ∩ P d from ⟨xc.1,xd.1⟩)
    exact (h xa).elim (fun q => xc.2 ⟨xa,q⟩) (fun q => xd.2 ⟨xa,q⟩)
  let p := fun x => if h : ∃ i ∈ C, x ∈ Z i then h.choose else x
  have label {c x : V} (hc : c ∈ C) (xc : x ∈ Z c) : p x = c := by
    have h : ∃ i ∈ C, x ∈ Z i := ⟨c,hc,xc⟩
    unfold p
    rw [dif_pos h]
    exact uniq h.choose_spec.1 hc h.choose_spec.2 xc
  have inv {c x : V} (h : p x = c) : (c ∈ C ∧ x ∈ Z c) ∨ x = c := by
    unfold p at h
    split at h
    · rename_i f
      exact .inl (h ▸ f.choose_spec)
    exact .inr h
  have block {c x : V} (hc : c ∈ C) (h : p x = c) : x ∈ Z c := by
    rcases inv h with h | rfl
    · exact h.2
    exact own _ hc
  let S := {x ∈ A | p x ∉ C}
  let U := L \ S
  have priv {c x : V} (hc : c ∈ C) (xp : x ∈ P c) (n : x ∉ Q c) : p x = c :=
    label hc ⟨xp,fun h => n h.2⟩
  have inside {x : V} (xa : x ∈ A) (xu : x ∈ U) : p x ∈ C ∧ x ∉ Q (p x) := by
    have h : p x ∈ C := by by_contra n; exact xu.2 ⟨xa,n⟩
    exact ⟨h,fun q => (block h rfl).2 ⟨xa,q⟩⟩
  have through {c x y : V} (hc : c ∈ C) (xp : x ∈ P c) (n : x ∉ Q c)
      (yl : y ∈ L) (e : (trim G C).Adj x y) : y ∈ P c := by
    have sep := (w c hc).1.1
    rw [← sep.1] at yl
    exact yl.elim id (fun yq => (sep.2.2.2 x xp y yq e).resolve_left n)
  have same {c x y : V} (hc : c ∈ C) (xu : x ∈ U) (yu : y ∈ U) (xp : x ∈ Z c)
      (n : x ∉ Q c) (e : (trim G C).Adj x y) : p x = p y ∨ (x ∈ A ∧ y ∈ A) := by
    have yp := through hc xp.1 n yu.1 e
    by_cases ya : y ∈ A
    · obtain ⟨h,q⟩ := inside ya yu
      by_cases neq : p x = p y
      · exact .inl neq
      have cd : c ≠ p y := fun eq => neq ((label hc xp).trans eq)
      have j := (pair c hc _ h cd).1
      have xa : x ∈ A := j ▸ (show x ∈ P c ∩ P (p y) from
        ⟨xp.1,through h (block h rfl).1 q xu.1 e.symm⟩)
      exact .inr ⟨xa,ya⟩
    exact .inl ((label hc xp).trans (label hc ⟨yp,fun f => ya f.1⟩).symm)

  refine ⟨S,p,fun _ h => al h.1,?_,?_⟩
  · apply sumBound S p _ (fun _ h => h.1) ca
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨sep,_,_,le⟩ := (w c hc).1
      apply blockCost ca sep.2.1 le
      · rintro x ⟨xa,n⟩
        have e := priv hc (sep.2.1 xa) n
        exact ⟨⟨xa,fun h => h.2 (e.symm ▸ hc)⟩,e⟩
      rintro x ⟨px,xu,term⟩
      have zx := block hc px
      by_cases xc : x ∈ C
      · exact .inl ((label xc (own x xc)).symm.trans px)
      right
      by_cases xa : x ∈ A
      · exact .inl ⟨xa,fun q => zx.2 ⟨xa,q⟩⟩
      right
      refine ⟨⟨zx.1,?_⟩,xa⟩
      rcases term with ((a|b)|d)|⟨y,yu,ne,e⟩
      · contradiction
      · exact sep.2.2.1 b
      · contradiction
      by_contra n
      exact xa ((same hc xu yu zx n ⟨e,fun cc => xc cc.1⟩).resolve_left ne).1
    have sub : ports G U (A ∪ B ∪ C) p c ⊆ {c} := by
      intro x hx
      exact (inv hx.1).resolve_left (fun e => hc e.1)
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at le
    change (ports G U (A ∪ B ∪ C) p c).ncard / 2 ≤ _
    omega
  · have aclose : ∀ x ∈ A, ∀ y, (outer G U p).Adj x y → y ∈ A := by
      rintro x xa y ⟨xu,yu,n,e⟩
      obtain ⟨hc,q⟩ := inside xa xu
      exact ((same hc xu yu (block hc rfl) q
        ⟨e,fun h => Set.disjoint_left.mp ac xa h.1⟩).resolve_left n).2
    have cclose : ∀ x ∈ C, ∀ y, (outer G U p).Adj x y → y ∈ C := by
      rintro x xc y ⟨xu,yu,n,e⟩
      by_contra ny
      exact Set.disjoint_right.mp ac xc ((same xc xu yu (own x xc) (w x xc).2
        ⟨e,fun h => ny h.2⟩).resolve_left n).1
    intro x _ y _ r
    rintro (⟨xa,yb⟩|⟨xa,yc⟩|⟨xb,yc⟩)
    · exact Set.disjoint_left.mp ab (closed aclose r xa) yb
    · exact Set.disjoint_left.mp ac (closed aclose r xa) yc
    · exact Set.disjoint_left.mp bc xb (closed cclose r.symm yc)

/-- Split one terminal off C and link it together with all of A.
The resulting five routes include at most one C-to-C route. -/
theorem splitSource (al : A ⊆ L) (bl : B ⊆ L) (cl : C ⊆ L)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ca : A.ncard = 4) (cb : B.ncard = 4)
    (sa : StrictSide G L A B C) (sb : StrictSide G L B A C)
    (no : ¬ Barrier G L A B C) :
    ∃ c ∈ C, Routes (trim G C) L (insert c A) (B ∪ (C \ {c})) := by
  classical
  by_contra! bad
  have w : ∀ c ∈ C, ∃ P Q, Witness G L A B C c P Q := by
    intro c hc
    have n : ¬ Enough (trim G C) L (insert c A) (B ∪ (C \ {c})) :=
      fun h => bad c hc (menger (Set.insert_subset (cl hc) al)
        (Set.union_subset bl (Set.Subset.trans Set.sdiff_subset cl)) h)
    unfold Enough at n
    push Not at n
    obtain ⟨P,Q,s,lt⟩ := n
    rw [Set.ncard_insert_of_notMem (Set.disjoint_right.mp ac hc),ca] at lt
    obtain ⟨eq,i,j,step⟩ := s
    exact ⟨P,Q,⟨eq,fun _ h => i (.inr h),fun _ h => j (.inl h),step⟩,
      i (.inl rfl),fun _ h => j (.inr h),by omega⟩
  obtain ⟨P,Q,h,k⟩ := privateBlocks ca cb ac sa sb w
  exact no (makeBarrier al ac ab bc ca P Q h k)

end W34

namespace W34
variable {V : Type} {G : SimpleGraph V} {p : V → V → ℕ} {x y z : V}
  {S T L : Set V} {m n k l : ℕ}

/-- A walk recording its support, edge cost and length. -/
inductive Trail (G : SimpleGraph V) (p : V → V → ℕ) : V → V → Set V → ℕ → ℕ → Prop
  | nil (x : V) : Trail G p x x {x} 0 0
  | cons {x y z : V} {S : Set V} {m n : ℕ} (a : G.Adj x y) (b : Trail G p y z S m n) :
      Trail G p x z (insert x S) (p x y + m) (n + 1)

namespace Trail

lemma ends (h : Trail G p x y S m n) : x ∈ S ∧ y ∈ S := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => exact ⟨.inl rfl,.inr ih.2⟩

lemma pos (h : Trail G p x y S m n) (ne : x ≠ y) : 0 < n := by
  cases h
  · contradiction
  · omega

lemma append (h : Trail G p x y S m n) (g : Trail G p y z T k l) :
    Trail G p x z (S ∪ T) (m+k) (n+l) := by
  induction h with
  | nil =>
    rw [zero_add,zero_add,Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr g.ends.1)]
    exact g
  | cons a _ ih =>
    rw [Set.insert_union,add_assoc,Nat.add_right_comm _ 1 l]
    exact .cons a (ih g)

lemma rev (h : Trail G p x y S m n) (sym : ∀ a b, p a b = p b a) :
    Trail G p y x S m n := by
  induction h with
  | nil => exact .nil _
  | @cons a b c R i j e t ih =>
    have r := ih.append (.cons e.symm (.nil a))
    rw [show R ∪ insert b {a} = insert a R by have := t.ends.1; grind,
      add_zero,sym b a,add_comm i] at r
    exact r

lemma splitAt (h : Trail G p x y S m n) (hz : z ∈ S) :
    ∃ U W i j a b, Trail G p x z U i a ∧ Trail G p z y W j b ∧
      U ∪ W = S ∧ i+j = m ∧ a+b = n := by
  induction h with
  | nil =>
    change z = _ at hz
    subst z
    exact ⟨_,_,_,_,_,_,.nil _,.nil _,by simp,rfl,rfl⟩
  | @cons a b c R i j e t ih =>
    rcases hz with rfl|hz
    · exact ⟨_,_,_,_,_,_,.nil _,.cons e t,by grind,zero_add _,zero_add _⟩
    obtain ⟨U,W,r,s,u,v,g,f,eq,sz,len⟩ := ih hz
    exact ⟨_,_,_,_,_,_,.cons e g,f,by grind,by omega,by omega⟩

lemma conn (h : Trail G p x y S m n) : (G.induce S).Connected := by
  induction h with
  | nil x =>
    refine { nonempty := ⟨⟨x,rfl⟩⟩, preconnected := ?_ }
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    change a = x at ha
    change b = x at hb
    subst a; subst b
    exact .refl _
  | @cons a b c R i j e t ih =>
    have one : (G.induce {a}).Preconnected := by
      rintro ⟨x,hx⟩ ⟨y,hy⟩
      change x = a at hx
      change y = a at hy
      subst x; subst y
      exact .refl _
    exact SimpleGraph.connected_induce_union one ih.preconnected rfl t.ends.1 e

lemma ofConn (p : V → V → ℕ) (h : (G.induce S).Connected) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ U i j, U ⊆ S ∧ Trail G p x y U i j := by
  have aux : ∀ a b : S, (G.induce S).Reachable a b →
      ∃ U i j, U ⊆ S ∧ Trail G p a.val b.val U i j := by
    intro a b r
    rw [SimpleGraph.reachable_eq_reflTransGen] at r
    induction r with
    | refl => exact ⟨_,_,_,Set.singleton_subset_iff.mpr a.property,.nil _⟩
    | @tail b c _ e ih =>
      obtain ⟨U,i,j,s,t⟩ := ih
      have g : G.Adj b.val c.val := e
      exact ⟨_,_,_,Set.union_subset s (Set.insert_subset b.property
        (Set.singleton_subset_iff.mpr c.property)),t.append (.cons g (.nil _))⟩
  exact aux ⟨x,hx⟩ ⟨y,hy⟩ (h.preconnected _ _)

lemma recost {H : SimpleGraph V} {q : V → V → ℕ} (h : Trail G p x y S m n)
    (f : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → H.Adj a b ∧ q a b = 0) :
    Trail H q x y S 0 n := by
  induction h with
  | nil => exact .nil _
  | @cons a b c R i j e t ih =>
    obtain ⟨ab,z⟩ := f a (.inl rfl) b (.inr t.ends.1) e
    simpa only [z,zero_add] using (Trail.cons ab
      (ih (fun x hx y hy => f x (.inr hx) y (.inr hy))))

lemma first (h : Trail G p x y S m n) (hy : y ∈ T) :
    ∃ z U i j, z ∈ T ∧ U ⊆ S ∧ (∀ a ∈ U, a ∈ T → a = z) ∧ Trail G p x z U i j := by
  induction h with
  | nil => exact ⟨_,_,_,_,hy,Set.Subset.rfl,fun _ e _ => e,.nil _⟩
  | @cons a b c R i j e t ih =>
    by_cases ha : a ∈ T
    · exact ⟨_,_,_,_,ha,Set.singleton_subset_iff.mpr (.inl rfl),fun _ h _ => h,.nil _⟩
    obtain ⟨z,U,r,s,hz,u,f,g⟩ := ih hy
    refine ⟨_,_,_,_,hz,Set.insert_subset_insert u,?_,.cons e g⟩
    rintro x (rfl|hx) ht
    · contradiction
    exact f x hx ht
end Trail


structure Seg (G : SimpleGraph V) (p : V → V → ℕ) (L T : Set V) (f : V → ℕ) where
  x : V
  y : V
  s : Set V
  m : ℕ
  n : ℕ
  start : x ∈ T
  finish : y ∈ T
  diff : f x ≠ f y
  sub : s ⊆ L
  trail : Trail G p x y s m n

variable {f : V → ℕ}
namespace Seg
def Short (a : Seg G p L T f) : Prop :=
  ∀ b : Seg G p L T f, b.s ⊆ a.s → b.m ≤ a.m → a.n ≤ b.n

lemma shorten (a : Seg G p L T f) : ∃ b : Seg G p L T f, b.s ⊆ a.s ∧ b.m ≤ a.m ∧ Short b := by
  classical
  let P := fun n => ∃ b : Seg G p L T f, b.s ⊆ a.s ∧ b.m ≤ a.m ∧ b.n = n
  have ex : ∃ n, P n := ⟨_,a,Set.Subset.rfl,le_rfl,rfl⟩
  obtain ⟨b,sub,le,e⟩ := Nat.find_spec ex
  refine ⟨b,sub,le,?_⟩
  intro c sc mc
  rw [e]
  exact Nat.find_min' ex ⟨c,sc.trans sub,mc.trans le,rfl⟩

lemma clean {a : Seg G p L T f} (h : Short a) {z : V} (hz : z ∈ a.s) (zt : z ∈ T) :
    z = a.x ∨ z = a.y := by
  by_contra! bad
  obtain ⟨U,W,i,j,r,s,l,k,e,c,d⟩ := a.trail.splitAt hz
  have pos := l.pos (Ne.symm bad.1)
  have pos' := k.pos bad.2
  have u : U ⊆ a.s := by rw [← e]; exact Set.subset_union_left
  have w : W ⊆ a.s := by rw [← e]; exact Set.subset_union_right
  by_cases eq : f a.x = f z
  · have le : a.n ≤ s := h ⟨z,a.y,W,j,s,zt,a.finish,fun en => a.diff (eq.trans en),
      w.trans a.sub,k⟩ w (show j ≤ a.m by omega)
    omega
  have le : a.n ≤ r := h ⟨a.x,z,U,i,r,a.start,zt,eq,u.trans a.sub,l⟩ u
    (show i ≤ a.m by omega)
  omega
end Seg

def zero (_ _ : V) : ℕ := 0

lemma freeStart {a : Seg G zero L T f} (h : a.Short) (nonadj : ¬ G.Adj a.x a.y) :
    ∃ u ∈ a.s, u ∉ T ∧ ∀ z ∈ a.s, G.Adj a.x z → z = u := by
  obtain ⟨x,y,S,m,n,xt,yt,ne,sub,t⟩ := a
  have xy : x ≠ y := fun e => ne (congrArg f e)
  change ¬ G.Adj x y at nonadj
  cases t with
  | nil => contradiction
  | @cons _ u _ R i j edge tail =>
    have un : u ∉ T := by
      intro ut
      rcases Seg.clean h (z := u) (.inr tail.ends.1) ut with e|e
      · exact edge.ne e.symm
      · exact nonadj ((show u = y from e) ▸ edge)
    refine ⟨u,.inr tail.ends.1,un,?_⟩
    rintro z (rfl|hz) adj
    · exact (adj.ne rfl).elim
    by_contra zu
    obtain ⟨U,W,r,s,b,c,p,q,e,sz,len⟩ := tail.splitAt hz
    have pos := p.pos (Ne.symm zu)
    have su : insert x W ⊆ insert x R := Set.insert_subset_insert (by rw [← e]; exact Set.subset_union_right)
    have le : j+1 ≤ c+1 := h ⟨x,y,_,_,_,xt,yt,ne,su.trans sub,.cons adj q⟩ su
      (show zero x z + s ≤ zero x u + i by simp only [zero]; omega)
    omega

end W34

namespace W34
variable {V : Type} {G H : SimpleGraph V} {p : V → V → ℕ} {L T : Set V} {f : V → ℕ}

def Apart (Q : Fin 5 → Seg G p L T f) : Prop :=
  ∀ i j, i ≠ j → Disjoint (Q i).s (Q j).s

def Pack (G : SimpleGraph V) (L T : Set V) (f : V → ℕ) : Prop :=
  ∃ Q : Fin 5 → Seg G zero L T f, Apart Q

def Best (Q : Fin 5 → Seg G p L T f) : Prop :=
  Apart Q ∧ (∀ i, (Q i).Short) ∧ ∀ i (b : Seg G p L T f),
    (∀ j, j ≠ i → Disjoint b.s (Q j).s) → (Q i).m ≤ b.m

lemma changeWeight (a : Seg G p L T f) (q : V → V → ℕ)
    {D : Set V} {g : V → ℕ} (x : a.x ∈ D) (y : a.y ∈ D) (d : g a.x ≠ g a.y) :
    ∃ b : Seg G q L D g, b.s ⊆ a.s := by
  obtain ⟨U,m,n,sub,t⟩ := Trail.ofConn q a.trail.conn a.trail.ends.1 a.trail.ends.2
  exact ⟨⟨_,_,_,_,_,x,y,d,sub.trans a.sub,t⟩,sub⟩

lemma optimal (h : Pack G L T f) (p : V → V → ℕ) : ∃ Q : Fin 5 → Seg G p L T f, Best Q := by
  classical
  obtain ⟨F,d⟩ := h
  let ok := fun n => ∃ Q : Fin 5 → Seg G p L T f, Apart Q ∧ (∑ i, (Q i).m) = n
  have ex : ∃ n, ok n := by
    choose R r using fun i => changeWeight (F i) p (F i).start (F i).finish (F i).diff
    exact ⟨_,R,fun i j n => (d i j n).mono (r i) (r j),rfl⟩
  obtain ⟨R,dr,mr⟩ := Nat.find_spec ex
  choose Q sub cost sh using fun i => Seg.shorten (R i)
  have dq : Apart Q := fun i j n => (dr i j n).mono (sub i) (sub j)
  refine ⟨Q,dq,sh,?_⟩
  intro i b dis
  by_contra! lt
  let P := Function.update Q i b
  have dp : Apart P := by
    intro a c ac
    by_cases ai : a = i
    · subst a
      simpa [P,Ne.symm ac] using dis c (Ne.symm ac)
    by_cases ci : c = i
    · subst c
      simpa [P,ai] using (dis a ai).symm
    simpa [P,ai,ci] using dq a c ac
  have dec : ∑ j, (P j).m < ∑ j, (Q j).m := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases e : j = i
      · subst j; simpa [P] using lt.le
      simp [P,e]
    exact ⟨i,Finset.mem_univ _,by simpa [P] using lt⟩
  have lo := Nat.find_min' ex (show ok (∑ j, (P j).m) from ⟨P,dp,rfl⟩)
  exact dec.not_ge ((Finset.sum_le_sum (fun j _ => cost j)).trans (mr.le.trans lo))

def ends (P : Fin 5 → Seg G p L T f) (i : Fin 5) : Set V := {(P i).x,(P i).y}

lemma endsSub (P : Fin 5 → Seg G p L T f) (i : Fin 5) : ends P i ⊆ (P i).s :=
  Set.insert_subset (P i).trail.ends.1 (Set.singleton_subset_iff.mpr (P i).trail.ends.2)

lemma endsCard [Fintype V] (P : Fin 5 → Seg G p L T f) (d : Apart P) :
    (⋃ i, ends P i).ncard = 10 := by
  classical
  have dis : Set.PairwiseDisjoint (Set.univ : Set (Fin 5)) (ends P) := by
    intro i _ j _ ne
    exact (d i j ne).mono (endsSub P i) (endsSub P j)
  have sz : ∀ i, (ends P i).ncard = 2 := fun i => Set.ncard_pair
    (fun e => (P i).diff (congrArg f e))
  rw [Set.ncard_iUnion_of_finite (fun i => Set.toFinite _) (fun i j => dis (Set.mem_univ i) (Set.mem_univ j))]
  simp [finsum_eq_sum_of_fintype,sz]


def Law (T : Set V) (f : V → ℕ) (S : Set V) : Prop :=
  ∃ x ∈ S ∩ T, ∃ y ∈ S ∩ T, f x ≠ f y

lemma packSets (F : Fin 5 → Set V)
    (sub : ∀ i, F i ⊆ L) (conn : ∀ i, (G.induce (F i)).Connected)
    (dis : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (law : ∀ i, Law T f (F i)) :
    Pack G L T f := by
  have ex : ∀ i, ∃ b : Seg G zero L T f, b.s ⊆ F i := by
    intro i
    obtain ⟨x,⟨hx,xt⟩,y,⟨hy,yt⟩,ne⟩ := law i
    obtain ⟨U,m,n,s,t⟩ := Trail.ofConn zero (conn i) hx hy
    exact ⟨⟨_,_,_,_,_,xt,yt,ne,s.trans (sub i),t⟩,s⟩
  choose P h using ex
  exact ⟨P,fun i j n => (dis i j n).mono (h i) (h j)⟩

variable {u : V} {Q : Fin 5 → Seg G p L (insert u T) f}
lemma forced (d : Apart Q) (no : ¬ Pack G L T f) :
    u ∈ ⋃ i, ends Q i := by
  by_contra n
  apply no
  apply packSets (fun i => (Q i).s) (fun i => (Q i).sub) (fun i => (Q i).trail.conn) d
  intro i
  exact ⟨_,⟨(Q i).trail.ends.1,(Q i).start.resolve_left
    (fun e => n (Set.mem_iUnion.mpr ⟨i,.inl e.symm⟩))⟩,_,
    ⟨(Q i).trail.ends.2,(Q i).finish.resolve_left
    (fun e => n (Set.mem_iUnion.mpr ⟨i,.inr e.symm⟩))⟩,(Q i).diff⟩

lemma replaceOne (best : Best Q) (i : Fin 5) (hu : u ∈ (Q i).s)
    (S : Set V) (sub : S ⊆ L) (con : (G.induce S).Connected)
    (law : Law T f S) (d : ∀ j, j ≠ i → Disjoint S (Q j).s) : Pack G L T f := by
  classical
  let F := fun j => if j = i then S else (Q j).s
  apply packSets F
  · intro j
    unfold F
    split
    · exact sub
    · exact (Q j).sub
  · intro j
    by_cases e : j = i
    · exact (congrArg (fun X => (G.induce X).Connected) (show F j = S from if_pos e)).mpr con
    exact (congrArg (fun X => (G.induce X).Connected)
      (show F j = (Q j).s from if_neg e)).mpr (Q j).trail.conn
  · intro j k ne
    unfold F
    split_ifs with a b b
    · exact (ne (a.trans b.symm)).elim
    · exact d k b
    · exact (d j a).symm
    · exact best.1 j k ne
  intro j
  by_cases e : j = i
  · simpa only [F,if_pos e] using law
  have nu := Set.disjoint_left.mp (best.1 i j (Ne.symm e)) hu
  simp only [F,if_neg e]
  exact ⟨_,⟨(Q j).trail.ends.1,(Q j).start.resolve_left (fun a => nu ((congrArg (fun z => z ∈ (Q j).s) (show (Q j).x = u from a)).mp (Q j).trail.ends.1))⟩,
    _,⟨(Q j).trail.ends.2,(Q j).finish.resolve_left (fun a => nu ((congrArg (fun z => z ∈ (Q j).s) (show (Q j).y = u from a)).mp (Q j).trail.ends.2))⟩,
    (Q j).diff⟩

end W34

namespace W34
variable {V : Type} {G H : SimpleGraph V} {p : V → V → ℕ} {L T : Set V}
  {f g : V → ℕ} {u : V} {P : Fin 5 → Seg H zero L T g}

noncomputable def toll (P : Fin 5 → Seg H zero L T g) (x y : V) : ℕ := by
  classical
  exact if H.Adj x y ∧ ∃ i, x ∈ (P i).s ∧ y ∈ (P i).s then 0 else 1

lemma tollSym (P : Fin 5 → Seg H zero L T g) (x y : V) : toll P x y = toll P y x := by
  classical
  have e : (H.Adj x y ∧ ∃ i, x ∈ (P i).s ∧ y ∈ (P i).s) ↔
      (H.Adj y x ∧ ∃ i, y ∈ (P i).s ∧ x ∈ (P i).s) :=
    ⟨fun ⟨h,i,a,b⟩ => ⟨h.symm,i,b,a⟩,fun ⟨h,i,a,b⟩ => ⟨h.symm,i,b,a⟩⟩
  simp only [toll,e]

lemma within {i : Fin 5} {x y : V} {S : Set V} {n m : ℕ} (le : H ≤ G)
    (t : Trail H zero x y S n m) (sub : S ⊆ (P i).s) :
    Trail G (toll P) x y S 0 m := by
  apply t.recost
  intro a ha b hb adj
  exact ⟨le adj,if_pos ⟨adj,i,sub ha,sub hb⟩⟩

lemma stay {i : Fin 5} {x y : V} {S : Set V} {n m : ℕ}
    (dp : Apart P) (t : Trail G (toll P) x y S n m) (free : n = 0) (hx : x ∈ (P i).s) :
    S ⊆ (P i).s ∧ Trail H zero x y S 0 m := by
  induction t with
  | nil => exact ⟨Set.singleton_subset_iff.mpr hx,.nil _⟩
  | @cons a b c R j k e r ih =>
    have z : toll P a b = 0 := by omega
    unfold toll at z
    split at z
    · rename_i h
      obtain ⟨ab,d,ad,bd⟩ := h
      have eq : d = i := by
        by_contra n
        exact Set.disjoint_left.mp (dp d i n) ad hx
      subst d
      obtain ⟨sub,t⟩ := ih (by omega) bd
      exact ⟨Set.insert_subset hx sub,.cons ab t⟩
    contradiction

def Exceptional (P : Fin 5 → Seg H zero L T g) (f : V → ℕ) (u : V) : Prop :=
  ∀ i, f (P i).x = f (P i).y → f (P i).x = f u ∧ u ∈ (P i).s ∧
    ∀ z ∈ (P i).s, H.Adj (P i).x z → z = u

lemma passes {x y : V} {S : Set V} {n m : ℕ}
    (h : Trail H zero x y S n m) (ne : x ≠ y) (unique : ∀ z ∈ S, H.Adj x z → z = u) :
    u ∈ S := by
  cases h with
  | nil => contradiction
  | @cons a b c R i j e r =>
    have eq := unique b (.inr r.ends.1) e
    exact .inr (eq ▸ r.ends.1)

lemma mustPass {i : Fin 5} {x y : V} {S : Set V} {n m : ℕ}
    (sh : (P i).Short) (bad : Exceptional P f u)
    (h : Trail H zero x y S n m) (sub : S ⊆ (P i).s) (xt : x ∈ T) (yt : y ∈ T)
    (ne : x ≠ y) (eq : f x = f y) : f x = f u ∧ u ∈ S := by
  have diff : (P i).x ≠ (P i).y := fun e => (P i).diff (congrArg g e)
  rcases Seg.clean sh (sub h.ends.1) xt with rfl|rfl <;>
    rcases Seg.clean sh (sub h.ends.2) yt with rfl|rfl
  · contradiction
  · obtain ⟨e,_,b⟩ := bad i eq
    exact ⟨e,passes h ne (fun z hz => b z (sub hz))⟩
  · obtain ⟨e,_,b⟩ := bad i eq.symm
    exact ⟨eq.trans e,passes (h.rev (fun _ _ => rfl)) diff (fun z hz => b z (sub hz))⟩
  · contradiction


variable {Q : Fin 5 → Seg G (toll P) L (insert u T) f}

private lemma reroute {i j : Fin 5} {v w y z : V} {R Y Z : Set V} {r a b c d : ℕ}
    (le : H ≤ G) (dp : Apart P) (sh : (P i).Short) (bad : Exceptional P f u)
    (best : Best Q) (no : ¬ Pack G L T f)
    (vt : v ∈ T) (vq : v ∉ (Q j).s)
    (t : Trail H zero v w R 0 r) (rp : R ⊆ (P i).s)
    (free : ∀ k, k ≠ j → Disjoint R (Q k).s)
    (l : Trail G (toll P) w y Y a b) (h : Trail G (toll P) w z Z c d)
    (sy : Y ⊆ (Q j).s) (sz : Z ⊆ (Q j).s) (cost : a+c = (Q j).m)
    (yt : y ∈ insert u T) (zt : z ∈ insert u T) (yz : f y ≠ f z) (vy : f v ≠ f y) :
    z ∈ T ∧ z ∈ (P i).s ∧ f v ≠ f z := by
  have sub : R ∪ Y ⊆ L := Set.union_subset (rp.trans (P i).sub) (sy.trans (Q j).sub)
  have tmp := (within le t rp).append l
  have dis : ∀ k, k ≠ j → Disjoint (R ∪ Y) (Q k).s := fun k kj =>
    (free k kj).union_left ((best.1 j k (Ne.symm kj)).mono_left sy)
  have cheap : (Q j).m ≤ 0 + a :=
    best.2.2 j ⟨_,_,_,_,_,.inr vt,yt,vy,sub,tmp⟩ dis
  have other : y ∈ T → u ∉ (Q j).s := by
    intro ht uin
    exact no (replaceOne best j uin _ sub tmp.conn
      ⟨v,⟨tmp.ends.1,vt⟩,y,⟨tmp.ends.2,ht⟩,vy⟩ dis)
  have zn : z ≠ u := by
    rintro rfl
    exact other (yt.resolve_left (fun e => yz (congrArg f e))) (sz h.ends.2)
  have old := zt.resolve_left zn
  obtain ⟨part,g⟩ := stay dp h (by omega) (rp t.ends.2)
  refine ⟨old,part h.ends.2,?_⟩
  intro same
  have vz : v ≠ z := by rintro rfl; exact vq (sz h.ends.2)
  obtain ⟨e,hu⟩ := mustPass sh bad (t.append g) (Set.union_subset rp part) vt old vz same
  have out := other (yt.resolve_left (fun eq => vy (e.trans (congrArg f eq).symm)))
  have forcedU := forced best.1 no
  obtain ⟨k,uk⟩ := Set.mem_iUnion.mp forcedU
  have kj : k ≠ j := by rintro rfl; exact out (endsSub Q _ uk)
  rcases hu with uR|uZ
  · exact Set.disjoint_left.mp (free k kj) uR (endsSub Q _ uk)
  exact out (sz uZ)


private lemma conflict {i j : Fin 5} {v w : V} {R : Set V} {r : ℕ}
    (le : H ≤ G) (dp : Apart P) (sh : (P i).Short) (bad : Exceptional P f u)
    (best : Best Q) (no : ¬ Pack G L T f)
    (vt : v ∈ T) (vq : v ∉ (Q j).s) (wq : w ∈ (Q j).s)
    (t : Trail H zero v w R 0 r) (rp : R ⊆ (P i).s)
    (free : ∀ k, k ≠ j → Disjoint R (Q k).s) : False := by
  obtain ⟨Y,Z,a,b,c,d,l,h,e,cost,_⟩ := (Q j).trail.splitAt wq
  have sy : Y ⊆ (Q j).s := by rw [← e]; exact Set.subset_union_left
  have sz : Z ⊆ (Q j).s := by rw [← e]; exact Set.subset_union_right
  have left := reroute le dp sh bad best no vt vq t rp free (l.rev (tollSym P)) h sy sz
    cost (Q j).start (Q j).finish (Q j).diff
  have right := reroute le dp sh bad best no vt vq t rp free h (l.rev (tollSym P)) sz sy
    ((add_comm _ _).trans cost) (Q j).finish (Q j).start (Q j).diff.symm
  have vx : f v ≠ f (Q j).x := by
    intro eq
    exact (right (fun e => (Q j).diff (eq.symm.trans e))).2.2 eq
  obtain ⟨yt,yp,vy⟩ := left vx
  obtain ⟨xt,xp,_⟩ := right vy
  have a1 := Seg.clean sh (rp t.ends.1) vt
  have a2 := Seg.clean sh xp xt
  have a3 := Seg.clean sh yp yt
  have xn : v ≠ (Q j).x := fun e => vx (congrArg f e)
  have yn : v ≠ (Q j).y := fun e => vy (congrArg f e)
  have n : (Q j).x ≠ (Q j).y := fun e => (Q j).diff (congrArg f e)
  grind



/-- An exchange along the first contact with an optimal packing.
This is the rerouting argument of Schrijver, with a zero-one edge cost. -/
theorem exchange [Fintype V] (le : H ≤ G) (dp : Apart P) (sh : ∀ i, (P i).Short)
    (bad : Exceptional P f u) (un : u ∉ T) (big : Pack G L (insert u T) f) :
    Pack G L T f := by
  classical
  by_contra no
  obtain ⟨Q,best⟩ := optimal big (toll P)
  have ue := forced best.1 no
  have diff : ¬ (⋃ i, ends P i) ⊆ ⋃ i, ends Q i := by
    intro sub
    have eq := Set.eq_of_subset_of_ncard_le sub
      ((endsCard Q best.1).trans_le (endsCard P dp).ge)
    rw [← eq] at ue
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ue
    exact un ((Set.insert_subset (P i).start (Set.singleton_subset_iff.mpr
      (P i).finish) : ends P i ⊆ T) hi)
  obtain ⟨v,vp,vq⟩ := Set.not_subset.mp diff
  obtain ⟨i,vi⟩ := Set.mem_iUnion.mp vp
  have vt : v ∈ T := (Set.insert_subset (P i).start (Set.singleton_subset_iff.mpr
    (P i).finish) : ends P i ⊆ T) vi
  let D := ⋃ j, (Q j).s
  have out : v ∉ D := by
    intro h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact vq (Set.mem_iUnion.mpr ⟨j,Seg.clean (best.2.1 j) hj (.inr vt)⟩)
  have hit : ((P i).s ∩ D).Nonempty := by
    by_contra n
    obtain ⟨k,uk⟩ := Set.mem_iUnion.mp ue
    have ui := endsSub Q k uk
    have ne : f (P i).x ≠ f (P i).y :=
      fun e => n ⟨u,(bad i e).2.1,Set.mem_iUnion.mpr ⟨k,ui⟩⟩
    have pr := (P i).trail.recost (H := G) (q := zero)
      (fun _ _ _ _ e => ⟨le e,rfl⟩)
    apply no
    apply replaceOne best k ui _ (P i).sub pr.conn
      ⟨_,⟨(P i).trail.ends.1,(P i).start⟩,_,⟨(P i).trail.ends.2,(P i).finish⟩,ne⟩
    exact fun j _ => Set.disjoint_left.mpr fun x hx hy => n ⟨x,hx,Set.mem_iUnion.mpr ⟨j,hy⟩⟩
  obtain ⟨z,zi,zd⟩ := hit
  obtain ⟨U,a,b,sub,t⟩ := Trail.ofConn zero (P i).trail.conn (endsSub P i vi) zi
  obtain ⟨w,R,c,d,wd,rsub,first,trail⟩ := t.first zd
  obtain ⟨j,wj⟩ := Set.mem_iUnion.mp wd
  have free := trail.recost (H := H) (q := zero) (fun _ _ _ _ e => ⟨e,rfl⟩)
  apply conflict le dp (sh i) bad best no vt (fun h => out (Set.mem_iUnion.mpr ⟨j,h⟩))
    wj free (rsub.trans sub)
  intro k kj
  rw [Set.disjoint_left]
  intro x hx xk
  have e := first x hx (Set.mem_iUnion.mpr ⟨k,xk⟩)
  subst x
  exact Set.disjoint_left.mp (best.1 k j kj) xk wj

end W34

namespace W34
open W33 OMA.S_arxiv_2208_07335
variable {V : Type} [Fintype V] {G : SimpleGraph V} {L A B C : Set V}

noncomputable def group (A B : Set V) (x : V) : ℕ := by
  classical
  exact if x ∈ A then 0 else if x ∈ B then 1 else 2

noncomputable def two (S : Set V) (x : V) : ℕ := by
  classical
  exact if x ∈ S then 0 else 1

private lemma routesToSeg {H : SimpleGraph V} {S T U : Set V}
    (card : S.ncard = 5) (st : S ⊆ T) (ut : U ⊆ T) (su : Disjoint S U)
    (r : Routes H L S U) :
    ∃ P : Fin 5 → Seg H zero L T (two S), Apart P ∧ ∀ i, (P i).Short := by
  classical
  obtain ⟨F,h,d⟩ := r
  let e : Fin 5 ≃ S := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact card)).symm
  have pick : ∀ i, ∃ a : Seg H zero L T (two S), a.s ⊆ F (e i) ∧ a.Short := by
    intro i
    obtain ⟨hx,sl,conn,y,uy,hy⟩ := h _ (e i).property
    obtain ⟨R,m,n,sub,t⟩ := Trail.ofConn zero conn hx hy
    have ne : two S (e i) ≠ two S y := by
      simp [two,(e i).property,Set.disjoint_right.mp su uy]
    obtain ⟨b,s,_,sh⟩ := Seg.shorten (show Seg H zero L T (two S) from
      ⟨_,_,_,_,_,st (e i).property,ut uy,ne,sub.trans sl,t⟩)
    exact ⟨b,s.trans sub,sh⟩
  choose P sub sh using pick
  exact ⟨P,fun i j n => (d _ (e i).property _ (e j).property
    (fun h => n (e.injective (Subtype.ext h)))).mono (sub i) (sub j),sh⟩

omit [Fintype V] in
private lemma lone {c : V} (hc : c ∈ C) (ac : Disjoint A C) (bc : Disjoint B C)
    {x y : V} (xt : x ∈ A ∪ B ∪ C) (yt : y ∈ A ∪ B ∪ C)
    (diff : two (insert c A) x ≠ two (insert c A) y) (eq : group A B x = group A B y) :
    x ∈ C ∧ y ∈ C ∧ (x = c ∨ y = c) := by
  classical
  have ca := Set.disjoint_right.mp ac hc
  have cb := Set.disjoint_right.mp bc hc
  simp only [two,group,Set.mem_insert_iff] at diff eq
  grind

private lemma growBarrier {D : Set V} (cd : C ⊆ D) (h : Barrier G L A B D) :
    Barrier G L A B C := by
  obtain ⟨S,p,sl,cost,no⟩ := h
  refine ⟨S,p,sl,le_trans (Nat.add_le_add_left ?_ _) cost,?_⟩
  · apply Finset.sum_le_sum
    intro i _
    apply Nat.div_le_div_right
    refine Set.ncard_le_ncard ?_
    rintro x ⟨e,u,t⟩
    exact ⟨e,u,t.imp_left (fun a => a.imp_right (fun b => cd b))⟩
  intro x hx y hy r h
  apply no x hx y hy r
  rcases h with h|h|h
  · exact .inl h
  · exact .inr (.inl ⟨h.1,cd h.2⟩)
  exact .inr (.inr ⟨h.1,cd h.2⟩)

omit [Fintype V] in
private lemma growStrict {D : Set V} (cd : C ⊆ D) (h : StrictSide G L A B C) :
    StrictSide G L A B D := by
  rintro X Y ⟨e,a,b,s⟩
  exact h X Y ⟨e,a,fun _ z => b (z.imp_right (fun w => cd w)),s⟩

/-- Enlarge the third group along the exceptional route. -/
theorem threePack {C : Set V} (al : A ⊆ L) (bl : B ⊆ L) (cl : C ⊆ L)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ca : A.ncard = 4) (cb : B.ncard = 4)
    (sa : StrictSide G L A B C) (sb : StrictSide G L B A C)
    (no : ¬ Barrier G L A B C) :
    Pack G L (A ∪ B ∪ C) (group A B) := by
  classical
  obtain ⟨c,hc,r⟩ := splitSource al bl cl ab ac bc ca cb sa sb no
  have sz : (insert c A).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem (Set.disjoint_right.mp ac hc),ca]
  have sep : Disjoint (insert c A) (B ∪ (C \ {c})) := by
    rw [Set.disjoint_left]
    rintro x (rfl|xa) (xb|xc)
    · exact Set.disjoint_left.mp bc xb hc
    · exact xc.2 rfl
    · exact Set.disjoint_left.mp ab xa xb
    · exact Set.disjoint_left.mp ac xa xc.1
  obtain ⟨P,d,sh⟩ := routesToSeg (T := A ∪ B ∪ C) sz (by grind) (by grind) sep r
  have le : trim G C ≤ G := fun _ _ e => e.1
  by_cases good : ∀ i, group A B (P i).x ≠ group A B (P i).y
  · refine packSets (fun i => (P i).s) (fun i => (P i).sub) (fun i => ?_) d ?_
    · exact ((P i).trail.recost (H := G) (q := zero) (fun _ _ _ _ h => ⟨le h,rfl⟩)).conn
    exact fun i => ⟨_,⟨(P i).trail.ends.1,(P i).start⟩,_,
      ⟨(P i).trail.ends.2,(P i).finish⟩,good i⟩
  push Not at good
  obtain ⟨i,eq⟩ := good
  have bad := fun j => lone hc ac bc (P j).start (P j).finish (P j).diff
  have has : ∀ j, group A B (P j).x = group A B (P j).y → c ∈ (P j).s := by
    intro j e
    rcases (bad j e).2.2 with h|h
    · exact (congrArg (fun x => x ∈ (P j).s) h).mp (P j).trail.ends.1
    · exact (congrArg (fun x => x ∈ (P j).s) h).mp (P j).trail.ends.2
  obtain ⟨xc,yc,_⟩ := bad i eq
  obtain ⟨u,ui,un,uniq⟩ := freeStart (sh i) (fun h => h.2 ⟨xc,yc⟩)
  have ua : u ∉ A := fun h => un (.inl (.inl h))
  have ub : u ∉ B := fun h => un (.inl (.inr h))
  have uc : u ∉ C := fun h => un (.inr h)
  have exc : Exceptional P (group A B) u := by
    intro j e
    have ji : j = i := by
      by_contra n
      exact Set.disjoint_left.mp (d j i n) (has j e) (has i eq)
    subst j
    exact ⟨by simp [group,ua,ub,Set.disjoint_right.mp ac xc,Set.disjoint_right.mp bc xc],ui,uniq⟩
  have ul := (P i).sub ui
  have sub : C ⊆ insert u C := Set.subset_insert _ _
  have dec := Set.ncard_lt_ncard (show L \ insert u C ⊂ L \ C from
    ⟨by grind,fun h => (h ⟨ul,uc⟩).2 (.inl rfl)⟩)
  apply exchange le d sh exc un
  rw [show insert u (A ∪ B ∪ C) = A ∪ B ∪ insert u C by grind]
  exact threePack al bl (Set.insert_subset ul cl) ab
    (by rw [Set.disjoint_left] at ac ⊢; grind) (by rw [Set.disjoint_left] at bc ⊢; grind)
    ca cb (growStrict sub sa) (growStrict sub sb) (fun h => no (growBarrier sub h))
termination_by (L \ C).ncard
decreasing_by assumption

end W34

namespace W34
open W33 OMA.S_arxiv_2208_07335
variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
private lemma hit {L A B C : Set V} (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (a : Seg G zero L (A ∪ B ∪ C) (group A B)) : hitsTwo A B C a.s := by
  have dx := a.trail.ends.1
  have dy := a.trail.ends.2
  have ne := a.diff
  rcases a.start with (xa|xb)|xc <;> rcases a.finish with (ya|yb)|yc
  · simp [group,xa,ya] at ne
  · exact .inl ⟨⟨_,dx,xa⟩,⟨_,dy,yb⟩⟩
  · exact .inr (.inl ⟨⟨_,dx,xa⟩,⟨_,dy,yc⟩⟩)
  · exact .inl ⟨⟨_,dy,ya⟩,⟨_,dx,xb⟩⟩
  · simp [group,xb,yb,Set.disjoint_right.mp ab xb,Set.disjoint_right.mp ab yb] at ne
  · exact .inr (.inr ⟨⟨_,dx,xb⟩,⟨_,dy,yc⟩⟩)
  · exact .inr (.inl ⟨⟨_,dy,ya⟩,⟨_,dx,xc⟩⟩)
  · exact .inr (.inr ⟨⟨_,dy,yb⟩,⟨_,dx,xc⟩⟩)
  · simp [group,Set.disjoint_right.mp ac xc,Set.disjoint_right.mp ac yc,
      Set.disjoint_right.mp bc xc,Set.disjoint_right.mp bc yc] at ne

omit [Fintype V] in
private lemma safeOfSix {L T D S E : Set V} {k : ℕ} (six : Robust G 6)
    (ext : ∀ x ∈ L, (x ∈ T → x ∈ D) → ∀ y ∉ L, G.Adj x y → y ∈ E)
    (dis : Disjoint L E) (size : k + E.ncard ≤ 6) :
    Safe G (L \ S) T D S.ncard k := by
  intro R X ru pureD ne out bd
  obtain ⟨z,⟨zl,zs⟩,nz⟩ := out
  have cut : 6 ≤ ((S ∪ X) ∪ E).ncard := by
    apply six R _ ne
    · refine ⟨z,?_⟩
      rintro (r|((s|x)|e))
      · exact nz (.inl r)
      · exact zs s
      · exact nz (.inr x)
      · exact Set.disjoint_left.mp dis zl e
    intro x hx y adj
    by_cases yl : y ∈ L
    · by_cases ys : y ∈ S
      · exact .inr (.inl (.inl ys))
      rcases bd x hx y ⟨yl,ys⟩ adj with yr | yx
      · exact .inl yr
      · exact .inr (.inl (.inr yx))
    exact .inr (.inr (ext x (ru hx).1 (fun xt => pureD ⟨hx,xt⟩) y yl adj))
  have := Set.ncard_union_le (S ∪ X) E
  have := Set.ncard_union_le S X
  omega

/-- Only six-connectivity is needed. An exclusive group needs one extra
separator vertex in the full graph. The common group needs both. -/
theorem fiveLinks : FiveLinks := by
  intro W _ H crit mindeg u v uv ha ca _ cb _ cc
  let A := side H u v
  let B := side H v u
  let C := H.neighborSet u ∩ H.neighborSet v
  let L := ({u,v} : Set W)ᶜ
  let T := A ∪ B ∪ C
  have a : A ⊆ L := fun x h e => (show x = u ∨ x = v from e).elim (SimpleGraph.Adj.ne h.1).symm
    (fun xv => h.2 (.inl xv))
  have b : B ⊆ L := fun x h e => (show x = u ∨ x = v from e).elim (fun xu => h.2 (.inl xu))
    (SimpleGraph.Adj.ne h.1).symm
  have c : C ⊆ L := fun x h e => (show x = u ∨ x = v from e).elim (SimpleGraph.Adj.ne h.1).symm (SimpleGraph.Adj.ne h.2).symm
  have ab : Disjoint A B := Set.disjoint_left.mpr fun _ x y => x.2 (.inr y.1)
  have ac : Disjoint A C := Set.disjoint_left.mpr fun _ x y => x.2 (.inr y.2)
  have bc : Disjoint B C := Set.disjoint_left.mpr fun _ x y => x.2 (.inr y.1)
  have two := Set.ncard_pair uv.ne
  have deg : ∀ x ∈ L, 6 ≤ (H.neighborSet x ∩ L).ncard := by
    intro x _
    have bd : H.neighborSet x ⊆ (H.neighborSet x ∩ L) ∪ {u,v} := by
      intro y hy
      by_cases e : y ∈ ({u,v} : Set W)
      · exact .inr e
      · exact .inl ⟨hy,e⟩
    have := (mindeg x).trans ((Set.ncard_le_ncard bd).trans (Set.ncard_union_le _ _))
    omega
  have clique : H.IsClique (insert u A) := ha.insert (fun _ hx _ => hx.1)
  have size : (insert u A).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem (fun h => a h (.inl rfl))]
    exact congrArg (· + 1) ca
  have six := cliqueConnectivity crit mindeg clique size
  have ou : ∀ x ∈ L, H.Adj u x → x ∈ T := by
    intro x xl hx
    by_cases h : H.Adj v x
    · exact .inr ⟨hx,h⟩
    exact .inl (.inl ⟨hx,fun e => (show x = v ∨ H.Adj v x from e).elim (fun i => xl (.inr i)) h⟩)
  have ov : ∀ x ∈ L, H.Adj v x → x ∈ T := by
    intro x xl hx
    by_cases h : H.Adj u x
    · exact .inr ⟨h,hx⟩
    exact .inl (.inr ⟨hx,fun e => (show x = u ∨ H.Adj u x from e).elim (fun i => xl (.inl i)) h⟩)
  have safe : ∀ S : Set W, S ⊆ L →
      Safe H (L \ S) T A S.ncard 5 ∧ Safe H (L \ S) T B S.ncard 5 ∧
      Safe H (L \ S) T C S.ncard 4 := by
    intro S _
    refine ⟨safeOfSix (E := {u}) six ?_ ?_ (by simp),
      safeOfSix (E := {v}) six ?_ ?_ (by simp),
      safeOfSix (E := {u,v}) six ?_ ?_ (by rw [two])⟩
    · intro x xl pureD y yl adj
      rcases (show y = u ∨ y = v from not_not.mp yl) with rfl | yv
      · rfl
      change y = v at yv
      subst y
      exact ((pureD (ov x xl adj.symm)).2 (.inr adj.symm)).elim
    · exact Set.disjoint_singleton_right.mpr (fun h => h (.inl rfl))
    · intro x xl pureD y yl adj
      rcases (show y = u ∨ y = v from not_not.mp yl) with rfl | yv
      · exact ((pureD (ou x xl adj.symm)).2 (.inr adj.symm)).elim
      exact yv
    · exact Set.disjoint_singleton_right.mpr (fun h => h (.inr rfl))
    · exact fun _ _ _ _ yl _ => not_not.mp yl
    · exact disjoint_compl_left
  have no := noBarrier safe deg a b c ab ac bc ca cb cc
  obtain ⟨sa,sb,_⟩ := safe ∅ (Set.empty_subset _)
  simp only [Set.sdiff_empty,Set.ncard_empty] at sa sb
  unfold T at sb
  rw [Set.union_comm A B] at sb
  have ra : StrictSide H L A B C := strictOfSafe sa ca (by
    rw [Set.ncard_union_eq bc,show B.ncard = 4 from cb,show C.ncard = 3 from cc]; decide)
  have rb : StrictSide H L B A C := strictOfSafe sb cb (by
    rw [Set.ncard_union_eq ac,show A.ncard = 4 from ca,show C.ncard = 3 from cc]; decide)
  obtain ⟨P,d⟩ := threePack a b c ab ac bc ca cb ra rb no
  exact ⟨fun i => (P i).s,fun i => (P i).trail.conn,d,
    fun i => ⟨fun h => (P i).sub h (.inl rfl),fun h => (P i).sub h (.inr rfl)⟩,
    fun i => hit ab ac bc (P i)⟩

end W34

theorem OMA.solution : OMA.R_arxiv_2208_07335_R1.H1 :=
  W33.reduceH1 W34.fiveLinks
