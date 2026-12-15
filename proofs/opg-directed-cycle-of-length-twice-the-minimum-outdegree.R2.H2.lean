import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2
import Mathlib

-- Credit: @longvvy
/-!
# A directed path with twice the minimum outdegree

This proof follows the mathematical argument in Jake Brukhman,
*An elementary proof of Thomassé's directed path conjecture*, version 3,
https://github.com/jbrukh/thomasse-path-conjecture/blob/version-3/main.tex
(arXiv:2612.09406). We use a minimal subrelation to freeze the arcs at
vertices which cannot be ends. This permits an endpoint count without
constructing the graph of switches.

The argument below first treats an arbitrary strongly connected oriented
relation with a lower bound on its outdegrees. To handle a general graph,
we restrict to a smallest reachable set. It is closed under every outgoing
arc, so the degree bound is unchanged. No upper bound on any individual
outdegree is needed.
-/
open Finset
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
namespace TerminalRoutes
open scoped Classical
variable {V : Type} {r q : V → V → Prop} {x y z h s u v : V} {S T U W : Finset V} {a b d : ℕ}

/-- A path with two named ends and a specified set of vertices. -/
inductive Chain (r : V → V → Prop) : V → V → Finset V → Prop
  | one (x : V) : Chain r x x {x}
  | add {x y h : V} {T : Finset V} : r x y → x ∉ T → Chain r y h T → Chain r x h (insert x T)

def Incl (r q : V → V → Prop) := ∀ ⦃x y⦄, r x y → q x y

lemma Chain.fst (p : Chain r s h S) : s ∈ S := by cases p <;> simp
lemma Chain.lst (p : Chain r s h S) : h ∈ S := by
  induction p with
  | one => simp
  | add _ _ _ ih => exact mem_insert_of_mem ih

lemma Chain.pos (p : Chain r s h S) : 0 < S.card := card_pos.mpr ⟨_, p.fst⟩

lemma Chain.map (p : Chain r s h S) (le : ∀ x ∈ S, x ≠ h → ∀ y ∈ S, r x y → q x y) :
    Chain q s h S := by
  induction p with
  | one => exact .one _
  | @add x y h T xy nx p ih =>
    apply Chain.add (le x (by simp) (by rintro rfl; exact nx p.lst)
      y (mem_insert_of_mem p.fst) xy) nx
    exact ih fun _ hx ne _ hy => le _ (mem_insert_of_mem hx) ne _ (mem_insert_of_mem hy)

lemma Chain.mono (p : Chain r s h S) (le : Incl r q) : Chain q s h S :=
  p.map fun _ _ _ _ _ e => le e

lemma Chain.cat (p : Chain r s h S) (e : r h x) (t : Chain r x y T)
    (dj : Disjoint S T) : Chain r s y (S ∪ T) := by
  induction p with
  | one z =>
    rw [singleton_union]
    exact .add e (disjoint_left.mp dj (by simp)) t
  | add ij hi p ih =>
    rw [insert_union]
    rw [disjoint_insert_left] at dj
    exact .add ij (by simp [hi, dj.1]) (ih e dj.2)

lemma Chain.split (p : Chain r s h S) (hy : y ∈ S) (ne : y ≠ s) :
    ∃ x A B, Chain r s x A ∧ r x y ∧ Chain r y h B ∧ Disjoint A B ∧ S = A ∪ B := by
  induction p with
  | one => simp_all
  | @add i j h T ij ni p ih =>
    have yt := (mem_insert.mp hy).resolve_left ne
    by_cases eq : y = j
    · subst j
      exact ⟨i, {i}, T, .one _, ij, p, by simpa, by simp⟩
    obtain ⟨x, A, B, l, e, t, dj, rfl⟩ := ih yt eq
    simp only [mem_union, not_or] at ni
    exact ⟨x, insert i A, B, .add ij ni.1 l, e, t, by simp [ni.2, dj], by simp⟩

lemma Chain.suffix (p : Chain r s h S) (hy : y ∈ S) :
    ∃ B ⊆ S, Chain r y h B := by
  by_cases he : y = s
  · exact ⟨S, Subset.rfl, he.symm ▸ p⟩
  obtain ⟨x,A,B,_,_,t,_,rfl⟩ := p.split hy he
  exact ⟨_,subset_union_right,t⟩

lemma Chain.after (p : Chain r s h S) (hx : x ∈ S) (ne : x ≠ h) :
    ∃ y ∈ S, r x y := by
  induction p with
  | one => simp_all
  | @add i j h T ij ni p ih =>
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨j,mem_insert_of_mem p.fst,ij⟩
    obtain ⟨y,hy,e⟩ := ih hx ne
    exact ⟨y,mem_insert_of_mem hy,e⟩

lemma Chain.trim (p : Chain r s h S) {k : ℕ} (hk : 0 < k) (ks : k < S.card) :
    ∃ x y A B, Chain r s x A ∧ r x y ∧ Chain r y h B ∧ Disjoint A B ∧ S = A ∪ B ∧ B.card = k := by
  induction p with
  | one => simp at ks; omega
  | @add i j h T ij ni p ih =>
    rw [card_insert_of_notMem ni] at ks
    by_cases he : T.card = k
    · exact ⟨i,j,{i},T,.one _,ij,p,by simpa,by simp,he⟩
    obtain ⟨x,y,A,B,l,e,t,dj,rfl,hb⟩ := ih (by omega)
    simp only [mem_union,not_or] at ni
    exact ⟨x,y,insert i A,B,.add ij ni.1 l,e,t,by simp [ni.2,dj],by simp,hb⟩

lemma Chain.realize (p : Chain r s h S) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = S ∧ l.head? = some s ∧ l.IsChain r := by
  induction p with
  | one i => exact ⟨[i], by simp⟩
  | @add i j h T ij ni p ih =>
    obtain ⟨l,nl,rfl,head,hl⟩ := ih
    cases l with
    | nil => simp at head
    | cons z l =>
      simp only [List.head?_cons, Option.some.injEq] at head
      subst z
      exact ⟨_, List.nodup_cons.mpr ⟨by simpa using ni,nl⟩, List.toFinset_cons, rfl,
        List.isChain_cons_cons.mpr ⟨ij,hl⟩⟩

lemma Chain.long {G : Digraph V} (p : Chain G.Adj s h S) (hs : d < S.card) :
    HasDirectedPathOfLength G d := by
  obtain ⟨l,nl,rfl,_,hl⟩ := p.realize
  rw [List.toFinset_card_of_nodup nl] at hs
  refine ⟨fun i => l.get ⟨i.val, by omega⟩, ?_, fun i => ?_⟩
  · intro i j he
    have eq := List.nodup_iff_injective_get.mp nl he
    exact Fin.ext (congrArg (fun i : Fin l.length => i.val) eq)
  · exact (List.isChain_iff_getElem.mp hl) i.val (by omega)

section

/-- Each point of the first set sends an arc. Distinct sources have distinct images. -/
structure Wires (r : V → V → Prop) (S T : Finset V) : Prop where
  src : ∀ ⦃i j⦄, r i j → i ∈ S
  dst : ∀ ⦃i j⦄, r i j → j ∈ T
  full : ∀ i ∈ S, ∃ j, r i j
  uniq : ∀ ⦃i j k l⦄, r i j → r k l → (i = k ↔ j = l)

def joinR (r q : V → V → Prop) (i j : V) := r i j ∨ q i j
def atom (x y i j : V) := i = x ∧ j = y

lemma atom_wire (x y : V) : Wires (atom x y) {x} {y} := by
  constructor <;> simp [atom]
  grind

lemma Wires.merge (p : Wires r S T) (t : Wires q U W)
    (hs : Disjoint S U) (ht : Disjoint T W) :
    Wires (joinR r q) (S ∪ U) (T ∪ W) := by
  constructor
  · rintro i j (e|e)
    · exact mem_union_left _ (p.src e)
    · exact mem_union_right _ (t.src e)
  · rintro i j (e|e)
    · exact mem_union_left _ (p.dst e)
    · exact mem_union_right _ (t.dst e)
  · intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨j,e⟩ := p.full i h
      exact ⟨j,.inl e⟩
    · obtain ⟨j,e⟩ := t.full i h
      exact ⟨j,.inr e⟩
  · rintro i j k l (e|e) (f|f)
    · exact p.uniq e f
    · exact iff_of_false (disjoint_left.mp hs (p.src e) ∘ fun eq => eq.symm ▸ t.src f)
        (disjoint_left.mp ht (p.dst e) ∘ fun eq => eq.symm ▸ t.dst f)
    · exact iff_of_false (fun eq => disjoint_left.mp hs (p.src f) (eq ▸ t.src e))
        (fun eq => disjoint_left.mp ht (p.dst f) (eq ▸ t.dst e))
    · exact t.uniq e f

lemma Chain.wire (p : Chain r s h S) :
    ∃ q, Incl q r ∧ Chain q s h S ∧ Wires q (S.erase h) (S.erase s) := by
  induction p with
  | one z =>
    refine ⟨fun _ _ => False, fun _ _ e => e.elim, .one _, ?_⟩
    constructor <;> simp
  | @add i j h T e ni p ih =>
    obtain ⟨q,le,c,m⟩ := ih
    refine ⟨joinR (atom i j) q, ?_, .add (.inl ⟨rfl,rfl⟩) ni
      (c.mono fun _ _ a => .inr a), ?_⟩
    · rintro x y (⟨rfl,rfl⟩|a)
      · exact e
      · exact le a
    have ne : i ≠ h := fun eq => ni (eq ▸ p.lst)
    have g := (atom_wire i j).merge m (by simp [ni]) (by simp)
    rw [singleton_union, singleton_union, insert_erase p.fst] at g
    rw [erase_insert_of_ne ne, erase_insert ni]
    exact g

/-- Pairwise disjoint circuits, all with more than a vertices. -/
inductive Rings (r : V → V → Prop) (a : ℕ) : Finset V → Prop
  | nil : Rings r a ∅
  | add {s h : V} {S T : Finset V} : Chain r s h S → r h s → a < S.card →
      Disjoint S T → Rings r a T → Rings r a (S ∪ T)

lemma Rings.mono (c : Rings r a U) (le : Incl r q) : Rings q a U := by
  induction c with
  | nil => exact .nil
  | add p e k dj _ ih => exact .add (p.mono le) (le e) k dj ih

lemma Rings.lower (c : Rings r a U) (le : b ≤ a) : Rings r b U := by
  induction c with
  | nil => exact .nil
  | add p e k dj _ ih => exact .add p e (le.trans_lt k) dj ih

lemma Rings.merge (c : Rings r a S) (t : Rings r a T) (dj : Disjoint S T) :
    Rings r a (S ∪ T) := by
  induction c with
  | nil => simpa
  | add p e k ab _ ih =>
    rw [disjoint_union_left] at dj
    rw [union_assoc]
    exact .add p e k (disjoint_union_right.mpr ⟨ab,dj.1⟩) (ih dj.2)

lemma Rings.wire (c : Rings r a U) : ∃ q, Incl q r ∧ Rings q a U ∧ Wires q U U := by
  induction c with
  | nil =>
    refine ⟨fun _ _ => False, fun _ _ e => e.elim, .nil, ?_⟩
    constructor <;> simp
  | @add s h S T p e k dj _ ih =>
    obtain ⟨q,le,c,m⟩ := p.wire
    obtain ⟨t,lt,rings,n⟩ := ih
    have g := (atom_wire h s).merge m (by simp) (by simp)
    rw [singleton_union, singleton_union, insert_erase p.lst, insert_erase p.fst] at g
    refine ⟨_, ?_, ?_, g.merge n dj dj⟩
    · rintro i j ((⟨rfl,rfl⟩|a)|a)
      · exact e
      · exact le a
      · exact lt a
    · exact .add (c.mono fun _ _ u => .inl (.inr u)) (.inl (.inl ⟨rfl,rfl⟩)) k dj
        (rings.mono fun _ _ u => .inr u)

lemma Chain.rotate (p : Chain r s h S) (e : r h s) (hy : y ∈ S) :
    ∃ x, Chain r y x S ∧ r x y := by
  by_cases he : y = s
  · subst y
    exact ⟨_,p,e⟩
  obtain ⟨x,A,B,l,f,t,dj,rfl⟩ := p.split hy he
  exact ⟨x, union_comm B A ▸ t.cat e l dj.symm, f⟩

lemma Rings.cut (c : Rings r a U) (hy : y ∈ U) :
    ∃ x A B, Chain r y x A ∧ r x y ∧ a < A.card ∧ Rings r a B ∧
      Disjoint A B ∧ U = A ∪ B := by
  induction c with
  | nil => simp at hy
  | @add s h S T p e k dj t ih =>
    rcases mem_union.mp hy with ys | yt
    · obtain ⟨x,g,f⟩ := p.rotate e ys
      exact ⟨x,S,T,g,f,k,t,dj,rfl⟩
    obtain ⟨x,A,B,l,f,m,c,ab,rfl⟩ := ih yt
    rw [disjoint_union_right] at dj
    exact ⟨x,A,S ∪ B,l,f,m,.add p e k dj.2 c,
      disjoint_union_right.mpr ⟨dj.1.symm,ab⟩,union_left_comm _ _ _⟩

def Route (r : V → V → Prop) (a : ℕ) (S : Finset V) (s h : V) :=
  ∃ P U, Chain r s h P ∧ Rings r a U ∧ Disjoint P U ∧ S = P ∪ U

lemma Route.mono (c : Route r a S s h) (le : Incl r q) : Route q a S s h := by
  obtain ⟨P,U,p,u,dj,rfl⟩ := c
  exact ⟨P,U,p.mono le,u.mono le,dj,rfl⟩

lemma Route.wire (c : Route r a S s h) :
    ∃ q, Incl q r ∧ Route q a S s h ∧ Wires q (S.erase h) (S.erase s) := by
  obtain ⟨P,U,p,u,dj,rfl⟩ := c
  obtain ⟨q,le,c,m⟩ := p.wire
  obtain ⟨t,lt,w,n⟩ := u.wire
  have g := m.merge n (disjoint_of_subset_left (erase_subset _ _) dj)
    (disjoint_of_subset_left (erase_subset _ _) dj)
  refine ⟨joinR q t,fun _ _ e => Or.elim e (fun e => le e) (fun e => lt e),
    ⟨P,U,c.mono (fun _ _ e => .inl e), w.mono (fun _ _ e => .inr e),dj,rfl⟩,?_⟩
  have eq (x : V) (hx : x ∈ P) : (P ∪ U).erase x = P.erase x ∪ U := by
    have nx := disjoint_left.mp dj hx
    ext; simp; grind
  rw [eq h p.lst, eq s p.fst]
  exact g

end

section

/-- The set D consists of extra ends kept fixed, I of all possible starts. -/
structure Family (E : (V → V → Prop) → V → Prop) (S D I : Finset V) : Prop where
  sub : D ⊆ S
  mem : ∀ {q h}, E q h → h ∈ S \ D
  grow : ∀ {q r h}, E q h → Incl q r → E r h
  wire : ∀ {r h}, E r h → ∃ q, Incl q r ∧ E q h ∧ Wires q ((S \ D).erase h) (S \ I)

variable {E : (V → V → Prop) → V → Prop} {D I R B : Finset V}

/-- Restrict the outgoing arcs at one more vertex whenever it cannot be an end.
Previous restrictions are maintained since possible ends can only disappear. -/
lemma Family.freeze (P : Family E S D I) (init : ∃ h, E r h) :
    ∃ q R B, Incl q r ∧ R.Nonempty ∧ R ⊆ S \ D ∧ B ⊆ S ∧
      B.card = R.card + D.card ∧ (∀ i ∈ I, i ∈ S → i ∈ B) ∧
      (∀ h, h ∈ R ↔ E q h) ∧ (∀ h ∈ R, ∀ y, r h y → q h y) ∧
      ∀ h ∈ R, ∀ w, Incl w q → Wires w ((S \ D).erase h) (S \ I) →
        ∀ i j, w i j → (i ∈ R ↔ j ∈ B) := by
  let M := S \ D
  let ok (F : Finset V) := ∃ q, Incl q r ∧ (∃ h, E q h) ∧ (∀ i ∈ F, ¬ E q i) ∧
      (∀ i ∉ F, ∀ y, r i y → q i y) ∧ ∀ i ∈ F, ∀ j k, q i j → q i k → j = k
  have empty : ok ∅ := by
    exact ⟨r,fun _ _ e => e,init,by simp,fun _ _ _ e => e,by simp⟩
  obtain ⟨F,hF,best⟩ := exists_max_image (M.powerset.filter ok) card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty⟩⟩
  obtain ⟨fsub,q,le,⟨z,hz⟩,off,allq,det⟩ := mem_filter.mp hF
  have fs := mem_powerset.mp fsub
  let R := M \ F
  have ends (i : V) : i ∈ R ↔ E q i := by
    refine ⟨fun hi => ?_, fun e => mem_sdiff.mpr ⟨P.mem e,fun hf => off i hf e⟩⟩
    obtain ⟨im,nf⟩ := mem_sdiff.mp hi
    by_contra no
    obtain ⟨w,wl,ew,ww⟩ := P.wire hz
    let t (j k : V) := q j k ∧ (j = i → w j k)
    have tq : Incl t q := fun _ _ e => e.1
    have bigger : ok (insert i F) := by
      refine ⟨t, fun _ _ e => le e.1, ⟨z,P.grow ew (fun _ _ e => ⟨wl e,fun _ => e⟩)⟩, ?_, ?_, ?_⟩
      · intro j hj e
        rcases mem_insert.mp hj with rfl|fj
        · exact no (P.grow e tq)
        · exact off j fj (P.grow e tq)
      · intro j hj k e
        simp only [mem_insert,not_or] at hj
        exact ⟨allq j hj.2 k e, fun he => (hj.1 he).elim⟩
      · intro j hj x y p u
        rcases mem_insert.mp hj with rfl|fj
        · exact (ww.uniq (p.2 rfl) (u.2 rfl)).mp rfl
        · exact det _ fj _ _ p.1 u.1
    have bb := best _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset im fs),bigger⟩)
    rw [card_insert_of_notMem nf] at bb
    omega
  have zr := (ends z).mpr hz
  obtain ⟨w,wl,_,ww⟩ := P.wire hz
  have fm (i) (fi : i ∈ F) : ∃ y, w i y :=
    ww.full i (mem_erase.mpr ⟨by rintro rfl; exact off _ fi hz,fs fi⟩)
  choose! f hf using fm
  have fi : Set.InjOn f (F : Set V) :=
    fun i hi j hj eq => (ww.uniq (hf i hi) (hf j hj)).mpr eq
  have fs' : F.image f ⊆ S \ I := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ww.dst (hf _ hi)
  let B := S \ F.image f
  refine ⟨q,R,B,le,⟨z,zr⟩,sdiff_subset,sdiff_subset,?_,?_,ends,?_,?_⟩
  · have hh := card_le_card fs
    have hh' := card_le_card P.sub
    dsimp [R,M,B] at *
    rw [card_sdiff_of_subset (fs'.trans sdiff_subset), card_image_of_injOn fi,
      card_sdiff_of_subset fs, card_sdiff_of_subset P.sub]
    rw [card_sdiff_of_subset P.sub] at hh
    omega
  · exact fun i hi si => mem_sdiff.mpr ⟨si,fun e => (mem_sdiff.mp (fs' e)).2 hi⟩
  · exact fun i hi => allq i (mem_sdiff.mp hi).2
  intro h hr u ul uu i j e
  have im := (mem_erase.mp (uu.src e)).2
  constructor
  · intro ri
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp (uu.dst e)).1,?_⟩
    intro ji
    obtain ⟨k,fk,rfl⟩ := mem_image.mp ji
    obtain ⟨b,vb⟩ := uu.full k (mem_erase.mpr
      ⟨by rintro rfl; exact (mem_sdiff.mp hr).2 fk,fs fk⟩)
    have eq := det k fk _ _ (wl (hf k fk)) (ul vb)
    exact (mem_sdiff.mp ri).2 ((uu.uniq e vb).mpr eq ▸ fk)
  · intro bj
    refine mem_sdiff.mpr ⟨im,fun ff => (mem_sdiff.mp bj).2 ?_⟩
    exact mem_image.mpr ⟨i,ff,det i ff _ _ (wl (hf i ff)) (ul e)⟩

noncomputable def nb (r : V → V → Prop) (S : Finset V) (x : V) :=
  S.filter (fun y => r x y)

@[simp] lemma mem_nb : y ∈ nb r S x ↔ y ∈ S ∧ r x y := mem_filter

lemma nb_bound (sub : S ⊆ T) : (nb r S x).card ≤ (nb r T x).card :=
  card_le_card (fun _ h => mem_nb.mpr ⟨sub (mem_nb.mp h).1,(mem_nb.mp h).2⟩)

def Oriented (r : V → V → Prop) := ∀ ⦃x y⦄, r x y → ¬ r y x

lemma few (o : Oriented r) (nn : S.Nonempty) :
    ∃ x ∈ S, 2 * (nb r S x).card < S.card := by
  let ins (x : V) := S.filter (fun y => r y x)
  have sw : ∑ x ∈ S, (nb r S x).card = ∑ x ∈ S, (ins x).card := by
    simp only [nb, ins, card_filter]
    rw [sum_comm]
  by_contra! bad
  have lt : ∑ x ∈ S, (ins x).card < ∑ x ∈ S, (nb r S x).card := by
    apply sum_lt_sum_of_nonempty nn
    intro i hi
    have dj : Disjoint (ins i) (nb r S i) := disjoint_left.mpr fun j f g =>
      o (mem_filter.mp f).2 (mem_nb.mp g).2
    have sub : ins i ∪ nb r S i ⊆ S.erase i := by
      intro j hj
      rcases mem_union.mp hj with f|g
      · obtain ⟨sj,ji⟩ := mem_filter.mp f
        exact mem_erase.mpr ⟨by rintro rfl; exact o ji ji,sj⟩
      · obtain ⟨sj,ij⟩ := mem_nb.mp g
        exact mem_erase.mpr ⟨by rintro rfl; exact o ij ij,sj⟩
    have sz := card_le_card sub
    rw [card_union_of_disjoint dj] at sz
    have := card_erase_add_one hi
    specialize bad i hi
    omega
  exact lt.ne sw.symm

end

section

/-- A short final interval. The fixed joining vertex can have a successor
outside the matching in the two-start argument. -/
structure TailBlock (r w : V → V → Prop) (D L : Finset V) (h : V) (a : ℕ) : Prop where
  short : L.card ≤ a
  last : h ∈ L
  pred : 2 ≤ L.card → ∃ z ∈ L, r z h
  next : ∀ z ∈ L, z ≠ h → z ∉ D → ∃ y ∈ L, w z y

variable {R B D L Z : Finset V}

lemma chooseEnd (o : Oriented r) (nn : R.Nonempty) (B : Finset V) :
    ∃ h ∈ R, 2 * (nb r B h).card + (R ∩ B).card ≤ 2 * B.card ∧
      (2 * (nb r B h).card + (R ∩ B).card = 2 * B.card → ∀ y ∈ B, r h y) := by
  by_cases n : (R ∩ B).Nonempty
  · obtain ⟨h,hi,hb⟩ := few o n
    have sub : nb r B h ⊆ nb r (R ∩ B) h ∪ (B \ (R ∩ B)) := by
      intro i
      simp only [mem_nb, mem_union, mem_sdiff, mem_inter]; tauto
    have ct := (card_le_card sub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset inter_subset_right] at ct
    have := card_le_card (show R ∩ B ⊆ B from inter_subset_right)
    exact ⟨_,(mem_inter.mp hi).1,by omega,fun e => by omega⟩
  obtain ⟨h,hh⟩ := nn
  have sub : nb r B h ⊆ B := filter_subset _ _
  have c := card_le_card sub
  have hz : (R ∩ B).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp n)
  refine ⟨_,hh,by omega,fun e y hy => ?_⟩
  exact (mem_nb.mp ((eq_of_subset_of_card_le sub (by omega)).symm ▸ hy :
    y ∈ nb r B h)).2

lemma countMarks (o : Oriented r) (ha : 2 ≤ a) (rb : R ⊆ S \ D) (bs : B ⊆ S)
    (cheap : 2 * (nb r B h).card + (R ∩ B).card ≤ 2 * B.card)
    (tight : 2 * (nb r B h).card + (R ∩ B).card = 2 * B.card → ∀ y ∈ B, r h y)
    (qr : Incl q r) (tail : TailBlock r q D L h a) (sub : nb r S h \ B ⊆ L)
    (succ : ∀ i ∈ R, ∀ j, q i j → j ∈ B)
    (inj : ∀ i j k, q i k → q j k → i = j) :
    2 * (nb r S h).card + R.card + 2 ≤ S.card + a + B.card := by
  let Z := nb r S h \ B
  have nz : h ∉ Z := fun e => o (mem_nb.mp (mem_sdiff.mp e).1).2
    (mem_nb.mp (mem_sdiff.mp e).1).2
  have haveNext (x) (hx : x ∈ Z ∩ R) : ∃ y ∈ L, q x y := by
    obtain ⟨hx,rx⟩ := mem_inter.mp hx
    exact tail.next _ (sub hx) (by rintro rfl; contradiction) (mem_sdiff.mp (rb rx)).2
  let : Nonempty V := ⟨h⟩
  choose! f hf hq using haveNext
  let A := (Z ∩ R).image f
  have ac : A.card = (Z ∩ R).card := card_image_of_injOn fun i hi j hj eq =>
    inj i j _ (hq i hi) (eq.symm ▸ hq j hj)
  have ab : A ⊆ B := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact succ _ (mem_inter.mp hi).2 _ (hq _ hi)
  have al : A ⊆ L := image_subset_iff.mpr hf
  have ah : h ∉ A := by
    intro e
    obtain ⟨i,hi,ei⟩ := mem_image.mp e
    have hh := hq i hi
    rw [ei] at hh
    exact o (mem_nb.mp (mem_sdiff.mp (mem_inter.mp hi).1).1).2 (qr hh)
  have dj : Disjoint Z A := disjoint_left.mpr fun _ hz m => (mem_sdiff.mp hz).2 (ab m)
  have mm : Z ∪ A ⊆ L.erase h := by
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; exact (mem_union.mp hi).elim nz ah,union_subset sub al hi⟩
  have size := card_le_card mm
  rw [card_union_of_disjoint dj,ac] at size
  have last := card_erase_add_one tail.last
  have ll := tail.short
  have key : 2 * (nb r B h).card + (R ∩ B).card + Z.card + (Z ∩ R).card + 2 ≤
      2 * B.card + a := by
    by_cases eq : 2 * (nb r B h).card + (R ∩ B).card = 2 * B.card
    · by_cases lo : 2 ≤ L.card
      · obtain ⟨y,yl,yh⟩ := tail.pred lo
        have yn : y ∉ Z ∪ A := by
          intro ym
          apply o yh
          rcases mem_union.mp ym with zy|ay
          · exact (mem_nb.mp (mem_sdiff.mp zy).1).2
          · exact tight eq _ (ab ay)
        have lt := card_lt_card (show Z ∪ A ⊂ L.erase h from
          ⟨mm,fun e => yn (e (mem_erase.mpr ⟨by rintro rfl; exact o yh yh,yl⟩))⟩)
        rw [card_union_of_disjoint dj,ac] at lt
        omega
      · omega
    · omega
  have zc : Z.card + (nb r B h).card = (nb r S h).card := by
    have ee : nb r S h ∩ B = nb r B h := by
      ext i; simp; exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨bs t.1,t.2⟩,t.1⟩⟩
    rw [← ee]
    exact card_sdiff_add_card_inter _ _
  have sz : Z ∪ (R ∪ B) ⊆ S := union_subset
    (fun _ hz => (mem_nb.mp (mem_sdiff.mp hz).1).1) (union_subset (rb.trans sdiff_subset) bs)
  have zs := card_le_card sz
  have ii : Z ∩ (R ∪ B) = Z ∩ R := by
    ext i; simp [Z]; tauto
  have uc := card_union_add_card_inter Z (R ∪ B)
  rw [ii] at uc
  have := card_union_add_card_inter R B
  omega

end

section

lemma Wires.onto (m : Wires q S T) (same : S.card = T.card) (hy : y ∈ T) :
    ∃ x, q x y := by
  have : Nonempty V := ⟨y⟩
  choose! f hf using m.full
  have sub : S.image f ⊆ T := image_subset_iff.mpr fun _ hi => m.dst (hf _ hi)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn (show Set.InjOn f (S : Set V) from
      fun i hi j hj e => (m.uniq (hf _ hi) (hf _ hj)).mpr e),same])
  rw [← eq] at hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact ⟨i,hf _ hi⟩

variable {E : (V → V → Prop) → V → Prop} {D I : Finset V}

/-- The one-path and two-path endpoint estimates in a common form.
The optional omitted start set O is missed by all ends. -/
lemma endpoint (family : Family E S D I) (init : ∃ h, E r h)
    (o : Oriented r) (ha : 2 ≤ a) (isub : I ⊆ S) (bal : I.card = D.card + 1)
    (O : Finset V) (oi : O ⊆ I) (miss : ∀ h, E r h → ∀ y ∈ O, ¬ r h y)
    (switching : ∀ q w h, Incl q r → Incl w q → E w h →
      (∀ y, r h y → q h y) → Wires w ((S \ D).erase h) (S \ I) →
      ∃ L, TailBlock r w D L h a ∧ ∀ i y, w i y → r h y → y ∉ L → E q i) :
    ∃ h, E r h ∧ 2 * (nb r S h).card + O.card + 2 ≤ S.card + a + D.card := by
  obtain ⟨q,R,B,le,nn,rb,bs,bc,bi,ends,arcs,link⟩ := family.freeze init
  have ib : I ⊆ B := fun _ e => bi _ e (isub e)
  obtain ⟨h,hr,c,t⟩ := chooseEnd o nn (B \ O)
  have eh := (ends h).mp hr
  have he := family.grow eh le
  obtain ⟨w,wl,ew,m⟩ := family.wire eh
  obtain ⟨L,tl,sw⟩ := switching q w h le wl ew (arcs _ hr) m
  have same : ((S \ D).erase h).card = (S \ I).card := by
    rw [card_erase_of_mem (rb hr),card_sdiff_of_subset family.sub,card_sdiff_of_subset isub]
    omega
  have sub : nb r S h \ (B \ O) ⊆ L := by
    intro y hy
    obtain ⟨ny,no⟩ := mem_sdiff.mp hy
    obtain ⟨sy,ey⟩ := mem_nb.mp ny
    have by' : y ∉ B := fun b => no (mem_sdiff.mpr ⟨b,fun oy => miss _ he y oy ey⟩)
    obtain ⟨i,e⟩ := m.onto same (mem_sdiff.mpr ⟨sy,fun iy => by' (ib iy)⟩)
    by_contra yl
    exact by' ((link _ hr _ wl m _ _ e).mp ((ends _).mpr (sw _ _ e ey yl)))
  have z := countMarks o ha rb (sdiff_subset.trans bs) c t
    (fun _ _ e => le (wl e)) tl sub (fun _ rx _ e =>
      mem_sdiff.mpr ⟨(link _ hr _ wl m _ _ e).mp rx,fun oy => (mem_sdiff.mp (m.dst e)).2 (oi oy)⟩)
      (fun _ _ _ e f => (m.uniq e f).mpr rfl)
  have os := oi.trans ib
  have := card_le_card os
  rw [card_sdiff_of_subset os] at z
  exact ⟨h,he,by omega⟩

lemma Chain.tail (p : Chain q s h S) (ha : 0 < a) :
    ∃ L ⊆ S, L.card ≤ a ∧ h ∈ L ∧ (2 ≤ L.card → ∃ x ∈ L, q x h) ∧
      (∀ x ∈ L, x ≠ h → ∃ y ∈ L, q x y) ∧
      ∀ y ∈ S, y ∉ L → y ≠ s →
        ∃ x A B, Chain q s x A ∧ q x y ∧ Chain q y h B ∧ Disjoint A B ∧ S = A ∪ B ∧ a < B.card := by
  have last {u T} (t : Chain q u h T) (sz : 2 ≤ T.card) : ∃ x ∈ T, q x h := by
    obtain ⟨x,y,A,B,l,e,b,dj,rfl,bc⟩ := t.trim (k := 1) (by omega) (by omega)
    have eq := (card_le_one.mp (by omega : B.card ≤ 1)) _ b.fst _ b.lst
    exact ⟨x,mem_union_left _ l.lst,eq ▸ e⟩
  by_cases small : S.card ≤ a
  · exact ⟨S,Subset.rfl,small,p.lst,last p,fun _ m n => p.after m n,
      fun _ m n => (n m).elim⟩
  obtain ⟨x,y,A,B,l,e,b,dj,rfl,bc⟩ := p.trim ha (lt_of_not_ge small)
  refine ⟨B,subset_union_right,bc.le,b.lst,last b,fun _ m n => b.after m n,?_⟩
  intro z hz zb ne
  obtain ⟨v,M,N,l',f,t,ab,rfl⟩ := l.split ((mem_union.mp hz).resolve_right zb) ne
  rw [disjoint_union_left] at dj
  refine ⟨v,M,N ∪ B,l',f,t.cat e b dj.2,disjoint_union_right.mpr ⟨ab,dj.1⟩,union_assoc _ _ _,?_⟩
  rw [card_union_of_disjoint dj.2]
  have := t.pos
  omega

lemma routeFamily (a : ℕ) (S : Finset V) (s : V) :
    Family (fun r h => Route r a S s h) S ∅ {s} := by
  refine ⟨empty_subset _,?_,fun c le => c.mono le,?_⟩
  · rintro q h ⟨P,U,p,_,_,rfl⟩
    simpa using mem_union_left U p.lst
  · intro r h e
    simpa only [sdiff_empty, sdiff_singleton_eq_erase] using e.wire

lemma endRoute (init : ∃ h, Route r a S s h) (o : Oriented r) (ha : 2 ≤ a)
    (O : Finset V) (oi : O ⊆ {s}) (miss : ∀ h, Route r a S s h → ∀ y ∈ O, ¬ r h y) :
    ∃ h, Route r a S s h ∧ 2 * (nb r S h).card + O.card + 2 ≤ S.card + a := by
  have ss : s ∈ S := by
    obtain ⟨_,P,U,p,_,_,rfl⟩ := init
    exact mem_union_left _ p.fst
  rw [← Nat.add_zero (S.card+a)]
  apply endpoint (routeFamily a S s) init o ha (singleton_subset_iff.mpr ss)
    (by simp) O oi miss
  rintro q w h le wl ⟨P,U,p,u,dj,rfl⟩ arcs m
  obtain ⟨L,_,lc,hl,pr,nx,out⟩ := p.tail (a:=a) (by omega)
  refine ⟨L,⟨lc,hl,?_,fun _ h n _ => nx _ h n⟩,?_⟩
  · intro n
    obtain ⟨x,hx,e⟩ := pr n
    exact ⟨_,hx,le (wl e)⟩
  intro i y e hy yl
  obtain ⟨mem,ns⟩ := mem_sdiff.mp (m.dst e)
  rcases mem_union.mp mem with yp | yu
  · obtain ⟨j,A,B,l,f,b,ab,rfl,sz⟩ := out _ yp yl (by simpa using ns)
    have := (m.uniq e f).mpr rfl
    subst i
    rw [disjoint_union_left] at dj
    exact ⟨A,B ∪ U,l.mono wl,.add (b.mono wl) (arcs _ hy) sz dj.2 (u.mono wl),
      disjoint_union_right.mpr ⟨ab,dj.1⟩,union_assoc _ _ _⟩
  obtain ⟨j,A,B,l,f,sz,c,ab,rfl⟩ := u.cut yu
  have := (m.uniq e f).mpr rfl
  subst i
  rw [disjoint_union_right] at dj
  exact ⟨P ∪ A,B,(p.mono wl).cat (arcs _ hy) (l.mono wl) dj.1,c.mono wl,
    disjoint_union_left.mpr ⟨dj.2,ab⟩,(union_assoc _ _ _).symm⟩

end

section

lemma Route.source (c : Route r a S s h) : s ∈ S := by
  obtain ⟨P,U,p,_,_,rfl⟩ := c
  exact mem_union_left _ p.fst

lemma Route.target (c : Route r a S s h) : h ∈ S := by
  obtain ⟨P,U,p,_,_,rfl⟩ := c
  exact mem_union_left _ p.lst

lemma Route.pre (c : Route r a S s h) (p : Chain r x y T) (e : r y s)
    (dis : Disjoint T S) : Route r a (T ∪ S) x h := by
  obtain ⟨P,U,l,u,dj,rfl⟩ := c
  rw [disjoint_union_right] at dis
  exact ⟨T ∪ P,U,p.cat e l dis.1,u,disjoint_union_left.mpr ⟨dis.2,dj⟩,(union_assoc _ _ _).symm⟩

lemma Route.post (c : Route r a S s h) (p : Chain r x y T) (e : r h x)
    (dis : Disjoint S T) : Route r a (S ∪ T) s y := by
  obtain ⟨P,U,l,u,dj,rfl⟩ := c
  rw [disjoint_union_left] at dis
  exact ⟨P ∪ T,U,l.cat e p dis.1,u,disjoint_union_left.mpr ⟨dj,dis.2.symm⟩,
    union_right_comm _ _ _⟩

lemma Route.after (c : Route r a S s h) (e : r h y) (ny : y ∉ S) :
    Route r a (insert y S) s y := by
  simpa [union_comm] using c.post (.one y) e (by simp [ny])

lemma Chain.close (p : Chain r s h S) (e : r h s) (o : Oriented r) : 2 < S.card := by
  cases p with
  | one => exact (o e e).elim
  | @add i j h T ij ni p =>
    rw [card_insert_of_notMem ni]
    have ne : j ≠ h := by rintro rfl; exact o e ij
    have : ¬ T.card ≤ 1 := fun l => ne (card_le_one.mp l _ p.fst _ p.lst)
    omega

variable [Fintype V]

def Many (r : V → V → Prop) (d a : ℕ) :=
  ∃ S s h, Route r a S s h ∧ 2*d < S.card

def Dense (r : V → V → Prop) (d : ℕ) :=
  ∀ x, d ≤ (nb r univ x).card

lemma Dense.inside (deg : Dense r d) (all : ∀ y, r x y → y ∈ S) :
    d ≤ (nb r S x).card :=
  (deg x).trans (card_le_card fun y hy =>
    mem_nb.mpr ⟨all y (mem_nb.mp hy).2,(mem_nb.mp hy).2⟩)

lemma Dense.escape (deg : Dense r d) (small : (nb r S x).card < d) :
    ∃ y, r x y ∧ y ∉ S := by
  by_contra! no
  exact small.not_ge (deg.inside no)

lemma many_two [Nonempty V] (o : Oriented r) (deg : Dense r d) : Many r d 2 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have base : Route r 2 {i} i i := ⟨_,∅,.one _,.nil,by simp,by simp⟩
  obtain ⟨S,m,best⟩ := exists_max_image (univ.filter fun T => ∃ s h, Route r 2 T s h) card
    ⟨{i},mem_filter.mpr ⟨mem_univ _,i,i,base⟩⟩
  obtain ⟨s,h,p⟩ := (mem_filter.mp m).2
  have hit {x y} (c : Route r 2 S x y) : d ≤ (nb r S y).card := by
    apply deg.inside
    intro z e
    by_contra nz
    have more := best _ (mem_filter.mpr ⟨mem_univ _,_,_,c.after e nz⟩)
    rw [card_insert_of_notMem nz] at more
    omega
  refine ⟨S,_,_,p,?_⟩
  by_cases cov : Rings r 2 S
  · obtain ⟨v,hv,lt⟩ := few o (show S.Nonempty from ⟨_,p.source⟩)
    obtain ⟨w,le,t,m⟩ := cov.wire
    obtain ⟨y,e⟩ := m.full v hv
    obtain ⟨x,A,B,l,f,_,c,ab,eq⟩ := t.cut (m.dst e)
    have := (m.uniq f e).mpr rfl
    subst x
    have := hit (show Route r 2 S y v from ⟨_,_,l.mono le,c.mono le,ab,eq⟩)
    omega
  have miss : ∀ z, Route r 2 S s z → ∀ y ∈ ({s} : Finset V), ¬ r z y := by
    rintro z ⟨A,B,l,b,dj,eq⟩ y hy e
    rw [mem_singleton.mp hy] at e
    exact cov (eq.symm ▸ Rings.add l e (l.close e o) dj b)
  obtain ⟨v,g,lt⟩ := endRoute ⟨h,p⟩ o (by decide) {s} Subset.rfl miss
  rw [card_singleton] at lt
  have := hit g
  omega

/-- At the threshold a the largest admissible support has at most 2d points. -/
def Cap (r : V → V → Prop) (d a : ℕ) :=
  ∀ ⦃S x y⦄, Route r a S x y → S.card ≤ 2*d

lemma threshold [Nonempty V] (o : Oriented r) (deg : Dense r d)
    (bound : ∀ ⦃s h S⦄, Chain r s h S → S.card ≤ 2*d) :
    ∃ i, 2 ≤ i ∧ Many r d i ∧ Cap r d (i+1) := by
  have lt (i) (m : Many r d i) : i < Fintype.card V := by
    obtain ⟨_,s,h,⟨A,B,l,c,_,rfl⟩,sz⟩ := m
    have nn : B.Nonempty := by
      by_contra! he
      rw [he,union_empty] at sz
      exact sz.not_ge (bound l)
    obtain ⟨y,hy⟩ := nn
    obtain ⟨_,P,_,_,_,ip,_⟩ := c.cut hy
    exact ip.trans_le (card_le_univ P)
  have m := many_two o deg
  obtain ⟨i,hi,best⟩ := exists_max_image ((range (Fintype.card V)).filter (Many r d)) id
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (lt _ m),m⟩⟩
  refine ⟨i,best _ (mem_filter.mpr ⟨mem_range.mpr (lt _ m),m⟩),(mem_filter.mp hi).2,?_⟩
  intro S x y c
  by_contra! n
  have m' : Many r d (i+1) := ⟨_,_,_,c,n⟩
  exact Nat.not_succ_le_self i (best _ (mem_filter.mpr ⟨mem_range.mpr (lt _ m'),m'⟩))

end

section

structure Hub (r : V → V → Prop) (d a : ℕ) (W : Finset V) : Prop where
  start : ∃ s h, Route r a W s h
  shut : ∀ ⦃s h y⦄, Route r a W s h → r h y → y ∈ W
  budget : ∀ ⦃U⦄, U ⊆ W → Rings r a U → U.card + a ≤ 2*d
  reserve : ∃ F, Disjoint F W ∧ a ≤ F.card ∧ ∃ x y, Chain r x y F ∧ r y x

lemma hub [Fintype V] (large : Many r d a) (cap : Cap r d (a+1)) :
    ∃ W, Hub r d (a+1) W := by
  let ok (W : Finset V) := (∃ s h, Route r (a+1) W s h) ∧
    ∃ X, Rings r a X ∧ Disjoint W X ∧ 2*d < W.card + X.card
  obtain ⟨_,s,h,⟨P,U,p,c,dj,rfl⟩,sz⟩ := large
  rw [card_union_of_disjoint dj] at sz
  have first : ok P := ⟨⟨s,h,P,∅,p,.nil,by simp,by simp⟩,U,c,dj,sz⟩
  obtain ⟨W,hw,maxi⟩ := exists_max_image (univ.filter ok) card
    ⟨P,mem_filter.mpr ⟨mem_univ _,first⟩⟩
  obtain ⟨start,X,cx,wx,big⟩ := (mem_filter.mp hw).2
  have best (T) (e : ok T) : T.card ≤ W.card := maxi _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  have nn : X.Nonempty := by
    obtain ⟨i,j,t⟩ := start
    have := cap t
    exact card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := nn
  obtain ⟨v,F,B,l,f,af,_,_,eq⟩ := cx.cut hx
  have fw := (disjoint_union_right.mp (eq ▸ wx : Disjoint W (F ∪ B))).1.symm
  refine ⟨W,start,?_,?_,⟨F,fw,af,x,v,l,f⟩⟩
  · intro i j y t e
    by_contra nw
    by_cases yx : y ∈ X
    · obtain ⟨z,A,C,m,_,ak,cc,ac,ee⟩ := cx.cut yx
      rw [ee,card_union_of_disjoint ac] at big
      rw [ee,disjoint_union_right] at wx
      have k := best (W ∪ A) ⟨⟨_,_,t.post m e wx.1⟩,C,cc,
        disjoint_union_left.mpr ⟨wx.2,ac⟩,by rw [card_union_of_disjoint wx.1]; omega⟩
      rw [card_union_of_disjoint wx.1] at k
      omega
    have k := best (insert y W) ⟨⟨_,_,t.after e nw⟩,X,cx,disjoint_insert_left.mpr
      ⟨yx,wx⟩,by rw [card_insert_of_notMem nw]; omega⟩
    rw [card_insert_of_notMem nw] at k
    omega
  · intro Y sub rings
    have dis := disjoint_of_subset_right sub fw
    have k := cap (show Route r (a+1) (F ∪ Y) x v from ⟨_,_,l,rings,dis,rfl⟩)
    rw [card_union_of_disjoint dis] at k
    omega

/-- Reinsert the prefix of a trimmed path. A return into that prefix
gives a large terminal circuit, and every entry into the path can be
continued through at least that many vertices. -/
lemma firstNb (p : Chain r s h S) (z : V) (zs : z ∈ S) (back : r y z) :
    ∃ B ⊆ S, ∃ i, Chain r i h B ∧ r y i ∧ nb r S y ⊆ B := by
  induction p with
  | one i =>
    have := mem_singleton.mp zs
    subst z
    exact ⟨_,Subset.rfl,_,.one _,back,filter_subset _ _⟩
  | @add i j h T e ni t ih =>
    by_cases m : r y i
    · exact ⟨_,Subset.rfl,_,.add e ni t,m,filter_subset _ _⟩
    have zt := (mem_insert.mp zs).resolve_left (by rintro rfl; contradiction)
    obtain ⟨B,bt,k,l,g,sub⟩ := ih zt
    refine ⟨B,bt.trans (subset_insert _ _),k,l,g,?_⟩
    intro u hu
    obtain ⟨v,f⟩ := mem_nb.mp hu
    exact sub (mem_nb.mpr ⟨(mem_insert.mp v).resolve_left (by rintro rfl; contradiction),f⟩)

structure Return (r : V → V → Prop) (d a : ℕ) (W P U : Finset V) (s h : V) : Prop where
  path : Chain r s h P
  rings : Rings r a U
  dj : Disjoint P U
  all : W = P ∪ U
  early : ∃ B ⊆ P, ∃ i, Chain r i h B ∧ r h i ∧ nb r P h ⊆ B ∧ 2*d < a + U.card + B.card
  far : ∀ y ∈ P, ∃ T ⊆ P, ∃ z, Chain r y z T ∧ 2*d < a + U.card + T.card

lemma returnPath
    (p : Chain r s h S) (e : r h x) (m : Chain r x y T)
    (c : Rings r a U) (st : Disjoint S T) (dj : Disjoint (S ∪ T) U)
    (eq : W = S ∪ T ∪ U) (sz : 2*d < a + U.card + T.card)
    (z : V) (zs : z ∈ S) (back : r y z) :
    Return r d a W (S ∪ T) U s y := by
  obtain ⟨B,bs,j,b,bj,sub⟩ := firstNb p z zs back
  have bt := disjoint_of_subset_left bs st
  have loop := b.cat e m bt
  refine ⟨p.cat e m st,c,dj,eq,?_,?_⟩
  · refine ⟨B ∪ T,union_subset_union bs Subset.rfl,j,loop,bj,?_,by rw [card_union_of_disjoint bt]; omega⟩
    intro u hu
    obtain ⟨m,f⟩ := mem_nb.mp hu
    exact mem_union.mpr ((mem_union.mp m).imp (fun h => sub (mem_nb.mpr ⟨h,f⟩)) id)
  intro i hi
  rcases mem_union.mp hi with is'|it
  · obtain ⟨D,ds,l⟩ := p.suffix is'
    have dt := disjoint_of_subset_left ds st
    exact ⟨D ∪ T,union_subset_union ds Subset.rfl,y,l.cat e m dt,
      by rw [card_union_of_disjoint dt]; omega⟩
  obtain ⟨j,g,_⟩ := loop.rotate bj (mem_union_right _ it)
  exact ⟨B ∪ T,union_subset_union bs Subset.rfl,j,g,by rw [card_union_of_disjoint bt]; omega⟩

end

section

lemma getReturn [Fintype V] (o : Oriented r) (deg : Dense r d)
    (ha : 2 ≤ a) (H : Hub r d a W) :
    ∃ P U s h, Return r d a W P U s h := by
  have trim {s : V} {S : Finset V} (p : ∃ h, Route r a S s h) (small : S.card + a ≤ 2*d+1) :
      ∃ h z, Route r a S s h ∧ r h z ∧ z ∉ S := by
    obtain ⟨h,c,sz⟩ := endRoute p o ha ∅ (empty_subset _) (by simp)
    obtain ⟨z,e,ns⟩ := deg.escape (show (nb r S h).card < d by omega)
    exact ⟨_,_,c,e,ns⟩
  obtain ⟨s,h,t⟩ := H.start
  have large : 2*d+1 < W.card + a := by
    by_contra! lo
    obtain ⟨_,_,c,e,ns⟩ := trim ⟨h,t⟩ lo
    exact ns (H.shut c e)
  obtain ⟨P,U,p,c,dj,eq⟩ := t
  have ub := H.budget (show U ⊆ W from eq ▸ subset_union_right) c
  rw [eq,card_union_of_disjoint dj] at large
  let k := 2*d+1-(U.card+a)
  obtain ⟨x,y,A,B,l,e,m,ab,pe,bc⟩ := p.trim (k:=k) (by unfold k; omega) (by unfold k; omega)
  rw [pe,disjoint_union_left] at dj
  have au : Disjoint A (B ∪ U) := disjoint_union_right.mpr ⟨ab,dj.1⟩
  have sz : (B ∪ U).card + a = 2*d+1 := by
    rw [card_union_of_disjoint dj.2]
    unfold k at bc
    omega
  obtain ⟨v,z,g,back,ns⟩ := trim (s:=y) (S:=B ∪ U)
    ⟨h,B,U,m,c,dj.2,rfl⟩ sz.le
  have ew : W = A ∪ (B ∪ U) := by rw [eq,pe,union_assoc]
  have zv := H.shut (ew.symm ▸ g.pre l e au : Route r a W s v) back
  rw [ew] at zv
  have az := (mem_union.mp zv).resolve_right ns
  obtain ⟨T,L,path,ring,tl,ee⟩ := g
  rw [ee,disjoint_union_right] at au
  rw [ee,card_union_of_disjoint tl] at sz
  rw [ee,← union_assoc] at ew
  exact ⟨_,_,_,_,returnPath l e path ring au.1 (disjoint_union_left.mpr ⟨au.2,tl⟩)
    ew (by omega) z az back⟩

variable {P F : Finset V}

lemma Return.ban (g : Return r d a W P U s h) (cap : Cap r d a)
    (xy : Route r a (F ∪ U) x y) (fw : Disjoint F W) {z : V} (zp : z ∈ P)
    (af : a ≤ F.card) (e : r y z) : False := by
  obtain ⟨T,tp,v,c,sz⟩ := g.far z zp
  rw [g.all,disjoint_union_right] at fw
  have cut := cap (xy.post c e (disjoint_union_left.mpr
    ⟨disjoint_of_subset_right tp fw.1,disjoint_of_subset_right tp g.dj.symm⟩))
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disjoint_of_subset_right tp fw.1,disjoint_of_subset_right tp g.dj.symm⟩),
    card_union_of_disjoint fw.2] at cut
  omega

lemma Return.noJump (g : Return r d a W P U s h) (cap : Cap r d a)
    (p : Chain r x y F) (fw : Disjoint F W) (af : a ≤ F.card)
    {z : V} (zp : z ∈ P) (e : r y z) : False :=
  g.ban cap (show Route r a (F ∪ U) x y from
    ⟨F,U,p,g.rings,disjoint_of_subset_right (by rw [g.all]; exact subset_union_right) fw,rfl⟩)
    fw zp af e

lemma endAt (p : Chain r s h S) (back : r h s) (hy : y ∈ S) :
    ∃ x, Chain r x y S ∧ r y x := by
  by_cases e : y = h
  · subst y; exact ⟨_,p,back⟩
  by_cases ne : y = s
  · subst y
    cases p with
    | one => contradiction
    | @add i j h T ij ni c =>
      have l := c.cat back (.one _) (by simp [ni])
      rw [union_comm,singleton_union] at l
      exact ⟨_,l,ij⟩
  obtain ⟨v,A,B,l,f,b,dj,rfl⟩ := p.split hy ne
  cases b with
  | one => contradiction
  | @add i j h T ij ni c =>
    rw [disjoint_insert_right] at dj
    have q := c.cat back l dj.2.symm
    have k := q.cat f (.one _) (by simp [ni,dj.1])
    exact ⟨_,by convert k using 1; ext; simp; tauto,ij⟩

end

section

lemma Chain.prefixAt (p : Chain r s h S) (hy : y ∈ S) :
    ∃ B ⊆ S, Chain r s y B := by
  induction p with
  | one i =>
    rw [mem_singleton.mp hy]
    exact ⟨_,Subset.rfl,.one _⟩
  | @add i j h T ij ni p ih =>
    rcases mem_insert.mp hy with rfl | yt
    · exact ⟨_,singleton_subset_iff.mpr (mem_insert_self _ _),.one _⟩
    obtain ⟨B,sub,c⟩ := ih yt
    exact ⟨_,insert_subset_insert i sub,.add ij (fun m => ni (sub m)) c⟩

variable {P F : Finset V}

lemma live (strong : ∀ i j, Relation.ReflTransGen r i j)
    (H : Hub r d a W) (g : Return r d a W P U s h) (cap : Cap r d a) :
    a < U.card := by
  suffices U.Nonempty by
    obtain ⟨i,hi⟩ := this
    obtain ⟨_,A,B,_,_,k,_,_,eq⟩ := g.rings.cut hi
    exact k.trans_le (card_le_card (show A ⊆ U by rw [eq]; exact subset_union_left))
  by_contra! hu
  obtain ⟨F,fw,af,x,y,p,back⟩ := H.reserve
  have wp := g.all.trans (by rw [hu,union_empty])
  let X (z : V) := z ∈ F ∨ ∃ i ∈ F, ∃ j B, r i j ∧ Chain r j z B ∧ Disjoint F B ∧ Disjoint B W
  have aux (z) (hz : X z) : ∃ i B, Chain r i z B ∧ Disjoint B W ∧ a ≤ B.card := by
    rcases hz with f | ⟨i,fi,j,B,e,l,fb,bw⟩
    · obtain ⟨k,c,_⟩ := endAt p back f
      exact ⟨k,F,c,fw,af⟩
    obtain ⟨k,c,_⟩ := endAt p back fi
    exact ⟨k,F ∪ B,c.cat e l fb,disjoint_union_left.mpr ⟨fw,bw⟩,
      by rw [card_union_of_disjoint fb]; omega⟩
  have every (v) (hv : Relation.ReflTransGen r x v) : X v := by
    induction hv with
    | refl => exact .inl p.fst
    | @tail z t _ e ih =>
      obtain ⟨k,C,c,cw,ac⟩ := aux z ih
      have nt : t ∉ W := by
        rw [wp]; exact fun m => g.noJump cap c cw ac m e
      by_cases ft : t ∈ F
      · exact .inl ft
      right
      rcases ih with f | ⟨i,fi,j,B,b,l,fb,bw⟩
      · exact ⟨z,f,t,{t},e,.one _,by simp [ft],by simp [nt]⟩
      by_cases mt : t ∈ B
      · obtain ⟨D,db,u⟩ := l.prefixAt mt
        exact ⟨i,fi,j,D,b,u,disjoint_of_subset_right db fb,disjoint_of_subset_left db bw⟩
      exact ⟨i,fi,j,B ∪ {t},b,l.cat e (.one t) (by simp [mt]),
        disjoint_union_right.mpr ⟨fb,by simp [ft]⟩,disjoint_union_left.mpr ⟨bw,by simp [nt]⟩⟩
  obtain ⟨_,_,l,dj,_⟩ := aux s (every _ (strong _ _))
  exact disjoint_left.mp dj l.lst (wp.symm ▸ g.path.fst)

lemma Chain.lastFew (o : Oriented r) (ha : 2 ≤ a) (p : Chain r s h P)
    (no : ∀ y ∈ P, r h y → ∀ T ⊆ P, Chain r y h T → T.card ≤ a) :
    (nb r P h).card + 2 ≤ a := by
  have cut : ∃ L : Finset V, L.card ≤ a ∧ h ∈ L ∧
      (2 ≤ L.card → ∃ z ∈ L, r z h) ∧ nb r P h ⊆ L := by
    by_cases small : P.card ≤ a
    · refine ⟨P,small,p.lst,?_,filter_subset _ _⟩
      intro big
      obtain ⟨i,j,A,B,l,e,b,_,eq,bc⟩ := p.trim (k:=1) (by omega) (by omega)
      have jh : j = h := card_le_one.mp (by omega : B.card ≤ 1) _ b.fst _ b.lst
      exact ⟨i,by rw [eq]; exact mem_union_left _ l.lst,jh ▸ e⟩
    obtain ⟨L,_,sz,hl,pr,_,out⟩ := p.tail (a:=a) (by omega)
    refine ⟨L,sz,hl,pr,?_⟩
    intro i mi
    obtain ⟨m,e⟩ := mem_nb.mp mi
    by_contra ni
    have ne : i ≠ s := by rintro rfl; exact small (no _ m e _ Subset.rfl p)
    obtain ⟨_,A,B,_,_,c,_,ee,k⟩ := out i m ni ne
    exact k.not_ge (no i m e B (by rw [ee]; exact subset_union_right) c)
  obtain ⟨L,sz,hl,pr,nl⟩ := cut
  have sub : nb r P h ⊆ L.erase h := by
    intro i mi
    have e := (mem_nb.mp mi).2
    exact mem_erase.mpr ⟨by rintro rfl; exact o e e,nl mi⟩
  have n := card_le_card sub
  have m := card_erase_add_one hl
  by_cases two : 2 ≤ L.card
  · obtain ⟨x,xl,e⟩ := pr two
    have lt := card_lt_card (show nb r P h ⊂ L.erase h from
      ⟨sub,fun rev => o e (mem_nb.mp (rev (mem_erase.mpr
        ⟨by rintro rfl; exact o e e,xl⟩))).2⟩)
    omega
  omega

end

section

variable {P F : Finset V}

lemma Chain.suffixCount (p : Chain q s h P) (v : V)
    (small : ∀ z ∈ P, r v z → ∀ T ⊆ P, Chain q z h T → T.card ≤ b) :
    (nb r P v).card ≤ b := by
  induction p with
  | one x =>
    by_cases e : r v x
    · exact (card_le_card (filter_subset _ _)).trans
        (small x (by simp) e _ Subset.rfl (.one _))
    rw [show nb r {x} v = ∅ by ext; simp; grind]; simp
  | @add i j h T ij ni p ih =>
    by_cases e : r v i
    · exact (card_le_card (filter_subset _ _)).trans
        (small i (by simp) e _ Subset.rfl (.add ij ni p))
    have eq : nb r (insert i T) v = nb r T v := by ext; simp; grind
    rw [eq]
    exact ih fun z m f B bs => small z (mem_insert_of_mem m) f B
      (bs.trans (subset_insert _ _))

lemma Return.route (g : Return r d a W P U s h) : Route r a W s h :=
  ⟨P,U,g.path,g.rings,g.dj,g.all⟩

lemma Return.sub (g : Return r d a W P U s h) : U ⊆ W := by
  rw [g.all]; exact subset_union_right

lemma secondFew (o : Oriented r) (ha : 2 ≤ a) (cap : Cap r d a)
    (g : Return r d a W P U s h) (p : Chain r x y F) (fw : Disjoint F W) :
    (nb r F y).card + 2 ≤ a := by
  apply p.lastFew o ha
  intro z _ e B bf b
  by_contra! no
  rw [g.all,disjoint_union_right] at fw
  have dj := disjoint_of_subset_left bf fw.2
  have dj' := disjoint_of_subset_left bf fw.1
  have sz := cap (show Route r a (P ∪ (B ∪ U)) s h from
    ⟨_,_,g.path,.add b e no dj g.rings,disjoint_union_right.mpr ⟨dj'.symm,g.dj⟩,rfl⟩)
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨dj'.symm,g.dj⟩),
    card_union_of_disjoint dj] at sz
  obtain ⟨T,tp,v,l,lt⟩ := g.far _ g.path.fst
  have := card_le_card tp
  omega

lemma outside [Fintype V] (cap : Cap r d a) (H : Hub r d a W)
    (g : Return r d a W P U s h) :
    ∃ F x y, Chain r x y F ∧ a ≤ F.card ∧ Disjoint F W ∧
      ∀ z, r y z → z ∈ F ∪ U := by
  obtain ⟨C,cw,ac,i,j,l,_⟩ := H.reserve
  let ok (F : Finset V) := Disjoint F W ∧ ∃ x y, Chain r x y F
  have base : C ∈ univ.filter ok := mem_filter.mpr ⟨mem_univ _,cw,i,j,l⟩
  obtain ⟨F,m,best⟩ := exists_max_image (univ.filter ok) card ⟨_,base⟩
  obtain ⟨fw,x,y,p⟩ := (mem_filter.mp m).2
  have af := ac.trans (best _ base)
  refine ⟨F,x,y,p,af,fw,?_⟩
  intro z e
  by_cases zw : z ∈ W
  · rw [g.all] at zw
    exact mem_union_right _ ((mem_union.mp zw).resolve_left fun zp => g.noJump cap p fw af zp e)
  apply mem_union_left
  by_contra nf
  have c := p.cat e (.one z) (by simp [nf])
  have k := best (F ∪ {z}) (mem_filter.mpr ⟨mem_univ _,
    disjoint_union_left.mpr ⟨fw,by simp [zw]⟩,x,z,c⟩)
  rw [union_comm,singleton_union,card_insert_of_notMem nf] at k
  omega

lemma degreeSum [Fintype V] (deg : Dense r d) (hit : ∀ z, r v z → z ∈ P ∪ U) :
    d ≤ (nb r P v).card + (nb r U v).card := by
  have sub : nb r (P ∪ U) v ⊆ nb r P v ∪ nb r U v := by intro z; simp; tauto
  exact (deg.inside hit).trans ((card_le_card sub).trans (card_union_le _ _))

lemma common [Fintype V] (cap : Cap r d a) (deg : Dense r d) (H : Hub r d a W)
    (g : Return r d a W P U s h)
    (p : Chain r x y F) (fw : Disjoint F W) (af : a ≤ F.card)
    {i j : V} (ax : r y i) (by' : r h j) (one : Route r a U i v) (two : Route r a U j v) :
    d ≤ (nb r U v).card := by
  apply deg.inside
  intro z e
  have m := H.shut (g.all.symm ▸ two.pre g.path by' g.dj : Route r a W s v) e
  rw [g.all] at m
  exact (mem_union.mp m).resolve_left fun zp =>
    g.ban cap (one.pre p ax (disjoint_of_subset_right g.sub fw)) fw zp af e

lemma homeFew (o : Oriented r) (ha : 2 ≤ a) (H : Hub r d a W)
    (g : Return r d a W P U s h) : (nb r P h).card + 2 ≤ a := by
  obtain ⟨B,bp,i,c,e,n,sz⟩ := g.early
  have dj := disjoint_of_subset_left bp g.dj
  have ba : B.card ≤ a := by
    by_contra! no
    have k := H.budget (show B ∪ U ⊆ W by rw [g.all]; exact union_subset_union bp Subset.rfl)
      (.add c e no dj g.rings)
    rw [card_union_of_disjoint dj] at k
    omega
  have eq : nb r P h = nb r B h := by
    ext v
    exact ⟨fun m => mem_nb.mpr ⟨n m,(mem_nb.mp m).2⟩,
      fun m => mem_nb.mpr ⟨bp (mem_nb.mp m).1,(mem_nb.mp m).2⟩⟩
  rw [eq]
  exact c.lastFew o ha fun _ _ _ _ sub _ => (card_le_card sub).trans ba

end

section

variable {K P C : Finset V} {i j t : V}

/-- Keep one end fixed at v. The path ending there is either long or
has exactly the initial start and support. -/
def Twin (a : ℕ) (U K : Finset V) (s t v : V) (q : V → V → Prop) (h : V) :=
  ∃ i j A B, ((i = s ∧ j = t) ∨ (i = t ∧ j = s)) ∧ Chain q i v A ∧
    Route q a B j h ∧ Disjoint A B ∧ U = A ∪ B ∧
    (a < A.card ∨ (i = s ∧ j = t ∧ A = K))

lemma twinFamily (vu : v ∈ U) (a : ℕ) (K : Finset V) (s t : V) :
    Family (Twin a U K s t v) U {v} {s,t} := by
  refine ⟨singleton_subset_iff.mpr vu,?_,?_,?_⟩
  · rintro q h ⟨i,j,A,B,_,p,c,dj,rfl,_⟩
    exact mem_sdiff.mpr ⟨mem_union_right _ c.target,fun hv =>
      disjoint_left.mp dj p.lst ((mem_singleton.mp hv : h = v) ▸ c.target)⟩
  · rintro q r h ⟨i,j,A,B,e,p,c,dj,rfl,n⟩ le
    exact ⟨i,j,A,B,e,p.mono le,c.mono le,dj,rfl,n⟩
  rintro r h ⟨i,j,A,B,e,p,c,dj,rfl,n⟩
  obtain ⟨w,le,l,m⟩ := p.wire
  obtain ⟨q,lq,b,u⟩ := c.wire
  refine ⟨joinR w q,fun _ _ f => f.elim (fun e => le e) (fun e => lq e),
    ⟨i,j,A,B,e,l.mono (fun _ _ e => .inl e),b.mono (fun _ _ e => .inr e),dj,rfl,n⟩,?_⟩
  have eq (x y : V) (hx : x ∈ A) (hy : y ∈ B) :
      ((A ∪ B).erase x).erase y = A.erase x ∪ B.erase y := by
    have := disjoint_left.mp dj hx
    have := disjoint_left.mp dj.symm hy
    ext; simp; grind
  have g := m.merge u (disjoint_of_subset_left (erase_subset _ _)
      (disjoint_of_subset_right (erase_subset _ _) dj))
    (disjoint_of_subset_left (erase_subset _ _)
      (disjoint_of_subset_right (erase_subset _ _) dj))
  have e' : ({s,t} : Finset V) = {i,j} := by ext; simp; grind
  have z : (A ∪ B) \ ({i,j} : Finset V) = ((A ∪ B).erase i).erase j := by
    ext; simp; tauto
  rw [sdiff_singleton_eq_erase,eq _ _ p.lst c.target,e',z,eq _ _ p.fst c.source]
  exact g

/-- The last a vertices can straddle the two paths. The absent joining
arc is used only in the ambient graph, never in the restricted wires. -/
lemma twinTail (k : Chain q i v K) (p : Chain q j h P)
    (e : r v j) (le : Incl q r) (ha : 2 ≤ a) :
    ∃ L, TailBlock r q {v} L h a ∧
      (∀ y ∈ P, y ∉ L → y ≠ j →
        ∃ x A B, Chain q j x A ∧ q x y ∧ Chain q y h B ∧ Disjoint A B ∧
          P = A ∪ B ∧ a < B.card) ∧
      (∀ y ∈ K, y ∉ L → y ≠ i →
        ∃ x A B, Chain q i x A ∧ q x y ∧ Chain q y v B ∧ Disjoint A B ∧
          K = A ∪ B ∧ a < P.card + B.card) := by
  by_cases large : a ≤ P.card
  · obtain ⟨L,_,lc,hl,pr,nx,out⟩ := p.tail (a:=a) (by omega)
    refine ⟨L,⟨lc,hl,?_,fun _ m n _ => nx _ m n⟩,out,?_⟩
    · intro n
      obtain ⟨x,m,f⟩ := pr n
      exact ⟨x,m,le f⟩
    intro y m _ ne
    obtain ⟨x,A,B,l,f,b,dj,eq⟩ := k.split m ne
    have := b.pos
    exact ⟨x,A,B,l,f,b,dj,eq,by omega⟩
  obtain ⟨L,_,lc,vl,_,nx,out⟩ := k.tail (a:=a-P.card) (by omega)
  refine ⟨L ∪ P,⟨(card_union_le _ _).trans (by omega),mem_union_right _ p.lst,?_,?_⟩,
    fun _ m n => (n (mem_union_right _ m)).elim,?_⟩
  · intro _
    by_cases sz : 2 ≤ P.card
    · obtain ⟨x,y,A,B,c,f,b,_,eq,bc⟩ := p.trim (k:=1) (by omega) (by omega)
      have yh := card_le_one.mp bc.le _ b.fst _ b.lst
      exact ⟨x,mem_union_right _ (eq.symm ▸ mem_union_left _ c.lst),yh ▸ le f⟩
    have jh := card_le_one.mp (by omega : P.card ≤ 1) _ p.fst _ p.lst
    exact ⟨v,mem_union_left _ vl,jh ▸ e⟩
  · intro z m n nv
    rcases mem_union.mp m with zl|zp
    · obtain ⟨y,yl,f⟩ := nx _ zl (by simpa using nv)
      exact ⟨y,mem_union_left _ yl,f⟩
    obtain ⟨y,yp,f⟩ := p.after zp n
    exact ⟨y,mem_union_right _ yp,f⟩
  intro y m n ne
  obtain ⟨x,A,B,l,f,b,dj,eq,sz⟩ := out y m (fun yl => n (mem_union_left _ yl)) ne
  exact ⟨x,A,B,l,f,b,dj,eq,by omega⟩

lemma twinEnd (k : Chain r s v K) (c : Route r a T t h) (dj : Disjoint K T)
    (vs : r v s) (vt : r v t) (o : Oriented r) (ha : 2 ≤ a) :
    ∃ z, Twin a (K ∪ T) K s t v r z ∧
      2 * (nb r (K ∪ T) z).card + 2 ≤ (K ∪ T).card + a + 1 := by
  have ne : s ≠ t := fun eq => disjoint_left.mp dj k.fst (eq.symm ▸ c.source)
  have sub : ({s,t} : Finset V) ⊆ K ∪ T :=
    insert_subset (mem_union_left _ k.fst) (singleton_subset_iff.mpr (mem_union_right _ c.source))
  have fam := twinFamily (mem_union_left T k.lst) a K s t
  have init : ∃ z, Twin a (K ∪ T) K s t v r z :=
    ⟨h,s,t,K,T,.inl ⟨rfl,rfl⟩,k,c,dj,rfl,.inr ⟨rfl,rfl,rfl⟩⟩
  suffices ∃ z, Twin a (K ∪ T) K s t v r z ∧
      2 * (nb r (K ∪ T) z).card + (∅ : Finset V).card + 2 ≤
        (K ∪ T).card + a + ({v} : Finset V).card by simpa
  apply endpoint fam init o ha sub (by simp [ne]) ∅ (empty_subset _) (by simp)
  rintro q w z le wl ⟨i,j,M,N,starts,l,⟨P,C,p,u,pc,rfl⟩,mn,un,cond⟩ arcs m
  have vj : r v j := by rcases starts with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption
  obtain ⟨L,tl,outP,outM⟩ := twinTail l p vj (fun _ _ e => le (wl e)) ha
  refine ⟨L,tl,?_⟩
  intro x y e zy yl
  obtain ⟨mem,ns⟩ := mem_sdiff.mp (m.dst e)
  rw [un] at mem
  simp only [mem_insert,mem_singleton] at ns
  rcases mem_union.mp mem with ym|yn
  · obtain ⟨b,A,B,k',f,t',ab,rfl,sz⟩ := outM _ ym yl (by grind)
    have := (m.uniq e f).mpr rfl
    subst x
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right] at mn
    refine ⟨j,i,P ∪ B,A ∪ C,by tauto,
      (p.mono wl).cat (arcs _ zy) (t'.mono wl) mn.2.1.symm,
      ⟨A,C,k'.mono wl,u.mono wl,mn.1.2,rfl⟩,?_,?_,.inl ?_⟩
    · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨mn.1.1.symm,pc⟩,⟨ab.symm,mn.2.2⟩⟩
    · rw [un]; ac_rfl
    · rwa [card_union_of_disjoint mn.2.1.symm]
  refine ⟨i,j,M,P ∪ C,starts,l.mono wl,?_,mn,un,cond⟩
  rcases mem_union.mp yn with yp|yc
  · obtain ⟨b,A,B,k',f,t',ab,rfl,sz⟩ := outP _ yp yl (by grind)
    have := (m.uniq e f).mpr rfl
    subst x
    rw [disjoint_union_left] at pc
    exact ⟨A,B ∪ C,k'.mono wl,.add (t'.mono wl) (arcs _ zy) sz pc.2 (u.mono wl),
      disjoint_union_right.mpr ⟨ab,pc.1⟩,union_assoc _ _ _⟩
  obtain ⟨b,A,B,k',f,sz,t',ab,rfl⟩ := u.cut yc
  have := (m.uniq e f).mpr rfl
  subst x
  rw [disjoint_union_right] at pc
  exact ⟨P ∪ A,B,(p.mono wl).cat (arcs _ zy) (k'.mono wl) pc.1,t'.mono wl,
    disjoint_union_left.mpr ⟨pc.2,ab⟩,(union_assoc _ _ _).symm⟩

def Cross (r : V → V → Prop) (d a : ℕ) (U : Finset V) (s t : V) :=
  ∀ z, Route r a U s z → Route r a U t z → d ≤ (nb r U z).card

lemma Cross.flip (c : Cross r d a U s t) : Cross r d a U t s :=
  fun z l p => c z p l

lemma Cross.short (cross : Cross r d a U s t) (o : Oriented r) (ha : 2 ≤ a)
    (budget : U.card + a ≤ 2*d) (k : Chain r s v K) (c : Route r a T t h)
    (dj : Disjoint K T) (un : U = K ∪ T) (vs : r v s) (vt : r v t) :
    K.card ≤ a ∧ ∃ z N, Route r a N t z ∧ Disjoint K N ∧ U = K ∪ N ∧
      (nb r U z).card < d := by
  subst U
  obtain ⟨z,⟨i,j,A,B,starts,l,p,ab,eq,cond⟩,sz⟩ := twinEnd k c dj vs vt o ha
  have small : A.card ≤ a := by
    by_contra! big
    have vi : r v i := by rcases starts with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
    have vj : r v j := by rcases starts with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption
    have one : Route r a (K ∪ T) i z := eq.symm ▸ p.pre l vj ab
    have two : Route r a (K ∪ T) j z := by
      obtain ⟨P,C,b,u,pc,rfl⟩ := p
      rw [disjoint_union_right] at ab
      refine ⟨P,A ∪ C,b,.add l vi big ab.2 u,disjoint_union_right.mpr ⟨ab.1.symm,pc⟩,?_⟩
      rw [eq,union_left_comm]
    have m : d ≤ (nb r (K ∪ T) z).card := by
      rcases starts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact cross _ one two
      · exact cross _ two one
    omega
  obtain ⟨rfl,rfl,rfl⟩ := cond.resolve_left (not_lt.mpr small)
  exact ⟨small,z,B,p,ab,eq,by omega⟩

end

section

variable {P B A Y : Finset V} {i j : V} {f : V → V}

/-- An entry from the home path makes the predecessor on its circuit
a possible new end. A return to the path would close a larger circuit. -/
lemma missed [Fintype V] (deg : Dense r d) (H : Hub r d a W)
    (g : Return r d a W P U s h) (le : Incl q r) (rings : Rings q a U)
    (m : Wires q U U) (ju : j ∈ U) (hj : r h j) (fj : q v j) :
    (U \ nb r U v).card ≤ d - a := by
  obtain ⟨i,B,C,p,e,sz,c,dj,eq⟩ := rings.cut ju
  have := (m.uniq e fj).mpr rfl
  subst i
  have route : Route r a U j v := ⟨B,C,p.mono le,c.mono le,dj,eq⟩
  have reach : Route r a W s v := g.all.symm ▸ route.pre g.path hj g.dj
  have sum := degreeSum deg (v:=v) (P:=P) (U:=U) (fun z vz => g.all ▸ H.shut reach vz)
  have budget := H.budget g.sub g.rings
  have small : (nb r P v).card ≤ 2*d - (a + U.card) := by
    apply g.path.suffixCount
    intro z _ vz T tp b
    have dis := disjoint_of_subset_left tp g.dj
    have sub : T ∪ U ⊆ W := by rw [g.all]; exact union_subset_union tp Subset.rfl
    have cyc : Rings r a (T ∪ U) := by
      rw [eq,← union_assoc]
      rw [eq,disjoint_union_right] at dis
      apply Rings.add (b.cat hj (p.mono le) dis.1) vz _ (disjoint_union_left.mpr ⟨dis.2,dj⟩)
        (c.mono le)
      rw [card_union_of_disjoint dis.1]; omega
    have zc := H.budget sub cyc
    rw [card_union_of_disjoint dis] at zc
    omega
  rw [card_sdiff_of_subset (show nb r U v ⊆ U from filter_subset _ _)]
  omega

lemma distinctStarts (o : Oriented r) (ha : 2 ≤ a) (budget : U.card + a ≤ 2*d)
    (rings : Rings r a U) (iu : i ∈ U) (cross : Cross r d a U i j) : i ≠ j := by
  rintro rfl
  obtain ⟨v,P,C,p,_,_,c,dj,eq⟩ := rings.cut iu
  obtain ⟨z,l,sz⟩ := endRoute (a:=a) (S:=U) (s:=i) ⟨v,P,C,p,c,dj,eq⟩ o ha
    ∅ (empty_subset _) (by simp)
  have := cross _ l l
  omega

/-- For an entry x choose the last eligible second entry in its opened cycle.
No other eligible predecessor can see that second entry. -/
lemma selectEntry (o : Oriented r) (ha : 2 ≤ a) (budget : U.card + a ≤ 2*d)
    (le : Incl q r) (rings : Rings q a U) (m : Wires q U U)
    (pred : ∀ i ∈ U, q (f i) i) (xu : x ∈ U)
    (ys : Y ⊆ U) (nn : Y.Nonempty) (cross : ∀ j ∈ Y, Cross r d a U x j) :
    ∃ j ∈ Y, ∀ i ∈ Y, i ≠ j → r (f i) x → ¬ r (f i) j := by
  have diff (i) (iy : i ∈ Y) := (distinctStarts o ha budget (rings.mono le) xu (cross i iy)).symm
  obtain ⟨z,L,C,l,_,_,c,lc,eq⟩ := rings.cut xu
  have here (i) (iy : i ∈ Y) (e : r (f i) x) : i ∈ L := by
    by_contra no
    have ic := (mem_union.mp (show i ∈ L ∪ C from eq ▸ ys iy)).resolve_left no
    obtain ⟨v,B,D,b,g,sz,u,bd,rfl⟩ := c.cut ic
    have := (m.uniq g (pred _ (ys iy))).mpr rfl
    subst v
    rw [disjoint_union_right] at lc
    have route : Route r a (L ∪ D) x z := ⟨_,_,l.mono le,u.mono le,lc.2,rfl⟩
    have small := ((cross i iy).flip.short o ha budget (b.mono le) route
      (disjoint_union_right.mpr ⟨lc.1.symm,bd⟩) (by rw [eq,union_left_comm]) (le g) e).1
    omega
  by_cases some : ∃ i ∈ Y, r (f i) x
  case neg =>
    obtain ⟨i,iy⟩ := nn
    exact ⟨i,iy,fun j jy _ e => (some ⟨j,jy,e⟩).elim⟩
  let ok (K : Finset V) := ∃ j ∈ Y, r (f j) x ∧ ∃ T, Chain q x (f j) K ∧
    Chain q j z T ∧ Disjoint K T ∧ L = K ∪ T
  have base : (L.powerset.filter ok).Nonempty := by
    obtain ⟨i,iy,e⟩ := some
    obtain ⟨v,K,T,k,g,p,dj,un⟩ := l.split (here i iy e) (diff i iy)
    have := (m.uniq g (pred _ (ys iy))).mpr rfl
    subst v
    exact ⟨K,mem_filter.mpr ⟨mem_powerset.mpr (by rw [un]; exact subset_union_left),
      i,iy,e,T,k,p,dj,un⟩⟩
  obtain ⟨K,mem,best⟩ := exists_max_image _ card base
  obtain ⟨j,jy,back,T,k,p,dj,un⟩ := (mem_filter.mp mem).2
  rw [un,disjoint_union_left] at lc
  have route : Route r a (T ∪ C) j z := ⟨_,_,p.mono le,c.mono le,lc.2,rfl⟩
  have edge := le (pred _ (ys jy))
  obtain ⟨_,h,N,t,kn,cover,small⟩ := (cross j jy).short o ha budget (k.mono le) route
    (disjoint_union_right.mpr ⟨dj,lc.1⟩) (by rw [eq,un,union_assoc]) back edge
  refine ⟨j,jy,?_⟩
  intro i iy ne ix ij
  have ik : i ∈ K := by
    have hi := here i iy ix
    rw [un] at hi
    by_contra no
    obtain ⟨v,M,B,b,g,u,mb,rfl⟩ := p.split ((mem_union.mp hi).resolve_left no) ne
    have := (m.uniq g (pred _ (ys iy))).mpr rfl
    subst v
    rw [disjoint_union_right] at dj
    have un' : L = (K ∪ M) ∪ B := by rw [un,union_assoc]
    have sz := best (K ∪ M) (mem_filter.mpr ⟨mem_powerset.mpr
      (by rw [un']; exact subset_union_left),i,iy,ix,B,k.cat (pred _ (ys jy)) b dj.1,u,
      disjoint_union_left.mpr ⟨dj.2,mb⟩,un'⟩)
    rw [card_union_of_disjoint dj.1] at sz
    have := b.pos
    omega
  have one : Route r a U x h := cover.symm ▸ t.pre (k.mono le) edge kn
  obtain ⟨v,M,B,b,g,u,mb,splitK⟩ := k.split ik (diff i iy)
  have := (m.uniq g (pred _ (ys iy))).mpr rfl
  subst v
  have rot : Chain r i (f i) K := by
    rw [splitK,union_comm]
    exact (u.mono le).cat back (b.mono le) mb.symm
  have two : Route r a U i h := cover.symm ▸ t.pre rot ij kn
  exact (not_lt.mpr (cross i iy h one two)) small

end

section

variable {A Y : Finset V} {f : V → V}

/-- Remove one entry of each kind. Every remaining predecessor misses at
least one of the two removed points, so the strict bound goes down by one. -/
lemma discard (k : ℕ) (au : A ⊆ U) (yu : Y ⊆ U) (dj : Disjoint A Y)
    (ak : k < A.card) (yk : k < Y.card)
    (miss : ∀ i ∈ Y, ∀ T ⊆ U, (∀ z ∈ T, ¬ r (f i) z) → T.card < k)
    (pick : ∀ x ∈ A, ∀ B ⊆ Y, B.Nonempty →
      ∃ j ∈ B, ∀ i ∈ B, i ≠ j → r (f i) x → ¬ r (f i) j) : False := by
  induction k generalizing A Y U with
  | zero =>
    obtain ⟨i,iy⟩ := card_pos.mp yk
    exact Nat.not_lt_zero _ (miss i iy ∅ (empty_subset _) (by simp))
  | succ k ih =>
    obtain ⟨x,xa⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨j,jy,sel⟩ := pick x xa Y Subset.rfl (card_pos.mp (by omega))
    let R := U \ {x,j}
    have left : A.erase x ⊆ R := by
      intro v m
      obtain ⟨ne,va⟩ := mem_erase.mp m
      have nj : v ≠ j := fun eq => disjoint_left.mp dj va (eq.symm ▸ jy)
      exact mem_sdiff.mpr ⟨au va,by simp [ne,nj]⟩
    have right : Y.erase j ⊆ R := by
      intro v m
      obtain ⟨ne,vy⟩ := mem_erase.mp m
      have nx : v ≠ x := fun eq => disjoint_left.mp dj.symm vy (eq.symm ▸ xa)
      exact mem_sdiff.mpr ⟨yu vy,by simp [ne,nx]⟩
    apply ih left right (disjoint_of_subset_left (erase_subset _ _)
      (disjoint_of_subset_right (erase_subset _ _) dj))
    · have := card_erase_add_one xa; omega
    · have := card_erase_add_one jy; omega
    · intro i m T sub none
      obtain ⟨ne,iy⟩ := mem_erase.mp m
      have extra : ∃ v ∈ U, v ∉ T ∧ ¬ r (f i) v := by
        by_cases e : r (f i) x
        · exact ⟨j,yu jy,fun jt => (mem_sdiff.mp (sub jt)).2 (by simp),sel i iy ne e⟩
        exact ⟨x,au xa,fun xt => (mem_sdiff.mp (sub xt)).2 (by simp),e⟩
      obtain ⟨v,vu,nv,no⟩ := extra
      have b := miss i iy (insert v T) (insert_subset vu (sub.trans sdiff_subset)) (by
        intro z hz
        rcases mem_insert.mp hz with rfl|m
        · exact no
        exact none z m)
      rw [card_insert_of_notMem nv] at b
      omega
    · exact fun v m B sub => pick v (mem_of_mem_erase m) B (sub.trans (erase_subset _ _))

lemma impossible [Nonempty V] (o : Oriented r) (ha : 2 ≤ a)
    (budget : U.card + a ≤ 2*d) (rings : Rings r a U)
    (au : A ⊆ U) (yu : Y ⊆ U)
    (ac : d-a+2 ≤ A.card) (yc : d-a+2 ≤ Y.card)
    (cross : ∀ x ∈ A, ∀ j ∈ Y, Cross r d a U x j)
    (bound : ∀ q, Incl q r → Rings q a U → Wires q U U →
      ∀ j ∈ Y, ∀ v, q v j → (U \ nb r U v).card ≤ d-a) : False := by
  have dj : Disjoint A Y := disjoint_left.mpr fun x xa xy =>
    distinctStarts o ha budget rings (au xa) (cross x xa x xy) rfl
  obtain ⟨q,le,c,m⟩ := rings.wire
  have onto : ∀ j ∈ U, ∃ v, q v j := fun _ hj => m.onto rfl hj
  choose! f pred using onto
  refine discard (r:=r) (f:=f) (d-a+1) au yu dj (by omega) (by omega) ?_ ?_
  · intro i iy T sub none
    have inc : T ⊆ U \ nb r U (f i) := fun z zt =>
      mem_sdiff.mpr ⟨sub zt,fun e => none z zt (mem_nb.mp e).2⟩
    exact Nat.lt_succ_of_le ((card_le_card inc).trans (bound q le c m i iy _ (pred _ (yu iy))))
  intro x xa B by' nn
  exact selectEntry (f:=f) o ha budget le c m pred (au xa) (by'.trans yu) nn
    fun j jb => cross x xa j (by' jb)

lemma pathBound [Fintype V] [Nonempty V] (o : Oriented r) (deg : Dense r d)
    (strong : ∀ i j, Relation.ReflTransGen r i j)
    (bound : ∀ ⦃s h S⦄, Chain r s h S → S.card ≤ 2*d) : False := by
  obtain ⟨i,hi,large,cap⟩ := threshold o deg bound
  have ha : 2 ≤ i+1 := by omega
  obtain ⟨W,H⟩ := hub large cap
  obtain ⟨P,U,s,h,g⟩ := getReturn o deg ha H
  have size := live strong H g cap
  have budget := H.budget g.sub g.rings
  obtain ⟨F,x,y,p,af,fw,hit⟩ := outside cap H g
  have cy := degreeSum deg hit
  have ch := degreeSum deg (v:=h) (P:=P) (U:=U) (fun _ e => g.all ▸ H.shut g.route e)
  have fy := secondFew o ha cap g p fw
  have fh := homeFew o ha H g
  apply impossible (A:=nb r U y) (Y:=nb r U h) o ha budget g.rings
    (filter_subset _ _) (filter_subset _ _) (by omega) (by omega)
  · intro b by' j jh v one two
    exact common cap deg H g p fw af (mem_nb.mp by').2 (mem_nb.mp jh).2 one two
  intro q le c m j jh v e
  exact missed deg H g le c m (mem_nb.mp jh).1 (mem_nb.mp jh).2 e

end

/-! ### Passing to a terminal strongly connected component -/

section
variable [Fintype V] [Nonempty V]

/-- A minimum reachable set is closed under outgoing arcs. From any vertex
in this set the reachable set can only shrink, hence must be the same. -/
lemma terminal (r : V → V → Prop) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ x ∈ S, ∀ y, r x y → y ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen r x y := by
  let reach (x : V) := univ.filter (Relation.ReflTransGen r x)
  have mem (x y : V) : y ∈ reach x ↔ Relation.ReflTransGen r x y := by
    simp [reach]
  obtain ⟨s, _, least⟩ := exists_min_image univ (fun x => (reach x).card) univ_nonempty
  refine ⟨reach s, ⟨s, (mem s s).mpr .refl⟩, ?_, ?_⟩
  · intro x hx y e
    exact (mem s y).mpr (((mem s x).mp hx).tail e)
  · intro x hx y hy
    have sub : reach x ⊆ reach s := fun z hz =>
      (mem s z).mpr (((mem s x).mp hx).trans ((mem x z).mp hz))
    have eq := eq_of_subset_of_card_le sub (least x (mem_univ x))
    exact (mem x y).mp (eq.symm ▸ hy)

end

/-- Lift a walk in a forward-closed set, retaining its two endpoints. -/
lemma liftReach (closed : ∀ x ∈ S, ∀ y, r x y → y ∈ S)
    (u v : ↥S) (p : Relation.ReflTransGen r u.val v.val) :
    Relation.ReflTransGen (fun i j : ↥S => r i.val j.val) u v := by
  let q (i j : ↥S) := r i.val j.val
  have lift (z : V) (h : Relation.ReflTransGen r u.val z) :
      ∃ w : ↥S, w.val = z ∧ Relation.ReflTransGen q u w := by
    induction h with
    | refl => exact ⟨u, rfl, .refl⟩
    | @tail x y _ e ih =>
      obtain ⟨w, rfl, hw⟩ := ih
      exact ⟨⟨y, closed w.val w.property y e⟩, rfl, hw.tail e⟩
  obtain ⟨w, hw, walk⟩ := lift v.val p
  exact (Subtype.ext hw : w = v) ▸ walk

/-- Each original out-neighbour has a representative in the induced graph. -/
lemma restrictDense [Fintype V] (deg : Dense r d)
    (closed : ∀ x ∈ S, ∀ y, r x y → y ∈ S) :
    Dense (fun i j : ↥S => r i.val j.val) d := by
  intro x
  let q (i j : ↥S) := r i.val j.val
  have sub : nb r univ x.val ⊆ (nb q univ x).image Subtype.val := by
    intro y hy
    have e := (mem_nb.mp hy).2
    exact mem_image.mpr ⟨⟨y, closed x.val x.property y e⟩, mem_nb.mpr ⟨mem_univ _, e⟩, rfl⟩
  exact (deg x.val).trans ((card_le_card sub).trans card_image_le)

theorem longPath [Fintype V] [Nonempty V] (G : Digraph V)
    (o : Oriented G.Adj) (deg : Dense G.Adj d) :
    HasDirectedPathOfLength G (2 * d) := by
  obtain ⟨S, ne, closed, conn⟩ := terminal G.Adj
  let : Nonempty ↥S := ⟨⟨ne.choose, ne.choose_spec⟩⟩
  let H : Digraph ↥S := ⟨fun i j => G.Adj i.val j.val⟩
  have oriented : Oriented H.Adj := by
    intro i j e
    exact o (x := i.val) (y := j.val) e
  have strong (i j : ↥S) : Relation.ReflTransGen H.Adj i j :=
    liftReach closed i j (conn i.val i.property j.val j.property)
  have path : HasDirectedPathOfLength H (2 * d) := by
    by_contra no
    apply pathBound oriented (restrictDense deg closed) strong
    intro s h T p
    exact le_of_not_gt fun ht => no (p.long ht)
  obtain ⟨p, inj, arcs⟩ := path
  exact ⟨Subtype.val ∘ p, Subtype.val_injective.comp inj, arcs⟩

end TerminalRoutes

open TerminalRoutes

theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2.H2 := by
  intro V _ _ G _ k hor hk _
  apply longPath G (fun x y => hor x y)
  intro x
  have eq : nb G.Adj univ x = univ.filter (fun y => G.Adj x y) := by ext; simp
  rw [eq]
  exact hk x
