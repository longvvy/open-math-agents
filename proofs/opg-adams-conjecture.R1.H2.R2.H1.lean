-- Credit: @longvvy
import OMAReductions.R_opg_adams_conjecture_R1_H2_R2

namespace OMA.P_opg_adams_R1_H2_R2_H1

open OMA.S_opg_adams_conjecture (cycles)

section Lemmas

variable {α : Type*}

/-- arcs of the path through the list `L` -/
def path (L : List α) : List (α × α) := L.zip L.tail

/-- last element of the list `x :: r` -/
def lastOf : α → List α → α
  | x, [] => x
  | _, c :: r => lastOf c r

@[simp] theorem lastOf_nil (x : α) : lastOf x [] = x := rfl
@[simp] theorem lastOf_cons (x c : α) (r : List α) : lastOf x (c :: r) = lastOf c r := rfl

theorem lastOf_concat : ∀ (l : List α) (x e : α), lastOf x (l ++ [e]) = e := by
  intro l
  induction l with
  | nil => intro x e; rfl
  | cons c l ih => intro x e; simp [ih]

theorem lastOf_append : ∀ (A : List α) (x y : α) (B : List α), lastOf x (A ++ y :: B) = lastOf y B := by
  intro A
  induction A with
  | nil => intro x y B; rfl
  | cons c A ih => intro x y B; simp [ih]

@[simp] theorem path_nil : path ([] : List α) = [] := rfl
@[simp] theorem path_single (x : α) : path [x] = [] := rfl
theorem path_cons_cons (x y : α) (t : List α) : path (x :: y :: t) = (x, y) :: path (y :: t) := rfl

theorem mem_path_fst {L : List α} {p : α × α} (h : p ∈ path L) : p.1 ∈ L := by
  obtain ⟨u, v⟩ := p
  exact (List.of_mem_zip h).1

theorem mem_path_snd {L : List α} {p : α × α} (h : p ∈ path L) : p.2 ∈ L.tail := by
  obtain ⟨u, v⟩ := p
  exact (List.of_mem_zip h).2

theorem mem_zip_app (p : α × α) : ∀ (r : List α) (x e : α),
    p ∈ (x :: r).zip (r ++ [e]) ↔ p ∈ path (x :: r) ∨ p = (lastOf x r, e) := by
  intro r
  induction r with
  | nil => intro x e; simp [path]
  | cons c r ih =>
    intro x e
    have := ih c e
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, path_cons_cons, lastOf_cons]
    rw [this]
    tauto

theorem cyc_mem (p : α × α) (x : α) (r : List α) :
    p ∈ (x :: r).zip ((x :: r).rotate 1) ↔ p ∈ path (x :: r) ∨ p = (lastOf x r, x) := by
  have hr : (x :: r).rotate 1 = r ++ [x] := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, List.rotate_cons_succ, List.rotate_zero]
  rw [hr]
  exact mem_zip_app p r x x

theorem mem_path_append (p : α × α) : ∀ (A' : List α) (x y : α) (B' : List α),
    p ∈ path (x :: (A' ++ y :: B')) ↔
      p ∈ path (x :: A') ∨ p = (lastOf x A', y) ∨ p ∈ path (y :: B') := by
  intro A'
  induction A' with
  | nil => intro x y B'; simp [path_cons_cons]
  | cons c A'' ih =>
    intro x y B'
    have := ih c y B'
    simp only [List.cons_append, path_cons_cons, List.mem_cons, lastOf_cons] at this ⊢
    rw [this]
    tauto

theorem cyc_comm (A B : List α) (hA : A ≠ []) (hB : B ≠ []) (q : α × α) :
    q ∈ (A ++ B).zip ((A ++ B).rotate 1) ↔ q ∈ (B ++ A).zip ((B ++ A).rotate 1) := by
  obtain ⟨x, A', rfl⟩ := List.exists_cons_of_ne_nil hA
  obtain ⟨y, B', rfl⟩ := List.exists_cons_of_ne_nil hB
  simp only [List.cons_append, cyc_mem, mem_path_append, lastOf_append]
  tauto

theorem chain_iff_path (D : α → α → Prop) : ∀ L : List α,
    L.IsChain D ↔ ∀ p ∈ path L, D p.1 p.2 := by
  intro L
  induction L with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y t' =>
      rw [List.isChain_cons_cons, ih, path_cons_cons]
      simp

theorem path_inj : ∀ (L1 L2 : List α), L1.Nodup → L2.Nodup → L1.head? = L2.head? →
    (∀ p, p ∈ path L1 ↔ p ∈ path L2) → L1 = L2 := by
  intro L1
  induction L1 with
  | nil =>
    intro L2 _ _ h _
    cases L2 with
    | nil => rfl
    | cons => simp at h
  | cons x t1 ih =>
    intro L2 n1 n2 hh hp
    cases L2 with
    | nil => simp at hh
    | cons x' t2 =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases t1 with
      | nil =>
        cases t2 with
        | nil => rfl
        | cons z t2' =>
          exfalso
          have h : (x, z) ∈ path (x :: z :: t2') := by simp [path_cons_cons]
          have := (hp _).mpr h
          simp at this
      | cons y t1' =>
        cases t2 with
        | nil =>
          exfalso
          have h : (x, y) ∈ path (x :: y :: t1') := by simp [path_cons_cons]
          have := (hp _).mp h
          simp at this
        | cons z t2' =>
          have hxy : (x, y) ∈ path (x :: z :: t2') := (hp _).mp (by simp [path_cons_cons])
          have hyz : y = z := by
            rw [path_cons_cons] at hxy
            rcases List.mem_cons.mp hxy with h | h
            · exact (Prod.mk.inj h).2
            · exfalso
              exact (List.nodup_cons.mp n2).1 (mem_path_fst h)
          subst hyz
          have n1' := (List.nodup_cons.mp n1).2
          have n2' := (List.nodup_cons.mp n2).2
          have hp' : ∀ p, p ∈ path (y :: t1') ↔ p ∈ path (y :: t2') := by
            intro p
            constructor
            · intro h
              have h1 : p ∈ path (x :: y :: t1') := by
                rw [path_cons_cons]; exact List.mem_cons_of_mem _ h
              have h2 := (hp p).mp h1
              rw [path_cons_cons] at h2
              rcases List.mem_cons.mp h2 with h3 | h3
              · exfalso
                subst h3
                exact (List.nodup_cons.mp n1).1 (mem_path_fst h)
              · exact h3
            · intro h
              have h1 : p ∈ path (x :: y :: t2') := by
                rw [path_cons_cons]; exact List.mem_cons_of_mem _ h
              have h2 := (hp p).mpr h1
              rw [path_cons_cons] at h2
              rcases List.mem_cons.mp h2 with h3 | h3
              · exfalso
                subst h3
                exact (List.nodup_cons.mp n2).1 (mem_path_fst h)
              · exact h3
          have := ih (y :: t2') n1' n2' rfl hp'
          rw [this]

theorem exists_split (a b : α) : ∀ (L : List α), (a, b) ∈ path L →
    ∃ u w, L = u ++ a :: b :: w := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons x t ih =>
    cases t with
    | nil => intro h; simp at h
    | cons y t' =>
      intro h
      rw [path_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        subst h1; subst h2
        exact ⟨[], t', rfl⟩
      · obtain ⟨u, w, hu⟩ := ih h
        exact ⟨x :: u, w, by rw [hu]; rfl⟩

theorem exists_rot (L0 : List α) (a b : α) (hnd : L0.Nodup) (hlen : 3 ≤ L0.length)
    (h : (a, b) ∈ L0.zip (L0.rotate 1)) :
    ∃ l : List α, l ≠ [] ∧ (b :: (l ++ [a])).Nodup ∧
      ∀ q, q ∈ (b :: (l ++ [a])).zip ((b :: (l ++ [a])).rotate 1) ↔
        q ∈ L0.zip (L0.rotate 1) := by
  obtain ⟨x, r, rfl⟩ : ∃ x r, L0 = x :: r := by
    cases L0 with
    | nil => simp at hlen
    | cons x r => exact ⟨x, r, rfl⟩
  rw [cyc_mem] at h
  rcases h with hpath | hclose
  · obtain ⟨u, w, hu⟩ := exists_split a b _ hpath
    have hL0 : x :: r = (u ++ [a]) ++ (b :: w) := by rw [hu]; simp
    have hL : b :: ((w ++ u) ++ [a]) = (b :: w) ++ (u ++ [a]) := by simp
    refine ⟨w ++ u, ?_, ?_, ?_⟩
    · intro hwu
      have hlen' : (x :: r).length = u.length + w.length + 2 := by rw [hu]; simp; omega
      have h1 : w.length + u.length = 0 := by
        have := congrArg List.length hwu
        simpa using this
      omega
    · rw [hL]
      have hp : ((b :: w) ++ (u ++ [a])).Perm ((u ++ [a]) ++ (b :: w)) := List.perm_append_comm
      rw [hp.nodup_iff, ← hL0]
      exact hnd
    · intro q
      rw [hL, hL0]
      exact (cyc_comm (b :: w) (u ++ [a]) (by simp) (by simp) q)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hclose
    have hr : r ≠ [] := by
      intro hr; subst hr; simp at hlen
    obtain ⟨l, e, hle⟩ : ∃ l e, r = l ++ [e] := by
      rcases List.eq_nil_or_concat r with h | ⟨l, e, h⟩
      · exact absurd h hr
      · exact ⟨l, e, by rw [h, List.concat_eq_append]⟩
    subst hle
    rw [lastOf_concat] at h1
    subst h1
    subst h2
    refine ⟨l, ?_, hnd, fun q => Iff.rfl⟩
    intro hl; subst hl
    simp at hlen

end Lemmas

/-- the cycle arc set attached to a return path -/
def Phi {n : ℕ} (a b : Fin n) (l : List (Fin n)) : Finset (Fin n × Fin n) :=
  ((b :: (l ++ [a])).zip ((b :: (l ++ [a])).rotate 1)).toFinset

theorem ab_not_path {n : ℕ} (a b : Fin n) (l : List (Fin n)) (hnd : (b :: (l ++ [a])).Nodup) :
    (a, b) ∉ path (b :: (l ++ [a])) := by
  intro h
  have := mem_path_snd h
  exact (List.nodup_cons.mp hnd).1 this

theorem main : OMA.R_opg_adams_conjecture_R1_H2_R2.H1 := by
  intro n D a b hne hDab
  symm
  refine Set.ncard_congr (fun l _ => Phi a b l) ?_ ?_ ?_
  · rintro l ⟨hl0, hnd, hch⟩
    refine ⟨⟨b :: (l ++ [a]), hnd, ?_, ?_, rfl⟩, ?_⟩
    · have : 0 < l.length := List.length_pos_iff.mpr hl0
      simp
      omega
    · intro p hp
      rcases (cyc_mem p b (l ++ [a])).mp hp with h | h
      · exact Or.inl ((chain_iff_path D _).mp hch p h)
      · rw [lastOf_concat] at h
        subst h
        exact Or.inr ⟨rfl, rfl⟩
    · rintro ⟨L', hn', hlen', harcs', hC⟩
      have hmem : (a, b) ∈ Phi a b l := by
        simp only [Phi, List.mem_toFinset]
        rw [cyc_mem, lastOf_concat]
        exact Or.inr rfl
      rw [hC] at hmem
      exact hDab (harcs' _ (List.mem_toFinset.mp hmem))
  · rintro l1 l2 ⟨_, hnd1, _⟩ ⟨_, hnd2, _⟩ heq
    have key : ∀ p, p ∈ (b :: (l1 ++ [a])).zip ((b :: (l1 ++ [a])).rotate 1) ↔
        p ∈ (b :: (l2 ++ [a])).zip ((b :: (l2 ++ [a])).rotate 1) := by
      intro p
      have := Finset.ext_iff.mp heq p
      simpa only [Phi, List.mem_toFinset] using this
    have hpath : ∀ p, p ∈ path (b :: (l1 ++ [a])) ↔ p ∈ path (b :: (l2 ++ [a])) := by
      intro p
      constructor
      · intro h
        have h1 := (key p).mp ((cyc_mem p b (l1 ++ [a])).mpr (Or.inl h))
        rcases (cyc_mem p b (l2 ++ [a])).mp h1 with h2 | h2
        · exact h2
        · exfalso
          rw [lastOf_concat] at h2
          subst h2
          exact ab_not_path a b l1 hnd1 h
      · intro h
        have h1 := (key p).mpr ((cyc_mem p b (l2 ++ [a])).mpr (Or.inl h))
        rcases (cyc_mem p b (l1 ++ [a])).mp h1 with h2 | h2
        · exact h2
        · exfalso
          rw [lastOf_concat] at h2
          subst h2
          exact ab_not_path a b l2 hnd2 h
    have := path_inj _ _ hnd1 hnd2 rfl hpath
    simpa using this
  · rintro C ⟨⟨L0, hnd0, hlen0, harcs0, hC0⟩, hCD⟩
    subst hC0
    have hbad : ∃ p ∈ L0.zip (L0.rotate 1), ¬ D p.1 p.2 := by
      by_contra hcon
      push_neg at hcon
      exact hCD ⟨L0, hnd0, hlen0, hcon, rfl⟩
    obtain ⟨p, hp, hpD⟩ := hbad
    have hpab : p = (a, b) := by
      rcases harcs0 p hp with h | ⟨h1, h2⟩
      · exact absurd h hpD
      · exact Prod.ext h1 h2
    subst hpab
    obtain ⟨l, hl0, hnd, hiff⟩ := exists_rot L0 a b hnd0 hlen0 hp
    refine ⟨l, ⟨hl0, hnd, ?_⟩, ?_⟩
    · rw [chain_iff_path]
      intro q hq
      have hc : q ∈ (b :: (l ++ [a])).zip ((b :: (l ++ [a])).rotate 1) :=
        (cyc_mem q b (l ++ [a])).mpr (Or.inl hq)
      rcases harcs0 q ((hiff q).mp hc) with h | ⟨h1, h2⟩
      · exact h
      · exfalso
        have := mem_path_snd hq
        rw [h2] at this
        exact (List.nodup_cons.mp hnd).1 this
    · ext q
      simp only [Phi, List.mem_toFinset]
      exact hiff q

end OMA.P_opg_adams_R1_H2_R2_H1

theorem OMA.solution : OMA.R_opg_adams_conjecture_R1_H2_R2.H1 :=
  OMA.P_opg_adams_R1_H2_R2_H1.main
