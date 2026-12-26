import OMAReductions.R_reversible_3_states_3_symbols_R1
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Tactic

-- Step reversible-3-states-3-symbols.R1.H1
-- Credit: @longvvy

/-!
# Universal Cyclic Tag System for `reversible-3-states-3-symbols.R1.H1`

We construct a fixed cyclic tag program `P : List (List Bool)` and a computable
compiler `f : Nat.Partrec.Code → List Bool × List Bool` such that, for every
code `e`, `0 ∈ e.eval 0` iff `(f e).1` halts in `P` and `1 ∈ e.eval 0` iff
`(f e).2` halts in `P`.

Pipeline:
1. Universal partial recursive function checking `target ∈ e.eval 0` via
   `Nat.Partrec.Code.evaln`.
2. Mathlib's built-in compilation chain:
   `Partrec` → `Turing.ToPartrec.Code` → `TM2` → `TM1` → binary `TM1` →
   binary `TM0` restricted to its finite reachable support `Fin Q`.
3. Binary `TM0` → 2-counter shift machine (`(s, l, r)` with multiply/divide by 2).
4. 2-counter shift machine → 2-tag system (Cocke–Minsky parity-shift encoding).
5. 2-tag system → cyclic tag system with stop phase `0` (Cook's one-hot encoding).
-/

namespace OMA.Rev33H1

open Relation StateTransition Turing

/-! ## Section 1: State-transition and halting helpers -/

lemma eval_dom_iff_exists_iterate_none {α : Type*} (f : α → Option α) (a : α) :
    (StateTransition.eval f a).Dom ↔
      ∃ t : ℕ, (fun o : Option α => o.bind f)^[t] (some a) = none := by
  let F : Option α → Option α := fun o => o.bind f
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp h
    obtain ⟨hreach, hnone⟩ := StateTransition.mem_eval.mp hb
    clear h hb
    induction hreach using ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨1, hnone⟩
    | @head x y hxy _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      change F^[t] (f x) = none
      rw [Option.mem_def.mp hxy]
      exact ht
  · rintro ⟨t, ht⟩
    induction t generalizing a with
    | zero => cases ht
    | succ t ih =>
      rw [Function.iterate_succ_apply] at ht
      change F^[t] (f a) = none at ht
      cases hfa : f a with
      | none =>
        exact Part.dom_iff_mem.mpr ⟨a, StateTransition.mem_eval.mpr ⟨ReflTransGen.refl, hfa⟩⟩
      | some c =>
        rw [hfa] at ht
        obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp (ih c ht)
        obtain ⟨hreach, hnone⟩ := StateTransition.mem_eval.mp hb
        exact Part.dom_iff_mem.mpr
          ⟨b, StateTransition.mem_eval.mpr ⟨ReflTransGen.head hfa hreach, hnone⟩⟩

lemma respects_comp {α β γ : Type*} {f : α → Option α} {g : β → Option β} {h : γ → Option γ}
    {R₁ : α → β → Prop} {R₂ : β → γ → Prop}
    (h₁ : Respects f g R₁) (h₂ : Respects g h R₂) :
    Respects f h (fun a c => ∃ b, R₁ a b ∧ R₂ b c) := by
  rintro a c ⟨b, hab, hbc⟩
  have h1 := h₁ hab
  cases hfa : f a with
  | none =>
    rw [hfa] at h1
    have h2 := h₂ hbc
    rw [h1] at h2
    exact h2
  | some a' =>
    rw [hfa] at h1
    obtain ⟨b', ha'b', hbb'⟩ := h1
    obtain ⟨c', hb'c', hcc'⟩ := StateTransition.tr_reaches₁ h₂ hbc hbb'
    exact ⟨c', ⟨b', ha'b', hb'c'⟩, hcc'⟩

/-! ## Section 2: Cyclic tag simulation of a 2-tag system -/

/-- One step of a 2-tag system with alphabet `α` and partial production rule `R`. -/
def tag2Step {α : Type*} (R : α → Option (List α)) : List α → Option (List α)
  | a :: _ :: rest => (R a).map (fun prod => rest ++ prod)
  | _ => none

/-- Cyclic tag step matching `H1` exactly. -/
def ctStep (P : List (List Bool)) (s : ℕ × List Bool) : Option (ℕ × List Bool) :=
  match s.2 with
  | [] => none
  | b :: w =>
      if b = true ∧ s.1 = 0 then none
      else some ((s.1 + 1) % (P.length + 1), if b then w ++ P.getD (s.1 - 1) [] else w)

/-- Accumulated appendants while stepping through a block `l` starting at phase `p ≥ 1`. -/
def ctAppends (P : List (List Bool)) : ℕ → List Bool → List Bool
  | _, [] => []
  | p, b :: l => (if b then P.getD (p - 1) [] else []) ++ ctAppends P (p + 1) l

lemma ctAppends_eq_nil_of_getD_nil (P : List (List Bool)) :
    ∀ (p : ℕ) (l : List Bool),
      (∀ k, p ≤ k → P.getD (k - 1) [] = []) → ctAppends P p l = []
  | _, [], _ => rfl
  | p, b :: l, h => by
    simp only [ctAppends, h p le_rfl, ite_self, List.nil_append]
    exact ctAppends_eq_nil_of_getD_nil P (p + 1) l (fun k hk => h k (by omega))

lemma ctAppends_ofFn_eq (P : List (List Bool)) (K : ℕ) (a : Fin K) :
    ∀ (m : ℕ) (_hm : m ≤ K),
      ctAppends P (K - m + 1) (List.ofFn (fun j : Fin m => decide (K - m + j.val = a.val))) =
        if K - m ≤ a.val then P.getD a.val [] else []
  | 0, _ => by
    have : ¬ K ≤ a.val := Nat.not_le.mpr a.isLt
    simp [ctAppends, this]
  | m + 1, hm => by
    rw [List.ofFn_succ, ctAppends]
    have hsub : K - (m + 1) + 1 = K - m := by omega
    have hshift : ∀ j : Fin m, K - (m + 1) + j.succ.val = K - m + j.val := by
      intro j; simp [Fin.val_succ]; omega
    simp only [Fin.val_zero, Nat.add_zero, hsub]
    have hcongr : List.ofFn (fun j : Fin m => decide (K - (m + 1) + j.succ.val = a.val)) =
        List.ofFn (fun j : Fin m => decide (K - m + j.val = a.val)) := by
      congr 1; funext j; rw [hshift j]
    rw [hcongr, ctAppends_ofFn_eq P K a m (by omega)]
    by_cases h1 : K - (m + 1) = a.val
    · have h2 : ¬ K - m ≤ a.val := by omega
      have h4 : K - m - 1 = a.val := by omega
      simp [h1, h2, h4]
    · by_cases h2 : K - m ≤ a.val
      · have h3 : K - (m + 1) ≤ a.val := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ K - (m + 1) ≤ a.val := by omega
        simp [h1, h2, h3]

lemma ctStep_run_block (P : List (List Bool)) :
    ∀ (l : List Bool) (p : ℕ) (tail : List Bool),
      l ≠ [] → 1 ≤ p → p + l.length ≤ P.length + 1 →
      Reaches₁ (ctStep P) (p, l ++ tail)
        ((p + l.length) % (P.length + 1), tail ++ ctAppends P p l)
  | [], _, _, hne, _, _ => (hne rfl).elim
  | [b], p, tail, _, hp, hlen => by
    refine TransGen.single ?_
    have hp0 : p ≠ 0 := by omega
    simp only [List.singleton_append, List.length_singleton, ctAppends, List.append_nil,
      ctStep, hp0, and_false, ↓reduceIte, Option.mem_def, Option.some.injEq, Prod.mk.injEq,
      true_and]
    cases b <;> simp
  | b :: c :: l', p, tail, _, hp, hlen => by
    have hp0 : p ≠ 0 := by omega
    have hstep : ctStep P (p, (b :: c :: l') ++ tail) =
        some (p + 1, (c :: l') ++ (tail ++ if b then P.getD (p - 1) [] else [])) := by
      have hmod : (p + 1) % (P.length + 1) = p + 1 := by
        apply Nat.mod_eq_of_lt
        simp only [List.length_cons] at hlen
        omega
      simp only [List.cons_append, ctStep, hp0, and_false, ↓reduceIte, hmod, Option.some.injEq,
        Prod.mk.injEq, true_and]
      cases b <;> simp [List.append_assoc]
    have ih := ctStep_run_block P (c :: l') (p + 1)
      (tail ++ if b then P.getD (p - 1) [] else [])
      (List.cons_ne_nil _ _) (by omega)
      (by simp only [List.length_cons] at hlen ⊢; omega)
    refine TransGen.head hstep ?_
    have hlen_eq : p + 1 + (c :: l').length = p + (b :: c :: l').length := by
      simp only [List.length_cons]; omega
    rw [hlen_eq, List.append_assoc] at ih
    exact ih

section Tag2ToCT

variable {K : ℕ} (R : Fin K → Option (List (Fin K)))

/-- One-hot encoding of a 2-tag symbol into `K + 1` bits. Halting symbols have bit 0 set. -/
def encSym (i : Fin K) : List Bool :=
  match R i with
  | none => true :: List.replicate K false
  | some _ => false :: List.ofFn (fun j : Fin K => decide (j = i))

lemma encSym_length (i : Fin K) : (encSym R i).length = K + 1 := by
  unfold encSym
  cases R i <;> simp

/-- Encode a 2-tag word as a bit list. -/
def encWord (q : List (Fin K)) : List Bool :=
  q.flatMap (encSym R)

/-- Cyclic tag program simulating 2-tag system `R` with period `2 * (K + 1)`. -/
def ctProg : List (List Bool) :=
  List.ofFn (fun i : Fin K => match R i with | none => [] | some prod => encWord R prod)
    ++ List.replicate (K + 1) []

lemma ctProg_length : (ctProg R).length = 2 * K + 1 := by
  simp [ctProg]; omega

lemma ctProg_getD_lt (i : Fin K) :
    (ctProg R).getD i.val [] =
      match R i with | none => [] | some prod => encWord R prod := by
  rw [ctProg, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [i.isLt])]
  simp

lemma ctProg_getD_ge {n : ℕ} (hn : K ≤ n) : (ctProg R).getD n [] = [] := by
  rw [ctProg, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hn])]
  by_cases h : n - K < K + 1
  · simp [h]
  · simp [h]

lemma tag2_to_ct_step (hK : 0 < K) {q q' : List (Fin K)} (hstep : tag2Step R q = some q') :
    Reaches₁ (ctStep (ctProg R)) (0, encWord R q) (0, encWord R q') := by
  rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · cases hstep
  · cases hstep
  · simp only [tag2Step, Option.map_eq_some_iff] at hstep
    obtain ⟨prod, hRa, rfl⟩ := hstep
    have hP : (ctProg R).length + 1 = 2 * (K + 1) := by rw [ctProg_length]; omega
    have hencA : encSym R a = false :: List.ofFn (fun j : Fin K => decide (j = a)) := by
      simp [encSym, hRa]
    have h0 : ctStep (ctProg R) (0, encWord R (a :: b :: rest)) =
        some (1, List.ofFn (fun j : Fin K => decide (j = a)) ++
          (encSym R b ++ encWord R rest)) := by
      have hmod1 : (0 + 1) % ((ctProg R).length + 1) = 1 := by
        rw [hP]; apply Nat.mod_eq_of_lt; omega
      simp only [encWord, List.flatMap_cons, hencA, List.cons_append, List.append_assoc,
        ctStep, hmod1]
      rfl
    have hne1 : List.ofFn (fun j : Fin K => decide (j = a)) ≠ [] := by
      intro heq
      have := congr_arg List.length heq
      simp at this
      omega
    have hblk1 := ctStep_run_block (ctProg R)
      (List.ofFn (fun j : Fin K => decide (j = a))) 1
      (encSym R b ++ encWord R rest) hne1 (by omega)
      (by rw [hP, List.length_ofFn]; omega)
    have hmodK1 : (1 + (List.ofFn (fun j : Fin K => decide (j = a))).length) %
        ((ctProg R).length + 1) = K + 1 := by
      rw [hP, List.length_ofFn, show 1 + K = K + 1 by omega]
      apply Nat.mod_eq_of_lt; omega
    have happ1 : ctAppends (ctProg R) 1 (List.ofFn (fun j : Fin K => decide (j = a))) =
        encWord R prod := by
      have hspec := ctAppends_ofFn_eq (ctProg R) K a K le_rfl
      simp only [Nat.sub_self, Nat.zero_add, Nat.zero_le, ↓reduceIte] at hspec
      have hcongr : List.ofFn (fun j : Fin K => decide (j = a)) =
          List.ofFn (fun j : Fin K => decide (j.val = a.val)) := by
        congr 1; funext j; exact decide_eq_decide.mpr Fin.ext_iff
      rw [hcongr, hspec, ctProg_getD_lt R a, hRa]
    rw [hmodK1, happ1] at hblk1
    have hne2 : encSym R b ≠ [] := by
      intro heq
      have := congr_arg List.length heq
      rw [encSym_length] at this
      simp at this
    have hblk2 := ctStep_run_block (ctProg R) (encSym R b) (K + 1)
      (encWord R rest ++ encWord R prod) hne2 (by omega)
      (by rw [hP, encSym_length]; omega)
    have hmod0 : (K + 1 + (encSym R b).length) % ((ctProg R).length + 1) = 0 := by
      rw [hP, encSym_length, show K + 1 + (K + 1) = 2 * (K + 1) by omega, Nat.mod_self]
    have happ2 : ctAppends (ctProg R) (K + 1) (encSym R b) = [] :=
      ctAppends_eq_nil_of_getD_nil (ctProg R) (K + 1) (encSym R b)
        (fun k hk => ctProg_getD_ge R (by omega))
    rw [hmod0, happ2, List.append_nil] at hblk2
    have hword : encWord R (rest ++ prod) = encWord R rest ++ encWord R prod :=
      List.flatMap_append
    rw [List.append_assoc] at hblk1
    rw [← hword] at hblk1 hblk2
    exact TransGen.head h0 (hblk1.trans hblk2)

lemma tag2_to_ct_reaches₁ (hK : 0 < K) {q q' : List (Fin K)}
    (h : Reaches₁ (tag2Step R) q q') :
    Reaches₁ (ctStep (ctProg R)) (0, encWord R q) (0, encWord R q') := by
  induction h with
  | single hstep => exact tag2_to_ct_step R hK hstep
  | tail _ hstep ih => exact ih.trans (tag2_to_ct_step R hK hstep)

lemma tag2_to_ct_halt {a : Fin K} {rest : List (Fin K)} (hRa : R a = none) :
    ctStep (ctProg R) (0, encWord R (a :: rest)) = none := by
  simp [encWord, encSym, hRa, ctStep]

end Tag2ToCT

/-! ## Section 3: 2-counter shift machine to 2-tag system (Cocke–Minsky) -/

/-- Abstract 2-counter shift machine: stores state `s`, left counter `l`, right counter `r`. -/
inductive ShiftInstr (S : Type*)
  | halt
  | nop (next : S)
  | shiftL (evenNext oddNext : S) (bit : Bool)
  | shiftR (evenNext oddNext : S) (bit : Bool)

def shiftStep {S : Type*} (M : S → ShiftInstr S) : S × ℕ × ℕ → Option (S × ℕ × ℕ)
  | (s, l, r) => match M s with
    | .halt => none
    | .nop s' => some (s', l, r)
    | .shiftL s0 s1 b => some (if l % 2 = 0 then s0 else s1, l / 2, 2 * r + b.toNat)
    | .shiftR s0 s1 b => some (if r % 2 = 0 then s0 else s1, 2 * l + b.toNat, r / 2)

/-- Extract elements at even indices `0, 2, 4, ...`. -/
def evens {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evens rest

lemma evens_append_of_even {α : Type*} :
    ∀ (L₁ L₂ : List α) (n : ℕ), L₁.length = 2 * n → evens (L₁ ++ L₂) = evens L₁ ++ evens L₂
  | [], _, _, _ => rfl
  | [_], _, n, h => by simp at h; omega
  | a :: b :: L₁, L₂, n, h => by
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.cons_append, evens]
      rw [evens_append_of_even L₁ L₂ n (by simp at h; omega)]

lemma evens_replicate_pair {α : Type*} (x y : α) :
    ∀ n : ℕ, evens ((List.replicate n [x, y]).flatten) = List.replicate n x
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append, evens]
    rw [evens_replicate_pair x y n]

lemma length_replicate_pair {α : Type*} (x y : α) (n : ℕ) :
    ((List.replicate n [x, y]).flatten).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]; omega

lemma evens_replicate_even {α : Type*} (x : α) :
    ∀ n : ℕ, evens (List.replicate (2 * n) x) = List.replicate n x
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_succ, List.replicate_succ]
    simp only [evens, List.replicate_succ]
    rw [evens_replicate_even x n]

lemma evens_shifted_rep {α : Type*} (x y z : α) :
    ∀ n : ℕ, evens ([x] ++ List.replicate (2 * n) y ++ [z]) = x :: List.replicate n y
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, List.replicate_succ]
    exact congr_arg (x :: ·) (evens_shifted_rep y y z n)

lemma evens_shifted_pairs {α : Type*} (x z : α) :
    ∀ (ps : List (α × α)),
      evens ([x] ++ ps.flatMap (fun p => [p.1, p.2]) ++ [z]) = x :: ps.map Prod.snd
  | [] => rfl
  | (a, b) :: ps => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      evens, List.map_cons]
    exact congr_arg (x :: ·) (evens_shifted_pairs b z ps)

lemma length_flatMap_pair {α : Type*} (ps : List (α × α)) :
    (ps.flatMap (fun p => [p.1, p.2])).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]; omega

lemma tag2_run {α : Type*} (R : α → Option (List α)) (f : α → List α) :
    ∀ (n : ℕ) (L S : List α),
      L.length = 2 * n →
      (∀ a ∈ evens L, R a = some (f a)) →
      Reaches (tag2Step R) (L ++ S) (S ++ (evens L).flatMap f)
  | 0, [], S, _, _ => by simp [evens]; exact ReflTransGen.refl
  | 0, _ :: _, _, h, _ => by simp at h
  | n + 1, [], _, h, _ => by simp at h
  | n + 1, [_], _, h, _ => by simp at h; omega
  | n + 1, a :: b :: L, S, h, hf => by
    have hRa : R a = some (f a) := hf a (by simp [evens])
    have hstep : tag2Step R ((a :: b :: L) ++ S) = some (L ++ (S ++ f a)) := by
      simp [tag2Step, hRa, List.append_assoc]
    have ih := tag2_run R f n L (S ++ f a) (by simp at h; omega)
      (fun x hx => hf x (by simp [evens, hx]))
    simp only [evens, List.flatMap_cons]
    rw [List.append_assoc] at ih
    exact ReflTransGen.head hstep ih

lemma tag2_run₁ {α : Type*} (R : α → Option (List α)) (f : α → List α)
    {n : ℕ} (hn : 0 < n) (L S : List α)
    (hlen : L.length = 2 * n)
    (hf : ∀ a ∈ evens L, R a = some (f a)) :
    Reaches₁ (tag2Step R) (L ++ S) (S ++ (evens L).flatMap f) := by
  cases n with
  | zero => omega
  | succ n =>
    rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have hRa : R a = some (f a) := hf a (by simp [evens])
      have hstep : tag2Step R ((a :: b :: L) ++ S) = some (L ++ (S ++ f a)) := by
        simp [tag2Step, hRa, List.append_assoc]
      have ih := tag2_run R f n L (S ++ f a) (by simp at hlen; omega)
        (fun x hx => hf x (by simp [evens, hx]))
      simp only [evens, List.flatMap_cons]
      rw [List.append_assoc] at ih
      exact TransGen.head' hstep ih

/-- The 22 symbol kinds per state of the Cocke–Minsky 2-tag simulator. -/
inductive TagKind
  | A | a | B | b | Z
  | C | c | D | d | E0 | E1 | E2
  | U0 | U1 | u0 | u1 | V0 | V1 | v0 | v1 | W0 | W1
  deriving DecidableEq

def tagKindEquivFin : TagKind ≃ Fin 22 where
  toFun
    | .A => 0  | .a => 1  | .B => 2  | .b => 3  | .Z => 4
    | .C => 5  | .c => 6  | .D => 7  | .d => 8
    | .E0 => 9 | .E1 => 10 | .E2 => 11
    | .U0 => 12 | .U1 => 13 | .u0 => 14 | .u1 => 15
    | .V0 => 16 | .V1 => 17 | .v0 => 18 | .v1 => 19
    | .W0 => 20 | .W1 => 21
  invFun
    | ⟨0, _⟩ => .A  | ⟨1, _⟩ => .a  | ⟨2, _⟩ => .B  | ⟨3, _⟩ => .b  | ⟨4, _⟩ => .Z
    | ⟨5, _⟩ => .C  | ⟨6, _⟩ => .c  | ⟨7, _⟩ => .D  | ⟨8, _⟩ => .d
    | ⟨9, _⟩ => .E0 | ⟨10, _⟩ => .E1 | ⟨11, _⟩ => .E2
    | ⟨12, _⟩ => .U0 | ⟨13, _⟩ => .U1 | ⟨14, _⟩ => .u0 | ⟨15, _⟩ => .u1
    | ⟨16, _⟩ => .V0 | ⟨17, _⟩ => .V1 | ⟨18, _⟩ => .v0 | ⟨19, _⟩ => .v1
    | ⟨20, _⟩ => .W0 | ⟨21, _⟩ => .W1
    | ⟨_ + 22, h⟩ => absurd h (by omega)
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype TagKind := Fintype.ofEquiv (Fin 22) tagKindEquivFin.symm

/-- Alphabet of the 2-tag simulator: `none` is the dummy padding symbol. -/
abbrev Sym (S : Type*) := Option (S × TagKind)

section ShiftToTag2

variable {S : Type*} (M : S → ShiftInstr S)

def dest0 (s : S) : S :=
  match M s with
  | .shiftL s0 _ _ => s0
  | .shiftR s0 _ _ => s0
  | _ => s

def dest1 (s : S) : S :=
  match M s with
  | .shiftL _ s1 _ => s1
  | .shiftR _ s1 _ => s1
  | _ => s

/-- Production function `f` for non-halting symbols of the Cocke–Minsky 2-tag system. -/
def cmProd : Sym S → List (Sym S)
  | none => []
  | some (s, .A) => match M s with
      | .halt => []
      | .nop s' => [some (s', .A), none]
      | .shiftL _ _ _ => [some (s, .C)]
      | .shiftR _ _ bit =>
          [some (s, .D), some (s, .D)] ++ if bit then [some (s, .d), some (s, .d)] else []
  | some (s, .a) => match M s with
      | .halt => []
      | .nop s' => [some (s', .a), none]
      | .shiftL _ _ _ => [some (s, .c)]
      | .shiftR _ _ _ => [some (s, .d), some (s, .d), some (s, .d), some (s, .d)]
  | some (s, .B) => match M s with
      | .halt => []
      | .nop s' => [some (s', .B), none]
      | .shiftL _ _ bit =>
          [some (s, .D), some (s, .D)] ++ if bit then [some (s, .d), some (s, .d)] else []
      | .shiftR _ _ _ => [some (s, .C)]
  | some (s, .b) => match M s with
      | .halt => []
      | .nop s' => [some (s', .b), none]
      | .shiftL _ _ _ => [some (s, .d), some (s, .d), some (s, .d), some (s, .d)]
      | .shiftR _ _ _ => [some (s, .c)]
  | some (s, .Z) => match M s with
      | .halt => []
      | .nop s' => [some (s', .Z), none]
      | .shiftL _ _ _ => [some (s, .E0), some (s, .E1), some (s, .E2)]
      | .shiftR _ _ _ => [some (s, .E0), some (s, .E1), some (s, .E2)]
  | some (s, .C) => match M s with
      | .shiftL _ _ _ => [some (s, .U0), some (s, .U1)]
      | .shiftR _ _ _ => [some (s, .V0), some (s, .V1)]
      | _ => []
  | some (s, .c) => match M s with
      | .shiftL _ _ _ => [some (s, .u0), some (s, .u1)]
      | .shiftR _ _ _ => [some (s, .v0), some (s, .v1)]
      | _ => []
  | some (s, .D) => match M s with
      | .shiftL _ _ _ => [some (s, .V0), some (s, .V1)]
      | .shiftR _ _ _ => [some (s, .U0), some (s, .U1)]
      | _ => []
  | some (s, .d) => match M s with
      | .shiftL _ _ _ => [some (s, .v0), some (s, .v1)]
      | .shiftR _ _ _ => [some (s, .u0), some (s, .u1)]
      | _ => []
  | some (s, .E0) => [some (s, .W0), some (s, .W1)]
  | some (s, .E1) => [some (s, .W0), some (s, .W1)]
  | some (_, .E2) => [none]
  | some (s, .U0) => [some (dest0 M s, .A), none]
  | some (s, .U1) => [some (dest1 M s, .A), none]
  | some (s, .u0) => [some (dest0 M s, .a), none]
  | some (s, .u1) => [some (dest1 M s, .a), none]
  | some (s, .V0) => [some (dest0 M s, .B), none]
  | some (s, .V1) => [some (dest1 M s, .B), none]
  | some (s, .v0) => [some (dest0 M s, .b), none]
  | some (s, .v1) => [some (dest1 M s, .b), none]
  | some (s, .W0) => [some (dest0 M s, .Z), none]
  | some (s, .W1) => [some (dest1 M s, .Z), none]

/-- Partial 2-tag rule: halts precisely on `(s, .A)` when `M s = .halt`. -/
def cmRule : Sym S → Option (List (Sym S))
  | some (s, .A) => match M s with
      | .halt => none
      | _ => some (cmProd M (some (s, .A)))
  | x => some (cmProd M x)

lemma cmRule_eq_some_of_ne_A {x : Sym S} (h : ∀ s, x ≠ some (s, .A)) :
    cmRule M x = some (cmProd M x) := by
  cases x with
  | none => rfl
  | some p =>
    rcases p with ⟨s, k⟩
    cases k
    · exact (h s rfl).elim
    all_goals rfl

/-- Canonical 2-tag queue encoding shift-machine state `(s, l, r)`. -/
def cmWord (s : S) (l r : ℕ) : List (Sym S) :=
  [some (s, .A), none]
    ++ (List.replicate l [some (s, .a), none]).flatten
    ++ [some (s, .B), none]
    ++ (List.replicate r [some (s, .b), none]).flatten
    ++ [some (s, .Z), none]

lemma cmWord_length (s : S) (l r : ℕ) :
    (cmWord s l r).length = 2 * (l + r + 3) := by
  simp only [cmWord, List.length_append, List.length_cons, List.length_nil,
    length_replicate_pair]
  omega

lemma evens_cmWord (s : S) (l r : ℕ) :
    evens (cmWord s l r) =
      [some (s, .A)] ++ List.replicate l (some (s, .a))
        ++ [some (s, .B)] ++ List.replicate r (some (s, .b))
        ++ [some (s, .Z)] := by
  unfold cmWord
  rw [evens_append_of_even _ _ (l + r + 2)
        (by simp; omega),
      evens_append_of_even _ _ (l + 2)
        (by simp; omega),
      evens_append_of_even _ _ (l + 1)
        (by simp; omega),
      evens_append_of_even _ _ 1 (by simp)]
  simp [evens, evens_replicate_pair]

/-- Intermediate Pass 3 queue (even parity). -/
def cmQ2 (s : S) (l r : ℕ) : List (Sym S) :=
  [some (s, .U0), some (s, .U1)]
    ++ (List.replicate l [some (s, .u0), some (s, .u1)]).flatten
    ++ [some (s, .V0), some (s, .V1)]
    ++ (List.replicate r [some (s, .v0), some (s, .v1)]).flatten
    ++ [some (s, .W0), some (s, .W1)]

lemma cm_pass3_even (s : S) (l r : ℕ) :
    Reaches₁ (tag2Step (cmRule M)) (cmQ2 s l r) (cmWord (dest0 M s) l r) := by
  have hlen : (cmQ2 s l r).length = 2 * (l + r + 3) := by
    simp only [cmQ2, List.length_append, List.length_cons, List.length_nil,
      length_replicate_pair]
    omega
  have hev : evens (cmQ2 s l r) =
      [some (s, .U0)] ++ List.replicate l (some (s, .u0))
        ++ [some (s, .V0)] ++ List.replicate r (some (s, .v0))
        ++ [some (s, .W0)] := by
    unfold cmQ2
    rw [evens_append_of_even _ _ (l + r + 2)
          (by simp; omega),
        evens_append_of_even _ _ (l + 2)
          (by simp; omega),
        evens_append_of_even _ _ (l + 1)
          (by simp; omega),
        evens_append_of_even _ _ 1 (by simp)]
    simp [evens, evens_replicate_pair]
  have hrun := tag2_run₁ (cmRule M) (cmProd M) (by omega) (cmQ2 s l r) [] hlen
    (fun x hx => cmRule_eq_some_of_ne_A M (fun t ht => by
      rw [hev] at hx
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
      subst ht
      rcases hx with ((((h | ⟨_, h⟩) | h) | ⟨_, h⟩) | h) <;> cases h))
  rw [List.append_nil, List.nil_append, hev] at hrun
  convert hrun using 1
  simp [cmWord, cmProd, List.flatMap_append, List.flatMap_replicate]

lemma cm_pass3_odd (s : S) (l r : ℕ) :
    Reaches₁ (tag2Step (cmRule M)) (some (s, .E2) :: cmQ2 s l r) (cmWord (dest1 M s) l r) := by
  let ps : List (Sym S × Sym S) :=
    List.replicate l (some (s, .u0), some (s, .u1))
      ++ [(some (s, .V0), some (s, .V1))]
      ++ List.replicate r (some (s, .v0), some (s, .v1))
      ++ [(some (s, .W0), some (s, .W1))]
  have hps_flat : ps.flatMap (fun p => [p.1, p.2]) =
      (List.replicate l [some (s, .u0), some (s, .u1)]).flatten
        ++ [some (s, .V0), some (s, .V1)]
        ++ (List.replicate r [some (s, .v0), some (s, .v1)]).flatten
        ++ [some (s, .W0), some (s, .W1)] := by
    simp [ps, List.flatMap_append, List.flatMap_replicate]
  let L : List (Sym S) := [some (s, .U1)] ++ ps.flatMap (fun p => [p.1, p.2]) ++ [none]
  have hstep1 : tag2Step (cmRule M) (some (s, .E2) :: cmQ2 s l r) = some L := by
    simp only [L, cmQ2, hps_flat, List.cons_append, List.nil_append, List.append_assoc,
      tag2Step, cmRule, cmProd, Option.map_some]
  have hlen : L.length = 2 * (ps.length + 1) := by
    simp only [L, List.length_append, List.length_singleton, length_flatMap_pair]
    omega
  have hev : evens L =
      [some (s, .U1)] ++ List.replicate l (some (s, .u1))
        ++ [some (s, .V1)] ++ List.replicate r (some (s, .v1))
        ++ [some (s, .W1)] := by
    rw [show L = [some (s, .U1)] ++ ps.flatMap (fun p => [p.1, p.2]) ++ [none] from rfl,
      evens_shifted_pairs]
    simp [ps, List.map_append, List.map_replicate]
  have hrun := tag2_run₁ (cmRule M) (cmProd M) (by omega) L [] hlen
    (fun x hx => cmRule_eq_some_of_ne_A M (fun t ht => by
      rw [hev] at hx
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
      subst ht
      rcases hx with ((((h | ⟨_, h⟩) | h) | ⟨_, h⟩) | h) <;> cases h))
  rw [List.append_nil, List.nil_append, hev] at hrun
  have hrun' : Reaches₁ (tag2Step (cmRule M)) L (cmWord (dest1 M s) l r) := by
    convert hrun using 1
    simp [cmWord, cmProd, List.flatMap_append, List.flatMap_replicate]
  exact TransGen.head hstep1 hrun'

lemma flatten_replicate_singleton {α : Type*} (x : α) (n : ℕ) :
    (List.replicate n [x]).flatten = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

lemma flatMap_replicate_four {α : Type*} (x : α) (r : ℕ) :
    (List.replicate r [x, x, x, x]).flatten = List.replicate (2 * (2 * r)) x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, ih]
    rw [show 2 * (2 * (r + 1)) = 2 * (2 * r) + 4 by omega]
    simp [List.replicate_succ]

lemma cm_shiftL_ok {s s0 s1 : S} {bit : Bool} (hM : M s = .shiftL s0 s1 bit) (l r : ℕ) :
    Reaches₁ (tag2Step (cmRule M)) (cmWord s l r)
      (cmWord (if l % 2 = 0 then s0 else s1) (l / 2) (2 * r + bit.toNat)) := by
  let m := 2 * r + bit.toNat
  let Q1 : List (Sym S) :=
    [some (s, .C)] ++ List.replicate l (some (s, .c))
      ++ [some (s, .D), some (s, .D)] ++ List.replicate (2 * m) (some (s, .d))
      ++ [some (s, .E0), some (s, .E1), some (s, .E2)]
  -- Pass 1: cmWord s l r ⟶⁺ Q1
  have hpass1 : Reaches₁ (tag2Step (cmRule M)) (cmWord s l r) Q1 := by
    have hrun := tag2_run₁ (cmRule M) (cmProd M) (by omega) (cmWord s l r) []
      (cmWord_length s l r) (fun x hx => by
        rw [evens_cmWord] at hx
        simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
        rcases hx with ((((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl) <;>
          simp [cmRule, hM])
    rw [List.append_nil, List.nil_append, evens_cmWord] at hrun
    convert hrun using 1
    simp only [List.flatMap_append, List.flatMap_singleton, List.flatMap_replicate,
      cmProd, hM, Q1, m, flatMap_replicate_four, flatten_replicate_singleton]
    cases bit
    · simp [List.append_assoc]
    · simp only [Bool.toNat_true, ↓reduceIte, List.append_assoc]
      rw [show 2 * (2 * r + 1) = 2 * (2 * r) + 2 by omega, List.replicate_succ, List.replicate_succ]
      simp
  -- Pass 2 + Pass 3: split on parity of l
  have hd0 : dest0 M s = s0 := by simp [dest0, hM]
  have hd1 : dest1 M s = s1 := by simp [dest1, hM]
  rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · -- l = k + k (even)
    have hmod : (k + k) % 2 = 0 := by omega
    have hdiv : (k + k) / 2 = k := by omega
    rw [if_pos hmod, hdiv]
    let B1 : List (Sym S) := [some (s, .C)] ++ List.replicate (2 * k) (some (s, .c)) ++ [some (s, .D)]
    let B2 : List (Sym S) := [some (s, .D)] ++ List.replicate (2 * m) (some (s, .d)) ++ [some (s, .E0)]
    let B3 : List (Sym S) := [some (s, .E1), some (s, .E2)]
    have hQ1 : Q1 = B1 ++ B2 ++ B3 := by
      simp [Q1, B1, B2, B3, show k + k = 2 * k by omega, List.append_assoc]
    have hlenQ1 : Q1.length = 2 * (k + m + 3) := by
      rw [hQ1]; simp [B1, B2, B3]; omega
    have hevQ1 : evens Q1 =
        [some (s, .C)] ++ List.replicate k (some (s, .c))
          ++ [some (s, .D)] ++ List.replicate m (some (s, .d))
          ++ [some (s, .E1)] := by
      rw [hQ1,
        evens_append_of_even (B1 ++ B2) B3 (k + m + 2) (by simp [B1, B2]; omega),
        evens_append_of_even B1 B2 (k + 1) (by simp [B1]; omega)]
      dsimp only [B1, B2, B3]
      rw [evens_shifted_rep, evens_shifted_rep]
      simp [evens]
    have hpass2 : Reaches₁ (tag2Step (cmRule M)) Q1 (cmQ2 s k m) := by
      have hrun := tag2_run₁ (cmRule M) (cmProd M) (by omega) Q1 [] hlenQ1
        (fun x hx => cmRule_eq_some_of_ne_A M (fun t ht => by
          rw [hevQ1] at hx; subst ht
          simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
          rcases hx with ((((h | ⟨_, h⟩) | h) | ⟨_, h⟩) | h) <;> cases h))
      rw [List.append_nil, List.nil_append, hevQ1] at hrun
      convert hrun using 1
      simp [cmQ2, cmProd, hM, List.flatMap_append, List.flatMap_replicate]
    have hpass3 := cm_pass3_even M s k m
    rw [hd0] at hpass3
    exact (hpass1.trans hpass2).trans hpass3
  · -- l = 2 * k + 1 (odd)
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [if_neg hmod, hdiv]
    let L_odd : List (Sym S) :=
      [some (s, .C), some (s, .c)]
        ++ List.replicate (2 * k) (some (s, .c))
        ++ [some (s, .D), some (s, .D)]
        ++ List.replicate (2 * m) (some (s, .d))
        ++ [some (s, .E0), some (s, .E1)]
    have hQ1 : Q1 = L_odd ++ [some (s, .E2)] := by
      simp only [Q1, L_odd, List.replicate_succ, List.cons_append, List.nil_append,
        List.append_assoc]
    have hlenL : L_odd.length = 2 * (k + m + 3) := by
      simp [L_odd]; omega
    have hevL : evens L_odd =
        [some (s, .C)] ++ List.replicate k (some (s, .c))
          ++ [some (s, .D)] ++ List.replicate m (some (s, .d))
          ++ [some (s, .E0)] := by
      unfold L_odd
      rw [evens_append_of_even _ _ (k + m + 2) (by simp; omega),
          evens_append_of_even _ _ (k + 2) (by simp; omega),
          evens_append_of_even _ _ (k + 1) (by simp; omega),
          evens_append_of_even _ _ 1 (by simp)]
      simp [evens, evens_replicate_even]
    have hpass2 : Reaches₁ (tag2Step (cmRule M)) Q1 (some (s, .E2) :: cmQ2 s k m) := by
      rw [hQ1]
      have hrun := tag2_run₁ (cmRule M) (cmProd M) (by omega) L_odd [some (s, .E2)] hlenL
        (fun x hx => cmRule_eq_some_of_ne_A M (fun t ht => by
          rw [hevL] at hx; subst ht
          simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
          rcases hx with ((((h | ⟨_, h⟩) | h) | ⟨_, h⟩) | h) <;> cases h))
      rw [hevL] at hrun
      convert hrun using 1
      simp [cmQ2, cmProd, hM, List.flatMap_append, List.flatMap_replicate]
    have hpass3 := cm_pass3_odd M s k m
    rw [hd1] at hpass3
    exact (hpass1.trans hpass2).trans hpass3

lemma cm_shiftR_ok {s s0 s1 : S} {bit : Bool} (hM : M s = .shiftR s0 s1 bit) (l r : ℕ) :
    Reaches₁ (tag2Step (cmRule M)) (cmWord s l r)
      (cmWord (if r % 2 = 0 then s0 else s1) (2 * l + bit.toNat) (r / 2)) := by
  let m := 2 * l + bit.toNat
  let Q1 : List (Sym S) :=
    [some (s, .D), some (s, .D)] ++ List.replicate (2 * m) (some (s, .d))
      ++ [some (s, .C)] ++ List.replicate r (some (s, .c))
      ++ [some (s, .E0), some (s, .E1), some (s, .E2)]
  -- Pass 1: cmWord s l r ⟶⁺ Q1
  have hpass1 : Reaches₁ (tag2Step (cmRule M)) (cmWord s l r) Q1 := by
    have hrun := tag2_run₁ (cmRule M) (cmProd M) (by omega) (cmWord s l r) []
      (cmWord_length s l r) (fun x hx => by
        rw [evens_cmWord] at hx
        simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
        rcases hx with ((((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl) <;>
          simp [cmRule, hM])
    rw [List.append_nil, List.nil_append, evens_cmWord] at hrun
    convert hrun using 1
    simp only [List.flatMap_append, List.flatMap_singleton, List.flatMap_replicate,
      cmProd, hM, Q1, m, flatMap_replicate_four, flatten_replicate_singleton]
    cases bit
    · simp [List.append_assoc]
    · simp only [Bool.toNat_true, ↓reduceIte, List.append_assoc]
      rw [show 2 * (2 * l + 1) = 2 * (2 * l) + 2 by omega, List.replicate_succ, List.replicate_succ]
      simp
  -- Pass 2 + Pass 3: split on parity of r
  have hd0 : dest0 M s = s0 := by simp [dest0, hM]
  have hd1 : dest1 M s = s1 := by simp [dest1, hM]
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · -- r = k + k (even)
    have hmod : (k + k) % 2 = 0 := by omega
    have hdiv : (k + k) / 2 = k := by omega
    rw [if_pos hmod, hdiv]
    let B1 : List (Sym S) := [some (s, .D), some (s, .D)] ++ List.replicate (2 * m) (some (s, .d))
    let B2 : List (Sym S) := [some (s, .C)] ++ List.replicate (2 * k) (some (s, .c)) ++ [some (s, .E0)]
    let B3 : List (Sym S) := [some (s, .E1), some (s, .E2)]
    have hQ1 : Q1 = B1 ++ B2 ++ B3 := by
      simp [Q1, B1, B2, B3, show k + k = 2 * k by omega, List.append_assoc]
    have hlenQ1 : Q1.length = 2 * (m + k + 3) := by
      rw [hQ1]; simp [B1, B2, B3]; omega
    have hevQ1 : evens Q1 =
        [some (s, .D)] ++ List.replicate m (some (s, .d))
          ++ [some (s, .C)] ++ List.replicate k (some (s, .c))
          ++ [some (s, .E1)] := by
      rw [hQ1,
        evens_append_of_even (B1 ++ B2) B3 (m + k + 2) (by simp [B1, B2]; omega),
        evens_append_of_even B1 B2 (m + 1) (by simp [B1]; omega),
        show B1 = [some (s, .D), some (s, .D)] ++ List.replicate (2 * m) (some (s, .d)) from rfl,
        evens_append_of_even _ _ 1 (by simp)]
      dsimp only [B2, B3]
      rw [evens_shifted_rep]
      simp [evens_replicate_even, evens]
    have hpass2 : Reaches₁ (tag2Step (cmRule M)) Q1 (cmQ2 s m k) := by
      have hrun := tag2_run₁ (cmRule M) (cmProd M) (by omega) Q1 [] hlenQ1
        (fun x hx => cmRule_eq_some_of_ne_A M (fun t ht => by
          rw [hevQ1] at hx; subst ht
          simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
          rcases hx with ((((h | ⟨_, h⟩) | h) | ⟨_, h⟩) | h) <;> cases h))
      rw [List.append_nil, List.nil_append, hevQ1] at hrun
      convert hrun using 1
      simp [cmQ2, cmProd, hM, List.flatMap_append, List.flatMap_replicate]
    have hpass3 := cm_pass3_even M s m k
    rw [hd0] at hpass3
    exact (hpass1.trans hpass2).trans hpass3
  · -- r = 2 * k + 1 (odd)
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [if_neg hmod, hdiv]
    let L_odd : List (Sym S) :=
      [some (s, .D), some (s, .D)]
        ++ List.replicate (2 * m) (some (s, .d))
        ++ [some (s, .C), some (s, .c)]
        ++ List.replicate (2 * k) (some (s, .c))
        ++ [some (s, .E0), some (s, .E1)]
    have hQ1 : Q1 = L_odd ++ [some (s, .E2)] := by
      simp only [Q1, L_odd, List.replicate_succ, List.cons_append, List.nil_append,
        List.append_assoc]
    have hlenL : L_odd.length = 2 * (m + k + 3) := by
      simp [L_odd]; omega
    have hevL : evens L_odd =
        [some (s, .D)] ++ List.replicate m (some (s, .d))
          ++ [some (s, .C)] ++ List.replicate k (some (s, .c))
          ++ [some (s, .E0)] := by
      unfold L_odd
      rw [evens_append_of_even _ _ (m + k + 2) (by simp; omega),
          evens_append_of_even _ _ (m + 2) (by simp; omega),
          evens_append_of_even _ _ (m + 1) (by simp; omega),
          evens_append_of_even _ _ 1 (by simp)]
      simp [evens, evens_replicate_even]
    have hpass2 : Reaches₁ (tag2Step (cmRule M)) Q1 (some (s, .E2) :: cmQ2 s m k) := by
      rw [hQ1]
      have hrun := tag2_run₁ (cmRule M) (cmProd M) (by omega) L_odd [some (s, .E2)] hlenL
        (fun x hx => cmRule_eq_some_of_ne_A M (fun t ht => by
          rw [hevL] at hx; subst ht
          simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
          rcases hx with ((((h | ⟨_, h⟩) | h) | ⟨_, h⟩) | h) <;> cases h))
      rw [hevL] at hrun
      convert hrun using 1
      simp [cmQ2, cmProd, hM, List.flatMap_append, List.flatMap_replicate]
    have hpass3 := cm_pass3_odd M s m k
    rw [hd1] at hpass3
    exact (hpass1.trans hpass2).trans hpass3

lemma shift_to_tag2_respects :
    Respects (shiftStep M) (tag2Step (cmRule M))
      (fun c q => q = cmWord c.1 c.2.1 c.2.2) := by
  rintro ⟨s, l, r⟩ q rfl
  cases hM : M s with
  | halt =>
    simp [shiftStep, hM, cmWord, tag2Step, cmRule]
  | nop s' =>
    simp only [shiftStep, hM]
    refine ⟨cmWord s' l r, rfl, ?_⟩
    have hrun := tag2_run₁ (cmRule M) (cmProd M) (by omega) (cmWord s l r) []
      (cmWord_length s l r) (fun x hx => by
        rw [evens_cmWord] at hx
        simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
        rcases hx with ((((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl) <;>
          simp [cmRule, hM])
    rw [List.append_nil, List.nil_append, evens_cmWord] at hrun
    convert hrun using 1
    simp [cmWord, cmProd, hM, List.flatMap_append, List.flatMap_replicate]
  | shiftL s0 s1 bit =>
    simp only [shiftStep, hM]
    exact ⟨_, rfl, cm_shiftL_ok M hM l r⟩
  | shiftR s0 s1 bit =>
    simp only [shiftStep, hM]
    exact ⟨_, rfl, cm_shiftR_ok M hM l r⟩

/-- Transport a 2-tag system across an equivalence `e : α ≃ Fin K` and then into cyclic tag. -/
def transportRule {α : Type*} {K : ℕ} (e : α ≃ Fin K) (R : α → Option (List α)) :
    Fin K → Option (List (Fin K)) :=
  fun i => (R (e.symm i)).map (List.map e)

lemma tag2_transport_reaches₁ {α : Type*} {K : ℕ} (e : α ≃ Fin K)
    (R : α → Option (List α)) {q q' : List α} (h : Reaches₁ (tag2Step R) q q') :
    Reaches₁ (tag2Step (transportRule e R)) (q.map e) (q'.map e) := by
  have h1step : ∀ {u v : List α}, v ∈ tag2Step R u →
      v.map e ∈ tag2Step (transportRule e R) (u.map e) := by
    intro u v hstep
    rw [Option.mem_def] at hstep
    rcases u with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · cases hstep
    · cases hstep
    · simp only [tag2Step, Option.map_eq_some_iff] at hstep
      obtain ⟨prod, hRa, rfl⟩ := hstep
      simp [tag2Step, transportRule, hRa]
  induction h with
  | single hstep => exact TransGen.single (h1step hstep)
  | tail _ hstep ih => exact ih.trans (TransGen.single (h1step hstep))

lemma shift_to_ct_respects [Fintype S] (e : Sym S ≃ Fin (Fintype.card (Sym S))) :
    let R := transportRule e (cmRule M)
    Respects (shiftStep M) (ctStep (ctProg R))
      (fun c s => s = (0, encWord R ((cmWord c.1 c.2.1 c.2.2).map e))) := by
  intro R
  have hK : 0 < Fintype.card (Sym S) := Fintype.card_pos_iff.mpr ⟨none⟩
  rintro ⟨s, l, r⟩ st rfl
  cases hM : M s with
  | halt =>
    simp only [shiftStep, hM]
    have hRa : R (e (some (s, .A))) = none := by
      simp [R, transportRule, cmRule, hM]
    simpa [cmWord] using tag2_to_ct_halt R hRa
  | _ =>
    have h1 := shift_to_tag2_respects M (a₁ := (s, l, r)) (a₂ := cmWord s l r) rfl
    cases hst : shiftStep M (s, l, r) with
    | none => simp [shiftStep, hM] at hst
    | some c' =>
      rw [hst] at h1
      obtain ⟨q', rfl, hreach⟩ := h1
      exact ⟨(0, encWord R ((cmWord c'.1 c'.2.1 c'.2.2).map e)), rfl,
        tag2_to_ct_reaches₁ R hK (tag2_transport_reaches₁ e (cmRule M) hreach)⟩

end ShiftToTag2

/-! ## Section 4: Finite-state binary TM0 to 2-counter shift machine -/

def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bitsToNat l

lemma bitsToNat_append_replicate_false (l : List Bool) (i : ℕ) :
    bitsToNat (l ++ List.replicate i false) = bitsToNat l := by
  induction l with
  | nil =>
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [List.nil_append, List.replicate_succ, bitsToNat, Bool.toNat_false, zero_add] at ih ⊢
      omega
  | cons b l ih =>
    simp [bitsToNat, ih]

def listBlankToNat (l : ListBlank Bool) : ℕ :=
  l.liftOn bitsToNat (by
    rintro a _ ⟨i, rfl⟩
    exact (bitsToNat_append_replicate_false a i).symm)

@[simp] lemma listBlankToNat_mk (l : List Bool) :
    listBlankToNat (ListBlank.mk l) = bitsToNat l := rfl

@[simp] lemma listBlankToNat_cons (b : Bool) (l : ListBlank Bool) :
    listBlankToNat (l.cons b) = b.toNat + 2 * listBlankToNat l := by
  refine l.induction_on fun a => ?_
  rfl

lemma listBlankToNat_tail (l : ListBlank Bool) :
    listBlankToNat l.tail = listBlankToNat l / 2 := by
  conv_rhs => rw [← ListBlank.cons_head_tail l]
  rw [listBlankToNat_cons]
  cases l.head
  · simp
  · simp; omega

lemma listBlank_head_eq (l : ListBlank Bool) :
    l.head = decide (listBlankToNat l % 2 = 1) := by
  conv_rhs => rw [← ListBlank.cons_head_tail l]
  rw [listBlankToNat_cons]
  cases l.head <;> simp

def tm0ToShiftInstr {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q) :
    Q × Bool → ShiftInstr (Q × Bool)
  | (q, head) => match M q head with
    | none => .halt
    | some (q', .write b) => .nop (q', b)
    | some (q', .move .left) => .shiftL (q', false) (q', true) head
    | some (q', .move .right) => .shiftR (q', false) (q', true) head

def tm0ToShiftCfg {Q : Type*} (c : TM0.Cfg Bool Q) : (Q × Bool) × ℕ × ℕ :=
  ((c.q, c.Tape.head), listBlankToNat c.Tape.left, listBlankToNat c.Tape.right)

lemma tm0_to_shift_respects {Q : Type*} [Inhabited Q] (M : TM0.Machine Bool Q) :
    Respects (TM0.step M) (shiftStep (tm0ToShiftInstr M))
      (fun c₁ c₂ => tm0ToShiftCfg c₁ = c₂) := by
  rintro ⟨q, T⟩ _ rfl
  simp only [TM0.step, tm0ToShiftCfg]
  cases hMq : M q T.1 with
  | none =>
    simp [shiftStep, tm0ToShiftInstr, hMq]
  | some p =>
    rcases p with ⟨q', st⟩
    cases st with
    | write b =>
      refine ⟨_, rfl, TransGen.single ?_⟩
      simp [shiftStep, tm0ToShiftInstr, hMq, Tape.write]
    | move d =>
      cases d with
      | left =>
        refine ⟨_, rfl, TransGen.single ?_⟩
        have hhd : T.left.head = decide (listBlankToNat T.left % 2 = 1) :=
          listBlank_head_eq T.left
        have h1 : (if listBlankToNat T.left % 2 = 0 then (q', false) else (q', true)) =
            (q', T.left.head) := by
          rw [hhd]
          by_cases h : listBlankToNat T.left % 2 = 0
          · rw [if_pos h]; simp [h]
          · rw [if_neg h]; have : listBlankToNat T.left % 2 = 1 := by omega
            simp [this]
        simp only [shiftStep, tm0ToShiftInstr, hMq, Tape.move,
          listBlankToNat_tail, listBlankToNat_cons, Option.mem_def, Option.some.injEq]
        rw [h1]
        simp [Nat.add_comm]
      | right =>
        refine ⟨_, rfl, TransGen.single ?_⟩
        have hhd : T.right.head = decide (listBlankToNat T.right % 2 = 1) :=
          listBlank_head_eq T.right
        have h1 : (if listBlankToNat T.right % 2 = 0 then (q', false) else (q', true)) =
            (q', T.right.head) := by
          rw [hhd]
          by_cases h : listBlankToNat T.right % 2 = 0
          · rw [if_pos h]; simp [h]
          · rw [if_neg h]; have : listBlankToNat T.right % 2 = 1 := by omega
            simp [this]
        simp only [shiftStep, tm0ToShiftInstr, hMq, Tape.move,
          listBlankToNat_tail, listBlankToNat_cons, Option.mem_def, Option.some.injEq]
        rw [h1]
        simp [Nat.add_comm]

/-! ## Section 5: Universal partial recursive function → binary TM0 → cyclic tag -/

/-- Universal partial recursive predicate checking `target ∈ e.eval 0` via `evaln`. -/
def univSearch (v : List.Vector ℕ 1) : Part ℕ :=
  let n := v.head
  let c := Nat.Partrec.Code.ofNatCode n.unpair.1
  let target := n.unpair.2
  Nat.rfind (fun k => Part.some (decide (c.evaln k 0 = some target)))

lemma univSearch_dom_iff (e : Nat.Partrec.Code) (target : ℕ) :
    (univSearch (Nat.pair (Encodable.encode e) target ::ᵥ List.Vector.nil)).Dom ↔
      target ∈ e.eval 0 := by
  have hcode : Nat.Partrec.Code.ofNatCode (Encodable.encode e) = e := by
    rw [← Nat.Partrec.Code.ofNatCode_eq]
    exact Denumerable.ofNat_encode e
  simp only [univSearch, List.Vector.head_cons, Nat.unpair_pair, hcode]
  refine Nat.rfind_dom.trans ⟨?_, ?_⟩
  · rintro ⟨k, hk, _⟩
    have heq : e.evaln k 0 = some target := of_decide_eq_true (Part.mem_some_iff.mp hk).symm
    exact Nat.Partrec.Code.evaln_sound heq
  · intro hmem
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    exact ⟨k, Part.mem_some_iff.mpr (decide_eq_true hk).symm, fun {_} _ => trivial⟩

lemma univSearch_partrec : Partrec univSearch := by
  have hpred : Primrec₂ (fun (v : List.Vector ℕ 1) (k : ℕ) =>
      decide ((Nat.Partrec.Code.ofNatCode v.head.unpair.1).evaln k 0 =
        some v.head.unpair.2)) := by
    have hfst : Primrec (Prod.fst : List.Vector ℕ 1 × ℕ → List.Vector ℕ 1) := Primrec.fst
    have hsnd : Primrec (Prod.snd : List.Vector ℕ 1 × ℕ → ℕ) := Primrec.snd
    have hevaln : Primrec (fun p : List.Vector ℕ 1 × ℕ =>
        (Nat.Partrec.Code.ofNatCode p.1.head.unpair.1).evaln p.2 0) := by
      have h1 : Primrec (fun p : List.Vector ℕ 1 × ℕ =>
          Nat.Partrec.Code.ofNatCode p.1.head.unpair.1) := by
        have := (Primrec.ofNat Nat.Partrec.Code).comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.vector_head.comp hfst)))
        exact this.of_eq fun p => by simp [Nat.Partrec.Code.ofNatCode_eq]
      exact Nat.Partrec.Code.primrec_evaln.comp
        ((hsnd.pair h1).pair
          (Primrec.const (0 : ℕ) : Primrec (fun _ : List.Vector ℕ 1 × ℕ => (0 : ℕ))))
    have htarget : Primrec (fun p : List.Vector ℕ 1 × ℕ =>
        some p.1.head.unpair.2) :=
      Primrec.option_some.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.vector_head.comp hfst)))
    exact Primrec₂.mk (Primrec.eq.decide.comp hevaln htarget)
  exact Partrec.rfind hpred.to_comp.to₂

/-- Finite equivalence for `PartrecToTM2.K'`. -/
def kEquivFin4 : PartrecToTM2.K' ≃ Fin 4 where
  toFun
    | .main => 0
    | .rev => 1
    | .aux => 2
    | .stack => 3
  invFun
    | ⟨0, _⟩ => .main
    | ⟨1, _⟩ => .rev
    | ⟨2, _⟩ => .aux
    | ⟨3, _⟩ => .stack
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Little-endian binary bits of `n` (with `natBits 0 = []`). -/
def natBits : ℕ → List Bool
  | 0 => []
  | n + 1 => (n + 1).bodd :: natBits (n + 1).div2
termination_by n => n
decreasing_by
  rw [Nat.div2_val]
  omega

lemma trPosNum_eq_natBits : ∀ p : PosNum,
    PartrecToTM2.trPosNum p =
      (natBits (p : ℕ)).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)
  | .one => by
    change [PartrecToTM2.Γ'.bit1] =
      (natBits 1).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)
    rw [natBits]
    simp [natBits]
  | .bit0 p => by
    have hpos : (PosNum.bit0 p : ℕ) = 2 * (p : ℕ) := by
      simp [PosNum.cast_bit0, two_mul]
    have hgt : 0 < (p : ℕ) := PosNum.cast_pos p
    obtain ⟨m, hm⟩ : ∃ m, 2 * (p : ℕ) = m + 1 := ⟨2 * (p : ℕ) - 1, by omega⟩
    rw [hpos, hm, natBits, ← hm]
    have hbodd : (2 * (p : ℕ)).bodd = false := by simp [Nat.bodd_mul]
    have hdiv2 : (2 * (p : ℕ)).div2 = (p : ℕ) := by simp [Nat.div2_val]
    rw [hbodd, hdiv2, List.map_cons, if_neg Bool.false_ne_true, ← trPosNum_eq_natBits p]
    rfl
  | .bit1 p => by
    have hpos : (PosNum.bit1 p : ℕ) = 2 * (p : ℕ) + 1 := by
      simp [PosNum.cast_bit1, two_mul]
    rw [hpos, natBits]
    have hbodd : (2 * (p : ℕ) + 1).bodd = true := by simp [Nat.bodd_succ, Nat.bodd_mul]
    have hdiv2 : (2 * (p : ℕ) + 1).div2 = (p : ℕ) := by simp [Nat.div2_val]
    rw [hbodd, hdiv2, List.map_cons, if_pos rfl, ← trPosNum_eq_natBits p]
    rfl

lemma trNat_eq_natBits (n : ℕ) :
    PartrecToTM2.trNat n =
      (natBits n).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) := by
  unfold PartrecToTM2.trNat
  have hcast : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases hn : (n : Num) with
  | zero =>
    rw [hn] at hcast
    have : n = 0 := hcast.symm
    subst this
    simp [PartrecToTM2.trNum, natBits]
  | pos p =>
    rw [hn] at hcast
    rw [← hcast, PartrecToTM2.trNum, trPosNum_eq_natBits p]
    rfl

lemma primrec_natBits : Primrec natBits := by
  let G : ℕ → List (List Bool) → Option (List Bool) := fun _ IH =>
    some (Nat.casesOn IH.length ([] : List Bool) fun m =>
      (m + 1).bodd :: (IH[(m + 1).div2]?.getD []))
  have hG : Primrec₂ G := by
    refine Primrec₂.mk (Primrec.option_some.comp ?_)
    have hlen : Primrec (fun p : ℕ × List (List Bool) => p.2.length) :=
      Primrec.list_length.comp (Primrec.snd : Primrec (Prod.snd : ℕ × List (List Bool) → List (List Bool)))
    refine Primrec.nat_casesOn hlen (Primrec.const ([] : List Bool)) ?_
    refine Primrec₂.mk ?_
    have hsucc : Primrec (fun p : (ℕ × List (List Bool)) × ℕ => p.2 + 1) :=
      Primrec.succ.comp Primrec.snd
    have hbodd : Primrec (fun p : (ℕ × List (List Bool)) × ℕ => (p.2 + 1).bodd) :=
      Primrec.nat_bodd.comp hsucc
    have hget : Primrec (fun p : (ℕ × List (List Bool)) × ℕ =>
        (p.1.2[(p.2 + 1).div2]?).getD []) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.nat_div2.comp hsucc))
        (Primrec.const ([] : List Bool))
    exact Primrec.list_cons.comp hbodd hget
  have hrec := Primrec.nat_strong_rec (fun (_ : ℕ) n => natBits n) hG (fun _ n => by
    cases n with
    | zero => simp [G, natBits]
    | succ m =>
      have hlt : (m + 1).div2 < m + 1 := by rw [Nat.div2_val]; omega
      simp only [G, List.length_map, List.length_range, List.getElem?_map,
        List.getElem?_range hlt, Option.map_some, Option.getD_some]
      rw [natBits])
  exact hrec.comp Primrec.id Primrec.id

lemma primrec_bitsToNat : Primrec bitsToNat := by
  have hrev : ∀ l : List Bool,
      bitsToNat l = l.reverse.foldl (fun acc b => b.toNat + 2 * acc) 0 := by
    intro l
    rw [List.foldl_reverse]
    induction l with
    | nil => rfl
    | cons b l ih => simp [bitsToNat, ih]
  have hstep : Primrec₂ (fun (_ : List Bool) (p : ℕ × Bool) => p.2.toNat + 2 * p.1) :=
    Primrec₂.mk <|
      Primrec.nat_add.comp
        ((Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)).of_eq
          fun p => by cases p.2.2 <;> rfl)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
  have hfold : Primrec (fun l : List Bool =>
      l.reverse.foldl (fun acc b => b.toNat + 2 * acc) 0) :=
    Primrec.list_foldl Primrec.list_reverse (Primrec.const 0) hstep
  exact hfold.of_eq fun l => (hrev l).symm

/-- Repeat a list `r` times: `repeatList r chunk = (List.replicate r chunk).flatten`. -/
def repeatList (chunk : List Bool) : ℕ → List Bool
  | 0 => []
  | r + 1 => chunk ++ repeatList chunk r

lemma repeatList_eq_flatten (r : ℕ) (chunk : List Bool) :
    repeatList chunk r = (List.replicate r chunk).flatten := by
  induction r with
  | zero => rfl
  | succ r ih => simp [repeatList, List.replicate_succ, ih]

lemma primrec_repeatList (chunk : List Bool) : Primrec (repeatList chunk) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : List Bool) => chunk ++ acc) :=
    Primrec₂.mk (Primrec.list_append.comp (Primrec.const chunk) Primrec.snd)
  have h := Primrec.nat_rec₁ ([] : List Bool) hstep
  exact h.of_eq fun r => by
    induction r with
    | zero => rfl
    | succ r ih => simp [repeatList, ih]

lemma primrec_flatMap_bool (c0 c1 : List Bool) :
    Primrec (fun l : List Bool => l.flatMap (fun b => if b then c1 else c0)) := by
  have hfold_eq : ∀ l : List Bool,
      l.flatMap (fun b => if b then c1 else c0) =
        l.foldl (fun acc b => acc ++ if b then c1 else c0) [] := by
    have aux : ∀ (l acc : List Bool),
        acc ++ l.flatMap (fun b => if b then c1 else c0) =
          l.foldl (fun acc b => acc ++ if b then c1 else c0) acc := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons b l ih =>
        intro acc
        simp only [List.flatMap_cons, List.foldl_cons, ← List.append_assoc]
        exact ih _
    intro l
    simpa using aux l []
  have hstep : Primrec₂ (fun (_ : List Bool) (p : List Bool × Bool) =>
      p.1 ++ if p.2 then c1 else c0) :=
    Primrec₂.mk <|
      Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        ((Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const c1) (Primrec.const c0)).of_eq
          fun p => by cases p.2.2 <;> rfl)
  exact (Primrec.list_foldl Primrec.id (Primrec.const ([] : List Bool)) hstep).of_eq
    fun l => (hfold_eq l).symm

lemma flatMap_flatten_eq {α β : Type*} (f : α → List β) (L : List (List α)) :
    L.flatten.flatMap f = (L.map (List.flatMap f)).flatten := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_append, ih]

lemma trTape_mk₁ {Γ : Type*} [Inhabited Γ] {m : ℕ}
    (enc : Γ → List.Vector Bool m) (enc0 : enc default = List.Vector.replicate m false)
    (l : List Γ) :
    TM1to1.trTape enc0 (Tape.mk₁ l) = Tape.mk₁ (l.flatMap (fun x => (enc x).toList)) := by
  rw [Tape.mk₁, Tape.mk₂, TM1to1.trTape_mk', TM1to1.trTape', Tape.mk₁, Tape.mk₂]
  simp only [ListBlank.flatMap_mk]
  rfl

/-- Main theorem proving `H1`. -/
theorem main : OMA.R_reversible_3_states_3_symbols_R1.H1 := by
  classical
  -- Step 1: Compile universal partial recursive search to `ToPartrec.Code`
  obtain ⟨cU, hcU⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.of_part univSearch_partrec)
  -- Step 2: Set up `PartrecToTM2` with initial state `trNormal cU Cont'.halt`
  let _instInhΛ' : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal cU PartrecToTM2.Cont'.halt⟩
  let _instFinK' : Fintype PartrecToTM2.K' := Fintype.ofEquiv (Fin 4) kEquivFin4.symm
  let S₂ : Finset PartrecToTM2.Λ' := PartrecToTM2.codeSupp cU PartrecToTM2.Cont'.halt
  have hsupp₂ : TM2.Supports PartrecToTM2.tr S₂ := PartrecToTM2.tr_supports cU PartrecToTM2.Cont'.halt
  -- Step 3: `TM2` → `TM1` over `Γ₁`
  let Γ₁ := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')
  let M₁ := TM2to1.tr PartrecToTM2.tr
  let S₁ := TM2to1.trSupp PartrecToTM2.tr S₂
  have hsupp₁ : TM1.Supports M₁ S₁ := TM2to1.tr_supports PartrecToTM2.tr hsupp₂
  -- Step 4: `TM1(Γ₁)` → `TM1(Bool)`
  obtain ⟨m, enc, dec, enc0, encdec⟩ := TM1to1.exists_enc_dec (Γ := Γ₁)
  let M₁' := TM1to1.tr enc dec M₁
  let S₁' := TM1to1.trSupp M₁ S₁
  have hsupp₁' : TM1.Supports M₁' S₁' := TM1to1.tr_supports enc dec M₁ hsupp₁
  -- Step 5: `TM1(Bool)` → `TM0(Bool)` with finite support `S₀`
  let M₀ := TM1to0.tr M₁'
  let S₀ := TM1to0.trStmts M₁' S₁'
  have hsupp₀ : TM0.Supports M₀ ↑S₀ := TM1to0.tr_supports M₁' hsupp₁'
  -- Step 6: Restrict `M₀` to `Fin Q` where `Q = S₀.card`
  let Q := S₀.card
  let eS₀ : S₀ ≃ Fin Q := Fintype.equivFinOfCardEq (Fintype.card_coe S₀)
  let q₀ : Fin Q := eS₀ ⟨default, hsupp₀.1⟩
  let _instInhQ : Inhabited (Fin Q) := ⟨q₀⟩
  let idBool : PointedMap Bool Bool := ⟨id, rfl⟩
  let g₁ : PointedMap (TM1to0.Λ' M₁') (Fin Q) :=
    ⟨fun q => if h : q ∈ S₀ then eS₀ ⟨q, h⟩ else q₀, by
      dsimp only [q₀]; rw [dif_pos (Finset.mem_coe.mp hsupp₀.1)]; rfl⟩
  let g₂ : Fin Q → TM1to0.Λ' M₁' := fun i => (eS₀.symm i).val
  have hg₂₁ : ∀ q ∈ (S₀ : Set (TM1to0.Λ' M₁')), g₂ (g₁ q) = q := by
    intro q hq
    simp only [g₁, g₂, Finset.mem_coe.mp hq, ↓reduceDIte, Equiv.symm_apply_apply]
  let Mfin : TM0.Machine Bool (Fin Q) :=
    M₀.map idBool idBool g₁ g₂
  have hfin_resp : Respects (TM0.step M₀) (TM0.step Mfin)
      (fun a b => a.q ∈ (S₀ : Set (TM1to0.Λ' M₁')) ∧ TM0.Cfg.map idBool g₁ a = b) :=
    M₀.map_respects idBool idBool g₁ g₂ hsupp₀ (fun _ => rfl) hg₂₁
  -- Step 7: Binary `TM0` → 2-counter shift machine → 2-tag → cyclic tag
  let S_sh := Fin Q × Bool
  let M_sh : S_sh → ShiftInstr S_sh := tm0ToShiftInstr Mfin
  let K := Fintype.card (Sym S_sh)
  let eSym : Sym S_sh ≃ Fin K := Fintype.equivFin (Sym S_sh)
  let R : Fin K → Option (List (Fin K)) := transportRule eSym (cmRule M_sh)
  let P : List (List Bool) := ctProg R
  -- Step 8: Explicit computable input encoder `compile : ℕ → List Bool`
  let cCons : List Bool :=
    (enc (true, Function.update (fun _ => none) PartrecToTM2.K'.main
      (some PartrecToTM2.Γ'.cons))).toList
  let cBit0 : List Bool :=
    (enc (false, Function.update (fun _ => none) PartrecToTM2.K'.main
      (some PartrecToTM2.Γ'.bit0))).toList
  let cBit1 : List Bool :=
    (enc (false, Function.update (fun _ => none) PartrecToTM2.K'.main
      (some PartrecToTM2.Γ'.bit1))).toList
  let inputBits (n : ℕ) : List Bool :=
    cCons ++ (natBits n).reverse.flatMap (fun b => if b then cBit1 else cBit0)
  have hinputBits_eq : ∀ n : ℕ,
      (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])).flatMap
        (fun x => (enc x).toList) = inputBits n := by
    intro n
    have hrev : (PartrecToTM2.trList [n]).reverse =
        PartrecToTM2.Γ'.cons ::
          (natBits n).reverse.map
            (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) := by
      simp [PartrecToTM2.trList, trNat_eq_natBits]
    let hdΓ : Γ₁ := (true, Function.update (fun _ => none) PartrecToTM2.K'.main
      (some PartrecToTM2.Γ'.cons))
    let fΓ : PartrecToTM2.Γ' → Γ₁ := fun a =>
      (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some a))
    let bitToΓ : Bool → PartrecToTM2.Γ' := fun b =>
      if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0
    have htr : (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n]) : List Γ₁) =
        hdΓ :: (natBits n).reverse.map (fΓ ∘ bitToΓ) := by
      unfold TM2to1.trInit
      rw [hrev]
      exact congr_arg (hdΓ :: ·)
        (List.map_map (g := fΓ) (f := bitToΓ) (l := (natBits n).reverse))
    rw [htr, List.flatMap_cons, List.flatMap_map]
    dsimp only [inputBits, cCons, hdΓ]
    congr 1
    apply List.flatMap_congr
    intro b _
    cases b <;> rfl
  let pref (hd : Bool) : List Bool :=
    encWord R (([some ((q₀, hd), .A), none, some ((q₀, hd), .B), none] : List (Sym S_sh)).map eSym)
  let chunk (hd : Bool) : List Bool :=
    encWord R (([some ((q₀, hd), .b), none] : List (Sym S_sh)).map eSym)
  let suff (hd : Bool) : List Bool :=
    encWord R (([some ((q₀, hd), .Z), none] : List (Sym S_sh)).map eSym)
  let compile (n : ℕ) : List Bool :=
    let bits := inputBits n
    let hd := bits.headI
    let r := bitsToNat bits.tail
    if hd then pref true ++ repeatList (chunk true) r ++ suff true
    else pref false ++ repeatList (chunk false) r ++ suff false
  have hcompile_eq : ∀ n : ℕ,
      compile n =
        encWord R ((cmWord (q₀, (inputBits n).headI) 0 (bitsToNat (inputBits n).tail)).map eSym) := by
    intro n
    simp only [compile, repeatList_eq_flatten]
    set r := bitsToNat (inputBits n).tail
    have haux : ∀ hd : Bool,
        pref hd ++ (List.replicate r (chunk hd)).flatten ++ suff hd =
          encWord R ((cmWord (q₀, hd) 0 r).map eSym) := by
      intro hd
      simp only [cmWord, List.replicate_zero, List.flatten_nil, List.append_nil,
        List.map_append, List.map_flatten, List.map_replicate, encWord,
        List.flatMap_append, flatMap_flatten_eq, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil,
        pref, chunk, suff, List.append_assoc]
    cases (inputBits n).headI
    · exact haux false
    · exact haux true
  -- Step 9: Prove `compile` is `Primrec`
  have hprim_input : Primrec inputBits :=
    Primrec.list_append.comp (Primrec.const cCons)
      ((primrec_flatMap_bool cBit0 cBit1).comp (Primrec.list_reverse.comp primrec_natBits))
  have hprim_hd : Primrec (fun n => (inputBits n).headI) :=
    (Primrec.option_getD.comp (Primrec.list_head?.comp hprim_input) (Primrec.const false)).of_eq
      fun n => by cases inputBits n <;> rfl
  have hprim_r : Primrec (fun n => bitsToNat (inputBits n).tail) :=
    primrec_bitsToNat.comp (Primrec.list_tail.comp hprim_input)
  have hprim_branch : ∀ b : Bool,
      Primrec (fun n => pref b ++ repeatList (chunk b) (bitsToNat (inputBits n).tail) ++ suff b) :=
    fun b =>
      Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.const (pref b))
          ((primrec_repeatList (chunk b)).comp hprim_r))
        (Primrec.const (suff b))
  have hprim_compile : Primrec compile :=
    (Primrec.cond hprim_hd (hprim_branch true) (hprim_branch false)).of_eq fun n => by
      dsimp only [compile]
      cases (inputBits n).headI <;> rfl
  let f : Nat.Partrec.Code → List Bool × List Bool :=
    fun e => (compile (Nat.pair (Encodable.encode e) 0), compile (Nat.pair (Encodable.encode e) 1))
  have hf_comp : Computable f := by
    have h0 : Primrec (fun e : Nat.Partrec.Code => compile (Nat.pair (Encodable.encode e) 0)) :=
      hprim_compile.comp (Primrec₂.natPair.comp Primrec.encode (Primrec.const 0))
    have h1 : Primrec (fun e : Nat.Partrec.Code => compile (Nat.pair (Encodable.encode e) 1)) :=
      hprim_compile.comp (Primrec₂.natPair.comp Primrec.encode (Primrec.const 1))
    exact (h0.pair h1).to_comp
  -- Step 10: Prove halting equivalence for every `e` and `target`
  have hdom_equiv : ∀ (e : Nat.Partrec.Code) (target : ℕ),
      target ∈ e.eval 0 ↔
        ∃ t : ℕ, (fun a : Option (ℕ × List Bool) => a.bind (ctStep P))^[t]
          (some (0, compile (Nat.pair (Encodable.encode e) target))) = none := by
    intro e target
    let n := Nat.pair (Encodable.encode e) target
    have h1 : target ∈ e.eval 0 ↔ (cU.eval [n]).Dom := by
      rw [← univSearch_dom_iff e target]
      have h : cU.eval [n] = Part.map pure (univSearch (n ::ᵥ List.Vector.nil)) :=
        hcU (n ::ᵥ List.Vector.nil)
      rw [h]
      rfl
    have h2 : (cU.eval [n]).Dom ↔
        (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n])).Dom := by
      have hinit : TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList [n]) =
          PartrecToTM2.init cU [n] := by
        simp only [TM2.init, PartrecToTM2.init, TM2.Cfg.mk.injEq]
        exact ⟨rfl, rfl, funext fun k => by cases k <;> rfl⟩
      change (cU.eval [n]).Dom ↔
        (StateTransition.eval (TM2.step PartrecToTM2.tr)
          (TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList [n]))).Dom
      rw [hinit, PartrecToTM2.tr_eval]
      rfl
    have h3 : (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n])).Dom ↔
        (TM1.eval M₁ (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n]))).Dom :=
      (TM2to1.tr_eval_dom PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n])).symm
    have h4 : (TM1.eval M₁ (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n]))).Dom ↔
        (TM1.eval M₁' (inputBits n)).Dom := by
      change (StateTransition.eval (TM1.step M₁)
        (TM1.init (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])))).Dom ↔
        (StateTransition.eval (TM1.step M₁') (TM1.init (inputBits n))).Dom
      rw [← hinputBits_eq n]
      let Λ₁ := TM2to1.Λ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ') PartrecToTM2.Λ' (Option PartrecToTM2.Γ')
      have hcfg : TM1to1.trCfg enc enc0
          (TM1.init (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])) :
            TM1.Cfg Γ₁ Λ₁ (Option PartrecToTM2.Γ')) =
          (TM1.init ((TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])).flatMap
            (fun x => (enc x).toList)) :
            TM1.Cfg Bool (TM1to1.Λ' Γ₁ Λ₁ (Option PartrecToTM2.Γ')) (Option PartrecToTM2.Γ')) := by
        simp only [TM1to1.trCfg, TM1.init, Option.map_some, trTape_mk₁]
        rfl
      exact (StateTransition.tr_eval_dom (TM1to1.tr_respects dec M₁ encdec) hcfg).symm
    have h5 : (TM1.eval M₁' (inputBits n)).Dom ↔
        (StateTransition.eval (TM0.step M₀) (TM0.init (inputBits n))).Dom := by
      rw [← TM1to0.tr_eval M₁' (inputBits n)]
      rfl
    have h6 : (StateTransition.eval (TM0.step M₀) (TM0.init (inputBits n))).Dom ↔
        (StateTransition.eval (TM0.step Mfin) (TM0.init (inputBits n))).Dom := by
      have hrel : (TM0.init (inputBits n) : TM0.Cfg Bool (TM1to0.Λ' M₁')).q ∈
          (S₀ : Set (TM1to0.Λ' M₁')) ∧
          TM0.Cfg.map idBool g₁ (TM0.init (inputBits n)) = TM0.init (inputBits n) := by
        refine ⟨hsupp₀.1, ?_⟩
        rw [TM0.map_init]
        simp [idBool]
      exact (StateTransition.tr_eval_dom hfin_resp hrel).symm
    have h7 : (StateTransition.eval (TM0.step Mfin) (TM0.init (inputBits n))).Dom ↔
        (StateTransition.eval (shiftStep M_sh)
          ((q₀, (inputBits n).headI), 0, bitsToNat (inputBits n).tail)).Dom := by
      have hcfg : tm0ToShiftCfg (TM0.init (inputBits n) : TM0.Cfg Bool (Fin Q)) =
          ((q₀, (inputBits n).headI), 0, bitsToNat (inputBits n).tail) := by
        simp only [tm0ToShiftCfg, TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk',
          ListBlank.head_mk, ListBlank.tail_mk, listBlankToNat_mk, bitsToNat]
        rfl
      exact (StateTransition.tr_eval_dom (tm0_to_shift_respects Mfin) hcfg).symm
    have h8 : (StateTransition.eval (shiftStep M_sh)
          ((q₀, (inputBits n).headI), 0, bitsToNat (inputBits n).tail)).Dom ↔
        (StateTransition.eval (ctStep P) (0, compile n)).Dom := by
      have hrel := hcompile_eq n
      exact (StateTransition.tr_eval_dom (shift_to_ct_respects M_sh eSym)
        (by simpa [P, R] using hrel)).symm
    rw [h1, h2, h3, h4, h5, h6, h7, h8, eval_dom_iff_exists_iterate_none]
  refine ⟨P, f, hf_comp, fun e => ⟨hdom_equiv e 0, hdom_equiv e 1⟩⟩

end OMA.Rev33H1

theorem OMA.solution : OMA.R_reversible_3_states_3_symbols_R1.H1 := OMA.Rev33H1.main
