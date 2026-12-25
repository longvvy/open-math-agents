-- Credit: @longvvy
import OMAReductions.R_mo_361935_R1

/-!
# Closure of `TuringInFP` under the grid-to-list wrapper (`OMA.R_mo_361935_R1.H2`)

We encode `List Glyph` into `List Bool` using a 2-bit fixed-width code, lift the given
polynomial-time strategy `f` across this bijection, and build the entire grid-to-list
wrapper (splitting on `wordSep`/`coordSep`, computing `Nat.sqrt` and `n = s / 2`, encoding
each eaten cell in unary-bounded binary, invoking `f`, checking exit via clamped binary
folding without big-integer arithmetic, and formatting the output) using the
`Computability.ComputableInPolyTime` combinator library.

The machine-model library below (`PLM32`–`PLM36`: polynomial-time TM2 machines,
composition, combinators for bounded loops, unary arithmetic and list access) is adapted
from Google DeepMind's formal-papers (PaperLib, https://github.com/google-deepmind/formal-papers,
commit e40841e338), licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0), as ported to Lean 4.33.1 in
`proofs/mo-156324.R1.H1.lean` (Credit: @jonradoff).
-/

section PLM32

section

namespace Polynomial

theorem monotone_eval_nat (p : Polynomial ℕ) : Monotone (fun n : ℕ ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    intro a b hab; simp only [Polynomial.eval_add]; exact Nat.add_le_add (hr hab) (hs hab)
  | monomial k c =>
    intro a b hab; simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

end Polynomial

namespace Turing

open Computability StateTransition

lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterate_bind_some_step f s hstep, hev]⟩

lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

namespace TM2.Stmt

def pushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : Stmt Γ Λ σ → ℕ
  | .push _ _ q => q.pushBound + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => q.pushBound
  | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
  | .goto _ | .halt => 0

@[simp]
lemma pushBound_push {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) (f : σ → Γ k)
    (q : Stmt Γ Λ σ) : (Stmt.push k f q).pushBound = q.pushBound + 1 := by rfl

@[simp]
lemma pushBound_peek {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.peek k f q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_pop {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.pop k f q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_load {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (a : σ → σ) (q : Stmt Γ Λ σ) :
    (Stmt.load a q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_branch {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (c : σ → Bool)
    (q₁ q₂ : Stmt Γ Λ σ) :
    (Stmt.branch c q₁ q₂).pushBound = max q₁.pushBound q₂.pushBound := by rfl

theorem length_stepAux_stk_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (s : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux s v S).stk k).length ≤ (S k).length + s.pushBound := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushBound_push]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => simpa only [TM2.stepAux, pushBound_peek] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushBound_pop]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simpa only [Function.update_of_ne hk] using h
  | load a q ih => simpa only [TM2.stepAux, pushBound_load] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound_branch]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux]

end TM2.Stmt

namespace FinTM2

def stepPushBound (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).pushBound

theorem pushBound_le_stepPushBound (tm : FinTM2) (l : tm.Λ) :
    (tm.m l).pushBound ≤ tm.stepPushBound := by
  let _ := tm.ΛFin; exact Finset.le_sup (f := fun l' ↦ (tm.m l').pushBound) (Finset.mem_univ l)

theorem length_step_stk_le (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + tm.stepPushBound := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · rw [← Option.some.inj h]
    exact (TM2.Stmt.length_stepAux_stk_le (tm.m l) v S k).trans
      (Nat.add_le_add_left (tm.pushBound_le_stepPushBound l) _)

theorem length_iterate_step_stk_le (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * tm.stepPushBound := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, iterate_bind_none] at h; cases h
    · rw [iterate_bind_some_step tm.step t hstep] at h
      have h₁ := tm.length_step_stk_le hstep k
      have h₂ := ih h
      rw [Nat.succ_mul]; omega

end FinTM2

lemma length_initList_stk_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  simp only [initList]; split_ifs with h <;> [ (subst h; exact le_rfl); simp ]

theorem TM2OutputsInTime.length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm L (some L') m) :
    L'.length ≤ L.length + m * tm.stepPushBound := by
  have hiter := tm.length_iterate_step_stk_le h.steps h.evals_in_steps tm.k₁
  have hk₁ : ((haltList tm L' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₁) = L' := by simp [haltList]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add (length_initList_stk_le tm L tm.k₁)
    (Nat.mul_le_mul_right _ h.steps_le_m))

def TM2OutputsInTime.mono {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : TM2OutputsInTime tm L L' m₁) (hm : m₁ ≤ m₂) : TM2OutputsInTime tm L L' m₂ where
  toEvalsTo := h.toEvalsTo
  steps_le_m := h.steps_le_m.trans hm

noncomputable def TM2ComputableInPolyTime.outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C h.tm.stepPushBound * h.time

@[simp]
lemma TM2ComputableInPolyTime.eval_outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (n : ℕ) :
    h.outputBoundPoly.eval n = n + h.tm.stepPushBound * h.time.eval n := by simp [outputBoundPoly]

theorem TM2ComputableInPolyTime.length_output_le {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ h.outputBoundPoly.eval (ea a).length := by
  have hout := (h.outputsFun a).length_le
  simp only [List.length_map] at hout
  rw [eval_outputBoundPoly, mul_comm]; exact hout

end Turing

namespace Computability

open Turing

def encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    List (αΓ ⊕ βΓ) :=
  (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr

lemma encodeProdList_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    encodeProdList ea eb p = (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr := by rfl

@[simp]
lemma encodeProdList_apply {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (a : α) (b : β) :
    encodeProdList ea eb (a, b) = (ea a).map Sum.inl ++ (eb b).map Sum.inr := by rfl

@[simp]
lemma length_encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (p : α × β) : (encodeProdList ea eb p).length = (ea p.1).length + (eb p.2).length := by
  simp [encodeProdList]

@[simp]
lemma encodingProd_encode_eq_encodeProdList {α β αΓ βΓ : Type}
    (ea : Encoding α αΓ) (eb : Encoding β βΓ) :
    (encodingProd ea eb).encode = encodeProdList ea.encode eb.encode := by rfl

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

@[simp]
lemma computableInPolyTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} :
    ComputableInPolyTime ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) := Iff.rfl

theorem ComputableInPolyTime.exists_output_length_poly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length :=
  let ⟨h⟩ := hf; ⟨h.outputBoundPoly, h.length_output_le⟩

end Computability

end

end PLM32

section PLM33

section

namespace Turing

open Computability StateTransition

noncomputable def sampleOpt (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

lemma sampleOpt_isSome {α : Type} (x : α) : (sampleOpt α).isSome := by
  classical simp [sampleOpt, show Nonempty α from ⟨x⟩]

def pushRevListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (pushRevListStmt k xs q)

lemma stepAux_pushRevListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushRevListStmt k L q) v S =
      TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [pushRevListStmt]
  | cons x xs ih =>
    simp only [pushRevListStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

abbrev constΓ (αΓ βΓ : Type) : Bool → Type | false => αΓ | true => βΓ

def constProg (αΓ βΓ : Type) (w₀ : List βΓ) :
    Bool → TM2.Stmt (constΓ αΓ βΓ) Bool Bool
  | false =>
    .pop false (fun _ o ↦ o.isSome)
      (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ false))
        (.load (fun _ ↦ false) (.goto fun _ ↦ true)))
  | true => pushRevListStmt true (w₀.reverse : List (constΓ αΓ βΓ true)) .halt

def constCfg (αΓ βΓ : Type) (l : Option Bool) (u : List αΓ) (v : List βΓ) :
    TM2.Cfg (constΓ αΓ βΓ) Bool Bool :=
  ⟨l, false, fun | false => u | true => v⟩

noncomputable def constComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    TM2ComputableInPolyTime ea eb (fun _ ↦ b₀) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := constΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Bool, initialState := false, m := constProg αΓ βΓ (eb b₀) }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.X + Polynomial.C 2
  outputsFun a := by
    let w₀ := eb b₀
    let L := (ea a).map (Equiv.refl αΓ).invFun
    have hclear : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some false) u [])) =
          some (constCfg αΓ βΓ (some true) [] []) := fun u ↦ by
      induction u with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
    have hwrite : ∃ s ≤ 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some true) [] [])) =
          some (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun)) := by
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      dsimp only [TM2.step, constProg, constCfg]
      rw [stepAux_pushRevListStmt, List.reverse_reverse]
      exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> simp [Equiv.refl])
    refine TM2OutputsInTime.mono
      (outputsInTimeOfExists false true (constΓ αΓ βΓ) Bool false Bool false
        (constProg αΓ βΓ w₀) L (w₀.map (Equiv.refl βΓ).invFun) ((L.length + 1) + 1)
        (constCfg αΓ βΓ (some false) L [])
        (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun))
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩
        (exists_iterate_trans (hclear L) hwrite)) ?_
    simp only [L, List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

@[simp]
lemma constComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    (constComputableInPolyTime ea eb b₀).time = Polynomial.X + Polynomial.C 2 := by rfl

def liftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (liftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (liftStmt injK injΛ onHalt getσ setσ q₁) (liftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

def liftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

lemma stepAux_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (liftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [liftStmt, TM2.stepAux, liftCfg, hget]
  | halt => cases onHalt <;> rfl

lemma iterate_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = liftStmt injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (liftCfg injK injΛ onHalt mkσ mkStk c)) =
      some (liftCfg injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [iterate_bind_none] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [iterate_bind_some_step _ t hstep₀] at ht
      have hstep : TM2.step M' (liftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, stepAux_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [iterate_bind_some_step _ t hstep]; exact ih ht

def transferStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

lemma exists_iterate_transferStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = transferStmt kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (cfg_ext rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine exists_iterate_step ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
          Function.update_of_ne hk]; rfl

abbrev filterMapΓ (αΓ βΓ : Type) : Fin 3 → Type | 0 => αΓ | 1 | 2 => βΓ

def filterMapProg (αΓ βΓ : Type) (bOpt : Option βΓ) (p : αΓ → Option βΓ) :
    Bool → TM2.Stmt (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))
  | false =>
    match bOpt with
    | none =>
      .pop 0 (fun _ o ↦ o.map fun _ ↦ none)
        (.branch Option.isSome (.load (fun _ ↦ none) (.goto fun _ ↦ false))
          (.load (fun _ ↦ none) .halt))
    | some b₀ =>
      .pop 0 (fun _ o ↦ o.map p)
        (.branch Option.isSome
          (.branch (fun v ↦ (v.getD none).isSome)
            (.push 1 (fun v ↦ (v.getD none).getD b₀) (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
            (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
          (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => transferStmt 1 2 id (fun v ↦ v.getD none) (fun o ↦ o.map some) none true none bOpt

def filterMapCfg (αΓ βΓ : Type) (l : Option Bool) (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
    TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def filterMapListComputableInPolyTime (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (List.filterMap p) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := filterMapΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Option (Option βΓ), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := filterMapProg αΓ βΓ (sampleOpt βΓ) p }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun L := by
    let bOpt := sampleOpt βΓ
    let prog := filterMapProg αΓ βΓ bOpt p
    have hev : ∃ s ≤ 2 * L.length + 2,
        (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) L [] [])) =
          some (filterMapCfg αΓ βΓ none [] [] (L.filterMap p)) := by
      rcases hb : bOpt with _ | b₀
      · have hp_none : ∀ a, p a = none := fun a ↦ by
          rcases hpa : p a with _ | b; · rfl
          have h := sampleOpt_isSome b; change bOpt.isSome = true at h; rw [hb] at h; cases h
        have hflt : L.filterMap p = [] := by
          induction L with | nil => rfl | cons a _ ih => simp [hp_none a, ih]
        rw [hflt]
        have hclr : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u [] [])) =
              some (filterMapCfg αΓ βΓ none [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            rw [List.length_cons, Nat.add_right_comm]
            refine exists_iterate_step ?_ ih
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases hclr L with ⟨s, hs, h⟩; exact ⟨s, hs.trans (by omega), h⟩
      · have h1 : ∀ (u : List αΓ) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u acc [])) =
              some (filterMapCfg αΓ βΓ (some true) [] ((u.filterMap p).reverse ++ acc) []) := by
          intro u; induction u with
          | nil =>
            intro acc; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons a as ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpa : p a with _ | b
            · simp only [List.filterMap_cons_none hpa]
              refine exists_iterate_step ?_ (ih acc)
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpa, List.reverse_cons, List.append_assoc,
                List.singleton_append]
              refine exists_iterate_step ?_ (ih (b :: acc))
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1L := h1 L []; rw [List.append_nil] at h1L
        let emptyStk : ∀ k : Fin 3, List (filterMapΓ αΓ βΓ k) := fun _ ↦ []
        have hcfg_mid : filterMapCfg αΓ βΓ (some true) [] (L.filterMap p).reverse [] =
            ⟨some true, none,
              Function.update (Function.update emptyStk 1 (L.filterMap p).reverse) 2 []⟩ :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_mid] at h1L
        have h2 := exists_iterate_transferStmt prog 1 2 (by decide) id
          (fun v ↦ v.getD none) (fun o ↦ o.map some) none (fun _ ↦ rfl) rfl
          true none bOpt sampleOpt_isSome rfl emptyStk (L.filterMap p).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        have hcfg_end :
            (⟨none, none, Function.update (Function.update emptyStk 1 []) 2 (L.filterMap p)⟩ :
              TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))) =
            filterMapCfg αΓ βΓ none [] [] (L.filterMap p) :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_end] at h2
        rcases exists_iterate_trans h1L h2 with ⟨s, hs, htot⟩
        exact ⟨s, hs.trans (by have := List.length_filterMap_le p L; omega), htot⟩
    let instΓ0 : Fintype (filterMapΓ αΓ βΓ 0) := inferInstanceAs (Fintype αΓ)
    have hmapL : List.map (Equiv.refl αΓ).invFun L = L := List.map_id L
    have hmapOut : List.map (Equiv.refl βΓ).invFun (L.filterMap p) = L.filterMap p :=
      List.map_id (L.filterMap p)
    dsimp only [id_eq]
    rw [hmapL, hmapOut]
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (filterMapΓ αΓ βΓ) instΓ0 Bool _ false
        (Option (Option βΓ)) _ none prog (L : List (filterMapΓ αΓ βΓ 0))
        (L.filterMap p : List (filterMapΓ αΓ βΓ 2)) (2 * L.length + 2)
        (filterMapCfg αΓ βΓ (some false) L [] [])
        (filterMapCfg αΓ βΓ none [] [] (L.filterMap p))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev) ?_
    simp

@[simp]
lemma filterMapListComputableInPolyTime_time (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    (filterMapListComputableInPolyTime αΓ βΓ p).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def fstComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) αΓ Sum.getLeft?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getLeft? = ea p.1 := by
        simp [encodeProdList_def, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

@[simp]
lemma fstComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (fstComputableInPolyTime ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def sndComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) βΓ Sum.getRight?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getRight? = eb p.2 := by
        simp [encodeProdList_def, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

@[simp]
lemma sndComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (sndComputableInPolyTime ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

end Turing

namespace Computability

open Turing

theorem computableInPolyTime_id {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea ea id := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨idComputableInPolyTime ea⟩

theorem computableInPolyTime_const {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b₀) := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨constComputableInPolyTime ea eb b₀⟩

theorem computableInPolyTime_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨fstComputableInPolyTime ea eb⟩

theorem computableInPolyTime_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨sndComputableInPolyTime ea eb⟩

end Computability

end

end PLM33

section PLM34

section

namespace Turing

open Computability StateTransition

abbrev CompK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit

abbrev CompΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

abbrev compΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    CompK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr () => βΓ

noncomputable def TM2ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f) (h₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ h₂.inputAlphabet
  let K' := CompK h₁.tm.K h₂.tm.K
  let Γ' := compΓ h₁.tm.Γ h₂.tm.Γ βΓ
  let Λ' := CompΛ h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr false =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr ()) h₁.outputAlphabet
        (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none)) v₀
        (.inr false) (some (.inr true)) (sampleOpt βΓ)
    | .inr true =>
      transferStmt (.inr ()) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ s.2.2.2) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o)) v₀
        (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
  let B₁ := h₁.outputBoundPoly
  let pTime : Polynomial ℕ := h₁.time + Polynomial.C 2 * B₁ + Polynomial.C 2 + h₂.time.comp B₁
  let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
  refine
    { tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ',
              Λ := Λ', main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := prog }
      inputAlphabet := h₁.inputAlphabet, outputAlphabet := h₂.outputAlphabet, time := pTime
      outputsFun := fun a ↦ ?_ }
  let in₁ := (ea a).map h₁.inputAlphabet.invFun
  let mid := eb (f a)
  let out₁ := mid.map h₁.outputAlphabet.invFun
  let in₂ := mid.map h₂.inputAlphabet.invFun
  let out₂ := (ec (g (f a))).map h₂.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  have hout₁ := h₁.outputsFun a
  have hp₁ : ∃ s ≤ h₁.time.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | ⟨⟩)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]
            simp [mkStk₁, hk]
        · rfl
        · rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_end : liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, halt₁, haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
        by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [injK₁]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) | .inr () => rfl
  rw [hcfg₁_end] at hp₁
  have hp_rev₁ := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
    h₁.outputAlphabet (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none))
    v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (sampleOpt βΓ) sampleOpt_isSome rfl
    emptyStk (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr ())))
  have hout₁_map : out₁.reverse.map h₁.outputAlphabet ++ [] = mid.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hout₁_map] at hp_rev₁
  have hstk_mid :
      Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) []) (.inr ()) mid.reverse =
      Function.update (Function.update emptyStk (.inr ()) mid.reverse) (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | u)
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₂ h₂.tm.k₀ ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [emptyStk, injK₁]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
          hk (Sum.inl.inj (Sum.inl.inj h)))]
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₁ h₁.tm.k₁ ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [emptyStk, injK₂]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
          hk (Sum.inr.inj (Sum.inl.inj h)))]; rfl
    · cases u
      rw [Function.update_self,
        Function.update_of_ne (a := (Sum.inr () : K')) (a' := injK₂ h₂.tm.k₀)
          (fun h ↦ nomatch h),
        Function.update_self]
  rw [hstk_mid] at hp_rev₁
  have hp_rev₂ := exists_iterate_transferStmt prog (.inr ()) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    sampleOpt_isSome rfl emptyStk (mid.reverse : List (Γ' (.inr ())))
    ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hmid_map : mid.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hmid_map] at hp_rev₂
  have hcfg₂_start :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update emptyStk (.inr ()) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ none (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, init₂, initList, emptyStk]
        by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
          simp [hk]
  rw [hcfg₂_start] at hp_rev₂
  have hout₂ := h₂.outputsFun (f a)
  have hp₂ : ∃ s ≤ h₂.time.eval mid.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | ⟨⟩)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
            simp [mkStk₂, hk]
        · rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ pTime.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ B₁.eval (ea a).length := h₁.length_output_le a
    have ht2_le : h₂.time.eval mid.length ≤ (h₂.time.comp B₁).eval (ea a).length := by
      rw [Polynomial.eval_comp]; exact h₂.time.monotone_eval_nat hmid_le
    have hout₁_len : out₁.length = mid.length := by simp [out₁]
    have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
  refine @outputsInTimeOfExists K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ h₁.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (pTime.eval (ea a).length)
    (liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
    (liftCfg injK₂ injΛ₂ none
      (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [liftCfg, mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [liftCfg, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((k | _) | ⟨⟩)
    · simp [liftCfg, mkStk₁, init₁, initList, show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    · rfl
    · rfl
  · rcases j with ((_ | k) | ⟨⟩)
    · rfl
    · simp [liftCfg, mkStk₂, halt₂, haltList, show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
    · rfl

abbrev ProdK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6

abbrev ProdΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7

abbrev prodΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (αΓ βΓ γΓ : Type) : ProdK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ
  | .inr 3 => βΓ
  | .inr 4 => γΓ
  | .inr 5 => βΓ ⊕ γΓ

abbrev ProdScratch (αΓ Γ₁₀ Γ₂₀ βΓ γΓ : Type) :=
  Option (αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))

noncomputable def TM2ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f₁ : α → β} {f₂ : α → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime ea ec f₂) :
    TM2ComputableInPolyTime ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ h₁.inputAlphabet
  let K' := ProdK h₁.tm.K h₂.tm.K
  let Γ' := prodΓ h₁.tm.Γ h₂.tm.Γ αΓ βΓ γΓ
  let Λ' := ProdΛ h₁.tm.Λ h₂.tm.Λ
  let Scratch := ProdScratch αΓ (h₁.tm.Γ h₁.tm.k₀) (h₂.tm.Γ h₂.tm.k₀) βΓ γΓ
  let σ' := h₁.tm.σ × h₂.tm.σ × Scratch
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦ (h₁.tm.initialState, h₂.tm.initialState, x)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inr 0 =>
      match sampleOpt αΓ with
      | none => .goto (fun _ ↦ .inr 1)
      | some d =>
        .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
          (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
              (.push (.inr 2) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
                (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
    | .inr 1 =>
      transferStmt (.inr 1) (injK₁ h₁.tm.k₀) h₁.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
        (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀
        (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀))
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr 2 =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr 3) h₁.outputAlphabet
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
        (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀
        (.inr 2) (some (.inr 3)) (sampleOpt βΓ)
    | .inr 3 =>
      transferStmt (.inr 2) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
        (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀
        (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ (some (.inr 4))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
    | .inr 4 =>
      transferStmt (injK₂ h₂.tm.k₁) (.inr 4) h₂.outputAlphabet
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
        (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀
        (.inr 4) (some (.inr 5)) (sampleOpt γΓ)
    | .inr 5 =>
      transferStmt (.inr 4) (.inr 5) Sum.inr
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ))
    | .inr 6 =>
      transferStmt (.inr 3) (.inr 5) Sum.inl
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 6) none (sampleOpt (βΓ ⊕ γΓ))
  let B₁ := h₁.outputBoundPoly
  let B₂ := h₂.outputBoundPoly
  let pTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 7 + h₁.time + h₂.time +
      Polynomial.C 2 * B₁ + Polynomial.C 2 * B₂
  refine
    { tm := { K := K', k₀ := .inr 0, k₁ := .inr 5, Γ := Γ', Λ := Λ', main := .inr 0,
              σ := σ', initialState := v₀, Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prog }
      inputAlphabet := Equiv.refl αΓ, outputAlphabet := Equiv.refl (βΓ ⊕ γΓ), time := pTime
      outputsFun := fun a ↦ ?_ }
  let L := ea a
  let y₁ := eb (f₁ a)
  let y₂ := ec (f₂ a)
  let in₁ := L.map h₁.inputAlphabet.invFun
  let out₁ := y₁.map h₁.outputAlphabet.invFun
  let in₂ := L.map h₂.inputAlphabet.invFun
  let out₂ := y₂.map h₂.outputAlphabet.invFun
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  let instΓ0 : Fintype (Γ' (.inr 0)) := inferInstanceAs (Fintype αΓ)
  have hmap_in : List.map (Equiv.refl αΓ).invFun (ea a) = L := List.map_id L
  have hmap_out : List.map (Equiv.refl (βΓ ⊕ γΓ)).invFun (encodeProdList eb ec (f₁ a, f₂ a)) =
      y₁.map Sum.inl ++ y₂.map Sum.inr := by
    rw [encodeProdList_apply]; exact List.map_id _
  rw [hmap_in, hmap_out]
  have hp0 : ∃ s ≤ L.length + 1,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
        some ⟨some (.inr 1), v₀,
          Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
            (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
    rcases ha : sampleOpt αΓ with _ | d
    · cases hL : L with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
        simp only [prog, ha, TM2.stepAux]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      | cons x _ => have h := sampleOpt_isSome x; rw [ha] at h; cases h
    · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1,
          (flip bind (TM2.step prog))^[s]
            (some ⟨some (.inr 0), v₀,
              Function.update (Function.update (Function.update emptyStk (.inr 0) u) (.inr 2) r₂)
                (.inr 1) r₁⟩) =
            some ⟨some (.inr 1), v₀,
              Function.update (Function.update emptyStk (.inr 2) (u.reverse ++ r₂))
                (.inr 1) (u.reverse ++ r₁)⟩ := by
        intro u; induction u with
        | nil =>
          intro r₁ r₂; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
        | cons x xs ih =>
          intro r₁ r₂
          rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.append_assoc, List.singleton_append]
          refine exists_iterate_step ?_ (ih (x :: r₁) (x :: r₂))
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      have h0eq : Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0))) =
          Function.update (Function.update (Function.update emptyStk (.inr 0) L) (.inr 2) [])
            (.inr 1) [] :=
        funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
      rw [h0eq]; simpa only [List.append_nil] using hdup L [] []
  let base₂ := Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2)))
  have hp0_eq : Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
      Function.update (Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))))
        (injK₁ h₁.tm.k₀) [] := by
    funext j; rcases j with ((k | _) | j)
    · by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [base₂, emptyStk, injK₁, *]
    · rfl
    · fin_cases j <;> rfl
  rw [hp0_eq] at hp0
  have hp1 := exists_iterate_transferStmt prog (.inr 1) (injK₁ h₁.tm.k₀) (fun h ↦ nomatch h)
    h₁.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
    (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl
    (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀)) sampleOpt_isSome rfl
    base₂ (L.reverse : List (Γ' (.inr 1))) ([] : List (Γ' (injK₁ h₁.tm.k₀)))
  have hin₁_eq : L.reverse.reverse.map h₁.inputAlphabet.symm ++ [] = in₁ := by simp [in₁]
  rw [hin₁_eq, List.length_reverse] at hp1
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inl k) => S k
    | .inr 2 => L.reverse
    | .inl (.inr _) | .inr 0 | .inr 1 | .inr 3 | .inr 4 | .inr 5 => []
  have hcfg₁_in :
      (⟨some (injΛ₁ h₁.tm.main), v₀,
        Function.update (Function.update base₂ (.inr 1) []) (injK₁ h₁.tm.k₀) in₁⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₁ injΛ₁ (some (.inr 2)) (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · dsimp only [liftCfg, mkStk₁, init₁, initList, base₂, emptyStk, injK₁, Function.comp_apply]
      by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_in] at hp1
  have hout₁ := h₁.outputsFun a
  have hp2 : ∃ s ≤ h₁.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr 2))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | j)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
        · rfl
        · fin_cases j <;> rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_out : liftCfg injK₁ injΛ₁ (some (.inr 2))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁ =
      ⟨some (.inr 2), v₀,
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []⟩ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · change (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁).stk (Sum.inl (Sum.inl k)) =
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []
          (Sum.inl (Sum.inl k))
      dsimp only [liftCfg, mkStk₁, halt₁, haltList, base₂, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 3 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [injK₁]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := injK₁ h₁.tm.k₁)
          (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 2 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_out] at hp2
  have hp3 := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
    h₁.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
    (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 2) (some (.inr 3)) (sampleOpt βΓ) sampleOpt_isSome rfl
    base₂ (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr 3)))
  have hy₁_eq : out₁.reverse.map h₁.outputAlphabet ++ [] = y₁.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hy₁_eq] at hp3
  let baseOut₁ := Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3)))
  have hstk_34 :
      Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) []) (.inr 3) y₁.reverse =
      Function.update (Function.update baseOut₁ (.inr 2) (L.reverse : List (Γ' (.inr 2))))
        (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | j)
    · by_cases hk : k = h₁.tm.k₁ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_34] at hp3
  have hp4 := exists_iterate_transferStmt prog (.inr 2) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
    (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀ (fun _ ↦ rfl) rfl
    (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀)) sampleOpt_isSome rfl
    baseOut₁ (L.reverse : List (Γ' (.inr 2))) ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hin₂_eq : L.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hin₂_eq, List.length_reverse] at hp4
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inr k) => S k
    | .inr 3 => y₁.reverse
    | .inl (.inl _) | .inr 0 | .inr 1 | .inr 2 | .inr 4 | .inr 5 => []
  have hcfg₂_in :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update baseOut₁ (.inr 2) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ (some (.inr 4)) (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · dsimp only [liftCfg, mkStk₂, init₂, initList, baseOut₁, emptyStk, injK₂, Function.comp_apply]
      by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · fin_cases j <;> rfl
  rw [hcfg₂_in] at hp4
  have hout₂ := h₂.outputsFun a
  have hp5 : ∃ s ≤ h₂.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ (some (.inr 4))
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | j)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mkStk₂, hk]
        · fin_cases j <;> rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hcfg₂_out : liftCfg injK₂ injΛ₂ (some (.inr 4))
      (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂ =
      ⟨some (.inr 4), v₀,
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []⟩ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · change (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂).stk (Sum.inl (Sum.inr k)) =
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []
          (Sum.inl (Sum.inr k))
      dsimp only [liftCfg, mkStk₂, halt₂, haltList, baseOut₁, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 4 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₁
      · subst hk; simp [injK₂]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := injK₂ h₂.tm.k₁)
          (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 3 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · fin_cases j <;> rfl
  rw [hcfg₂_out] at hp5
  have hp6 := exists_iterate_transferStmt prog (injK₂ h₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
    h₂.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
    (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 4) (some (.inr 5)) (sampleOpt γΓ) sampleOpt_isSome rfl
    baseOut₁ (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) ([] : List (Γ' (.inr 4)))
  have hy₂_eq : out₂.reverse.map h₂.outputAlphabet ++ [] = y₂.reverse := by
    simp [out₂, ← List.map_reverse]
  rw [hy₂_eq] at hp6
  have hstk_67 :
      Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) []) (.inr 4) y₂.reverse =
      Function.update (Function.update baseOut₁ (.inr 4) (y₂.reverse : List (Γ' (.inr 4))))
        (.inr 5) [] := by
    funext j; rcases j with ((_ | k) | j)
    · rfl
    · by_cases hk : k = h₂.tm.k₁ <;> [subst hk; skip] <;> simp [baseOut₁, emptyStk, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_67] at hp6
  have hp7 := exists_iterate_transferStmt prog (.inr 4) (.inr 5) (fun h ↦ by cases h) Sum.inr
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    baseOut₁ (y₂.reverse : List (Γ' (.inr 4))) ([] : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp7
  have hstk_78 : Function.update (Function.update baseOut₁ (.inr 4) []) (.inr 5) (y₂.map Sum.inr) =
      Function.update (Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3))))
        (.inr 5) (y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_78] at hp7
  have hp8 := exists_iterate_transferStmt prog (.inr 3) (.inr 5) (fun h ↦ by cases h) Sum.inl
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 6) none (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    emptyStk (y₁.reverse : List (Γ' (.inr 3))) (y₂.map Sum.inr : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.length_reverse] at hp8
  have hstk_end : Function.update (Function.update emptyStk (.inr 3) []) (.inr 5)
      (y₁.map Sum.inl ++ y₂.map Sum.inr) =
      Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_end] at hp8
  have hev_final : ∃ s ≤ pTime.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩ := by
    rcases exists_iterate_trans
      (exists_iterate_trans
        (exists_iterate_trans
          (exists_iterate_trans
            (exists_iterate_trans
              (exists_iterate_trans
                (exists_iterate_trans (exists_iterate_trans hp0 hp1) hp2) hp3) hp4) hp5) hp6) hp7)
      hp8 with ⟨s, hs, hev⟩
    have hy₁_le : y₁.length ≤ B₁.eval L.length := h₁.length_output_le a
    have hy₂_le : y₂.length ≤ B₂.eval L.length := h₂.length_output_le a
    have hout₁_len : out₁.length = y₁.length := by simp [out₁]
    have hout₂_len : out₂.length = y₂.length := by simp [out₂]
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]; omega
  refine @outputsInTimeOfExists K' _ _ (.inr 0) (.inr 5) Γ' instΓ0 Λ' _ (.inr 0) σ' _ v₀ prog
    (L : List (Γ' (.inr 0))) (y₁.map Sum.inl ++ y₂.map Sum.inr : List (Γ' (.inr 5)))
    (pTime.eval L.length)
    ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
    ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]

end Turing

namespace Computability

open Turing

theorem ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime eb ec g) :
    ComputableInPolyTime ea ec (g ∘ f) :=
  let ⟨Mf⟩ := hf; let ⟨Mg⟩ := hg; ⟨Mf.comp Mg⟩

theorem ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type} [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f₁ : α → β} {f₂ : α → γ}
    (hf₁ : ComputableInPolyTime ea eb f₁) (hf₂ : ComputableInPolyTime ea ec f₂) :
    ComputableInPolyTime ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := Fintype.ofFinite βΓ
  let _ := Fintype.ofFinite γΓ
  let ⟨M₁⟩ := hf₁; let ⟨M₂⟩ := hf₂; exact ⟨M₁.prodMk M₂⟩

end Computability

end

end PLM34

section PLM35

section

namespace Computability

open Turing

end Computability

namespace Turing

open Computability StateTransition

noncomputable def unaryBoolComputableInPolyTime (op : Bool → Bool) :
    TM2ComputableInPolyTime encodeBool encodeBool op where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun () ↦ .pop false (fun _ o ↦ o)
        (.push true (fun s ↦ op (s.getD false)) (.load (fun _ ↦ none) .halt)) }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b :=
    { steps := 1
      evals_in_steps := congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> cases b <;> rfl)
      steps_le_m := by simp }

noncomputable def notComputableInPolyTime :
    TM2ComputableInPolyTime encodeBool encodeBool Bool.not :=
  unaryBoolComputableInPolyTime Bool.not

abbrev binBoolΓ : Bool → Type | false => Bool ⊕ Bool | true => Bool

noncomputable def binaryBoolComputableInPolyTime (op : Bool → Bool → Bool) :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ op p.1 p.2) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := binBoolΓ, Λ := Unit, main := (),
      σ := Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool), initialState := (none, none),
      m := fun () ↦ .pop false (fun _ o₁ ↦ (o₁, none))
        (.pop false (fun s o₂ ↦ (s.1, o₂))
          (.push true (fun s ↦
              op (match s.1 with | some (.inl b) => b | _ => false)
                 (match s.2 with | some (.inr b) => b | _ => false))
            (.load (fun _ ↦ (none, none)) .halt))) }
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun := fun ⟨b₁, b₂⟩ ↦
    { steps := 1
      evals_in_steps := congrArg some
        (cfg_ext rfl rfl fun k ↦ by
          simp only [encodeProdList_apply, encodeBool]
          cases k <;> cases b₁ <;> cases b₂ <;> rfl)
      steps_le_m := by simp }

noncomputable def andComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 && p.2) :=
  binaryBoolComputableInPolyTime Bool.and

noncomputable def orComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 || p.2) :=
  binaryBoolComputableInPolyTime Bool.or

def unaryUnit_PL35 (n : ℕ) : List Unit := List.replicate n ()

noncomputable def lengthUnaryComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) :
    TM2ComputableInPolyTime ea unaryUnit_PL35 (fun a ↦ (ea a).length) := by
  let M := filterMapListComputableInPolyTime αΓ Unit (fun _ ↦ some ())
  refine
    { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
      time := M.time, outputsFun := fun a ↦ ?_ }
  have hflt : (ea a).filterMap (fun _ ↦ some ()) = unaryUnit_PL35 (ea a).length := by
    dsimp only [unaryUnit_PL35]
    induction ea a with | nil => rfl | cons _ _ ih => simp [List.replicate_succ, ih]
  simpa only [id_eq, hflt] using M.outputsFun (ea a)

noncomputable def addUnaryComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35) unaryUnit_PL35
      (fun p ↦ p.1 + p.2) :=
  let M := lengthUnaryComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35)
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
    time := M.time, outputsFun := fun ⟨m, n⟩ ↦ by simpa [unaryUnit_PL35] using M.outputsFun (m, n) }

abbrev mulΓ : Fin 5 → Type | 0 => Unit ⊕ Unit | 1 | 2 | 3 | 4 => Unit

def mulProg : Fin 5 → TM2.Stmt mulΓ (Fin 5) (Option (Unit ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)) (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 3 (fun _ ↦ ()) (.push 4 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
  | 3 =>
    .pop 3 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 4 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 4)) (.load (fun _ ↦ none) .halt))

def mulCfg (l : Option (Fin 5)) (u₀ : List (Unit ⊕ Unit)) (n₁ n₂ n₃ n₄ : ℕ) :
    TM2.Cfg mulΓ (Fin 5) (Option (Unit ⊕ Unit)) :=
  ⟨l, none, fun
    | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ ()
    | 3 => List.replicate n₃ () | 4 => List.replicate n₄ ()⟩

noncomputable def mulUnaryComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35) unaryUnit_PL35
      (fun p ↦ p.1 * p.2) where
  tm :=
    { K := Fin 5, k₀ := 0, k₁ := 4, Γ := mulΓ, Λ := Fin 5, main := 0,
      σ := Option (Unit ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := mulProg }
  inputAlphabet := Equiv.refl (Unit ⊕ Unit)
  outputAlphabet := Equiv.refl Unit
  time := (Polynomial.X + Polynomial.C 2) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
  outputsFun := fun ⟨m, n⟩ ↦ by
    let L := encodeProdList unaryUnit_PL35 unaryUnit_PL35 (m, n)
    let instΓ0 : Fintype (mulΓ 0) := inferInstanceAs (Fintype (Unit ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Unit ⊕ Unit)).invFun
        (encodeProdList unaryUnit_PL35 unaryUnit_PL35 (m, n)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Unit).invFun (unaryUnit_PL35 (m * n)) =
        unaryUnit_PL35 (m * n) := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Unit ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 0) u a b 0 0)) =
          some (mulCfg (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) 0 0) := by
      intro u; induction u with
      | nil =>
        intro a b; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with ⟨⟩ | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine exists_iterate_step ?_ (ih (a + 1) b)
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine exists_iterate_step ?_ (ih a (b + 1))
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hinner : ∀ (b c out a : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 2) [] a b c out)) =
          some (mulCfg (some 3) [] a 0 (c + b) (out + b)) := fun b ↦ by
      induction b with
      | zero =>
        intro c out a; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro c out a; rw [Nat.add_right_comm]
        have heq := ih (c + 1) (out + 1) a
        rw [show c + 1 + b = c + (b + 1) by omega, show out + 1 + b = out + (b + 1) by omega] at heq
        refine exists_iterate_step ?_ heq
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hrestore : ∀ (c b out a : ℕ), ∃ s ≤ c + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 3) [] a b c out)) =
          some (mulCfg (some 1) [] a (b + c) 0 out) := fun c ↦ by
      induction c with
      | zero =>
        intro b out a; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ c ih =>
        intro b out a; rw [Nat.add_right_comm]
        have heq := ih (b + 1) out a
        rw [show b + 1 + c = b + (c + 1) by omega] at heq
        refine exists_iterate_step ?_ heq
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have houter : ∀ (a b out : ℕ), ∃ s ≤ a * (2 * b + 3) + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 1) [] a b 0 out)) =
          some (mulCfg (some 4) [] 0 b 0 (out + a * b)) := fun a ↦ by
      induction a with
      | zero =>
        intro b out; simp only [Nat.zero_mul, Nat.add_zero]
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b out
        have hstep0 : TM2.step mulProg (mulCfg (some 1) [] (a + 1) b 0 out) =
            some (mulCfg (some 2) [] a b 0 out) :=
          congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
        have h1 := hinner b 0 out a; rw [Nat.zero_add] at h1
        have h2 := hrestore b 0 (out + b) a; rw [Nat.zero_add] at h2
        have h3 := ih b (out + b)
        rw [show out + b + a * b = out + (a + 1) * b by rw [Nat.succ_mul]; omega] at h3
        rcases exists_iterate_step hstep0 (exists_iterate_trans (exists_iterate_trans h1 h2) h3)
          with ⟨s, hs, hev⟩
        exact ⟨s, hs.trans (by
          have : (a + 1) * (2 * b + 3) = a * (2 * b + 3) + (2 * b + 3) :=
            Nat.add_one_mul a (2 * b + 3)
          omega), hev⟩
    have hclear : ∀ (b out : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 4) [] 0 b 0 out)) =
          some (mulCfg none [] 0 0 0 out) := fun b ↦ by
      induction b with
      | zero =>
        intro out; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro out; rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ (ih out)
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, List.replicate_succ])
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = m := by
      simp [L, unaryUnit_PL35, List.filter_append, List.filter_replicate]
    have hfr : (L.filter Sum.isRight).length = n := by
      simp [L, unaryUnit_PL35, List.filter_append, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have ho0 := houter m n 0; rw [Nat.zero_add] at ho0
    have hev_final : ∃ s ≤ (L.length + 2) * (2 * L.length + 4),
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 0) L 0 0 0 0)) =
          some (mulCfg none [] 0 0 0 (m * n)) := by
      rcases exists_iterate_trans (exists_iterate_trans hs0 ho0) (hclear n (m * n))
        with ⟨s, hs, hev⟩
      have hlen : L.length = m + n := by simp [L, unaryUnit_PL35]
      refine ⟨s, hs.trans ?_, hev⟩
      rw [hlen]
      have hmono : m * (2 * n + 3) ≤ (m + n) * (2 * (m + n) + 3) :=
        Nat.mul_le_mul (Nat.le_add_right m n) (by omega)
      have hexp1 : (m + n + 2) * (2 * (m + n) + 4) =
          (m + n + 2) * (2 * (m + n)) + (m + n + 2) * 4 := Nat.mul_add _ _ _
      have hexp2 : (m + n + 2) * (2 * (m + n)) =
          (m + n) * (2 * (m + n)) + 2 * (2 * (m + n)) := Nat.add_mul _ _ _
      have hexp3 : (m + n) * (2 * (m + n) + 3) =
          (m + n) * (2 * (m + n)) + (m + n) * 3 := Nat.mul_add _ _ _
      omega
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 5) _ _ 0 4 mulΓ instΓ0 (Fin 5) _ 0
        (Option (Unit ⊕ Unit)) _ none mulProg (L : List (mulΓ 0))
        (List.replicate (m * n) () : List (mulΓ 4))
        ((L.length + 2) * (2 * L.length + 4))
        (mulCfg (some 0) L 0 0 0 0) (mulCfg none [] 0 0 0 (m * n))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

abbrev cmpΓ : Fin 4 → Type | 0 => Bool ⊕ Unit | 1 | 2 => Unit | 3 => Bool

def cmpProg : Fin 4 → TM2.Stmt cmpΓ (Fin 4) (Option (Bool ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
        (.load (fun _ ↦ none) (.goto fun _ ↦ 1)) (.load (fun _ ↦ none) (.goto fun _ ↦ 3))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2))
      (.push 3 (fun _ ↦ true) (.load (fun _ ↦ none) .halt)))
  | 3 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3))
      (.push 3 (fun _ ↦ false) (.load (fun _ ↦ none) .halt)))

def cmpCfg (l : Option (Fin 4)) (u₀ : List (Bool ⊕ Unit)) (n₁ n₂ : ℕ) (out : List Bool) :
    TM2.Cfg cmpΓ (Fin 4) (Option (Bool ⊕ Unit)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ () | 3 => out⟩

noncomputable def unaryLeCompareComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit_PL35) encodeBool
      (fun p ↦ decide (p.1.length ≤ p.2)) where
  tm :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := cmpΓ, Λ := Fin 4, main := 0,
      σ := Option (Bool ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Unit)), m := cmpProg }
  inputAlphabet := Equiv.refl (Bool ⊕ Unit)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨w, B⟩ ↦ by
    let L := encodeProdList (id : List Bool → List Bool) unaryUnit_PL35 (w, B)
    let instΓ0 : Fintype (cmpΓ 0) := inferInstanceAs (Fintype (Bool ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Bool ⊕ Unit)).invFun
        (encodeProdList (id : List Bool → List Bool) unaryUnit_PL35 (w, B)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodeBool (decide (w.length ≤ B))) =
        [decide (w.length ≤ B)] := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Bool ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 0) u a b [])) =
          some (cmpCfg (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) []) := by
      intro u; induction u with
      | nil =>
        intro a b; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with bit | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine exists_iterate_step ?_ (ih (a + 1) b)
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine exists_iterate_step ?_ (ih a (b + 1))
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hclearT : ∀ b : ℕ, ∃ s ≤ b + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 2) [] 0 b [])) =
          some (cmpCfg none [] 0 0 [true]) := fun b ↦ by
      induction b with
      | zero =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hclearF : ∀ a : ℕ, ∃ s ≤ a + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 3) [] a 0 [])) =
          some (cmpCfg none [] 0 0 [false]) := fun a ↦ by
      induction a with
      | zero =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        rw [Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
    have hcmp : ∀ (a b : ℕ), ∃ s ≤ a + b + 2,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 1) [] a b [])) =
          some (cmpCfg none [] 0 0 [decide (a ≤ b)]) := fun a ↦ by
      induction a with
      | zero =>
        intro b; simp only [Nat.zero_le, decide_true, Nat.zero_add]
        refine exists_iterate_step ?_ (hclearT b)
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b; cases b with
        | zero =>
          rw [show decide (a + 1 ≤ 0) = false by simp, Nat.add_zero]
          have hst : TM2.step cmpProg (cmpCfg (some 1) [] (a + 1) 0 []) =
              some (cmpCfg (some 3) [] a 0 []) :=
            congrArg some (cfg_ext rfl rfl fun i ↦ by
              fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
          rcases exists_iterate_step hst (hclearF a) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
        | succ b =>
          simp only [Nat.succ_le_succ_iff]
          have hst : TM2.step cmpProg (cmpCfg (some 1) [] (a + 1) (b + 1) []) =
              some (cmpCfg (some 1) [] a b []) :=
            congrArg some (cfg_ext rfl rfl fun i ↦ by
              fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, List.replicate_succ])
          rcases exists_iterate_step hst (ih b) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = w.length := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isLeft = w.map Sum.inl := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, unaryUnit_PL35, List.filter_append, h1]
    have hfr : (L.filter Sum.isRight).length = B := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isRight = [] := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, unaryUnit_PL35, List.filter_append, h1, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have hev_final : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 0) L 0 0 [])) =
          some (cmpCfg none [] 0 0 [decide (w.length ≤ B)]) := by
      rcases exists_iterate_trans hs0 (hcmp w.length B) with ⟨s, hs, hev⟩
      have hlen : L.length = w.length + B := by simp [L, unaryUnit_PL35]
      exact ⟨s, hs.trans (by omega), hev⟩
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 4) _ _ 0 3 cmpΓ instΓ0 (Fin 4) _ 0
        (Option (Bool ⊕ Unit)) _ none cmpProg (L : List (cmpΓ 0))
        ([decide (w.length ≤ B)] : List (cmpΓ 3))
        (2 * L.length + 3)
        (cmpCfg (some 0) L 0 0 []) (cmpCfg none [] 0 0 [decide (w.length ≤ B)])
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

end Turing

namespace Computability

open Turing

end Computability

end

end PLM35

section PLM36

section

namespace Computability

def unaryUnit (n : ℕ) : List Unit := List.replicate n ()

@[simp] lemma length_unaryUnit (n : ℕ) : (unaryUnit n).length = n := by simp [unaryUnit]

@[simp] lemma unaryUnit_zero : unaryUnit 0 = [] := by rfl

@[simp] lemma unaryUnit_succ (n : ℕ) : unaryUnit (n + 1) = () :: unaryUnit n := by rfl

def iterUnary {α : Type} (step : (α × ℕ) × List Bool → List Bool) (init : α → List Bool)
    (x : α) : ℕ → List Bool
  | 0 => init x
  | k + 1 => step ((x, k), iterUnary step init x k)

@[simp] lemma iterUnary_zero {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) : iterUnary step init x 0 = init x := by rfl

@[simp] lemma iterUnary_succ {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) (k : ℕ) :
    iterUnary step init x (k + 1) = step ((x, k), iterUnary step init x k) := by rfl

end Computability

namespace Turing

open Computability StateTransition

lemma stepOne {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b : TM2.Cfg Γ Λ σ} (h : TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
  exists_iterate_step h ⟨0, Nat.zero_le _, rfl⟩

lemma stepTrans {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b c : TM2.Cfg Γ Λ σ} {n : ℕ}
    (ht : ∃ s ≤ n, (flip bind (TM2.step p))^[s] (some b) = some c)
    (h : TM2.step p a = some b) :
    ∃ s ≤ n + 1, (flip bind (TM2.step p))^[s] (some a) = some c :=
  exists_iterate_step h ht

abbrev selectΓ (βΓ : Type) : Fin 3 → Type | 0 => Bool ⊕ (βΓ ⊕ βΓ) | 1 | 2 => βΓ

def pickBranch {βΓ : Type} (b : Bool) : Bool ⊕ (βΓ ⊕ βΓ) → Option βΓ
  | .inr (.inl x) => if b then some x else none
  | .inr (.inr x) => if b then none else some x
  | .inl _ => none

def selectProg (βΓ : Type) (bOpt : Option βΓ) :
    Fin 3 → TM2.Stmt (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))
  | 0 => .pop 0 (fun _ o ↦ (match o with | some (.inl b) => b | _ => false, none)) (.goto fun _ ↦ 1)
  | 1 => match bOpt with
    | none => .pop 0 (fun _ o ↦ (false, o)) (.branch (fun s ↦ s.2.isSome)
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 1)) (.load (fun _ ↦ (false, none)) .halt))
    | some d => .pop 0 (fun s o ↦ (s.1, o)) (.branch (fun s ↦ s.2.isSome)
        (.branch (fun s ↦ (s.2.bind (pickBranch s.1)).isSome)
          (.push 1 (fun s ↦ (s.2.bind (pickBranch s.1)).getD d)
            (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
          (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 2)))
  | 2 => transferStmt 1 2 id
      (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
      (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) 2 none bOpt

def selectCfg (βΓ : Type) (l : Option (Fin 3)) (flag : Bool)
    (u₀ : List (Bool ⊕ (βΓ ⊕ βΓ))) (u₁ u₂ : List βΓ) :
    TM2.Cfg (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) :=
  ⟨l, (flag, none), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def selectListComputableInPolyTime (βΓ : Type) [Fintype βΓ] :
    TM2ComputableInPolyTime
      (encodeProdList encodeBool (encodeProdList (id : List βΓ → List βΓ) (id : List βΓ → List βΓ)))
      (id : List βΓ → List βΓ) (fun p ↦ if p.1 then p.2.1 else p.2.2) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := selectΓ βΓ, Λ := Fin 3, main := 0,
      σ := Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)), initialState := (false, none),
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ))), m := selectProg βΓ (sampleOpt βΓ) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
    let bOpt := sampleOpt βΓ; let prog := selectProg βΓ bOpt
    let rest : List (Bool ⊕ (βΓ ⊕ βΓ)) := (y₁.map Sum.inl ++ y₂.map Sum.inr).map Sum.inr
    let L : List (Bool ⊕ (βΓ ⊕ βΓ)) := Sum.inl b :: rest
    have hL : encodeProdList encodeBool (encodeProdList id id) (b, (y₁, y₂)) = L := by
      simp [encodeProdList_apply, encodeBool, L, rest]
    have hstep0 : TM2.step prog (selectCfg βΓ (some 0) false L [] []) =
        some (selectCfg βΓ (some 1) b rest [] []) :=
      congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
    have hpick : rest.filterMap (pickBranch b) = if b then y₁ else y₂ := by
      cases b <;> simp [rest, List.map_append, List.filterMap_append, List.filterMap_map,
        pickBranch, Function.comp_def]
    have hev : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 0) false L [] [])) =
          some (selectCfg βΓ none false [] [] (if b then y₁ else y₂)) := by
      rcases hb : bOpt with _ | d
      · have hnil : (if b then y₁ else y₂) = [] := by
          cases h : (if b then y₁ else y₂) with
          | nil => rfl
          | cons x _ =>
            have hs := sampleOpt_isSome x
            rw [show sampleOpt βΓ = none from hb] at hs; cases hs
        rw [hnil]
        have hclr : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (fl : Bool), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 1) fl u [] [])) =
              some (selectCfg βΓ none false [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            intro fl; refine stepOne ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            intro fl; rw [List.length_cons, Nat.add_right_comm]
            refine stepTrans (ih false) ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases exists_iterate_step hstep0 (hclr rest b) with ⟨s, hs, h⟩
        exact ⟨s, hs.trans (by simp [L]; omega), h⟩
      · have hflt : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 1) b u acc [])) =
              some (selectCfg βΓ (some 2) false []
                ((u.filterMap (pickBranch b)).reverse ++ acc) []) := fun u ↦ by
          induction u with
          | nil =>
            intro acc; refine stepOne ?_; change some (TM2.stepAux (prog 1) (b, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons x _ ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpx : pickBranch b x with _ | y
            · simp only [List.filterMap_cons_none hpx]; refine stepTrans (ih acc) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, selectCfg, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpx, List.reverse_cons, List.append_assoc,
                List.singleton_append]; refine stepTrans (ih (y :: acc)) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, selectCfg, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1 := hflt rest []; rw [List.append_nil, hpick] at h1
        let emptyStk : ∀ k : Fin 3, List (selectΓ βΓ k) := fun _ ↦ []
        rw [show selectCfg βΓ (some 2) false [] (if b then y₁ else y₂).reverse [] =
            ⟨some 2, (false, none),
              Function.update (Function.update emptyStk 1 (if b then y₁ else y₂).reverse) 2 []⟩
            from cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl] at h1
        have h2 := exists_iterate_transferStmt prog 1 2 (by decide) id
          (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
          (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) (fun _ ↦ rfl) rfl
          2 none bOpt sampleOpt_isSome rfl emptyStk (if b then y₁ else y₂).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        rw [show (⟨none, (false, none), Function.update (Function.update emptyStk 1 []) 2
              (if b then y₁ else y₂)⟩ :
              TM2.Cfg (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))) =
            selectCfg βΓ none false [] [] (if b then y₁ else y₂)
            from cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl] at h2
        rcases exists_iterate_step hstep0 (exists_iterate_trans h1 h2) with ⟨s, hs, htot⟩
        have hlen : (if b then y₁ else y₂).length ≤ rest.length := by
          rw [← hpick]; exact List.length_filterMap_le (pickBranch b) rest
        exact ⟨s, hs.trans (by simp [L]; omega), htot⟩
    let instΓ0 : Fintype (selectΓ βΓ 0) := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ)))
    have hmi : List.map (Equiv.refl (Bool ⊕ (βΓ ⊕ βΓ))).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl βΓ).invFun (if b then y₁ else y₂) =
        if b then y₁ else y₂ := List.map_id _
    dsimp only [id_eq]; rw [hL, hmi, hmo]
    exact TM2OutputsInTime.mono (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (selectΓ βΓ) instΓ0
      (Fin 3) _ 0 (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) _ (false, none) prog L (if b then y₁ else y₂)
      (2 * L.length + 3) (selectCfg βΓ (some 0) false L [] [])
      (selectCfg βΓ none false [] [] (if b then y₁ else y₂))
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev)
      (by simp [L, rest])

noncomputable def mkBoolTM2 {β : Type} {eb : β → List Bool} {f : List Bool → β}
    {Λ : Type} [Fintype Λ] (main : Λ) (prog : Λ → TM2.Stmt (fun _ : Bool ↦ Bool) Λ (Option Bool))
    (c : ℕ)
    (h : ∀ L, ∃ s ≤ L.length + c,
      (flip bind (TM2.step prog))^[s] (some ⟨some main, none, fun | false => L | true => []⟩) =
        some ⟨none, none, fun | false => [] | true => eb (f L)⟩) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) eb f where
  tm := { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Λ, main := main,
          σ := Option Bool, initialState := none, m := prog }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C c
  outputsFun L := by
    have hmi : List.map (Equiv.refl Bool).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl Bool).invFun (eb (f L)) = eb (f L) := List.map_id _
    dsimp only [id_eq]; rw [hmi, hmo]
    exact TM2OutputsInTime.mono
      (outputsInTimeOfExists false true (fun _ ↦ Bool) Λ main (Option Bool) none prog L (eb (f L))
        (L.length + c) ⟨some main, none, fun | false => L | true => []⟩
        ⟨none, none, fun | false => [] | true => eb (f L)⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩ (h L)) (by simp)

def headDBoolProg : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ o ↦ o)
      (.push true (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => .pop false (fun _ o ↦ o) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ true)) (.load (fun _ ↦ none) .halt))

noncomputable def headDBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  mkBoolTM2 false headDBoolProg 2 fun L ↦ by
    let cfg (l : Option Bool) (u v : List Bool) :
        TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Option Bool) := ⟨l, none, fun | false => u | true => v⟩
    have hdrain : ∀ u : List Bool, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step headDBoolProg))^[s] (some (cfg (some true) u [L.headD false])) =
          some (cfg none [] [L.headD false]) := fun u ↦ by
      induction u with
      | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl))
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl))
    have h0 : TM2.step headDBoolProg (cfg (some false) L []) =
        some (cfg (some true) L.tail [L.headD false]) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by cases L <;> cases k <;> rfl)
    rcases exists_iterate_step h0 (hdrain L.tail) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

def revBoolProg : Unit → TM2.Stmt (fun _ : Bool ↦ Bool) Unit (Option Bool)
  | () => transferStmt false true id id id none () none (some false)

noncomputable def reverseBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      List.reverse :=
  mkBoolTM2 () revBoolProg 1 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have htr := exists_iterate_transferStmt revBoolProg false true (by decide) id id id none
      (fun _ ↦ rfl) rfl () none (some false) (fun _ ↦ rfl) rfl e L []
    rw [List.map_id, List.append_nil] at htr
    rw [show (Function.update (Function.update e false L) true []) = (fun | false => L | true => [])
      from funext fun | false => rfl | true => rfl,
      show (Function.update (Function.update e false []) true L.reverse) =
        (fun | false => [] | true => L.reverse) from funext fun | false => rfl | true => rfl] at htr
    exact htr

def revTailBoolProg : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ _ ↦ none) (.goto fun _ ↦ true)
  | true => transferStmt false true id id id none true none (some false)

noncomputable def revTailBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) :=
  mkBoolTM2 false revTailBoolProg 2 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have h0 : TM2.step revTailBoolProg ⟨some false, none, fun | false => L | true => []⟩ =
        some ⟨some true, none, Function.update (Function.update e false L.tail) true []⟩ :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl)
    have h1 := exists_iterate_transferStmt revTailBoolProg false true (by decide) id id id none
      (fun _ ↦ rfl) rfl true none (some false) (fun _ ↦ rfl) rfl e L.tail []
    rw [List.map_id, List.append_nil,
      show (Function.update (Function.update e false []) true L.tail.reverse) =
        (fun | false => [] | true => L.tail.reverse)
        from funext fun | false => rfl | true => rfl] at h1
    rcases exists_iterate_step h0 h1 with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

abbrev IterK (K : Type) := K ⊕ Fin 8

abbrev IterΛ (Λ : Type) := Λ ⊕ Fin 11

abbrev iterΓ {K : Type} (Γ : K → Type) (αΓ : Type) : IterK K → Type
  | .inl k => Γ k | .inr 0 => (αΓ ⊕ Unit) ⊕ Bool | .inr 1 | .inr 2 => αΓ
  | .inr 3 | .inr 4 | .inr 5 => Unit | .inr 6 | .inr 7 => Bool

abbrev IterScratch (αΓ Γ₀ : Type) := Option (((αΓ ⊕ Unit) ⊕ Bool) ⊕ Γ₀)

def iterStk {K : Type} {Γ : K → Type} {αΓ : Type}
    (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xRev xFwd : List αΓ)
    (nRem nIdx nTmp : ℕ) (stRev out : List Bool) : ∀ k' : IterK K, List (iterΓ Γ αΓ k')
  | .inl k => ms k | .inr 0 => u₀ | .inr 1 => xRev | .inr 2 => xFwd
  | .inr 3 => List.replicate nRem () | .inr 4 => List.replicate nIdx ()
  | .inr 5 => List.replicate nTmp () | .inr 6 => stRev | .inr 7 => out

def iterCfg {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} (k₀ : K) (v₀ : σ)
    (l : Option (IterΛ Λ)) (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool))
    (xRev xFwd : List αΓ) (nRem nIdx nTmp : ℕ) (stRev out : List Bool) :
    TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
  ⟨l, (v₀, none), iterStk ms u₀ xRev xFwd nRem nIdx nTmp stRev out⟩

def iterProg {K : Type} {Γ : K → Type} {Λ σ : Type} (k₀ k₁ : K) (main : Λ) (v₀ : σ)
    (m : Λ → TM2.Stmt Γ Λ σ) (αΓ : Type)
    (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ) :
    IterΛ Λ → TM2.Stmt (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀))
  | .inl l => liftStmt Sum.inl Sum.inl (some (.inr 7)) Prod.fst (fun s v ↦ (v, s.2)) (m l)
  | .inr l =>
    let go (i : Fin 11) := TM2.Stmt.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr i)
    match l with
    | 0 => match aOpt with
      | none => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
            (.push (.inr 3) (fun _ ↦ ()) (go 0))
            (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
              (go 0))) (go 1))
      | some d => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inl _))) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 0))
            (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
              (.push (.inr 3) (fun _ ↦ ()) (go 0))
              (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
                (go 0)))) (go 1))
    | 1 => .pop (.inr 3) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 2) (go 8))
    | 2 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inr (inA.symm (.inr b))))
        (.branch (fun s ↦ match s.2 with | some (.inr _) => true | _ => false)
          (.push (.inl k₀)
            (fun s ↦ match s.2 with | some (.inr z) => z | _ => inA.symm (.inr false)) (go 2))
          (go 3))
    | 3 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 5) (fun _ ↦ ()) (.push (.inl k₀) (fun _ ↦ inA.symm (.inl (.inr ()))) (go 3)))
          (.push (.inr 5) (fun _ ↦ ()) (go 4)))
    | 4 => .pop (.inr 5) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (.push (.inr 4) (fun _ ↦ ()) (go 4)) (go 5))
    | 5 => match aOpt with
      | none => .goto fun _ ↦ .inr 6
      | some d => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 2) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (.push (.inl k₀) (fun s ↦ inA.symm (.inl (.inl
                  (match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)))) (go 5)))
            (go 6))
    | 6 => match aOpt with
      | none => .goto fun _ ↦ .inl main
      | some d => .pop (.inr 2) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 6))
            (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inl main)))
    | 7 => .pop (.inl k₁) (fun _ o ↦ (v₀, o.map fun z ↦ .inl (.inr (outA z))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 7))
          (go 1))
    | 8 => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
        (.branch (fun s ↦ s.2.isSome) (go 8) (go 9))
    | 9 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 9) (go 10))
    | 10 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inl (.inr b)))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 7) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 10))
          (.load (fun _ ↦ (v₀, none)) .halt))

section IterHelpers

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type}
  (k₀ k₁ : K) (main : Λ) (v₀ : σ) (progM : Λ → TM2.Stmt Γ Λ σ)
  (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ)

lemma iterProg_split (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xr : List αΓ) (nr : ℕ)
    (sr : List Bool) (haOpt : ∀ _ : αΓ, aOpt.isSome) :
    ∃ s ≤ u₀.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) u₀ xr [] nr 0 0 sr [])) =
        some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) []
          ((u₀.filterMap fun | .inl (.inl a) => some a | _ => none).reverse ++ xr) []
          (nr + (u₀.filter fun | .inl (.inr _) => true | _ => false).length) 0 0
          ((u₀.filterMap fun | .inr b => some b | _ => none).reverse ++ sr) []) := by
  let c (l : Option (IterΛ Λ)) (u : List ((αΓ ⊕ Unit) ⊕ Bool)) (x : List αΓ) (n : ℕ)
      (s : List Bool) : TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
    iterCfg k₀ v₀ l (fun _ ↦ []) u x [] n 0 0 s []
  have hnil : ∀ x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) [] x n s) = some (c (some (.inr 1)) [] x n s) := fun _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hun : ∀ cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inr ()) :: cs) x n s) =
      some (c (some (.inr 0)) cs x (n + 1) s) := fun _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [c, iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ])
  have hbo : ∀ b cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inr b :: cs) x n s) =
      some (c (some (.inr 0)) cs x n (b :: s)) := fun _ _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hal : ∀ a cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inl a) :: cs) x n s) =
      some (c (some (.inr 0)) cs (a :: x) n s) := fun a _ _ _ _ ↦ by
    rcases ha : aOpt with _ | d
    · have := haOpt a; rw [ha] at this; cases this
    · exact congrArg some (cfg_ext rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  induction u₀ generalizing xr nr sr with
  | nil => exact stepOne (hnil xr nr sr)
  | cons ch cs ih =>
    rw [List.length_cons, Nat.add_right_comm]
    rcases ch with (a | ⟨⟩) | b
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact exists_iterate_step (hal a cs xr nr sr) (ih (a :: xr) nr sr)
    · simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte, List.length_cons]
      rw [show nr + ((cs.filter fun | .inl (.inr _) => true | _ => false).length + 1) =
        (nr + 1) + (cs.filter fun | .inl (.inr _) => true | _ => false).length by omega]
      exact exists_iterate_step (hun cs xr nr sr) (ih xr (nr + 1) sr)
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact exists_iterate_step (hbo b cs xr nr sr) (ih xr nr (b :: sr))

lemma iterProg_push_state (xr : List αΓ) (m k : ℕ) (st : List Bool) (acc : List (Γ k₀)) :
    ∃ s ≤ st.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k 0 st [])) =
        some (iterCfg k₀ v₀ (some (.inr 3))
          (Function.update (fun _ ↦ []) k₀ (st.reverse.map (inA.symm ∘ Sum.inr) ++ acc))
          [] xr [] m k 0 [] []) := by
  induction st generalizing acc with
  | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | cons b _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    exact stepTrans (ih (inA.symm (.inr b) :: acc)) (congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> rfl))

lemma iterProg_dup_idx (xr : List αΓ) (m k t : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ k + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 3)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k t [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 4))
          (Function.update (fun _ ↦ []) k₀
            (List.replicate k (inA.symm (.inl (.inr ()))) ++ acc))
          [] xr [] m 0 (t + k + 1) [] []) := by
  induction k generalizing t acc with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))
  | succ k ih =>
    rw [Nat.add_right_comm, show t + (k + 1) + 1 = (t + 1) + k + 1 by omega]
    have hrec := ih (t + 1) (inA.symm (.inl (.inr ())) :: acc)
    rw [show List.replicate k (inA.symm (.inl (.inr ()))) ++ inA.symm (.inl (.inr ())) :: acc =
        List.replicate (k + 1) (inA.symm (.inl (.inr ()))) ++ acc by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
        List.replicate_succ]] at hrec
    exact stepTrans hrec (congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))

lemma iterProg_rest_idx (ms : ∀ k : K, List (Γ k)) (xr : List αΓ) (m t i : ℕ) :
    ∃ s ≤ t + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 4)) ms [] xr [] m i t [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 5)) ms [] xr [] m (i + t) 0 [] []) := by
  induction t generalizing i with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | succ t ih =>
    rw [Nat.add_right_comm, show i + (t + 1) = (i + 1) + t by omega]
    exact stepTrans (ih (i + 1)) (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ]))

lemma iterProg_dup_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (xr xf : List αΓ) (m k : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ xr.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 5)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr xf m k 0 [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 6))
          (Function.update (fun _ ↦ []) k₀
            (xr.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc))
          [] [] (xr.reverse ++ xf) m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xr with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xr generalizing xf acc with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
        List.singleton_append]
      exact stepTrans (ih (a :: xf) (inA.symm (.inl (.inl a)) :: acc))
        (congrArg some (cfg_ext rfl rfl fun
          | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
              simp [iterProg, iterCfg, iterStk, TM2.stepAux, *]
          | .inr j => by fin_cases j <;> rfl))

lemma iterProg_rest_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (ms : ∀ k : K, List (Γ k)) (xr xf : List αΓ) (m k : ℕ) :
    ∃ s ≤ xf.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 6)) ms [] xr xf m k 0 [] [])) =
        some (iterCfg k₀ v₀ (some (.inl main)) ms [] (xf.reverse ++ xr) [] m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xf with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xf generalizing xr with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact stepTrans (ih (a :: xr)) (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))

lemma iterProg_collect_out (xr : List αΓ) (m k : ℕ) (u : List (Γ k₁)) (acc : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 7)) (Function.update (fun _ ↦ []) k₁ u)
          [] xr [] m k 0 acc [])) =
        some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
          [] xr [] m k 0 (u.reverse.map outA ++ acc) []) := by
  induction u generalizing acc with
  | nil =>
    refine stepOne ?_
    change some (TM2.stepAux (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [iterProg, iterCfg, iterStk, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [iterStk, *]
      | .inr j => by fin_cases j <;> rfl)
  | cons z _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    refine stepTrans (ih (outA z :: acc)) ?_
    change some (TM2.stepAux (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [iterProg, iterCfg, iterStk, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [iterStk, *]
      | .inr j => by fin_cases j <;> rfl)

lemma iterProg_cleanup (xr : List αΓ) (k : ℕ) (st : List Bool) :
    ∃ s ≤ xr.length + k + st.length + 3,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ []) [] xr [] 0 k 0 st [])) =
        some (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] st.reverse) := by
  let p := iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt
  let c (l : Option (IterΛ Λ)) (x : List αΓ) (n : ℕ) (u o : List Bool) :
      TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
    iterCfg k₀ v₀ l (fun _ ↦ []) [] x [] 0 n 0 u o
  have h8 : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 8)) u k st [])) =
        some (c (some (.inr 9)) [] k st []) := fun u ↦ by
    induction u with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons _ _ ih =>
      rw [List.length_cons, Nat.add_right_comm]
      exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h9 : ∀ n : ℕ, ∃ s ≤ n + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 9)) [] n st [])) =
        some (c (some (.inr 10)) [] 0 st []) := fun n ↦ by
    induction n with
    | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ _ ih =>
      rw [Nat.add_right_comm]
      exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl
        | .inr j => by fin_cases j <;> simp [p, c, iterProg, iterCfg, iterStk, TM2.stepAux,
            List.replicate_succ]))
  have h10 : ∀ u acc : List Bool, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 10)) [] 0 u acc)) =
        some (c none [] 0 [] (u.reverse ++ acc)) := fun u ↦ by
    induction u with
    | nil => intro _; exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons b _ ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact stepTrans (ih (b :: acc)) (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h10s := h10 st []; rw [List.append_nil] at h10s
  rcases exists_iterate_trans (exists_iterate_trans (h8 xr) (h9 k)) h10s with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

lemma iterProg_prep_step (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (L : List αΓ) (m k : ℕ) (sk : List Bool) :
    let inStep :=
      (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
        sk.map Sum.inr).map inA.symm
    ∃ s ≤ 2 * L.length + 2 * k + sk.length + 7,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0
          sk.reverse [])) =
        some (iterCfg k₀ v₀ (some (.inl main)) (Function.update (fun _ ↦ []) k₀ inStep)
          [] L.reverse [] m (k + 1) 0 [] []) := by
  intro inStep
  have hs1 : TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0 sk.reverse []) =
      some (iterCfg k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ [])
        [] L.reverse [] m k 0 sk.reverse []) :=
    congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          List.replicate_succ])
  have hp2 := iterProg_push_state k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k sk.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
  have hp3 := iterProg_dup_idx k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k 0
    (sk.map (inA.symm ∘ Sum.inr))
  rw [Nat.zero_add] at hp3
  let acc3 := List.replicate k (inA.symm (.inl (.inr ()))) ++ sk.map (inA.symm ∘ Sum.inr)
  have hp4 := iterProg_rest_idx k₀ k₁ main v₀ progM inA outA aOpt
    (Function.update (fun _ ↦ []) k₀ acc3) L.reverse m (k + 1) 0
  rw [Nat.zero_add] at hp4
  have hp5 := iterProg_dup_x k₀ k₁ main v₀ progM inA outA aOpt haOpt L.reverse [] m (k + 1) acc3
  have hin : L.reverse.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc3 = inStep := by
    simp [inStep, acc3, List.map_append, List.map_map, List.append_assoc, Function.comp_def]
  rw [hin, List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
  have hp6 := iterProg_rest_x k₀ k₁ main v₀ progM inA outA aOpt haOpt
    (Function.update (fun _ ↦ []) k₀ inStep) [] L m (k + 1)
  rw [List.append_nil] at hp6
  rcases exists_iterate_step hs1 (exists_iterate_trans (exists_iterate_trans (exists_iterate_trans
    (exists_iterate_trans hp2 hp3) hp4) hp5) hp6) with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

end IterHelpers

noncomputable def iterCoreComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} (bound : α → ℕ) (init : α → List Bool)
    {step : (α × ℕ) × List Bool → List Bool}
    (Mstep : TM2ComputableInPolyTime
      (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    TM2ComputableInPolyTime
      (fun x ↦ encodeProdList (encodeProdList ea Computability.unaryUnit)
        (id : List Bool → List Bool) ((x, bound x), init x))
      (id : List Bool → List Bool) (fun x ↦ iterUnary step init x (bound x)) := by
  let _ := Mstep.tm.kDecidableEq; let _ := Mstep.tm.kFin
  let _ := Mstep.tm.ΛFin; let _ := Mstep.tm.σFin; let _ := Mstep.tm.Γk₀Fin
  let k₀ := Mstep.tm.k₀; let k₁ := Mstep.tm.k₁; let main := Mstep.tm.main
  let v₀ := Mstep.tm.initialState; let pm := Mstep.tm.m
  let inA := Mstep.inputAlphabet; let outA := Mstep.outputAlphabet
  let prog := iterProg k₀ k₁ main v₀ pm αΓ inA outA (sampleOpt αΓ)
  let pIter : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * S + Polynomial.C 9 +
    Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)
  let pTime : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) + Polynomial.X * pIter +
    (Polynomial.C 2 * Polynomial.X + S + Polynomial.C 4)
  refine
    { tm := { K := IterK Mstep.tm.K, k₀ := .inr 0, k₁ := .inr 7, Γ := iterΓ Mstep.tm.Γ αΓ,
              Λ := IterΛ Mstep.tm.Λ, main := .inr 0,
              σ := Mstep.tm.σ × IterScratch αΓ (Mstep.tm.Γ k₀), initialState := (v₀, none),
              Γk₀Fin := inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool)), m := prog }
      inputAlphabet := Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool), outputAlphabet := Equiv.refl Bool
      time := pTime, outputsFun := fun x ↦ ?_ }
  let L := ea x; let B := bound x; let s₀ := init x
  let W := encodeProdList (encodeProdList ea Computability.unaryUnit)
    (id : List Bool → List Bool) ((x, B), s₀)
  have hN : W.length = L.length + B + s₀.length := by
    simp [W, L, B, s₀, Computability.length_unaryUnit]; omega
  have hS_mono : ∀ j ≤ B, (iterUnary step init x j).length ≤ S.eval W.length := fun j hj ↦
    (hS x j hj).trans (S.monotone_eval_nat (by change L.length ≤ W.length; omega))
  have hp0 := iterProg_split k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ) W [] 0 [] sampleOpt_isSome
  have hW_x : (W.filterMap fun | .inl (.inl a) => some a | _ => none) = L := by
    simp [W, L, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hW_b : (W.filter fun | .inl (.inr _) => true | _ => false).length = B := by
    simp [W, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filter_append, List.filter_map, Function.comp_def]
  have hW_s : (W.filterMap fun | .inr b => some b | _ => none) = s₀ := by
    simp [W, encodeProdList_apply, Computability.unaryUnit, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [List.append_nil, List.append_nil, Nat.zero_add, hW_x, hW_b, hW_s] at hp0
  have hOneIter : ∀ (k m : ℕ), k + (m + 1) = B →
      ∃ s ≤ pIter.eval W.length,
        (flip bind (TM2.step prog))^[s]
          (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] (m + 1) k 0 (iterUnary step init x k).reverse [])) =
          some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m (k + 1) 0 (iterUnary step init x (k + 1)).reverse []) := by
    intro k m hkm
    let sk := iterUnary step init x k; let sk1 := iterUnary step init x (k + 1)
    let inStep : List (Mstep.tm.Γ k₀) :=
      (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool)
        ((x, k), sk)).map inA.invFun
    let outStep : List (Mstep.tm.Γ k₁) := sk1.map outA.invFun
    have hprep := iterProg_prep_step k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
      sampleOpt_isSome L m k sk
    have hin_eq :
        (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
          sk.map Sum.inr).map inA.symm = inStep := by
      simp [inStep, L, encodeProdList_apply, Computability.unaryUnit, List.map_append,
        List.map_map, Function.comp_def]
    dsimp only at hprep; rw [hin_eq] at hprep
    let mkStk : (∀ j, List (Mstep.tm.Γ j)) → ∀ k', List (iterΓ Mstep.tm.Γ αΓ k') :=
      fun S ↦ iterStk S [] L.reverse [] m (k + 1) 0 [] []
    let initM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := initList Mstep.tm inStep
    let haltM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := haltList Mstep.tm outStep
    rw [show iterCfg k₀ v₀ (some (.inl main))
          (Function.update (fun _ ↦ []) k₀ inStep) [] L.reverse [] m (k + 1) 0 [] [] =
        liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM from
      cfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
            simp [liftCfg, mkStk, initM, initList, iterCfg, iterStk, k₀, *]
        | .inr j => by fin_cases j <;> rfl] at hprep
    have hout := Mstep.outputsFun ((x, k), sk)
    have hrun : ∃ s ≤ Mstep.time.eval
        (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool)
          ((x, k), sk)).length,
        (flip bind (TM2.step prog))^[s]
          (some (liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM)) =
          some (liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM) :=
      ⟨hout.steps, hout.steps_le_m, iterate_liftStmt Sum.inl Sum.inl (some (.inr 7))
        Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        mkStk (fun _ _ ↦ rfl)
        (fun S j u ↦ funext fun
          | .inl j' => by
            by_cases hj : j' = j
            · subst hj; simp [mkStk, iterStk]
            · rw [Function.update_of_ne (a := (Sum.inl j' : IterK Mstep.tm.K))
                (a' := Sum.inl j) (fun h ↦ hj (Sum.inl.inj h))]; simp [mkStk, iterStk, hj]
          | .inr j' => by fin_cases j' <;> rfl)
        (pm : Mstep.tm.Λ → TM2.Stmt (fun j ↦ iterΓ Mstep.tm.Γ αΓ (.inl j)) Mstep.tm.Λ Mstep.tm.σ)
        prog (fun _ ↦ rfl) hout.steps (by exact hout.evals_in_steps)⟩
    rw [show liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM =
        iterCfg k₀ v₀ (some (.inr 7))
          (Function.update (fun _ ↦ []) k₁ outStep) [] L.reverse [] m (k + 1) 0 [] [] from
      cfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;>
            simp [liftCfg, mkStk, haltM, haltList, iterCfg, iterStk, k₁, *]
        | .inr j => by fin_cases j <;> rfl] at hrun
    have hp7 := iterProg_collect_out k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
      L.reverse m (k + 1) outStep []
    rw [show outStep.reverse.map outA ++ [] = sk1.reverse by
      simp [outStep, ← List.map_reverse]] at hp7
    rcases exists_iterate_trans (exists_iterate_trans hprep hrun) hp7 with ⟨s, hs, h⟩
    have hsk_le : sk.length ≤ S.eval W.length := hS_mono k (by omega)
    have hsk1_le : sk1.length ≤ S.eval W.length := hS_mono (k + 1) (by omega)
    have hout_len : outStep.length = sk1.length := by simp [outStep]
    have hMstep_time : Mstep.time.eval (encodeProdList (encodeProdList ea Computability.unaryUnit)
          (id : List Bool → List Bool) ((x, k), sk)).length ≤
        (Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)).eval W.length := by
      rw [Polynomial.eval_comp]; refine Mstep.time.monotone_eval_nat ?_
      simp only [length_encodeProdList, Computability.length_unaryUnit, id_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      change L.length + k + sk.length ≤ 2 * W.length + S.eval W.length; omega
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pIter, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  have hLoop : ∀ (m k : ℕ), k + m = B →
      ∃ s ≤ m * pIter.eval W.length + 1,
        (flip bind (TM2.step prog))^[s]
          (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m k 0 (iterUnary step init x k).reverse [])) =
          some (iterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ [])
            [] L.reverse [] 0 B 0 (iterUnary step init x B).reverse []) := by
    intro m; induction m with
    | zero =>
      intro k hkm; obtain rfl : k = B := by omega
      rw [Nat.zero_mul, Nat.zero_add]
      refine stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ m ih =>
      intro k hkm
      rcases exists_iterate_trans (hOneIter k m hkm) (ih (k + 1) (by omega)) with ⟨s, hs, h⟩
      exact ⟨s, hs.trans (by rw [Nat.add_one_mul]; omega), h⟩
  have hpClean := iterProg_cleanup k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
    L.reverse B (iterUnary step init x B).reverse
  rw [List.reverse_reverse, List.length_reverse, List.length_reverse] at hpClean
  have hev : ∃ s ≤ pTime.eval W.length,
      (flip bind (TM2.step prog))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])) =
        some (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B)) := by
    rcases exists_iterate_trans (exists_iterate_trans hp0 (hLoop B 0 (by omega))) hpClean
      with ⟨s, hs, h⟩
    have hmul : B * pIter.eval W.length ≤ W.length * pIter.eval W.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hfin : (iterUnary step init x B).length ≤ S.eval W.length := hS_mono B le_rfl
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  let instΓ0 : Fintype (iterΓ Mstep.tm.Γ αΓ (.inr 0)) :=
    inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool))
  have hmi : List.map (Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool)).invFun W = W := List.map_id W
  have hmo : List.map (Equiv.refl Bool).invFun (iterUnary step init x B) =
      iterUnary step init x B := List.map_id _
  dsimp only [id_eq]; change TM2OutputsInTime _ (List.map _ W) _ _; rw [hmi, hmo]
  exact @outputsInTimeOfExists (IterK Mstep.tm.K) _ _ (.inr 0) (.inr 7)
    (iterΓ Mstep.tm.Γ αΓ) instΓ0 (IterΛ Mstep.tm.Λ) _ (.inr 0)
    (Mstep.tm.σ × IterScratch αΓ (Mstep.tm.Γ k₀)) _ (v₀, none) prog
    W (iterUnary step init x B) (pTime.eval W.length)
    (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])
    (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B))
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩ hev

end Turing

namespace Computability

lemma pfst_PL36 {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd_PL36 {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst_PL36 {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

theorem ComputableInPolyTime.of_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → β} (hf : ComputableInPolyTime ea eb f) (h : ∀ x, f x = g x) :
    ComputableInPolyTime ea eb g := by have hfg : f = g := funext h; rwa [← hfg]

theorem ComputableInPolyTime.reencode {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : List αΓ → List βΓ}
    (hg : ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g (ea x)) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (ea a) }⟩

theorem computableInPolyTime_filterMap {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (p : αΓ → Option βΓ) :
    ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.filterMap p) := by
  let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite βΓ
  exact ⟨Turing.filterMapListComputableInPolyTime αΓ βΓ p⟩

theorem computableInPolyTime_map {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] (g : αΓ → βΓ) :
    ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.map g) :=
  (computableInPolyTime_filterMap (some ∘ g)).of_eq fun L ↦ by
    induction L with | nil => rfl | cons _ _ _ => simp

theorem ComputableInPolyTime.not {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ !(f x)) := hf.comp ⟨Turing.notComputableInPolyTime⟩

theorem ComputableInPolyTime.and {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x && g x) :=
  (hf.prodMk hg).comp ⟨Turing.andComputableInPolyTime⟩

theorem ComputableInPolyTime.or {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x || g x) :=
  (hf.prodMk hg).comp ⟨Turing.orComputableInPolyTime⟩

theorem ComputableInPolyTime.beq_bool {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x == g x) :=
  (hf.prodMk hg).comp ⟨Turing.binaryBoolComputableInPolyTime (fun a b ↦ a == b)⟩

theorem ComputableInPolyTime.ite {α β αΓ βΓ : Type} [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {c : α → Bool} {f g : α → β}
    (hc : ComputableInPolyTime ea encodeBool c) (hf : ComputableInPolyTime ea eb f)
    (hg : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime ea eb (fun x ↦ if c x then f x else g x) := by
  let _ := Fintype.ofFinite βΓ
  rcases computableInPolyTime_iff.mp (hc.prodMk (hf.prodMk hg)) with ⟨Mp⟩
  let Ms := Turing.selectListComputableInPolyTime βΓ
  let Msel : Turing.TM2ComputableInPolyTime (encodeProdList encodeBool (encodeProdList eb eb)) eb
      (fun p : Bool × (β × β) ↦ if p.1 then p.2.1 else p.2.2) :=
    { tm := Ms.tm, inputAlphabet := Ms.inputAlphabet, outputAlphabet := Ms.outputAlphabet,
      time := Ms.time,
      outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
        have hout := Ms.outputsFun (b, (eb y₁, eb y₂))
        have heq : (if b then eb y₁ else eb y₂) = eb (if b then y₁ else y₂) := by cases b <;> rfl
        rw [heq] at hout; exact hout }
  exact computableInPolyTime_iff.mpr ⟨Mp.comp Msel⟩

theorem computableInPolyTime_length {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.lengthUnaryComputableInPolyTime ea⟩

theorem computableInPolyTime_add_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 + p.2) :=
  ⟨Turing.addUnaryComputableInPolyTime⟩

theorem computableInPolyTime_mul_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 * p.2) :=
  ⟨Turing.mulUnaryComputableInPolyTime⟩

theorem computableInPolyTime_succ_unary : ComputableInPolyTime unaryUnit unaryUnit Nat.succ :=
  (((computableInPolyTime_id unaryUnit).prodMk (pconst_PL36 1)).comp
    computableInPolyTime_add_unary).of_eq fun _ ↦ rfl

lemma replicate_const (b : Bool) :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) (fun n ↦ List.replicate n b) :=
  (computableInPolyTime_map (fun _ : Unit ↦ b)).reencode fun n ↦ by simp [unaryUnit]

theorem computableInPolyTime_le_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  (((pfst_PL36.comp (replicate_const true)).prodMk psnd_PL36).comp
    ⟨Turing.unaryLeCompareComputableInPolyTime⟩).of_eq fun ⟨_, _⟩ ↦ by simp

theorem computableInPolyTime_lt_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 < p.2)) :=
  (((pfst_PL36.comp computableInPolyTime_succ_unary).prodMk psnd_PL36).comp
    computableInPolyTime_le_unary).of_eq fun ⟨_, _⟩ ↦ rfl

theorem computableInPolyTime_eq_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 = p.2)) := by
  refine (computableInPolyTime_le_unary.and
    ((psnd_PL36.prodMk pfst_PL36).comp computableInPolyTime_le_unary)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a = b
  · simp [h]
  · simp only [Function.comp_apply, decide_eq_false h, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]; omega

theorem computableInPolyTime_list_encodeBool_to_list :
    ComputableInPolyTime encodeBool (id : List Bool → List Bool) (fun b ↦ [b]) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

theorem computableInPolyTime_list_cons :
    ComputableInPolyTime (encodeProdList encodeBool (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 :: p.2) :=
  (computableInPolyTime_map (Sum.elim id id : Bool ⊕ Bool → Bool)).reencode fun ⟨_, _⟩ ↦ by
    simp [encodeProdList_apply, encodeBool, Function.comp_def]

theorem computableInPolyTime_list_headD :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  ⟨Turing.headDBoolComputableInPolyTime⟩

theorem computableInPolyTime_list_reverse :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) List.reverse :=
  ⟨Turing.reverseBoolComputableInPolyTime⟩

theorem computableInPolyTime_list_tail :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) List.tail := by
  have hrt : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) := ⟨Turing.revTailBoolComputableInPolyTime⟩
  exact (hrt.comp computableInPolyTime_list_reverse).of_eq fun L ↦ by simp

theorem ComputableInPolyTime.iterate_unary {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ iterUnary step init x (bound x)) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  rcases computableInPolyTime_iff.mp hstep with ⟨Mstep⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let ea' : α → List ((αΓ ⊕ Unit) ⊕ Bool) := fun x ↦
    encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool) ((x, bound x), init x)
  have hprep : ComputableInPolyTime ea ea' id := by
    rcases computableInPolyTime_iff.mp
      (((computableInPolyTime_id ea).prodMk hbound).prodMk hinit) with ⟨Mp⟩
    exact computableInPolyTime_iff.mpr ⟨{ Mp with outputsFun := fun a ↦ Mp.outputsFun a }⟩
  exact hprep.comp ⟨Turing.iterCoreComputableInPolyTime bound init Mstep S hS⟩

theorem ComputableInPolyTime.exists_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (List.range (bound x)).any (fun i ↦ P (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ [p.2.headD false || P p.1]
  have hinv : ∀ x k, iterUnary step (fun _ ↦ [false]) x k =
      [(List.range k).any (fun i ↦ P (x, i))] := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, List.range_succ]
  have hiter := hbound.iterate_unary (pconst_PL36 [false]) (step := step)
    (((psnd_PL36.comp computableInPolyTime_list_headD).or (pfst_PL36.comp hP)).comp
      computableInPolyTime_list_encodeBool_to_list)
    (Polynomial.C 1) fun x j _ ↦ by rw [hinv x j]; simp
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x)]; rfl

theorem ComputableInPolyTime.forall_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (List.range (bound x)).all (fun i ↦ P (x, i))) :=
  (hbound.exists_lt hP.not).not.of_eq fun x ↦ by
    induction bound x with | zero => rfl | succ k ih => simp [List.range_succ, ih]

theorem ComputableInPolyTime.count_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ ((List.range (bound x)).filter (fun i ↦ P (x, i))).length) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ if P p.1 then true :: p.2 else p.2
  have hinv : ∀ x k, (iterUnary step (fun _ ↦ []) x k).length =
      ((List.range k).filter (fun i ↦ P (x, i))).length := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterUnary_succ]; cases h : P (x, k) <;> simp [step, h, ih, List.range_succ]
  rcases hbound.exists_output_length_poly with ⟨B, hB⟩
  have hiter := hbound.iterate_unary (pconst_PL36 []) (step := step)
    (ComputableInPolyTime.ite (pfst_PL36.comp hP)
      (((pconst_PL36 true).prodMk psnd_PL36).comp computableInPolyTime_list_cons) psnd_PL36) B fun x j hj ↦ by
    rw [hinv x j]; exact (List.length_filter_le _ _).trans (by
      simp only [List.length_range]; exact hj.trans (by simpa [length_unaryUnit] using hB x))
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun x ↦ hinv x (bound x)

theorem computableInPolyTime_sub_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 - p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let init : ℕ × ℕ → List Bool := fun p ↦ List.replicate p.1 true
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have hinv : ∀ p k, iterUnary step init p k = List.replicate (p.1 - k) true := fun ⟨a, _⟩ k ↦ by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      cases h : a - k with
      | zero => simp [show a - (k + 1) = 0 by omega]
      | succ m => simp [show a - (k + 1) = m by omega, List.replicate_succ]
  have hiter := psnd_PL36.iterate_unary (ea := enc) (init := init) (step := step)
    (pfst_PL36.comp (replicate_const true)) (psnd_PL36.comp computableInPolyTime_list_tail) Polynomial.X
    fun ⟨a, b⟩ j _ ↦ by
      rw [hinv (a, b) j]; simp only [enc, List.length_replicate, Polynomial.eval_X,
        length_encodeProdList, length_unaryUnit]; omega
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun ⟨a, b⟩ ↦ by dsimp only [Function.comp_apply]; rw [hinv (a, b) b]; simp

theorem computableInPolyTime_list_getD :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p ↦ p.1.getD p.2 false) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have htail_drop : ∀ (k : ℕ) (L : List Bool), (L.drop k).tail = L.drop (k + 1) := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hinv : ∀ p k, iterUnary step Prod.fst p k = p.1.drop k := fun ⟨L, _⟩ k ↦ by
    induction k with | zero => rfl | succ k ih => rw [iterUnary_succ, ih]; exact htail_drop k L
  have hdrop_head : ∀ (k : ℕ) (L : List Bool), (L.drop k).headD false = L.getD k false := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hiter := psnd_PL36.iterate_unary (ea := enc) (step := step) pfst_PL36
    (psnd_PL36.comp computableInPolyTime_list_tail) Polynomial.X fun ⟨L, i⟩ j _ ↦ by
      rw [hinv (L, i) j]; simp only [enc, List.length_drop, Polynomial.eval_X,
        length_encodeProdList, id_eq, length_unaryUnit]; omega
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun ⟨L, i⟩ ↦ by
    dsimp only [Function.comp_apply]; rw [hinv (L, i) i]; exact hdrop_head i L

lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]; simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

theorem computableInPolyTime_div_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 / p.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  have ha : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := pfst_PL36.comp pfst_PL36
  have hb : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := pfst_PL36.comp psnd_PL36
  have hpos : ComputableInPolyTime enc encodeBool (fun q : (ℕ × ℕ) × ℕ ↦ decide (0 < q.1.2)) :=
    ((pconst_PL36 0).prodMk hb).comp computableInPolyTime_lt_unary
  have hle : ComputableInPolyTime enc encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ decide ((q.2 + 1) * q.1.2 ≤ q.1.1)) :=
    ((((psnd_PL36.comp computableInPolyTime_succ_unary).prodMk hb).comp
      computableInPolyTime_mul_unary).prodMk ha).comp computableInPolyTime_le_unary
  refine (pfst_PL36.count_lt (hpos.and hle)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbp : 0 < b := Nat.pos_of_ne_zero hb0
    have hpred : (fun i ↦ decide (0 < b) && decide ((i + 1) * b ≤ a)) =
        (fun i ↦ decide (i < a / b)) := funext fun i ↦ by
      simp only [hbp, decide_true, Bool.true_and, decide_eq_decide]
      exact ⟨fun h ↦ by have := (Nat.le_div_iff_mul_le hbp).mpr h; omega,
        fun h ↦ (Nat.le_div_iff_mul_le hbp).mp (by omega)⟩
    rw [hpred]; exact count_range_lt_eq a (a / b) (Nat.div_le_self a b)

theorem computableInPolyTime_mod_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 % p.2) :=
  ((pfst_PL36.prodMk ((psnd_PL36.prodMk computableInPolyTime_div_unary).comp
    computableInPolyTime_mul_unary)).comp computableInPolyTime_sub_unary).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only [Function.comp_apply]; have h := Nat.div_add_mod a b; omega

theorem computableInPolyTime_isqrt_unary : ComputableInPolyTime unaryUnit unaryUnit Nat.sqrt := by
  let enc := encodeProdList unaryUnit unaryUnit
  have hi1 : ComputableInPolyTime enc unaryUnit (fun q : ℕ × ℕ ↦ q.2 + 1) :=
    psnd_PL36.comp computableInPolyTime_succ_unary
  have hle : ComputableInPolyTime enc encodeBool
      (fun q : ℕ × ℕ ↦ decide ((q.2 + 1) * (q.2 + 1) ≤ q.1)) :=
    (((hi1.prodMk hi1).comp computableInPolyTime_mul_unary).prodMk pfst_PL36).comp
      computableInPolyTime_le_unary
  refine ((computableInPolyTime_id unaryUnit).count_lt hle).of_eq fun n ↦ ?_
  have hpred : (fun i ↦ decide ((i + 1) * (i + 1) ≤ n)) = (fun i ↦ decide (i < Nat.sqrt n)) :=
    funext fun i ↦ by
      simp only [decide_eq_decide]
      exact ⟨fun h ↦ by have := Nat.le_sqrt.mpr h; omega, fun h ↦ Nat.le_sqrt.mp (by omega)⟩
  dsimp only [id_eq]; rw [hpred]; exact count_range_lt_eq n (Nat.sqrt n) (Nat.sqrt_le_self n)

end Computability

end

end PLM36

namespace MO361935H2

open OMA.S_mo_361935
open Computability

/-! ### 1. Fixed-width 2-bit encoding of `Glyph` -/

private def glyphToBits : Glyph → Bool × Bool
  | .zero     => (false, false)
  | .one      => (false, true)
  | .coordSep => (true, false)
  | .wordSep  => (true, true)

private def bitsToGlyph : Bool → Bool → Glyph
  | false, false => .zero
  | false, true  => .one
  | true,  false => .coordSep
  | true,  true  => .wordSep

private lemma bitsToGlyph_glyphToBits (g : Glyph) :
    bitsToGlyph (glyphToBits g).1 (glyphToBits g).2 = g := by
  cases g <;> rfl

private lemma glyphToBits_bitsToGlyph (b0 b1 : Bool) :
    glyphToBits (bitsToGlyph b0 b1) = (b0, b1) := by
  cases b0 <;> cases b1 <;> rfl

private def encGlyph (w : List Glyph) : List Bool :=
  w.flatMap fun g => [(glyphToBits g).1, (glyphToBits g).2]

private def decGlyph : List Bool → List Glyph
  | b0 :: b1 :: rest => bitsToGlyph b0 b1 :: decGlyph rest
  | _ => []

private lemma encGlyph_nil : encGlyph [] = [] := rfl

private lemma encGlyph_cons (g : Glyph) (w : List Glyph) :
    encGlyph (g :: w) = (glyphToBits g).1 :: (glyphToBits g).2 :: encGlyph w := rfl

private lemma encGlyph_append (u v : List Glyph) :
    encGlyph (u ++ v) = encGlyph u ++ encGlyph v := by
  simp [encGlyph]

private lemma encGlyph_length (w : List Glyph) :
    (encGlyph w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons g t ih => simp only [encGlyph_cons, List.length_cons, ih]; omega

private lemma decGlyph_encGlyph (w : List Glyph) :
    decGlyph (encGlyph w) = w := by
  induction w with
  | nil => rfl
  | cons g t ih =>
      simp only [encGlyph_cons, decGlyph, bitsToGlyph_glyphToBits, ih]

private lemma decGlyph_length (L : List Bool) : (decGlyph L).length = L.length / 2 := by
  match L with
  | [] => rfl
  | [_] => simp [decGlyph]
  | _ :: _ :: rest => simp only [decGlyph, List.length_cons, decGlyph_length rest]; omega

private lemma decGlyph_getElem (L : List Bool) (k : ℕ) (hk : k < (decGlyph L).length) :
    (decGlyph L)[k] = bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false) := by
  induction k generalizing L with
  | zero =>
      match L with
      | [] => simp [decGlyph] at hk
      | [_] => simp [decGlyph] at hk
      | b0 :: b1 :: rest => rfl
  | succ k ih =>
      match L with
      | [] => simp [decGlyph] at hk
      | [_] => simp [decGlyph] at hk
      | b0 :: b1 :: rest =>
          have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
          simp only [decGlyph, List.getElem_cons_succ, h2k]
          exact ih rest (by simpa [decGlyph] using hk)

private lemma getD_eq_getElem {α : Type} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by
  induction l generalizing i with
  | nil => cases hi
  | cons a t ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

/-! ### 2. Direct polynomial-time TM2 machines for `encGlyph` and `decGlyph` -/

private noncomputable def mkTwoStackTM2 {αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    {f : List αΓ → List βΓ} {Λ σ : Type} [Fintype Λ] [Fintype σ] (main : Λ) (v₀ : σ)
    (prog : Λ → Turing.TM2.Stmt (fun | false => αΓ | true => βΓ) Λ σ)
    (a b : ℕ)
    (h : ∀ L, ∃ s ≤ a * L.length + b,
      (flip bind (Turing.TM2.step prog))^[s]
        (some ⟨some main, v₀, fun | false => L | true => []⟩) =
        some ⟨none, v₀, fun | false => [] | true => f L⟩) :
    Turing.TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) f where
  tm := { K := Bool, k₀ := false, k₁ := true, Γ := fun | false => αΓ | true => βΓ,
          Λ := Λ, main := main, σ := σ, initialState := v₀, m := prog }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C a * Polynomial.X + Polynomial.C b
  outputsFun L := by
    have hmi : List.map (Equiv.refl αΓ).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl βΓ).invFun (f L) = f L := List.map_id (f L)
    dsimp only [id_eq]; rw [hmi, hmo]
    exact Turing.TM2OutputsInTime.mono
      (Turing.outputsInTimeOfExists false true (fun | false => αΓ | true => βΓ) Λ main σ v₀
        prog L (f L) (a * L.length + b)
        ⟨some main, v₀, fun | false => L | true => []⟩
        ⟨none, v₀, fun | false => [] | true => f L⟩
        ⟨rfl, rfl, rfl, fun k hk => by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk => by cases k <;> [rfl; exact (hk rfl).elim]⟩
        (h L)) (by simp)

private instance : Fintype Glyph :=
  Fintype.ofEquiv (Bool × Bool)
    { toFun := fun p => bitsToGlyph p.1 p.2
      invFun := glyphToBits
      left_inv := fun p => glyphToBits_bitsToGlyph p.1 p.2
      right_inv := bitsToGlyph_glyphToBits }

private def revGlyphProg : Unit → Turing.TM2.Stmt (fun | false => Glyph | true => Glyph) Unit (Option Glyph)
  | () =>
      .pop false (fun _ o => o)
        (.branch Option.isSome
          (.push true (fun o => o.getD .zero)
            (.load (fun _ => none) (.goto fun _ => ())))
          (.load (fun _ => none) .halt))

private lemma computableInPolyTime_revGlyph :
    ComputableInPolyTime (id : List Glyph → List Glyph) (id : List Glyph → List Glyph) List.reverse := by
  refine ⟨mkTwoStackTM2 () none revGlyphProg 1 1 fun L => ?_⟩
  let cfg (l : Option Unit) (u v : List Glyph) :
      Turing.TM2.Cfg (fun | false => Glyph | true => Glyph) Unit (Option Glyph) :=
    ⟨l, none, fun | false => u | true => v⟩
  have hrun : ∀ (u v : List Glyph),
      ∃ s ≤ u.length + 1,
        (flip bind (Turing.TM2.step revGlyphProg))^[s] (some (cfg (some ()) u v)) =
          some (cfg none [] (u.reverse ++ v)) := by
    intro u
    induction u with
    | nil =>
        intro v
        exact Turing.stepOne (congrArg some (Turing.cfg_ext rfl rfl fun k => by cases k <;> rfl))
    | cons g t ih =>
        intro v
        have hstep : Turing.TM2.step revGlyphProg (cfg (some ()) (g :: t) v) =
            some (cfg (some ()) t (g :: v)) :=
          congrArg some (Turing.cfg_ext rfl rfl fun k => by cases k <;> rfl)
        rcases Turing.exists_iterate_step hstep (ih (g :: v)) with ⟨s, hs, hev⟩
        refine ⟨s, by simp only [List.length_cons]; omega, ?_⟩
        refine hev.trans (congrArg some (Turing.cfg_ext rfl rfl ?_))
        intro k; cases k
        · rfl
        · simp [cfg, List.append_assoc]
  rcases hrun L [] with ⟨s, hs, hev⟩
  exact ⟨s, by omega, by simpa using hev⟩

private def encGlyphRevProg : Unit → Turing.TM2.Stmt (fun | false => Glyph | true => Bool) Unit (Option Glyph)
  | () =>
      .pop false (fun _ o => o)
        (.branch Option.isSome
          (.push true (fun o => (glyphToBits (o.getD .zero)).1)
            (.push true (fun o => (glyphToBits (o.getD .zero)).2)
              (.load (fun _ => none) (.goto fun _ => ()))))
          (.load (fun _ => none) .halt))

private lemma computableInPolyTime_encGlyphRev :
    ComputableInPolyTime (id : List Glyph → List Glyph) (id : List Bool → List Bool)
      (fun w => (encGlyph w).reverse) := by
  refine ⟨mkTwoStackTM2 () none encGlyphRevProg 1 1 fun L => ?_⟩
  let cfg (l : Option Unit) (u : List Glyph) (v : List Bool) :
      Turing.TM2.Cfg (fun | false => Glyph | true => Bool) Unit (Option Glyph) :=
    ⟨l, none, fun | false => u | true => v⟩
  have hrun : ∀ (u : List Glyph) (v : List Bool),
      ∃ s ≤ u.length + 1,
        (flip bind (Turing.TM2.step encGlyphRevProg))^[s] (some (cfg (some ()) u v)) =
          some (cfg none [] ((encGlyph u).reverse ++ v)) := by
    intro u
    induction u with
    | nil =>
        intro v
        exact Turing.stepOne (congrArg some (Turing.cfg_ext rfl rfl fun k => by cases k <;> rfl))
    | cons g t ih =>
        intro v
        have hstep : Turing.TM2.step encGlyphRevProg (cfg (some ()) (g :: t) v) =
            some (cfg (some ()) t ((glyphToBits g).2 :: (glyphToBits g).1 :: v)) :=
          congrArg some (Turing.cfg_ext rfl rfl fun k => by cases k <;> rfl)
        rcases Turing.exists_iterate_step hstep (ih ((glyphToBits g).2 :: (glyphToBits g).1 :: v)) with
          ⟨s, hs, hev⟩
        refine ⟨s, by simp only [List.length_cons]; omega, ?_⟩
        refine hev.trans (congrArg some (Turing.cfg_ext rfl rfl ?_))
        intro k; cases k
        · rfl
        · simp [cfg, encGlyph_cons, List.append_assoc]
  rcases hrun L [] with ⟨s, hs, hev⟩
  exact ⟨s, by omega, by simpa using hev⟩

private lemma computableInPolyTime_encGlyph :
    ComputableInPolyTime (id : List Glyph → List Glyph) (id : List Bool → List Bool) encGlyph :=
  (computableInPolyTime_encGlyphRev.comp computableInPolyTime_list_reverse).of_eq fun w => by simp

private def decGlyphRevProg : Unit → Turing.TM2.Stmt (fun | false => Bool | true => Glyph) Unit (Option Bool × Option Bool)
  | () =>
      .pop false (fun _ o => (o, none))
        (.branch (fun v => v.1.isSome)
          (.pop false (fun v o => (v.1, o))
            (.branch (fun v => v.2.isSome)
              (.push true (fun v => bitsToGlyph (v.1.getD false) (v.2.getD false))
                (.load (fun _ => (none, none)) (.goto fun _ => ())))
              (.load (fun _ => (none, none)) .halt)))
          (.load (fun _ => (none, none)) .halt))

private lemma computableInPolyTime_decGlyphRev :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Glyph → List Glyph)
      (fun L => (decGlyph L).reverse) := by
  refine ⟨mkTwoStackTM2 () (none, none) decGlyphRevProg 1 1 fun L => ?_⟩
  let cfg (l : Option Unit) (u : List Bool) (v : List Glyph) :
      Turing.TM2.Cfg (fun | false => Bool | true => Glyph) Unit (Option Bool × Option Bool) :=
    ⟨l, (none, none), fun | false => u | true => v⟩
  have hrun : ∀ (n : ℕ) (u : List Bool) (v : List Glyph), u.length ≤ n →
      ∃ s ≤ u.length + 1,
        (flip bind (Turing.TM2.step decGlyphRevProg))^[s] (some (cfg (some ()) u v)) =
          some (cfg none [] ((decGlyph u).reverse ++ v)) := by
    intro n
    induction n with
    | zero =>
        intro u v hu
        have hnil : u = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hu)
        subst hnil
        exact Turing.stepOne (congrArg some (Turing.cfg_ext rfl rfl fun k => by cases k <;> rfl))
    | succ n ih =>
        intro u v hu
        match u with
        | [] =>
            exact Turing.stepOne (congrArg some (Turing.cfg_ext rfl rfl fun k => by cases k <;> rfl))
        | [b0] =>
            refine ⟨1, by simp, ?_⟩
            exact congrArg some (Turing.cfg_ext rfl rfl fun k => by
              cases k <;> simp [cfg, decGlyph, decGlyphRevProg, Turing.TM2.step, Turing.TM2.stepAux])
        | b0 :: b1 :: rest =>
            have hstep : Turing.TM2.step decGlyphRevProg (cfg (some ()) (b0 :: b1 :: rest) v) =
                some (cfg (some ()) rest (bitsToGlyph b0 b1 :: v)) :=
              congrArg some (Turing.cfg_ext rfl rfl fun k => by cases k <;> rfl)
            have hlen : rest.length ≤ n := by simp only [List.length_cons] at hu; omega
            rcases Turing.exists_iterate_step hstep (ih rest (bitsToGlyph b0 b1 :: v) hlen) with
              ⟨s, hs, hev⟩
            refine ⟨s, by simp only [List.length_cons]; omega, ?_⟩
            refine hev.trans (congrArg some (Turing.cfg_ext rfl rfl ?_))
            intro k; cases k
            · rfl
            · simp [cfg, decGlyph, List.append_assoc]
  rcases hrun L.length L [] le_rfl with ⟨s, hs, hev⟩
  exact ⟨s, by omega, by simpa using hev⟩

private lemma computableInPolyTime_decGlyph :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Glyph → List Glyph) decGlyph :=
  (computableInPolyTime_decGlyphRev.comp computableInPolyTime_revGlyph).of_eq fun L => by simp

/-! ### 3. `List Bool` and 2-bit glyph-pair combinators via `iterate_unary` -/

private lemma length_takeWhile_le' {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.takeWhile p).length ≤ l.length
  | [] => le_rfl
  | a :: t => by
      simp only [List.takeWhile_cons, List.length_cons]
      split_ifs
      · simp only [List.length_cons]; exact Nat.succ_le_succ (length_takeWhile_le' p t)
      · exact Nat.zero_le _

private lemma length_dropWhile_le' {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => le_rfl
  | a :: t => by
      simp only [List.dropWhile_cons, List.length_cons]
      split_ifs
      · exact (length_dropWhile_le' p t).trans (Nat.le_succ _)
      · exact le_rfl

private lemma takeWhile_append_of_all {α : Type} (p : α → Bool) :
    ∀ (l1 l2 : List α), l1.all p = true → (l1 ++ l2).takeWhile p = l1 ++ l2.takeWhile p
  | [], _, _ => rfl
  | a :: t, l2, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.cons_append, List.takeWhile_cons, h.1, ↓reduceIte]
      exact congrArg (a :: ·) (takeWhile_append_of_all p t l2 h.2)

private lemma takeWhile_append_of_not_all {α : Type} (p : α → Bool) :
    ∀ (l1 l2 : List α), l1.all p = false → (l1 ++ l2).takeWhile p = l1.takeWhile p
  | [], _, h => by simp at h
  | a :: t, l2, h => by
      simp only [List.all_cons, Bool.and_eq_false_iff] at h
      simp only [List.cons_append, List.takeWhile_cons]
      cases ha : p a
      · rfl
      · simp only [↓reduceIte]
        have ht : t.all p = false := by rcases h with h1 | h2; simp_all; exact h2
        exact congrArg (a :: ·) (takeWhile_append_of_not_all p t l2 ht)

private lemma dropWhile_append_of_all {α : Type} (p : α → Bool) :
    ∀ (l1 l2 : List α), l1.all p = true → (l1 ++ l2).dropWhile p = l2.dropWhile p
  | [], _, _ => rfl
  | a :: t, l2, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.cons_append, List.dropWhile_cons, h.1, ↓reduceIte]
      exact dropWhile_append_of_all p t l2 h.2

private lemma dropWhile_append_of_not_all {α : Type} (p : α → Bool) :
    ∀ (l1 l2 : List α), l1.all p = false → (l1 ++ l2).dropWhile p = l1.dropWhile p ++ l2
  | [], _, h => by simp at h
  | a :: t, l2, h => by
      simp only [List.all_cons, Bool.and_eq_false_iff] at h
      simp only [List.cons_append, List.dropWhile_cons]
      cases ha : p a
      · rfl
      · simp only [↓reduceIte]
        have ht : t.all p = false := by rcases h with h1 | h2; simp_all; exact h2
        exact dropWhile_append_of_not_all p t l2 ht

private lemma computableInPolyTime_list_append :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p => p.1 ++ p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let pre : List Bool × List Bool → List Bool × List Bool := fun p => (p.1.reverse, p.2)
  have hpre : ComputableInPolyTime enc enc pre :=
    (pfst_PL36.comp computableInPolyTime_list_reverse).prodMk psnd_PL36
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool :=
    fun q => q.1.1.1.getD q.1.2 false :: q.2
  have hinv : ∀ (L₁ L₂ : List Bool) (k : ℕ), k ≤ L₁.length →
      iterUnary step Prod.snd (L₁, L₂) k = (L₁.take k).reverse ++ L₂ := by
    intro L₁ L₂ k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]
        rw [List.take_succ_eq_append_getElem hk, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        dsimp only [step]
        rw [getD_eq_getElem L₁ false k hk]
        rfl
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ((((pfst_PL36.comp pfst_PL36).comp pfst_PL36 |>.prodMk (pfst_PL36.comp psnd_PL36)).comp
      computableInPolyTime_list_getD).prodMk psnd_PL36).comp computableInPolyTime_list_cons
  have hiter := (pfst_PL36.comp (computableInPolyTime_length (id : List Bool → List Bool))).iterate_unary
    (ea := enc) (init := Prod.snd) (step := step) psnd_PL36 hstep
    Polynomial.X fun ⟨L₁, L₂⟩ j hj => by
      have hj' : j ≤ L₁.length := by simpa using hj
      rw [hinv L₁ L₂ j hj', List.length_append, List.length_reverse]
      have htk : (L₁.take j).length ≤ L₁.length := List.length_take_le' j L₁
      simp only [enc, Polynomial.eval_X, length_encodeProdList, id_eq]
      omega
  exact (hpre.comp hiter).of_eq fun ⟨L₁, L₂⟩ => by
    dsimp only [Function.comp_apply, pre, id_eq]
    rw [hinv L₁.reverse L₂ L₁.reverse.length le_rfl, List.take_length, List.reverse_reverse]

private lemma computableInPolyTime_min_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p => min p.1 p.2) :=
  (ComputableInPolyTime.ite computableInPolyTime_le_unary pfst_PL36 psnd_PL36).of_eq fun ⟨a, b⟩ => by
    by_cases h : a ≤ b <;> simp [h, le_of_not_ge]

private lemma computableInPolyTime_takeWhileTrue :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L => L.takeWhile id) := by
  let step : (List Bool × ℕ) × List Bool → List Bool := fun q =>
    let stopped := q.2.headD false
    let b := q.1.1.getD q.1.2 false
    if stopped then q.2
    else if b then false :: true :: q.2.tail
    else true :: q.2.tail
  have hinv : ∀ (L : List Bool) (k : ℕ), k ≤ L.length →
      iterUnary step (fun _ => [false]) L k =
        (!(L.take k).all id) :: ((L.take k).takeWhile id).reverse := by
    intro L k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]
        dsimp only [step]
        rw [List.take_succ_eq_append_getElem hk, getD_eq_getElem L false k hk]
        cases hall : (L.take k).all id
        · have htw := takeWhile_append_of_not_all id (L.take k) [L[k]] hall
          simp only [Bool.not_false, ↓reduceIte, List.all_append, hall, Bool.false_and,
            List.takeWhile_cons, htw, List.headD_cons, Bool.not_false]
        · have htw := takeWhile_append_of_all id (L.take k) [L[k]] hall
          have hself : (L.take k).takeWhile id = L.take k :=
            List.takeWhile_eq_self_iff.mpr fun x hx => List.all_eq_true.mp hall x hx
          cases hb : L[k]
          · rw [hb] at htw
            have htw' : (L.take k ++ [false]).takeWhile id = L.take k := by simpa using htw
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hself, htw',
              List.all_append, hall, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
              List.headD_cons, List.tail_cons, id_eq, Bool.not_false, hb]
          · rw [hb] at htw
            have htw' : (L.take k ++ [true]).takeWhile id = L.take k ++ [true] := by simpa using htw
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hself, htw',
              List.all_append, hall, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
              List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, List.headD_cons, List.tail_cons, id_eq, Bool.not_true, hb]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
    have hst : ComputableInPolyTime enc encodeBool (fun q => q.2.headD false) :=
      psnd_PL36.comp computableInPolyTime_list_headD
    have hb : ComputableInPolyTime enc encodeBool (fun q => q.1.1.getD q.1.2 false) :=
      ((pfst_PL36.comp pfst_PL36).prodMk (pfst_PL36.comp psnd_PL36)).comp computableInPolyTime_list_getD
    have htail : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q => q.2.tail) :=
      psnd_PL36.comp computableInPolyTime_list_tail
    have ht : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q => false :: true :: q.2.tail) :=
      ((pconst_PL36 false).prodMk (((pconst_PL36 true).prodMk htail).comp computableInPolyTime_list_cons)).comp
        computableInPolyTime_list_cons
    have hf : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q => true :: q.2.tail) :=
      ((pconst_PL36 true).prodMk htail).comp computableInPolyTime_list_cons
    exact ComputableInPolyTime.ite hst psnd_PL36 (ComputableInPolyTime.ite hb ht hf)
  have hiter := (computableInPolyTime_length (id : List Bool → List Bool)).iterate_unary
    (pconst_PL36 [false]) hstep (Polynomial.X + Polynomial.C 1) fun L j hj => by
      have hj' : j ≤ L.length := by simpa using hj
      rw [hinv L j hj']
      simp only [List.length_cons, List.length_reverse, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, id_eq]
      have h1 := length_takeWhile_le' id (L.take j)
      have h2 := List.length_take_le' j L
      omega
  exact ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).of_eq fun L => by
    dsimp only [Function.comp_apply, id_eq]
    rw [hinv L L.length le_rfl]
    simp

private lemma computableInPolyTime_dropWhileTrue :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L => L.dropWhile id) := by
  let step : (List Bool × ℕ) × List Bool → List Bool := fun q =>
    let started := q.2.headD false
    let b := q.1.1.getD q.1.2 false
    if started then true :: b :: q.2.tail
    else if b then q.2
    else true :: b :: q.2.tail
  have hinv : ∀ (L : List Bool) (k : ℕ), k ≤ L.length →
      iterUnary step (fun _ => [false]) L k =
        (!(L.take k).all id) :: ((L.take k).dropWhile id).reverse := by
    intro L k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]
        dsimp only [step]
        rw [List.take_succ_eq_append_getElem hk, getD_eq_getElem L false k hk]
        cases hall : (L.take k).all id
        · have hdw := dropWhile_append_of_not_all id (L.take k) [L[k]] hall
          simp only [Bool.not_false, ↓reduceIte, List.all_append, hall, Bool.false_and,
            hdw, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, List.headD_cons, List.tail_cons, Bool.not_false]
        · have hdw := dropWhile_append_of_all id (L.take k) [L[k]] hall
          have hnil : (L.take k).dropWhile id = [] :=
            List.dropWhile_eq_nil_iff.mpr fun x hx => List.all_eq_true.mp hall x hx
          cases hb : L[k]
          · rw [hb] at hdw
            have hdw' : (L.take k ++ [false]).dropWhile id = [false] := by simpa using hdw
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnil, hdw',
              List.all_append, hall, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
              List.reverse_cons, List.reverse_nil, List.nil_append, List.headD_cons,
              List.tail_cons, id_eq, Bool.not_false, hb]
          · rw [hb] at hdw
            have hdw' : (L.take k ++ [true]).dropWhile id = [] := by simpa using hdw
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnil, hdw',
              List.all_append, hall, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
              List.reverse_nil, List.headD_cons, id_eq, Bool.not_true, hb]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
    have hst : ComputableInPolyTime enc encodeBool (fun q => q.2.headD false) :=
      psnd_PL36.comp computableInPolyTime_list_headD
    have hb : ComputableInPolyTime enc encodeBool (fun q => q.1.1.getD q.1.2 false) :=
      ((pfst_PL36.comp pfst_PL36).prodMk (pfst_PL36.comp psnd_PL36)).comp computableInPolyTime_list_getD
    have htail : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q => q.2.tail) :=
      psnd_PL36.comp computableInPolyTime_list_tail
    have hpush : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun q => true :: q.1.1.getD q.1.2 false :: q.2.tail) :=
      ((pconst_PL36 true).prodMk ((hb.prodMk htail).comp computableInPolyTime_list_cons)).comp
        computableInPolyTime_list_cons
    exact ComputableInPolyTime.ite hst hpush (ComputableInPolyTime.ite hb psnd_PL36 hpush)
  have hiter := (computableInPolyTime_length (id : List Bool → List Bool)).iterate_unary
    (pconst_PL36 [false]) hstep (Polynomial.X + Polynomial.C 1) fun L j hj => by
      have hj' : j ≤ L.length := by simpa using hj
      rw [hinv L j hj']
      simp only [List.length_cons, List.length_reverse, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, id_eq]
      have h1 := length_dropWhile_le' id (L.take j)
      have h2 := List.length_take_le' j L
      omega
  exact ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).of_eq fun L => by
    dsimp only [Function.comp_apply, id_eq]
    rw [hinv L L.length le_rfl]
    simp

private lemma computableInPolyTime_takeWhileGlyph (p : Glyph → Bool) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L => encGlyph ((decGlyph L).takeWhile p)) := by
  let pB : Bool → Bool → Bool := fun b0 b1 => p (bitsToGlyph b0 b1)
  have hpB : ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun q => pB q.1 q.2) := by
    let g0 := pB false false; let g1 := pB false true
    let g2 := pB true false; let g3 := pB true true
    exact (ComputableInPolyTime.ite pfst_PL36
      (ComputableInPolyTime.ite psnd_PL36 (pconst_PL36 g3) (pconst_PL36 g2))
      (ComputableInPolyTime.ite psnd_PL36 (pconst_PL36 g1) (pconst_PL36 g0))).of_eq fun ⟨a, b⟩ => by
      cases a <;> cases b <;> rfl
  let step : (List Bool × ℕ) × List Bool → List Bool := fun q =>
    let stopped := q.2.headD false
    let b0 := q.1.1.getD (2 * q.1.2) false
    let b1 := q.1.1.getD (2 * q.1.2 + 1) false
    if stopped then q.2
    else if pB b0 b1 then false :: b1 :: b0 :: q.2.tail
    else true :: q.2.tail
  have hinv : ∀ (L : List Bool) (k : ℕ), k ≤ L.length / 2 →
      iterUnary step (fun _ => [false]) L k =
        (!((decGlyph L).take k).all p) :: (encGlyph (((decGlyph L).take k).takeWhile p)).reverse := by
    intro L k
    induction k with
    | zero => intro _; simp [encGlyph]
    | succ k ih =>
        intro hk
        rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]
        dsimp only [step]
        have hklt : k < (decGlyph L).length := by rw [decGlyph_length]; omega
        rw [List.take_succ_eq_append_getElem hklt, decGlyph_getElem L k hklt]
        have hpb_eq : pB (L.getD (2 * k) false) (L.getD (2 * k + 1) false) =
            p (bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false)) := rfl
        rw [hpb_eq]
        have hgb := glyphToBits_bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false)
        cases hall : ((decGlyph L).take k).all p
        · have htw := takeWhile_append_of_not_all p ((decGlyph L).take k)
            [bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false)] hall
          simp only [Bool.not_false, ↓reduceIte, List.all_append, hall, Bool.false_and,
            htw, List.headD_cons, Bool.not_false]
        · have htw := takeWhile_append_of_all p ((decGlyph L).take k)
            [bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false)] hall
          have hself : ((decGlyph L).take k).takeWhile p = (decGlyph L).take k :=
            List.takeWhile_eq_self_iff.mpr fun x hx => List.all_eq_true.mp hall x hx
          cases hp : p (bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false))
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, hself, htw,
              List.all_append, hall, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
              List.takeWhile_cons, List.takeWhile_nil, List.append_nil, List.headD_cons,
              List.tail_cons, Bool.not_false]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, hself, htw,
              List.all_append, hall, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
              List.takeWhile_cons, List.takeWhile_nil, encGlyph_append, encGlyph_cons, encGlyph_nil,
              hgb, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.cons_append, List.headD_cons, List.tail_cons, Bool.not_true]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
    have hL : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q => q.1.1) := pfst_PL36.comp pfst_PL36
    have hi : ComputableInPolyTime enc unaryUnit (fun q => q.1.2) := pfst_PL36.comp psnd_PL36
    have h2i : ComputableInPolyTime enc unaryUnit (fun q => 2 * q.1.2) :=
      ((pconst_PL36 2).prodMk hi).comp computableInPolyTime_mul_unary
    have hb0 : ComputableInPolyTime enc encodeBool (fun q => q.1.1.getD (2 * q.1.2) false) :=
      (hL.prodMk h2i).comp computableInPolyTime_list_getD
    have hb1 : ComputableInPolyTime enc encodeBool (fun q => q.1.1.getD (2 * q.1.2 + 1) false) :=
      (hL.prodMk (h2i.comp computableInPolyTime_succ_unary)).comp computableInPolyTime_list_getD
    have hst : ComputableInPolyTime enc encodeBool (fun q => q.2.headD false) :=
      psnd_PL36.comp computableInPolyTime_list_headD
    have htail : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q => q.2.tail) :=
      psnd_PL36.comp computableInPolyTime_list_tail
    have hpush : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun q => false :: q.1.1.getD (2 * q.1.2 + 1) false :: q.1.1.getD (2 * q.1.2) false :: q.2.tail) :=
      ((pconst_PL36 false).prodMk ((hb1.prodMk ((hb0.prodMk htail).comp computableInPolyTime_list_cons)).comp
        computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
    have hstop : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q => true :: q.2.tail) :=
      ((pconst_PL36 true).prodMk htail).comp computableInPolyTime_list_cons
    exact ComputableInPolyTime.ite hst psnd_PL36
      (ComputableInPolyTime.ite ((hb0.prodMk hb1).comp hpB) hpush hstop)
  have hbound : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit (fun L => L.length / 2) :=
    ((computableInPolyTime_length (id : List Bool → List Bool)).prodMk (pconst_PL36 2)).comp
      computableInPolyTime_div_unary
  have hiter := hbound.iterate_unary (pconst_PL36 [false]) hstep (Polynomial.X + Polynomial.C 1) fun L j hj => by
    rw [hinv L j hj]
    simp only [List.length_cons, List.length_reverse, encGlyph_length, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, id_eq]
    have h1 := length_takeWhile_le' p ((decGlyph L).take j)
    have h2 := List.length_take_le' j (decGlyph L)
    have h3 := decGlyph_length L
    omega
  exact ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).of_eq fun L => by
    dsimp only [Function.comp_apply, id_eq]
    rw [hinv L (L.length / 2) le_rfl, ← decGlyph_length L, List.take_length, List.tail_cons,
      List.reverse_reverse]

private lemma computableInPolyTime_dropWhileGlyph (p : Glyph → Bool) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L => encGlyph ((decGlyph L).dropWhile p)) := by
  let pB : Bool → Bool → Bool := fun b0 b1 => p (bitsToGlyph b0 b1)
  have hpB : ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun q => pB q.1 q.2) := by
    let g0 := pB false false; let g1 := pB false true
    let g2 := pB true false; let g3 := pB true true
    exact (ComputableInPolyTime.ite pfst_PL36
      (ComputableInPolyTime.ite psnd_PL36 (pconst_PL36 g3) (pconst_PL36 g2))
      (ComputableInPolyTime.ite psnd_PL36 (pconst_PL36 g1) (pconst_PL36 g0))).of_eq fun ⟨a, b⟩ => by
      cases a <;> cases b <;> rfl
  let step : (List Bool × ℕ) × List Bool → List Bool := fun q =>
    let started := q.2.headD false
    let b0 := q.1.1.getD (2 * q.1.2) false
    let b1 := q.1.1.getD (2 * q.1.2 + 1) false
    if started then true :: b1 :: b0 :: q.2.tail
    else if pB b0 b1 then q.2
    else true :: b1 :: b0 :: q.2.tail
  have hinv : ∀ (L : List Bool) (k : ℕ), k ≤ L.length / 2 →
      iterUnary step (fun _ => [false]) L k =
        (!((decGlyph L).take k).all p) :: (encGlyph (((decGlyph L).take k).dropWhile p)).reverse := by
    intro L k
    induction k with
    | zero => intro _; simp [encGlyph]
    | succ k ih =>
        intro hk
        rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]
        dsimp only [step]
        have hklt : k < (decGlyph L).length := by rw [decGlyph_length]; omega
        rw [List.take_succ_eq_append_getElem hklt, decGlyph_getElem L k hklt]
        have hpb_eq : pB (L.getD (2 * k) false) (L.getD (2 * k + 1) false) =
            p (bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false)) := rfl
        rw [hpb_eq]
        have hgb := glyphToBits_bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false)
        cases hall : ((decGlyph L).take k).all p
        · have hdw := dropWhile_append_of_not_all p ((decGlyph L).take k)
            [bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false)] hall
          simp only [Bool.not_false, ↓reduceIte, List.all_append, hall, Bool.false_and,
            hdw, encGlyph_append, encGlyph_cons, encGlyph_nil, hgb, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.headD_cons, List.tail_cons, Bool.not_false]
        · have hdw := dropWhile_append_of_all p ((decGlyph L).take k)
            [bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false)] hall
          have hnil : ((decGlyph L).take k).dropWhile p = [] :=
            List.dropWhile_eq_nil_iff.mpr fun x hx => List.all_eq_true.mp hall x hx
          cases hp : p (bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false))
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, hnil, hdw,
              List.all_append, hall, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
              List.dropWhile_cons, encGlyph_cons, encGlyph_nil, hgb,
              List.reverse_cons, List.reverse_nil, List.nil_append, List.headD_cons,
              List.tail_cons, Bool.not_false]
            rfl
          · have hdw' : ((decGlyph L).take k ++ [bitsToGlyph (L.getD (2 * k) false) (L.getD (2 * k + 1) false)]).dropWhile p = [] := by
              rw [hdw, List.dropWhile_cons, if_pos hp]; rfl
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp, hnil, hdw',
              List.all_append, hall, List.all_cons, List.all_nil, Bool.and_true,
              encGlyph_nil, List.reverse_nil, List.headD_cons, Bool.not_true, Bool.true_and]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
    have hL : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q => q.1.1) := pfst_PL36.comp pfst_PL36
    have hi : ComputableInPolyTime enc unaryUnit (fun q => q.1.2) := pfst_PL36.comp psnd_PL36
    have h2i : ComputableInPolyTime enc unaryUnit (fun q => 2 * q.1.2) :=
      ((pconst_PL36 2).prodMk hi).comp computableInPolyTime_mul_unary
    have hb0 : ComputableInPolyTime enc encodeBool (fun q => q.1.1.getD (2 * q.1.2) false) :=
      (hL.prodMk h2i).comp computableInPolyTime_list_getD
    have hb1 : ComputableInPolyTime enc encodeBool (fun q => q.1.1.getD (2 * q.1.2 + 1) false) :=
      (hL.prodMk (h2i.comp computableInPolyTime_succ_unary)).comp computableInPolyTime_list_getD
    have hst : ComputableInPolyTime enc encodeBool (fun q => q.2.headD false) :=
      psnd_PL36.comp computableInPolyTime_list_headD
    have htail : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q => q.2.tail) :=
      psnd_PL36.comp computableInPolyTime_list_tail
    have hpush : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun q => true :: q.1.1.getD (2 * q.1.2 + 1) false :: q.1.1.getD (2 * q.1.2) false :: q.2.tail) :=
      ((pconst_PL36 true).prodMk ((hb1.prodMk ((hb0.prodMk htail).comp computableInPolyTime_list_cons)).comp
        computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
    exact ComputableInPolyTime.ite hst hpush
      (ComputableInPolyTime.ite ((hb0.prodMk hb1).comp hpB) psnd_PL36 hpush)
  have hbound : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit (fun L => L.length / 2) :=
    ((computableInPolyTime_length (id : List Bool → List Bool)).prodMk (pconst_PL36 2)).comp
      computableInPolyTime_div_unary
  have hiter := hbound.iterate_unary (pconst_PL36 [false]) hstep (Polynomial.X + Polynomial.C 1) fun L j hj => by
    rw [hinv L j hj]
    simp only [List.length_cons, List.length_reverse, encGlyph_length, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, id_eq]
    have h1 := length_dropWhile_le' p ((decGlyph L).take j)
    have h2 := List.length_take_le' j (decGlyph L)
    have h3 := decGlyph_length L
    omega
  exact ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).of_eq fun L => by
    dsimp only [Function.comp_apply, id_eq]
    rw [hinv L (L.length / 2) le_rfl, ← decGlyph_length L, List.take_length, List.tail_cons,
      List.reverse_reverse]

/-! ### 4. Binary encoding `bits` from unary `ℕ` -/

private def bitsBoolAux (n : ℕ) (acc : List Bool) : List Bool :=
  if h : n = 0 then acc
  else bitsBoolAux (n / 2) (decide (n % 2 = 1) :: acc)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private lemma bitsBoolAux_eq_bitsAux (n : ℕ) (acc : List Bool) :
    (bitsBoolAux n acc).map (fun b => if b then Glyph.one else Glyph.zero) =
      bitsAux n (acc.map (fun b => if b then Glyph.one else Glyph.zero)) := by
  induction n using Nat.strong_induction_on generalizing acc with
  | _ n ih =>
      unfold bitsBoolAux bitsAux
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        rw [ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))]
        congr 1
        by_cases hm : n % 2 = 0
        · simp [hm]
        · have hm1 : n % 2 = 1 := by omega
          simp [hm1]

private lemma bitsBoolAux_length_le (n : ℕ) (acc : List Bool) :
    (bitsBoolAux n acc).length ≤ n + acc.length := by
  induction n using Nat.strong_induction_on generalizing acc with
  | _ n ih =>
      unfold bitsBoolAux
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]
        have h := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
          (decide (n % 2 = 1) :: acc)
        simp only [List.length_cons] at h
        omega

private lemma bits_length_le (n : ℕ) : (bits n).length ≤ n := by
  unfold bits
  split_ifs with h0
  · simp
  · have h := bitsBoolAux_length_le n []
    have hm := bitsBoolAux_eq_bitsAux n []
    simp only [List.map_nil] at hm
    rw [← hm, List.length_map]
    omega

private lemma encGlyph_map_bit (l : List Bool) :
    encGlyph (l.map fun b => if b then Glyph.one else Glyph.zero) =
      l.flatMap (fun b => [false, b]) := by
  induction l with
  | nil => rfl
  | cons b t ih =>
      cases b <;> simp [encGlyph_cons, glyphToBits, ih]

private lemma computableInPolyTime_bits_unary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) (fun m => encGlyph (bits m)) := by
  let step : (Unit × ℕ) × List Bool → List Bool := fun q =>
    let cur := (q.2.takeWhile id).length
    let acc := (q.2.dropWhile id).tail
    if cur = 0 then q.2
    else List.replicate (cur / 2) true ++ false :: decide (cur % 2 = 1) :: acc
  have hinv : ∀ (k m : ℕ) (acc : List Bool),
      ∃ m' acc', m' ≤ m / 2 ^ k ∧
        iterUnary step (fun _ => List.replicate m true ++ false :: acc) () k =
          List.replicate m' true ++ false :: acc' ∧
        bitsBoolAux m' acc' = bitsBoolAux m acc ∧
        m' + acc'.length ≤ m + acc.length := by
    intro k
    induction k with
    | zero =>
        intro m acc
        exact ⟨m, acc, by simp, rfl, rfl, le_rfl⟩
    | succ k ih =>
        intro m acc
        rcases ih m acc with ⟨m', acc', hm'div, hEq, hbits, hlen⟩
        rw [iterUnary_succ, hEq]
        dsimp only [step]
        have htw : (List.replicate m' true ++ false :: acc').takeWhile id =
            List.replicate m' true := by
          clear hEq hbits hlen hm'div
          induction m' with
          | zero => simp
          | succ r ihr => simp [List.replicate_succ, List.takeWhile_cons, ihr]
        have hdw : ((List.replicate m' true ++ false :: acc').dropWhile id).tail = acc' := by
          clear hEq hbits hlen hm'div
          induction m' with
          | zero => simp
          | succ r ihr => simp [List.replicate_succ, List.dropWhile_cons, ihr]
        rw [htw, hdw, List.length_replicate]
        by_cases h0 : m' = 0
        · subst h0
          exact ⟨0, acc', Nat.zero_le _, by simp, hbits, hlen⟩
        · refine ⟨m' / 2, decide (m' % 2 = 1) :: acc', ?_, by simp [h0], ?_, ?_⟩
          · have h1 : m' / 2 ≤ (m / 2 ^ k) / 2 := Nat.div_le_div_right hm'div
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at h1
            exact h1
          · rw [← hbits]; conv_rhs => unfold bitsBoolAux; simp [h0]
          · simp only [List.length_cons]; omega
  let stepM : (ℕ × ℕ) × List Bool → List Bool := fun q =>
    let cur := (q.2.takeWhile id).length
    let acc := (q.2.dropWhile id).tail
    if cur = 0 then q.2
    else List.replicate (cur / 2) true ++ false :: decide (cur % 2 = 1) :: acc
  have hinvM : ∀ (m k : ℕ),
      iterUnary stepM (fun m => List.replicate m true ++ [false]) m k =
        iterUnary step (fun _ => List.replicate m true ++ [false]) () k := by
    intro m k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih]
  have hstepM : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) stepM := by
    let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
    have hcur : ComputableInPolyTime enc unaryUnit (fun q => (q.2.takeWhile id).length) :=
      (psnd_PL36.comp computableInPolyTime_takeWhileTrue).comp
        (computableInPolyTime_length (id : List Bool → List Bool))
    have hacc : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q => (q.2.dropWhile id).tail) :=
      (psnd_PL36.comp computableInPolyTime_dropWhileTrue).comp computableInPolyTime_list_tail
    have hzero : ComputableInPolyTime enc encodeBool (fun q => decide ((q.2.takeWhile id).length = 0)) :=
      (hcur.prodMk (pconst_PL36 0)).comp computableInPolyTime_eq_unary
    have hhalf : ComputableInPolyTime enc unaryUnit (fun q => (q.2.takeWhile id).length / 2) :=
      (hcur.prodMk (pconst_PL36 2)).comp computableInPolyTime_div_unary
    have hbit : ComputableInPolyTime enc encodeBool (fun q => decide ((q.2.takeWhile id).length % 2 = 1)) :=
      (((hcur.prodMk (pconst_PL36 2)).comp computableInPolyTime_mod_unary).prodMk (pconst_PL36 1)).comp
        computableInPolyTime_eq_unary
    have hnext : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun q => List.replicate ((q.2.takeWhile id).length / 2) true ++
          false :: decide ((q.2.takeWhile id).length % 2 = 1) :: (q.2.dropWhile id).tail) :=
      ((hhalf.comp (replicate_const true)).prodMk
        (((pconst_PL36 false).prodMk ((hbit.prodMk hacc).comp computableInPolyTime_list_cons)).comp
          computableInPolyTime_list_cons)).comp computableInPolyTime_list_append
    exact (ComputableInPolyTime.ite hzero psnd_PL36 hnext).of_eq fun q => by
      dsimp only [stepM]; by_cases h : (q.2.takeWhile id).length = 0 <;> simp [h]
  have hinit : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun m => List.replicate m true ++ [false]) :=
    ((replicate_const true).prodMk (pconst_PL36 [false])).comp computableInPolyTime_list_append
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary hinit hstepM
    (Polynomial.X + Polynomial.C 1) fun m j _ => by
      rw [hinvM m j]
      rcases hinv j m [] with ⟨m', acc', _, hEq, _, hlen⟩
      rw [hEq]
      simp only [List.length_append, List.length_replicate, List.length_cons,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, length_unaryUnit]
      simp only [List.length_nil, Nat.add_zero] at hlen
      omega
  have hbitsBool : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun m => bitsBoolAux m []) :=
    (hiter.comp computableInPolyTime_list_tail).of_eq fun m => by
      dsimp only [Function.comp_apply, id_eq]
      rw [hinvM m m]
      rcases hinv m m [] with ⟨m', acc', hm'div, hEq, hbits, _⟩
      have hm'0 : m' = 0 := by
        have hlt : m < 2 ^ m := Nat.lt_two_pow_self
        have : m / 2 ^ m = 0 := Nat.div_eq_of_lt hlt
        omega
      subst hm'0
      rw [hEq, List.replicate_zero, List.nil_append, List.tail_cons]
      rw [← hbits]; unfold bitsBoolAux; simp
  let expStep : (List Bool × ℕ) × List Bool → List Bool :=
    fun q => q.1.1.getD q.1.2 false :: false :: q.2
  have hexp_inv : ∀ (L : List Bool) (k : ℕ), k ≤ L.length →
      iterUnary expStep (fun _ => []) L k = ((L.take k).flatMap fun b => [false, b]).reverse := by
    intro L k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]
        dsimp only [expStep]
        rw [List.take_succ_eq_append_getElem hk, getD_eq_getElem L false k hk,
          List.flatMap_append, List.flatMap_singleton, List.reverse_append]
        rfl
  have hexp_step : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) expStep := by
    let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
    have hb : ComputableInPolyTime enc encodeBool (fun q => q.1.1.getD q.1.2 false) :=
      ((pfst_PL36.comp pfst_PL36).prodMk (pfst_PL36.comp psnd_PL36)).comp computableInPolyTime_list_getD
    exact (hb.prodMk (((pconst_PL36 false).prodMk psnd_PL36).comp computableInPolyTime_list_cons)).comp
      computableInPolyTime_list_cons
  have hsum2 : ∀ l : List Bool, (l.map fun _ => 2).sum = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have hexp : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L => L.flatMap fun b => [false, b]) :=
    (((computableInPolyTime_length (id : List Bool → List Bool)).iterate_unary
        (pconst_PL36 []) hexp_step (Polynomial.C 2 * Polynomial.X) fun L j hj => by
          have hj' : j ≤ L.length := by simpa using hj
          rw [hexp_inv L j hj']
          simp only [List.length_reverse, List.length_flatMap, List.length_cons, List.length_nil,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, id_eq]
          rw [hsum2]
          have := List.length_take_le' j L
          omega).comp computableInPolyTime_list_reverse).of_eq fun L => by
      dsimp only [Function.comp_apply, id_eq]
      rw [hexp_inv L L.length le_rfl]
      simp
  exact (hbitsBool.comp hexp).of_eq fun m => by
    dsimp only [Function.comp_apply]
    rw [← encGlyph_map_bit, bitsBoolAux_eq_bitsAux]
    unfold bits
    by_cases h0 : m = 0
    · subst h0; simp [bitsAux]
    · simp [h0]

/-! ### 5. Encoding `eatenWords` and checking exit with clamped binary folding -/

private lemma computableInPolyTime_natOfInt_sub :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p => natOfInt ((p.1 : ℤ) - (p.2 : ℤ))) := by
  have hthen : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p => 2 * (p.1 - p.2)) :=
    ((pconst_PL36 2).prodMk computableInPolyTime_sub_unary).comp computableInPolyTime_mul_unary
  have hdiff : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p => p.2 - p.1) :=
    (psnd_PL36.prodMk pfst_PL36).comp computableInPolyTime_sub_unary
  have helse : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p => 2 * (p.2 - p.1 - 1) + 1) :=
    ((((pconst_PL36 2).prodMk ((hdiff.prodMk (pconst_PL36 1)).comp computableInPolyTime_sub_unary)).comp
      computableInPolyTime_mul_unary).prodMk (pconst_PL36 1)).comp computableInPolyTime_add_unary
  have hcond : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p => decide (p.2 ≤ p.1)) :=
    (psnd_PL36.prodMk pfst_PL36).comp computableInPolyTime_le_unary
  exact (ComputableInPolyTime.ite hcond hthen helse).of_eq fun ⟨x, n⟩ => by
    by_cases h : n ≤ x
    · simp only [h, decide_true, ↓reduceIte]
      have : (x : ℤ) - (n : ℤ) = Int.ofNat (x - n) := by rw [Int.ofNat_eq_natCast]; omega
      rw [this, natOfInt]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : (x : ℤ) - (n : ℤ) = Int.negSucc (n - x - 1) := by omega
      rw [this, natOfInt]

private lemma natOfInt_sub_le (x n L : ℕ) (hx : x ≤ L) (hn : n ≤ L) :
    natOfInt ((x : ℤ) - (n : ℤ)) ≤ 2 * L + 1 := by
  by_cases h : n ≤ x
  · have : (x : ℤ) - (n : ℤ) = Int.ofNat (x - n) := by rw [Int.ofNat_eq_natCast]; omega
    rw [this, natOfInt]; omega
  · have : (x : ℤ) - (n : ℤ) = Int.negSucc (n - x - 1) := by omega
    rw [this, natOfInt]; omega

private lemma computableInPolyTime_eatenWords :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun gridB =>
        let grid := decGlyph gridB
        let s := Nat.sqrt grid.length
        let n := s / 2
        encGlyph ((grid.zipIdx.filter (fun p => match p.1 with | Glyph.one => true | _ => false)).flatMap
          (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % s) (p.2 / s))))) := by
  let enc := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
  let cellWord (gridB : List Bool) (i : ℕ) : List Bool :=
    let s := Nat.sqrt (gridB.length / 2)
    let n := s / 2
    let b0 := gridB.getD (2 * i) false
    let b1 := gridB.getD (2 * i + 1) false
    if (!b0) && b1 then
      true :: true ::
        (encGlyph (bits (natOfInt (((i % s : ℕ) : ℤ) - (n : ℤ)))) ++
         true :: false ::
         encGlyph (bits (natOfInt (((i / s : ℕ) : ℤ) - (n : ℤ)))))
    else []
  let step : ((List Bool × ℕ) × List Bool) → List Bool := fun q => q.2 ++ cellWord q.1.1 q.1.2
  have hcell : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p => cellWord p.1 p.2) := by
    let pEnc := encodeProdList (id : List Bool → List Bool) unaryUnit
    have hlen : ComputableInPolyTime pEnc unaryUnit (fun p => p.1.length / 2) :=
      ((pfst_PL36.comp (computableInPolyTime_length (id : List Bool → List Bool))).prodMk (pconst_PL36 2)).comp
        computableInPolyTime_div_unary
    have hs : ComputableInPolyTime pEnc unaryUnit (fun p => Nat.sqrt (p.1.length / 2)) :=
      hlen.comp computableInPolyTime_isqrt_unary
    have hn : ComputableInPolyTime pEnc unaryUnit (fun p => Nat.sqrt (p.1.length / 2) / 2) :=
      (hs.prodMk (pconst_PL36 2)).comp computableInPolyTime_div_unary
    have hx : ComputableInPolyTime pEnc unaryUnit (fun p => p.2 % Nat.sqrt (p.1.length / 2)) :=
      (psnd_PL36.prodMk hs).comp computableInPolyTime_mod_unary
    have hy : ComputableInPolyTime pEnc unaryUnit (fun p => p.2 / Nat.sqrt (p.1.length / 2)) :=
      (psnd_PL36.prodMk hs).comp computableInPolyTime_div_unary
    have hbx : ComputableInPolyTime pEnc (id : List Bool → List Bool)
        (fun p => encGlyph (bits (natOfInt (((p.2 % Nat.sqrt (p.1.length / 2) : ℕ) : ℤ) -
          (Nat.sqrt (p.1.length / 2) / 2 : ℤ))))) :=
      ((hx.prodMk hn).comp computableInPolyTime_natOfInt_sub).comp computableInPolyTime_bits_unary
    have hby : ComputableInPolyTime pEnc (id : List Bool → List Bool)
        (fun p => encGlyph (bits (natOfInt (((p.2 / Nat.sqrt (p.1.length / 2) : ℕ) : ℤ) -
          (Nat.sqrt (p.1.length / 2) / 2 : ℤ))))) :=
      ((hy.prodMk hn).comp computableInPolyTime_natOfInt_sub).comp computableInPolyTime_bits_unary
    have h2i : ComputableInPolyTime pEnc unaryUnit (fun p => 2 * p.2) :=
      ((pconst_PL36 2).prodMk psnd_PL36).comp computableInPolyTime_mul_unary
    have hb0 : ComputableInPolyTime pEnc encodeBool (fun p => p.1.getD (2 * p.2) false) :=
      (pfst_PL36.prodMk h2i).comp computableInPolyTime_list_getD
    have hb1 : ComputableInPolyTime pEnc encodeBool (fun p => p.1.getD (2 * p.2 + 1) false) :=
      (pfst_PL36.prodMk (h2i.comp computableInPolyTime_succ_unary)).comp computableInPolyTime_list_getD
    have hword : ComputableInPolyTime pEnc (id : List Bool → List Bool)
        (fun p => true :: true ::
          (encGlyph (bits (natOfInt (((p.2 % Nat.sqrt (p.1.length / 2) : ℕ) : ℤ) -
              (Nat.sqrt (p.1.length / 2) / 2 : ℤ)))) ++
           true :: false ::
           encGlyph (bits (natOfInt (((p.2 / Nat.sqrt (p.1.length / 2) : ℕ) : ℤ) -
              (Nat.sqrt (p.1.length / 2) / 2 : ℤ)))))) :=
      ((pconst_PL36 true).prodMk (((pconst_PL36 true).prodMk
        ((hbx.prodMk (((pconst_PL36 true).prodMk (((pconst_PL36 false).prodMk hby).comp
          computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons)).comp
          computableInPolyTime_list_append)).comp computableInPolyTime_list_cons)).comp
        computableInPolyTime_list_cons
    exact (ComputableInPolyTime.ite (hb0.not.and hb1) hword (pconst_PL36 [])).of_eq fun _ => rfl
  have hstep : ComputableInPolyTime enc (id : List Bool → List Bool) step :=
    (psnd_PL36.prodMk (pfst_PL36.comp hcell)).comp computableInPolyTime_list_append
  have hcell_len : ∀ (gridB : List Bool) (i : ℕ), i < gridB.length / 2 →
      (cellWord gridB i).length ≤ 8 * gridB.length + 8 := by
    intro gridB i hi
    dsimp only [cellWord]
    split_ifs
    · set L := gridB.length / 2
      set s := Nat.sqrt L
      set n := s / 2
      have hsq : s ≤ L := Nat.sqrt_le_self L
      have hn : n ≤ L := (Nat.div_le_self _ _).trans hsq
      have hx : i % s ≤ L := (Nat.mod_le _ _).trans hi.le
      have hy : i / s ≤ L := (Nat.div_le_self _ _).trans hi.le
      have hmx : natOfInt (((i % s : ℕ) : ℤ) - (n : ℤ)) ≤ 2 * L + 1 :=
        natOfInt_sub_le (i % s) n L hx hn
      have hmy : natOfInt (((i / s : ℕ) : ℤ) - (n : ℤ)) ≤ 2 * L + 1 :=
        natOfInt_sub_le (i / s) n L hy hn
      have hbx := bits_length_le (natOfInt (((i % s : ℕ) : ℤ) - (n : ℤ)))
      have hby := bits_length_le (natOfInt (((i / s : ℕ) : ℤ) - (n : ℤ)))
      simp only [List.length_cons, List.length_append, encGlyph_length]
      omega
    · simp
  have hinv_len : ∀ (gridB : List Bool) (k : ℕ), k ≤ gridB.length / 2 →
      (iterUnary step (fun _ => []) gridB k).length ≤ k * (8 * gridB.length + 8) := by
    intro gridB k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [iterUnary_succ]
        dsimp only [step]
        rw [List.length_append]
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hcell_len gridB k (by omega)
        calc (iterUnary step (fun _ => []) gridB k).length + (cellWord gridB k).length
            ≤ k * (8 * gridB.length + 8) + (8 * gridB.length + 8) := Nat.add_le_add h1 h2
          _ = (k + 1) * (8 * gridB.length + 8) := by ring
  have hinv_eq : ∀ (gridB : List Bool) (k : ℕ), k ≤ gridB.length / 2 →
      let grid := decGlyph gridB
      let s := Nat.sqrt grid.length
      let n := s / 2
      iterUnary step (fun _ => []) gridB k =
        encGlyph (((grid.take k).zipIdx.filter (fun p => match p.1 with | Glyph.one => true | _ => false)).flatMap
          (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % s) (p.2 / s)))) := by
    intro gridB k
    induction k with
    | zero => intro _; simp [encGlyph]
    | succ k ih =>
        intro hk
        rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]
        dsimp only [step]
        have hklt : k < (decGlyph gridB).length := by rw [decGlyph_length]; omega
        rw [List.take_succ_eq_append_getElem hklt, List.zipIdx_append]
        have htlen : ((decGlyph gridB).take k).length = k := List.length_take_of_le hklt.le
        rw [htlen, Nat.zero_add]
        simp only [List.zipIdx_cons, List.zipIdx_nil, List.filter_append, List.flatMap_append,
          encGlyph_append]
        congr 1
        rw [decGlyph_getElem gridB k hklt]
        dsimp only [cellWord]
        rw [decGlyph_length]
        cases gridB.getD (2 * k) false <;> cases gridB.getD (2 * k + 1) false <;>
          simp [bitsToGlyph, encodeSquare, cell, encGlyph_cons, encGlyph_append, encGlyph_nil,
            glyphToBits, List.append_assoc]
  have hbound : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit (fun L => L.length / 2) :=
    ((computableInPolyTime_length (id : List Bool → List Bool)).prodMk (pconst_PL36 2)).comp
      computableInPolyTime_div_unary
  let S : Polynomial ℕ := Polynomial.X * (Polynomial.C 8 * Polynomial.X + Polynomial.C 8)
  have hiter := hbound.iterate_unary (pconst_PL36 []) hstep S fun gridB j hj => by
    have h1 := hinv_len gridB j hj
    have hj' : j ≤ gridB.length := hj.trans (Nat.div_le_self _ _)
    calc (iterUnary step (fun _ => []) gridB j).length
        ≤ j * (8 * gridB.length + 8) := h1
      _ ≤ gridB.length * (8 * gridB.length + 8) := Nat.mul_le_mul_right _ hj'
      _ = S.eval gridB.length := by simp [S]
  exact hiter.of_eq fun gridB => by
    have h := hinv_eq gridB (gridB.length / 2) le_rfl
    dsimp only at h ⊢
    rw [← decGlyph_length gridB, List.take_length] at h
    rw [← decGlyph_length gridB]
    exact h

private def natOfBitsClamped (cap : ℕ) (bs : List Glyph) : ℕ :=
  bs.foldl (fun acc g => min cap (2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0)) 0

private lemma natOfBitsClamped_eq_min (cap : ℕ) (bs : List Glyph) :
    natOfBitsClamped cap bs =
      min cap (bs.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0) := by
  have haux : ∀ (l : List Glyph) (a : ℕ),
      l.foldl (fun acc g => min cap (2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0)) (min cap a) =
      min cap (l.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) a) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons g t ih =>
        intro a
        simp only [List.foldl_cons]
        have hstep : min cap (2 * min cap a + if (match g with | Glyph.one => true | _ => false) then 1 else 0) =
            min cap (2 * a + if (match g with | Glyph.one => true | _ => false) then 1 else 0) := by
          split_ifs <;> omega
        rw [hstep, ih]
  have := haux bs 0
  simpa [natOfBitsClamped] using this

private lemma foldl_bits_mod2 (bs : List Glyph) :
    (bs.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0) % 2 =
      if (match bs.getLastD Glyph.zero with | Glyph.one => true | _ => false) then 1 else 0 := by
  have haux : ∀ (l : List Glyph) (init : ℕ),
      (l.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) init) % 2 =
      match l.getLast? with
      | none => init % 2
      | some g => if (match g with | Glyph.one => true | _ => false) then 1 else 0 := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons a t ih =>
        intro init
        rw [List.foldl_cons, ih]
        cases t with
        | nil =>
            simp only [List.getLast?_singleton, List.getLast?_nil]
            cases a <;> simp [Nat.add_mod]
        | cons b u =>
            have hne : (b :: u).getLast? ≠ none := by
              intro h; exact List.cons_ne_nil b u (List.getLast?_eq_none_iff.mp h)
            cases hgl : (b :: u).getLast? with
            | none => exact (hne hgl).elim
            | some g => simp [List.getLast?_cons_cons, hgl]
  have := haux bs 0
  cases h : bs.getLast? with
  | none =>
      have : bs = [] := List.getLast?_eq_none_iff.mp h
      subst this; rfl
  | some g =>
      rw [h] at this
      simpa [List.getLastD_eq_getLast?, h] using this

private lemma lt_dist_intOfNat_iff (n m1 m2 : ℕ) :
    let intOfNat : ℕ → ℤ := fun m =>
      if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)
    n < OMA.S_mo_361935.dist (0, 0) (intOfNat m1, intOfNat m2) ↔
      (if m1 % 2 = 1 then 2 * n < min (2 * n + 2) m1 else 2 * n + 1 < min (2 * n + 2) m1) ∨
      (if m2 % 2 = 1 then 2 * n < min (2 * n + 2) m2 else 2 * n + 1 < min (2 * n + 2) m2) := by
  have hone : ∀ m : ℕ,
      n < Int.natAbs (0 - if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)) ↔
      (if m % 2 = 1 then 2 * n < min (2 * n + 2) m else 2 * n + 1 < min (2 * n + 2) m) := by
    intro m
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte, zero_sub, Int.natAbs_neg, Int.ofNat_eq_natCast, Int.natAbs_natCast]
      simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
      omega
    · have h1 : m % 2 = 1 := by omega
      simp only [hm, ↓reduceIte, h1, zero_sub, Int.natAbs_neg]
      change n < m / 2 + 1 ↔ 2 * n < min (2 * n + 2) m
      omega
  dsimp only [OMA.S_mo_361935.dist]
  rw [lt_max_iff, hone m1, hone m2]

private lemma computableInPolyTime_natOfBitsClamped :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
      (fun p => natOfBitsClamped p.1 (decGlyph p.2)) := by
  let pEnc := encodeProdList unaryUnit (id : List Bool → List Bool)
  let enc := encodeProdList (encodeProdList pEnc unaryUnit) (id : List Bool → List Bool)
  let step : ((ℕ × List Bool) × ℕ) × List Bool → List Bool := fun q =>
    let cap := q.1.1.1
    let acc := q.2.length
    let b0 := q.1.1.2.getD (2 * q.1.2) false
    let b1 := q.1.1.2.getD (2 * q.1.2 + 1) false
    let nxt := if (!b0) && b1 then 2 * acc + 1 else 2 * acc
    List.replicate (min cap nxt) true
  have hinv : ∀ (cap : ℕ) (bsB : List Bool) (k : ℕ), k ≤ bsB.length / 2 →
      iterUnary step (fun _ => []) (cap, bsB) k =
        List.replicate (natOfBitsClamped cap ((decGlyph bsB).take k)) true := by
    intro cap bsB k
    induction k with
    | zero => intro _; simp [natOfBitsClamped]
    | succ k ih =>
        intro hk
        rw [iterUnary_succ, ih (Nat.le_of_succ_le hk)]
        dsimp only [step]
        have hklt : k < (decGlyph bsB).length := by rw [decGlyph_length]; omega
        rw [List.take_succ_eq_append_getElem hklt, decGlyph_getElem bsB k hklt,
          List.length_replicate]
        dsimp only [natOfBitsClamped]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases bsB.getD (2 * k) false <;> cases bsB.getD (2 * k + 1) false <;>
          simp [bitsToGlyph]
  have hstep : ComputableInPolyTime enc (id : List Bool → List Bool) step := by
    have hcap : ComputableInPolyTime enc unaryUnit (fun q => q.1.1.1) :=
      (pfst_PL36.comp pfst_PL36).comp pfst_PL36
    have hbs : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q => q.1.1.2) :=
      (pfst_PL36.comp pfst_PL36).comp psnd_PL36
    have hi : ComputableInPolyTime enc unaryUnit (fun q => q.1.2) :=
      pfst_PL36.comp psnd_PL36
    have h2i : ComputableInPolyTime enc unaryUnit (fun q => 2 * q.1.2) :=
      ((pconst_PL36 2).prodMk hi).comp computableInPolyTime_mul_unary
    have hb0 : ComputableInPolyTime enc encodeBool (fun q => q.1.1.2.getD (2 * q.1.2) false) :=
      (hbs.prodMk h2i).comp computableInPolyTime_list_getD
    have hb1 : ComputableInPolyTime enc encodeBool (fun q => q.1.1.2.getD (2 * q.1.2 + 1) false) :=
      (hbs.prodMk (h2i.comp computableInPolyTime_succ_unary)).comp computableInPolyTime_list_getD
    have h2acc : ComputableInPolyTime enc unaryUnit (fun q => 2 * q.2.length) :=
      ((pconst_PL36 2).prodMk (psnd_PL36.comp (computableInPolyTime_length (id : List Bool → List Bool)))).comp
        computableInPolyTime_mul_unary
    have hnxt : ComputableInPolyTime enc unaryUnit
        (fun q => if (!q.1.1.2.getD (2 * q.1.2) false) && q.1.1.2.getD (2 * q.1.2 + 1) false
          then 2 * q.2.length + 1 else 2 * q.2.length) :=
      ComputableInPolyTime.ite (hb0.not.and hb1) (h2acc.comp computableInPolyTime_succ_unary) h2acc
    exact ((hcap.prodMk hnxt).comp computableInPolyTime_min_unary).comp (replicate_const true)
  have hbound : ComputableInPolyTime pEnc unaryUnit (fun p => p.2.length / 2) :=
    ((psnd_PL36.comp (computableInPolyTime_length (id : List Bool → List Bool))).prodMk (pconst_PL36 2)).comp
      computableInPolyTime_div_unary
  have hiter := hbound.iterate_unary (pconst_PL36 []) hstep Polynomial.X fun ⟨cap, bsB⟩ j hj => by
    rw [hinv cap bsB j hj, List.length_replicate]
    have hle : natOfBitsClamped cap ((decGlyph bsB).take j) ≤ cap := by
      rw [natOfBitsClamped_eq_min]; exact Nat.min_le_left _ _
    simp only [pEnc, Polynomial.eval_X, length_encodeProdList, length_unaryUnit, id_eq]
    omega
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun ⟨cap, bsB⟩ => by
    dsimp only [Function.comp_apply, id_eq]
    rw [hinv cap bsB (bsB.length / 2) le_rfl, List.length_replicate, ← decGlyph_length bsB, List.take_length]

private lemma computableInPolyTime_lastIsOne :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun bsB => match (decGlyph bsB).getLastD Glyph.zero with | Glyph.one => true | _ => false) := by
  have hlen : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit (fun L => L.length / 2) :=
    ((computableInPolyTime_length (id : List Bool → List Bool)).prodMk (pconst_PL36 2)).comp
      computableInPolyTime_div_unary
  have hpos : ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L => decide (0 < L.length / 2)) :=
    ((pconst_PL36 0).prodMk hlen).comp computableInPolyTime_lt_unary
  have hidx : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit (fun L => 2 * (L.length / 2 - 1)) :=
    ((pconst_PL36 2).prodMk ((hlen.prodMk (pconst_PL36 1)).comp computableInPolyTime_sub_unary)).comp
      computableInPolyTime_mul_unary
  have hb0 : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun L => L.getD (2 * (L.length / 2 - 1)) false) :=
    ((computableInPolyTime_id _).prodMk hidx).comp computableInPolyTime_list_getD
  have hb1 : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun L => L.getD (2 * (L.length / 2 - 1) + 1) false) :=
    ((computableInPolyTime_id _).prodMk (hidx.comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_list_getD
  exact (ComputableInPolyTime.ite hpos (hb0.not.and hb1) (pconst_PL36 false)).of_eq fun L => by
    have hd := decGlyph_length L
    by_cases hp : 0 < L.length / 2
    · simp only [hp, decide_true, ↓reduceIte]
      have hgl : (decGlyph L).getLastD Glyph.zero = (decGlyph L)[(decGlyph L).length - 1]'(by omega) := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
        simp [show (decGlyph L).length - 1 < (decGlyph L).length by omega]
      rw [hgl, decGlyph_getElem L _ (by omega), hd]
      cases L.getD (2 * (L.length / 2 - 1)) false <;>
        cases L.getD (2 * (L.length / 2 - 1) + 1) false <;> rfl
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnil : decGlyph L = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hnil]

private lemma computableInPolyTime_checkCoord :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) encodeBool
      (fun p =>
        let n := p.1
        let bs := decGlyph p.2
        let m := natOfBitsClamped (2 * n + 2) bs
        if (match bs.getLastD Glyph.zero with | Glyph.one => true | _ => false)
        then decide (2 * n < m)
        else decide (2 * n + 1 < m)) := by
  let pEnc := encodeProdList unaryUnit (id : List Bool → List Bool)
  have h2n : ComputableInPolyTime pEnc unaryUnit (fun p => 2 * p.1) :=
    ((pconst_PL36 2).prodMk pfst_PL36).comp computableInPolyTime_mul_unary
  have h2n1 : ComputableInPolyTime pEnc unaryUnit (fun p => 2 * p.1 + 1) :=
    h2n.comp computableInPolyTime_succ_unary
  have hcap : ComputableInPolyTime pEnc unaryUnit (fun p => 2 * p.1 + 2) :=
    h2n1.comp computableInPolyTime_succ_unary
  have hm : ComputableInPolyTime pEnc unaryUnit (fun p => natOfBitsClamped (2 * p.1 + 2) (decGlyph p.2)) :=
    (hcap.prodMk psnd_PL36).comp computableInPolyTime_natOfBitsClamped
  have hlast : ComputableInPolyTime pEnc encodeBool
      (fun p => match (decGlyph p.2).getLastD Glyph.zero with | Glyph.one => true | _ => false) :=
    psnd_PL36.comp computableInPolyTime_lastIsOne
  exact ComputableInPolyTime.ite hlast
    ((h2n.prodMk hm).comp computableInPolyTime_lt_unary)
    ((h2n1.prodMk hm).comp computableInPolyTime_lt_unary)

/-! ### 6. Main theorem: `OMA.R_mo_361935_R1.H2` -/

private lemma checkCoord_or_eq_decide_lt_dist (n : ℕ) (xBits yBits : List Glyph) :
    let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
    let natOfBits : List Glyph → ℕ :=
      List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0
    let intOfNat : ℕ → ℤ := fun m =>
      if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)
    ((if (match xBits.getLastD Glyph.zero with | Glyph.one => true | _ => false)
      then decide (2 * n < natOfBitsClamped (2 * n + 2) xBits)
      else decide (2 * n + 1 < natOfBitsClamped (2 * n + 2) xBits)) ||
     (if (match yBits.getLastD Glyph.zero with | Glyph.one => true | _ => false)
      then decide (2 * n < natOfBitsClamped (2 * n + 2) yBits)
      else decide (2 * n + 1 < natOfBitsClamped (2 * n + 2) yBits))) =
    decide (n < OMA.S_mo_361935.dist (0, 0) (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))) := by
  dsimp only
  have hxmod := foldl_bits_mod2 xBits
  have hymod := foldl_bits_mod2 yBits
  rw [natOfBitsClamped_eq_min, natOfBitsClamped_eq_min]
  have hiff := lt_dist_intOfNat_iff n
    (xBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0)
    (yBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0)
  dsimp only at hiff
  apply Bool.eq_iff_iff.mpr
  have hbranch : ∀ (bs : List Glyph),
      (if (match bs.getLastD Glyph.zero with | Glyph.one => true | _ => false) = true
        then decide (2 * n < min (2 * n + 2) (bs.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0))
        else decide (2 * n + 1 < min (2 * n + 2) (bs.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0))) = true ↔
      (if (bs.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0) % 2 = 1
        then 2 * n < min (2 * n + 2) (bs.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0)
        else 2 * n + 1 < min (2 * n + 2) (bs.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0)) := by
    intro bs
    rw [foldl_bits_mod2 bs]
    cases (match bs.getLastD Glyph.zero with | Glyph.one => true | _ => false) <;> simp
  have h1 := hbranch xBits
  have h2 := hbranch yBits
  have hleft :
      ((if (match xBits.getLastD Glyph.zero with | Glyph.one => true | _ => false) = true
          then decide (2 * n < min (2 * n + 2)
            (xBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0))
          else decide (2 * n + 1 < min (2 * n + 2)
            (xBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0))) ||
       (if (match yBits.getLastD Glyph.zero with | Glyph.one => true | _ => false) = true
          then decide (2 * n < min (2 * n + 2)
            (yBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0))
          else decide (2 * n + 1 < min (2 * n + 2)
            (yBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0)))) = true ↔
      (if (xBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0) % 2 = 1
        then 2 * n < min (2 * n + 2)
          (xBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0)
        else 2 * n + 1 < min (2 * n + 2)
          (xBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0)) ∨
      (if (yBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0) % 2 = 1
        then 2 * n < min (2 * n + 2)
          (yBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0)
        else 2 * n + 1 < min (2 * n + 2)
          (yBits.foldl (fun acc g => 2 * acc + if (match g with | Glyph.one => true | _ => false) then 1 else 0) 0)) := by
    rw [Bool.or_eq_true]
    exact or_congr h1 h2
  rw [decide_eq_true_eq, hiff]
  exact hleft

private def wrapBool (f : List Glyph → List Glyph) (wB : List Bool) : List Bool :=
  let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
  let isNotCoordSep : Glyph → Bool := fun g => match g with | Glyph.coordSep => false | _ => true
  let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
  let gridB := encGlyph ((decGlyph wB).takeWhile isNotWordSep)
  let angelB := (encGlyph ((decGlyph wB).dropWhile isNotWordSep)).tail.tail
  let n := Nat.sqrt ((decGlyph gridB).length) / 2
  let eatenB := encGlyph (((decGlyph gridB).zipIdx.filter (fun p => isOne p.1)).flatMap
    (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % Nat.sqrt (decGlyph gridB).length)
      (p.2 / Nat.sqrt (decGlyph gridB).length))))
  let fInB := angelB ++ eatenB
  let nextAngelB := encGlyph ((decGlyph (encGlyph (f (decGlyph fInB)))).takeWhile isNotWordSep)
  let xBitsB := encGlyph ((decGlyph nextAngelB).takeWhile isNotCoordSep)
  let yBitsB := (encGlyph ((decGlyph nextAngelB).dropWhile isNotCoordSep)).tail.tail
  let cx :=
    let m := natOfBitsClamped (2 * n + 2) (decGlyph xBitsB)
    if (match (decGlyph xBitsB).getLastD Glyph.zero with | Glyph.one => true | _ => false)
    then decide (2 * n < m) else decide (2 * n + 1 < m)
  let cy :=
    let m := natOfBitsClamped (2 * n + 2) (decGlyph yBitsB)
    if (match (decGlyph yBitsB).getLastD Glyph.zero with | Glyph.one => true | _ => false)
    then decide (2 * n < m) else decide (2 * n + 1 < m)
  if cx || cy then true :: false :: nextAngelB
  else gridB ++ true :: true :: nextAngelB

private lemma wrapBool_poly (f : List Glyph → List Glyph)
    (hfB : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun wB => encGlyph (f (decGlyph wB)))) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (wrapBool f) := by
  let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
  let isNotCoordSep : Glyph → Bool := fun g => match g with | Glyph.coordSep => false | _ => true
  let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
  have hgridB : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun wB => encGlyph ((decGlyph wB).takeWhile isNotWordSep)) :=
    computableInPolyTime_takeWhileGlyph isNotWordSep
  have hangelB : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun wB => (encGlyph ((decGlyph wB).dropWhile isNotWordSep)).tail.tail) :=
    ((computableInPolyTime_dropWhileGlyph isNotWordSep).comp computableInPolyTime_list_tail).comp
      computableInPolyTime_list_tail
  have hnB : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun wB => Nat.sqrt ((decGlyph (encGlyph ((decGlyph wB).takeWhile isNotWordSep))).length) / 2) :=
    (((((hgridB.comp (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
      (pconst_PL36 2)).comp computableInPolyTime_div_unary).comp
      computableInPolyTime_isqrt_unary).prodMk (pconst_PL36 2) |>.comp
      computableInPolyTime_div_unary).of_eq fun wB => by
        dsimp only [Function.comp_apply, id_eq]
        rw [decGlyph_encGlyph, encGlyph_length, show ∀ k : ℕ, 2 * k / 2 = k from fun k => by omega]
  have heatenB : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun wB =>
        let gridB := encGlyph ((decGlyph wB).takeWhile isNotWordSep)
        let n := Nat.sqrt ((decGlyph gridB).length) / 2
        encGlyph (((decGlyph gridB).zipIdx.filter (fun p => isOne p.1)).flatMap
          (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % Nat.sqrt (decGlyph gridB).length)
            (p.2 / Nat.sqrt (decGlyph gridB).length))))) :=
    hgridB.comp computableInPolyTime_eatenWords
  have hfInB := (hangelB.prodMk heatenB).comp computableInPolyTime_list_append
  have hnextB := (hfInB.comp hfB).comp (computableInPolyTime_takeWhileGlyph isNotWordSep)
  have hxB := hnextB.comp (computableInPolyTime_takeWhileGlyph isNotCoordSep)
  have hyB := ((hnextB.comp (computableInPolyTime_dropWhileGlyph isNotCoordSep)).comp
    computableInPolyTime_list_tail).comp computableInPolyTime_list_tail
  have hcx := (hnB.prodMk hxB).comp computableInPolyTime_checkCoord
  have hcy := (hnB.prodMk hyB).comp computableInPolyTime_checkCoord
  have hthen := ((pconst_PL36 true).prodMk (((pconst_PL36 false).prodMk hnextB).comp
    computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  have helse := (hgridB.prodMk (((pconst_PL36 true).prodMk (((pconst_PL36 true).prodMk hnextB).comp
    computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons)).comp
    computableInPolyTime_list_append
  exact (ComputableInPolyTime.ite (hcx.or hcy) hthen helse).of_eq fun _ => rfl

private lemma wrapBool_encGlyph (f : List Glyph → List Glyph) (w : List Glyph) :
    decGlyph (wrapBool f (encGlyph w)) =
      let isNotWordSep : Glyph → Bool := fun g => match g with | Glyph.wordSep => false | _ => true
      let isNotCoordSep : Glyph → Bool := fun g => match g with | Glyph.coordSep => false | _ => true
      let isOne : Glyph → Bool := fun g => match g with | Glyph.one => true | _ => false
      let grid := w.takeWhile isNotWordSep
      let angelEnc := (w.dropWhile isNotWordSep).drop 1
      let s := Nat.sqrt grid.length
      let n := s / 2
      let eatenWords := (grid.zipIdx.filter (fun p => isOne p.1)).flatMap
        (fun p => Glyph.wordSep :: encodeSquare (cell n (p.2 % s) (p.2 / s)))
      let nextAngelEnc := (f (angelEnc ++ eatenWords)).takeWhile isNotWordSep
      let xBits := nextAngelEnc.takeWhile isNotCoordSep
      let yBits := (nextAngelEnc.dropWhile isNotCoordSep).drop 1
      let natOfBits : List Glyph → ℕ :=
        List.foldl (fun acc g => 2 * acc + if isOne g then 1 else 0) 0
      let intOfNat : ℕ → ℤ := fun m =>
        if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)
      let p : Square := (intOfNat (natOfBits xBits), intOfNat (natOfBits yBits))
      if n < OMA.S_mo_361935.dist (0, 0) p then Glyph.coordSep :: nextAngelEnc else grid ++ Glyph.wordSep :: nextAngelEnc := by
  have htail2 : ∀ l : List Glyph, (encGlyph l).tail.tail = encGlyph (l.drop 1) := fun l => by
    cases l with
    | nil => rfl
    | cons g t => simp [encGlyph_cons]
  unfold wrapBool
  dsimp only
  simp only [decGlyph_encGlyph, htail2]
  have heq_f : ∀ a b : List Glyph, decGlyph (encGlyph a ++ encGlyph b) = a ++ b := fun a b => by
    rw [← encGlyph_append, decGlyph_encGlyph]
  simp only [heq_f]
  rw [checkCoord_or_eq_decide_lt_dist]
  have hfin : ∀ (c : Prop) [Decidable c] (g na : List Glyph),
      decGlyph (if decide c = true then true :: false :: encGlyph na else encGlyph g ++ true :: true :: encGlyph na) =
        if c then Glyph.coordSep :: na else g ++ Glyph.wordSep :: na := by
    intro c _ g na
    by_cases h : c
    · simp only [h, decide_true, ↓reduceIte]
      exact decGlyph_encGlyph (Glyph.coordSep :: na)
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show true :: true :: encGlyph na = encGlyph (Glyph.wordSep :: na) from rfl, ← encGlyph_append]
      exact decGlyph_encGlyph (g ++ Glyph.wordSep :: na)
  exact hfin _ _ _

theorem h2 : OMA.R_mo_361935_R1.H2 := by
  intro f hf
  rcases hf with ⟨Mf⟩
  have hfC : ComputableInPolyTime (id : List Glyph → List Glyph) (id : List Glyph → List Glyph) f := ⟨Mf⟩
  have hfB : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun wB => encGlyph (f (decGlyph wB))) :=
    (computableInPolyTime_decGlyph.comp hfC).comp computableInPolyTime_encGlyph
  have hgB := wrapBool_poly f hfB
  have hfull := (computableInPolyTime_encGlyph.comp hgB).comp computableInPolyTime_decGlyph
  exact computableInPolyTime_iff.mp (hfull.of_eq (wrapBool_encGlyph f))

end MO361935H2

theorem OMA.solution : OMA.R_mo_361935_R1.H2 := MO361935H2.h2
