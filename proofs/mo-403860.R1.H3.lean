-- Credit: @longvvy
import OMAReductions.R_mo_403860_R1

/-!
# Closure of `Turing.TM2ComputableInPolyTime id id` under 1-bit tagged conditional composition

Given polynomial-time Turing machines computing `norm` and `step` on `List Bool`, we construct
a polynomial-time machine for

```
fun s =>
  match norm s with
  | false :: rest => rest
  | true :: rest => step rest
  | [] => []
```

by sequentially composing the machine for `norm` with a 1-bit dispatch machine built on top of
the machine for `step`. On input `[]`, the dispatch machine halts immediately with empty output;
on `false :: rest`, it copies `rest` to its dedicated output stack in two linear reversal passes;
on `true :: rest`, it transfers `rest` into `step`'s input stack, executes `step` in place, and
transfers the output back to the dispatch output stack in two reversal passes.

The TM2 helper combinators below (`cfg_ext`, `iterate_bind_*`, `exists_iterate_*`,
`outputsInTimeOfExists`, `pushBound`/`outputBoundPoly`/`length_output_le`, `sampleOpt`,
`liftStmt`/`iterate_liftStmt`, `transferStmt`/`exists_iterate_transferStmt`, and `comp`) are
adapted from Google DeepMind's formal-papers (PaperLib,
https://github.com/google-deepmind/formal-papers, commit e40841e338), licensed under the
Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0), as ported to
Lean 4.33.1 in `proofs/mo-156324.R1.H1.lean` (Credit: @jonradoff) and
`proofs/mo-361935.R1.H2.lean`.
-/

namespace MO403860H3

open Turing Computability StateTransition

private theorem monotone_eval_nat (p : Polynomial ℕ) : Monotone (fun n : ℕ ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    intro a b hab; simp only [Polynomial.eval_add]; exact Nat.add_le_add (hr hab) (hs hab)
  | monomial k c =>
    intro a b hab; simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

private lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

private lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterate_bind_some_step f s hstep, hev]⟩

private lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

private noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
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
    split_ifs with hk <;> [(cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm]
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [(cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

private def pushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushBound q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushBound q
  | .branch _ q₁ q₂ => max (pushBound q₁) (pushBound q₂)
  | .goto _ | .halt => 0

private theorem length_stepAux_stk_le {K : Type*} [DecidableEq K] {Γ : K → Type*}
    {Λ σ : Type*} (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux s v S).stk k).length ≤ (S k).length + pushBound s := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => simpa only [TM2.stepAux, pushBound] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushBound]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simpa only [Function.update_of_ne hk] using h
  | load a q ih => simpa only [TM2.stepAux, pushBound] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux]

private def stepPushBound (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ pushBound (tm.m l)

private theorem pushBound_le_stepPushBound (tm : FinTM2) (l : tm.Λ) :
    pushBound (tm.m l) ≤ stepPushBound tm := by
  let _ := tm.ΛFin
  exact Finset.le_sup (f := fun l' ↦ pushBound (tm.m l')) (Finset.mem_univ l)

private theorem length_step_stk_le (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c')
    (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + stepPushBound tm := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · rw [← Option.some.inj h]
    exact (length_stepAux_stk_le (tm.m l) v S k).trans
      (Nat.add_le_add_left (pushBound_le_stepPushBound tm l) _)

private theorem length_iterate_step_stk_le (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * stepPushBound tm := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, iterate_bind_none] at h; cases h
    · rw [iterate_bind_some_step tm.step t hstep] at h
      have h₁ := length_step_stk_le tm hstep k
      have h₂ := ih h
      rw [Nat.succ_mul]; omega

private lemma length_initList_stk_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  simp only [initList]; split_ifs with h <;> [(subst h; exact le_rfl); simp]

private theorem outputsInTime_length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm L (some L') m) :
    L'.length ≤ L.length + m * stepPushBound tm := by
  have hiter := length_iterate_step_stk_le tm h.steps h.evals_in_steps tm.k₁
  have hk₁ : ((haltList tm L' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₁) = L' := by simp [haltList]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add (length_initList_stk_le tm L tm.k₁)
    (Nat.mul_le_mul_right _ h.steps_le_m))

private noncomputable def outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (stepPushBound h.tm) * h.time

private theorem length_output_le {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ (outputBoundPoly h).eval (ea a).length := by
  have hout := outputsInTime_length_le (h.outputsFun a)
  simp only [List.length_map] at hout
  simp only [outputBoundPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  rw [mul_comm]; exact hout

private noncomputable def sampleOpt (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

private lemma sampleOpt_isSome {α : Type} (x : α) : (sampleOpt α).isSome := by
  classical simp [sampleOpt, show Nonempty α from ⟨x⟩]

private def liftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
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

private def liftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

private lemma stepAux_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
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

private lemma iterate_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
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

private def transferStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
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

private lemma exists_iterate_transferStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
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
    · by_cases hk2 : k = kDst <;> [(subst hk2; simp [hk1]); simp [hk1, hk2]]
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

private abbrev CompK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit

private abbrev CompΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

private abbrev compΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    CompK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr () => βΓ

private noncomputable def comp {α β γ αΓ βΓ γΓ : Type}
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
  let B₁ := outputBoundPoly h₁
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
      (fun s : σ' ↦ s.1) (fun (s : σ') v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none, none))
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
      hout₁.steps (c := init₁) (c' := halt₁)
      (by
        have h := hout₁.evals_in_steps
        change (flip bind (TM2.step h₁.tm.m))^[hout₁.steps] (some init₁) = some halt₁ at h
        exact h)⟩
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
      (fun s : σ' ↦ s.2.1) (fun (s : σ') v ↦ (s.1, v, s.2.2))
      (fun v ↦ (h₁.tm.initialState, v, none, none))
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
      hout₂.steps (c := init₂) (c' := halt₂)
      (by
        have h := hout₂.evals_in_steps
        change (flip bind (TM2.step h₂.tm.m))^[hout₂.steps] (some init₂) = some halt₂ at h
        exact h)⟩
  have hev_final : ∃ s ≤ pTime.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ B₁.eval (ea a).length := length_output_le h₁ a
    have ht2_le : h₂.time.eval mid.length ≤ (h₂.time.comp B₁).eval (ea a).length := by
      rw [Polynomial.eval_comp]; exact monotone_eval_nat h₂.time hmid_le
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

private def dispatch (step : List Bool → List Bool) : List Bool → List Bool
  | [] => []
  | false :: rest => rest
  | true :: rest => step rest

private abbrev DispK (K : Type) := K ⊕ Fin 3

private abbrev DispΛ (Λ : Type) := Λ ⊕ Fin 7

private abbrev dispΓ {K : Type} (Γ : K → Type) : DispK K → Type
  | .inl k => Γ k
  | .inr _ => Bool

private noncomputable def mkDispatch {step : List Bool → List Bool}
    (hstep : TM2ComputableInPolyTime id id step) :
    TM2ComputableInPolyTime id id (dispatch step) := by
  let _ := hstep.tm.kDecidableEq
  let _ := hstep.tm.kFin
  let _ := hstep.tm.ΛFin
  let _ := hstep.tm.σFin
  let _ := hstep.tm.Γk₀Fin
  let K' := DispK hstep.tm.K
  let Γ' := dispΓ hstep.tm.Γ
  let Λ' := DispΛ hstep.tm.Λ
  let σ' := hstep.tm.σ × Option Bool × Option (hstep.tm.Γ hstep.tm.k₀)
  let v₀ : σ' := (hstep.tm.initialState, none, none)
  let getBool : σ' → Option Bool := fun s ↦ s.2.1
  let setBool : Option Bool → σ' := fun o ↦ (hstep.tm.initialState, o, none)
  let getIn : σ' → Option (hstep.tm.Γ hstep.tm.k₀) := fun s ↦ s.2.2
  let setIn : Option (hstep.tm.Γ hstep.tm.k₀) → σ' := fun o ↦ (hstep.tm.initialState, none, o)
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl l =>
      liftStmt Sum.inl Sum.inl (some (.inr 5)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (hstep.tm.m l)
    | .inr 0 =>
      .pop (.inr 0) (fun _ o ↦ setBool o)
        (.branch (fun s ↦ (getBool s).isSome)
          (.branch (fun s ↦ (getBool s).getD false)
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 3))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
          (.load (fun _ ↦ v₀) .halt))
    | .inr 1 =>
      transferStmt (.inr 0) (.inr 1) id getBool setBool v₀ (.inr 1) (some (.inr 2)) (some false)
    | .inr 2 =>
      transferStmt (.inr 1) (.inr 2) id getBool setBool v₀ (.inr 2) none (some false)
    | .inr 3 =>
      transferStmt (.inr 0) (.inr 1) id getBool setBool v₀ (.inr 3) (some (.inr 4)) (some false)
    | .inr 4 =>
      transferStmt (.inr 1) (.inl hstep.tm.k₀) hstep.inputAlphabet.symm getIn setIn v₀
        (.inr 4) (some (.inl hstep.tm.main)) (sampleOpt (hstep.tm.Γ hstep.tm.k₀))
    | .inr 5 =>
      transferStmt (.inl hstep.tm.k₁) (.inr 1) hstep.outputAlphabet getBool setBool v₀
        (.inr 5) (some (.inr 6)) (some false)
    | .inr 6 =>
      transferStmt (.inr 1) (.inr 2) id getBool setBool v₀ (.inr 6) none (some false)
  let B := outputBoundPoly hstep
  let pTime : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 6 + hstep.time + Polynomial.C 2 * B
  let instΓk₀ : Fintype (Γ' (.inr 0)) := inferInstanceAs (Fintype Bool)
  refine
    { tm := { K := K', k₀ := .inr 0, k₁ := .inr 2, Γ := Γ',
              Λ := Λ', main := .inr 0, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := prog }
      inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Bool, time := pTime
      outputsFun := fun s ↦ ?_ }
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let c₀ : TM2.Cfg Γ' Λ' σ' :=
    ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) s⟩
  let c₁ : TM2.Cfg Γ' Λ' σ' :=
    ⟨none, v₀, Function.update emptyStk (.inr 2) (dispatch step s)⟩
  have hev : ∃ t ≤ pTime.eval s.length,
      (flip bind (TM2.step prog))^[t] (some c₀) = some c₁ := by
    cases s with
    | nil =>
      refine ⟨1, ?_, ?_⟩
      · simp only [pTime, List.length_nil, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]; omega
      · change some (TM2.stepAux (prog (.inr 0)) v₀ _) = some c₁
        refine congrArg some (cfg_ext rfl rfl fun j ↦ ?_)
        rcases j with (k | i)
        · rfl
        · fin_cases i <;> rfl
    | cons b rest =>
      cases b with
      | false =>
        have hpop : TM2.step prog c₀ =
            some ⟨some (.inr 1), v₀,
              Function.update (Function.update emptyStk (.inr 0) rest) (.inr 1) []⟩ := by
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          refine congrArg some (cfg_ext rfl rfl fun j ↦ ?_)
          rcases j with (k | i)
          · rfl
          · fin_cases i <;> rfl
        have hrev₁ := exists_iterate_transferStmt prog (.inr 0) (.inr 1) (by simp) id
          getBool setBool v₀ (fun _ ↦ rfl) rfl (.inr 1) (some (.inr 2)) (some false)
          (fun _ ↦ rfl) rfl emptyStk rest []
        have hstk₁ :
            Function.update (Function.update emptyStk (.inr 0) []) (.inr 1)
              (rest.reverse.map id ++ []) =
            Function.update (Function.update emptyStk (.inr 1) rest.reverse) (.inr 2) [] := by
          funext j; rcases j with (k | i)
          · rfl
          · fin_cases i <;> simp [emptyStk]
        rw [hstk₁] at hrev₁
        have hrev₂ := exists_iterate_transferStmt prog (.inr 1) (.inr 2) (by simp) id
          getBool setBool v₀ (fun _ ↦ rfl) rfl (.inr 2) none (some false)
          (fun _ ↦ rfl) rfl emptyStk rest.reverse []
        have hstk₂ :
            (⟨none, v₀,
              Function.update (Function.update emptyStk (.inr 1) []) (.inr 2)
                (rest.reverse.reverse.map id ++ [])⟩ : TM2.Cfg Γ' Λ' σ') = c₁ := by
          refine cfg_ext rfl rfl fun j ↦ ?_
          rcases j with (k | i)
          · rfl
          · fin_cases i <;> simp [c₁, emptyStk, dispatch]
        rw [hstk₂] at hrev₂
        rcases exists_iterate_step hpop (exists_iterate_trans hrev₁ hrev₂) with ⟨t, ht, hev'⟩
        refine ⟨t, ht.trans ?_, hev'⟩
        simp only [pTime, List.length_cons, List.length_reverse, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      | true =>
        let inS := rest.map hstep.inputAlphabet.invFun
        let outS := (step rest).map hstep.outputAlphabet.invFun
        let mkStkS : (∀ k, List (hstep.tm.Γ k)) → ∀ k', List (Γ' k') :=
          fun S ↦ fun | .inl k => S k | .inr _ => []
        let initS : TM2.Cfg hstep.tm.Γ hstep.tm.Λ hstep.tm.σ := initList hstep.tm inS
        let haltS : TM2.Cfg hstep.tm.Γ hstep.tm.Λ hstep.tm.σ := haltList hstep.tm outS
        have hpop : TM2.step prog c₀ =
            some ⟨some (.inr 3), v₀,
              Function.update (Function.update emptyStk (.inr 0) rest) (.inr 1) []⟩ := by
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          refine congrArg some (cfg_ext rfl rfl fun j ↦ ?_)
          rcases j with (k | i)
          · rfl
          · fin_cases i <;> rfl
        have hrevIn₁ := exists_iterate_transferStmt prog (.inr 0) (.inr 1) (by simp) id
          getBool setBool v₀ (fun _ ↦ rfl) rfl (.inr 3) (some (.inr 4)) (some false)
          (fun _ ↦ rfl) rfl emptyStk rest []
        have hstkIn₁ :
            Function.update (Function.update emptyStk (.inr 0) []) (.inr 1)
              (rest.reverse.map id ++ []) =
            Function.update (Function.update emptyStk (.inr 1) rest.reverse)
              (.inl hstep.tm.k₀) [] := by
          funext j; rcases j with (k | i)
          · by_cases hk : k = hstep.tm.k₀
            · subst hk; simp [emptyStk]
            · rw [Function.update_of_ne (fun h : Sum.inl k = Sum.inl hstep.tm.k₀ ↦
                hk (Sum.inl.inj h))]; rfl
          · fin_cases i <;> simp [emptyStk]
        rw [hstkIn₁] at hrevIn₁
        have hrevIn₂ := exists_iterate_transferStmt prog (.inr 1) (.inl hstep.tm.k₀)
          (fun h ↦ nomatch h) hstep.inputAlphabet.symm getIn setIn v₀
          (fun _ ↦ rfl) rfl (.inr 4) (some (.inl hstep.tm.main))
          (sampleOpt (hstep.tm.Γ hstep.tm.k₀)) sampleOpt_isSome rfl emptyStk rest.reverse []
        have hstkIn₂ :
            (⟨some (.inl hstep.tm.main), v₀,
              Function.update (Function.update emptyStk (.inr 1) []) (.inl hstep.tm.k₀)
                (rest.reverse.reverse.map hstep.inputAlphabet.symm ++ [])⟩ : TM2.Cfg Γ' Λ' σ') =
            liftCfg Sum.inl Sum.inl (some (.inr 5))
              (fun v ↦ (v, none, none)) mkStkS initS := by
          refine cfg_ext rfl rfl fun j ↦ ?_
          rcases j with (k | i)
          · dsimp only [liftCfg, mkStkS, initS, initList, emptyStk]
            by_cases hk : k = hstep.tm.k₀
            · subst hk; simp [inS]
            · rw [Function.update_of_ne (fun h : Sum.inl k = Sum.inl hstep.tm.k₀ ↦
                hk (Sum.inl.inj h))]
              simp [hk]
          · fin_cases i <;> rfl
        rw [hstkIn₂] at hrevIn₂
        have houtS := hstep.outputsFun rest
        have hrunS : ∃ t ≤ hstep.time.eval rest.length,
            (flip bind (TM2.step prog))^[t]
              (some (liftCfg Sum.inl Sum.inl (some (.inr 5))
                (fun v ↦ (v, none, none)) mkStkS initS)) =
              some (liftCfg Sum.inl Sum.inl (some (.inr 5))
                (fun v ↦ (v, none, none)) mkStkS haltS) :=
          ⟨houtS.steps, houtS.steps_le_m, iterate_liftStmt Sum.inl Sum.inl (some (.inr 5))
            (fun s : σ' ↦ s.1) (fun (s : σ') v ↦ (v, s.2)) (fun v ↦ (v, none, none))
            (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStkS (fun _ _ ↦ rfl)
            (fun S k u ↦ by
              funext j; rcases j with (k' | i)
              · by_cases hk : k' = k
                · subst hk; simp [mkStkS]
                · rw [Function.update_of_ne (a := Sum.inl k') (a' := Sum.inl k)
                    (fun h ↦ hk (Sum.inl.inj h))]
                  simp [mkStkS, hk]
              · rfl)
            (hstep.tm.m : hstep.tm.Λ → TM2.Stmt (fun k ↦ Γ' (.inl k)) hstep.tm.Λ hstep.tm.σ)
            prog (fun _ ↦ rfl) houtS.steps (c := initS) (c' := haltS)
            (by
              have h := houtS.evals_in_steps
              change (flip bind (TM2.step hstep.tm.m))^[houtS.steps] (some initS) = some haltS at h
              exact h)⟩
        have hcfgS_end :
            liftCfg (Λ' := Λ') Sum.inl Sum.inl (some (.inr 5))
              (fun v ↦ (v, none, none)) mkStkS haltS =
            ⟨some (.inr 5), v₀,
              Function.update (Function.update emptyStk (.inl hstep.tm.k₁) outS) (.inr 1) []⟩ := by
          refine cfg_ext rfl rfl fun j ↦ ?_
          rcases j with (k | i)
          · dsimp only [liftCfg, mkStkS, haltS, haltList, emptyStk]
            by_cases hk : k = hstep.tm.k₁
            · subst hk; simp
            · simp [hk]
          · fin_cases i <;> rfl
        have hrunS' : ∃ t ≤ hstep.time.eval rest.length,
            (flip bind (TM2.step prog))^[t]
              (some (liftCfg Sum.inl Sum.inl (some (.inr 5))
                (fun v ↦ (v, none, none)) mkStkS initS)) =
              some ⟨some (.inr 5), v₀,
                Function.update (Function.update emptyStk (.inl hstep.tm.k₁) outS) (.inr 1) []⟩ :=
          hrunS.elim fun t ⟨ht, hev⟩ ↦ ⟨t, ht, hev.trans (congrArg some hcfgS_end)⟩
        have hrevOut₁ := exists_iterate_transferStmt prog (.inl hstep.tm.k₁) (.inr 1)
          (fun h ↦ nomatch h) hstep.outputAlphabet getBool setBool v₀
          (fun _ ↦ rfl) rfl (.inr 5) (some (.inr 6)) (some false)
          (fun _ ↦ rfl) rfl emptyStk outS []
        have houtS_map : outS.reverse.map hstep.outputAlphabet ++ [] = (step rest).reverse := by
          simp [outS, ← List.map_reverse]
        rw [houtS_map] at hrevOut₁
        have hstkOut₁ :
            Function.update (Function.update emptyStk (.inl hstep.tm.k₁) []) (.inr 1)
              (step rest).reverse =
            Function.update (Function.update emptyStk (.inr 1) (step rest).reverse) (.inr 2) [] := by
          funext j; rcases j with (k | i)
          · by_cases hk : k = hstep.tm.k₁
            · subst hk; simp [emptyStk]
            · simp [hk]
          · fin_cases i <;> simp [emptyStk]
        rw [hstkOut₁] at hrevOut₁
        have hrevOut₂ := exists_iterate_transferStmt prog (.inr 1) (.inr 2) (by simp) id
          getBool setBool v₀ (fun _ ↦ rfl) rfl (.inr 6) none (some false)
          (fun _ ↦ rfl) rfl emptyStk (step rest).reverse []
        have hstkOut₂ :
            (⟨none, v₀,
              Function.update (Function.update emptyStk (.inr 1) []) (.inr 2)
                ((step rest).reverse.reverse.map id ++ [])⟩ : TM2.Cfg Γ' Λ' σ') = c₁ := by
          refine cfg_ext rfl rfl fun j ↦ ?_
          rcases j with (k | i)
          · rfl
          · fin_cases i <;> simp [c₁, emptyStk, dispatch]
        rw [hstkOut₂] at hrevOut₂
        have hchain := exists_iterate_step hpop
          (exists_iterate_trans
            (exists_iterate_trans
              (exists_iterate_trans (exists_iterate_trans hrevIn₁ hrevIn₂) hrunS')
              hrevOut₁)
            hrevOut₂)
        rcases hchain with ⟨t, ht, hev'⟩
        have hlen_out : outS.length = (step rest).length := by simp [outS]
        have hstep_le : (step rest).length ≤ B.eval rest.length := length_output_le hstep rest
        have hB_mono : B.eval rest.length ≤ B.eval (rest.length + 1) :=
          monotone_eval_nat B (Nat.le_succ _)
        have ht_mono : hstep.time.eval rest.length ≤ hstep.time.eval (rest.length + 1) :=
          monotone_eval_nat hstep.time (Nat.le_succ _)
        refine ⟨t, ht.trans ?_, hev'⟩
        simp only [pTime, List.length_cons, List.length_reverse, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hlen_out]
        omega
  exact @outputsInTimeOfExists K' _ _ (.inr 0) (.inr 2) Γ' instΓk₀ Λ' _ (.inr 0) σ' _ v₀ prog
    (s.map (Equiv.refl Bool).invFun) ((dispatch step s).map (Equiv.refl Bool).invFun)
    (pTime.eval s.length) c₀ c₁
    ⟨rfl, rfl, by simp [c₀], fun j hj ↦ by simp [c₀, emptyStk, hj]⟩
    ⟨rfl, rfl, by simp [c₁, dispatch], fun j hj ↦ by simp [c₁, emptyStk, hj]⟩
    (by simpa only [Equiv.refl_symm, Equiv.refl_apply, List.map_id] using hev)

theorem solve : OMA.R_mo_403860_R1.H3 := by
  rintro norm step ⟨hnorm⟩ ⟨hstep⟩
  have heq : dispatch step ∘ norm =
      fun s : List Bool ↦
        match norm s with
        | false :: rest => rest
        | true :: rest => step rest
        | [] => [] := by
    funext s
    change dispatch step (norm s) = _
    cases norm s with
    | nil => rfl
    | cons b rest => cases b <;> rfl
  exact ⟨heq ▸ comp hnorm (mkDispatch hstep)⟩

end MO403860H3

theorem OMA.solution : OMA.R_mo_403860_R1.H3 := MO403860H3.solve
