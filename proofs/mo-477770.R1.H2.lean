-- Credit: @longvvy
import OMAReductions.R_mo_477770_R1

section MO477770H2

open Turing Computability StateTransition OMA.S_mo_477770

/-! ### Part 1: Binary Arithmetic (`encodeRank` and LSB-first `addBits`) -/

private def decodeBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeBits bs

private def NoTrail : List Bool → Prop
  | [] => True
  | [b] => b = true
  | _ :: b :: l => NoTrail (b :: l)

private def addBits : List Bool → List Bool → Bool → List Bool
  | [], [], false => []
  | [], [], true => [true]
  | a :: as, [], c => (xor a c) :: addBits as [] (a && c)
  | [], b :: bs, c => (xor b c) :: addBits [] bs (b && c)
  | a :: as, b :: bs, c =>
      (xor (xor a b) c) :: addBits as bs ((a && b) || (a && c) || (b && c))

private lemma decodeBits_eq_zero_of_noTrail : ∀ {l : List Bool}, NoTrail l → decodeBits l = 0 → l = []
  | [], _, _ => rfl
  | [b], hnt, h => by
    have hb : b = true := hnt
    subst hb; simp [decodeBits] at h
  | a :: b :: l, hnt, h => by
    have h2 : decodeBits (b :: l) = 0 := by
      rw [decodeBits] at h
      cases a
      · simp at h; omega
      · simp at h
    have := decodeBits_eq_zero_of_noTrail (l := b :: l) hnt h2
    simp at this

private lemma decodeBits_injective_of_noTrail :
    ∀ {u v : List Bool}, NoTrail u → NoTrail v → decodeBits u = decodeBits v → u = v
  | [], [], _, _, _ => rfl
  | [], v, _, hv, h => (decodeBits_eq_zero_of_noTrail hv h.symm).symm
  | u, [], hu, _, h => decodeBits_eq_zero_of_noTrail hu h
  | a :: as, b :: bs, hu, hv, h => by
    simp only [decodeBits] at h
    have hab : a = b := by cases a <;> cases b <;> simp_all <;> omega
    have htl : decodeBits as = decodeBits bs := by subst hab; cases a <;> simp_all
    have hu' : NoTrail as := by cases as with | nil => trivial | cons _ _ => exact hu
    have hv' : NoTrail bs := by cases bs with | nil => trivial | cons _ _ => exact hv
    rw [hab, decodeBits_injective_of_noTrail hu' hv' htl]

private lemma encodeRank_zero : encodeRank 0 = [] := by
  simp [encodeRank]

private lemma encodeRank_one : encodeRank 1 = [true] := by
  simp [encodeRank]

private lemma encodeRank_eq_cons {k : ℕ} (hk : 0 < k) :
    encodeRank k = (k % 2 == 1) :: encodeRank (k / 2) := by
  unfold encodeRank
  rw [Nat.digits_def' (by omega) hk, List.map_cons]

private lemma decodeBits_encodeRank (k : ℕ) : decodeBits (encodeRank k) = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [encodeRank_zero, decodeBits]
    · rw [encodeRank_eq_cons hk, decodeBits, ih (k / 2) (Nat.div_lt_self hk (by omega))]
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

private lemma noTrail_encodeRank (k : ℕ) : NoTrail (encodeRank k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [encodeRank_zero, NoTrail]
    · rw [encodeRank_eq_cons hk]
      rcases Nat.eq_zero_or_pos (k / 2) with h0 | hpos
      · have hk1 : k = 1 := by omega
        subst hk1; simp [encodeRank_zero, NoTrail]
      · rw [encodeRank_eq_cons hpos]
        change NoTrail (((k / 2) % 2 == 1) :: encodeRank (k / 2 / 2))
        rw [← encodeRank_eq_cons hpos]
        exact ih (k / 2) (Nat.div_lt_self hk (by omega))

private lemma decodeBits_addBits :
    ∀ (u v : List Bool) (c : Bool),
      decodeBits (addBits u v c) = decodeBits u + decodeBits v + (if c then 1 else 0)
  | [], [], false => by simp [addBits, decodeBits]
  | [], [], true => by simp [addBits, decodeBits]
  | a :: as, [], c => by
    simp only [addBits, decodeBits, decodeBits_addBits as [] (a && c)]
    cases a <;> cases c <;> simp <;> omega
  | [], b :: bs, c => by
    simp only [addBits, decodeBits, decodeBits_addBits [] bs (b && c)]
    cases b <;> cases c <;> simp <;> omega
  | a :: as, b :: bs, c => by
    simp only [addBits, decodeBits, decodeBits_addBits as bs ((a && b) || (a && c) || (b && c))]
    cases a <;> cases b <;> cases c <;> simp <;> omega

private lemma addBits_ne_nil_of_carry :
    ∀ (u v : List Bool), addBits u v true ≠ []
  | [], [] => by simp [addBits]
  | _ :: _, [] => by simp [addBits]
  | [], _ :: _ => by simp [addBits]
  | _ :: _, _ :: _ => by simp [addBits]

private lemma noTrail_cons_of_ne_nil {a : Bool} {l : List Bool} (hl : l ≠ []) (h : NoTrail l) :
    NoTrail (a :: l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b tl => exact h

private lemma noTrail_addBits :
    ∀ (u v : List Bool) (c : Bool), NoTrail u → NoTrail v → NoTrail (addBits u v c)
  | [], [], false, _, _ => by simp [addBits, NoTrail]
  | [], [], true, _, _ => by simp [addBits, NoTrail]
  | [a], [], c, hu, _ => by
    have ha : a = true := hu
    subst ha
    cases c <;> simp [addBits, NoTrail]
  | a :: a2 :: as, [], c, hu, _ => by
    have hih := noTrail_addBits (a2 :: as) [] (a && c) hu trivial
    have hne : addBits (a2 :: as) [] (a && c) ≠ [] := by simp [addBits]
    rw [addBits]
    exact noTrail_cons_of_ne_nil hne hih
  | [], [b], c, _, hv => by
    have hb : b = true := hv
    subst hb
    cases c <;> simp [addBits, NoTrail]
  | [], b :: b2 :: bs, c, _, hv => by
    have hih := noTrail_addBits [] (b2 :: bs) (b && c) trivial hv
    have hne : addBits [] (b2 :: bs) (b && c) ≠ [] := by simp [addBits]
    rw [addBits]
    exact noTrail_cons_of_ne_nil hne hih
  | [a], [b], c, hu, hv => by
    have ha : a = true := hu
    have hb : b = true := hv
    subst ha; subst hb
    cases c <;> simp [addBits, NoTrail]
  | [a], b :: b2 :: bs, c, _, hv => by
    have hih := noTrail_addBits [] (b2 :: bs) ((a && b) || (a && c) || (b && c)) trivial hv
    have hne : addBits [] (b2 :: bs) ((a && b) || (a && c) || (b && c)) ≠ [] := by simp [addBits]
    rw [addBits]
    exact noTrail_cons_of_ne_nil hne hih
  | a :: a2 :: as, [b], c, hu, _ => by
    have hih := noTrail_addBits (a2 :: as) [] ((a && b) || (a && c) || (b && c)) hu trivial
    have hne : addBits (a2 :: as) [] ((a && b) || (a && c) || (b && c)) ≠ [] := by simp [addBits]
    rw [addBits]
    exact noTrail_cons_of_ne_nil hne hih
  | a :: a2 :: as, b :: b2 :: bs, c, hu, hv => by
    have hih := noTrail_addBits (a2 :: as) (b2 :: bs) ((a && b) || (a && c) || (b && c)) hu hv
    have hne : addBits (a2 :: as) (b2 :: bs) ((a && b) || (a && c) || (b && c)) ≠ [] := by simp [addBits]
    rw [addBits]
    exact noTrail_cons_of_ne_nil hne hih

private lemma addBits_encodeRank (a b : ℕ) :
    addBits (encodeRank a) (encodeRank b) false = encodeRank (a + b) := by
  apply decodeBits_injective_of_noTrail
  · exact noTrail_addBits _ _ false (noTrail_encodeRank a) (noTrail_encodeRank b)
  · exact noTrail_encodeRank (a + b)
  · rw [decodeBits_addBits, decodeBits_encodeRank, decodeBits_encodeRank, decodeBits_encodeRank]
    simp

private lemma addBits_length_le :
    ∀ (u v : List Bool) (c : Bool), (addBits u v c).length ≤ max u.length v.length + 1
  | [], [], false => by simp [addBits]
  | [], [], true => by simp [addBits]
  | a :: as, [], c => by
    have := addBits_length_le as [] (a && c)
    simp only [addBits, List.length_cons, List.length_nil] at this ⊢
    omega
  | [], b :: bs, c => by
    have := addBits_length_le [] bs (b && c)
    simp only [addBits, List.length_cons, List.length_nil] at this ⊢
    omega
  | a :: as, b :: bs, c => by
    have := addBits_length_le as bs ((a && b) || (a && c) || (b && c))
    simp only [addBits, List.length_cons] at this ⊢
    omega

/-! ### Part 2: General `TM2` Push-Count Bound and `EvalsToInTime` Helpers -/

private def stmtPushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushBound q
  | .peek _ _ q => stmtPushBound q
  | .pop _ _ q => stmtPushBound q
  | .load _ q => stmtPushBound q
  | .branch _ q₁ q₂ => max (stmtPushBound q₁) (stmtPushBound q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k₀ : K) :
    ((TM2.stepAux q v S).stk k₀).length ≤ (S k₀).length + stmtPushBound q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h1 := ih v (Function.update S k (f v :: S k))
    by_cases hk : k₀ = k
    · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
    · simp only [Function.update_of_ne hk] at h1; omega
  | peek k f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    have h1 := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : k₀ = k
    · subst hk
      simp only [Function.update_self, List.length_tail] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1; exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushBound]
    exact ih (a v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushBound]
    cases f v
    · simp only [Bool.cond_false]; exact (ih₂ v S).trans (by omega)
    · simp only [Bool.cond_true]; exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux, stmtPushBound]
  | halt => simp [TM2.stepAux, stmtPushBound]

private def finTM2PushBound (M : FinTM2) : ℕ :=
  letI : Fintype M.Λ := M.ΛFin
  Finset.univ.sup fun l => stmtPushBound (M.m l)

private lemma iter_bind_none {C : Type*} (step : C → Option C) :
    ∀ t : ℕ, (flip bind step)^[t] none = none
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply]
    simpa [flip] using iter_bind_none step t

private lemma finTM2_steps_stk_length_le (M : FinTM2) (k₀ : M.K) :
    ∀ (s : ℕ) (c₁ c₂ : M.Cfg),
      (flip bind M.step)^[s] (some c₁) = some c₂ →
      (c₂.stk k₀).length ≤ (c₁.stk k₀).length + finTM2PushBound M * s
  | 0, c₁, c₂, h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; simp
  | s + 1, c₁, c₂, h => by
    rw [Function.iterate_succ_apply] at h
    rcases c₁ with ⟨l₁, v₁, S₁⟩
    cases l₁ with
    | none =>
      have h0 : flip bind M.step (some ⟨none, v₁, S₁⟩) = none := rfl
      rw [h0, iter_bind_none] at h; cases h
    | some l =>
      have h0 : flip bind M.step (some ⟨some l, v₁, S₁⟩) = some (TM2.stepAux (M.m l) v₁ S₁) := rfl
      rw [h0] at h
      have hih := finTM2_steps_stk_length_le M k₀ s (TM2.stepAux (M.m l) v₁ S₁) c₂ h
      have h1 := stepAux_stk_length_le (M.m l) v₁ S₁ k₀
      have hle : stmtPushBound (M.m l) ≤ finTM2PushBound M := by
        let _ : Fintype M.Λ := M.ΛFin
        exact Finset.le_sup (f := fun l => stmtPushBound (M.m l)) (Finset.mem_univ l)
      calc (c₂.stk k₀).length
          ≤ ((TM2.stepAux (M.m l) v₁ S₁).stk k₀).length + finTM2PushBound M * s := hih
        _ ≤ (S₁ k₀).length + stmtPushBound (M.m l) + finTM2PushBound M * s := by omega
        _ ≤ (S₁ k₀).length + finTM2PushBound M * (s + 1) := by
            rw [Nat.mul_succ]; omega

private def evals_mono {C : Type*} {step : C → Option C} {a : C} {b : Option C} {m₁ m₂ : ℕ}
    (h : EvalsToInTime step a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime step a b m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def evals_step {C : Type*} {step : C → Option C} {a b : C} {c : Option C} {n : ℕ}
    (h1 : step a = some b) (h2 : EvalsToInTime step b c n) :
    EvalsToInTime step a c (n + 1) :=
  EvalsToInTime.trans step 1 n a b c ⟨⟨1, by simpa [flip] using h1⟩, le_rfl⟩ h2

private def evals_step1 {C : Type*} {step : C → Option C} {a b : C}
    (h1 : step a = some b) : EvalsToInTime step a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h1⟩, le_rfl⟩

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-! ### Part 3: The Composite `FinTM2` Machine -/

private inductive AuxK : Type
  | input
  | output
  | revPref
  | tmpPref
  | tmpSuf
  | tmpAcc
  deriving DecidableEq

private def auxKEquiv : AuxK ≃ Fin 6 where
  toFun
    | .input => 0
    | .output => 1
    | .revPref => 2
    | .tmpPref => 3
    | .tmpSuf => 4
    | .tmpAcc => 5
  invFun i := match i.1 with
    | 0 => .input
    | 1 => .output
    | 2 => .revPref
    | 3 => .tmpPref
    | 4 => .tmpSuf
    | _ => .tmpAcc
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype AuxK := Fintype.ofEquiv (Fin 6) auxKEquiv.symm

private inductive AuxL : Type
  | init
  | mainLoop
  | copyPref
  | restorePref
  | countSuf
  | restoreSuf
  | addLoop (c : Bool)
  | addRev
  | clearRev
  deriving DecidableEq

private def auxLEquiv : AuxL ≃ Fin 10 where
  toFun
    | .init => 0
    | .mainLoop => 1
    | .copyPref => 2
    | .restorePref => 3
    | .countSuf => 4
    | .restoreSuf => 5
    | .addLoop false => 6
    | .addLoop true => 7
    | .addRev => 8
    | .clearRev => 9
  invFun i := match i.1 with
    | 0 => .init
    | 1 => .mainLoop
    | 2 => .copyPref
    | 3 => .restorePref
    | 4 => .countSuf
    | 5 => .restoreSuf
    | 6 => .addLoop false
    | 7 => .addLoop true
    | 8 => .addRev
    | _ => .clearRev
  left_inv x := by
    cases x with
    | addLoop c => cases c <;> rfl
    | _ => rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype AuxL := Fintype.ofEquiv (Fin 10) auxLEquiv.symm

section BuildMachine

variable (M : FinTM2) (eIn : M.Γ M.k₀ ≃ Bool) (eOut : M.Γ M.k₁ ≃ Bool)

private abbrev CompK (M : FinTM2) := M.K ⊕ AuxK
private abbrev CompΛ (M : FinTM2) := M.Λ ⊕ AuxL
private abbrev Compσ (M : FinTM2) := M.σ × Option Bool × Option Bool

private abbrev CompΓ (M : FinTM2) : CompK M → Type
  | Sum.inl k => M.Γ k
  | Sum.inr _ => Bool

private def liftStmt : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (CompΓ M) (CompΛ M) (Compσ M)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftStmt q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (AuxL.addLoop false))

private def resetVar (v : Compσ M) : Compσ M := (v.1, none, none)

private def auxProg : AuxL → TM2.Stmt (CompΓ M) (CompΛ M) (Compσ M)
  | .init =>
      .push (Sum.inr AuxK.output) (fun _ => true) <|
      .goto (fun _ => Sum.inr AuxL.mainLoop)
  | .mainLoop =>
      .pop (Sum.inr AuxK.input) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.branch (fun v => v.2.1 == some true)
          (.load (resetVar M) <|
            .push (Sum.inl M.k₀) (fun _ => eIn.symm false) <|
            .goto (fun _ => Sum.inr AuxL.copyPref))
          (.load (resetVar M) <|
            .push (Sum.inr AuxK.revPref) (fun _ => false) <|
            .goto (fun _ => Sum.inr AuxL.mainLoop)))
        (.load (resetVar M) <|
          .goto (fun _ => Sum.inr AuxL.clearRev))
  | .copyPref =>
      .pop (Sum.inr AuxK.revPref) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inl M.k₀) (fun v => eIn.symm (v.2.1.getD false)) <|
          .push (Sum.inr AuxK.tmpPref) (fun v => v.2.1.getD false) <|
          .load (resetVar M) <|
          .goto (fun _ => Sum.inr AuxL.copyPref))
        (.load (resetVar M) <|
          .push (Sum.inl M.k₀) (fun _ => eIn.symm false) <|
          .push (Sum.inl M.k₀) (fun _ => eIn.symm true) <|
          .goto (fun _ => Sum.inr AuxL.restorePref))
  | .restorePref =>
      .pop (Sum.inr AuxK.tmpPref) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inr AuxK.revPref) (fun v => v.2.1.getD false) <|
          .push (Sum.inl M.k₀) (fun _ => eIn.symm true) <|
          .load (resetVar M) <|
          .goto (fun _ => Sum.inr AuxL.restorePref))
        (.load (resetVar M) <|
          .goto (fun _ => Sum.inr AuxL.countSuf))
  | .countSuf =>
      .pop (Sum.inr AuxK.input) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inr AuxK.tmpSuf) (fun v => v.2.1.getD false) <|
          .push (Sum.inl M.k₀) (fun _ => eIn.symm true) <|
          .load (resetVar M) <|
          .goto (fun _ => Sum.inr AuxL.countSuf))
        (.load (resetVar M) <|
          .goto (fun _ => Sum.inr AuxL.restoreSuf))
  | .restoreSuf =>
      .pop (Sum.inr AuxK.tmpSuf) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inr AuxK.input) (fun v => v.2.1.getD false) <|
          .load (resetVar M) <|
          .goto (fun _ => Sum.inr AuxL.restoreSuf))
        (.load (resetVar M) <|
          .push (Sum.inr AuxK.revPref) (fun _ => true) <|
          .goto (fun _ => Sum.inl M.main))
  | .addLoop c =>
      .pop (Sum.inr AuxK.output) (fun v o => (v.1, o, none)) <|
      .pop (Sum.inl M.k₁) (fun v o => (v.1, v.2.1, o.map eOut)) <|
      .branch (fun v => v.2.1.isNone && v.2.2.isNone)
        (if c then
          .push (Sum.inr AuxK.tmpAcc) (fun _ => true) <|
          .load (resetVar M) <|
          .goto (fun _ => Sum.inr AuxL.addRev)
        else
          .load (resetVar M) <|
          .goto (fun _ => Sum.inr AuxL.addRev))
        (.push (Sum.inr AuxK.tmpAcc) (fun v => xor (xor (v.2.1.getD false) (v.2.2.getD false)) c) <|
          .branch (fun v =>
            let a := v.2.1.getD false
            let b := v.2.2.getD false
            (a && b) || (a && c) || (b && c))
            (.load (resetVar M) <| .goto (fun _ => Sum.inr (AuxL.addLoop true)))
            (.load (resetVar M) <| .goto (fun _ => Sum.inr (AuxL.addLoop false))))
  | .addRev =>
      .pop (Sum.inr AuxK.tmpAcc) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.push (Sum.inr AuxK.output) (fun v => v.2.1.getD false) <|
          .load (resetVar M) <|
          .goto (fun _ => Sum.inr AuxL.addRev))
        (.load (resetVar M) <|
          .goto (fun _ => Sum.inr AuxL.mainLoop))
  | .clearRev =>
      .pop (Sum.inr AuxK.revPref) (fun v o => (v.1, o, none)) <|
      .branch (fun v => v.2.1.isSome)
        (.load (resetVar M) <| .goto (fun _ => Sum.inr AuxL.clearRev))
        (.load (resetVar M) <| .halt)

private abbrev compTM : FinTM2 where
  K := CompK M
  kDecidableEq := inferInstance
  kFin := letI := M.kFin; inferInstance
  k₀ := Sum.inr AuxK.input
  k₁ := Sum.inr AuxK.output
  Γ := CompΓ M
  Λ := CompΛ M
  main := Sum.inr AuxL.init
  ΛFin := letI := M.ΛFin; inferInstance
  σ := Compσ M
  initialState := (M.initialState, none, none)
  σFin := letI := M.σFin; inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun
    | Sum.inl l => liftStmt M (M.m l)
    | Sum.inr a => auxProg M eIn eOut a

/-! ### Part 4: Stack Combinators and Simulation of `M` -/

private def combineStk (S_M : ∀ k, List (M.Γ k)) (S_A : AuxK → List Bool) :
    ∀ k : CompK M, List (CompΓ M k)
  | Sum.inl k => S_M k
  | Sum.inr a => S_A a

private def mkAuxStk (inp out revP tmpP tmpS tmpA : List Bool) : AuxK → List Bool
  | .input => inp
  | .output => out
  | .revPref => revP
  | .tmpPref => tmpP
  | .tmpSuf => tmpS
  | .tmpAcc => tmpA

private def emptyMStk : ∀ k : M.K, List (M.Γ k) := fun _ => []

private def singleMStk (k₀ : M.K) (l : List (M.Γ k₀)) : ∀ k : M.K, List (M.Γ k) :=
  fun k => if h : k = k₀ then h ▸ l else []

@[local simp]
private lemma singleMStk_self (k₀ : M.K) (l : List (M.Γ k₀)) :
    singleMStk M k₀ l k₀ = l := by
  simp [singleMStk]

@[local simp]
private lemma update_combine_inl (S_M : ∀ k, List (M.Γ k)) (S_A : AuxK → List Bool)
    (k : M.K) (l : List (M.Γ k)) :
    Function.update (combineStk M S_M S_A) (Sum.inl k) l =
      combineStk M (Function.update S_M k l) S_A := by
  funext x
  cases x with
  | inl k' =>
    by_cases h : k' = k
    · subst h; simp [combineStk]
    · simp [combineStk, Function.update_of_ne h, Function.update_of_ne (Sum.inl_injective.ne h)]
  | inr a =>
    simp [combineStk, Function.update_of_ne]

@[local simp]
private lemma update_combine_inr (S_M : ∀ k, List (M.Γ k)) (S_A : AuxK → List Bool)
    (a : AuxK) (l : List Bool) :
    Function.update (combineStk M S_M S_A) (Sum.inr a) l =
      combineStk M S_M (Function.update S_A a l) := by
  funext x
  cases x with
  | inl k => simp [combineStk, Function.update_of_ne]
  | inr a' =>
    by_cases h : a' = a
    · subst h; simp [combineStk]
    · simp [combineStk, Function.update_of_ne h, Function.update_of_ne (Sum.inr_injective.ne h)]

@[local simp]
private lemma update_singleMStk_self (k₀ : M.K) (l₁ l₂ : List (M.Γ k₀)) :
    Function.update (singleMStk M k₀ l₁) k₀ l₂ = singleMStk M k₀ l₂ := by
  funext k
  by_cases h : k = k₀
  · subst h; simp [singleMStk]
  · simp [singleMStk, h]

private lemma singleMStk_nil (k₀ : M.K) :
    singleMStk M k₀ [] = emptyMStk M := by
  funext k
  unfold singleMStk emptyMStk
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma initList_stk_eq_singleMStk (l : List (M.Γ M.k₀)) :
    (initList M l).stk = singleMStk M M.k₀ l := by
  funext k
  unfold initList singleMStk
  dsimp only
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma haltList_stk_eq_singleMStk (l : List (M.Γ M.k₁)) :
    (haltList M l).stk = singleMStk M M.k₁ l := by
  funext k
  unfold haltList singleMStk
  dsimp only
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma initList_stk_length_le (l : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M l).stk k).length ≤ l.length := by
  rw [initList_stk_eq_singleMStk]
  unfold singleMStk
  split_ifs with h
  · subst h; simp
  · simp

private lemma stepAux_liftStmt (q : TM2.Stmt M.Γ M.Λ M.σ)
    (v : M.σ) (S_M : ∀ k, List (M.Γ k)) (S_A : AuxK → List Bool) :
    let c := TM2.stepAux q v S_M
    TM2.stepAux (liftStmt M q) (v, none, none) (combineStk M S_M S_A) =
      ⟨match c.l with | some l' => some (Sum.inl l') | none => some (Sum.inr (AuxL.addLoop false)),
        (c.var, none, none),
        combineStk M c.stk S_A⟩ := by
  induction q generalizing v S_M with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, combineStk]
    rw [update_combine_inl]
    exact ih v (Function.update S_M k (f v :: S_M k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, combineStk]
    exact ih (f v (S_M k).head?) S_M
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, combineStk]
    rw [update_combine_inl]
    exact ih (f v (S_M k).head?) (Function.update S_M k (S_M k).tail)
  | load a q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (a v) S_M
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · simp only [Bool.cond_false]; exact ih₂ v S_M
    · simp only [Bool.cond_true]; exact ih₁ v S_M
  | goto f =>
    simp [liftStmt, TM2.stepAux]
  | halt =>
    simp [liftStmt, TM2.stepAux]

private def embedMCfg (c : M.Cfg) (S_A : AuxK → List Bool) : (compTM M eIn eOut).Cfg :=
  ⟨match c.l with | some l => some (Sum.inl l) | none => some (Sum.inr (AuxL.addLoop false)),
   (c.var, none, none),
   combineStk M c.stk S_A⟩

private def sim_evals (S_A : AuxK → List Bool) :
    ∀ (s : ℕ) (c₁ c₂ : M.Cfg),
      c₁.l ≠ none → c₂.l = none →
      (flip bind M.step)^[s] (some c₁) = some c₂ →
      EvalsToInTime (compTM M eIn eOut).step
        (embedMCfg M eIn eOut c₁ S_A)
        (some (embedMCfg M eIn eOut c₂ S_A))
        s
  | 0, c₁, c₂, h1, h2, h => by
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h; exact absurd h2 h1
  | s + 1, c₁, c₂, h1, h2, h => by
    rw [Function.iterate_succ_apply] at h
    rcases c₁ with ⟨l₁, v₁, S₁⟩
    cases l₁ with
    | none => exact absurd rfl h1
    | some l =>
      have h0 : flip bind M.step (some ⟨some l, v₁, S₁⟩) = some (TM2.stepAux (M.m l) v₁ S₁) := rfl
      rw [h0] at h
      let c' := TM2.stepAux (M.m l) v₁ S₁
      have hstep : (compTM M eIn eOut).step (embedMCfg M eIn eOut ⟨some l, v₁, S₁⟩ S_A) =
          some (embedMCfg M eIn eOut c' S_A) := by
        change some (TM2.stepAux (liftStmt M (M.m l)) (v₁, none, none) (combineStk M S₁ S_A)) = _
        rw [stepAux_liftStmt]
        rfl
      cases hl' : c'.l with
      | none =>
        cases s with
        | zero =>
          have hc' : c' = c₂ := Option.some.inj h
          rw [← hc']
          exact evals_step1 hstep
        | succ s' =>
          have hstep0 : flip bind M.step (some c') = none := by
            change M.step c' = none
            rcases c' with ⟨lc, vc, Sc⟩; simp only at hl'; subst hl'; rfl
          have h' : (flip bind M.step)^[s'] (flip bind M.step (some c')) = some c₂ := by
            rw [← Function.iterate_succ_apply (flip bind M.step) s']; exact h
          rw [hstep0, iter_bind_none] at h'; cases h'
      | some l' =>
        have hih := sim_evals S_A s c' c₂ (by simp [hl']) h2 h
        exact evals_step hstep hih

/-! ### Part 5: Exact Step Lemmas for Each Auxiliary Phase -/

private def mkCfg (l : Option (CompΛ M)) (S_M : ∀ k, List (M.Γ k))
    (inp out revP tmpP tmpS tmpA : List Bool) : (compTM M eIn eOut).Cfg :=
  ⟨l, (M.initialState, none, none), combineStk M S_M (mkAuxStk inp out revP tmpP tmpS tmpA)⟩

@[local simp]
private lemma mkAuxStk_update_input (inp inp' out revP tmpP tmpS tmpA : List Bool) :
    Function.update (mkAuxStk inp out revP tmpP tmpS tmpA) AuxK.input inp' =
      mkAuxStk inp' out revP tmpP tmpS tmpA := by
  funext a; cases a <;> rfl

@[local simp]
private lemma mkAuxStk_update_output (inp out out' revP tmpP tmpS tmpA : List Bool) :
    Function.update (mkAuxStk inp out revP tmpP tmpS tmpA) AuxK.output out' =
      mkAuxStk inp out' revP tmpP tmpS tmpA := by
  funext a; cases a <;> rfl

@[local simp]
private lemma mkAuxStk_update_revPref (inp out revP revP' tmpP tmpS tmpA : List Bool) :
    Function.update (mkAuxStk inp out revP tmpP tmpS tmpA) AuxK.revPref revP' =
      mkAuxStk inp out revP' tmpP tmpS tmpA := by
  funext a; cases a <;> rfl

@[local simp]
private lemma mkAuxStk_update_tmpPref (inp out revP tmpP tmpP' tmpS tmpA : List Bool) :
    Function.update (mkAuxStk inp out revP tmpP tmpS tmpA) AuxK.tmpPref tmpP' =
      mkAuxStk inp out revP tmpP' tmpS tmpA := by
  funext a; cases a <;> rfl

@[local simp]
private lemma mkAuxStk_update_tmpSuf (inp out revP tmpP tmpS tmpS' tmpA : List Bool) :
    Function.update (mkAuxStk inp out revP tmpP tmpS tmpA) AuxK.tmpSuf tmpS' =
      mkAuxStk inp out revP tmpP tmpS' tmpA := by
  funext a; cases a <;> rfl

@[local simp]
private lemma mkAuxStk_update_tmpAcc (inp out revP tmpP tmpS tmpA tmpA' : List Bool) :
    Function.update (mkAuxStk inp out revP tmpP tmpS tmpA) AuxK.tmpAcc tmpA' =
      mkAuxStk inp out revP tmpP tmpS tmpA' := by
  funext a; cases a <;> rfl

private def evals_copyPref (inp out : List Bool) :
    ∀ (revP tmpP q : List Bool),
      EvalsToInTime (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.copyPref)) (singleMStk M M.k₀ (q.map eIn.symm))
          inp out revP tmpP [] [])
        (some (mkCfg M eIn eOut (some (Sum.inr AuxL.restorePref))
          (singleMStk M M.k₀ ((true :: false :: (revP.reverse ++ q)).map eIn.symm))
          inp out [] (revP.reverse ++ tmpP) [] []))
        (revP.length + 1)
  | [], tmpP, q => by
    apply evals_step1
    change some (TM2.stepAux (auxProg M eIn eOut AuxL.copyPref) _ _) = _
    simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
  | b :: bs, tmpP, q => by
    have h1 : (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.copyPref)) (singleMStk M M.k₀ (q.map eIn.symm))
          inp out (b :: bs) tmpP [] []) =
        some (mkCfg M eIn eOut (some (Sum.inr AuxL.copyPref))
          (singleMStk M M.k₀ ((b :: q).map eIn.symm))
          inp out bs (b :: tmpP) [] []) := by
      change some (TM2.stepAux (auxProg M eIn eOut AuxL.copyPref) _ _) = _
      simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
    have hih := evals_copyPref inp out bs (b :: tmpP) (b :: q)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using evals_step h1 hih

private def evals_restorePref (inp out : List Bool) :
    ∀ (tmpP revP q : List Bool),
      EvalsToInTime (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.restorePref)) (singleMStk M M.k₀ (q.map eIn.symm))
          inp out revP tmpP [] [])
        (some (mkCfg M eIn eOut (some (Sum.inr AuxL.countSuf))
          (singleMStk M M.k₀ ((List.replicate tmpP.length true ++ q).map eIn.symm))
          inp out (tmpP.reverse ++ revP) [] [] []))
        (tmpP.length + 1)
  | [], revP, q => by
    apply evals_step1
    change some (TM2.stepAux (auxProg M eIn eOut AuxL.restorePref) _ _) = _
    simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
  | b :: bs, revP, q => by
    have h1 : (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.restorePref)) (singleMStk M M.k₀ (q.map eIn.symm))
          inp out revP (b :: bs) [] []) =
        some (mkCfg M eIn eOut (some (Sum.inr AuxL.restorePref))
          (singleMStk M M.k₀ ((true :: q).map eIn.symm))
          inp out (b :: revP) bs [] []) := by
      change some (TM2.stepAux (auxProg M eIn eOut AuxL.restorePref) _ _) = _
      simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
    have hih := evals_restorePref inp out bs (b :: revP) (true :: q)
    have hrep : List.replicate (bs.length + 1) true ++ q = List.replicate bs.length true ++ (true :: q) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    simpa [hrep, List.reverse_cons, List.append_assoc, Nat.add_assoc] using evals_step h1 hih

private def evals_countSuf (out revP : List Bool) :
    ∀ (inp tmpS q : List Bool),
      EvalsToInTime (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.countSuf)) (singleMStk M M.k₀ (q.map eIn.symm))
          inp out revP [] tmpS [])
        (some (mkCfg M eIn eOut (some (Sum.inr AuxL.restoreSuf))
          (singleMStk M M.k₀ ((List.replicate inp.length true ++ q).map eIn.symm))
          [] out revP [] (inp.reverse ++ tmpS) []))
        (inp.length + 1)
  | [], tmpS, q => by
    apply evals_step1
    change some (TM2.stepAux (auxProg M eIn eOut AuxL.countSuf) _ _) = _
    simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
  | b :: bs, tmpS, q => by
    have h1 : (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.countSuf)) (singleMStk M M.k₀ (q.map eIn.symm))
          (b :: bs) out revP [] tmpS []) =
        some (mkCfg M eIn eOut (some (Sum.inr AuxL.countSuf))
          (singleMStk M M.k₀ ((true :: q).map eIn.symm))
          bs out revP [] (b :: tmpS) []) := by
      change some (TM2.stepAux (auxProg M eIn eOut AuxL.countSuf) _ _) = _
      simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
    have hih := evals_countSuf out revP bs (b :: tmpS) (true :: q)
    have hrep : List.replicate (bs.length + 1) true ++ q = List.replicate bs.length true ++ (true :: q) := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    simpa [hrep, List.reverse_cons, List.append_assoc, Nat.add_assoc] using evals_step h1 hih

private def evals_restoreSuf (out revP : List Bool) (S_M : ∀ k, List (M.Γ k)) :
    ∀ (tmpS inp : List Bool),
      EvalsToInTime (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.restoreSuf)) S_M inp out revP [] tmpS [])
        (some (mkCfg M eIn eOut (some (Sum.inl M.main)) S_M
          (tmpS.reverse ++ inp) out (true :: revP) [] [] []))
        (tmpS.length + 1)
  | [], inp => by
    apply evals_step1
    change some (TM2.stepAux (auxProg M eIn eOut AuxL.restoreSuf) _ _) = _
    simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
  | b :: bs, inp => by
    have h1 : (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.restoreSuf)) S_M inp out revP [] (b :: bs) []) =
        some (mkCfg M eIn eOut (some (Sum.inr AuxL.restoreSuf)) S_M
          (b :: inp) out revP [] bs []) := by
      change some (TM2.stepAux (auxProg M eIn eOut AuxL.restoreSuf) _ _) = _
      simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
    have hih := evals_restoreSuf out revP S_M bs (b :: inp)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using evals_step h1 hih

private def evals_addLoop (inp revP : List Bool) :
    ∀ (u v : List Bool) (c : Bool) (accRev : List Bool),
      EvalsToInTime (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr (AuxL.addLoop c)))
          (singleMStk M M.k₁ (v.map eOut.symm)) inp u revP [] [] accRev)
        (some (mkCfg M eIn eOut (some (Sum.inr AuxL.addRev))
          (emptyMStk M) inp [] revP [] [] ((addBits u v c).reverse ++ accRev)))
        (max u.length v.length + 1)
  | [], [], false, accRev => by
    apply evals_step1
    change some (TM2.stepAux (auxProg M eIn eOut (AuxL.addLoop false)) _ _) = _
    simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg, addBits]; rw [singleMStk_nil]; rfl
  | [], [], true, accRev => by
    apply evals_step1
    change some (TM2.stepAux (auxProg M eIn eOut (AuxL.addLoop true)) _ _) = _
    simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg, addBits]; rw [singleMStk_nil]; rfl
  | a :: as, [], c, accRev => by
    have h1 : (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr (AuxL.addLoop c)))
          (singleMStk M M.k₁ (([] : List Bool).map eOut.symm)) inp (a :: as) revP [] [] accRev) =
        some (mkCfg M eIn eOut (some (Sum.inr (AuxL.addLoop (a && c))))
          (singleMStk M M.k₁ (([] : List Bool).map eOut.symm)) inp as revP [] []
          ((xor a c) :: accRev)) := by
      change some (TM2.stepAux (auxProg M eIn eOut (AuxL.addLoop c)) _ _) = _
      cases a <;> cases c <;> (simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl)
    have hih := evals_addLoop inp revP as [] (a && c) ((xor a c) :: accRev)
    have hstep := evals_step h1 hih
    simpa [addBits, List.reverse_cons, List.append_assoc, Nat.add_assoc] using hstep
  | [], b :: bs, c, accRev => by
    have h1 : (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr (AuxL.addLoop c)))
          (singleMStk M M.k₁ ((b :: bs).map eOut.symm)) inp [] revP [] [] accRev) =
        some (mkCfg M eIn eOut (some (Sum.inr (AuxL.addLoop (b && c))))
          (singleMStk M M.k₁ (bs.map eOut.symm)) inp [] revP [] []
          ((xor b c) :: accRev)) := by
      change some (TM2.stepAux (auxProg M eIn eOut (AuxL.addLoop c)) _ _) = _
      cases b <;> cases c <;> (simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl)
    have hih := evals_addLoop inp revP [] bs (b && c) ((xor b c) :: accRev)
    have hstep := evals_step h1 hih
    simpa [addBits, List.reverse_cons, List.append_assoc, Nat.add_assoc] using hstep
  | a :: as, b :: bs, c, accRev => by
    let c' := (a && b) || (a && c) || (b && c)
    have h1 : (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr (AuxL.addLoop c)))
          (singleMStk M M.k₁ ((b :: bs).map eOut.symm)) inp (a :: as) revP [] [] accRev) =
        some (mkCfg M eIn eOut (some (Sum.inr (AuxL.addLoop c')))
          (singleMStk M M.k₁ (bs.map eOut.symm)) inp as revP [] []
          ((xor (xor a b) c) :: accRev)) := by
      change some (TM2.stepAux (auxProg M eIn eOut (AuxL.addLoop c)) _ _) = _
      cases a <;> cases b <;> cases c <;> (simp [c', auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl)
    have hih := evals_addLoop inp revP as bs c' ((xor (xor a b) c) :: accRev)
    have hstep := evals_step h1 hih
    have hmax : max (a :: as).length (b :: bs).length + 1 = max as.length bs.length + 1 + 1 := by
      simp only [List.length_cons]; omega
    rw [hmax]
    simpa [addBits, c', List.reverse_cons, List.append_assoc] using hstep

private def evals_addRev (inp revP : List Bool) :
    ∀ (tmpA out : List Bool),
      EvalsToInTime (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.addRev)) (emptyMStk M) inp out revP [] [] tmpA)
        (some (mkCfg M eIn eOut (some (Sum.inr AuxL.mainLoop)) (emptyMStk M)
          inp (tmpA.reverse ++ out) revP [] [] []))
        (tmpA.length + 1)
  | [], out => by
    apply evals_step1
    change some (TM2.stepAux (auxProg M eIn eOut AuxL.addRev) _ _) = _
    simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
  | b :: bs, out => by
    have h1 : (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.addRev)) (emptyMStk M) inp out revP [] [] (b :: bs)) =
        some (mkCfg M eIn eOut (some (Sum.inr AuxL.addRev)) (emptyMStk M)
          inp (b :: out) revP [] [] bs) := by
      change some (TM2.stepAux (auxProg M eIn eOut AuxL.addRev) _ _) = _
      simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
    have hih := evals_addRev inp revP bs (b :: out)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using evals_step h1 hih

private def evals_clearRev (out : List Bool) :
    ∀ (revP : List Bool),
      EvalsToInTime (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.clearRev)) (emptyMStk M) [] out revP [] [] [])
        (some (haltList (compTM M eIn eOut) out))
        (revP.length + 1)
  | [] => by
    apply evals_step1
    change some (TM2.stepAux (auxProg M eIn eOut AuxL.clearRev) _ _) = _
    simp only [auxProg, TM2.stepAux, combineStk, mkAuxStk, resetVar, List.head?_nil,
      List.tail_nil, Option.isSome_none, Bool.cond_false, update_combine_inr, mkAuxStk_update_revPref]
    congr 1
    simp only [haltList, compTM]
    congr 1
    funext k
    cases k with
    | inl kM => simp [combineStk, emptyMStk]
    | inr a => cases a <;> simp [combineStk, mkAuxStk]
  | b :: bs => by
    have h1 : (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.clearRev)) (emptyMStk M) [] out (b :: bs) [] [] []) =
        some (mkCfg M eIn eOut (some (Sum.inr AuxL.clearRev)) (emptyMStk M) [] out bs [] [] []) := by
      change some (TM2.stepAux (auxProg M eIn eOut AuxL.clearRev) _ _) = _
      simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
    have hih := evals_clearRev out bs
    simpa [Nat.add_assoc] using evals_step h1 hih

/-! ### Part 6: Main Loop Invariant and Polynomial Time Bound -/

private def partialSum (f : List Bool → ℕ) (x : List Bool) (i : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.range i,
    if x[j]? = some true then
      f (List.replicate x.length true ++ [false] ++ (x.take j ++ [false]))
    else 0

private lemma partialSum_step (f : List Bool → ℕ) (x revP suf' : List Bool) (b : Bool)
    (hsplit : revP.reverse ++ (b :: suf') = x) :
    partialSum f x (revP.length + 1) =
      partialSum f x revP.length +
        if b = true then
          f (List.replicate x.length true ++ [false] ++ (revP.reverse ++ [false]))
        else 0 := by
  unfold partialSum
  rw [Finset.sum_range_succ, ← Nat.add_assoc]
  have hget : x[revP.length]? = some b := by
    rw [← hsplit, List.getElem?_append_right (by simp)]
    simp
  have htake : x.take revP.length = revP.reverse := by
    rw [← hsplit, List.take_left' (by simp)]
  rw [hget, htake]
  cases b <;> simp

private lemma query_len_le (x revP suf' : List Bool) (b : Bool)
    (hsplit : revP.reverse ++ (b :: suf') = x) :
    (List.replicate x.length true ++ [false] ++ (revP.reverse ++ [false])).length ≤ 2 * x.length + 1 := by
  have hxlen : x.length = revP.length + 1 + suf'.length := by
    rw [← hsplit, List.length_append, List.length_reverse, List.length_cons]; omega
  simp only [List.length_append, List.length_replicate, List.length_singleton, List.length_reverse]
  omega

private lemma encodeRank_f_length_le {f : List Bool → ℕ}
    (hf : TM2ComputableInPolyTime id encodeRank f) (q : List Bool) :
    (encodeRank (f q)).length ≤ q.length + finTM2PushBound hf.tm * hf.time.eval q.length := by
  have hout := hf.outputsFun q
  have hlen := finTM2_steps_stk_length_le hf.tm hf.tm.k₁ hout.steps _ _ hout.evals_in_steps
  dsimp only [id] at hlen
  have h1 : ((haltList hf.tm ((encodeRank (f q)).map hf.outputAlphabet.invFun)).stk hf.tm.k₁).length =
      (encodeRank (f q)).length := by
    rw [haltList_stk_eq_singleMStk, singleMStk_self, List.length_map]
  have h2 : ((initList hf.tm (q.map hf.inputAlphabet.invFun)).stk hf.tm.k₁).length ≤ q.length := by
    simpa using initList_stk_length_le hf.tm (q.map hf.inputAlphabet.invFun) hf.tm.k₁
  rw [h1] at hlen
  have h3 : finTM2PushBound hf.tm * hout.steps ≤ finTM2PushBound hf.tm * hf.time.eval q.length :=
    Nat.mul_le_mul_left _ hout.steps_le_m
  omega

private lemma partialSum_encodeRank_length_le {f : List Bool → ℕ}
    (hf : TM2ComputableInPolyTime id encodeRank f) (x : List Bool) :
    ∀ i ≤ x.length,
      (encodeRank (partialSum f x i)).length ≤
        1 + i + ((2 * x.length + 1) + finTM2PushBound hf.tm * hf.time.eval (2 * x.length + 1))
  | 0, _ => by
    simp [partialSum, encodeRank_one]
  | i + 1, hi => by
    have hih := partialSum_encodeRank_length_le hf x i (by omega)
    have hstep : partialSum f x (i + 1) =
        partialSum f x i +
          if x[i]? = some true then
            f (List.replicate x.length true ++ [false] ++ (x.take i ++ [false]))
          else 0 := by
      unfold partialSum; rw [Finset.sum_range_succ, ← Nat.add_assoc]
    rw [hstep, ← addBits_encodeRank]
    have hadd := addBits_length_le (encodeRank (partialSum f x i))
      (encodeRank (if x[i]? = some true then f (List.replicate x.length true ++ [false] ++ (x.take i ++ [false])) else 0))
      false
    have hterm : (encodeRank (if x[i]? = some true then
        f (List.replicate x.length true ++ [false] ++ (x.take i ++ [false])) else 0)).length ≤
        (2 * x.length + 1) + finTM2PushBound hf.tm * hf.time.eval (2 * x.length + 1) := by
      split_ifs with h
      · let q := List.replicate x.length true ++ [false] ++ (x.take i ++ [false])
        have hqlen : q.length ≤ 2 * x.length + 1 := by
          simp only [q, List.length_append, List.length_replicate, List.length_singleton, List.length_take]
          omega
        have h1 := encodeRank_f_length_le hf q
        have h2 := poly_eval_mono hf.time hqlen
        have h3 := Nat.mul_le_mul_left (finTM2PushBound hf.tm) h2
        exact h1.trans (Nat.add_le_add hqlen h3)
      · simp [encodeRank_zero]
    omega

private def evals_mainLoop {f : List Bool → ℕ}
    (hf : TM2ComputableInPolyTime id encodeRank f) (x : List Bool) :
    let M := hf.tm
    let eIn := hf.inputAlphabet
    let eOut := hf.outputAlphabet
    let n := x.length
    let tQ := hf.time.eval (2 * n + 1)
    let L := (2 * n + 1) + finTM2PushBound M * tQ
    let Mlen := 1 + n + L
    let iterCost := 2 * n + 8 + tQ + 2 * Mlen
    ∀ (suf revP : List Bool),
      revP.reverse ++ suf = x →
      EvalsToInTime (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.mainLoop)) (emptyMStk M)
          suf (encodeRank (partialSum f x revP.length)) revP [] [] [])
        (some (haltList (compTM M eIn eOut) (encodeRank (partialSum f x n))))
        (n + 2 + suf.length * iterCost) := by
  intro M eIn eOut n tQ L Mlen iterCost suf
  induction suf with
  | nil =>
    intro revP hsplit
    have hlen : revP.length = n := by
      rw [List.append_nil] at hsplit
      dsimp only [n]
      rw [← hsplit, List.length_reverse]
    have h1 : (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.mainLoop)) (emptyMStk M)
          [] (encodeRank (partialSum f x revP.length)) revP [] [] []) =
        some (mkCfg M eIn eOut (some (Sum.inr AuxL.clearRev)) (emptyMStk M)
          [] (encodeRank (partialSum f x revP.length)) revP [] [] []) := by
      change some (TM2.stepAux (auxProg M eIn eOut AuxL.mainLoop) _ _) = _
      simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
    have h2 := evals_clearRev M eIn eOut (encodeRank (partialSum f x revP.length)) revP
    have h12 := evals_step h1 h2
    have h12' : EvalsToInTime (compTM M eIn eOut).step
        (mkCfg M eIn eOut (some (Sum.inr AuxL.mainLoop)) (emptyMStk M)
          [] (encodeRank (partialSum f x revP.length)) revP [] [] [])
        (some (haltList (compTM M eIn eOut) (encodeRank (partialSum f x n))))
        (n + 2) := by
      rw [← hlen]; exact h12
    exact evals_mono h12' (by simp)
  | cons b suf' ih =>
    intro revP hsplit
    have hxlen : n = revP.length + 1 + suf'.length := by
      dsimp only [n]
      rw [← hsplit, List.length_append, List.length_reverse, List.length_cons]
      omega
    have hsplit' : (b :: revP).reverse ++ suf' = x := by
      simpa [List.reverse_cons, List.append_assoc] using hsplit
    have hih := ih (b :: revP) hsplit'
    cases b with
    | false =>
      have h1 : (compTM M eIn eOut).step
          (mkCfg M eIn eOut (some (Sum.inr AuxL.mainLoop)) (emptyMStk M)
            (false :: suf') (encodeRank (partialSum f x revP.length)) revP [] [] []) =
          some (mkCfg M eIn eOut (some (Sum.inr AuxL.mainLoop)) (emptyMStk M)
            suf' (encodeRank (partialSum f x revP.length)) (false :: revP) [] [] []) := by
        change some (TM2.stepAux (auxProg M eIn eOut AuxL.mainLoop) _ _) = _
        simp [auxProg, combineStk, mkAuxStk, resetVar, mkCfg]; rfl
      have hps : partialSum f x (false :: revP).length = partialSum f x revP.length := by
        simpa using partialSum_step f x revP suf' false hsplit
      rw [hps] at hih
      have htot := evals_step h1 hih
      refine evals_mono htot ?_
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      dsimp only [iterCost]; omega
    | true =>
      let q := List.replicate n true ++ [false] ++ (revP.reverse ++ [false])
      let acc := encodeRank (partialSum f x revP.length)
      -- Step 1: mainLoop pops `true`, pushes `false` onto `M.k₀`, goes to `copyPref`
      have h1 : (compTM M eIn eOut).step
          (mkCfg M eIn eOut (some (Sum.inr AuxL.mainLoop)) (emptyMStk M)
            (true :: suf') acc revP [] [] []) =
          some (mkCfg M eIn eOut (some (Sum.inr AuxL.copyPref))
            (singleMStk M M.k₀ ([false].map eIn.symm))
            suf' acc revP [] [] []) := by
        change some (TM2.stepAux (auxProg M eIn eOut AuxL.mainLoop) _ _) = _
        simp only [auxProg, TM2.stepAux, combineStk, mkAuxStk, resetVar, List.head?_cons,
          List.tail_cons, Option.isSome_some, Bool.cond_true, beq_self_eq_true,
          update_combine_inr, mkAuxStk_update_input, update_combine_inl]
        have hupd : Function.update (emptyMStk M) M.k₀ [eIn.symm false] =
            singleMStk M M.k₀ ([false].map eIn.symm) := by
          rw [← singleMStk_nil M M.k₀, update_singleMStk_self]; rfl
        simp only [emptyMStk, hupd, mkCfg]; rfl
      -- Step 2: copyPref
      have h2 := evals_copyPref M eIn eOut suf' acc revP [] [false]
      -- Step 3: restorePref
      have h3 := evals_restorePref M eIn eOut suf' acc revP.reverse [] (true :: false :: (revP.reverse ++ [false]))
      -- Step 4: countSuf
      have h4 := evals_countSuf M eIn eOut acc revP suf' []
        (List.replicate revP.length true ++ (true :: false :: (revP.reverse ++ [false])))
      -- Step 5: restoreSuf
      have h5 := evals_restoreSuf M eIn eOut acc revP
        (singleMStk M M.k₀ ((List.replicate suf'.length true ++
          (List.replicate revP.length true ++ (true :: false :: (revP.reverse ++ [false])))).map eIn.symm))
        suf'.reverse []
      -- Identify the constructed query with `q`!
      have hq_eq : List.replicate suf'.length true ++
          (List.replicate revP.length true ++ (true :: false :: (revP.reverse ++ [false]))) = q := by
        dsimp only [q]
        have hrep : List.replicate n true =
            List.replicate suf'.length true ++ List.replicate revP.length true ++ [true] := by
          rw [← List.replicate_add, ← List.replicate_succ']
          congr 1; omega
        rw [hrep]
        simp only [List.append_assoc, List.singleton_append]; rfl
      -- Step 6: Simulate `M` on `q`!
      have hout := hf.outputsFun q
      let S_A_sim := mkAuxStk suf' acc (true :: revP) [] [] []
      have hsim_raw := sim_evals M eIn eOut S_A_sim hout.steps
        (initList M (q.map eIn.invFun))
        (haltList M ((encodeRank (f q)).map eOut.invFun))
        (by simp [initList]) (by simp [haltList]) hout.evals_in_steps
      have hsim : EvalsToInTime (compTM M eIn eOut).step
          (mkCfg M eIn eOut (some (Sum.inl M.main)) (singleMStk M M.k₀ (q.map eIn.symm))
            suf' acc (true :: revP) [] [] [])
          (some (mkCfg M eIn eOut (some (Sum.inr (AuxL.addLoop false)))
            (singleMStk M M.k₁ ((encodeRank (f q)).map eOut.symm))
            suf' acc (true :: revP) [] [] []))
          hout.steps := by
        have hsrc : embedMCfg M eIn eOut (initList M (q.map eIn.invFun)) S_A_sim =
            mkCfg M eIn eOut (some (Sum.inl M.main)) (singleMStk M M.k₀ (q.map eIn.symm))
              suf' acc (true :: revP) [] [] [] := by
          simp only [embedMCfg, mkCfg, S_A_sim, initList_stk_eq_singleMStk]
          rfl
        have htgt : embedMCfg M eIn eOut (haltList M ((encodeRank (f q)).map eOut.invFun)) S_A_sim =
            mkCfg M eIn eOut (some (Sum.inr (AuxL.addLoop false)))
              (singleMStk M M.k₁ ((encodeRank (f q)).map eOut.symm))
              suf' acc (true :: revP) [] [] [] := by
          simp only [embedMCfg, mkCfg, S_A_sim, haltList_stk_eq_singleMStk]
          rfl
        rw [hsrc, htgt] at hsim_raw
        exact hsim_raw
      -- Step 7: addLoop + addRev!
      have h7 := evals_addLoop M eIn eOut suf' (true :: revP) acc (encodeRank (f q)) false []
      have h8 := evals_addRev M eIn eOut suf' (true :: revP) (addBits acc (encodeRank (f q)) false).reverse []
      -- Chain steps 1..8 and IH!
      have h2' : EvalsToInTime (compTM M eIn eOut).step
          (mkCfg M eIn eOut (some (Sum.inr AuxL.copyPref)) (singleMStk M M.k₀ ([false].map eIn.symm))
            suf' acc revP [] [] [])
          (some (mkCfg M eIn eOut (some (Sum.inr AuxL.restorePref))
            (singleMStk M M.k₀ ((true :: false :: (revP.reverse ++ [false])).map eIn.symm))
            suf' acc [] revP.reverse [] []))
          (revP.length + 1) := by simpa using h2
      have h3' : EvalsToInTime (compTM M eIn eOut).step
          (mkCfg M eIn eOut (some (Sum.inr AuxL.restorePref))
            (singleMStk M M.k₀ ((true :: false :: (revP.reverse ++ [false])).map eIn.symm))
            suf' acc [] revP.reverse [] [])
          (some (mkCfg M eIn eOut (some (Sum.inr AuxL.countSuf))
            (singleMStk M M.k₀ ((List.replicate revP.length true ++
              (true :: false :: (revP.reverse ++ [false]))).map eIn.symm))
            suf' acc revP [] [] []))
          (revP.length + 1) := by simpa using h3
      have h4' : EvalsToInTime (compTM M eIn eOut).step
          (mkCfg M eIn eOut (some (Sum.inr AuxL.countSuf))
            (singleMStk M M.k₀ ((List.replicate revP.length true ++
              (true :: false :: (revP.reverse ++ [false]))).map eIn.symm))
            suf' acc revP [] [] [])
          (some (mkCfg M eIn eOut (some (Sum.inr AuxL.restoreSuf))
            (singleMStk M M.k₀ (q.map eIn.symm))
            [] acc revP [] suf'.reverse []))
          (suf'.length + 1) := by simpa [hq_eq] using h4
      have h5' : EvalsToInTime (compTM M eIn eOut).step
          (mkCfg M eIn eOut (some (Sum.inr AuxL.restoreSuf))
            (singleMStk M M.k₀ (q.map eIn.symm))
            [] acc revP [] suf'.reverse [])
          (some (mkCfg M eIn eOut (some (Sum.inl M.main))
            (singleMStk M M.k₀ (q.map eIn.symm))
            suf' acc (true :: revP) [] [] []))
          (suf'.length + 1) := by simpa [hq_eq] using h5
      have h7' : EvalsToInTime (compTM M eIn eOut).step
          (mkCfg M eIn eOut (some (Sum.inr (AuxL.addLoop false)))
            (singleMStk M M.k₁ ((encodeRank (f q)).map eOut.symm))
            suf' acc (true :: revP) [] [] [])
          (some (mkCfg M eIn eOut (some (Sum.inr AuxL.addRev))
            (emptyMStk M) suf' [] (true :: revP) [] []
            (addBits acc (encodeRank (f q)) false).reverse))
          (max acc.length (encodeRank (f q)).length + 1) := by simpa using h7
      have hps : partialSum f x (true :: revP).length = partialSum f x revP.length + f q := by
        simpa [q] using partialSum_step f x revP suf' true hsplit
      have hacc_eq : addBits acc (encodeRank (f q)) false = encodeRank (partialSum f x (true :: revP).length) := by
        rw [hps, ← addBits_encodeRank]
      have h8' : EvalsToInTime (compTM M eIn eOut).step
          (mkCfg M eIn eOut (some (Sum.inr AuxL.addRev))
            (emptyMStk M) suf' [] (true :: revP) [] []
            (addBits acc (encodeRank (f q)) false).reverse)
          (some (mkCfg M eIn eOut (some (Sum.inr AuxL.mainLoop))
            (emptyMStk M) suf' (encodeRank (partialSum f x (true :: revP).length)) (true :: revP) [] [] []))
          ((addBits acc (encodeRank (f q)) false).length + 1) := by
        simpa [hacc_eq] using h8
      -- Chain everything!
      have hc1 := evals_step h1 h2'
      have hc2 := EvalsToInTime.trans _ _ _ _ _ _ hc1 h3'
      have hc3 := EvalsToInTime.trans _ _ _ _ _ _ hc2 h4'
      have hc4 := EvalsToInTime.trans _ _ _ _ _ _ hc3 h5'
      have hc5 := EvalsToInTime.trans _ _ _ _ _ _ hc4 hsim
      have hc6 := EvalsToInTime.trans _ _ _ _ _ _ hc5 h7'
      have hc7 := EvalsToInTime.trans _ _ _ _ _ _ hc6 h8'
      have htot := EvalsToInTime.trans _ _ _ _ _ _ hc7 hih
      -- Check step budget!
      have hqlen : q.length ≤ 2 * n + 1 := query_len_le x revP suf' true hsplit
      have hsteps_le : hout.steps ≤ tQ := hout.steps_le_m.trans (poly_eval_mono hf.time hqlen)
      have hfq_len : (encodeRank (f q)).length ≤ L := by
        have hlen1 := encodeRank_f_length_le hf q
        have hlen2 := Nat.mul_le_mul_left (finTM2PushBound hf.tm) (poly_eval_mono hf.time hqlen)
        dsimp only [L, tQ, M]; omega
      have hacc_len : acc.length ≤ Mlen := by
        have hlen := partialSum_encodeRank_length_le hf x revP.length (by omega)
        dsimp only [acc, Mlen, L, tQ, n, M]; omega
      have hsum_len : (addBits acc (encodeRank (f q)) false).length ≤ Mlen + 1 := by
        have := addBits_length_le acc (encodeRank (f q)) false
        dsimp only [Mlen] at hacc_len ⊢
        omega
      refine evals_mono htot ?_
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      dsimp only [iterCost]
      omega

end BuildMachine

private theorem mo_477770_R1_H2 : OMA.R_mo_477770_R1.H2 := by
  intro f ⟨hf⟩
  let M := hf.tm
  let eIn := hf.inputAlphabet
  let eOut := hf.outputAlphabet
  let B := finTM2PushBound M
  let P_T : Polynomial ℕ := hf.time.comp (2 * Polynomial.X + 1)
  let P_L : Polynomial ℕ := (2 * Polynomial.X + 1) + Polynomial.C B * P_T
  let P_M : Polynomial ℕ := 1 + Polynomial.X + P_L
  let P_time : Polynomial ℕ :=
    (Polynomial.X + 3) + Polynomial.X * (2 * Polynomial.X + 8 + P_T + 2 * P_M)
  refine ⟨{
    tm := compTM M eIn eOut
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := P_time
    outputsFun := fun x => by
      have hinit : (compTM M eIn eOut).step (initList (compTM M eIn eOut) (x.map (Equiv.refl Bool).invFun)) =
          some (mkCfg M eIn eOut (some (Sum.inr AuxL.mainLoop)) (emptyMStk M)
            x (encodeRank (partialSum f x 0)) [] [] [] []) := by
        have hinit_eq : initList (compTM M eIn eOut) (x.map (Equiv.refl Bool).invFun) =
            mkCfg M eIn eOut (some (Sum.inr AuxL.init)) (emptyMStk M) x [] [] [] [] [] := by
          simp only [initList, compTM, mkCfg]
          congr 1
          funext k
          cases k with
          | inl kM => simp [combineStk, emptyMStk]
          | inr a => cases a <;> simp [combineStk, mkAuxStk] <;> rfl
        rw [hinit_eq]
        change some (TM2.stepAux (auxProg M eIn eOut AuxL.init) _ _) = _
        simp [auxProg, combineStk, mkAuxStk, mkCfg, partialSum, encodeRank_one,
          update_combine_inr, mkAuxStk_update_output]; rfl
      have hmain := evals_mainLoop hf x x [] (by simp)
      have htot := evals_step hinit hmain
      have htarget : partialSum f x x.length =
          1 + ∑ i ∈ Finset.range x.length, if x[i]? = some true then
            f (List.replicate x.length true ++ [false] ++ (x.take i ++ [false])) else 0 := rfl
      have heval : P_time.eval (id x).length =
          x.length + 3 + x.length * (2 * x.length + 8 + hf.time.eval (2 * x.length + 1) +
            2 * (1 + x.length + ((2 * x.length + 1) + B * hf.time.eval (2 * x.length + 1)))) := by
        simp [P_time, P_M, P_L, P_T, Polynomial.eval_comp, mul_comm, add_assoc]
      rw [heval]
      have hmap_id : (encodeRank (partialSum f x x.length)).map (Equiv.refl Bool).invFun =
          encodeRank (partialSum f x x.length) := by simp
      rw [← htarget, hmap_id]
      exact evals_mono htot (by dsimp only [B, M]; omega)
  }⟩

end MO477770H2

theorem OMA.solution : OMA.R_mo_477770_R1.H2 := mo_477770_R1_H2
