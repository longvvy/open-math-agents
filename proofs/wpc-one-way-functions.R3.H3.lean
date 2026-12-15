-- Credit: @longvvy
import OMAReductions.R_wpc_one_way_functions_R3

open OMA.S_wpc_one_way_functions Turing StateTransition Function

namespace OWFCmp

section StackBound

local instance instFinTM2KDecidableEq (M : FinTM2) : DecidableEq M.K := M.kDecidableEq
local instance instFinTM2KFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instFinTM2ΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instFinTM2σFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instFinTM2Γk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

/-- Number of `push` instructions executed along the worst-case branch of a statement. -/
private def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushCount q
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

/-- Total length of all stacks in a `FinTM2` configuration. -/
private def totalStkLen (M : FinTM2) (S : ∀ k, List (M.Γ k)) : ℕ :=
  ∑ k : M.K, (S k).length

private lemma totalStkLen_update_le (M : FinTM2) [DecidableEq M.K]
    (S : ∀ k, List (M.Γ k)) (k : M.K) (l : List (M.Γ k)) :
    totalStkLen M (update S k l) ≤ totalStkLen M S + l.length := by
  classical
  unfold totalStkLen
  have hmem : k ∈ (Finset.univ : Finset M.K) := Finset.mem_univ k
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun j => (S j).length) hmem]
  have hrest :
      ∑ x ∈ Finset.univ.erase k, (update S k l x).length =
        ∑ x ∈ Finset.univ.erase k, (S x).length := by
    apply Finset.sum_congr rfl
    intro x hx
    have hne : x ≠ k := (Finset.mem_erase.mp hx).1
    simp [Function.update, hne]
  rw [hrest, Function.update_self]
  omega

private lemma totalStkLen_update_cons (M : FinTM2) [DecidableEq M.K]
    (S : ∀ k, List (M.Γ k)) (k : M.K) (a : M.Γ k) :
    totalStkLen M (update S k (a :: S k)) = totalStkLen M S + 1 := by
  classical
  unfold totalStkLen
  have hmem : k ∈ (Finset.univ : Finset M.K) := Finset.mem_univ k
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun j => (S j).length) hmem]
  have hrest :
      ∑ x ∈ Finset.univ.erase k, (update S k (a :: S k) x).length =
        ∑ x ∈ Finset.univ.erase k, (S x).length := by
    apply Finset.sum_congr rfl
    intro x hx
    have hne : x ≠ k := (Finset.mem_erase.mp hx).1
    simp [Function.update, hne]
  rw [hrest, Function.update_self, List.length_cons]
  omega

private lemma totalStkLen_update_tail (M : FinTM2) [DecidableEq M.K]
    (S : ∀ k, List (M.Γ k)) (k : M.K) :
    totalStkLen M (update S k (S k).tail) ≤ totalStkLen M S := by
  classical
  unfold totalStkLen
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x = k
  · subst hx
    rw [Function.update_self]
    cases S x <;> simp
  · simp [Function.update, hx]

private lemma totalStkLen_stepAux (M : FinTM2) (q : TM2.Stmt M.Γ M.Λ M.σ)
    (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    totalStkLen M (TM2.stepAux q v S).stk ≤ totalStkLen M S + pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [TM2.stepAux, pushCount]
    have h1 := ih v (update S k (f v :: S k))
    have h2 := totalStkLen_update_cons M S k (f v)
    omega
  | peek k f q ih =>
    dsimp only [TM2.stepAux, pushCount]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [TM2.stepAux, pushCount]
    have h1 := ih (f v (S k).head?) (update S k (S k).tail)
    have h2 := totalStkLen_update_tail M S k
    omega
  | load f q ih =>
    dsimp only [TM2.stepAux, pushCount]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [TM2.stepAux, pushCount]
    cases f v
    · exact le_trans (ih2 v S) (Nat.add_le_add_left (le_max_right _ _) _)
    · exact le_trans (ih1 v S) (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f =>
    dsimp only [TM2.stepAux, pushCount]
    omega
  | halt =>
    dsimp only [TM2.stepAux, pushCount]
    omega

/-- Maximum number of pushes per step across all labels of `M`. -/
private def maxPush (M : FinTM2) : ℕ :=
  Finset.univ.sup (fun l : M.Λ => pushCount (M.m l))

private lemma pushCount_le_maxPush (M : FinTM2) (l : M.Λ) :
    pushCount (M.m l) ≤ maxPush M :=
  Finset.le_sup (f := fun l : M.Λ => pushCount (M.m l)) (Finset.mem_univ l)

private lemma totalStkLen_iter (M : FinTM2) (t : ℕ) (c c' : M.Cfg)
    (h : (flip bind M.step)^[t] (some c) = some c') :
    totalStkLen M c'.stk ≤ totalStkLen M c.stk + t * maxPush M := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind M.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind M.step)^[k] none = none := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h
      cases h
    | some lbl =>
      have hstep : flip bind M.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M.m lbl) v S) := rfl
      rw [hstep] at h
      have h1 := ih (TM2.stepAux (M.m lbl) v S) h
      have h2 := totalStkLen_stepAux M (M.m lbl) v S
      have h3 := pushCount_le_maxPush M lbl
      calc
        totalStkLen M c'.stk
            ≤ totalStkLen M (TM2.stepAux (M.m lbl) v S).stk + t * maxPush M := h1
        _ ≤ (totalStkLen M S + pushCount (M.m lbl)) + t * maxPush M :=
            Nat.add_le_add_right h2 _
        _ ≤ (totalStkLen M S + maxPush M) + t * maxPush M :=
            Nat.add_le_add_right (Nat.add_le_add_left h3 _) _
        _ = totalStkLen M S + (t + 1) * maxPush M := by ring

private lemma totalStkLen_initList (M : FinTM2) (s : List (M.Γ M.k₀)) :
    totalStkLen M (initList M s).stk = s.length := by
  classical
  unfold totalStkLen initList
  dsimp only
  have hmem : M.k₀ ∈ (Finset.univ : Finset M.K) := Finset.mem_univ M.k₀
  rw [← Finset.add_sum_erase _ _ hmem]
  have hzero :
      ∑ x ∈ Finset.univ.erase M.k₀,
        (@dite (List (M.Γ x)) (x = M.k₀) (M.kDecidableEq x M.k₀)
          (fun h => by rw [h]; exact s) (fun _ => [])).length = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ M.k₀ := (Finset.mem_erase.mp hx).1
    simp [hne]
  rw [hzero, add_zero]
  simp

private lemma output_len_le (M : FinTM2) (s : List (M.Γ M.k₀)) (out : List (M.Γ M.k₁))
    (m : ℕ) (h : EvalsToInTime M.step (initList M s) (some (haltList M out)) m) :
    out.length ≤ s.length + m * maxPush M := by
  have h1 := totalStkLen_iter M h.steps (initList M s) (haltList M out) h.evals_in_steps
  rw [totalStkLen_initList] at h1
  have h2 : out.length ≤ totalStkLen M (haltList M out).stk := by
    unfold totalStkLen
    have hmem : M.k₁ ∈ (Finset.univ : Finset M.K) := Finset.mem_univ M.k₁
    have hle := Finset.single_le_sum (f := fun k => ((haltList M out).stk k).length)
      (fun _ _ => Nat.zero_le _) hmem
    simpa [haltList] using hle
  have h3 : h.steps * maxPush M ≤ m * maxPush M :=
    Nat.mul_le_mul_right _ h.steps_le_m
  omega

end StackBound

section CmpMachine

local instance instFinTM2KDecidableEq' (M : FinTM2) : DecidableEq M.K := M.kDecidableEq
local instance instFinTM2KFin' (M : FinTM2) : Fintype M.K := M.kFin
local instance instFinTM2ΛFin' (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instFinTM2σFin' (M : FinTM2) : Fintype M.σ := M.σFin
local instance instFinTM2Γk₀Fin' (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

/-- Auxiliary stack indices for `cmpTM`. -/
private inductive AuxK
  | inp | tmp | mid | out | res
  deriving DecidableEq

private instance instFintypeAuxK : Fintype AuxK where
  elems := {AuxK.inp, AuxK.tmp, AuxK.mid, AuxK.out, AuxK.res}
  complete := by intro x; cases x <;> simp

/-- Auxiliary labels for `cmpTM`. -/
private inductive AuxΛ
  | scan | restore | revOut | cmp | drainOut | drainMid
  deriving DecidableEq

private instance instFintypeAuxΛ : Fintype AuxΛ where
  elems := {AuxΛ.scan, AuxΛ.restore, AuxΛ.revOut, AuxΛ.cmp, AuxΛ.drainOut, AuxΛ.drainMid}
  complete := by intro x; cases x <;> simp

variable {A : (ℕ × List Bool × List Bool) → List Bool}

private abbrev CmpK (M : TM2ComputableInPolyTime encodeInverterInput id A) :=
  AuxK ⊕ M.tm.K

private abbrev cmpΓ (M : TM2ComputableInPolyTime encodeInverterInput id A) : CmpK M → Type
  | Sum.inl .inp => Option Bool
  | Sum.inl .tmp => Option Bool
  | Sum.inl .mid => Bool
  | Sum.inl .out => Bool
  | Sum.inl .res => Bool
  | Sum.inr k => M.tm.Γ k

private abbrev CmpΛ (M : TM2ComputableInPolyTime encodeInverterInput id A) :=
  AuxΛ ⊕ M.tm.Λ

/-- State: `(M.σ, scan separator phase ∈ Fin 3, Option Bool buffer, cmp buffer1, cmp buffer2)`. -/
private abbrev Cmpσ (M : TM2ComputableInPolyTime encodeInverterInput id A) :=
  M.tm.σ × Fin 3 × Option (Option Bool) × Option Bool × Option Bool

private abbrev initS (M : TM2ComputableInPolyTime encodeInverterInput id A) : Cmpσ M :=
  (M.tm.initialState, 0, none, none, none)

private abbrev phaseS (M : TM2ComputableInPolyTime encodeInverterInput id A) (ph : Fin 3) : Cmpσ M :=
  (M.tm.initialState, ph, none, none, none)

/-- Lift a statement of `M` into `cmpTM`, redirecting `halt` to `revOut`. -/
private def liftStmt (M : TM2ComputableInPolyTime encodeInverterInput id A) :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt (cmpΓ M) (CmpΛ M) (Cmpσ M)
  | .push k f q => .push (Sum.inr k) (fun s => f s.1) (liftStmt M q)
  | .peek k f q => .peek (Sum.inr k) (fun s o => (f s.1 o, s.2)) (liftStmt M q)
  | .pop k f q => .pop (Sum.inr k) (fun s o => (f s.1 o, s.2)) (liftStmt M q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmt M q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmt M q₁) (liftStmt M q₂)
  | .goto f => .goto (fun s => Sum.inr (f s.1))
  | .halt => .goto (fun _ => Sum.inl .revOut)

/-- Phase 1: scan `inp` into `tmp` while extracting the middle `Bool` field into `mid`. -/
private def scanStmt (M : TM2ComputableInPolyTime encodeInverterInput id A) :
    TM2.Stmt (cmpΓ M) (CmpΛ M) (Cmpσ M) :=
  .pop (Sum.inl .inp) (fun s o => (s.1, s.2.1, o, none, none))
    (.branch (fun s => s.2.2.1.isSome)
      (.push (Sum.inl .tmp) (fun s => s.2.2.1.getD none)
        (.branch (fun s => (s.2.2.1.getD none).isSome)
          (.branch (fun s => decide (s.2.1 = 1))
            (.push (Sum.inl .mid) (fun s => (s.2.2.1.getD none).getD false)
              (.load (fun s => (s.1, s.2.1, none, none, none))
                (.goto (fun _ => Sum.inl .scan))))
            (.load (fun s => (s.1, s.2.1, none, none, none))
              (.goto (fun _ => Sum.inl .scan))))
          (.load (fun s => (s.1, if s.2.1 = 0 then (1 : Fin 3) else (2 : Fin 3), none, none, none))
            (.goto (fun _ => Sum.inl .scan)))))
      (.load (fun s => (s.1, 0, none, none, none))
        (.goto (fun _ => Sum.inl .restore))))

/-- Phase 2: restore `tmp` in original order into `M`'s input stack `M.tm.k₀`. -/
private def restoreStmt (M : TM2ComputableInPolyTime encodeInverterInput id A) :
    TM2.Stmt (cmpΓ M) (CmpΛ M) (Cmpσ M) :=
  .pop (Sum.inl .tmp) (fun s o => (s.1, 0, o, none, none))
    (.branch (fun s => s.2.2.1.isSome)
      (.push (Sum.inr M.tm.k₀) (fun s => M.inputAlphabet.symm (s.2.2.1.getD none))
        (.load (fun s => (s.1, 0, none, none, none))
          (.goto (fun _ => Sum.inl .restore))))
      (.goto (fun _ => Sum.inr M.tm.main)))

/-- Phase 4: pop `M`'s output stack `M.tm.k₁`, decode to `Bool`, push onto `out`. -/
private def revOutStmt (M : TM2ComputableInPolyTime encodeInverterInput id A) :
    TM2.Stmt (cmpΓ M) (CmpΛ M) (Cmpσ M) :=
  .pop (Sum.inr M.tm.k₁) (fun s o => (s.1, 0, none, o.map M.outputAlphabet, none))
    (.branch (fun s => s.2.2.2.1.isSome)
      (.push (Sum.inl .out) (fun s => s.2.2.2.1.getD false)
        (.load (fun s => (s.1, 0, none, none, none))
          (.goto (fun _ => Sum.inl .revOut))))
      (.goto (fun _ => Sum.inl .cmp)))

/-- Decidable boolean equality on `Option Bool` without dependent `Decidable` instances. -/
private def optBoolEq : Option Bool → Option Bool → Bool
  | none, none => true
  | some a, some b => a == b
  | _, _ => false

/-- Phase 5: compare `out` and `mid` element-by-element. -/
private def cmpStmt (M : TM2ComputableInPolyTime encodeInverterInput id A) :
    TM2.Stmt (cmpΓ M) (CmpΛ M) (Cmpσ M) :=
  .pop (Sum.inl .out) (fun s o => (s.1, 0, none, o, none))
    (.pop (Sum.inl .mid) (fun s o => (s.1, 0, none, s.2.2.2.1, o))
      (.branch (fun s => optBoolEq s.2.2.2.1 s.2.2.2.2)
        (.branch (fun s => s.2.2.2.1.isSome)
          (.load (fun s => (s.1, 0, none, none, none))
            (.goto (fun _ => Sum.inl .cmp)))
          (.push (Sum.inl .res) (fun _ => true)
            (.load (fun s => (s.1, 0, none, none, none))
              .halt)))
        (.load (fun s => (s.1, 0, none, none, none))
          (.goto (fun _ => Sum.inl .drainOut)))))

/-- Phase 6a: drain remaining elements of `out`. -/
private def drainOutStmt (M : TM2ComputableInPolyTime encodeInverterInput id A) :
    TM2.Stmt (cmpΓ M) (CmpΛ M) (Cmpσ M) :=
  .pop (Sum.inl .out) (fun s o => (s.1, 0, none, o, none))
    (.branch (fun s => s.2.2.2.1.isSome)
      (.load (fun s => (s.1, 0, none, none, none))
        (.goto (fun _ => Sum.inl .drainOut)))
      (.goto (fun _ => Sum.inl .drainMid)))

/-- Phase 6b: drain remaining elements of `mid`, then output `false` and halt. -/
private def drainMidStmt (M : TM2ComputableInPolyTime encodeInverterInput id A) :
    TM2.Stmt (cmpΓ M) (CmpΛ M) (Cmpσ M) :=
  .pop (Sum.inl .mid) (fun s o => (s.1, 0, none, none, o))
    (.branch (fun s => s.2.2.2.2.isSome)
      (.load (fun s => (s.1, 0, none, none, none))
        (.goto (fun _ => Sum.inl .drainMid)))
      (.push (Sum.inl .res) (fun _ => false)
        (.load (fun s => (s.1, 0, none, none, none))
          .halt)))

/-- The combined `FinTM2` computing `fun z => decide (A z = z.2.1)`. -/
private def cmpTM (M : TM2ComputableInPolyTime encodeInverterInput id A) : FinTM2 where
  K := CmpK M
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := Sum.inl .inp
  k₁ := Sum.inl .res
  Γ := cmpΓ M
  Λ := CmpΛ M
  main := Sum.inl .scan
  ΛFin := inferInstance
  σ := Cmpσ M
  initialState := initS M
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := fun l =>
    match l with
    | Sum.inl .scan => scanStmt M
    | Sum.inl .restore => restoreStmt M
    | Sum.inl .revOut => revOutStmt M
    | Sum.inl .cmp => cmpStmt M
    | Sum.inl .drainOut => drainOutStmt M
    | Sum.inl .drainMid => drainMidStmt M
    | Sum.inr lm => liftStmt M (M.tm.m lm)

/-- Assemble a stack function for `cmpTM`. -/
private def mkStk (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (sInp sTmp : List (Option Bool)) (sMid sOut sRes : List Bool)
    (S : ∀ k, List (M.tm.Γ k)) : ∀ k : CmpK M, List (cmpΓ M k)
  | Sum.inl .inp => sInp
  | Sum.inl .tmp => sTmp
  | Sum.inl .mid => sMid
  | Sum.inl .out => sOut
  | Sum.inl .res => sRes
  | Sum.inr k => S k

private lemma mkStk_update_inp (M : TM2ComputableInPolyTime encodeInverterInput id A)
    [d : DecidableEq (CmpK M)]
    (sInp sTmp : List (Option Bool)) (sMid sOut sRes : List Bool) (S : ∀ k, List (M.tm.Γ k))
    (v : List (Option Bool)) :
    @update (CmpK M) (fun j => List (cmpΓ M j)) d (mkStk M sInp sTmp sMid sOut sRes S)
        (Sum.inl .inp) v =
      mkStk M v sTmp sMid sOut sRes S := by
  funext j
  rcases j with a | k
  · cases a <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma mkStk_update_tmp (M : TM2ComputableInPolyTime encodeInverterInput id A)
    [d : DecidableEq (CmpK M)]
    (sInp sTmp : List (Option Bool)) (sMid sOut sRes : List Bool) (S : ∀ k, List (M.tm.Γ k))
    (v : List (Option Bool)) :
    @update (CmpK M) (fun j => List (cmpΓ M j)) d (mkStk M sInp sTmp sMid sOut sRes S)
        (Sum.inl .tmp) v =
      mkStk M sInp v sMid sOut sRes S := by
  funext j
  rcases j with a | k
  · cases a <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma mkStk_update_mid (M : TM2ComputableInPolyTime encodeInverterInput id A)
    [d : DecidableEq (CmpK M)]
    (sInp sTmp : List (Option Bool)) (sMid sOut sRes : List Bool) (S : ∀ k, List (M.tm.Γ k))
    (v : List Bool) :
    @update (CmpK M) (fun j => List (cmpΓ M j)) d (mkStk M sInp sTmp sMid sOut sRes S)
        (Sum.inl .mid) v =
      mkStk M sInp sTmp v sOut sRes S := by
  funext j
  rcases j with a | k
  · cases a <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma mkStk_update_out (M : TM2ComputableInPolyTime encodeInverterInput id A)
    [d : DecidableEq (CmpK M)]
    (sInp sTmp : List (Option Bool)) (sMid sOut sRes : List Bool) (S : ∀ k, List (M.tm.Γ k))
    (v : List Bool) :
    @update (CmpK M) (fun j => List (cmpΓ M j)) d (mkStk M sInp sTmp sMid sOut sRes S)
        (Sum.inl .out) v =
      mkStk M sInp sTmp sMid v sRes S := by
  funext j
  rcases j with a | k
  · cases a <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma mkStk_update_res (M : TM2ComputableInPolyTime encodeInverterInput id A)
    [d : DecidableEq (CmpK M)]
    (sInp sTmp : List (Option Bool)) (sMid sOut sRes : List Bool) (S : ∀ k, List (M.tm.Γ k))
    (v : List Bool) :
    @update (CmpK M) (fun j => List (cmpΓ M j)) d (mkStk M sInp sTmp sMid sOut sRes S)
        (Sum.inl .res) v =
      mkStk M sInp sTmp sMid sOut v S := by
  funext j
  rcases j with a | k
  · cases a <;> simp [Function.update, mkStk]
  · simp [Function.update, mkStk]

private lemma mkStk_update_M (M : TM2ComputableInPolyTime encodeInverterInput id A)
    [d : DecidableEq (CmpK M)]
    (sInp sTmp : List (Option Bool)) (sMid sOut sRes : List Bool) (S : ∀ k, List (M.tm.Γ k))
    (k : M.tm.K) (v : List (M.tm.Γ k)) :
    @update (CmpK M) (fun j => List (cmpΓ M j)) d (mkStk M sInp sTmp sMid sOut sRes S)
        (Sum.inr k) v =
      mkStk M sInp sTmp sMid sOut sRes (update S k v) := by
  funext j
  rcases j with a | j
  · cases a <;> simp [Function.update, mkStk]
  · by_cases h : j = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]

private def singleStkIn (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (L : List (M.tm.Γ M.tm.k₀)) : ∀ k, List (M.tm.Γ k) :=
  fun k =>
    @dite (List (M.tm.Γ k)) (k = M.tm.k₀) (M.tm.kDecidableEq k M.tm.k₀)
      (fun h => by rw [h]; exact L) (fun _ => [])

private def singleStkOut (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (L : List (M.tm.Γ M.tm.k₁)) : ∀ k, List (M.tm.Γ k) :=
  fun k =>
    @dite (List (M.tm.Γ k)) (k = M.tm.k₁) (M.tm.kDecidableEq k M.tm.k₁)
      (fun h => by rw [h]; exact L) (fun _ => [])

private lemma singleStkIn_self (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (L : List (M.tm.Γ M.tm.k₀)) : singleStkIn M L M.tm.k₀ = L := by
  simp [singleStkIn]

private lemma singleStkOut_self (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (L : List (M.tm.Γ M.tm.k₁)) : singleStkOut M L M.tm.k₁ = L := by
  simp [singleStkOut]

private lemma singleStkIn_update (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (L L' : List (M.tm.Γ M.tm.k₀)) :
    update (singleStkIn M L) M.tm.k₀ L' = singleStkIn M L' := by
  funext k
  by_cases h : k = M.tm.k₀
  · subst h; simp [Function.update, singleStkIn]
  · simp [Function.update, singleStkIn, h]

private lemma singleStkOut_update (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (L L' : List (M.tm.Γ M.tm.k₁)) :
    update (singleStkOut M L) M.tm.k₁ L' = singleStkOut M L' := by
  funext k
  by_cases h : k = M.tm.k₁
  · subst h; simp [Function.update, singleStkOut]
  · simp [Function.update, singleStkOut, h]

private lemma singleStkIn_nil (M : TM2ComputableInPolyTime encodeInverterInput id A) :
    singleStkIn M [] = fun _ => [] := by
  funext k; unfold singleStkIn; split_ifs with h
  · subst h; rfl
  · rfl

private lemma singleStkOut_nil (M : TM2ComputableInPolyTime encodeInverterInput id A) :
    singleStkOut M [] = fun _ => [] := by
  funext k; unfold singleStkOut; split_ifs with h
  · subst h; rfl
  · rfl

private lemma initList_cmpTM (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (s : List (Option Bool)) :
    initList (cmpTM M) s =
      ⟨some (Sum.inl .scan), phaseS M 0, mkStk M s [] [] [] [] (fun _ => [])⟩ := by
  unfold initList
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  rcases k with a | k
  · cases a <;> (simp [mkStk, cmpTM]; try rfl)
  · simp [mkStk, cmpTM]

private lemma haltList_cmpTM (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (s : List Bool) :
    ⟨none, initS M, mkStk M [] [] [] [] s (fun _ => [])⟩ = haltList (cmpTM M) s := by
  unfold haltList
  apply congrArg (TM2.Cfg.mk _ _)
  funext k
  rcases k with a | k
  · cases a <;> (simp [mkStk, cmpTM]; try rfl)
  · simp [mkStk, cmpTM]

/-- Lift a configuration of `M` into Phase 3 while preserving `midLst` on stack `mid`. -/
private def liftCfg (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (midLst : List Bool) (c : M.tm.Cfg) : (cmpTM M).Cfg where
  l := match c.l with
       | some l => some (Sum.inr l)
       | none => some (Sum.inl .revOut)
  var := (c.var, 0, none, none, none)
  stk := mkStk M [] [] midLst [] [] c.stk

private lemma stepAux_liftStmt (M : TM2ComputableInPolyTime encodeInverterInput id A)
    [d : DecidableEq (CmpK M)] (midLst : List Bool)
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k)) :
    @TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) d
        (liftStmt M q) (v, 0, none, none, none) (mkStk M [] [] midLst [] [] S) =
      liftCfg M midLst (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, mkStk]
    rw [mkStk_update_M (d := d)]
    exact ih v (update S k (f v :: S k))
  | peek k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, mkStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    dsimp only [liftStmt, TM2.stepAux, mkStk]
    rw [mkStk_update_M (d := d)]
    exact ih (f v (S k).head?) (update S k (S k).tail)
  | load f q ih =>
    dsimp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih1 ih2 =>
    dsimp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih2 v S
    · exact ih1 v S
  | goto f => rfl
  | halt => rfl

private lemma phase3_iter (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (midLst : List Bool) (t : ℕ) (c c' : M.tm.Cfg)
    (h : (flip bind M.tm.step)^[t] (some c) = some c') :
    (flip bind (cmpTM M).step)^[t] (some (liftCfg M midLst c)) = some (liftCfg M midLst c') := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
    exact congrArg (liftCfg M midLst) h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c with ⟨l, v, S⟩
    cases l with
    | none =>
      have hstep : flip bind M.tm.step (some ⟨none, v, S⟩) = none := rfl
      rw [hstep] at h
      have hnone : ∀ k, (flip bind M.tm.step)^[k] none = none := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
      rw [hnone] at h; cases h
    | some lbl =>
      have h1 : flip bind M.tm.step (some ⟨some lbl, v, S⟩) =
          some (TM2.stepAux (M.tm.m lbl) v S) := rfl
      have h2 : flip bind (cmpTM M).step (some (liftCfg M midLst ⟨some lbl, v, S⟩)) =
          some (liftCfg M midLst (TM2.stepAux (M.tm.m lbl) v S)) :=
        congrArg some (stepAux_liftStmt M (d := (cmpTM M).kDecidableEq) midLst (M.tm.m lbl) v S)
      rw [h1] at h
      rw [h2]
      exact ih (TM2.stepAux (M.tm.m lbl) v S) h

/-! ### Phase 1: `scan` step and iteration lemmas -/

private lemma scan_some_nonmid_iter (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (ph : Fin 3) (hph : ph ≠ 1) (L : List Bool) (rest acc : List (Option Bool))
    (midLst : List Bool) :
    (flip bind (cmpTM M).step)^[L.length]
      (some ⟨some (Sum.inl .scan), phaseS M ph,
        mkStk M (L.map some ++ rest) acc midLst [] [] (fun _ => [])⟩) =
    some ⟨some (Sum.inl .scan), phaseS M ph,
      mkStk M rest ((L.map some).reverse ++ acc) midLst [] [] (fun _ => [])⟩ := by
  induction L generalizing acc with
  | nil =>
    simp
  | cons b L ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : flip bind (cmpTM M).step
        (some ⟨some (Sum.inl .scan), phaseS M ph,
          mkStk M ((b :: L).map some ++ rest) acc midLst [] [] (fun _ => [])⟩) =
        some ⟨some (Sum.inl .scan), phaseS M ph,
          mkStk M (L.map some ++ rest) (some b :: acc) midLst [] [] (fun _ => [])⟩ := by
      change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
        (scanStmt M) (phaseS M ph)
        (mkStk M ((b :: L).map some ++ rest) acc midLst [] [] (fun _ => []))) = _
      dsimp only [scanStmt, TM2.stepAux, mkStk]
      simp only [List.map_cons, List.cons_append, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some, decide_eq_false hph, Bool.cond_false]
      rw [mkStk_update_inp (d := (cmpTM M).kDecidableEq),
        mkStk_update_tmp (d := (cmpTM M).kDecidableEq)]
      rfl
    rw [hstep]
    simpa [List.map_cons, List.reverse_cons, List.append_assoc] using ih (some b :: acc)

private lemma scan_some_mid_iter (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (L : List Bool) (rest acc : List (Option Bool)) (midAcc : List Bool) :
    (flip bind (cmpTM M).step)^[L.length]
      (some ⟨some (Sum.inl .scan), phaseS M 1,
        mkStk M (L.map some ++ rest) acc midAcc [] [] (fun _ => [])⟩) =
    some ⟨some (Sum.inl .scan), phaseS M 1,
      mkStk M rest ((L.map some).reverse ++ acc) (L.reverse ++ midAcc) [] [] (fun _ => [])⟩ := by
  induction L generalizing acc midAcc with
  | nil =>
    simp
  | cons b L ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep : flip bind (cmpTM M).step
        (some ⟨some (Sum.inl .scan), phaseS M 1,
          mkStk M ((b :: L).map some ++ rest) acc midAcc [] [] (fun _ => [])⟩) =
        some ⟨some (Sum.inl .scan), phaseS M 1,
          mkStk M (L.map some ++ rest) (some b :: acc) (b :: midAcc) [] [] (fun _ => [])⟩ := by
      change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
        (scanStmt M) (phaseS M 1)
        (mkStk M ((b :: L).map some ++ rest) acc midAcc [] [] (fun _ => []))) = _
      dsimp only [scanStmt, TM2.stepAux, mkStk]
      simp only [List.map_cons, List.cons_append, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some, decide_true]
      rw [mkStk_update_inp (d := (cmpTM M).kDecidableEq),
        mkStk_update_tmp (d := (cmpTM M).kDecidableEq),
        mkStk_update_mid (d := (cmpTM M).kDecidableEq)]
      rfl
    rw [hstep]
    simpa [List.map_cons, List.reverse_cons, List.append_assoc] using ih (some b :: acc) (b :: midAcc)

private lemma scan_sep_step (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (ph : Fin 3) (rest acc : List (Option Bool)) (midLst : List Bool) :
    (flip bind (cmpTM M).step)^[1]
      (some ⟨some (Sum.inl .scan), phaseS M ph,
        mkStk M (none :: rest) acc midLst [] [] (fun _ => [])⟩) =
    some ⟨some (Sum.inl .scan), phaseS M (if ph = 0 then (1 : Fin 3) else (2 : Fin 3)),
      mkStk M rest (none :: acc) midLst [] [] (fun _ => [])⟩ := by
  rw [Function.iterate_one]
  change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
    (scanStmt M) (phaseS M ph)
    (mkStk M (none :: rest) acc midLst [] [] (fun _ => []))) = _
  dsimp only [scanStmt, TM2.stepAux, mkStk]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Option.isSome_none,
    Bool.cond_true, Bool.cond_false, Option.getD_some]
  rw [mkStk_update_inp (d := (cmpTM M).kDecidableEq),
    mkStk_update_tmp (d := (cmpTM M).kDecidableEq)]
  rfl

private lemma scan_nil_step (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (ph : Fin 3) (acc : List (Option Bool)) (midLst : List Bool) :
    (flip bind (cmpTM M).step)^[1]
      (some ⟨some (Sum.inl .scan), phaseS M ph,
        mkStk M [] acc midLst [] [] (fun _ => [])⟩) =
    some ⟨some (Sum.inl .restore), initS M,
      mkStk M [] acc midLst [] [] (fun _ => [])⟩ := by
  rw [Function.iterate_one]
  change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
    (scanStmt M) (phaseS M ph)
    (mkStk M [] acc midLst [] [] (fun _ => []))) = _
  dsimp only [scanStmt, TM2.stepAux, mkStk]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [mkStk_update_inp (d := (cmpTM M).kDecidableEq)]
  rfl

/-- Full Phase 1 (`scan`) on `encodeInverterInput (n, y, r)`. -/
private def scan_full (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (z : ℕ × List Bool × List Bool) :
    EvalsTo (cmpTM M).step
      (initList (cmpTM M) (encodeInverterInput z))
      (some ⟨some (Sum.inl .restore), initS M,
        mkStk M [] (encodeInverterInput z).reverse z.2.1.reverse [] [] (fun _ => [])⟩) := by
  rcases z with ⟨n, y, r⟩
  let u : List Bool := List.replicate n true
  have hu : u.map some = List.replicate n (some true) := by
    simp [u]
  have henc : encodeInverterInput (n, y, r) =
      u.map some ++ (none :: (y.map some ++ (none :: r.map some))) := by
    simp [encodeInverterInput, hu, List.append_assoc]
  let c0 : (cmpTM M).Cfg := initList (cmpTM M) (encodeInverterInput (n, y, r))
  let c1 : (cmpTM M).Cfg := ⟨some (Sum.inl .scan), phaseS M 0,
    mkStk M (none :: (y.map some ++ (none :: r.map some))) (u.map some).reverse [] [] [] (fun _ => [])⟩
  let c2 : (cmpTM M).Cfg := ⟨some (Sum.inl .scan), phaseS M 1,
    mkStk M (y.map some ++ (none :: r.map some)) (none :: (u.map some).reverse) [] [] [] (fun _ => [])⟩
  let c3 : (cmpTM M).Cfg := ⟨some (Sum.inl .scan), phaseS M 1,
    mkStk M (none :: r.map some) ((y.map some).reverse ++ (none :: (u.map some).reverse))
      y.reverse [] [] (fun _ => [])⟩
  let c4 : (cmpTM M).Cfg := ⟨some (Sum.inl .scan), phaseS M 2,
    mkStk M (r.map some) (none :: ((y.map some).reverse ++ (none :: (u.map some).reverse)))
      y.reverse [] [] (fun _ => [])⟩
  let c5 : (cmpTM M).Cfg := ⟨some (Sum.inl .scan), phaseS M 2,
    mkStk M [] ((r.map some).reverse ++ (none :: ((y.map some).reverse ++ (none :: (u.map some).reverse))))
      y.reverse [] [] (fun _ => [])⟩
  let c6 : (cmpTM M).Cfg := ⟨some (Sum.inl .restore), initS M,
    mkStk M [] (encodeInverterInput (n, y, r)).reverse y.reverse [] [] (fun _ => [])⟩
  have hrev :
      (r.map some).reverse ++ (none :: ((y.map some).reverse ++ (none :: (u.map some).reverse))) =
        (encodeInverterInput (n, y, r)).reverse := by
    rw [henc]
    simp [List.reverse_append, List.append_assoc]
  let s1 : EvalsTo (cmpTM M).step c0 (some c1) :=
    ⟨u.length, by
      dsimp only [c0, c1]
      rw [initList_cmpTM, henc]
      simpa using scan_some_nonmid_iter M 0 (by decide) u
        (none :: (y.map some ++ (none :: r.map some))) [] []⟩
  let s2 : EvalsTo (cmpTM M).step c1 (some c2) :=
    ⟨1, by
      simpa [c1, c2] using scan_sep_step M 0
        (y.map some ++ (none :: r.map some)) (u.map some).reverse []⟩
  let s3 : EvalsTo (cmpTM M).step c2 (some c3) :=
    ⟨y.length, by
      simpa [c2, c3] using scan_some_mid_iter M y
        (none :: r.map some) (none :: (u.map some).reverse) []⟩
  let s4 : EvalsTo (cmpTM M).step c3 (some c4) :=
    ⟨1, by
      have hp := scan_sep_step M 1 (r.map some)
        ((y.map some).reverse ++ (none :: (u.map some).reverse)) y.reverse
      simpa [c3, c4] using hp⟩
  let s5 : EvalsTo (cmpTM M).step c4 (some c5) :=
    ⟨r.length, by
      simpa [c4, c5] using scan_some_nonmid_iter M 2 (by decide) r []
        (none :: ((y.map some).reverse ++ (none :: (u.map some).reverse))) y.reverse⟩
  let s6 : EvalsTo (cmpTM M).step c5 (some c6) :=
    ⟨1, by
      have hp := scan_nil_step M 2
        ((r.map some).reverse ++ (none :: ((y.map some).reverse ++ (none :: (u.map some).reverse))))
        y.reverse
      exact hp.trans (congrArg some (by dsimp only [c6]; rw [hrev]))⟩
  exact EvalsTo.trans (cmpTM M).step _ _ _
    (EvalsTo.trans (cmpTM M).step _ _ _
      (EvalsTo.trans (cmpTM M).step _ _ _
        (EvalsTo.trans (cmpTM M).step _ _ _
          (EvalsTo.trans (cmpTM M).step _ _ _ s1 s2) s3) s4) s5) s6

private lemma scan_full_steps (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (z : ℕ × List Bool × List Bool) :
    (scan_full M z).steps = (encodeInverterInput z).length + 1 := by
  rcases z with ⟨n, y, r⟩
  dsimp only [scan_full, EvalsTo.trans]
  simp only [encodeInverterInput, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, List.length_map]
  omega

/-! ### Phase 2: `restore` iteration lemma -/

private lemma restore_iter (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (L acc : List (Option Bool)) (midLst : List Bool) :
    (flip bind (cmpTM M).step)^[L.length + 1]
      (some ⟨some (Sum.inl .restore), initS M,
        mkStk M [] L midLst [] [] (singleStkIn M (acc.map M.inputAlphabet.symm))⟩) =
    some ⟨some (Sum.inr M.tm.main), initS M,
      mkStk M [] [] midLst [] []
        (singleStkIn M ((L.reverse ++ acc).map M.inputAlphabet.symm))⟩ := by
  induction L generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hstep : flip bind (cmpTM M).step
        (some ⟨some (Sum.inl .restore), initS M,
          mkStk M [] [] midLst [] [] (singleStkIn M (acc.map M.inputAlphabet.symm))⟩) =
        some ⟨some (Sum.inr M.tm.main), initS M,
          mkStk M [] [] midLst [] [] (singleStkIn M (acc.map M.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
        (restoreStmt M) (initS M)
        (mkStk M [] [] midLst [] [] (singleStkIn M (acc.map M.inputAlphabet.symm)))) = _
      dsimp only [restoreStmt, TM2.stepAux, mkStk]
      simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
      rw [mkStk_update_tmp (d := (cmpTM M).kDecidableEq)]
      rfl
    simpa [List.reverse_nil, List.nil_append] using hstep
  | cons x L ih =>
    have hlen : (x :: L).length + 1 = (L.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (cmpTM M).step
        (some ⟨some (Sum.inl .restore), initS M,
          mkStk M [] (x :: L) midLst [] [] (singleStkIn M (acc.map M.inputAlphabet.symm))⟩) =
        some ⟨some (Sum.inl .restore), initS M,
          mkStk M [] L midLst [] [] (singleStkIn M ((x :: acc).map M.inputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
        (restoreStmt M) (initS M)
        (mkStk M [] (x :: L) midLst [] [] (singleStkIn M (acc.map M.inputAlphabet.symm)))) = _
      dsimp only [restoreStmt, TM2.stepAux, mkStk]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      rw [mkStk_update_tmp (d := (cmpTM M).kDecidableEq)]
      dsimp only [mkStk]
      rw [singleStkIn_self, mkStk_update_M (d := (cmpTM M).kDecidableEq), singleStkIn_update]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: acc)

/-! ### Phase 4: `revOut` iteration lemma -/

private lemma revOut_iter (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (L acc midLst : List Bool) :
    (flip bind (cmpTM M).step)^[L.length + 1]
      (some ⟨some (Sum.inl .revOut), initS M,
        mkStk M [] [] midLst acc [] (singleStkOut M (L.map M.outputAlphabet.symm))⟩) =
    some ⟨some (Sum.inl .cmp), initS M,
      mkStk M [] [] midLst (L.reverse ++ acc) [] (fun _ => [])⟩ := by
  induction L generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hstep : flip bind (cmpTM M).step
        (some ⟨some (Sum.inl .revOut), initS M,
          mkStk M [] [] midLst acc [] (singleStkOut M [])⟩) =
        some ⟨some (Sum.inl .cmp), initS M,
          mkStk M [] [] midLst acc [] (fun _ => [])⟩ := by
      change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
        (revOutStmt M) (initS M)
        (mkStk M [] [] midLst acc [] (singleStkOut M []))) = _
      dsimp only [revOutStmt, TM2.stepAux, mkStk]
      rw [singleStkOut_self]
      simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
        Bool.cond_false]
      rw [mkStk_update_M (d := (cmpTM M).kDecidableEq), singleStkOut_update, singleStkOut_nil]
      rfl
    simpa [List.reverse_nil, List.nil_append] using hstep
  | cons b L ih =>
    have hlen : (b :: L).length + 1 = (L.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (cmpTM M).step
        (some ⟨some (Sum.inl .revOut), initS M,
          mkStk M [] [] midLst acc [] (singleStkOut M ((b :: L).map M.outputAlphabet.symm))⟩) =
        some ⟨some (Sum.inl .revOut), initS M,
          mkStk M [] [] midLst (b :: acc) [] (singleStkOut M (L.map M.outputAlphabet.symm))⟩ := by
      change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
        (revOutStmt M) (initS M)
        (mkStk M [] [] midLst acc [] (singleStkOut M ((b :: L).map M.outputAlphabet.symm)))) = _
      dsimp only [revOutStmt, TM2.stepAux, mkStk]
      rw [singleStkOut_self]
      simp only [List.map_cons, List.head?_cons, List.tail_cons, Option.map_some,
        Option.isSome_some, Bool.cond_true, Option.getD_some]
      rw [Equiv.apply_symm_apply, mkStk_update_M (d := (cmpTM M).kDecidableEq),
        singleStkOut_update, mkStk_update_out (d := (cmpTM M).kDecidableEq)]
      rfl
    rw [hstep]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)

/-! ### Phase 5 & 6: `drainOut`, `drainMid`, and `cmp` iteration lemmas -/

private lemma drainOut_iter (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (u v : List Bool) :
    (flip bind (cmpTM M).step)^[u.length + 1]
      (some ⟨some (Sum.inl .drainOut), initS M,
        mkStk M [] [] v u [] (fun _ => [])⟩) =
    some ⟨some (Sum.inl .drainMid), initS M,
      mkStk M [] [] v [] [] (fun _ => [])⟩ := by
  induction u with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
      (drainOutStmt M) (initS M) (mkStk M [] [] v [] [] (fun _ => []))) = _
    dsimp only [drainOutStmt, TM2.stepAux, mkStk]
    simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
    rw [mkStk_update_out (d := (cmpTM M).kDecidableEq)]
    rfl
  | cons a u ih =>
    have hlen : (a :: u).length + 1 = (u.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (cmpTM M).step
        (some ⟨some (Sum.inl .drainOut), initS M,
          mkStk M [] [] v (a :: u) [] (fun _ => [])⟩) =
        some ⟨some (Sum.inl .drainOut), initS M,
          mkStk M [] [] v u [] (fun _ => [])⟩ := by
      change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
        (drainOutStmt M) (initS M) (mkStk M [] [] v (a :: u) [] (fun _ => []))) = _
      dsimp only [drainOutStmt, TM2.stepAux, mkStk]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
      rw [mkStk_update_out (d := (cmpTM M).kDecidableEq)]
      rfl
    rw [hstep]
    exact ih

private lemma drainMid_iter (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (v : List Bool) :
    (flip bind (cmpTM M).step)^[v.length + 1]
      (some ⟨some (Sum.inl .drainMid), initS M,
        mkStk M [] [] v [] [] (fun _ => [])⟩) =
    some (haltList (cmpTM M) [false]) := by
  induction v with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    have hstep : flip bind (cmpTM M).step
        (some ⟨some (Sum.inl .drainMid), initS M,
          mkStk M [] [] [] [] [] (fun _ => [])⟩) =
        some ⟨none, initS M, mkStk M [] [] [] [] [false] (fun _ => [])⟩ := by
      change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
        (drainMidStmt M) (initS M) (mkStk M [] [] [] [] [] (fun _ => []))) = _
      dsimp only [drainMidStmt, TM2.stepAux, mkStk]
      simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
      rw [mkStk_update_mid (d := (cmpTM M).kDecidableEq),
        mkStk_update_res (d := (cmpTM M).kDecidableEq)]
      rfl
    exact hstep.trans (congrArg some (haltList_cmpTM M [false]))
  | cons b v ih =>
    have hlen : (b :: v).length + 1 = (v.length + 1) + 1 := by simp
    rw [hlen, Function.iterate_succ_apply]
    have hstep : flip bind (cmpTM M).step
        (some ⟨some (Sum.inl .drainMid), initS M,
          mkStk M [] [] (b :: v) [] [] (fun _ => [])⟩) =
        some ⟨some (Sum.inl .drainMid), initS M,
          mkStk M [] [] v [] [] (fun _ => [])⟩ := by
      change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
        (drainMidStmt M) (initS M) (mkStk M [] [] (b :: v) [] [] (fun _ => []))) = _
      dsimp only [drainMidStmt, TM2.stepAux, mkStk]
      simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
      rw [mkStk_update_mid (d := (cmpTM M).kDecidableEq)]
      rfl
    rw [hstep]
    exact ih

private lemma drain_both (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (u v : List Bool) :
    (flip bind (cmpTM M).step)^[(v.length + 1) + (u.length + 1)]
      (some ⟨some (Sum.inl .drainOut), initS M,
        mkStk M [] [] v u [] (fun _ => [])⟩) =
    some (haltList (cmpTM M) [false]) := by
  rw [Function.iterate_add_apply, drainOut_iter, drainMid_iter]

/-- Phase 5+6: compares `u` (on `out`) and `v` (on `mid`), halting with `[decide (u = v)]`. -/
private lemma cmp_iter (M : TM2ComputableInPolyTime encodeInverterInput id A)
    (u v : List Bool) :
    ∃ t, t ≤ u.length + v.length + 3 ∧
      (flip bind (cmpTM M).step)^[t]
        (some ⟨some (Sum.inl .cmp), initS M, mkStk M [] [] v u [] (fun _ => [])⟩) =
      some (haltList (cmpTM M) [decide (u = v)]) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      refine ⟨1, by simp, ?_⟩
      rw [Function.iterate_one]
      have hstep : flip bind (cmpTM M).step
          (some ⟨some (Sum.inl .cmp), initS M, mkStk M [] [] [] [] [] (fun _ => [])⟩) =
          some ⟨none, initS M, mkStk M [] [] [] [] [true] (fun _ => [])⟩ := by
        change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
          (cmpStmt M) (initS M) (mkStk M [] [] [] [] [] (fun _ => []))) = _
        dsimp only [cmpStmt, TM2.stepAux, mkStk]
        rw [mkStk_update_out (d := (cmpTM M).kDecidableEq)]
        simp only [mkStk, List.head?_nil, List.tail_nil, optBoolEq, Bool.cond_true,
          Option.isSome_none, Bool.cond_false]
        rw [mkStk_update_mid (d := (cmpTM M).kDecidableEq),
          mkStk_update_res (d := (cmpTM M).kDecidableEq)]
        rfl
      exact hstep.trans (congrArg some (haltList_cmpTM M [true]))
    | cons b v =>
      refine ⟨((v.length + 1) + 1) + 1, by simp, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : flip bind (cmpTM M).step
          (some ⟨some (Sum.inl .cmp), initS M, mkStk M [] [] (b :: v) [] [] (fun _ => [])⟩) =
          some ⟨some (Sum.inl .drainOut), initS M, mkStk M [] [] v [] [] (fun _ => [])⟩ := by
        change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
          (cmpStmt M) (initS M) (mkStk M [] [] (b :: v) [] [] (fun _ => []))) = _
        dsimp only [cmpStmt, TM2.stepAux, mkStk]
        rw [mkStk_update_out (d := (cmpTM M).kDecidableEq)]
        simp only [mkStk, List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
          optBoolEq, Bool.cond_false]
        rw [mkStk_update_mid (d := (cmpTM M).kDecidableEq)]
        rfl
      rw [hstep]
      simpa using drain_both M [] v
  | cons a u ih =>
    cases v with
    | nil =>
      refine ⟨(1 + (u.length + 1)) + 1, by simp; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : flip bind (cmpTM M).step
          (some ⟨some (Sum.inl .cmp), initS M, mkStk M [] [] [] (a :: u) [] (fun _ => [])⟩) =
          some ⟨some (Sum.inl .drainOut), initS M, mkStk M [] [] [] u [] (fun _ => [])⟩ := by
        change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
          (cmpStmt M) (initS M) (mkStk M [] [] [] (a :: u) [] (fun _ => []))) = _
        dsimp only [cmpStmt, TM2.stepAux, mkStk]
        rw [mkStk_update_out (d := (cmpTM M).kDecidableEq)]
        simp only [mkStk, List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
          optBoolEq, Bool.cond_false]
        rw [mkStk_update_mid (d := (cmpTM M).kDecidableEq)]
        rfl
      rw [hstep]
      simpa using drain_both M u []
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        obtain ⟨t, ht, hrun⟩ := ih v
        refine ⟨t + 1, by simp; omega, ?_⟩
        rw [Function.iterate_succ_apply]
        have hbeq : optBoolEq (some a) (some a) = true := by cases a <;> rfl
        have hstep : flip bind (cmpTM M).step
            (some ⟨some (Sum.inl .cmp), initS M,
              mkStk M [] [] (a :: v) (a :: u) [] (fun _ => [])⟩) =
            some ⟨some (Sum.inl .cmp), initS M,
              mkStk M [] [] v u [] (fun _ => [])⟩ := by
          change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
            (cmpStmt M) (initS M) (mkStk M [] [] (a :: v) (a :: u) [] (fun _ => []))) = _
          dsimp only [cmpStmt, TM2.stepAux, mkStk]
          rw [mkStk_update_out (d := (cmpTM M).kDecidableEq)]
          simp only [mkStk, List.head?_cons, List.tail_cons, hbeq, Option.isSome_some,
            Bool.cond_true]
          rw [mkStk_update_mid (d := (cmpTM M).kDecidableEq)]
          rfl
        rw [hstep]
        simpa using hrun
      · refine ⟨((v.length + 1) + (u.length + 1)) + 1, by simp; omega, ?_⟩
        rw [Function.iterate_succ_apply]
        have hbeq : optBoolEq (some a) (some b) = false := by
          cases a <;> cases b <;> simp_all [optBoolEq]
        have hstep : flip bind (cmpTM M).step
            (some ⟨some (Sum.inl .cmp), initS M,
              mkStk M [] [] (b :: v) (a :: u) [] (fun _ => [])⟩) =
            some ⟨some (Sum.inl .drainOut), initS M,
              mkStk M [] [] v u [] (fun _ => [])⟩ := by
          change some (@TM2.stepAux (CmpK M) (cmpΓ M) (CmpΛ M) (Cmpσ M) (cmpTM M).kDecidableEq
            (cmpStmt M) (initS M) (mkStk M [] [] (b :: v) (a :: u) [] (fun _ => []))) = _
          dsimp only [cmpStmt, TM2.stepAux, mkStk]
          rw [mkStk_update_out (d := (cmpTM M).kDecidableEq)]
          simp only [mkStk, List.head?_cons, List.tail_cons, hbeq, Bool.cond_false]
          rw [mkStk_update_mid (d := (cmpTM M).kDecidableEq)]
          rfl
        rw [hstep]
        simpa [decide_eq_false hab] using drain_both M u v

/-- Full polynomial-time `FinTM2` computing `fun z => decide (A z = z.2.1)`. -/
private noncomputable def cmpComp
    (M : TM2ComputableInPolyTime encodeInverterInput id A) :
    TM2ComputableInPolyTime encodeInverterInput (fun b : Bool => [b])
      (fun z => decide (A z = z.2.1)) :=
  let C : ℕ := maxPush M.tm
  { tm := cmpTM M
    inputAlphabet := Equiv.refl (Option Bool)
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 5 * Polynomial.X + Polynomial.C 6 + Polynomial.C (2 * C + 1) * M.time
    outputsFun := fun z =>
      let hM := M.outputsFun z
      let inp := encodeInverterInput z
      let out := A z
      let mid := z.2.1
      let e1 : EvalsTo (cmpTM M).step
          (initList (cmpTM M) (List.map (Equiv.refl (Option Bool)).symm inp))
          (some ⟨some (Sum.inl .restore), initS M,
            mkStk M [] inp.reverse mid.reverse [] []
              (singleStkIn M (([] : List (Option Bool)).map M.inputAlphabet.symm))⟩) :=
        ⟨(scan_full M z).steps, by
          have hp := (scan_full M z).evals_in_steps
          have hlhs : List.map (Equiv.refl (Option Bool)).symm inp = inp := by simp
          have hrhs : singleStkIn M (([] : List (Option Bool)).map M.inputAlphabet.symm) =
              fun _ => [] := by simp [singleStkIn_nil]
          exact (congrArg (fun l : List (Option Bool) =>
              (flip bind (cmpTM M).step)^[(scan_full M z).steps] (some (initList (cmpTM M) l)))
              hlhs).trans
            (hp.trans (congrArg (fun S => some (⟨some (Sum.inl .restore), initS M,
              mkStk M [] inp.reverse mid.reverse [] [] S⟩ : (cmpTM M).Cfg)) hrhs.symm))⟩
      let e2 : EvalsTo (cmpTM M).step
          ⟨some (Sum.inl .restore), initS M,
            mkStk M [] inp.reverse mid.reverse [] []
              (singleStkIn M (([] : List (Option Bool)).map M.inputAlphabet.symm))⟩
          (some (liftCfg M mid.reverse (initList M.tm (List.map M.inputAlphabet.symm inp)))) :=
        ⟨inp.length + 1, by
          have hp := restore_iter M inp.reverse [] mid.reverse
          rw [List.length_reverse] at hp
          have hgoal :
              (⟨some (Sum.inr M.tm.main), initS M,
                mkStk M [] [] mid.reverse [] []
                  (singleStkIn M ((inp.reverse.reverse ++ []).map M.inputAlphabet.symm))⟩ :
                (cmpTM M).Cfg) =
              liftCfg M mid.reverse (initList M.tm (List.map M.inputAlphabet.symm inp)) := by
            simp only [List.reverse_reverse, List.append_nil]
            rfl
          exact hp.trans (congrArg some hgoal)⟩
      let e3 : EvalsTo (cmpTM M).step
          (liftCfg M mid.reverse (initList M.tm (List.map M.inputAlphabet.symm inp)))
          (some ⟨some (Sum.inl .revOut), initS M,
            mkStk M [] [] mid.reverse [] []
              (singleStkOut M (out.map M.outputAlphabet.symm))⟩) :=
        ⟨hM.steps, by
          exact phase3_iter M mid.reverse hM.steps
            (initList M.tm (List.map M.inputAlphabet.symm inp))
            (haltList M.tm (List.map M.outputAlphabet.symm out)) hM.evals_in_steps⟩
      let e4 : EvalsTo (cmpTM M).step
          ⟨some (Sum.inl .revOut), initS M,
            mkStk M [] [] mid.reverse [] []
              (singleStkOut M (out.map M.outputAlphabet.symm))⟩
          (some ⟨some (Sum.inl .cmp), initS M,
            mkStk M [] [] mid.reverse out.reverse [] (fun _ => [])⟩) :=
        ⟨out.length + 1, by
          have hp := revOut_iter M out [] mid.reverse
          simpa using hp⟩
      let hcmp := cmp_iter M out.reverse mid.reverse
      let e5 : EvalsTo (cmpTM M).step
          ⟨some (Sum.inl .cmp), initS M,
            mkStk M [] [] mid.reverse out.reverse [] (fun _ => [])⟩
          (some (haltList (cmpTM M)
            (List.map (Equiv.refl Bool).symm [decide (out = mid)]))) :=
        ⟨hcmp.choose, by
          have hp := hcmp.choose_spec.2
          have hdec : decide (out.reverse = mid.reverse) = decide (out = mid) := by
            simp [List.reverse_inj]
          exact hp.trans (congrArg (fun b => some (haltList (cmpTM M) [b])) hdec)⟩
      let e12 := EvalsTo.trans (cmpTM M).step _ _ _ e1 e2
      let e123 := EvalsTo.trans (cmpTM M).step _ _ _ e12 e3
      let e1234 := EvalsTo.trans (cmpTM M).step _ _ _ e123 e4
      let eAll := EvalsTo.trans (cmpTM M).step _ _ _ e1234 e5
      { toEvalsTo := eAll
        steps_le_m := by
          have hsteps : eAll.steps =
              hcmp.choose + ((out.length + 1) + (hM.steps + ((inp.length + 1) +
                (scan_full M z).steps))) := rfl
          have hscan : (scan_full M z).steps = inp.length + 1 := scan_full_steps M z
          rw [hsteps, hscan]
          have hcmp_le : hcmp.choose ≤ out.length + mid.length + 3 := by
            have hc := hcmp.choose_spec.1
            simpa [List.length_reverse] using hc
          have hout_le : out.length ≤ inp.length + M.time.eval inp.length * C := by
            have hbd := output_len_le M.tm
              (List.map M.inputAlphabet.symm inp)
              (List.map M.outputAlphabet.symm out)
              (M.time.eval inp.length) hM
            simpa [List.length_map, C] using hbd
          have hmid_le : mid.length ≤ inp.length := by
            rcases z with ⟨n, y, r⟩
            simp [inp, mid, encodeInverterInput]
            omega
          have hMle : hM.steps ≤ M.time.eval inp.length := hM.steps_le_m
          have hlin : (2 * C + 1) * M.time.eval inp.length =
              2 * (M.time.eval inp.length * C) + M.time.eval inp.length := by ring
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          change _ ≤ 5 * inp.length + 6 + (2 * C + 1) * M.time.eval inp.length
          rw [hlin]
          omega } }

end CmpMachine

end OWFCmp

theorem OMA.solution : OMA.R_wpc_one_way_functions_R3.H3 := by
  rintro A ⟨M⟩
  exact ⟨OWFCmp.cmpComp M⟩
