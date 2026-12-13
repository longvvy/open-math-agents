import OMAReductions.R_oeis_a253897_R1

-- Step oeis-a253897.R1.H1: hypothesis H1 of reduction oeis-a253897.R1
-- Credit: @longvvy
-- H1 := (initialTerms 49).Perm (List.range' 1 50)

private def nextCert (L : List ℕ) (k : ℕ) : Bool :=
  let p := L.prod
  let s := L.sum
  decide (0 < k ∧ k ∉ L ∧ (s + k) ∣ (p * k)) &&
    (List.range k).all fun m => decide (m = 0 ∨ m ∈ L ∨ ¬ (s + m) ∣ (p * m))

private lemma next_eq_of_nextCert {L : List ℕ} {k : ℕ} (h : nextCert L k = true) :
    OMA.S_oeis_a253897.next L = k := by
  simp only [nextCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  rcases h with ⟨⟨hk_pos, hk_not, hk_dvd⟩, hmin⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨hk_pos, hk_not, hk_dvd⟩
  · refine le_csInf ⟨k, hk_pos, hk_not, hk_dvd⟩ ?_
    intro m ⟨hm_pos, hm_not, hm_dvd⟩
    by_contra hlt
    push Not at hlt
    rcases hmin m hlt with rfl | hmem | hndvd
    · exact Nat.lt_irrefl 0 hm_pos
    · exact hm_not hmem
    · exact hndvd hm_dvd

private def runCert (acc : List ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => nextCert acc k && runCert (acc ++ [k]) ks

private lemma iterate_eq_of_runCert :
    ∀ (ks : List ℕ) (acc : List ℕ), runCert acc ks = true →
      (fun l => l ++ [OMA.S_oeis_a253897.next l])^[ks.length] acc = acc ++ ks
  | [], acc, _ => by simp
  | k :: ks, acc, h => by
    simp only [runCert, Bool.and_eq_true] at h
    rcases h with ⟨hstep, hrest⟩
    rw [List.length_cons, Function.iterate_succ_apply, next_eq_of_nextCert hstep]
    simpa [List.append_assoc] using iterate_eq_of_runCert ks (acc ++ [k]) hrest

private lemma initialTerms_eq_iterate (n : ℕ) :
    OMA.S_oeis_a253897.initialTerms n =
      (fun l => l ++ [OMA.S_oeis_a253897.next l])^[n] [3] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [OMA.S_oeis_a253897.initialTerms, Function.iterate_succ_apply', ← ih]

private def tail49 : List ℕ :=
  [6, 9, 18, 12, 16, 8, 24, 32, 34, 30, 48, 15, 1, 14, 2, 17, 11, 20, 4, 26,
   7, 21, 22, 5, 27, 10, 13, 25, 40, 19, 28, 33, 37, 23, 42, 38, 44, 35, 31,
   41, 29, 46, 49, 39, 50, 36, 43, 47, 45]

theorem OMA.solution : OMA.R_oeis_a253897_R1.H1 := by
  have hcert : runCert [3] tail49 = true := by decide
  have hperm : ([3] ++ tail49).Perm (List.range' 1 50) := by decide
  have hlen : tail49.length = 49 := by decide
  have heq : OMA.S_oeis_a253897.initialTerms 49 = [3] ++ tail49 := by
    rw [initialTerms_eq_iterate, ← hlen]
    exact iterate_eq_of_runCert tail49 [3] hcert
  change (OMA.S_oeis_a253897.initialTerms 49).Perm (List.range' 1 50)
  rw [heq]
  exact hperm
