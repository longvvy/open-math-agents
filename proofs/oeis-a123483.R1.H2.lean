-- Credit: @longvvy
import OMAReductions.R_oeis_a123483_R1

open OMA.S_oeis_a123483

private lemma state_unbounded {step : ℕ → ℕ}
    (hstep : ∀ M : ℕ, ∃ n : ℕ, M < step (n + 1)) :
    ∀ M : ℕ, ∃ n : ℕ, M < (state step n).1 := by
  intro M
  obtain ⟨n, hn⟩ := hstep M
  by_cases hcur : M < (state step n).1
  · exact ⟨n, hcur⟩
  · refine ⟨n + 1, ?_⟩
    have hnot : ¬ (step (n + 1) < (state step n).1) := by omega
    simp only [state, hnot, false_and, ↓reduceIte]
    omega

private lemma recaman_unbounded_succ : ∀ M : ℕ, ∃ n : ℕ, M < recaman (n + 1) := by
  intro M
  obtain ⟨n, hn⟩ := state_unbounded (step := id) (fun m => ⟨m, by simp⟩) M
  cases n with
  | zero =>
    simp [state] at hn
  | succ k =>
    exact ⟨k, hn⟩

theorem OMA.solution : OMA.R_oeis_a123483_R1.H2 :=
  state_unbounded recaman_unbounded_succ
