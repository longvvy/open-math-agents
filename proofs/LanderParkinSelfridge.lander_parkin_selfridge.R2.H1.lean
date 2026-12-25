import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R2
import Mathlib

-- Proof of LanderParkinSelfridge.lander_parkin_selfridge.R2.H1
-- Credit: @longvvy

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R2.H1 := by
  intro k n m x y hk hn hm hx hy hxy hs
  by_contra hlt
  have hlt' : n + m < k := Nat.lt_of_not_ge hlt
  have h11 : ∀ (hk0 : k ≠ 0) (hn1 : n = 1) (hm1 : m = 1), False := by
    intro hk0 hn1 hm1
    subst hn1 hm1
    simp only [Fin.sum_univ_one] at hs
    exact hxy 0 0 (Nat.pow_left_injective hk0 hs)
  have h21 : ∀ (hk4 : k = 4) (hn2 : n = 2) (hm1 : m = 1), False := by
    intro hk4 hn2 hm1
    subst hk4 hn2 hm1
    simp only [Fin.sum_univ_two, Fin.sum_univ_one] at hs
    exact fermatLastTheoremFour (x 0) (x 1) (y 0)
      (hx 0).ne' (hx 1).ne' (hy 0).ne' hs
  have h12 : ∀ (hk4 : k = 4) (hn1 : n = 1) (hm2 : m = 2), False := by
    intro hk4 hn1 hm2
    subst hk4 hn1 hm2
    simp only [Fin.sum_univ_one, Fin.sum_univ_two] at hs
    exact fermatLastTheoremFour (y 0) (y 1) (x 0)
      (hy 0).ne' (hy 1).ne' (hx 0).ne' hs.symm
  interval_cases k
  · omega
  · omega
  · omega
  · exact h11 (by omega) (by omega) (by omega)
  · rcases (by omega : (n = 1 ∧ m = 1) ∨ (n = 2 ∧ m = 1) ∨ (n = 1 ∧ m = 2)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h11 (by omega) rfl rfl
    · exact h21 rfl rfl rfl
    · exact h12 rfl rfl rfl
