-- Credit: @longvvy
import OMAReductions.R_mo_395188_R1

namespace OMA.P_mo_395188_R1_H3

theorem main : OMA.R_mo_395188_R1.H3 := by
  intro β α hβ hα
  let k : ℕ := Nat.ceil β + 1
  have hk_pos : (0 : ℝ) < k := by positivity
  have hβ_lt : β < (2 : ℝ) ^ k := by
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) < (k : ℝ) := by dsimp [k]; push_cast; linarith
    have h3 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    linarith
  let a : ℕ := Nat.ceil α + 1
  have hα_lt : α < (a : ℝ) := lt_of_le_of_lt (Nat.le_ceil α) (by dsimp [a]; push_cast; linarith)
  let d : ℕ := a * (k + 1)
  refine ⟨d, 1, fun n hn => ?_⟩
  have hαn_pos : 0 < α ^ n := pow_pos hα n
  have h1 : β ^ (α ^ n) < ((2 : ℝ) ^ k) ^ (α ^ n) :=
    Real.rpow_lt_rpow hβ.le hβ_lt hαn_pos
  have h2 : ((2 : ℝ) ^ k) ^ (α ^ n) = (2 : ℝ) ^ ((k : ℝ) * α ^ n) := by
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h3 : (k : ℝ) * α ^ n < ((d ^ n : ℕ) : ℝ) := by
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ n := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ = ((k + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hk1 hn
    have hα_pow : α ^ n < (a : ℝ) ^ n := pow_lt_pow_left₀ hα_lt hα.le (by omega)
    have hmul : (k : ℝ) * α ^ n < ((k + 1 : ℕ) : ℝ) ^ n * (a : ℝ) ^ n :=
      mul_lt_mul' hk_le hα_pow (pow_nonneg hα.le n) (pow_pos (by positivity) n)
    calc (k : ℝ) * α ^ n
        < ((k + 1 : ℕ) : ℝ) ^ n * (a : ℝ) ^ n := hmul
      _ = ((a * (k + 1) : ℕ) : ℝ) ^ n := by rw [← mul_pow]; congr 1; push_cast; ring
      _ = ((d ^ n : ℕ) : ℝ) := by dsimp [d]; push_cast; rfl
  have h4 : (2 : ℝ) ^ ((k : ℝ) * α ^ n) < (2 : ℝ) ^ ((d ^ n : ℕ) : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h3
  have h5 : (2 : ℝ) ^ ((d ^ n : ℕ) : ℝ) = ((2 ^ (d ^ n) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; rfl
  linarith

end OMA.P_mo_395188_R1_H3

theorem OMA.solution : OMA.R_mo_395188_R1.H3 :=
  OMA.P_mo_395188_R1_H3.main
