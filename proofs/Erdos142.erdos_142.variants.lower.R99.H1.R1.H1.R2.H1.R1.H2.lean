import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2_H1_R1
import Mathlib

/-! A dyadic counting bound gives an inverse-square bound for the log-cube sum. -/

-- Credit: @longvvy

open Finset Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2_H1_R1.H2 := by
  intro D hD A hcount
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hlog : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum ((A.erase 0).image (Nat.log 2)) (fun _ _ => by positivity)) (by positivity))
  rw [← sum_erase A (a := 0) (by simp), ← sum_fiberwise_of_maps_to
    (fun _ hn => mem_image_of_mem (Nat.log 2) hn), Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  let B := (A.erase 0).filter fun n => Nat.log 2 n = j
  have sub : B ⊆ A ∩ Ico (2 ^ j) (2 ^ (j + 1)) := by
    intro n hn
    obtain ⟨herase, heq⟩ := mem_filter.mp hn
    obtain ⟨hne, ha⟩ := mem_erase.mp herase
    rw [← heq]
    exact mem_inter.mpr ⟨ha, mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hne,
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩⟩
  calc
    _ ≤ ∑ _n ∈ B, (((j : ℝ) + 1) * log 2) ^ 3 / (2 : ℝ) ^ j := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_inter.mp (sub hn)).2
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_pow j 2 (by decide)).trans hl
      refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (Real.log_nonneg hn1) ?_ 3)
        (by positivity) (by exact_mod_cast hl)
      have hu' : (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hu.le
      simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
        Real.log_le_log (zero_lt_one.trans_le hn1) hu'
    _ ≤ D * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 5 * ((((j : ℝ) + 1) * log 2) ^ 3 / 2 ^ j) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (le_trans (Nat.cast_le.mpr (card_le_card sub)) (hcount j)) (by positivity)
    _ = _ := by field_simp
