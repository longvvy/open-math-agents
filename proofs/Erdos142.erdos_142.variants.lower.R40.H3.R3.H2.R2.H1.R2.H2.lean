import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R2
import Mathlib

-- Credit: @longvvy
/-!
# Proof of `Erdos142.erdos_142.variants.lower.R40.H3.R3.H2.R2.H1.R2.H2`

For `1 < b`, `0 < c`, `0 < ε`, and `m : ℕ`, write `Real.log (b ^ j) = j * Real.log b`
and set `a = c * (Real.log b) ^ ε > 0`. Picking `k = Nat.ceil (m / ε) + 1` gives
`(m : ℝ) + ε ≤ (k : ℝ) * ε`, so for `j ≥ 1` with `(a ^ k / k!) * (j : ℝ) ^ ε ≥ 1`
we have `(j : ℝ) ^ m ≤ (a * (j : ℝ) ^ ε) ^ k / k! ≤ Real.exp (a * (j : ℝ) ^ ε)`.
-/

open Filter Real

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R2.H2 := by
  intro b c ε hb hc hε m
  have hlogb : 0 < Real.log b := Real.log_pos hb
  set a : ℝ := c * (Real.log b) ^ ε
  have ha : 0 < a := mul_pos hc (Real.rpow_pos_of_pos hlogb ε)
  set k : ℕ := Nat.ceil ((m : ℝ) / ε) + 1
  have hk_ge : (m : ℝ) + ε ≤ (k : ℝ) * ε := by
    have hceil : (m : ℝ) / ε ≤ (Nat.ceil ((m : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have hk_eq : (k : ℝ) = (Nat.ceil ((m : ℝ) / ε) : ℝ) + 1 := by push_cast [k]; rfl
    have hdiv : (m : ℝ) / ε + 1 ≤ (k : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_right hdiv hε.le
    rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at hm
    exact hm
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hc_pos : 0 < a ^ k / (k.factorial : ℝ) := div_pos (pow_pos ha k) hfac_pos
  have htend_j : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htend_rpow : Tendsto (fun j : ℕ => (j : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp htend_j
  have htend_prod : Tendsto (fun j : ℕ => (a ^ k / (k.factorial : ℝ)) * (j : ℝ) ^ ε) atTop atTop :=
    htend_rpow.const_mul_atTop hc_pos
  filter_upwards [htend_j.eventually_ge_atTop (1 : ℝ), htend_prod.eventually_ge_atTop (1 : ℝ)]
    with j hj1 hjprod
  have hj_pos : (0 : ℝ) < (j : ℝ) := lt_of_lt_of_le zero_lt_one hj1
  have hx_eq : c * (Real.log (b ^ j)) ^ ε = a * (j : ℝ) ^ ε := by
    rw [Real.log_pow, Real.mul_rpow (Nat.cast_nonneg j) hlogb.le]
    dsimp [a]
    ring
  set x : ℝ := a * (j : ℝ) ^ ε
  have hx_nn : 0 ≤ x := mul_nonneg ha.le (Real.rpow_nonneg hj_pos.le ε)
  have hpow_le : (j : ℝ) ^ m ≤ x ^ k / (k.factorial : ℝ) := by
    have h1 : (j : ℝ) ^ (m : ℝ) ≤ (j : ℝ) ^ ((k : ℝ) * ε - ε) := by
      apply Real.rpow_le_rpow_of_exponent_le hj1
      linarith
    have hj_eps_pos : 0 < (j : ℝ) ^ ε := Real.rpow_pos_of_pos hj_pos ε
    have h2 : (j : ℝ) ^ ((k : ℝ) * ε - ε) * (j : ℝ) ^ ε = (j : ℝ) ^ ((k : ℝ) * ε) := by
      rw [← Real.rpow_add hj_pos, sub_add_cancel]
    have h3 : (j : ℝ) ^ ((k : ℝ) * ε) = ((j : ℝ) ^ ε) ^ k := by
      rw [mul_comm, Real.rpow_mul hj_pos.le, Real.rpow_natCast]
    have h4 : (j : ℝ) ^ m = (j : ℝ) ^ (m : ℝ) := (Real.rpow_natCast (j : ℝ) m).symm
    calc
      (j : ℝ) ^ m = (j : ℝ) ^ (m : ℝ) * 1 := by rw [h4, mul_one]
      _ ≤ (j : ℝ) ^ ((k : ℝ) * ε - ε) * ((a ^ k / (k.factorial : ℝ)) * (j : ℝ) ^ ε) :=
        mul_le_mul h1 hjprod zero_le_one (Real.rpow_nonneg hj_pos.le _)
      _ = (a ^ k / (k.factorial : ℝ)) * ((j : ℝ) ^ ((k : ℝ) * ε - ε) * (j : ℝ) ^ ε) := by ring
      _ = (a ^ k / (k.factorial : ℝ)) * ((j : ℝ) ^ ε) ^ k := by rw [h2, h3]
      _ = x ^ k / (k.factorial : ℝ) := by dsimp [x]; rw [mul_pow]; ring
  have hexp_ge : x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_nn k
  have hjm_le_exp : (j : ℝ) ^ m ≤ Real.exp x := hpow_le.trans hexp_ge
  have hneg : -c * (Real.log (b ^ j)) ^ ε = -x := by linarith [hx_eq]
  rw [hneg, Real.exp_neg]
  exact (inv_mul_le_iff₀ (Real.exp_pos x)).mpr (by simpa only [mul_one] using hjm_le_exp)
