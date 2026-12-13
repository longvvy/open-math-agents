import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H3_R1

-- Credit: @longvvy

/-!
# Binary order contribution of Mersenne prime divisors

If `q > 3` is a prime with `ordCompl[2] (q + 1) = 1`, then `q + 1 = 2 ^ p` where
`p = Nat.log 2 (q + 1)` is prime. When `q ∣ n`, `q` divides `ordCompl[2] n`, so
`p = orderOf (2 : ZMod q)` divides the positive integer `orderOf (2 : ZMod (ordCompl[2] n))`.
-/

namespace OMA.Proof.Erdos1052_R2_H2_R10_H1_R2_H1_R2_H3_R1_H2

theorem solution_H2 : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H3_R1.H2 := by
  intro n q hn0 hq_prime hq3 hord hqn
  dsimp only
  set p := Nat.log 2 (q + 1)
  have hpow : q + 1 = 2 ^ p := by
    have hmul : 2 ^ padicValNat 2 (q + 1) * ordCompl[2] (q + 1) = q + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [hord, mul_one] at hmul
    have hlog : p = padicValNat 2 (q + 1) := by
      change Nat.log 2 (q + 1) = padicValNat 2 (q + 1)
      conv_lhs => rw [← hmul]
      exact Nat.log_pow (by norm_num) _
    rw [hlog, hmul]
  have hp2 : 2 ≤ p := by
    by_contra hlt
    have hle : p ≤ 1 := by omega
    have hle2 : 2 ^ p ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hp_prime : p.Prime := by
    by_contra hnp
    set d := p.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_ge2 : 2 ≤ d := hd_prime.two_le
    obtain ⟨k, hk⟩ := Nat.minFac_dvd p
    have hd_lt_p : d < p := by
      refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) ⟨k, hk⟩) ?_
      intro hdp
      exact hnp (hdp ▸ hd_prime)
    have hdvd_sub : 2 ^ d - 1 ∣ q := by
      have h1 : 2 ^ d - 1 ∣ (2 ^ d) ^ k - 1 ^ k := Nat.sub_dvd_pow_sub_pow (2 ^ d) 1 k
      rw [one_pow, ← pow_mul, ← hk, ← hpow, Nat.add_sub_cancel] at h1
      exact h1
    have hgt1 : 1 < 2 ^ d - 1 := by
      have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd_ge2
      omega
    have hltq : 2 ^ d - 1 < q := by
      have : 2 ^ d < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) hd_lt_p
      omega
    rcases hq_prime.eq_one_or_self_of_dvd (2 ^ d - 1) hdvd_sub with h | h <;> omega
  set m := ordCompl[2] n
  have hm_mul : 2 ^ padicValNat 2 n * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos ⟨2 ^ padicValNat 2 n, by rw [mul_comm, hm_mul]⟩ hn0
  have hqm : q ∣ m := by
    have hq_not_dvd_pow : ¬ q ∣ 2 ^ padicValNat 2 n := by
      intro hdiv
      have hq2 : q ∣ 2 := hq_prime.dvd_of_dvd_pow hdiv
      have : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2
      omega
    have hcop : Nat.Coprime q (2 ^ padicValNat 2 n) :=
      hq_prime.coprime_iff_not_dvd.mpr hq_not_dvd_pow
    rw [← hm_mul] at hqn
    exact hcop.dvd_of_dvd_mul_left hqn
  have hord_q : orderOf (2 : ZMod q) = p := by
    have h2p : (2 : ZMod q) ^ p = 1 := by
      have hnat : ((2 ^ p : ℕ) : ZMod q) = ((q + 1 : ℕ) : ZMod q) := by rw [← hpow]
      push_cast at hnat
      simp only [ZMod.natCast_self, zero_add] at hnat
      exact hnat
    have hdvd_p : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_iff_pow_eq_one.mpr h2p
    rcases hp_prime.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp_eq
    · exfalso
      have h21 : (2 : ZMod q) = 1 := by
        simpa [h1] using pow_orderOf_eq_one (2 : ZMod q)
      have hq1 : ((1 : ℕ) : ZMod q) = 0 := by
        calc
          ((1 : ℕ) : ZMod q) = (2 : ZMod q) - 1 := by norm_num
          _ = 0 := sub_eq_zero.mpr h21
      have hqdvd1 : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp hq1
      have : q ≤ 1 := Nat.le_of_dvd (by norm_num) hqdvd1
      omega
    · exact hp_eq
  have hcop2m : Nat.Coprime 2 m := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hn0.ne'
  have hord_m_pos : orderOf (2 : ZMod m) ≠ 0 := by
    have htot_pos : 0 < m.totient := Nat.totient_pos.mpr hm_pos
    have hpow_tot : (2 : ZMod m) ^ m.totient = 1 := by
      have hmod : 2 ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient hcop2m
      simpa [← ZMod.natCast_eq_natCast_iff] using hmod
    have hdvd_tot : orderOf (2 : ZMod m) ∣ m.totient :=
      orderOf_dvd_iff_pow_eq_one.mpr hpow_tot
    exact ne_zero_of_dvd_ne_zero htot_pos.ne' hdvd_tot
  have hp_dvd_ordm : p ∣ orderOf (2 : ZMod m) := by
    rw [← hord_q, orderOf_dvd_iff_pow_eq_one]
    let f : ZMod m →+* ZMod q := ZMod.castHom hqm (ZMod q)
    have hf : f ((2 : ZMod m) ^ orderOf (2 : ZMod m)) = f 1 := by
      rw [pow_orderOf_eq_one]
    have h2m : f (2 : ZMod m) = (2 : ZMod q) := map_ofNat f 2
    rw [map_pow, map_one, h2m] at hf
    exact hf
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_ordm, hord_m_pos⟩, hpow⟩

end OMA.Proof.Erdos1052_R2_H2_R10_H1_R2_H1_R2_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H3_R1.H2 :=
  OMA.Proof.Erdos1052_R2_H2_R10_H1_R2_H1_R2_H3_R1_H2.solution_H2
