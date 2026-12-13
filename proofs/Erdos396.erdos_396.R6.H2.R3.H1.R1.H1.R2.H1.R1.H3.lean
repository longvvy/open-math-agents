import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2_H1_R1

/-! Proof of Erdos396.erdos_396.R6.H2.R3.H1.R1.H1.R2.H1.R1.H3. -/

-- Step Erdos396.erdos_396.R6.H2.R3.H1.R1.H1.R2.H1.R1.H3: hypothesis H3 of reduction Erdos396.erdos_396.R6.H2.R3.H1.R1.H1.R2.H1.R1
-- Credit: @longvvy

private lemma succ_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => decide
  | succ k ih =>
    rw [pow_succ']
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1_H1_R2_H1_R1.H3 := by
  classical
  intro u T D S hD hS
  have hswap : (∑ d ∈ D, (S.filter fun n => d ∣ n).card) =
      ∑ n ∈ S, (D.filter fun d => d ∣ n).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hper : ∀ n ∈ S, (D.filter fun d => d ∣ n).card ≤ 2 ^ u := by
    intro n hn
    obtain ⟨hn_pos, hn_lt⟩ := hS n hn
    have hn_ne : n ≠ 0 := hn_pos.ne'
    let P := n.primeFactors.filter (fun p => T < p ^ (u + 1))
    let m := ∏ p ∈ P, p ^ (n.factorization p)
    have hm_pos : 0 < m :=
      Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hm_dvd : m ∣ n := by
      have hfac := Nat.prod_factorization_pow_eq_self hn_ne
      conv_rhs => rw [← hfac]
      exact Finset.prod_dvd_prod_of_subset P n.primeFactors
        (fun p => p ^ (n.factorization p)) (Finset.filter_subset _ _)
    have hm_le : m ≤ n := Nat.le_of_dvd hn_pos hm_dvd
    have hsub : D.filter (fun d => d ∣ n) ⊆ m.divisors := by
      intro d hd
      obtain ⟨hdD, hdn⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd_pos, hd_prime⟩ := hD d hdD
      refine Nat.mem_divisors.mpr ⟨?_, hm_ne⟩
      refine (Nat.factorization_le_iff_dvd hd_pos.ne' hm_ne).mp (fun p => ?_)
      by_cases hdp : d.factorization p = 0
      · simp [hdp]
      · have hp_mem_d : p ∈ d.primeFactors :=
          Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hdp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem_d
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem_d
        have hp_big : T < p ^ (u + 1) := hd_prime p hp_prime hpd
        have hpn : p ∣ n := hpd.trans hdn
        have hpP : p ∈ P :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, hn_ne⟩, hp_big⟩
        have hpow_dvd : p ^ (n.factorization p) ∣ m :=
          Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q)) hpP
        have hpow_ne : p ^ (n.factorization p) ≠ 0 := (pow_pos hp_prime.pos _).ne'
        have hle1 : d.factorization p ≤ n.factorization p :=
          (Nat.factorization_le_iff_dvd hd_pos.ne' hn_ne).mpr hdn p
        have hle2 : n.factorization p ≤ m.factorization p := by
          have h := (Nat.factorization_le_iff_dvd hpow_ne hm_ne).mpr hpow_dvd p
          simpa [hp_prime.factorization_pow] using h
        exact hle1.trans hle2
    have hcard_le : (D.filter fun d => d ∣ n).card ≤ m.divisors.card :=
      Finset.card_le_card hsub
    have hm_pf_sub : m.primeFactors ⊆ P := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨q, hqP, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff (fun q => q ^ (n.factorization q))).mp hpm
      have hq_prime : q.Prime :=
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqP).1
      have hpeq : p = q :=
        (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
      exact hpeq ▸ hqP
    have hdiv_card : m.divisors.card ≤ 2 ^ (∑ p ∈ P, n.factorization p) := by
      rw [Nat.card_divisors hm_ne]
      calc
        ∏ p ∈ m.primeFactors, (m.factorization p + 1)
            ≤ ∏ p ∈ m.primeFactors, (n.factorization p + 1) := by
              refine Finset.prod_le_prod' fun p _ => ?_
              have hle : m.factorization p ≤ n.factorization p :=
                (Nat.factorization_le_iff_dvd hm_ne hn_ne).mpr hm_dvd p
              omega
        _ ≤ ∏ p ∈ P, (n.factorization p + 1) :=
              Finset.prod_le_prod_of_subset_of_one_le' hm_pf_sub (fun p _ _ => Nat.succ_pos _)
        _ ≤ ∏ p ∈ P, 2 ^ (n.factorization p) :=
              Finset.prod_le_prod' fun p _ => succ_le_two_pow (n.factorization p)
        _ = 2 ^ (∑ p ∈ P, n.factorization p) :=
              Finset.prod_pow_eq_pow_sum P (fun p => n.factorization p) 2
    have hsum_le : ∑ p ∈ P, n.factorization p ≤ u := by
      by_contra! hK
      have hT_pos : 0 < T := lt_trans hn_pos hn_lt
      have hpow1 : T ^ (u + 1) ≤ T ^ (∑ p ∈ P, n.factorization p) :=
        Nat.pow_le_pow_right hT_pos hK
      have hpow2 : T ^ (∑ p ∈ P, n.factorization p) ≤ m ^ (u + 1) := by
        rw [← Finset.prod_pow_eq_pow_sum P (fun p => n.factorization p) T]
        calc
          ∏ p ∈ P, T ^ (n.factorization p)
              ≤ ∏ p ∈ P, (p ^ (u + 1)) ^ (n.factorization p) := by
                refine Finset.prod_le_prod' fun p hp => ?_
                exact Nat.pow_le_pow_left (Finset.mem_filter.mp hp).2.le _
          _ = ∏ p ∈ P, (p ^ (n.factorization p)) ^ (u + 1) := by
                refine Finset.prod_congr rfl fun p _ => pow_right_comm p (u + 1) _
          _ = m ^ (u + 1) := by
                dsimp only [m]
                rw [Finset.prod_pow]
      have hpow3 : m ^ (u + 1) ≤ n ^ (u + 1) := Nat.pow_le_pow_left hm_le _
      have hpow4 : n ^ (u + 1) < T ^ (u + 1) :=
        Nat.pow_lt_pow_left hn_lt (Nat.succ_ne_zero u)
      omega
    exact hcard_le.trans (hdiv_card.trans (Nat.pow_le_pow_right (by decide) hsum_le))
  calc
    ∑ n ∈ S, (D.filter fun d => d ∣ n).card ≤ ∑ _n ∈ S, 2 ^ u := Finset.sum_le_sum hper
    _ = 2 ^ u * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
