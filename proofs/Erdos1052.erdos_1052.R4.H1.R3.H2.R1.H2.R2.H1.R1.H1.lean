import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2_H1_R1

/-!
# Unitary Divisor Sum Expansion for Squarefree-Odd-Part Unitary Perfect Numbers

Every unitary perfect number `n` whose odd prime factors all occur with
multiplicity `1` must be even (`2 ∈ n.primeFactors`), since otherwise `σ*(n)`
would have too many factors of `2` (or `1 + p = 2 * p` for a single odd prime).
Splitting `n.primeFactors` at `2` gives `n = 2 ^ a * ∏ p ∈ S, p` with `0 < a`
and `(2 ^ a + 1) * ∏ p ∈ S, (p + 1) = 2 * n`.
-/

-- Credit: @longvvy

open scoped BigOperators

private lemma two_dvd_succ_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ e := by
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have hpow : (p ^ e) % 2 = 1 := by
    simp [Nat.pow_mod, hodd]
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2_H1_R1.H1 := by
  intro n hn hsq
  have hn0 : n ≠ 0 := hn.2.ne'
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hn0
  have h2dvd : 2 ∣ n := by
    by_contra hnot2
    have hne2 : ∀ p ∈ n.primeFactors, p ≠ 2 := by
      intro p hp hpeq
      subst hpeq
      exact hnot2 (Nat.dvd_of_mem_primeFactors hp)
    by_cases hcard0 : n.primeFactors.card = 0
    · rw [Finset.card_eq_zero.mp hcard0, Finset.prod_empty] at hbal
      omega
    · by_cases hcard1 : n.primeFactors.card = 1
      · obtain ⟨p, hpSet⟩ := Finset.card_eq_one.mp hcard1
        have hpMem : p ∈ n.primeFactors := by rw [hpSet]; exact Finset.mem_singleton_self p
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hpMem
        have hp2 : p ≠ 2 := hne2 p hpMem
        have h1 : 1 ≤ n.factorization p :=
          (hp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpMem)
        have hlt2 : n.factorization p < 2 := by
          by_contra hge2
          exact hsq p hp hp2 ((hp.pow_dvd_iff_le_factorization hn0).mpr (by omega))
        have heq1 : n.factorization p = 1 := by omega
        rw [hpSet, Finset.prod_singleton, heq1, pow_one] at hprod hbal
        rw [← hprod] at hbal
        have := hp.two_le
        omega
      · have hgt1 : 1 < n.primeFactors.card := by omega
        obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp hgt1
        have hp₁' : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁
        have hp₂' : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂
        have hd₁ : 2 ∣ 1 + p₁ ^ n.factorization p₁ :=
          two_dvd_succ_prime_pow hp₁' (hne2 p₁ hp₁)
        have hd₂ : 2 ∣ 1 + p₂ ^ n.factorization p₂ :=
          two_dvd_succ_prime_pow hp₂' (hne2 p₂ hp₂)
        have hp₂_erase : p₂ ∈ n.primeFactors.erase p₁ :=
          Finset.mem_erase.mpr ⟨hpne.symm, hp₂⟩
        have h4dvd : 4 ∣ 2 * n := by
          rw [← hbal, ← Finset.mul_prod_erase _ _ hp₁, ← Finset.mul_prod_erase _ _ hp₂_erase]
          have h4mul : (2 * 2 : ℕ) ∣
              (1 + p₁ ^ n.factorization p₁) * (1 + p₂ ^ n.factorization p₂) :=
            Nat.mul_dvd_mul hd₁ hd₂
          exact h4mul.trans (by rw [← mul_assoc]; exact dvd_mul_right _ _)
        obtain ⟨k, hk⟩ := h4dvd
        exact hnot2 ⟨k, by omega⟩
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have ha_pos : 0 < n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2dvd
  have hfac1 : ∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have h1 : 1 ≤ n.factorization p :=
      (hpP.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpmem)
    have hlt2 : n.factorization p < 2 := by
      by_contra hge2
      exact hsq p hpP hp2 ((hpP.pow_dvd_iff_le_factorization hn0).mpr (by omega))
    omega
  refine ⟨n.factorization 2, n.primeFactors.erase 2, ha_pos, ?_, ?_, ?_⟩
  · intro p hp
    have hpmem := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpmem.2, hpmem.1⟩
  · calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hprod.symm
      _ = 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
          rw [← Finset.mul_prod_erase _ _ h2mem]
      _ = 2 ^ n.factorization 2 * (n.primeFactors.erase 2).prod id := by
          congr 1
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [hfac1 p hp, pow_one, id]
  · calc (2 ^ n.factorization 2 + 1) * ∏ p ∈ n.primeFactors.erase 2, (p + 1)
        = (1 + 2 ^ n.factorization 2) *
            ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
          rw [add_comm 1 (2 ^ n.factorization 2)]
          congr 1
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [hfac1 p hp, pow_one, add_comm]
      _ = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
          rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
      _ = 2 * n := hbal
