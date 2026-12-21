import OMAReductions.R_wp_are_there_infinitely_many_giuga_numbers_R1
import Mathlib

-- Step wp-are-there-infinitely-many-giuga-numbers.R1.H1: Giuga numbers are the composite squarefree n with sum_{p | n} n/p = 1 (mod n)
-- Credit: @longvvy

/-!
If `p² ∣ n` then `p ∣ n / p`, contradicting `p ∣ n / p - 1`; so Giuga numbers are squarefree.
Modulo a prime `p ∣ n`, the Giuga sum `∑_{q ∣ n} n / q` is congruent to its `p`-term `n / p`
(every other term is a multiple of `p`).  For squarefree `n`, `n` is the product of its distinct
prime divisors, so the local congruences `n / p ≡ 1 (mod p)` assemble into `≡ 1 (mod n)`.
-/

namespace OMA.R_wp_are_there_infinitely_many_giuga_numbers_R1.Proofs

open scoped Nat

private lemma sum_modEq {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : n ≠ 0) :
    (∑ q ∈ n.primeFactors, n / q) ≡ n / p [MOD p] := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have h0 : (∑ q ∈ n.primeFactors.erase p, n / q) ≡ 0 [MOD p] := by
    apply (Nat.modEq_zero_iff_dvd).2
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hqne, hqmem⟩ := Finset.mem_erase.1 hq
    have hqp : q.Prime := (Nat.mem_primeFactors.1 hqmem).1
    have hqn : q ∣ n := (Nat.mem_primeFactors.1 hqmem).2.1
    have h3 : p ∣ q * (n / q) := by rw [Nat.mul_div_cancel' hqn]; exact hpn
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hqp).1 h).symm hqne
    · exact h
  simpa using Nat.ModEq.add_left (n / p) h0

private lemma one_le_sum {n : ℕ} (hn : 1 < n) : 1 ≤ ∑ q ∈ n.primeFactors, n / q := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by omega⟩
  calc 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    _ ≤ ∑ q ∈ n.primeFactors, n / q :=
      Finset.single_le_sum (f := fun q => n / q) (fun _ _ => Nat.zero_le _) hmem

private lemma giuga_iff (n : ℕ) :
    OMA.S_wp_are_there_infinitely_many_giuga_numbers.IsGiuga n ↔
      (1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ (∑ p ∈ n.primeFactors, n / p) ≡ 1 [MOD n]) := by
  unfold OMA.S_wp_are_there_infinitely_many_giuga_numbers.IsGiuga
    OMA.S_wp_are_there_infinitely_many_giuga_numbers.Composite
  constructor
  · rintro ⟨⟨h1, hnp⟩, h⟩
    have hn0 : n ≠ 0 := by omega
    have hsq : Squarefree n := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hpn : p ∣ n := (Dvd.intro _ rfl).trans hpp
      have h2 := h p hp hpn
      have h3 : p ∣ n / p := Nat.dvd_div_of_mul_dvd hpp
      have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
      have h4 : p ∣ n / p - (n / p - 1) := Nat.dvd_sub h3 h2
      rw [Nat.sub_sub_self hpos] at h4
      exact hp.one_lt.ne' (Nat.dvd_one.1 h4)
    refine ⟨h1, hnp, hsq, ?_⟩
    have hdvd : n ∣ (∑ q ∈ n.primeFactors, n / q) - 1 := by
      have key := Finset.prod_primes_dvd ((∑ q ∈ n.primeFactors, n / q) - 1)
        (s := n.primeFactors) (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) (by
          intro p hpm
          have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
          have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpm
          have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
          have hq : 1 ≡ n / p [MOD p] := (Nat.modEq_iff_dvd' hpos).2 (h p hp hpn)
          have hs := (sum_modEq hp hpn hn0).trans hq.symm
          exact (Nat.modEq_iff_dvd' (one_le_sum h1)).1 hs.symm)
      rwa [Nat.prod_primeFactors_of_squarefree hsq] at key
    exact ((Nat.modEq_iff_dvd' (one_le_sum h1)).2 hdvd).symm
  · rintro ⟨h1, hnp, _, hsum⟩
    have hn0 : n ≠ 0 := by omega
    refine ⟨⟨h1, hnp⟩, fun p hp hpn => ?_⟩
    have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have hs := sum_modEq hp hpn hn0
    have hs1 : (∑ q ∈ n.primeFactors, n / q) ≡ 1 [MOD p] := Nat.ModEq.of_dvd hpn hsum
    exact (Nat.modEq_iff_dvd' hpos).1 (hs1.symm.trans hs)

end OMA.R_wp_are_there_infinitely_many_giuga_numbers_R1.Proofs

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_giuga_numbers_R1.H1 :=
  fun n => OMA.R_wp_are_there_infinitely_many_giuga_numbers_R1.Proofs.giuga_iff n
