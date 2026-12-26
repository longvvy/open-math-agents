-- Credit: @longvvy
import OMAReductions.R_oeis_a059958_R2

namespace OMA.P_oeis_a059958_R2_H1

theorem solution : OMA.R_oeis_a059958_R2.H1 := by
  intro n
  let S : Finset ℕ := (Finset.range n).image (Nat.nth Nat.Prime)
  let m : ℕ := ∏ p ∈ S, p
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Nat.prime_nth_prime i
  have hm_pos : 0 < m := Finset.prod_pos fun p hp => (hS_prime p hp).pos
  have hsub : S ⊆ m.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hS_prime p hp, Finset.dvd_prod_of_mem _ hp, hm_pos.ne'⟩
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective,
      Finset.card_range]
  refine ⟨m, hm_pos, ?_⟩
  have hle : n ≤ m.primeFactors.card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  omega

end OMA.P_oeis_a059958_R2_H1

theorem OMA.solution : OMA.R_oeis_a059958_R2.H1 :=
  OMA.P_oeis_a059958_R2_H1.solution
