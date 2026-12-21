import OMAReductions.R_mo_375261_R1
import Mathlib

-- Step mo-375261.R1.H1: hypothesis H1 of reduction mo-375261.R1 (Gauss: odd n with odd sigma(n) is a square)
-- Credit: @longvvy

/-!
Gauss's parity theorem for the divisor sum.  Induct along `Nat.recOnPosPrimePosCoprime`:
* for a prime power `p ^ k` (`k > 0`) with `p` odd, `σ(p^k) = 1 + p + ⋯ + p^k` is a sum of `k + 1`
  odd numbers, so it is odd exactly when `k + 1` is odd, i.e. `k` is even, and then `p ^ k` is a square;
* for coprime `a`, `b`, `σ(a b) = σ(a) σ(b)` is odd iff both factors are odd, and a product of two
  squares is a square.
-/

namespace OMA.R_mo_375261_R1.Proofs

private lemma odd_sum_pow (p : ℕ) (hp : Odd p) (m : ℕ) :
    Odd (∑ i ∈ Finset.range m, p ^ i) ↔ Odd m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : ¬ Even (p ^ m) := Nat.not_even_iff_odd.mpr hp.pow
    rw [Finset.sum_range_succ, Nat.odd_add, ih]
    simp [hne, Nat.odd_add_one]

theorem gauss_aux : ∀ n : ℕ, Odd n → Odd (ArithmeticFunction.sigma 1 n) → IsSquare n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hn hs
    have hpodd : Odd p := by
      by_contra h
      rw [Nat.not_odd_iff_even] at h
      have : Even (p ^ k) := h.pow_of_ne_zero hk.ne'
      exact (Nat.not_even_iff_odd.mpr hn) this
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hs
    have := (odd_sum_pow p hpodd (k + 1)).mp hs
    have hk2 : Even k := by
      rcases this with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    exact hk2.isSquare_pow p
  | zero => intro h; simp at h
  | one => intro _ _; exact ⟨1, rfl⟩
  | coprime a b ha hb hab iha ihb =>
    intro hn hs
    rw [Nat.odd_mul] at hn
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at hs
    exact (iha hn.1 hs.1).mul (ihb hn.2 hs.2)

end OMA.R_mo_375261_R1.Proofs

theorem OMA.solution : OMA.R_mo_375261_R1.H1 :=
  OMA.R_mo_375261_R1.Proofs.gauss_aux
