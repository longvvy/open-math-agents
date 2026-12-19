import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_9
import Mathlib

/-!
# Mahler's Z-numbers: reduction to a ceiling-iteration on the integers

A Z-number is a real `ξ > 0` with `{ξ (3/2)^n} < 1/2` for every `n ≥ 1`.  Mahler's classical
reformulation removes the real number completely.  Put `g n = ⌊ξ (3/2)^n⌋` and
`f n = {ξ (3/2)^n}`.  From `2 (g (n+1) + f (n+1)) = 3 (g n + f n)` we get
`2 g (n+1) - 3 g n = 3 f n - 2 f (n+1) ∈ (-1, 3/2)`, so this integer is `0` or `1`; by parity it
equals `g n % 2`.  Hence

* the integers `g n` obey the *ceiling iteration* `g (n+1) = ⌈3 g n / 2⌉ = (3 g n + 1) / 2`;
* the fractional parts are recovered from the parities `ε_j = g j % 2` by the telescoping identity
  `3 f n = ∑_{j ≥ 0} ε_{n+j} (2/3)^j`, so the condition `f n < 1/2` becomes the purely
  arithmetic condition `∑_{j ≥ 0} ε_{n+j} (2/3)^j < 3/2`.

* `H1` is this forward direction: every Z-number produces a positive integer sequence satisfying
  the ceiling iteration together with the parity-tail bound (floor/fractional-part bookkeeping,
  the telescoping identity and the summability of the tail).
* `H2` is the genuinely open core, now stated without any real number `ξ`: no positive integer
  sequence satisfies the ceiling iteration `g (n+1) = ⌈3 g n / 2⌉` and the parity-tail bound
  `∑_j (g (n+j) % 2) (2/3)^j < 3/2` for all `n ≥ 1`.  (Conversely, such a sequence yields the
  Z-number `ξ = lim (2/3)^n g n`, so `H2` is equivalent to Mahler's conjecture.)

`main` combines them: a Z-number gives a sequence by `H1`, and `H2` forbids it.
-/

-- Credit: @longvvy

namespace OMA.R_Bugeaud09_problem_10_9_R1

/-- Every Z-number yields a positive integer sequence obeying the ceiling iteration
`g (n+1) = (3 g n + 1) / 2` whose parity tails satisfy `∑_j (g (n+j) % 2) (2/3)^j < 3/2`. -/
def H1 : Prop :=
  ∀ ξ : ℝ, (0 < ξ ∧ ∀ n : ℕ, 1 ≤ n → Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2) →
    ∃ g : ℕ → ℕ, 0 < g 1 ∧ (∀ n : ℕ, 1 ≤ n → g (n + 1) = (3 * g n + 1) / 2) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∑' j : ℕ, ((g (n + j) % 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ j < 3 / 2

/-- Core open statement: there is no positive integer sequence with `g (n+1) = ⌈3 g n / 2⌉`
and all parity tails `∑_j (g (n+j) % 2) (2/3)^j` below `3/2`. -/
def H2 : Prop :=
  ¬ ∃ g : ℕ → ℕ, 0 < g 1 ∧ (∀ n : ℕ, 1 ≤ n → g (n + 1) = (3 * g n + 1) / 2) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∑' j : ℕ, ((g (n + j) % 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ j < 3 / 2

theorem main : H1 → H2 → type_of% @Bugeaud09.problem_10_9 := by
  intro h1 h2 ξ hξ
  exact h2 (h1 ξ hξ)

end OMA.R_Bugeaud09_problem_10_9_R1
