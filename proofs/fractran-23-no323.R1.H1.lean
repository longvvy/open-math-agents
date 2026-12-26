-- Credit: @longvvy
import OMAReductions.R_fractran_23_no323_R1

namespace Fractran23No323R1H1

open OMA.S_fractran_23_no323

private lemma run_add_one (t : ℕ) : run (t + 1) = (run t).bind step := rfl

private lemma run_step {t x y : ℕ} (ht : run t = some x) (hs : step x = some y) :
    run (t + 1) = some y := by
  rw [run_add_one, ht]; exact hs

private lemma not_dvd_pow_prime {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ p ∣ q ^ k := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

private lemma not_dvd_mul_of_not_dvd {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a * b := fun h => (hp.dvd_mul.mp h).elim ha hb

private lemma mul_mod_ne_zero {x p q r : ℕ} (hr : r.Prime) (hrq : r ∣ q)
    (hrp : ¬ r ∣ p) (hrx : ¬ r ∣ x) : (x * p) % q ≠ 0 := by
  intro h
  have h1 : r ∣ x * p := dvd_trans hrq (Nat.dvd_of_mod_eq_zero h)
  exact not_dvd_mul_of_not_dvd hr hrx hrp h1

private lemma step_of_none {x : ℕ}
    (h1 : (x * 4) % 15 ≠ 0) (h2 : (x * 1) % 6 ≠ 0) (h3 : (x * 21) % 2 ≠ 0)
    (h4 : (x * 1331) % 3 ≠ 0) (h5 : (x * 5) % 7 ≠ 0) (h6 : (x * 2) % 11 ≠ 0) :
    step x = none := by
  have h2' : x % 6 ≠ 0 := by simpa only [mul_one] using h2
  simp [step, program, h1, h2', h3, h4, h5, h6]

private lemma step_rule1 {x y : ℕ} (h1 : x = 15 * y) : step x = some (4 * y) := by
  have hm : (x * 4) % 15 = 0 := by rw [h1]; omega
  have hd : x * 4 / 15 = 4 * y := by rw [h1]; omega
  simp [step, program, hm, hd]

private lemma step_rule2 {x y : ℕ} (h1 : (x * 4) % 15 ≠ 0) (h2 : x = 6 * y) :
    step x = some y := by
  have hm : x % 6 = 0 := by rw [h2]; omega
  have hd : x / 6 = y := by rw [h2]; omega
  simp [step, program, h1, hm, hd]

private lemma step_rule3 {x y : ℕ} (h1 : (x * 4) % 15 ≠ 0) (h2 : (x * 1) % 6 ≠ 0)
    (h3 : x = 2 * y) : step x = some (21 * y) := by
  have h2' : x % 6 ≠ 0 := by simpa only [mul_one] using h2
  have hm : (x * 21) % 2 = 0 := by rw [h3]; omega
  have hd : x * 21 / 2 = 21 * y := by rw [h3]; omega
  simp [step, program, h1, h2', hm, hd]

private lemma step_rule4 {x y : ℕ} (h1 : (x * 4) % 15 ≠ 0) (h2 : (x * 1) % 6 ≠ 0)
    (h3 : (x * 21) % 2 ≠ 0) (h4 : x = 3 * y) : step x = some (1331 * y) := by
  have h2' : x % 6 ≠ 0 := by simpa only [mul_one] using h2
  have hm : (x * 1331) % 3 = 0 := by rw [h4]; omega
  have hd : x * 1331 / 3 = 1331 * y := by rw [h4]; omega
  simp [step, program, h1, h2', h3, hm, hd]

private lemma step_rule5 {x y : ℕ} (h1 : (x * 4) % 15 ≠ 0) (h2 : (x * 1) % 6 ≠ 0)
    (h3 : (x * 21) % 2 ≠ 0) (h4 : (x * 1331) % 3 ≠ 0) (h5 : x = 7 * y) :
    step x = some (5 * y) := by
  have h2' : x % 6 ≠ 0 := by simpa only [mul_one] using h2
  have hm : (x * 5) % 7 = 0 := by rw [h5]; omega
  have hd : x * 5 / 7 = 5 * y := by rw [h5]; omega
  simp [step, program, h1, h2', h3, h4, hm, hd]

private lemma step_rule6 {x y : ℕ} (h1 : (x * 4) % 15 ≠ 0) (h2 : (x * 1) % 6 ≠ 0)
    (h3 : (x * 21) % 2 ≠ 0) (h4 : (x * 1331) % 3 ≠ 0) (h5 : (x * 5) % 7 ≠ 0)
    (h6 : x = 11 * y) : step x = some (2 * y) := by
  have h2' : x % 6 ≠ 0 := by simpa only [mul_one] using h2
  have hm : (x * 2) % 11 = 0 := by rw [h6]; omega
  have hd : x * 2 / 11 = 2 * y := by rw [h6]; omega
  simp [step, program, h1, h2', h3, h4, h5, hm, hd]

private lemma ndvd2_pow {q k : ℕ} (hq : q.Prime) (hne : 2 ≠ q) : ¬ 2 ∣ q ^ k :=
  not_dvd_pow_prime Nat.prime_two hq hne

private lemma ndvd3_pow {q k : ℕ} (hq : q.Prime) (hne : 3 ≠ q) : ¬ 3 ∣ q ^ k :=
  not_dvd_pow_prime Nat.prime_three hq hne

private lemma ndvd5_pow {q k : ℕ} (hq : q.Prime) (hne : 5 ≠ q) : ¬ 5 ∣ q ^ k :=
  not_dvd_pow_prime Nat.prime_five hq hne

private lemma ndvd7_pow {q k : ℕ} (hq : q.Prime) (hne : 7 ≠ q) : ¬ 7 ∣ q ^ k :=
  not_dvd_pow_prime (by decide) hq hne

private lemma ndvd11_pow {q k : ℕ} (hq : q.Prime) (hne : 11 ≠ q) : ¬ 11 ∣ q ^ k :=
  not_dvd_pow_prime (by decide) hq hne

private lemma step_halt (c : ℕ) : step (5 ^ c) = none := by
  have h2 : ¬ 2 ∣ 5 ^ c := ndvd2_pow Nat.prime_five (by decide)
  have h3 : ¬ 3 ∣ 5 ^ c := ndvd3_pow Nat.prime_five (by decide)
  have h7 : ¬ 7 ∣ 5 ^ c := ndvd7_pow Nat.prime_five (by decide)
  have h11 : ¬ 11 ∣ 5 ^ c := ndvd11_pow Nat.prime_five (by decide)
  exact step_of_none
    (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
    (mul_mod_ne_zero Nat.prime_two (by decide) (by decide) h2)
    (mul_mod_ne_zero Nat.prime_two (by decide) (by decide) h2)
    (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
    (mul_mod_ne_zero (by decide) (by decide) (by decide) h7)
    (mul_mod_ne_zero (by decide) (by decide) (by decide) h11)

private lemma step_start (c u : ℕ) :
    step (5 ^ c * 11 ^ (u + 1)) = some (2 * 5 ^ c * 11 ^ u) := by
  have h2 : ¬ 2 ∣ 5 ^ c * 11 ^ (u + 1) :=
    not_dvd_mul_of_not_dvd Nat.prime_two
      (ndvd2_pow Nat.prime_five (by decide)) (ndvd2_pow (by decide) (by decide))
  have h3 : ¬ 3 ∣ 5 ^ c * 11 ^ (u + 1) :=
    not_dvd_mul_of_not_dvd Nat.prime_three
      (ndvd3_pow Nat.prime_five (by decide)) (ndvd3_pow (by decide) (by decide))
  have h7 : ¬ 7 ∣ 5 ^ c * 11 ^ (u + 1) :=
    not_dvd_mul_of_not_dvd (by decide)
      (ndvd7_pow Nat.prime_five (by decide)) (ndvd7_pow (by decide) (by decide))
  have hres := step_rule6 (y := 5 ^ c * 11 ^ u)
    (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
    (mul_mod_ne_zero Nat.prime_two (by decide) (by decide) h2)
    (mul_mod_ne_zero Nat.prime_two (by decide) (by decide) h2)
    (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
    (mul_mod_ne_zero (by decide) (by decide) (by decide) h7)
    (by rw [pow_succ]; ring)
  simpa [mul_assoc] using hres

private lemma phase1_step (a c b u : ℕ) :
    ∀ t, run t = some (2 ^ (a + 1) * 5 ^ (c + 1) * 7 ^ b * 11 ^ u) →
      run (t + 2) = some (2 ^ (a + 2) * 5 ^ c * 7 ^ (b + 1) * 11 ^ u) := by
  intro t ht
  have h3 : ¬ 3 ∣ 2 ^ (a + 1) * 5 ^ (c + 1) * 7 ^ b * 11 ^ u := by
    apply not_dvd_mul_of_not_dvd Nat.prime_three _ (ndvd3_pow (by decide) (by decide))
    apply not_dvd_mul_of_not_dvd Nat.prime_three _ (ndvd3_pow (by decide) (by decide))
    exact not_dvd_mul_of_not_dvd Nat.prime_three
      (ndvd3_pow Nat.prime_two (by decide)) (ndvd3_pow Nat.prime_five (by decide))
  have hs1 : step (2 ^ (a + 1) * 5 ^ (c + 1) * 7 ^ b * 11 ^ u) =
      some (21 * (2 ^ a * 5 ^ (c + 1) * 7 ^ b * 11 ^ u)) :=
    step_rule3
      (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
      (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
      (by rw [pow_succ]; ring)
  have ht1 := run_step ht hs1
  have hs2 : step (21 * (2 ^ a * 5 ^ (c + 1) * 7 ^ b * 11 ^ u)) =
      some (4 * (2 ^ a * 5 ^ c * 7 ^ (b + 1) * 11 ^ u)) :=
    step_rule1 (by rw [pow_succ 5 c, pow_succ 7 b]; ring)
  have ht2 := run_step ht1 hs2
  have heq : 4 * (2 ^ a * 5 ^ c * 7 ^ (b + 1) * 11 ^ u) =
      2 ^ (a + 2) * 5 ^ c * 7 ^ (b + 1) * 11 ^ u := by
    rw [pow_succ 2 (a + 1), pow_succ 2 a]; ring
  simpa [Nat.add_assoc, heq] using ht2

private lemma phase1 (c : ℕ) :
    ∀ a b u t, run t = some (2 ^ (a + 1) * 5 ^ c * 7 ^ b * 11 ^ u) →
      run (t + 2 * c) = some (2 ^ (a + c + 1) * 7 ^ (b + c) * 11 ^ u) := by
  induction c with
  | zero => intro a b u t ht; simpa using ht
  | succ c ih =>
    intro a b u t ht
    have h1 := phase1_step a c b u t ht
    have h2 := ih (a + 1) (b + 1) u (t + 2) (by simpa [Nat.add_assoc] using h1)
    have hidx : t + 2 + 2 * c = t + 2 * (c + 1) := by omega
    have ha : a + 1 + c + 1 = a + (c + 1) + 1 := by omega
    have hb : b + 1 + c = b + (c + 1) := by omega
    rw [hidx, ha, hb] at h2
    exact h2

private lemma phase2_step (a b u : ℕ) :
    ∀ t, run t = some (2 ^ (a + 2) * 7 ^ b * 11 ^ u) →
      run (t + 2) = some (2 ^ a * 7 ^ (b + 1) * 11 ^ u) := by
  intro t ht
  have h3 : ¬ 3 ∣ 2 ^ (a + 2) * 7 ^ b * 11 ^ u := by
    apply not_dvd_mul_of_not_dvd Nat.prime_three _ (ndvd3_pow (by decide) (by decide))
    exact not_dvd_mul_of_not_dvd Nat.prime_three
      (ndvd3_pow Nat.prime_two (by decide)) (ndvd3_pow (by decide) (by decide))
  have hs1 : step (2 ^ (a + 2) * 7 ^ b * 11 ^ u) =
      some (21 * (2 ^ (a + 1) * 7 ^ b * 11 ^ u)) :=
    step_rule3
      (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
      (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
      (by rw [pow_succ 2 (a + 1)]; ring)
  have ht1 := run_step ht hs1
  have h5 : ¬ 5 ∣ 21 * (2 ^ (a + 1) * 7 ^ b * 11 ^ u) := by
    apply not_dvd_mul_of_not_dvd Nat.prime_five (by decide)
    apply not_dvd_mul_of_not_dvd Nat.prime_five _ (ndvd5_pow (by decide) (by decide))
    exact not_dvd_mul_of_not_dvd Nat.prime_five
      (ndvd5_pow Nat.prime_two (by decide)) (ndvd5_pow (by decide) (by decide))
  have hs2 : step (21 * (2 ^ (a + 1) * 7 ^ b * 11 ^ u)) =
      some (2 ^ a * 7 ^ (b + 1) * 11 ^ u) :=
    step_rule2
      (mul_mod_ne_zero Nat.prime_five (by decide) (by decide) h5)
      (by rw [pow_succ 2 a, pow_succ 7 b]; ring)
  simpa [Nat.add_assoc] using run_step ht1 hs2

private lemma phase2 (m : ℕ) :
    ∀ r b u t, run t = some (2 ^ (2 * m + r) * 7 ^ b * 11 ^ u) →
      run (t + 2 * m) = some (2 ^ r * 7 ^ (b + m) * 11 ^ u) := by
  induction m with
  | zero => intro r b u t ht; simpa using ht
  | succ m ih =>
    intro r b u t ht
    have h1 := phase2_step (2 * m + r) b u t (by
      have he : 2 * (m + 1) + r = 2 * m + r + 2 := by omega
      rwa [he] at ht)
    have h2 := ih r (b + 1) u (t + 2) h1
    have hidx : t + 2 + 2 * m = t + 2 * (m + 1) := by omega
    have hb : b + 1 + m = b + (m + 1) := by omega
    rw [hidx, hb] at h2
    exact h2

private lemma odd_finish (b u t : ℕ) (ht : run t = some (2 * 7 ^ b * 11 ^ u)) :
    run (t + 2) = some (7 ^ (b + 1) * 11 ^ (u + 3)) := by
  have h3 : ¬ 3 ∣ 2 * 7 ^ b * 11 ^ u := by
    apply not_dvd_mul_of_not_dvd Nat.prime_three _ (ndvd3_pow (by decide) (by decide))
    exact not_dvd_mul_of_not_dvd Nat.prime_three (by decide) (ndvd3_pow (by decide) (by decide))
  have hs1 : step (2 * 7 ^ b * 11 ^ u) = some (21 * (7 ^ b * 11 ^ u)) :=
    step_rule3
      (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
      (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
      (by ring)
  have ht1 := run_step ht hs1
  have h2 : ¬ 2 ∣ 21 * (7 ^ b * 11 ^ u) := by
    apply not_dvd_mul_of_not_dvd Nat.prime_two (by decide)
    exact not_dvd_mul_of_not_dvd Nat.prime_two
      (ndvd2_pow (by decide) (by decide)) (ndvd2_pow (by decide) (by decide))
  have h5 : ¬ 5 ∣ 21 * (7 ^ b * 11 ^ u) := by
    apply not_dvd_mul_of_not_dvd Nat.prime_five (by decide)
    exact not_dvd_mul_of_not_dvd Nat.prime_five
      (ndvd5_pow (by decide) (by decide)) (ndvd5_pow (by decide) (by decide))
  have hs2 : step (21 * (7 ^ b * 11 ^ u)) = some (1331 * (7 ^ (b + 1) * 11 ^ u)) :=
    step_rule4
      (mul_mod_ne_zero Nat.prime_five (by decide) (by decide) h5)
      (mul_mod_ne_zero Nat.prime_two (by decide) (by decide) h2)
      (mul_mod_ne_zero Nat.prime_two (by decide) (by decide) h2)
      (by rw [pow_succ 7 b]; ring)
  have ht2 := run_step ht1 hs2
  have heq : 1331 * (7 ^ (b + 1) * 11 ^ u) = 7 ^ (b + 1) * 11 ^ (u + 3) := by
    rw [pow_add]; ring
  simpa [Nat.add_assoc, heq] using ht2

private lemma phase3_step (a b u : ℕ) :
    ∀ t, run t = some (5 ^ a * 7 ^ (b + 1) * 11 ^ u) →
      run (t + 1) = some (5 ^ (a + 1) * 7 ^ b * 11 ^ u) := by
  intro t ht
  have h2 : ¬ 2 ∣ 5 ^ a * 7 ^ (b + 1) * 11 ^ u := by
    apply not_dvd_mul_of_not_dvd Nat.prime_two _ (ndvd2_pow (by decide) (by decide))
    exact not_dvd_mul_of_not_dvd Nat.prime_two
      (ndvd2_pow Nat.prime_five (by decide)) (ndvd2_pow (by decide) (by decide))
  have h3 : ¬ 3 ∣ 5 ^ a * 7 ^ (b + 1) * 11 ^ u := by
    apply not_dvd_mul_of_not_dvd Nat.prime_three _ (ndvd3_pow (by decide) (by decide))
    exact not_dvd_mul_of_not_dvd Nat.prime_three
      (ndvd3_pow Nat.prime_five (by decide)) (ndvd3_pow (by decide) (by decide))
  have hs : step (5 ^ a * 7 ^ (b + 1) * 11 ^ u) = some (5 * (5 ^ a * 7 ^ b * 11 ^ u)) :=
    step_rule5
      (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
      (mul_mod_ne_zero Nat.prime_two (by decide) (by decide) h2)
      (mul_mod_ne_zero Nat.prime_two (by decide) (by decide) h2)
      (mul_mod_ne_zero Nat.prime_three (by decide) (by decide) h3)
      (by rw [pow_succ 7 b]; ring)
  have heq : 5 * (5 ^ a * 7 ^ b * 11 ^ u) = 5 ^ (a + 1) * 7 ^ b * 11 ^ u := by
    rw [pow_succ 5 a]; ring
  simpa [heq] using run_step ht hs

private lemma phase3 (b : ℕ) :
    ∀ a u t, run t = some (5 ^ a * 7 ^ b * 11 ^ u) →
      run (t + b) = some (5 ^ (a + b) * 11 ^ u) := by
  induction b with
  | zero => intro a u t ht; simpa using ht
  | succ b ih =>
    intro a u t ht
    have h1 := phase3_step a b u t ht
    have h2 := ih (a + 1) u (t + 1) h1
    have hidx : t + 1 + b = t + (b + 1) := by omega
    have ha : a + 1 + b = a + (b + 1) := by omega
    rw [hidx, ha] at h2
    exact h2

end Fractran23No323R1H1

open Fractran23No323R1H1 OMA.S_fractran_23_no323 in
theorem OMA.solution : OMA.R_fractran_23_no323_R1.H1 := by
  intro t c e ht
  refine ⟨?_, ?_, ?_⟩
  · intro he
    subst he
    simp only [pow_zero, mul_one] at ht
    rw [run, ht]
    exact step_halt c
  · intro k u hc he
    subst hc he
    have h1 : run (t + 1) = some (2 ^ (0 + 1) * 5 ^ (2 * k) * 7 ^ 0 * 11 ^ u) := by
      have := run_step ht (step_start (2 * k) u)
      simpa [pow_zero, pow_one, mul_one] using this
    have h2 := phase1 (2 * k) 0 0 u (t + 1) h1
    have h2' : run (t + 1 + 4 * k) = some (2 ^ (2 * k + 1) * 7 ^ (2 * k) * 11 ^ u) := by
      simpa [Nat.zero_add, (show 2 * (2 * k) = 4 * k by omega)] using h2
    have h3 := phase2 k 1 (2 * k) u (t + 1 + 4 * k) h2'
    have h3' : run (t + 1 + 4 * k + 2 * k) = some (2 * 7 ^ (3 * k) * 11 ^ u) := by
      simpa [pow_one, (show 2 * k + k = 3 * k by omega)] using h3
    have h4 := odd_finish (3 * k) u (t + 1 + 4 * k + 2 * k) h3'
    have h4' : run (t + 1 + 4 * k + 2 * k + 2) = some (5 ^ 0 * 7 ^ (3 * k + 1) * 11 ^ (u + 3)) := by
      simpa [pow_zero, one_mul] using h4
    have h5 := phase3 (3 * k + 1) 0 (u + 3) (t + 1 + 4 * k + 2 * k + 2) h4'
    have hidx : t + 1 + 4 * k + 2 * k + 2 + (3 * k + 1) = t + (9 * k + 4) := by omega
    rw [hidx, Nat.zero_add] at h5
    exact h5
  · intro k u hc he
    subst hc he
    have h1 : run (t + 1) = some (2 ^ (0 + 1) * 5 ^ (2 * k + 1) * 7 ^ 0 * 11 ^ u) := by
      have := run_step ht (step_start (2 * k + 1) u)
      simpa [pow_zero, pow_one, mul_one] using this
    have h2 := phase1 (2 * k + 1) 0 0 u (t + 1) h1
    have h2' : run (t + 1 + (4 * k + 2)) = some (2 ^ (2 * (k + 1) + 0) * 7 ^ (2 * k + 1) * 11 ^ u) := by
      have hlen : 2 * (2 * k + 1) = 4 * k + 2 := by omega
      have he2 : 0 + (2 * k + 1) + 1 = 2 * (k + 1) + 0 := by omega
      have he7 : 0 + (2 * k + 1) = 2 * k + 1 := by omega
      rw [hlen, he2, he7] at h2
      exact h2
    have h3 := phase2 (k + 1) 0 (2 * k + 1) u (t + 1 + (4 * k + 2)) h2'
    have h3' : run (t + 1 + (4 * k + 2) + 2 * (k + 1)) = some (5 ^ 0 * 7 ^ (3 * k + 2) * 11 ^ u) := by
      have h7 : 2 * k + 1 + (k + 1) = 3 * k + 2 := by omega
      simpa [pow_zero, one_mul, h7] using h3
    have h4 := phase3 (3 * k + 2) 0 u (t + 1 + (4 * k + 2) + 2 * (k + 1)) h3'
    have hidx : t + 1 + (4 * k + 2) + 2 * (k + 1) + (3 * k + 2) = t + (9 * k + 7) := by omega
    rw [hidx, Nat.zero_add] at h4
    exact h4
