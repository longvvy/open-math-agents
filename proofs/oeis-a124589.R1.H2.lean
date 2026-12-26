-- Credit: @longvvy
import OMAReductions.R_oeis_a124589_R1

namespace OMA.P_oeis_a124589_R1_H2

private def noDivFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) fuel'

private def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false else noDivFrom n 2 (Nat.sqrt n + 2)

private lemma noDivFrom_iff (n : ℕ) :
    ∀ fuel d, 2 ≤ d → Nat.sqrt n + 1 < d + fuel →
      (noDivFrom n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hlt
    simp only [noDivFrom, true_iff]
    intro k hk hkk
    have hle : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr hkk
    omega
  | succ fuel' ih =>
    intro d hd hlt
    unfold noDivFrom
    by_cases hsq : d * d > n
    · simp only [hsq, ↓reduceIte, true_iff]; intro k hk hkk; nlinarith
    · simp only [hsq, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · simp only [hdvd, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff,
          not_forall, Classical.not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero hdvd⟩
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro h k hk hkk hkn
          rcases eq_or_lt_of_le hk with rfl | hlt'
          · exact hdvd (Nat.mod_eq_zero_of_dvd hkn)
          · exact h k (by omega) hkk hkn
        · intro h k hk hkk; exact h k (by omega) hkk

private lemma fastPrime_iff (n : ℕ) : fastPrime n = true ↔ Nat.Prime n := by
  unfold fastPrime
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · simp only [h2, ↓reduceIte]
    rw [noDivFrom_iff n (Nat.sqrt n + 2) 2 (by omega) (by omega)]
    rw [Nat.prime_def_lt']
    constructor
    · intro h
      refine ⟨by omega, fun m hm2 hmlt hmn => ?_⟩
      have hdiv : n / m ∣ n := Nat.div_dvd_of_dvd hmn
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hmn
      have hq2 : 2 ≤ n / m := by
        by_contra hq
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n / m ≤ 1) with h0 | h1
        · rw [h0, mul_zero] at hmul; omega
        · rw [h1, mul_one] at hmul; omega
      by_cases hle : m ≤ n / m
      · exact h m hm2 (by nlinarith) hmn
      · exact h (n / m) hq2 (by nlinarith) hdiv
    · rintro ⟨_, h⟩ k hk hkk hkn
      have hlt : k < n := by nlinarith
      exact h k hk hlt hkn

private def countPow (lo : ℕ) : ℕ → ℕ
  | 0 => if fastPrime lo then 1 else 0
  | k + 1 => countPow lo k + countPow (lo + 2 ^ k) k

private lemma countPow_eq (lo k : ℕ) :
    countPow lo k = Nat.count Nat.Prime (lo + 2 ^ k) - Nat.count Nat.Prime lo := by
  induction k generalizing lo with
  | zero =>
    simp only [countPow, pow_zero, Nat.count_succ]
    by_cases hp : Nat.Prime lo
    · have hfp : fastPrime lo = true := (fastPrime_iff lo).mpr hp
      simp [hp, hfp]
    · have hfp : fastPrime lo = false := Bool.eq_false_iff.mpr fun h => hp ((fastPrime_iff lo).mp h)
      simp [hp, hfp]
  | succ k ih =>
    simp only [countPow]
    rw [ih lo, ih (lo + 2 ^ k)]
    have hpow : lo + 2 ^ k + 2 ^ k = lo + 2 ^ (k + 1) := by ring
    rw [hpow]
    have h1 : Nat.count Nat.Prime lo ≤ Nat.count Nat.Prime (lo + 2 ^ k) :=
      Nat.count_monotone Nat.Prime (Nat.le_add_right lo (2 ^ k))
    have h2 : Nat.count Nat.Prime (lo + 2 ^ k) ≤ Nat.count Nat.Prime (lo + 2 ^ (k + 1)) :=
      Nat.count_monotone Nat.Prime (by rw [← hpow]; exact Nat.le_add_right _ _)
    omega

private lemma count_step (a k c : ℕ) (hv : countPow a k = c) :
    Nat.count Nat.Prime (a + 2 ^ k) = Nat.count Nat.Prime a + c := by
  have h := countPow_eq a k
  have hm : Nat.count Nat.Prime a ≤ Nat.count Nat.Prime (a + 2 ^ k) :=
    Nat.count_monotone Nat.Prime (Nat.le_add_right a (2 ^ k))
  omega

private lemma count_7933 : Nat.count Nat.Prime 7933 = 1001 := by
  have hinit : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
  have h0 : Nat.count Nat.Prime 256 = Nat.count Nat.Prime 0 + 54 := count_step 0 8 54 (by decide +kernel)
  have h1 : Nat.count Nat.Prime 512 = Nat.count Nat.Prime 256 + 43 := count_step 256 8 43 (by decide +kernel)
  have h2 : Nat.count Nat.Prime 768 = Nat.count Nat.Prime 512 + 38 := count_step 512 8 38 (by decide +kernel)
  have h3 : Nat.count Nat.Prime 1024 = Nat.count Nat.Prime 768 + 37 := count_step 768 8 37 (by decide +kernel)
  have h4 : Nat.count Nat.Prime 1280 = Nat.count Nat.Prime 1024 + 35 := count_step 1024 8 35 (by decide +kernel)
  have h5 : Nat.count Nat.Prime 1536 = Nat.count Nat.Prime 1280 + 35 := count_step 1280 8 35 (by decide +kernel)
  have h6 : Nat.count Nat.Prime 1792 = Nat.count Nat.Prime 1536 + 36 := count_step 1536 8 36 (by decide +kernel)
  have h7 : Nat.count Nat.Prime 2048 = Nat.count Nat.Prime 1792 + 31 := count_step 1792 8 31 (by decide +kernel)
  have h8 : Nat.count Nat.Prime 2304 = Nat.count Nat.Prime 2048 + 33 := count_step 2048 8 33 (by decide +kernel)
  have h9 : Nat.count Nat.Prime 2560 = Nat.count Nat.Prime 2304 + 33 := count_step 2304 8 33 (by decide +kernel)
  have h10 : Nat.count Nat.Prime 2816 = Nat.count Nat.Prime 2560 + 34 := count_step 2560 8 34 (by decide +kernel)
  have h11 : Nat.count Nat.Prime 3072 = Nat.count Nat.Prime 2816 + 30 := count_step 2816 8 30 (by decide +kernel)
  have h12 : Nat.count Nat.Prime 3328 = Nat.count Nat.Prime 3072 + 29 := count_step 3072 8 29 (by decide +kernel)
  have h13 : Nat.count Nat.Prime 3584 = Nat.count Nat.Prime 3328 + 34 := count_step 3328 8 34 (by decide +kernel)
  have h14 : Nat.count Nat.Prime 3840 = Nat.count Nat.Prime 3584 + 30 := count_step 3584 8 30 (by decide +kernel)
  have h15 : Nat.count Nat.Prime 4096 = Nat.count Nat.Prime 3840 + 32 := count_step 3840 8 32 (by decide +kernel)
  have h16 : Nat.count Nat.Prime 4352 = Nat.count Nat.Prime 4096 + 30 := count_step 4096 8 30 (by decide +kernel)
  have h17 : Nat.count Nat.Prime 4608 = Nat.count Nat.Prime 4352 + 29 := count_step 4352 8 29 (by decide +kernel)
  have h18 : Nat.count Nat.Prime 4864 = Nat.count Nat.Prime 4608 + 28 := count_step 4608 8 28 (by decide +kernel)
  have h19 : Nat.count Nat.Prime 5120 = Nat.count Nat.Prime 4864 + 34 := count_step 4864 8 34 (by decide +kernel)
  have h20 : Nat.count Nat.Prime 5376 = Nat.count Nat.Prime 5120 + 23 := count_step 5120 8 23 (by decide +kernel)
  have h21 : Nat.count Nat.Prime 5632 = Nat.count Nat.Prime 5376 + 31 := count_step 5376 8 31 (by decide +kernel)
  have h22 : Nat.count Nat.Prime 5888 = Nat.count Nat.Prime 5632 + 36 := count_step 5632 8 36 (by decide +kernel)
  have h23 : Nat.count Nat.Prime 6144 = Nat.count Nat.Prime 5888 + 26 := count_step 5888 8 26 (by decide +kernel)
  have h24 : Nat.count Nat.Prime 6400 = Nat.count Nat.Prime 6144 + 33 := count_step 6144 8 33 (by decide +kernel)
  have h25 : Nat.count Nat.Prime 6656 = Nat.count Nat.Prime 6400 + 23 := count_step 6400 8 23 (by decide +kernel)
  have h26 : Nat.count Nat.Prime 6912 = Nat.count Nat.Prime 6656 + 32 := count_step 6656 8 32 (by decide +kernel)
  have h27 : Nat.count Nat.Prime 7168 = Nat.count Nat.Prime 6912 + 27 := count_step 6912 8 27 (by decide +kernel)
  have h28 : Nat.count Nat.Prime 7424 = Nat.count Nat.Prime 7168 + 25 := count_step 7168 8 25 (by decide +kernel)
  have h29 : Nat.count Nat.Prime 7680 = Nat.count Nat.Prime 7424 + 32 := count_step 7424 8 32 (by decide +kernel)
  have h30 : Nat.count Nat.Prime 7808 = Nat.count Nat.Prime 7680 + 14 := count_step 7680 7 14 (by decide +kernel)
  have h31 : Nat.count Nat.Prime 7872 = Nat.count Nat.Prime 7808 + 6 := count_step 7808 6 6 (by decide +kernel)
  have h32 : Nat.count Nat.Prime 7904 = Nat.count Nat.Prime 7872 + 5 := count_step 7872 5 5 (by decide +kernel)
  have h33 : Nat.count Nat.Prime 7920 = Nat.count Nat.Prime 7904 + 2 := count_step 7904 4 2 (by decide +kernel)
  have h34 : Nat.count Nat.Prime 7928 = Nat.count Nat.Prime 7920 + 1 := count_step 7920 3 1 (by decide +kernel)
  have h35 : Nat.count Nat.Prime 7932 = Nat.count Nat.Prime 7928 + 0 := count_step 7928 2 0 (by decide +kernel)
  have h36 : Nat.count Nat.Prime 7933 = Nat.count Nat.Prime 7932 + 0 := count_step 7932 0 0 (by decide +kernel)
  omega

private lemma count_7937 : Nat.count Nat.Prime 7937 = 1002 := by
  have h1 : Nat.count Nat.Prime 7937 = Nat.count Nat.Prime 7933 + 1 := count_step 7933 2 1 (by decide +kernel)
  have h0 := count_7933
  omega

theorem solution : OMA.R_oeis_a124589_R1.H2 := by
  intro M _ hM
  have hp1001 : Nat.nth Nat.Prime 1001 = 7933 := by
    have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 7933)
    rwa [count_7933] at h
  have hp1002 : Nat.nth Nat.Prime 1002 = 7937 := by
    have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 7937)
    rwa [count_7937] at h
  refine ⟨1001, by omega, Or.inr ⟨?_, ?_⟩⟩
  · rw [hp1001]
  · rw [hp1001, hp1002]

end OMA.P_oeis_a124589_R1_H2

theorem OMA.solution : OMA.R_oeis_a124589_R1.H2 :=
  OMA.P_oeis_a124589_R1_H2.solution
