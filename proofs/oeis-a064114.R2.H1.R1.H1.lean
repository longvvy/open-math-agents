-- Credit: @longvvy
import OMAReductions.R_oeis_a064114_R2_H1_R1

open OMA.S_oeis_a064114

private def isPrimeFast (p : ℕ) : Bool :=
  if p < 2 then false
  else (List.range 25).all fun d =>
    if d < 2 || d * d > p then true else p % d != 0

private lemma isPrimeFast_of_prime {p : ℕ} (hp : p.Prime) :
    isPrimeFast p = true := by
  unfold isPrimeFast
  have hp2 : ¬ p < 2 := by have := hp.two_le; omega
  simp only [hp2, ↓reduceIte, List.all_eq_true]
  intro d _
  by_cases hcond : d < 2 ∨ d * d > p
  · simp; omega
  · push Not at hcond
    have hb : (decide (d < 2) || decide (d * d > p)) = false := by
      simp [Nat.not_lt.mpr hcond.1, Nat.not_lt.mpr hcond.2]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq]
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2
    · omega
    · subst h2; nlinarith [hcond.1, hcond.2]

private def isPrimePowFast (q : ℕ) : Bool :=
  (List.range 600).any fun p =>
    isPrimeFast p && (List.range 10).any fun a => a > 0 && p ^ a == q

private def checkPair (m us D q : ℕ) : Bool :=
  if q >= 2 && q * D < us then
    let e := us - q * D
    if e < q && (q * m) % 10 != 0 && Nat.gcd q m == 1 then
      if isPrimePowFast q then
        (m == 84 && e == 8) || (m == 126 && e == 12)
      else true
    else true
  else true

private def checkAll : Bool :=
  (List.range 301).all fun m =>
    if m == 0 then true
    else
      let us := usigma m
      if us < 2 * m then
        let D := 2 * m - us
        (List.range (us / D + 1)).all fun q => checkPair m us D q
      else true

private lemma checkAll_true : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a064114_R2_H1_R1.H1 := by
  intro m p a q D e hm_le hm_pos hp ha hq hpm h10 hD husD he_pos huse heq
  have hus_lt : usigma m < 2 * m := by omega
  have hD_eq : D = 2 * m - usigma m := by omega
  have hqD_lt : q * D < usigma m := by omega
  have hq_le : q ≤ usigma m / D := (Nat.le_div_iff_mul_le hD).2 (Nat.le_of_lt hqD_lt)
  have hq_ge2 : 2 ≤ q := by
    rw [hq]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have hq_lt600 : q < 600 := by
    have : q ≤ usigma m := by nlinarith
    omega
  have hp_lt600 : p < 600 := by
    have : p ≤ q := by
      rw [hq]
      exact le_self_pow₀ hp.one_le (by omega)
    omega
  have ha_lt10 : a < 10 := by
    have h2a : 2 ^ a ≤ q := by
      rw [hq]
      exact Nat.pow_le_pow_left hp.two_le a
    by_contra h
    push Not at h
    have : 1024 ≤ 2 ^ a := calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
    omega
  have hm_mem : m ∈ List.range 301 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp checkAll_true m hm_mem
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  simp only [hm0, Bool.false_eq_true, ↓reduceIte, hus_lt] at h1
  have hq_mem : q ∈ List.range (usigma m / (2 * m - usigma m) + 1) := by
    rw [List.mem_range, ← hD_eq]; omega
  have h2 := List.all_eq_true.mp h1 q hq_mem
  rw [← hD_eq] at h2
  unfold checkPair at h2
  have hq_cond : (decide (q ≥ 2) && decide (q * D < usigma m)) = true := by
    simp [hq_ge2, hqD_lt]
  simp only [hq_cond, ↓reduceIte] at h2
  have he_eq : e = usigma m - q * D := by omega
  have hcop : Nat.gcd q m = 1 := by
    rw [hq]
    exact (hp.coprime_iff_not_dvd.mpr hpm).pow_left a
  have hmod10 : (q * m) % 10 ≠ 0 := fun h => h10 (Nat.dvd_of_mod_eq_zero h)
  have hcond : (decide (usigma m - q * D < q) &&
      ((q * m) % 10 != 0) && (Nat.gcd q m == 1)) = true := by
    simp [← he_eq, heq, hmod10, hcop]
  simp only [hcond, ↓reduceIte] at h2
  have hpp : isPrimePowFast q = true := by
    unfold isPrimePowFast
    rw [List.any_eq_true]
    refine ⟨p, List.mem_range.mpr hp_lt600, ?_⟩
    simp only [Bool.and_eq_true, isPrimeFast_of_prime hp, true_and, List.any_eq_true]
    refine ⟨a, List.mem_range.mpr ha_lt10, ?_⟩
    simp [ha, hq]
  simp only [hpp, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rw [← he_eq] at h2
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨{1, 7}, by decide +kernel, by decide⟩
  · exact ⟨{1, 2, 9}, by decide +kernel, by decide⟩
