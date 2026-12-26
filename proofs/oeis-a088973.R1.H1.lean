import OMAReductions.R_oeis_a088973_R1
import Mathlib

-- Credit: @longvvy

/-!
Proof of `oeis-a088973.R1.H1`: for every `1 ≤ n < 10`, the interval `[pips4 n, pips4 (n + 1)]`
contains a twin prime pair `(p, p + 2)` with `p % 6 = 5`.

Method:
1. Let `P163` be the product of all 38 primes `≤ 163`. For every `164 ≤ n < 167^2 = 27889`,
   `n.Prime ↔ Nat.gcd n P163 = 1`.
2. Partitioning `[210, 27457)` into blocks of length `210` and filtering by the 48 residues
   coprime to `210` computes `Nat.count Nat.Prime` at all required checkpoints up to `27457`.
3. This evaluates `pips4 1 .. pips4 9` exactly and gives the lower bound `27481 ≤ pips4 10`
   via strict monotonicity of `primeAt`. Each of the 9 intervals then exhibits an explicit
   twin prime pair `(p, p + 2)` with `p % 6 = 5`.
-/

namespace OMA.P_oeis_a088973_R1_H1

open OMA.S_oeis_a088973

private def primesUpTo163 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

private def P163 : ℕ :=
  5766152219975951659023630035336134306565384015606066319856068810

private def coprime210 : List ℕ :=
  [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169,
   173, 179, 181, 187, 191, 193, 197, 199, 209]

private def primesUpTo13 : List ℕ := [2, 3, 5, 7, 11, 13]

private def P13 : ℕ := 30030

private lemma P13_eq_prod : P13 = primesUpTo13.prod := by decide

private lemma dvd_P163_P13 : P13 ∣ P163 := by decide

private lemma primesUpTo13_bounds : ∀ q ∈ primesUpTo13, 0 < q ∧ q < 14 := by decide

private lemma P163_eq_prod : P163 = primesUpTo163.prod := by decide

private lemma dvd_P163_210 : 210 ∣ P163 := by decide

private lemma primesUpTo163_bounds : ∀ q ∈ primesUpTo163, 0 < q ∧ q < 164 := by decide

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => absurd h hp.not_dvd_one
  | a :: l, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hl
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · rcases prime_dvd_list_prod hp hl with ⟨q, hq, hdvd⟩
      exact ⟨q, List.mem_cons_of_mem a hq, hdvd⟩

private lemma all_prime_lt_17_dvd_P13 :
    (List.range 17).all (fun p => !decide (Nat.Prime p) || P13 % p == 0) = true := by
  decide

private lemma dvd_P13_of_prime_lt_17 {p : ℕ} (hp : p.Prime) (hlt : p < 17) : p ∣ P13 := by
  have h := List.all_eq_true.mp all_prime_lt_17_dvd_P13 p (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
  rcases h with hnp | hmod
  · exact absurd hp hnp
  · exact Nat.dvd_of_mod_eq_zero hmod

private lemma prime_iff_gcd_P13 {n : ℕ} (hlo : 14 ≤ n) (hhi : n < 17 * 17) :
    n.Prime ↔ Nat.gcd n P13 = 1 := by
  constructor
  · intro hp
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hdvd
    rw [P13_eq_prod] at hdvd
    rcases prime_dvd_list_prod hp hdvd with ⟨q, hq, hpq⟩
    have hqb := primesUpTo13_bounds q hq
    have hle : n ≤ q := Nat.le_of_dvd hqb.1 hpq
    omega
  · intro hgcd
    by_contra hnp
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hpsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hplt : p < 17 := by nlinarith
    have hpP : p ∣ P13 := dvd_P13_of_prime_lt_17 hp hplt
    have hp1 : p ∣ 1 := by
      rw [← hgcd]
      exact Nat.dvd_gcd hpn hpP
    exact hp.not_dvd_one hp1

private lemma all_coprime_P13_lt_167_dvd_P163 :
    (List.range 167).all
      (fun p => decide (p < 14) || !(Nat.gcd p P13 == 1) || P163 % p == 0) = true := by
  decide

private lemma dvd_P163_of_prime_lt_167 {p : ℕ} (hp : p.Prime) (hlt : p < 167) : p ∣ P163 := by
  by_cases h14 : p < 14
  · exact dvd_trans (dvd_P13_of_prime_lt_17 hp (by omega)) dvd_P163_P13
  · have hg : Nat.gcd p P13 = 1 := (prime_iff_gcd_P13 (by omega) (by omega)).mp hp
    have h := List.all_eq_true.mp all_coprime_P13_lt_167_dvd_P163 p (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_eq_false_iff_ne,
      beq_iff_eq] at h
    rcases h with (hlt14 | hne) | hmod
    · exact absurd hlt14 h14
    · exact absurd hg hne
    · exact Nat.dvd_of_mod_eq_zero hmod

private lemma prime_iff_gcd_eq_one {n : ℕ} (hlo : 164 ≤ n) (hhi : n < 167 * 167) :
    n.Prime ↔ Nat.gcd n P163 = 1 := by
  constructor
  · intro hp
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hdvd
    rw [P163_eq_prod] at hdvd
    rcases prime_dvd_list_prod hp hdvd with ⟨q, hq, hpq⟩
    have hqb := primesUpTo163_bounds q hq
    have hle : n ≤ q := Nat.le_of_dvd hqb.1 hpq
    omega
  · intro hgcd
    by_contra hnp
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hpsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hplt : p < 167 := by nlinarith
    have hpP : p ∣ P163 := dvd_P163_of_prime_lt_167 hp hplt
    have hp1 : p ∣ 1 := by
      rw [← hgcd]
      exact Nat.dvd_gcd hpn hpP
    exact hp.not_dvd_one hp1

private def isPrimeGcd (n : ℕ) : Bool := Nat.gcd n P163 == 1

private def blockCount (k : ℕ) : ℕ :=
  coprime210.countP (fun r => isPrimeGcd (210 * k + r))

private def sumBlocks : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, d + 1 => blockCount k + sumBlocks (k + 1) d

private def remCount (k rem : ℕ) : ℕ :=
  ((List.range rem).filter (fun r => Nat.gcd r 210 == 1)).countP (fun r => isPrimeGcd (210 * k + r))

private lemma coprime210_eq :
    coprime210 = (List.range 210).filter (fun r => Nat.gcd r 210 == 1) := by decide

private lemma gcd_210_eq_one_of_isPrimeGcd {k r : ℕ} (h : isPrimeGcd (210 * k + r) = true) :
    (Nat.gcd r 210 == 1) = true := by
  simp only [isPrimeGcd, beq_iff_eq] at h ⊢
  set d := Nat.gcd r 210
  have hd_r : d ∣ r := Nat.gcd_dvd_left r 210
  have hd_210 : d ∣ 210 := Nat.gcd_dvd_right r 210
  have hd_n : d ∣ 210 * k + r := dvd_add (dvd_mul_of_dvd_left hd_210 k) hd_r
  have hd_P : d ∣ P163 := dvd_trans hd_210 dvd_P163_210
  have hd_1 : d ∣ 1 := by
    rw [← h]
    exact Nat.dvd_gcd hd_n hd_P
  exact Nat.dvd_one.mp hd_1

private lemma count_add_eq (a m : ℕ) :
    Nat.count Nat.Prime (a + m) =
      Nat.count Nat.Prime a + (List.range m).countP (fun r => decide (Nat.Prime (a + r))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Nat.count_succ, List.range_succ, List.countP_append, ih]
    by_cases h : Nat.Prime (a + m) <;> simp [h, Nat.add_assoc]

private lemma countP_eq_filter_countP {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ x ∈ l, f x = true → g x = true) :
    l.countP f = (l.filter g).countP f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ihl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    by_cases hga : g a = true
    · simp [hga, List.countP_cons, ihl]
    · have hfa : f a = false := by
        cases hfv : f a
        · rfl
        · exact absurd (h a (List.mem_cons_self ..) hfv) hga
      simp [hga, hfa, ihl]

private lemma count_block_rem {k rem : ℕ} (hk1 : 1 ≤ k) (hhi : 210 * k + rem ≤ 167 * 167) :
    Nat.count Nat.Prime (210 * k + rem) = Nat.count Nat.Prime (210 * k) + remCount k rem := by
  rw [count_add_eq]
  congr 1
  have hcong : (List.range rem).countP (fun r => decide (Nat.Prime (210 * k + r))) =
      (List.range rem).countP (fun r => isPrimeGcd (210 * k + r)) := by
    refine List.countP_congr ?_
    intro r hr
    have hr' : r < rem := List.mem_range.mp hr
    simp only [isPrimeGcd, decide_eq_true_eq, beq_iff_eq]
    exact prime_iff_gcd_eq_one (by omega) (by omega)
  rw [hcong]
  exact countP_eq_filter_countP _ _ _ (fun r _ hr => gcd_210_eq_one_of_isPrimeGcd hr)

private lemma count_block_step {k : ℕ} (hk1 : 1 ≤ k) (hhi : 210 * (k + 1) ≤ 167 * 167) :
    Nat.count Nat.Prime (210 * (k + 1)) = Nat.count Nat.Prime (210 * k) + blockCount k := by
  have h := count_block_rem (k := k) (rem := 210) hk1 (by omega)
  have h210 : 210 * k + 210 = 210 * (k + 1) := by ring
  rw [h210] at h
  simpa [blockCount, remCount, coprime210_eq] using h

private lemma count_blocks {k d : ℕ} (hk1 : 1 ≤ k) (hhi : 210 * (k + d) ≤ 167 * 167) :
    Nat.count Nat.Prime (210 * (k + d)) = Nat.count Nat.Prime (210 * k) + sumBlocks k d := by
  induction d generalizing k with
  | zero => simp [sumBlocks]
  | succ d ih =>
    have hstep := count_block_step hk1 (by omega)
    have hrest := ih (k := k + 1) (by omega) (by omega)
    have hkd : k + (d + 1) = (k + 1) + d := by omega
    rw [hkd, hrest, hstep, sumBlocks]
    omega

private lemma primeAt_eq_of_count {k y : ℕ} (hy : y.Prime)
    (hc : Nat.count Nat.Prime y = k - 1) : primeAt k = y := by
  unfold primeAt
  rw [← hc]
  exact Nat.nth_count hy

private lemma prime_of_gcd {n : ℕ} (hlo : 164 ≤ n) (hhi : n < 167 * 167)
    (hg : isPrimeGcd n = true) : n.Prime :=
  (prime_iff_gcd_eq_one hlo hhi).mpr (by simpa [isPrimeGcd] using hg)

private lemma primeAt_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    primeAt a < primeAt b := by
  unfold primeAt
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private lemma primeAt_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    primeAt a ≤ primeAt b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (primeAt_strictMono ha hlt)

private lemma primeAt_add_le {a d : ℕ} (ha : 1 ≤ a) : primeAt a + d ≤ primeAt (a + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : primeAt (a + d) < primeAt (a + (d + 1)) :=
      primeAt_strictMono (by omega) (by omega)
    omega

-- Fast count in [14, 289) via P13 = 30030
private lemma count_14 : Nat.count Nat.Prime 14 = 6 := by decide

private lemma count_small_range {a m : ℕ} (ha : 14 ≤ a) (hm : a + m ≤ 17 * 17) :
    Nat.count Nat.Prime (a + m) =
      Nat.count Nat.Prime a + (List.range m).countP (fun r => Nat.gcd (a + r) P13 == 1) := by
  rw [count_add_eq]
  congr 1
  refine List.countP_congr ?_
  intro r hr
  have hr' : r < m := List.mem_range.mp hr
  simp only [decide_eq_true_eq, beq_iff_eq]
  exact prime_iff_gcd_P13 (by omega) (by omega)

private lemma count_small_add {m : ℕ} (hm : 14 + m ≤ 17 * 17) :
    Nat.count Nat.Prime (14 + m) =
      6 + (List.range m).countP (fun r => Nat.gcd (14 + r) P13 == 1) := by
  rw [count_small_range (by omega) hm, count_14]

-- Block checkpoints: Nat.count Nat.Prime (210 * q)
private lemma count_114 : Nat.count Nat.Prime 114 = 30 := by
  have h := count_small_add (m := 100) (by omega)
  have hc : (List.range 100).countP (fun r => Nat.gcd (14 + r) P13 == 1) = 24 := by decide
  rw [hc] at h
  simpa using h

private lemma count_210 : Nat.count Nat.Prime (210 * 1) = 46 := by
  have h := count_small_range (a := 114) (m := 96) (by omega) (by omega)
  have hc : (List.range 96).countP (fun r => Nat.gcd (114 + r) P13 == 1) = 16 := by decide
  rw [count_114, hc] at h
  simpa using h

private lemma count_420 : Nat.count Nat.Prime (210 * 2) = 81 := by
  have h := count_blocks (k := 1) (d := 1) (by omega) (by omega)
  have hs : sumBlocks 1 1 = 35 := by decide
  rw [count_210, hs] at h
  simpa using h

private lemma count_630 : Nat.count Nat.Prime (210 * 3) = 114 := by
  have h := count_blocks (k := 2) (d := 1) (by omega) (by omega)
  have hs : sumBlocks 2 1 = 33 := by decide
  rw [count_420, hs] at h
  simpa using h

private lemma count_1050 : Nat.count Nat.Prime (210 * 5) = 176 := by
  have h := count_blocks (k := 3) (d := 2) (by omega) (by omega)
  have hs : sumBlocks 3 2 = 62 := by decide
  rw [count_630, hs] at h
  simpa using h

private lemma count_1680 : Nat.count Nat.Prime (210 * 8) = 263 := by
  have h := count_blocks (k := 5) (d := 3) (by omega) (by omega)
  have hs : sumBlocks 5 3 = 87 := by decide
  rw [count_1050, hs] at h
  simpa using h

private lemma count_2100 : Nat.count Nat.Prime (210 * 10) = 317 := by
  have h := count_blocks (k := 8) (d := 2) (by omega) (by omega)
  have hs : sumBlocks 8 2 = 54 := by decide
  rw [count_1680, hs] at h
  simpa using h

private lemma count_2940 : Nat.count Nat.Prime (210 * 14) = 424 := by
  have h := count_blocks (k := 10) (d := 4) (by omega) (by omega)
  have hs : sumBlocks 10 4 = 107 := by decide
  rw [count_2100, hs] at h
  simpa using h

private lemma count_5250 : Nat.count Nat.Prime (210 * 25) = 697 := by
  have h := count_blocks (k := 14) (d := 11) (by omega) (by omega)
  have hs : sumBlocks 14 11 = 273 := by decide
  rw [count_2940, hs] at h
  simpa using h

private lemma count_8400 : Nat.count Nat.Prime (210 * 40) = 1051 := by
  have h := count_blocks (k := 25) (d := 15) (by omega) (by omega)
  have hs : sumBlocks 25 15 = 354 := by decide
  rw [count_5250, hs] at h
  simpa using h

private lemma count_15120 : Nat.count Nat.Prime (210 * 72) = 1765 := by
  have h := count_blocks (k := 40) (d := 32) (by omega) (by omega)
  have hs : sumBlocks 40 32 = 714 := by decide
  rw [count_8400, hs] at h
  simpa using h

private lemma count_19530 : Nat.count Nat.Prime (210 * 93) = 2214 := by
  have h := count_blocks (k := 72) (d := 21) (by omega) (by omega)
  have hs : sumBlocks 72 21 = 449 := by decide
  rw [count_15120, hs] at h
  simpa using h

private lemma count_27300 : Nat.count Nat.Prime (210 * 130) = 2989 := by
  have h := count_blocks (k := 93) (d := 37) (by omega) (by omega)
  have hs : sumBlocks 93 37 = 775 := by decide
  rw [count_19530, hs] at h
  simpa using h

-- Small primeAt values (y < 210)
private lemma primeAt_1 : primeAt 1 = 2 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_2 : primeAt 2 = 3 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_3 : primeAt 3 = 5 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_4 : primeAt 4 = 7 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_5 : primeAt 5 = 11 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_6 : primeAt 6 = 13 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_7 : primeAt 7 = 17 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_8 : primeAt 8 = 19 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_9 : primeAt 9 = 23 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_10 : primeAt 10 = 29 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_11 : primeAt 11 = 31 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_13 : primeAt 13 = 41 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_17 : primeAt 17 = 59 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_19 : primeAt 19 = 67 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_23 : primeAt 23 = 83 := primeAt_eq_of_count (by norm_num) (by decide)
private lemma primeAt_29 : primeAt 29 = 109 := by
  refine primeAt_eq_of_count (by norm_num) ?_
  have h := count_small_add (m := 95) (by omega)
  have hc : (List.range 95).countP (fun r => Nat.gcd (14 + r) P13 == 1) = 22 := by decide
  rw [hc] at h
  simpa using h

private lemma primeAt_31 : primeAt 31 = 127 := by
  refine primeAt_eq_of_count (by norm_num) ?_
  have h := count_small_add (m := 113) (by omega)
  have hc : (List.range 113).countP (fun r => Nat.gcd (14 + r) P13 == 1) = 24 := by decide
  rw [hc] at h
  simpa using h

private lemma primeAt_41 : primeAt 41 = 179 := by
  refine primeAt_eq_of_count (by norm_num) ?_
  have h := count_small_add (m := 165) (by omega)
  have hc : (List.range 165).countP (fun r => Nat.gcd (14 + r) P13 == 1) = 34 := by decide
  rw [hc] at h
  simpa using h

-- Large primeAt values (y ≥ 210)
private lemma primeAt_59 : primeAt 59 = 277 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 1) (rem := 67) (by omega) (by omega)
  have hr : remCount 1 67 = 12 := by decide
  rw [count_210, hr] at h
  simpa using h

private lemma primeAt_67 : primeAt 67 = 331 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 1) (rem := 121) (by omega) (by omega)
  have hr : remCount 1 121 = 20 := by decide
  rw [count_210, hr] at h
  simpa using h

private lemma primeAt_83 : primeAt 83 = 431 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 2) (rem := 11) (by omega) (by omega)
  have hr : remCount 2 11 = 1 := by decide
  rw [count_420, hr] at h
  simpa using h

private lemma primeAt_109 : primeAt 109 = 599 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 2) (rem := 179) (by omega) (by omega)
  have hr : remCount 2 179 = 27 := by decide
  rw [count_420, hr] at h
  simpa using h

private lemma primeAt_127 : primeAt 127 = 709 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 3) (rem := 79) (by omega) (by omega)
  have hr : remCount 3 79 = 12 := by decide
  rw [count_630, hr] at h
  simpa using h

private lemma primeAt_179 : primeAt 179 = 1063 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 5) (rem := 13) (by omega) (by omega)
  have hr : remCount 5 13 = 2 := by decide
  rw [count_1050, hr] at h
  simpa using h

private lemma primeAt_277 : primeAt 277 = 1787 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 8) (rem := 107) (by omega) (by omega)
  have hr : remCount 8 107 = 13 := by decide
  rw [count_1680, hr] at h
  simpa using h

private lemma primeAt_331 : primeAt 331 = 2221 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 10) (rem := 121) (by omega) (by omega)
  have hr : remCount 10 121 = 13 := by decide
  rw [count_2100, hr] at h
  simpa using h

private lemma primeAt_431 : primeAt 431 = 3001 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 14) (rem := 61) (by omega) (by omega)
  have hr : remCount 14 61 = 6 := by decide
  rw [count_2940, hr] at h
  simpa using h

private lemma primeAt_709 : primeAt 709 = 5381 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 25) (rem := 131) (by omega) (by omega)
  have hr : remCount 25 131 = 11 := by decide
  rw [count_5250, hr] at h
  simpa using h

private lemma primeAt_1063 : primeAt 1063 = 8527 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 40) (rem := 127) (by omega) (by omega)
  have hr : remCount 40 127 = 11 := by decide
  rw [count_8400, hr] at h
  simpa using h

private lemma primeAt_1787 : primeAt 1787 = 15299 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 72) (rem := 179) (by omega) (by omega)
  have hr : remCount 72 179 = 21 := by decide
  rw [count_15120, hr] at h
  simpa using h

private lemma primeAt_2221 : primeAt 2221 = 19577 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 93) (rem := 47) (by omega) (by omega)
  have hr : remCount 93 47 = 6 := by decide
  rw [count_19530, hr] at h
  simpa using h

private lemma primeAt_3001 : primeAt 3001 = 27457 := by
  refine primeAt_eq_of_count (prime_of_gcd (by omega) (by omega) (by decide)) ?_
  have h := count_block_rem (k := 130) (rem := 157) (by omega) (by omega)
  have hr : remCount 130 157 = 11 := by decide
  rw [count_27300, hr] at h
  simpa using h

-- Exact evaluations of pips4 1 .. pips4 9 and lower bound for pips4 10
private lemma pips4_1 : pips4 1 = 31 := by
  simp only [pips4, Function.iterate_succ_apply', Function.iterate_zero_apply,
    primeAt_1, primeAt_2, primeAt_3, primeAt_5, primeAt_11]

private lemma pips4_2 : pips4 2 = 127 := by
  simp only [pips4, Function.iterate_succ_apply', Function.iterate_zero_apply,
    primeAt_2, primeAt_3, primeAt_5, primeAt_11, primeAt_31]

private lemma pips4_3 : pips4 3 = 709 := by
  simp only [pips4, Function.iterate_succ_apply', Function.iterate_zero_apply,
    primeAt_3, primeAt_5, primeAt_11, primeAt_31, primeAt_127]

private lemma pips4_4 : pips4 4 = 1787 := by
  simp only [pips4, Function.iterate_succ_apply', Function.iterate_zero_apply,
    primeAt_4, primeAt_7, primeAt_17, primeAt_59, primeAt_277]

private lemma pips4_5 : pips4 5 = 5381 := by
  simp only [pips4, Function.iterate_succ_apply', Function.iterate_zero_apply,
    primeAt_5, primeAt_11, primeAt_31, primeAt_127, primeAt_709]

private lemma pips4_6 : pips4 6 = 8527 := by
  simp only [pips4, Function.iterate_succ_apply', Function.iterate_zero_apply,
    primeAt_6, primeAt_13, primeAt_41, primeAt_179, primeAt_1063]

private lemma pips4_7 : pips4 7 = 15299 := by
  simp only [pips4, Function.iterate_succ_apply', Function.iterate_zero_apply,
    primeAt_7, primeAt_17, primeAt_59, primeAt_277, primeAt_1787]

private lemma pips4_8 : pips4 8 = 19577 := by
  simp only [pips4, Function.iterate_succ_apply', Function.iterate_zero_apply,
    primeAt_8, primeAt_19, primeAt_67, primeAt_331, primeAt_2221]

private lemma pips4_9 : pips4 9 = 27457 := by
  simp only [pips4, Function.iterate_succ_apply', Function.iterate_zero_apply,
    primeAt_9, primeAt_23, primeAt_83, primeAt_431, primeAt_3001]

private lemma pips4_10_ge : 27481 ≤ pips4 10 := by
  have h4 : 3025 ≤ primeAt 599 := by
    have h := primeAt_add_le (a := 431) (d := 168) (by omega)
    rw [primeAt_431, show (431 + 168 : ℕ) = 599 by norm_num] at h
    omega
  have h5 : 27481 ≤ primeAt (primeAt 599) := by
    have h1 := primeAt_mono (a := 3025) (b := primeAt 599) (by omega) h4
    have h2 := primeAt_add_le (a := 3001) (d := 24) (by omega)
    rw [primeAt_3001, show (3001 + 24 : ℕ) = 3025 by norm_num] at h2
    omega
  simpa only [pips4, Function.iterate_succ_apply', Function.iterate_zero_apply,
    primeAt_10, primeAt_29, primeAt_109] using h5

theorem main : OMA.R_oeis_a088973_R1.H1 := by
  intro n hn1 hn10
  interval_cases n
  · refine ⟨41, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · rw [pips4_1]; omega
    · rw [pips4_2]; omega
  · refine ⟨137, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · rw [pips4_2]; omega
    · rw [pips4_3]; omega
  · refine ⟨809, by norm_num, prime_of_gcd (by omega) (by omega) (by decide),
      prime_of_gcd (by omega) (by omega) (by decide), ?_, ?_⟩
    · rw [pips4_3]; omega
    · rw [pips4_4]; omega
  · refine ⟨1787, by norm_num, prime_of_gcd (by omega) (by omega) (by decide),
      prime_of_gcd (by omega) (by omega) (by decide), ?_, ?_⟩
    · rw [pips4_4]
    · rw [pips4_5]; omega
  · refine ⟨5417, by norm_num, prime_of_gcd (by omega) (by omega) (by decide),
      prime_of_gcd (by omega) (by omega) (by decide), ?_, ?_⟩
    · rw [pips4_5]; omega
    · rw [pips4_6]; omega
  · refine ⟨8537, by norm_num, prime_of_gcd (by omega) (by omega) (by decide),
      prime_of_gcd (by omega) (by omega) (by decide), ?_, ?_⟩
    · rw [pips4_6]; omega
    · rw [pips4_7]; omega
  · refine ⟨15329, by norm_num, prime_of_gcd (by omega) (by omega) (by decide),
      prime_of_gcd (by omega) (by omega) (by decide), ?_, ?_⟩
    · rw [pips4_7]; omega
    · rw [pips4_8]; omega
  · refine ⟨19697, by norm_num, prime_of_gcd (by omega) (by omega) (by decide),
      prime_of_gcd (by omega) (by omega) (by decide), ?_, ?_⟩
    · rw [pips4_8]; omega
    · rw [pips4_9]; omega
  · refine ⟨27479, by norm_num, prime_of_gcd (by omega) (by omega) (by decide),
      prime_of_gcd (by omega) (by omega) (by decide), ?_, ?_⟩
    · rw [pips4_9]; omega
    · have := pips4_10_ge; omega

end OMA.P_oeis_a088973_R1_H1

theorem OMA.solution : OMA.R_oeis_a088973_R1.H1 := OMA.P_oeis_a088973_R1_H1.main
