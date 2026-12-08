-- Credit: @longvvy
import OMAReductions.R_oeis_a214788_R1

namespace OMA.P_oeis_a214788_R1_H1

open OMA.S_oeis_a214788

private def mulFib (n : ℕ) (p q : ℕ × ℕ) : ℕ × ℕ :=
  ((p.1 * q.1 + p.1 * q.2 + p.2 * q.1) % n, (p.1 * q.1 + p.2 * q.2) % n)

private def fibPowAux (n : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1 % n)
  | fuel + 1, m =>
    if m = 0 then (0, 1 % n)
    else
      let half := fibPowAux n fuel (m / 2)
      let sq := mulFib n half half
      if m % 2 = 0 then sq else mulFib n sq (1 % n, 0)

private def hasSmallDiv (n : ℕ) : Bool :=
  (List.range 32).any (fun d => decide (2 ≤ d ∧ d < n ∧ n % d = 0))

private def checkOne (n : ℕ) : Bool :=
  if n ≤ 4 ∨ n = 6 ∨ n = 8 then true
  else if hasSmallDiv n then decide (((fibPowAux n 10 (n - 4)).1 + 5) % n ≠ 0)
  else true

private def checkSlice (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOne lo && checkSlice (lo + 1) len

private lemma checkSlice_spec :
    ∀ len lo n : ℕ, checkSlice lo len = true → lo ≤ n → n < lo + len → checkOne n = true := by
  intro len
  induction len with
  | zero =>
    intro lo n _ hlo hhi
    omega
  | succ len ih =>
    intro lo n hchk hlo hhi
    simp only [checkSlice, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact hchk.1
    · exact ih (lo + 1) n hchk.2 (by omega) (by omega)

private theorem slice1 : checkSlice 5 250 = true := by decide +kernel
private theorem slice2 : checkSlice 255 250 = true := by decide +kernel
private theorem slice3 : checkSlice 505 250 = true := by decide +kernel
private theorem slice4 : checkSlice 755 246 = true := by decide +kernel

private theorem checkOne_le_1000 {n : ℕ} (h5 : 5 ≤ n) (hn : n ≤ 1000) : checkOne n = true := by
  by_cases h1 : n < 255
  · exact checkSlice_spec 250 5 n slice1 h5 h1
  · by_cases h2 : n < 505
    · exact checkSlice_spec 250 255 n slice2 (by omega) h2
    · by_cases h3 : n < 755
      · exact checkSlice_spec 250 505 n slice3 (by omega) h3
      · exact checkSlice_spec 246 755 n slice4 (by omega) (by omega)

private def IsFibPair (n a : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1 : ZMod n) = (Nat.fib a : ZMod n) ∧
    ((p.1 : ZMod n) + (p.2 : ZMod n)) = (Nat.fib (a + 1) : ZMod n)

private lemma isFibPair_zero (n : ℕ) : IsFibPair n 0 (0, 1 % n) := by
  constructor
  · simp [Nat.fib_zero]
  · simp only [Nat.cast_zero, zero_add, Nat.fib_one]
    rw [ZMod.natCast_mod, Nat.cast_one]

private lemma isFibPair_one (n : ℕ) : IsFibPair n 1 (1 % n, 0) := by
  constructor
  · simp [Nat.fib_one, ZMod.natCast_mod]
  · simp [Nat.fib_two, ZMod.natCast_mod]

private lemma isFibPair_mul {n a b : ℕ} {p q : ℕ × ℕ}
    (hp : IsFibPair n a p) (hq : IsFibPair n b q) :
    IsFibPair n (a + b) (mulFib n p q) := by
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  have hv : (p.2 : ZMod n) = (Nat.fib (a + 1) : ZMod n) - (Nat.fib a : ZMod n) := by
    linear_combination hp2 - hp1
  constructor
  · simp only [mulFib, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    rw [hp1, hq1, hv]
    cases b with
    | zero =>
      simp only [Nat.add_zero, Nat.fib_zero, Nat.cast_zero] at hq1 hq2 ⊢
      have hq2' : (q.2 : ZMod n) = 1 := by
        rw [Nat.fib_one, Nat.cast_one] at hq2
        linear_combination hq2 - hq1
      rw [hq2']
      ring
    | succ c =>
      simp only [Nat.fib_add_two, Nat.cast_add] at hq2
      have hq2' : (q.2 : ZMod n) = (Nat.fib c : ZMod n) := by
        linear_combination hq2 - hq1
      rw [hq2']
      have hadd := congrArg (Nat.cast : ℕ → ZMod n) (Nat.fib_add a c)
      simp only [Nat.cast_add, Nat.cast_mul] at hadd
      rw [show a + (c + 1) = a + c + 1 by omega, hadd]
      ring
  · simp only [mulFib, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    have hl :
        ((p.1 : ZMod n) * q.1 + p.1 * q.2 + p.2 * q.1 + (p.1 * q.1 + p.2 * q.2)) =
          (p.1 : ZMod n) * q.1 + ((p.1 : ZMod n) + p.2) * ((q.1 : ZMod n) + q.2) := by
      ring
    rw [hl, hp2, hp1, hq2, hq1]
    have hadd := congrArg (Nat.cast : ℕ → ZMod n) (Nat.fib_add a b)
    simp only [Nat.cast_add, Nat.cast_mul] at hadd
    exact hadd.symm

private lemma fibPowAux_spec (n : ℕ) :
    ∀ fuel m : ℕ, m < 2 ^ fuel → IsFibPair n m (fibPowAux n fuel m) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simpa [fibPowAux] using isFibPair_zero n
  | succ fuel ih =>
    intro m hm
    unfold fibPowAux
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte]
      exact isFibPair_zero n
    · simp only [hm0, ↓reduceIte]
      have hdiv : m / 2 < 2 ^ fuel := by
        rw [pow_succ] at hm
        omega
      have hhalf := ih (m / 2) hdiv
      have hsq := isFibPair_mul hhalf hhalf
      by_cases hev : m % 2 = 0
      · simp only [hev, ↓reduceIte]
        rwa [show m / 2 + m / 2 = m by omega] at hsq
      · simp only [hev, ↓reduceIte]
        have hm1 := isFibPair_mul hsq (isFibPair_one n)
        rwa [show m / 2 + m / 2 + 1 = m by omega] at hm1

private lemma prime_of_no_small_div {n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ 1000)
    (h : hasSmallDiv n = false) : n.Prime := by
  rw [Nat.prime_def_minFac]
  refine ⟨h2, ?_⟩
  by_contra hne
  have hnp : ¬ n.Prime := fun hp => hne hp.minFac_eq
  have hlt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) hne
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hd32 : n.minFac < 32 := by
    by_contra hge
    have : 32 ≤ n.minFac := by omega
    nlinarith
  have hd2 : 2 ≤ n.minFac := hp.two_le
  have hdvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  have hany : hasSmallDiv n = true := by
    unfold hasSmallDiv
    rw [List.any_eq_true]
    exact ⟨n.minFac, List.mem_range.mpr hd32, by simp [hd2, hlt, hdvd]⟩
  rw [h] at hany
  cases hany

theorem solved_H1 : OMA.R_oeis_a214788_R1.H1 := by
  classical
  intro n hn1 hn1000 hb
  by_cases hn4 : n ≤ 4
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact Or.inr (by decide)
    · exfalso
      have hb1 : b 4 = 1 := by omega
      unfold b at hb1
      split_ifs at hb1 with h
      have := (Nat.find_spec h).1
      omega
  · by_cases h8 : n = 8
    · exact Or.inl h8
    · by_cases h6 : n = 6
      · exfalso
        subst h6
        have hb3 : b 6 = 3 := by omega
        unfold b at hb3
        split_ifs at hb3 with h
        have hk2 : 2 ≤ 2 ∧ 6 ∣ Nat.fib (2 - 1) + 5 := by decide
        have hle : Nat.find h ≤ 2 := Nat.find_le hk2
        omega
      · have hchk := checkOne_le_1000 (by omega) hn1000
        simp only [checkOne, show ¬(n ≤ 4 ∨ n = 6 ∨ n = 8) by omega, ↓reduceIte] at hchk
        by_cases hdiv : hasSmallDiv n = true
        · exfalso
          simp only [hdiv, ↓reduceIte, decide_eq_true_eq] at hchk
          have hbn : b n = n - 3 := by omega
          unfold b at hbn
          split_ifs at hbn with h
          · have hdvd : n ∣ Nat.fib (n - 4) + 5 := by
              have hs := (Nat.find_spec h).2
              rwa [hbn, show n - 3 - 1 = n - 4 by omega] at hs
            have hspec := fibPowAux_spec n 10 (n - 4) (by omega)
            have hmod : ((fibPowAux n 10 (n - 4)).1 + 5 : ℕ) % n = (Nat.fib (n - 4) + 5) % n := by
              apply (ZMod.natCast_eq_natCast_iff _ _ n).mp
              push_cast
              rw [hspec.1]
            have hz : (Nat.fib (n - 4) + 5) % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
            rw [hmod, hz] at hchk
            exact hchk rfl
          · omega
        · have hf : hasSmallDiv n = false := Bool.eq_false_iff.mpr hdiv
          exact Or.inr (prime_of_no_small_div (by omega) hn1000 hf)

end OMA.P_oeis_a214788_R1_H1

theorem OMA.solution : OMA.R_oeis_a214788_R1.H1 := OMA.P_oeis_a214788_R1_H1.solved_H1
