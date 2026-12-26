import OMAReductions.R_oeis_a088973_R1

-- Credit: @longvvy

/-!
Proof of `oeis-a088973.R1.H2`: for every `10 ≤ n < 100`, there is a twin prime pair
`(p, p + 2)` with `p % 6 = 5` inside `[pips4 n, pips4 (n + 1)]`.

Method:
1. `prime_iff_gcd43` / `prime_iff_gcd370`: exact primality via a single `Nat.gcd` with
   primorials `P43` (primes ≤ 191, valid `< 193²`) and `P370` (primes ≤ 2531, valid `< 2539²`).
2. Verified piecewise-constant prime counter `piS x = π(x)` for all `x ≤ 36887`.
3. Meissel formula `π(x) + P₂(x, a) + 1 = φ(x, a) + a` (when `x < p_a³` and `p_{a-1} ≤ x`),
   using specialized `φ_5..φ_42` (base `φ_5` mod 2310) and the `piS` shortcut for `m < p_k²`.
4. Certify `k₁, k₂, k₃, k₄` for `n = 10..100` and 90 explicit twin primes `(p_n, p_n + 2)`
   satisfying `k₄(n) ≤ π(p_n) < k₄(n + 1)`.
-/

namespace OMA.P_oeis_a088973_R1_H2

open OMA.S_oeis_a088973

private noncomputable abbrev pSeq (i : ℕ) : ℕ := Nat.nth Nat.Prime i
private noncomputable abbrev pi (x : ℕ) : ℕ := Nat.count Nat.Prime (x + 1)

private noncomputable def phi (x a : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun m => ∀ i < a, ¬ pSeq i ∣ m)).card

-- ---------------------------------------------------------------------------
-- Section 1: Basic prime / pi / primeAt equivalences
-- ---------------------------------------------------------------------------

private lemma blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true :=
  Nat.blt_eq.mpr h

private lemma blt_false {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (Nat.blt_eq.mp hb) (by omega)

private lemma ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq.mpr h

private lemma ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) (by omega)

private lemma beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true :=
  Nat.beq_eq.mpr h

private lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hb) h

private lemma beq_eq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b :=
  Iff.intro (fun hf he => by rw [beq_true he] at hf; cases hf) beq_false

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {L : List ℕ}, q ∣ L.prod → ∃ r ∈ L, q ∣ r
  | [], h => absurd h hq.not_dvd_one
  | a :: as, h => by
    simp only [List.prod_cons] at h
    rcases hq.prime.dvd_or_dvd h with h1 | h2
    · exact ⟨a, by simp, h1⟩
    · obtain ⟨r, hr, hqr⟩ := prime_dvd_list_prod hq h2
      exact ⟨r, by simp [hr], hqr⟩

private lemma pSeq_prime (i : ℕ) : (pSeq i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma pSeq_strictMono : StrictMono pSeq :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma pSeq_two_le (i : ℕ) : 2 ≤ pSeq i := (pSeq_prime i).two_le

private lemma pi_pSeq (i : ℕ) : pi (pSeq i) = i + 1 := by
  unfold pi pSeq
  rw [Nat.count_succ_eq_succ_count_iff.mpr (pSeq_prime i)]
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i]

private lemma pi_zero : pi 0 = 0 := by unfold pi; decide
private lemma pi_one : pi 1 = 0 := by unfold pi; decide

private lemma pi_mono {a b : ℕ} (h : a ≤ b) : pi a ≤ pi b :=
  Nat.count_monotone Nat.Prime (by omega)

private lemma pi_step_prime {m : ℕ} (hp : m.Prime) : pi m = pi (m - 1) + 1 := by
  cases m with
  | zero => exact absurd hp Nat.not_prime_zero
  | succ k =>
    unfold pi
    rw [Nat.add_sub_cancel]
    exact Nat.count_succ_eq_succ_count_iff.mpr hp

private lemma pi_step_not_prime {m : ℕ} (hnp : ¬ m.Prime) : pi m = pi (m - 1) := by
  cases m with
  | zero => simp [pi_zero]
  | succ k =>
    unfold pi
    rw [Nat.add_sub_cancel]
    exact Nat.count_succ_eq_count_iff.mpr hnp

private lemma pi_eq_of_no_prime {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m, a < m → m ≤ b → ¬ m.Prime) : pi b = pi a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases hle : a ≤ k
    · rw [pi_step_not_prime (h (k + 1) (by omega) le_rfl), Nat.add_sub_cancel]
      exact ih hle (fun m hm1 hm2 => h m hm1 (by omega))
    · have : a = k + 1 := by omega
      subst this; rfl

private lemma pi_eq_of_prime_gap {p hi c : ℕ} (hp1 : 1 ≤ p) (hph : p < hi)
    (hp : p.Prime) (hno : ∀ m, p < m → m < hi → ¬ m.Prime) (hc : pi (p - 1) = c) :
    (∀ x, p ≤ x → x < hi → pi x = c + 1) ∧ pi (hi - 1) = c + 1 := by
  have hp_val : pi p = c + 1 := by rw [pi_step_prime hp, hc]
  have hall : ∀ x, p ≤ x → x < hi → pi x = c + 1 := fun x hx1 hx2 => by
    rw [pi_eq_of_no_prime hx1 (fun m hm1 hm2 => hno m hm1 (by omega)), hp_val]
  exact ⟨hall, hall (hi - 1) (by omega) (by omega)⟩

private lemma primeAt_le_iff {k M : ℕ} (hk : 1 ≤ k) : primeAt k ≤ M ↔ k ≤ pi M := by
  unfold primeAt pi
  constructor
  · intro h
    have := pi_mono h
    rw [pi_pSeq (k - 1)] at this
    change k - 1 + 1 ≤ Nat.count Nat.Prime (M + 1) at this
    omega
  · intro h
    by_contra hlt
    push Not at hlt
    have hkm : k - 1 < Nat.count Nat.Prime (M + 1) := by omega
    have hp := Nat.nth_lt_of_lt_count hkm
    omega

private lemma le_primeAt_iff {L k : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) :
    L ≤ primeAt k ↔ pi (L - 1) < k := by
  have h1 := primeAt_le_iff (k := k) (M := L - 1) hk
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := h1.mpr hc
    omega
  · intro h
    by_contra hc
    push Not at hc
    have := h1.mp (by omega)
    omega

private lemma primeAt_eq_of_prime_pi {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hpi : pi p = k) :
    primeAt k = p := by
  have hc : Nat.count Nat.Prime p = k - 1 := by
    cases p with
    | zero => exact absurd hp Nat.not_prime_zero
    | succ q =>
      have hp' : pi (q + 1) = Nat.count Nat.Prime (q + 1) + 1 :=
        Nat.count_succ_eq_succ_count_iff.mpr hp
      omega
  unfold primeAt
  rw [← hc]
  exact Nat.nth_count hp

-- ---------------------------------------------------------------------------
-- Section 2: Primorial primality certificates (P43 and P370)
-- ---------------------------------------------------------------------------
private def p43List : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191]
private def P43 : ℕ := 1030893141925860008499560888835674370998623848299590975192766715520279329390
private lemma P43_eq_prod : P43 = p43List.prod := rfl

private def isSmallPrime (m : ℕ) : Bool :=
  Nat.ble 2 m &&
  (cond (Nat.blt m 17)
    (m == 2 || m == 3 || m == 5 || m == 7 || m == 11 || m == 13)
    (Nat.blt m 289 &&
     !(Nat.beq (m % 2) 0) && !(Nat.beq (m % 3) 0) && !(Nat.beq (m % 5) 0) &&
     !(Nat.beq (m % 7) 0) && !(Nat.beq (m % 11) 0) && !(Nat.beq (m % 13) 0)))

private lemma isSmallPrime_sound {m : ℕ} (hm : m < 289) :
    isSmallPrime m = true ↔ m.Prime := by
  constructor
  · intro h
    by_cases h17 : m < 17
    · interval_cases m <;> simp_all [isSmallPrime] <;> decide
    · have hm17 : 17 ≤ m := by omega
      have hb : Nat.blt m 17 = false := blt_false (by omega)
      simp only [isSmallPrime, hb, Bool.and_eq_true, Bool.not_eq_true', cond_false,
        beq_eq_false_iff, Nat.ble_eq, Nat.blt_eq] at h
      obtain ⟨_, ⟨⟨⟨⟨⟨⟨_, d2⟩, d3⟩, d5⟩, d7⟩, d11⟩, d13⟩⟩ := h
      by_contra hnp
      have hq := Nat.minFac_prime (by omega : m ≠ 1)
      have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      have hq17 : m.minFac < 17 := by nlinarith
      have hqdvd : m.minFac ∣ m := Nat.minFac_dvd m
      interval_cases hmv : m.minFac
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
      · exact d2 (Nat.mod_eq_zero_of_dvd (hmv ▸ hqdvd))
      · exact d3 (Nat.mod_eq_zero_of_dvd (hmv ▸ hqdvd))
      · exact absurd hq (by decide)
      · exact d5 (Nat.mod_eq_zero_of_dvd (hmv ▸ hqdvd))
      · exact absurd hq (by decide)
      · exact d7 (Nat.mod_eq_zero_of_dvd (hmv ▸ hqdvd))
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
      · exact d11 (Nat.mod_eq_zero_of_dvd (hmv ▸ hqdvd))
      · exact absurd hq (by decide)
      · exact d13 (Nat.mod_eq_zero_of_dvd (hmv ▸ hqdvd))
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
  · intro hp
    by_cases h17 : m < 17
    · interval_cases m <;> simp_all [isSmallPrime] <;> exact absurd hp (by decide)
    · have h2 : 2 ≤ m := hp.two_le
      have hb : Nat.blt m 17 = false := blt_false (by omega)
      have hnd : ∀ q : ℕ, q.Prime → q < 17 → ¬ q ∣ m := by
        intro q hqp hq17 hdvd
        rcases (Nat.prime_dvd_prime_iff_eq hqp hp).mp hdvd with rfl
        omega
      have d2 : m % 2 ≠ 0 := fun h => hnd 2 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)
      have d3 : m % 3 ≠ 0 := fun h => hnd 3 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)
      have d5 : m % 5 ≠ 0 := fun h => hnd 5 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)
      have d7 : m % 7 ≠ 0 := fun h => hnd 7 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)
      have d11 : m % 11 ≠ 0 := fun h => hnd 11 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)
      have d13 : m % 13 ≠ 0 := fun h => hnd 13 (by decide) (by omega) (Nat.dvd_of_mod_eq_zero h)
      simp only [isSmallPrime, hb, Bool.and_eq_true, Bool.not_eq_true', cond_false,
        beq_eq_false_iff, Nat.ble_eq, Nat.blt_eq]
      exact ⟨h2, ⟨⟨⟨⟨⟨⟨hm, d2⟩, d3⟩, d5⟩, d7⟩, d11⟩, d13⟩⟩

private def chkMemP43 : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, m => (!isSmallPrime m || p43List.contains m) && chkMemP43 k (m + 1)

private lemma chkMemP43_sound :
    ∀ k m, chkMemP43 k m = true → ∀ q, m ≤ q → q < m + k → isSmallPrime q = true → q ∈ p43List
  | 0, _, _, _, h1, h2, _ => by omega
  | k + 1, m, h, q, h1, h2, hsp => by
    simp only [chkMemP43, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_eq_mem] at h
    by_cases hqm : q = m
    · subst hqm
      rcases h.1 with hf | hm
      · rw [hf] at hsp; cases hsp
      · simpa using hm
    · exact chkMemP43_sound k (m + 1) h.2 q (by omega) (by omega) hsp

private lemma mem_p43_of_prime_le {q : ℕ} (hq : q.Prime) (hle : q ≤ 191) : q ∈ p43List := by
  have h0 : chkMemP43 48 0 = true := rfl
  have h1 : chkMemP43 48 48 = true := rfl
  have h2 : chkMemP43 48 96 = true := rfl
  have h3 : chkMemP43 48 144 = true := rfl
  have hsp : isSmallPrime q = true := (isSmallPrime_sound (by omega)).mpr hq
  by_cases c0 : q < 48
  · exact chkMemP43_sound 48 0 h0 q (by omega) (by omega) hsp
  · by_cases c1 : q < 96
    · exact chkMemP43_sound 48 48 h1 q (by omega) (by omega) hsp
    · by_cases c2 : q < 144
      · exact chkMemP43_sound 48 96 h2 q (by omega) (by omega) hsp
      · exact chkMemP43_sound 48 144 h3 q (by omega) (by omega) hsp

private lemma prime_iff_gcd_prod {L : List ℕ} {P B m : ℕ}
    (hP : P = L.prod)
    (hAll : ∀ q ∈ L, q.Prime ∧ q ≤ B)
    (hMem : ∀ q, q.Prime → q ≤ B → q ∈ L)
    (hB1 : 1 ≤ B) (hB : B < m) (hM : m < (B + 2) * (B + 2)) (hNo : ¬ (B + 1).Prime) :
    m.Prime ↔ Nat.gcd m P = 1 := by
  subst hP
  constructor
  · intro hp
    by_contra hne
    have hq := Nat.minFac_prime hne
    have hqd : (Nat.gcd m L.prod).minFac ∣ Nat.gcd m L.prod := Nat.minFac_dvd _
    have hqm : (Nat.gcd m L.prod).minFac ∣ m := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqL : (Nat.gcd m L.prod).minFac ∣ L.prod := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hmeq : (Nat.gcd m L.prod).minFac = m := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqm
    have ⟨r, hr, hqr⟩ := prime_dvd_list_prod hq hqL
    have ⟨hrp, hrb⟩ := hAll r hr
    have hreq : (Nat.gcd m L.prod).minFac = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
    omega
  · intro hg
    by_contra hnp
    have hq := Nat.minFac_prime (by omega : m ≠ 1)
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hlt : m.minFac < B + 2 := by
      have : m.minFac * m.minFac < (B + 2) * (B + 2) := by nlinarith
      nlinarith
    have hleB : m.minFac ≤ B := by
      by_contra hc
      have heq : m.minFac = B + 1 := by omega
      exact hNo (heq ▸ hq)
    have hmem : m.minFac ∈ L := hMem m.minFac hq hleB
    have hdP : m.minFac ∣ L.prod := List.dvd_prod hmem
    have hdG : m.minFac ∣ Nat.gcd m L.prod := Nat.dvd_gcd (Nat.minFac_dvd m) hdP
    rw [hg] at hdG
    exact hq.not_dvd_one hdG

private lemma prime_iff_gcd43 {m : ℕ} (h1 : 191 < m) (h2 : m < 37249) :
    m.Prime ↔ Nat.gcd m P43 = 1 :=
  prime_iff_gcd_prod P43_eq_prod
    (by
      have h : p43List.all (fun q => isSmallPrime q && Nat.ble q 191) = true := by rfl
      intro q hq
      have hm := List.all_eq_true.mp h q hq
      simp only [Bool.and_eq_true, Nat.ble_eq] at hm
      exact ⟨(isSmallPrime_sound (by omega)).mp hm.1, hm.2⟩)
    (fun _ hq hle => mem_p43_of_prime_le hq hle)
    (by omega) h1 (by omega) (by
      intro h192
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) h192).mp (by decide : 2 ∣ 192)
      omega)

private def isComp43 (m : ℕ) : Bool :=
  Nat.beq (m % 2) 0 || Nat.beq (m % 3) 0 || Nat.beq (m % 5) 0 ||
  !(Nat.beq (Nat.gcd m P43) 1)

private lemma isComp43_sound {m : ℕ} (h1 : 191 < m) (h2 : m < 37249) (hc : isComp43 m = true) :
    ¬ m.Prime := by
  unfold isComp43 at hc
  intro hp
  have hg : Nat.gcd m P43 = 1 := (prime_iff_gcd43 h1 h2).mp hp
  have d2 : m % 2 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have d3 : m % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have d5 : m % 5 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  rw [beq_false d2, beq_false d3, beq_false d5, beq_true hg] at hc
  cases hc

private def chkNoPrimeBig : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, m => isComp43 m && chkNoPrimeBig k (m + 1)

private lemma chkNoPrimeBig_sound :
    ∀ k m, 191 < m → m + k ≤ 37249 → chkNoPrimeBig k m = true →
      ∀ x, m ≤ x → x < m + k → ¬ x.Prime
  | 0, _, _, _, _, _, h1, h2 => by omega
  | k + 1, m, hm1, hm2, hc, x, hx1, hx2 => by
    simp only [chkNoPrimeBig, Bool.and_eq_true] at hc
    by_cases hxm : x = m
    · subst hxm; exact isComp43_sound hm1 (by omega) hc.1
    · exact chkNoPrimeBig_sound k (m + 1) (by omega) (by omega) hc.2 x (by omega) (by omega)

private def chkNoPrimeSm : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, m => !isSmallPrime m && chkNoPrimeSm k (m + 1)

private lemma chkNoPrimeSm_sound :
    ∀ k m, m + k ≤ 289 → chkNoPrimeSm k m = true →
      ∀ x, m ≤ x → x < m + k → ¬ x.Prime
  | 0, _, _, _, _, h1, h2 => by omega
  | k + 1, m, hm, hc, x, hx1, hx2 => by
    simp only [chkNoPrimeSm, Bool.and_eq_true, Bool.not_eq_true'] at hc
    by_cases hxm : x = m
    · subst hxm
      intro hp
      have := (isSmallPrime_sound (by omega)).mpr hp
      rw [hc.1] at this; cases this
    · exact chkNoPrimeSm_sound k (m + 1) (by omega) hc.2 x (by omega) (by omega)

-- ---------------------------------------------------------------------------
-- Section 3: Verified prime-counting function piS (exact for x ≤ 36887)
-- ---------------------------------------------------------------------------

private def PiOk (f : ℕ → ℕ) (lo hi c0 c1 : ℕ) : Prop :=
  pi (lo - 1) = c0 → (∀ x, lo ≤ x → x < hi → f x = pi x) ∧ pi (hi - 1) = c1

private lemma pi_node {f g : ℕ → ℕ} {lo s hi c0 c1 c2 : ℕ}
    (hf : PiOk f lo s c0 c1) (hg : PiOk g s hi c1 c2) :
    PiOk (fun x => cond (Nat.blt x s) (f x) (g x)) lo hi c0 c2 := by
  intro h0
  obtain ⟨hf', h1⟩ := hf h0
  obtain ⟨hg', h2⟩ := hg h1
  refine ⟨fun x hx1 hx2 => ?_, h2⟩
  dsimp only
  by_cases hxs : x < s
  · rw [blt_true hxs]; exact hf' x hx1 hxs
  · rw [blt_false (by omega)]; exact hg' x (by omega) hx2

private lemma pi_seg_sm (lo p hi c : ℕ)
    (hok : (Nat.beq lo p && Nat.blt p hi && Nat.blt hi 290 && isSmallPrime p &&
            chkNoPrimeSm (hi - p - 1) (p + 1)) = true) :
    PiOk (fun x => cond (Nat.blt x p) c (c + 1)) lo hi c (c + 1) := by
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hok
  obtain ⟨⟨⟨⟨rfl, hph⟩, hhi⟩, hsp⟩, hno⟩ := hok
  have hp : lo.Prime := (isSmallPrime_sound (by omega)).mp hsp
  have hnp : ∀ m, lo < m → m < hi → ¬ m.Prime := fun m hm1 hm2 =>
    chkNoPrimeSm_sound (hi - lo - 1) (lo + 1) (by omega) hno m (by omega) (by omega)
  intro h0
  obtain ⟨hall, hend⟩ := pi_eq_of_prime_gap hp.pos hph hp hnp h0
  refine ⟨fun x hx1 hx2 => ?_, hend⟩
  dsimp only
  rw [blt_false hx1]; exact (hall x hx1 hx2).symm

private def chkSegBig (p hi : ℕ) : Bool :=
  Nat.blt 191 p && Nat.blt p hi && Nat.ble hi 37249 &&
  Nat.beq (Nat.gcd p P43) 1 && chkNoPrimeBig (hi - p - 1) (p + 1)

private lemma pi_seg_big (p hi c : ℕ) (hok : chkSegBig p hi = true) :
    PiOk (fun _ => c + 1) p hi c (c + 1) := by
  unfold chkSegBig at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at hok
  obtain ⟨⟨⟨⟨hp191, hph⟩, hhi⟩, hg⟩, hno⟩ := hok
  have hp : p.Prime := (prime_iff_gcd43 hp191 (by omega)).mpr hg
  have hnp : ∀ m, p < m → m < hi → ¬ m.Prime := fun m hm1 hm2 =>
    chkNoPrimeBig_sound (hi - p - 1) (p + 1) (by omega) (by omega) hno m (by omega) (by omega)
  intro h0
  obtain ⟨hall, hend⟩ := pi_eq_of_prime_gap (by omega) hph hp hnp h0
  exact ⟨fun x hx1 hx2 => (hall x hx1 hx2).symm, hend⟩

private lemma pi_seg_big' (p hi c : ℕ) (hok : chkSegBig p hi = true) :
    PiOk (fun x => cond (Nat.blt x p) c (c + 1)) p hi c (c + 1) := by
  intro h0
  obtain ⟨hall, hend⟩ := pi_seg_big p hi c hok h0
  refine ⟨fun x hx1 hx2 => ?_, hend⟩
  dsimp only
  rw [blt_false hx1]; exact hall x hx1 hx2

private lemma pi_seg_big_eq (p hi c c' : ℕ) (hc : c + 1 = c') (hok : chkSegBig p hi = true) :
    PiOk (fun _ => c') p hi c c' := by
  subst hc; exact pi_seg_big p hi c hok

private lemma pi_seg_big_eq' (p hi c c' : ℕ) (hc : c + 1 = c') (hok : chkSegBig p hi = true) :
    PiOk (fun x => cond (Nat.blt x p) c c') p hi c c' := by
  subst hc; exact pi_seg_big' p hi c hok

private def eval8 (x b p0 p1 p2 p3 p4 p5 p6 p7 : ℕ) : ℕ :=
  cond (Nat.blt x p4)
    (cond (Nat.blt x p2)
      (cond (Nat.blt x p1) (cond (Nat.blt x p0) b (b + 1)) (b + 2))
      (cond (Nat.blt x p3) (b + 3) (b + 4)))
    (cond (Nat.blt x p6)
      (cond (Nat.blt x p5) (b + 5) (b + 6))
      (cond (Nat.blt x p7) (b + 7) (b + 8)))

private lemma eval8_ok (b p0 p1 p2 p3 p4 p5 p6 p7 hi : ℕ)
    (hok : (chkSegBig p0 p1 && chkSegBig p1 p2 && chkSegBig p2 p3 && chkSegBig p3 p4 &&
            chkSegBig p4 p5 && chkSegBig p5 p6 && chkSegBig p6 p7 && chkSegBig p7 hi) = true) :
    PiOk (fun x => eval8 x b p0 p1 p2 p3 p4 p5 p6 p7) p0 hi b (b + 8) := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hok
  have s0 := pi_seg_big_eq' p0 p1 b (b + 1) rfl h0
  have s1 := pi_seg_big_eq p1 p2 (b + 1) (b + 2) (by omega) h1
  have s2 := pi_seg_big_eq p2 p3 (b + 2) (b + 3) (by omega) h2
  have s3 := pi_seg_big_eq p3 p4 (b + 3) (b + 4) (by omega) h3
  have s4 := pi_seg_big_eq p4 p5 (b + 4) (b + 5) (by omega) h4
  have s5 := pi_seg_big_eq p5 p6 (b + 5) (b + 6) (by omega) h5
  have s6 := pi_seg_big_eq p6 p7 (b + 6) (b + 7) (by omega) h6
  have s7 := pi_seg_big_eq' p7 hi (b + 7) (b + 8) (by omega) h7
  have n01 := pi_node s0 s1
  have n23 : PiOk (fun x => cond (Nat.blt x p3) (b + 3) (b + 4)) p2 p4 (b + 2) (b + 4) := by
    intro hp2
    obtain ⟨f2, hp3⟩ := s2 hp2
    obtain ⟨f3, hp4⟩ := s3 hp3
    refine ⟨fun x hx1 hx2 => ?_, hp4⟩
    dsimp only
    by_cases h : x < p3
    · rw [blt_true h]; exact f2 x hx1 h
    · rw [blt_false (by omega)]; exact f3 x (by omega) hx2
  have n45 : PiOk (fun x => cond (Nat.blt x p5) (b + 5) (b + 6)) p4 p6 (b + 4) (b + 6) := by
    intro hp4
    obtain ⟨f4, hp5⟩ := s4 hp4
    obtain ⟨f5, hp6⟩ := s5 hp5
    refine ⟨fun x hx1 hx2 => ?_, hp6⟩
    dsimp only
    by_cases h : x < p5
    · rw [blt_true h]; exact f4 x hx1 h
    · rw [blt_false (by omega)]; exact f5 x (by omega) hx2
  have n67 : PiOk (fun x => cond (Nat.blt x p7) (b + 7) (b + 8)) p6 hi (b + 6) (b + 8) := by
    intro hp6
    obtain ⟨f6, hp7⟩ := s6 hp6
    obtain ⟨f7, hhi⟩ := s7 hp7
    refine ⟨fun x hx1 hx2 => ?_, hhi⟩
    dsimp only
    by_cases h : x < p7
    · rw [blt_true h]; exact f6 x hx1 h
    · have h7' := f7 x (by omega) hx2
      dsimp only at h7'
      rw [blt_false (by omega)] at h7' ⊢
      exact h7'
  exact pi_node (pi_node n01 n23) (pi_node n45 n67)

private def eval4 (x b p0 p1 p2 p3 : ℕ) : ℕ :=
  cond (Nat.blt x p2)
    (cond (Nat.blt x p1) (cond (Nat.blt x p0) b (b + 1)) (b + 2))
    (cond (Nat.blt x p3) (b + 3) (b + 4))

private lemma eval4_ok (b p0 p1 p2 p3 hi : ℕ)
    (hok : (chkSegBig p0 p1 && chkSegBig p1 p2 && chkSegBig p2 p3 && chkSegBig p3 hi) = true) :
    PiOk (fun x => eval4 x b p0 p1 p2 p3) p0 hi b (b + 4) := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
  have n01 := pi_node (pi_seg_big_eq' p0 p1 b (b + 1) rfl h0)
                      (pi_seg_big_eq p1 p2 (b + 1) (b + 2) (by omega) h1)
  have n23 : PiOk (fun x => cond (Nat.blt x p3) (b + 3) (b + 4)) p2 hi (b + 2) (b + 4) := by
    intro hp2
    obtain ⟨f2, hp3⟩ := pi_seg_big_eq p2 p3 (b + 2) (b + 3) (by omega) h2 hp2
    obtain ⟨f3, hhi⟩ := pi_seg_big_eq' p3 hi (b + 3) (b + 4) (by omega) h3 hp3
    refine ⟨fun x hx1 hx2 => ?_, hhi⟩
    dsimp only
    by_cases h : x < p3
    · rw [blt_true h]; exact f2 x hx1 h
    · have h3' := f3 x (by omega) hx2
      dsimp only at h3'
      rw [blt_false (by omega)] at h3' ⊢
      exact h3'
  exact pi_node n01 n23

private def piF_7 (x : ℕ) : ℕ := cond (Nat.blt x 433) (cond (Nat.blt x 383) (eval8 x 67 337 347 349 353 359 367 373 379) (eval8 x 75 383 389 397 401 409 419 421 431)) (cond (Nat.blt x 479) (eval8 x 83 433 439 443 449 457 461 463 467) (eval8 x 91 479 487 491 499 503 509 521 523))
private def piF_8 (x : ℕ) : ℕ := cond (Nat.blt x 337) (cond (Nat.blt x 239) (eval8 x 43 193 197 199 211 223 227 229 233) (cond (Nat.blt x 281) (eval8 x 51 239 241 251 257 263 269 271 277) (eval8 x 59 281 283 293 307 311 313 317 331))) (piF_7 x)
private def piF_13 (x : ℕ) : ℕ := cond (Nat.blt x 641) (cond (Nat.blt x 593) (eval8 x 99 541 547 557 563 569 571 577 587) (eval8 x 107 593 599 601 607 613 617 619 631)) (cond (Nat.blt x 683) (eval8 x 115 641 643 647 653 659 661 673 677) (eval8 x 123 683 691 701 709 719 727 733 739))
private def piF_18 (x : ℕ) : ℕ := cond (Nat.blt x 857) (cond (Nat.blt x 809) (eval8 x 131 743 751 757 761 769 773 787 797) (eval8 x 139 809 811 821 823 827 829 839 853)) (cond (Nat.blt x 911) (eval8 x 147 857 859 863 877 881 883 887 907) (eval8 x 155 911 919 929 937 941 947 953 967))
private def piF_19 (x : ℕ) : ℕ := cond (Nat.blt x 743) (piF_13 x) (piF_18 x)
private def piF_20 (x : ℕ) : ℕ := cond (Nat.blt x 541) (piF_8 x) (piF_19 x)
private def piF_28 (x : ℕ) : ℕ := cond (Nat.blt x 1249) (cond (Nat.blt x 1193) (eval8 x 187 1123 1129 1151 1153 1163 1171 1181 1187) (eval8 x 195 1193 1201 1213 1217 1223 1229 1231 1237)) (cond (Nat.blt x 1301) (eval8 x 203 1249 1259 1277 1279 1283 1289 1291 1297) (eval8 x 211 1301 1303 1307 1319 1321 1327 1361 1367))
private def piF_29 (x : ℕ) : ℕ := cond (Nat.blt x 1123) (cond (Nat.blt x 1021) (eval8 x 163 971 977 983 991 997 1009 1013 1019) (cond (Nat.blt x 1069) (eval8 x 171 1021 1031 1033 1039 1049 1051 1061 1063) (eval8 x 179 1069 1087 1091 1093 1097 1103 1109 1117))) (piF_28 x)
private def piF_34 (x : ℕ) : ℕ := cond (Nat.blt x 1487) (cond (Nat.blt x 1439) (eval8 x 219 1373 1381 1399 1409 1423 1427 1429 1433) (eval8 x 227 1439 1447 1451 1453 1459 1471 1481 1483)) (cond (Nat.blt x 1549) (eval8 x 235 1487 1489 1493 1499 1511 1523 1531 1543) (eval8 x 243 1549 1553 1559 1567 1571 1579 1583 1597))
private def piF_39 (x : ℕ) : ℕ := cond (Nat.blt x 1721) (cond (Nat.blt x 1657) (eval8 x 251 1601 1607 1609 1613 1619 1621 1627 1637) (eval8 x 259 1657 1663 1667 1669 1693 1697 1699 1709)) (cond (Nat.blt x 1783) (eval8 x 267 1721 1723 1733 1741 1747 1753 1759 1777) (eval8 x 275 1783 1787 1789 1801 1811 1823 1831 1847))
private def piF_40 (x : ℕ) : ℕ := cond (Nat.blt x 1601) (piF_34 x) (piF_39 x)
private def piF_41 (x : ℕ) : ℕ := cond (Nat.blt x 1373) (piF_29 x) (piF_40 x)
private def piF_42 (x : ℕ) : ℕ := cond (Nat.blt x 971) (piF_20 x) (piF_41 x)
private def piF_50 (x : ℕ) : ℕ := cond (Nat.blt x 2143) (cond (Nat.blt x 2089) (eval8 x 307 2029 2039 2053 2063 2069 2081 2083 2087) (eval8 x 315 2089 2099 2111 2113 2129 2131 2137 2141)) (cond (Nat.blt x 2237) (eval8 x 323 2143 2153 2161 2179 2203 2207 2213 2221) (eval8 x 331 2237 2239 2243 2251 2267 2269 2273 2281))
private def piF_51 (x : ℕ) : ℕ := cond (Nat.blt x 2029) (cond (Nat.blt x 1907) (eval8 x 283 1861 1867 1871 1873 1877 1879 1889 1901) (cond (Nat.blt x 1987) (eval8 x 291 1907 1913 1931 1933 1949 1951 1973 1979) (eval8 x 299 1987 1993 1997 1999 2003 2011 2017 2027))) (piF_50 x)
private def piF_56 (x : ℕ) : ℕ := cond (Nat.blt x 2393) (cond (Nat.blt x 2347) (eval8 x 339 2287 2293 2297 2309 2311 2333 2339 2341) (eval8 x 347 2347 2351 2357 2371 2377 2381 2383 2389)) (cond (Nat.blt x 2459) (eval8 x 355 2393 2399 2411 2417 2423 2437 2441 2447) (eval8 x 363 2459 2467 2473 2477 2503 2521 2531 2539))
private def piF_61 (x : ℕ) : ℕ := cond (Nat.blt x 2677) (cond (Nat.blt x 2617) (eval8 x 371 2543 2549 2551 2557 2579 2591 2593 2609) (eval8 x 379 2617 2621 2633 2647 2657 2659 2663 2671)) (cond (Nat.blt x 2713) (eval8 x 387 2677 2683 2687 2689 2693 2699 2707 2711) (eval8 x 395 2713 2719 2729 2731 2741 2749 2753 2767))
private def piF_62 (x : ℕ) : ℕ := cond (Nat.blt x 2543) (piF_56 x) (piF_61 x)
private def piF_63 (x : ℕ) : ℕ := cond (Nat.blt x 2287) (piF_51 x) (piF_62 x)
private def piF_71 (x : ℕ) : ℕ := cond (Nat.blt x 3119) (cond (Nat.blt x 3041) (eval8 x 427 2969 2971 2999 3001 3011 3019 3023 3037) (eval8 x 435 3041 3049 3061 3067 3079 3083 3089 3109)) (cond (Nat.blt x 3191) (eval8 x 443 3119 3121 3137 3163 3167 3169 3181 3187) (eval8 x 451 3191 3203 3209 3217 3221 3229 3251 3253))
private def piF_72 (x : ℕ) : ℕ := cond (Nat.blt x 2969) (cond (Nat.blt x 2837) (eval8 x 403 2777 2789 2791 2797 2801 2803 2819 2833) (cond (Nat.blt x 2903) (eval8 x 411 2837 2843 2851 2857 2861 2879 2887 2897) (eval8 x 419 2903 2909 2917 2927 2939 2953 2957 2963))) (piF_71 x)
private def piF_77 (x : ℕ) : ℕ := cond (Nat.blt x 3373) (cond (Nat.blt x 3323) (eval8 x 459 3257 3259 3271 3299 3301 3307 3313 3319) (eval8 x 467 3323 3329 3331 3343 3347 3359 3361 3371)) (cond (Nat.blt x 3461) (eval8 x 475 3373 3389 3391 3407 3413 3433 3449 3457) (eval8 x 483 3461 3463 3467 3469 3491 3499 3511 3517))
private def piF_82 (x : ℕ) : ℕ := cond (Nat.blt x 3631) (cond (Nat.blt x 3571) (eval8 x 491 3527 3529 3533 3539 3541 3547 3557 3559) (eval8 x 499 3571 3581 3583 3593 3607 3613 3617 3623)) (cond (Nat.blt x 3697) (eval8 x 507 3631 3637 3643 3659 3671 3673 3677 3691) (eval8 x 515 3697 3701 3709 3719 3727 3733 3739 3761))
private def piF_83 (x : ℕ) : ℕ := cond (Nat.blt x 3527) (piF_77 x) (piF_82 x)
private def piF_84 (x : ℕ) : ℕ := cond (Nat.blt x 3257) (piF_72 x) (piF_83 x)
private def piF_85 (x : ℕ) : ℕ := cond (Nat.blt x 2777) (piF_63 x) (piF_84 x)
private def piF_86 (x : ℕ) : ℕ := cond (Nat.blt x 1861) (piF_42 x) (piF_85 x)
private def piF_94 (x : ℕ) : ℕ := cond (Nat.blt x 4093) (cond (Nat.blt x 4021) (eval8 x 547 3947 3967 3989 4001 4003 4007 4013 4019) (eval8 x 555 4021 4027 4049 4051 4057 4073 4079 4091)) (cond (Nat.blt x 4157) (eval8 x 563 4093 4099 4111 4127 4129 4133 4139 4153) (eval8 x 571 4157 4159 4177 4201 4211 4217 4219 4229))
private def piF_95 (x : ℕ) : ℕ := cond (Nat.blt x 3947) (cond (Nat.blt x 3833) (eval8 x 523 3767 3769 3779 3793 3797 3803 3821 3823) (cond (Nat.blt x 3907) (eval8 x 531 3833 3847 3851 3853 3863 3877 3881 3889) (eval8 x 539 3907 3911 3917 3919 3923 3929 3931 3943))) (piF_94 x)
private def piF_100 (x : ℕ) : ℕ := cond (Nat.blt x 4363) (cond (Nat.blt x 4283) (eval8 x 579 4231 4241 4243 4253 4259 4261 4271 4273) (eval8 x 587 4283 4289 4297 4327 4337 4339 4349 4357)) (cond (Nat.blt x 4447) (eval8 x 595 4363 4373 4391 4397 4409 4421 4423 4441) (eval8 x 603 4447 4451 4457 4463 4481 4483 4493 4507))
private def piF_105 (x : ℕ) : ℕ := cond (Nat.blt x 4649) (cond (Nat.blt x 4583) (eval8 x 611 4513 4517 4519 4523 4547 4549 4561 4567) (eval8 x 619 4583 4591 4597 4603 4621 4637 4639 4643)) (cond (Nat.blt x 4721) (eval8 x 627 4649 4651 4657 4663 4673 4679 4691 4703) (eval8 x 635 4721 4723 4729 4733 4751 4759 4783 4787))
private def piF_106 (x : ℕ) : ℕ := cond (Nat.blt x 4513) (piF_100 x) (piF_105 x)
private def piF_107 (x : ℕ) : ℕ := cond (Nat.blt x 4231) (piF_95 x) (piF_106 x)
private def piF_115 (x : ℕ) : ℕ := cond (Nat.blt x 5113) (cond (Nat.blt x 5051) (eval8 x 667 4993 4999 5003 5009 5011 5021 5023 5039) (eval8 x 675 5051 5059 5077 5081 5087 5099 5101 5107)) (cond (Nat.blt x 5197) (eval8 x 683 5113 5119 5147 5153 5167 5171 5179 5189) (eval8 x 691 5197 5209 5227 5231 5233 5237 5261 5273))
private def piF_116 (x : ℕ) : ℕ := cond (Nat.blt x 4993) (cond (Nat.blt x 4871) (eval8 x 643 4789 4793 4799 4801 4813 4817 4831 4861) (cond (Nat.blt x 4937) (eval8 x 651 4871 4877 4889 4903 4909 4919 4931 4933) (eval8 x 659 4937 4943 4951 4957 4967 4969 4973 4987))) (piF_115 x)
private def piF_121 (x : ℕ) : ℕ := cond (Nat.blt x 5419) (cond (Nat.blt x 5351) (eval8 x 699 5279 5281 5297 5303 5309 5323 5333 5347) (eval8 x 707 5351 5381 5387 5393 5399 5407 5413 5417)) (cond (Nat.blt x 5479) (eval8 x 715 5419 5431 5437 5441 5443 5449 5471 5477) (eval8 x 723 5479 5483 5501 5503 5507 5519 5521 5527))
private def piF_126 (x : ℕ) : ℕ := cond (Nat.blt x 5683) (cond (Nat.blt x 5639) (eval8 x 731 5531 5557 5563 5569 5573 5581 5591 5623) (eval8 x 739 5639 5641 5647 5651 5653 5657 5659 5669)) (cond (Nat.blt x 5743) (eval8 x 747 5683 5689 5693 5701 5711 5717 5737 5741) (eval8 x 755 5743 5749 5779 5783 5791 5801 5807 5813))
private def piF_127 (x : ℕ) : ℕ := cond (Nat.blt x 5531) (piF_121 x) (piF_126 x)
private def piF_128 (x : ℕ) : ℕ := cond (Nat.blt x 5279) (piF_116 x) (piF_127 x)
private def piF_129 (x : ℕ) : ℕ := cond (Nat.blt x 4789) (piF_107 x) (piF_128 x)
private def piF_137 (x : ℕ) : ℕ := cond (Nat.blt x 6173) (cond (Nat.blt x 6101) (eval8 x 787 6043 6047 6053 6067 6073 6079 6089 6091) (eval8 x 795 6101 6113 6121 6131 6133 6143 6151 6163)) (cond (Nat.blt x 6247) (eval8 x 803 6173 6197 6199 6203 6211 6217 6221 6229) (eval8 x 811 6247 6257 6263 6269 6271 6277 6287 6299))
private def piF_138 (x : ℕ) : ℕ := cond (Nat.blt x 6043) (cond (Nat.blt x 5867) (eval8 x 763 5821 5827 5839 5843 5849 5851 5857 5861) (cond (Nat.blt x 5939) (eval8 x 771 5867 5869 5879 5881 5897 5903 5923 5927) (eval8 x 779 5939 5953 5981 5987 6007 6011 6029 6037))) (piF_137 x)
private def piF_143 (x : ℕ) : ℕ := cond (Nat.blt x 6427) (cond (Nat.blt x 6359) (eval8 x 819 6301 6311 6317 6323 6329 6337 6343 6353) (eval8 x 827 6359 6361 6367 6373 6379 6389 6397 6421)) (cond (Nat.blt x 6529) (eval8 x 835 6427 6449 6451 6469 6473 6481 6491 6521) (eval8 x 843 6529 6547 6551 6553 6563 6569 6571 6577))
private def piF_148 (x : ℕ) : ℕ := cond (Nat.blt x 6733) (cond (Nat.blt x 6673) (eval8 x 851 6581 6599 6607 6619 6637 6653 6659 6661) (eval8 x 859 6673 6679 6689 6691 6701 6703 6709 6719)) (cond (Nat.blt x 6803) (eval8 x 867 6733 6737 6761 6763 6779 6781 6791 6793) (eval8 x 875 6803 6823 6827 6829 6833 6841 6857 6863))
private def piF_149 (x : ℕ) : ℕ := cond (Nat.blt x 6581) (piF_143 x) (piF_148 x)
private def piF_150 (x : ℕ) : ℕ := cond (Nat.blt x 6301) (piF_138 x) (piF_149 x)
private def piF_155 (x : ℕ) : ℕ := cond (Nat.blt x 6997) (cond (Nat.blt x 6949) (eval8 x 883 6869 6871 6883 6899 6907 6911 6917 6947) (eval8 x 891 6949 6959 6961 6967 6971 6977 6983 6991)) (cond (Nat.blt x 7069) (eval8 x 899 6997 7001 7013 7019 7027 7039 7043 7057) (eval8 x 907 7069 7079 7103 7109 7121 7127 7129 7151))
private def piF_160 (x : ℕ) : ℕ := cond (Nat.blt x 7309) (cond (Nat.blt x 7229) (eval8 x 915 7159 7177 7187 7193 7207 7211 7213 7219) (eval8 x 923 7229 7237 7243 7247 7253 7283 7297 7307)) (cond (Nat.blt x 7411) (eval8 x 931 7309 7321 7331 7333 7349 7351 7369 7393) (eval8 x 939 7411 7417 7433 7451 7457 7459 7477 7481))
private def piF_161 (x : ℕ) : ℕ := cond (Nat.blt x 7159) (piF_155 x) (piF_160 x)
private def piF_166 (x : ℕ) : ℕ := cond (Nat.blt x 7589) (cond (Nat.blt x 7541) (eval8 x 947 7487 7489 7499 7507 7517 7523 7529 7537) (eval8 x 955 7541 7547 7549 7559 7561 7573 7577 7583)) (cond (Nat.blt x 7669) (eval8 x 963 7589 7591 7603 7607 7621 7639 7643 7649) (eval8 x 971 7669 7673 7681 7687 7691 7699 7703 7717))
private def piF_171 (x : ℕ) : ℕ := cond (Nat.blt x 7879) (cond (Nat.blt x 7817) (eval8 x 979 7723 7727 7741 7753 7757 7759 7789 7793) (eval8 x 987 7817 7823 7829 7841 7853 7867 7873 7877)) (cond (Nat.blt x 7949) (eval8 x 995 7879 7883 7901 7907 7919 7927 7933 7937) (eval8 x 1003 7949 7951 7963 7993 8009 8011 8017 8039))
private def piF_172 (x : ℕ) : ℕ := cond (Nat.blt x 7723) (piF_166 x) (piF_171 x)
private def piF_173 (x : ℕ) : ℕ := cond (Nat.blt x 7487) (piF_161 x) (piF_172 x)
private def piF_174 (x : ℕ) : ℕ := cond (Nat.blt x 6869) (piF_150 x) (piF_173 x)
private def piF_175 (x : ℕ) : ℕ := cond (Nat.blt x 5821) (piF_129 x) (piF_174 x)
private def piF_176 (x : ℕ) : ℕ := cond (Nat.blt x 3767) (piF_86 x) (piF_175 x)
private def piF_184 (x : ℕ) : ℕ := cond (Nat.blt x 8419) (cond (Nat.blt x 8317) (eval8 x 1035 8263 8269 8273 8287 8291 8293 8297 8311) (eval8 x 1043 8317 8329 8353 8363 8369 8377 8387 8389)) (cond (Nat.blt x 8501) (eval8 x 1051 8419 8423 8429 8431 8443 8447 8461 8467) (eval8 x 1059 8501 8513 8521 8527 8537 8539 8543 8563))
private def piF_185 (x : ℕ) : ℕ := cond (Nat.blt x 8263) (cond (Nat.blt x 8111) (eval8 x 1011 8053 8059 8069 8081 8087 8089 8093 8101) (cond (Nat.blt x 8191) (eval8 x 1019 8111 8117 8123 8147 8161 8167 8171 8179) (eval8 x 1027 8191 8209 8219 8221 8231 8233 8237 8243))) (piF_184 x)
private def piF_190 (x : ℕ) : ℕ := cond (Nat.blt x 8699) (cond (Nat.blt x 8641) (eval8 x 1067 8573 8581 8597 8599 8609 8623 8627 8629) (eval8 x 1075 8641 8647 8663 8669 8677 8681 8689 8693)) (cond (Nat.blt x 8753) (eval8 x 1083 8699 8707 8713 8719 8731 8737 8741 8747) (eval8 x 1091 8753 8761 8779 8783 8803 8807 8819 8821))
private def piF_195 (x : ℕ) : ℕ := cond (Nat.blt x 8971) (cond (Nat.blt x 8893) (eval8 x 1099 8831 8837 8839 8849 8861 8863 8867 8887) (eval8 x 1107 8893 8923 8929 8933 8941 8951 8963 8969)) (cond (Nat.blt x 9043) (eval8 x 1115 8971 8999 9001 9007 9011 9013 9029 9041) (eval8 x 1123 9043 9049 9059 9067 9091 9103 9109 9127))
private def piF_196 (x : ℕ) : ℕ := cond (Nat.blt x 8831) (piF_190 x) (piF_195 x)
private def piF_197 (x : ℕ) : ℕ := cond (Nat.blt x 8573) (piF_185 x) (piF_196 x)
private def piF_205 (x : ℕ) : ℕ := cond (Nat.blt x 9463) (cond (Nat.blt x 9413) (eval8 x 1155 9341 9343 9349 9371 9377 9391 9397 9403) (eval8 x 1163 9413 9419 9421 9431 9433 9437 9439 9461)) (cond (Nat.blt x 9533) (eval8 x 1171 9463 9467 9473 9479 9491 9497 9511 9521) (eval8 x 1179 9533 9539 9547 9551 9587 9601 9613 9619))
private def piF_206 (x : ℕ) : ℕ := cond (Nat.blt x 9341) (cond (Nat.blt x 9199) (eval8 x 1131 9133 9137 9151 9157 9161 9173 9181 9187) (cond (Nat.blt x 9277) (eval8 x 1139 9199 9203 9209 9221 9227 9239 9241 9257) (eval8 x 1147 9277 9281 9283 9293 9311 9319 9323 9337))) (piF_205 x)
private def piF_211 (x : ℕ) : ℕ := cond (Nat.blt x 9767) (cond (Nat.blt x 9689) (eval8 x 1187 9623 9629 9631 9643 9649 9661 9677 9679) (eval8 x 1195 9689 9697 9719 9721 9733 9739 9743 9749)) (cond (Nat.blt x 9829) (eval8 x 1203 9767 9769 9781 9787 9791 9803 9811 9817) (eval8 x 1211 9829 9833 9839 9851 9857 9859 9871 9883))
private def piF_216 (x : ℕ) : ℕ := cond (Nat.blt x 10069) (cond (Nat.blt x 9967) (eval8 x 1219 9887 9901 9907 9923 9929 9931 9941 9949) (eval8 x 1227 9967 9973 10007 10009 10037 10039 10061 10067)) (cond (Nat.blt x 10139) (eval8 x 1235 10069 10079 10091 10093 10099 10103 10111 10133) (eval8 x 1243 10139 10141 10151 10159 10163 10169 10177 10181))
private def piF_217 (x : ℕ) : ℕ := cond (Nat.blt x 9887) (piF_211 x) (piF_216 x)
private def piF_218 (x : ℕ) : ℕ := cond (Nat.blt x 9623) (piF_206 x) (piF_217 x)
private def piF_219 (x : ℕ) : ℕ := cond (Nat.blt x 9133) (piF_197 x) (piF_218 x)
private def piF_227 (x : ℕ) : ℕ := cond (Nat.blt x 10597) (cond (Nat.blt x 10499) (eval8 x 1275 10429 10433 10453 10457 10459 10463 10477 10487) (eval8 x 1283 10499 10501 10513 10529 10531 10559 10567 10589)) (cond (Nat.blt x 10657) (eval8 x 1291 10597 10601 10607 10613 10627 10631 10639 10651) (eval8 x 1299 10657 10663 10667 10687 10691 10709 10711 10723))
private def piF_228 (x : ℕ) : ℕ := cond (Nat.blt x 10429) (cond (Nat.blt x 10271) (eval8 x 1251 10193 10211 10223 10243 10247 10253 10259 10267) (cond (Nat.blt x 10333) (eval8 x 1259 10271 10273 10289 10301 10303 10313 10321 10331) (eval8 x 1267 10333 10337 10343 10357 10369 10391 10399 10427))) (piF_227 x)
private def piF_233 (x : ℕ) : ℕ := cond (Nat.blt x 10889) (cond (Nat.blt x 10831) (eval8 x 1307 10729 10733 10739 10753 10771 10781 10789 10799) (eval8 x 1315 10831 10837 10847 10853 10859 10861 10867 10883)) (cond (Nat.blt x 10973) (eval8 x 1323 10889 10891 10903 10909 10937 10939 10949 10957) (eval8 x 1331 10973 10979 10987 10993 11003 11027 11047 11057))
private def piF_238 (x : ℕ) : ℕ := cond (Nat.blt x 11197) (cond (Nat.blt x 11119) (eval8 x 1339 11059 11069 11071 11083 11087 11093 11113 11117) (eval8 x 1347 11119 11131 11149 11159 11161 11171 11173 11177)) (cond (Nat.blt x 11279) (eval8 x 1355 11197 11213 11239 11243 11251 11257 11261 11273) (eval8 x 1363 11279 11287 11299 11311 11317 11321 11329 11351))
private def piF_239 (x : ℕ) : ℕ := cond (Nat.blt x 11059) (piF_233 x) (piF_238 x)
private def piF_240 (x : ℕ) : ℕ := cond (Nat.blt x 10729) (piF_228 x) (piF_239 x)
private def piF_248 (x : ℕ) : ℕ := cond (Nat.blt x 11783) (cond (Nat.blt x 11699) (eval8 x 1395 11597 11617 11621 11633 11657 11677 11681 11689) (eval8 x 1403 11699 11701 11717 11719 11731 11743 11777 11779)) (cond (Nat.blt x 11833) (eval8 x 1411 11783 11789 11801 11807 11813 11821 11827 11831) (eval8 x 1419 11833 11839 11863 11867 11887 11897 11903 11909))
private def piF_249 (x : ℕ) : ℕ := cond (Nat.blt x 11597) (cond (Nat.blt x 11443) (eval8 x 1371 11353 11369 11383 11393 11399 11411 11423 11437) (cond (Nat.blt x 11503) (eval8 x 1379 11443 11447 11467 11471 11483 11489 11491 11497) (eval8 x 1387 11503 11519 11527 11549 11551 11579 11587 11593))) (piF_248 x)
private def piF_254 (x : ℕ) : ℕ := cond (Nat.blt x 12049) (cond (Nat.blt x 11971) (eval8 x 1427 11923 11927 11933 11939 11941 11953 11959 11969) (eval8 x 1435 11971 11981 11987 12007 12011 12037 12041 12043)) (cond (Nat.blt x 12119) (eval8 x 1443 12049 12071 12073 12097 12101 12107 12109 12113) (eval8 x 1451 12119 12143 12149 12157 12161 12163 12197 12203))
private def piF_259 (x : ℕ) : ℕ := cond (Nat.blt x 12373) (cond (Nat.blt x 12277) (eval8 x 1459 12211 12227 12239 12241 12251 12253 12263 12269) (eval8 x 1467 12277 12281 12289 12301 12323 12329 12343 12347)) (cond (Nat.blt x 12433) (eval8 x 1475 12373 12377 12379 12391 12401 12409 12413 12421) (eval8 x 1483 12433 12437 12451 12457 12473 12479 12487 12491))
private def piF_260 (x : ℕ) : ℕ := cond (Nat.blt x 12211) (piF_254 x) (piF_259 x)
private def piF_261 (x : ℕ) : ℕ := cond (Nat.blt x 11923) (piF_249 x) (piF_260 x)
private def piF_262 (x : ℕ) : ℕ := cond (Nat.blt x 11353) (piF_240 x) (piF_261 x)
private def piF_263 (x : ℕ) : ℕ := cond (Nat.blt x 10193) (piF_219 x) (piF_262 x)
private def piF_271 (x : ℕ) : ℕ := cond (Nat.blt x 12853) (cond (Nat.blt x 12781) (eval8 x 1515 12697 12703 12713 12721 12739 12743 12757 12763) (eval8 x 1523 12781 12791 12799 12809 12821 12823 12829 12841)) (cond (Nat.blt x 12923) (eval8 x 1531 12853 12889 12893 12899 12907 12911 12917 12919) (eval8 x 1539 12923 12941 12953 12959 12967 12973 12979 12983))
private def piF_272 (x : ℕ) : ℕ := cond (Nat.blt x 12697) (cond (Nat.blt x 12553) (eval8 x 1491 12497 12503 12511 12517 12527 12539 12541 12547) (cond (Nat.blt x 12619) (eval8 x 1499 12553 12569 12577 12583 12589 12601 12611 12613) (eval8 x 1507 12619 12637 12641 12647 12653 12659 12671 12689))) (piF_271 x)
private def piF_277 (x : ℕ) : ℕ := cond (Nat.blt x 13151) (cond (Nat.blt x 13063) (eval8 x 1547 13001 13003 13007 13009 13033 13037 13043 13049) (eval8 x 1555 13063 13093 13099 13103 13109 13121 13127 13147)) (cond (Nat.blt x 13219) (eval8 x 1563 13151 13159 13163 13171 13177 13183 13187 13217) (eval8 x 1571 13219 13229 13241 13249 13259 13267 13291 13297))
private def piF_282 (x : ℕ) : ℕ := cond (Nat.blt x 13463) (cond (Nat.blt x 13397) (eval8 x 1579 13309 13313 13327 13331 13337 13339 13367 13381) (eval8 x 1587 13397 13399 13411 13417 13421 13441 13451 13457)) (cond (Nat.blt x 13553) (eval8 x 1595 13463 13469 13477 13487 13499 13513 13523 13537) (eval8 x 1603 13553 13567 13577 13591 13597 13613 13619 13627))
private def piF_283 (x : ℕ) : ℕ := cond (Nat.blt x 13309) (piF_277 x) (piF_282 x)
private def piF_284 (x : ℕ) : ℕ := cond (Nat.blt x 13001) (piF_272 x) (piF_283 x)
private def piF_292 (x : ℕ) : ℕ := cond (Nat.blt x 13999) (cond (Nat.blt x 13907) (eval8 x 1635 13841 13859 13873 13877 13879 13883 13901 13903) (eval8 x 1643 13907 13913 13921 13931 13933 13963 13967 13997)) (cond (Nat.blt x 14081) (eval8 x 1651 13999 14009 14011 14029 14033 14051 14057 14071) (eval8 x 1659 14081 14083 14087 14107 14143 14149 14153 14159))
private def piF_293 (x : ℕ) : ℕ := cond (Nat.blt x 13841) (cond (Nat.blt x 13697) (eval8 x 1611 13633 13649 13669 13679 13681 13687 13691 13693) (cond (Nat.blt x 13759) (eval8 x 1619 13697 13709 13711 13721 13723 13729 13751 13757) (eval8 x 1627 13759 13763 13781 13789 13799 13807 13829 13831))) (piF_292 x)
private def piF_298 (x : ℕ) : ℕ := cond (Nat.blt x 14369) (cond (Nat.blt x 14281) (eval8 x 1667 14173 14177 14197 14207 14221 14243 14249 14251) (eval8 x 1675 14281 14293 14303 14321 14323 14327 14341 14347)) (cond (Nat.blt x 14431) (eval8 x 1683 14369 14387 14389 14401 14407 14411 14419 14423) (eval8 x 1691 14431 14437 14447 14449 14461 14479 14489 14503))
private def piF_303 (x : ℕ) : ℕ := cond (Nat.blt x 14653) (cond (Nat.blt x 14563) (eval8 x 1699 14519 14533 14537 14543 14549 14551 14557 14561) (eval8 x 1707 14563 14591 14593 14621 14627 14629 14633 14639)) (cond (Nat.blt x 14731) (eval8 x 1715 14653 14657 14669 14683 14699 14713 14717 14723) (eval8 x 1723 14731 14737 14741 14747 14753 14759 14767 14771))
private def piF_304 (x : ℕ) : ℕ := cond (Nat.blt x 14519) (piF_298 x) (piF_303 x)
private def piF_305 (x : ℕ) : ℕ := cond (Nat.blt x 14173) (piF_293 x) (piF_304 x)
private def piF_306 (x : ℕ) : ℕ := cond (Nat.blt x 13633) (piF_284 x) (piF_305 x)
private def piF_314 (x : ℕ) : ℕ := cond (Nat.blt x 15173) (cond (Nat.blt x 15101) (eval8 x 1755 15017 15031 15053 15061 15073 15077 15083 15091) (eval8 x 1763 15101 15107 15121 15131 15137 15139 15149 15161)) (cond (Nat.blt x 15259) (eval8 x 1771 15173 15187 15193 15199 15217 15227 15233 15241) (eval8 x 1779 15259 15263 15269 15271 15277 15287 15289 15299))
private def piF_315 (x : ℕ) : ℕ := cond (Nat.blt x 15017) (cond (Nat.blt x 14851) (eval8 x 1731 14779 14783 14797 14813 14821 14827 14831 14843) (cond (Nat.blt x 14929) (eval8 x 1739 14851 14867 14869 14879 14887 14891 14897 14923) (eval8 x 1747 14929 14939 14947 14951 14957 14969 14983 15013))) (piF_314 x)
private def piF_320 (x : ℕ) : ℕ := cond (Nat.blt x 15443) (cond (Nat.blt x 15373) (eval8 x 1787 15307 15313 15319 15329 15331 15349 15359 15361) (eval8 x 1795 15373 15377 15383 15391 15401 15413 15427 15439)) (cond (Nat.blt x 15527) (eval8 x 1803 15443 15451 15461 15467 15473 15493 15497 15511) (eval8 x 1811 15527 15541 15551 15559 15569 15581 15583 15601))
private def piF_325 (x : ℕ) : ℕ := cond (Nat.blt x 15739) (cond (Nat.blt x 15667) (eval8 x 1819 15607 15619 15629 15641 15643 15647 15649 15661) (eval8 x 1827 15667 15671 15679 15683 15727 15731 15733 15737)) (cond (Nat.blt x 15803) (eval8 x 1835 15739 15749 15761 15767 15773 15787 15791 15797) (eval8 x 1843 15803 15809 15817 15823 15859 15877 15881 15887))
private def piF_326 (x : ℕ) : ℕ := cond (Nat.blt x 15607) (piF_320 x) (piF_325 x)
private def piF_327 (x : ℕ) : ℕ := cond (Nat.blt x 15307) (piF_315 x) (piF_326 x)
private def piF_332 (x : ℕ) : ℕ := cond (Nat.blt x 16063) (cond (Nat.blt x 15971) (eval8 x 1851 15889 15901 15907 15913 15919 15923 15937 15959) (eval8 x 1859 15971 15973 15991 16001 16007 16033 16057 16061)) (cond (Nat.blt x 16111) (eval8 x 1867 16063 16067 16069 16073 16087 16091 16097 16103) (eval8 x 1875 16111 16127 16139 16141 16183 16187 16189 16193))
private def piF_337 (x : ℕ) : ℕ := cond (Nat.blt x 16381) (cond (Nat.blt x 16301) (eval8 x 1883 16217 16223 16229 16231 16249 16253 16267 16273) (eval8 x 1891 16301 16319 16333 16339 16349 16361 16363 16369)) (cond (Nat.blt x 16453) (eval8 x 1899 16381 16411 16417 16421 16427 16433 16447 16451) (eval8 x 1907 16453 16477 16481 16487 16493 16519 16529 16547))
private def piF_338 (x : ℕ) : ℕ := cond (Nat.blt x 16217) (piF_332 x) (piF_337 x)
private def piF_343 (x : ℕ) : ℕ := cond (Nat.blt x 16699) (cond (Nat.blt x 16633) (eval8 x 1915 16553 16561 16567 16573 16603 16607 16619 16631) (eval8 x 1923 16633 16649 16651 16657 16661 16673 16691 16693)) (cond (Nat.blt x 16811) (eval8 x 1931 16699 16703 16729 16741 16747 16759 16763 16787) (eval8 x 1939 16811 16823 16829 16831 16843 16871 16879 16883))
private def piF_348 (x : ℕ) : ℕ := cond (Nat.blt x 17029) (cond (Nat.blt x 16963) (eval8 x 1947 16889 16901 16903 16921 16927 16931 16937 16943) (eval8 x 1955 16963 16979 16981 16987 16993 17011 17021 17027)) (cond (Nat.blt x 17107) (eval8 x 1963 17029 17033 17041 17047 17053 17077 17093 17099) (eval8 x 1971 17107 17117 17123 17137 17159 17167 17183 17189))
private def piF_349 (x : ℕ) : ℕ := cond (Nat.blt x 16889) (piF_343 x) (piF_348 x)
private def piF_350 (x : ℕ) : ℕ := cond (Nat.blt x 16553) (piF_338 x) (piF_349 x)
private def piF_351 (x : ℕ) : ℕ := cond (Nat.blt x 15889) (piF_327 x) (piF_350 x)
private def piF_352 (x : ℕ) : ℕ := cond (Nat.blt x 14779) (piF_306 x) (piF_351 x)
private def piF_353 (x : ℕ) : ℕ := cond (Nat.blt x 12497) (piF_263 x) (piF_352 x)
private def piF_354 (x : ℕ) : ℕ := cond (Nat.blt x 8053) (piF_176 x) (piF_353 x)
private def piF_362 (x : ℕ) : ℕ := cond (Nat.blt x 17573) (cond (Nat.blt x 17489) (eval8 x 2003 17419 17431 17443 17449 17467 17471 17477 17483) (eval8 x 2011 17489 17491 17497 17509 17519 17539 17551 17569)) (cond (Nat.blt x 17657) (eval8 x 2019 17573 17579 17581 17597 17599 17609 17623 17627) (eval8 x 2027 17657 17659 17669 17681 17683 17707 17713 17729))
private def piF_363 (x : ℕ) : ℕ := cond (Nat.blt x 17419) (cond (Nat.blt x 17293) (eval8 x 1979 17191 17203 17207 17209 17231 17239 17257 17291) (cond (Nat.blt x 17359) (eval8 x 1987 17293 17299 17317 17321 17327 17333 17341 17351) (eval8 x 1995 17359 17377 17383 17387 17389 17393 17401 17417))) (piF_362 x)
private def piF_368 (x : ℕ) : ℕ := cond (Nat.blt x 17909) (cond (Nat.blt x 17827) (eval8 x 2035 17737 17747 17749 17761 17783 17789 17791 17807) (eval8 x 2043 17827 17837 17839 17851 17863 17881 17891 17903)) (cond (Nat.blt x 17971) (eval8 x 2051 17909 17911 17921 17923 17929 17939 17957 17959) (eval8 x 2059 17971 17977 17981 17987 17989 18013 18041 18043))
private def piF_373 (x : ℕ) : ℕ := cond (Nat.blt x 18191) (cond (Nat.blt x 18121) (eval8 x 2067 18047 18049 18059 18061 18077 18089 18097 18119) (eval8 x 2075 18121 18127 18131 18133 18143 18149 18169 18181)) (cond (Nat.blt x 18253) (eval8 x 2083 18191 18199 18211 18217 18223 18229 18233 18251) (eval8 x 2091 18253 18257 18269 18287 18289 18301 18307 18311))
private def piF_374 (x : ℕ) : ℕ := cond (Nat.blt x 18047) (piF_368 x) (piF_373 x)
private def piF_375 (x : ℕ) : ℕ := cond (Nat.blt x 17737) (piF_363 x) (piF_374 x)
private def piF_383 (x : ℕ) : ℕ := cond (Nat.blt x 18749) (cond (Nat.blt x 18671) (eval8 x 2123 18541 18553 18583 18587 18593 18617 18637 18661) (eval8 x 2131 18671 18679 18691 18701 18713 18719 18731 18743)) (cond (Nat.blt x 18859) (eval8 x 2139 18749 18757 18773 18787 18793 18797 18803 18839) (eval8 x 2147 18859 18869 18899 18911 18913 18917 18919 18947))
private def piF_384 (x : ℕ) : ℕ := cond (Nat.blt x 18541) (cond (Nat.blt x 18401) (eval8 x 2099 18313 18329 18341 18353 18367 18371 18379 18397) (cond (Nat.blt x 18461) (eval8 x 2107 18401 18413 18427 18433 18439 18443 18451 18457) (eval8 x 2115 18461 18481 18493 18503 18517 18521 18523 18539))) (piF_383 x)
private def piF_389 (x : ℕ) : ℕ := cond (Nat.blt x 19141) (cond (Nat.blt x 19051) (eval8 x 2155 18959 18973 18979 19001 19009 19013 19031 19037) (eval8 x 2163 19051 19069 19073 19079 19081 19087 19121 19139)) (cond (Nat.blt x 19219) (eval8 x 2171 19141 19157 19163 19181 19183 19207 19211 19213) (eval8 x 2179 19219 19231 19237 19249 19259 19267 19273 19289))
private def piF_394 (x : ℕ) : ℕ := cond (Nat.blt x 19441) (cond (Nat.blt x 19391) (eval8 x 2187 19301 19309 19319 19333 19373 19379 19381 19387) (eval8 x 2195 19391 19403 19417 19421 19423 19427 19429 19433)) (cond (Nat.blt x 19489) (eval8 x 2203 19441 19447 19457 19463 19469 19471 19477 19483) (eval8 x 2211 19489 19501 19507 19531 19541 19543 19553 19559))
private def piF_395 (x : ℕ) : ℕ := cond (Nat.blt x 19301) (piF_389 x) (piF_394 x)
private def piF_396 (x : ℕ) : ℕ := cond (Nat.blt x 18959) (piF_384 x) (piF_395 x)
private def piF_397 (x : ℕ) : ℕ := cond (Nat.blt x 18313) (piF_375 x) (piF_396 x)
private def piF_405 (x : ℕ) : ℕ := cond (Nat.blt x 19991) (cond (Nat.blt x 19919) (eval8 x 2243 19841 19843 19853 19861 19867 19889 19891 19913) (eval8 x 2251 19919 19927 19937 19949 19961 19963 19973 19979)) (cond (Nat.blt x 20051) (eval8 x 2259 19991 19993 19997 20011 20021 20023 20029 20047) (eval8 x 2267 20051 20063 20071 20089 20101 20107 20113 20117))
private def piF_406 (x : ℕ) : ℕ := cond (Nat.blt x 19841) (cond (Nat.blt x 19687) (eval8 x 2219 19571 19577 19583 19597 19603 19609 19661 19681) (cond (Nat.blt x 19753) (eval8 x 2227 19687 19697 19699 19709 19717 19727 19739 19751) (eval8 x 2235 19753 19759 19763 19777 19793 19801 19813 19819))) (piF_405 x)
private def piF_411 (x : ℕ) : ℕ := cond (Nat.blt x 20287) (cond (Nat.blt x 20183) (eval8 x 2275 20123 20129 20143 20147 20149 20161 20173 20177) (eval8 x 2283 20183 20201 20219 20231 20233 20249 20261 20269)) (cond (Nat.blt x 20357) (eval8 x 2291 20287 20297 20323 20327 20333 20341 20347 20353) (eval8 x 2299 20357 20359 20369 20389 20393 20399 20407 20411))
private def piF_416 (x : ℕ) : ℕ := cond (Nat.blt x 20611) (cond (Nat.blt x 20521) (eval8 x 2307 20431 20441 20443 20477 20479 20483 20507 20509) (eval8 x 2315 20521 20533 20543 20549 20551 20563 20593 20599)) (cond (Nat.blt x 20717) (eval8 x 2323 20611 20627 20639 20641 20663 20681 20693 20707) (eval8 x 2331 20717 20719 20731 20743 20747 20749 20753 20759))
private def piF_417 (x : ℕ) : ℕ := cond (Nat.blt x 20431) (piF_411 x) (piF_416 x)
private def piF_418 (x : ℕ) : ℕ := cond (Nat.blt x 20123) (piF_406 x) (piF_417 x)
private def piF_426 (x : ℕ) : ℕ := cond (Nat.blt x 21169) (cond (Nat.blt x 21101) (eval8 x 2363 21017 21019 21023 21031 21059 21061 21067 21089) (eval8 x 2371 21101 21107 21121 21139 21143 21149 21157 21163)) (cond (Nat.blt x 21247) (eval8 x 2379 21169 21179 21187 21191 21193 21211 21221 21227) (eval8 x 2387 21247 21269 21277 21283 21313 21317 21319 21323))
private def piF_427 (x : ℕ) : ℕ := cond (Nat.blt x 21017) (cond (Nat.blt x 20879) (eval8 x 2339 20771 20773 20789 20807 20809 20849 20857 20873) (cond (Nat.blt x 20947) (eval8 x 2347 20879 20887 20897 20899 20903 20921 20929 20939) (eval8 x 2355 20947 20959 20963 20981 20983 21001 21011 21013))) (piF_426 x)
private def piF_432 (x : ℕ) : ℕ := cond (Nat.blt x 21499) (cond (Nat.blt x 21407) (eval8 x 2395 21341 21347 21377 21379 21383 21391 21397 21401) (eval8 x 2403 21407 21419 21433 21467 21481 21487 21491 21493)) (cond (Nat.blt x 21563) (eval8 x 2411 21499 21503 21517 21521 21523 21529 21557 21559) (eval8 x 2419 21563 21569 21577 21587 21589 21599 21601 21611))
private def piF_437 (x : ℕ) : ℕ := cond (Nat.blt x 21787) (cond (Nat.blt x 21713) (eval8 x 2427 21613 21617 21647 21649 21661 21673 21683 21701) (eval8 x 2435 21713 21727 21737 21739 21751 21757 21767 21773)) (cond (Nat.blt x 21859) (eval8 x 2443 21787 21799 21803 21817 21821 21839 21841 21851) (eval8 x 2451 21859 21863 21871 21881 21893 21911 21929 21937))
private def piF_438 (x : ℕ) : ℕ := cond (Nat.blt x 21613) (piF_432 x) (piF_437 x)
private def piF_439 (x : ℕ) : ℕ := cond (Nat.blt x 21341) (piF_427 x) (piF_438 x)
private def piF_440 (x : ℕ) : ℕ := cond (Nat.blt x 20771) (piF_418 x) (piF_439 x)
private def piF_441 (x : ℕ) : ℕ := cond (Nat.blt x 19571) (piF_397 x) (piF_440 x)
private def piF_449 (x : ℕ) : ℕ := cond (Nat.blt x 22307) (cond (Nat.blt x 22259) (eval8 x 2483 22153 22157 22159 22171 22189 22193 22229 22247) (eval8 x 2491 22259 22271 22273 22277 22279 22283 22291 22303)) (cond (Nat.blt x 22409) (eval8 x 2499 22307 22343 22349 22367 22369 22381 22391 22397) (eval8 x 2507 22409 22433 22441 22447 22453 22469 22481 22483))
private def piF_450 (x : ℕ) : ℕ := cond (Nat.blt x 22153) (cond (Nat.blt x 22031) (eval8 x 2459 21943 21961 21977 21991 21997 22003 22013 22027) (cond (Nat.blt x 22091) (eval8 x 2467 22031 22037 22039 22051 22063 22067 22073 22079) (eval8 x 2475 22091 22093 22109 22111 22123 22129 22133 22147))) (piF_449 x)
private def piF_455 (x : ℕ) : ℕ := cond (Nat.blt x 22669) (cond (Nat.blt x 22573) (eval8 x 2515 22501 22511 22531 22541 22543 22549 22567 22571) (eval8 x 2523 22573 22613 22619 22621 22637 22639 22643 22651)) (cond (Nat.blt x 22727) (eval8 x 2531 22669 22679 22691 22697 22699 22709 22717 22721) (eval8 x 2539 22727 22739 22741 22751 22769 22777 22783 22787))
private def piF_460 (x : ℕ) : ℕ := cond (Nat.blt x 22993) (cond (Nat.blt x 22901) (eval8 x 2547 22807 22811 22817 22853 22859 22861 22871 22877) (eval8 x 2555 22901 22907 22921 22937 22943 22961 22963 22973)) (cond (Nat.blt x 23041) (eval8 x 2563 22993 23003 23011 23017 23021 23027 23029 23039) (eval8 x 2571 23041 23053 23057 23059 23063 23071 23081 23087))
private def piF_461 (x : ℕ) : ℕ := cond (Nat.blt x 22807) (piF_455 x) (piF_460 x)
private def piF_462 (x : ℕ) : ℕ := cond (Nat.blt x 22501) (piF_450 x) (piF_461 x)
private def piF_470 (x : ℕ) : ℕ := cond (Nat.blt x 23561) (cond (Nat.blt x 23473) (eval8 x 2603 23357 23369 23371 23399 23417 23431 23447 23459) (eval8 x 2611 23473 23497 23509 23531 23537 23539 23549 23557)) (cond (Nat.blt x 23623) (eval8 x 2619 23561 23563 23567 23581 23593 23599 23603 23609) (eval8 x 2627 23623 23627 23629 23633 23663 23669 23671 23677))
private def piF_471 (x : ℕ) : ℕ := cond (Nat.blt x 23357) (cond (Nat.blt x 23197) (eval8 x 2579 23099 23117 23131 23143 23159 23167 23173 23189) (cond (Nat.blt x 23291) (eval8 x 2587 23197 23201 23203 23209 23227 23251 23269 23279) (eval8 x 2595 23291 23293 23297 23311 23321 23327 23333 23339))) (piF_470 x)
private def piF_476 (x : ℕ) : ℕ := cond (Nat.blt x 23833) (cond (Nat.blt x 23767) (eval8 x 2635 23687 23689 23719 23741 23743 23747 23753 23761) (eval8 x 2643 23767 23773 23789 23801 23813 23819 23827 23831)) (cond (Nat.blt x 23909) (eval8 x 2651 23833 23857 23869 23873 23879 23887 23893 23899) (eval8 x 2659 23909 23911 23917 23929 23957 23971 23977 23981))
private def piF_481 (x : ℕ) : ℕ := cond (Nat.blt x 24109) (cond (Nat.blt x 24061) (eval8 x 2667 23993 24001 24007 24019 24023 24029 24043 24049) (eval8 x 2675 24061 24071 24077 24083 24091 24097 24103 24107)) (cond (Nat.blt x 24181) (eval8 x 2683 24109 24113 24121 24133 24137 24151 24169 24179) (eval8 x 2691 24181 24197 24203 24223 24229 24239 24247 24251))
private def piF_482 (x : ℕ) : ℕ := cond (Nat.blt x 23993) (piF_476 x) (piF_481 x)
private def piF_483 (x : ℕ) : ℕ := cond (Nat.blt x 23687) (piF_471 x) (piF_482 x)
private def piF_484 (x : ℕ) : ℕ := cond (Nat.blt x 23099) (piF_462 x) (piF_483 x)
private def piF_492 (x : ℕ) : ℕ := cond (Nat.blt x 24767) (cond (Nat.blt x 24677) (eval8 x 2723 24551 24571 24593 24611 24623 24631 24659 24671) (eval8 x 2731 24677 24683 24691 24697 24709 24733 24749 24763)) (cond (Nat.blt x 24851) (eval8 x 2739 24767 24781 24793 24799 24809 24821 24841 24847) (eval8 x 2747 24851 24859 24877 24889 24907 24917 24919 24923))
private def piF_493 (x : ℕ) : ℕ := cond (Nat.blt x 24551) (cond (Nat.blt x 24391) (eval8 x 2699 24281 24317 24329 24337 24359 24371 24373 24379) (cond (Nat.blt x 24473) (eval8 x 2707 24391 24407 24413 24419 24421 24439 24443 24469) (eval8 x 2715 24473 24481 24499 24509 24517 24527 24533 24547))) (piF_492 x)
private def piF_498 (x : ℕ) : ℕ := cond (Nat.blt x 25117) (cond (Nat.blt x 25031) (eval8 x 2755 24943 24953 24967 24971 24977 24979 24989 25013) (eval8 x 2763 25031 25033 25037 25057 25073 25087 25097 25111)) (cond (Nat.blt x 25183) (eval8 x 2771 25117 25121 25127 25147 25153 25163 25169 25171) (eval8 x 2779 25183 25189 25219 25229 25237 25243 25247 25253))
private def piF_503 (x : ℕ) : ℕ := cond (Nat.blt x 25439) (cond (Nat.blt x 25349) (eval8 x 2787 25261 25301 25303 25307 25309 25321 25339 25343) (eval8 x 2795 25349 25357 25367 25373 25391 25409 25411 25423)) (cond (Nat.blt x 25537) (eval8 x 2803 25439 25447 25453 25457 25463 25469 25471 25523) (eval8 x 2811 25537 25541 25561 25577 25579 25583 25589 25601))
private def piF_504 (x : ℕ) : ℕ := cond (Nat.blt x 25261) (piF_498 x) (piF_503 x)
private def piF_505 (x : ℕ) : ℕ := cond (Nat.blt x 24943) (piF_493 x) (piF_504 x)
private def piF_510 (x : ℕ) : ℕ := cond (Nat.blt x 25759) (cond (Nat.blt x 25673) (eval8 x 2819 25603 25609 25621 25633 25639 25643 25657 25667) (eval8 x 2827 25673 25679 25693 25703 25717 25733 25741 25747)) (cond (Nat.blt x 25847) (eval8 x 2835 25759 25763 25771 25793 25799 25801 25819 25841) (eval8 x 2843 25847 25849 25867 25873 25889 25903 25913 25919))
private def piF_515 (x : ℕ) : ℕ := cond (Nat.blt x 26099) (cond (Nat.blt x 25999) (eval8 x 2851 25931 25933 25939 25943 25951 25969 25981 25997) (eval8 x 2859 25999 26003 26017 26021 26029 26041 26053 26083)) (cond (Nat.blt x 26171) (eval8 x 2867 26099 26107 26111 26113 26119 26141 26153 26161) (eval8 x 2875 26171 26177 26183 26189 26203 26209 26227 26237))
private def piF_516 (x : ℕ) : ℕ := cond (Nat.blt x 25931) (piF_510 x) (piF_515 x)
private def piF_521 (x : ℕ) : ℕ := cond (Nat.blt x 26399) (cond (Nat.blt x 26317) (eval8 x 2883 26249 26251 26261 26263 26267 26293 26297 26309) (eval8 x 2891 26317 26321 26339 26347 26357 26371 26387 26393)) (cond (Nat.blt x 26479) (eval8 x 2899 26399 26407 26417 26423 26431 26437 26449 26459) (eval8 x 2907 26479 26489 26497 26501 26513 26539 26557 26561))
private def piF_526 (x : ℕ) : ℕ := cond (Nat.blt x 26717) (cond (Nat.blt x 26681) (eval8 x 2915 26573 26591 26597 26627 26633 26641 26647 26669) (eval8 x 2923 26681 26683 26687 26693 26699 26701 26711 26713)) (cond (Nat.blt x 26801) (eval8 x 2931 26717 26723 26729 26731 26737 26759 26777 26783) (eval8 x 2939 26801 26813 26821 26833 26839 26849 26861 26863))
private def piF_527 (x : ℕ) : ℕ := cond (Nat.blt x 26573) (piF_521 x) (piF_526 x)
private def piF_528 (x : ℕ) : ℕ := cond (Nat.blt x 26249) (piF_516 x) (piF_527 x)
private def piF_529 (x : ℕ) : ℕ := cond (Nat.blt x 25603) (piF_505 x) (piF_528 x)
private def piF_530 (x : ℕ) : ℕ := cond (Nat.blt x 24281) (piF_484 x) (piF_529 x)
private def piF_531 (x : ℕ) : ℕ := cond (Nat.blt x 21943) (piF_441 x) (piF_530 x)
private def piF_539 (x : ℕ) : ℕ := cond (Nat.blt x 27283) (cond (Nat.blt x 27211) (eval8 x 2971 27103 27107 27109 27127 27143 27179 27191 27197) (eval8 x 2979 27211 27239 27241 27253 27259 27271 27277 27281)) (cond (Nat.blt x 27409) (eval8 x 2987 27283 27299 27329 27337 27361 27367 27397 27407) (eval8 x 2995 27409 27427 27431 27437 27449 27457 27479 27481))
private def piF_540 (x : ℕ) : ℕ := cond (Nat.blt x 27103) (cond (Nat.blt x 26951) (eval8 x 2947 26879 26881 26891 26893 26903 26921 26927 26947) (cond (Nat.blt x 27031) (eval8 x 2955 26951 26953 26959 26981 26987 26993 27011 27017) (eval8 x 2963 27031 27043 27059 27061 27067 27073 27077 27091))) (piF_539 x)
private def piF_545 (x : ℕ) : ℕ := cond (Nat.blt x 27691) (cond (Nat.blt x 27583) (eval8 x 3003 27487 27509 27527 27529 27539 27541 27551 27581) (eval8 x 3011 27583 27611 27617 27631 27647 27653 27673 27689)) (cond (Nat.blt x 27751) (eval8 x 3019 27691 27697 27701 27733 27737 27739 27743 27749) (eval8 x 3027 27751 27763 27767 27773 27779 27791 27793 27799))
private def piF_550 (x : ℕ) : ℕ := cond (Nat.blt x 27961) (cond (Nat.blt x 27893) (eval8 x 3035 27803 27809 27817 27823 27827 27847 27851 27883) (eval8 x 3043 27893 27901 27917 27919 27941 27943 27947 27953)) (cond (Nat.blt x 28051) (eval8 x 3051 27961 27967 27983 27997 28001 28019 28027 28031) (eval8 x 3059 28051 28057 28069 28081 28087 28097 28099 28109))
private def piF_551 (x : ℕ) : ℕ := cond (Nat.blt x 27803) (piF_545 x) (piF_550 x)
private def piF_552 (x : ℕ) : ℕ := cond (Nat.blt x 27487) (piF_540 x) (piF_551 x)
private def piF_560 (x : ℕ) : ℕ := cond (Nat.blt x 28571) (cond (Nat.blt x 28499) (eval8 x 3091 28411 28429 28433 28439 28447 28463 28477 28493) (eval8 x 3099 28499 28513 28517 28537 28541 28547 28549 28559)) (cond (Nat.blt x 28621) (eval8 x 3107 28571 28573 28579 28591 28597 28603 28607 28619) (eval8 x 3115 28621 28627 28631 28643 28649 28657 28661 28663))
private def piF_561 (x : ℕ) : ℕ := cond (Nat.blt x 28411) (cond (Nat.blt x 28219) (eval8 x 3067 28111 28123 28151 28163 28181 28183 28201 28211) (cond (Nat.blt x 28309) (eval8 x 3075 28219 28229 28277 28279 28283 28289 28297 28307) (eval8 x 3083 28309 28319 28349 28351 28387 28393 28403 28409))) (piF_560 x)
private def piF_566 (x : ℕ) : ℕ := cond (Nat.blt x 28837) (cond (Nat.blt x 28753) (eval8 x 3123 28669 28687 28697 28703 28711 28723 28729 28751) (eval8 x 3131 28753 28759 28771 28789 28793 28807 28813 28817)) (cond (Nat.blt x 28921) (eval8 x 3139 28837 28843 28859 28867 28871 28879 28901 28909) (eval8 x 3147 28921 28927 28933 28949 28961 28979 29009 29017))
private def piF_571 (x : ℕ) : ℕ := cond (Nat.blt x 29179) (cond (Nat.blt x 29123) (eval8 x 3155 29021 29023 29027 29033 29059 29063 29077 29101) (eval8 x 3163 29123 29129 29131 29137 29147 29153 29167 29173)) (cond (Nat.blt x 29251) (eval8 x 3171 29179 29191 29201 29207 29209 29221 29231 29243) (eval8 x 3179 29251 29269 29287 29297 29303 29311 29327 29333))
private def piF_572 (x : ℕ) : ℕ := cond (Nat.blt x 29021) (piF_566 x) (piF_571 x)
private def piF_573 (x : ℕ) : ℕ := cond (Nat.blt x 28669) (piF_561 x) (piF_572 x)
private def piF_574 (x : ℕ) : ℕ := cond (Nat.blt x 28111) (piF_552 x) (piF_573 x)
private def piF_582 (x : ℕ) : ℕ := cond (Nat.blt x 29789) (cond (Nat.blt x 29671) (eval8 x 3211 29587 29599 29611 29629 29633 29641 29663 29669) (eval8 x 3219 29671 29683 29717 29723 29741 29753 29759 29761)) (cond (Nat.blt x 29873) (eval8 x 3227 29789 29803 29819 29833 29837 29851 29863 29867) (eval8 x 3235 29873 29879 29881 29917 29921 29927 29947 29959))
private def piF_583 (x : ℕ) : ℕ := cond (Nat.blt x 29587) (cond (Nat.blt x 29411) (eval8 x 3187 29339 29347 29363 29383 29387 29389 29399 29401) (cond (Nat.blt x 29501) (eval8 x 3195 29411 29423 29429 29437 29443 29453 29473 29483) (eval8 x 3203 29501 29527 29531 29537 29567 29569 29573 29581))) (piF_582 x)
private def piF_588 (x : ℕ) : ℕ := cond (Nat.blt x 30137) (cond (Nat.blt x 30089) (eval8 x 3243 29983 29989 30011 30013 30029 30047 30059 30071) (eval8 x 3251 30089 30091 30097 30103 30109 30113 30119 30133)) (cond (Nat.blt x 30211) (eval8 x 3259 30137 30139 30161 30169 30181 30187 30197 30203) (eval8 x 3267 30211 30223 30241 30253 30259 30269 30271 30293))
private def piF_593 (x : ℕ) : ℕ := cond (Nat.blt x 30493) (cond (Nat.blt x 30391) (eval8 x 3275 30307 30313 30319 30323 30341 30347 30367 30389) (eval8 x 3283 30391 30403 30427 30431 30449 30467 30469 30491)) (cond (Nat.blt x 30559) (eval8 x 3291 30493 30497 30509 30517 30529 30539 30553 30557) (eval8 x 3299 30559 30577 30593 30631 30637 30643 30649 30661))
private def piF_594 (x : ℕ) : ℕ := cond (Nat.blt x 30307) (piF_588 x) (piF_593 x)
private def piF_595 (x : ℕ) : ℕ := cond (Nat.blt x 29983) (piF_583 x) (piF_594 x)
private def piF_603 (x : ℕ) : ℕ := cond (Nat.blt x 31079) (cond (Nat.blt x 30983) (eval8 x 3331 30893 30911 30931 30937 30941 30949 30971 30977) (eval8 x 3339 30983 31013 31019 31033 31039 31051 31063 31069)) (cond (Nat.blt x 31153) (eval8 x 3347 31079 31081 31091 31121 31123 31139 31147 31151) (eval8 x 3355 31153 31159 31177 31181 31183 31189 31193 31219))
private def piF_604 (x : ℕ) : ℕ := cond (Nat.blt x 30893) (cond (Nat.blt x 30757) (eval8 x 3307 30671 30677 30689 30697 30703 30707 30713 30727) (cond (Nat.blt x 30839) (eval8 x 3315 30757 30763 30773 30781 30803 30809 30817 30829) (eval8 x 3323 30839 30841 30851 30853 30859 30869 30871 30881))) (piF_603 x)
private def piF_609 (x : ℕ) : ℕ := cond (Nat.blt x 31357) (cond (Nat.blt x 31271) (eval8 x 3363 31223 31231 31237 31247 31249 31253 31259 31267) (eval8 x 3371 31271 31277 31307 31319 31321 31327 31333 31337)) (cond (Nat.blt x 31481) (eval8 x 3379 31357 31379 31387 31391 31393 31397 31469 31477) (eval8 x 3387 31481 31489 31511 31513 31517 31531 31541 31543))
private def piF_614 (x : ℕ) : ℕ := cond (Nat.blt x 31727) (cond (Nat.blt x 31649) (eval8 x 3395 31547 31567 31573 31583 31601 31607 31627 31643) (eval8 x 3403 31649 31657 31663 31667 31687 31699 31721 31723)) (cond (Nat.blt x 31817) (eval8 x 3411 31727 31729 31741 31751 31769 31771 31793 31799) (eval8 x 3419 31817 31847 31849 31859 31873 31883 31891 31907))
private def piF_615 (x : ℕ) : ℕ := cond (Nat.blt x 31547) (piF_609 x) (piF_614 x)
private def piF_616 (x : ℕ) : ℕ := cond (Nat.blt x 31223) (piF_604 x) (piF_615 x)
private def piF_617 (x : ℕ) : ℕ := cond (Nat.blt x 30671) (piF_595 x) (piF_616 x)
private def piF_618 (x : ℕ) : ℕ := cond (Nat.blt x 29339) (piF_574 x) (piF_617 x)
private def piF_626 (x : ℕ) : ℕ := cond (Nat.blt x 32327) (cond (Nat.blt x 32257) (eval8 x 3451 32183 32189 32191 32203 32213 32233 32237 32251) (eval8 x 3459 32257 32261 32297 32299 32303 32309 32321 32323)) (cond (Nat.blt x 32381) (eval8 x 3467 32327 32341 32353 32359 32363 32369 32371 32377) (eval8 x 3475 32381 32401 32411 32413 32423 32429 32441 32443))
private def piF_627 (x : ℕ) : ℕ := cond (Nat.blt x 32183) (cond (Nat.blt x 32029) (eval8 x 3427 31957 31963 31973 31981 31991 32003 32009 32027) (cond (Nat.blt x 32089) (eval8 x 3435 32029 32051 32057 32059 32063 32069 32077 32083) (eval8 x 3443 32089 32099 32117 32119 32141 32143 32159 32173))) (piF_626 x)
private def piF_632 (x : ℕ) : ℕ := cond (Nat.blt x 32609) (cond (Nat.blt x 32537) (eval8 x 3483 32467 32479 32491 32497 32503 32507 32531 32533) (eval8 x 3491 32537 32561 32563 32569 32573 32579 32587 32603)) (cond (Nat.blt x 32707) (eval8 x 3499 32609 32611 32621 32633 32647 32653 32687 32693) (eval8 x 3507 32707 32713 32717 32719 32749 32771 32779 32783))
private def piF_637 (x : ℕ) : ℕ := cond (Nat.blt x 32957) (cond (Nat.blt x 32869) (eval8 x 3515 32789 32797 32801 32803 32831 32833 32839 32843) (eval8 x 3523 32869 32887 32909 32911 32917 32933 32939 32941)) (cond (Nat.blt x 33023) (eval8 x 3531 32957 32969 32971 32983 32987 32993 32999 33013) (eval8 x 3539 33023 33029 33037 33049 33053 33071 33073 33083))
private def piF_638 (x : ℕ) : ℕ := cond (Nat.blt x 32789) (piF_632 x) (piF_637 x)
private def piF_639 (x : ℕ) : ℕ := cond (Nat.blt x 32467) (piF_627 x) (piF_638 x)
private def piF_647 (x : ℕ) : ℕ := cond (Nat.blt x 33521) (cond (Nat.blt x 33427) (eval8 x 3571 33349 33353 33359 33377 33391 33403 33409 33413) (eval8 x 3579 33427 33457 33461 33469 33479 33487 33493 33503)) (cond (Nat.blt x 33587) (eval8 x 3587 33521 33529 33533 33547 33563 33569 33577 33581) (eval8 x 3595 33587 33589 33599 33601 33613 33617 33619 33623))
private def piF_648 (x : ℕ) : ℕ := cond (Nat.blt x 33349) (cond (Nat.blt x 33181) (eval8 x 3547 33091 33107 33113 33119 33149 33151 33161 33179) (cond (Nat.blt x 33289) (eval8 x 3555 33181 33191 33199 33203 33211 33223 33247 33287) (eval8 x 3563 33289 33301 33311 33317 33329 33331 33343 33347))) (piF_647 x)
private def piF_653 (x : ℕ) : ℕ := cond (Nat.blt x 33797) (cond (Nat.blt x 33739) (eval8 x 3603 33629 33637 33641 33647 33679 33703 33713 33721) (eval8 x 3611 33739 33749 33751 33757 33767 33769 33773 33791)) (cond (Nat.blt x 33871) (eval8 x 3619 33797 33809 33811 33827 33829 33851 33857 33863) (eval8 x 3627 33871 33889 33893 33911 33923 33931 33937 33941))
private def piF_658 (x : ℕ) : ℕ := cond (Nat.blt x 34171) (cond (Nat.blt x 34061) (eval8 x 3635 33961 33967 33997 34019 34031 34033 34039 34057) (eval8 x 3643 34061 34123 34127 34129 34141 34147 34157 34159)) (cond (Nat.blt x 34261) (eval8 x 3651 34171 34183 34211 34213 34217 34231 34253 34259) (eval8 x 3659 34261 34267 34273 34283 34297 34301 34303 34313))
private def piF_659 (x : ℕ) : ℕ := cond (Nat.blt x 33961) (piF_653 x) (piF_658 x)
private def piF_660 (x : ℕ) : ℕ := cond (Nat.blt x 33629) (piF_648 x) (piF_659 x)
private def piF_661 (x : ℕ) : ℕ := cond (Nat.blt x 33091) (piF_639 x) (piF_660 x)
private def piF_669 (x : ℕ) : ℕ := cond (Nat.blt x 34721) (cond (Nat.blt x 34649) (eval8 x 3691 34549 34583 34589 34591 34603 34607 34613 34631) (eval8 x 3699 34649 34651 34667 34673 34679 34687 34693 34703)) (cond (Nat.blt x 34807) (eval8 x 3707 34721 34729 34739 34747 34757 34759 34763 34781) (eval8 x 3715 34807 34819 34841 34843 34847 34849 34871 34877))
private def piF_670 (x : ℕ) : ℕ := cond (Nat.blt x 34549) (cond (Nat.blt x 34403) (eval8 x 3667 34319 34327 34337 34351 34361 34367 34369 34381) (cond (Nat.blt x 34487) (eval8 x 3675 34403 34421 34429 34439 34457 34469 34471 34483) (eval8 x 3683 34487 34499 34501 34511 34513 34519 34537 34543))) (piF_669 x)
private def piF_675 (x : ℕ) : ℕ := cond (Nat.blt x 35083) (cond (Nat.blt x 34981) (eval8 x 3723 34883 34897 34913 34919 34939 34949 34961 34963) (eval8 x 3731 34981 35023 35027 35051 35053 35059 35069 35081)) (cond (Nat.blt x 35149) (eval8 x 3739 35083 35089 35099 35107 35111 35117 35129 35141) (eval8 x 3747 35149 35153 35159 35171 35201 35221 35227 35251))
private def piF_680 (x : ℕ) : ℕ := cond (Nat.blt x 35419) (cond (Nat.blt x 35327) (eval8 x 3755 35257 35267 35279 35281 35291 35311 35317 35323) (eval8 x 3763 35327 35339 35353 35363 35381 35393 35401 35407)) (cond (Nat.blt x 35509) (eval8 x 3771 35419 35423 35437 35447 35449 35461 35491 35507) (eval8 x 3779 35509 35521 35527 35531 35533 35537 35543 35569))
private def piF_681 (x : ℕ) : ℕ := cond (Nat.blt x 35257) (piF_675 x) (piF_680 x)
private def piF_682 (x : ℕ) : ℕ := cond (Nat.blt x 34883) (piF_670 x) (piF_681 x)
private def piF_687 (x : ℕ) : ℕ := cond (Nat.blt x 35803) (cond (Nat.blt x 35729) (eval8 x 3787 35573 35591 35593 35597 35603 35617 35671 35677) (eval8 x 3795 35729 35731 35747 35753 35759 35771 35797 35801)) (cond (Nat.blt x 35879) (eval8 x 3803 35803 35809 35831 35837 35839 35851 35863 35869) (eval8 x 3811 35879 35897 35899 35911 35923 35933 35951 35963))
private def piF_692 (x : ℕ) : ℕ := cond (Nat.blt x 36109) (cond (Nat.blt x 36017) (eval8 x 3819 35969 35977 35983 35993 35999 36007 36011 36013) (eval8 x 3827 36017 36037 36061 36067 36073 36083 36097 36107)) (cond (Nat.blt x 36217) (eval8 x 3835 36109 36131 36137 36151 36161 36187 36191 36209) (eval8 x 3843 36217 36229 36241 36251 36263 36269 36277 36293))
private def piF_693 (x : ℕ) : ℕ := cond (Nat.blt x 35969) (piF_687 x) (piF_692 x)
private def piF_698 (x : ℕ) : ℕ := cond (Nat.blt x 36479) (cond (Nat.blt x 36383) (eval8 x 3851 36299 36307 36313 36319 36341 36343 36353 36373) (eval8 x 3859 36383 36389 36433 36451 36457 36467 36469 36473)) (cond (Nat.blt x 36559) (eval8 x 3867 36479 36493 36497 36523 36527 36529 36541 36551) (eval8 x 3875 36559 36563 36571 36583 36587 36599 36607 36629))
private def piF_703 (x : ℕ) : ℕ := cond (Nat.blt x 36637) (piF_698 x) (cond (Nat.blt x 36781) (cond (Nat.blt x 36709) (eval8 x 3883 36637 36643 36653 36671 36677 36683 36691 36697) (eval8 x 3891 36709 36713 36721 36739 36749 36761 36767 36779)) (cond (Nat.blt x 36857) (eval8 x 3899 36781 36787 36791 36793 36809 36821 36833 36847) (eval4 x 3907 36857 36871 36877 36887)))
private def piF_704 (x : ℕ) : ℕ := cond (Nat.blt x 36299) (piF_693 x) (piF_703 x)
private def piF_705 (x : ℕ) : ℕ := cond (Nat.blt x 35573) (piF_682 x) (piF_704 x)
private def piF_706 (x : ℕ) : ℕ := cond (Nat.blt x 34319) (piF_661 x) (piF_705 x)
private def piF_707 (x : ℕ) : ℕ := cond (Nat.blt x 31957) (piF_618 x) (piF_706 x)
private def piF_708 (x : ℕ) : ℕ := cond (Nat.blt x 26879) (piF_531 x) (piF_707 x)
private def piF_709 (x : ℕ) : ℕ := cond (Nat.blt x 17191) (piF_354 x) (piF_708 x)
private def piHead (x : ℕ) : ℕ := (cond (Nat.blt x 79) (cond (Nat.blt x 31) (cond (Nat.blt x 13) (cond (Nat.blt x 5) (cond (Nat.blt x 3) (cond (Nat.blt x 2) 0 1) (cond (Nat.blt x 3) 1 2)) (cond (Nat.blt x 7) (cond (Nat.blt x 5) 2 3) (cond (Nat.blt x 11) (cond (Nat.blt x 7) 3 4) (cond (Nat.blt x 11) 4 5)))) (cond (Nat.blt x 19) (cond (Nat.blt x 17) (cond (Nat.blt x 13) 5 6) (cond (Nat.blt x 17) 6 7)) (cond (Nat.blt x 23) (cond (Nat.blt x 19) 7 8) (cond (Nat.blt x 29) (cond (Nat.blt x 23) 8 9) (cond (Nat.blt x 29) 9 10))))) (cond (Nat.blt x 53) (cond (Nat.blt x 41) (cond (Nat.blt x 37) (cond (Nat.blt x 31) 10 11) (cond (Nat.blt x 37) 11 12)) (cond (Nat.blt x 43) (cond (Nat.blt x 41) 12 13) (cond (Nat.blt x 47) (cond (Nat.blt x 43) 13 14) (cond (Nat.blt x 47) 14 15)))) (cond (Nat.blt x 67) (cond (Nat.blt x 59) (cond (Nat.blt x 53) 15 16) (cond (Nat.blt x 61) (cond (Nat.blt x 59) 16 17) (cond (Nat.blt x 61) 17 18))) (cond (Nat.blt x 71) (cond (Nat.blt x 67) 18 19) (cond (Nat.blt x 73) (cond (Nat.blt x 71) 19 20) (cond (Nat.blt x 73) 20 21)))))) (cond (Nat.blt x 137) (cond (Nat.blt x 103) (cond (Nat.blt x 89) (cond (Nat.blt x 83) (cond (Nat.blt x 79) 21 22) (cond (Nat.blt x 83) 22 23)) (cond (Nat.blt x 97) (cond (Nat.blt x 89) 23 24) (cond (Nat.blt x 101) (cond (Nat.blt x 97) 24 25) (cond (Nat.blt x 101) 25 26)))) (cond (Nat.blt x 113) (cond (Nat.blt x 107) (cond (Nat.blt x 103) 26 27) (cond (Nat.blt x 109) (cond (Nat.blt x 107) 27 28) (cond (Nat.blt x 109) 28 29))) (cond (Nat.blt x 127) (cond (Nat.blt x 113) 29 30) (cond (Nat.blt x 131) (cond (Nat.blt x 127) 30 31) (cond (Nat.blt x 131) 31 32))))) (cond (Nat.blt x 163) (cond (Nat.blt x 149) (cond (Nat.blt x 139) (cond (Nat.blt x 137) 32 33) (cond (Nat.blt x 139) 33 34)) (cond (Nat.blt x 151) (cond (Nat.blt x 149) 34 35) (cond (Nat.blt x 157) (cond (Nat.blt x 151) 35 36) (cond (Nat.blt x 157) 36 37)))) (cond (Nat.blt x 179) (cond (Nat.blt x 167) (cond (Nat.blt x 163) 37 38) (cond (Nat.blt x 173) (cond (Nat.blt x 167) 38 39) (cond (Nat.blt x 173) 39 40))) (cond (Nat.blt x 181) (cond (Nat.blt x 179) 40 41) (cond (Nat.blt x 191) (cond (Nat.blt x 181) 41 42) (cond (Nat.blt x 191) 42 43)))))))
private def piTail (x : ℕ) : ℕ := (piF_709 x)
private def piS (x : ℕ) : ℕ := cond (Nat.blt x 2) 0 (cond (Nat.blt x 193) (piHead x) (piTail x))

private lemma piL_0_h : PiOk (fun x => (eval8 x 43 193 197 199 211 223 227 229 233)) 193 239 43 51 := eval8_ok 43 193 197 199 211 223 227 229 233 239 rfl
private lemma piL_1_h : PiOk (fun x => (eval8 x 51 239 241 251 257 263 269 271 277)) 239 281 51 59 := eval8_ok 51 239 241 251 257 263 269 271 277 281 rfl
private lemma piL_2_h : PiOk (fun x => (eval8 x 59 281 283 293 307 311 313 317 331)) 281 337 59 67 := eval8_ok 59 281 283 293 307 311 313 317 331 337 rfl
private lemma piL_3_h : PiOk (fun x => (eval8 x 67 337 347 349 353 359 367 373 379)) 337 383 67 75 := eval8_ok 67 337 347 349 353 359 367 373 379 383 rfl
private lemma piL_4_h : PiOk (fun x => (eval8 x 75 383 389 397 401 409 419 421 431)) 383 433 75 83 := eval8_ok 75 383 389 397 401 409 419 421 431 433 rfl
private lemma piL_5_h : PiOk (fun x => (eval8 x 83 433 439 443 449 457 461 463 467)) 433 479 83 91 := eval8_ok 83 433 439 443 449 457 461 463 467 479 rfl
private lemma piL_6_h : PiOk (fun x => (eval8 x 91 479 487 491 499 503 509 521 523)) 479 541 91 99 := eval8_ok 91 479 487 491 499 503 509 521 523 541 rfl
private lemma piF_7_h : PiOk piF_7 337 541 67 99 := pi_node (pi_node piL_3_h piL_4_h) (pi_node piL_5_h piL_6_h)
private lemma piF_8_h : PiOk piF_8 193 541 43 99 := pi_node (pi_node piL_0_h (pi_node piL_1_h piL_2_h)) piF_7_h
private lemma piL_9_h : PiOk (fun x => (eval8 x 99 541 547 557 563 569 571 577 587)) 541 593 99 107 := eval8_ok 99 541 547 557 563 569 571 577 587 593 rfl
private lemma piL_10_h : PiOk (fun x => (eval8 x 107 593 599 601 607 613 617 619 631)) 593 641 107 115 := eval8_ok 107 593 599 601 607 613 617 619 631 641 rfl
private lemma piL_11_h : PiOk (fun x => (eval8 x 115 641 643 647 653 659 661 673 677)) 641 683 115 123 := eval8_ok 115 641 643 647 653 659 661 673 677 683 rfl
private lemma piL_12_h : PiOk (fun x => (eval8 x 123 683 691 701 709 719 727 733 739)) 683 743 123 131 := eval8_ok 123 683 691 701 709 719 727 733 739 743 rfl
private lemma piF_13_h : PiOk piF_13 541 743 99 131 := pi_node (pi_node piL_9_h piL_10_h) (pi_node piL_11_h piL_12_h)
private lemma piL_14_h : PiOk (fun x => (eval8 x 131 743 751 757 761 769 773 787 797)) 743 809 131 139 := eval8_ok 131 743 751 757 761 769 773 787 797 809 rfl
private lemma piL_15_h : PiOk (fun x => (eval8 x 139 809 811 821 823 827 829 839 853)) 809 857 139 147 := eval8_ok 139 809 811 821 823 827 829 839 853 857 rfl
private lemma piL_16_h : PiOk (fun x => (eval8 x 147 857 859 863 877 881 883 887 907)) 857 911 147 155 := eval8_ok 147 857 859 863 877 881 883 887 907 911 rfl
private lemma piL_17_h : PiOk (fun x => (eval8 x 155 911 919 929 937 941 947 953 967)) 911 971 155 163 := eval8_ok 155 911 919 929 937 941 947 953 967 971 rfl
private lemma piF_18_h : PiOk piF_18 743 971 131 163 := pi_node (pi_node piL_14_h piL_15_h) (pi_node piL_16_h piL_17_h)
private lemma piF_19_h : PiOk piF_19 541 971 99 163 := pi_node piF_13_h piF_18_h
private lemma piF_20_h : PiOk piF_20 193 971 43 163 := pi_node piF_8_h piF_19_h
private lemma piL_21_h : PiOk (fun x => (eval8 x 163 971 977 983 991 997 1009 1013 1019)) 971 1021 163 171 := eval8_ok 163 971 977 983 991 997 1009 1013 1019 1021 rfl
private lemma piL_22_h : PiOk (fun x => (eval8 x 171 1021 1031 1033 1039 1049 1051 1061 1063)) 1021 1069 171 179 := eval8_ok 171 1021 1031 1033 1039 1049 1051 1061 1063 1069 rfl
private lemma piL_23_h : PiOk (fun x => (eval8 x 179 1069 1087 1091 1093 1097 1103 1109 1117)) 1069 1123 179 187 := eval8_ok 179 1069 1087 1091 1093 1097 1103 1109 1117 1123 rfl
private lemma piL_24_h : PiOk (fun x => (eval8 x 187 1123 1129 1151 1153 1163 1171 1181 1187)) 1123 1193 187 195 := eval8_ok 187 1123 1129 1151 1153 1163 1171 1181 1187 1193 rfl
private lemma piL_25_h : PiOk (fun x => (eval8 x 195 1193 1201 1213 1217 1223 1229 1231 1237)) 1193 1249 195 203 := eval8_ok 195 1193 1201 1213 1217 1223 1229 1231 1237 1249 rfl
private lemma piL_26_h : PiOk (fun x => (eval8 x 203 1249 1259 1277 1279 1283 1289 1291 1297)) 1249 1301 203 211 := eval8_ok 203 1249 1259 1277 1279 1283 1289 1291 1297 1301 rfl
private lemma piL_27_h : PiOk (fun x => (eval8 x 211 1301 1303 1307 1319 1321 1327 1361 1367)) 1301 1373 211 219 := eval8_ok 211 1301 1303 1307 1319 1321 1327 1361 1367 1373 rfl
private lemma piF_28_h : PiOk piF_28 1123 1373 187 219 := pi_node (pi_node piL_24_h piL_25_h) (pi_node piL_26_h piL_27_h)
private lemma piF_29_h : PiOk piF_29 971 1373 163 219 := pi_node (pi_node piL_21_h (pi_node piL_22_h piL_23_h)) piF_28_h
private lemma piL_30_h : PiOk (fun x => (eval8 x 219 1373 1381 1399 1409 1423 1427 1429 1433)) 1373 1439 219 227 := eval8_ok 219 1373 1381 1399 1409 1423 1427 1429 1433 1439 rfl
private lemma piL_31_h : PiOk (fun x => (eval8 x 227 1439 1447 1451 1453 1459 1471 1481 1483)) 1439 1487 227 235 := eval8_ok 227 1439 1447 1451 1453 1459 1471 1481 1483 1487 rfl
private lemma piL_32_h : PiOk (fun x => (eval8 x 235 1487 1489 1493 1499 1511 1523 1531 1543)) 1487 1549 235 243 := eval8_ok 235 1487 1489 1493 1499 1511 1523 1531 1543 1549 rfl
private lemma piL_33_h : PiOk (fun x => (eval8 x 243 1549 1553 1559 1567 1571 1579 1583 1597)) 1549 1601 243 251 := eval8_ok 243 1549 1553 1559 1567 1571 1579 1583 1597 1601 rfl
private lemma piF_34_h : PiOk piF_34 1373 1601 219 251 := pi_node (pi_node piL_30_h piL_31_h) (pi_node piL_32_h piL_33_h)
private lemma piL_35_h : PiOk (fun x => (eval8 x 251 1601 1607 1609 1613 1619 1621 1627 1637)) 1601 1657 251 259 := eval8_ok 251 1601 1607 1609 1613 1619 1621 1627 1637 1657 rfl
private lemma piL_36_h : PiOk (fun x => (eval8 x 259 1657 1663 1667 1669 1693 1697 1699 1709)) 1657 1721 259 267 := eval8_ok 259 1657 1663 1667 1669 1693 1697 1699 1709 1721 rfl
private lemma piL_37_h : PiOk (fun x => (eval8 x 267 1721 1723 1733 1741 1747 1753 1759 1777)) 1721 1783 267 275 := eval8_ok 267 1721 1723 1733 1741 1747 1753 1759 1777 1783 rfl
private lemma piL_38_h : PiOk (fun x => (eval8 x 275 1783 1787 1789 1801 1811 1823 1831 1847)) 1783 1861 275 283 := eval8_ok 275 1783 1787 1789 1801 1811 1823 1831 1847 1861 rfl
private lemma piF_39_h : PiOk piF_39 1601 1861 251 283 := pi_node (pi_node piL_35_h piL_36_h) (pi_node piL_37_h piL_38_h)
private lemma piF_40_h : PiOk piF_40 1373 1861 219 283 := pi_node piF_34_h piF_39_h
private lemma piF_41_h : PiOk piF_41 971 1861 163 283 := pi_node piF_29_h piF_40_h
private lemma piF_42_h : PiOk piF_42 193 1861 43 283 := pi_node piF_20_h piF_41_h
private lemma piL_43_h : PiOk (fun x => (eval8 x 283 1861 1867 1871 1873 1877 1879 1889 1901)) 1861 1907 283 291 := eval8_ok 283 1861 1867 1871 1873 1877 1879 1889 1901 1907 rfl
private lemma piL_44_h : PiOk (fun x => (eval8 x 291 1907 1913 1931 1933 1949 1951 1973 1979)) 1907 1987 291 299 := eval8_ok 291 1907 1913 1931 1933 1949 1951 1973 1979 1987 rfl
private lemma piL_45_h : PiOk (fun x => (eval8 x 299 1987 1993 1997 1999 2003 2011 2017 2027)) 1987 2029 299 307 := eval8_ok 299 1987 1993 1997 1999 2003 2011 2017 2027 2029 rfl
private lemma piL_46_h : PiOk (fun x => (eval8 x 307 2029 2039 2053 2063 2069 2081 2083 2087)) 2029 2089 307 315 := eval8_ok 307 2029 2039 2053 2063 2069 2081 2083 2087 2089 rfl
private lemma piL_47_h : PiOk (fun x => (eval8 x 315 2089 2099 2111 2113 2129 2131 2137 2141)) 2089 2143 315 323 := eval8_ok 315 2089 2099 2111 2113 2129 2131 2137 2141 2143 rfl
private lemma piL_48_h : PiOk (fun x => (eval8 x 323 2143 2153 2161 2179 2203 2207 2213 2221)) 2143 2237 323 331 := eval8_ok 323 2143 2153 2161 2179 2203 2207 2213 2221 2237 rfl
private lemma piL_49_h : PiOk (fun x => (eval8 x 331 2237 2239 2243 2251 2267 2269 2273 2281)) 2237 2287 331 339 := eval8_ok 331 2237 2239 2243 2251 2267 2269 2273 2281 2287 rfl
private lemma piF_50_h : PiOk piF_50 2029 2287 307 339 := pi_node (pi_node piL_46_h piL_47_h) (pi_node piL_48_h piL_49_h)
private lemma piF_51_h : PiOk piF_51 1861 2287 283 339 := pi_node (pi_node piL_43_h (pi_node piL_44_h piL_45_h)) piF_50_h
private lemma piL_52_h : PiOk (fun x => (eval8 x 339 2287 2293 2297 2309 2311 2333 2339 2341)) 2287 2347 339 347 := eval8_ok 339 2287 2293 2297 2309 2311 2333 2339 2341 2347 rfl
private lemma piL_53_h : PiOk (fun x => (eval8 x 347 2347 2351 2357 2371 2377 2381 2383 2389)) 2347 2393 347 355 := eval8_ok 347 2347 2351 2357 2371 2377 2381 2383 2389 2393 rfl
private lemma piL_54_h : PiOk (fun x => (eval8 x 355 2393 2399 2411 2417 2423 2437 2441 2447)) 2393 2459 355 363 := eval8_ok 355 2393 2399 2411 2417 2423 2437 2441 2447 2459 rfl
private lemma piL_55_h : PiOk (fun x => (eval8 x 363 2459 2467 2473 2477 2503 2521 2531 2539)) 2459 2543 363 371 := eval8_ok 363 2459 2467 2473 2477 2503 2521 2531 2539 2543 rfl
private lemma piF_56_h : PiOk piF_56 2287 2543 339 371 := pi_node (pi_node piL_52_h piL_53_h) (pi_node piL_54_h piL_55_h)
private lemma piL_57_h : PiOk (fun x => (eval8 x 371 2543 2549 2551 2557 2579 2591 2593 2609)) 2543 2617 371 379 := eval8_ok 371 2543 2549 2551 2557 2579 2591 2593 2609 2617 rfl
private lemma piL_58_h : PiOk (fun x => (eval8 x 379 2617 2621 2633 2647 2657 2659 2663 2671)) 2617 2677 379 387 := eval8_ok 379 2617 2621 2633 2647 2657 2659 2663 2671 2677 rfl
private lemma piL_59_h : PiOk (fun x => (eval8 x 387 2677 2683 2687 2689 2693 2699 2707 2711)) 2677 2713 387 395 := eval8_ok 387 2677 2683 2687 2689 2693 2699 2707 2711 2713 rfl
private lemma piL_60_h : PiOk (fun x => (eval8 x 395 2713 2719 2729 2731 2741 2749 2753 2767)) 2713 2777 395 403 := eval8_ok 395 2713 2719 2729 2731 2741 2749 2753 2767 2777 rfl
private lemma piF_61_h : PiOk piF_61 2543 2777 371 403 := pi_node (pi_node piL_57_h piL_58_h) (pi_node piL_59_h piL_60_h)
private lemma piF_62_h : PiOk piF_62 2287 2777 339 403 := pi_node piF_56_h piF_61_h
private lemma piF_63_h : PiOk piF_63 1861 2777 283 403 := pi_node piF_51_h piF_62_h
private lemma piL_64_h : PiOk (fun x => (eval8 x 403 2777 2789 2791 2797 2801 2803 2819 2833)) 2777 2837 403 411 := eval8_ok 403 2777 2789 2791 2797 2801 2803 2819 2833 2837 rfl
private lemma piL_65_h : PiOk (fun x => (eval8 x 411 2837 2843 2851 2857 2861 2879 2887 2897)) 2837 2903 411 419 := eval8_ok 411 2837 2843 2851 2857 2861 2879 2887 2897 2903 rfl
private lemma piL_66_h : PiOk (fun x => (eval8 x 419 2903 2909 2917 2927 2939 2953 2957 2963)) 2903 2969 419 427 := eval8_ok 419 2903 2909 2917 2927 2939 2953 2957 2963 2969 rfl
private lemma piL_67_h : PiOk (fun x => (eval8 x 427 2969 2971 2999 3001 3011 3019 3023 3037)) 2969 3041 427 435 := eval8_ok 427 2969 2971 2999 3001 3011 3019 3023 3037 3041 rfl
private lemma piL_68_h : PiOk (fun x => (eval8 x 435 3041 3049 3061 3067 3079 3083 3089 3109)) 3041 3119 435 443 := eval8_ok 435 3041 3049 3061 3067 3079 3083 3089 3109 3119 rfl
private lemma piL_69_h : PiOk (fun x => (eval8 x 443 3119 3121 3137 3163 3167 3169 3181 3187)) 3119 3191 443 451 := eval8_ok 443 3119 3121 3137 3163 3167 3169 3181 3187 3191 rfl
private lemma piL_70_h : PiOk (fun x => (eval8 x 451 3191 3203 3209 3217 3221 3229 3251 3253)) 3191 3257 451 459 := eval8_ok 451 3191 3203 3209 3217 3221 3229 3251 3253 3257 rfl
private lemma piF_71_h : PiOk piF_71 2969 3257 427 459 := pi_node (pi_node piL_67_h piL_68_h) (pi_node piL_69_h piL_70_h)
private lemma piF_72_h : PiOk piF_72 2777 3257 403 459 := pi_node (pi_node piL_64_h (pi_node piL_65_h piL_66_h)) piF_71_h
private lemma piL_73_h : PiOk (fun x => (eval8 x 459 3257 3259 3271 3299 3301 3307 3313 3319)) 3257 3323 459 467 := eval8_ok 459 3257 3259 3271 3299 3301 3307 3313 3319 3323 rfl
private lemma piL_74_h : PiOk (fun x => (eval8 x 467 3323 3329 3331 3343 3347 3359 3361 3371)) 3323 3373 467 475 := eval8_ok 467 3323 3329 3331 3343 3347 3359 3361 3371 3373 rfl
private lemma piL_75_h : PiOk (fun x => (eval8 x 475 3373 3389 3391 3407 3413 3433 3449 3457)) 3373 3461 475 483 := eval8_ok 475 3373 3389 3391 3407 3413 3433 3449 3457 3461 rfl
private lemma piL_76_h : PiOk (fun x => (eval8 x 483 3461 3463 3467 3469 3491 3499 3511 3517)) 3461 3527 483 491 := eval8_ok 483 3461 3463 3467 3469 3491 3499 3511 3517 3527 rfl
private lemma piF_77_h : PiOk piF_77 3257 3527 459 491 := pi_node (pi_node piL_73_h piL_74_h) (pi_node piL_75_h piL_76_h)
private lemma piL_78_h : PiOk (fun x => (eval8 x 491 3527 3529 3533 3539 3541 3547 3557 3559)) 3527 3571 491 499 := eval8_ok 491 3527 3529 3533 3539 3541 3547 3557 3559 3571 rfl
private lemma piL_79_h : PiOk (fun x => (eval8 x 499 3571 3581 3583 3593 3607 3613 3617 3623)) 3571 3631 499 507 := eval8_ok 499 3571 3581 3583 3593 3607 3613 3617 3623 3631 rfl
private lemma piL_80_h : PiOk (fun x => (eval8 x 507 3631 3637 3643 3659 3671 3673 3677 3691)) 3631 3697 507 515 := eval8_ok 507 3631 3637 3643 3659 3671 3673 3677 3691 3697 rfl
private lemma piL_81_h : PiOk (fun x => (eval8 x 515 3697 3701 3709 3719 3727 3733 3739 3761)) 3697 3767 515 523 := eval8_ok 515 3697 3701 3709 3719 3727 3733 3739 3761 3767 rfl
private lemma piF_82_h : PiOk piF_82 3527 3767 491 523 := pi_node (pi_node piL_78_h piL_79_h) (pi_node piL_80_h piL_81_h)
private lemma piF_83_h : PiOk piF_83 3257 3767 459 523 := pi_node piF_77_h piF_82_h
private lemma piF_84_h : PiOk piF_84 2777 3767 403 523 := pi_node piF_72_h piF_83_h
private lemma piF_85_h : PiOk piF_85 1861 3767 283 523 := pi_node piF_63_h piF_84_h
private lemma piF_86_h : PiOk piF_86 193 3767 43 523 := pi_node piF_42_h piF_85_h
private lemma piL_87_h : PiOk (fun x => (eval8 x 523 3767 3769 3779 3793 3797 3803 3821 3823)) 3767 3833 523 531 := eval8_ok 523 3767 3769 3779 3793 3797 3803 3821 3823 3833 rfl
private lemma piL_88_h : PiOk (fun x => (eval8 x 531 3833 3847 3851 3853 3863 3877 3881 3889)) 3833 3907 531 539 := eval8_ok 531 3833 3847 3851 3853 3863 3877 3881 3889 3907 rfl
private lemma piL_89_h : PiOk (fun x => (eval8 x 539 3907 3911 3917 3919 3923 3929 3931 3943)) 3907 3947 539 547 := eval8_ok 539 3907 3911 3917 3919 3923 3929 3931 3943 3947 rfl
private lemma piL_90_h : PiOk (fun x => (eval8 x 547 3947 3967 3989 4001 4003 4007 4013 4019)) 3947 4021 547 555 := eval8_ok 547 3947 3967 3989 4001 4003 4007 4013 4019 4021 rfl
private lemma piL_91_h : PiOk (fun x => (eval8 x 555 4021 4027 4049 4051 4057 4073 4079 4091)) 4021 4093 555 563 := eval8_ok 555 4021 4027 4049 4051 4057 4073 4079 4091 4093 rfl
private lemma piL_92_h : PiOk (fun x => (eval8 x 563 4093 4099 4111 4127 4129 4133 4139 4153)) 4093 4157 563 571 := eval8_ok 563 4093 4099 4111 4127 4129 4133 4139 4153 4157 rfl
private lemma piL_93_h : PiOk (fun x => (eval8 x 571 4157 4159 4177 4201 4211 4217 4219 4229)) 4157 4231 571 579 := eval8_ok 571 4157 4159 4177 4201 4211 4217 4219 4229 4231 rfl
private lemma piF_94_h : PiOk piF_94 3947 4231 547 579 := pi_node (pi_node piL_90_h piL_91_h) (pi_node piL_92_h piL_93_h)
private lemma piF_95_h : PiOk piF_95 3767 4231 523 579 := pi_node (pi_node piL_87_h (pi_node piL_88_h piL_89_h)) piF_94_h
private lemma piL_96_h : PiOk (fun x => (eval8 x 579 4231 4241 4243 4253 4259 4261 4271 4273)) 4231 4283 579 587 := eval8_ok 579 4231 4241 4243 4253 4259 4261 4271 4273 4283 rfl
private lemma piL_97_h : PiOk (fun x => (eval8 x 587 4283 4289 4297 4327 4337 4339 4349 4357)) 4283 4363 587 595 := eval8_ok 587 4283 4289 4297 4327 4337 4339 4349 4357 4363 rfl
private lemma piL_98_h : PiOk (fun x => (eval8 x 595 4363 4373 4391 4397 4409 4421 4423 4441)) 4363 4447 595 603 := eval8_ok 595 4363 4373 4391 4397 4409 4421 4423 4441 4447 rfl
private lemma piL_99_h : PiOk (fun x => (eval8 x 603 4447 4451 4457 4463 4481 4483 4493 4507)) 4447 4513 603 611 := eval8_ok 603 4447 4451 4457 4463 4481 4483 4493 4507 4513 rfl
private lemma piF_100_h : PiOk piF_100 4231 4513 579 611 := pi_node (pi_node piL_96_h piL_97_h) (pi_node piL_98_h piL_99_h)
private lemma piL_101_h : PiOk (fun x => (eval8 x 611 4513 4517 4519 4523 4547 4549 4561 4567)) 4513 4583 611 619 := eval8_ok 611 4513 4517 4519 4523 4547 4549 4561 4567 4583 rfl
private lemma piL_102_h : PiOk (fun x => (eval8 x 619 4583 4591 4597 4603 4621 4637 4639 4643)) 4583 4649 619 627 := eval8_ok 619 4583 4591 4597 4603 4621 4637 4639 4643 4649 rfl
private lemma piL_103_h : PiOk (fun x => (eval8 x 627 4649 4651 4657 4663 4673 4679 4691 4703)) 4649 4721 627 635 := eval8_ok 627 4649 4651 4657 4663 4673 4679 4691 4703 4721 rfl
private lemma piL_104_h : PiOk (fun x => (eval8 x 635 4721 4723 4729 4733 4751 4759 4783 4787)) 4721 4789 635 643 := eval8_ok 635 4721 4723 4729 4733 4751 4759 4783 4787 4789 rfl
private lemma piF_105_h : PiOk piF_105 4513 4789 611 643 := pi_node (pi_node piL_101_h piL_102_h) (pi_node piL_103_h piL_104_h)
private lemma piF_106_h : PiOk piF_106 4231 4789 579 643 := pi_node piF_100_h piF_105_h
private lemma piF_107_h : PiOk piF_107 3767 4789 523 643 := pi_node piF_95_h piF_106_h
private lemma piL_108_h : PiOk (fun x => (eval8 x 643 4789 4793 4799 4801 4813 4817 4831 4861)) 4789 4871 643 651 := eval8_ok 643 4789 4793 4799 4801 4813 4817 4831 4861 4871 rfl
private lemma piL_109_h : PiOk (fun x => (eval8 x 651 4871 4877 4889 4903 4909 4919 4931 4933)) 4871 4937 651 659 := eval8_ok 651 4871 4877 4889 4903 4909 4919 4931 4933 4937 rfl
private lemma piL_110_h : PiOk (fun x => (eval8 x 659 4937 4943 4951 4957 4967 4969 4973 4987)) 4937 4993 659 667 := eval8_ok 659 4937 4943 4951 4957 4967 4969 4973 4987 4993 rfl
private lemma piL_111_h : PiOk (fun x => (eval8 x 667 4993 4999 5003 5009 5011 5021 5023 5039)) 4993 5051 667 675 := eval8_ok 667 4993 4999 5003 5009 5011 5021 5023 5039 5051 rfl
private lemma piL_112_h : PiOk (fun x => (eval8 x 675 5051 5059 5077 5081 5087 5099 5101 5107)) 5051 5113 675 683 := eval8_ok 675 5051 5059 5077 5081 5087 5099 5101 5107 5113 rfl
private lemma piL_113_h : PiOk (fun x => (eval8 x 683 5113 5119 5147 5153 5167 5171 5179 5189)) 5113 5197 683 691 := eval8_ok 683 5113 5119 5147 5153 5167 5171 5179 5189 5197 rfl
private lemma piL_114_h : PiOk (fun x => (eval8 x 691 5197 5209 5227 5231 5233 5237 5261 5273)) 5197 5279 691 699 := eval8_ok 691 5197 5209 5227 5231 5233 5237 5261 5273 5279 rfl
private lemma piF_115_h : PiOk piF_115 4993 5279 667 699 := pi_node (pi_node piL_111_h piL_112_h) (pi_node piL_113_h piL_114_h)
private lemma piF_116_h : PiOk piF_116 4789 5279 643 699 := pi_node (pi_node piL_108_h (pi_node piL_109_h piL_110_h)) piF_115_h
private lemma piL_117_h : PiOk (fun x => (eval8 x 699 5279 5281 5297 5303 5309 5323 5333 5347)) 5279 5351 699 707 := eval8_ok 699 5279 5281 5297 5303 5309 5323 5333 5347 5351 rfl
private lemma piL_118_h : PiOk (fun x => (eval8 x 707 5351 5381 5387 5393 5399 5407 5413 5417)) 5351 5419 707 715 := eval8_ok 707 5351 5381 5387 5393 5399 5407 5413 5417 5419 rfl
private lemma piL_119_h : PiOk (fun x => (eval8 x 715 5419 5431 5437 5441 5443 5449 5471 5477)) 5419 5479 715 723 := eval8_ok 715 5419 5431 5437 5441 5443 5449 5471 5477 5479 rfl
private lemma piL_120_h : PiOk (fun x => (eval8 x 723 5479 5483 5501 5503 5507 5519 5521 5527)) 5479 5531 723 731 := eval8_ok 723 5479 5483 5501 5503 5507 5519 5521 5527 5531 rfl
private lemma piF_121_h : PiOk piF_121 5279 5531 699 731 := pi_node (pi_node piL_117_h piL_118_h) (pi_node piL_119_h piL_120_h)
private lemma piL_122_h : PiOk (fun x => (eval8 x 731 5531 5557 5563 5569 5573 5581 5591 5623)) 5531 5639 731 739 := eval8_ok 731 5531 5557 5563 5569 5573 5581 5591 5623 5639 rfl
private lemma piL_123_h : PiOk (fun x => (eval8 x 739 5639 5641 5647 5651 5653 5657 5659 5669)) 5639 5683 739 747 := eval8_ok 739 5639 5641 5647 5651 5653 5657 5659 5669 5683 rfl
private lemma piL_124_h : PiOk (fun x => (eval8 x 747 5683 5689 5693 5701 5711 5717 5737 5741)) 5683 5743 747 755 := eval8_ok 747 5683 5689 5693 5701 5711 5717 5737 5741 5743 rfl
private lemma piL_125_h : PiOk (fun x => (eval8 x 755 5743 5749 5779 5783 5791 5801 5807 5813)) 5743 5821 755 763 := eval8_ok 755 5743 5749 5779 5783 5791 5801 5807 5813 5821 rfl
private lemma piF_126_h : PiOk piF_126 5531 5821 731 763 := pi_node (pi_node piL_122_h piL_123_h) (pi_node piL_124_h piL_125_h)
private lemma piF_127_h : PiOk piF_127 5279 5821 699 763 := pi_node piF_121_h piF_126_h
private lemma piF_128_h : PiOk piF_128 4789 5821 643 763 := pi_node piF_116_h piF_127_h
private lemma piF_129_h : PiOk piF_129 3767 5821 523 763 := pi_node piF_107_h piF_128_h
private lemma piL_130_h : PiOk (fun x => (eval8 x 763 5821 5827 5839 5843 5849 5851 5857 5861)) 5821 5867 763 771 := eval8_ok 763 5821 5827 5839 5843 5849 5851 5857 5861 5867 rfl
private lemma piL_131_h : PiOk (fun x => (eval8 x 771 5867 5869 5879 5881 5897 5903 5923 5927)) 5867 5939 771 779 := eval8_ok 771 5867 5869 5879 5881 5897 5903 5923 5927 5939 rfl
private lemma piL_132_h : PiOk (fun x => (eval8 x 779 5939 5953 5981 5987 6007 6011 6029 6037)) 5939 6043 779 787 := eval8_ok 779 5939 5953 5981 5987 6007 6011 6029 6037 6043 rfl
private lemma piL_133_h : PiOk (fun x => (eval8 x 787 6043 6047 6053 6067 6073 6079 6089 6091)) 6043 6101 787 795 := eval8_ok 787 6043 6047 6053 6067 6073 6079 6089 6091 6101 rfl
private lemma piL_134_h : PiOk (fun x => (eval8 x 795 6101 6113 6121 6131 6133 6143 6151 6163)) 6101 6173 795 803 := eval8_ok 795 6101 6113 6121 6131 6133 6143 6151 6163 6173 rfl
private lemma piL_135_h : PiOk (fun x => (eval8 x 803 6173 6197 6199 6203 6211 6217 6221 6229)) 6173 6247 803 811 := eval8_ok 803 6173 6197 6199 6203 6211 6217 6221 6229 6247 rfl
private lemma piL_136_h : PiOk (fun x => (eval8 x 811 6247 6257 6263 6269 6271 6277 6287 6299)) 6247 6301 811 819 := eval8_ok 811 6247 6257 6263 6269 6271 6277 6287 6299 6301 rfl
private lemma piF_137_h : PiOk piF_137 6043 6301 787 819 := pi_node (pi_node piL_133_h piL_134_h) (pi_node piL_135_h piL_136_h)
private lemma piF_138_h : PiOk piF_138 5821 6301 763 819 := pi_node (pi_node piL_130_h (pi_node piL_131_h piL_132_h)) piF_137_h
private lemma piL_139_h : PiOk (fun x => (eval8 x 819 6301 6311 6317 6323 6329 6337 6343 6353)) 6301 6359 819 827 := eval8_ok 819 6301 6311 6317 6323 6329 6337 6343 6353 6359 rfl
private lemma piL_140_h : PiOk (fun x => (eval8 x 827 6359 6361 6367 6373 6379 6389 6397 6421)) 6359 6427 827 835 := eval8_ok 827 6359 6361 6367 6373 6379 6389 6397 6421 6427 rfl
private lemma piL_141_h : PiOk (fun x => (eval8 x 835 6427 6449 6451 6469 6473 6481 6491 6521)) 6427 6529 835 843 := eval8_ok 835 6427 6449 6451 6469 6473 6481 6491 6521 6529 rfl
private lemma piL_142_h : PiOk (fun x => (eval8 x 843 6529 6547 6551 6553 6563 6569 6571 6577)) 6529 6581 843 851 := eval8_ok 843 6529 6547 6551 6553 6563 6569 6571 6577 6581 rfl
private lemma piF_143_h : PiOk piF_143 6301 6581 819 851 := pi_node (pi_node piL_139_h piL_140_h) (pi_node piL_141_h piL_142_h)
private lemma piL_144_h : PiOk (fun x => (eval8 x 851 6581 6599 6607 6619 6637 6653 6659 6661)) 6581 6673 851 859 := eval8_ok 851 6581 6599 6607 6619 6637 6653 6659 6661 6673 rfl
private lemma piL_145_h : PiOk (fun x => (eval8 x 859 6673 6679 6689 6691 6701 6703 6709 6719)) 6673 6733 859 867 := eval8_ok 859 6673 6679 6689 6691 6701 6703 6709 6719 6733 rfl
private lemma piL_146_h : PiOk (fun x => (eval8 x 867 6733 6737 6761 6763 6779 6781 6791 6793)) 6733 6803 867 875 := eval8_ok 867 6733 6737 6761 6763 6779 6781 6791 6793 6803 rfl
private lemma piL_147_h : PiOk (fun x => (eval8 x 875 6803 6823 6827 6829 6833 6841 6857 6863)) 6803 6869 875 883 := eval8_ok 875 6803 6823 6827 6829 6833 6841 6857 6863 6869 rfl
private lemma piF_148_h : PiOk piF_148 6581 6869 851 883 := pi_node (pi_node piL_144_h piL_145_h) (pi_node piL_146_h piL_147_h)
private lemma piF_149_h : PiOk piF_149 6301 6869 819 883 := pi_node piF_143_h piF_148_h
private lemma piF_150_h : PiOk piF_150 5821 6869 763 883 := pi_node piF_138_h piF_149_h
private lemma piL_151_h : PiOk (fun x => (eval8 x 883 6869 6871 6883 6899 6907 6911 6917 6947)) 6869 6949 883 891 := eval8_ok 883 6869 6871 6883 6899 6907 6911 6917 6947 6949 rfl
private lemma piL_152_h : PiOk (fun x => (eval8 x 891 6949 6959 6961 6967 6971 6977 6983 6991)) 6949 6997 891 899 := eval8_ok 891 6949 6959 6961 6967 6971 6977 6983 6991 6997 rfl
private lemma piL_153_h : PiOk (fun x => (eval8 x 899 6997 7001 7013 7019 7027 7039 7043 7057)) 6997 7069 899 907 := eval8_ok 899 6997 7001 7013 7019 7027 7039 7043 7057 7069 rfl
private lemma piL_154_h : PiOk (fun x => (eval8 x 907 7069 7079 7103 7109 7121 7127 7129 7151)) 7069 7159 907 915 := eval8_ok 907 7069 7079 7103 7109 7121 7127 7129 7151 7159 rfl
private lemma piF_155_h : PiOk piF_155 6869 7159 883 915 := pi_node (pi_node piL_151_h piL_152_h) (pi_node piL_153_h piL_154_h)
private lemma piL_156_h : PiOk (fun x => (eval8 x 915 7159 7177 7187 7193 7207 7211 7213 7219)) 7159 7229 915 923 := eval8_ok 915 7159 7177 7187 7193 7207 7211 7213 7219 7229 rfl
private lemma piL_157_h : PiOk (fun x => (eval8 x 923 7229 7237 7243 7247 7253 7283 7297 7307)) 7229 7309 923 931 := eval8_ok 923 7229 7237 7243 7247 7253 7283 7297 7307 7309 rfl
private lemma piL_158_h : PiOk (fun x => (eval8 x 931 7309 7321 7331 7333 7349 7351 7369 7393)) 7309 7411 931 939 := eval8_ok 931 7309 7321 7331 7333 7349 7351 7369 7393 7411 rfl
private lemma piL_159_h : PiOk (fun x => (eval8 x 939 7411 7417 7433 7451 7457 7459 7477 7481)) 7411 7487 939 947 := eval8_ok 939 7411 7417 7433 7451 7457 7459 7477 7481 7487 rfl
private lemma piF_160_h : PiOk piF_160 7159 7487 915 947 := pi_node (pi_node piL_156_h piL_157_h) (pi_node piL_158_h piL_159_h)
private lemma piF_161_h : PiOk piF_161 6869 7487 883 947 := pi_node piF_155_h piF_160_h
private lemma piL_162_h : PiOk (fun x => (eval8 x 947 7487 7489 7499 7507 7517 7523 7529 7537)) 7487 7541 947 955 := eval8_ok 947 7487 7489 7499 7507 7517 7523 7529 7537 7541 rfl
private lemma piL_163_h : PiOk (fun x => (eval8 x 955 7541 7547 7549 7559 7561 7573 7577 7583)) 7541 7589 955 963 := eval8_ok 955 7541 7547 7549 7559 7561 7573 7577 7583 7589 rfl
private lemma piL_164_h : PiOk (fun x => (eval8 x 963 7589 7591 7603 7607 7621 7639 7643 7649)) 7589 7669 963 971 := eval8_ok 963 7589 7591 7603 7607 7621 7639 7643 7649 7669 rfl
private lemma piL_165_h : PiOk (fun x => (eval8 x 971 7669 7673 7681 7687 7691 7699 7703 7717)) 7669 7723 971 979 := eval8_ok 971 7669 7673 7681 7687 7691 7699 7703 7717 7723 rfl
private lemma piF_166_h : PiOk piF_166 7487 7723 947 979 := pi_node (pi_node piL_162_h piL_163_h) (pi_node piL_164_h piL_165_h)
private lemma piL_167_h : PiOk (fun x => (eval8 x 979 7723 7727 7741 7753 7757 7759 7789 7793)) 7723 7817 979 987 := eval8_ok 979 7723 7727 7741 7753 7757 7759 7789 7793 7817 rfl
private lemma piL_168_h : PiOk (fun x => (eval8 x 987 7817 7823 7829 7841 7853 7867 7873 7877)) 7817 7879 987 995 := eval8_ok 987 7817 7823 7829 7841 7853 7867 7873 7877 7879 rfl
private lemma piL_169_h : PiOk (fun x => (eval8 x 995 7879 7883 7901 7907 7919 7927 7933 7937)) 7879 7949 995 1003 := eval8_ok 995 7879 7883 7901 7907 7919 7927 7933 7937 7949 rfl
private lemma piL_170_h : PiOk (fun x => (eval8 x 1003 7949 7951 7963 7993 8009 8011 8017 8039)) 7949 8053 1003 1011 := eval8_ok 1003 7949 7951 7963 7993 8009 8011 8017 8039 8053 rfl
private lemma piF_171_h : PiOk piF_171 7723 8053 979 1011 := pi_node (pi_node piL_167_h piL_168_h) (pi_node piL_169_h piL_170_h)
private lemma piF_172_h : PiOk piF_172 7487 8053 947 1011 := pi_node piF_166_h piF_171_h
private lemma piF_173_h : PiOk piF_173 6869 8053 883 1011 := pi_node piF_161_h piF_172_h
private lemma piF_174_h : PiOk piF_174 5821 8053 763 1011 := pi_node piF_150_h piF_173_h
private lemma piF_175_h : PiOk piF_175 3767 8053 523 1011 := pi_node piF_129_h piF_174_h
private lemma piF_176_h : PiOk piF_176 193 8053 43 1011 := pi_node piF_86_h piF_175_h
private lemma piL_177_h : PiOk (fun x => (eval8 x 1011 8053 8059 8069 8081 8087 8089 8093 8101)) 8053 8111 1011 1019 := eval8_ok 1011 8053 8059 8069 8081 8087 8089 8093 8101 8111 rfl
private lemma piL_178_h : PiOk (fun x => (eval8 x 1019 8111 8117 8123 8147 8161 8167 8171 8179)) 8111 8191 1019 1027 := eval8_ok 1019 8111 8117 8123 8147 8161 8167 8171 8179 8191 rfl
private lemma piL_179_h : PiOk (fun x => (eval8 x 1027 8191 8209 8219 8221 8231 8233 8237 8243)) 8191 8263 1027 1035 := eval8_ok 1027 8191 8209 8219 8221 8231 8233 8237 8243 8263 rfl
private lemma piL_180_h : PiOk (fun x => (eval8 x 1035 8263 8269 8273 8287 8291 8293 8297 8311)) 8263 8317 1035 1043 := eval8_ok 1035 8263 8269 8273 8287 8291 8293 8297 8311 8317 rfl
private lemma piL_181_h : PiOk (fun x => (eval8 x 1043 8317 8329 8353 8363 8369 8377 8387 8389)) 8317 8419 1043 1051 := eval8_ok 1043 8317 8329 8353 8363 8369 8377 8387 8389 8419 rfl
private lemma piL_182_h : PiOk (fun x => (eval8 x 1051 8419 8423 8429 8431 8443 8447 8461 8467)) 8419 8501 1051 1059 := eval8_ok 1051 8419 8423 8429 8431 8443 8447 8461 8467 8501 rfl
private lemma piL_183_h : PiOk (fun x => (eval8 x 1059 8501 8513 8521 8527 8537 8539 8543 8563)) 8501 8573 1059 1067 := eval8_ok 1059 8501 8513 8521 8527 8537 8539 8543 8563 8573 rfl
private lemma piF_184_h : PiOk piF_184 8263 8573 1035 1067 := pi_node (pi_node piL_180_h piL_181_h) (pi_node piL_182_h piL_183_h)
private lemma piF_185_h : PiOk piF_185 8053 8573 1011 1067 := pi_node (pi_node piL_177_h (pi_node piL_178_h piL_179_h)) piF_184_h
private lemma piL_186_h : PiOk (fun x => (eval8 x 1067 8573 8581 8597 8599 8609 8623 8627 8629)) 8573 8641 1067 1075 := eval8_ok 1067 8573 8581 8597 8599 8609 8623 8627 8629 8641 rfl
private lemma piL_187_h : PiOk (fun x => (eval8 x 1075 8641 8647 8663 8669 8677 8681 8689 8693)) 8641 8699 1075 1083 := eval8_ok 1075 8641 8647 8663 8669 8677 8681 8689 8693 8699 rfl
private lemma piL_188_h : PiOk (fun x => (eval8 x 1083 8699 8707 8713 8719 8731 8737 8741 8747)) 8699 8753 1083 1091 := eval8_ok 1083 8699 8707 8713 8719 8731 8737 8741 8747 8753 rfl
private lemma piL_189_h : PiOk (fun x => (eval8 x 1091 8753 8761 8779 8783 8803 8807 8819 8821)) 8753 8831 1091 1099 := eval8_ok 1091 8753 8761 8779 8783 8803 8807 8819 8821 8831 rfl
private lemma piF_190_h : PiOk piF_190 8573 8831 1067 1099 := pi_node (pi_node piL_186_h piL_187_h) (pi_node piL_188_h piL_189_h)
private lemma piL_191_h : PiOk (fun x => (eval8 x 1099 8831 8837 8839 8849 8861 8863 8867 8887)) 8831 8893 1099 1107 := eval8_ok 1099 8831 8837 8839 8849 8861 8863 8867 8887 8893 rfl
private lemma piL_192_h : PiOk (fun x => (eval8 x 1107 8893 8923 8929 8933 8941 8951 8963 8969)) 8893 8971 1107 1115 := eval8_ok 1107 8893 8923 8929 8933 8941 8951 8963 8969 8971 rfl
private lemma piL_193_h : PiOk (fun x => (eval8 x 1115 8971 8999 9001 9007 9011 9013 9029 9041)) 8971 9043 1115 1123 := eval8_ok 1115 8971 8999 9001 9007 9011 9013 9029 9041 9043 rfl
private lemma piL_194_h : PiOk (fun x => (eval8 x 1123 9043 9049 9059 9067 9091 9103 9109 9127)) 9043 9133 1123 1131 := eval8_ok 1123 9043 9049 9059 9067 9091 9103 9109 9127 9133 rfl
private lemma piF_195_h : PiOk piF_195 8831 9133 1099 1131 := pi_node (pi_node piL_191_h piL_192_h) (pi_node piL_193_h piL_194_h)
private lemma piF_196_h : PiOk piF_196 8573 9133 1067 1131 := pi_node piF_190_h piF_195_h
private lemma piF_197_h : PiOk piF_197 8053 9133 1011 1131 := pi_node piF_185_h piF_196_h
private lemma piL_198_h : PiOk (fun x => (eval8 x 1131 9133 9137 9151 9157 9161 9173 9181 9187)) 9133 9199 1131 1139 := eval8_ok 1131 9133 9137 9151 9157 9161 9173 9181 9187 9199 rfl
private lemma piL_199_h : PiOk (fun x => (eval8 x 1139 9199 9203 9209 9221 9227 9239 9241 9257)) 9199 9277 1139 1147 := eval8_ok 1139 9199 9203 9209 9221 9227 9239 9241 9257 9277 rfl
private lemma piL_200_h : PiOk (fun x => (eval8 x 1147 9277 9281 9283 9293 9311 9319 9323 9337)) 9277 9341 1147 1155 := eval8_ok 1147 9277 9281 9283 9293 9311 9319 9323 9337 9341 rfl
private lemma piL_201_h : PiOk (fun x => (eval8 x 1155 9341 9343 9349 9371 9377 9391 9397 9403)) 9341 9413 1155 1163 := eval8_ok 1155 9341 9343 9349 9371 9377 9391 9397 9403 9413 rfl
private lemma piL_202_h : PiOk (fun x => (eval8 x 1163 9413 9419 9421 9431 9433 9437 9439 9461)) 9413 9463 1163 1171 := eval8_ok 1163 9413 9419 9421 9431 9433 9437 9439 9461 9463 rfl
private lemma piL_203_h : PiOk (fun x => (eval8 x 1171 9463 9467 9473 9479 9491 9497 9511 9521)) 9463 9533 1171 1179 := eval8_ok 1171 9463 9467 9473 9479 9491 9497 9511 9521 9533 rfl
private lemma piL_204_h : PiOk (fun x => (eval8 x 1179 9533 9539 9547 9551 9587 9601 9613 9619)) 9533 9623 1179 1187 := eval8_ok 1179 9533 9539 9547 9551 9587 9601 9613 9619 9623 rfl
private lemma piF_205_h : PiOk piF_205 9341 9623 1155 1187 := pi_node (pi_node piL_201_h piL_202_h) (pi_node piL_203_h piL_204_h)
private lemma piF_206_h : PiOk piF_206 9133 9623 1131 1187 := pi_node (pi_node piL_198_h (pi_node piL_199_h piL_200_h)) piF_205_h
private lemma piL_207_h : PiOk (fun x => (eval8 x 1187 9623 9629 9631 9643 9649 9661 9677 9679)) 9623 9689 1187 1195 := eval8_ok 1187 9623 9629 9631 9643 9649 9661 9677 9679 9689 rfl
private lemma piL_208_h : PiOk (fun x => (eval8 x 1195 9689 9697 9719 9721 9733 9739 9743 9749)) 9689 9767 1195 1203 := eval8_ok 1195 9689 9697 9719 9721 9733 9739 9743 9749 9767 rfl
private lemma piL_209_h : PiOk (fun x => (eval8 x 1203 9767 9769 9781 9787 9791 9803 9811 9817)) 9767 9829 1203 1211 := eval8_ok 1203 9767 9769 9781 9787 9791 9803 9811 9817 9829 rfl
private lemma piL_210_h : PiOk (fun x => (eval8 x 1211 9829 9833 9839 9851 9857 9859 9871 9883)) 9829 9887 1211 1219 := eval8_ok 1211 9829 9833 9839 9851 9857 9859 9871 9883 9887 rfl
private lemma piF_211_h : PiOk piF_211 9623 9887 1187 1219 := pi_node (pi_node piL_207_h piL_208_h) (pi_node piL_209_h piL_210_h)
private lemma piL_212_h : PiOk (fun x => (eval8 x 1219 9887 9901 9907 9923 9929 9931 9941 9949)) 9887 9967 1219 1227 := eval8_ok 1219 9887 9901 9907 9923 9929 9931 9941 9949 9967 rfl
private lemma piL_213_h : PiOk (fun x => (eval8 x 1227 9967 9973 10007 10009 10037 10039 10061 10067)) 9967 10069 1227 1235 := eval8_ok 1227 9967 9973 10007 10009 10037 10039 10061 10067 10069 rfl
private lemma piL_214_h : PiOk (fun x => (eval8 x 1235 10069 10079 10091 10093 10099 10103 10111 10133)) 10069 10139 1235 1243 := eval8_ok 1235 10069 10079 10091 10093 10099 10103 10111 10133 10139 rfl
private lemma piL_215_h : PiOk (fun x => (eval8 x 1243 10139 10141 10151 10159 10163 10169 10177 10181)) 10139 10193 1243 1251 := eval8_ok 1243 10139 10141 10151 10159 10163 10169 10177 10181 10193 rfl
private lemma piF_216_h : PiOk piF_216 9887 10193 1219 1251 := pi_node (pi_node piL_212_h piL_213_h) (pi_node piL_214_h piL_215_h)
private lemma piF_217_h : PiOk piF_217 9623 10193 1187 1251 := pi_node piF_211_h piF_216_h
private lemma piF_218_h : PiOk piF_218 9133 10193 1131 1251 := pi_node piF_206_h piF_217_h
private lemma piF_219_h : PiOk piF_219 8053 10193 1011 1251 := pi_node piF_197_h piF_218_h
private lemma piL_220_h : PiOk (fun x => (eval8 x 1251 10193 10211 10223 10243 10247 10253 10259 10267)) 10193 10271 1251 1259 := eval8_ok 1251 10193 10211 10223 10243 10247 10253 10259 10267 10271 rfl
private lemma piL_221_h : PiOk (fun x => (eval8 x 1259 10271 10273 10289 10301 10303 10313 10321 10331)) 10271 10333 1259 1267 := eval8_ok 1259 10271 10273 10289 10301 10303 10313 10321 10331 10333 rfl
private lemma piL_222_h : PiOk (fun x => (eval8 x 1267 10333 10337 10343 10357 10369 10391 10399 10427)) 10333 10429 1267 1275 := eval8_ok 1267 10333 10337 10343 10357 10369 10391 10399 10427 10429 rfl
private lemma piL_223_h : PiOk (fun x => (eval8 x 1275 10429 10433 10453 10457 10459 10463 10477 10487)) 10429 10499 1275 1283 := eval8_ok 1275 10429 10433 10453 10457 10459 10463 10477 10487 10499 rfl
private lemma piL_224_h : PiOk (fun x => (eval8 x 1283 10499 10501 10513 10529 10531 10559 10567 10589)) 10499 10597 1283 1291 := eval8_ok 1283 10499 10501 10513 10529 10531 10559 10567 10589 10597 rfl
private lemma piL_225_h : PiOk (fun x => (eval8 x 1291 10597 10601 10607 10613 10627 10631 10639 10651)) 10597 10657 1291 1299 := eval8_ok 1291 10597 10601 10607 10613 10627 10631 10639 10651 10657 rfl
private lemma piL_226_h : PiOk (fun x => (eval8 x 1299 10657 10663 10667 10687 10691 10709 10711 10723)) 10657 10729 1299 1307 := eval8_ok 1299 10657 10663 10667 10687 10691 10709 10711 10723 10729 rfl
private lemma piF_227_h : PiOk piF_227 10429 10729 1275 1307 := pi_node (pi_node piL_223_h piL_224_h) (pi_node piL_225_h piL_226_h)
private lemma piF_228_h : PiOk piF_228 10193 10729 1251 1307 := pi_node (pi_node piL_220_h (pi_node piL_221_h piL_222_h)) piF_227_h
private lemma piL_229_h : PiOk (fun x => (eval8 x 1307 10729 10733 10739 10753 10771 10781 10789 10799)) 10729 10831 1307 1315 := eval8_ok 1307 10729 10733 10739 10753 10771 10781 10789 10799 10831 rfl
private lemma piL_230_h : PiOk (fun x => (eval8 x 1315 10831 10837 10847 10853 10859 10861 10867 10883)) 10831 10889 1315 1323 := eval8_ok 1315 10831 10837 10847 10853 10859 10861 10867 10883 10889 rfl
private lemma piL_231_h : PiOk (fun x => (eval8 x 1323 10889 10891 10903 10909 10937 10939 10949 10957)) 10889 10973 1323 1331 := eval8_ok 1323 10889 10891 10903 10909 10937 10939 10949 10957 10973 rfl
private lemma piL_232_h : PiOk (fun x => (eval8 x 1331 10973 10979 10987 10993 11003 11027 11047 11057)) 10973 11059 1331 1339 := eval8_ok 1331 10973 10979 10987 10993 11003 11027 11047 11057 11059 rfl
private lemma piF_233_h : PiOk piF_233 10729 11059 1307 1339 := pi_node (pi_node piL_229_h piL_230_h) (pi_node piL_231_h piL_232_h)
private lemma piL_234_h : PiOk (fun x => (eval8 x 1339 11059 11069 11071 11083 11087 11093 11113 11117)) 11059 11119 1339 1347 := eval8_ok 1339 11059 11069 11071 11083 11087 11093 11113 11117 11119 rfl
private lemma piL_235_h : PiOk (fun x => (eval8 x 1347 11119 11131 11149 11159 11161 11171 11173 11177)) 11119 11197 1347 1355 := eval8_ok 1347 11119 11131 11149 11159 11161 11171 11173 11177 11197 rfl
private lemma piL_236_h : PiOk (fun x => (eval8 x 1355 11197 11213 11239 11243 11251 11257 11261 11273)) 11197 11279 1355 1363 := eval8_ok 1355 11197 11213 11239 11243 11251 11257 11261 11273 11279 rfl
private lemma piL_237_h : PiOk (fun x => (eval8 x 1363 11279 11287 11299 11311 11317 11321 11329 11351)) 11279 11353 1363 1371 := eval8_ok 1363 11279 11287 11299 11311 11317 11321 11329 11351 11353 rfl
private lemma piF_238_h : PiOk piF_238 11059 11353 1339 1371 := pi_node (pi_node piL_234_h piL_235_h) (pi_node piL_236_h piL_237_h)
private lemma piF_239_h : PiOk piF_239 10729 11353 1307 1371 := pi_node piF_233_h piF_238_h
private lemma piF_240_h : PiOk piF_240 10193 11353 1251 1371 := pi_node piF_228_h piF_239_h
private lemma piL_241_h : PiOk (fun x => (eval8 x 1371 11353 11369 11383 11393 11399 11411 11423 11437)) 11353 11443 1371 1379 := eval8_ok 1371 11353 11369 11383 11393 11399 11411 11423 11437 11443 rfl
private lemma piL_242_h : PiOk (fun x => (eval8 x 1379 11443 11447 11467 11471 11483 11489 11491 11497)) 11443 11503 1379 1387 := eval8_ok 1379 11443 11447 11467 11471 11483 11489 11491 11497 11503 rfl
private lemma piL_243_h : PiOk (fun x => (eval8 x 1387 11503 11519 11527 11549 11551 11579 11587 11593)) 11503 11597 1387 1395 := eval8_ok 1387 11503 11519 11527 11549 11551 11579 11587 11593 11597 rfl
private lemma piL_244_h : PiOk (fun x => (eval8 x 1395 11597 11617 11621 11633 11657 11677 11681 11689)) 11597 11699 1395 1403 := eval8_ok 1395 11597 11617 11621 11633 11657 11677 11681 11689 11699 rfl
private lemma piL_245_h : PiOk (fun x => (eval8 x 1403 11699 11701 11717 11719 11731 11743 11777 11779)) 11699 11783 1403 1411 := eval8_ok 1403 11699 11701 11717 11719 11731 11743 11777 11779 11783 rfl
private lemma piL_246_h : PiOk (fun x => (eval8 x 1411 11783 11789 11801 11807 11813 11821 11827 11831)) 11783 11833 1411 1419 := eval8_ok 1411 11783 11789 11801 11807 11813 11821 11827 11831 11833 rfl
private lemma piL_247_h : PiOk (fun x => (eval8 x 1419 11833 11839 11863 11867 11887 11897 11903 11909)) 11833 11923 1419 1427 := eval8_ok 1419 11833 11839 11863 11867 11887 11897 11903 11909 11923 rfl
private lemma piF_248_h : PiOk piF_248 11597 11923 1395 1427 := pi_node (pi_node piL_244_h piL_245_h) (pi_node piL_246_h piL_247_h)
private lemma piF_249_h : PiOk piF_249 11353 11923 1371 1427 := pi_node (pi_node piL_241_h (pi_node piL_242_h piL_243_h)) piF_248_h
private lemma piL_250_h : PiOk (fun x => (eval8 x 1427 11923 11927 11933 11939 11941 11953 11959 11969)) 11923 11971 1427 1435 := eval8_ok 1427 11923 11927 11933 11939 11941 11953 11959 11969 11971 rfl
private lemma piL_251_h : PiOk (fun x => (eval8 x 1435 11971 11981 11987 12007 12011 12037 12041 12043)) 11971 12049 1435 1443 := eval8_ok 1435 11971 11981 11987 12007 12011 12037 12041 12043 12049 rfl
private lemma piL_252_h : PiOk (fun x => (eval8 x 1443 12049 12071 12073 12097 12101 12107 12109 12113)) 12049 12119 1443 1451 := eval8_ok 1443 12049 12071 12073 12097 12101 12107 12109 12113 12119 rfl
private lemma piL_253_h : PiOk (fun x => (eval8 x 1451 12119 12143 12149 12157 12161 12163 12197 12203)) 12119 12211 1451 1459 := eval8_ok 1451 12119 12143 12149 12157 12161 12163 12197 12203 12211 rfl
private lemma piF_254_h : PiOk piF_254 11923 12211 1427 1459 := pi_node (pi_node piL_250_h piL_251_h) (pi_node piL_252_h piL_253_h)
private lemma piL_255_h : PiOk (fun x => (eval8 x 1459 12211 12227 12239 12241 12251 12253 12263 12269)) 12211 12277 1459 1467 := eval8_ok 1459 12211 12227 12239 12241 12251 12253 12263 12269 12277 rfl
private lemma piL_256_h : PiOk (fun x => (eval8 x 1467 12277 12281 12289 12301 12323 12329 12343 12347)) 12277 12373 1467 1475 := eval8_ok 1467 12277 12281 12289 12301 12323 12329 12343 12347 12373 rfl
private lemma piL_257_h : PiOk (fun x => (eval8 x 1475 12373 12377 12379 12391 12401 12409 12413 12421)) 12373 12433 1475 1483 := eval8_ok 1475 12373 12377 12379 12391 12401 12409 12413 12421 12433 rfl
private lemma piL_258_h : PiOk (fun x => (eval8 x 1483 12433 12437 12451 12457 12473 12479 12487 12491)) 12433 12497 1483 1491 := eval8_ok 1483 12433 12437 12451 12457 12473 12479 12487 12491 12497 rfl
private lemma piF_259_h : PiOk piF_259 12211 12497 1459 1491 := pi_node (pi_node piL_255_h piL_256_h) (pi_node piL_257_h piL_258_h)
private lemma piF_260_h : PiOk piF_260 11923 12497 1427 1491 := pi_node piF_254_h piF_259_h
private lemma piF_261_h : PiOk piF_261 11353 12497 1371 1491 := pi_node piF_249_h piF_260_h
private lemma piF_262_h : PiOk piF_262 10193 12497 1251 1491 := pi_node piF_240_h piF_261_h
private lemma piF_263_h : PiOk piF_263 8053 12497 1011 1491 := pi_node piF_219_h piF_262_h
private lemma piL_264_h : PiOk (fun x => (eval8 x 1491 12497 12503 12511 12517 12527 12539 12541 12547)) 12497 12553 1491 1499 := eval8_ok 1491 12497 12503 12511 12517 12527 12539 12541 12547 12553 rfl
private lemma piL_265_h : PiOk (fun x => (eval8 x 1499 12553 12569 12577 12583 12589 12601 12611 12613)) 12553 12619 1499 1507 := eval8_ok 1499 12553 12569 12577 12583 12589 12601 12611 12613 12619 rfl
private lemma piL_266_h : PiOk (fun x => (eval8 x 1507 12619 12637 12641 12647 12653 12659 12671 12689)) 12619 12697 1507 1515 := eval8_ok 1507 12619 12637 12641 12647 12653 12659 12671 12689 12697 rfl
private lemma piL_267_h : PiOk (fun x => (eval8 x 1515 12697 12703 12713 12721 12739 12743 12757 12763)) 12697 12781 1515 1523 := eval8_ok 1515 12697 12703 12713 12721 12739 12743 12757 12763 12781 rfl
private lemma piL_268_h : PiOk (fun x => (eval8 x 1523 12781 12791 12799 12809 12821 12823 12829 12841)) 12781 12853 1523 1531 := eval8_ok 1523 12781 12791 12799 12809 12821 12823 12829 12841 12853 rfl
private lemma piL_269_h : PiOk (fun x => (eval8 x 1531 12853 12889 12893 12899 12907 12911 12917 12919)) 12853 12923 1531 1539 := eval8_ok 1531 12853 12889 12893 12899 12907 12911 12917 12919 12923 rfl
private lemma piL_270_h : PiOk (fun x => (eval8 x 1539 12923 12941 12953 12959 12967 12973 12979 12983)) 12923 13001 1539 1547 := eval8_ok 1539 12923 12941 12953 12959 12967 12973 12979 12983 13001 rfl
private lemma piF_271_h : PiOk piF_271 12697 13001 1515 1547 := pi_node (pi_node piL_267_h piL_268_h) (pi_node piL_269_h piL_270_h)
private lemma piF_272_h : PiOk piF_272 12497 13001 1491 1547 := pi_node (pi_node piL_264_h (pi_node piL_265_h piL_266_h)) piF_271_h
private lemma piL_273_h : PiOk (fun x => (eval8 x 1547 13001 13003 13007 13009 13033 13037 13043 13049)) 13001 13063 1547 1555 := eval8_ok 1547 13001 13003 13007 13009 13033 13037 13043 13049 13063 rfl
private lemma piL_274_h : PiOk (fun x => (eval8 x 1555 13063 13093 13099 13103 13109 13121 13127 13147)) 13063 13151 1555 1563 := eval8_ok 1555 13063 13093 13099 13103 13109 13121 13127 13147 13151 rfl
private lemma piL_275_h : PiOk (fun x => (eval8 x 1563 13151 13159 13163 13171 13177 13183 13187 13217)) 13151 13219 1563 1571 := eval8_ok 1563 13151 13159 13163 13171 13177 13183 13187 13217 13219 rfl
private lemma piL_276_h : PiOk (fun x => (eval8 x 1571 13219 13229 13241 13249 13259 13267 13291 13297)) 13219 13309 1571 1579 := eval8_ok 1571 13219 13229 13241 13249 13259 13267 13291 13297 13309 rfl
private lemma piF_277_h : PiOk piF_277 13001 13309 1547 1579 := pi_node (pi_node piL_273_h piL_274_h) (pi_node piL_275_h piL_276_h)
private lemma piL_278_h : PiOk (fun x => (eval8 x 1579 13309 13313 13327 13331 13337 13339 13367 13381)) 13309 13397 1579 1587 := eval8_ok 1579 13309 13313 13327 13331 13337 13339 13367 13381 13397 rfl
private lemma piL_279_h : PiOk (fun x => (eval8 x 1587 13397 13399 13411 13417 13421 13441 13451 13457)) 13397 13463 1587 1595 := eval8_ok 1587 13397 13399 13411 13417 13421 13441 13451 13457 13463 rfl
private lemma piL_280_h : PiOk (fun x => (eval8 x 1595 13463 13469 13477 13487 13499 13513 13523 13537)) 13463 13553 1595 1603 := eval8_ok 1595 13463 13469 13477 13487 13499 13513 13523 13537 13553 rfl
private lemma piL_281_h : PiOk (fun x => (eval8 x 1603 13553 13567 13577 13591 13597 13613 13619 13627)) 13553 13633 1603 1611 := eval8_ok 1603 13553 13567 13577 13591 13597 13613 13619 13627 13633 rfl
private lemma piF_282_h : PiOk piF_282 13309 13633 1579 1611 := pi_node (pi_node piL_278_h piL_279_h) (pi_node piL_280_h piL_281_h)
private lemma piF_283_h : PiOk piF_283 13001 13633 1547 1611 := pi_node piF_277_h piF_282_h
private lemma piF_284_h : PiOk piF_284 12497 13633 1491 1611 := pi_node piF_272_h piF_283_h
private lemma piL_285_h : PiOk (fun x => (eval8 x 1611 13633 13649 13669 13679 13681 13687 13691 13693)) 13633 13697 1611 1619 := eval8_ok 1611 13633 13649 13669 13679 13681 13687 13691 13693 13697 rfl
private lemma piL_286_h : PiOk (fun x => (eval8 x 1619 13697 13709 13711 13721 13723 13729 13751 13757)) 13697 13759 1619 1627 := eval8_ok 1619 13697 13709 13711 13721 13723 13729 13751 13757 13759 rfl
private lemma piL_287_h : PiOk (fun x => (eval8 x 1627 13759 13763 13781 13789 13799 13807 13829 13831)) 13759 13841 1627 1635 := eval8_ok 1627 13759 13763 13781 13789 13799 13807 13829 13831 13841 rfl
private lemma piL_288_h : PiOk (fun x => (eval8 x 1635 13841 13859 13873 13877 13879 13883 13901 13903)) 13841 13907 1635 1643 := eval8_ok 1635 13841 13859 13873 13877 13879 13883 13901 13903 13907 rfl
private lemma piL_289_h : PiOk (fun x => (eval8 x 1643 13907 13913 13921 13931 13933 13963 13967 13997)) 13907 13999 1643 1651 := eval8_ok 1643 13907 13913 13921 13931 13933 13963 13967 13997 13999 rfl
private lemma piL_290_h : PiOk (fun x => (eval8 x 1651 13999 14009 14011 14029 14033 14051 14057 14071)) 13999 14081 1651 1659 := eval8_ok 1651 13999 14009 14011 14029 14033 14051 14057 14071 14081 rfl
private lemma piL_291_h : PiOk (fun x => (eval8 x 1659 14081 14083 14087 14107 14143 14149 14153 14159)) 14081 14173 1659 1667 := eval8_ok 1659 14081 14083 14087 14107 14143 14149 14153 14159 14173 rfl
private lemma piF_292_h : PiOk piF_292 13841 14173 1635 1667 := pi_node (pi_node piL_288_h piL_289_h) (pi_node piL_290_h piL_291_h)
private lemma piF_293_h : PiOk piF_293 13633 14173 1611 1667 := pi_node (pi_node piL_285_h (pi_node piL_286_h piL_287_h)) piF_292_h
private lemma piL_294_h : PiOk (fun x => (eval8 x 1667 14173 14177 14197 14207 14221 14243 14249 14251)) 14173 14281 1667 1675 := eval8_ok 1667 14173 14177 14197 14207 14221 14243 14249 14251 14281 rfl
private lemma piL_295_h : PiOk (fun x => (eval8 x 1675 14281 14293 14303 14321 14323 14327 14341 14347)) 14281 14369 1675 1683 := eval8_ok 1675 14281 14293 14303 14321 14323 14327 14341 14347 14369 rfl
private lemma piL_296_h : PiOk (fun x => (eval8 x 1683 14369 14387 14389 14401 14407 14411 14419 14423)) 14369 14431 1683 1691 := eval8_ok 1683 14369 14387 14389 14401 14407 14411 14419 14423 14431 rfl
private lemma piL_297_h : PiOk (fun x => (eval8 x 1691 14431 14437 14447 14449 14461 14479 14489 14503)) 14431 14519 1691 1699 := eval8_ok 1691 14431 14437 14447 14449 14461 14479 14489 14503 14519 rfl
private lemma piF_298_h : PiOk piF_298 14173 14519 1667 1699 := pi_node (pi_node piL_294_h piL_295_h) (pi_node piL_296_h piL_297_h)
private lemma piL_299_h : PiOk (fun x => (eval8 x 1699 14519 14533 14537 14543 14549 14551 14557 14561)) 14519 14563 1699 1707 := eval8_ok 1699 14519 14533 14537 14543 14549 14551 14557 14561 14563 rfl
private lemma piL_300_h : PiOk (fun x => (eval8 x 1707 14563 14591 14593 14621 14627 14629 14633 14639)) 14563 14653 1707 1715 := eval8_ok 1707 14563 14591 14593 14621 14627 14629 14633 14639 14653 rfl
private lemma piL_301_h : PiOk (fun x => (eval8 x 1715 14653 14657 14669 14683 14699 14713 14717 14723)) 14653 14731 1715 1723 := eval8_ok 1715 14653 14657 14669 14683 14699 14713 14717 14723 14731 rfl
private lemma piL_302_h : PiOk (fun x => (eval8 x 1723 14731 14737 14741 14747 14753 14759 14767 14771)) 14731 14779 1723 1731 := eval8_ok 1723 14731 14737 14741 14747 14753 14759 14767 14771 14779 rfl
private lemma piF_303_h : PiOk piF_303 14519 14779 1699 1731 := pi_node (pi_node piL_299_h piL_300_h) (pi_node piL_301_h piL_302_h)
private lemma piF_304_h : PiOk piF_304 14173 14779 1667 1731 := pi_node piF_298_h piF_303_h
private lemma piF_305_h : PiOk piF_305 13633 14779 1611 1731 := pi_node piF_293_h piF_304_h
private lemma piF_306_h : PiOk piF_306 12497 14779 1491 1731 := pi_node piF_284_h piF_305_h
private lemma piL_307_h : PiOk (fun x => (eval8 x 1731 14779 14783 14797 14813 14821 14827 14831 14843)) 14779 14851 1731 1739 := eval8_ok 1731 14779 14783 14797 14813 14821 14827 14831 14843 14851 rfl
private lemma piL_308_h : PiOk (fun x => (eval8 x 1739 14851 14867 14869 14879 14887 14891 14897 14923)) 14851 14929 1739 1747 := eval8_ok 1739 14851 14867 14869 14879 14887 14891 14897 14923 14929 rfl
private lemma piL_309_h : PiOk (fun x => (eval8 x 1747 14929 14939 14947 14951 14957 14969 14983 15013)) 14929 15017 1747 1755 := eval8_ok 1747 14929 14939 14947 14951 14957 14969 14983 15013 15017 rfl
private lemma piL_310_h : PiOk (fun x => (eval8 x 1755 15017 15031 15053 15061 15073 15077 15083 15091)) 15017 15101 1755 1763 := eval8_ok 1755 15017 15031 15053 15061 15073 15077 15083 15091 15101 rfl
private lemma piL_311_h : PiOk (fun x => (eval8 x 1763 15101 15107 15121 15131 15137 15139 15149 15161)) 15101 15173 1763 1771 := eval8_ok 1763 15101 15107 15121 15131 15137 15139 15149 15161 15173 rfl
private lemma piL_312_h : PiOk (fun x => (eval8 x 1771 15173 15187 15193 15199 15217 15227 15233 15241)) 15173 15259 1771 1779 := eval8_ok 1771 15173 15187 15193 15199 15217 15227 15233 15241 15259 rfl
private lemma piL_313_h : PiOk (fun x => (eval8 x 1779 15259 15263 15269 15271 15277 15287 15289 15299)) 15259 15307 1779 1787 := eval8_ok 1779 15259 15263 15269 15271 15277 15287 15289 15299 15307 rfl
private lemma piF_314_h : PiOk piF_314 15017 15307 1755 1787 := pi_node (pi_node piL_310_h piL_311_h) (pi_node piL_312_h piL_313_h)
private lemma piF_315_h : PiOk piF_315 14779 15307 1731 1787 := pi_node (pi_node piL_307_h (pi_node piL_308_h piL_309_h)) piF_314_h
private lemma piL_316_h : PiOk (fun x => (eval8 x 1787 15307 15313 15319 15329 15331 15349 15359 15361)) 15307 15373 1787 1795 := eval8_ok 1787 15307 15313 15319 15329 15331 15349 15359 15361 15373 rfl
private lemma piL_317_h : PiOk (fun x => (eval8 x 1795 15373 15377 15383 15391 15401 15413 15427 15439)) 15373 15443 1795 1803 := eval8_ok 1795 15373 15377 15383 15391 15401 15413 15427 15439 15443 rfl
private lemma piL_318_h : PiOk (fun x => (eval8 x 1803 15443 15451 15461 15467 15473 15493 15497 15511)) 15443 15527 1803 1811 := eval8_ok 1803 15443 15451 15461 15467 15473 15493 15497 15511 15527 rfl
private lemma piL_319_h : PiOk (fun x => (eval8 x 1811 15527 15541 15551 15559 15569 15581 15583 15601)) 15527 15607 1811 1819 := eval8_ok 1811 15527 15541 15551 15559 15569 15581 15583 15601 15607 rfl
private lemma piF_320_h : PiOk piF_320 15307 15607 1787 1819 := pi_node (pi_node piL_316_h piL_317_h) (pi_node piL_318_h piL_319_h)
private lemma piL_321_h : PiOk (fun x => (eval8 x 1819 15607 15619 15629 15641 15643 15647 15649 15661)) 15607 15667 1819 1827 := eval8_ok 1819 15607 15619 15629 15641 15643 15647 15649 15661 15667 rfl
private lemma piL_322_h : PiOk (fun x => (eval8 x 1827 15667 15671 15679 15683 15727 15731 15733 15737)) 15667 15739 1827 1835 := eval8_ok 1827 15667 15671 15679 15683 15727 15731 15733 15737 15739 rfl
private lemma piL_323_h : PiOk (fun x => (eval8 x 1835 15739 15749 15761 15767 15773 15787 15791 15797)) 15739 15803 1835 1843 := eval8_ok 1835 15739 15749 15761 15767 15773 15787 15791 15797 15803 rfl
private lemma piL_324_h : PiOk (fun x => (eval8 x 1843 15803 15809 15817 15823 15859 15877 15881 15887)) 15803 15889 1843 1851 := eval8_ok 1843 15803 15809 15817 15823 15859 15877 15881 15887 15889 rfl
private lemma piF_325_h : PiOk piF_325 15607 15889 1819 1851 := pi_node (pi_node piL_321_h piL_322_h) (pi_node piL_323_h piL_324_h)
private lemma piF_326_h : PiOk piF_326 15307 15889 1787 1851 := pi_node piF_320_h piF_325_h
private lemma piF_327_h : PiOk piF_327 14779 15889 1731 1851 := pi_node piF_315_h piF_326_h
private lemma piL_328_h : PiOk (fun x => (eval8 x 1851 15889 15901 15907 15913 15919 15923 15937 15959)) 15889 15971 1851 1859 := eval8_ok 1851 15889 15901 15907 15913 15919 15923 15937 15959 15971 rfl
private lemma piL_329_h : PiOk (fun x => (eval8 x 1859 15971 15973 15991 16001 16007 16033 16057 16061)) 15971 16063 1859 1867 := eval8_ok 1859 15971 15973 15991 16001 16007 16033 16057 16061 16063 rfl
private lemma piL_330_h : PiOk (fun x => (eval8 x 1867 16063 16067 16069 16073 16087 16091 16097 16103)) 16063 16111 1867 1875 := eval8_ok 1867 16063 16067 16069 16073 16087 16091 16097 16103 16111 rfl
private lemma piL_331_h : PiOk (fun x => (eval8 x 1875 16111 16127 16139 16141 16183 16187 16189 16193)) 16111 16217 1875 1883 := eval8_ok 1875 16111 16127 16139 16141 16183 16187 16189 16193 16217 rfl
private lemma piF_332_h : PiOk piF_332 15889 16217 1851 1883 := pi_node (pi_node piL_328_h piL_329_h) (pi_node piL_330_h piL_331_h)
private lemma piL_333_h : PiOk (fun x => (eval8 x 1883 16217 16223 16229 16231 16249 16253 16267 16273)) 16217 16301 1883 1891 := eval8_ok 1883 16217 16223 16229 16231 16249 16253 16267 16273 16301 rfl
private lemma piL_334_h : PiOk (fun x => (eval8 x 1891 16301 16319 16333 16339 16349 16361 16363 16369)) 16301 16381 1891 1899 := eval8_ok 1891 16301 16319 16333 16339 16349 16361 16363 16369 16381 rfl
private lemma piL_335_h : PiOk (fun x => (eval8 x 1899 16381 16411 16417 16421 16427 16433 16447 16451)) 16381 16453 1899 1907 := eval8_ok 1899 16381 16411 16417 16421 16427 16433 16447 16451 16453 rfl
private lemma piL_336_h : PiOk (fun x => (eval8 x 1907 16453 16477 16481 16487 16493 16519 16529 16547)) 16453 16553 1907 1915 := eval8_ok 1907 16453 16477 16481 16487 16493 16519 16529 16547 16553 rfl
private lemma piF_337_h : PiOk piF_337 16217 16553 1883 1915 := pi_node (pi_node piL_333_h piL_334_h) (pi_node piL_335_h piL_336_h)
private lemma piF_338_h : PiOk piF_338 15889 16553 1851 1915 := pi_node piF_332_h piF_337_h
private lemma piL_339_h : PiOk (fun x => (eval8 x 1915 16553 16561 16567 16573 16603 16607 16619 16631)) 16553 16633 1915 1923 := eval8_ok 1915 16553 16561 16567 16573 16603 16607 16619 16631 16633 rfl
private lemma piL_340_h : PiOk (fun x => (eval8 x 1923 16633 16649 16651 16657 16661 16673 16691 16693)) 16633 16699 1923 1931 := eval8_ok 1923 16633 16649 16651 16657 16661 16673 16691 16693 16699 rfl
private lemma piL_341_h : PiOk (fun x => (eval8 x 1931 16699 16703 16729 16741 16747 16759 16763 16787)) 16699 16811 1931 1939 := eval8_ok 1931 16699 16703 16729 16741 16747 16759 16763 16787 16811 rfl
private lemma piL_342_h : PiOk (fun x => (eval8 x 1939 16811 16823 16829 16831 16843 16871 16879 16883)) 16811 16889 1939 1947 := eval8_ok 1939 16811 16823 16829 16831 16843 16871 16879 16883 16889 rfl
private lemma piF_343_h : PiOk piF_343 16553 16889 1915 1947 := pi_node (pi_node piL_339_h piL_340_h) (pi_node piL_341_h piL_342_h)
private lemma piL_344_h : PiOk (fun x => (eval8 x 1947 16889 16901 16903 16921 16927 16931 16937 16943)) 16889 16963 1947 1955 := eval8_ok 1947 16889 16901 16903 16921 16927 16931 16937 16943 16963 rfl
private lemma piL_345_h : PiOk (fun x => (eval8 x 1955 16963 16979 16981 16987 16993 17011 17021 17027)) 16963 17029 1955 1963 := eval8_ok 1955 16963 16979 16981 16987 16993 17011 17021 17027 17029 rfl
private lemma piL_346_h : PiOk (fun x => (eval8 x 1963 17029 17033 17041 17047 17053 17077 17093 17099)) 17029 17107 1963 1971 := eval8_ok 1963 17029 17033 17041 17047 17053 17077 17093 17099 17107 rfl
private lemma piL_347_h : PiOk (fun x => (eval8 x 1971 17107 17117 17123 17137 17159 17167 17183 17189)) 17107 17191 1971 1979 := eval8_ok 1971 17107 17117 17123 17137 17159 17167 17183 17189 17191 rfl
private lemma piF_348_h : PiOk piF_348 16889 17191 1947 1979 := pi_node (pi_node piL_344_h piL_345_h) (pi_node piL_346_h piL_347_h)
private lemma piF_349_h : PiOk piF_349 16553 17191 1915 1979 := pi_node piF_343_h piF_348_h
private lemma piF_350_h : PiOk piF_350 15889 17191 1851 1979 := pi_node piF_338_h piF_349_h
private lemma piF_351_h : PiOk piF_351 14779 17191 1731 1979 := pi_node piF_327_h piF_350_h
private lemma piF_352_h : PiOk piF_352 12497 17191 1491 1979 := pi_node piF_306_h piF_351_h
private lemma piF_353_h : PiOk piF_353 8053 17191 1011 1979 := pi_node piF_263_h piF_352_h
private lemma piF_354_h : PiOk piF_354 193 17191 43 1979 := pi_node piF_176_h piF_353_h
private lemma piL_355_h : PiOk (fun x => (eval8 x 1979 17191 17203 17207 17209 17231 17239 17257 17291)) 17191 17293 1979 1987 := eval8_ok 1979 17191 17203 17207 17209 17231 17239 17257 17291 17293 rfl
private lemma piL_356_h : PiOk (fun x => (eval8 x 1987 17293 17299 17317 17321 17327 17333 17341 17351)) 17293 17359 1987 1995 := eval8_ok 1987 17293 17299 17317 17321 17327 17333 17341 17351 17359 rfl
private lemma piL_357_h : PiOk (fun x => (eval8 x 1995 17359 17377 17383 17387 17389 17393 17401 17417)) 17359 17419 1995 2003 := eval8_ok 1995 17359 17377 17383 17387 17389 17393 17401 17417 17419 rfl
private lemma piL_358_h : PiOk (fun x => (eval8 x 2003 17419 17431 17443 17449 17467 17471 17477 17483)) 17419 17489 2003 2011 := eval8_ok 2003 17419 17431 17443 17449 17467 17471 17477 17483 17489 rfl
private lemma piL_359_h : PiOk (fun x => (eval8 x 2011 17489 17491 17497 17509 17519 17539 17551 17569)) 17489 17573 2011 2019 := eval8_ok 2011 17489 17491 17497 17509 17519 17539 17551 17569 17573 rfl
private lemma piL_360_h : PiOk (fun x => (eval8 x 2019 17573 17579 17581 17597 17599 17609 17623 17627)) 17573 17657 2019 2027 := eval8_ok 2019 17573 17579 17581 17597 17599 17609 17623 17627 17657 rfl
private lemma piL_361_h : PiOk (fun x => (eval8 x 2027 17657 17659 17669 17681 17683 17707 17713 17729)) 17657 17737 2027 2035 := eval8_ok 2027 17657 17659 17669 17681 17683 17707 17713 17729 17737 rfl
private lemma piF_362_h : PiOk piF_362 17419 17737 2003 2035 := pi_node (pi_node piL_358_h piL_359_h) (pi_node piL_360_h piL_361_h)
private lemma piF_363_h : PiOk piF_363 17191 17737 1979 2035 := pi_node (pi_node piL_355_h (pi_node piL_356_h piL_357_h)) piF_362_h
private lemma piL_364_h : PiOk (fun x => (eval8 x 2035 17737 17747 17749 17761 17783 17789 17791 17807)) 17737 17827 2035 2043 := eval8_ok 2035 17737 17747 17749 17761 17783 17789 17791 17807 17827 rfl
private lemma piL_365_h : PiOk (fun x => (eval8 x 2043 17827 17837 17839 17851 17863 17881 17891 17903)) 17827 17909 2043 2051 := eval8_ok 2043 17827 17837 17839 17851 17863 17881 17891 17903 17909 rfl
private lemma piL_366_h : PiOk (fun x => (eval8 x 2051 17909 17911 17921 17923 17929 17939 17957 17959)) 17909 17971 2051 2059 := eval8_ok 2051 17909 17911 17921 17923 17929 17939 17957 17959 17971 rfl
private lemma piL_367_h : PiOk (fun x => (eval8 x 2059 17971 17977 17981 17987 17989 18013 18041 18043)) 17971 18047 2059 2067 := eval8_ok 2059 17971 17977 17981 17987 17989 18013 18041 18043 18047 rfl
private lemma piF_368_h : PiOk piF_368 17737 18047 2035 2067 := pi_node (pi_node piL_364_h piL_365_h) (pi_node piL_366_h piL_367_h)
private lemma piL_369_h : PiOk (fun x => (eval8 x 2067 18047 18049 18059 18061 18077 18089 18097 18119)) 18047 18121 2067 2075 := eval8_ok 2067 18047 18049 18059 18061 18077 18089 18097 18119 18121 rfl
private lemma piL_370_h : PiOk (fun x => (eval8 x 2075 18121 18127 18131 18133 18143 18149 18169 18181)) 18121 18191 2075 2083 := eval8_ok 2075 18121 18127 18131 18133 18143 18149 18169 18181 18191 rfl
private lemma piL_371_h : PiOk (fun x => (eval8 x 2083 18191 18199 18211 18217 18223 18229 18233 18251)) 18191 18253 2083 2091 := eval8_ok 2083 18191 18199 18211 18217 18223 18229 18233 18251 18253 rfl
private lemma piL_372_h : PiOk (fun x => (eval8 x 2091 18253 18257 18269 18287 18289 18301 18307 18311)) 18253 18313 2091 2099 := eval8_ok 2091 18253 18257 18269 18287 18289 18301 18307 18311 18313 rfl
private lemma piF_373_h : PiOk piF_373 18047 18313 2067 2099 := pi_node (pi_node piL_369_h piL_370_h) (pi_node piL_371_h piL_372_h)
private lemma piF_374_h : PiOk piF_374 17737 18313 2035 2099 := pi_node piF_368_h piF_373_h
private lemma piF_375_h : PiOk piF_375 17191 18313 1979 2099 := pi_node piF_363_h piF_374_h
private lemma piL_376_h : PiOk (fun x => (eval8 x 2099 18313 18329 18341 18353 18367 18371 18379 18397)) 18313 18401 2099 2107 := eval8_ok 2099 18313 18329 18341 18353 18367 18371 18379 18397 18401 rfl
private lemma piL_377_h : PiOk (fun x => (eval8 x 2107 18401 18413 18427 18433 18439 18443 18451 18457)) 18401 18461 2107 2115 := eval8_ok 2107 18401 18413 18427 18433 18439 18443 18451 18457 18461 rfl
private lemma piL_378_h : PiOk (fun x => (eval8 x 2115 18461 18481 18493 18503 18517 18521 18523 18539)) 18461 18541 2115 2123 := eval8_ok 2115 18461 18481 18493 18503 18517 18521 18523 18539 18541 rfl
private lemma piL_379_h : PiOk (fun x => (eval8 x 2123 18541 18553 18583 18587 18593 18617 18637 18661)) 18541 18671 2123 2131 := eval8_ok 2123 18541 18553 18583 18587 18593 18617 18637 18661 18671 rfl
private lemma piL_380_h : PiOk (fun x => (eval8 x 2131 18671 18679 18691 18701 18713 18719 18731 18743)) 18671 18749 2131 2139 := eval8_ok 2131 18671 18679 18691 18701 18713 18719 18731 18743 18749 rfl
private lemma piL_381_h : PiOk (fun x => (eval8 x 2139 18749 18757 18773 18787 18793 18797 18803 18839)) 18749 18859 2139 2147 := eval8_ok 2139 18749 18757 18773 18787 18793 18797 18803 18839 18859 rfl
private lemma piL_382_h : PiOk (fun x => (eval8 x 2147 18859 18869 18899 18911 18913 18917 18919 18947)) 18859 18959 2147 2155 := eval8_ok 2147 18859 18869 18899 18911 18913 18917 18919 18947 18959 rfl
private lemma piF_383_h : PiOk piF_383 18541 18959 2123 2155 := pi_node (pi_node piL_379_h piL_380_h) (pi_node piL_381_h piL_382_h)
private lemma piF_384_h : PiOk piF_384 18313 18959 2099 2155 := pi_node (pi_node piL_376_h (pi_node piL_377_h piL_378_h)) piF_383_h
private lemma piL_385_h : PiOk (fun x => (eval8 x 2155 18959 18973 18979 19001 19009 19013 19031 19037)) 18959 19051 2155 2163 := eval8_ok 2155 18959 18973 18979 19001 19009 19013 19031 19037 19051 rfl
private lemma piL_386_h : PiOk (fun x => (eval8 x 2163 19051 19069 19073 19079 19081 19087 19121 19139)) 19051 19141 2163 2171 := eval8_ok 2163 19051 19069 19073 19079 19081 19087 19121 19139 19141 rfl
private lemma piL_387_h : PiOk (fun x => (eval8 x 2171 19141 19157 19163 19181 19183 19207 19211 19213)) 19141 19219 2171 2179 := eval8_ok 2171 19141 19157 19163 19181 19183 19207 19211 19213 19219 rfl
private lemma piL_388_h : PiOk (fun x => (eval8 x 2179 19219 19231 19237 19249 19259 19267 19273 19289)) 19219 19301 2179 2187 := eval8_ok 2179 19219 19231 19237 19249 19259 19267 19273 19289 19301 rfl
private lemma piF_389_h : PiOk piF_389 18959 19301 2155 2187 := pi_node (pi_node piL_385_h piL_386_h) (pi_node piL_387_h piL_388_h)
private lemma piL_390_h : PiOk (fun x => (eval8 x 2187 19301 19309 19319 19333 19373 19379 19381 19387)) 19301 19391 2187 2195 := eval8_ok 2187 19301 19309 19319 19333 19373 19379 19381 19387 19391 rfl
private lemma piL_391_h : PiOk (fun x => (eval8 x 2195 19391 19403 19417 19421 19423 19427 19429 19433)) 19391 19441 2195 2203 := eval8_ok 2195 19391 19403 19417 19421 19423 19427 19429 19433 19441 rfl
private lemma piL_392_h : PiOk (fun x => (eval8 x 2203 19441 19447 19457 19463 19469 19471 19477 19483)) 19441 19489 2203 2211 := eval8_ok 2203 19441 19447 19457 19463 19469 19471 19477 19483 19489 rfl
private lemma piL_393_h : PiOk (fun x => (eval8 x 2211 19489 19501 19507 19531 19541 19543 19553 19559)) 19489 19571 2211 2219 := eval8_ok 2211 19489 19501 19507 19531 19541 19543 19553 19559 19571 rfl
private lemma piF_394_h : PiOk piF_394 19301 19571 2187 2219 := pi_node (pi_node piL_390_h piL_391_h) (pi_node piL_392_h piL_393_h)
private lemma piF_395_h : PiOk piF_395 18959 19571 2155 2219 := pi_node piF_389_h piF_394_h
private lemma piF_396_h : PiOk piF_396 18313 19571 2099 2219 := pi_node piF_384_h piF_395_h
private lemma piF_397_h : PiOk piF_397 17191 19571 1979 2219 := pi_node piF_375_h piF_396_h
private lemma piL_398_h : PiOk (fun x => (eval8 x 2219 19571 19577 19583 19597 19603 19609 19661 19681)) 19571 19687 2219 2227 := eval8_ok 2219 19571 19577 19583 19597 19603 19609 19661 19681 19687 rfl
private lemma piL_399_h : PiOk (fun x => (eval8 x 2227 19687 19697 19699 19709 19717 19727 19739 19751)) 19687 19753 2227 2235 := eval8_ok 2227 19687 19697 19699 19709 19717 19727 19739 19751 19753 rfl
private lemma piL_400_h : PiOk (fun x => (eval8 x 2235 19753 19759 19763 19777 19793 19801 19813 19819)) 19753 19841 2235 2243 := eval8_ok 2235 19753 19759 19763 19777 19793 19801 19813 19819 19841 rfl
private lemma piL_401_h : PiOk (fun x => (eval8 x 2243 19841 19843 19853 19861 19867 19889 19891 19913)) 19841 19919 2243 2251 := eval8_ok 2243 19841 19843 19853 19861 19867 19889 19891 19913 19919 rfl
private lemma piL_402_h : PiOk (fun x => (eval8 x 2251 19919 19927 19937 19949 19961 19963 19973 19979)) 19919 19991 2251 2259 := eval8_ok 2251 19919 19927 19937 19949 19961 19963 19973 19979 19991 rfl
private lemma piL_403_h : PiOk (fun x => (eval8 x 2259 19991 19993 19997 20011 20021 20023 20029 20047)) 19991 20051 2259 2267 := eval8_ok 2259 19991 19993 19997 20011 20021 20023 20029 20047 20051 rfl
private lemma piL_404_h : PiOk (fun x => (eval8 x 2267 20051 20063 20071 20089 20101 20107 20113 20117)) 20051 20123 2267 2275 := eval8_ok 2267 20051 20063 20071 20089 20101 20107 20113 20117 20123 rfl
private lemma piF_405_h : PiOk piF_405 19841 20123 2243 2275 := pi_node (pi_node piL_401_h piL_402_h) (pi_node piL_403_h piL_404_h)
private lemma piF_406_h : PiOk piF_406 19571 20123 2219 2275 := pi_node (pi_node piL_398_h (pi_node piL_399_h piL_400_h)) piF_405_h
private lemma piL_407_h : PiOk (fun x => (eval8 x 2275 20123 20129 20143 20147 20149 20161 20173 20177)) 20123 20183 2275 2283 := eval8_ok 2275 20123 20129 20143 20147 20149 20161 20173 20177 20183 rfl
private lemma piL_408_h : PiOk (fun x => (eval8 x 2283 20183 20201 20219 20231 20233 20249 20261 20269)) 20183 20287 2283 2291 := eval8_ok 2283 20183 20201 20219 20231 20233 20249 20261 20269 20287 rfl
private lemma piL_409_h : PiOk (fun x => (eval8 x 2291 20287 20297 20323 20327 20333 20341 20347 20353)) 20287 20357 2291 2299 := eval8_ok 2291 20287 20297 20323 20327 20333 20341 20347 20353 20357 rfl
private lemma piL_410_h : PiOk (fun x => (eval8 x 2299 20357 20359 20369 20389 20393 20399 20407 20411)) 20357 20431 2299 2307 := eval8_ok 2299 20357 20359 20369 20389 20393 20399 20407 20411 20431 rfl
private lemma piF_411_h : PiOk piF_411 20123 20431 2275 2307 := pi_node (pi_node piL_407_h piL_408_h) (pi_node piL_409_h piL_410_h)
private lemma piL_412_h : PiOk (fun x => (eval8 x 2307 20431 20441 20443 20477 20479 20483 20507 20509)) 20431 20521 2307 2315 := eval8_ok 2307 20431 20441 20443 20477 20479 20483 20507 20509 20521 rfl
private lemma piL_413_h : PiOk (fun x => (eval8 x 2315 20521 20533 20543 20549 20551 20563 20593 20599)) 20521 20611 2315 2323 := eval8_ok 2315 20521 20533 20543 20549 20551 20563 20593 20599 20611 rfl
private lemma piL_414_h : PiOk (fun x => (eval8 x 2323 20611 20627 20639 20641 20663 20681 20693 20707)) 20611 20717 2323 2331 := eval8_ok 2323 20611 20627 20639 20641 20663 20681 20693 20707 20717 rfl
private lemma piL_415_h : PiOk (fun x => (eval8 x 2331 20717 20719 20731 20743 20747 20749 20753 20759)) 20717 20771 2331 2339 := eval8_ok 2331 20717 20719 20731 20743 20747 20749 20753 20759 20771 rfl
private lemma piF_416_h : PiOk piF_416 20431 20771 2307 2339 := pi_node (pi_node piL_412_h piL_413_h) (pi_node piL_414_h piL_415_h)
private lemma piF_417_h : PiOk piF_417 20123 20771 2275 2339 := pi_node piF_411_h piF_416_h
private lemma piF_418_h : PiOk piF_418 19571 20771 2219 2339 := pi_node piF_406_h piF_417_h
private lemma piL_419_h : PiOk (fun x => (eval8 x 2339 20771 20773 20789 20807 20809 20849 20857 20873)) 20771 20879 2339 2347 := eval8_ok 2339 20771 20773 20789 20807 20809 20849 20857 20873 20879 rfl
private lemma piL_420_h : PiOk (fun x => (eval8 x 2347 20879 20887 20897 20899 20903 20921 20929 20939)) 20879 20947 2347 2355 := eval8_ok 2347 20879 20887 20897 20899 20903 20921 20929 20939 20947 rfl
private lemma piL_421_h : PiOk (fun x => (eval8 x 2355 20947 20959 20963 20981 20983 21001 21011 21013)) 20947 21017 2355 2363 := eval8_ok 2355 20947 20959 20963 20981 20983 21001 21011 21013 21017 rfl
private lemma piL_422_h : PiOk (fun x => (eval8 x 2363 21017 21019 21023 21031 21059 21061 21067 21089)) 21017 21101 2363 2371 := eval8_ok 2363 21017 21019 21023 21031 21059 21061 21067 21089 21101 rfl
private lemma piL_423_h : PiOk (fun x => (eval8 x 2371 21101 21107 21121 21139 21143 21149 21157 21163)) 21101 21169 2371 2379 := eval8_ok 2371 21101 21107 21121 21139 21143 21149 21157 21163 21169 rfl
private lemma piL_424_h : PiOk (fun x => (eval8 x 2379 21169 21179 21187 21191 21193 21211 21221 21227)) 21169 21247 2379 2387 := eval8_ok 2379 21169 21179 21187 21191 21193 21211 21221 21227 21247 rfl
private lemma piL_425_h : PiOk (fun x => (eval8 x 2387 21247 21269 21277 21283 21313 21317 21319 21323)) 21247 21341 2387 2395 := eval8_ok 2387 21247 21269 21277 21283 21313 21317 21319 21323 21341 rfl
private lemma piF_426_h : PiOk piF_426 21017 21341 2363 2395 := pi_node (pi_node piL_422_h piL_423_h) (pi_node piL_424_h piL_425_h)
private lemma piF_427_h : PiOk piF_427 20771 21341 2339 2395 := pi_node (pi_node piL_419_h (pi_node piL_420_h piL_421_h)) piF_426_h
private lemma piL_428_h : PiOk (fun x => (eval8 x 2395 21341 21347 21377 21379 21383 21391 21397 21401)) 21341 21407 2395 2403 := eval8_ok 2395 21341 21347 21377 21379 21383 21391 21397 21401 21407 rfl
private lemma piL_429_h : PiOk (fun x => (eval8 x 2403 21407 21419 21433 21467 21481 21487 21491 21493)) 21407 21499 2403 2411 := eval8_ok 2403 21407 21419 21433 21467 21481 21487 21491 21493 21499 rfl
private lemma piL_430_h : PiOk (fun x => (eval8 x 2411 21499 21503 21517 21521 21523 21529 21557 21559)) 21499 21563 2411 2419 := eval8_ok 2411 21499 21503 21517 21521 21523 21529 21557 21559 21563 rfl
private lemma piL_431_h : PiOk (fun x => (eval8 x 2419 21563 21569 21577 21587 21589 21599 21601 21611)) 21563 21613 2419 2427 := eval8_ok 2419 21563 21569 21577 21587 21589 21599 21601 21611 21613 rfl
private lemma piF_432_h : PiOk piF_432 21341 21613 2395 2427 := pi_node (pi_node piL_428_h piL_429_h) (pi_node piL_430_h piL_431_h)
private lemma piL_433_h : PiOk (fun x => (eval8 x 2427 21613 21617 21647 21649 21661 21673 21683 21701)) 21613 21713 2427 2435 := eval8_ok 2427 21613 21617 21647 21649 21661 21673 21683 21701 21713 rfl
private lemma piL_434_h : PiOk (fun x => (eval8 x 2435 21713 21727 21737 21739 21751 21757 21767 21773)) 21713 21787 2435 2443 := eval8_ok 2435 21713 21727 21737 21739 21751 21757 21767 21773 21787 rfl
private lemma piL_435_h : PiOk (fun x => (eval8 x 2443 21787 21799 21803 21817 21821 21839 21841 21851)) 21787 21859 2443 2451 := eval8_ok 2443 21787 21799 21803 21817 21821 21839 21841 21851 21859 rfl
private lemma piL_436_h : PiOk (fun x => (eval8 x 2451 21859 21863 21871 21881 21893 21911 21929 21937)) 21859 21943 2451 2459 := eval8_ok 2451 21859 21863 21871 21881 21893 21911 21929 21937 21943 rfl
private lemma piF_437_h : PiOk piF_437 21613 21943 2427 2459 := pi_node (pi_node piL_433_h piL_434_h) (pi_node piL_435_h piL_436_h)
private lemma piF_438_h : PiOk piF_438 21341 21943 2395 2459 := pi_node piF_432_h piF_437_h
private lemma piF_439_h : PiOk piF_439 20771 21943 2339 2459 := pi_node piF_427_h piF_438_h
private lemma piF_440_h : PiOk piF_440 19571 21943 2219 2459 := pi_node piF_418_h piF_439_h
private lemma piF_441_h : PiOk piF_441 17191 21943 1979 2459 := pi_node piF_397_h piF_440_h
private lemma piL_442_h : PiOk (fun x => (eval8 x 2459 21943 21961 21977 21991 21997 22003 22013 22027)) 21943 22031 2459 2467 := eval8_ok 2459 21943 21961 21977 21991 21997 22003 22013 22027 22031 rfl
private lemma piL_443_h : PiOk (fun x => (eval8 x 2467 22031 22037 22039 22051 22063 22067 22073 22079)) 22031 22091 2467 2475 := eval8_ok 2467 22031 22037 22039 22051 22063 22067 22073 22079 22091 rfl
private lemma piL_444_h : PiOk (fun x => (eval8 x 2475 22091 22093 22109 22111 22123 22129 22133 22147)) 22091 22153 2475 2483 := eval8_ok 2475 22091 22093 22109 22111 22123 22129 22133 22147 22153 rfl
private lemma piL_445_h : PiOk (fun x => (eval8 x 2483 22153 22157 22159 22171 22189 22193 22229 22247)) 22153 22259 2483 2491 := eval8_ok 2483 22153 22157 22159 22171 22189 22193 22229 22247 22259 rfl
private lemma piL_446_h : PiOk (fun x => (eval8 x 2491 22259 22271 22273 22277 22279 22283 22291 22303)) 22259 22307 2491 2499 := eval8_ok 2491 22259 22271 22273 22277 22279 22283 22291 22303 22307 rfl
private lemma piL_447_h : PiOk (fun x => (eval8 x 2499 22307 22343 22349 22367 22369 22381 22391 22397)) 22307 22409 2499 2507 := eval8_ok 2499 22307 22343 22349 22367 22369 22381 22391 22397 22409 rfl
private lemma piL_448_h : PiOk (fun x => (eval8 x 2507 22409 22433 22441 22447 22453 22469 22481 22483)) 22409 22501 2507 2515 := eval8_ok 2507 22409 22433 22441 22447 22453 22469 22481 22483 22501 rfl
private lemma piF_449_h : PiOk piF_449 22153 22501 2483 2515 := pi_node (pi_node piL_445_h piL_446_h) (pi_node piL_447_h piL_448_h)
private lemma piF_450_h : PiOk piF_450 21943 22501 2459 2515 := pi_node (pi_node piL_442_h (pi_node piL_443_h piL_444_h)) piF_449_h
private lemma piL_451_h : PiOk (fun x => (eval8 x 2515 22501 22511 22531 22541 22543 22549 22567 22571)) 22501 22573 2515 2523 := eval8_ok 2515 22501 22511 22531 22541 22543 22549 22567 22571 22573 rfl
private lemma piL_452_h : PiOk (fun x => (eval8 x 2523 22573 22613 22619 22621 22637 22639 22643 22651)) 22573 22669 2523 2531 := eval8_ok 2523 22573 22613 22619 22621 22637 22639 22643 22651 22669 rfl
private lemma piL_453_h : PiOk (fun x => (eval8 x 2531 22669 22679 22691 22697 22699 22709 22717 22721)) 22669 22727 2531 2539 := eval8_ok 2531 22669 22679 22691 22697 22699 22709 22717 22721 22727 rfl
private lemma piL_454_h : PiOk (fun x => (eval8 x 2539 22727 22739 22741 22751 22769 22777 22783 22787)) 22727 22807 2539 2547 := eval8_ok 2539 22727 22739 22741 22751 22769 22777 22783 22787 22807 rfl
private lemma piF_455_h : PiOk piF_455 22501 22807 2515 2547 := pi_node (pi_node piL_451_h piL_452_h) (pi_node piL_453_h piL_454_h)
private lemma piL_456_h : PiOk (fun x => (eval8 x 2547 22807 22811 22817 22853 22859 22861 22871 22877)) 22807 22901 2547 2555 := eval8_ok 2547 22807 22811 22817 22853 22859 22861 22871 22877 22901 rfl
private lemma piL_457_h : PiOk (fun x => (eval8 x 2555 22901 22907 22921 22937 22943 22961 22963 22973)) 22901 22993 2555 2563 := eval8_ok 2555 22901 22907 22921 22937 22943 22961 22963 22973 22993 rfl
private lemma piL_458_h : PiOk (fun x => (eval8 x 2563 22993 23003 23011 23017 23021 23027 23029 23039)) 22993 23041 2563 2571 := eval8_ok 2563 22993 23003 23011 23017 23021 23027 23029 23039 23041 rfl
private lemma piL_459_h : PiOk (fun x => (eval8 x 2571 23041 23053 23057 23059 23063 23071 23081 23087)) 23041 23099 2571 2579 := eval8_ok 2571 23041 23053 23057 23059 23063 23071 23081 23087 23099 rfl
private lemma piF_460_h : PiOk piF_460 22807 23099 2547 2579 := pi_node (pi_node piL_456_h piL_457_h) (pi_node piL_458_h piL_459_h)
private lemma piF_461_h : PiOk piF_461 22501 23099 2515 2579 := pi_node piF_455_h piF_460_h
private lemma piF_462_h : PiOk piF_462 21943 23099 2459 2579 := pi_node piF_450_h piF_461_h
private lemma piL_463_h : PiOk (fun x => (eval8 x 2579 23099 23117 23131 23143 23159 23167 23173 23189)) 23099 23197 2579 2587 := eval8_ok 2579 23099 23117 23131 23143 23159 23167 23173 23189 23197 rfl
private lemma piL_464_h : PiOk (fun x => (eval8 x 2587 23197 23201 23203 23209 23227 23251 23269 23279)) 23197 23291 2587 2595 := eval8_ok 2587 23197 23201 23203 23209 23227 23251 23269 23279 23291 rfl
private lemma piL_465_h : PiOk (fun x => (eval8 x 2595 23291 23293 23297 23311 23321 23327 23333 23339)) 23291 23357 2595 2603 := eval8_ok 2595 23291 23293 23297 23311 23321 23327 23333 23339 23357 rfl
private lemma piL_466_h : PiOk (fun x => (eval8 x 2603 23357 23369 23371 23399 23417 23431 23447 23459)) 23357 23473 2603 2611 := eval8_ok 2603 23357 23369 23371 23399 23417 23431 23447 23459 23473 rfl
private lemma piL_467_h : PiOk (fun x => (eval8 x 2611 23473 23497 23509 23531 23537 23539 23549 23557)) 23473 23561 2611 2619 := eval8_ok 2611 23473 23497 23509 23531 23537 23539 23549 23557 23561 rfl
private lemma piL_468_h : PiOk (fun x => (eval8 x 2619 23561 23563 23567 23581 23593 23599 23603 23609)) 23561 23623 2619 2627 := eval8_ok 2619 23561 23563 23567 23581 23593 23599 23603 23609 23623 rfl
private lemma piL_469_h : PiOk (fun x => (eval8 x 2627 23623 23627 23629 23633 23663 23669 23671 23677)) 23623 23687 2627 2635 := eval8_ok 2627 23623 23627 23629 23633 23663 23669 23671 23677 23687 rfl
private lemma piF_470_h : PiOk piF_470 23357 23687 2603 2635 := pi_node (pi_node piL_466_h piL_467_h) (pi_node piL_468_h piL_469_h)
private lemma piF_471_h : PiOk piF_471 23099 23687 2579 2635 := pi_node (pi_node piL_463_h (pi_node piL_464_h piL_465_h)) piF_470_h
private lemma piL_472_h : PiOk (fun x => (eval8 x 2635 23687 23689 23719 23741 23743 23747 23753 23761)) 23687 23767 2635 2643 := eval8_ok 2635 23687 23689 23719 23741 23743 23747 23753 23761 23767 rfl
private lemma piL_473_h : PiOk (fun x => (eval8 x 2643 23767 23773 23789 23801 23813 23819 23827 23831)) 23767 23833 2643 2651 := eval8_ok 2643 23767 23773 23789 23801 23813 23819 23827 23831 23833 rfl
private lemma piL_474_h : PiOk (fun x => (eval8 x 2651 23833 23857 23869 23873 23879 23887 23893 23899)) 23833 23909 2651 2659 := eval8_ok 2651 23833 23857 23869 23873 23879 23887 23893 23899 23909 rfl
private lemma piL_475_h : PiOk (fun x => (eval8 x 2659 23909 23911 23917 23929 23957 23971 23977 23981)) 23909 23993 2659 2667 := eval8_ok 2659 23909 23911 23917 23929 23957 23971 23977 23981 23993 rfl
private lemma piF_476_h : PiOk piF_476 23687 23993 2635 2667 := pi_node (pi_node piL_472_h piL_473_h) (pi_node piL_474_h piL_475_h)
private lemma piL_477_h : PiOk (fun x => (eval8 x 2667 23993 24001 24007 24019 24023 24029 24043 24049)) 23993 24061 2667 2675 := eval8_ok 2667 23993 24001 24007 24019 24023 24029 24043 24049 24061 rfl
private lemma piL_478_h : PiOk (fun x => (eval8 x 2675 24061 24071 24077 24083 24091 24097 24103 24107)) 24061 24109 2675 2683 := eval8_ok 2675 24061 24071 24077 24083 24091 24097 24103 24107 24109 rfl
private lemma piL_479_h : PiOk (fun x => (eval8 x 2683 24109 24113 24121 24133 24137 24151 24169 24179)) 24109 24181 2683 2691 := eval8_ok 2683 24109 24113 24121 24133 24137 24151 24169 24179 24181 rfl
private lemma piL_480_h : PiOk (fun x => (eval8 x 2691 24181 24197 24203 24223 24229 24239 24247 24251)) 24181 24281 2691 2699 := eval8_ok 2691 24181 24197 24203 24223 24229 24239 24247 24251 24281 rfl
private lemma piF_481_h : PiOk piF_481 23993 24281 2667 2699 := pi_node (pi_node piL_477_h piL_478_h) (pi_node piL_479_h piL_480_h)
private lemma piF_482_h : PiOk piF_482 23687 24281 2635 2699 := pi_node piF_476_h piF_481_h
private lemma piF_483_h : PiOk piF_483 23099 24281 2579 2699 := pi_node piF_471_h piF_482_h
private lemma piF_484_h : PiOk piF_484 21943 24281 2459 2699 := pi_node piF_462_h piF_483_h
private lemma piL_485_h : PiOk (fun x => (eval8 x 2699 24281 24317 24329 24337 24359 24371 24373 24379)) 24281 24391 2699 2707 := eval8_ok 2699 24281 24317 24329 24337 24359 24371 24373 24379 24391 rfl
private lemma piL_486_h : PiOk (fun x => (eval8 x 2707 24391 24407 24413 24419 24421 24439 24443 24469)) 24391 24473 2707 2715 := eval8_ok 2707 24391 24407 24413 24419 24421 24439 24443 24469 24473 rfl
private lemma piL_487_h : PiOk (fun x => (eval8 x 2715 24473 24481 24499 24509 24517 24527 24533 24547)) 24473 24551 2715 2723 := eval8_ok 2715 24473 24481 24499 24509 24517 24527 24533 24547 24551 rfl
private lemma piL_488_h : PiOk (fun x => (eval8 x 2723 24551 24571 24593 24611 24623 24631 24659 24671)) 24551 24677 2723 2731 := eval8_ok 2723 24551 24571 24593 24611 24623 24631 24659 24671 24677 rfl
private lemma piL_489_h : PiOk (fun x => (eval8 x 2731 24677 24683 24691 24697 24709 24733 24749 24763)) 24677 24767 2731 2739 := eval8_ok 2731 24677 24683 24691 24697 24709 24733 24749 24763 24767 rfl
private lemma piL_490_h : PiOk (fun x => (eval8 x 2739 24767 24781 24793 24799 24809 24821 24841 24847)) 24767 24851 2739 2747 := eval8_ok 2739 24767 24781 24793 24799 24809 24821 24841 24847 24851 rfl
private lemma piL_491_h : PiOk (fun x => (eval8 x 2747 24851 24859 24877 24889 24907 24917 24919 24923)) 24851 24943 2747 2755 := eval8_ok 2747 24851 24859 24877 24889 24907 24917 24919 24923 24943 rfl
private lemma piF_492_h : PiOk piF_492 24551 24943 2723 2755 := pi_node (pi_node piL_488_h piL_489_h) (pi_node piL_490_h piL_491_h)
private lemma piF_493_h : PiOk piF_493 24281 24943 2699 2755 := pi_node (pi_node piL_485_h (pi_node piL_486_h piL_487_h)) piF_492_h
private lemma piL_494_h : PiOk (fun x => (eval8 x 2755 24943 24953 24967 24971 24977 24979 24989 25013)) 24943 25031 2755 2763 := eval8_ok 2755 24943 24953 24967 24971 24977 24979 24989 25013 25031 rfl
private lemma piL_495_h : PiOk (fun x => (eval8 x 2763 25031 25033 25037 25057 25073 25087 25097 25111)) 25031 25117 2763 2771 := eval8_ok 2763 25031 25033 25037 25057 25073 25087 25097 25111 25117 rfl
private lemma piL_496_h : PiOk (fun x => (eval8 x 2771 25117 25121 25127 25147 25153 25163 25169 25171)) 25117 25183 2771 2779 := eval8_ok 2771 25117 25121 25127 25147 25153 25163 25169 25171 25183 rfl
private lemma piL_497_h : PiOk (fun x => (eval8 x 2779 25183 25189 25219 25229 25237 25243 25247 25253)) 25183 25261 2779 2787 := eval8_ok 2779 25183 25189 25219 25229 25237 25243 25247 25253 25261 rfl
private lemma piF_498_h : PiOk piF_498 24943 25261 2755 2787 := pi_node (pi_node piL_494_h piL_495_h) (pi_node piL_496_h piL_497_h)
private lemma piL_499_h : PiOk (fun x => (eval8 x 2787 25261 25301 25303 25307 25309 25321 25339 25343)) 25261 25349 2787 2795 := eval8_ok 2787 25261 25301 25303 25307 25309 25321 25339 25343 25349 rfl
private lemma piL_500_h : PiOk (fun x => (eval8 x 2795 25349 25357 25367 25373 25391 25409 25411 25423)) 25349 25439 2795 2803 := eval8_ok 2795 25349 25357 25367 25373 25391 25409 25411 25423 25439 rfl
private lemma piL_501_h : PiOk (fun x => (eval8 x 2803 25439 25447 25453 25457 25463 25469 25471 25523)) 25439 25537 2803 2811 := eval8_ok 2803 25439 25447 25453 25457 25463 25469 25471 25523 25537 rfl
private lemma piL_502_h : PiOk (fun x => (eval8 x 2811 25537 25541 25561 25577 25579 25583 25589 25601)) 25537 25603 2811 2819 := eval8_ok 2811 25537 25541 25561 25577 25579 25583 25589 25601 25603 rfl
private lemma piF_503_h : PiOk piF_503 25261 25603 2787 2819 := pi_node (pi_node piL_499_h piL_500_h) (pi_node piL_501_h piL_502_h)
private lemma piF_504_h : PiOk piF_504 24943 25603 2755 2819 := pi_node piF_498_h piF_503_h
private lemma piF_505_h : PiOk piF_505 24281 25603 2699 2819 := pi_node piF_493_h piF_504_h
private lemma piL_506_h : PiOk (fun x => (eval8 x 2819 25603 25609 25621 25633 25639 25643 25657 25667)) 25603 25673 2819 2827 := eval8_ok 2819 25603 25609 25621 25633 25639 25643 25657 25667 25673 rfl
private lemma piL_507_h : PiOk (fun x => (eval8 x 2827 25673 25679 25693 25703 25717 25733 25741 25747)) 25673 25759 2827 2835 := eval8_ok 2827 25673 25679 25693 25703 25717 25733 25741 25747 25759 rfl
private lemma piL_508_h : PiOk (fun x => (eval8 x 2835 25759 25763 25771 25793 25799 25801 25819 25841)) 25759 25847 2835 2843 := eval8_ok 2835 25759 25763 25771 25793 25799 25801 25819 25841 25847 rfl
private lemma piL_509_h : PiOk (fun x => (eval8 x 2843 25847 25849 25867 25873 25889 25903 25913 25919)) 25847 25931 2843 2851 := eval8_ok 2843 25847 25849 25867 25873 25889 25903 25913 25919 25931 rfl
private lemma piF_510_h : PiOk piF_510 25603 25931 2819 2851 := pi_node (pi_node piL_506_h piL_507_h) (pi_node piL_508_h piL_509_h)
private lemma piL_511_h : PiOk (fun x => (eval8 x 2851 25931 25933 25939 25943 25951 25969 25981 25997)) 25931 25999 2851 2859 := eval8_ok 2851 25931 25933 25939 25943 25951 25969 25981 25997 25999 rfl
private lemma piL_512_h : PiOk (fun x => (eval8 x 2859 25999 26003 26017 26021 26029 26041 26053 26083)) 25999 26099 2859 2867 := eval8_ok 2859 25999 26003 26017 26021 26029 26041 26053 26083 26099 rfl
private lemma piL_513_h : PiOk (fun x => (eval8 x 2867 26099 26107 26111 26113 26119 26141 26153 26161)) 26099 26171 2867 2875 := eval8_ok 2867 26099 26107 26111 26113 26119 26141 26153 26161 26171 rfl
private lemma piL_514_h : PiOk (fun x => (eval8 x 2875 26171 26177 26183 26189 26203 26209 26227 26237)) 26171 26249 2875 2883 := eval8_ok 2875 26171 26177 26183 26189 26203 26209 26227 26237 26249 rfl
private lemma piF_515_h : PiOk piF_515 25931 26249 2851 2883 := pi_node (pi_node piL_511_h piL_512_h) (pi_node piL_513_h piL_514_h)
private lemma piF_516_h : PiOk piF_516 25603 26249 2819 2883 := pi_node piF_510_h piF_515_h
private lemma piL_517_h : PiOk (fun x => (eval8 x 2883 26249 26251 26261 26263 26267 26293 26297 26309)) 26249 26317 2883 2891 := eval8_ok 2883 26249 26251 26261 26263 26267 26293 26297 26309 26317 rfl
private lemma piL_518_h : PiOk (fun x => (eval8 x 2891 26317 26321 26339 26347 26357 26371 26387 26393)) 26317 26399 2891 2899 := eval8_ok 2891 26317 26321 26339 26347 26357 26371 26387 26393 26399 rfl
private lemma piL_519_h : PiOk (fun x => (eval8 x 2899 26399 26407 26417 26423 26431 26437 26449 26459)) 26399 26479 2899 2907 := eval8_ok 2899 26399 26407 26417 26423 26431 26437 26449 26459 26479 rfl
private lemma piL_520_h : PiOk (fun x => (eval8 x 2907 26479 26489 26497 26501 26513 26539 26557 26561)) 26479 26573 2907 2915 := eval8_ok 2907 26479 26489 26497 26501 26513 26539 26557 26561 26573 rfl
private lemma piF_521_h : PiOk piF_521 26249 26573 2883 2915 := pi_node (pi_node piL_517_h piL_518_h) (pi_node piL_519_h piL_520_h)
private lemma piL_522_h : PiOk (fun x => (eval8 x 2915 26573 26591 26597 26627 26633 26641 26647 26669)) 26573 26681 2915 2923 := eval8_ok 2915 26573 26591 26597 26627 26633 26641 26647 26669 26681 rfl
private lemma piL_523_h : PiOk (fun x => (eval8 x 2923 26681 26683 26687 26693 26699 26701 26711 26713)) 26681 26717 2923 2931 := eval8_ok 2923 26681 26683 26687 26693 26699 26701 26711 26713 26717 rfl
private lemma piL_524_h : PiOk (fun x => (eval8 x 2931 26717 26723 26729 26731 26737 26759 26777 26783)) 26717 26801 2931 2939 := eval8_ok 2931 26717 26723 26729 26731 26737 26759 26777 26783 26801 rfl
private lemma piL_525_h : PiOk (fun x => (eval8 x 2939 26801 26813 26821 26833 26839 26849 26861 26863)) 26801 26879 2939 2947 := eval8_ok 2939 26801 26813 26821 26833 26839 26849 26861 26863 26879 rfl
private lemma piF_526_h : PiOk piF_526 26573 26879 2915 2947 := pi_node (pi_node piL_522_h piL_523_h) (pi_node piL_524_h piL_525_h)
private lemma piF_527_h : PiOk piF_527 26249 26879 2883 2947 := pi_node piF_521_h piF_526_h
private lemma piF_528_h : PiOk piF_528 25603 26879 2819 2947 := pi_node piF_516_h piF_527_h
private lemma piF_529_h : PiOk piF_529 24281 26879 2699 2947 := pi_node piF_505_h piF_528_h
private lemma piF_530_h : PiOk piF_530 21943 26879 2459 2947 := pi_node piF_484_h piF_529_h
private lemma piF_531_h : PiOk piF_531 17191 26879 1979 2947 := pi_node piF_441_h piF_530_h
private lemma piL_532_h : PiOk (fun x => (eval8 x 2947 26879 26881 26891 26893 26903 26921 26927 26947)) 26879 26951 2947 2955 := eval8_ok 2947 26879 26881 26891 26893 26903 26921 26927 26947 26951 rfl
private lemma piL_533_h : PiOk (fun x => (eval8 x 2955 26951 26953 26959 26981 26987 26993 27011 27017)) 26951 27031 2955 2963 := eval8_ok 2955 26951 26953 26959 26981 26987 26993 27011 27017 27031 rfl
private lemma piL_534_h : PiOk (fun x => (eval8 x 2963 27031 27043 27059 27061 27067 27073 27077 27091)) 27031 27103 2963 2971 := eval8_ok 2963 27031 27043 27059 27061 27067 27073 27077 27091 27103 rfl
private lemma piL_535_h : PiOk (fun x => (eval8 x 2971 27103 27107 27109 27127 27143 27179 27191 27197)) 27103 27211 2971 2979 := eval8_ok 2971 27103 27107 27109 27127 27143 27179 27191 27197 27211 rfl
private lemma piL_536_h : PiOk (fun x => (eval8 x 2979 27211 27239 27241 27253 27259 27271 27277 27281)) 27211 27283 2979 2987 := eval8_ok 2979 27211 27239 27241 27253 27259 27271 27277 27281 27283 rfl
private lemma piL_537_h : PiOk (fun x => (eval8 x 2987 27283 27299 27329 27337 27361 27367 27397 27407)) 27283 27409 2987 2995 := eval8_ok 2987 27283 27299 27329 27337 27361 27367 27397 27407 27409 rfl
private lemma piL_538_h : PiOk (fun x => (eval8 x 2995 27409 27427 27431 27437 27449 27457 27479 27481)) 27409 27487 2995 3003 := eval8_ok 2995 27409 27427 27431 27437 27449 27457 27479 27481 27487 rfl
private lemma piF_539_h : PiOk piF_539 27103 27487 2971 3003 := pi_node (pi_node piL_535_h piL_536_h) (pi_node piL_537_h piL_538_h)
private lemma piF_540_h : PiOk piF_540 26879 27487 2947 3003 := pi_node (pi_node piL_532_h (pi_node piL_533_h piL_534_h)) piF_539_h
private lemma piL_541_h : PiOk (fun x => (eval8 x 3003 27487 27509 27527 27529 27539 27541 27551 27581)) 27487 27583 3003 3011 := eval8_ok 3003 27487 27509 27527 27529 27539 27541 27551 27581 27583 rfl
private lemma piL_542_h : PiOk (fun x => (eval8 x 3011 27583 27611 27617 27631 27647 27653 27673 27689)) 27583 27691 3011 3019 := eval8_ok 3011 27583 27611 27617 27631 27647 27653 27673 27689 27691 rfl
private lemma piL_543_h : PiOk (fun x => (eval8 x 3019 27691 27697 27701 27733 27737 27739 27743 27749)) 27691 27751 3019 3027 := eval8_ok 3019 27691 27697 27701 27733 27737 27739 27743 27749 27751 rfl
private lemma piL_544_h : PiOk (fun x => (eval8 x 3027 27751 27763 27767 27773 27779 27791 27793 27799)) 27751 27803 3027 3035 := eval8_ok 3027 27751 27763 27767 27773 27779 27791 27793 27799 27803 rfl
private lemma piF_545_h : PiOk piF_545 27487 27803 3003 3035 := pi_node (pi_node piL_541_h piL_542_h) (pi_node piL_543_h piL_544_h)
private lemma piL_546_h : PiOk (fun x => (eval8 x 3035 27803 27809 27817 27823 27827 27847 27851 27883)) 27803 27893 3035 3043 := eval8_ok 3035 27803 27809 27817 27823 27827 27847 27851 27883 27893 rfl
private lemma piL_547_h : PiOk (fun x => (eval8 x 3043 27893 27901 27917 27919 27941 27943 27947 27953)) 27893 27961 3043 3051 := eval8_ok 3043 27893 27901 27917 27919 27941 27943 27947 27953 27961 rfl
private lemma piL_548_h : PiOk (fun x => (eval8 x 3051 27961 27967 27983 27997 28001 28019 28027 28031)) 27961 28051 3051 3059 := eval8_ok 3051 27961 27967 27983 27997 28001 28019 28027 28031 28051 rfl
private lemma piL_549_h : PiOk (fun x => (eval8 x 3059 28051 28057 28069 28081 28087 28097 28099 28109)) 28051 28111 3059 3067 := eval8_ok 3059 28051 28057 28069 28081 28087 28097 28099 28109 28111 rfl
private lemma piF_550_h : PiOk piF_550 27803 28111 3035 3067 := pi_node (pi_node piL_546_h piL_547_h) (pi_node piL_548_h piL_549_h)
private lemma piF_551_h : PiOk piF_551 27487 28111 3003 3067 := pi_node piF_545_h piF_550_h
private lemma piF_552_h : PiOk piF_552 26879 28111 2947 3067 := pi_node piF_540_h piF_551_h
private lemma piL_553_h : PiOk (fun x => (eval8 x 3067 28111 28123 28151 28163 28181 28183 28201 28211)) 28111 28219 3067 3075 := eval8_ok 3067 28111 28123 28151 28163 28181 28183 28201 28211 28219 rfl
private lemma piL_554_h : PiOk (fun x => (eval8 x 3075 28219 28229 28277 28279 28283 28289 28297 28307)) 28219 28309 3075 3083 := eval8_ok 3075 28219 28229 28277 28279 28283 28289 28297 28307 28309 rfl
private lemma piL_555_h : PiOk (fun x => (eval8 x 3083 28309 28319 28349 28351 28387 28393 28403 28409)) 28309 28411 3083 3091 := eval8_ok 3083 28309 28319 28349 28351 28387 28393 28403 28409 28411 rfl
private lemma piL_556_h : PiOk (fun x => (eval8 x 3091 28411 28429 28433 28439 28447 28463 28477 28493)) 28411 28499 3091 3099 := eval8_ok 3091 28411 28429 28433 28439 28447 28463 28477 28493 28499 rfl
private lemma piL_557_h : PiOk (fun x => (eval8 x 3099 28499 28513 28517 28537 28541 28547 28549 28559)) 28499 28571 3099 3107 := eval8_ok 3099 28499 28513 28517 28537 28541 28547 28549 28559 28571 rfl
private lemma piL_558_h : PiOk (fun x => (eval8 x 3107 28571 28573 28579 28591 28597 28603 28607 28619)) 28571 28621 3107 3115 := eval8_ok 3107 28571 28573 28579 28591 28597 28603 28607 28619 28621 rfl
private lemma piL_559_h : PiOk (fun x => (eval8 x 3115 28621 28627 28631 28643 28649 28657 28661 28663)) 28621 28669 3115 3123 := eval8_ok 3115 28621 28627 28631 28643 28649 28657 28661 28663 28669 rfl
private lemma piF_560_h : PiOk piF_560 28411 28669 3091 3123 := pi_node (pi_node piL_556_h piL_557_h) (pi_node piL_558_h piL_559_h)
private lemma piF_561_h : PiOk piF_561 28111 28669 3067 3123 := pi_node (pi_node piL_553_h (pi_node piL_554_h piL_555_h)) piF_560_h
private lemma piL_562_h : PiOk (fun x => (eval8 x 3123 28669 28687 28697 28703 28711 28723 28729 28751)) 28669 28753 3123 3131 := eval8_ok 3123 28669 28687 28697 28703 28711 28723 28729 28751 28753 rfl
private lemma piL_563_h : PiOk (fun x => (eval8 x 3131 28753 28759 28771 28789 28793 28807 28813 28817)) 28753 28837 3131 3139 := eval8_ok 3131 28753 28759 28771 28789 28793 28807 28813 28817 28837 rfl
private lemma piL_564_h : PiOk (fun x => (eval8 x 3139 28837 28843 28859 28867 28871 28879 28901 28909)) 28837 28921 3139 3147 := eval8_ok 3139 28837 28843 28859 28867 28871 28879 28901 28909 28921 rfl
private lemma piL_565_h : PiOk (fun x => (eval8 x 3147 28921 28927 28933 28949 28961 28979 29009 29017)) 28921 29021 3147 3155 := eval8_ok 3147 28921 28927 28933 28949 28961 28979 29009 29017 29021 rfl
private lemma piF_566_h : PiOk piF_566 28669 29021 3123 3155 := pi_node (pi_node piL_562_h piL_563_h) (pi_node piL_564_h piL_565_h)
private lemma piL_567_h : PiOk (fun x => (eval8 x 3155 29021 29023 29027 29033 29059 29063 29077 29101)) 29021 29123 3155 3163 := eval8_ok 3155 29021 29023 29027 29033 29059 29063 29077 29101 29123 rfl
private lemma piL_568_h : PiOk (fun x => (eval8 x 3163 29123 29129 29131 29137 29147 29153 29167 29173)) 29123 29179 3163 3171 := eval8_ok 3163 29123 29129 29131 29137 29147 29153 29167 29173 29179 rfl
private lemma piL_569_h : PiOk (fun x => (eval8 x 3171 29179 29191 29201 29207 29209 29221 29231 29243)) 29179 29251 3171 3179 := eval8_ok 3171 29179 29191 29201 29207 29209 29221 29231 29243 29251 rfl
private lemma piL_570_h : PiOk (fun x => (eval8 x 3179 29251 29269 29287 29297 29303 29311 29327 29333)) 29251 29339 3179 3187 := eval8_ok 3179 29251 29269 29287 29297 29303 29311 29327 29333 29339 rfl
private lemma piF_571_h : PiOk piF_571 29021 29339 3155 3187 := pi_node (pi_node piL_567_h piL_568_h) (pi_node piL_569_h piL_570_h)
private lemma piF_572_h : PiOk piF_572 28669 29339 3123 3187 := pi_node piF_566_h piF_571_h
private lemma piF_573_h : PiOk piF_573 28111 29339 3067 3187 := pi_node piF_561_h piF_572_h
private lemma piF_574_h : PiOk piF_574 26879 29339 2947 3187 := pi_node piF_552_h piF_573_h
private lemma piL_575_h : PiOk (fun x => (eval8 x 3187 29339 29347 29363 29383 29387 29389 29399 29401)) 29339 29411 3187 3195 := eval8_ok 3187 29339 29347 29363 29383 29387 29389 29399 29401 29411 rfl
private lemma piL_576_h : PiOk (fun x => (eval8 x 3195 29411 29423 29429 29437 29443 29453 29473 29483)) 29411 29501 3195 3203 := eval8_ok 3195 29411 29423 29429 29437 29443 29453 29473 29483 29501 rfl
private lemma piL_577_h : PiOk (fun x => (eval8 x 3203 29501 29527 29531 29537 29567 29569 29573 29581)) 29501 29587 3203 3211 := eval8_ok 3203 29501 29527 29531 29537 29567 29569 29573 29581 29587 rfl
private lemma piL_578_h : PiOk (fun x => (eval8 x 3211 29587 29599 29611 29629 29633 29641 29663 29669)) 29587 29671 3211 3219 := eval8_ok 3211 29587 29599 29611 29629 29633 29641 29663 29669 29671 rfl
private lemma piL_579_h : PiOk (fun x => (eval8 x 3219 29671 29683 29717 29723 29741 29753 29759 29761)) 29671 29789 3219 3227 := eval8_ok 3219 29671 29683 29717 29723 29741 29753 29759 29761 29789 rfl
private lemma piL_580_h : PiOk (fun x => (eval8 x 3227 29789 29803 29819 29833 29837 29851 29863 29867)) 29789 29873 3227 3235 := eval8_ok 3227 29789 29803 29819 29833 29837 29851 29863 29867 29873 rfl
private lemma piL_581_h : PiOk (fun x => (eval8 x 3235 29873 29879 29881 29917 29921 29927 29947 29959)) 29873 29983 3235 3243 := eval8_ok 3235 29873 29879 29881 29917 29921 29927 29947 29959 29983 rfl
private lemma piF_582_h : PiOk piF_582 29587 29983 3211 3243 := pi_node (pi_node piL_578_h piL_579_h) (pi_node piL_580_h piL_581_h)
private lemma piF_583_h : PiOk piF_583 29339 29983 3187 3243 := pi_node (pi_node piL_575_h (pi_node piL_576_h piL_577_h)) piF_582_h
private lemma piL_584_h : PiOk (fun x => (eval8 x 3243 29983 29989 30011 30013 30029 30047 30059 30071)) 29983 30089 3243 3251 := eval8_ok 3243 29983 29989 30011 30013 30029 30047 30059 30071 30089 rfl
private lemma piL_585_h : PiOk (fun x => (eval8 x 3251 30089 30091 30097 30103 30109 30113 30119 30133)) 30089 30137 3251 3259 := eval8_ok 3251 30089 30091 30097 30103 30109 30113 30119 30133 30137 rfl
private lemma piL_586_h : PiOk (fun x => (eval8 x 3259 30137 30139 30161 30169 30181 30187 30197 30203)) 30137 30211 3259 3267 := eval8_ok 3259 30137 30139 30161 30169 30181 30187 30197 30203 30211 rfl
private lemma piL_587_h : PiOk (fun x => (eval8 x 3267 30211 30223 30241 30253 30259 30269 30271 30293)) 30211 30307 3267 3275 := eval8_ok 3267 30211 30223 30241 30253 30259 30269 30271 30293 30307 rfl
private lemma piF_588_h : PiOk piF_588 29983 30307 3243 3275 := pi_node (pi_node piL_584_h piL_585_h) (pi_node piL_586_h piL_587_h)
private lemma piL_589_h : PiOk (fun x => (eval8 x 3275 30307 30313 30319 30323 30341 30347 30367 30389)) 30307 30391 3275 3283 := eval8_ok 3275 30307 30313 30319 30323 30341 30347 30367 30389 30391 rfl
private lemma piL_590_h : PiOk (fun x => (eval8 x 3283 30391 30403 30427 30431 30449 30467 30469 30491)) 30391 30493 3283 3291 := eval8_ok 3283 30391 30403 30427 30431 30449 30467 30469 30491 30493 rfl
private lemma piL_591_h : PiOk (fun x => (eval8 x 3291 30493 30497 30509 30517 30529 30539 30553 30557)) 30493 30559 3291 3299 := eval8_ok 3291 30493 30497 30509 30517 30529 30539 30553 30557 30559 rfl
private lemma piL_592_h : PiOk (fun x => (eval8 x 3299 30559 30577 30593 30631 30637 30643 30649 30661)) 30559 30671 3299 3307 := eval8_ok 3299 30559 30577 30593 30631 30637 30643 30649 30661 30671 rfl
private lemma piF_593_h : PiOk piF_593 30307 30671 3275 3307 := pi_node (pi_node piL_589_h piL_590_h) (pi_node piL_591_h piL_592_h)
private lemma piF_594_h : PiOk piF_594 29983 30671 3243 3307 := pi_node piF_588_h piF_593_h
private lemma piF_595_h : PiOk piF_595 29339 30671 3187 3307 := pi_node piF_583_h piF_594_h
private lemma piL_596_h : PiOk (fun x => (eval8 x 3307 30671 30677 30689 30697 30703 30707 30713 30727)) 30671 30757 3307 3315 := eval8_ok 3307 30671 30677 30689 30697 30703 30707 30713 30727 30757 rfl
private lemma piL_597_h : PiOk (fun x => (eval8 x 3315 30757 30763 30773 30781 30803 30809 30817 30829)) 30757 30839 3315 3323 := eval8_ok 3315 30757 30763 30773 30781 30803 30809 30817 30829 30839 rfl
private lemma piL_598_h : PiOk (fun x => (eval8 x 3323 30839 30841 30851 30853 30859 30869 30871 30881)) 30839 30893 3323 3331 := eval8_ok 3323 30839 30841 30851 30853 30859 30869 30871 30881 30893 rfl
private lemma piL_599_h : PiOk (fun x => (eval8 x 3331 30893 30911 30931 30937 30941 30949 30971 30977)) 30893 30983 3331 3339 := eval8_ok 3331 30893 30911 30931 30937 30941 30949 30971 30977 30983 rfl
private lemma piL_600_h : PiOk (fun x => (eval8 x 3339 30983 31013 31019 31033 31039 31051 31063 31069)) 30983 31079 3339 3347 := eval8_ok 3339 30983 31013 31019 31033 31039 31051 31063 31069 31079 rfl
private lemma piL_601_h : PiOk (fun x => (eval8 x 3347 31079 31081 31091 31121 31123 31139 31147 31151)) 31079 31153 3347 3355 := eval8_ok 3347 31079 31081 31091 31121 31123 31139 31147 31151 31153 rfl
private lemma piL_602_h : PiOk (fun x => (eval8 x 3355 31153 31159 31177 31181 31183 31189 31193 31219)) 31153 31223 3355 3363 := eval8_ok 3355 31153 31159 31177 31181 31183 31189 31193 31219 31223 rfl
private lemma piF_603_h : PiOk piF_603 30893 31223 3331 3363 := pi_node (pi_node piL_599_h piL_600_h) (pi_node piL_601_h piL_602_h)
private lemma piF_604_h : PiOk piF_604 30671 31223 3307 3363 := pi_node (pi_node piL_596_h (pi_node piL_597_h piL_598_h)) piF_603_h
private lemma piL_605_h : PiOk (fun x => (eval8 x 3363 31223 31231 31237 31247 31249 31253 31259 31267)) 31223 31271 3363 3371 := eval8_ok 3363 31223 31231 31237 31247 31249 31253 31259 31267 31271 rfl
private lemma piL_606_h : PiOk (fun x => (eval8 x 3371 31271 31277 31307 31319 31321 31327 31333 31337)) 31271 31357 3371 3379 := eval8_ok 3371 31271 31277 31307 31319 31321 31327 31333 31337 31357 rfl
private lemma piL_607_h : PiOk (fun x => (eval8 x 3379 31357 31379 31387 31391 31393 31397 31469 31477)) 31357 31481 3379 3387 := eval8_ok 3379 31357 31379 31387 31391 31393 31397 31469 31477 31481 rfl
private lemma piL_608_h : PiOk (fun x => (eval8 x 3387 31481 31489 31511 31513 31517 31531 31541 31543)) 31481 31547 3387 3395 := eval8_ok 3387 31481 31489 31511 31513 31517 31531 31541 31543 31547 rfl
private lemma piF_609_h : PiOk piF_609 31223 31547 3363 3395 := pi_node (pi_node piL_605_h piL_606_h) (pi_node piL_607_h piL_608_h)
private lemma piL_610_h : PiOk (fun x => (eval8 x 3395 31547 31567 31573 31583 31601 31607 31627 31643)) 31547 31649 3395 3403 := eval8_ok 3395 31547 31567 31573 31583 31601 31607 31627 31643 31649 rfl
private lemma piL_611_h : PiOk (fun x => (eval8 x 3403 31649 31657 31663 31667 31687 31699 31721 31723)) 31649 31727 3403 3411 := eval8_ok 3403 31649 31657 31663 31667 31687 31699 31721 31723 31727 rfl
private lemma piL_612_h : PiOk (fun x => (eval8 x 3411 31727 31729 31741 31751 31769 31771 31793 31799)) 31727 31817 3411 3419 := eval8_ok 3411 31727 31729 31741 31751 31769 31771 31793 31799 31817 rfl
private lemma piL_613_h : PiOk (fun x => (eval8 x 3419 31817 31847 31849 31859 31873 31883 31891 31907)) 31817 31957 3419 3427 := eval8_ok 3419 31817 31847 31849 31859 31873 31883 31891 31907 31957 rfl
private lemma piF_614_h : PiOk piF_614 31547 31957 3395 3427 := pi_node (pi_node piL_610_h piL_611_h) (pi_node piL_612_h piL_613_h)
private lemma piF_615_h : PiOk piF_615 31223 31957 3363 3427 := pi_node piF_609_h piF_614_h
private lemma piF_616_h : PiOk piF_616 30671 31957 3307 3427 := pi_node piF_604_h piF_615_h
private lemma piF_617_h : PiOk piF_617 29339 31957 3187 3427 := pi_node piF_595_h piF_616_h
private lemma piF_618_h : PiOk piF_618 26879 31957 2947 3427 := pi_node piF_574_h piF_617_h
private lemma piL_619_h : PiOk (fun x => (eval8 x 3427 31957 31963 31973 31981 31991 32003 32009 32027)) 31957 32029 3427 3435 := eval8_ok 3427 31957 31963 31973 31981 31991 32003 32009 32027 32029 rfl
private lemma piL_620_h : PiOk (fun x => (eval8 x 3435 32029 32051 32057 32059 32063 32069 32077 32083)) 32029 32089 3435 3443 := eval8_ok 3435 32029 32051 32057 32059 32063 32069 32077 32083 32089 rfl
private lemma piL_621_h : PiOk (fun x => (eval8 x 3443 32089 32099 32117 32119 32141 32143 32159 32173)) 32089 32183 3443 3451 := eval8_ok 3443 32089 32099 32117 32119 32141 32143 32159 32173 32183 rfl
private lemma piL_622_h : PiOk (fun x => (eval8 x 3451 32183 32189 32191 32203 32213 32233 32237 32251)) 32183 32257 3451 3459 := eval8_ok 3451 32183 32189 32191 32203 32213 32233 32237 32251 32257 rfl
private lemma piL_623_h : PiOk (fun x => (eval8 x 3459 32257 32261 32297 32299 32303 32309 32321 32323)) 32257 32327 3459 3467 := eval8_ok 3459 32257 32261 32297 32299 32303 32309 32321 32323 32327 rfl
private lemma piL_624_h : PiOk (fun x => (eval8 x 3467 32327 32341 32353 32359 32363 32369 32371 32377)) 32327 32381 3467 3475 := eval8_ok 3467 32327 32341 32353 32359 32363 32369 32371 32377 32381 rfl
private lemma piL_625_h : PiOk (fun x => (eval8 x 3475 32381 32401 32411 32413 32423 32429 32441 32443)) 32381 32467 3475 3483 := eval8_ok 3475 32381 32401 32411 32413 32423 32429 32441 32443 32467 rfl
private lemma piF_626_h : PiOk piF_626 32183 32467 3451 3483 := pi_node (pi_node piL_622_h piL_623_h) (pi_node piL_624_h piL_625_h)
private lemma piF_627_h : PiOk piF_627 31957 32467 3427 3483 := pi_node (pi_node piL_619_h (pi_node piL_620_h piL_621_h)) piF_626_h
private lemma piL_628_h : PiOk (fun x => (eval8 x 3483 32467 32479 32491 32497 32503 32507 32531 32533)) 32467 32537 3483 3491 := eval8_ok 3483 32467 32479 32491 32497 32503 32507 32531 32533 32537 rfl
private lemma piL_629_h : PiOk (fun x => (eval8 x 3491 32537 32561 32563 32569 32573 32579 32587 32603)) 32537 32609 3491 3499 := eval8_ok 3491 32537 32561 32563 32569 32573 32579 32587 32603 32609 rfl
private lemma piL_630_h : PiOk (fun x => (eval8 x 3499 32609 32611 32621 32633 32647 32653 32687 32693)) 32609 32707 3499 3507 := eval8_ok 3499 32609 32611 32621 32633 32647 32653 32687 32693 32707 rfl
private lemma piL_631_h : PiOk (fun x => (eval8 x 3507 32707 32713 32717 32719 32749 32771 32779 32783)) 32707 32789 3507 3515 := eval8_ok 3507 32707 32713 32717 32719 32749 32771 32779 32783 32789 rfl
private lemma piF_632_h : PiOk piF_632 32467 32789 3483 3515 := pi_node (pi_node piL_628_h piL_629_h) (pi_node piL_630_h piL_631_h)
private lemma piL_633_h : PiOk (fun x => (eval8 x 3515 32789 32797 32801 32803 32831 32833 32839 32843)) 32789 32869 3515 3523 := eval8_ok 3515 32789 32797 32801 32803 32831 32833 32839 32843 32869 rfl
private lemma piL_634_h : PiOk (fun x => (eval8 x 3523 32869 32887 32909 32911 32917 32933 32939 32941)) 32869 32957 3523 3531 := eval8_ok 3523 32869 32887 32909 32911 32917 32933 32939 32941 32957 rfl
private lemma piL_635_h : PiOk (fun x => (eval8 x 3531 32957 32969 32971 32983 32987 32993 32999 33013)) 32957 33023 3531 3539 := eval8_ok 3531 32957 32969 32971 32983 32987 32993 32999 33013 33023 rfl
private lemma piL_636_h : PiOk (fun x => (eval8 x 3539 33023 33029 33037 33049 33053 33071 33073 33083)) 33023 33091 3539 3547 := eval8_ok 3539 33023 33029 33037 33049 33053 33071 33073 33083 33091 rfl
private lemma piF_637_h : PiOk piF_637 32789 33091 3515 3547 := pi_node (pi_node piL_633_h piL_634_h) (pi_node piL_635_h piL_636_h)
private lemma piF_638_h : PiOk piF_638 32467 33091 3483 3547 := pi_node piF_632_h piF_637_h
private lemma piF_639_h : PiOk piF_639 31957 33091 3427 3547 := pi_node piF_627_h piF_638_h
private lemma piL_640_h : PiOk (fun x => (eval8 x 3547 33091 33107 33113 33119 33149 33151 33161 33179)) 33091 33181 3547 3555 := eval8_ok 3547 33091 33107 33113 33119 33149 33151 33161 33179 33181 rfl
private lemma piL_641_h : PiOk (fun x => (eval8 x 3555 33181 33191 33199 33203 33211 33223 33247 33287)) 33181 33289 3555 3563 := eval8_ok 3555 33181 33191 33199 33203 33211 33223 33247 33287 33289 rfl
private lemma piL_642_h : PiOk (fun x => (eval8 x 3563 33289 33301 33311 33317 33329 33331 33343 33347)) 33289 33349 3563 3571 := eval8_ok 3563 33289 33301 33311 33317 33329 33331 33343 33347 33349 rfl
private lemma piL_643_h : PiOk (fun x => (eval8 x 3571 33349 33353 33359 33377 33391 33403 33409 33413)) 33349 33427 3571 3579 := eval8_ok 3571 33349 33353 33359 33377 33391 33403 33409 33413 33427 rfl
private lemma piL_644_h : PiOk (fun x => (eval8 x 3579 33427 33457 33461 33469 33479 33487 33493 33503)) 33427 33521 3579 3587 := eval8_ok 3579 33427 33457 33461 33469 33479 33487 33493 33503 33521 rfl
private lemma piL_645_h : PiOk (fun x => (eval8 x 3587 33521 33529 33533 33547 33563 33569 33577 33581)) 33521 33587 3587 3595 := eval8_ok 3587 33521 33529 33533 33547 33563 33569 33577 33581 33587 rfl
private lemma piL_646_h : PiOk (fun x => (eval8 x 3595 33587 33589 33599 33601 33613 33617 33619 33623)) 33587 33629 3595 3603 := eval8_ok 3595 33587 33589 33599 33601 33613 33617 33619 33623 33629 rfl
private lemma piF_647_h : PiOk piF_647 33349 33629 3571 3603 := pi_node (pi_node piL_643_h piL_644_h) (pi_node piL_645_h piL_646_h)
private lemma piF_648_h : PiOk piF_648 33091 33629 3547 3603 := pi_node (pi_node piL_640_h (pi_node piL_641_h piL_642_h)) piF_647_h
private lemma piL_649_h : PiOk (fun x => (eval8 x 3603 33629 33637 33641 33647 33679 33703 33713 33721)) 33629 33739 3603 3611 := eval8_ok 3603 33629 33637 33641 33647 33679 33703 33713 33721 33739 rfl
private lemma piL_650_h : PiOk (fun x => (eval8 x 3611 33739 33749 33751 33757 33767 33769 33773 33791)) 33739 33797 3611 3619 := eval8_ok 3611 33739 33749 33751 33757 33767 33769 33773 33791 33797 rfl
private lemma piL_651_h : PiOk (fun x => (eval8 x 3619 33797 33809 33811 33827 33829 33851 33857 33863)) 33797 33871 3619 3627 := eval8_ok 3619 33797 33809 33811 33827 33829 33851 33857 33863 33871 rfl
private lemma piL_652_h : PiOk (fun x => (eval8 x 3627 33871 33889 33893 33911 33923 33931 33937 33941)) 33871 33961 3627 3635 := eval8_ok 3627 33871 33889 33893 33911 33923 33931 33937 33941 33961 rfl
private lemma piF_653_h : PiOk piF_653 33629 33961 3603 3635 := pi_node (pi_node piL_649_h piL_650_h) (pi_node piL_651_h piL_652_h)
private lemma piL_654_h : PiOk (fun x => (eval8 x 3635 33961 33967 33997 34019 34031 34033 34039 34057)) 33961 34061 3635 3643 := eval8_ok 3635 33961 33967 33997 34019 34031 34033 34039 34057 34061 rfl
private lemma piL_655_h : PiOk (fun x => (eval8 x 3643 34061 34123 34127 34129 34141 34147 34157 34159)) 34061 34171 3643 3651 := eval8_ok 3643 34061 34123 34127 34129 34141 34147 34157 34159 34171 rfl
private lemma piL_656_h : PiOk (fun x => (eval8 x 3651 34171 34183 34211 34213 34217 34231 34253 34259)) 34171 34261 3651 3659 := eval8_ok 3651 34171 34183 34211 34213 34217 34231 34253 34259 34261 rfl
private lemma piL_657_h : PiOk (fun x => (eval8 x 3659 34261 34267 34273 34283 34297 34301 34303 34313)) 34261 34319 3659 3667 := eval8_ok 3659 34261 34267 34273 34283 34297 34301 34303 34313 34319 rfl
private lemma piF_658_h : PiOk piF_658 33961 34319 3635 3667 := pi_node (pi_node piL_654_h piL_655_h) (pi_node piL_656_h piL_657_h)
private lemma piF_659_h : PiOk piF_659 33629 34319 3603 3667 := pi_node piF_653_h piF_658_h
private lemma piF_660_h : PiOk piF_660 33091 34319 3547 3667 := pi_node piF_648_h piF_659_h
private lemma piF_661_h : PiOk piF_661 31957 34319 3427 3667 := pi_node piF_639_h piF_660_h
private lemma piL_662_h : PiOk (fun x => (eval8 x 3667 34319 34327 34337 34351 34361 34367 34369 34381)) 34319 34403 3667 3675 := eval8_ok 3667 34319 34327 34337 34351 34361 34367 34369 34381 34403 rfl
private lemma piL_663_h : PiOk (fun x => (eval8 x 3675 34403 34421 34429 34439 34457 34469 34471 34483)) 34403 34487 3675 3683 := eval8_ok 3675 34403 34421 34429 34439 34457 34469 34471 34483 34487 rfl
private lemma piL_664_h : PiOk (fun x => (eval8 x 3683 34487 34499 34501 34511 34513 34519 34537 34543)) 34487 34549 3683 3691 := eval8_ok 3683 34487 34499 34501 34511 34513 34519 34537 34543 34549 rfl
private lemma piL_665_h : PiOk (fun x => (eval8 x 3691 34549 34583 34589 34591 34603 34607 34613 34631)) 34549 34649 3691 3699 := eval8_ok 3691 34549 34583 34589 34591 34603 34607 34613 34631 34649 rfl
private lemma piL_666_h : PiOk (fun x => (eval8 x 3699 34649 34651 34667 34673 34679 34687 34693 34703)) 34649 34721 3699 3707 := eval8_ok 3699 34649 34651 34667 34673 34679 34687 34693 34703 34721 rfl
private lemma piL_667_h : PiOk (fun x => (eval8 x 3707 34721 34729 34739 34747 34757 34759 34763 34781)) 34721 34807 3707 3715 := eval8_ok 3707 34721 34729 34739 34747 34757 34759 34763 34781 34807 rfl
private lemma piL_668_h : PiOk (fun x => (eval8 x 3715 34807 34819 34841 34843 34847 34849 34871 34877)) 34807 34883 3715 3723 := eval8_ok 3715 34807 34819 34841 34843 34847 34849 34871 34877 34883 rfl
private lemma piF_669_h : PiOk piF_669 34549 34883 3691 3723 := pi_node (pi_node piL_665_h piL_666_h) (pi_node piL_667_h piL_668_h)
private lemma piF_670_h : PiOk piF_670 34319 34883 3667 3723 := pi_node (pi_node piL_662_h (pi_node piL_663_h piL_664_h)) piF_669_h
private lemma piL_671_h : PiOk (fun x => (eval8 x 3723 34883 34897 34913 34919 34939 34949 34961 34963)) 34883 34981 3723 3731 := eval8_ok 3723 34883 34897 34913 34919 34939 34949 34961 34963 34981 rfl
private lemma piL_672_h : PiOk (fun x => (eval8 x 3731 34981 35023 35027 35051 35053 35059 35069 35081)) 34981 35083 3731 3739 := eval8_ok 3731 34981 35023 35027 35051 35053 35059 35069 35081 35083 rfl
private lemma piL_673_h : PiOk (fun x => (eval8 x 3739 35083 35089 35099 35107 35111 35117 35129 35141)) 35083 35149 3739 3747 := eval8_ok 3739 35083 35089 35099 35107 35111 35117 35129 35141 35149 rfl
private lemma piL_674_h : PiOk (fun x => (eval8 x 3747 35149 35153 35159 35171 35201 35221 35227 35251)) 35149 35257 3747 3755 := eval8_ok 3747 35149 35153 35159 35171 35201 35221 35227 35251 35257 rfl
private lemma piF_675_h : PiOk piF_675 34883 35257 3723 3755 := pi_node (pi_node piL_671_h piL_672_h) (pi_node piL_673_h piL_674_h)
private lemma piL_676_h : PiOk (fun x => (eval8 x 3755 35257 35267 35279 35281 35291 35311 35317 35323)) 35257 35327 3755 3763 := eval8_ok 3755 35257 35267 35279 35281 35291 35311 35317 35323 35327 rfl
private lemma piL_677_h : PiOk (fun x => (eval8 x 3763 35327 35339 35353 35363 35381 35393 35401 35407)) 35327 35419 3763 3771 := eval8_ok 3763 35327 35339 35353 35363 35381 35393 35401 35407 35419 rfl
private lemma piL_678_h : PiOk (fun x => (eval8 x 3771 35419 35423 35437 35447 35449 35461 35491 35507)) 35419 35509 3771 3779 := eval8_ok 3771 35419 35423 35437 35447 35449 35461 35491 35507 35509 rfl
private lemma piL_679_h : PiOk (fun x => (eval8 x 3779 35509 35521 35527 35531 35533 35537 35543 35569)) 35509 35573 3779 3787 := eval8_ok 3779 35509 35521 35527 35531 35533 35537 35543 35569 35573 rfl
private lemma piF_680_h : PiOk piF_680 35257 35573 3755 3787 := pi_node (pi_node piL_676_h piL_677_h) (pi_node piL_678_h piL_679_h)
private lemma piF_681_h : PiOk piF_681 34883 35573 3723 3787 := pi_node piF_675_h piF_680_h
private lemma piF_682_h : PiOk piF_682 34319 35573 3667 3787 := pi_node piF_670_h piF_681_h
private lemma piL_683_h : PiOk (fun x => (eval8 x 3787 35573 35591 35593 35597 35603 35617 35671 35677)) 35573 35729 3787 3795 := eval8_ok 3787 35573 35591 35593 35597 35603 35617 35671 35677 35729 rfl
private lemma piL_684_h : PiOk (fun x => (eval8 x 3795 35729 35731 35747 35753 35759 35771 35797 35801)) 35729 35803 3795 3803 := eval8_ok 3795 35729 35731 35747 35753 35759 35771 35797 35801 35803 rfl
private lemma piL_685_h : PiOk (fun x => (eval8 x 3803 35803 35809 35831 35837 35839 35851 35863 35869)) 35803 35879 3803 3811 := eval8_ok 3803 35803 35809 35831 35837 35839 35851 35863 35869 35879 rfl
private lemma piL_686_h : PiOk (fun x => (eval8 x 3811 35879 35897 35899 35911 35923 35933 35951 35963)) 35879 35969 3811 3819 := eval8_ok 3811 35879 35897 35899 35911 35923 35933 35951 35963 35969 rfl
private lemma piF_687_h : PiOk piF_687 35573 35969 3787 3819 := pi_node (pi_node piL_683_h piL_684_h) (pi_node piL_685_h piL_686_h)
private lemma piL_688_h : PiOk (fun x => (eval8 x 3819 35969 35977 35983 35993 35999 36007 36011 36013)) 35969 36017 3819 3827 := eval8_ok 3819 35969 35977 35983 35993 35999 36007 36011 36013 36017 rfl
private lemma piL_689_h : PiOk (fun x => (eval8 x 3827 36017 36037 36061 36067 36073 36083 36097 36107)) 36017 36109 3827 3835 := eval8_ok 3827 36017 36037 36061 36067 36073 36083 36097 36107 36109 rfl
private lemma piL_690_h : PiOk (fun x => (eval8 x 3835 36109 36131 36137 36151 36161 36187 36191 36209)) 36109 36217 3835 3843 := eval8_ok 3835 36109 36131 36137 36151 36161 36187 36191 36209 36217 rfl
private lemma piL_691_h : PiOk (fun x => (eval8 x 3843 36217 36229 36241 36251 36263 36269 36277 36293)) 36217 36299 3843 3851 := eval8_ok 3843 36217 36229 36241 36251 36263 36269 36277 36293 36299 rfl
private lemma piF_692_h : PiOk piF_692 35969 36299 3819 3851 := pi_node (pi_node piL_688_h piL_689_h) (pi_node piL_690_h piL_691_h)
private lemma piF_693_h : PiOk piF_693 35573 36299 3787 3851 := pi_node piF_687_h piF_692_h
private lemma piL_694_h : PiOk (fun x => (eval8 x 3851 36299 36307 36313 36319 36341 36343 36353 36373)) 36299 36383 3851 3859 := eval8_ok 3851 36299 36307 36313 36319 36341 36343 36353 36373 36383 rfl
private lemma piL_695_h : PiOk (fun x => (eval8 x 3859 36383 36389 36433 36451 36457 36467 36469 36473)) 36383 36479 3859 3867 := eval8_ok 3859 36383 36389 36433 36451 36457 36467 36469 36473 36479 rfl
private lemma piL_696_h : PiOk (fun x => (eval8 x 3867 36479 36493 36497 36523 36527 36529 36541 36551)) 36479 36559 3867 3875 := eval8_ok 3867 36479 36493 36497 36523 36527 36529 36541 36551 36559 rfl
private lemma piL_697_h : PiOk (fun x => (eval8 x 3875 36559 36563 36571 36583 36587 36599 36607 36629)) 36559 36637 3875 3883 := eval8_ok 3875 36559 36563 36571 36583 36587 36599 36607 36629 36637 rfl
private lemma piF_698_h : PiOk piF_698 36299 36637 3851 3883 := pi_node (pi_node piL_694_h piL_695_h) (pi_node piL_696_h piL_697_h)
private lemma piL_699_h : PiOk (fun x => (eval8 x 3883 36637 36643 36653 36671 36677 36683 36691 36697)) 36637 36709 3883 3891 := eval8_ok 3883 36637 36643 36653 36671 36677 36683 36691 36697 36709 rfl
private lemma piL_700_h : PiOk (fun x => (eval8 x 3891 36709 36713 36721 36739 36749 36761 36767 36779)) 36709 36781 3891 3899 := eval8_ok 3891 36709 36713 36721 36739 36749 36761 36767 36779 36781 rfl
private lemma piL_701_h : PiOk (fun x => (eval8 x 3899 36781 36787 36791 36793 36809 36821 36833 36847)) 36781 36857 3899 3907 := eval8_ok 3899 36781 36787 36791 36793 36809 36821 36833 36847 36857 rfl
private lemma piL_702_h : PiOk (fun x => (eval4 x 3907 36857 36871 36877 36887)) 36857 36888 3907 3911 := eval4_ok 3907 36857 36871 36877 36887 36888 rfl
private lemma piF_703_h : PiOk piF_703 36299 36888 3851 3911 := pi_node piF_698_h (pi_node (pi_node piL_699_h piL_700_h) (pi_node piL_701_h piL_702_h))
private lemma piF_704_h : PiOk piF_704 35573 36888 3787 3911 := pi_node piF_693_h piF_703_h
private lemma piF_705_h : PiOk piF_705 34319 36888 3667 3911 := pi_node piF_682_h piF_704_h
private lemma piF_706_h : PiOk piF_706 31957 36888 3427 3911 := pi_node piF_661_h piF_705_h
private lemma piF_707_h : PiOk piF_707 26879 36888 2947 3911 := pi_node piF_618_h piF_706_h
private lemma piF_708_h : PiOk piF_708 17191 36888 1979 3911 := pi_node piF_531_h piF_707_h
private lemma piF_709_h : PiOk piF_709 193 36888 43 3911 := pi_node piF_354_h piF_708_h

private lemma piS_head_ok : PiOk piHead 2 193 0 43 := (pi_node (pi_node (pi_node (pi_node (pi_node (pi_seg_sm 2 2 3 0 rfl) (pi_seg_sm 3 3 5 1 rfl)) (pi_node (pi_seg_sm 5 5 7 2 rfl) (pi_node (pi_seg_sm 7 7 11 3 rfl) (pi_seg_sm 11 11 13 4 rfl)))) (pi_node (pi_node (pi_seg_sm 13 13 17 5 rfl) (pi_seg_sm 17 17 19 6 rfl)) (pi_node (pi_seg_sm 19 19 23 7 rfl) (pi_node (pi_seg_sm 23 23 29 8 rfl) (pi_seg_sm 29 29 31 9 rfl))))) (pi_node (pi_node (pi_node (pi_seg_sm 31 31 37 10 rfl) (pi_seg_sm 37 37 41 11 rfl)) (pi_node (pi_seg_sm 41 41 43 12 rfl) (pi_node (pi_seg_sm 43 43 47 13 rfl) (pi_seg_sm 47 47 53 14 rfl)))) (pi_node (pi_node (pi_seg_sm 53 53 59 15 rfl) (pi_node (pi_seg_sm 59 59 61 16 rfl) (pi_seg_sm 61 61 67 17 rfl))) (pi_node (pi_seg_sm 67 67 71 18 rfl) (pi_node (pi_seg_sm 71 71 73 19 rfl) (pi_seg_sm 73 73 79 20 rfl)))))) (pi_node (pi_node (pi_node (pi_node (pi_seg_sm 79 79 83 21 rfl) (pi_seg_sm 83 83 89 22 rfl)) (pi_node (pi_seg_sm 89 89 97 23 rfl) (pi_node (pi_seg_sm 97 97 101 24 rfl) (pi_seg_sm 101 101 103 25 rfl)))) (pi_node (pi_node (pi_seg_sm 103 103 107 26 rfl) (pi_node (pi_seg_sm 107 107 109 27 rfl) (pi_seg_sm 109 109 113 28 rfl))) (pi_node (pi_seg_sm 113 113 127 29 rfl) (pi_node (pi_seg_sm 127 127 131 30 rfl) (pi_seg_sm 131 131 137 31 rfl))))) (pi_node (pi_node (pi_node (pi_seg_sm 137 137 139 32 rfl) (pi_seg_sm 139 139 149 33 rfl)) (pi_node (pi_seg_sm 149 149 151 34 rfl) (pi_node (pi_seg_sm 151 151 157 35 rfl) (pi_seg_sm 157 157 163 36 rfl)))) (pi_node (pi_node (pi_seg_sm 163 163 167 37 rfl) (pi_node (pi_seg_sm 167 167 173 38 rfl) (pi_seg_sm 173 173 179 39 rfl))) (pi_node (pi_seg_sm 179 179 181 40 rfl) (pi_node (pi_seg_sm 181 181 191 41 rfl) (pi_seg_sm 191 191 193 42 rfl)))))))
private lemma piS_tail_ok : PiOk piTail 193 36888 43 3911 := piF_709_h

private lemma piS_eq_pi {x : ℕ} (hx : x ≤ 36887) : piS x = pi x := by
  have h1 : pi (2 - 1) = 0 := pi_one
  obtain ⟨hH, h192⟩ := piS_head_ok h1
  obtain ⟨hT, _⟩ := piS_tail_ok h192
  unfold piS
  by_cases hx2 : x < 2
  · rw [blt_true hx2]; change 0 = pi x
    interval_cases x
    · exact pi_zero.symm
    · exact pi_one.symm
  · rw [blt_false (by omega)]; change cond (Nat.blt x 193) (piHead x) (piTail x) = pi x
    by_cases hx193 : x < 193
    · rw [blt_true hx193]; exact hH x (by omega) hx193
    · rw [blt_false (by omega)]; exact hT x (by omega) (by omega)

-- ---------------------------------------------------------------------------
-- Section 4: P370 primorial (primes ≤ 2531, valid up to 6,446,520)
-- ---------------------------------------------------------------------------
private def p370_0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
private def p370_1 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
private def p370_2 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]
private def p370_3 : List ℕ := [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
private def p370_4 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941]
private def p370_5 : List ℕ := [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163]
private def p370_6 : List ℕ := [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423]
private def p370_7 : List ℕ := [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619]
private def p370_8 : List ℕ := [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877]
private def p370_9 : List ℕ := [1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129]
private def p370_10 : List ℕ := [2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377]
private def p370_11 : List ℕ := [2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531]
private def p370All : List ℕ := p370_0 ++ p370_1 ++ p370_2 ++ p370_3 ++ p370_4 ++ p370_5 ++ p370_6 ++ p370_7 ++ p370_8 ++ p370_9 ++ p370_10 ++ p370_11
private def P370 : ℕ := 126932432901041250340717028684316103614607670050373578049965262569926521963127300562910186314431119265270274214731668375682718507403871584242633123619819288649406764439719605906927733074737535442321658221790340051319743012042985485354712465072095162179995404036121879999622508953516231983980246460564106537451560044884185574883064385569527300848473717362182720021826832550596699941240827806184289623700568204875258537324632817060413931059252086164654704076198773078884412068071674379311622664568431066197118064954185312678963273023776736063500562365093397022321902529724683871011779144600342843825102386856187768556095649525990186240211980572485052393575942528575073524673655905498819136569604707843646464256485485222734814684901350024427090240587431058812960371760570855358815242986385396347992957297126668113507578394140616753174980730141961856964262961017736127889240342678062707104459210627905204434626772100683074843949594852368445357269666207781171317381856556345331081819068541639811386145783121165239434260861236801701795204875342486553397264318039758816235610
private lemma P370_eq_prod : P370 = p370All.prod := by
  have h : P370 = p370_0.prod * p370_1.prod * p370_2.prod * p370_3.prod * p370_4.prod * p370_5.prod * p370_6.prod * p370_7.prod * p370_8.prod * p370_9.prod * p370_10.prod * p370_11.prod := rfl
  rw [h]; simp only [p370All, List.prod_append, mul_assoc]


private def chkChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | i, p :: ps => Nat.beq (piS p) (i + 1) && Nat.beq (piS (p - 1)) i && Nat.ble p 2531 && chkChunk (i + 1) ps

private lemma chkChunk_sound :
    ∀ i ps, chkChunk i ps = true →
      (∀ q ∈ ps, q.Prime ∧ q ≤ 2531) ∧
      (∀ j (hj : j < ps.length), pSeq (i + j) = ps.get ⟨j, hj⟩)
  | _, [], _ => And.intro (fun _ h => nomatch h) (fun _ hj => nomatch hj)
  | i, p :: ps, hok => by
    simp only [chkChunk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
    obtain ⟨⟨⟨hpi, hpim⟩, hle⟩, hrest⟩ := hok
    have hp_le : p ≤ 36887 := by omega
    have hpm1_le : p - 1 ≤ 36887 := by omega
    have hpi' : pi p = i + 1 := (piS_eq_pi hp_le).symm.trans hpi
    have hpim' : pi (p - 1) = i := (piS_eq_pi hpm1_le).symm.trans hpim
    have hp_prime : p.Prime := by
      by_contra hnp
      have := pi_step_not_prime hnp
      omega
    have hpeq : pSeq i = p := by
      have := primeAt_eq_of_prime_pi (k := i + 1) (by omega) hp_prime hpi'
      simpa [primeAt] using this
    obtain ⟨hA, hB⟩ := chkChunk_sound (i + 1) ps hrest
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact ⟨hp_prime, hle⟩
      · exact hA q hmem
    · intro j hj
      cases j with
      | zero => simpa using hpeq
      | succ j' =>
        have := hB j' (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private lemma chkP370_0 : chkChunk 0 p370_0 = true := rfl
private lemma chkP370_1 : chkChunk 32 p370_1 = true := rfl
private lemma chkP370_2 : chkChunk 64 p370_2 = true := rfl
private lemma chkP370_3 : chkChunk 96 p370_3 = true := rfl
private lemma chkP370_4 : chkChunk 128 p370_4 = true := rfl
private lemma chkP370_5 : chkChunk 160 p370_5 = true := rfl
private lemma chkP370_6 : chkChunk 192 p370_6 = true := rfl
private lemma chkP370_7 : chkChunk 224 p370_7 = true := rfl
private lemma chkP370_8 : chkChunk 256 p370_8 = true := rfl
private lemma chkP370_9 : chkChunk 288 p370_9 = true := rfl
private lemma chkP370_10 : chkChunk 320 p370_10 = true := rfl
private lemma chkP370_11 : chkChunk 352 p370_11 = true := rfl

private lemma p370All_primes : ∀ q ∈ p370All, q.Prime ∧ q ≤ 2531 := by
  intro q hq
  simp only [p370All, List.mem_append] at hq
  rcases hq with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)

  · exact (chkChunk_sound 0 p370_0 chkP370_0).1 q h
  · exact (chkChunk_sound 32 p370_1 chkP370_1).1 q h
  · exact (chkChunk_sound 64 p370_2 chkP370_2).1 q h
  · exact (chkChunk_sound 96 p370_3 chkP370_3).1 q h
  · exact (chkChunk_sound 128 p370_4 chkP370_4).1 q h
  · exact (chkChunk_sound 160 p370_5 chkP370_5).1 q h
  · exact (chkChunk_sound 192 p370_6 chkP370_6).1 q h
  · exact (chkChunk_sound 224 p370_7 chkP370_7).1 q h
  · exact (chkChunk_sound 256 p370_8 chkP370_8).1 q h
  · exact (chkChunk_sound 288 p370_9 chkP370_9).1 q h
  · exact (chkChunk_sound 320 p370_10 chkP370_10).1 q h
  · exact (chkChunk_sound 352 p370_11 chkP370_11).1 q h

private lemma p370_mem_of_prime_le {q : ℕ} (hq : q.Prime) (hle : q ≤ 2531) : q ∈ p370All := by
  have hpi_le : pi 2531 = 370 := by
    rw [← piS_eq_pi (by omega : 2531 ≤ 36887)]; rfl
  have hcnt : Nat.count Nat.Prime q < 370 := by
    have : Nat.count Nat.Prime q < pi q := by
      cases q with
      | zero => exact absurd hq Nat.not_prime_zero
      | succ r =>
        unfold pi
        rw [Nat.count_succ_eq_succ_count_iff.mpr hq]; omega
    have := pi_mono hle
    omega
  set j := Nat.count Nat.Prime q with hj_def
  have hjeq : pSeq j = q := Nat.nth_count hq
  rw [← hjeq]
  have hmem_at : ∀ i (ps : List ℕ), chkChunk i ps = true →
      ∀ k, k < ps.length → pSeq (i + k) ∈ ps := fun i ps hc k hk => by
    have := (chkChunk_sound i ps hc).2 k hk
    rw [this]; exact List.get_mem _ _

  have hget : ∀ (k : ℕ), k < 370 → pSeq k ∈ p370All := fun k hk => by
    by_cases h0 : 0 ≤ k ∧ k < 32
    · have hm := hmem_at 0 p370_0 chkP370_0 (k - 0) (by have : p370_0.length = 32 := rfl; omega)
      rw [show 0 + (k - 0) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))))))))
    by_cases h1 : 32 ≤ k ∧ k < 64
    · have hm := hmem_at 32 p370_1 chkP370_1 (k - 32) (by have : p370_1.length = 32 := rfl; omega)
      rw [show 32 + (k - 32) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))))))
    by_cases h2 : 64 ≤ k ∧ k < 96
    · have hm := hmem_at 64 p370_2 chkP370_2 (k - 64) (by have : p370_2.length = 32 := rfl; omega)
      rw [show 64 + (k - 64) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))))
    by_cases h3 : 96 ≤ k ∧ k < 128
    · have hm := hmem_at 96 p370_3 chkP370_3 (k - 96) (by have : p370_3.length = 32 := rfl; omega)
      rw [show 96 + (k - 96) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))))
    by_cases h4 : 128 ≤ k ∧ k < 160
    · have hm := hmem_at 128 p370_4 chkP370_4 (k - 128) (by have : p370_4.length = 32 := rfl; omega)
      rw [show 128 + (k - 128) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
    by_cases h5 : 160 ≤ k ∧ k < 192
    · have hm := hmem_at 160 p370_5 chkP370_5 (k - 160) (by have : p370_5.length = 32 := rfl; omega)
      rw [show 160 + (k - 160) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
    by_cases h6 : 192 ≤ k ∧ k < 224
    · have hm := hmem_at 192 p370_6 chkP370_6 (k - 192) (by have : p370_6.length = 32 := rfl; omega)
      rw [show 192 + (k - 192) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
    by_cases h7 : 224 ≤ k ∧ k < 256
    · have hm := hmem_at 224 p370_7 chkP370_7 (k - 224) (by have : p370_7.length = 32 := rfl; omega)
      rw [show 224 + (k - 224) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
    by_cases h8 : 256 ≤ k ∧ k < 288
    · have hm := hmem_at 256 p370_8 chkP370_8 (k - 256) (by have : p370_8.length = 32 := rfl; omega)
      rw [show 256 + (k - 256) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
    by_cases h9 : 288 ≤ k ∧ k < 320
    · have hm := hmem_at 288 p370_9 chkP370_9 (k - 288) (by have : p370_9.length = 32 := rfl; omega)
      rw [show 288 + (k - 288) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inl (Or.inl (Or.inr hm))
    by_cases h10 : 320 ≤ k ∧ k < 352
    · have hm := hmem_at 320 p370_10 chkP370_10 (k - 320) (by have : p370_10.length = 32 := rfl; omega)
      rw [show 320 + (k - 320) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inl (Or.inr hm)
    by_cases h11 : 352 ≤ k ∧ k < 370
    · have hm := hmem_at 352 p370_11 chkP370_11 (k - 352) (by have : p370_11.length = 18 := rfl; omega)
      rw [show 352 + (k - 352) = k by omega] at hm
      simp only [p370All, List.mem_append]; exact Or.inr hm
    omega
  exact hget j hcnt


private lemma prime_iff_gcd370 {m : ℕ} (h1 : 2531 < m) (h2 : m < 6446521) :
    m.Prime ↔ Nat.gcd m P370 = 1 := by
  have hno : ∀ q, 2531 < q → q < 2539 → ¬ q.Prime := by
    intro q hq1 hq2 hqp
    have hg1 : Nat.gcd q P43 = 1 := (prime_iff_gcd43 (by omega) (by omega)).mp hqp
    have hbf : Nat.beq (Nat.gcd q P43) 1 = false := by
      interval_cases q <;> rfl
    exact beq_eq_false_iff.mp hbf hg1
  rw [P370_eq_prod]
  constructor
  · intro hp
    by_contra hne
    have hq := Nat.minFac_prime hne
    have hqd : (Nat.gcd m p370All.prod).minFac ∣ Nat.gcd m p370All.prod := Nat.minFac_dvd _
    have hqm : (Nat.gcd m p370All.prod).minFac ∣ m := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqL : (Nat.gcd m p370All.prod).minFac ∣ p370All.prod := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hmeq : (Nat.gcd m p370All.prod).minFac = m := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqm
    have ⟨r, hr, hqr⟩ := prime_dvd_list_prod hq hqL
    have ⟨hrp, hrb⟩ := p370All_primes r hr
    have hreq : (Nat.gcd m p370All.prod).minFac = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
    omega
  · intro hg
    by_contra hnp
    have hq := Nat.minFac_prime (by omega : m ≠ 1)
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hlt : m.minFac < 2539 := by nlinarith
    have hleB : m.minFac ≤ 2531 := by
      by_contra hc; exact hno m.minFac (by omega) hlt hq
    have hmem : m.minFac ∈ p370All := p370_mem_of_prime_le hq hleB
    have hdG : m.minFac ∣ Nat.gcd m p370All.prod :=
      Nat.dvd_gcd (Nat.minFac_dvd m) (List.dvd_prod hmem)
    rw [hg] at hdG
    exact hq.not_dvd_one hdG

-- ---------------------------------------------------------------------------
-- Section 5: Meissel formula and specialized phi_5..phi_42
-- ---------------------------------------------------------------------------

private lemma phi_zero (a : ℕ) : phi 0 a = 0 := by
  simp [phi]

private lemma phi_le_mono (x y a : ℕ) (h : x ≤ y) : phi x a ≤ phi y a := by
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
  exact ⟨⟨hm.1.1, le_trans hm.1.2 h⟩, hm.2⟩

private lemma phi_dvd_card (x k : ℕ) :
    ((Finset.Icc 1 x).filter (fun m => (∀ i < k, ¬ pSeq i ∣ m) ∧ pSeq k ∣ m)).card =
    phi (x / pSeq k) k := by
  apply Finset.card_bij (fun m _ => m / pSeq k)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    have hpk := pSeq_prime k
    obtain ⟨r, rfl⟩ := hm.2.2
    have hrm : pSeq k * r / pSeq k = r := Nat.mul_div_cancel_left r hpk.pos
    rw [hrm]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hr0; push Not at hr0
      have : r = 0 := by omega
      subst this; simp at hm
    · exact (Nat.le_div_iff_mul_le hpk.pos).mpr (by simpa [mul_comm] using hm.1.2)
    · intro i hi hdvd
      exact hm.2.1 i hi (dvd_mul_of_dvd_right hdvd (pSeq k))
  · intro a ha b hb heq
    simp only [Finset.mem_filter] at ha hb
    obtain ⟨ra, rfl⟩ := ha.2.2
    obtain ⟨rb, rfl⟩ := hb.2.2
    have hpk := (pSeq_prime k).pos
    rw [Nat.mul_div_cancel_left ra hpk, Nat.mul_div_cancel_left rb hpk] at heq
    rw [heq]
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    refine ⟨pSeq k * r, ?_, Nat.mul_div_cancel_left r (pSeq_prime k).pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hpk := pSeq_prime k
    refine ⟨⟨by nlinarith [hpk.two_le, hr.1.1], ?_⟩, ⟨?_, dvd_mul_right _ _⟩⟩
    · have := (Nat.le_div_iff_mul_le hpk.pos).mp hr.1.2
      nlinarith
    · intro i hi hdvd
      rcases (pSeq_prime i).prime.dvd_or_dvd hdvd with h1 | h2
      · have heq := (Nat.prime_dvd_prime_iff_eq (pSeq_prime i) hpk).mp h1
        have hlt := pSeq_strictMono hi
        omega
      · exact hr.2 i hi h2

private lemma phi_succ (x k : ℕ) : phi x (k + 1) + phi (x / pSeq k) k = phi x k := by
  classical
  have hpart :
      ((Finset.Icc 1 x).filter (fun m => ∀ i < k, ¬ pSeq i ∣ m)).card =
      ((Finset.Icc 1 x).filter (fun m => (∀ i < k, ¬ pSeq i ∣ m) ∧ ¬ pSeq k ∣ m)).card +
      ((Finset.Icc 1 x).filter (fun m => (∀ i < k, ¬ pSeq i ∣ m) ∧ pSeq k ∣ m)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext m
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_filter]
      intro m _ h1 h2
      exact h1.2 h2.2
  have heq_succ :
      ((Finset.Icc 1 x).filter (fun m => (∀ i < k, ¬ pSeq i ∣ m) ∧ ¬ pSeq k ∣ m)) =
      ((Finset.Icc 1 x).filter (fun m => ∀ i < k + 1, ¬ pSeq i ∣ m)) := by
    ext m; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hm, h1, h2⟩
      exact ⟨hm, fun i hi => by
        by_cases hlt : i < k
        · exact h1 i hlt
        · have : i = k := by omega
          subst this; exact h2⟩
    · rintro ⟨hm, h⟩
      exact ⟨hm, fun i hi => h i (by omega), h k (by omega)⟩
  unfold phi
  rw [hpart, ← heq_succ]
  congr 1
  exact (phi_dvd_card x k).symm

private lemma coprime_iff_minFac_ge {m k : ℕ} (hm : 2 ≤ m) :
    (∀ i < k, ¬ pSeq i ∣ m) ↔ pSeq k ≤ m.minFac := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hq := Nat.minFac_prime (by omega : m ≠ 1)
    set i := Nat.count Nat.Prime m.minFac
    have hpi : pSeq i = m.minFac := Nat.nth_count hq
    have hik : i < k := by
      by_contra hge
      push Not at hge
      have := pSeq_strictMono.monotone hge
      omega
    exact h i hik (hpi ▸ Nat.minFac_dvd m)
  · intro hge i hi hdvd
    have hq := Nat.minFac_le_of_dvd (pSeq_prime i).two_le hdvd
    have hlt := pSeq_strictMono hi
    omega

private lemma phi_lt_prime (x k : ℕ) (hx1 : 1 ≤ x) (hx2 : x < pSeq k) : phi x k = 1 := by
  have heq : (Finset.Icc 1 x).filter (fun m => ∀ i < k, ¬ pSeq i ∣ m) = {1} := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hcop⟩
      by_contra hne1
      have hge := (coprime_iff_minFac_ge (by omega : 2 ≤ m)).mp hcop
      have hle := Nat.minFac_le (by omega : 0 < m)
      omega
    · rintro rfl
      exact ⟨⟨le_rfl, hx1⟩, fun i _ hdvd => (pSeq_prime i).not_dvd_one hdvd⟩
  simp [phi, heq]

private lemma card_primes_Icc (lo hi : ℕ) :
    ((Finset.Icc lo hi).filter Nat.Prime).card = pi hi - pi (lo - 1) := by
  have h1 : ∀ n, ((Finset.range n).filter Nat.Prime).card = Nat.count Nat.Prime n := fun n => by
    rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.Icc lo hi).filter Nat.Prime =
      (Finset.range (hi + 1)).filter Nat.Prime \ (Finset.range lo).filter Nat.Prime := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨by omega, c⟩, fun ⟨d, _⟩ => by omega⟩,
           fun ⟨⟨a, c⟩, nd⟩ => ⟨⟨by by_contra h; exact nd ⟨by omega, c⟩, by omega⟩, c⟩⟩
  by_cases hlo : lo = 0
  · subst hlo
    have : (Finset.Icc 0 hi).filter Nat.Prime = (Finset.range (hi + 1)).filter Nat.Prime := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      exact ⟨fun ⟨⟨_, b⟩, c⟩ => ⟨by omega, c⟩, fun ⟨a, c⟩ => ⟨⟨by omega, by omega⟩, c⟩⟩
    rw [this, h1, pi_zero]; simp [pi]
  · have hle : lo ≤ hi + 1 ∨ hi + 1 < lo := by omega
    rcases hle with hle | hgt
    · have hsub' : (Finset.range lo).filter Nat.Prime ⊆ (Finset.range (hi + 1)).filter Nat.Prime := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        exact ⟨by omega, hm.2⟩
      rw [hsub, Finset.card_sdiff_of_subset hsub', h1, h1]
      simp only [pi, show lo - 1 + 1 = lo by omega]
    · have hempty : (Finset.Icc lo hi).filter Nat.Prime = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        intro ⟨⟨h1, h2⟩, _⟩; omega
      rw [hempty, Finset.card_empty]
      have : pi hi ≤ pi (lo - 1) := pi_mono (by omega)
      omega

private lemma phi_lt_sq (x k : ℕ) (hx1 : pSeq k ≤ x) (hx2 : x < pSeq k * pSeq k) :
    phi x k = 1 + pi x - k := by
  have hpart :
      (Finset.Icc 1 x).filter (fun m => ∀ i < k, ¬ pSeq i ∣ m) =
      {1} ∪ (Finset.Icc (pSeq k) x).filter Nat.Prime := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hcop⟩
      by_cases h1 : m = 1
      · exact Or.inl h1
      · right
        have hmin := (coprime_iff_minFac_ge (by omega : 2 ≤ m)).mp hcop
        have hp : m.Prime := by
          by_contra hnp
          have hsq : m.minFac * m.minFac ≤ m := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
          have : pSeq k * pSeq k ≤ m.minFac * m.minFac := Nat.mul_le_mul hmin hmin
          omega
        exact ⟨⟨le_trans hmin (Nat.minFac_le (by omega)), hm2⟩, hp⟩
    · rintro (rfl | ⟨⟨hlo, hhi⟩, hp⟩)
      · exact ⟨⟨le_rfl, le_trans (by have := pSeq_two_le k; omega : 1 ≤ pSeq k) hx1⟩,
          fun i _ hdvd => (pSeq_prime i).not_dvd_one hdvd⟩
      · refine ⟨⟨le_trans (by have := pSeq_two_le k; omega : 1 ≤ pSeq k) hlo, hhi⟩, fun i hi hdvd => ?_⟩
        have heq := (Nat.prime_dvd_prime_iff_eq (pSeq_prime i) hp).mp hdvd
        have := pSeq_strictMono hi
        omega
  have hdisj : Disjoint {1} ((Finset.Icc (pSeq k) x).filter Nat.Prime) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_filter, Finset.mem_Icc]
    intro ⟨⟨h1, _⟩, _⟩; have := pSeq_two_le k; omega
  rw [phi, hpart, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, card_primes_Icc]
  have hpkm1 : pi (pSeq k - 1) = k := by
    have := pi_step_prime (pSeq_prime k)
    rw [pi_pSeq k] at this; omega
  rw [hpkm1]
  have hge : k ≤ pi x := by
    have := pi_mono hx1; rw [pi_pSeq k] at this; omega
  have h1_le : k ≤ 1 + pi x := by omega
  have : 1 + (pi x - k) = 1 + pi x - k := by omega
  exact this

private lemma phi_eq_step_form (x k : ℕ) :
    phi x (k + 1) =
    if x = 0 then 0
    else if x < pSeq (k + 1) then 1
    else if x < pSeq (k + 1) * pSeq (k + 1) then 1 + pi x - (k + 1)
    else phi x k - phi (x / pSeq k) k := by
  by_cases h0 : x = 0
  · subst h0; simp [phi_zero]
  · simp only [h0, ↓reduceIte]
    by_cases hlt : x < pSeq (k + 1)
    · simp only [hlt, ↓reduceIte]; exact phi_lt_prime x (k + 1) (by omega) hlt
    · simp only [hlt, ↓reduceIte]
      by_cases hsq : x < pSeq (k + 1) * pSeq (k + 1)
      · simp only [hsq, ↓reduceIte]; exact phi_lt_sq x (k + 1) (by omega) hsq
      · simp only [hsq, ↓reduceIte]
        have := phi_succ x k
        omega

-- Phi_5 periodicity mod 2310
private lemma coprime_2310_iff (m : ℕ) :
    (∀ i < 5, ¬ pSeq i ∣ m) ↔ Nat.gcd m 2310 = 1 := by
  have hp0 : pSeq 0 = 2 := Nat.nth_prime_zero_eq_two
  have hp1 : pSeq 1 = 3 := Nat.nth_prime_one_eq_three
  have hp2 : pSeq 2 = 5 := Nat.nth_prime_two_eq_five
  have hp3 : pSeq 3 = 7 := by
    have := primeAt_eq_of_prime_pi (k := 4) (p := 7) (by omega) (by decide)
      ((piS_eq_pi (by omega)).symm.trans rfl)
    simp only [primeAt] at this; exact this
  have hp4 : pSeq 4 = 11 := by
    have := primeAt_eq_of_prime_pi (k := 5) (p := 11) (by omega) (by decide)
      ((piS_eq_pi (by omega)).symm.trans rfl)
    simp only [primeAt] at this; exact this
  have hprod : (2310 : ℕ) = [2, 3, 5, 7, 11].prod := by rfl
  constructor
  · intro h
    by_contra hne
    have hq := Nat.minFac_prime hne
    have hqd := Nat.minFac_dvd (Nat.gcd m 2310)
    have hqm := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqP := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    rw [hprod] at hqP
    have ⟨r, hr, hqr⟩ := prime_dvd_list_prod hq hqP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have : (Nat.gcd m 2310).minFac = 2 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqr
      exact h 0 (by omega) (hp0 ▸ this ▸ hqm)
    · have : (Nat.gcd m 2310).minFac = 3 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqr
      exact h 1 (by omega) (hp1 ▸ this ▸ hqm)
    · have : (Nat.gcd m 2310).minFac = 5 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqr
      exact h 2 (by omega) (hp2 ▸ this ▸ hqm)
    · have : (Nat.gcd m 2310).minFac = 7 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqr
      exact h 3 (by omega) (hp3 ▸ this ▸ hqm)
    · have : (Nat.gcd m 2310).minFac = 11 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqr
      exact h 4 (by omega) (hp4 ▸ this ▸ hqm)
  · intro hg i hi hdvd
    have hd : pSeq i ∣ 2310 := by
      interval_cases i <;> simp [hp0, hp1, hp2, hp3, hp4]
    have := Nat.dvd_gcd hdvd hd
    rw [hg] at this
    exact (pSeq_prime i).not_dvd_one this

private lemma phi5_eq_mod (h480 : phi 2309 5 = 480) (m : ℕ) :
    phi m 5 = (m / 2310) * 480 + phi (m % 2310) 5 := by
  classical
  have hgcd_mod_eq : ∀ a b : ℕ, Nat.gcd (a % b) b = Nat.gcd a b := fun a b => by
    rw [Nat.gcd_comm a b]; exact (Nat.gcd_rec b a).symm
  have hshift : ∀ q r : ℕ, phi (q * 2310 + r) 5 = q * 480 + phi r 5 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : (Finset.Icc 1 ((q + 1) * 2310 + r)).filter (fun x => ∀ i < 5, ¬ pSeq i ∣ x) =
          (Finset.Icc 1 (q * 2310 + r)).filter (fun x => ∀ i < 5, ¬ pSeq i ∣ x) ∪
          (Finset.Icc (q * 2310 + r + 1) ((q + 1) * 2310 + r)).filter (fun x => ∀ i < 5, ¬ pSeq i ∣ x) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
        exact ⟨fun ⟨⟨h1, h2⟩, hc⟩ =>
            if hle : x ≤ q * 2310 + r then Or.inl ⟨⟨h1, hle⟩, hc⟩
            else Or.inr ⟨⟨by omega, h2⟩, hc⟩,
          fun h => h.elim
            (fun ⟨⟨h1, h2⟩, hc⟩ => ⟨⟨h1, by nlinarith⟩, hc⟩)
            (fun ⟨⟨h1, h2⟩, hc⟩ => ⟨⟨by omega, h2⟩, hc⟩)⟩
      have hdisj : Disjoint
          ((Finset.Icc 1 (q * 2310 + r)).filter (fun x => ∀ i < 5, ¬ pSeq i ∣ x))
          ((Finset.Icc (q * 2310 + r + 1) ((q + 1) * 2310 + r)).filter (fun x => ∀ i < 5, ¬ pSeq i ∣ x)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
        omega
      have hblock : ((Finset.Icc (q * 2310 + r + 1) ((q + 1) * 2310 + r)).filter
          (fun x => ∀ i < 5, ¬ pSeq i ∣ x)).card = 480 := by
        have hbij : ((Finset.Icc (q * 2310 + r + 1) ((q + 1) * 2310 + r)).filter
            (fun x => ∀ i < 5, ¬ pSeq i ∣ x)).card =
            ((Finset.Icc 1 2309).filter (fun y => ∀ i < 5, ¬ pSeq i ∣ y)).card := by
          apply Finset.card_bij (fun x _ => x % 2310)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
            have hcg : Nat.gcd x 2310 = 1 := (coprime_2310_iff x).mp hx.2
            have hmg : Nat.gcd (x % 2310) 2310 = 1 := by rw [hgcd_mod_eq]; exact hcg
            have hpos : 0 < x % 2310 := by
              by_contra h0; push Not at h0
              have : x % 2310 = 0 := by omega
              rw [this, Nat.gcd_zero_left] at hmg; omega
            exact ⟨⟨hpos, by have := Nat.mod_lt x (by omega : 0 < 2310); omega⟩,
              (coprime_2310_iff _).mpr hmg⟩
          · intro x hx y hy heq
            simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
            omega
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_Icc] at hy
            set a := q * 2310 + r
            set t := (a + 1) + (y + 2310 - (a + 1) % 2310) % 2310
            have hmod : t % 2310 = y := by omega
            refine ⟨t, ?_, hmod⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            have hmg : Nat.gcd y 2310 = 1 := (coprime_2310_iff y).mp hy.2
            have htg : Nat.gcd t 2310 = 1 := by rw [← hgcd_mod_eq, hmod]; exact hmg
            exact ⟨⟨by omega, by omega⟩, (coprime_2310_iff t).mpr htg⟩
        rw [hbij]; unfold phi at h480; convert h480
      calc phi ((q + 1) * 2310 + r) 5
          = phi (q * 2310 + r) 5 + 480 := by
              have hu := Finset.card_union_of_disjoint hdisj
              rw [← hsplit, hblock] at hu
              unfold phi
              convert hu
        _ = (q * 480 + phi r 5) + 480 := by rw [ih]
        _ = (q + 1) * 480 + phi r 5 := by ring
  have hdiv : (m / 2310) * 2310 + m % 2310 = m := by omega
  conv_lhs => rw [← hdiv]
  exact hshift (m / 2310) (m % 2310)

private def phi5Mod (r : ℕ) : ℕ := (cond (Nat.blt r 1153) (cond (Nat.blt r 577) (cond (Nat.blt r 283) (cond (Nat.blt r 139) (cond (Nat.blt r 67) (cond (Nat.blt r 31) (cond (Nat.blt r 17) (cond (Nat.blt r 1) 0 (cond (Nat.blt r 13) 1 2)) (cond (Nat.blt r 23) (cond (Nat.blt r 19) 3 4) (cond (Nat.blt r 29) 5 6))) (cond (Nat.blt r 47) (cond (Nat.blt r 41) (cond (Nat.blt r 37) 7 8) (cond (Nat.blt r 43) 9 10)) (cond (Nat.blt r 59) (cond (Nat.blt r 53) 11 12) (cond (Nat.blt r 61) 13 14)))) (cond (Nat.blt r 101) (cond (Nat.blt r 79) (cond (Nat.blt r 71) 15 (cond (Nat.blt r 73) 16 17)) (cond (Nat.blt r 89) (cond (Nat.blt r 83) 18 19) (cond (Nat.blt r 97) 20 21))) (cond (Nat.blt r 113) (cond (Nat.blt r 107) (cond (Nat.blt r 103) 22 23) (cond (Nat.blt r 109) 24 25)) (cond (Nat.blt r 131) (cond (Nat.blt r 127) 26 27) (cond (Nat.blt r 137) 28 29))))) (cond (Nat.blt r 221) (cond (Nat.blt r 173) (cond (Nat.blt r 157) (cond (Nat.blt r 149) 30 (cond (Nat.blt r 151) 31 32)) (cond (Nat.blt r 167) (cond (Nat.blt r 163) 33 34) (cond (Nat.blt r 169) 35 36))) (cond (Nat.blt r 193) (cond (Nat.blt r 181) (cond (Nat.blt r 179) 37 38) (cond (Nat.blt r 191) 39 40)) (cond (Nat.blt r 199) (cond (Nat.blt r 197) 41 42) (cond (Nat.blt r 211) 43 44)))) (cond (Nat.blt r 247) (cond (Nat.blt r 229) (cond (Nat.blt r 223) 45 (cond (Nat.blt r 227) 46 47)) (cond (Nat.blt r 239) (cond (Nat.blt r 233) 48 49) (cond (Nat.blt r 241) 50 51))) (cond (Nat.blt r 269) (cond (Nat.blt r 257) (cond (Nat.blt r 251) 52 53) (cond (Nat.blt r 263) 54 55)) (cond (Nat.blt r 277) (cond (Nat.blt r 271) 56 57) (cond (Nat.blt r 281) 58 59)))))) (cond (Nat.blt r 433) (cond (Nat.blt r 361) (cond (Nat.blt r 317) (cond (Nat.blt r 299) (cond (Nat.blt r 289) 60 (cond (Nat.blt r 293) 61 62)) (cond (Nat.blt r 311) (cond (Nat.blt r 307) 63 64) (cond (Nat.blt r 313) 65 66))) (cond (Nat.blt r 347) (cond (Nat.blt r 331) (cond (Nat.blt r 323) 67 68) (cond (Nat.blt r 337) 69 70)) (cond (Nat.blt r 353) (cond (Nat.blt r 349) 71 72) (cond (Nat.blt r 359) 73 74)))) (cond (Nat.blt r 391) (cond (Nat.blt r 377) (cond (Nat.blt r 367) 75 (cond (Nat.blt r 373) 76 77)) (cond (Nat.blt r 383) (cond (Nat.blt r 379) 78 79) (cond (Nat.blt r 389) 80 81))) (cond (Nat.blt r 409) (cond (Nat.blt r 401) (cond (Nat.blt r 397) 82 83) (cond (Nat.blt r 403) 84 85)) (cond (Nat.blt r 421) (cond (Nat.blt r 419) 86 87) (cond (Nat.blt r 431) 88 89))))) (cond (Nat.blt r 503) (cond (Nat.blt r 463) (cond (Nat.blt r 443) (cond (Nat.blt r 437) 90 (cond (Nat.blt r 439) 91 92)) (cond (Nat.blt r 457) (cond (Nat.blt r 449) 93 94) (cond (Nat.blt r 461) 95 96))) (cond (Nat.blt r 487) (cond (Nat.blt r 479) (cond (Nat.blt r 467) 97 98) (cond (Nat.blt r 481) 99 100)) (cond (Nat.blt r 493) (cond (Nat.blt r 491) 101 102) (cond (Nat.blt r 499) 103 104)))) (cond (Nat.blt r 541) (cond (Nat.blt r 523) (cond (Nat.blt r 509) 105 (cond (Nat.blt r 521) 106 107)) (cond (Nat.blt r 529) (cond (Nat.blt r 527) 108 109) (cond (Nat.blt r 533) 110 111))) (cond (Nat.blt r 559) (cond (Nat.blt r 551) (cond (Nat.blt r 547) 112 113) (cond (Nat.blt r 557) 114 115)) (cond (Nat.blt r 569) (cond (Nat.blt r 563) 116 117) (cond (Nat.blt r 571) 118 119))))))) (cond (Nat.blt r 863) (cond (Nat.blt r 719) (cond (Nat.blt r 647) (cond (Nat.blt r 611) (cond (Nat.blt r 593) (cond (Nat.blt r 587) 120 (cond (Nat.blt r 589) 121 122)) (cond (Nat.blt r 601) (cond (Nat.blt r 599) 123 124) (cond (Nat.blt r 607) 125 126))) (cond (Nat.blt r 629) (cond (Nat.blt r 617) (cond (Nat.blt r 613) 127 128) (cond (Nat.blt r 619) 129 130)) (cond (Nat.blt r 641) (cond (Nat.blt r 631) 131 132) (cond (Nat.blt r 643) 133 134)))) (cond (Nat.blt r 683) (cond (Nat.blt r 661) (cond (Nat.blt r 653) 135 (cond (Nat.blt r 659) 136 137)) (cond (Nat.blt r 673) (cond (Nat.blt r 667) 138 139) (cond (Nat.blt r 677) 140 141))) (cond (Nat.blt r 701) (cond (Nat.blt r 691) (cond (Nat.blt r 689) 142 143) (cond (Nat.blt r 697) 144 145)) (cond (Nat.blt r 709) (cond (Nat.blt r 703) 146 147) (cond (Nat.blt r 713) 148 149))))) (cond (Nat.blt r 797) (cond (Nat.blt r 757) (cond (Nat.blt r 733) (cond (Nat.blt r 727) 150 (cond (Nat.blt r 731) 151 152)) (cond (Nat.blt r 743) (cond (Nat.blt r 739) 153 154) (cond (Nat.blt r 751) 155 156))) (cond (Nat.blt r 773) (cond (Nat.blt r 767) (cond (Nat.blt r 761) 157 158) (cond (Nat.blt r 769) 159 160)) (cond (Nat.blt r 787) (cond (Nat.blt r 779) 161 162) (cond (Nat.blt r 793) 163 164)))) (cond (Nat.blt r 827) (cond (Nat.blt r 811) (cond (Nat.blt r 799) 165 (cond (Nat.blt r 809) 166 167)) (cond (Nat.blt r 821) (cond (Nat.blt r 817) 168 169) (cond (Nat.blt r 823) 170 171))) (cond (Nat.blt r 851) (cond (Nat.blt r 839) (cond (Nat.blt r 829) 172 173) (cond (Nat.blt r 841) 174 175)) (cond (Nat.blt r 857) (cond (Nat.blt r 853) 176 177) (cond (Nat.blt r 859) 178 179)))))) (cond (Nat.blt r 1009) (cond (Nat.blt r 941) (cond (Nat.blt r 899) (cond (Nat.blt r 881) (cond (Nat.blt r 871) 180 (cond (Nat.blt r 877) 181 182)) (cond (Nat.blt r 887) (cond (Nat.blt r 883) 183 184) (cond (Nat.blt r 893) 185 186))) (cond (Nat.blt r 919) (cond (Nat.blt r 907) (cond (Nat.blt r 901) 187 188) (cond (Nat.blt r 911) 189 190)) (cond (Nat.blt r 929) (cond (Nat.blt r 923) 191 192) (cond (Nat.blt r 937) 193 194)))) (cond (Nat.blt r 971) (cond (Nat.blt r 949) (cond (Nat.blt r 943) 195 (cond (Nat.blt r 947) 196 197)) (cond (Nat.blt r 961) (cond (Nat.blt r 953) 198 199) (cond (Nat.blt r 967) 200 201))) (cond (Nat.blt r 991) (cond (Nat.blt r 983) (cond (Nat.blt r 977) 202 203) (cond (Nat.blt r 989) 204 205)) (cond (Nat.blt r 1003) (cond (Nat.blt r 997) 206 207) (cond (Nat.blt r 1007) 208 209))))) (cond (Nat.blt r 1079) (cond (Nat.blt r 1037) (cond (Nat.blt r 1021) (cond (Nat.blt r 1013) 210 (cond (Nat.blt r 1019) 211 212)) (cond (Nat.blt r 1031) (cond (Nat.blt r 1027) 213 214) (cond (Nat.blt r 1033) 215 216))) (cond (Nat.blt r 1061) (cond (Nat.blt r 1049) (cond (Nat.blt r 1039) 217 218) (cond (Nat.blt r 1051) 219 220)) (cond (Nat.blt r 1069) (cond (Nat.blt r 1063) 221 222) (cond (Nat.blt r 1073) 223 224)))) (cond (Nat.blt r 1109) (cond (Nat.blt r 1091) (cond (Nat.blt r 1081) 225 (cond (Nat.blt r 1087) 226 227)) (cond (Nat.blt r 1097) (cond (Nat.blt r 1093) 228 229) (cond (Nat.blt r 1103) 230 231))) (cond (Nat.blt r 1129) (cond (Nat.blt r 1121) (cond (Nat.blt r 1117) 232 233) (cond (Nat.blt r 1123) 234 235)) (cond (Nat.blt r 1147) (cond (Nat.blt r 1139) 236 237) (cond (Nat.blt r 1151) 238 239)))))))) (cond (Nat.blt r 1723) (cond (Nat.blt r 1439) (cond (Nat.blt r 1297) (cond (Nat.blt r 1229) (cond (Nat.blt r 1189) (cond (Nat.blt r 1163) (cond (Nat.blt r 1157) 240 (cond (Nat.blt r 1159) 241 242)) (cond (Nat.blt r 1181) (cond (Nat.blt r 1171) 243 244) (cond (Nat.blt r 1187) 245 246))) (cond (Nat.blt r 1213) (cond (Nat.blt r 1201) (cond (Nat.blt r 1193) 247 248) (cond (Nat.blt r 1207) 249 250)) (cond (Nat.blt r 1219) (cond (Nat.blt r 1217) 251 252) (cond (Nat.blt r 1223) 253 254)))) (cond (Nat.blt r 1261) (cond (Nat.blt r 1241) (cond (Nat.blt r 1231) 255 (cond (Nat.blt r 1237) 256 257)) (cond (Nat.blt r 1249) (cond (Nat.blt r 1247) 258 259) (cond (Nat.blt r 1259) 260 261))) (cond (Nat.blt r 1279) (cond (Nat.blt r 1273) (cond (Nat.blt r 1271) 262 263) (cond (Nat.blt r 1277) 264 265)) (cond (Nat.blt r 1289) (cond (Nat.blt r 1283) 266 267) (cond (Nat.blt r 1291) 268 269))))) (cond (Nat.blt r 1367) (cond (Nat.blt r 1327) (cond (Nat.blt r 1307) (cond (Nat.blt r 1301) 270 (cond (Nat.blt r 1303) 271 272)) (cond (Nat.blt r 1319) (cond (Nat.blt r 1313) 273 274) (cond (Nat.blt r 1321) 275 276))) (cond (Nat.blt r 1349) (cond (Nat.blt r 1339) (cond (Nat.blt r 1333) 277 278) (cond (Nat.blt r 1343) 279 280)) (cond (Nat.blt r 1361) (cond (Nat.blt r 1357) 281 282) (cond (Nat.blt r 1363) 283 284)))) (cond (Nat.blt r 1403) (cond (Nat.blt r 1381) (cond (Nat.blt r 1369) 285 (cond (Nat.blt r 1373) 286 287)) (cond (Nat.blt r 1391) (cond (Nat.blt r 1387) 288 289) (cond (Nat.blt r 1399) 290 291))) (cond (Nat.blt r 1423) (cond (Nat.blt r 1411) (cond (Nat.blt r 1409) 292 293) (cond (Nat.blt r 1417) 294 295)) (cond (Nat.blt r 1429) (cond (Nat.blt r 1427) 296 297) (cond (Nat.blt r 1433) 298 299)))))) (cond (Nat.blt r 1583) (cond (Nat.blt r 1511) (cond (Nat.blt r 1471) (cond (Nat.blt r 1453) (cond (Nat.blt r 1447) 300 (cond (Nat.blt r 1451) 301 302)) (cond (Nat.blt r 1459) (cond (Nat.blt r 1457) 303 304) (cond (Nat.blt r 1469) 305 306))) (cond (Nat.blt r 1489) (cond (Nat.blt r 1483) (cond (Nat.blt r 1481) 307 308) (cond (Nat.blt r 1487) 309 310)) (cond (Nat.blt r 1499) (cond (Nat.blt r 1493) 311 312) (cond (Nat.blt r 1501) 313 314)))) (cond (Nat.blt r 1543) (cond (Nat.blt r 1523) (cond (Nat.blt r 1513) 315 (cond (Nat.blt r 1517) 316 317)) (cond (Nat.blt r 1537) (cond (Nat.blt r 1531) 318 319) (cond (Nat.blt r 1541) 320 321))) (cond (Nat.blt r 1567) (cond (Nat.blt r 1553) (cond (Nat.blt r 1549) 322 323) (cond (Nat.blt r 1559) 324 325)) (cond (Nat.blt r 1577) (cond (Nat.blt r 1571) 326 327) (cond (Nat.blt r 1579) 328 329))))) (cond (Nat.blt r 1657) (cond (Nat.blt r 1619) (cond (Nat.blt r 1601) (cond (Nat.blt r 1591) 330 (cond (Nat.blt r 1597) 331 332)) (cond (Nat.blt r 1609) (cond (Nat.blt r 1607) 333 334) (cond (Nat.blt r 1613) 335 336))) (cond (Nat.blt r 1637) (cond (Nat.blt r 1627) (cond (Nat.blt r 1621) 337 338) (cond (Nat.blt r 1633) 339 340)) (cond (Nat.blt r 1649) (cond (Nat.blt r 1643) 341 342) (cond (Nat.blt r 1651) 343 344)))) (cond (Nat.blt r 1693) (cond (Nat.blt r 1669) (cond (Nat.blt r 1663) 345 (cond (Nat.blt r 1667) 346 347)) (cond (Nat.blt r 1681) (cond (Nat.blt r 1679) 348 349) (cond (Nat.blt r 1691) 350 351))) (cond (Nat.blt r 1709) (cond (Nat.blt r 1699) (cond (Nat.blt r 1697) 352 353) (cond (Nat.blt r 1703) 354 355)) (cond (Nat.blt r 1717) (cond (Nat.blt r 1711) 356 357) (cond (Nat.blt r 1721) 358 359))))))) (cond (Nat.blt r 2021) (cond (Nat.blt r 1873) (cond (Nat.blt r 1801) (cond (Nat.blt r 1759) (cond (Nat.blt r 1741) (cond (Nat.blt r 1733) 360 (cond (Nat.blt r 1739) 361 362)) (cond (Nat.blt r 1751) (cond (Nat.blt r 1747) 363 364) (cond (Nat.blt r 1753) 365 366))) (cond (Nat.blt r 1781) (cond (Nat.blt r 1769) (cond (Nat.blt r 1763) 367 368) (cond (Nat.blt r 1777) 369 370)) (cond (Nat.blt r 1787) (cond (Nat.blt r 1783) 371 372) (cond (Nat.blt r 1789) 373 374)))) (cond (Nat.blt r 1831) (cond (Nat.blt r 1817) (cond (Nat.blt r 1807) 375 (cond (Nat.blt r 1811) 376 377)) (cond (Nat.blt r 1823) (cond (Nat.blt r 1819) 378 379) (cond (Nat.blt r 1829) 380 381))) (cond (Nat.blt r 1853) (cond (Nat.blt r 1847) (cond (Nat.blt r 1843) 382 383) (cond (Nat.blt r 1849) 384 385)) (cond (Nat.blt r 1867) (cond (Nat.blt r 1861) 386 387) (cond (Nat.blt r 1871) 388 389))))) (cond (Nat.blt r 1943) (cond (Nat.blt r 1909) (cond (Nat.blt r 1889) (cond (Nat.blt r 1877) 390 (cond (Nat.blt r 1879) 391 392)) (cond (Nat.blt r 1901) (cond (Nat.blt r 1891) 393 394) (cond (Nat.blt r 1907) 395 396))) (cond (Nat.blt r 1927) (cond (Nat.blt r 1919) (cond (Nat.blt r 1913) 397 398) (cond (Nat.blt r 1921) 399 400)) (cond (Nat.blt r 1933) (cond (Nat.blt r 1931) 401 402) (cond (Nat.blt r 1937) 403 404)))) (cond (Nat.blt r 1979) (cond (Nat.blt r 1957) (cond (Nat.blt r 1949) 405 (cond (Nat.blt r 1951) 406 407)) (cond (Nat.blt r 1963) (cond (Nat.blt r 1961) 408 409) (cond (Nat.blt r 1973) 410 411))) (cond (Nat.blt r 1999) (cond (Nat.blt r 1993) (cond (Nat.blt r 1987) 412 413) (cond (Nat.blt r 1997) 414 415)) (cond (Nat.blt r 2011) (cond (Nat.blt r 2003) 416 417) (cond (Nat.blt r 2017) 418 419)))))) (cond (Nat.blt r 2161) (cond (Nat.blt r 2087) (cond (Nat.blt r 2053) (cond (Nat.blt r 2033) (cond (Nat.blt r 2027) 420 (cond (Nat.blt r 2029) 421 422)) (cond (Nat.blt r 2041) (cond (Nat.blt r 2039) 423 424) (cond (Nat.blt r 2047) 425 426))) (cond (Nat.blt r 2071) (cond (Nat.blt r 2063) (cond (Nat.blt r 2059) 427 428) (cond (Nat.blt r 2069) 429 430)) (cond (Nat.blt r 2081) (cond (Nat.blt r 2077) 431 432) (cond (Nat.blt r 2083) 433 434)))) (cond (Nat.blt r 2129) (cond (Nat.blt r 2111) (cond (Nat.blt r 2089) 435 (cond (Nat.blt r 2099) 436 437)) (cond (Nat.blt r 2117) (cond (Nat.blt r 2113) 438 439) (cond (Nat.blt r 2119) 440 441))) (cond (Nat.blt r 2143) (cond (Nat.blt r 2137) (cond (Nat.blt r 2131) 442 443) (cond (Nat.blt r 2141) 444 445)) (cond (Nat.blt r 2153) (cond (Nat.blt r 2147) 446 447) (cond (Nat.blt r 2159) 448 449))))) (cond (Nat.blt r 2239) (cond (Nat.blt r 2203) (cond (Nat.blt r 2179) (cond (Nat.blt r 2171) 450 (cond (Nat.blt r 2173) 451 452)) (cond (Nat.blt r 2197) (cond (Nat.blt r 2183) 453 454) (cond (Nat.blt r 2201) 455 456))) (cond (Nat.blt r 2221) (cond (Nat.blt r 2209) (cond (Nat.blt r 2207) 457 458) (cond (Nat.blt r 2213) 459 460)) (cond (Nat.blt r 2231) (cond (Nat.blt r 2227) 461 462) (cond (Nat.blt r 2237) 463 464)))) (cond (Nat.blt r 2273) (cond (Nat.blt r 2257) (cond (Nat.blt r 2249) (cond (Nat.blt r 2243) 465 466) (cond (Nat.blt r 2251) 467 468)) (cond (Nat.blt r 2267) (cond (Nat.blt r 2263) 469 470) (cond (Nat.blt r 2269) 471 472))) (cond (Nat.blt r 2291) (cond (Nat.blt r 2281) (cond (Nat.blt r 2279) 473 474) (cond (Nat.blt r 2287) 475 476)) (cond (Nat.blt r 2297) (cond (Nat.blt r 2293) 477 478) (cond (Nat.blt r 2309) 479 480)))))))))

private def isCop2310 (r : ℕ) : Bool :=
  !(Nat.beq (r % 2) 0) && !(Nat.beq (r % 3) 0) && !(Nat.beq (r % 5) 0) &&
  !(Nat.beq (r % 7) 0) && !(Nat.beq (r % 11) 0)

private lemma isCop2310_iff (r : ℕ) : isCop2310 r = true ↔ ∀ i < 5, ¬ pSeq i ∣ r := by
  have hp0 : pSeq 0 = 2 := Nat.nth_prime_zero_eq_two
  have hp1 : pSeq 1 = 3 := Nat.nth_prime_one_eq_three
  have hp2 : pSeq 2 = 5 := Nat.nth_prime_two_eq_five
  have hp3 : pSeq 3 = 7 := by
    have := primeAt_eq_of_prime_pi (k := 4) (p := 7) (by omega) (by decide)
      ((piS_eq_pi (by omega)).symm.trans rfl)
    simp only [primeAt] at this; exact this
  have hp4 : pSeq 4 = 11 := by
    have := primeAt_eq_of_prime_pi (k := 5) (p := 11) (by omega) (by decide)
      ((piS_eq_pi (by omega)).symm.trans rfl)
    simp only [primeAt] at this; exact this
  simp only [isCop2310, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨d2, d3⟩, d5⟩, d7⟩, d11⟩ i hi hdvd
    interval_cases i
    · rw [hp0] at hdvd; exact d2 (Nat.mod_eq_zero_of_dvd hdvd)
    · rw [hp1] at hdvd; exact d3 (Nat.mod_eq_zero_of_dvd hdvd)
    · rw [hp2] at hdvd; exact d5 (Nat.mod_eq_zero_of_dvd hdvd)
    · rw [hp3] at hdvd; exact d7 (Nat.mod_eq_zero_of_dvd hdvd)
    · rw [hp4] at hdvd; exact d11 (Nat.mod_eq_zero_of_dvd hdvd)
  · intro h
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact fun hz => h 0 (by omega) (hp0 ▸ Nat.dvd_of_mod_eq_zero hz)
    · exact fun hz => h 1 (by omega) (hp1 ▸ Nat.dvd_of_mod_eq_zero hz)
    · exact fun hz => h 2 (by omega) (hp2 ▸ Nat.dvd_of_mod_eq_zero hz)
    · exact fun hz => h 3 (by omega) (hp3 ▸ Nat.dvd_of_mod_eq_zero hz)
    · exact fun hz => h 4 (by omega) (hp4 ▸ Nat.dvd_of_mod_eq_zero hz)

private lemma phi_step_r (r acc : ℕ) (hr : 1 ≤ r) (hacc : phi (r - 1) 5 = acc) :
    phi r 5 = cond (isCop2310 r) (acc + 1) acc := by
  classical
  have hsplit : (Finset.Icc 1 r).filter (fun m => ∀ i < 5, ¬ pSeq i ∣ m) =
      (Finset.Icc 1 (r - 1)).filter (fun m => ∀ i < 5, ¬ pSeq i ∣ m) ∪
      (if isCop2310 r then {r} else ∅) := by
    ext m
    by_cases hc : isCop2310 r = true
    · simp only [hc, ↓reduceIte, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨h1, h2⟩, hcp⟩ =>
          if hmr : m = r then Or.inr hmr else Or.inl ⟨⟨h1, by omega⟩, hcp⟩,
        fun h => h.elim
          (fun ⟨⟨h1, h2⟩, hcp⟩ => ⟨⟨h1, by omega⟩, hcp⟩)
          (fun hmr => by rw [hmr]; exact ⟨⟨hr, le_rfl⟩, (isCop2310_iff r).mp hc⟩)⟩
    · have hf : isCop2310 r = false := by cases hb : isCop2310 r <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Finset.union_empty,
        Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, hcp⟩ =>
          ⟨⟨h1, by
            have hne : m ≠ r := fun hmr => hc ((isCop2310_iff r).mpr (hmr ▸ hcp))
            omega⟩, hcp⟩,
        fun ⟨⟨h1, h2⟩, hcp⟩ => ⟨⟨h1, by omega⟩, hcp⟩⟩
  have hdisj : Disjoint
      ((Finset.Icc 1 (r - 1)).filter (fun m => ∀ i < 5, ¬ pSeq i ∣ m))
      (if isCop2310 r then {r} else ∅) := by
    split_ifs with hc
    · rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · simp
  have hu := Finset.card_union_of_disjoint hdisj
  rw [← hsplit] at hu
  have hphi_r : phi r 5 =
      ((Finset.Icc 1 (r - 1)).filter (fun m => ∀ i < 5, ¬ pSeq i ∣ m)).card +
      (if isCop2310 r then ({r} : Finset ℕ) else ∅).card := by
    unfold phi; convert hu
  have hphi_prev : ((Finset.Icc 1 (r - 1)).filter (fun m => ∀ i < 5, ¬ pSeq i ∣ m)).card = acc := by
    unfold phi at hacc; convert hacc
  rw [hphi_r, hphi_prev]
  cases hb : isCop2310 r <;> simp

private def chkPhi5Tree : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, r, acc =>
    let acc' := cond (isCop2310 r) (acc + 1) acc
    (Nat.beq (phi5Mod r) acc', acc')
  | d + 1, r, acc =>
    let p1 := chkPhi5Tree d r acc
    let p2 := chkPhi5Tree d (r + 2 ^ d) p1.2
    (p1.1 && p2.1, p2.2)

private lemma chkPhi5Tree_sound :
    ∀ d r acc, 1 ≤ r → phi (r - 1) 5 = acc →
      let res := chkPhi5Tree d r acc
      (res.1 = true → ∀ x, r ≤ x → x < r + 2 ^ d → phi5Mod x = phi x 5) ∧
      phi (r + 2 ^ d - 1) 5 = res.2
  | 0, r, acc, hr, hacc => by
    dsimp only [chkPhi5Tree, pow_zero]
    have hstep := phi_step_r r acc hr hacc
    refine ⟨fun hok x hx1 hx2 => ?_, by simpa using hstep⟩
    have hxr : x = r := by omega
    subst hxr
    exact (Nat.beq_eq.mp hok).trans hstep.symm
  | d + 1, r, acc, hr, hacc => by
    dsimp only [chkPhi5Tree]
    set p1 := chkPhi5Tree d r acc
    set p2 := chkPhi5Tree d (r + 2 ^ d) p1.2
    have ih1 := chkPhi5Tree_sound d r acc hr hacc
    have hmid : phi (r + 2 ^ d - 1) 5 = p1.2 := ih1.2
    have hpow_pos : 0 < 2 ^ d := Nat.two_pow_pos d
    have ih2 := chkPhi5Tree_sound d (r + 2 ^ d) p1.2 (by omega) hmid
    have hpow : r + 2 ^ d + 2 ^ d = r + 2 ^ (d + 1) := by ring
    refine ⟨fun hok x hx1 hx2 => ?_, by rw [← hpow]; exact ih2.2⟩
    simp only [Bool.and_eq_true] at hok
    by_cases hlt : x < r + 2 ^ d
    · exact ih1.1 hok.1 x hx1 hlt
    · exact ih2.1 hok.2 x (by omega) (by omega)

private lemma chkPhi5_b0 : chkPhi5Tree 6 1 0 = (true, 14) := rfl
private lemma chkPhi5_b1 : chkPhi5Tree 6 65 14 = (true, 27) := rfl
private lemma chkPhi5_b2 : chkPhi5Tree 6 129 27 = (true, 40) := rfl
private lemma chkPhi5_b3 : chkPhi5Tree 6 193 40 = (true, 53) := rfl
private lemma chkPhi5_b4 : chkPhi5Tree 6 257 53 = (true, 67) := rfl
private lemma chkPhi5_b5 : chkPhi5Tree 6 321 67 = (true, 80) := rfl
private lemma chkPhi5_b6 : chkPhi5Tree 6 385 80 = (true, 93) := rfl
private lemma chkPhi5_b7 : chkPhi5Tree 6 449 93 = (true, 106) := rfl
private lemma chkPhi5_b8 : chkPhi5Tree 6 513 106 = (true, 119) := rfl
private lemma chkPhi5_b9 : chkPhi5Tree 6 577 119 = (true, 132) := rfl
private lemma chkPhi5_b10 : chkPhi5Tree 6 641 132 = (true, 147) := rfl
private lemma chkPhi5_b11 : chkPhi5Tree 6 705 147 = (true, 159) := rfl
private lemma chkPhi5_b12 : chkPhi5Tree 6 769 159 = (true, 173) := rfl
private lemma chkPhi5_b13 : chkPhi5Tree 6 833 173 = (true, 186) := rfl
private lemma chkPhi5_b14 : chkPhi5Tree 6 897 186 = (true, 199) := rfl
private lemma chkPhi5_b15 : chkPhi5Tree 6 961 199 = (true, 213) := rfl
private lemma chkPhi5_b16 : chkPhi5Tree 6 1025 213 = (true, 227) := rfl
private lemma chkPhi5_b17 : chkPhi5Tree 6 1089 227 = (true, 239) := rfl
private lemma chkPhi5_b18 : chkPhi5Tree 6 1153 239 = (true, 251) := rfl
private lemma chkPhi5_b19 : chkPhi5Tree 6 1217 251 = (true, 266) := rfl
private lemma chkPhi5_b20 : chkPhi5Tree 6 1281 266 = (true, 280) := rfl
private lemma chkPhi5_b21 : chkPhi5Tree 6 1345 280 = (true, 292) := rfl
private lemma chkPhi5_b22 : chkPhi5Tree 6 1409 292 = (true, 307) := rfl
private lemma chkPhi5_b23 : chkPhi5Tree 6 1473 307 = (true, 319) := rfl
private lemma chkPhi5_b24 : chkPhi5Tree 6 1537 319 = (true, 332) := rfl
private lemma chkPhi5_b25 : chkPhi5Tree 6 1601 332 = (true, 346) := rfl
private lemma chkPhi5_b26 : chkPhi5Tree 6 1665 346 = (true, 360) := rfl
private lemma chkPhi5_b27 : chkPhi5Tree 6 1729 360 = (true, 374) := rfl
private lemma chkPhi5_b28 : chkPhi5Tree 6 1793 374 = (true, 386) := rfl
private lemma chkPhi5_b29 : chkPhi5Tree 6 1857 386 = (true, 399) := rfl
private lemma chkPhi5_b30 : chkPhi5Tree 6 1921 399 = (true, 412) := rfl
private lemma chkPhi5_b31 : chkPhi5Tree 6 1985 412 = (true, 426) := rfl
private lemma chkPhi5_b32 : chkPhi5Tree 6 2049 426 = (true, 438) := rfl
private lemma chkPhi5_b33 : chkPhi5Tree 6 2113 438 = (true, 452) := rfl
private lemma chkPhi5_b34 : chkPhi5Tree 6 2177 452 = (true, 465) := rfl
private lemma chkPhi5_b35 : chkPhi5Tree 6 2241 465 = (true, 479) := rfl
private lemma chkPhi5_b36 : chkPhi5Tree 2 2305 479 = (true, 479) := rfl
private lemma chkPhi5_b37 : chkPhi5Tree 0 2309 479 = (true, 480) := rfl

private lemma phi5Mod_eq_phi (r : ℕ) (hr : r < 2310) : phi5Mod r = phi r 5 := by
  by_cases h0 : r = 0
  · subst h0; rw [phi_zero]; rfl
  have s_init : phi 0 5 = 0 := phi_zero 5
  have s0 := chkPhi5Tree_sound 6 1 0 (by omega) s_init
  rw [chkPhi5_b0] at s0
  have s1 := chkPhi5Tree_sound 6 65 14 (by omega) (by simpa using s0.2)
  rw [chkPhi5_b1] at s1
  have s2 := chkPhi5Tree_sound 6 129 27 (by omega) (by simpa using s1.2)
  rw [chkPhi5_b2] at s2
  have s3 := chkPhi5Tree_sound 6 193 40 (by omega) (by simpa using s2.2)
  rw [chkPhi5_b3] at s3
  have s4 := chkPhi5Tree_sound 6 257 53 (by omega) (by simpa using s3.2)
  rw [chkPhi5_b4] at s4
  have s5 := chkPhi5Tree_sound 6 321 67 (by omega) (by simpa using s4.2)
  rw [chkPhi5_b5] at s5
  have s6 := chkPhi5Tree_sound 6 385 80 (by omega) (by simpa using s5.2)
  rw [chkPhi5_b6] at s6
  have s7 := chkPhi5Tree_sound 6 449 93 (by omega) (by simpa using s6.2)
  rw [chkPhi5_b7] at s7
  have s8 := chkPhi5Tree_sound 6 513 106 (by omega) (by simpa using s7.2)
  rw [chkPhi5_b8] at s8
  have s9 := chkPhi5Tree_sound 6 577 119 (by omega) (by simpa using s8.2)
  rw [chkPhi5_b9] at s9
  have s10 := chkPhi5Tree_sound 6 641 132 (by omega) (by simpa using s9.2)
  rw [chkPhi5_b10] at s10
  have s11 := chkPhi5Tree_sound 6 705 147 (by omega) (by simpa using s10.2)
  rw [chkPhi5_b11] at s11
  have s12 := chkPhi5Tree_sound 6 769 159 (by omega) (by simpa using s11.2)
  rw [chkPhi5_b12] at s12
  have s13 := chkPhi5Tree_sound 6 833 173 (by omega) (by simpa using s12.2)
  rw [chkPhi5_b13] at s13
  have s14 := chkPhi5Tree_sound 6 897 186 (by omega) (by simpa using s13.2)
  rw [chkPhi5_b14] at s14
  have s15 := chkPhi5Tree_sound 6 961 199 (by omega) (by simpa using s14.2)
  rw [chkPhi5_b15] at s15
  have s16 := chkPhi5Tree_sound 6 1025 213 (by omega) (by simpa using s15.2)
  rw [chkPhi5_b16] at s16
  have s17 := chkPhi5Tree_sound 6 1089 227 (by omega) (by simpa using s16.2)
  rw [chkPhi5_b17] at s17
  have s18 := chkPhi5Tree_sound 6 1153 239 (by omega) (by simpa using s17.2)
  rw [chkPhi5_b18] at s18
  have s19 := chkPhi5Tree_sound 6 1217 251 (by omega) (by simpa using s18.2)
  rw [chkPhi5_b19] at s19
  have s20 := chkPhi5Tree_sound 6 1281 266 (by omega) (by simpa using s19.2)
  rw [chkPhi5_b20] at s20
  have s21 := chkPhi5Tree_sound 6 1345 280 (by omega) (by simpa using s20.2)
  rw [chkPhi5_b21] at s21
  have s22 := chkPhi5Tree_sound 6 1409 292 (by omega) (by simpa using s21.2)
  rw [chkPhi5_b22] at s22
  have s23 := chkPhi5Tree_sound 6 1473 307 (by omega) (by simpa using s22.2)
  rw [chkPhi5_b23] at s23
  have s24 := chkPhi5Tree_sound 6 1537 319 (by omega) (by simpa using s23.2)
  rw [chkPhi5_b24] at s24
  have s25 := chkPhi5Tree_sound 6 1601 332 (by omega) (by simpa using s24.2)
  rw [chkPhi5_b25] at s25
  have s26 := chkPhi5Tree_sound 6 1665 346 (by omega) (by simpa using s25.2)
  rw [chkPhi5_b26] at s26
  have s27 := chkPhi5Tree_sound 6 1729 360 (by omega) (by simpa using s26.2)
  rw [chkPhi5_b27] at s27
  have s28 := chkPhi5Tree_sound 6 1793 374 (by omega) (by simpa using s27.2)
  rw [chkPhi5_b28] at s28
  have s29 := chkPhi5Tree_sound 6 1857 386 (by omega) (by simpa using s28.2)
  rw [chkPhi5_b29] at s29
  have s30 := chkPhi5Tree_sound 6 1921 399 (by omega) (by simpa using s29.2)
  rw [chkPhi5_b30] at s30
  have s31 := chkPhi5Tree_sound 6 1985 412 (by omega) (by simpa using s30.2)
  rw [chkPhi5_b31] at s31
  have s32 := chkPhi5Tree_sound 6 2049 426 (by omega) (by simpa using s31.2)
  rw [chkPhi5_b32] at s32
  have s33 := chkPhi5Tree_sound 6 2113 438 (by omega) (by simpa using s32.2)
  rw [chkPhi5_b33] at s33
  have s34 := chkPhi5Tree_sound 6 2177 452 (by omega) (by simpa using s33.2)
  rw [chkPhi5_b34] at s34
  have s35 := chkPhi5Tree_sound 6 2241 465 (by omega) (by simpa using s34.2)
  rw [chkPhi5_b35] at s35
  have s36 := chkPhi5Tree_sound 2 2305 479 (by omega) (by simpa using s35.2)
  rw [chkPhi5_b36] at s36
  have s37 := chkPhi5Tree_sound 0 2309 479 (by omega) (by simpa using s36.2)
  rw [chkPhi5_b37] at s37
  by_cases c0 : r < 65
  · exact s0.1 rfl r (by omega) c0
  by_cases c1 : r < 129
  · exact s1.1 rfl r (by omega) c1
  by_cases c2 : r < 193
  · exact s2.1 rfl r (by omega) c2
  by_cases c3 : r < 257
  · exact s3.1 rfl r (by omega) c3
  by_cases c4 : r < 321
  · exact s4.1 rfl r (by omega) c4
  by_cases c5 : r < 385
  · exact s5.1 rfl r (by omega) c5
  by_cases c6 : r < 449
  · exact s6.1 rfl r (by omega) c6
  by_cases c7 : r < 513
  · exact s7.1 rfl r (by omega) c7
  by_cases c8 : r < 577
  · exact s8.1 rfl r (by omega) c8
  by_cases c9 : r < 641
  · exact s9.1 rfl r (by omega) c9
  by_cases c10 : r < 705
  · exact s10.1 rfl r (by omega) c10
  by_cases c11 : r < 769
  · exact s11.1 rfl r (by omega) c11
  by_cases c12 : r < 833
  · exact s12.1 rfl r (by omega) c12
  by_cases c13 : r < 897
  · exact s13.1 rfl r (by omega) c13
  by_cases c14 : r < 961
  · exact s14.1 rfl r (by omega) c14
  by_cases c15 : r < 1025
  · exact s15.1 rfl r (by omega) c15
  by_cases c16 : r < 1089
  · exact s16.1 rfl r (by omega) c16
  by_cases c17 : r < 1153
  · exact s17.1 rfl r (by omega) c17
  by_cases c18 : r < 1217
  · exact s18.1 rfl r (by omega) c18
  by_cases c19 : r < 1281
  · exact s19.1 rfl r (by omega) c19
  by_cases c20 : r < 1345
  · exact s20.1 rfl r (by omega) c20
  by_cases c21 : r < 1409
  · exact s21.1 rfl r (by omega) c21
  by_cases c22 : r < 1473
  · exact s22.1 rfl r (by omega) c22
  by_cases c23 : r < 1537
  · exact s23.1 rfl r (by omega) c23
  by_cases c24 : r < 1601
  · exact s24.1 rfl r (by omega) c24
  by_cases c25 : r < 1665
  · exact s25.1 rfl r (by omega) c25
  by_cases c26 : r < 1729
  · exact s26.1 rfl r (by omega) c26
  by_cases c27 : r < 1793
  · exact s27.1 rfl r (by omega) c27
  by_cases c28 : r < 1857
  · exact s28.1 rfl r (by omega) c28
  by_cases c29 : r < 1921
  · exact s29.1 rfl r (by omega) c29
  by_cases c30 : r < 1985
  · exact s30.1 rfl r (by omega) c30
  by_cases c31 : r < 2049
  · exact s31.1 rfl r (by omega) c31
  by_cases c32 : r < 2113
  · exact s32.1 rfl r (by omega) c32
  by_cases c33 : r < 2177
  · exact s33.1 rfl r (by omega) c33
  by_cases c34 : r < 2241
  · exact s34.1 rfl r (by omega) c34
  by_cases c35 : r < 2305
  · exact s35.1 rfl r (by omega) c35
  by_cases c36 : r < 2309
  · exact s36.1 rfl r (by omega) c36
  exact s37.1 rfl r (by omega) (by omega)

private lemma phi_2309_5_eq : phi 2309 5 = 480 := by
  have s_init : phi 0 5 = 0 := phi_zero 5
  have s0 := chkPhi5Tree_sound 6 1 0 (by omega) s_init
  rw [chkPhi5_b0] at s0
  have s1 := chkPhi5Tree_sound 6 65 14 (by omega) (by simpa using s0.2)
  rw [chkPhi5_b1] at s1
  have s2 := chkPhi5Tree_sound 6 129 27 (by omega) (by simpa using s1.2)
  rw [chkPhi5_b2] at s2
  have s3 := chkPhi5Tree_sound 6 193 40 (by omega) (by simpa using s2.2)
  rw [chkPhi5_b3] at s3
  have s4 := chkPhi5Tree_sound 6 257 53 (by omega) (by simpa using s3.2)
  rw [chkPhi5_b4] at s4
  have s5 := chkPhi5Tree_sound 6 321 67 (by omega) (by simpa using s4.2)
  rw [chkPhi5_b5] at s5
  have s6 := chkPhi5Tree_sound 6 385 80 (by omega) (by simpa using s5.2)
  rw [chkPhi5_b6] at s6
  have s7 := chkPhi5Tree_sound 6 449 93 (by omega) (by simpa using s6.2)
  rw [chkPhi5_b7] at s7
  have s8 := chkPhi5Tree_sound 6 513 106 (by omega) (by simpa using s7.2)
  rw [chkPhi5_b8] at s8
  have s9 := chkPhi5Tree_sound 6 577 119 (by omega) (by simpa using s8.2)
  rw [chkPhi5_b9] at s9
  have s10 := chkPhi5Tree_sound 6 641 132 (by omega) (by simpa using s9.2)
  rw [chkPhi5_b10] at s10
  have s11 := chkPhi5Tree_sound 6 705 147 (by omega) (by simpa using s10.2)
  rw [chkPhi5_b11] at s11
  have s12 := chkPhi5Tree_sound 6 769 159 (by omega) (by simpa using s11.2)
  rw [chkPhi5_b12] at s12
  have s13 := chkPhi5Tree_sound 6 833 173 (by omega) (by simpa using s12.2)
  rw [chkPhi5_b13] at s13
  have s14 := chkPhi5Tree_sound 6 897 186 (by omega) (by simpa using s13.2)
  rw [chkPhi5_b14] at s14
  have s15 := chkPhi5Tree_sound 6 961 199 (by omega) (by simpa using s14.2)
  rw [chkPhi5_b15] at s15
  have s16 := chkPhi5Tree_sound 6 1025 213 (by omega) (by simpa using s15.2)
  rw [chkPhi5_b16] at s16
  have s17 := chkPhi5Tree_sound 6 1089 227 (by omega) (by simpa using s16.2)
  rw [chkPhi5_b17] at s17
  have s18 := chkPhi5Tree_sound 6 1153 239 (by omega) (by simpa using s17.2)
  rw [chkPhi5_b18] at s18
  have s19 := chkPhi5Tree_sound 6 1217 251 (by omega) (by simpa using s18.2)
  rw [chkPhi5_b19] at s19
  have s20 := chkPhi5Tree_sound 6 1281 266 (by omega) (by simpa using s19.2)
  rw [chkPhi5_b20] at s20
  have s21 := chkPhi5Tree_sound 6 1345 280 (by omega) (by simpa using s20.2)
  rw [chkPhi5_b21] at s21
  have s22 := chkPhi5Tree_sound 6 1409 292 (by omega) (by simpa using s21.2)
  rw [chkPhi5_b22] at s22
  have s23 := chkPhi5Tree_sound 6 1473 307 (by omega) (by simpa using s22.2)
  rw [chkPhi5_b23] at s23
  have s24 := chkPhi5Tree_sound 6 1537 319 (by omega) (by simpa using s23.2)
  rw [chkPhi5_b24] at s24
  have s25 := chkPhi5Tree_sound 6 1601 332 (by omega) (by simpa using s24.2)
  rw [chkPhi5_b25] at s25
  have s26 := chkPhi5Tree_sound 6 1665 346 (by omega) (by simpa using s25.2)
  rw [chkPhi5_b26] at s26
  have s27 := chkPhi5Tree_sound 6 1729 360 (by omega) (by simpa using s26.2)
  rw [chkPhi5_b27] at s27
  have s28 := chkPhi5Tree_sound 6 1793 374 (by omega) (by simpa using s27.2)
  rw [chkPhi5_b28] at s28
  have s29 := chkPhi5Tree_sound 6 1857 386 (by omega) (by simpa using s28.2)
  rw [chkPhi5_b29] at s29
  have s30 := chkPhi5Tree_sound 6 1921 399 (by omega) (by simpa using s29.2)
  rw [chkPhi5_b30] at s30
  have s31 := chkPhi5Tree_sound 6 1985 412 (by omega) (by simpa using s30.2)
  rw [chkPhi5_b31] at s31
  have s32 := chkPhi5Tree_sound 6 2049 426 (by omega) (by simpa using s31.2)
  rw [chkPhi5_b32] at s32
  have s33 := chkPhi5Tree_sound 6 2113 438 (by omega) (by simpa using s32.2)
  rw [chkPhi5_b33] at s33
  have s34 := chkPhi5Tree_sound 6 2177 452 (by omega) (by simpa using s33.2)
  rw [chkPhi5_b34] at s34
  have s35 := chkPhi5Tree_sound 6 2241 465 (by omega) (by simpa using s34.2)
  rw [chkPhi5_b35] at s35
  have s36 := chkPhi5Tree_sound 2 2305 479 (by omega) (by simpa using s35.2)
  rw [chkPhi5_b36] at s36
  have s37 := chkPhi5Tree_sound 0 2309 479 (by omega) (by simpa using s36.2)
  rw [chkPhi5_b37] at s37
  simpa using s37.2

private def phi_5 (m : ℕ) : ℕ := (m / 2310) * 480 + phi5Mod (m % 2310)

private lemma phi_5_eq (m : ℕ) : phi_5 m = phi m 5 := by
  rw [phi_5, phi5_eq_mod phi_2309_5_eq, phi5Mod_eq_phi (m % 2310) (Nat.mod_lt m (by omega))]

private lemma phi_step_eq (k : ℕ) (f : ℕ → ℕ) (pk pk_prev pk_sq : ℕ)
    (hf : ∀ m, f m = phi m k)
    (hp : pSeq (k + 1) = pk) (hprev : pSeq k = pk_prev) (hsq : pk * pk = pk_sq)
    (hlim : pk_sq ≤ 36888) :
    ∀ m, cond (Nat.blt m pk) (cond (Nat.beq m 0) 0 1)
              (cond (Nat.blt m pk_sq) (1 + piS m - (k + 1)) (f m - f (m / pk_prev))) =
         phi m (k + 1) := by
  intro m
  rw [phi_eq_step_form m k, hp, hprev, hsq]
  have hpk_pos : 0 < pk := by rw [← hp]; exact (pSeq_prime (k + 1)).pos
  by_cases hlt : m < pk
  · rw [blt_true hlt]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [beq_false h0]; simp [h0, hlt]
  · rw [blt_false (by omega)]
    have h0 : m ≠ 0 := by omega
    simp only [h0, ↓reduceIte, hlt]
    by_cases hs : m < pk_sq
    · rw [blt_true hs]; simp only [hs, ↓reduceIte, cond_true, cond_false]
      rw [piS_eq_pi (by omega)]
    · rw [blt_false (by omega)]; simp only [hs, ↓reduceIte, cond_false]
      rw [hf m, hf (m / pk_prev)]

private def phi_6 (m : ℕ) : ℕ := cond (Nat.blt m 17) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 289) (1 + piS m - 6) (phi_5 m - phi_5 (m / 13)))
private def phi_7 (m : ℕ) : ℕ := cond (Nat.blt m 19) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 361) (1 + piS m - 7) (phi_6 m - phi_6 (m / 17)))
private def phi_8 (m : ℕ) : ℕ := cond (Nat.blt m 23) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 529) (1 + piS m - 8) (phi_7 m - phi_7 (m / 19)))
private def phi_9 (m : ℕ) : ℕ := cond (Nat.blt m 29) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 841) (1 + piS m - 9) (phi_8 m - phi_8 (m / 23)))
private def phi_10 (m : ℕ) : ℕ := cond (Nat.blt m 31) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 961) (1 + piS m - 10) (phi_9 m - phi_9 (m / 29)))
private def phi_11 (m : ℕ) : ℕ := cond (Nat.blt m 37) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 1369) (1 + piS m - 11) (phi_10 m - phi_10 (m / 31)))
private def phi_12 (m : ℕ) : ℕ := cond (Nat.blt m 41) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 1681) (1 + piS m - 12) (phi_11 m - phi_11 (m / 37)))
private def phi_13 (m : ℕ) : ℕ := cond (Nat.blt m 43) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 1849) (1 + piS m - 13) (phi_12 m - phi_12 (m / 41)))
private def phi_14 (m : ℕ) : ℕ := cond (Nat.blt m 47) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 2209) (1 + piS m - 14) (phi_13 m - phi_13 (m / 43)))
private def phi_15 (m : ℕ) : ℕ := cond (Nat.blt m 53) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 2809) (1 + piS m - 15) (phi_14 m - phi_14 (m / 47)))
private def phi_16 (m : ℕ) : ℕ := cond (Nat.blt m 59) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 3481) (1 + piS m - 16) (phi_15 m - phi_15 (m / 53)))
private def phi_17 (m : ℕ) : ℕ := cond (Nat.blt m 61) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 3721) (1 + piS m - 17) (phi_16 m - phi_16 (m / 59)))
private def phi_18 (m : ℕ) : ℕ := cond (Nat.blt m 67) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 4489) (1 + piS m - 18) (phi_17 m - phi_17 (m / 61)))
private def phi_19 (m : ℕ) : ℕ := cond (Nat.blt m 71) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 5041) (1 + piS m - 19) (phi_18 m - phi_18 (m / 67)))
private def phi_20 (m : ℕ) : ℕ := cond (Nat.blt m 73) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 5329) (1 + piS m - 20) (phi_19 m - phi_19 (m / 71)))
private def phi_21 (m : ℕ) : ℕ := cond (Nat.blt m 79) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 6241) (1 + piS m - 21) (phi_20 m - phi_20 (m / 73)))
private def phi_22 (m : ℕ) : ℕ := cond (Nat.blt m 83) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 6889) (1 + piS m - 22) (phi_21 m - phi_21 (m / 79)))
private def phi_23 (m : ℕ) : ℕ := cond (Nat.blt m 89) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 7921) (1 + piS m - 23) (phi_22 m - phi_22 (m / 83)))
private def phi_24 (m : ℕ) : ℕ := cond (Nat.blt m 97) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 9409) (1 + piS m - 24) (phi_23 m - phi_23 (m / 89)))
private def phi_25 (m : ℕ) : ℕ := cond (Nat.blt m 101) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 10201) (1 + piS m - 25) (phi_24 m - phi_24 (m / 97)))
private def phi_26 (m : ℕ) : ℕ := cond (Nat.blt m 103) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 10609) (1 + piS m - 26) (phi_25 m - phi_25 (m / 101)))
private def phi_27 (m : ℕ) : ℕ := cond (Nat.blt m 107) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 11449) (1 + piS m - 27) (phi_26 m - phi_26 (m / 103)))
private def phi_28 (m : ℕ) : ℕ := cond (Nat.blt m 109) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 11881) (1 + piS m - 28) (phi_27 m - phi_27 (m / 107)))
private def phi_29 (m : ℕ) : ℕ := cond (Nat.blt m 113) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 12769) (1 + piS m - 29) (phi_28 m - phi_28 (m / 109)))
private def phi_30 (m : ℕ) : ℕ := cond (Nat.blt m 127) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 16129) (1 + piS m - 30) (phi_29 m - phi_29 (m / 113)))
private def phi_31 (m : ℕ) : ℕ := cond (Nat.blt m 131) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 17161) (1 + piS m - 31) (phi_30 m - phi_30 (m / 127)))
private def phi_32 (m : ℕ) : ℕ := cond (Nat.blt m 137) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 18769) (1 + piS m - 32) (phi_31 m - phi_31 (m / 131)))
private def phi_33 (m : ℕ) : ℕ := cond (Nat.blt m 139) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 19321) (1 + piS m - 33) (phi_32 m - phi_32 (m / 137)))
private def phi_34 (m : ℕ) : ℕ := cond (Nat.blt m 149) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 22201) (1 + piS m - 34) (phi_33 m - phi_33 (m / 139)))
private def phi_35 (m : ℕ) : ℕ := cond (Nat.blt m 151) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 22801) (1 + piS m - 35) (phi_34 m - phi_34 (m / 149)))
private def phi_36 (m : ℕ) : ℕ := cond (Nat.blt m 157) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 24649) (1 + piS m - 36) (phi_35 m - phi_35 (m / 151)))
private def phi_37 (m : ℕ) : ℕ := cond (Nat.blt m 163) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 26569) (1 + piS m - 37) (phi_36 m - phi_36 (m / 157)))
private def phi_38 (m : ℕ) : ℕ := cond (Nat.blt m 167) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 27889) (1 + piS m - 38) (phi_37 m - phi_37 (m / 163)))
private def phi_39 (m : ℕ) : ℕ := cond (Nat.blt m 173) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 29929) (1 + piS m - 39) (phi_38 m - phi_38 (m / 167)))
private def phi_40 (m : ℕ) : ℕ := cond (Nat.blt m 179) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 32041) (1 + piS m - 40) (phi_39 m - phi_39 (m / 173)))
private def phi_41 (m : ℕ) : ℕ := cond (Nat.blt m 181) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 32761) (1 + piS m - 41) (phi_40 m - phi_40 (m / 179)))
private def phi_42 (m : ℕ) : ℕ := cond (Nat.blt m 191) (cond (Nat.beq m 0) 0 1) (cond (Nat.blt m 36481) (1 + piS m - 42) (phi_41 m - phi_41 (m / 181)))
private lemma pSeq_5_eq : pSeq 5 = 13 := by
  have := primeAt_eq_of_prime_pi (k := 6) (p := 13) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_6_eq : pSeq 6 = 17 := by
  have := primeAt_eq_of_prime_pi (k := 7) (p := 17) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_7_eq : pSeq 7 = 19 := by
  have := primeAt_eq_of_prime_pi (k := 8) (p := 19) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_8_eq : pSeq 8 = 23 := by
  have := primeAt_eq_of_prime_pi (k := 9) (p := 23) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_9_eq : pSeq 9 = 29 := by
  have := primeAt_eq_of_prime_pi (k := 10) (p := 29) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_10_eq : pSeq 10 = 31 := by
  have := primeAt_eq_of_prime_pi (k := 11) (p := 31) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_11_eq : pSeq 11 = 37 := by
  have := primeAt_eq_of_prime_pi (k := 12) (p := 37) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_12_eq : pSeq 12 = 41 := by
  have := primeAt_eq_of_prime_pi (k := 13) (p := 41) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_13_eq : pSeq 13 = 43 := by
  have := primeAt_eq_of_prime_pi (k := 14) (p := 43) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_14_eq : pSeq 14 = 47 := by
  have := primeAt_eq_of_prime_pi (k := 15) (p := 47) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_15_eq : pSeq 15 = 53 := by
  have := primeAt_eq_of_prime_pi (k := 16) (p := 53) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_16_eq : pSeq 16 = 59 := by
  have := primeAt_eq_of_prime_pi (k := 17) (p := 59) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_17_eq : pSeq 17 = 61 := by
  have := primeAt_eq_of_prime_pi (k := 18) (p := 61) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_18_eq : pSeq 18 = 67 := by
  have := primeAt_eq_of_prime_pi (k := 19) (p := 67) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_19_eq : pSeq 19 = 71 := by
  have := primeAt_eq_of_prime_pi (k := 20) (p := 71) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_20_eq : pSeq 20 = 73 := by
  have := primeAt_eq_of_prime_pi (k := 21) (p := 73) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_21_eq : pSeq 21 = 79 := by
  have := primeAt_eq_of_prime_pi (k := 22) (p := 79) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_22_eq : pSeq 22 = 83 := by
  have := primeAt_eq_of_prime_pi (k := 23) (p := 83) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_23_eq : pSeq 23 = 89 := by
  have := primeAt_eq_of_prime_pi (k := 24) (p := 89) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_24_eq : pSeq 24 = 97 := by
  have := primeAt_eq_of_prime_pi (k := 25) (p := 97) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_25_eq : pSeq 25 = 101 := by
  have := primeAt_eq_of_prime_pi (k := 26) (p := 101) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_26_eq : pSeq 26 = 103 := by
  have := primeAt_eq_of_prime_pi (k := 27) (p := 103) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_27_eq : pSeq 27 = 107 := by
  have := primeAt_eq_of_prime_pi (k := 28) (p := 107) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_28_eq : pSeq 28 = 109 := by
  have := primeAt_eq_of_prime_pi (k := 29) (p := 109) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_29_eq : pSeq 29 = 113 := by
  have := primeAt_eq_of_prime_pi (k := 30) (p := 113) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_30_eq : pSeq 30 = 127 := by
  have := primeAt_eq_of_prime_pi (k := 31) (p := 127) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_31_eq : pSeq 31 = 131 := by
  have := primeAt_eq_of_prime_pi (k := 32) (p := 131) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_32_eq : pSeq 32 = 137 := by
  have := primeAt_eq_of_prime_pi (k := 33) (p := 137) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_33_eq : pSeq 33 = 139 := by
  have := primeAt_eq_of_prime_pi (k := 34) (p := 139) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_34_eq : pSeq 34 = 149 := by
  have := primeAt_eq_of_prime_pi (k := 35) (p := 149) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_35_eq : pSeq 35 = 151 := by
  have := primeAt_eq_of_prime_pi (k := 36) (p := 151) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_36_eq : pSeq 36 = 157 := by
  have := primeAt_eq_of_prime_pi (k := 37) (p := 157) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_37_eq : pSeq 37 = 163 := by
  have := primeAt_eq_of_prime_pi (k := 38) (p := 163) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_38_eq : pSeq 38 = 167 := by
  have := primeAt_eq_of_prime_pi (k := 39) (p := 167) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_39_eq : pSeq 39 = 173 := by
  have := primeAt_eq_of_prime_pi (k := 40) (p := 173) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_40_eq : pSeq 40 = 179 := by
  have := primeAt_eq_of_prime_pi (k := 41) (p := 179) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_41_eq : pSeq 41 = 181 := by
  have := primeAt_eq_of_prime_pi (k := 42) (p := 181) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma pSeq_42_eq : pSeq 42 = 191 := by
  have := primeAt_eq_of_prime_pi (k := 43) (p := 191) (by omega) ((isSmallPrime_sound (by omega)).mp rfl) ((piS_eq_pi (by omega)).symm.trans rfl)
  simpa [primeAt] using this
private lemma phi_6_eq : ∀ m, phi_6 m = phi m 6 := phi_step_eq 5 phi_5 17 13 289 phi_5_eq pSeq_6_eq pSeq_5_eq rfl (by omega)
private lemma phi_7_eq : ∀ m, phi_7 m = phi m 7 := phi_step_eq 6 phi_6 19 17 361 phi_6_eq pSeq_7_eq pSeq_6_eq rfl (by omega)
private lemma phi_8_eq : ∀ m, phi_8 m = phi m 8 := phi_step_eq 7 phi_7 23 19 529 phi_7_eq pSeq_8_eq pSeq_7_eq rfl (by omega)
private lemma phi_9_eq : ∀ m, phi_9 m = phi m 9 := phi_step_eq 8 phi_8 29 23 841 phi_8_eq pSeq_9_eq pSeq_8_eq rfl (by omega)
private lemma phi_10_eq : ∀ m, phi_10 m = phi m 10 := phi_step_eq 9 phi_9 31 29 961 phi_9_eq pSeq_10_eq pSeq_9_eq rfl (by omega)
private lemma phi_11_eq : ∀ m, phi_11 m = phi m 11 := phi_step_eq 10 phi_10 37 31 1369 phi_10_eq pSeq_11_eq pSeq_10_eq rfl (by omega)
private lemma phi_12_eq : ∀ m, phi_12 m = phi m 12 := phi_step_eq 11 phi_11 41 37 1681 phi_11_eq pSeq_12_eq pSeq_11_eq rfl (by omega)
private lemma phi_13_eq : ∀ m, phi_13 m = phi m 13 := phi_step_eq 12 phi_12 43 41 1849 phi_12_eq pSeq_13_eq pSeq_12_eq rfl (by omega)
private lemma phi_14_eq : ∀ m, phi_14 m = phi m 14 := phi_step_eq 13 phi_13 47 43 2209 phi_13_eq pSeq_14_eq pSeq_13_eq rfl (by omega)
private lemma phi_15_eq : ∀ m, phi_15 m = phi m 15 := phi_step_eq 14 phi_14 53 47 2809 phi_14_eq pSeq_15_eq pSeq_14_eq rfl (by omega)
private lemma phi_16_eq : ∀ m, phi_16 m = phi m 16 := phi_step_eq 15 phi_15 59 53 3481 phi_15_eq pSeq_16_eq pSeq_15_eq rfl (by omega)
private lemma phi_17_eq : ∀ m, phi_17 m = phi m 17 := phi_step_eq 16 phi_16 61 59 3721 phi_16_eq pSeq_17_eq pSeq_16_eq rfl (by omega)
private lemma phi_18_eq : ∀ m, phi_18 m = phi m 18 := phi_step_eq 17 phi_17 67 61 4489 phi_17_eq pSeq_18_eq pSeq_17_eq rfl (by omega)
private lemma phi_19_eq : ∀ m, phi_19 m = phi m 19 := phi_step_eq 18 phi_18 71 67 5041 phi_18_eq pSeq_19_eq pSeq_18_eq rfl (by omega)
private lemma phi_20_eq : ∀ m, phi_20 m = phi m 20 := phi_step_eq 19 phi_19 73 71 5329 phi_19_eq pSeq_20_eq pSeq_19_eq rfl (by omega)
private lemma phi_21_eq : ∀ m, phi_21 m = phi m 21 := phi_step_eq 20 phi_20 79 73 6241 phi_20_eq pSeq_21_eq pSeq_20_eq rfl (by omega)
private lemma phi_22_eq : ∀ m, phi_22 m = phi m 22 := phi_step_eq 21 phi_21 83 79 6889 phi_21_eq pSeq_22_eq pSeq_21_eq rfl (by omega)
private lemma phi_23_eq : ∀ m, phi_23 m = phi m 23 := phi_step_eq 22 phi_22 89 83 7921 phi_22_eq pSeq_23_eq pSeq_22_eq rfl (by omega)
private lemma phi_24_eq : ∀ m, phi_24 m = phi m 24 := phi_step_eq 23 phi_23 97 89 9409 phi_23_eq pSeq_24_eq pSeq_23_eq rfl (by omega)
private lemma phi_25_eq : ∀ m, phi_25 m = phi m 25 := phi_step_eq 24 phi_24 101 97 10201 phi_24_eq pSeq_25_eq pSeq_24_eq rfl (by omega)
private lemma phi_26_eq : ∀ m, phi_26 m = phi m 26 := phi_step_eq 25 phi_25 103 101 10609 phi_25_eq pSeq_26_eq pSeq_25_eq rfl (by omega)
private lemma phi_27_eq : ∀ m, phi_27 m = phi m 27 := phi_step_eq 26 phi_26 107 103 11449 phi_26_eq pSeq_27_eq pSeq_26_eq rfl (by omega)
private lemma phi_28_eq : ∀ m, phi_28 m = phi m 28 := phi_step_eq 27 phi_27 109 107 11881 phi_27_eq pSeq_28_eq pSeq_27_eq rfl (by omega)
private lemma phi_29_eq : ∀ m, phi_29 m = phi m 29 := phi_step_eq 28 phi_28 113 109 12769 phi_28_eq pSeq_29_eq pSeq_28_eq rfl (by omega)
private lemma phi_30_eq : ∀ m, phi_30 m = phi m 30 := phi_step_eq 29 phi_29 127 113 16129 phi_29_eq pSeq_30_eq pSeq_29_eq rfl (by omega)
private lemma phi_31_eq : ∀ m, phi_31 m = phi m 31 := phi_step_eq 30 phi_30 131 127 17161 phi_30_eq pSeq_31_eq pSeq_30_eq rfl (by omega)
private lemma phi_32_eq : ∀ m, phi_32 m = phi m 32 := phi_step_eq 31 phi_31 137 131 18769 phi_31_eq pSeq_32_eq pSeq_31_eq rfl (by omega)
private lemma phi_33_eq : ∀ m, phi_33 m = phi m 33 := phi_step_eq 32 phi_32 139 137 19321 phi_32_eq pSeq_33_eq pSeq_32_eq rfl (by omega)
private lemma phi_34_eq : ∀ m, phi_34 m = phi m 34 := phi_step_eq 33 phi_33 149 139 22201 phi_33_eq pSeq_34_eq pSeq_33_eq rfl (by omega)
private lemma phi_35_eq : ∀ m, phi_35 m = phi m 35 := phi_step_eq 34 phi_34 151 149 22801 phi_34_eq pSeq_35_eq pSeq_34_eq rfl (by omega)
private lemma phi_36_eq : ∀ m, phi_36 m = phi m 36 := phi_step_eq 35 phi_35 157 151 24649 phi_35_eq pSeq_36_eq pSeq_35_eq rfl (by omega)
private lemma phi_37_eq : ∀ m, phi_37 m = phi m 37 := phi_step_eq 36 phi_36 163 157 26569 phi_36_eq pSeq_37_eq pSeq_36_eq rfl (by omega)
private lemma phi_38_eq : ∀ m, phi_38 m = phi m 38 := phi_step_eq 37 phi_37 167 163 27889 phi_37_eq pSeq_38_eq pSeq_37_eq rfl (by omega)
private lemma phi_39_eq : ∀ m, phi_39 m = phi m 39 := phi_step_eq 38 phi_38 173 167 29929 phi_38_eq pSeq_39_eq pSeq_38_eq rfl (by omega)
private lemma phi_40_eq : ∀ m, phi_40 m = phi m 40 := phi_step_eq 39 phi_39 179 173 32041 phi_39_eq pSeq_40_eq pSeq_39_eq rfl (by omega)
private lemma phi_41_eq : ∀ m, phi_41 m = phi m 41 := phi_step_eq 40 phi_40 181 179 32761 phi_40_eq pSeq_41_eq pSeq_40_eq rfl (by omega)
private lemma phi_42_eq : ∀ m, phi_42 m = phi m 42 := phi_step_eq 41 phi_41 191 181 36481 phi_41_eq pSeq_42_eq pSeq_41_eq rfl (by omega)

-- ---------------------------------------------------------------------------
-- Section 6: Meissel's identity π(x) + P₂(x, a) + 1 = φ(x, a) + a
-- ---------------------------------------------------------------------------

private noncomputable def p2Sum (x a : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico a (pi x.sqrt), (pi (x / pSeq i) - i)

private lemma meissel_identity {x a : ℕ}
    (hx_lo : pSeq (a - 1) ≤ x) (ha1 : 1 ≤ a) (hx_cube : x < pSeq a * pSeq a * pSeq a) :
    pi x + p2Sum x a + 1 = phi x a + a := by
  classical
  have hpi_ge_a : a ≤ pi x := by
    have := pi_mono hx_lo
    rw [pi_pSeq (a - 1)] at this
    omega
  -- Partition S = {m ∈ [1, x] | ∀ i < a, ¬ pSeq i ∣ m} into {1}, primes, composites!
  set S := (Finset.Icc 1 x).filter (fun m => ∀ i < a, ¬ pSeq i ∣ m)
  set P1 := S.filter (fun m => m.Prime)
  set P2 := S.filter (fun m => 2 ≤ m ∧ ¬ m.Prime)
  have hS_part : S.card = 1 + P1.card + P2.card := by
    have h1mem : 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, le_trans (by have := pSeq_two_le (a - 1); omega) hx_lo⟩,
        fun i _ hdvd => (pSeq_prime i).not_dvd_one hdvd⟩
    have hunion : S = ({1} ∪ P1) ∪ P2 := by
      ext m; simp only [S, P1, P2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_Icc]
      constructor
      · intro hm
        by_cases h1 : m = 1
        · exact Or.inl (Or.inl h1)
        · by_cases hp : m.Prime
          · exact Or.inl (Or.inr ⟨hm, hp⟩)
          · exact Or.inr ⟨hm, by omega, hp⟩
      · rintro ((rfl | ⟨hm, _⟩) | ⟨hm, _⟩)
        · exact ⟨⟨le_rfl, le_trans (by have := pSeq_two_le (a - 1); omega) hx_lo⟩,
            fun i _ hdvd => (pSeq_prime i).not_dvd_one hdvd⟩
        · exact hm
        · exact hm
    have hd1 : Disjoint {1} P1 := by
      rw [Finset.disjoint_singleton_left]
      simp only [P1, Finset.mem_filter]; intro ⟨_, hp⟩; exact Nat.not_prime_one hp
    have hd2 : Disjoint ({1} ∪ P1) P2 := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_union, Finset.mem_singleton, P1, P2, Finset.mem_filter] at hm1 hm2
      rcases hm1 with rfl | ⟨_, hp⟩
      · omega
      · exact hm2.2.2 hp
    rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_singleton]
  have hP1_card : P1.card = pi x - a := by
    have heq : P1 = (Finset.Icc (pSeq a) x).filter Nat.Prime := by
      ext m; simp only [P1, S, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hm1, hm2⟩, hcop⟩, hp⟩
        have hmin := (coprime_iff_minFac_ge hp.two_le).mp hcop
        rw [hp.minFac_eq] at hmin
        exact ⟨⟨hmin, hm2⟩, hp⟩
      · rintro ⟨⟨hlo, hhi⟩, hp⟩
        refine ⟨⟨⟨le_trans (by have := pSeq_two_le a; omega) hlo, hhi⟩, fun i hi hdvd => ?_⟩, hp⟩
        have := (Nat.prime_dvd_prime_iff_eq (pSeq_prime i) hp).mp hdvd
        have := pSeq_strictMono hi
        omega
    rw [heq, card_primes_Icc]
    have hpam1 : pi (pSeq a - 1) = a := by
      have := pi_step_prime (pSeq_prime a); rw [pi_pSeq a] at this; omega
    rw [hpam1]
  have hP2_card : P2.card = p2Sum x a := by
    set Q := (Finset.Ico a (pi x.sqrt)).sigma (fun i => (Finset.Icc (pSeq i) (x / pSeq i)).filter Nat.Prime)
    have hbij : P2.card = Q.card := by
      apply Finset.card_bij (fun m _ => ⟨Nat.count Nat.Prime m.minFac, m / m.minFac⟩)
      · intro m hm
        simp only [P2, S, Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨⟨hm1, hm2⟩, hcop⟩, hm_ge2, hnp⟩ := hm
        set p := m.minFac
        set q := m / p
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hsq : p * p ≤ m := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
        have hple_sq : p ≤ x.sqrt := Nat.le_sqrt.mpr (le_trans hsq hm2)
        have hpa : pSeq a ≤ p := (coprime_iff_minFac_ge hm_ge2).mp hcop
        set i := Nat.count Nat.Prime p
        have hpi : pSeq i = p := Nat.nth_count hp
        have hia : a ≤ i := by
          by_contra hlt; push Not at hlt
          have := pSeq_strictMono hlt; omega
        have hi_lt : i < pi x.sqrt := by
          have := pi_mono hple_sq; rw [← hpi, pi_pSeq i] at this; omega
        have hmul : p * q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
        have hqp : p ≤ q := by nlinarith
        have hqle : q ≤ x / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by nlinarith)
        have hqprime : q.Prime := by
          by_contra hqnp
          have hq_ge2 : 2 ≤ q := le_trans hp.two_le hqp
          have hqmin_ge : p ≤ q.minFac := by
            have := Nat.minFac_dvd q
            have hdvd_m : q.minFac ∣ m := dvd_trans this (hmul ▸ dvd_mul_left q p)
            exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hdvd_m
          have hqsq : q.minFac * q.minFac ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hqnp
          have hcube : pSeq a * pSeq a * pSeq a ≤ p * q :=
            calc pSeq a * pSeq a * pSeq a
                ≤ p * (p * p) := by
                  have h1 : pSeq a * pSeq a ≤ p * p := Nat.mul_le_mul hpa hpa
                  nlinarith
              _ ≤ p * (q.minFac * q.minFac) := Nat.mul_le_mul_left p (Nat.mul_le_mul hqmin_ge hqmin_ge)
              _ ≤ p * q := Nat.mul_le_mul_left p hqsq
          omega
        simp only [Q, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hia, hi_lt⟩, ⟨hpi ▸ hqp, hpi ▸ hqle⟩, hqprime⟩
      · intro m1 hm1 m2 hm2 heq
        simp only [P2, S, Finset.mem_filter] at hm1 hm2
        have h1 : (Nat.count Nat.Prime m1.minFac) = (Nat.count Nat.Prime m2.minFac) := by
          exact congrArg Sigma.fst heq
        have h2 : m1 / m1.minFac = m2 / m2.minFac := by
          have := congrArg Sigma.snd heq; simpa using this
        have hp1 : m1.minFac.Prime := Nat.minFac_prime (by omega)
        have hp2 : m2.minFac.Prime := Nat.minFac_prime (by omega)
        have hmeq : m1.minFac = m2.minFac := by
          have e1 : pSeq (Nat.count Nat.Prime m1.minFac) = m1.minFac := Nat.nth_count hp1
          have e2 : pSeq (Nat.count Nat.Prime m2.minFac) = m2.minFac := Nat.nth_count hp2
          rw [← e1, ← e2, h1]
        have hm1_eq := Nat.mul_div_cancel' (Nat.minFac_dvd m1)
        have hm2_eq := Nat.mul_div_cancel' (Nat.minFac_dvd m2)
        rw [← hm1_eq, ← hm2_eq, h2, hmeq]
      · intro pq hpq
        simp only [Q, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc] at hpq
        obtain ⟨⟨hia, hi_lt⟩, ⟨hqlo, hqhi⟩, hqprime⟩ := hpq
        set i := pq.1; set q := pq.2; set p := pSeq i
        have hp : p.Prime := pSeq_prime i
        have hmul_le : p * q ≤ x := by
          have := (Nat.le_div_iff_mul_le hp.pos).mp hqhi; linarith
        have hmin : (p * q).minFac = p := by
          have h1 : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
          have h2 : p ≤ (p * q).minFac := by
            have hd := Nat.minFac_dvd (p * q)
            have hmp := Nat.minFac_prime (by nlinarith [hp.two_le, hqprime.two_le] : p * q ≠ 1)
            rcases hmp.prime.dvd_or_dvd hd with hd1 | hd2
            · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hmp hp).mp hd1).symm
            · exact le_trans hqlo (le_of_eq ((Nat.prime_dvd_prime_iff_eq hmp hqprime).mp hd2).symm)
          omega
        refine ⟨p * q, ?_, ?_⟩
        · simp only [P2, S, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨⟨by nlinarith [hp.two_le, hqprime.two_le], hmul_le⟩, ?_⟩,
            by nlinarith [hp.two_le, hqprime.two_le],
            Nat.not_prime_mul hp.one_lt.ne' hqprime.one_lt.ne'⟩
          rw [coprime_iff_minFac_ge (by nlinarith [hp.two_le, hqprime.two_le]), hmin]
          exact pSeq_strictMono.monotone hia
        · apply Sigma.ext
          · simp only [hmin]; exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
          · simp only [heq_eq_eq, hmin]; exact Nat.mul_div_cancel_left q hp.pos
    rw [hbij, Finset.card_sigma]
    unfold p2Sum
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [card_primes_Icc]
    have hpim1 : pi (pSeq i - 1) = i := by
      have := pi_step_prime (pSeq_prime i); rw [pi_pSeq i] at this; omega
    rw [hpim1]
  have hphi_eq : phi x a = S.card := rfl
  omega


private def p2Chunk (x i : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => cond (Nat.ble (p * p) x) ((piS (x / p) - i) + p2Chunk x (i + 1) ps) 0

private lemma p2Chunk_eq (x i : ℕ) (ps : List ℕ)
    (hidx : ∀ j (hj : j < ps.length), pSeq (i + j) = ps.get ⟨j, hj⟩)
    (hdiv : ∀ p ∈ ps, x / p ≤ 36887) :
    p2Chunk x i ps =
      ∑ j ∈ Finset.Ico i (min (i + ps.length) (pi x.sqrt)), (pi (x / pSeq j) - j) := by
  induction ps generalizing i with
  | nil => simp [p2Chunk]
  | cons p ps ih =>
    have hpi : pSeq i = p := by simpa using hidx 0 (by simp)
    have hrest_idx : ∀ j (hj : j < ps.length), pSeq (i + 1 + j) = ps.get ⟨j, hj⟩ := fun j hj => by
      have := hidx (j + 1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    unfold p2Chunk
    by_cases hle : p * p ≤ x
    · rw [ble_true hle]
      have hpsq : p ≤ x.sqrt := Nat.le_sqrt.mpr hle
      have hi_lt : i < pi x.sqrt := by
        have := pi_mono hpsq; rw [← hpi, pi_pSeq i] at this; omega
      have hIco : Finset.Ico i (min (i + (p :: ps).length) (pi x.sqrt)) =
          insert i (Finset.Ico (i + 1) (min (i + 1 + ps.length) (pi x.sqrt))) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert, List.length_cons]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      rw [piS_eq_pi (hdiv p (by simp)), hpi]
      exact congrArg ((pi (x / p) - i) + ·) (ih (i + 1) hrest_idx (fun q hq => hdiv q (by simp [hq])))
    · rw [ble_false (by omega)]; dsimp only [cond]
      have hgt : x.sqrt < p := by
        by_contra hc; push Not at hc
        have := Nat.le_sqrt.mp hc; omega
      have hge : pi x.sqrt ≤ i := by
        have hpp : p.Prime := hpi ▸ pSeq_prime i
        have : pi x.sqrt ≤ pi (p - 1) := pi_mono (by omega)
        have hpm : pi (p - 1) = i := by
          have := pi_step_prime hpp
          have hpi_i : pi p = i + 1 := by rw [← hpi]; exact pi_pSeq i
          omega
        omega
      have hempty : Finset.Ico i (min (i + (p :: ps).length) (pi x.sqrt)) = ∅ := by
        ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty]

private def p2From (x a : ℕ) : ℕ :=
  (cond (Nat.ble 32 a) 0 (cond (Nat.ble a 0) (p2Chunk x 0 p370_0) (p2Chunk x a (p370_0.drop (a - 0))))) +
  (cond (Nat.ble 64 a) 0 (cond (Nat.ble a 32) (p2Chunk x 32 p370_1) (p2Chunk x a (p370_1.drop (a - 32))))) +
  (cond (Nat.ble 96 a) 0 (cond (Nat.ble a 64) (p2Chunk x 64 p370_2) (p2Chunk x a (p370_2.drop (a - 64))))) +
  (cond (Nat.ble 128 a) 0 (cond (Nat.ble a 96) (p2Chunk x 96 p370_3) (p2Chunk x a (p370_3.drop (a - 96))))) +
  (cond (Nat.ble 160 a) 0 (cond (Nat.ble a 128) (p2Chunk x 128 p370_4) (p2Chunk x a (p370_4.drop (a - 128))))) +
  (cond (Nat.ble 192 a) 0 (cond (Nat.ble a 160) (p2Chunk x 160 p370_5) (p2Chunk x a (p370_5.drop (a - 160))))) +
  (cond (Nat.ble 224 a) 0 (cond (Nat.ble a 192) (p2Chunk x 192 p370_6) (p2Chunk x a (p370_6.drop (a - 192))))) +
  (cond (Nat.ble 256 a) 0 (cond (Nat.ble a 224) (p2Chunk x 224 p370_7) (p2Chunk x a (p370_7.drop (a - 224))))) +
  (cond (Nat.ble 288 a) 0 (cond (Nat.ble a 256) (p2Chunk x 256 p370_8) (p2Chunk x a (p370_8.drop (a - 256))))) +
  (cond (Nat.ble 320 a) 0 (cond (Nat.ble a 288) (p2Chunk x 288 p370_9) (p2Chunk x a (p370_9.drop (a - 288))))) +
  (cond (Nat.ble 352 a) 0 (cond (Nat.ble a 320) (p2Chunk x 320 p370_10) (p2Chunk x a (p370_10.drop (a - 320))))) +
  (cond (Nat.ble 384 a) 0 (cond (Nat.ble a 352) (p2Chunk x 352 p370_11) (p2Chunk x a (p370_11.drop (a - 352)))))

private lemma p2Chunk_eq_drop (x lo a : ℕ) (ps : List ℕ)
    (hlen : ps.length ≤ 32) (_hlo_le : lo + ps.length ≤ 370)
    (hidx : ∀ j (hj : j < ps.length), pSeq (lo + j) = ps.get ⟨j, hj⟩)
    (hdiv : ∀ j, max a lo ≤ j → j < lo + ps.length → x / pSeq j ≤ 36887)
    (_hhi : ps.length = 32 ∨ lo + ps.length = 370) :
    cond (Nat.ble (lo + 32) a) 0
      (cond (Nat.ble a lo) (p2Chunk x lo ps) (p2Chunk x a (ps.drop (a - lo)))) =
    ∑ j ∈ Finset.Ico (max a lo) (min (lo + ps.length) (pi x.sqrt)), (pi (x / pSeq j) - j) := by
  by_cases hskip : lo + 32 ≤ a
  · rw [ble_true hskip]; dsimp only [cond]
    have : Finset.Ico (max a lo) (min (lo + ps.length) (pi x.sqrt)) = ∅ := by
      ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty]
  · rw [ble_false (by omega)]; dsimp only [cond]
    by_cases hle : a ≤ lo
    · rw [ble_true hle]; dsimp only [cond]
      have hdv : ∀ p ∈ ps, x / p ≤ 36887 := fun p hp => by
        obtain ⟨⟨j, hj⟩, rfl⟩ := List.mem_iff_get.mp hp
        rw [← hidx j hj]
        exact hdiv (lo + j) (by omega) (by omega)
      rw [p2Chunk_eq x lo ps hidx hdv]
      refine congrArg (fun S => ∑ j ∈ S, (pi (x / pSeq j) - j)) ?_
      ext j; simp only [Finset.mem_Ico]; omega
    · rw [ble_false (by omega)]; dsimp only [cond]
      have hlt_len : a - lo < ps.length ∨ ps.length ≤ a - lo := by omega
      rcases hlt_len with hlt_len | hge_len
      · have hdrop_idx : ∀ j (hj : j < (ps.drop (a - lo)).length),
            pSeq (a + j) = (ps.drop (a - lo)).get ⟨j, hj⟩ := fun j hj => by
          have hj' : a - lo + j < ps.length := by simp only [List.length_drop] at hj; omega
          have := hidx (a - lo + j) hj'
          simp only [List.get_eq_getElem, List.getElem_drop] at this ⊢
          rw [show lo + (a - lo + j) = a + j by omega] at this
          exact this
        have hdrop_div : ∀ p ∈ ps.drop (a - lo), x / p ≤ 36887 := fun p hp => by
          obtain ⟨⟨j, hj⟩, rfl⟩ := List.mem_iff_get.mp hp
          have := hdrop_idx j hj
          rw [← this]
          simp only [List.length_drop] at hj
          exact hdiv (a + j) (by omega) (by omega)
        rw [p2Chunk_eq x a (ps.drop (a - lo)) hdrop_idx hdrop_div]
        have : a + (ps.drop (a - lo)).length = lo + ps.length := by
          simp only [List.length_drop]; omega
        rw [this]
        refine congrArg (fun S => ∑ j ∈ S, (pi (x / pSeq j) - j)) ?_
        ext j; simp only [Finset.mem_Ico]; omega
      · have hdrop_nil : ps.drop (a - lo) = [] := List.drop_eq_nil_of_le hge_len
        rw [hdrop_nil, p2Chunk]
        have : Finset.Ico (max a lo) (min (lo + ps.length) (pi x.sqrt)) = ∅ := by
          ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
        rw [this, Finset.sum_empty]

private lemma Ico_concat_sum {f : ℕ → ℕ} (a lo mid hi end_ : ℕ)
    (_h1 : lo ≤ mid) (_h2 : mid ≤ hi) :
    ∑ j ∈ Finset.Ico (max a lo) (min mid end_), f j +
    ∑ j ∈ Finset.Ico (max a mid) (min hi end_), f j =
    ∑ j ∈ Finset.Ico (max a lo) (min hi end_), f j := by
  rw [← Finset.sum_union]
  · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  · rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Ico] at hj1 hj2; omega

private lemma p2From_eq {x a : ℕ} (ha : a ≤ 370) (hsqrt : x < 6405961)
    (hdiv_a : x / pSeq a ≤ 36887) :
    p2From x a = p2Sum x a := by
  have hpi_le : pi x.sqrt ≤ 370 := by
    have hsq : x.sqrt < 2531 := by
      by_contra hc; push Not at hc; have := Nat.le_sqrt.mp hc; omega
    have h1 := pi_mono (show x.sqrt ≤ 2531 by omega)
    have h2 : pi 2531 = 370 := by rw [← piS_eq_pi (by omega)]; rfl
    omega
  have hdiv_ge : ∀ j, a ≤ j → x / pSeq j ≤ 36887 := fun j hj =>
    le_trans (Nat.div_le_div_left (pSeq_strictMono.monotone hj) (pSeq_prime a).pos) hdiv_a
  unfold p2From p2Sum

  have c0 := p2Chunk_eq_drop x 0 a p370_0 (by have : p370_0.length = 32 := rfl; omega) (by have : p370_0.length = 32 := rfl; omega) (chkChunk_sound 0 p370_0 chkP370_0).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inl (rfl : p370_0.length = 32))
  have hl0 : p370_0.length = 32 := rfl
  rw [hl0] at c0
  have c1 := p2Chunk_eq_drop x 32 a p370_1 (by have : p370_1.length = 32 := rfl; omega) (by have : p370_1.length = 32 := rfl; omega) (chkChunk_sound 32 p370_1 chkP370_1).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inl (rfl : p370_1.length = 32))
  have hl1 : p370_1.length = 32 := rfl
  rw [hl1] at c1
  have c2 := p2Chunk_eq_drop x 64 a p370_2 (by have : p370_2.length = 32 := rfl; omega) (by have : p370_2.length = 32 := rfl; omega) (chkChunk_sound 64 p370_2 chkP370_2).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inl (rfl : p370_2.length = 32))
  have hl2 : p370_2.length = 32 := rfl
  rw [hl2] at c2
  have c3 := p2Chunk_eq_drop x 96 a p370_3 (by have : p370_3.length = 32 := rfl; omega) (by have : p370_3.length = 32 := rfl; omega) (chkChunk_sound 96 p370_3 chkP370_3).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inl (rfl : p370_3.length = 32))
  have hl3 : p370_3.length = 32 := rfl
  rw [hl3] at c3
  have c4 := p2Chunk_eq_drop x 128 a p370_4 (by have : p370_4.length = 32 := rfl; omega) (by have : p370_4.length = 32 := rfl; omega) (chkChunk_sound 128 p370_4 chkP370_4).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inl (rfl : p370_4.length = 32))
  have hl4 : p370_4.length = 32 := rfl
  rw [hl4] at c4
  have c5 := p2Chunk_eq_drop x 160 a p370_5 (by have : p370_5.length = 32 := rfl; omega) (by have : p370_5.length = 32 := rfl; omega) (chkChunk_sound 160 p370_5 chkP370_5).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inl (rfl : p370_5.length = 32))
  have hl5 : p370_5.length = 32 := rfl
  rw [hl5] at c5
  have c6 := p2Chunk_eq_drop x 192 a p370_6 (by have : p370_6.length = 32 := rfl; omega) (by have : p370_6.length = 32 := rfl; omega) (chkChunk_sound 192 p370_6 chkP370_6).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inl (rfl : p370_6.length = 32))
  have hl6 : p370_6.length = 32 := rfl
  rw [hl6] at c6
  have c7 := p2Chunk_eq_drop x 224 a p370_7 (by have : p370_7.length = 32 := rfl; omega) (by have : p370_7.length = 32 := rfl; omega) (chkChunk_sound 224 p370_7 chkP370_7).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inl (rfl : p370_7.length = 32))
  have hl7 : p370_7.length = 32 := rfl
  rw [hl7] at c7
  have c8 := p2Chunk_eq_drop x 256 a p370_8 (by have : p370_8.length = 32 := rfl; omega) (by have : p370_8.length = 32 := rfl; omega) (chkChunk_sound 256 p370_8 chkP370_8).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inl (rfl : p370_8.length = 32))
  have hl8 : p370_8.length = 32 := rfl
  rw [hl8] at c8
  have c9 := p2Chunk_eq_drop x 288 a p370_9 (by have : p370_9.length = 32 := rfl; omega) (by have : p370_9.length = 32 := rfl; omega) (chkChunk_sound 288 p370_9 chkP370_9).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inl (rfl : p370_9.length = 32))
  have hl9 : p370_9.length = 32 := rfl
  rw [hl9] at c9
  have c10 := p2Chunk_eq_drop x 320 a p370_10 (by have : p370_10.length = 32 := rfl; omega) (by have : p370_10.length = 32 := rfl; omega) (chkChunk_sound 320 p370_10 chkP370_10).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inl (rfl : p370_10.length = 32))
  have hl10 : p370_10.length = 32 := rfl
  rw [hl10] at c10
  have c11 := p2Chunk_eq_drop x 352 a p370_11 (by have : p370_11.length = 18 := rfl; omega) (by have : p370_11.length = 18 := rfl; omega) (chkChunk_sound 352 p370_11 chkP370_11).2 (fun j hj1 _ => hdiv_ge j (by omega)) (Or.inr (by have : p370_11.length = 18 := rfl; omega))
  have hl11 : p370_11.length = 18 := rfl
  rw [hl11] at c11
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  rw [Ico_concat_sum a 0 32 64 (pi x.sqrt) (by omega) (by omega)]
  rw [Ico_concat_sum a 0 64 96 (pi x.sqrt) (by omega) (by omega)]
  rw [Ico_concat_sum a 0 96 128 (pi x.sqrt) (by omega) (by omega)]
  rw [Ico_concat_sum a 0 128 160 (pi x.sqrt) (by omega) (by omega)]
  rw [Ico_concat_sum a 0 160 192 (pi x.sqrt) (by omega) (by omega)]
  rw [Ico_concat_sum a 0 192 224 (pi x.sqrt) (by omega) (by omega)]
  rw [Ico_concat_sum a 0 224 256 (pi x.sqrt) (by omega) (by omega)]
  rw [Ico_concat_sum a 0 256 288 (pi x.sqrt) (by omega) (by omega)]
  rw [Ico_concat_sum a 0 288 320 (pi x.sqrt) (by omega) (by omega)]
  rw [Ico_concat_sum a 0 320 352 (pi x.sqrt) (by omega) (by omega)]
  rw [Ico_concat_sum a 0 352 370 (pi x.sqrt) (by omega) (by omega)]
  congr 1; ext j; simp only [Finset.mem_Ico]; omega

-- ---------------------------------------------------------------------------
-- Section 7: Fast Meissel dispatcher and verification of k1..k4 + 90 twins
-- ---------------------------------------------------------------------------

private def phiDispatch (x a : ℕ) : ℕ :=
  match a with

  | 5 => phi_5 x
  | 6 => phi_6 x
  | 7 => phi_7 x
  | 8 => phi_8 x
  | 9 => phi_9 x
  | 10 => phi_10 x
  | 11 => phi_11 x
  | 12 => phi_12 x
  | 13 => phi_13 x
  | 14 => phi_14 x
  | 15 => phi_15 x
  | 16 => phi_16 x
  | 17 => phi_17 x
  | 18 => phi_18 x
  | 19 => phi_19 x
  | 20 => phi_20 x
  | 21 => phi_21 x
  | 22 => phi_22 x
  | 23 => phi_23 x
  | 24 => phi_24 x
  | 25 => phi_25 x
  | 26 => phi_26 x
  | 27 => phi_27 x
  | 28 => phi_28 x
  | 29 => phi_29 x
  | 30 => phi_30 x
  | 31 => phi_31 x
  | 32 => phi_32 x
  | 33 => phi_33 x
  | 34 => phi_34 x
  | 35 => phi_35 x
  | 36 => phi_36 x
  | 37 => phi_37 x
  | 38 => phi_38 x
  | 39 => phi_39 x
  | 40 => phi_40 x
  | 41 => phi_41 x
  | 42 => phi_42 x
  | _ => 0

private lemma phiDispatch_eq (x a : ℕ) (h1 : 5 ≤ a) (h2 : a ≤ 42) :
    phiDispatch x a = phi x a := by
  interval_cases a

  · exact phi_5_eq x
  · exact phi_6_eq x
  · exact phi_7_eq x
  · exact phi_8_eq x
  · exact phi_9_eq x
  · exact phi_10_eq x
  · exact phi_11_eq x
  · exact phi_12_eq x
  · exact phi_13_eq x
  · exact phi_14_eq x
  · exact phi_15_eq x
  · exact phi_16_eq x
  · exact phi_17_eq x
  · exact phi_18_eq x
  · exact phi_19_eq x
  · exact phi_20_eq x
  · exact phi_21_eq x
  · exact phi_22_eq x
  · exact phi_23_eq x
  · exact phi_24_eq x
  · exact phi_25_eq x
  · exact phi_26_eq x
  · exact phi_27_eq x
  · exact phi_28_eq x
  · exact phi_29_eq x
  · exact phi_30_eq x
  · exact phi_31_eq x
  · exact phi_32_eq x
  · exact phi_33_eq x
  · exact phi_34_eq x
  · exact phi_35_eq x
  · exact phi_36_eq x
  · exact phi_37_eq x
  · exact phi_38_eq x
  · exact phi_39_eq x
  · exact phi_40_eq x
  · exact phi_41_eq x
  · exact phi_42_eq x

private def meisselFast (x a : ℕ) : ℕ :=
  phiDispatch x a + a - 1 - p2From x a

private lemma pSeqAt42_eq : ∀ a, 5 ≤ a → a ≤ 42 → pSeq a = (match a with
  | 5 => 13
  | 6 => 17
  | 7 => 19
  | 8 => 23
  | 9 => 29
  | 10 => 31
  | 11 => 37
  | 12 => 41
  | 13 => 43
  | 14 => 47
  | 15 => 53
  | 16 => 59
  | 17 => 61
  | 18 => 67
  | 19 => 71
  | 20 => 73
  | 21 => 79
  | 22 => 83
  | 23 => 89
  | 24 => 97
  | 25 => 101
  | 26 => 103
  | 27 => 107
  | 28 => 109
  | 29 => 113
  | 30 => 127
  | 31 => 131
  | 32 => 137
  | 33 => 139
  | 34 => 149
  | 35 => 151
  | 36 => 157
  | 37 => 163
  | 38 => 167
  | 39 => 173
  | 40 => 179
  | 41 => 181
  | 42 => 191
  | _ => 0) := by
  intro a h1 h2
  interval_cases a
  · exact pSeq_5_eq
  · exact pSeq_6_eq
  · exact pSeq_7_eq
  · exact pSeq_8_eq
  · exact pSeq_9_eq
  · exact pSeq_10_eq
  · exact pSeq_11_eq
  · exact pSeq_12_eq
  · exact pSeq_13_eq
  · exact pSeq_14_eq
  · exact pSeq_15_eq
  · exact pSeq_16_eq
  · exact pSeq_17_eq
  · exact pSeq_18_eq
  · exact pSeq_19_eq
  · exact pSeq_20_eq
  · exact pSeq_21_eq
  · exact pSeq_22_eq
  · exact pSeq_23_eq
  · exact pSeq_24_eq
  · exact pSeq_25_eq
  · exact pSeq_26_eq
  · exact pSeq_27_eq
  · exact pSeq_28_eq
  · exact pSeq_29_eq
  · exact pSeq_30_eq
  · exact pSeq_31_eq
  · exact pSeq_32_eq
  · exact pSeq_33_eq
  · exact pSeq_34_eq
  · exact pSeq_35_eq
  · exact pSeq_36_eq
  · exact pSeq_37_eq
  · exact pSeq_38_eq
  · exact pSeq_39_eq
  · exact pSeq_40_eq
  · exact pSeq_41_eq
  · exact pSeq_42_eq

private lemma meisselFast_eq_pi {x a : ℕ}
    (ha1 : 5 ≤ a) (ha2 : a ≤ 42)
    (hx_lo : pSeq (a - 1) ≤ x)
    (hx_cube : x < pSeq a * pSeq a * pSeq a)
    (hx_max : x < 6405961)
    (hdiv : x / pSeq a ≤ 36887) :
    meisselFast x a = pi x := by
  have hm := meissel_identity hx_lo (by omega) hx_cube
  unfold meisselFast
  rw [phiDispatch_eq x a ha1 ha2, p2From_eq (by omega) hx_max hdiv]
  omega

private lemma pSeq_4_eq : pSeq 4 = 11 := by
  have := primeAt_eq_of_prime_pi (k := 5) (p := 11) (by omega) (by decide) ((piS_eq_pi (by omega)).symm.trans rfl)
  simp only [primeAt] at this; exact this

private lemma meisselFast_eq_pi_by_p {x a pa pap : ℕ}
    (ha1 : 5 ≤ a) (ha2 : a ≤ 42)
    (hpa : pSeq a = pa) (hpap : pSeq (a - 1) = pap)
    (hx_lo : pap ≤ x) (hx_cube : x < pa * pa * pa)
    (hx_max : x < 6405961) (hdiv : x / pa ≤ 36887) :
    meisselFast x a = pi x :=
  meisselFast_eq_pi ha1 ha2 (hpap ▸ hx_lo) (hpa ▸ hx_cube) hx_max (hpa ▸ hdiv)

private def pTab : ℕ → ℕ
  | 4 => 11
  | 5 => 13
  | 6 => 17
  | 7 => 19
  | 8 => 23
  | 9 => 29
  | 10 => 31
  | 11 => 37
  | 12 => 41
  | 13 => 43
  | 14 => 47
  | 15 => 53
  | 16 => 59
  | 17 => 61
  | 18 => 67
  | 19 => 71
  | 20 => 73
  | 21 => 79
  | 22 => 83
  | 23 => 89
  | 24 => 97
  | 25 => 101
  | 26 => 103
  | 27 => 107
  | 28 => 109
  | 29 => 113
  | 30 => 127
  | 31 => 131
  | 32 => 137
  | 33 => 139
  | 34 => 149
  | 35 => 151
  | 36 => 157
  | 37 => 163
  | 38 => 167
  | 39 => 173
  | 40 => 179
  | 41 => 181
  | 42 => 191
  | _ => 0
private lemma pTab_eq : ∀ a, 4 ≤ a → a ≤ 42 → pSeq a = pTab a := by
  intro a h1 h2; interval_cases a
  · exact pSeq_4_eq
  · exact pSeq_5_eq
  · exact pSeq_6_eq
  · exact pSeq_7_eq
  · exact pSeq_8_eq
  · exact pSeq_9_eq
  · exact pSeq_10_eq
  · exact pSeq_11_eq
  · exact pSeq_12_eq
  · exact pSeq_13_eq
  · exact pSeq_14_eq
  · exact pSeq_15_eq
  · exact pSeq_16_eq
  · exact pSeq_17_eq
  · exact pSeq_18_eq
  · exact pSeq_19_eq
  · exact pSeq_20_eq
  · exact pSeq_21_eq
  · exact pSeq_22_eq
  · exact pSeq_23_eq
  · exact pSeq_24_eq
  · exact pSeq_25_eq
  · exact pSeq_26_eq
  · exact pSeq_27_eq
  · exact pSeq_28_eq
  · exact pSeq_29_eq
  · exact pSeq_30_eq
  · exact pSeq_31_eq
  · exact pSeq_32_eq
  · exact pSeq_33_eq
  · exact pSeq_34_eq
  · exact pSeq_35_eq
  · exact pSeq_36_eq
  · exact pSeq_37_eq
  · exact pSeq_38_eq
  · exact pSeq_39_eq
  · exact pSeq_40_eq
  · exact pSeq_41_eq
  · exact pSeq_42_eq

private def k123List : List (ℕ × ℕ × ℕ × ℕ) := [
  (10,29,109,599), (11,31,127,709), (12,37,157,919), (13,41,179,1063), (14,43,191,1153),
  (15,47,211,1297), (16,53,241,1523), (17,59,277,1787), (18,61,283,1847), (19,67,331,2221),
  (20,71,353,2381), (21,73,367,2477), (22,79,401,2749), (23,83,431,3001), (24,89,461,3259),
  (25,97,509,3637), (26,101,547,3943), (27,103,563,4091), (28,107,587,4273), (29,109,599,4397),
  (30,113,617,4549), (31,127,709,5381), (32,131,739,5623), (33,137,773,5869), (34,139,797,6113),
  (35,149,859,6661), (36,151,877,6823), (37,157,919,7193), (38,163,967,7607), (39,167,991,7841),
  (40,173,1031,8221), (41,179,1063,8527), (42,181,1087,8719), (43,191,1153,9319), (44,193,1171,9461),
  (45,197,1201,9739), (46,199,1217,9859), (47,211,1297,10631), (48,223,1409,11743), (49,227,1433,11953),
  (50,229,1447,12097), (51,233,1471,12301), (52,239,1499,12547), (53,241,1523,12763), (54,251,1597,13469),
  (55,257,1621,13709), (56,263,1669,14177), (57,269,1723,14723), (58,271,1741,14867), (59,277,1787,15299),
  (60,281,1823,15641), (61,283,1847,15823), (62,293,1913,16519), (63,307,2027,17627), (64,311,2063,17987),
  (65,313,2081,18149), (66,317,2099,18311), (67,331,2221,19577), (68,337,2269,20063), (69,347,2341,20773),
  (70,349,2351,20899), (71,353,2381,21179), (72,359,2417,21529), (73,367,2477,22093), (74,373,2549,22811),
  (75,379,2609,23431), (76,383,2647,23801), (77,389,2683,24107), (78,397,2719,24509), (79,401,2749,24859),
  (80,409,2803,25423), (81,419,2897,26371), (82,421,2909,26489), (83,431,3001,27457), (84,433,3019,27689),
  (85,439,3067,28109), (86,443,3109,28573), (87,449,3169,29153), (88,457,3229,29803), (89,461,3259,30133),
  (90,463,3299,30557), (91,467,3319,30781), (92,479,3407,31667), (93,487,3469,32341), (94,491,3517,32797),
  (95,499,3559,33203), (96,503,3593,33569), (97,509,3637,33967), (98,521,3733,35023), (99,523,3761,35311),
  (100,541,3911,36887)
]

private def chkK123 : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (m, k1, k2, k3) :: rest =>
    Nat.beq m n &&
    Nat.ble k1 36887 && Nat.ble k2 36887 && Nat.ble k3 36887 &&
    Nat.beq (piS k1) n && Nat.beq (piS (k1 - 1)) (n - 1) &&
    Nat.beq (piS k2) k1 && Nat.beq (piS (k2 - 1)) (k1 - 1) &&
    Nat.beq (piS k3) k2 && Nat.beq (piS (k3 - 1)) (k2 - 1) &&
    Nat.ble 1 k1 && Nat.ble 1 k2 &&
    chkK123 (n + 1) rest

private lemma chkK123_ok : chkK123 10 k123List = true := rfl

private lemma primeAt_of_piS {k p : ℕ} (hk : 1 ≤ k) (hp_le : p ≤ 36887)
    (h1 : piS p = k) (h2 : piS (p - 1) = k - 1) : primeAt k = p := by
  have hp1 : pi p = k := (piS_eq_pi hp_le).symm.trans h1
  have hp2 : pi (p - 1) = k - 1 := (piS_eq_pi (by omega)).symm.trans h2
  have hpr : p.Prime := by
    by_contra hnp
    have := pi_step_not_prime hnp
    omega
  exact primeAt_eq_of_prime_pi hk hpr hp1

private def chkK4One (k3 k4 a : ℕ) : Bool :=
  Nat.ble 1 k3 && Nat.ble 5 a && Nat.ble a 42 &&
  Nat.ble 2532 k4 && Nat.blt k4 6405961 &&
  Nat.ble (pTab (a - 1)) k4 && Nat.blt k4 (pTab a * pTab a * pTab a) &&
  Nat.ble (k4 / pTab a) 36887 &&
  Nat.beq (Nat.gcd k4 P370) 1 && Nat.beq (meisselFast k4 a) k3

private lemma chkK4One_sound {k3 k4 a : ℕ} (h : chkK4One k3 k4 a = true) :
    primeAt k3 = k4 := by
  unfold chkK4One at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk3, ha1⟩, ha2⟩, hk4lo⟩, hk4hi⟩, hlo⟩, hcube⟩, hdiv⟩, hg⟩, hm⟩ := h
  have hpa : pSeq a = pTab a := pTab_eq a (by omega) ha2
  have hpap : pSeq (a - 1) = pTab (a - 1) := pTab_eq (a - 1) (by omega) (by omega)
  have hpr : k4.Prime := (prime_iff_gcd370 (by omega) (by omega)).mpr hg
  have hpi : pi k4 = k3 :=
    (meisselFast_eq_pi_by_p ha1 ha2 hpa hpap hlo hcube hk4hi hdiv).symm.trans hm
  exact primeAt_eq_of_prime_pi hk3 hpr hpi

private def chkTwinOne (k4lo k4hi p a m : ℕ) : Bool :=
  Nat.ble 1 k4lo && Nat.ble 1 k4hi && Nat.ble 5 a && Nat.ble a 42 &&
  Nat.beq (p % 6) 5 &&
  Nat.ble 2532 p && Nat.blt (p + 2) 6446521 && Nat.blt p 6405961 &&
  Nat.ble (pTab (a - 1)) p && Nat.blt p (pTab a * pTab a * pTab a) &&
  Nat.ble (p / pTab a) 36887 &&
  Nat.beq (Nat.gcd p P370) 1 && Nat.beq (Nat.gcd (p + 2) P370) 1 &&
  Nat.ble k4lo m && Nat.blt m k4hi && Nat.beq (meisselFast p a) m

private lemma chkTwinOne_sound {k4lo k4hi p a m : ℕ} (h : chkTwinOne k4lo k4hi p a m = true) :
    p % 6 = 5 ∧ p.Prime ∧ (p + 2).Prime ∧ primeAt k4lo ≤ p ∧ p + 2 ≤ primeAt k4hi := by
  unfold chkTwinOne at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk1, hk2⟩, ha1⟩, ha2⟩, hmod6⟩, hplo⟩, hp2hi⟩, hphi⟩, hlo⟩, hcube⟩, hdiv⟩, hg1⟩, hg2⟩, hm1⟩, hm2⟩, hmeq⟩ := h
  have hpa : pSeq a = pTab a := pTab_eq a (by omega) ha2
  have hpap : pSeq (a - 1) = pTab (a - 1) := pTab_eq (a - 1) (by omega) (by omega)
  have hp : p.Prime := (prime_iff_gcd370 (by omega) (by omega)).mpr hg1
  have hp2 : (p + 2).Prime := (prime_iff_gcd370 (by omega) hp2hi).mpr hg2
  have hpi : pi p = m :=
    (meisselFast_eq_pi_by_p ha1 ha2 hpa hpap hlo hcube hphi hdiv).symm.trans hmeq
  have hp1_np : ¬ (p + 1).Prime := by
    intro hpr
    have hev : 2 ∣ p + 1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hpr).mp hev
    omega
  have hpi1 : pi (p + 1) = pi p := by
    rw [pi_step_not_prime hp1_np]; simp
  refine ⟨hmod6, hp, hp2, ?_, ?_⟩
  · exact (primeAt_le_iff hk1).mpr (by omega)
  · exact (le_primeAt_iff hk2 (by omega)).mpr (by simp only [show p + 2 - 1 = p + 1 by omega, hpi1]; omega)

private lemma k4_ok_10 : chkK4One 599 4397 6 = true := rfl
private lemma k4_ok_11 : chkK4One 709 5381 7 = true := rfl
private lemma k4_ok_12 : chkK4One 919 7193 8 = true := rfl
private lemma k4_ok_13 : chkK4One 1063 8527 8 = true := rfl
private lemma k4_ok_14 : chkK4One 1153 9319 8 = true := rfl
private lemma k4_ok_15 : chkK4One 1297 10631 8 = true := rfl
private lemma k4_ok_16 : chkK4One 1523 12763 9 = true := rfl
private lemma k4_ok_17 : chkK4One 1787 15299 9 = true := rfl
private lemma k4_ok_18 : chkK4One 1847 15823 9 = true := rfl
private lemma k4_ok_19 : chkK4One 2221 19577 9 = true := rfl
private lemma k4_ok_20 : chkK4One 2381 21179 9 = true := rfl
private lemma k4_ok_21 : chkK4One 2477 22093 9 = true := rfl
private lemma k4_ok_22 : chkK4One 2749 24859 10 = true := rfl
private lemma k4_ok_23 : chkK4One 3001 27457 10 = true := rfl
private lemma k4_ok_24 : chkK4One 3259 30133 11 = true := rfl
private lemma k4_ok_25 : chkK4One 3637 33967 11 = true := rfl
private lemma k4_ok_26 : chkK4One 3943 37217 11 = true := rfl
private lemma k4_ok_27 : chkK4One 4091 38833 11 = true := rfl
private lemma k4_ok_28 : chkK4One 4273 40819 11 = true := rfl
private lemma k4_ok_29 : chkK4One 4397 42043 11 = true := rfl
private lemma k4_ok_30 : chkK4One 4549 43651 11 = true := rfl
private lemma k4_ok_31 : chkK4One 5381 52711 12 = true := rfl
private lemma k4_ok_32 : chkK4One 5623 55351 12 = true := rfl
private lemma k4_ok_33 : chkK4One 5869 57943 12 = true := rfl
private lemma k4_ok_34 : chkK4One 6113 60647 12 = true := rfl
private lemma k4_ok_35 : chkK4One 6661 66851 12 = true := rfl
private lemma k4_ok_36 : chkK4One 6823 68639 12 = true := rfl
private lemma k4_ok_37 : chkK4One 7193 72727 13 = true := rfl
private lemma k4_ok_38 : chkK4One 7607 77431 13 = true := rfl
private lemma k4_ok_39 : chkK4One 7841 80071 14 = true := rfl
private lemma k4_ok_40 : chkK4One 8221 84347 14 = true := rfl
private lemma k4_ok_41 : chkK4One 8527 87803 14 = true := rfl
private lemma k4_ok_42 : chkK4One 8719 90023 14 = true := rfl
private lemma k4_ok_43 : chkK4One 9319 96797 14 = true := rfl
private lemma k4_ok_44 : chkK4One 9461 98519 14 = true := rfl
private lemma k4_ok_45 : chkK4One 9739 101701 14 = true := rfl
private lemma k4_ok_46 : chkK4One 9859 103069 14 = true := rfl
private lemma k4_ok_47 : chkK4One 10631 112129 15 = true := rfl
private lemma k4_ok_48 : chkK4One 11743 125113 15 = true := rfl
private lemma k4_ok_49 : chkK4One 11953 127643 15 = true := rfl
private lemma k4_ok_50 : chkK4One 12097 129229 15 = true := rfl
private lemma k4_ok_51 : chkK4One 12301 131707 15 = true := rfl
private lemma k4_ok_52 : chkK4One 12547 134597 15 = true := rfl
private lemma k4_ok_53 : chkK4One 12763 137077 15 = true := rfl
private lemma k4_ok_54 : chkK4One 13469 145547 15 = true := rfl
private lemma k4_ok_55 : chkK4One 13709 148439 15 = true := rfl
private lemma k4_ok_56 : chkK4One 14177 153877 16 = true := rfl
private lemma k4_ok_57 : chkK4One 14723 160483 16 = true := rfl
private lemma k4_ok_58 : chkK4One 14867 162257 16 = true := rfl
private lemma k4_ok_59 : chkK4One 15299 167449 16 = true := rfl
private lemma k4_ok_60 : chkK4One 15641 171697 16 = true := rfl
private lemma k4_ok_61 : chkK4One 15823 173867 16 = true := rfl
private lemma k4_ok_62 : chkK4One 16519 182261 16 = true := rfl
private lemma k4_ok_63 : chkK4One 17627 195677 16 = true := rfl
private lemma k4_ok_64 : chkK4One 17987 200017 16 = true := rfl
private lemma k4_ok_65 : chkK4One 18149 202001 16 = true := rfl
private lemma k4_ok_66 : chkK4One 18311 204067 16 = true := rfl
private lemma k4_ok_67 : chkK4One 19577 219613 17 = true := rfl
private lemma k4_ok_68 : chkK4One 20063 225503 17 = true := rfl
private lemma k4_ok_69 : chkK4One 20773 234293 18 = true := rfl
private lemma k4_ok_70 : chkK4One 20899 235891 18 = true := rfl
private lemma k4_ok_71 : chkK4One 21179 239489 18 = true := rfl
private lemma k4_ok_72 : chkK4One 21529 243781 18 = true := rfl
private lemma k4_ok_73 : chkK4One 22093 250751 18 = true := rfl
private lemma k4_ok_74 : chkK4One 22811 259657 18 = true := rfl
private lemma k4_ok_75 : chkK4One 23431 267439 18 = true := rfl
private lemma k4_ok_76 : chkK4One 23801 271939 18 = true := rfl
private lemma k4_ok_77 : chkK4One 24107 275837 18 = true := rfl
private lemma k4_ok_78 : chkK4One 24509 280913 18 = true := rfl
private lemma k4_ok_79 : chkK4One 24859 285191 18 = true := rfl
private lemma k4_ok_80 : chkK4One 25423 292489 18 = true := rfl
private lemma k4_ok_81 : chkK4One 26371 304553 19 = true := rfl
private lemma k4_ok_82 : chkK4One 26489 305999 19 = true := rfl
private lemma k4_ok_83 : chkK4One 27457 318211 19 = true := rfl
private lemma k4_ok_84 : chkK4One 27689 321017 19 = true := rfl
private lemma k4_ok_85 : chkK4One 28109 326203 19 = true := rfl
private lemma k4_ok_86 : chkK4One 28573 332099 19 = true := rfl
private lemma k4_ok_87 : chkK4One 29153 339601 19 = true := rfl
private lemma k4_ok_88 : chkK4One 29803 347849 19 = true := rfl
private lemma k4_ok_89 : chkK4One 30133 352007 19 = true := rfl
private lemma k4_ok_90 : chkK4One 30557 357473 19 = true := rfl
private lemma k4_ok_91 : chkK4One 30781 360293 20 = true := rfl
private lemma k4_ok_92 : chkK4One 31667 371981 20 = true := rfl
private lemma k4_ok_93 : chkK4One 32341 380557 20 = true := rfl
private lemma k4_ok_94 : chkK4One 32797 386401 20 = true := rfl
private lemma k4_ok_95 : chkK4One 33203 391711 21 = true := rfl
private lemma k4_ok_96 : chkK4One 33569 396269 21 = true := rfl
private lemma k4_ok_97 : chkK4One 33967 401519 21 = true := rfl
private lemma k4_ok_98 : chkK4One 35023 415253 21 = true := rfl
private lemma k4_ok_99 : chkK4One 35311 418961 21 = true := rfl
private lemma k4_ok_100 : chkK4One 36887 439357 21 = true := rfl

private lemma pips4_eq_k4 {n k1 k2 k3 k4 a : ℕ}
    (_hn : 1 ≤ n) (_hk1 : 1 ≤ k1) (_hk2 : 1 ≤ k2) (_hk3 : 1 ≤ k3)
    (h1 : primeAt n = k1) (h2 : primeAt k1 = k2) (h3 : primeAt k2 = k3)
    (h4 : chkK4One k3 k4 a = true) :
    pips4 n = primeAt k4 := by
  unfold pips4
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h1, h2, h3, chkK4One_sound h4]

private lemma k123_get (n : ℕ) (h1 : 10 ≤ n) (h2 : n ≤ 100) :
    ∀ m k1 k2 k3, k123List.getD (n - 10) (0, 0, 0, 0) = (m, k1, k2, k3) →
      primeAt n = k1 ∧ primeAt k1 = k2 ∧ primeAt k2 = k3 := by
  have hall : ∀ i L, chkK123 i L = true → 1 ≤ i →
      ∀ j, j < L.length → ∀ m k1 k2 k3, L.getD j (0,0,0,0) = (m,k1,k2,k3) →
        primeAt (i + j) = k1 ∧ primeAt k1 = k2 ∧ primeAt k2 = k3 := by
    intro i L; induction L generalizing i with
    | nil => intro _ _ j hj; cases hj
    | cons hd tl ih =>
      rcases hd with ⟨m0, a1, a2, a3⟩
      intro hc hi j hj m k1 k2 k3 hget
      unfold chkK123 at hc
      have hsplit := Bool.and_eq_true _ _ |>.mp hc
      have hrest : chkK123 (i + 1) tl = true := hsplit.2
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, Prod.mk.injEq] at hget
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hget
        have h11 := hsplit.1
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h11
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ha1le⟩, ha2le⟩, ha3le⟩, h1a⟩, h1b⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩, ha1p⟩, ha2p⟩ := h11
        exact ⟨primeAt_of_piS (by omega) ha1le h1a h1b,
               primeAt_of_piS ha1p ha2le h2a h2b,
               primeAt_of_piS ha2p ha3le h3a h3b⟩
      | succ j' =>
        simp only [List.getD_cons_succ] at hget
        have := ih (i + 1) hrest (by omega) j' (by simpa using hj) m k1 k2 k3 hget
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  intro m k1 k2 k3 hget
  have hlen : k123List.length = 91 := rfl
  have := hall 10 k123List chkK123_ok (by omega) (n - 10) (by omega) m k1 k2 k3 hget
  rwa [show 10 + (n - 10) = n by omega] at this

private lemma twin_ok_10 : chkTwinOne 4397 5381 47387 11 4886 = true := rfl
private lemma twin_ok_11 : chkTwinOne 5381 7193 62927 12 6312 = true := rfl
private lemma twin_ok_12 : chkTwinOne 7193 8527 80231 14 7856 = true := rfl
private lemma twin_ok_13 : chkTwinOne 8527 9319 92219 14 8905 = true := rfl
private lemma twin_ok_14 : chkTwinOne 9319 10631 104471 15 9973 = true := rfl
private lemma twin_ok_15 : chkTwinOne 10631 12763 124541 15 11696 = true := rfl
private lemma twin_ok_16 : chkTwinOne 12763 15299 152417 16 14058 = true := rfl
private lemma twin_ok_17 : chkTwinOne 15299 15823 170759 16 15563 = true := rfl
private lemma twin_ok_18 : chkTwinOne 15823 19577 196769 16 17718 = true := rfl
private lemma twin_ok_19 : chkTwinOne 19577 21179 229547 18 20393 = true := rfl
private lemma twin_ok_20 : chkTwinOne 21179 22093 245129 18 21642 = true := rfl
private lemma twin_ok_21 : chkTwinOne 22093 24859 267959 18 23488 = true := rfl
private lemma twin_ok_22 : chkTwinOne 24859 27457 301751 19 26142 = true := rfl
private lemma twin_ok_23 : chkTwinOne 27457 30133 335171 19 28814 = true := rfl
private lemma twin_ok_24 : chkTwinOne 30133 33967 376757 20 32046 = true := rfl
private lemma twin_ok_25 : chkTwinOne 33967 37217 422549 21 35580 = true := rfl
private lemma twin_ok_26 : chkTwinOne 37217 38833 454211 21 38024 = true := rfl
private lemma twin_ok_27 : chkTwinOne 38833 40819 477809 21 39834 = true := rfl
private lemma twin_ok_28 : chkTwinOne 40819 42043 498689 22 41433 = true := rfl
private lemma twin_ok_29 : chkTwinOne 42043 43651 517079 22 42830 = true := rfl
private lemma twin_ok_30 : chkTwinOne 43651 52711 587987 23 48208 = true := rfl
private lemma twin_ok_31 : chkTwinOne 52711 55351 666089 23 54031 = true := rfl
private lemma twin_ok_32 : chkTwinOne 55351 57943 701357 23 56640 = true := rfl
private lemma twin_ok_33 : chkTwinOne 57943 60647 737129 24 59313 = true := rfl
private lemma twin_ok_34 : chkTwinOne 60647 66851 797507 24 63771 = true := rfl
private lemma twin_ok_35 : chkTwinOne 66851 68639 851801 24 67751 = true := rfl
private lemma twin_ok_36 : chkTwinOne 68639 72727 891887 24 70693 = true := rfl
private lemma twin_ok_37 : chkTwinOne 72727 77431 952667 25 75102 = true := rfl
private lemma twin_ok_38 : chkTwinOne 77431 80071 1003199 25 78746 = true := rfl
private lemma twin_ok_39 : chkTwinOne 80071 84347 1051079 26 82204 = true := rfl
private lemma twin_ok_40 : chkTwinOne 84347 87803 1104821 27 86069 = true := rfl
private lemma twin_ok_41 : chkTwinOne 87803 90023 1144439 27 88911 = true := rfl
private lemma twin_ok_42 : chkTwinOne 90023 96797 1207307 27 93436 = true := rfl
private lemma twin_ok_43 : chkTwinOne 96797 98519 1266761 28 97674 = true := rfl
private lemma twin_ok_44 : chkTwinOne 98519 101701 1301147 29 100104 = true := rfl
private lemma twin_ok_45 : chkTwinOne 101701 103069 1333151 29 102369 = true := rfl
private lemma twin_ok_46 : chkTwinOne 103069 112129 1407017 29 107593 = true := rfl
private lemma twin_ok_47 : chkTwinOne 112129 125113 1563971 30 118640 = true := rfl
private lemma twin_ok_48 : chkTwinOne 125113 127643 1674887 30 126379 = true := rfl
private lemma twin_ok_49 : chkTwinOne 127643 129229 1704587 30 128457 = true := rfl
private lemma twin_ok_50 : chkTwinOne 129229 131707 1733651 30 130459 = true := rfl
private lemma twin_ok_51 : chkTwinOne 131707 134597 1772291 30 133122 = true := rfl
private lemma twin_ok_52 : chkTwinOne 134597 137077 1810967 30 135841 = true := rfl
private lemma twin_ok_53 : chkTwinOne 137077 145547 1889651 30 141321 = true := rfl
private lemma twin_ok_54 : chkTwinOne 145547 148439 1971887 30 146979 = true := rfl
private lemma twin_ok_55 : chkTwinOne 148439 153877 2032271 30 151168 = true := rfl
private lemma twin_ok_56 : chkTwinOne 153877 160483 2119877 31 157178 = true := rfl
private lemma twin_ok_57 : chkTwinOne 160483 162257 2180921 31 161382 = true := rfl
private lemma twin_ok_58 : chkTwinOne 162257 167449 2231819 31 164841 = true := rfl
private lemma twin_ok_59 : chkTwinOne 167449 171697 2301197 32 169599 = true := rfl
private lemma twin_ok_60 : chkTwinOne 171697 173867 2348471 32 172777 = true := rfl
private lemma twin_ok_61 : chkTwinOne 173867 182261 2426057 32 178060 = true := rfl
private lemma twin_ok_62 : chkTwinOne 182261 195677 2586821 33 188985 = true := rfl
private lemma twin_ok_63 : chkTwinOne 195677 200017 2718137 34 197879 = true := rfl
private lemma twin_ok_64 : chkTwinOne 200017 202001 2765207 34 201021 = true := rfl
private lemma twin_ok_65 : chkTwinOne 202001 204067 2794787 34 203005 = true := rfl
private lemma twin_ok_66 : chkTwinOne 204067 219613 2926139 34 211875 = true := rfl
private lemma twin_ok_67 : chkTwinOne 219613 225503 3086009 34 222555 = true := rfl
private lemma twin_ok_68 : chkTwinOne 225503 234293 3195149 34 229878 = true := rfl
private lemma twin_ok_69 : chkTwinOne 234293 235891 3272837 34 235099 = true := rfl
private lemma twin_ok_70 : chkTwinOne 235891 239489 3311807 35 237689 = true := rfl
private lemma twin_ok_71 : chkTwinOne 239489 243781 3371297 35 241629 = true := rfl
private lemma twin_ok_72 : chkTwinOne 243781 250751 3456377 36 247326 = true := rfl
private lemma twin_ok_73 : chkTwinOne 250751 259657 3576359 36 255163 = true := rfl
private lemma twin_ok_74 : chkTwinOne 259657 267439 3702269 36 263551 = true := rfl
private lemma twin_ok_75 : chkTwinOne 267439 271939 3795059 36 269649 = true := rfl
private lemma twin_ok_76 : chkTwinOne 271939 275837 3858929 36 273899 = true := rfl
private lemma twin_ok_77 : chkTwinOne 275837 280913 3926957 37 278380 = true := rfl
private lemma twin_ok_78 : chkTwinOne 280913 285191 3998171 37 283021 = true := rfl
private lemma twin_ok_79 : chkTwinOne 285191 292489 4086491 37 288880 = true := rfl
private lemma twin_ok_80 : chkTwinOne 292489 304553 4234271 37 298572 = true := rfl
private lemma twin_ok_81 : chkTwinOne 304553 305999 4337519 38 305287 = true := rfl
private lemma twin_ok_82 : chkTwinOne 305999 318211 4442069 38 312141 = true := rfl
private lemma twin_ok_83 : chkTwinOne 318211 321017 4556621 38 319615 = true := rfl
private lemma twin_ok_84 : chkTwinOne 321017 326203 4618091 38 323621 = true := rfl
private lemma twin_ok_85 : chkTwinOne 326203 332099 4703057 39 329169 = true := rfl
private lemma twin_ok_86 : chkTwinOne 332099 339601 4806299 39 335856 = true := rfl
private lemma twin_ok_87 : chkTwinOne 339601 347849 4926791 39 343726 = true := rfl
private lemma twin_ok_88 : chkTwinOne 347849 352007 5021879 39 349919 = true := rfl
private lemma twin_ok_89 : chkTwinOne 352007 357473 5096471 39 354738 = true := rfl
private lemma twin_ok_90 : chkTwinOne 357473 360293 5160719 39 358889 = true := rfl
private lemma twin_ok_91 : chkTwinOne 360293 371981 5272781 40 366157 = true := rfl
private lemma twin_ok_92 : chkTwinOne 371981 380557 5429729 40 376272 = true := rfl
private lemma twin_ok_93 : chkTwinOne 380557 386401 5542001 40 383484 = true := rfl
private lemma twin_ok_94 : chkTwinOne 386401 391711 5629079 40 389054 = true := rfl
private lemma twin_ok_95 : chkTwinOne 391711 396269 5706329 40 394013 = true := rfl
private lemma twin_ok_96 : chkTwinOne 396269 401519 5782409 41 398876 = true := rfl
private lemma twin_ok_97 : chkTwinOne 401519 415253 5930537 42 408427 = true := rfl
private lemma twin_ok_98 : chkTwinOne 415253 418961 6066587 42 417106 = true := rfl
private lemma twin_ok_99 : chkTwinOne 418961 439357 6255419 42 429165 = true := rfl

private def k4List : List (ℕ × ℕ × ℕ) := [
  (599,4397,6), (709,5381,7), (919,7193,8), (1063,8527,8), (1153,9319,8),
  (1297,10631,8), (1523,12763,9), (1787,15299,9), (1847,15823,9), (2221,19577,9),
  (2381,21179,9), (2477,22093,9), (2749,24859,10), (3001,27457,10), (3259,30133,11),
  (3637,33967,11), (3943,37217,11), (4091,38833,11), (4273,40819,11), (4397,42043,11),
  (4549,43651,11), (5381,52711,12), (5623,55351,12), (5869,57943,12), (6113,60647,12),
  (6661,66851,12), (6823,68639,12), (7193,72727,13), (7607,77431,13), (7841,80071,14),
  (8221,84347,14), (8527,87803,14), (8719,90023,14), (9319,96797,14), (9461,98519,14),
  (9739,101701,14), (9859,103069,14), (10631,112129,15), (11743,125113,15), (11953,127643,15),
  (12097,129229,15), (12301,131707,15), (12547,134597,15), (12763,137077,15), (13469,145547,15),
  (13709,148439,15), (14177,153877,16), (14723,160483,16), (14867,162257,16), (15299,167449,16),
  (15641,171697,16), (15823,173867,16), (16519,182261,16), (17627,195677,16), (17987,200017,16),
  (18149,202001,16), (18311,204067,16), (19577,219613,17), (20063,225503,17), (20773,234293,18),
  (20899,235891,18), (21179,239489,18), (21529,243781,18), (22093,250751,18), (22811,259657,18),
  (23431,267439,18), (23801,271939,18), (24107,275837,18), (24509,280913,18), (24859,285191,18),
  (25423,292489,18), (26371,304553,19), (26489,305999,19), (27457,318211,19), (27689,321017,19),
  (28109,326203,19), (28573,332099,19), (29153,339601,19), (29803,347849,19), (30133,352007,19),
  (30557,357473,19), (30781,360293,20), (31667,371981,20), (32341,380557,20), (32797,386401,20),
  (33203,391711,21), (33569,396269,21), (33967,401519,21), (35023,415253,21), (35311,418961,21),
  (36887,439357,21)
]
private def twinList : List (ℕ × ℕ × ℕ) := [
  (47387,11,4886), (62927,12,6312), (80231,14,7856), (92219,14,8905),
  (104471,15,9973), (124541,15,11696), (152417,16,14058), (170759,16,15563),
  (196769,16,17718), (229547,18,20393), (245129,18,21642), (267959,18,23488),
  (301751,19,26142), (335171,19,28814), (376757,20,32046), (422549,21,35580),
  (454211,21,38024), (477809,21,39834), (498689,22,41433), (517079,22,42830),
  (587987,23,48208), (666089,23,54031), (701357,23,56640), (737129,24,59313),
  (797507,24,63771), (851801,24,67751), (891887,24,70693), (952667,25,75102),
  (1003199,25,78746), (1051079,26,82204), (1104821,27,86069), (1144439,27,88911),
  (1207307,27,93436), (1266761,28,97674), (1301147,29,100104), (1333151,29,102369),
  (1407017,29,107593), (1563971,30,118640), (1674887,30,126379), (1704587,30,128457),
  (1733651,30,130459), (1772291,30,133122), (1810967,30,135841), (1889651,30,141321),
  (1971887,30,146979), (2032271,30,151168), (2119877,31,157178), (2180921,31,161382),
  (2231819,31,164841), (2301197,32,169599), (2348471,32,172777), (2426057,32,178060),
  (2586821,33,188985), (2718137,34,197879), (2765207,34,201021), (2794787,34,203005),
  (2926139,34,211875), (3086009,34,222555), (3195149,34,229878), (3272837,34,235099),
  (3311807,35,237689), (3371297,35,241629), (3456377,36,247326), (3576359,36,255163),
  (3702269,36,263551), (3795059,36,269649), (3858929,36,273899), (3926957,37,278380),
  (3998171,37,283021), (4086491,37,288880), (4234271,37,298572), (4337519,38,305287),
  (4442069,38,312141), (4556621,38,319615), (4618091,38,323621), (4703057,39,329169),
  (4806299,39,335856), (4926791,39,343726), (5021879,39,349919), (5096471,39,354738),
  (5160719,39,358889), (5272781,40,366157), (5429729,40,376272), (5542001,40,383484),
  (5629079,40,389054), (5706329,40,394013), (5782409,41,398876), (5930537,42,408427),
  (6066587,42,417106), (6255419,42,429165)
]

private lemma k4List_eq (n : ℕ) (h1 : 10 ≤ n) (h2 : n ≤ 100) :
    let e := k4List.getD (n - 10) (0, 0, 0)
    chkK4One e.1 e.2.1 e.2.2 = true := by
  interval_cases n

  · exact k4_ok_10
  · exact k4_ok_11
  · exact k4_ok_12
  · exact k4_ok_13
  · exact k4_ok_14
  · exact k4_ok_15
  · exact k4_ok_16
  · exact k4_ok_17
  · exact k4_ok_18
  · exact k4_ok_19
  · exact k4_ok_20
  · exact k4_ok_21
  · exact k4_ok_22
  · exact k4_ok_23
  · exact k4_ok_24
  · exact k4_ok_25
  · exact k4_ok_26
  · exact k4_ok_27
  · exact k4_ok_28
  · exact k4_ok_29
  · exact k4_ok_30
  · exact k4_ok_31
  · exact k4_ok_32
  · exact k4_ok_33
  · exact k4_ok_34
  · exact k4_ok_35
  · exact k4_ok_36
  · exact k4_ok_37
  · exact k4_ok_38
  · exact k4_ok_39
  · exact k4_ok_40
  · exact k4_ok_41
  · exact k4_ok_42
  · exact k4_ok_43
  · exact k4_ok_44
  · exact k4_ok_45
  · exact k4_ok_46
  · exact k4_ok_47
  · exact k4_ok_48
  · exact k4_ok_49
  · exact k4_ok_50
  · exact k4_ok_51
  · exact k4_ok_52
  · exact k4_ok_53
  · exact k4_ok_54
  · exact k4_ok_55
  · exact k4_ok_56
  · exact k4_ok_57
  · exact k4_ok_58
  · exact k4_ok_59
  · exact k4_ok_60
  · exact k4_ok_61
  · exact k4_ok_62
  · exact k4_ok_63
  · exact k4_ok_64
  · exact k4_ok_65
  · exact k4_ok_66
  · exact k4_ok_67
  · exact k4_ok_68
  · exact k4_ok_69
  · exact k4_ok_70
  · exact k4_ok_71
  · exact k4_ok_72
  · exact k4_ok_73
  · exact k4_ok_74
  · exact k4_ok_75
  · exact k4_ok_76
  · exact k4_ok_77
  · exact k4_ok_78
  · exact k4_ok_79
  · exact k4_ok_80
  · exact k4_ok_81
  · exact k4_ok_82
  · exact k4_ok_83
  · exact k4_ok_84
  · exact k4_ok_85
  · exact k4_ok_86
  · exact k4_ok_87
  · exact k4_ok_88
  · exact k4_ok_89
  · exact k4_ok_90
  · exact k4_ok_91
  · exact k4_ok_92
  · exact k4_ok_93
  · exact k4_ok_94
  · exact k4_ok_95
  · exact k4_ok_96
  · exact k4_ok_97
  · exact k4_ok_98
  · exact k4_ok_99
  · exact k4_ok_100

private lemma k4_sound (n : ℕ) (h1 : 10 ≤ n) (h2 : n ≤ 100) :
    pips4 n = primeAt (k4List.getD (n - 10) (0, 0, 0)).2.1 := by
  have hk := k123_get n h1 h2
  have hmatch : (k123List.getD (n - 10) (0,0,0,0)).2.2.2 = (k4List.getD (n - 10) (0,0,0)).1 := by
    have : ∀ j, j < 91 → (k123List.getD j (0,0,0,0)).2.2.2 = (k4List.getD j (0,0,0)).1 := by
      have hc : (List.range 91).all (fun j =>
        Nat.beq (k123List.getD j (0,0,0,0)).2.2.2 (k4List.getD j (0,0,0)).1) = true := by rfl
      intro j hj
      have := List.all_eq_true.mp hc j (List.mem_range.mpr hj)
      simpa [Nat.beq_eq] using this
    exact this (n - 10) (by omega)
  rcases he : k123List.getD (n - 10) (0,0,0,0) with ⟨m, a1, a2, a3⟩
  rw [he] at hmatch
  dsimp only at hmatch
  have ⟨p1, p2, p3⟩ := hk m a1 a2 a3 he
  have hk4 := chkK4One_sound (k4List_eq n h1 h2)
  unfold pips4
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [p1, p2, p3, hmatch, hk4]

private lemma twinList_ok (n : ℕ) (h1 : 10 ≤ n) (h2 : n < 100) :
    chkTwinOne (k4List.getD (n - 10) (0,0,0)).2.1
               (k4List.getD (n + 1 - 10) (0,0,0)).2.1
               (twinList.getD (n - 10) (0,0,0)).1
               (twinList.getD (n - 10) (0,0,0)).2.1
               (twinList.getD (n - 10) (0,0,0)).2.2 = true := by
  interval_cases n

  · exact twin_ok_10
  · exact twin_ok_11
  · exact twin_ok_12
  · exact twin_ok_13
  · exact twin_ok_14
  · exact twin_ok_15
  · exact twin_ok_16
  · exact twin_ok_17
  · exact twin_ok_18
  · exact twin_ok_19
  · exact twin_ok_20
  · exact twin_ok_21
  · exact twin_ok_22
  · exact twin_ok_23
  · exact twin_ok_24
  · exact twin_ok_25
  · exact twin_ok_26
  · exact twin_ok_27
  · exact twin_ok_28
  · exact twin_ok_29
  · exact twin_ok_30
  · exact twin_ok_31
  · exact twin_ok_32
  · exact twin_ok_33
  · exact twin_ok_34
  · exact twin_ok_35
  · exact twin_ok_36
  · exact twin_ok_37
  · exact twin_ok_38
  · exact twin_ok_39
  · exact twin_ok_40
  · exact twin_ok_41
  · exact twin_ok_42
  · exact twin_ok_43
  · exact twin_ok_44
  · exact twin_ok_45
  · exact twin_ok_46
  · exact twin_ok_47
  · exact twin_ok_48
  · exact twin_ok_49
  · exact twin_ok_50
  · exact twin_ok_51
  · exact twin_ok_52
  · exact twin_ok_53
  · exact twin_ok_54
  · exact twin_ok_55
  · exact twin_ok_56
  · exact twin_ok_57
  · exact twin_ok_58
  · exact twin_ok_59
  · exact twin_ok_60
  · exact twin_ok_61
  · exact twin_ok_62
  · exact twin_ok_63
  · exact twin_ok_64
  · exact twin_ok_65
  · exact twin_ok_66
  · exact twin_ok_67
  · exact twin_ok_68
  · exact twin_ok_69
  · exact twin_ok_70
  · exact twin_ok_71
  · exact twin_ok_72
  · exact twin_ok_73
  · exact twin_ok_74
  · exact twin_ok_75
  · exact twin_ok_76
  · exact twin_ok_77
  · exact twin_ok_78
  · exact twin_ok_79
  · exact twin_ok_80
  · exact twin_ok_81
  · exact twin_ok_82
  · exact twin_ok_83
  · exact twin_ok_84
  · exact twin_ok_85
  · exact twin_ok_86
  · exact twin_ok_87
  · exact twin_ok_88
  · exact twin_ok_89
  · exact twin_ok_90
  · exact twin_ok_91
  · exact twin_ok_92
  · exact twin_ok_93
  · exact twin_ok_94
  · exact twin_ok_95
  · exact twin_ok_96
  · exact twin_ok_97
  · exact twin_ok_98
  · exact twin_ok_99

private theorem main : OMA.R_oeis_a088973_R1.H2 := by
  intro n h1 h2
  set p := (twinList.getD (n - 10) (0, 0, 0)).1
  have ht := chkTwinOne_sound (twinList_ok n h1 h2)
  have hlo := k4_sound n h1 (by omega)
  have hhi := k4_sound (n + 1) (by omega) (by omega)
  exact ⟨p, ht.1, ht.2.1, ht.2.2.1, hlo ▸ ht.2.2.2.1, hhi ▸ ht.2.2.2.2⟩

end OMA.P_oeis_a088973_R1_H2

theorem OMA.solution : OMA.R_oeis_a088973_R1.H2 := OMA.P_oeis_a088973_R1_H2.main

