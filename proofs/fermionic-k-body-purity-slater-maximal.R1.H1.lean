import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

/-!
# Exact certificates for fermionic k-body purity cuts k = 10, 11, 12

Proves `OMA.R_fermionic_k_body_purity_slater_maximal_R1.H1`: for every `k ∈ {10, 11, 12}`
and every `a ≥ k`, there exists `D > 0` and a skew-symmetric integer matrix `L` with
nonnegative contraction-certificate rows `R(k, a, D, L, c, i) ≥ 0`.

Constructs compact exact skew-symmetric polynomial certificates `L(a - a₀)` via the
Aquila interval-weight parameterization (hexagon:2612.05730v1 §9) for `k = 10 (a ≥ 15)`,
`k = 11 (a ≥ 20)`, and `k = 12 (a ≥ 30)`, plus 32 compact constant integer certificates
for the remaining small `a` values verified against shared kernel-checked `V(k, d, i, b)`
tables. Kernel-verified directly using only standard Lean foundations.
-/

-- Credit: @longvvy

namespace FermionH1Win
open BigOperators Finset

private def myFact : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 24
  | 5 => 120
  | 6 => 720
  | 7 => 5040
  | 8 => 40320
  | 9 => 362880
  | 10 => 3628800
  | 11 => 39916800
  | 12 => 479001600
  | n + 1 => (n + 1) * myFact n
private lemma myFact_eq (n : ℕ) : myFact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    match n, ih with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => rfl
    | n + 12, ih => simp only [myFact, Nat.factorial_succ, ih]

private def ch41Row (n : ℕ) : List ℕ :=
  (if n ≤ 20 then (if n ≤ 10 then (if n ≤ 5 then (if n ≤ 2 then (if n ≤ 1 then (if n ≤ 0 then [1] else [1,1]) else [1,2,1]) else (if n ≤ 4 then (if n ≤ 3 then [1,3,3,1] else [1,4,6,4,1]) else [1,5,10,10,5,1])) else (if n ≤ 8 then (if n ≤ 7 then (if n ≤ 6 then [1,6,15,20,15,6,1] else [1,7,21,35,35,21,7,1]) else [1,8,28,56,70,56,28,8,1]) else (if n ≤ 9 then [1,9,36,84,126,126,84,36,9,1] else [1,10,45,120,210,252,210,120,45,10,1]))) else (if n ≤ 15 then (if n ≤ 13 then (if n ≤ 12 then (if n ≤ 11 then [1,11,55,165,330,462,462,330,165,55,11,1] else [1,12,66,220,495,792,924,792,495,220,66,12,1]) else [1,13,78,286,715,1287,1716,1716,1287,715,286,78,13]) else (if n ≤ 14 then [1,14,91,364,1001,2002,3003,3432,3003,2002,1001,364,91] else [1,15,105,455,1365,3003,5005,6435,6435,5005,3003,1365,455])) else (if n ≤ 18 then (if n ≤ 17 then (if n ≤ 16 then [1,16,120,560,1820,4368,8008,11440,12870,11440,8008,4368,1820] else [1,17,136,680,2380,6188,12376,19448,24310,24310,19448,12376,6188]) else [1,18,153,816,3060,8568,18564,31824,43758,48620,43758,31824,18564]) else (if n ≤ 19 then [1,19,171,969,3876,11628,27132,50388,75582,92378,92378,75582,50388] else [1,20,190,1140,4845,15504,38760,77520,125970,167960,184756,167960,125970])))) else (if n ≤ 31 then (if n ≤ 26 then (if n ≤ 23 then (if n ≤ 22 then (if n ≤ 21 then [1,21,210,1330,5985,20349,54264,116280,203490,293930,352716,352716,293930] else [1,22,231,1540,7315,26334,74613,170544,319770,497420,646646,705432,646646]) else [1,23,253,1771,8855,33649,100947,245157,490314,817190,1144066,1352078,1352078]) else (if n ≤ 25 then (if n ≤ 24 then [1,24,276,2024,10626,42504,134596,346104,735471,1307504,1961256,2496144,2704156] else [1,25,300,2300,12650,53130,177100,480700,1081575,2042975,3268760,4457400,5200300]) else [1,26,325,2600,14950,65780,230230,657800,1562275,3124550,5311735,7726160,9657700])) else (if n ≤ 29 then (if n ≤ 28 then (if n ≤ 27 then [1,27,351,2925,17550,80730,296010,888030,2220075,4686825,8436285,13037895,17383860] else [1,28,378,3276,20475,98280,376740,1184040,3108105,6906900,13123110,21474180,30421755]) else [1,29,406,3654,23751,118755,475020,1560780,4292145,10015005,20030010,34597290,51895935]) else (if n ≤ 30 then [1,30,435,4060,27405,142506,593775,2035800,5852925,14307150,30045015,54627300,86493225] else [1,31,465,4495,31465,169911,736281,2629575,7888725,20160075,44352165,84672315,141120525]))) else (if n ≤ 36 then (if n ≤ 34 then (if n ≤ 33 then (if n ≤ 32 then [1,32,496,4960,35960,201376,906192,3365856,10518300,28048800,64512240,129024480,225792840] else [1,33,528,5456,40920,237336,1107568,4272048,13884156,38567100,92561040,193536720,354817320]) else [1,34,561,5984,46376,278256,1344904,5379616,18156204,52451256,131128140,286097760,548354040]) else (if n ≤ 35 then [1,35,595,6545,52360,324632,1623160,6724520,23535820,70607460,183579396,417225900,834451800] else [1,36,630,7140,58905,376992,1947792,8347680,30260340,94143280,254186856,600805296,1251677700])) else (if n ≤ 39 then (if n ≤ 38 then (if n ≤ 37 then [1,37,666,7770,66045,435897,2324784,10295472,38608020,124403620,348330136,854992152,1852482996] else [1,38,703,8436,73815,501942,2760681,12620256,48903492,163011640,472733756,1203322288,2707475148]) else [1,39,741,9139,82251,575757,3262623,15380937,61523748,211915132,635745396,1676056044,3910797436]) else (if n ≤ 40 then [1,40,780,9880,91390,658008,3838380,18643560,76904685,273438880,847660528,2311801440,5586853480] else [1,41,820,10660,101270,749398,4496388,22481940,95548245,350343565,1121099408,3159461968,7898654920])))))
private def ch41 (n r : ℕ) : ℕ := (ch41Row n).getD r 0
private def ch41StepOk (n : ℕ) : Bool :=
  ch41 (n + 1) 0 == 1 &&
  (List.range 12).all fun r => ch41 (n + 1) (r + 1) == ch41 n r + ch41 n (r + 1)
private theorem hch41 : (List.range 41).all ch41StepOk = true := rfl
private lemma ch41_eq (n r : ℕ) (hn : n ≤ 41) (hr : r ≤ 12) : ch41 n r = n.choose r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => rfl
    | succ r => simp [ch41, ch41Row]
  | succ n ih =>
    have hs := (List.all_eq_true.mp hch41) n (List.mem_range.mpr (by omega))
    unfold ch41StepOk at hs
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hs
    cases r with
    | zero => rw [Nat.choose_zero_right]; exact hs.1
    | succ r =>
      rw [Nat.choose_succ_succ, hs.2 r (by omega), ih r (by omega) (by omega), ih (r + 1) (by omega) (by omega)]
private abbrev myChoose (n r : ℕ) : ℕ := ch41 n r
private lemma myChoose_eq (n r : ℕ) (hn : n ≤ 12) (hr : r ≤ 12) : myChoose n r = n.choose r :=
  ch41_eq n r (by omega) hr

private def sgn (n : ℕ) : ℤ := if n % 2 == 0 then 1 else -1
private lemma sgn_eq (n : ℕ) : sgn n = (-1 : ℤ) ^ n := by
  unfold sgn
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [← two_mul, pow_mul]
  · simp [show (2 * m + 1) % 2 = 1 by omega, pow_succ, pow_mul]

private abbrev P := List ℤ
private def evalP (x : ℤ) : P → ℤ | [] => 0 | a :: p => a + x * evalP x p
private def addP : P → P → P | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: addP p q
private def scaleP (a : ℤ) (p : P) : P := if a == 0 then [] else p.map (a * ·)
private def negP (p : P) : P := scaleP (-1) p
private def mulP : P → P → P
  | [], _ => []
  | a :: p, q => if a == 0 then 0 :: mulP p q else addP (scaleP a q) (0 :: mulP p q)
private def sumFromP (lo : ℕ) : ℕ → (ℕ → P) → P
  | 0, _ => []
  | cnt + 1, f => addP (f (lo + cnt)) (sumFromP lo cnt f)
private def sumRangeP (n : ℕ) (f : ℕ → P) : P := sumFromP 0 n f
private def goodP (p : P) : Bool := p.all (fun a => decide (0 ≤ a))

private lemma evalP_add (x : ℤ) (p q : P) : evalP x (addP p q) = evalP x p + evalP x q := by
  induction p generalizing q with
  | nil => simp [addP, evalP]
  | cons a p ih => cases q with | nil => simp [addP, evalP] | cons b q => simp [addP, evalP, ih]; ring
private lemma evalP_scale (x a : ℤ) (p : P) : evalP x (scaleP a p) = a * evalP x p := by
  unfold scaleP
  by_cases ha : a = 0
  · simp [ha, evalP]
  · have hne : (a == 0) = false := beq_false_of_ne ha
    rw [hne]; dsimp
    induction p with | nil => simp [evalP] | cons b p ih => simp [evalP, ih]; ring
private lemma evalP_neg (x : ℤ) (p : P) : evalP x (negP p) = -evalP x p := by simp [negP, evalP_scale]
private lemma evalP_mul (x : ℤ) (p q : P) : evalP x (mulP p q) = evalP x p * evalP x q := by
  induction p with
  | nil => simp [mulP, evalP]
  | cons a p ih =>
    unfold mulP
    by_cases ha : a = 0
    · simp [ha, evalP, ih]; ring
    · have hne : (a == 0) = false := beq_false_of_ne ha
      rw [hne]; dsimp; simp [evalP_add, evalP_scale, evalP, ih]; ring
private lemma evalP_sumFrom (x : ℤ) (lo cnt : ℕ) (f : ℕ → P) :
    evalP x (sumFromP lo cnt f) = ∑ i ∈ range cnt, evalP x (f (lo + i)) := by
  induction cnt with
  | zero => simp [sumFromP, evalP]
  | succ cnt ih => rw [sumFromP, evalP_add, ih, sum_range_succ, add_comm]
private lemma evalP_sumRange (x : ℤ) (n : ℕ) (f : ℕ → P) :
    evalP x (sumRangeP n f) = ∑ i ∈ range n, evalP x (f i) := by
  simpa [sumRangeP] using evalP_sumFrom x 0 n f
private lemma evalP_nonneg (x : ℤ) (hx : 0 ≤ x) (p : P) (h : goodP p = true) : 0 ≤ evalP x p := by
  induction p with
  | nil => simp [evalP]
  | cons a p ih =>
    have hh : 0 ≤ a ∧ goodP p = true := by simpa [goodP] using h
    exact add_nonneg hh.1 (mul_nonneg hx (ih hh.2))
private lemma evalP_pos (x : ℤ) (hx : 0 ≤ x) (p : P) (hg : goodP p = true) (hp : 0 < p.headD 0) : 0 < evalP x p := by
  cases p with
  | nil => simp at hp
  | cons a p =>
    have hh : 0 ≤ a ∧ goodP p = true := by simpa [goodP] using hg
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hx (evalP_nonneg x hx p hh.2))

private def fallP (off : ℕ) : ℕ → P
  | 0 => [1]
  | r + 1 => mulP (fallP off r) [(off : ℤ) - (r : ℤ), 1]
private lemma evalP_fallP (x : ℤ) (off r : ℕ) :
    evalP x (fallP off r) = ∏ j ∈ range r, (x + (off : ℤ) - (j : ℤ)) := by
  induction r with
  | zero => simp [fallP, evalP]
  | succ r ih => rw [fallP, evalP_mul, ih, prod_range_succ]; simp only [evalP, mul_zero, add_zero, mul_one]; ring
private lemma evalP_fall_choose (x off r : ℕ) :
    evalP (x : ℤ) (fallP off r) = (r.factorial : ℤ) * ((x + off).choose r : ℤ) := by
  rw [evalP_fallP]
  by_cases hr : r ≤ x + off
  · have he : (∏ j ∈ range r, ((x : ℤ) + (off : ℤ) - (j : ℤ))) = ((x + off).descFactorial r : ℤ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl; intro j hj
      rw [Nat.cast_sub (by have := mem_range.mp hj; omega), Nat.cast_add]
    rw [he, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  · rw [Nat.choose_eq_zero_of_lt (by omega : x + off < r), Nat.cast_zero, mul_zero]
    apply Finset.prod_eq_zero (mem_range.mpr (by omega : x + off < r)); push_cast; ring

private def vScaledP (k a0 c i b : ℕ) : P :=
  sumRangeP (min b i + 1) fun r =>
    scaleP (((myFact k / myFact r : ℕ) : ℤ) * sgn r * (myChoose i r : ℤ) * (myChoose (k - i) (b - r) : ℤ))
      (fallP (a0 - c + i) r)

private lemma vScaledP_eval (k a0 x : ℕ) (hk : k ≤ 12) (hka : k ≤ a0) (c i b : Fin (k + 1)) :
    evalP (x : ℤ) (vScaledP k a0 c.val i.val b.val) = (k.factorial : ℤ) *
      (∑ r : Fin (k + 1), if r.val ≤ b.val then
        (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
          ((a0 + x - c.val + i.val).choose r.val : ℤ) * ((k - i.val).choose (b.val - r.val) : ℤ)
        else 0) := by
  unfold vScaledP; rw [evalP_sumRange]
  let f (r : ℕ) : ℤ := if r ≤ b.val then (-1 : ℤ) ^ r * (i.val.choose r : ℤ) * ((a0 + x - c.val + i.val).choose r : ℤ) * ((k - i.val).choose (b.val - r) : ℤ) else 0
  change _ = (k.factorial : ℤ) * (∑ r : Fin (k + 1), f r.val)
  rw [Fin.sum_univ_eq_sum_range f, mul_sum]
  have hsub : (∑ r ∈ range (min b.val i.val + 1), (k.factorial : ℤ) * f r) = ∑ r ∈ range (k + 1), (k.factorial : ℤ) * f r := by
    apply Finset.sum_subset
    · intro r hr; exact mem_range.mpr (by have := mem_range.mp hr; have := b.isLt; omega)
    · intro r _ hn
      have hgt : min b.val i.val < r := by have : ¬ r < min b.val i.val + 1 := fun h => hn (mem_range.mpr h); omega
      dsimp [f]
      by_cases hrb : r ≤ b.val
      · simp [hrb, Nat.choose_eq_zero_of_lt (by omega : i.val < r)]
      · simp [hrb]
  rw [← hsub]; apply Finset.sum_congr rfl; intro r hr
  have hmin : r ≤ min b.val i.val := Nat.le_of_lt_succ (mem_range.mp hr)
  have hrb : r ≤ b.val := hmin.trans (min_le_left _ _)
  have hrk : r ≤ k := hrb.trans (Nat.le_of_lt_succ b.isLt)
  rw [evalP_scale, evalP_fall_choose, myFact_eq, myFact_eq, sgn_eq,
      myChoose_eq i.val r (by have := i.isLt; omega) (by omega),
      myChoose_eq (k - i.val) (b.val - r) (by omega) (by have := b.isLt; omega)]
  dsimp [f]; rw [if_pos hrb]
  have hcl : c.val ≤ k := Nat.le_of_lt_succ c.isLt
  rw [show x + (a0 - c.val + i.val) = a0 + x - c.val + i.val by omega]
  have hf : ((k.factorial / r.factorial : ℕ) : ℤ) * (r.factorial : ℤ) = (k.factorial : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hrk)
  calc (((k.factorial / r.factorial : ℕ) : ℤ) * (-1 : ℤ) ^ r * (i.val.choose r : ℤ) * ((k - i.val).choose (b.val - r) : ℤ)) *
        ((r.factorial : ℤ) * ((a0 + x - c.val + i.val).choose r : ℤ))
      = (((k.factorial / r.factorial : ℕ) : ℤ) * (r.factorial : ℤ)) *
        ((-1 : ℤ) ^ r * (i.val.choose r : ℤ) * ((a0 + x - c.val + i.val).choose r : ℤ) * ((k - i.val).choose (b.val - r) : ℤ)) := by ring
    _ = _ := by rw [hf]

private def RpolyP (k a0 : ℕ) (d : P) (L : ℕ → ℕ → P) (c i : ℕ) : P :=
  addP (scaleP ((myFact k : ℤ) * ((if c == 0 then 1 else 0) - (if c == k && i == k then 1 else 0))) d)
       (sumRangeP (k + 1) fun b => mulP (L c b) (vScaledP k a0 c i b))

private lemma skewP_eval (x : ℤ) (U : ℕ → ℕ → P) (c b : ℕ) :
    evalP x (if c < b then U c b else if b < c then negP (U b c) else []) =
    -evalP x (if b < c then U b c else if c < b then negP (U c b) else []) := by
  by_cases h1 : c < b
  · simp [h1, not_lt_of_ge h1.le, evalP_neg]
  · by_cases h2 : b < c <;> simp [h1, h2, evalP_neg, evalP]

private theorem cert_of_poly_L (k a0 : ℕ) (d : P) (U : ℕ → ℕ → P)
    (hk : k ≤ 12) (hka : k ≤ a0)
    (hd : goodP d = true) (hp : 0 < d.headD 0)
    (hR : ∀ c i : ℕ, c ≤ k → i ≤ k → goodP (RpolyP k a0 d (fun c b => if c < b then U c b else if b < c then negP (U b c) else []) c i) = true) :
    ∀ a : ℕ, a0 ≤ a → ∃ D : ℤ, ∃ L : Fin (k + 1) → Fin (k + 1) → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last k ∧ i = Fin.last k then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin (k + 1), if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((a - c.val + i.val).choose r.val : ℤ) * ((k - i.val).choose (b.val - r.val) : ℤ)
          else 0)) := by
  let LP : ℕ → ℕ → P := fun c b => if c < b then U c b else if b < c then negP (U b c) else []
  intro a ha
  let x := a - a0
  have hax : a0 + x = a := by dsimp [x]; omega
  refine ⟨evalP (x : ℤ) d, fun c b => evalP (x : ℤ) (LP c.val b.val), evalP_pos (x : ℤ) (by positivity) d hd hp, ?_, ?_⟩
  · intro c b; exact skewP_eval (x : ℤ) U c.val b.val
  · intro c i
    have hh : 0 ≤ evalP (x : ℤ) (RpolyP k a0 d LP c.val i.val) :=
      evalP_nonneg (x : ℤ) (by positivity) _ (hR c.val i.val (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ i.isLt))
    have heq : evalP (x : ℤ) (RpolyP k a0 d LP c.val i.val) = (k.factorial : ℤ) *
        (evalP (x : ℤ) d * ((if c = 0 then 1 else 0) - (if c = Fin.last k ∧ i = Fin.last k then 1 else 0)) +
          ∑ b : Fin (k + 1), evalP (x : ℤ) (LP c.val b.val) * (∑ r : Fin (k + 1), if r.val ≤ b.val then
            (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
              ((a - c.val + i.val).choose r.val : ℤ) * ((k - i.val).choose (b.val - r.val) : ℤ)
            else 0)) := by
      unfold RpolyP; rw [evalP_add, evalP_scale, evalP_sumRange, myFact_eq, mul_add, mul_sum]
      congr 1
      · have h0 : (c.val == 0) = true ↔ c = 0 := by rw [beq_iff_eq, Fin.ext_iff]; rfl
        have hc : (c.val == k) = true ↔ c = Fin.last k := by rw [beq_iff_eq, Fin.ext_iff]; rfl
        have hi : (i.val == k) = true ↔ i = Fin.last k := by rw [beq_iff_eq, Fin.ext_iff]; rfl
        simp only [Bool.and_eq_true, h0, hc, hi]; ring
      · rw [← Fin.sum_univ_eq_sum_range (fun b => evalP (x : ℤ) (mulP (LP c.val b) (vScaledP k a0 c.val i.val b))) (k + 1)]
        apply Finset.sum_congr rfl; intro b _
        rw [evalP_mul, vScaledP_eval k a0 x hk hka c i b, hax]; ring
    rw [heq] at hh
    exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast Nat.factorial_pos k)

private def dotZ : List ℤ → List ℤ → ℤ
  | a :: xs, b :: ys => a * b + dotZ xs ys
  | _, _ => 0
private lemma dotZ_eq (xs ys : List ℤ) (n : ℕ) (hx : xs.length = n) (hy : ys.length = n) :
    dotZ xs ys = ∑ b : Fin n, xs.getD b.val 0 * ys.getD b.val 0 := by
  induction n generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp_all [dotZ]
  | succ n ih =>
    cases xs with | nil => simp at hx | cons x xs =>
    cases ys with | nil => simp at hy | cons y ys =>
    simp only [dotZ, Fin.sum_univ_succ]
    have := ih xs ys (by simpa using hx) (by simpa using hy)
    rw [this]; rfl

private def sumFromZ (lo : ℕ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | cnt + 1, f => f (lo + cnt) + sumFromZ lo cnt f
private def sumRangeZ (n : ℕ) (f : ℕ → ℤ) : ℤ := sumFromZ 0 n f
private lemma sumFromZ_eq (lo cnt : ℕ) (f : ℕ → ℤ) : sumFromZ lo cnt f = ∑ i ∈ range cnt, f (lo + i) := by
  induction cnt with | zero => simp [sumFromZ] | succ cnt ih => rw [sumFromZ, ih, sum_range_succ, add_comm]
private lemma sumRangeZ_eq (n : ℕ) (f : ℕ → ℤ) : sumRangeZ n f = ∑ i ∈ range n, f i := by
  simpa [sumRangeZ] using sumFromZ_eq 0 n f

private def Vspec (k d i b : ℕ) : ℤ :=
  sumRangeZ (min b i + 1) fun r =>
    sgn r * (ch41 i r : ℤ) * (ch41 d r : ℤ) * (ch41 (k - i) (b - r) : ℤ)
private lemma Vspec_eq (k d : ℕ) (hk : k ≤ 12) (hd : d ≤ 41) (i b : Fin (k + 1)) :
    Vspec k d i.val b.val = ∑ r : Fin (k + 1), if r.val ≤ b.val then
      (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
        (d.choose r.val : ℤ) * ((k - i.val).choose (b.val - r.val) : ℤ) else 0 := by
  unfold Vspec; rw [sumRangeZ_eq, Fin.sum_univ_eq_sum_range (fun r => if r ≤ b.val then (-1 : ℤ) ^ r * (i.val.choose r : ℤ) * (d.choose r : ℤ) * ((k - i.val).choose (b.val - r) : ℤ) else 0)]
  have hsub : (∑ r ∈ range (min b.val i.val + 1), if r ≤ b.val then (-1 : ℤ) ^ r * (i.val.choose r : ℤ) * (d.choose r : ℤ) * ((k - i.val).choose (b.val - r) : ℤ) else 0) =
      ∑ r ∈ range (k + 1), if r ≤ b.val then (-1 : ℤ) ^ r * (i.val.choose r : ℤ) * (d.choose r : ℤ) * ((k - i.val).choose (b.val - r) : ℤ) else 0 := by
    apply Finset.sum_subset
    · intro r hr; exact mem_range.mpr (by have := mem_range.mp hr; have := b.isLt; omega)
    · intro r _ hn
      have hgt : min b.val i.val < r := by have : ¬ r < min b.val i.val + 1 := fun h => hn (mem_range.mpr h); omega
      by_cases hrb : r ≤ b.val
      · simp [hrb, Nat.choose_eq_zero_of_lt (by omega : i.val < r)]
      · simp [hrb]
  rw [← hsub]; apply Finset.sum_congr rfl; intro r hr
  have hmin : r ≤ min b.val i.val := Nat.le_of_lt_succ (mem_range.mp hr)
  have hrb : r ≤ b.val := hmin.trans (min_le_left _ _)
  have hr12 : r ≤ 12 := by have := b.isLt; omega
  rw [if_pos hrb, sgn_eq, ch41_eq i.val r (by have := i.isLt; omega) hr12,
      ch41_eq d r hd hr12, ch41_eq (k - i.val) (b.val - r) (by omega) (by have := b.isLt; omega)]

private def checkVMat (k d : ℕ) (M : List (List ℤ)) : Bool :=
  (List.range (k + 1)).all fun i =>
    let row := M.getD i []
    row.length == k + 1 && (List.range (k + 1)).all fun b => row.getD b 0 == Vspec k d i b
private def isSkewTab (k : ℕ) (L : List (List ℤ)) : Bool :=
  L.length == k + 1 &&
  (List.range (k + 1)).all fun c => (L.getD c []).length == k + 1 &&
    (List.range (k + 1)).all fun b => (L.getD c []).getD b 0 == -((L.getD b []).getD c 0)
private def checkFinTab (k a : ℕ) (D : ℤ) (Vtab : ℕ → List (List ℤ)) (L : List (List ℤ)) : Bool :=
  isSkewTab k L && (List.range (k + 1)).all fun c =>
    let Lrow := L.getD c []
    (List.range (k + 1)).all fun i =>
      decide (0 ≤ D * ((if c == 0 then 1 else 0) - (if c == k && i == k then 1 else 0)) + dotZ Lrow ((Vtab (a - c + i)).getD i []))

private theorem cert_of_fin_tab (k a : ℕ) (D : ℤ) (Vtab : ℕ → List (List ℤ)) (L : List (List ℤ))
    (hk : k ≤ 12) (ha : a ≤ 29) (hD : 0 < D)
    (hV : ∀ d : ℕ, d ≤ a + k → checkVMat k d (Vtab d) = true)
    (hOk : checkFinTab k a D Vtab L = true) :
    ∃ D' : ℤ, ∃ L' : Fin (k + 1) → Fin (k + 1) → ℤ,
      0 < D' ∧ (∀ c b, L' c b = -L' b c) ∧
      (∀ c i, 0 ≤ D' * ((if c = 0 then 1 else 0) - (if c = Fin.last k ∧ i = Fin.last k then 1 else 0)) +
        ∑ b, L' c b * (∑ r : Fin (k + 1), if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((a - c.val + i.val).choose r.val : ℤ) * ((k - i.val).choose (b.val - r.val) : ℤ)
          else 0)) := by
  unfold checkFinTab isSkewTab at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hOk
  refine ⟨D, fun c b => (L.getD c.val []).getD b.val 0, hD, ?_, ?_⟩
  · intro c b; exact (hOk.1.2 c.val c.isLt).2 b.val b.isLt
  · intro c i
    have hnn := of_decide_eq_true ((hOk.2 c.val c.isLt) i.val i.isLt)
    have hlenL : (L.getD c.val []).length = k + 1 := (hOk.1.2 c.val c.isLt).1
    have hdle : a - c.val + i.val ≤ a + k := by have := i.isLt; omega
    have hVm := hV (a - c.val + i.val) hdle
    unfold checkVMat at hVm
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hVm
    have hVi := hVm i.val i.isLt
    rw [dotZ_eq _ _ (k + 1) hlenL hVi.1] at hnn
    have heq0 : (c.val = 0) ↔ c = 0 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have heqc : (c.val = k) ↔ c = Fin.last k := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have heqi : (i.val = k) ↔ i = Fin.last k := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [heq0, heqc, heqi] at hnn
    convert hnn using 2; apply Finset.sum_congr rfl; intro b _
    have hVb := hVi.2 b.val b.isLt
    rw [hVb, Vspec_eq k (a - c.val + i.val) hk (by omega) i b]

-- ===== Infinite polynomial certificates (k = 10, 11, 12) =====

private def dInf10 : P := [170241002149680000000000000,152830316032468200000000000,64178125606999215000000000,16733600872973255250000000,3032049929555902500000000,404825648709409987500000,41197972315451710500000,3259714172531840100000,202655673626743260000,9932257326915000000,382466188981800000,11449715218200000,261224331480000,4390753500000,51275700000,371700000,1260000]
private def LInf10U : ℕ → ℕ → P
  | 0, 1 => [-9487818363232556877600000,-8943528243312515599524000,-3923747850757497403933800,-1065378865176591826719780,-200609350118687967741510,-27798088096809533932775,-2933540848045842684525,-240558761015640280515,-15493277381528843235,-786354751823234505,-31347087292665345,-971120100015685,-22918921102755,-398323607220,-4807568430,-36000720,-126000]
  | 0, 2 => [-683767674796162622400000,-566277855196682513016000,-222474733239525642658800,-54737891642193237411360,-9390671486832125136220,-1185644342833527491040,-113515639323105873180,-8377532074805644680,-479991833506905780,-21338019496043320,-729788128797420,-18856087400080,-356281730800,-4647656440,-37429000,-140280]
  | 0, 3 => [-211071763526256738000000,-186312750738313218210000,-76143532041998624321100,-19141412211721760286690,-3314576098364372037270,-419204361529248222090,-40026329877263321655,-2938721383259720235,-167266274135257140,-7379103213435660,-250178184126090,-6399200973240,-119498156190,-1537532850,-12185355,-44835]
  | 0, 4 => [-35429185103215356000000,-29921581673088274620000,-11562117029509253992200,-2720193918619302271080,-436238014674864220470,-50504894271457056960,-4355791256617297650,-284391907628019600,-14128356159108780,-531543017630400,-14909837417820,-302406464520,-4193193150,-35588640,-139530]
  | 0, 5 => [-27634173690619800000000,-22837527439509020400000,-8700907200502232871000,-2025971580323834294400,-322141372833881438550,-37007436735174504450,-3168008563735733500,-205325364341161200,-10126069223355100,-378212477499300,-10533192429600,-212140634400,-2921340350,-24626250,-95900]
  | 0, 6 => [-15811070558586336000000,-11284737163536108240000,-3720966956006982282000,-750323451804096945600,-103197685153524404580,-10219073615005471740,-749236024329566280,-41162107364269560,-1693872614775600,-51552874064880,-1127816214120,-16797509640,-152738220,-640980]
  | 0, 7 => [-8118679251542680800000,-6332498916177287052000,-2250089262753248377800,-482716907641805180400,-69814683788072099670,-7193097403224840210,-543477157655240700,-30503312503088820,-1272267945309960,-38957288491800,-851267454300,-12567100380,-112259970,-457590]
  | 0, 8 => [-9101724207438038400000,-6175335262146239376000,-1918563064286002545600,-360308856108218390280,-45493368782332086480,-4063938474342458730,-263128984953281930,-12432649732686090,-425164374354090,-10255310222670,-165465336270,-1601218230,-7013230]
  | 0, 9 => [-14072352920926524000000,-9687495559240611180000,-2971915089491515591800,-540067893766125313320,-64971620717968321050,-5464242109656505000,-330006284866455750,-14440672343539860,-454949381596950,-10075025697600,-149054647650,-1325034620,-5367600]
  | 0, 10 => [-15853440632661072000000,-11951244117089862480000,-3918806802604745604000,-743539491962284852800,-91276882799534145000,-7650276046061758200,-448467031483367400,-18444593886579000,-522876512907000,-9750326581800,-107828040600,-536596200]
  | 1, 2 => [52439889504157394400000,42238944785425198716000,16461611748081564564600,4082607745271039639880,713581257515235029730,92331321289269530456,9081520842488758314,688806203508167076,40534289372640670,1848960506413544,64824542444986,1715650009484,33187267120,443066680,3651060,14000]
  | 1, 3 => [1043615433602498400000,1367958978047087856000,637036222527428793300,161311643279949540060,26281475856344808585,3015202650696915723,257578252412257224,16967734655044890,877031483434596,35551583743392,1108872888246,25596764730,409455459,4028325,18270]
  | 1, 4 => [1423534494746372400000,1479242421993761046000,651622236195319879500,168822611463987632340,29259751159994281605,3616936436318240250,330039007609888629,22622162999484720,1171535526345810,45640919319660,1317289234806,27325487340,385328745,3308730,13065]
  | 1, 5 => [212445315334476000000,159234065107415100000,59129430793467881400,14001142332931405560,2296587967332134670,270692425642200600,23365689880873580,1489649317785660,70076794887480,2403185066220,58427473020,953699580,9357850,41580]
  | 1, 6 => [672583049715427200000,514629415402075368000,182304156672912976200,39496077747112537800,5827832740029704130,617463950618117232,48254141632811796,2812325662621812,122104488111624,3898514880468,88996124484,1377815508,13011606,56940]
  | 1, 7 => [343828982464002000000,237413438925052230000,76279858533278271000,15001406423522379900,2001779329313288610,190254029191995951,13178832233781969,670115773549251,24856813341945,658060903629,11864571291,131707989,685665]
  | 1, 8 => [407026990207908000000,330274783779406020000,118698569489545983000,25110170115861228300,3495567512946527850,338270324390368777,23376479724380307,1163751524301165,41447237736555,1029664590843,16904651793,163846115,701295]
  | 1, 9 => [-256246947073000800000,-62123261089255452000,5889003089960878200,4259258921773441800,765881071697644050,76335475465077220,4829843498143230,201661034897040,5521781595150,94225677780,879985770,3142160]
  | 1, 10 => [934207206081105600000,659015197016844024000,226480176503837046000,46600417020497150160,6215962278832282620,561790616017304520,35191909410422940,1534225215874680,45800271698580,894877575480,10335743460,53658360]
  | 2, 3 => [-757850432592733200000,-774329923113662358000,-336682649223029671200,-85078087569523668000,-14235602541581585240,-1691644659847572710,-148722499102435720,-9900878584448294,-504244440588740,-19618206544710,-574952476120,-12310740106,-181870220,-1656340,-7000]
  | 2, 4 => [55702232403508800000,23165198033292072000,4577843228077018800,423027318861750000,-30507365636797020,-16176026731622460,-2577716580746064,-244273744733120,-15358728146440,-659159919160,-19161319936,-361736080,-4008700,-19820]
  | 2, 5 => [-186617357756157600000,-135485984664570564000,-46675881890006513400,-10035661630225782720,-1488874615456977390,-159590365625108190,-12636697677654480,-745687525561120,-32741596918060,-1056231360940,-24337399720,-379124560,-3570550,-15270]
  | 2, 6 => [-70205794346059200000,-43527327366319848000,-12541620194702179200,-2218536197742631200,-269101810904675520,-23696692573739808,-1557809347815072,-76764177398688,-2778947916000,-70397276832,-1138077408,-9728832,-25440]
  | 2, 7 => [-102916365421086000000,-69575187414873690000,-21810028691237625000,-4166727178838484600,-537235531260077070,-49019214194641908,-3236003587326116,-155580304591828,-5415423537040,-133928628172,-2266696564,-24187492,-127010]
  | 2, 8 => [-53981136586036800000,-33031315666437192000,-9403330668724918800,-1643659641670917600,-196228667020128660,-16791613266549504,-1047113557669564,-47400604168840,-1527849041740,-33668442736,-461873236,-3007720]
  | 2, 9 => [-94221914550472800000,-59937625561974732000,-17396264784864907800,-3012196681125999000,-341484652297492530,-26293539777609020,-1389482148179230,-49978428985000,-1183553413870,-16919972380,-113715370,-43400]
  | 2, 10 => [-109982617830691200000,-19479754260924048000,3386326330676016000,1528837299446378880,238047923916188960,21424871578690720,1233697101374080,46381595686720,1111790139040,15619720480,99283520]
  | 3, 4 => [86393321245710000000,66950745828651270000,23258906571401970300,4877456450888216970,696915051582312990,72230540018246112,5612306477450982,331365955353840,14838392989230,495782057808,11958690318,196379070,1962180,9000]
  | 3, 5 => [8428905742838400000,3602836034082576000,695243228243853600,107351752509517680,17685968329495410,2469699503801760,240877418384400,15822156490800,702630881460,21108042240,421449600,5229120,31530]
  | 3, 6 => [24399763510129200000,16857067876294698000,5405553155865706200,1049825645550652500,137085454103769900,12721832166937680,865319872042896,43675396612440,1624520273496,43111063680,760093944,7708020,31644]
  | 3, 7 => [6279664291714800000,3822322945689162000,1204659544582072800,246176105454058500,34122612739683240,3240867667913496,210986233929576,9240006478176,255803864760,3755354904,11156184,-259236]
  | 3, 8 => [23338442792322000000,15090295288370130000,4320012001372357500,723782135337210450,79596796793901390,6096903920269206,333307025119446,12973308425850,353697645210,6658355154,84195654,578940]
  | 3, 9 => [-1731689373279600000,3010125348414126000,1777528825822697400,431153568101844900,59542838471251080,5137702709209980,287005933514160,10517065417500,251230700520,3695296020,26211240]
  | 3, 10 => [129055414716673200000,76033410561471258000,19340450113524838200,2785074908140110600,250102962461996910,14581554996507660,557598842626770,13712790798000,200748972690,1354208940,630]
  | 4, 5 => [-13845281902135200000,-9472968149361228000,-2965406072552038800,-570993192990042240,-75719931062890080,-7255779867413280,-510570115875360,-26329033514400,-980252855520,-25621849920,-448130640,-4774560,-24000]
  | 4, 6 => [-1497706378070400000,-974093997395376000,-330880910978282400,-66228259184755200,-8184118053542400,-645600891242880,-33018106387776,-1124951017920,-29723303040,-810919680,-19211424,-214080]
  | 4, 7 => [-4262353111123200000,-2528377093325808000,-738789225187885200,-138984425848116000,-18070635208910400,-1660053586086720,-109232797791024,-5148499749120,-167862504960,-3452260320,-36850176,-118080]
  | 4, 8 => [-5781015961862400000,-3901726083034656000,-1122157397706206400,-179405171767260000,-18080117252903520,-1246449002242848,-60613851257568,-1967375692320,-35353867680,-168731232,2494368]
  | 4, 9 => [3363754617828000000,482912238383820000,-151461188028522000,-67319709747804000,-11624078515899600,-1091313857526720,-59178725853840,-1878840376800,-35821969200,-457075680,-3800160]
  | 4, 10 => [-45829621246089600000,-26830220193240624000,-6836332612828701600,-980551728411796800,-86195436632127360,-4803462766568160,-171750172500000,-3927598992000,-55066011840,-379945440]
  | 5, 6 => [3736833293548800000,2393077644621072000,722370023974594800,132529346932087200,16180838828408400,1366329587618400,80589622993200,3291082653600,91252825200,1677300000,19610400,120000]
  | 5, 7 => [738308387872800000,450795670723332000,126333471893221800,21859514908565400,2358170923231800,147803669508600,4963142869800,102314867400,3939210600,165256200,2490000]
  | 5, 8 => [4636707806152800000,2826935020520532000,753155330558086800,110448501826604400,9998508980890800,626350928295600,30301431174000,1132304730000,27886506000,345342000,1128000]
  | 5, 9 => [172288689465600000,586375565008464000,159857898971763600,28616021588692800,4345440759068400,430325441210400,23791998207600,669373728000,7670077200,7015200]
  | 5, 10 => [47342200695768000000,20765216071060920000,4244272316186058000,518679579816324000,39987270177822000,1931043179352000,56599569990000,970543236000,9856530000,62184000]
  | 6, 7 => [-723023234694000000,-599736599550810000,-207005353481952000,-41197777169047200,-5114184842491200,-401206216586400,-19807143264000,-610526181600,-11816553600,-148510800,-1080000]
  | 6, 8 => [-3088542663864000000,-1812250504411560000,-469543292010540000,-63722457865670400,-4688422059232800,-180980558150400,-3322154628000,-41319273600,-1546927200,-30024000]
  | 6, 9 => [-1142381756167200000,-1024513499385468000,-182214043441621200,-12786678707122800,-883746191653200,-113480255588400,-8912196399600,-326632424400,-5017935600,-19537200]
  | 6, 10 => [-49555021497854400000,-18434909737671336000,-3164744221013966400,-333304216182547200,-23012434509696000,-1010855312193600,-25857960091200,-322890192000,-1188950400]
  | 7, 8 => [1990504379404800000,1199695383597312000,344756807667064800,54369665350408800,4948230259098000,267131284610400,8673021756000,173656627200,2278206000,17640000]
  | 7, 9 => [722689559146800000,1380385913050242000,331578550179424800,30873029723802000,1293970370968800,28441268175600,1020580898400,45939322800,736999200]
  | 7, 10 => [52503833679670800000,17749495601595702000,2637933660767764800,233802592877876400,13824541204588800,546416928766800,13176066052800,158901296400,554601600]
  | 8, 9 => [3036110770425600000,-162801103542336000,-230275652661734400,-37371763353254400,-2871848577830400,-128192126630400,-3634906867200,-64943424000,-564480000]
  | 8, 10 => [-62314235845747200000,-21053849887219968000,-3014047744677043200,-241274756486937600,-11935934081971200,-372401895398400,-6824788992000,-55996416000]
  | 9, 10 => [57591572380473600000,20273313491673984000,3019221864504921600,248263282324108800,12273446174169600,367734035289600,6214653849600,45722880000]
  | _, _ => []
private def LInf10 (c b : ℕ) : P := if c < b then LInf10U c b else if b < c then negP (LInf10U b c) else []
private theorem hdInf10 : goodP dInf10 = true := rfl
private theorem hpInf10 : 0 < dInf10.headD 0 := by simp [dInf10]
private theorem rInf10_0_a : ([0,1,2,3].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 0 i)) = true := rfl
private theorem rInf10_0_b : ([4,5,6,7].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 0 i)) = true := rfl
private theorem rInf10_0_c : ([8,9,10].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 0 i)) = true := rfl
private theorem rInf10_1_a : ([0,1,2,3].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 1 i)) = true := rfl
private theorem rInf10_1_b : ([4,5,6,7].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 1 i)) = true := rfl
private theorem rInf10_1_c : ([8,9,10].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 1 i)) = true := rfl
private theorem rInf10_2_a : ([0,1,2,3].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 2 i)) = true := rfl
private theorem rInf10_2_b : ([4,5,6,7].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 2 i)) = true := rfl
private theorem rInf10_2_c : ([8,9,10].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 2 i)) = true := rfl
private theorem rInf10_3_a : ([0,1,2,3].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 3 i)) = true := rfl
private theorem rInf10_3_b : ([4,5,6,7].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 3 i)) = true := rfl
private theorem rInf10_3_c : ([8,9,10].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 3 i)) = true := rfl
private theorem rInf10_4_a : ([0,1,2,3].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 4 i)) = true := rfl
private theorem rInf10_4_b : ([4,5,6,7].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 4 i)) = true := rfl
private theorem rInf10_4_c : ([8,9,10].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 4 i)) = true := rfl
private theorem rInf10_5_a : ([0,1,2,3].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 5 i)) = true := rfl
private theorem rInf10_5_b : ([4,5,6,7].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 5 i)) = true := rfl
private theorem rInf10_5_c : ([8,9,10].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 5 i)) = true := rfl
private theorem rInf10_6_a : ([0,1,2,3].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 6 i)) = true := rfl
private theorem rInf10_6_b : ([4,5,6,7].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 6 i)) = true := rfl
private theorem rInf10_6_c : ([8,9,10].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 6 i)) = true := rfl
private theorem rInf10_7_a : ([0,1,2,3].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 7 i)) = true := rfl
private theorem rInf10_7_b : ([4,5,6,7].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 7 i)) = true := rfl
private theorem rInf10_7_c : ([8,9,10].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 7 i)) = true := rfl
private theorem rInf10_8_a : ([0,1,2,3].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 8 i)) = true := rfl
private theorem rInf10_8_b : ([4,5,6,7].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 8 i)) = true := rfl
private theorem rInf10_8_c : ([8,9,10].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 8 i)) = true := rfl
private theorem rInf10_9_a : ([0,1,2,3].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 9 i)) = true := rfl
private theorem rInf10_9_b : ([4,5,6,7].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 9 i)) = true := rfl
private theorem rInf10_9_c : ([8,9,10].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 9 i)) = true := rfl
private theorem rInf10_10_a : ([0,1,2,3].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 10 i)) = true := rfl
private theorem rInf10_10_b : ([4,5,6,7].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 10 i)) = true := rfl
private theorem rInf10_10_c : ([8,9,10].all fun i => goodP (RpolyP 10 15 dInf10 LInf10 10 i)) = true := rfl
private theorem certInf10 (a : ℕ) (ha : 15 ≤ a) :
    ∃ D : ℤ, ∃ L : Fin 11 → Fin 11 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 10 ∧ i = Fin.last 10 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 11, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((a - c.val + i.val).choose r.val : ℤ) * ((10 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) := by
  apply cert_of_poly_L 10 15 dInf10 LInf10U (by omega) (by omega) hdInf10 hpInf10 ?_ a ha
  intro c i hc hi; interval_cases c
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf10_0_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf10_0_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf10_0_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf10_1_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf10_1_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf10_1_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf10_2_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf10_2_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf10_2_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf10_3_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf10_3_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf10_3_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf10_4_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf10_4_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf10_4_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf10_5_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf10_5_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf10_5_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf10_6_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf10_6_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf10_6_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf10_7_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf10_7_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf10_7_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf10_8_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf10_8_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf10_8_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf10_9_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf10_9_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf10_9_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf10_10_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf10_10_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf10_10_c) i (by interval_cases i <;> simp)

private def dInf11 : P := [1499030124371619840000000000000,1093550777796898713600000000000,374870613417171379200000000000,80199356981145405696000000000,11992777848794014272000000000,1330239441087403862400000000,113330522446387491168000000,7574843964162420792000000,402120078291935776080000,17051503083296746680000,577549909273005900000,15536634436011150000,327876009878340000,5314166709390000,63881918100000,536693850000,2813580000,6930000]
private def LInf11U : ℕ → ℕ → P
  | 0, 1 => [-83533517045589745188855360000,-63097969597230902741267040000,-22358766131773787937489573600,-4938143432529958367247192400,-761563859427298689744479840,-87051251623702711892232520,-7638120507396745672304570,-525524677179000110872125,-28706063903345693777520,-1252041308178474134135,-43604904496888345660,-1205730667329415925,-26146304033617840,-435314077735845,-5373666412170,-46344859050,-249328800,-630000]
  | 0, 2 => [-3604946190187793193352512000,-2568816729492338363166432000,-858891953892785042084893920,-178644541793969303237941840,-25845681751254520611461960,-2755831045214291858228540,-223895910137328006598360,-14133253323718382914620,-700397142418423601130,-27338113878666211460,-837695706806384080,-19941439406728540,-361593577586090,-4829065173600,-44805031740,-258094200,-695520]
  | 0, 3 => [-1439796699086301141421248000,-997806800215091042428550400,-324132813475088958980960160,-65500362768623527952173040,-9214506738363279878158520,-956765478357000785992060,-75838942363858337601760,-4680556758591109141210,-227262721449337806770,-8708150877596807500,-262376946127862260,-6148974299411570,-109845564399770,-1445484738740,-13209694120,-74875080,-198240]
  | 0, 4 => [-242286464849527073422944000,-155436908862350379216067200,-46438986301121298782089680,-8574230348000365110228920,-1094377478953660473028220,-102289383842080781257730,-7232313485129660051980,-393820177297961575300,-16647330818103554410,-546127463739064510,-13786591469586445,-262925034237565,-3665732878820,-35261723210,-209189645,-576765]
  | 0, 5 => [-99405040129279164473760000,-66848107074594419642328000,-20844266062910841531595200,-3999933888736441909762800,-528494313553513690762800,-50944088889687725909040,-3702158534950789931040,-206580833964025984200,-8925597777443297700,-298648702133006220,-7676306782895520,-148863034386600,-2108527408500,-20595163740,-124053240,-347400]
  | 0, 6 => [-20263799604256594837920000,-12972435015836582328024000,-3828180828460630951512000,-690661541321283175350000,-85146825573898592529200,-7590711937811600560800,-504772051488579471000,-25441770092829155500,-976872898195891350,-28439587724305500,-618052364777650,-9723778852500,-104707863450,-690847700,-2107350]
  | 0, 7 => [-12864581178828349326048000,-8749836761245242932001600,-2685527193732337915128000,-496090899133743363442000,-61869628893990129817680,-5525827877362006460160,-365197930995065030120,-18168682805319940380,-684470508563577540,-19446927541928480,-410422769568240,-6241937024220,-64685917780,-408903960,-1189440]
  | 0, 8 => [-21581315638388320393152000,-11056248349566543317174400,-2611250052929604882201600,-376417000580367327170880,-36944300939097970378440,-2606413645803896522340,-135940896764599597710,-5304922866493971105,-154807230525784020,-3334083499119615,-51460413128190,-538287630015,-3413207640,-9877245]
  | 0, 9 => [-20150108479996551818496000,-10676177046242027323315200,-2635215031290030826060800,-400372678024726693122880,-41686147479526724475200,-3134877991282049543360,-174887617290142632400,-7318271379160604940,-229461192664413600,-5320276611582680,-88621321214800,-1004070391180,-6935801600,-22070160]
  | 0, 10 => [-13345464568970206874880000,-6021573003678736473984000,-1245669814357340718729600,-156098560000739515952800,-13184943552077242596560,-789996518043416208000,-34391996416803918900,-1094929912685837550,-25275803570874780,-412292988684500,-4510102019500,-29738565150,-89700660]
  | 0, 11 => [-20118757320963154022400000,-13645549962216000702720000,-3958909639268694907104000,-662081036616368671579200,-71952932801712836966400,-5397458485407688854000,-288240299773143102000,-11088885160646370000,-306000561072729600,-5921952743322000,-76444684470000,-591927058800,-2081772000]
  | 1, 2 => [232763966605061867743488000,167564879252409647702476800,57036435951765702931223040,12137193429299471381178560,1801399413935345767525120,197248804236593203665720,16454694552183147616080,1065611731652821965630,54110912860276464240,2161277547242393560,67681205336297660,1644684172850430,30414939456240,413969602620,3912682620,22954680,63000]
  | 1, 3 => [20504022396439246801920000,13063354595035389433728000,3860121462817775245305600,700789437749164132221760,87447264829336648733040,7963574092820713382000,549122687295530407780,29367693833700286920,1236615897573873040,41270008652990280,1088110065857460,22305586700440,343754224520,3745503720,25662560,82880]
  | 1, 4 => [9266656796000771610240000,6682388187453424120584000,2199866627013989348605200,441995690933059403781800,60887841553499393148620,6105626469856492764770,460814497522060278940,26657934564474151540,1191411396489306850,41118655188463330,1086400403349595,21569146334515,311327544080,3082357250,18704315,52395]
  | 1, 5 => [-371751327299101962240000,-118099463290651551744000,-2217445136974403635200,5105543823543538483200,1268764299991728816000,167134039600882259040,14543008140071691840,899080858237235400,40682916484209000,1358171063699520,33170276167920,577217279400,6784545000,48307440,157440]
  | 1, 6 => [1311353405822442528000000,874523785703059310400000,268015287827889873360000,50071900573607790160000,6374561079905178036000,585265823204324667600,39980267438083101800,2065050715709673300,81071525581973550,2408053601039300,53282759632650,851827604700,9302824450,62135100,191550]
  | 1, 7 => [886571907114605709312000,524033570146332042086400,143774377949202303859200,24190873827266310236800,2778822493699994830560,229667549792335141200,14026693152582922040,640071773948018820,21801920742171660,547158901066400,9833211723360,119874160980,889280380,3036600]
  | 1, 8 => [864181481173052898240000,489679120091530312848000,127308896958415915872000,20104596265016695214400,2150909510560422007320,164541564245020092060,9253379330723036490,387025075868018835,12026572030399860,273832761867285,4430712399210,48066619965,311315520,897855]
  | 1, 9 => [706463256412960865280000,336513996520264801152000,74875490510679420192000,10269916864970118391360,963764359108172744720,64908684481399984400,3201864057298822300,115998625619350080,3047979400809960,56334854742800,690231586300,4978660960,15678320]
  | 1, 10 => [-97526327636855335680000,1233017338892560704000,10738189560370571712000,2754927236647243688800,355680333752529912560,28669160130892167600,1558006325310584100,58871145768585150,1554930600181980,28249394828900,338237407900,2431769550,8153460]
  | 1, 11 => [2005916559868933286400000,773156310730903181376000,143296933317851931811200,16842055969790685345600,1379159716015105869600,81302491695775568400,3467643784248117600,105787350446904000,2245808135138400,31485158283600,262267639200,986378400]
  | 2, 3 => [-4242615963413707289088000,-3094191142445027106028800,-1029222749679524922277440,-207623647500216197446560,-28488452798193357686800,-2825513792685105741696,-209977174475938380616,-11946427461771407114,-526321086902895264,-18008119277282204,-475780176322424,-9551149734426,-141227678816,-1453412800,-9312240,-28000]
  | 2, 4 => [-218301048314607791232000,-142043484023336655259200,-39032899858612058538960,-6327577686278866138760,-709712458594314431900,-61037213115788053370,-4274344337772982060,-247016083199981836,-11528849287849066,-419719294109260,-11488072458100,-226631666644,-3030768734,-24550610,-90860]
  | 2, 5 => [-393568397553202760448000,-247173220150416096652800,-72605521724022897747840,-13184589229723175448960,-1648990321813613546400,-149945049176176065120,-10207553738721020640,-527882102021691600,-20819211967892460,-622518169817160,-13876847616660,-223368954240,-2451544740,-16405320,-50460]
  | 2, 6 => [-40500761425928004096000,-23136404747724622771200,-6325385144049038649600,-1085055337454329644800,-128740147798732350400,-11042661116138877600,-699830216602015360,-33073125447637160,-1164416470357680,-30168226501180,-559216238240,-7020531840,-53401520,-185020]
  | 2, 7 => [-88552367448749318016000,-49342026274442563795200,-12996950088706752441600,-2139255954727927316800,-244447765033014648000,-20362760849348913600,-1264534179946590368,-58945251905993376,-2053381058785128,-52642209587960,-964273530192,-11961222144,-90365992,-316200]
  | 2, 8 => [-58979654297442962496000,-32123750343289838179200,-8067364247087971459200,-1234475101535830178400,-128095235786791767360,-9485733517855404024,-513677739743416272,-20501276045001498,-599438728035630,-12562632249876,-180030544548,-1594800762,-6654750]
  | 2, 9 => [-76447717603964953344000,-44728678524640046284800,-11742881478879950784000,-1835537195837772889600,-190605294955011294080,-13865359726131745520,-724640644181644960,-27398469237459540,-742562649537240,-14018166370280,-173647643440,-1246600660,-3774680]
  | 2, 10 => [-121569366621682215936000,-60062652690590856499200,-13460802026011423372800,-1799350011217657575040,-158858180326978163360,-9694788962367668040,-415946541656631720,-12494231037672510,-255765302625840,-3352901494460,-24588371080,-70655550]
  | 2, 11 => [-180721288056932582400000,-80082050130672895872000,-18602869123026401472000,-2766927846355622953920,-276115407086223089280,-18882854468495393040,-894693897366746400,-29330471993709600,-653123620336320,-9442041129360,-80238160800,-306794880]
  | 3, 4 => [321611833292211665280000,198310169186392380264000,55722238942324950786000,9524504988213627969480,1113412484971279859100,94663605502051318026,6061690613367974508,297897150362997612,11314474038132510,330935417623944,7341949127772,119800039548,1358201250,9564030,31500]
  | 3, 5 => [23134717400812480512000,10162222804017842688000,2084215597872337336320,271231853927158337280,25978422479494963200,2013665578530946560,131511546090888720,7108477611457920,303028543206300,9679095579060,220129573560,3339454200,30169500,122580]
  | 3, 6 => [38221472557044927360000,22095248933838962592000,5975747909871206016000,997625528771021832000,114072142386229920000,9381363373706635200,568508004534034080,25641506445577680,860020128011640,21188901701340,372987031920,4444202520,32096760,105660]
  | 3, 7 => [18348004075272947712000,9225001534045786214400,2134975275260369356800,301136155625969203200,28906994088530169600,1997606464024288800,102213749602967712,3899517474826488,109421409108936,2174890786800,28448416848,211477752,617544]
  | 3, 8 => [26554383624402446400000,13480415705760205680000,3142324067467172112000,444237011802677340000,42379361328602270880,2869800879669158952,141254110904013576,5090725858984614,133628463077130,2510119599948,32586896484,271032966,1138410]
  | 3, 9 => [22522312373940771840000,10903680273187983744000,2394937012533223315200,315891934752391502400,27894050892525141360,1739033919524607600,78513468444415620,2583210245905080,61238360621640,1008629496000,10530262980,53205720]
  | 3, 10 => [12600880649619913728000,8083645825639397529600,2105938796067249830400,308222896437584016000,28721165387106269280,1804723289040995400,78318836171351160,2347773876848190,47328807504720,595400019900,3852954840,6197310]
  | 3, 11 => [80251944393425817600000,22628407362373725696000,2714937261930746496000,182939944568916245760,7918139695230757440,259560756394390080,7913861595385200,216083068871040,3856975688160,28938611520,-27392400]
  | 4, 5 => [-26669935457419240224000,-14766911175420430488000,-3791769481075083143040,-597099748887088562160,-64386323981046036000,-5032214835526789920,-294116214492180000,-13046756022375480,-439757566190640,-11119006496880,-204582220560,-2586074760,-20064960,-72000]
  | 4, 6 => [-1705604510446915680000,-680777394834648456000,-130485945085530480000,-18738380862508722000,-2328370026178212000,-229312242454077600,-16337361213891600,-814909024208640,-28140180195840,-661908091200,-10221169200,-95145360,-416160]
  | 4, 7 => [-4873222227556503072000,-2735156671453349150400,-711150183679262145600,-111866040862483786800,-11798451381975776400,-879924842589198000,-47735705947809840,-1903114583522256,-55377281538336,-1143636177840,-15758667840,-127207584,-432864]
  | 4, 8 => [-2523115414282206240000,-1385914313262226104000,-348745498622197243200,-52521603654257089200,-5224389259098710160,-357713969901186384,-17067767996834352,-561125134088568,-12158076574080,-155030675616,-824367168,1190808]
  | 4, 9 => [-6394223135409419520000,-3257618855449607424000,-734345654424796608000,-96746938032399744000,-8298673950064310400,-488574504504470400,-20206614315252960,-588677206577760,-11979236460000,-169576634400,-1658005440,-9258240]
  | 4, 10 => [-1242684785606858496000,-1598504666736941107200,-494335826637717388800,-76010380506745843200,-7059367278785881920,-427826564772962880,-17481726689476560,-487384985992800,-9203152108080,-110685714720,-656221440]
  | 4, 11 => [-64599131701756108800000,-23683047114411659520000,-3852472027266350208000,-367356037364000697600,-22789928295362148480,-965848750681610880,-28594392343675200,-589111124918400,-7975244430720,-58982353920,-126302400]
  | 5, 6 => [3917893277717758080000,2076054208910666496000,499201225509991272000,73129405744196640000,7332787016640565200,531191317652204400,28419635625492000,1125410953062000,32549003488800,667479651600,9201354000,76962000,300000]
  | 5, 7 => [590066060137085952000,232762125024777830400,48376019969556902400,6703890815852217600,641888301819763200,42784106425046400,1994566478092800,65437940452800,1551798501600,28216356000,387962400,2887200]
  | 5, 8 => [960152374089834912000,511937478718766078400,127912429444490049600,19482610485095967600,1981432485018478800,139856478895414800,6984525843392400,247889681605800,6113183709600,97323386400,840470400,2431800]
  | 5, 9 => [1630415362714177536000,833001114193617715200,188473916410121932800,24497587337620300800,2033699205103497600,114140847969504000,4399936141543200,111595319611200,1608869596800,7762123200,-47796000]
  | 5, 10 => [-1029328943428719360000,33005173785090048000,82439990685314112000,16832460115834944000,1728729042906964800,105689886227097600,3976747743390000,91890713208000,1342266661200,14374982400,106896000]
  | 5, 11 => [24011960953039718400000,9368641829369134080000,1580555864585001600000,151877249114912928000,9133316044513920000,356394550851288000,9168438675672000,157784669208000,1801390824000,11036592000]
  | 6, 7 => [-1170388116546699456000,-559227586898554243200,-125012834059361961600,-17124323082527440800,-1585055202464498400,-103397843865823200,-4809271859114400,-157870709859600,-3558645273600,-52759882800,-478785600,-2160000]
  | 6, 8 => [-162727554950845920000,-86471622438691464000,-21216533573244600000,-3143300087480706000,-293203120718214000,-16877358487443600,-584285026446000,-12471845886000,-216135734400,-4109007600,-45208800]
  | 6, 9 => [-1434507055999799040000,-639904837995583488000,-128576414283309504000,-14812694714899584000,-1083387350087424000,-54756389716617600,-2064390856790400,-58569055106400,-1113526548000,-11057133600,-30607200]
  | 6, 10 => [87139677768675840000,-121100578324480512000,-41235806542808448000,-6486148317893760000,-649212887660572800,-41697892366761600,-1598402613312000,-32348156130000,-248295499200,426675600]
  | 6, 11 => [-13564729341257472000000,-4938524759813126400000,-797003129790835200000,-74305778686715520000,-4307933885141808000,-156171239747928000,-3442185357768000,-44859052584000,-377093448000,-2365632000]
  | 7, 8 => [273140507859329376000,150221510170413595200,37290937504630219200,5559727889329664400,535302174985326000,33557551387088400,1354124511507600,34458640146000,540034840800,5124243600,26460000]
  | 7, 9 => [843360690005213184000,383559270423075532800,77859061647155712000,8503619509679616000,519866762636390400,17389880340134400,290648161036800,2461817232000,43961702400,771926400]
  | 7, 10 => [494984212403821056000,309777501171179059200,52172540096126284800,4255314143296204800,254471261336006400,15081949515528000,703945966348800,18821826550800,227096654400,684255600]
  | 7, 11 => [13679645208271257600000,4058265438300165120000,547382065126901760000,44676321655908096000,2377559254600454400,80512917807772800,1572526898006400,14063092041600,20664201600]
  | 8, 9 => [-487305553680933120000,-238445212203959040000,-56455613793954547200,-7362551983601203200,-555877227195763200,-24948891313113600,-668185164864000,-10613533593600,-101775744000,-564480000]
  | 8, 10 => [-191126979350915328000,-361259042147752089600,-73182338450880422400,-5813631769047782400,-209176615132531200,-3109833786124800,-28736485747200,-1343055974400,-24825830400]
  | 8, 11 => [-17636118172894771200000,-4625511832739024640000,-527422299807352320000,-35484858763845120000,-1599312057622272000,-49451106497587200,-964679475916800,-9600788736000,-26688614400]
  | 9, 10 => [-931359504723105024000,121540783778820403200,65323141935365260800,7885690032666700800,461342488885286400,15177974751475200,298304756467200,3595647283200,22861440000]
  | 9, 11 => [21995206054514380800000,5629273821217589760000,601772553163514880000,35282431438894080000,1259071614114048000,28599417279820800,401468833382400,2725998105600]
  | 10, 11 => [-21502102576256870400000,-5741905597680026880000,-644032580761059840000,-39497711442577920000,-1442489788535040000,-31832589116160000,-401492609280000,-2286144000000]
  | _, _ => []
private def LInf11 (c b : ℕ) : P := if c < b then LInf11U c b else if b < c then negP (LInf11U b c) else []
private theorem hdInf11 : goodP dInf11 = true := rfl
private theorem hpInf11 : 0 < dInf11.headD 0 := by simp [dInf11]
private theorem rInf11_0_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 0 i)) = true := rfl
private theorem rInf11_0_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 0 i)) = true := rfl
private theorem rInf11_0_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 0 i)) = true := rfl
private theorem rInf11_1_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 1 i)) = true := rfl
private theorem rInf11_1_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 1 i)) = true := rfl
private theorem rInf11_1_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 1 i)) = true := rfl
private theorem rInf11_2_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 2 i)) = true := rfl
private theorem rInf11_2_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 2 i)) = true := rfl
private theorem rInf11_2_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 2 i)) = true := rfl
private theorem rInf11_3_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 3 i)) = true := rfl
private theorem rInf11_3_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 3 i)) = true := rfl
private theorem rInf11_3_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 3 i)) = true := rfl
private theorem rInf11_4_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 4 i)) = true := rfl
private theorem rInf11_4_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 4 i)) = true := rfl
private theorem rInf11_4_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 4 i)) = true := rfl
private theorem rInf11_5_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 5 i)) = true := rfl
private theorem rInf11_5_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 5 i)) = true := rfl
private theorem rInf11_5_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 5 i)) = true := rfl
private theorem rInf11_6_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 6 i)) = true := rfl
private theorem rInf11_6_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 6 i)) = true := rfl
private theorem rInf11_6_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 6 i)) = true := rfl
private theorem rInf11_7_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 7 i)) = true := rfl
private theorem rInf11_7_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 7 i)) = true := rfl
private theorem rInf11_7_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 7 i)) = true := rfl
private theorem rInf11_8_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 8 i)) = true := rfl
private theorem rInf11_8_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 8 i)) = true := rfl
private theorem rInf11_8_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 8 i)) = true := rfl
private theorem rInf11_9_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 9 i)) = true := rfl
private theorem rInf11_9_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 9 i)) = true := rfl
private theorem rInf11_9_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 9 i)) = true := rfl
private theorem rInf11_10_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 10 i)) = true := rfl
private theorem rInf11_10_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 10 i)) = true := rfl
private theorem rInf11_10_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 10 i)) = true := rfl
private theorem rInf11_11_a : ([0,1,2,3].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 11 i)) = true := rfl
private theorem rInf11_11_b : ([4,5,6,7].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 11 i)) = true := rfl
private theorem rInf11_11_c : ([8,9,10,11].all fun i => goodP (RpolyP 11 20 dInf11 LInf11 11 i)) = true := rfl
private theorem certInf11 (a : ℕ) (ha : 20 ≤ a) :
    ∃ D : ℤ, ∃ L : Fin 12 → Fin 12 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 11 ∧ i = Fin.last 11 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 12, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((a - c.val + i.val).choose r.val : ℤ) * ((11 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) := by
  apply cert_of_poly_L 11 20 dInf11 LInf11U (by omega) (by omega) hdInf11 hpInf11 ?_ a ha
  intro c i hc hi; interval_cases c
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_0_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_0_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_0_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_1_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_1_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_1_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_2_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_2_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_2_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_3_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_3_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_3_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_4_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_4_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_4_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_5_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_5_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_5_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_6_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_6_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_6_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_7_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_7_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_7_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_8_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_8_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_8_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_9_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_9_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_9_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_10_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_10_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_10_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf11_11_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf11_11_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf11_11_c) i (by interval_cases i <;> simp)

private def dInf12 : P := [963344016054225464795136000000000000,544375115417197123021670400000000000,145605684991531296689498880000000000,24502794863127818534611776000000000,2908406434851767621563545600000000,258716124247094904519803520000000,17885987367584107086298368000000,983409081263680346609241600000,43637782808418314386590720000,1576555182564209344328832000,46565315522365170218688000,1124399781524907263376000,22105017407142109440000,350717891527171476000,4425298402006944000,43394017836708000,318877352640000,1652696892000,5388768000,8316000]
private def LInf12U : ℕ → ℕ → P
  | 0, 1 => [-55558745505335905919910428774400000,-32086081668211526323479679741440000,-8769692168936168080628591964504000,-1507710619059971283628826848833600,-182785250418559717015926663596640,-16602245370858433300826296525920,-1171599652219122550427608859100,-65733336177963056325470237820,-2975507808230346788423904000,-109627189720279137457639110,-3301030503484414606845225,-81237636068096208704985,-1627247454238147120680,-26298369151139431920,-337916051720368275,-3373523977839345,-25232624462430,-133081710300,-441475650,-693000]
  | 0, 2 => [-1892405124817959840439092134400000,-1028683694392472223619662012480000,-263615441510584044511191988416000,-42337460027986930521594627292800,-4777038790332627616511690819520,-402244401715035327277523308800,-26200906003283422831820161200,-1350075359714848230346905360,-55793564866614069949020240,-1863166504365126421749000,-50396133203999411549400,-1101499827145750423080,-19309111369080011460,-267780840527769000,-2873103147383100,-23011203578760,-129544068780,-457405200,-762300]
  | 0, 3 => [-570443082775256359379121223680000,-309141783858388634374155784704000,-79008482024650723040045349624000,-12651235308298006177593774732480,-1422152389547275816037437375680,-119173627971894832967092883760,-7714826794703381516570632500,-394487957730428720030493000,-16152152051158107325276140,-533525893121348827049160,-14251052743239855639690,-307103302267902452610,-5299611072684307020,-72245099211367410,-760905942170490,-5974654238910,-32935544460,-113745870,-185220]
  | 0, 4 => [-46489629761801197123866900480000,-23733535693246223665572859392000,-5703752551069910462900794156800,-857028950519015998768477317120,-90172954272970720224902903040,-7049994845786855460614923200,-424083566697416561660331600,-20046082178687991410779920,-753741447644112165154080,-22669699668138590931600,-545297597088555364920,-10428899609298525360,-156613966427280600,-1807656591626640,-15482874262680,-92711236800,-346447080,-608160]
  | 0, 5 => [-15581510149795602684735772800000,-8242067444278922676548453520000,-2044933271617026477611214288000,-316107786479694318109709035200,-34101095795533204823661350400,-2724743184765291416941108200,-166991583319361813745615240,-8018953185464025486479280,-305477139324789601543680,-9285064885119189591300,-225200449576752697470,-4334021829542536665,-65378662879849290,-756895030226325,-6495049963290,-38933039355,-145572630,-255675]
  | 0, 6 => [-8582344197041369397341664000000,-4053909282944055291330449760000,-897374196651515773913801712000,-123559691407735108188203496000,-11843751044492696021973300000,-837992174472985671191462400,-45269979614919447605236800,-1904628525503043055151160,-63068170941162981342000,-1649058219209660647050,-33933338020678890600,-543723712374058830,-6650442966795300,-60025386032550,-377031693600,-1472480010,-2693700]
  | 0, 7 => [-3075721275789570018328099200000,-1488364873155335289689858160000,-336625024108763657545492824000,-47238178436348662538595468000,-4603644572652893296172322000,-330398893244952009585471600,-18064129774363583135839200,-767496274613456466808800,-25610217335779044431100,-673406982870406710300,-13906832111108232975,-223190658530812800,-2728909228818375,-24573144581100,-153685346325,-596435400,-1082025]
  | 0, 8 => [-785482288667132142805447680000,-352778009845887478793605248000,-73797193614453167295016934400,-9536498764378477352921260800,-851240478942979005862851840,-55586156846366358855043200,-2742811027561643345130720,-104124193493500151969280,-3065752139033279232600,-69999526864551498600,-1229157179127800820,-16298314955937180,-157946586030960,-1055931063600,-4353743460,-8344140]
  | 0, 9 => [-414554878299351135329141760000,-205285880176577806592321856000,-47050356219675611001815260800,-6620265486711692981457091200,-639675073683158827609020960,-44974952396843843971775520,-2378037854924925012444600,-96331780676372356413000,-3015641488931906371830,-72986133797346373560,-1355110810879815000,-18962150413240350,-193650986899710,-1363098614220,-5915454300,-11935350]
  | 0, 10 => [-509210526486308581517184000000,-205939485175013749284474240000,-38626499570707190442163680000,-4452962255957065999161340800,-352462460974496054954628480,-20261043759254586400005120,-872218987813233755182320,-28563823410637573906200,-715042604908277832240,-13616060370699263760,-194154002255757060,-2010410185563000,-14292302402280,-62455569120,-126613620]
  | 0, 11 => [-779302278389291724365760000000,-305063670192852126561275520000,-56001733689862974002617008000,-6387693279957810151345821600,-505423479220410078899508960,-29320292754166527315346320,-1284658668123365009197800,-43138300965320637801450,-1114344040998960651330,-22012746809092577010,-327009335992549650,-3539409213325950,-26364902266710,-120900407670,-257345550]
  | 0, 12 => [-898154226715016006073676800000,-363600328594153368977804160000,-66279491713691642123404128000,-7242030601578716847120201600,-531107399736597329389497600,-27676555447255479417945600,-1056309609707915647114800,-29938367865434527560600,-630817397786697798600,-9768158975374707600,-108130494864823200,-810827289379800,-3693639133800,-7723900800]
  | 1, 2 => [121198223767329896673634041600000,67333819888473269191565817600000,17582688281116259974213688448000,2871342277435830543328686729600,328951421431157454747075757440,28096460047603482438355402080,1855214876719404483178121800,96869798667202197085238580,4055811642205089628078470,137204305846238428218015,3759437743369996795950,83237654354259313590,1478119558006748090,20765178647633505,225685706063250,1830904789980,10439604000,37330650,63000]
  | 1, 3 => [-768960101404236610560384000000,-235615852012540052641861728000,-8411282950243656220456132800,7142749521622060201888138560,1720780414818180380554906080,214441585387645579799124240,17828538778651863352657500,1076669454743143179369480,49171047581263171893750,1733751756019728336375,47629713721073994810,1019868798947974920,16885519587550170,212323323229065,1963193099490,12604411890,50261400,93870]
  | 1, 4 => [3266786362951506905449632000000,1676049526037674426896649440000,404864155175196179729148984000,61177343335592201512190467200,6478333630341918300702561600,510268078970187233401573920,30957259278578343560272260,1477524921379165250390340,56156206897256175341880,1708921385960015756960,41626610682714803100,806681829946263030,12279123164359620,143658590463510,1246777397040,7558756030,28562100,50610]
  | 1, 5 => [579146927164047731790201600000,275249158333186961230869600000,61337994930970614063359208000,8509973854837169656937354400,822746182704717214826254800,58768089013915268984793000,3207486418402154369503320,136408243851914992528680,4566650341955563849260,120690761567463274650,2508195227164341210,40526386067048265,498613891547880,4510709391600,28258010970,109353405,196560]
  | 1, 6 => [143592546090799437248736000000,78119618977141856071963200000,19565199950344357953085200000,3003675671574060595756200000,317176392586450721611716000,24476113923630714505659600,1430012140369433234049600,64598638930898355920160,2282273944258207747800,63317388253791412500,1375630592978681175,23171044193615205,296786988959400,2795864299650,18277937475,74124885,140550]
  | 1, 7 => [21998907380257644274099200000,11878173123930450938334240000,2907165279846945320646480000,431604127618839356125032000,43680169038226773643884000,3201437956540812510261600,175889389490907736957200,7386797078252207285400,239356812060790901300,5989931463376261350,114916231312857750,1660969849228200,17518433215200,127345670550,570696550,1188900]
  | 1, 8 => [30105022200460936706315520000,14372810715476383778217312000,3176940252748669389871401600,431114153280851552921812800,40158012276975136856436000,2719490230429222573621440,138293085290362478686080,5376462761698946369880,161068277863653391560,3716666112317315670,65478329082749385,864157044079845,8260111656990,53893700940,214103985,389025]
  | 1, 9 => [38621875987144460251987200000,14423542016169022143959520000,2492588263724562105061416000,264014333848408182333048000,19128869734144760929256400,1001438383659935922136080,38982294056607731894220,1142556221017848807300,25214808907321047975,413708106929144040,4901274019524960,39615898736700,194381510475,420134280,-147630]
  | 1, 10 => [48634040498593102634188800000,19689497371420637980295520000,3692534274806979967123752000,425055397933821292689816000,33542831444474235164202000,1919072906404051416918960,82067645178184129046860,2664291050483396874900,65972235306508536075,1239825986782561530,17408906548742280,177158923902600,1235963026175,5298086010,10550610]
  | 1, 11 => [78535448935044514366060800000,27363244771707804438324480000,4378887487464069666315456000,425830772832887244884083200,28048387297839588455513760,1319721262315398449543520,45557591185129095903600,1165641384492389494800,22038371937055769130,302822714773724310,2921798458269900,18577552144500,68768687610,109121670]
  | 1, 12 => [114134865347714200985318400000,45886124519788601273258880000,8269031651424654979116864000,889616243138177797527700800,63989332596987533850391200,3257777770670783176185600,120983260485331987419600,3322328572606184410500,67524788417860377450,1003925514653211150,10619360819505900,75730022260200,326565473850,643623750]
  | 2, 3 => [-1393730620319906539250227200000,-702629337958814553965826912000,-168748409360107408519337659200,-25578373262771715896211226560,-2733949387127030366245460400,-218197119860803270035104400,-13439683409292612306085500,-651565984413635089590060,-25141634280848946878505,-775867822870052410470,-19137172598970188760,-374997777789265830,-5765264636072805,-68084610391530,-596542598190,-3655288350,-13991040,-25200]
  | 2, 4 => [-92301743963526890716224000000,-45041265783740122999151040000,-10150864608400557357442608000,-1405699769290916065857091200,-134196794686705817957826240,-9387887557247647717465440,-499153390568738535153240,-20641085457411892115880,-673489729598064612960,-17480579207582434000,-361778933951890920,-5944279075629000,-76452947154000,-747070167360,-5236128240,-23465120,-50400]
  | 2, 5 => [-54462371960939269363545600000,-28320154445576023990371360000,-6826961781274373321138424000,-1016052783627432359598415200,-104660264583861134900468400,-7918451241298615879176600,-455426083983536547172200,-20318595867455269070880,-710782432977200768640,-19560570928403709000,-421949517843490800,-7055476966388790,-89566470859320,-833411835900,-5351850000,-21147630,-38640]
  | 2, 6 => [-8998907814622299021235200000,-4129853635877670214957440000,-891598307815904414964480000,-119352356886571533757152000,-11054747590699062378672000,-750336881056845783523200,-38568327568145969176800,-1528709018937682026960,-47068189666636348200,-1123789002041428500,-20585699833239450,-283280383143630,-2825607327300,-19221535800,-79460250,-149910]
  | 2, 7 => [-8486536202150881466592000000,-4082137179798163539052800000,-906282114283093780010880000,-123754997020965519110400000,-11649205416622414204800000,-801371116460015214048000,-41629039974674600907600,-1662890624199148915800,-51501718638030333100,-1236975338356476450,-22860390733718550,-319398046143300,-3267436580400,-23115298050,-101148350,-206400]
  | 2, 8 => [-3971052673145468099320320000,-1753102750278995684419392000,-361909513102263909264345600,-46190811615930618155452800,-4064076812395471119235200,-260396016907762718104320,-12517552361802355626960,-458338468151916851040,-12840504774670690380,-273832217208707760,-4375001815530840,-50773616048160,-404573450220,-1981239120,-4500000]
  | 2, 9 => [-4384114429819364253619200000,-1849956810282712962948960000,-361543988065188342905064000,-43340393745443125271448000,-3557334223410339247225200,-211300149836267403713280,-9357305671087564683420,-313470701375746500300,-7970600785486242225,-152768986991259615,-2166528920236110,-21954750952950,-149322591225,-603559455,-1071420]
  | 2, 10 => [-3188930602995937712908800000,-1272403222834805406578880000,-233812156505388628918032000,-26184124785268171737475200,-1992591545499554068876320,-108729951587603522959200,-4372703366645060478200,-131058372924404895000,-2922440959086664710,-47770355480382900,-554458591668300,-4304544916800,-19862600470,-40506900]
  | 2, 11 => [-5237560467813261481286400000,-2077893354687224194080000000,-374693539542254637061248000,-40726829340183763535817600,-2979365645006176588983360,-154931275921776742033920,-5889850975355148547200,-165600789419253871800,-3439452673064138580,-52039116187388460,-556594784371800,-3980291097600,-17065479060,-33310620]
  | 2, 12 => [-15448306340248362865267200000,-5734684931624625134370240000,-962403863564711489232528000,-96625846959508709815593600,-6466241709823730366347200,-303853368292046871328800,-10277503912886309605800,-251972225273954316600,-4440337353257450400,-54791890516465200,-448806065992200,-2188080631800,-4796492400]
  | 3, 4 => [30479280357645009013536000000,15950244520911870144904032000,3859834549847704875456235200,574505603258364296180688960,58984193723088804969762720,4436991050287115080253520,253324674793060000781292,11211557204935219721868,389166521011148155896,10642118333179918680,228792374077380588,3831731963853732,49083566602464,465676560720,3091052160,12844440,25200]
  | 3, 5 => [1328681597813258358700800000,697458947237536985664768000,162341414148147218103556800,23025577142112700266879840,2253575520890384323520880,161934576756680649692520,8850141020117282894280,375996647432037258000,12580141024135189800,333026024237514900,6937678906832745,111656689806780,1339187769270,11236318380,58601025,142380]
  | 3, 6 => [3360717403082498795293440000,1560686135226088327631424000,340961157211495603422067200,46104217777361301515049600,4304847544923133122292800,294136466101149069604800,15212190162901197283200,606950195173126457760,18835325267451972480,454100662422803340,8418274269982695,117529094460015,1192652437770,8280557910,35077455,68175]
  | 3, 7 => [265504096285019788815360000,145062548957021412401856000,32800721272328423194156800,4380099210302786628566400,396888102672850583899200,26049683735211693729600,1276815411947631408480,47273408476916452560,1321743022946420760,27649819613062260,424721161743300,4638647566440,34056825840,150709140,304020]
  | 3, 8 => [655020183580603403592960000,280523749315289260823136000,56504125420061588915068800,7059080549946333553502400,608791071628615007152800,38248590541784844198240,1803128112433266649632,64778871859546434048,1782921037067237376,37439768710114200,590924279245878,6801648272352,53990502804,264683880,605430]
  | 3, 9 => [540398540197660951215360000,212549145668894445420096000,39071831667707752043356800,4439293579792970194276800,347405165593587657021600,19755393501330234958320,839333731808007425880,26967772511278132500,655193696935526910,11888543157642675,156637092547620,1420041451950,7951423590,20824155]
  | 3, 10 => [786049511729884851939840000,304918324219567743935904000,54618788016734992612171200,5977453438259436044822400,445662283852136494011600,23888784243262866813360,946203331469597747460,27994355253487715760,617071235949539235,9968648587835490,113983760243790,863987078340,3810168315,7040250]
  | 3, 11 => [269262826165230023347200000,127197522640089901854720000,25564362874191913753152000,2980231716135305085494400,227782637265275075787840,12115817575473689657280,461502780114201114240,12695832300476000520,250025324650488180,3424907437431120,30750337969560,160228639080,356054580]
  | 3, 12 => [2688541642089952289625600000,944036736068263546900800000,152450102308264917648912000,14906339356294144028894400,978497499112783980906240,45222779808110960717760,1501785423467388871560,35920319181470061660,610368834052558980,7128525405272040,53710675028640,230497985340,414669780]
  | 4, 5 => [-2086743151420880129372160000,-987395890446852442037568000,-215547107534870607840600000,-28969733402573842231544160,-2686344893044734525257520,-182103814389504436917480,-9321525168755619105720,-366987298265933306040,-11215780201780892280,-266604995190456240,-4902095428614000,-68683079121000,-711937585800,-5165711880,-23483880,-50400]
  | 4, 6 => [-290663260866659345011200000,-111721960746728525689920000,-20910636700104398678496000,-2430502329343268830320000,-192160165340562920136000,-10912724303008935657600,-465503731516330689600,-15569426156748579360,-423600516761597280,-9508111470854640,-171973914322320,-2363384262240,-22633485120,-132316560,-352080]
  | 4, 7 => [-343485027054710270956800000,-154451111416978994123040000,-31216770788361435263376000,-3843448356242432183112000,-325974556120521099132000,-20250202907353870476000,-950168031455940847200,-34093176737801960160,-935482602835756800,-19439626434955320,-299991265881480,-3325801394640,-25020072000,-114399480,-240120]
  | 4, 8 => [-125587172665849240120320000,-48578050752133902901632000,-8931584383360118139225600,-1023036306980266678291200,-80591710707590845046400,-4567940261763884876160,-190232705624294798208,-5862019626018208512,-133192829008473984,-2199255836808960,-25608718282752,-198463500288,-907767936,-1791360]
  | 4, 9 => [-218004307888224574080000000,-81135447722777905977600000,-14022495512411714907840000,-1487875138303797552384000,-107971259263302010032000,-5653357908582053779200,-219768969669564564000,-6431979634541835840,-142138112829134760,-2352473178979320,-28507909352400,-241469418960,-1296363240,-3385080]
  | 4, 10 => [-169637905221314389493760000,-60682683944528746949376000,-9987202741872534155020800,-998820408721469333241600,-67676442038034713222400,-3283184153673721059840,-117511054226884945440,-3145752132052872240,-62931210395826240,-923696514574560,-9501004798560,-61796594160,-192720960]
  | 4, 11 => [-212686951700765582208000000,-80247631527286894310400000,-13567592992501885884480000,-1369967220783335818368000,-92538682683248889475200,-4422562827795720996480,-153660048371704758240,-3910694056157106720,-72148033169931960,-934074553705920,-7930083501360,-38308632480,-72870840]
  | 4, 12 => [-265762557970583508172800000,-77599236617362347632640000,-11062216133555271858432000,-1025689571332473838694400,-67946883404623580528640,-3293961846515895421440,-116209774607507360640,-2924530961312096640,-50734734419295360,-571718956757760,-3726837596160,-10492594560]
  | 5, 6 => [275624834312065894387200000,115943283190057125264480000,22976792073389772166968000,2805973570143657966852000,234319769978380187058000,14127352136149286349000,635135492856795840000,21714393081172199400,570299055256863000,11513825200422000,176693104161000,2003197755600,15850386000,78102000,180000]
  | 5, 7 => [36538336617959554761600000,15576420825466480242000000,2696351638997471246136000,265339200232696500252000,17298506454434450298000,833082814848239100000,32471505907182705600,1074552725965168800,29500371477099000,627502778043000,9593918177400,97410424200,584352000,1572000]
  | 5, 8 => [50915429699359147413120000,19688468544653385478032000,3665136954676297771137600,430315975240958690388000,35092678174107978150000,2073275707545955472400,90392930601478678800,2924921251954555200,69988825494403200,1222094452195800,15152185828800,126485413200,635788800,1434600]
  | 5, 9 => [39434205981604900354560000,14567304199846015472256000,2513227284155653119244800,265950633180506814777600,19052987343080021884800,965260184695888464000,35218489495030380000,927417725336080800,17390450313883800,223981042699800,1830465941400,7879293000,9500400]
  | 5, 10 => [71091474641946933753600000,25274851653681965727360000,4117443052983230729088000,403317242584281842976000,26345274063448202640000,1207354572302751043200,39842196850614650400,957071508290042400,16729558427889000,210789448111800,1876589292600,11177634600,35496000]
  | 5, 11 => [28873633383715549766400000,13577185630287166740480000,2503099171413883206720000,256790923668847045440000,16822582015368120480000,753459583671100166400,23918189688871632000,547391751752484000,9038415326994000,104998477179600,787010526000,2893626000]
  | 5, 12 => [254110463222411250201600000,67475321278465291067520000,7980038888791300400160000,558181047280404789360000,26030362836181914000000,873767696765190192000,22419689982867450000,454042239597387000,7062127875684000,76272137424000,476472402000,1164933000]
  | 6, 7 => [-43131643212080096755200000,-17891209026370646123040000,-3307862063319763770720000,-365912441284985264016000,-27311333090933057760000,-1466437815349588011600,-58773856641050322000,-1792082924728146000,-41705250080814000,-730922032346400,-9333635454000,-81715392000,-437346000,-1080000]
  | 6, 8 => [-7827064761567797948160000,-2179135326918472947936000,-282161494515390134140800,-23942211792886315454400,-1605032430586337671200,-90839306325537208800,-4133458339155784800,-140170261867473600,-3358483755717600,-54750079612800,-583001344800,-3774016800,-11923200]
  | 6, 9 => [-13606706857642078521600000,-4989674711441257349760000,-868744569129906751488000,-94415318876038773024000,-7031866695416746128000,-372784591190872296000,-14296774006736949600,-398582210219043600,-8029119347609400,-114111335552400,-1078934515200,-5932634400,-13300200]
  | 6, 10 => [-16352362329157374105600000,-5812195072058434022400000,-968776737869779923456000,-97064809997644507392000,-6402468743246287872000,-290475265826866809600,-9231863408325216000,-204401397298449600,-3033418506552000,-27303338066400,-113519016000,-11426400]
  | 6, 11 => [-7002587621899818144000000,-4784339664213640012800000,-991823988171324283200000,-106577119568786129280000,-7048405094036104224000,-308545078769209526400,-9202624336499112000,-187941136473828000,-2613838443426000,-24801209931600,-161886006000,-615546000]
  | 6, 12 => [-173612468985437302732800000,-49017009530869535612160000,-6111938544959970938880000,-442024539940336530240000,-20473092504815357952000,-633555009703668240000,-13323768595974432000,-192064798066500000,-1923485085936000,-13304179692000,-51304752000]
  | 7, 8 => [11087758980589378066560000,4026409601900356487376000,671629710160344649492800,68334440071444830410400,4750560614944583233200,238733450999486226000,8892495087577290000,246110139934999200,4979767101901200,71220950337600,680553140400,3925076400,10584000]
  | 7, 9 => [3134688299510309740800000,1012279962080879896320000,153448106459138975232000,14902067750746559040000,1015540491993893712000,48882871602279288000,1630047889694800800,36879391047164400,560566461659400,5854804464600,43904813400,196068600]
  | 7, 10 => [9967438853233466976000000,3180152488323130871040000,487373902003430140608000,45599382001640972736000,2838681844735107168000,123447864884848560000,3876052732218273600,89132301684568800,1470595260330000,16107020496000,98390804400,214855200]
  | 7, 11 => [-2187791615119270003200000,520492873365270408960000,200160909049903966080000,25471410602163744960000,1844812291194621504000,85977012254490806400,2635510247704656000,51329601606276000,574174585908000,2798651973600,-15876000]
  | 7, 12 => [82249894393140063744000000,23634327447607665196800000,3031193125919834870400000,226662505786977019200000,10833152543781351840000,341651963942874144000,7108129556020584000,95548243344120000,810992911554000,4449121992000,15539958000]
  | 8, 9 => [-3465502216180874472960000,-1277852969681227933056000,-213534661515943486924800,-21800101622945998060800,-1506686173587568108800,-72857835428361984000,-2469807093684672000,-57869254839513600,-912651698649600,-9290863814400,-56755641600,-169344000]
  | 8, 10 => [-5942449439990343383040000,-1803312383952224001024000,-262187117365016509747200,-22499395107242099558400,-1203522996429740851200,-40611315553027430400,-854659748341324800,-11046682715443200,-95214008332800,-766597708800,-4803724800]
  | 8, 11 => [-2530291908834633484800000,-1445433462167009736960000,-231712903367060088960000,-19135118751409321920000,-1027049458570712640000,-40895714194836480000,-1246901080134528000,-27144777975436800,-371338031232000,-2628371289600,-6028646400]
  | 8, 12 => [-61511286422671600435200000,-15166177813610062525440000,-1720343997545140638720000,-117862639819377626880000,-5319832092944479488000,-160727731846224076800,-3154909313212876800,-37091898611712000,-216279450777600,-332998041600]
  | 9, 10 => [3874166622032054664960000,1279642788432652404096000,209161801955638939276800,20362711167645760569600,1248458146388481772800,49473645142504665600,1276756343018150400,21263727572236800,223107764947200,1411236691200,4572288000]
  | 9, 11 => [1750484107610749728000000,1506623775614171020800000,244881438379318319040000,17774824741518942720000,689560929476052480000,14939781206934528000,185449015118707200,1817042111136000,24271076390400,198665913600]
  | 9, 12 => [81858141606944566886400000,17797223581692968206080000,1729080997363061072640000,100238159018909701440000,3889935451627727040000,105581234848618368000,1975699368065203200,23590979413344000,151291523174400,331262265600]
  | 10, 11 => [1564631866968235833600000,-1030258185154882548480000,-252492858924773382720000,-23521920654897766080000,-1189325915873121600000,-36320794271556480000,-695865186636480000,-8405797135680000,-61897348800000,-228614400000]
  | 10, 12 => [-100192335490655157657600000,-20920847167572936030720000,-1883005481402158901760000,-95864303235337176960000,-3053130945162399360000,-63641431963146240000,-876284230469760000,-7545052488960000,-31571648640000]
  | 11, 12 => [100316736317557018828800000,21748106233819236015360000,2038891548732455450880000,108091578549770988480000,3555455237875759680000,74777142728977920000,992984040195840000,7739923403520000,27662342400000]
  | _, _ => []
private def LInf12 (c b : ℕ) : P := if c < b then LInf12U c b else if b < c then negP (LInf12U b c) else []
private theorem hdInf12 : goodP dInf12 = true := rfl
private theorem hpInf12 : 0 < dInf12.headD 0 := by simp [dInf12]
private theorem rInf12_0_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 0 i)) = true := rfl
private theorem rInf12_0_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 0 i)) = true := rfl
private theorem rInf12_0_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 0 i)) = true := rfl
private theorem rInf12_1_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 1 i)) = true := rfl
private theorem rInf12_1_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 1 i)) = true := rfl
private theorem rInf12_1_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 1 i)) = true := rfl
private theorem rInf12_2_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 2 i)) = true := rfl
private theorem rInf12_2_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 2 i)) = true := rfl
private theorem rInf12_2_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 2 i)) = true := rfl
private theorem rInf12_3_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 3 i)) = true := rfl
private theorem rInf12_3_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 3 i)) = true := rfl
private theorem rInf12_3_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 3 i)) = true := rfl
private theorem rInf12_4_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 4 i)) = true := rfl
private theorem rInf12_4_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 4 i)) = true := rfl
private theorem rInf12_4_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 4 i)) = true := rfl
private theorem rInf12_5_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 5 i)) = true := rfl
private theorem rInf12_5_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 5 i)) = true := rfl
private theorem rInf12_5_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 5 i)) = true := rfl
private theorem rInf12_6_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 6 i)) = true := rfl
private theorem rInf12_6_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 6 i)) = true := rfl
private theorem rInf12_6_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 6 i)) = true := rfl
private theorem rInf12_7_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 7 i)) = true := rfl
private theorem rInf12_7_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 7 i)) = true := rfl
private theorem rInf12_7_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 7 i)) = true := rfl
private theorem rInf12_8_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 8 i)) = true := rfl
private theorem rInf12_8_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 8 i)) = true := rfl
private theorem rInf12_8_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 8 i)) = true := rfl
private theorem rInf12_9_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 9 i)) = true := rfl
private theorem rInf12_9_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 9 i)) = true := rfl
private theorem rInf12_9_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 9 i)) = true := rfl
private theorem rInf12_10_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 10 i)) = true := rfl
private theorem rInf12_10_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 10 i)) = true := rfl
private theorem rInf12_10_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 10 i)) = true := rfl
private theorem rInf12_11_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 11 i)) = true := rfl
private theorem rInf12_11_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 11 i)) = true := rfl
private theorem rInf12_11_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 11 i)) = true := rfl
private theorem rInf12_12_a : ([0,1,2,3].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 12 i)) = true := rfl
private theorem rInf12_12_b : ([4,5,6,7].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 12 i)) = true := rfl
private theorem rInf12_12_c : ([8,9,10,11,12].all fun i => goodP (RpolyP 12 30 dInf12 LInf12 12 i)) = true := rfl
private theorem certInf12 (a : ℕ) (ha : 30 ≤ a) :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((a - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) := by
  apply cert_of_poly_L 12 30 dInf12 LInf12U (by omega) (by omega) hdInf12 hpInf12 ?_ a ha
  intro c i hc hi; interval_cases c
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_0_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_0_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_0_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_1_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_1_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_1_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_2_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_2_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_2_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_3_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_3_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_3_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_4_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_4_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_4_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_5_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_5_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_5_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_6_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_6_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_6_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_7_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_7_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_7_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_8_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_8_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_8_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_9_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_9_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_9_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_10_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_10_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_10_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_11_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_11_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_11_c) i (by interval_cases i <;> simp)
  · by_cases h4 : i < 4
    · exact (List.all_eq_true.mp rInf12_12_a) i (by interval_cases i <;> simp)
    · by_cases h8 : i < 8
      · exact (List.all_eq_true.mp rInf12_12_b) i (by interval_cases i <;> simp)
      · exact (List.all_eq_true.mp rInf12_12_c) i (by interval_cases i <;> simp)

-- ===== Shared V tables & 32 finite small-a certificates =====

private def V_10_0 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,9,36,84,126,126,84,36,9,1,0],[1,8,28,56,70,56,28,8,1,0,0],[1,7,21,35,35,21,7,1,0,0,0],[1,6,15,20,15,6,1,0,0,0,0],[1,5,10,10,5,1,0,0,0,0,0],[1,4,6,4,1,0,0,0,0,0,0],[1,3,3,1,0,0,0,0,0,0,0],[1,2,1,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0]]
private def V_10_1 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,8,27,48,42,0,-42,-48,-27,-8,-1],[1,6,12,0,-42,-84,-84,-48,-15,-2,0],[1,4,0,-28,-70,-84,-56,-20,-3,0,0],[1,2,-9,-40,-65,-54,-23,-4,0,0,0],[1,0,-15,-40,-45,-24,-5,0,0,0,0],[1,-2,-18,-32,-23,-6,0,0,0,0,0],[1,-4,-18,-20,-7,0,0,0,0,0,0],[1,-6,-15,-8,0,0,0,0,0,0,0],[1,-8,-9,0,0,0,0,0,0,0,0],[1,-10,0,0,0,0,0,0,0,0,0]]
private def V_10_2 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,7,18,12,-42,-126,-168,-132,-63,-17,-2],[1,4,-3,-48,-126,-168,-126,-48,-3,4,1],[1,1,-18,-70,-112,-84,-14,22,15,3,0],[1,-2,-27,-64,-55,6,43,28,6,0,0],[1,-5,-30,-40,5,51,40,10,0,0,0],[1,-8,-27,-8,43,48,15,0,0,0,0],[1,-11,-18,22,49,21,0,0,0,0,0],[1,-14,-3,40,28,0,0,0,0,0,0],[1,-17,18,36,0,0,0,0,0,0,0],[1,-20,45,0,0,0,0,0,0,0,0]]
private def V_10_3 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,6,9,-24,-126,-252,-294,-216,-99,-26,-3],[1,2,-17,-88,-182,-196,-98,8,37,18,3],[1,-2,-33,-92,-98,0,98,92,33,2,-1],[1,-6,-39,-56,21,126,119,36,-6,-4,0],[1,-10,-35,0,105,126,35,-20,-10,0,0],[1,-14,-21,56,119,42,-35,-20,0,0,0],[1,-18,3,92,63,-42,-35,0,0,0,0],[1,-22,37,88,-28,-56,0,0,0,0,0],[1,-26,81,24,-84,0,0,0,0,0,0],[1,-30,135,-120,0,0,0,0,0,0,0]]
private def V_10_4 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,5,0,-60,-210,-378,-420,-300,-135,-35,-4],[1,0,-30,-120,-210,-168,0,120,105,40,6],[1,-5,-45,-95,-35,147,245,155,30,-10,-4],[1,-10,-45,-20,140,252,140,-20,-45,-10,1],[1,-15,-30,70,210,126,-70,-90,-15,5,0],[1,-20,0,140,140,-84,-140,-20,15,0,0],[1,-25,45,155,-35,-189,-35,35,0,0,0],[1,-30,105,80,-210,-84,70,0,0,0,0],[1,-35,180,-120,-210,126,0,0,0,0,0],[1,-40,270,-480,210,0,0,0,0,0,0]]
private def V_10_5 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,4,-9,-96,-294,-504,-546,-384,-171,-44,-5],[1,-2,-42,-144,-210,-84,168,288,201,70,10],[1,-8,-54,-80,70,336,392,176,-15,-40,-10],[1,-14,-45,40,280,336,56,-160,-105,-10,5],[1,-20,-15,160,280,0,-280,-160,15,20,-1],[1,-26,36,224,56,-336,-224,64,51,-6,0],[1,-32,108,176,-280,-336,112,112,-21,0,0],[1,-38,201,-40,-490,84,238,-56,0,0,0],[1,-44,315,-480,-210,504,-126,0,0,0,0],[1,-50,450,-1200,1050,-252,0,0,0,0,0]]
private def V_10_6 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,3,-18,-132,-378,-630,-672,-468,-207,-53,-6],[1,-4,-53,-160,-182,56,406,512,325,108,15],[1,-11,-60,-48,210,546,504,120,-123,-95,-20],[1,-18,-39,120,420,336,-168,-384,-165,10,15],[1,-25,10,260,280,-280,-560,-160,115,45,-6],[1,-32,87,288,-168,-672,-168,288,87,-32,1],[1,-39,192,120,-672,-336,504,168,-105,7,0],[1,-46,325,-328,-770,644,406,-280,28,0,0],[1,-53,486,-1140,210,1134,-672,84,0,0,0],[1,-60,675,-2400,3150,-1512,210,0,0,0,0]]
private def V_10_7 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,2,-27,-168,-462,-756,-798,-552,-243,-62,-7],[1,-6,-63,-168,-126,252,714,792,477,154,21],[1,-14,-63,0,378,756,546,-48,-315,-182,-35],[1,-22,-27,216,540,216,-552,-672,-189,70,35],[1,-30,45,360,180,-720,-840,0,315,70,-21],[1,-38,153,312,-552,-1008,168,672,63,-98,7],[1,-46,297,-48,-1176,0,1176,48,-297,46,-1],[1,-54,477,-840,-882,1764,294,-792,180,-8,0],[1,-62,693,-2184,1470,1764,-2058,552,-36,0,0],[1,-70,945,-4200,7350,-5292,1470,-120,0,0,0]]
private def V_10_8 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,1,-36,-204,-546,-882,-924,-636,-279,-71,-8],[1,-8,-72,-168,-42,504,1092,1128,657,208,28],[1,-17,-63,63,567,945,483,-363,-612,-308,-56],[1,-26,-9,324,621,-54,-1101,-984,-126,196,70],[1,-35,90,450,-45,-1305,-1020,420,630,70,-56],[1,-44,234,276,-1101,-1224,924,1176,-126,-224,28],[1,-53,423,-363,-1722,882,2058,-498,-612,172,-8],[1,-62,657,-1632,-588,3528,-588,-1632,657,-62,1],[1,-71,936,-3696,4116,1764,-4704,2064,-279,9,0],[1,-80,1260,-6720,14700,-14112,5880,-960,45,0,0]]
private def V_10_9 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,0,-45,-240,-630,-1008,-1050,-720,-315,-80,-9],[1,-10,-80,-160,70,812,1540,1520,865,270,36],[1,-20,-60,140,770,1092,280,-860,-1035,-480,-84],[1,-30,15,440,645,-498,-1805,-1260,90,420,126],[1,-40,145,520,-415,-2000,-975,1200,1050,0,-126],[1,-50,330,160,-1805,-1170,2220,1680,-630,-420,84],[1,-60,570,-860,-2205,2520,2940,-1800,-990,480,-36],[1,-70,865,-2760,420,5880,-2940,-2640,1785,-270,9],[1,-80,1215,-5760,8820,0,-8820,5760,-1215,80,-1],[1,-90,1620,-10080,26460,-31752,17640,-4320,405,-10,0]]
private def V_10_10 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-1,-54,-276,-714,-1134,-1176,-804,-351,-89,-10],[1,-12,-87,-144,210,1176,2058,1968,1101,340,45],[1,-23,-54,230,980,1176,-98,-1574,-1605,-705,-120],[1,-34,45,560,595,-1134,-2639,-1420,540,780,210],[1,-45,210,560,-945,-2751,-560,2430,1530,-210,-252],[1,-56,441,-56,-2639,-672,4137,1968,-1638,-672,210],[1,-67,738,-1574,-2485,5103,3444,-4236,-1242,1110,-120],[1,-78,1101,-4280,2520,8568,-7644,-3312,4005,-870,45],[1,-89,1530,-8460,16380,-5292,-14112,13320,-3915,395,-10],[1,-100,2025,-14400,44100,-63504,44100,-14400,2025,-100,1]]
private def V_10_11 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-2,-63,-312,-798,-1260,-1302,-888,-387,-98,-11],[1,-14,-93,-120,378,1596,2646,2472,1365,418,55],[1,-26,-45,332,1190,1176,-686,-2540,-2343,-990,-165],[1,-38,81,680,455,-1974,-3563,-1364,1320,1320,330],[1,-50,285,560,-1645,-3486,385,4180,1980,-660,-462],[1,-62,567,-392,-3563,462,6699,1716,-3366,-924,462],[1,-74,927,-2540,-2387,8778,3003,-8184,-990,2244,-330],[1,-86,1365,-6248,6160,11088,-15708,-2640,7821,-2310,165],[1,-98,1881,-11880,27720,-16632,-19404,26928,-10395,1430,-55],[1,-110,2475,-19800,69300,-116424,97020,-39600,7425,-550,11]]
private def V_10_12 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-3,-72,-348,-882,-1386,-1428,-972,-423,-107,-12],[1,-16,-98,-88,574,2072,3304,3032,1657,504,66],[1,-29,-33,445,1393,1071,-1519,-3793,-3270,-1342,-220],[1,-42,123,796,210,-3024,-4522,-972,2541,2090,495],[1,-55,370,510,-2520,-4116,2030,6490,2255,-1485,-792],[1,-68,708,-868,-4522,2436,9856,484,-6039,-1056,924],[1,-81,1137,-3793,-1701,13629,847,-13959,396,4092,-792],[1,-94,1657,-8720,11858,12628,-28182,1056,13695,-5346,495],[1,-107,2268,-16104,43890,-37422,-22176,49104,-24057,4235,-220],[1,-120,2970,-26400,103950,-199584,194040,-95040,22275,-2200,66]]
private def V_10_13 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-4,-81,-384,-966,-1512,-1554,-1056,-459,-116,-13],[1,-18,-102,-48,798,2604,4032,3648,1977,598,78],[1,-32,-18,568,1582,840,-2632,-5368,-4407,-1768,-286],[1,-46,171,904,-154,-4284,-5446,-104,4329,3146,715],[1,-60,465,400,-3570,-4536,4550,9360,2145,-2860,-1287],[1,-74,864,-1504,-5446,5460,13468,-2288,-9867,-858,1716],[1,-88,1368,-5368,-182,19656,-4004,-21736,3861,6864,-1716],[1,-102,1977,-11752,20202,12012,-46046,10296,21879,-11154,1287],[1,-116,2691,-21216,66066,-72072,-18018,82368,-50193,10868,-715],[1,-130,3510,-34320,150150,-324324,360360,-205920,57915,-7150,286]]
private def V_10_14 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-5,-90,-420,-1050,-1638,-1680,-1140,-495,-125,-14],[1,-20,-105,0,1050,3192,4830,4320,2325,700,91],[1,-35,0,700,1750,462,-4060,-7300,-5775,-2275,-364],[1,-50,225,1000,-650,-5748,-6250,1400,6825,4550,1001],[1,-65,570,220,-4790,-4626,8120,12740,1365,-5005,-2002],[1,-80,1035,-2320,-6250,9744,17290,-7280,-15015,0,3003],[1,-95,1620,-7300,2450,26754,-12740,-31460,10725,10725,-3432],[1,-110,2325,-15400,31850,7644,-70070,28600,32175,-21450,3003],[1,-125,3150,-27300,95550,-126126,0,128700,-96525,25025,-2002],[1,-140,4095,-43680,210210,-504504,630630,-411840,135135,-20020,1001]]
private def V_10_15 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-6,-99,-456,-1134,-1764,-1806,-1224,-531,-134,-15],[1,-22,-107,56,1330,3836,5698,5048,2701,810,105],[1,-38,21,840,1890,-84,-5838,-9624,-7395,-2870,-455],[1,-54,285,1080,-1290,-7404,-6834,3720,10185,6370,1365],[1,-70,685,-40,-6170,-4252,12910,16520,-455,-8190,-3003],[1,-86,1221,-3336,-6834,15492,20958,-15288,-21567,2002,5005],[1,-102,1893,-9624,6510,34692,-26754,-42744,22737,15730,-6435],[1,-118,2701,-19720,47530,-2548,-100646,60632,43615,-38610,6435],[1,-134,3645,-34440,133770,-206388,42042,188760,-173745,52910,-5005],[1,-150,4725,-54600,286650,-756756,1051050,-772200,289575,-50050,3003]]
private def V_10_16 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-7,-108,-492,-1218,-1890,-1932,-1308,-567,-143,-16],[1,-24,-108,120,1638,4536,6636,5832,3105,928,120],[1,-41,45,987,1995,-819,-8001,-12375,-9288,-3560,-560],[1,-58,351,1140,-2085,-9234,-7083,7056,14580,8680,1820],[1,-75,810,-390,-7695,-3267,19080,20520,-3780,-12740,-4368],[1,-92,1422,-4572,-7083,22896,23976,-27216,-29484,5824,8008],[1,-109,2187,-12375,12348,43092,-47628,-54756,42120,21736,-11440],[1,-126,3105,-24768,68040,-21168,-137592,112320,54054,-65780,12870],[1,-143,4176,-42720,182280,-321048,122304,260832,-296010,104390,-11440],[1,-160,5400,-67200,382200,-1100736,1681680,-1372800,579150,-114400,8008]]
private def V_10_17 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-8,-117,-528,-1302,-2016,-2058,-1392,-603,-152,-17],[1,-26,-108,192,1974,5292,7644,6672,3537,1054,136],[1,-44,72,1140,2058,-1764,-10584,-15588,-11475,-4352,-680],[1,-62,423,1176,-3045,-11214,-6867,11628,20196,11560,2380],[1,-80,945,-840,-9345,-1512,26775,24480,-9180,-19040,-6188],[1,-98,1638,-6048,-6867,32130,25704,-44064,-38556,12376,12376],[1,-116,2502,-15588,20349,51408,-77112,-66096,71604,28288,-19448],[1,-134,3537,-30600,94248,-51408,-179928,190944,59670,-106964,24310],[1,-152,4743,-52224,242760,-479808,259896,339456,-481338,194480,-24310],[1,-170,6120,-81600,499800,-1559376,2598960,-2333760,1093950,-243100,19448]]
private def V_10_18 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-9,-126,-564,-1386,-2142,-2184,-1476,-639,-161,-18],[1,-28,-107,272,2338,6104,8722,7568,3997,1188,153],[1,-47,102,1298,2072,-2940,-13622,-19298,-13977,-5253,-816],[1,-66,501,1184,-4179,-13314,-6041,17676,27234,15096,3060],[1,-85,1090,-1400,-11095,1183,36120,28050,-17340,-27540,-8568],[1,-104,1869,-7784,-6041,43344,25347,-66912,-48348,22848,18564],[1,-123,2838,-19298,30933,58905,-117096,-74664,114444,34476,-31824],[1,-142,3997,-37272,127092,-97104,-225624,305184,54366,-167076,43758],[1,-161,5346,-63036,317016,-694008,479808,413712,-751842,345202,-48620],[1,-180,6885,-97920,642600,-2159136,3898440,-3818880,1969110,-486200,43758]]
private def V_10_19 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-10,-135,-600,-1470,-2268,-2310,-1560,-675,-170,-19],[1,-30,-105,360,2730,6972,9870,8520,4485,1330,171],[1,-50,135,1460,2030,-4368,-17150,-23540,-16815,-6270,-969],[1,-70,585,1160,-5495,-15498,-4445,25460,35910,19380,3876],[1,-90,1245,-2080,-12915,4998,47215,30780,-29070,-38760,-11628],[1,-110,2115,-9800,-4445,56658,21945,-96900,-58140,38760,27132],[1,-130,3195,-23540,44555,64638,-169575,-77520,174420,38760,-50388],[1,-150,4485,-44840,167580,-162792,-271320,465120,29070,-251940,75582],[1,-170,5985,-75240,406980,-976752,813960,465120,-1133730,587860,-92378],[1,-190,7695,-116280,813960,-2930256,5697720,-6046560,3401190,-923780,92378]]
private def V_10_20 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-11,-144,-636,-1554,-2394,-2436,-1644,-711,-179,-20],[1,-32,-102,456,3150,7896,11088,9528,5001,1480,190],[1,-53,171,1625,1925,-6069,-21203,-28349,-20010,-7410,-1140],[1,-74,675,1100,-7000,-17724,-1904,35260,46455,24510,4845],[1,-95,1410,-2890,-14770,10122,60130,32110,-45315,-53295,-15504],[1,-116,2376,-12116,-1904,72156,14364,-135204,-66861,62016,38760],[1,-137,3573,-28349,61705,67431,-236607,-70737,255816,38760,-77520],[1,-158,5001,-53360,216790,-253764,-312018,682176,-29070,-368220,125970],[1,-179,6660,-88920,514710,-1343034,1302336,465120,-1656990,965770,-167960],[1,-200,8550,-136800,1017450,-3907008,8139600,-9302400,5668650,-1679600,184756]]
private def V_10_21 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-12,-153,-672,-1638,-2520,-2562,-1728,-747,-188,-21],[1,-34,-98,560,3598,8876,12376,10592,5545,1638,210],[1,-56,210,1792,1750,-8064,-25816,-33760,-23583,-8680,-1330],[1,-78,771,1000,-8700,-19944,1772,47376,59115,30590,5985],[1,-100,1585,-3840,-16620,16752,74900,31360,-67165,-71820,-20349],[1,-122,2652,-14752,1772,89880,1288,-183008,-73017,94962,54264],[1,-144,3972,-33760,82908,65856,-320264,-49248,363375,31008,-116280],[1,-166,5545,-62888,275870,-376124,-340746,969000,-137598,-523260,203490],[1,-188,7371,-104160,642390,-1809864,1994202,372096,-2354670,1537480,-293930],[1,-210,9450,-159600,1256850,-5127948,11395440,-13953600,9157050,-2939300,352716]]
private def V_10_22 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-13,-162,-708,-1722,-2646,-2688,-1812,-783,-197,-22],[1,-36,-93,672,4074,9912,13734,11712,6117,1804,231],[1,-59,252,1960,1498,-10374,-31024,-39808,-27555,-10087,-1540],[1,-82,873,856,-10600,-22104,6788,62128,74151,37730,7315],[1,-105,1770,-4940,-18420,25092,91520,27720,-95865,-95095,-26334],[1,-128,2943,-17728,6788,109824,-18788,-241472,-74613,140448,74613],[1,-151,4392,-39808,108724,58212,-422576,-6688,502227,10659,-170544],[1,-174,6117,-73480,346038,-536844,-348194,1339272,-319770,-724812,319770],[1,-197,8118,-121044,792330,-2396394,2949408,127908,-3261654,2380510,-497420],[1,-220,10395,-184800,1536150,-6636168,15668730,-20465280,14389650,-4974200,646646]]
private def V_10_23 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-14,-171,-744,-1806,-2772,-2814,-1896,-819,-206,-23],[1,-38,-87,792,4578,11004,15162,12888,6717,1978,253],[1,-62,297,2128,1162,-13020,-36862,-46528,-31947,-11638,-1771],[1,-86,981,664,-12704,-24144,13364,79856,91839,46046,8855],[1,-110,1965,-6200,-20120,35352,109940,20240,-132825,-123970,-33649],[1,-134,3249,-21064,13364,131928,-47564,-311696,-69069,201894,100947],[1,-158,4833,-46528,139748,42504,-545468,64768,677787,-28842,-245157],[1,-182,6717,-85192,428582,-743820,-322322,1807432,-605682,-980628,490314],[1,-206,8901,-139656,966966,-3124044,4239774,-346104,-4412826,3595636,-817190],[1,-230,11385,-212520,1859550,-8479548,21198870,-29418840,22064130,-8171900,1144066]]
private def V_10_24 : List (List ℤ) := [[1,10,45,120,210,252,210,120,45,10,1],[1,-15,-180,-780,-1890,-2898,-2940,-1980,-855,-215,-24],[1,-40,-80,920,5110,12152,16660,14120,7345,2160,276],[1,-65,345,2295,735,-16023,-43365,-53955,-36780,-13340,-2024],[1,-90,1095,420,-15015,-25998,21735,100920,112470,55660,10626],[1,-115,2170,-7630,-21665,47747,130060,7820,-179630,-159390,-42504],[1,-140,3570,-24780,21735,156072,-86940,-394680,-53130,283360,134596],[1,-165,5295,-53955,176610,16422,-690690,174570,895620,-96140,-346104],[1,-190,7345,-98080,524860,-1005928,-247940,2388320,-1033505,-1297890,735471],[1,-215,9720,-160080,1168860,-4016628,5950560,-1153680,-5840505,5311735,-1307504],[1,-240,12420,-242880,2231460,-10711008,28265160,-41532480,33096195,-13075040,1961256]]
private def Vtab10 : ℕ → List (List ℤ)
  | 0 => V_10_0
  | 1 => V_10_1
  | 2 => V_10_2
  | 3 => V_10_3
  | 4 => V_10_4
  | 5 => V_10_5
  | 6 => V_10_6
  | 7 => V_10_7
  | 8 => V_10_8
  | 9 => V_10_9
  | 10 => V_10_10
  | 11 => V_10_11
  | 12 => V_10_12
  | 13 => V_10_13
  | 14 => V_10_14
  | 15 => V_10_15
  | 16 => V_10_16
  | 17 => V_10_17
  | 18 => V_10_18
  | 19 => V_10_19
  | 20 => V_10_20
  | 21 => V_10_21
  | 22 => V_10_22
  | 23 => V_10_23
  | 24 => V_10_24
  | _ => []
private theorem hVtab10 : ((List.range 25).all fun d => checkVMat 10 d (Vtab10 d)) = true := rfl
private def dFin10_10 : ℤ := 293318625600000
private def LFin10_10 : List (List ℤ) := [[0,-14343574390110,-1079230678330,-431686567095,-39280089525,-90852734675,-41147020005,-46514768370,-80617806850,-36288175140,-158075719200],[14343574390110,0,24056712848,734483001,7139770437,2711062255,2745471621,1466363136,191015594,1512274680,6038439120],[1079230678330,-24056712848,0,-3344613748,-1168418926,-407748960,-285248936,-185458784,18046602,-125633200,-3328526320],[431686567095,-734483001,3344613748,0,147852594,93709730,62745285,76481139,65535757,67401705,2031960630],[39280089525,-7139770437,1168418926,-147852594,0,-569440,-2543073,-4085961,1392379,55683345,-1472178840],[90852734675,-2711062255,407748960,-93709730,569440,0,53630435,21131345,55282275,43394425,1358124700],[41147020005,-2745471621,285248936,-62745285,2543073,-53630435,0,-26589465,-2226115,-43734705,-1591611720],[46514768370,-1466363136,185458784,-76481139,4085961,-21131345,26589465,0,63984200,-42493290,2074685970],[80617806850,-191015594,-18046602,-65535757,-1392379,-55282275,2226115,-63984200,0,-45277960,-2516988880],[36288175140,-1512274680,125633200,-67401705,-55683345,-43394425,43734705,42493290,45277960,0,2243120040],[158075719200,-6038439120,3328526320,-2031960630,1472178840,-1358124700,1591611720,-2074685970,2516988880,-2243120040,0]]
private theorem rFin10_10 : checkFinTab 10 10 dFin10_10 Vtab10 LFin10_10 = true := rfl
private theorem certFin10_10 :
    ∃ D : ℤ, ∃ L : Fin 11 → Fin 11 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 10 ∧ i = Fin.last 10 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 11, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((10 - c.val + i.val).choose r.val : ℤ) * ((10 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 10 10 dFin10_10 Vtab10 LFin10_10 (by omega) (by omega) (by simp [dFin10_10])
    (fun d hd => (List.all_eq_true.mp hVtab10) d (List.mem_range.mpr (by omega))) rFin10_10
private def dFin10_11 : ℤ := 533306592000000
private def LFin10_11 : List (List ℤ) := [[0,-28825548905040,-1152014586880,-932251861945,-109835166980,-111558504150,-81937436020,-72729900875,-72726505760,-68168435880,-273268207800],[28825548905040,0,33991607484,-3447867060,10481986416,7343183850,4908804756,2317925514,3110998008,4542927780,4002776820],[1152014586880,-33991607484,0,-3363926637,-1161602716,-413321150,-195540652,-72639583,18018904,-293024080,-2508509640],[932251861945,3447867060,3363926637,0,352572503,206046850,138302183,171156722,167405629,144642980,1745828385],[109835166980,-10481986416,1161602716,-352572503,0,-5545900,-23268484,-37768911,-34699892,11489920,-1446133380],[111558504150,-7343183850,413321150,-206046850,5545900,0,82033880,13357240,69357490,60161730,1422169650],[81937436020,-4908804756,195540652,-138302183,23268484,-82033880,0,-21444695,-57697260,-129509260,-1531689420],[72729900875,-2317925514,72639583,-171156722,37768911,-13357240,21444695,0,124890955,27577690,1641114615],[72726505760,-3110998008,-18018904,-167405629,34699892,-69357490,57697260,-124890955,0,-14057120,-1589199360],[68168435880,-4542927780,293024080,-144642980,-11489920,-60161730,129509260,-27577690,14057120,0,1150692480],[273268207800,-4002776820,2508509640,-1745828385,1446133380,-1422169650,1531689420,-1641114615,1589199360,-1150692480,0]]
private theorem rFin10_11 : checkFinTab 10 11 dFin10_11 Vtab10 LFin10_11 = true := rfl
private theorem certFin10_11 :
    ∃ D : ℤ, ∃ L : Fin 11 → Fin 11 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 10 ∧ i = Fin.last 10 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 11, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((11 - c.val + i.val).choose r.val : ℤ) * ((10 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 10 11 dFin10_11 Vtab10 LFin10_11 (by omega) (by omega) (by simp [dFin10_11])
    (fun d hd => (List.all_eq_true.mp hVtab10) d (List.mem_range.mpr (by omega))) rFin10_11
private def dFin10_12 : ℤ := 111105540000000
private def LFin10_12 : List (List ℤ) := [[0,-6046909034130,-232604756680,-215522926410,-18570852450,-17614261475,-18617867160,-13396262355,-6739638940,-10095776280,-46266431400],[6046909034130,0,8045629040,38833518,2085201648,1340381470,735843228,489618054,414553466,435656160,710742060],[232604756680,-8045629040,0,-671762460,-223119108,-65778390,-26198956,-6565990,2767488,-55752580,-395510920],[215522926410,-38833518,671762460,0,41027811,58278960,48322044,17995263,14638788,50098890,260412180],[18570852450,-2085201648,223119108,-41027811,0,-7314255,-698172,-193158,-7699914,-8467290,-180072540],[17614261475,-1340381470,65778390,-58278960,7314255,0,12632140,4035460,4973475,6409630,152840050],[18617867160,-735843228,26198956,-48322044,698172,-12632140,0,-10575120,-8162000,-11026140,-163456860],[13396262355,-489618054,6565990,-17995263,193158,-4035460,10575120,0,11194225,13803930,180965610],[6739638940,-414553466,-2767488,-14638788,7699914,-4973475,8162000,-11194225,0,-26429200,-195395200],[10095776280,-435656160,55752580,-50098890,8467290,-6409630,11026140,-13803930,26429200,0,196771680],[46266431400,-710742060,395510920,-260412180,180072540,-152840050,163456860,-180965610,195395200,-196771680,0]]
private theorem rFin10_12 : checkFinTab 10 12 dFin10_12 Vtab10 LFin10_12 = true := rfl
private theorem certFin10_12 :
    ∃ D : ℤ, ∃ L : Fin 11 → Fin 11 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 10 ∧ i = Fin.last 10 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 11, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((12 - c.val + i.val).choose r.val : ℤ) * ((10 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 10 12 dFin10_12 Vtab10 LFin10_12 (by omega) (by omega) (by simp [dFin10_12])
    (fun d hd => (List.all_eq_true.mp hVtab10) d (List.mem_range.mpr (by omega))) rFin10_12
private def dFin10_13 : ℤ := 1128148560000000
private def LFin10_13 : List (List ℤ) := [[0,-60236308600920,-2968223602760,-2181614864190,-150163948260,-199882379350,-153436627140,-104522762835,-59610577040,-61564728960,-454292937000],[60236308600920,0,186646543852,327364875,13343067108,11086429710,7248649260,3127078587,1081305152,2152880100,2115138060],[2968223602760,-186646543852,0,-2755571721,-2123687036,-906742070,-269496476,-98390407,-222125744,-655765040,-1633873640],[2181614864190,-327364875,2755571721,0,801139107,440945870,401324877,183039795,247685576,145379955,1373636565],[150163948260,-13343067108,2123687036,-801139107,0,-3223650,-40769232,-37971651,13552972,51400080,-1207034460],[199882379350,-11086429710,906742070,-440945870,3223650,0,25234890,11836365,31647910,5004410,1070703750],[153436627140,-7248649260,269496476,-401324877,40769232,-25234890,0,-106274235,-16991060,-42986760,-940647660],[104522762835,-3127078587,98390407,-183039795,37971651,-11836365,106274235,0,94813355,27382005,807574215],[59610577040,-1081305152,222125744,-247685576,-13552972,-31647910,16991060,-94813355,0,24018400,-652234240],[61564728960,-2152880100,655765040,-145379955,-51400080,-5004410,42986760,-27382005,-24018400,0,420759360],[454292937000,-2115138060,1633873640,-1373636565,1207034460,-1070703750,940647660,-807574215,652234240,-420759360,0]]
private theorem rFin10_13 : checkFinTab 10 13 dFin10_13 Vtab10 LFin10_13 = true := rfl
private theorem certFin10_13 :
    ∃ D : ℤ, ∃ L : Fin 11 → Fin 11 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 10 ∧ i = Fin.last 10 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 11, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((13 - c.val + i.val).choose r.val : ℤ) * ((10 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 10 13 dFin10_13 Vtab10 LFin10_13 (by omega) (by omega) (by simp [dFin10_13])
    (fun d hd => (List.all_eq_true.mp hVtab10) d (List.mem_range.mpr (by omega))) rFin10_13
private def dFin10_14 : ℤ := 1853386920000000
private def LFin10_14 : List (List ℤ) := [[0,-105140932789920,-3695571668630,-3624796945110,-306168627390,-305491782725,-189690849580,-123052780055,-76373786050,-100952611680,-374134093200],[105140932789920,0,247504492342,20839741080,21143182959,16961733140,10464129615,4989320181,1585495042,362826300,2245724460],[3695571668630,-247504492342,0,-3621112400,-2107997630,-879550445,-344894792,-181839468,-248546754,-629542820,-1701092960],[3624796945110,-20839741080,3621112400,0,1274449652,726554915,622260867,250132136,306078231,119985765,1448434155],[306168627390,-21143182959,2107997630,-1274449652,0,-63536455,-55734356,-46075755,-17438088,41014455,-1278541080],[305491782725,-16961733140,879550445,-726554915,63536455,0,83393065,-7738715,66223470,-18941345,1103358350],[189690849580,-10464129615,344894792,-622260867,55734356,-83393065,0,-106947230,-19549100,-19720975,-911960160],[123052780055,-4989320181,181839468,-250132136,46075755,7738715,106947230,0,76549760,-238070,726528285],[76373786050,-1585495042,248546754,-306078231,17438088,-66223470,19549100,-76549760,0,16580480,-558330080],[100952611680,-362826300,629542820,-119985765,-41014455,18941345,19720975,238070,-16580480,0,363696480],[374134093200,-2245724460,1701092960,-1448434155,1278541080,-1103358350,911960160,-726528285,558330080,-363696480,0]]
private theorem rFin10_14 : checkFinTab 10 14 dFin10_14 Vtab10 LFin10_14 = true := rfl
private theorem certFin10_14 :
    ∃ D : ℤ, ∃ L : Fin 11 → Fin 11 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 10 ∧ i = Fin.last 10 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 11, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((14 - c.val + i.val).choose r.val : ℤ) * ((10 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 10 14 dFin10_14 Vtab10 LFin10_14 (by omega) (by omega) (by simp [dFin10_14])
    (fun d hd => (List.all_eq_true.mp hVtab10) d (List.mem_range.mpr (by omega))) rFin10_14

private def V_11_0 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,10,45,120,210,252,210,120,45,10,1,0],[1,9,36,84,126,126,84,36,9,1,0,0],[1,8,28,56,70,56,28,8,1,0,0,0],[1,7,21,35,35,21,7,1,0,0,0,0],[1,6,15,20,15,6,1,0,0,0,0,0],[1,5,10,10,5,1,0,0,0,0,0,0],[1,4,6,4,1,0,0,0,0,0,0,0],[1,3,3,1,0,0,0,0,0,0,0,0],[1,2,1,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0]]
private def V_11_1 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,9,35,75,90,42,-42,-90,-75,-35,-9,-1],[1,7,18,12,-42,-126,-168,-132,-63,-17,-2,0],[1,5,4,-28,-98,-154,-140,-76,-23,-3,0,0],[1,3,-7,-49,-105,-119,-77,-27,-4,0,0,0],[1,1,-15,-55,-85,-69,-29,-5,0,0,0,0],[1,-1,-20,-50,-55,-29,-6,0,0,0,0,0],[1,-3,-22,-38,-27,-7,0,0,0,0,0,0],[1,-5,-21,-23,-8,0,0,0,0,0,0,0],[1,-7,-17,-9,0,0,0,0,0,0,0,0],[1,-9,-10,0,0,0,0,0,0,0,0,0],[1,-11,0,0,0,0,0,0,0,0,0,0]]
private def V_11_2 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,8,25,30,-30,-168,-294,-300,-195,-80,-19,-2],[1,5,1,-51,-174,-294,-294,-174,-51,1,5,1],[1,2,-17,-88,-182,-196,-98,8,37,18,3,0],[1,-1,-29,-91,-119,-49,49,71,34,6,0,0],[1,-4,-35,-70,-35,56,91,50,10,0,0,0],[1,-7,-35,-35,35,91,63,15,0,0,0,0],[1,-10,-29,4,71,70,21,0,0,0,0,0],[1,-13,-17,37,68,28,0,0,0,0,0,0],[1,-16,1,54,36,0,0,0,0,0,0,0],[1,-19,25,45,0,0,0,0,0,0,0,0],[1,-22,55,0,0,0,0,0,0,0,0,0]]
private def V_11_3 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,7,15,-15,-150,-378,-546,-510,-315,-125,-29,-3],[1,3,-15,-105,-270,-378,-294,-90,45,55,21,3],[1,-1,-35,-125,-190,-98,98,190,125,35,1,-1],[1,-5,-45,-95,-35,147,245,155,30,-10,-4,0],[1,-9,-45,-35,105,231,161,15,-30,-10,0,0],[1,-13,-35,35,175,161,7,-55,-20,0,0,0],[1,-17,-15,95,155,21,-77,-35,0,0,0,0],[1,-21,15,125,60,-84,-56,0,0,0,0,0],[1,-25,55,105,-60,-84,0,0,0,0,0,0],[1,-29,105,15,-120,0,0,0,0,0,0,0],[1,-33,165,-165,0,0,0,0,0,0,0,0]]
private def V_11_4 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,6,5,-60,-270,-588,-798,-720,-435,-170,-39,-4],[1,1,-30,-150,-330,-378,-168,120,225,145,46,6],[1,-4,-50,-140,-130,112,392,400,185,20,-14,-4],[1,-9,-55,-65,120,392,392,120,-65,-55,-9,1],[1,-14,-45,40,280,336,56,-160,-105,-10,5,0],[1,-19,-20,140,280,56,-224,-160,-5,15,0,0],[1,-24,20,200,120,-224,-224,0,35,0,0,0],[1,-29,75,185,-130,-294,-14,70,0,0,0,0],[1,-34,145,60,-330,-84,126,0,0,0,0,0],[1,-39,230,-210,-270,210,0,0,0,0,0,0],[1,-44,330,-660,330,0,0,0,0,0,0,0]]
private def V_11_5 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,5,-5,-105,-390,-798,-1050,-930,-555,-215,-49,-5],[1,-1,-44,-186,-354,-294,84,456,489,271,80,10],[1,-7,-62,-134,-10,406,728,568,161,-55,-50,-10],[1,-13,-59,-5,320,616,392,-104,-265,-115,-5,5],[1,-19,-35,145,440,280,-280,-440,-145,35,19,-1],[1,-25,10,260,280,-280,-560,-160,115,45,-6,0],[1,-31,76,284,-104,-616,-224,224,91,-21,0,0],[1,-37,163,161,-530,-406,322,182,-56,0,0,0],[1,-43,271,-165,-690,294,378,-126,0,0,0,0],[1,-49,400,-750,-150,798,-252,0,0,0,0,0],[1,-55,550,-1650,1650,-462,0,0,0,0,0,0]]
private def V_11_6 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,4,-15,-150,-510,-1008,-1302,-1140,-675,-260,-59,-6],[1,-3,-57,-213,-342,-126,462,918,837,433,123,15],[1,-10,-71,-108,162,756,1050,624,-3,-218,-115,-20],[1,-17,-57,81,540,756,168,-552,-549,-155,25,15],[1,-24,-15,270,540,0,-840,-720,-45,160,39,-6],[1,-31,55,375,120,-840,-840,120,375,55,-31,1],[1,-38,153,312,-552,-1008,168,672,63,-98,7,0],[1,-45,279,-3,-1098,-126,1050,126,-252,28,0,0],[1,-52,433,-654,-930,1344,462,-588,84,0,0,0],[1,-59,615,-1725,750,1638,-1302,210,0,0,0,0],[1,-66,825,-3300,4950,-2772,462,0,0,0,0,0]]
private def V_11_7 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,3,-25,-195,-630,-1218,-1554,-1350,-795,-305,-69,-7],[1,-5,-69,-231,-294,126,966,1506,1269,631,175,21],[1,-13,-77,-63,378,1134,1302,498,-363,-497,-217,-35],[1,-21,-49,189,756,756,-336,-1224,-861,-119,105,35],[1,-29,15,405,540,-540,-1560,-840,315,385,49,-21],[1,-37,115,465,-240,-1560,-840,840,735,-35,-91,7],[1,-45,251,249,-1224,-1176,1176,1224,-249,-251,45,-1],[1,-53,423,-363,-1722,882,2058,-498,-612,172,-8,0],[1,-61,631,-1491,-714,3234,-294,-1506,516,-36,0,0],[1,-69,875,-3255,3150,2058,-3822,1350,-120,0,0,0],[1,-77,1155,-5775,11550,-9702,3234,-330,0,0,0,0]]
private def V_11_8 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,2,-35,-240,-750,-1428,-1806,-1560,-915,-350,-79,-8],[1,-7,-80,-240,-210,462,1596,2220,1785,865,236,28],[1,-16,-80,0,630,1512,1428,120,-975,-920,-364,-56],[1,-25,-35,315,945,567,-1155,-2085,-1110,70,266,70],[1,-34,55,540,405,-1350,-2325,-600,1050,700,14,-56],[1,-43,190,510,-825,-2325,-300,2100,1050,-350,-196,28],[1,-52,370,60,-2085,-840,2940,1560,-1110,-440,164,-8],[1,-61,595,-975,-2220,2940,2940,-2220,-975,595,-61,1],[1,-70,865,-2760,420,5880,-2940,-2640,1785,-270,9,0],[1,-79,1180,-5460,7980,588,-8232,4920,-915,45,0,0],[1,-88,1540,-9240,23100,-25872,12936,-2640,165,0,0,0]]
private def V_11_9 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,1,-45,-285,-870,-1638,-2058,-1770,-1035,-395,-89,-9],[1,-9,-90,-240,-90,882,2352,3060,2385,1135,306,36],[1,-19,-80,80,910,1862,1372,-580,-1895,-1515,-564,-84],[1,-29,-15,455,1085,147,-2303,-3065,-1170,510,546,126],[1,-39,105,665,105,-2415,-2975,225,2250,1050,-126,-126],[1,-49,280,490,-1645,-2975,1050,3900,1050,-1050,-336,84],[1,-59,510,-290,-3065,315,5460,1140,-2790,-510,444,-36],[1,-69,795,-1895,-2340,6300,2940,-5580,-855,1515,-261,9],[1,-79,1135,-4545,3060,8820,-8820,-3060,4545,-1135,79,-1],[1,-89,1530,-8460,16380,-5292,-14112,13320,-3915,395,-10,0],[1,-99,1980,-13860,41580,-58212,38808,-11880,1485,-55,0,0]]
private def V_11_10 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,0,-55,-330,-990,-1848,-2310,-1980,-1155,-440,-99,-10],[1,-11,-99,-231,66,1386,3234,4026,3069,1441,385,45],[1,-22,-77,176,1210,2156,1078,-1672,-3179,-2310,-825,-120],[1,-33,11,605,1155,-539,-3773,-4059,-880,1320,990,210],[1,-44,165,770,-385,-3696,-3311,1870,3960,1320,-462,-252],[1,-55,385,385,-2695,-3311,3465,6105,330,-2310,-462,210],[1,-66,671,-836,-4059,2618,8547,-792,-5478,-132,990,-120],[1,-77,1023,-3179,-1760,11088,924,-10956,693,3135,-825,45],[1,-88,1441,-6930,7920,11088,-19404,-792,9405,-3520,385,-10],[1,-99,1925,-12375,29700,-19404,-19404,29700,-12375,1925,-99,1],[1,-110,2475,-19800,69300,-116424,97020,-39600,7425,-550,11,0]]
private def V_11_11 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-1,-65,-375,-1110,-2058,-2562,-2190,-1275,-485,-109,-11],[1,-13,-107,-213,258,1974,4242,5118,3837,1783,473,55],[1,-25,-71,287,1522,2366,490,-3226,-4883,-3333,-1155,-165],[1,-37,43,761,1135,-1519,-5537,-4927,-44,2640,1650,330],[1,-49,235,845,-1085,-5131,-3101,4565,6160,1320,-1122,-462],[1,-61,505,175,-3955,-3101,7161,8415,-1650,-4290,-462,462],[1,-73,853,-1613,-4927,6391,11781,-5181,-9174,1254,1914,-330],[1,-85,1279,-4883,-88,17248,-4620,-18348,5181,5511,-2145,165],[1,-97,1783,-9999,15840,11088,-36036,7524,16533,-8965,1375,-55],[1,-109,2365,-17325,49500,-47124,-19404,57420,-32175,6875,-539,11],[1,-121,3025,-27225,108900,-213444,213444,-108900,27225,-3025,121,-1]]
private def V_11_12 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-2,-75,-420,-1230,-2268,-2814,-2400,-1395,-530,-119,-12],[1,-15,-114,-186,486,2646,5376,6336,4689,2161,570,66],[1,-28,-62,412,1838,2464,-448,-5312,-7063,-4612,-1562,-220],[1,-41,81,919,1006,-2814,-7546,-5494,1569,4631,2585,495],[1,-54,315,880,-2010,-6636,-2086,8520,8745,770,-2277,-792],[1,-67,640,-160,-5390,-2086,12292,10340,-5555,-7095,-132,924],[1,-80,1056,-2656,-5494,11928,14476,-13112,-13563,4488,3300,-792],[1,-93,1563,-7063,3138,24486,-15554,-27126,14751,8349,-4851,495],[1,-106,2161,-13836,27786,6468,-59598,26928,25047,-19822,4015,-220],[1,-119,2850,-23430,77550,-95634,-5544,99000,-72765,20075,-2134,66],[1,-132,3630,-36300,163350,-365904,426888,-261360,81675,-12100,726,-12]]
private def V_11_13 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-3,-85,-465,-1350,-2478,-3066,-2610,-1515,-575,-129,-13],[1,-17,-120,-150,750,3402,6636,7680,5625,2575,676,78],[1,-31,-50,550,2150,2422,-1792,-8000,-9775,-6175,-2054,-286],[1,-45,125,1075,750,-4438,-9730,-5550,4225,7475,3861,715],[1,-59,405,865,-3170,-8106,14,13910,11505,-715,-4147,-1287],[1,-73,790,-640,-6950,14,18928,11180,-12155,-10725,858,1716],[1,-87,1280,-4000,-5550,19474,15652,-25740,-17875,10725,5148,-1716],[1,-101,1875,-9775,8450,32214,-34034,-35750,32175,10725,-9867,1287],[1,-115,2575,-18525,44850,-6006,-90090,64350,32175,-39325,10153,-715],[1,-129,3380,-30810,115830,-174174,36036,154440,-148005,50765,-6864,286],[1,-143,4290,-47190,235950,-594594,792792,-566280,212355,-39325,3146,-78]]
private def V_11_14 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-4,-95,-510,-1470,-2688,-3318,-2820,-1635,-620,-139,-14],[1,-19,-125,-105,1050,4242,8022,9150,6645,3025,791,91],[1,-34,-35,700,2450,2212,-3598,-11360,-13075,-8050,-2639,-364],[1,-49,175,1225,350,-6398,-11998,-4850,8225,11375,5551,1001],[1,-64,505,790,-4570,-9416,3494,20860,14105,-3640,-7007,-2002],[1,-79,955,-1285,-8570,3494,27034,10010,-22295,-15015,3003,3003],[1,-94,1525,-5680,-4850,29204,14014,-44200,-20735,21450,7293,-3432],[1,-109,2215,-13075,16450,39494,-62426,-41470,60775,10725,-18447,3003],[1,-124,3025,-24150,68250,-30576,-126126,128700,32175,-71500,23023,-2002],[1,-139,3955,-39585,166530,-294294,126126,218790,-276705,115115,-19019,1001],[1,-154,5005,-60060,330330,-924924,1387386,-1132560,495495,-110110,11011,-364]]
private def V_11_15 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-5,-105,-555,-1590,-2898,-3570,-3030,-1755,-665,-149,-15],[1,-21,-129,-51,1386,5166,9534,10746,7749,3511,915,105],[1,-37,-17,861,2730,1806,-5922,-15462,-17019,-10265,-3325,-455],[1,-53,231,1365,-210,-8694,-14238,-3114,13905,16555,7735,1365],[1,-69,615,645,-6210,-10422,8658,29430,16065,-8645,-11193,-3003],[1,-85,1135,-2115,-10170,8658,36450,5670,-36855,-19565,7007,5005],[1,-101,1791,-7731,-3114,41202,7938,-69498,-20007,38467,9295,-6435],[1,-117,2583,-17019,27810,44982,-103194,-40014,104247,5005,-32175,6435],[1,-133,3511,-30795,99330,-72618,-164346,230802,15015,-120835,47905,-5005],[1,-149,4575,-49875,232050,-470106,294294,278850,-482625,239525,-47047,3003],[1,-165,5775,-75075,450450,-1387386,2312310,-2123550,1061775,-275275,33033,-1365]]
private def V_11_16 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-6,-115,-600,-1710,-3108,-3822,-3240,-1875,-710,-159,-16],[1,-23,-132,12,1758,6174,11172,12468,8937,4033,1048,120],[1,-40,4,1032,2982,1176,-8820,-20376,-21663,-12848,-4120,-560],[1,-57,293,1491,-945,-11319,-16317,-27,21636,23260,10500,1820],[1,-74,735,420,-8085,-10962,15813,39600,16740,-16520,-17108,-4368],[1,-91,1330,-3150,-11655,15813,46872,-3240,-56700,-23660,13832,8008],[1,-108,2078,-10188,-27,55440,-4536,-102384,-12636,63856,10296,-11440],[1,-125,2979,-21663,43272,46872,-158760,-25272,166374,-11726,-52910,12870],[1,-142,4033,-38544,139560,-138768,-198744,383136,-35178,-191620,92950,-11440],[1,-159,5240,-61800,315000,-718536,580944,308880,-793650,464750,-106392,8008],[1,-176,6600,-92400,600600,-2018016,3699696,-3775200,2123550,-629200,88088,-4368]]
private def V_11_17 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-7,-125,-645,-1830,-3318,-4074,-3450,-1995,-755,-169,-17],[1,-25,-134,84,2166,7266,12936,14316,10209,4591,1190,136],[1,-43,28,1212,3198,294,-12348,-26172,-27063,-15827,-5032,-680],[1,-61,361,1599,-1869,-14259,-18081,4761,31824,31756,13940,2380],[1,-79,865,105,-10185,-10857,25263,51255,15300,-28220,-25228,-6188],[1,-97,1540,-4410,-12915,25263,57834,-18360,-82620,-26180,24752,12376],[1,-115,2386,-13086,4761,71757,-25704,-143208,5508,99892,8840,-19448],[1,-133,3403,-27063,63648,42840,-231336,11016,250614,-47294,-82654,24310],[1,-151,4591,-47481,190536,-237048,-219912,599352,-141882,-286858,170170,-24310],[1,-169,5950,-75480,418200,-1059576,1039584,265200,-1239810,850850,-223652,19448],[1,-187,7480,-112200,785400,-2858856,5717712,-6417840,4011150,-1337050,213928,-12376]]
private def V_11_18 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-8,-135,-690,-1950,-3528,-4326,-3660,-2115,-800,-179,-18],[1,-27,-135,165,2610,8442,14826,16290,11565,5185,1341,153],[1,-46,55,1400,3370,-868,-16562,-32920,-33275,-19230,-6069,-816],[1,-65,435,1685,-2995,-17493,-19355,11635,44910,42330,18156,3060],[1,-84,1005,-310,-12495,-9912,37303,64170,10710,-44880,-36108,-8568],[1,-103,1765,-5915,-13825,37303,68691,-41565,-115260,-25500,41412,18564],[1,-122,2715,-16460,11635,89838,-58191,-191760,39780,148920,2652,-31824],[1,-141,3855,-33275,89820,29988,-322728,79560,359550,-112710,-123318,43758],[1,-160,5185,-57690,253980,-376992,-214200,893520,-338130,-406640,296582,-48620],[1,-179,6705,-91035,544680,-1516536,1739304,79560,-1849770,1482910,-442442,43758],[1,-198,8415,-134640,1009800,-3958416,8576568,-10501920,7220070,-2674100,481338,-31824]]
private def V_11_19 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-9,-145,-735,-2070,-3738,-4578,-3870,-2235,-845,-189,-19],[1,-29,-135,255,3090,9702,16842,18390,13005,5815,1501,171],[1,-49,85,1595,3490,-2338,-21518,-40690,-40355,-23085,-7239,-969],[1,-69,515,1745,-4335,-20993,-19943,21015,61370,55290,23256,3876],[1,-89,1155,-835,-14995,-7917,52213,77995,1710,-67830,-50388,-11628],[1,-109,2005,-7685,-14245,52213,78603,-74955,-155040,-19380,65892,27132],[1,-129,3065,-20345,21015,109193,-104937,-247095,96900,213180,-11628,-50388],[1,-149,4335,-40355,122740,4788,-434112,193800,494190,-222870,-176358,75582],[1,-169,5815,-69255,331740,-569772,-162792,1279080,-668610,-545870,495482,-92378],[1,-189,7505,-108585,697680,-2116296,2767464,-348840,-2645370,2477410,-831402,92378],[1,-209,9405,-159885,1279080,-5372136,12534984,-16628040,12471030,-5080790,1016158,-75582]]
private def V_11_20 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-10,-155,-780,-2190,-3948,-4830,-4080,-2355,-890,-199,-20],[1,-31,-134,354,3606,11046,18984,20616,14529,6481,1670,190],[1,-52,118,1796,3550,-4144,-27272,-49552,-48359,-27420,-8550,-1140],[1,-73,601,1775,-5900,-24724,-19628,33356,81715,70965,29355,4845],[1,-94,1315,-1480,-17660,-4648,70252,92240,-13205,-98610,-68799,-15504],[1,-115,2260,-9740,-14020,70252,86520,-120840,-202065,-4845,100776,38760],[1,-136,3436,-24776,33356,129136,-169176,-307344,185079,294576,-38760,-77520],[1,-157,4843,-48359,163430,-36974,-565782,370158,653106,-397290,-242250,125970],[1,-178,6481,-82260,425790,-828324,-40698,1767456,-1191870,-691220,797810,-167960],[1,-199,8350,-128250,880650,-2889558,4232592,-1162800,-3633750,3989050,-1494844,184756],[1,-220,10450,-188100,1598850,-7162848,17907120,-25581600,20785050,-9237800,2032316,-167960]]
private def V_11_21 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-11,-165,-825,-2310,-4158,-5082,-4290,-2475,-935,-209,-21],[1,-33,-132,462,4158,12474,21252,22968,16137,7183,1848,210],[1,-55,154,2002,3542,-6314,-33880,-59576,-57343,-32263,-10010,-1330],[1,-77,693,1771,-7700,-28644,-18172,49148,106491,89705,36575,5985],[1,-99,1485,-2255,-20460,132,91652,106260,-35805,-138985,-92169,-20349],[1,-121,2530,-12100,-12980,91652,91168,-181720,-256025,21945,149226,54264],[1,-143,3828,-29788,49148,148764,-254408,-369512,314127,394383,-85272,-116280],[1,-165,5379,-57343,212982,-100254,-716870,628254,831402,-660858,-319770,203490],[1,-187,7183,-96789,538230,-1167474,184338,2366298,-1982574,-817190,1243550,-293930],[1,-209,9240,-150150,1097250,-3871098,6267492,-2558160,-4796550,6217750,-2586584,352716],[1,-231,11550,-219450,1975050,-9401238,25069968,-38372400,33575850,-16166150,3879876,-352716]]
private def V_11_22 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-12,-175,-870,-2430,-4368,-5334,-4500,-2595,-980,-219,-22],[1,-35,-129,579,4746,13986,23646,25446,17829,7921,2035,231],[1,-58,193,2212,3458,-8876,-41398,-70832,-67363,-37642,-11627,-1540],[1,-81,791,1729,-9744,-32704,-15316,68916,136279,111881,45045,7315],[1,-104,1665,-3170,-23360,6672,116612,119240,-68145,-190960,-121429,-26334],[1,-127,2815,-14785,-10940,116612,91036,-260260,-316085,65835,215061,74613],[1,-150,4241,-35416,68916,166936,-364364,-429264,495539,512886,-159885,-170544],[1,-173,5943,-67363,272558,-190806,-885038,991078,1019502,-1044582,-405042,319770],[1,-196,7921,-112926,671286,-1604064,553014,3077316,-3133746,-881144,1883090,-497420],[1,-219,10175,-174405,1351350,-5100018,9032562,-4796550,-6075630,9415450,-4327554,646646],[1,-242,12705,-254100,2413950,-12166308,34471206,-56279520,52762050,-27358100,7113106,-705432]]
private def V_11_23 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-13,-185,-915,-2550,-4578,-5586,-4710,-2715,-1025,-229,-23],[1,-37,-125,705,5370,15582,26166,28050,19605,8695,2231,253],[1,-61,235,2425,3290,-11858,-49882,-83390,-78475,-43585,-13409,-1771],[1,-85,895,1645,-12040,-36848,-10780,93220,171695,137885,54901,8855],[1,-109,1855,-4235,-26320,15232,145292,130180,-112585,-256795,-157619,-33649],[1,-133,3115,-17815,-7700,145292,84364,-359260,-380765,132825,302841,100947],[1,-157,4675,-41695,93220,182252,-502964,-480700,742555,648945,-273999,-245157],[1,-181,6535,-78475,343390,-315238,-1066142,1485110,1201750,-1586310,-490314,490314],[1,-205,8695,-130755,827310,-2157078,1115730,3893670,-4758930,-817190,2778446,-817190],[1,-229,11155,-201135,1647030,-6619998,12719322,-8219970,-7354710,13892230,-7027834,1144066],[1,-253,13915,-292215,2922150,-15545838,46637514,-80901810,80901810,-44945450,12584726,-1352078]]
private def V_11_24 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-14,-195,-960,-2670,-4788,-5838,-4920,-2835,-1070,-239,-24],[1,-39,-120,840,6030,17262,28812,30780,21465,9505,2436,276],[1,-64,280,2640,3030,-15288,-59388,-97320,-90735,-50120,-15364,-2024],[1,-89,1005,1515,-14595,-41013,-4263,122655,213390,168130,66286,10626],[1,-114,2055,-5460,-29295,26082,177807,137880,-171810,-339020,-201894,-42504],[1,-139,3430,-21210,-3045,177807,69132,-481620,-447810,230230,417956,134596],[1,-164,5130,-48660,122655,193032,-674268,-516120,1070190,799480,-442244,-346104],[1,-189,7155,-90735,426780,-481068,-1253868,2140380,1354815,-2331395,-562419,735471],[1,-214,9505,-150360,1008780,-2847768,1933932,4796880,-6994185,-528770,4004231,-1307504],[1,-239,12180,-230460,1988580,-8479548,17554152,-13267320,-8436285,20021155,-11113784,1961256],[1,-264,15180,-333960,3506580,-19636848,62183352,-114214320,121352715,-71912720,21573816,-2496144]]
private def V_11_25 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-15,-205,-1005,-2790,-4998,-6090,-5130,-2955,-1115,-249,-25],[1,-41,-114,984,6726,19026,31584,33636,23409,10351,2650,300],[1,-67,328,2856,2670,-19194,-69972,-112692,-104199,-57275,-17500,-2300],[1,-93,1121,1335,-17415,-45129,4557,157851,262050,203050,79350,12650],[1,-119,2265,-6855,-32235,39501,214221,140925,-248850,-440450,-255530,-53130],[1,-145,3760,-24990,3255,214221,43050,-630300,-514050,366850,566720,177100],[1,-171,5606,-56346,157851,197295,-882420,-525780,1495230,958870,-683100,-480700],[1,-197,7803,-104199,524100,-696780,-1439340,2990460,1445895,-3333275,-600875,1081575],[1,-223,10351,-171825,1218300,-3699780,3081540,5753220,-9999825,120175,5648225,-2042975],[1,-249,13250,-262500,2380500,-10732260,23802240,-20493000,-9013125,28241125,-17160990,3268760],[1,-275,16500,-379500,4174500,-24546060,81820200,-158631000,178459875,-112363625,35956360,-4457400]]
private def V_11_26 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-16,-215,-1050,-2910,-5208,-6342,-5340,-3075,-1160,-259,-26],[1,-43,-107,1137,7458,20874,34482,36618,25437,11233,2873,325],[1,-70,379,3072,2202,-23604,-81690,-129576,-118923,-65078,-19825,-2600],[1,-97,1243,1101,-20505,-49119,16023,199473,318396,243100,94250,14950],[1,-124,2485,-8430,-35085,55776,254541,137670,-347100,-564200,-319930,-65780],[1,-151,4105,-29175,11445,254541,3549,-808275,-575250,553150,756470,230230],[1,-178,6103,-64788,199473,192738,-1131585,-497640,2036190,1118260,-1019590,-657800],[1,-205,8479,-118923,636792,-971880,-1610700,4072380,1430715,-4653935,-575575,1562275],[1,-232,11233,-195234,1458600,-4739280,4646460,6709560,-13961805,1315600,7811375,-3124550],[1,-259,14365,-297375,2827500,-13437060,31771740,-30587700,-8633625,39056875,-25933765,5311735],[1,-286,17875,-429000,4933500,-30390360,106366260,-217074000,257775375,-171850250,58429085,-7726160]]
private def V_11_27 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-17,-225,-1095,-3030,-5418,-6594,-5550,-3195,-1205,-269,-27],[1,-45,-99,1299,8226,22806,37506,39726,27549,12151,3105,351],[1,-73,433,3287,1618,-28546,-94598,-148042,-134963,-73557,-22347,-2925],[1,-101,1371,809,-23869,-52899,30499,248221,383184,288756,111150,17550],[1,-129,2715,-10195,-37785,75201,298711,126225,-470340,-713700,-396630,-80730],[1,-157,4465,-33785,21785,298711,-52227,-1018485,-625950,801450,995670,296010],[1,-185,6621,-74021,248221,176715,-1425879,-417105,2713230,1264770,-1480050,-888030],[1,-213,9183,-134963,766368,-1316952,-1752660,5426460,1251315,-6364215,-444015,2220075],[1,-241,12151,-220671,1732536,-5995080,6732180,7588620,-19092645,3305445,10607025,-4686825],[1,-269,15525,-335205,3334500,-16658460,41818140,-44401500,-6660225,53035125,-38431965,8436285],[1,-297,19305,-482625,5791500,-37297260,136756620,-293049900,366312375,-257775375,92799135,-13037895]]
private def V_11_28 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-18,-235,-1140,-3150,-5628,-6846,-5760,-3315,-1250,-279,-28],[1,-47,-90,1470,9030,24822,40656,42960,29745,13105,3346,378],[1,-76,490,3500,910,-34048,-108752,-168160,-152375,-82740,-25074,-3276],[1,-105,1505,455,-27510,-56378,48370,304830,457205,340515,130221,20475],[1,-134,2955,-12160,-40270,98076,346606,104440,-622755,-892710,-487305,-98280],[1,-163,4840,-38840,34550,346606,-127428,-1263780,-659295,1126125,1294020,376740],[1,-192,7160,-84080,304830,146216,-1769292,-266760,3548025,1380600,-2098980,-1184040],[1,-221,9915,-152375,914410,-1743714,-1846026,7096050,833625,-8543925,-148005,3108105],[1,-250,13105,-248220,2043090,-7498764,9459450,8283600,-25631775,6413550,14159145,-6906900],[1,-279,16730,-376110,3906630,-20466810,54348840,-62969400,-2220075,70795725,-55945890,13123110],[1,-308,20790,-540540,6756750,-45405360,174053880,-390733200,512837325,-379879500,144354210,-21474180]]
private def V_11_29 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-19,-245,-1185,-3270,-5838,-7098,-5970,-3435,-1295,-289,-29],[1,-49,-80,1650,9870,26922,43932,46320,32025,14095,3596,406],[1,-79,550,3710,70,-40138,-124208,-190000,-171215,-92655,-28014,-3654],[1,-109,1645,35,-31430,-59458,70042,370070,541285,398895,151641,23751],[1,-139,3205,-14335,-42470,124706,398026,69890,-808955,-1105335,-593775,-118755],[1,-169,5230,-44360,50030,398026,-225504,-1546860,-666855,1543815,1662570,475020],[1,-199,7720,-95000,370070,97846,-2165604,-26100,4563585,1442025,-2917980,-1560780],[1,-229,10675,-171215,1082570,-2265074,-1867194,9127170,84825,-11281725,390195,4292145],[1,-259,14095,-277965,2393370,-9284814,12968046,8652150,-33845175,11055525,18599295,-10015005],[1,-289,17980,-420210,4549230,-24938550,69827940,-87539400,5852925,92996475,-80120040,20030010],[1,-319,22330,-602910,7837830,-54864810,219459240,-515057400,708203925,-550825275,220330110,-34597290]]
private def V_11_30 : List (List ℤ) := [[1,11,55,165,330,462,462,330,165,55,11,1],[1,-20,-255,-1230,-3390,-6048,-7350,-6180,-3555,-1340,-299,-30],[1,-51,-69,1839,10746,29106,47334,49806,34389,15121,3855,435],[1,-82,613,3916,-910,-46844,-141022,-213632,-191539,-103330,-31175,-4060],[1,-113,1791,-455,-35630,-62034,95942,444746,636285,464435,175595,27405],[1,-144,3465,-16730,-44310,155400,452690,19860,-1033995,-1356040,-718011,-142506],[1,-175,5635,-50365,68530,452690,-350210,-1870210,-638435,2073645,2113839,593775],[1,-206,8301,-106816,444746,27804,-2618294,328744,5784021,1418274,-3986775,-2035800],[1,-237,11463,-191539,1272570,-2895186,-1787618,11568042,-1109511,-14674725,1272375,5852925],[1,-268,15121,-309990,2786610,-11390736,17418618,8509644,-44024175,17756700,24062025,-14307150],[1,-299,19275,-467625,5267850,-30156462,88781238,-119603250,19085625,120310125,-113026485,30045015],[1,-330,23925,-669900,9043650,-65837772,274324050,-671814000,965732625,-786893250,330495165,-54627300]]
private def Vtab11 : ℕ → List (List ℤ)
  | 0 => V_11_0
  | 1 => V_11_1
  | 2 => V_11_2
  | 3 => V_11_3
  | 4 => V_11_4
  | 5 => V_11_5
  | 6 => V_11_6
  | 7 => V_11_7
  | 8 => V_11_8
  | 9 => V_11_9
  | 10 => V_11_10
  | 11 => V_11_11
  | 12 => V_11_12
  | 13 => V_11_13
  | 14 => V_11_14
  | 15 => V_11_15
  | 16 => V_11_16
  | 17 => V_11_17
  | 18 => V_11_18
  | 19 => V_11_19
  | 20 => V_11_20
  | 21 => V_11_21
  | 22 => V_11_22
  | 23 => V_11_23
  | 24 => V_11_24
  | 25 => V_11_25
  | 26 => V_11_26
  | 27 => V_11_27
  | 28 => V_11_28
  | 29 => V_11_29
  | 30 => V_11_30
  | _ => []
private theorem hVtab11 : ((List.range 31).all fun d => checkVMat 11 d (Vtab11 d)) = true := rfl
private def dFin11_11 : ℤ := 14665931280000000
private def LFin11_11 : List (List ℤ) := [[0,-658057279610250,-41562426636120,-17704174252210,-553807688595,-1870288674575,-1193539152175,-1089017256615,-1103156304410,-1229044209840,-629570761050,-6014799667800],[658057279610250,0,945908422530,-191738088760,145150365130,86440904300,79252472450,33339032740,16812865250,55663747440,37218200250,83209858200],[41562426636120,-945908422530,0,-79477024674,-28814606145,-11444151045,-4839329805,-2178257085,452599134,-1628361120,-11491731930,-45160524360],[17704174252210,191738088760,79477024674,0,3015135914,2516606660,1616112290,1293941980,1265761538,634647680,1570992290,26171692680],[553807688595,-145150365130,28814606145,-3015135914,0,-96897695,-73976630,121560145,86816269,179455980,667036195,-19385769060],[1870288674575,-86440904300,11444151045,-2516606660,96897695,0,461115125,424352440,178892655,579165340,61699925,19195026900],[1193539152175,-79252472450,4839329805,-1616112290,73976630,-461115125,0,-170471765,-93011855,-318222940,-872671225,-21241607100],[1089017256615,-33339032740,2178257085,-1293941980,-121560145,-424352440,170471765,0,160563095,281133300,603489565,22417518060],[1103156304410,-16812865250,-452599134,-1265761538,-86816269,-178892655,93011855,-160563095,0,-575815520,445921280,-20864635680],[1229044209840,-55663747440,1628361120,-634647680,-179455980,-579165340,318222940,-281133300,575815520,0,-1215920160,15974703360],[629570761050,-37218200250,11491731930,-1570992290,-667036195,-61699925,872671225,-603489565,-445921280,1215920160,0,-8389332000],[6014799667800,-83209858200,45160524360,-26171692680,19385769060,-19195026900,21241607100,-22417518060,20864635680,-15974703360,8389332000,0]]
private theorem rFin11_11 : checkFinTab 11 11 dFin11_11 Vtab11 LFin11_11 = true := rfl
private theorem certFin11_11 :
    ∃ D : ℤ, ∃ L : Fin 12 → Fin 12 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 11 ∧ i = Fin.last 11 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 12, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((11 - c.val + i.val).choose r.val : ℤ) * ((11 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 11 11 dFin11_11 Vtab11 LFin11_11 (by omega) (by omega) (by simp [dFin11_11])
    (fun d hd => (List.all_eq_true.mp hVtab11) d (List.mem_range.mpr (by omega))) rFin11_11
private def dFin11_12 : ℤ := 13443770340000000
private def LFin11_12 : List (List ℤ) := [[0,-630299412866250,-25928721727050,-19626027966530,-1106291490665,-1048942701375,-1148857546625,-1002340424105,-640754885250,-359987832060,-597469660200,-2774189464200],[630299412866250,0,653697485820,-94011444680,140955275300,81202065100,53510642650,29512261760,18133891030,21170680920,39275334000,51354639000],[25928721727050,-653697485820,0,-57606433704,-16677779832,-4257123570,-2348094450,-1664605038,-270800406,609254340,-3551698080,-29261894760],[19626027966530,94011444680,57606433704,0,2026911474,2776495140,2193018040,1345519540,772797138,555362800,2710740760,16387307160],[1106291490665,-140955275300,16677779832,-2026911474,0,-141704965,-77439185,20003273,-63057421,-179110610,-486279010,-10225075980],[1048942701375,-81202065100,4257123570,-2776495140,141704965,0,291425700,229082360,97365195,373813860,-100408250,8533457100],[1148857546625,-53510642650,2348094450,-2193018040,77439185,-291425700,0,-210510240,-313690035,-309978170,-620472950,-9334762500],[1002340424105,-29512261760,1664605038,-1345519540,-20003273,-229082360,210510240,0,244119925,255152800,512498210,10915360260],[640754885250,-18133891030,270800406,-772797138,63057421,-97365195,313690035,-244119925,0,-479571120,-431305280,-11825674560],[359987832060,-21170680920,-609254340,-555362800,179110610,-373813860,309978170,-255152800,479571120,0,1045139760,10880185680],[597469660200,-39275334000,3551698080,-2710740760,486279010,100408250,620472950,-512498210,431305280,-1045139760,0,-7157430000],[2774189464200,-51354639000,29261894760,-16387307160,10225075980,-8533457100,9334762500,-10915360260,11825674560,-10880185680,7157430000,0]]
private theorem rFin11_12 : checkFinTab 11 12 dFin11_12 Vtab11 LFin11_12 = true := rfl
private theorem certFin11_12 :
    ∃ D : ℤ, ∃ L : Fin 12 → Fin 12 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 11 ∧ i = Fin.last 11 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 12, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((12 - c.val + i.val).choose r.val : ℤ) * ((11 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 11 12 dFin11_12 Vtab11 LFin11_12 (by omega) (by omega) (by simp [dFin11_12])
    (fun d hd => (List.all_eq_true.mp hVtab11) d (List.mem_range.mpr (by omega))) rFin11_12
private def dFin11_13 : ℤ := 570843171360000000
private def LFin11_13 : List (List ℤ) := [[0,-29334038081829000,-951048773250645,-743310081658940,-47950901475970,-48028027882100,-42025652501400,-32910080394540,-21950987458980,-15447122527980,-30456387489375,-119457170771400],[29334038081829000,0,21700228066245,2903605065580,5033722452500,3371121229450,2120397591750,1170622303710,660413793780,533325873900,721599206175,2572293969000],[951048773250645,-21700228066245,0,-3021110770617,-365945831211,-20971807335,-97135866375,-125844369261,8221751820,89891491740,-11474203455,-1105087467960],[743310081658940,-2903605065580,3021110770617,0,53944773350,95918757560,68153467400,31624854248,13966579140,27982263460,108731820415,429314681880],[47950901475970,-5033722452500,365945831211,-53944773350,0,1635480740,-968101775,-7119584846,-3568994940,-6502724650,-24374498275,-204334634700],[48028027882100,-3371121229450,20971807335,-95918757560,-1635480740,0,3772253075,3984672110,4379795580,8335609330,7686066775,190883900700],[42025652501400,-2120397591750,97135866375,-68153467400,968101775,-3772253075,0,-8840736015,-5508606180,-12337011750,-7827003225,-235492816500],[32910080394540,-1170622303710,125844369261,-31624854248,7119584846,-3984672110,8840736015,0,7968843540,5570829390,14861850885,254901693060],[21950987458980,-660413793780,-8221751820,-13966579140,3568994940,-4379795580,5508606180,-7968843540,0,-14848916880,-25010107920,-220477027680],[15447122527980,-533325873900,-89891491740,-27982263460,6502724650,-8335609330,12337011750,-5570829390,14848916880,0,38288965680,142627716000],[30456387489375,-721599206175,11474203455,-108731820415,24374498275,-7686066775,7827003225,-14861850885,25010107920,-38288965680,0,-55221264000],[119457170771400,-2572293969000,1105087467960,-429314681880,204334634700,-190883900700,235492816500,-254901693060,220477027680,-142627716000,55221264000,0]]
private theorem rFin11_13 : checkFinTab 11 13 dFin11_13 Vtab11 LFin11_13 = true := rfl
private theorem certFin11_13 :
    ∃ D : ℤ, ∃ L : Fin 12 → Fin 12 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 11 ∧ i = Fin.last 11 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 12, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((13 - c.val + i.val).choose r.val : ℤ) * ((11 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 11 13 dFin11_13 Vtab11 LFin11_13 (by omega) (by omega) (by simp [dFin11_13])
    (fun d hd => (List.all_eq_true.mp hVtab11) d (List.mem_range.mpr (by omega))) rFin11_13
private def dFin11_14 : ℤ := 20387256120000000
private def LFin11_14 : List (List ℤ) := [[0,-923312648921370,-50423574212205,-30525500456110,-1634188257985,-1768918310700,-1393446465150,-975420090380,-458322219710,-220084529040,-607394245455,-4220391483000],[923312648921370,0,3029880231045,-127311632610,115848763395,102055403700,52234063400,21170216110,9988902860,8107135590,7432431255,26880877800],[50423574212205,-3029880231045,0,-33577270737,-15308468913,-7534421790,-4368848220,-2467724556,-511047582,21656820,-1808170515,-12030331320],[30525500456110,127311632610,33577270737,0,6021371583,3717332730,2363537340,1393022436,941338436,698133170,1093630395,7840648200],[1634188257985,-115848763395,15308468913,-6021371583,0,-186071230,-26819750,-296939828,48897808,-53724940,118946460,-6011328540],[1768918310700,-102055403700,7534421790,-3717332730,186071230,0,-14540100,62081170,135194250,107968710,-36915900,5661886800],[1393446465150,-52234063400,4368848220,-2363537340,26819750,14540100,0,-311019820,-126444470,-164198160,-11933800,-4890329700],[975420090380,-21170216110,2467724556,-1393022436,296939828,-62081170,311019820,0,265123040,75753790,117508720,3709529880],[458322219710,-9988902860,511047582,-941338436,-48897808,-135194250,126444470,-265123040,0,-229163480,61169360,-2783354280],[220084529040,-8107135590,-21656820,-698133170,53724940,-107968710,164198160,-75753790,229163480,0,95203080,2044843920],[607394245455,-7432431255,1808170515,-1093630395,-118946460,36915900,11933800,-117508720,-61169360,-95203080,0,-3169719000],[4220391483000,-26880877800,12030331320,-7840648200,6011328540,-5661886800,4890329700,-3709529880,2783354280,-2044843920,3169719000,0]]
private theorem rFin11_14 : checkFinTab 11 14 dFin11_14 Vtab11 LFin11_14 = true := rfl
private theorem certFin11_14 :
    ∃ D : ℤ, ∃ L : Fin 12 → Fin 12 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 11 ∧ i = Fin.last 11 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 12, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((14 - c.val + i.val).choose r.val : ℤ) * ((11 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 11 14 dFin11_14 Vtab11 LFin11_14 (by omega) (by omega) (by simp [dFin11_14])
    (fun d hd => (List.all_eq_true.mp hVtab11) d (List.mem_range.mpr (by omega))) rFin11_14
private def dFin11_15 : ℤ := 38056211424000000
private def LFin11_15 : List (List ℤ) := [[0,-1902713516258940,-69915258107625,-54749342035325,-3177840369935,-3682335270360,-1955387432290,-1285390492575,-763907699030,-558588036510,-839912836980,-3881886596280],[1902713516258940,0,5262993730680,448614364310,173523402745,113653897550,84007861725,47817667800,24190889520,11351585490,3811131660,31981534200],[69915258107625,-5262993730680,0,-15418478166,-6113235345,-5718488385,-5085593220,-4979594697,-3083482731,-3386032230,-4478837160,-12691813680],[54749342035325,-448614364310,15418478166,0,9874036984,7101326230,4434269285,2677511228,1709671943,719961130,1153619600,6339695040],[3177840369935,-173523402745,6113235345,-9874036984,0,-46111110,140005800,-166141115,251995044,133600180,296863525,-5308065840],[3682335270360,-113653897550,5718488385,-7101326230,46111110,0,44850515,42872720,190372830,-101118480,-59244145,5467967880],[1955387432290,-84007861725,5085593220,-4434269285,-140005800,-44850515,0,-527551785,-35145155,-117874240,38529615,-5227266600],[1285390492575,-47817667800,4979594697,-2677511228,166141115,-42872720,527551785,0,249421515,-122595060,165336045,4579320480],[763907699030,-24190889520,3083482731,-1709671943,-251995044,-190372830,35145155,-249421515,0,-126914900,127022700,-4151650440],[558588036510,-11351585490,3386032230,-719961130,-133600180,101118480,117874240,122595060,126914900,0,-105390180,4254609240],[839912836980,-3811131660,4478837160,-1153619600,-296863525,59244145,-38529615,-165336045,-127022700,105390180,0,-3930050880],[3881886596280,-31981534200,12691813680,-6339695040,5308065840,-5467967880,5227266600,-4579320480,4151650440,-4254609240,3930050880,0]]
private theorem rFin11_15 : checkFinTab 11 15 dFin11_15 Vtab11 LFin11_15 = true := rfl
private theorem certFin11_15 :
    ∃ D : ℤ, ∃ L : Fin 12 → Fin 12 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 11 ∧ i = Fin.last 11 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 12, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((15 - c.val + i.val).choose r.val : ℤ) * ((11 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 11 15 dFin11_15 Vtab11 LFin11_15 (by omega) (by omega) (by simp [dFin11_15])
    (fun d hd => (List.all_eq_true.mp hVtab11) d (List.mem_range.mpr (by omega))) rFin11_15
private def dFin11_16 : ℤ := 463810076730000000
private def LFin11_16 : List (List ℤ) := [[0,-22686702440730685,-779821013231820,-751636716642245,-39890782944495,-44967266344550,-17904787170390,-11598015048935,-5270184601465,-5096561775060,-10133063759525,-46588788282960],[22686702440730685,0,57026801343337,5547550816794,2126422443257,1252888399020,831400961855,489235844328,241154924241,73441189038,7052616725,110098061640],[779821013231820,-57026801343337,0,-450615506061,-47541870845,-22733855760,-46700444273,-59467538004,-44604977277,-39073183464,-33062345645,-67065227712],[751636716642245,-5547550816794,450615506061,0,108949947841,78737041720,51092794969,24668809228,13973923453,4354511938,12649400085,51348583776],[39890782944495,-2126422443257,47541870845,-108949947841,0,-3966177650,1369621707,-34651505,1539900516,-352842910,2258860380,-46129910232],[44967266344550,-1252888399020,22733855760,-78737041720,3966177650,0,2038847220,361843520,1687472730,-786386720,-559417200,42727448280],[17904787170390,-831400961855,46700444273,-51092794969,-1369621707,-2038847220,0,-4318832498,525026189,-590044798,543585300,-38217055920],[11598015048935,-489235844328,59467538004,-24668809228,34651505,-361843520,4318832498,0,196749651,-531665876,1445568600,33053363952],[5270184601465,-241154924241,44604977277,-13973923453,-1539900516,-1687472730,-525026189,-196749651,0,-493316908,947606100,-28690931976],[5096561775060,-73441189038,39073183464,-4354511938,352842910,786386720,590044798,531665876,493316908,0,-664807500,25205404392],[10133063759525,-7052616725,33062345645,-12649400085,-2258860380,559417200,-543585300,-1445568600,-947606100,664807500,0,-18914666400],[46588788282960,-110098061640,67065227712,-51348583776,46129910232,-42727448280,38217055920,-33053363952,28690931976,-25205404392,18914666400,0]]
private theorem rFin11_16 : checkFinTab 11 16 dFin11_16 Vtab11 LFin11_16 = true := rfl
private theorem certFin11_16 :
    ∃ D : ℤ, ∃ L : Fin 12 → Fin 12 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 11 ∧ i = Fin.last 11 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 12, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((16 - c.val + i.val).choose r.val : ℤ) * ((11 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 11 16 dFin11_16 Vtab11 LFin11_16 (by omega) (by omega) (by simp [dFin11_16])
    (fun d hd => (List.all_eq_true.mp hVtab11) d (List.mem_range.mpr (by omega))) rFin11_16
private def dFin11_17 : ℤ := 218263565520000000
private def LFin11_17 : List (List ℤ) := [[0,-10693971282772100,-279762395853670,-391203845235996,-21080097911921,-21640781657635,-4881846874055,-2725270479245,-2417679735184,-2214267170364,-3855880388030,-21972687946440],[10693971282772100,0,30335909234830,3651204940412,756573712692,338319101820,264206158360,183918640800,125619599448,88011379628,64648716110,58955431080],[279762395853670,-30335909234830,0,372051302542,86428830540,-16839304980,-27226339840,-31987949832,-19707994404,-22583093740,-13679232230,-21818283480],[391203845235996,-3651204940412,-372051302542,0,44939501328,23027300064,15864874492,7857215148,7879581052,2542002908,5209520406,10359674808],[21080097911921,-756573712692,-86428830540,-44939501328,0,-984867421,240548837,-1083372835,1025184993,71407360,1317387996,-9229174332],[21640781657635,-338319101820,16839304980,-23027300064,984867421,0,1274360750,-196244300,379326339,-142555456,750977940,10262097420],[4881846874055,-264206158360,27226339840,-15864874492,-240548837,-1274360750,0,-418169990,170906267,-445749328,438511620,-10455405540],[2725270479245,-183918640800,31987949832,-7857215148,1083372835,196244300,418169990,0,277194225,-205968560,104208300,9943606260],[2417679735184,-125619599448,19707994404,-7879581052,-1025184993,-379326339,-170906267,-277194225,0,102388832,85805664,-9974653248],[2214267170364,-88011379628,22583093740,-2542002908,-71407360,142555456,445749328,205968560,-102388832,0,189246624,10885846272],[3855880388030,-64648716110,13679232230,-5209520406,-1317387996,-750977940,-438511620,-104208300,-85805664,-189246624,0,-10079731200],[21972687946440,-58955431080,21818283480,-10359674808,9229174332,-10262097420,10455405540,-9943606260,9974653248,-10885846272,10079731200,0]]
private theorem rFin11_17 : checkFinTab 11 17 dFin11_17 Vtab11 LFin11_17 = true := rfl
private theorem certFin11_17 :
    ∃ D : ℤ, ∃ L : Fin 12 → Fin 12 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 11 ∧ i = Fin.last 11 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 12, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((17 - c.val + i.val).choose r.val : ℤ) * ((11 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 11 17 dFin11_17 Vtab11 LFin11_17 (by omega) (by omega) (by simp [dFin11_17])
    (fun d hd => (List.all_eq_true.mp hVtab11) d (List.mem_range.mpr (by omega))) rFin11_17
private def dFin11_18 : ℤ := 121257536400000000
private def LFin11_18 : List (List ℤ) := [[0,-5415583914844290,-195619557305702,-252621248231910,-7896210386677,-11889120671095,-1610880470655,-629382239913,-849987104310,-435291932548,-1609313665560,-12194253548400],[5415583914844290,0,19478378232948,1725911592804,244970805986,55077138160,107419411310,79448681572,55792644626,51463350204,44545077240,27466611480],[195619557305702,-19478378232948,0,192493274132,28858581813,-15267208857,-16328786277,-16206509979,-10685722350,-11291833052,-7486576908,-9605328768],[252621248231910,-1725911592804,-192493274132,0,18193849612,7939812500,6746441664,3295670724,3369092754,1621146540,1520369500,3812730936],[7896210386677,-244970805986,-28858581813,-18193849612,0,-1005300557,28986736,-523100617,306686377,-64359850,372166187,-3056726736],[11889120671095,-55077138160,15267208857,-7939812500,1005300557,0,332043855,14215128,124632435,42108848,124070005,3504052500],[1610880470655,-107419411310,16328786277,-6746441664,-28986736,-332043855,0,-90556547,69693219,-58640634,26014805,-3647861640],[629382239913,-79448681572,16206509979,-3295670724,523100617,-14215128,90556547,0,10272017,6020532,-33536237,3435314148],[849987104310,-55792644626,10685722350,-3369092754,-306686377,-124632435,-69693219,-10272017,0,63057120,-26479600,-3395166096],[435291932548,-51463350204,11291833052,-1621146540,64359850,-42108848,58640634,-6020532,-63057120,0,-44749152,3765359136],[1609313665560,-44545077240,7486576908,-1520369500,-372166187,-124070005,-26014805,33536237,26479600,44749152,0,-3620610000],[12194253548400,-27466611480,9605328768,-3812730936,3056726736,-3504052500,3647861640,-3435314148,3395166096,-3765359136,3620610000,0]]
private theorem rFin11_18 : checkFinTab 11 18 dFin11_18 Vtab11 LFin11_18 = true := rfl
private theorem certFin11_18 :
    ∃ D : ℤ, ∃ L : Fin 12 → Fin 12 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 11 ∧ i = Fin.last 11 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 12, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((18 - c.val + i.val).choose r.val : ℤ) * ((11 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 11 18 dFin11_18 Vtab11 LFin11_18 (by omega) (by omega) (by simp [dFin11_18])
    (fun d hd => (List.all_eq_true.mp hVtab11) d (List.mem_range.mpr (by omega))) rFin11_18
private def dFin11_19 : ℤ := 9994173789600000000
private def LFin11_19 : List (List ℤ) := [[0,-436552399418903904,-18227901988708716,-21488310080770420,-524856291539015,-933216497116333,-39523203036808,-30352767015962,-42649478145172,-39791562194928,-111999924528564,-909193507576200],[436552399418903904,0,1744957346199072,101835044299544,21731122711156,-324430960534,6058529653820,5982592085758,4485094192196,3884798973864,3529903218564,2713320547560],[18227901988708716,-1744957346199072,0,14925036610992,1413538349544,-1514706748122,-1451508004152,-1183180202310,-836706297432,-734107873152,-567301006092,-602308637784],[21488310080770420,-101835044299544,-14925036610992,0,970015405546,491787633784,356022664730,214815559692,186175958008,110270114264,112182763772,178127134584],[524856291539015,-21731122711156,-1413538349544,-970015405546,0,-44664813107,-32733557892,-29118970778,1651948513,-314935622,-1437245126,-163239406260],[933216497116333,324430960534,1514706748122,-491787633784,44664813107,0,5982893308,3725631346,3206607441,4085553026,11718020342,183660155700],[39523203036808,-6058529653820,1451508004152,-356022664730,32733557892,-5982893308,0,-738615622,2009878130,1346426018,-3124612342,-187207248180],[30352767015962,-5982592085758,1183180202310,-214815559692,29118970778,-3725631346,738615622,0,108231242,1463414890,3707251870,182701073604],[42649478145172,-4485094192196,836706297432,-186175958008,-1651948513,-3206607441,-2009878130,-108231242,0,1528184168,-7079164120,-177191467824],[39791562194928,-3884798973864,734107873152,-110270114264,314935622,-4085553026,-1346426018,-1463414890,-1528184168,0,6035959944,188292217680],[111999924528564,-3529903218564,567301006092,-112182763772,1437245126,-11718020342,3124612342,-3707251870,7079164120,-6035959944,0,-208703174400],[909193507576200,-2713320547560,602308637784,-178127134584,163239406260,-183660155700,187207248180,-182701073604,177191467824,-188292217680,208703174400,0]]
private theorem rFin11_19 : checkFinTab 11 19 dFin11_19 Vtab11 LFin11_19 = true := rfl
private theorem certFin11_19 :
    ∃ D : ℤ, ∃ L : Fin 12 → Fin 12 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 11 ∧ i = Fin.last 11 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 12, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((19 - c.val + i.val).choose r.val : ℤ) * ((11 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 11 19 dFin11_19 Vtab11 LFin11_19 (by omega) (by omega) (by simp [dFin11_19])
    (fun d hd => (List.all_eq_true.mp hVtab11) d (List.mem_range.mpr (by omega))) rFin11_19

private def V_12_0 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,11,55,165,330,462,462,330,165,55,11,1,0],[1,10,45,120,210,252,210,120,45,10,1,0,0],[1,9,36,84,126,126,84,36,9,1,0,0,0],[1,8,28,56,70,56,28,8,1,0,0,0,0],[1,7,21,35,35,21,7,1,0,0,0,0,0],[1,6,15,20,15,6,1,0,0,0,0,0,0],[1,5,10,10,5,1,0,0,0,0,0,0,0],[1,4,6,4,1,0,0,0,0,0,0,0,0],[1,3,3,1,0,0,0,0,0,0,0,0,0],[1,2,1,0,0,0,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0]]
private def V_12_1 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,10,44,110,165,132,0,-132,-165,-110,-44,-10,-1],[1,8,25,30,-30,-168,-294,-300,-195,-80,-19,-2,0],[1,6,9,-24,-126,-252,-294,-216,-99,-26,-3,0,0],[1,4,-4,-56,-154,-224,-196,-104,-31,-4,0,0,0],[1,2,-14,-70,-140,-154,-98,-34,-5,0,0,0,0],[1,0,-21,-70,-105,-84,-35,-6,0,0,0,0,0],[1,-2,-25,-60,-65,-34,-7,0,0,0,0,0,0],[1,-4,-26,-44,-31,-8,0,0,0,0,0,0,0],[1,-6,-24,-26,-9,0,0,0,0,0,0,0,0],[1,-8,-19,-10,0,0,0,0,0,0,0,0,0],[1,-10,-11,0,0,0,0,0,0,0,0,0,0],[1,-12,0,0,0,0,0,0,0,0,0,0,0]]
private def V_12_2 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,9,33,55,0,-198,-462,-594,-495,-275,-99,-21,-2],[1,6,6,-50,-225,-468,-588,-468,-225,-50,6,6,1],[1,3,-15,-105,-270,-378,-294,-90,45,55,21,3,0],[1,0,-30,-120,-210,-168,0,120,105,40,6,0,0],[1,-3,-39,-105,-105,21,147,141,60,10,0,0,0],[1,-6,-42,-70,0,126,154,78,15,0,0,0,0],[1,-9,-39,-25,75,141,91,21,0,0,0,0,0],[1,-12,-30,20,105,96,28,0,0,0,0,0,0],[1,-15,-15,55,90,36,0,0,0,0,0,0,0],[1,-18,6,70,45,0,0,0,0,0,0,0,0],[1,-21,33,55,0,0,0,0,0,0,0,0,0],[1,-24,66,0,0,0,0,0,0,0,0,0,0]]
private def V_12_3 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,8,22,0,-165,-528,-924,-1056,-825,-440,-154,-32,-3],[1,4,-12,-120,-375,-648,-672,-384,-45,100,76,24,3],[1,0,-36,-160,-315,-288,0,288,315,160,36,0,-1],[1,-4,-50,-140,-130,112,392,400,185,20,-14,-4,0],[1,-8,-54,-80,70,336,392,176,-15,-40,-10,0,0],[1,-12,-48,0,210,336,168,-48,-75,-20,0,0,0],[1,-16,-32,80,250,176,-56,-112,-35,0,0,0,0],[1,-20,-6,140,185,-24,-140,-56,0,0,0,0,0],[1,-24,30,160,45,-144,-84,0,0,0,0,0,0],[1,-28,76,120,-105,-120,0,0,0,0,0,0,0],[1,-32,132,0,-165,0,0,0,0,0,0,0,0],[1,-36,198,-220,0,0,0,0,0,0,0,0,0]]
private def V_12_4 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,7,11,-55,-330,-858,-1386,-1518,-1155,-605,-209,-43,-4],[1,2,-29,-180,-480,-708,-546,-48,345,370,191,52,6],[1,-3,-54,-190,-270,-18,504,792,585,205,6,-18,-4],[1,-8,-64,-120,55,512,784,512,55,-120,-64,-8,1],[1,-13,-59,-5,320,616,392,-104,-265,-115,-5,5,0],[1,-18,-39,120,420,336,-168,-384,-165,10,15,0,0],[1,-23,-4,220,320,-104,-448,-224,35,35,0,0,0],[1,-28,46,260,55,-424,-308,56,70,0,0,0,0],[1,-33,111,205,-270,-414,42,126,0,0,0,0,0],[1,-38,191,20,-480,-60,210,0,0,0,0,0,0],[1,-43,286,-330,-330,330,0,0,0,0,0,0,0],[1,-48,396,-880,495,0,0,0,0,0,0,0,0]]
private def V_12_5 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,6,0,-110,-495,-1188,-1848,-1980,-1485,-770,-264,-54,-5],[1,0,-45,-230,-540,-648,-210,540,945,760,351,90,10],[1,-6,-69,-196,-144,396,1134,1296,729,106,-105,-60,-10],[1,-12,-72,-64,315,936,1008,288,-369,-380,-120,0,5],[1,-18,-54,110,585,720,0,-720,-585,-110,54,18,-1],[1,-24,-15,270,540,0,-840,-720,-45,160,39,-6,0],[1,-30,45,360,180,-720,-840,0,315,70,-21,0,0],[1,-36,126,324,-369,-936,-84,504,126,-56,0,0,0],[1,-42,228,106,-855,-396,672,252,-126,0,0,0,0],[1,-48,351,-350,-900,648,546,-252,0,0,0,0,0],[1,-54,495,-1100,0,1188,-462,0,0,0,0,0,0],[1,-60,660,-2200,2475,-792,0,0,0,0,0,0,0]]
private def V_12_6 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,5,-11,-165,-660,-1518,-2310,-2442,-1815,-935,-319,-65,-6],[1,-2,-60,-270,-555,-468,336,1380,1755,1270,556,138,15],[1,-9,-81,-179,54,918,1806,1674,621,-221,-333,-135,-20],[1,-16,-74,24,621,1296,924,-384,-1101,-704,-130,40,15],[1,-23,-39,255,810,540,-840,-1560,-765,115,199,33,-6],[1,-30,24,430,495,-720,-1680,-720,495,430,24,-30,1],[1,-37,115,465,-240,-1560,-840,840,735,-35,-91,7,0],[1,-44,234,276,-1101,-1224,924,1176,-126,-224,28,0,0],[1,-51,381,-221,-1584,414,1806,-126,-504,84,0,0,0],[1,-58,556,-1110,-975,2388,336,-1092,210,0,0,0,0],[1,-65,759,-2475,1650,2178,-2310,462,0,0,0,0,0],[1,-72,990,-4400,7425,-4752,924,0,0,0,0,0,0]]
private def V_12_7 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,4,-22,-220,-825,-1848,-2772,-2904,-2145,-1100,-374,-76,-7],[1,-4,-74,-300,-525,-168,1092,2472,2775,1900,806,196,21],[1,-12,-90,-140,315,1512,2436,1800,135,-860,-714,-252,-35],[1,-20,-70,140,945,1512,420,-1560,-2085,-980,-14,140,35],[1,-28,-14,420,945,0,-2100,-2400,-525,700,434,28,-21],[1,-36,78,580,225,-1800,-2400,0,1575,700,-126,-84,7],[1,-44,206,500,-975,-2400,0,2400,975,-500,-206,44,-1],[1,-52,370,60,-2085,-840,2940,1560,-1110,-440,164,-8,0],[1,-60,570,-860,-2205,2520,2940,-1800,-990,480,-36,0,0],[1,-68,806,-2380,-105,5208,-1764,-2472,1230,-120,0,0,0],[1,-76,1078,-4620,5775,1848,-6468,2904,-330,0,0,0,0],[1,-84,1386,-7700,17325,-16632,6468,-792,0,0,0,0,0]]
private def V_12_8 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,3,-33,-275,-990,-2178,-3234,-3366,-2475,-1265,-429,-87,-8],[1,-6,-87,-320,-450,252,2058,3816,4005,2650,1101,264,28],[1,-15,-96,-80,630,2142,2940,1548,-855,-1895,-1284,-420,-56],[1,-24,-60,280,1260,1512,-588,-3240,-3195,-1040,336,336,70],[1,-33,21,595,945,-945,-3675,-2925,450,1750,714,-42,-56],[1,-42,147,700,-315,-3150,-2625,1800,3150,700,-546,-168,28],[1,-51,318,430,-2025,-2925,2100,4500,450,-1550,-276,156,-8],[1,-60,534,-380,-3195,720,5880,720,-3195,-380,534,-60,1],[1,-69,795,-1895,-2340,6300,2940,-5580,-855,1515,-261,9,0],[1,-78,1101,-4280,2520,8568,-7644,-3312,4005,-870,45,0,0],[1,-87,1452,-7700,13860,-2772,-12936,10296,-2475,165,0,0,0],[1,-96,1848,-12320,34650,-44352,25872,-6336,495,0,0,0,0]]
private def V_12_9 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,2,-44,-330,-1155,-2508,-3696,-3828,-2805,-1430,-484,-98,-9],[1,-8,-99,-330,-330,792,3234,5412,5445,3520,1441,342,36],[1,-18,-99,0,990,2772,3234,792,-2475,-3410,-2079,-648,-84],[1,-28,-44,440,1540,1232,-2156,-5368,-4235,-660,1056,672,126],[1,-38,66,770,770,-2310,-5390,-2750,2475,3300,924,-252,-126],[1,-48,231,770,-1155,-4620,-1925,4950,4950,0,-1386,-252,84],[1,-58,451,220,-3355,-2750,5775,6600,-1650,-3300,-66,408,-36],[1,-68,726,-1100,-4235,3960,9240,-2640,-6435,660,1254,-252,9],[1,-78,1056,-3410,-1485,11880,0,-11880,1485,3410,-1056,78,-1],[1,-88,1441,-6930,7920,11088,-19404,-792,9405,-3520,385,-10,0],[1,-98,1881,-11880,27720,-16632,-19404,26928,-10395,1430,-55,0,0],[1,-108,2376,-18480,62370,-99792,77616,-28512,4455,-220,0,0,0]]
private def V_12_10 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,1,-55,-385,-1320,-2838,-4158,-4290,-3135,-1595,-539,-109,-10],[1,-10,-110,-330,-165,1452,4620,7260,7095,4510,1826,430,45],[1,-21,-99,99,1386,3366,3234,-594,-4851,-5489,-3135,-945,-120],[1,-32,-22,616,1760,616,-4312,-7832,-4939,440,2310,1200,210],[1,-43,121,935,385,-4081,-7007,-1441,5830,5280,858,-714,-252],[1,-54,330,770,-2310,-6006,154,9570,6435,-1980,-2772,-252,210],[1,-65,605,-165,-4895,-1441,11165,7755,-6270,-5610,858,870,-120],[1,-76,946,-2156,-4939,9328,12012,-10032,-10263,3828,2310,-780,45],[1,-87,1353,-5489,990,19008,-8316,-20196,8613,5885,-3135,375,-10],[1,-98,1826,-10450,17325,10296,-38808,10296,17325,-10450,1826,-98,1],[1,-109,2365,-17325,49500,-47124,-19404,57420,-32175,6875,-539,11,0],[1,-120,2970,-26400,103950,-199584,194040,-95040,22275,-2200,66,0,0]]
private def V_12_11 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,0,-66,-440,-1485,-3168,-4620,-4752,-3465,-1760,-594,-120,-11],[1,-12,-120,-320,45,2232,6216,9360,8955,5620,2256,528,55],[1,-24,-96,216,1809,3888,2856,-2736,-8109,-8216,-4488,-1320,-165],[1,-36,6,804,1896,-384,-7056,-10464,-4971,2596,4290,1980,330],[1,-48,186,1080,-240,-6216,-8232,1464,10725,7480,198,-1584,-462],[1,-60,444,680,-3780,-7056,4060,15576,6765,-5940,-4752,0,462],[1,-72,780,-760,-6540,1464,18172,6600,-14355,-7920,3168,1584,-330],[1,-84,1194,-3604,-4971,17160,12628,-22968,-13167,10692,3366,-1980,165],[1,-96,1686,-8216,5841,26928,-24948,-28512,24057,7568,-7590,1320,-55],[1,-108,2256,-14960,32175,2376,-66528,38016,25245,-25300,6336,-528,11],[1,-120,2904,-24200,81675,-104544,0,104544,-81675,24200,-2904,120,-1],[1,-132,3630,-36300,163350,-365904,426888,-261360,81675,-12100,726,-12,0]]
private def V_12_12 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-1,-77,-495,-1650,-3498,-5082,-5214,-3795,-1925,-649,-131,-12],[1,-14,-129,-300,300,3132,8022,11712,11025,6850,2731,636,66],[1,-27,-90,350,2250,4302,2016,-5760,-12375,-11675,-6174,-1782,-220],[1,-40,40,1000,1925,-1808,-10360,-13040,-3925,6200,7216,3080,495],[1,-53,261,1195,-1130,-8646,-8722,6434,17265,9515,-1507,-3069,-792],[1,-66,573,480,-5550,-7476,10206,22632,4785,-12650,-7227,792,924],[1,-79,976,-1600,-8150,6434,26404,1364,-26675,-9075,7788,2508,-792],[1,-92,1470,-5500,-3925,27624,8932,-42680,-12375,23100,3498,-4356,495],[1,-105,2055,-11675,13950,34254,-53130,-32670,51975,5225,-15807,3795,-220],[1,-118,2731,-20580,54120,-18084,-101178,93456,26235,-52690,17941,-2068,66],[1,-131,3498,-32670,127050,-202554,60984,165528,-179685,69575,-11374,714,-12],[1,-144,4356,-48400,245025,-627264,853776,-627264,245025,-48400,4356,-144,1]]
private def V_12_13 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-2,-88,-550,-1815,-3828,-5544,-5676,-4125,-2090,-704,-142,-13],[1,-16,-137,-270,600,4152,10038,14316,13305,8200,3251,754,78],[1,-30,-81,500,2700,4572,630,-9792,-17775,-15950,-8229,-2340,-286],[1,-44,80,1200,1825,-3688,-14168,-15280,-1325,11700,11336,4576,715],[1,-58,346,1270,-2305,-11276,-8092,13924,25415,10790,-4862,-5434,-1287],[1,-72,717,150,-7590,-6936,18942,30108,-975,-22880,-9867,2574,1716],[1,-86,1193,-2720,-9550,13924,35126,-10088,-43615,-7150,15873,3432,-1716],[1,-100,1774,-7900,-1325,40664,-1820,-69784,-3575,42900,858,-8580,1287],[1,-114,2460,-15950,26325,38844,-96096,-25740,96525,-7150,-29172,9438,-715],[1,-128,3251,-27430,85020,-58344,-138138,190476,6435,-97240,43901,-6578,286],[1,-142,4147,-42900,188760,-358644,198198,226512,-353925,173030,-36179,3068,-78],[1,-156,5148,-62920,353925,-1019304,1585584,-1359072,637065,-157300,18876,-936,13]]
private def V_12_14 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-3,-99,-605,-1980,-4158,-6006,-6138,-4455,-2255,-759,-153,-14],[1,-18,-144,-230,945,5292,12264,17172,15795,9670,3816,882,91],[1,-33,-69,665,3150,4662,-1386,-14958,-24435,-21125,-10689,-3003,-364],[1,-48,126,1400,1575,-6048,-18396,-16848,3375,19600,16926,6552,1001],[1,-63,441,1295,-3780,-13986,-5922,24354,34965,10465,-10647,-9009,-2002],[1,-78,876,-330,-9855,-5076,30528,37044,-12285,-37310,-12012,6006,3003],[1,-93,1431,-4155,-10530,24354,43218,-30186,-64935,715,28743,3861,-3432],[1,-108,2106,-10860,3375,55944,-22932,-103896,19305,71500,-7722,-15444,3003],[1,-123,2901,-21125,44100,37674,-156702,2574,160875,-39325,-48477,21021,-2002],[1,-138,3816,-35630,126945,-127764,-168168,344916,-57915,-161590,96096,-18018,1001],[1,-153,4851,-55055,270270,-594594,462462,254826,-637065,385385,-99099,10647,-364],[1,-168,6006,-80080,495495,-1585584,2774772,-2718144,1486485,-440440,66066,-4368,91]]
private def V_12_15 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-4,-110,-660,-2145,-4488,-6468,-6600,-4785,-2420,-814,-164,-15],[1,-20,-150,-180,1335,6552,14700,20280,18495,11260,4426,1020,105],[1,-36,-54,844,3591,4536,-4116,-21384,-32481,-27284,-13590,-3780,-455],[1,-52,178,1596,1155,-8904,-22932,-17352,10791,30460,24290,9100,1365],[1,-68,546,1260,-5565,-16632,-1764,38088,45495,7420,-19838,-14196,-3003],[1,-84,1050,-980,-12285,-1512,45108,42120,-31185,-56420,-12558,12012,5005],[1,-100,1690,-5940,-10845,38088,49140,-61560,-89505,18460,47762,2860,-6435],[1,-116,2466,-14436,10791,72792,-58212,-143208,64233,109252,-27170,-25740,6435],[1,-132,3378,-27284,68535,26712,-236964,66456,245817,-105820,-72930,42900,-5005],[1,-148,4426,-45300,182175,-238056,-175812,573144,-203775,-243100,192478,-44044,3003],[1,-164,5610,-69300,375375,-936936,924924,188760,-1061775,786500,-242242,31668,-1365],[1,-180,6930,-100100,675675,-2378376,4624620,-5096520,3185325,-1101100,198198,-16380,455]]
private def V_12_16 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-5,-121,-715,-2310,-4818,-6930,-7062,-5115,-2585,-869,-175,-16],[1,-22,-155,-120,1770,7932,17346,23640,21405,12970,5081,1168,120],[1,-39,-36,1036,4014,4158,-7644,-29196,-42039,-34511,-16968,-4680,-560],[1,-56,236,1784,546,-12264,-27636,-16344,21609,44896,33760,12320,1820],[1,-73,661,1155,-7665,-19047,4851,55413,56340,220,-33628,-21476,-4368],[1,-90,1239,-1820,-14805,4158,62685,43632,-59940,-80360,-9828,21840,8008],[1,-107,1970,-8110,-10215,55413,50904,-106920,-115020,51220,74152,-1144,-11440],[1,-124,2854,-18684,21609,90144,-111888,-184032,141102,154648,-64636,-40040,12870],[1,-141,3891,-34511,101016,792,-337512,184392,347958,-226798,-98670,81510,-11440],[1,-158,5081,-56560,253200,-403536,-137592,889824,-484770,-328900,358358,-98384,8008],[1,-175,6424,-85800,508200,-1417416,1681680,-75504,-1651650,1494350,-541112,83720,-4368],[1,-192,7920,-123200,900900,-3459456,7399392,-9060480,6370650,-2516800,528528,-52416,1820]]
private def V_12_17 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-6,-132,-770,-2475,-5148,-7392,-7524,-5445,-2750,-924,-186,-17],[1,-24,-159,-50,2250,9432,20202,27252,24525,14800,5781,1326,136],[1,-42,-15,1240,4410,3492,-12054,-38520,-53235,-42890,-20859,-5712,-680],[1,-60,300,1960,-270,-16128,-32340,-13320,36585,63580,45696,16320,2380],[1,-78,786,970,-10080,-21042,14406,76518,66555,-12920,-53448,-31416,-6188],[1,-96,1443,-2870,-17325,12348,83097,39474,-100980,-108800,-1428,37128,12376],[1,-114,2271,-10700,-8325,76518,46053,-168912,-137700,105400,108732,-10608,-19448],[1,-132,3270,-23660,36585,106488,-188496,-220320,261630,203320,-129948,-58344,24310],[1,-150,4440,-42890,143055,-46512,-456960,379440,457470,-428740,-116688,145860,-24310],[1,-168,5781,-69530,342720,-641376,-19992,1304784,-974610,-388960,627198,-204204,19448],[1,-186,7293,-104720,673200,-2073456,2858856,-700128,-2406690,2674100,-1123122,201552,-12376],[1,-204,8976,-149600,1178100,-4900896,11435424,-15402816,12033450,-5348200,1283568,-148512,6188]]
private def V_12_18 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-7,-143,-825,-2640,-5478,-7854,-7986,-5775,-2915,-979,-197,-18],[1,-26,-162,30,2775,11052,23268,31116,27855,16750,6526,1494,153],[1,-45,9,1455,4770,2502,-17430,-49482,-66195,-52505,-25299,-6885,-816],[1,-64,370,2120,-1310,-20488,-36848,-7720,56545,87240,60486,21216,3060],[1,-83,921,695,-12805,-22407,27391,101473,74880,-34170,-80988,-44676,-8568],[1,-102,1662,-4150,-19740,23478,105994,27126,-156825,-140760,15912,59976,18564],[1,-121,2593,-13745,-4825,101473,31647,-249951,-151980,188700,151572,-29172,-31824],[1,-140,3714,-29420,56545,119808,-292740,-243168,439110,246840,-236028,-79560,43758],[1,-159,5025,-52505,196290,-123012,-591192,679320,555390,-744770,-110058,247962,-48620],[1,-178,6526,-84330,453645,-971856,222768,1818864,-1770210,-366860,1040468,-398684,43758],[1,-197,8217,-126225,875160,-2948616,4618152,-1925352,-3281850,4545970,-2192762,449514,-31824],[1,-216,10098,-179520,1514700,-6785856,17153136,-25204608,21660210,-10696400,2888028,-381888,18564]]
private def V_12_19 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-8,-154,-880,-2805,-5808,-8316,-8448,-6105,-3080,-1034,-208,-19],[1,-28,-164,120,3345,12792,26544,35232,31395,18820,7316,1672,171],[1,-48,36,1680,5085,1152,-23856,-62208,-81045,-63440,-30324,-8208,-969],[1,-68,446,2260,-2590,-25328,-40936,1072,82385,116660,78546,27132,3876],[1,-88,1066,320,-15830,-22912,44296,130208,79705,-66120,-118218,-62016,-11628],[1,-108,1896,-5680,-21930,37968,130816,3648,-229995,-174420,46512,93024,27132],[1,-128,2936,-17280,670,130208,4256,-352032,-150195,310080,201552,-62016,-50388],[1,-148,4186,-36020,82385,127528,-429324,-240312,687990,271320,-399228,-100776,75582],[1,-168,5646,-63440,262485,-238032,-732564,1116288,610470,-1214480,-50388,403104,-92378],[1,-188,7316,-101080,589095,-1418616,651168,2418624,-2994210,-167960,1646008,-739024,92378],[1,-208,9196,-150480,1119195,-4093056,7162848,-4093056,-4157010,7390240,-4064632,940576,-75582],[1,-228,11286,-213180,1918620,-9209376,25069968,-39907296,37413090,-20323160,6096948,-906984,50388]]
private def V_12_20 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-9,-165,-935,-2970,-6138,-8778,-8910,-6435,-3245,-1089,-219,-20],[1,-30,-165,220,3960,14652,30030,39600,35145,21010,8151,1860,190],[1,-51,66,1914,5346,-594,-31416,-76824,-97911,-75779,-35970,-9690,-1140],[1,-72,528,2376,-4125,-30624,-44352,13728,115071,152680,100320,34200,4845],[1,-93,1221,-165,-19140,-22308,65604,162492,79035,-111815,-167409,-84303,-15504],[1,-114,2145,-7480,-23760,56232,156772,-34320,-322905,-206910,95931,139536,38760],[1,-135,3300,-21340,8580,162492,-40040,-476520,-122265,479655,255816,-116280,-77520],[1,-156,4686,-43516,115071,126456,-602756,-195624,1023264,255816,-639540,-116280,125970],[1,-177,6303,-75779,343530,-402534,-869022,1726758,575586,-1883090,106590,629850,-167960],[1,-198,8151,-119900,752400,-2008908,1343034,3069792,-4796550,355300,2494206,-1310088,184756],[1,-219,10230,-177650,1410750,-5563998,10744272,-7674480,-4796550,11547250,-7205484,1864356,-167960],[1,-240,12540,-250800,2398275,-12279168,35814240,-61395840,62355150,-36951200,12193896,-2015520,125970]]
private def V_12_21 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-10,-176,-990,-3135,-6468,-9240,-9372,-6765,-3410,-1144,-230,-21],[1,-32,-165,330,4620,16632,33726,44220,39105,23320,9031,2058,210],[1,-54,99,2156,5544,-2772,-40194,-93456,-116919,-89606,-42273,-11340,-1330],[1,-76,616,2464,-5929,-36344,-46816,30976,155639,196196,126280,42560,5985],[1,-98,1386,-770,-22715,-20328,91784,197912,70455,-174790,-231154,-112518,-20349],[1,-120,2409,-9570,-25080,78672,182820,-90552,-437745,-234080,171171,203490,54264],[1,-142,3685,-25960,19360,197912,-105644,-623920,-55385,708510,309111,-201552,-116280],[1,-164,5214,-51964,155639,112728,-817124,-88616,1459656,170544,-980628,-116280,203490],[1,-186,6996,-89606,441441,-629244,-983136,2550636,383724,-2799764,426360,949620,-293930],[1,-208,9031,-140910,947100,-2773848,2396394,3709332,-7354710,1421200,3631166,-2233868,352716],[1,-230,11319,-207900,1755600,-7426188,15668730,-13302432,-4796550,17409700,-12286274,3527160,-352716],[1,-252,13860,-292600,2962575,-16116408,50139936,-92093760,100727550,-64664600,23279256,-4232592,293930]]
private def V_12_22 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-11,-187,-1045,-3300,-6798,-9702,-9834,-7095,-3575,-1199,-241,-22],[1,-34,-164,450,5325,18732,37632,49092,43275,25750,9956,2266,231],[1,-57,135,2405,5670,-5418,-50274,-112230,-138195,-105005,-49269,-13167,-1540],[1,-80,710,2520,-8015,-42448,-48020,53600,205195,248160,156926,52360,7315],[1,-103,1561,-1505,-26530,-16688,123284,235852,51095,-259105,-312389,-147763,-26334],[1,-126,2688,-11970,-25725,105672,207648,-169224,-576345,-250250,280896,289674,74613],[1,-149,4091,-31175,33500,235852,-197428,-793628,66275,1008425,353001,-330429,-170544],[1,-172,5770,-61420,205195,81752,-1075844,106040,2010580,-25080,-1449624,-85272,319770],[1,-195,7725,-105005,558360,-932778,-1051050,3630330,-56430,-4014890,1001946,1385670,-497420],[1,-218,9956,-164230,1176945,-3748668,3932544,4236012,-10872180,3339820,5087896,-3680908,646646],[1,-241,12463,-241395,2159850,-9752358,22304898,-21808314,-3517470,25403950,-20244994,6407674,-705432],[1,-264,15246,-338800,3620925,-20856528,68942412,-135070848,158286150,-109432400,42678636,-8465184,646646]]
private def V_12_23 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-12,-198,-1100,-3465,-7128,-10164,-10296,-7425,-3740,-1254,-252,-23],[1,-36,-162,580,6075,20952,41748,54216,47655,28300,10926,2484,253],[1,-60,174,2660,5715,-8568,-61740,-133272,-161865,-122060,-56994,-15180,-1771],[1,-84,810,2540,-10395,-48888,-47628,82440,264915,309580,192786,63756,8855],[1,-108,1746,-2380,-30555,-11088,160524,275472,17595,-369380,-414414,-191268,-33649],[1,-132,2982,-14700,-25515,137592,229656,-274896,-740025,-247940,435666,403788,100947],[1,-156,4518,-37020,51525,275472,-320712,-983664,261855,1391500,374946,-519156,-245157],[1,-180,6354,-71940,264915,28152,-1381380,418968,2686860,-384560,-2076624,0,490314],[1,-204,8490,-122060,696555,-1329768,-1041348,5009400,-865260,-5576120,1961256,1961256,-817190],[1,-228,10926,-189980,1445895,-4972968,6099324,4499352,-15574680,6537520,6864396,-5883768,1144066],[1,-252,13662,-278300,2629935,-12623688,31091676,-34264296,0,35956360,-32360724,11232648,-1352078],[1,-276,16698,-389620,4383225,-26650008,93275028,-194164344,242705430,-179781800,75508356,-16224936,1352078]]
private def V_12_24 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-13,-209,-1155,-3630,-7458,-10626,-10758,-7755,-3905,-1309,-263,-24],[1,-38,-159,720,6870,23292,46074,59592,52245,30970,11941,2712,276],[1,-63,216,2920,5670,-12258,-74676,-156708,-188055,-140855,-65484,-17388,-2024],[1,-88,916,2520,-13080,-55608,-45276,118392,336045,381520,234416,76912,10626],[1,-113,1941,-3405,-34755,-3213,203889,315687,-33930,-510830,-540914,-244398,-42504],[1,-138,3291,-17780,-24255,174762,246939,-412488,-929430,-217580,648186,552552,134596],[1,-163,4966,-43530,73995,315687,-481236,-1190388,554070,1869670,357236,-788348,-346104],[1,-188,6966,-83580,336045,-54288,-1734936,886512,3495195,-976580,-2893814,173052,735471],[1,-213,9291,-140855,858420,-1838988,-913836,6730812,-2197305,-7522955,3475461,2696727,-1307504],[1,-238,11941,-218280,1758120,-6490968,9074604,4286832,-21703605,11584870,8907371,-9152528,1961256],[1,-263,14916,-318780,3172620,-16130268,42546504,-52030968,7138395,49439995,-50338904,19077672,-2496144],[1,-288,18216,-445280,5259870,-33663168,124366704,-274114368,364058145,-287650880,129442896,-29953728,2704156]]
private def V_12_25 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-14,-220,-1210,-3795,-7788,-11088,-11220,-8085,-4070,-1364,-274,-25],[1,-40,-155,870,7710,25752,50610,65220,57045,33760,13001,2950,300],[1,-66,261,3184,5526,-16524,-89166,-182664,-216891,-161474,-74775,-19800,-2300],[1,-92,1028,2456,-16080,-62544,-40572,162408,419901,465100,282400,92000,12650],[1,-118,2146,-4590,-39090,7266,253722,355146,-107925,-689300,-695980,-308660,-53130],[1,-144,3615,-21230,-21735,217476,257271,-587250,-1144350,-147200,933570,743820,177100],[1,-170,5435,-50740,101505,355146,-685125,-1408200,969450,2454100,275770,-1163800,-480700],[1,-196,7606,-96396,419901,-172680,-2136120,1551120,4436355,-1887380,-3934150,480700,1081575],[1,-222,10128,-161474,1046475,-2481480,-618240,8834760,-4246605,-9879650,5768400,3605250,-2042975],[1,-248,13001,-249250,2118000,-8351760,13069980,3309240,-29506125,19228000,11080135,-13892230,3268760],[1,-274,16225,-363000,3795000,-20371560,57274140,-76810800,19828875,66096250,-76407265,31498960,-4457400],[1,-300,19800,-506000,6261750,-42078960,163640400,-380714400,535379625,-449454500,215738160,-53488800,5200300]]
private def V_12_26 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-15,-231,-1265,-3960,-8118,-11550,-11682,-8415,-4235,-1419,-285,-26],[1,-42,-150,1030,8595,28332,55356,71100,62055,36670,14106,3198,325],[1,-69,309,3451,5274,-21402,-105294,-211266,-248499,-184001,-84903,-22425,-2600],[1,-96,1146,2344,-19404,-69624,-33096,215496,517869,561496,337350,109200,14950],[1,-123,2361,-5945,-43515,20691,310317,392211,-209430,-911300,-884130,-385710,-65780],[1,-150,3954,-25070,-17730,265986,258090,-804726,-1383525,-22100,1309620,986700,230230],[1,-177,5925,-58685,134685,392211,-938847,-1629225,1538550,3154450,98670,-1677390,-657800],[1,-204,8274,-110444,517869,-335088,-2582580,2461680,5503095,-3223220,-5229510,986700,1562275],[1,-231,11001,-184001,1263366,-3280680,-92820,11356020,-7252245,-12646205,9126975,4686825,-3124550],[1,-258,14106,-283010,2530125,-10609560,18334680,1184040,-39221325,30423250,13123110,-20622030,5311735],[1,-285,17589,-411125,4504500,-25456860,75975900,-110707740,40701375,85925125,-113421165,50702925,-7726160],[1,-312,21450,-572000,7400250,-52097760,212732520,-520977600,773326125,-687401000,350574510,-92713920,9657700]]
private def V_12_27 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-16,-242,-1320,-4125,-8448,-12012,-12144,-8745,-4400,-1474,-296,-27],[1,-44,-144,1200,9525,31032,60312,77232,67275,39700,15256,3456,351],[1,-72,360,3720,4905,-26928,-123144,-242640,-283005,-208520,-95904,-25272,-2925],[1,-100,1270,2180,-23060,-76768,-22400,278720,631405,671940,399906,128700,17550],[1,-128,2586,-7480,-47980,37416,373912,424936,-344115,-1184040,-1110330,-477360,-80730],[1,-156,4308,-29320,-12000,320496,246484,-1070712,-1644435,175500,1797120,1291680,296010],[1,-184,6436,-67400,174200,424936,-1249164,-1842984,2296125,3978000,-215280,-2368080,-888030],[1,-212,8970,-125780,631405,-550584,-3069612,3673800,6677775,-5112900,-6808230,1776060,2220075],[1,-240,11910,-208520,1511865,-4262544,737100,14320800,-11504025,-15787200,13912470,5920200,-4686825],[1,-268,15256,-319680,2999295,-13323960,25159680,-2583360,-51061725,46374900,14603160,-29995680,8436285],[1,-296,19008,-463320,5308875,-31505760,99459360,-156293280,73262475,108537000,-164976240,79761240,-13037895],[1,-324,23166,-643500,8687250,-63938160,273513240,-703319760,1098937125,-1031101500,556794810,-156454740,17383860]]
private def V_12_28 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-17,-253,-1375,-4290,-8778,-12474,-12606,-9075,-4565,-1529,-307,-28],[1,-46,-137,1380,10500,33852,65478,83616,72705,42850,16451,3724,378],[1,-75,414,3990,4410,-33138,-142800,-276912,-320535,-235115,-107814,-28350,-3276],[1,-104,1400,1960,-27055,-83888,-8008,353200,762035,797720,470736,150696,20475],[1,-133,2821,-9205,-52430,57806,444682,451046,-518315,-1515465,-1380015,-585585,-98280],[1,-162,4677,-34000,-4290,381156,219178,-1391208,-1923075,466830,2420145,1670760,376740],[1,-191,6968,-76920,220750,451046,-1623076,-2036052,3281265,4928625,-718380,-3283020,-1184040],[1,-220,9694,-142460,762035,-829304,-3589740,5250024,7929675,-7710300,-8691930,2960100,3108105],[1,-249,12855,-235115,1794870,-5455674,1960686,17743050,-17348175,-19218225,20572695,7252245,-6906900],[1,-278,16451,-359380,3530520,-16560180,33882030,-8620560,-65189475,68575650,14849835,-42822780,13123110],[1,-307,20482,-519750,6216210,-38648610,128648520,-216679320,122104125,132957825,-235525290,122880030,-21474180],[1,-336,24948,-720720,10135125,-77837760,348107760,-937759680,1538511975,-1519518000,866125260,-257690160,30421755]]
private def V_12_29 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-18,-264,-1430,-4455,-9108,-12936,-13068,-9405,-4730,-1584,-318,-29],[1,-48,-129,1570,11520,36792,70854,90252,78345,46120,17691,4002,406],[1,-78,471,4260,3780,-40068,-164346,-314208,-361215,-263870,-120669,-31668,-3654],[1,-108,1536,1680,-31395,-90888,10584,440112,911355,940180,550536,175392,23751],[1,-138,3066,-11130,-56805,82236,522732,467916,-739065,-1914290,-1699110,-712530,-118755],[1,-168,5061,-39130,5670,448056,172522,-1772364,-2213715,876960,3206385,2137590,475020],[1,-198,7521,-87280,275070,467916,-2067758,-2191704,4537485,6005610,-1475955,-4478760,-1560780],[1,-228,10446,-160540,911355,-1182504,-4132268,7259976,9211995,-11196900,-10891530,4682340,4292145],[1,-258,13836,-263870,2115405,-6891444,3683232,21620196,-25193025,-22789650,29654820,8584290,-10015005],[1,-288,17691,-402230,4129020,-20389320,44889390,-17711460,-81686475,98849400,12876435,-60090030,20030010],[1,-318,22011,-580580,7234920,-47026980,164594430,-295598160,193146525,157378650,-330495165,185732820,-34597290],[1,-348,26796,-803880,11756745,-94053960,438918480,-1236137760,2124611775,-2203301100,1321980660,-415167480,51895935]]
private def V_12_30 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-19,-275,-1485,-4620,-9438,-13398,-13530,-9735,-4895,-1639,-329,-30],[1,-50,-120,1770,12585,39852,76440,97140,84195,49510,18976,4290,435],[1,-81,531,4529,3006,-47754,-187866,-354654,-405171,-294869,-134505,-35235,-4060],[1,-112,1678,1336,-36085,-97664,33908,540688,1081031,1100720,640030,203000,27405],[1,-143,3321,-13265,-61040,111090,608090,472550,-1014135,-2390035,-2074051,-860517,-142506],[1,-174,5460,-44730,18165,521220,102480,-2220420,-2508645,1435210,4187484,2707614,593775],[1,-205,8095,-98515,337930,472550,-2590490,-2289550,6112765,7202295,-2568501,-6022575,-2035800],[1,-236,11226,-180076,1081031,-1622616,-4682804,9780424,10458531,-15784236,-13402350,7125300,5852925],[1,-267,14853,-294869,2476620,-8604126,6027882,25928262,-35514531,-26267475,41818725,9754875,-14307150],[1,-298,18976,-448350,4800225,-24888612,58624776,-30822012,-100517625,139395750,7283640,-82981470,30045015],[1,-329,23595,-645975,8373750,-56794122,208486278,-397489950,293918625,178839375,-456398085,275867865,-54627300],[1,-360,28710,-893200,13565475,-112864752,548648100,-1612353600,2897197875,-3147573000,1982970990,-655527600,86493225]]
private def V_12_31 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-20,-286,-1540,-4785,-9768,-13860,-13992,-10065,-5060,-1694,-340,-31],[1,-52,-110,1980,13695,43032,82236,104280,90255,53020,20306,4588,465],[1,-84,594,4796,2079,-56232,-213444,-398376,-452529,-328196,-149358,-39060,-4495],[1,-116,1826,924,-41129,-104104,62524,656216,1272799,1280796,739970,233740,31465],[1,-148,3586,-15620,-65065,144760,700700,461560,-1352065,-2953060,-2511806,-1032052,-169911],[1,-180,5874,-50820,33495,600600,4620,-2741640,-2797905,2175580,5399394,3398220,736281],[1,-212,8690,-110660,410135,461560,-3198580,-2305160,8059535,8504540,-4094046,-7993908,-2629575],[1,-244,12034,-201124,1272799,-2163304,-5222756,12895256,11580019,-21716244,-16198182,10518300,7888725],[1,-276,15906,-328196,2881791,-10631016,9137436,30616344,-48861549,-29310996,57850650,10518300,-20160075],[1,-308,20306,-497860,5549775,-30141672,75591516,-49128552,-121486365,192835500,-3856710,-112896420,44352165],[1,-340,25234,-716100,9641775,-68115432,261662940,-527597928,433879875,192835500,-620930310,403201500,-84672315],[1,-372,30690,-988900,15575175,-134569512,680323644,-2082623400,3904918875,-4435216500,2927242890,-1016067780,141120525]]
private def V_12_32 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-21,-297,-1595,-4950,-10098,-14322,-14454,-10395,-5225,-1749,-351,-32],[1,-54,-99,2200,14850,46332,88242,111672,96525,56650,21681,4896,496],[1,-87,660,5060,990,-65538,-241164,-445500,-503415,-363935,-165264,-43152,-4960],[1,-120,1980,440,-46530,-110088,97020,788040,1488465,1481920,851136,267840,35960],[1,-153,3861,-18205,-68805,183645,800415,431145,-1762200,-3614600,-3019896,-1229832,-201376],[1,-186,6303,-57420,51975,686070,-125895,-3342240,-3069000,3137200,6882744,4228896,906192],[1,-219,9306,-123750,492525,431145,-3899280,-2209680,10434600,9889000,-6170736,-10485936,-3365856],[1,-252,12870,-223740,1488465,-2819520,-5728800,16695360,12460140,-29271440,-19224216,15146352,10518300],[1,-285,16995,-363935,3334320,-13012560,13176240,35600400,-65860740,-31447020,78676884,10518300,-28048800],[1,-318,21681,-550880,6383520,-36238752,96358416,-74048832,-144181620,262256280,-23140260,-151463520,64512240],[1,-351,26928,-791120,11048400,-81168912,325624992,-692071776,624787020,192835500,-833049360,580610160,-129024480],[1,-384,32736,-1091200,17800200,-159489792,837321408,-2665757952,5206558500,-6170736000,4257807840,-1548293760,225792840]]
private def V_12_33 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-22,-308,-1650,-5115,-10428,-14784,-14916,-10725,-5390,-1804,-362,-33],[1,-56,-87,2430,16050,49752,94458,119316,103005,60400,23101,5214,528],[1,-90,729,5320,-270,-75708,-271110,-496152,-557955,-402170,-182259,-47520,-5456],[1,-124,2140,-120,-52290,-115488,138012,937560,1729905,1705660,974336,305536,40920],[1,-158,4146,-21030,-72180,228150,906990,377070,-2254725,-4386800,-3606416,-1456752,-237336],[1,-192,6747,-64550,73935,777420,-294315,-4028310,-3306600,4364800,8683224,5221392,1107568],[1,-226,9943,-137820,585975,377070,-4699695,-1969440,13299000,11321200,-8939656,-13607264,-4272048],[1,-260,13734,-247980,1729905,-3607560,-6172320,21278400,12951180,-38764880,-22388696,21360240,13884156],[1,-294,18120,-402170,3837735,-15792480,18332160,40756320,-87220980,-32040360,105377184,9256104,-38567100],[1,-328,23101,-607530,7307520,-43276992,121565136,-107275872,-167915220,351257280,-53993940,-200548920,92561040],[1,-362,28677,-871200,12603360,-96145632,402047184,-898079424,881109900,169695240,-1103019060,824634720,-193536720],[1,-396,34848,-1200320,20255400,-187970112,1023392832,-3383462016,6872657220,-8484762000,6109028640,-2322440640,354817320]]
private def V_12_34 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-23,-319,-1705,-5280,-10758,-15246,-15378,-11055,-5555,-1859,-373,-34],[1,-58,-74,2670,17295,53292,100884,127212,109695,64270,24566,5542,561],[1,-93,801,5575,-1710,-86778,-303366,-550458,-616275,-442985,-200379,-52173,-5984],[1,-128,2306,-760,-58410,-120168,186144,1106232,1999065,1953640,1110406,347072,46376],[1,-163,4441,-24105,-75105,278685,1020075,294645,-2840700,-5282750,-4280056,-1715912,-278256],[1,-198,7206,-72230,99720,874350,-506310,-4805730,-3492225,5909200,10851984,6399888,1344904],[1,-233,10601,-152905,691395,294645,-5606685,-1545555,16717800,12753400,-12567896,-17483752,-5379616],[1,-268,14626,-273900,1999065,-4545120,-6518820,26748480,12869340,-50549840,-25553176,29587888,18156204],[1,-303,19281,-442985,4395690,-19017900,24818640,45912240,-113737140,-30260340,139197564,6052068,-52451256],[1,-338,24566,-667930,8328045,-51360672,151927776,-150814752,-191648820,463991880,-100867800,-262256280,131128140],[1,-373,30481,-956505,14316720,-113250192,492791376,-1153927632,1220500380,110954580,-1442409540,1156311780,-286097760],[1,-408,37026,-1316480,22956120,-220378752,1242691296,-4260655872,8987320980,-11539276320,8654457240,-3433173120,548354040]]
private def V_12_35 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-24,-330,-1760,-5445,-11088,-15708,-15840,-11385,-5720,-1914,-384,-35],[1,-60,-60,2920,18585,56952,107520,135360,116595,68260,26076,5880,595],[1,-96,876,5824,-3339,-98784,-338016,-608544,-678501,-486464,-219660,-57120,-6545],[1,-132,2478,-1484,-64890,-123984,242088,1295568,2297961,2227540,1260210,392700,52360],[1,-168,4746,-27440,-77490,335664,1139208,178704,-3532095,-6316520,-5050122,-2010624,-324632],[1,-204,7680,-80480,129690,976464,-767976,-5680080,-3603915,7827820,13446048,7791168,1623160],[1,-240,11280,-169040,809730,178704,-6626760,-893520,20759805,14122240,-17251872,-22260480,-6724520],[1,-276,15546,-301556,2297961,-5651352,-6727308,33215688,11989692,-65019152,-28521240,40347120,23535820],[1,-312,20478,-486464,5011965,-22739472,32876844,50840064,-146293092,-25043040,181562040,0,-70607460],[1,-348,26076,-732200,9451575,-60601464,188244672,-207022464,-213909300,605206800,-169457904,-338915808,183579396],[1,-384,32340,-1047200,16198875,-132701184,599919936,-1469191680,1664318700,0,-1864036944,1602147456,-417225900],[1,-420,39270,-1439900,25918200,-257108544,1499799840,-5325819840,11650230900,-15533641200,12116240136,-5006710800,834451800]]
private def V_12_36 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-25,-341,-1815,-5610,-11418,-16170,-16302,-11715,-5885,-1969,-395,-36],[1,-62,-45,3180,19920,60732,114366,143760,123705,72370,27631,6228,630],[1,-99,954,6066,-5166,-111762,-375144,-670536,-744759,-532691,-240138,-62370,-7140],[1,-136,2656,-2296,-71729,-126784,306544,1507136,2628679,2529096,1424640,442680,58905],[1,-173,5061,-31045,-79240,399504,1263808,23584,-4341825,-7503195,-5926557,-2344419,-376992],[1,-210,8169,-89320,164220,1083264,-1085840,-6656544,-3615885,10185210,16528743,9424800,1947792],[1,-247,11980,-186260,941960,23584,-7765968,37200,25497195,15346155,-23220912,-28103856,-8347680],[1,-284,16494,-331004,2628679,-6946920,-6749652,40795512,10040778,-82606128,-31025544,54259920,30260340],[1,-321,21711,-532691,5690466,-27011502,42777882,55246158,-185863788,-15049012,234082860,-10086780,-94143280],[1,-358,27631,-800460,10684800,-71118684,231402402,-278650944,-232691580,780276200,-266963444,-433059088,254186856],[1,-395,34254,-1143450,18260550,-154731654,725709600,-1854854496,2238221700,-184924300,-2381824984,2195250120,-600805296],[1,-432,41580,-1570800,29157975,-298577664,1799759808,-6611362560,14978868300,-20711521600,16776332496,-7209663552,1251677700]]
private def V_12_37 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-26,-352,-1870,-5775,-11748,-16632,-16764,-12045,-6050,-2024,-406,-37],[1,-64,-29,3450,21300,64632,121422,152412,131025,76600,29231,6586,666],[1,-102,1035,6300,-7200,-125748,-414834,-736560,-815175,-581750,-261849,-67932,-7770],[1,-140,2840,-3200,-78925,-128408,380240,1742560,2993375,2860100,1604616,497280,66045],[1,-178,5386,-34930,-80255,470624,1393168,-176896,-5283785,-8858910,-6919962,-2721054,-435897],[1,-216,8673,-98770,203700,1194144,-1466864,-7739808,-3498165,13053600,20170143,11333322,2324784],[1,-254,12701,-204600,1089100,-176896,-9029776,1303584,31005075,16322550,-30741117,-35203872,-10295472],[1,-292,17470,-362300,2993375,-8454056,-6529908,49608120,6698850,-103785000,-32713032,72068304,38608020],[1,-330,22980,-581750,6435225,-31892076,54825120,58761180,-233516250,1383800,298568688,-25738680,-124403620],[1,-368,29231,-872830,12034620,-83039544,282382002,-368893404,-245347740,995228960,-402381364,-547375928,348330136],[1,-406,36223,-1245420,20512800,-179589564,872665794,-2323455552,2972817540,-471875800,-3010567604,2976639344,-854992152],[1,-444,43956,-1709400,32692275,-345230424,2148100416,-8154013824,19110969900,-27368796400,22989788976,-10259905824,1852482996]]
private def V_12_38 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-27,-363,-1925,-5940,-12078,-17094,-17226,-12375,-6215,-2079,-417,-38],[1,-66,-12,3730,22725,68652,128688,161316,138555,80950,30876,6954,703],[1,-105,1119,6525,-9450,-140778,-457170,-806742,-889875,-633725,-284829,-73815,-8436],[1,-144,3030,-4200,-86475,-128688,463932,2003520,3394275,3222400,1801086,556776,73815],[1,-183,5721,-39105,-80430,549444,1526448,-429456,-6372885,-10400885,-8041617,-3144519,-501942],[1,-222,9192,-108850,248535,1308384,-1918448,-8933952,-3216225,16513470,24447528,13552434,2760681],[1,-261,13443,-224095,1252200,-429456,-10422944,2969472,37360935,16924725,-40119507,-43776513,-12620256],[1,-300,18474,-395500,3394275,-10196616,-6003620,59777496,1581750,-129070800,-33128172,94651920,48903492],[1,-339,24285,-633725,7250400,-37443186,69356574,60929010,-290409300,26292200,377030148,-48903492,-163011640],[1,-378,30876,-949430,13508145,-96499404,342265392,-481434084,-248461290,1256767160,-586841904,-684648888,472733756],[1,-417,38247,-1353275,22967010,-207538254,1043537418,-2889249858,3904391700,-896564020,-3765568884,3996749028,-1203322288],[1,-456,46398,-1855920,36538425,-397538064,2550869244,-9995242752,24207228540,-35862560800,31200427896,-14439867456,2707475148]]
private def V_12_39 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-28,-374,-1980,-6105,-12408,-17556,-17688,-12705,-6380,-2134,-428,-39],[1,-68,6,4020,24195,72792,136164,170472,146295,85420,32566,7332,741],[1,-108,1206,6740,-11925,-156888,-502236,-881208,-968985,-688700,-309114,-80028,-9139],[1,-148,3226,-5300,-94375,-127448,558404,2291752,3833675,3617900,2015026,621452,82251],[1,-188,6066,-43580,-79655,636384,1662668,-741376,-7625085,-12147460,-9303502,-3619044,-575757],[1,-228,9726,-119580,299145,1425144,-2448432,-10242336,-2730585,20654140,29445858,16121196,3262623],[1,-268,14206,-244780,1432345,-741376,-11949392,5105984,44644015,16998540,-51708462,-54066324,-15380937],[1,-308,19506,-430660,3833675,-12200136,-5097092,71430424,-5757570,-159018600,-31694052,123047496,61523748],[1,-348,25626,-688700,8140275,-43730856,86747388,61194744,-357791850,62145200,471682068,-82031664,-211915132],[1,-388,32566,-1030380,15112695,-111642024,412242012,-620501544,-237705390,1572273560,-833988584,-847660528,635745396],[1,-428,40326,-1467180,25634895,-238856904,1241332092,-3568377384,5075709210,-1503913840,-4662132904,5317143312,-1676056044],[1,-468,48906,-2010580,40714245,-455999544,3014663652,-12181702104,30454255260,-46621329040,41959196136,-20112672528,3910797436]]
private def V_12_40 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-29,-385,-2035,-6270,-12738,-18018,-18150,-13035,-6545,-2189,-439,-40],[1,-70,25,4320,25710,77052,143850,179880,154245,90010,34301,7720,780],[1,-111,1296,6944,-14634,-174114,-550116,-960084,-1052631,-746759,-334740,-86580,-9880],[1,-152,3428,-6504,-102620,-124504,664468,2609048,4313941,4048560,2247440,691600,91390],[1,-193,6421,-48365,-77815,731863,1800701,-1120517,-9057430,-14118130,-10718318,-4149106,-658008],[1,-234,10275,-130980,355965,1543458,-3065097,-11667480,-1996410,25574380,35258262,19082232,3838380],[1,-275,14990,-266690,1630655,-1120517,-13612060,7791940,52934570,16358810,-65910468,-66349140,-18643560],[1,-316,20566,-467836,4313941,-14491888,-3726632,84695312,-15837887,-194222028,-27691170,158470260,76904685],[1,-357,27003,-746759,9109260,-50825268,107412396,58891716,-436999563,111907055,584941695,-128174475,-273438880],[1,-398,34301,-1115800,16855800,-128619816,493615668,-790925616,-207683775,1949805650,-1160406247,-1039067744,847660528],[1,-439,42460,-1587300,28528500,-273840996,1469331864,-4379043240,6536898225,-2349865375,-5714872592,7012464368,-2311801440],[1,-480,51480,-2173600,45238050,-521142336,3546663120,-14765699520,38067819075,-60156553600,55945594848,-27741617280,5586853480]]
private def V_12_41 : List (List ℤ) := [[1,12,66,220,495,792,924,792,495,220,66,12,1],[1,-30,-396,-2090,-6435,-13068,-18480,-18612,-13365,-6710,-2244,-450,-41],[1,-72,45,4630,27270,81432,151746,189540,162405,94720,36081,8118,820],[1,-114,1389,7136,-17586,-192492,-600894,-1043496,-1140939,-807986,-361743,-93480,-10660],[1,-156,3636,-7816,-111204,-119664,782964,2957256,4837509,4516396,2499360,767520,101270],[1,-198,6786,-53470,-74790,836298,1939266,-1575342,-10688085,-16333580,-12299508,-4739436,-749398],[1,-240,10839,-143070,419445,1662228,-3777165,-13210938,-963090,31383040,41986542,22481940,4496388],[1,-282,15795,-289860,1848285,-1575342,-15412761,11114280,62313030,14785420,-83183178,-80934984,-22481940],[1,-324,21654,-507084,4837509,-17100936,-1797768,99700848,-29256903,-235310972,-20233746,202337460,95548245],[1,-366,28416,-807986,10161891,-58800888,131808768,53227512,-529449687,179106122,719422080,-191096490,-350343565],[1,-408,36081,-1205810,18745200,-147594096,587811588,-998198136,-151753095,2398073600,-1586100867,-1261236834,1121099408],[1,-450,44649,-1713800,31660200,-312802776,1731109380,-5341708944,8346420225,-3503435650,-6936802587,9172631520,-3159461968],[1,-492,54120,-2345200,50128650,-593523216,4154662512,-17805696480,47296381275,-77075584300,73992560928,-37913543616,7898654920]]
private def Vtab12 : ℕ → List (List ℤ)
  | 0 => V_12_0
  | 1 => V_12_1
  | 2 => V_12_2
  | 3 => V_12_3
  | 4 => V_12_4
  | 5 => V_12_5
  | 6 => V_12_6
  | 7 => V_12_7
  | 8 => V_12_8
  | 9 => V_12_9
  | 10 => V_12_10
  | 11 => V_12_11
  | 12 => V_12_12
  | 13 => V_12_13
  | 14 => V_12_14
  | 15 => V_12_15
  | 16 => V_12_16
  | 17 => V_12_17
  | 18 => V_12_18
  | 19 => V_12_19
  | 20 => V_12_20
  | 21 => V_12_21
  | 22 => V_12_22
  | 23 => V_12_23
  | 24 => V_12_24
  | 25 => V_12_25
  | 26 => V_12_26
  | 27 => V_12_27
  | 28 => V_12_28
  | 29 => V_12_29
  | 30 => V_12_30
  | 31 => V_12_31
  | 32 => V_12_32
  | 33 => V_12_33
  | 34 => V_12_34
  | 35 => V_12_35
  | 36 => V_12_36
  | 37 => V_12_37
  | 38 => V_12_38
  | 39 => V_12_39
  | 40 => V_12_40
  | 41 => V_12_41
  | _ => []
private theorem hVtab12 : ((List.range 42).all fun d => checkVMat 12 d (Vtab12 d)) = true := rfl
private def dFin12_12 : ℤ := 37104806138400000000
private def LFin12_12 : List (List ℤ) := [[0,-1539420758219198250,-76547615109804000,-37642826169190350,-665514502766040,-2176830695314800,-1509229742630400,-1298743784903100,-1093657217033880,-947821159973070,-869594966001000,-645849756124650,-6555293453016000],[1539420758219198250,0,1595801587627050,-297472618200420,186610422132250,120082783082725,88418982092775,43340962567750,22403547594940,22300630027200,43409552801550,23081068776150,113714059397400],[76547615109804000,-1595801587627050,0,-106213632739560,-37235823482160,-11577746991525,-3909644095950,-2609109848925,-889392204240,59077509660,-944242745700,-9684132560550,-49407783188400],[37642826169190350,297472618200420,106213632739560,0,3378640865142,3095235501330,1862241533730,1242919196130,1124281114572,872209790370,566028998730,2737819131390,23159377914120],[665514502766040,-186610422132250,37235823482160,-3378640865142,0,-198760991170,-97053544140,43940092990,183828418232,-7546000170,157014477400,-29076971070,-14763084635040],[2176830695314800,-120082783082725,11577746991525,-3095235501330,198760991170,0,175700145600,242300740850,112332123870,124127257995,367978345525,15741257700,12858259858500],[1509229742630400,-88418982092775,3909644095950,-1862241533730,97053544140,-175700145600,0,-131588375325,-2951945820,-225980192925,-372509274450,-503597472300,-12582046978200],[1298743784903100,-43340962567750,2609109848925,-1242919196130,-43940092990,-242300740850,131588375325,0,86647492330,178110522240,112153393975,795309408600,13222047713700],[1093657217033880,-22403547594940,889392204240,-1124281114572,-183828418232,-112332123870,2951945820,-86647492330,0,-199440911880,-309761775680,-357461338920,-15868993549920],[947821159973070,-22300630027200,-59077509660,-872209790370,7546000170,-124127257995,225980192925,-178110522240,199440911880,0,451625796720,-423928247400,21069417176640],[869594966001000,-43409552801550,944242745700,-566028998730,-157014477400,-367978345525,372509274450,-112153393975,309761775680,-451625796720,0,183977703000,-26478323928000],[645849756124650,-23081068776150,9684132560550,-2737819131390,29076971070,-15741257700,503597472300,-795309408600,357461338920,423928247400,-183977703000,0,24511863222000],[6555293453016000,-113714059397400,49407783188400,-23159377914120,14763084635040,-12858259858500,12582046978200,-13222047713700,15868993549920,-21069417176640,26478323928000,-24511863222000,0]]
private theorem rFin12_12 : checkFinTab 12 12 dFin12_12 Vtab12 LFin12_12 = true := rfl
private theorem certFin12_12 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((12 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 12 dFin12_12 Vtab12 LFin12_12 (by omega) (by omega) (by simp [dFin12_12])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_12
private def dFin12_13 : ℤ := 2283372685440000000
private def LFin12_13 : List (List ℤ) := [[0,-104569929229481760,-3463305652194456,-2303405871067080,-53240228136560,-114695247480404,-84082552795248,-75232354870564,-54382258861696,-37891126702656,-37394773843896,-56945692865160,-330547835051280],[104569929229481760,0,74674481347926,-2845579285056,9917596835804,8228529390791,5053476075756,2348774374291,1269614933792,999024194184,1332868887846,2749800334380,4795883691060],[3463305652194456,-74674481347926,0,-5982768516450,-1515932554520,-289556912090,-148369648992,-130789738570,-58972002432,29909355504,37457852364,-310277452080,-1902372942120],[2303405871067080,2845579285056,5982768516450,0,128461231804,170672877874,119292657378,74261823514,49157431360,31630706748,33690685410,142686482940,766323178740],[53240228136560,-9917596835804,1515932554520,-128461231804,0,-5574194534,-4208190348,3060023074,3711870016,-1968718472,-2252223760,-24754858472,-452302179056],[114695247480404,-8228529390791,289556912090,-170672877874,5574194534,0,-3705412578,-748971471,3593007792,9459654577,11997716054,14180721514,419645780890],[84082552795248,-5053476075756,148369648992,-119292657378,4208190348,3705412578,0,-4612065796,-7754138608,-11679838170,-15189200964,-14472220044,-423854499180],[75232354870564,-2348774374291,130789738570,-74261823514,-3060023074,748971471,4612065796,0,6616129688,5864026217,11404596014,8691615954,417990143410],[54382258861696,-1269614933792,58972002432,-49157431360,-3711870016,-3593007792,7754138608,-6616129688,0,-14915939752,-6462897616,-29035756680,-454072435040],[37891126702656,-999024194184,-29909355504,-31630706748,1968718472,-9459654577,11679838170,-5864026217,14915939752,0,25348170456,44707901616,584475624936],[37394773843896,-1332868887846,-37457852364,-33690685410,2252223760,-11997716054,15189200964,-11404596014,6462897616,-25348170456,0,-12242777400,-763325110800],[56945692865160,-2749800334380,310277452080,-142686482940,24754858472,-14180721514,14472220044,-8691615954,29035756680,-44707901616,12242777400,0,747894054600],[330547835051280,-4795883691060,1902372942120,-766323178740,452302179056,-419645780890,423854499180,-417990143410,454072435040,-584475624936,763325110800,-747894054600,0]]
private theorem rFin12_13 : checkFinTab 12 13 dFin12_13 Vtab12 LFin12_13 = true := rfl
private theorem certFin12_13 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((13 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 13 dFin12_13 Vtab12 LFin12_13 (by omega) (by omega) (by simp [dFin12_13])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_13
private def dFin12_14 : ℤ := 2446470734400000000
private def LFin12_14 : List (List ℤ) := [[0,-114598212151629690,-4470680673681300,-2280743045122050,-36368192915520,-96898232104020,-91926870503220,-77757241917060,-49717043930400,-27847690254720,-23561040709620,-55343279292840,-238398287838480],[114598212151629690,0,178329638004135,8250656431680,7557299514600,6845864007900,4792553245305,2206307914530,1110543243150,226208483460,633807338595,1276458293880,4503880444140],[4470680673681300,-178329638004135,0,-6092057951235,-1074822002160,-133560443865,-136428940710,-212794090125,-89263968000,-32325258870,29274063630,-317324078820,-1553126841000],[2280743045122050,-8250656431680,6092057951235,0,72948563136,128927709045,155635993440,58288893300,19308549486,17516988450,15675870465,218235075660,580068159300],[36368192915520,-7557299514600,1074822002160,-72948563136,0,61762330,-678836460,1143911870,877277376,-1092204600,-2380740480,-22676633280,-217722027600],[96898232104020,-6845864007900,133560443865,-128927709045,-61762330,0,1274535240,-585985390,5369923560,3904271775,7549537725,14375371290,208427046030],[91926870503220,-4792553245305,136428940710,-155635993440,678836460,-1274535240,0,-4955823855,-4506662700,-6625195515,-5686954830,-594573930,-273095174340],[77757241917060,-2206307914530,212794090125,-58288893300,-1143911870,585985390,4955823855,0,6191692500,2638279350,7944511785,11618685120,274818622050],[49717043930400,-1110543243150,89263968000,-19308549486,-877277376,-5369923560,4506662700,-6191692500,0,-8004508260,-3232584600,-29039384220,-234775186800],[27847690254720,-226208483460,32325258870,-17516988450,1092204600,-3904271775,6625195515,-2638279350,8004508260,0,11176613280,11535150060,181815501420],[23561040709620,-633807338595,-29274063630,-15675870465,2380740480,-7549537725,5686954830,-7944511785,3232584600,-11176613280,0,-26484426360,-223863416280],[55343279292840,-1276458293880,317324078820,-218235075660,22676633280,-14375371290,594573930,-11618685120,29039384220,-11535150060,26484426360,0,619316761140],[238398287838480,-4503880444140,1553126841000,-580068159300,217722027600,-208427046030,273095174340,-274818622050,234775186800,-181815501420,223863416280,-619316761140,0]]
private theorem rFin12_14 : checkFinTab 12 14 dFin12_14 Vtab12 LFin12_14 = true := rfl
private theorem certFin12_14 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((14 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 14 dFin12_14 Vtab12 LFin12_14 (by omega) (by omega) (by simp [dFin12_14])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_14
private def dFin12_15 : ℤ := 5936768982144000000
private def LFin12_15 : List (List ℤ) := [[0,-263157322853678946,-9744844130442036,-6651143391211578,-258147359239728,-230689297777764,-192219088019220,-166561121556312,-84058637350968,-35702493172668,-20659742756184,-94952535082020,-487589528509776],[263157322853678946,0,571415722849188,10369889499900,15232420891156,15123192081403,8828580670617,3976986569892,1556525414598,639282186900,509209923264,790571919060,1365239014524],[9744844130442036,-571415722849188,0,-6354602411850,-1270555205808,-245264019714,-200457821574,-355167047970,-229349646372,-267905349558,-202308824088,-556165423044,-1363473543600],[6651143391211578,-10369889499900,6354602411850,0,490483978656,502668737865,322391696589,174990338838,86088374274,42872960466,53218371360,178603404336,636144490296],[258147359239728,-15232420891156,1270555205808,-490483978656,0,-48129334764,-8248470924,-1427301134,-1244550720,-6666261336,-17468104136,-26016564,-362653799424],[230689297777764,-15123192081403,245264019714,-502668737865,48129334764,0,14504017368,-4406566598,21405435156,769357176,15334582438,-16993112346,404572574196],[192219088019220,-8828580670617,200457821574,-322391696589,8248470924,-14504017368,0,-14398404492,-12967723488,-6508427418,-17629087668,4670350236,-364329972684],[166561121556312,-3976986569892,355167047970,-174990338838,1427301134,4406566598,14398404492,0,15074183796,1873678464,10938473742,3948699888,354769304610],[84058637350968,-1556525414598,229349646372,-86088374274,1244550720,-21405435156,12967723488,-15074183796,0,-6976944576,-3997173432,-14397147660,-256263608832],[35702493172668,-639282186900,267905349558,-42872960466,6666261336,-769357176,6508427418,-1873678464,6976944576,0,7628629680,-18871938792,262427231808],[20659742756184,-509209923264,202308824088,-53218371360,17468104136,-15334582438,17629087668,-10938473742,3997173432,-7628629680,0,26322222780,-248721025896],[94952535082020,-790571919060,556165423044,-178603404336,26016564,16993112346,-4670350236,-3948699888,14397147660,18871938792,-26322222780,0,496511511804],[487589528509776,-1365239014524,1363473543600,-636144490296,362653799424,-404572574196,364329972684,-354769304610,256263608832,-262427231808,248721025896,-496511511804,0]]
private theorem rFin12_15 : checkFinTab 12 15 dFin12_15 Vtab12 LFin12_15 = true := rfl
private theorem certFin12_15 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((15 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 15 dFin12_15 Vtab12 LFin12_15 (by omega) (by omega) (by simp [dFin12_15])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_15
private def dFin12_16 : ℤ := 27828604603800000000
private def LFin12_16 : List (List ℤ) := [[0,-1208816957496800850,-43898963164311120,-32968329240146904,-1187573651110464,-1749942392957790,-698307576273720,-480222281269770,-253276287571896,-143486738729676,-160530056692020,-297961060586310,-1952171059386240],[1208816957496800850,0,2858095221381540,264294310118013,63229055839408,37185345026530,26472629381040,15955688607240,8449656028962,3485180337897,520077565890,-318051584730,2439247151880],[43898963164311120,-2858095221381540,0,-20013613725798,-3620050934868,-448220933175,-1009206247950,-1415246954580,-1338352655172,-1079265634782,-858598603920,-900155366910,-1619572164840],[32968329240146904,-264294310118013,20013613725798,0,2943003471090,2245607787606,1551496325823,782376584532,427128520470,176474182275,139688006634,399334785642,1282850728488],[1187573651110464,-63229055839408,3620050934868,-2943003471090,0,-47749654104,16886183868,-9361179188,24674590800,290286480,37062744844,-24379569678,-1154646594192],[1749942392957790,-37185345026530,448220933175,-2245607787606,47749654104,0,26625722175,-6297377810,52241403306,-2291681589,10712247610,-26058993420,1081378497570],[698307576273720,-26472629381040,1009206247950,-1551496325823,-16886183868,-26625722175,0,-68234505630,-32408745432,-18770652567,10168411680,15104334690,-998749960740],[480222281269770,-15955688607240,1415246954580,-782376584532,9361179188,6297377810,68234505630,0,43167031572,-9648689568,9693625410,7699307280,900179094570],[253276287571896,-8449656028962,1338352655172,-427128520470,-24674590800,-52241403306,32408745432,-43167031572,0,-13569043740,7622939016,-19424244252,-805228400928],[143486738729676,-3485180337897,1079265634782,-176474182275,-290286480,2291681589,18770652567,9648689568,13569043740,0,5778932796,-26542348812,728034574932],[160530056692020,-520077565890,858598603920,-139688006634,-37062744844,-10712247610,-10168411680,-9693625410,-7622939016,-5778932796,0,6535090800,-645738307200],[297961060586310,318051584730,900155366910,-399334785642,24379569678,26058993420,-15104334690,-7699307280,19424244252,26542348812,-6535090800,0,466914086100],[1952171059386240,-2439247151880,1619572164840,-1282850728488,1154646594192,-1081378497570,998749960740,-900179094570,805228400928,-728034574932,645738307200,-466914086100,0]]
private theorem rFin12_16 : checkFinTab 12 16 dFin12_16 Vtab12 LFin12_16 = true := rfl
private theorem certFin12_16 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((16 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 16 dFin12_16 Vtab12 LFin12_16 (by omega) (by omega) (by simp [dFin12_16])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_16
private def dFin12_17 : ℤ := 13095813931200000000
private def LFin12_17 : List (List ℤ) := [[0,-546095560224137220,-21354227933019360,-16861686519964788,-549039646880832,-965346557466810,-242041890357180,-127379826156930,-87201426385872,-68193294563808,-46591533159480,-68825171871720,-788328696743280],[546095560224137220,0,1455866250845070,138700684404018,22838253369332,11627965643915,8989306533300,5518435790045,3113863478172,1707550795638,1021090124250,819505038000,1171328267340],[21354227933019360,-1455866250845070,0,-9558834079050,-426573800688,33898147905,-586892498250,-811432093495,-589112309160,-415213908252,-197287627620,-265110243480,-574596270360],[16861686519964788,-138700684404018,9558834079050,0,1272319721244,900662299302,591276767778,280668606660,159182684292,65468570598,70691933898,61594646832,371679004620],[549039646880832,-22838253369332,426573800688,-1272319721244,0,-24701003742,3618082572,-12171200398,7744080624,-714545760,14761854152,-8818410312,-321671144592],[965346557466810,-11627965643915,-33898147905,-900662299302,24701003742,0,29591399565,4683632645,10262112642,-2469651717,6507117515,-622767840,306141977190],[242041890357180,-8989306533300,586892498250,-591276767778,-3618082572,-29591399565,0,-19111003215,-208456332,-7216449498,4934226150,3171213000,-283505236020],[127379826156930,-5518435790045,811432093495,-280668606660,12171200398,-4683632645,19111003215,0,5836281570,-5221273953,2155764135,-448441560,252364707630],[87201426385872,-3113863478172,589112309160,-159182684292,-7744080624,-10262112642,208456332,-5836281570,0,-2843647128,1139368272,-1822541112,-223835609760],[68193294563808,-1707550795638,415213908252,-65468570598,714545760,2469651717,7216449498,5221273953,2843647128,0,2286283608,1715866992,202841741592],[46591533159480,-1021090124250,197287627620,-70691933898,-14761854152,-6507117515,-4934226150,-2155764135,-1139368272,-2286283608,0,5898240600,-178388406000],[68825171871720,-819505038000,265110243480,-61594646832,8818410312,622767840,-3171213000,448441560,1822541112,-1715866992,-5898240600,0,122811103800],[788328696743280,-1171328267340,574596270360,-371679004620,321671144592,-306141977190,283505236020,-252364707630,223835609760,-202841741592,178388406000,-122811103800,0]]
private theorem rFin12_17 : checkFinTab 12 17 dFin12_17 Vtab12 LFin12_17 = true := rfl
private theorem certFin12_17 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((17 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 17 dFin12_17 Vtab12 LFin12_17 (by omega) (by omega) (by simp [dFin12_17])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_17
private def dFin12_18 : ℤ := 21098811333600000000
private def LFin12_18 : List (List ℤ) := [[0,-854787396719205444,-28114992598760208,-30936011406474132,-1122494372982816,-1614018538024434,-214399891287972,-98543620959366,-86919337223424,-87827113898568,-69841045213392,-127886958881352,-1269918461362320],[854787396719205444,0,2527680213082992,260202656413866,30578896287548,5720062194787,8796799817229,6913782584544,5100552320948,3512240122218,2224711207932,2021062834692,1422392183520],[28114992598760208,-2527680213082992,0,13680004628376,4041518362048,-183901536363,-1131920789058,-1235324355065,-841879694736,-696270097548,-417156807432,-492784856892,-524558616120],[30936011406474132,-260202656413866,-13680004628376,0,1852703423904,987382703400,660284462304,345123598668,238241131500,104450458050,130299818088,66681951048,286238163960],[1122494372982816,-30578896287548,-4041518362048,-1852703423904,0,-90305545100,-501635748,-11956157276,7232414608,-8133193404,13777887784,29321379144,-252380814000],[1614018538024434,-5720062194787,183901536363,-987382703400,90305545100,0,38145965718,5424821826,12378647466,-3415333011,9728376541,1679023926,255790597860],[214399891287972,-8796799817229,1131920789058,-660284462304,501635748,-38145965718,0,-10519715049,5598162540,-7358116419,7648872414,-1700828046,-254242183860],[98543620959366,-6913782584544,1235324355065,-345123598668,11956157276,-5424821826,10519715049,0,333882458,-4664847096,925203461,-205332204,245789719560],[86919337223424,-5100552320948,841879694736,-238241131500,-7232414608,-12378647466,-5598162540,-333882458,0,-1856446536,-537855472,1226847048,-236205160800],[87827113898568,-3512240122218,696270097548,-104450458050,8133193404,3415333011,7358116419,4664847096,1856446536,0,2948237040,3921409800,232483323240],[69841045213392,-2224711207932,417156807432,-130299818088,-13777887784,-9728376541,-7648872414,-925203461,537855472,-2948237040,0,9484171200,-236350892400],[127886958881352,-2021062834692,492784856892,-66681951048,-29321379144,-1679023926,1700828046,205332204,-1226847048,-3921409800,-9484171200,0,211716628200],[1269918461362320,-1422392183520,524558616120,-286238163960,252380814000,-255790597860,254242183860,-245789719560,236205160800,-232483323240,236350892400,-211716628200,0]]
private theorem rFin12_18 : checkFinTab 12 18 dFin12_18 Vtab12 LFin12_18 = true := rfl
private theorem certFin12_18 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((18 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 18 dFin12_18 Vtab12 LFin12_18 (by omega) (by omega) (by simp [dFin12_18])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_18
private def dFin12_19 : ℤ := 9994173789600000000
private def LFin12_19 : List (List ℤ) := [[0,-370571113823946156,-15529452373731924,-16542044237523582,-404929553073744,-763714061669919,-46416208662576,-20950181421258,-21894447906192,-24537448197576,-16403629515192,-43704709340292,-500962310097480],[370571113823946156,0,1355526626078892,98795614545594,13699782856018,-5395490232695,3184663607709,2724226245619,2052978585280,1505846954358,925689476844,735563981922,497893341330],[15529452373731924,-1355526626078892,0,8049410323812,1056129769436,-462997070074,-562489528308,-491047855120,-380522732332,-301040204436,-253364202576,-197322445992,-194615002260],[16542044237523582,-98795614545594,-8049410323812,0,559283905074,261407886177,188714040588,118024071105,88384695294,57596070492,38396537604,27203047578,93808437282],[404929553073744,-13699782856018,-1056129769436,-559283905074,0,-36113700119,-7151477070,-12232920503,-2505441960,-2105720148,-2299798376,4038003788,-70351203048],[763714061669919,5395490232695,462997070074,-261407886177,36113700119,0,7989392592,1194542598,3017458931,-193537659,1514550496,-1531070989,69296489535],[46416208662576,-3184663607709,562489528308,-188714040588,7151477070,-7989392592,0,-802145619,594705684,-278669421,14617428,-567772386,-70961448150],[20950181421258,-2724226245619,491047855120,-118024071105,12232920503,-1194542598,802145619,0,182615720,-378281253,16508338,-167857669,70967419005],[21894447906192,-2052978585280,380522732332,-88384695294,2505441960,-3017458931,-594705684,-182615720,0,39742584,-167117720,-215283292,-70416542112],[24537448197576,-1505846954358,301040204436,-57596070492,2105720148,193537659,278669421,378281253,-39742584,0,-466897284,594545616,71389237248],[16403629515192,-925689476844,253364202576,-38396537604,2299798376,-1514550496,-14617428,-16508338,167117720,466897284,0,2789598420,-72947037240],[43704709340292,-735563981922,197322445992,-27203047578,-4038003788,1531070989,567772386,167857669,215283292,-594545616,-2789598420,0,62825259420],[500962310097480,-497893341330,194615002260,-93808437282,70351203048,-69296489535,70961448150,-70967419005,70416542112,-71389237248,72947037240,-62825259420,0]]
private theorem rFin12_19 : checkFinTab 12 19 dFin12_19 Vtab12 LFin12_19 = true := rfl
private theorem certFin12_19 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((19 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 19 dFin12_19 Vtab12 LFin12_19 (by omega) (by omega) (by simp [dFin12_19])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_19
private def dFin12_20 : ℤ := 46472908121640000000
private def LFin12_20 : List (List ℤ) := [[0,-1761928375199858514,-73508140680320574,-76960418905291752,-1595640336495084,-3186037833637941,-126765453298842,-65298031344018,-74204294891148,-84418882034904,-69074913690018,-265035448729062,-1864274990359320],[1761928375199858514,0,6406825630152552,457632563040684,59869125964100,-32815326435688,13417321469889,10674340054049,8245306255850,8472344383521,5884179448047,2884922764812,2413940046210],[73508140680320574,-6406825630152552,0,40027540482333,4092701215842,-2769007564764,-2749161600378,-2065777461210,-1484611315488,-1138141913697,-967833062796,-876360926592,-971532819180],[76960418905291752,-457632563040684,-40027540482333,0,2005004185224,869482434504,662760447345,416088526515,309133762050,220450440294,186691694985,97707369204,384280889958],[1595640336495084,-59869125964100,-4092701215842,-2005004185224,0,-122980004549,-23179146714,-47010957835,-11840293148,3823043886,-15984502546,8772357198,-216279309288],[3186037833637941,32815326435688,2769007564764,-869482434504,122980004549,0,14487808803,4047309838,6543331299,-1042939611,2061648314,593575371,203270221875],[126765453298842,-13417321469889,2749161600378,-662760447345,23179146714,-14487808803,0,50130381,1812985086,500518845,-479848326,-15418730421,-213031986930],[65298031344018,-10674340054049,2065777461210,-416088526515,47010957835,-4047309838,-50130381,0,172391870,-203739165,-178017742,7180376511,205768298715],[74204294891148,-8245306255850,1484611315488,-309133762050,11840293148,-6543331299,-1812985086,-172391870,0,-171110016,-265895560,-8112999888,-194497307088],[84418882034904,-8472344383521,1138141913697,-220450440294,-3823043886,1042939611,-500518845,203739165,171110016,0,-476129556,15783473916,205440738048],[69074913690018,-5884179448047,967833062796,-186691694985,15984502546,-2061648314,479848326,178017742,265895560,476129556,0,2833525800,-238413014280],[265035448729062,-2884922764812,876360926592,-97707369204,-8772357198,-593575371,15418730421,-7180376511,8112999888,-15783473916,-2833525800,0,227210375700],[1864274990359320,-2413940046210,971532819180,-384280889958,216279309288,-203270221875,213031986930,-205768298715,194497307088,-205440738048,238413014280,-227210375700,0]]
private theorem rFin12_20 : checkFinTab 12 20 dFin12_20 Vtab12 LFin12_20 = true := rfl
private theorem certFin12_20 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((20 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 20 dFin12_20 Vtab12 LFin12_20 (by omega) (by omega) (by simp [dFin12_20])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_20
private def dFin12_21 : ℤ := 442599124968000000000
private def LFin12_21 : List (List ℤ) := [[0,-17303743942407668025,-759080085872282550,-704725835595161355,-12641128274299500,-28199846525313975,-329162123613150,-402008618143125,-701854644349320,-788049602747325,-595125931796550,-2303533510997175,-13344913799147700],[17303743942407668025,0,65380551930566025,4125527231508090,470007554854805,-379998781145500,104284267576425,87166456850900,80989696488665,86874888649500,57096022077825,27964291887450,21633617607525],[759080085872282550,-65380551930566025,0,401675852725605,25077760140810,-33151880935950,-27076120419750,-18648353180100,-12803457700650,-9547507857555,-7910964621300,-6912366194925,-7104116794950],[704725835595161355,-4125527231508090,-401675852725605,0,19576473479199,8315192535210,4664718985275,3251040281010,2376218360619,1532272348170,1161837012555,1235189933280,2744703858015],[12641128274299500,-470007554854805,-25077760140810,-19576473479199,0,-572247961115,-334218655050,-307601309965,-30684474236,65239331175,-43187472970,-111542996595,-1573380907560],[28199846525313975,379998781145500,33151880935950,-8315192535210,572247961115,0,18872993850,-18124182350,21333508575,-47312601000,-5065622050,104866419450,1356440382675],[329162123613150,-104284267576425,27076120419750,-4664718985275,334218655050,-18872993850,0,27580858800,15944812350,-7521852375,9588757050,-170254224825,-1329127327350],[402008618143125,-87166456850900,18648353180100,-3251040281010,307601309965,18124182350,-27580858800,0,5591207405,-2996663670,-12665270800,127358893200,1258466546925],[701854644349320,-80989696488665,12803457700650,-2376218360619,30684474236,-21333508575,-15944812350,-5591207405,0,-6388602045,-5291707750,-134361092775,-1178620804620],[788049602747325,-86874888649500,9547507857555,-1532272348170,-65239331175,47312601000,7521852375,2996663670,6388602045,0,8988192675,192745838250,1197696108105],[595125931796550,-57096022077825,7910964621300,-1161837012555,43187472970,5065622050,-9588757050,12665270800,5291707750,-8988192675,0,-98985466125,-1326590763750],[2303533510997175,-27964291887450,6912366194925,-1235189933280,111542996595,-104866419450,170254224825,-127358893200,134361092775,-192745838250,98985466125,0,1315296241875],[13344913799147700,-21633617607525,7104116794950,-2744703858015,1573380907560,-1356440382675,1329127327350,-1258466546925,1178620804620,-1197696108105,1326590763750,-1315296241875,0]]
private theorem rFin12_21 : checkFinTab 12 21 dFin12_21 Vtab12 LFin12_21 = true := rfl
private theorem certFin12_21 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((21 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 21 dFin12_21 Vtab12 LFin12_21 (by omega) (by omega) (by simp [dFin12_21])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_21
private def dFin12_22 : ℤ := 422480982924000000000
private def LFin12_22 : List (List ℤ) := [[0,-17429607901112795325,-757556148361499550,-623278109445564195,-12555901470452340,-23761304505077475,-281613075408450,-356945756788425,-768716286958200,-769878140825115,-610091255242350,-2158807861172025,-12702853608360300],[17429607901112795325,0,62945015196063525,4624997300050050,390447047573345,-450778101478075,89823226180125,84155914218425,76281396177665,76724069516955,60997697607525,56762873891325,13945931185725],[757556148361499550,-62945015196063525,0,257781649705965,35103648324150,-43185412906650,-23643415403100,-16619149455300,-9507524969670,-7730452304190,-7144310601750,-1309824825750,-6302066422050],[623278109445564195,-4624997300050050,-257781649705965,0,20584211530911,5191029546675,4060730603070,2353616493900,2029622684271,1303423005780,832433545125,744974227620,2741870857635],[12555901470452340,-390447047573345,-35103648324150,-20584211530911,0,-855798857515,-186590451630,-189758613905,-16542787604,48787608975,-1934957710,-10781559495,-1361078838840],[23761304505077475,450778101478075,43185412906650,-5191029546675,855798857515,0,-53104408875,4142419575,5570552295,-24956755635,-34428405550,113346653175,950842279275],[281613075408450,-89823226180125,23643415403100,-4060730603070,186590451630,53104408875,0,3399811350,12554545770,14354844795,-12705596700,-160248696750,-846758389050],[356945756788425,-84155914218425,16619149455300,-2353616493900,189758613905,-4142419575,-3399811350,0,-3544837135,3984647415,16627606100,112875552300,777897404025],[768716286958200,-76281396177665,9507524969670,-2029622684271,16542787604,-5570552295,-12554545770,3544837135,0,-5743711155,-6439647130,-107810992905,-715830315060],[769878140825115,-76724069516955,7730452304190,-1303423005780,-48787608975,24956755635,-14354844795,-3984647415,5743711155,0,8520622740,136635358545,723656597265],[610091255242350,-60997697607525,7144310601750,-832433545125,1934957710,34428405550,12705596700,-16627606100,6439647130,-8520622740,0,-147938190750,-805031939250],[2158807861172025,-56762873891325,1309824825750,-744974227620,10781559495,-113346653175,160248696750,-112875552300,107810992905,-136635358545,147938190750,0,753195972375],[12702853608360300,-13945931185725,6302066422050,-2741870857635,1361078838840,-950842279275,846758389050,-777897404025,715830315060,-723656597265,805031939250,-753195972375,0]]
private theorem rFin12_22 : checkFinTab 12 22 dFin12_22 Vtab12 LFin12_22 = true := rfl
private theorem certFin12_22 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((22 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 22 dFin12_22 Vtab12 LFin12_22 (by omega) (by omega) (by simp [dFin12_22])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_22
private def dFin12_23 : ℤ := 6869908157112000000000
private def LFin12_23 : List (List ℤ) := [[0,-285466528911827839950,-15453254092733279190,-9164409284424256155,-228912589434066480,-349074781865274690,-4120071915332250,-6311934683764275,-12713369452564800,-10790478095380650,-6765388848674010,-32401589180500485,-137681955682563600],[285466528911827839950,0,1138202453732019690,52028992629575370,8306174979482640,-9235518337706460,1175023564210200,1306882488001775,1205838167710370,1165862433059865,821633925449010,691453898983485,155598459578100],[15453254092733279190,-1138202453732019690,0,-3313481116839120,809198630052210,-1179422435841690,-275264593619400,-214483000901700,-143631264576630,-126474238342755,-111200590279410,27289769196465,-79173235628550],[9164409284424256155,-52028992629575370,3313481116839120,0,254094407546697,-37919599102005,42300294859620,25780236334110,31955435729607,20453975695260,10534336100640,16923023251380,37250726707845],[228912589434066480,-8306174979482640,-809198630052210,-254094407546697,0,-19626155865140,-1486036085190,-2878853069805,-693497842448,-372707114040,-654790770930,2452261356075,-16907918902560],[349074781865274690,9235518337706460,1179422435841690,37919599102005,19626155865140,0,-542236463400,513107837675,590647956330,275782749930,167832917100,1642865299125,8916560977800],[4120071915332250,-1175023564210200,275264593619400,-42300294859620,1486036085190,542236463400,0,130138609050,83889504510,15269280255,-263812447050,-1747932420375,-7094799202050],[6311934683764275,-1306882488001775,214483000901700,-25780236334110,2878853069805,-513107837675,-130138609050,0,183564937535,111187500585,358842180200,1236713153550,7658812172025],[12713369452564800,-1205838167710370,143631264576630,-31955435729607,693497842448,-590647956330,-83889504510,-183564937535,0,-123761853390,-245224956550,-1317584351685,-8574445637520],[10790478095380650,-1165862433059865,126474238342755,-20453975695260,372707114040,-275782749930,-15269280255,-111187500585,123761853390,0,400005193455,1375921104705,8908847326260],[6765388848674010,-821633925449010,111200590279410,-10534336100640,654790770930,-167832917100,263812447050,-358842180200,245224956550,-400005193455,0,-1803081144375,-8182101768750],[32401589180500485,-691453898983485,-27289769196465,-16923023251380,-2452261356075,-1642865299125,1747932420375,-1236713153550,1317584351685,-1375921104705,1803081144375,0,5718865123125],[137681955682563600,-155598459578100,79173235628550,-37250726707845,16907918902560,-8916560977800,7094799202050,-7658812172025,8574445637520,-8908847326260,8182101768750,-5718865123125,0]]
private theorem rFin12_23 : checkFinTab 12 23 dFin12_23 Vtab12 LFin12_23 = true := rfl
private theorem certFin12_23 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((23 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 23 dFin12_23 Vtab12 LFin12_23 (by omega) (by omega) (by simp [dFin12_23])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_23
private def dFin12_24 : ℤ := 2862461732130000000000
private def LFin12_24 : List (List ℤ) := [[0,-133686296674345772610,-4528421853058582710,-3619321871313817305,-127171314552400320,-113612112926122020,-2829093188395230,-4209541734752055,-4907812208543520,-5248460048279760,-6250898355046410,-15337520891141295,-40246950039496200],[133686296674345772610,0,292823764571612190,24777728300436780,7798402802094625,216530803692505,504852518142360,451515795484085,332212852585100,246843177747840,134234870582640,18807179083770,79249422465675],[4528421853058582710,-292823764571612190,0,-3539113464052005,238287608352210,-312408199127520,-55437315174270,-47566928280225,-24011741921970,-12774144946500,-27712170487920,-33030325168995,-31021968073950],[3619321871313817305,-24777728300436780,3539113464052005,0,34961688598212,-33033605743395,7176127968405,12145736742375,11671541167467,9381315323070,7973042597445,2915194520910,9690890602050],[127171314552400320,-7798402802094625,-238287608352210,-34961688598212,0,-5052992548975,-4037466947970,-2154694106550,-1025041469648,-479114224725,-386210263490,-913952078340,-2603520430560],[113612112926122020,-216530803692505,312408199127520,33033605743395,5052992548975,0,765669516195,596346083480,518879807790,608838979995,541741147600,449271397365,1630042174425],[2829093188395230,-504852518142360,55437315174270,-7176127968405,4037466947970,-765669516195,0,-178781660610,-79055493990,-57336754995,-75878240040,69434004510,-2226482637750],[4209541734752055,-451515795484085,47566928280225,-12145736742375,2154694106550,-596346083480,178781660610,0,19831417025,56582322825,111554853305,25414861815,2497698768600],[4907812208543520,-332212852585100,24011741921970,-11671541167467,1025041469648,-518879807790,79055493990,-19831417025,0,-16742913810,-76108638130,-12659249505,-2260365613800],[5248460048279760,-246843177747840,12774144946500,-9381315323070,479114224725,-608838979995,57336754995,-56582322825,16742913810,0,114651932220,-75545492400,2105964273735],[6250898355046410,-134234870582640,27712170487920,-7973042597445,386210263490,-541741147600,75878240040,-111554853305,76108638130,-114651932220,0,-141698653425,-2463769857150],[15337520891141295,-18807179083770,33030325168995,-2915194520910,913952078340,-449271397365,-69434004510,-25414861815,12659249505,75545492400,141698653425,0,2663839435950],[40246950039496200,-79249422465675,31021968073950,-9690890602050,2603520430560,-1630042174425,2226482637750,-2497698768600,2260365613800,-2105964273735,2463769857150,-2663839435950,0]]
private theorem rFin12_24 : checkFinTab 12 24 dFin12_24 Vtab12 LFin12_24 = true := rfl
private theorem certFin12_24 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((24 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 24 dFin12_24 Vtab12 LFin12_24 (by omega) (by omega) (by simp [dFin12_24])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_24
private def dFin12_25 : ℤ := 10991853051379200000000
private def LFin12_25 : List (List ℤ) := [[0,-526939885318642317720,-15437225898616466040,-14188572061202579760,-402895473522534720,-376626156366256800,-5132011307403240,-15982671780176280,-13341360585936000,-17747824745238120,-26543789966451480,-59734973017352160,-133030300582872000],[526939885318642317720,0,1003077100762100170,115042806288148410,29874803788009960,2541360510929855,1075200051955080,1180262145990805,837223043901440,402296267442090,190178475340150,200109018318660,369784951628400],[15437225898616466040,-1003077100762100170,0,-11384459461194030,357133930499960,-962180202110085,-185373967782510,-103061795475925,-69608367757920,-67186323390660,-82847095699820,-62082761756760,-95141906899200],[14188572061202579760,-115042806288148410,11384459461194030,0,-68295706845312,-100996054167540,36632075388930,41095921245630,37340989822608,29217254973930,26092872395910,23349279861540,17806520934720],[402895473522534720,-29874803788009960,-357133930499960,68295706845312,0,-22019514808680,-11155869618840,-6130521885120,-4518374099072,-2915860041960,-1309921296760,-1124398500480,-4690429343040],[376626156366256800,-2541360510929855,962180202110085,100996054167540,22019514808680,0,1987797417735,2532249200555,2100617704800,1610046389595,1118915199185,1394331294870,5177221135800],[5132011307403240,-1075200051955080,185373967782510,-36632075388930,11155869618840,-1987797417735,0,-154725323205,-126387623520,-79681660650,4674698130,-165369461220,-5994341751600],[15982671780176280,-1180262145990805,103061795475925,-41095921245630,6130521885120,-2532249200555,154725323205,0,113019198320,112736207535,114949648205,-31293963330,6102103950600],[13341360585936000,-837223043901440,69608367757920,-37340989822608,4518374099072,-2100617704800,126387623520,-113019198320,0,-2020680480,-58363436320,228936111600,-5977018024320],[17747824745238120,-402296267442090,67186323390660,-29217254973930,2915860041960,-1610046389595,79681660650,-112736207535,2020680480,0,118520695440,-167817585600,5666652764640],[26543789966451480,-190178475340150,82847095699820,-26092872395910,1309921296760,-1118915199185,-4674698130,-114949648205,58363436320,-118520695440,0,-306586602000,-5993238636000],[59734973017352160,-200109018318660,62082761756760,-23349279861540,1124398500480,-1394331294870,165369461220,31293963330,-228936111600,167817585600,306586602000,0,7283224594800],[133030300582872000,-369784951628400,95141906899200,-17806520934720,4690429343040,-5177221135800,5994341751600,-6102103950600,5977018024320,-5666652764640,5993238636000,-7283224594800,0]]
private theorem rFin12_25 : checkFinTab 12 25 dFin12_25 Vtab12 LFin12_25 = true := rfl
private theorem certFin12_25 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((25 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 25 dFin12_25 Vtab12 LFin12_25 (by omega) (by omega) (by simp [dFin12_25])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_25
private def dFin12_26 : ℤ := 3910563104817600000000
private def LFin12_26 : List (List ℤ) := [[0,-197122648282383793200,-5236545566573195400,-4621995586210117680,-103786049796020400,-156653844189133050,-1906052706633600,-3518033131224150,-2782820025578880,-3193973336881260,-4952103637492200,-16871437902597300,-39408739574173200],[197122648282383793200,0,343036441185040400,41303879750894940,11571478068607380,1272731068330625,392459826965550,265771948676325,163272532817080,83950506612090,60350387183000,74647913368050,103807676718900],[5236545566573195400,-343036441185040400,0,-3068276911192620,-441880535631440,-161725702531650,-60627670869150,-31293932184400,-19719660709680,-23026457537460,-26467948695100,-22491315852300,-28625499592200],[4621995586210117680,-41303879750894940,3068276911192620,0,-72374708733516,-18834042919485,9435221078040,12164811070785,10909098015384,7772434907310,6808617242820,6403989959550,5862475267740],[103786049796020400,-11571478068607380,441880535631440,72374708733516,0,-5518712234860,-3069511212060,-2010829926040,-1601255962816,-1234838860980,-917825624680,-841708009500,-1273981206960],[156653844189133050,-1272731068330625,161725702531650,18834042919485,5518712234860,0,690617352600,770629521000,577629910110,391256721585,226625411450,273988061775,1153954674600],[1906052706633600,-392459826965550,60627670869150,-9435221078040,3069511212060,-690617352600,0,-29557640400,-41734994640,-29200329990,4228028250,-56596207500,-1436767661700],[3518033131224150,-265771948676325,31293932184400,-12164811070785,2010829926040,-770629521000,29557640400,0,25007034010,17513783385,3261067600,-6423584475,1513400513100],[2782820025578880,-163272532817080,19719660709680,-10909098015384,1601255962816,-577629910110,41734994640,-25007034010,0,2711886660,4383033760,52610704860,-1458001033440],[3193973336881260,-83950506612090,23026457537460,-7772434907310,1234838860980,-391256721585,29200329990,-17513783385,-2711886660,0,4846150260,-34080434640,1360915845660],[4952103637492200,-60350387183000,26467948695100,-6808617242820,917825624680,-226625411450,-4228028250,-3261067600,-4383033760,-4846150260,0,-38181685500,-1464280776000],[16871437902597300,-74647913368050,22491315852300,-6403989959550,841708009500,-273988061775,56596207500,6423584475,-52610704860,34080434640,38181685500,0,1796257039500],[39408739574173200,-103807676718900,28625499592200,-5862475267740,1273981206960,-1153954674600,1436767661700,-1513400513100,1458001033440,-1360915845660,1464280776000,-1796257039500,0]]
private theorem rFin12_26 : checkFinTab 12 26 dFin12_26 Vtab12 LFin12_26 = true := rfl
private theorem certFin12_26 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((26 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 26 dFin12_26 Vtab12 LFin12_26 (by omega) (by omega) (by simp [dFin12_26])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_26
private def dFin12_27 : ℤ := 110075109617088000000000
private def LFin12_27 : List (List ℤ) := [[0,-5797276650250881546300,-161434078196288714400,-113237705973183260580,-1494888253755875040,-4950103160218849350,-125767920953173500,-140715939227505150,-71733795312569520,-41959559954410920,-50675872455228600,-304394304145192800,-1000696589166027600],[5797276650250881546300,0,10618633620952369250,1148730365911307460,243365308327665060,45263927406222550,14795879217944400,6598873156713900,5178304224972580,3627759793435140,3353029912478750,2795910852203700,3351458343271500],[161434078196288714400,-10618633620952369250,0,-89996599634884590,-17435411168640040,-3756826315202925,-1513523535518550,-877306058375725,-634250460599400,-593437134820860,-646044604025500,-744139090854600,-876707181680400],[113237705973183260580,-1148730365911307460,89996599634884590,0,-2012856359485968,-357958888295130,255425307847110,289323563725170,250852425391212,177547781281320,148659032252670,147820865338860,153190542791160],[1494888253755875040,-243365308327665060,17435411168640040,2012856359485968,0,-80916532730950,-52295532441840,-38740524776540,-31452813209008,-25944126562440,-21890364458840,-19783870397760,-20242008203760],[4950103160218849350,-45263927406222550,3756826315202925,357958888295130,80916532730950,0,18608239755225,19177469731850,14164636589310,9810494390670,6554484688525,7390065623850,21188257241550],[125767920953173500,-14795879217944400,1513523535518550,-255425307847110,52295532441840,-18608239755225,0,-997294897875,-1560666777060,-1426705280190,-879229376550,-2499991221300,-28466660754000],[140715939227505150,-6598873156713900,877306058375725,-289323563725170,38740524776540,-19177469731850,997294897875,0,-25449823910,758982414960,-45376067975,353348336250,29265997030200],[71733795312569520,-5178304224972580,634250460599400,-250852425391212,31452813209008,-14164636589310,1560666777060,25449823910,0,-196713441120,-128196585440,133013501040,-28596749583360],[41959559954410920,-3627759793435140,593437134820860,-177547781281320,25944126562440,-9810494390670,1426705280190,-758982414960,196713441120,0,899525556720,-228397269240,26697446566560],[50675872455228600,-3353029912478750,646044604025500,-148659032252670,21890364458840,-6554484688525,879229376550,45376067975,128196585440,-899525556720,0,-1616477184000,-27683501580000],[304394304145192800,-2795910852203700,744139090854600,-147820865338860,19783870397760,-7390065623850,2499991221300,-353348336250,-133013501040,228397269240,1616477184000,0,36345015630000],[1000696589166027600,-3351458343271500,876707181680400,-153190542791160,20242008203760,-21188257241550,28466660754000,-29265997030200,28596749583360,-26697446566560,27683501580000,-36345015630000,0]]
private theorem rFin12_27 : checkFinTab 12 27 dFin12_27 Vtab12 LFin12_27 = true := rfl
private theorem certFin12_27 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((27 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 27 dFin12_27 Vtab12 LFin12_27 (by omega) (by omega) (by simp [dFin12_27])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_27
private def dFin12_28 : ℤ := 45995670804283200000000
private def LFin12_28 : List (List ℤ) := [[0,-2531671540134020406540,-77421750439729581180,-37671615430991824860,-564868248727831560,-2275364997143643870,-16294741868535300,-133031404683043920,-20880426976911720,-16912321631015400,-13551237218300580,-40906893916949940,-463537485255398400],[2531671540134020406540,0,5028813044388103020,448630308273694590,101850767064525460,14581512673672810,3475092528575385,926731062177985,1679368757911480,1095067223521560,1233130931090430,1267329566810340,1228584851802000],[77421750439729581180,-5028813044388103020,0,-48891956031648810,-8278578791859060,-1501164092998875,-575518753748970,-365682171328575,-253539087621600,-262502975832930,-260270350547880,-317344363416540,-337988743936200],[37671615430991824860,-448630308273694590,48891956031648810,0,-808906625896956,-146575430428020,86655349602270,109100267716890,88310074824624,61663430462490,53933040549270,50557589403480,64721521443600],[564868248727831560,-101850767064525460,8278578791859060,808906625896956,0,-31417967845630,-21990480785100,-15577662578120,-11750241550936,-9463654574280,-8167566196700,-7566368673540,-7523534598720],[2275364997143643870,-14581512673672810,1501164092998875,146575430428020,31417967845630,0,4535288865690,6052540029995,4408015127640,2557897410960,1644153340495,2183667468540,4995227351100],[16294741868535300,-3475092528575385,575518753748970,-86655349602270,21990480785100,-4535288865690,0,34326702915,-479288830380,-332666456895,-62617275570,-1149093879840,-8073212901300],[133031404683043920,-926731062177985,365682171328575,-109100267716890,15577662578120,-6052540029995,-34326702915,0,-178487879780,101508693615,-241759284305,490868456190,8860671277500],[20880426976911720,-1679368757911480,253539087621600,-88310074824624,11750241550936,-4408015127640,479288830380,178487879780,0,-32786827920,78468967360,-266259982800,-8377329377760],[16912321631015400,-1095067223521560,262502975832930,-61663430462490,9463654574280,-2557897410960,332666456895,-101508693615,32786827920,0,141510786480,330299582760,7628922108360],[13551237218300580,-1233130931090430,260270350547880,-53933040549270,8167566196700,-1644153340495,62617275570,241759284305,-78468967360,-141510786480,0,-758465316000,-8230671414000],[40906893916949940,-1267329566810340,317344363416540,-50557589403480,7566368673540,-2183667468540,1149093879840,-490868456190,266259982800,-330299582760,758465316000,0,10653958161000],[463537485255398400,-1228584851802000,337988743936200,-64721521443600,7523534598720,-4995227351100,8073212901300,-8860671277500,8377329377760,-7628922108360,8230671414000,-10653958161000,0]]
private theorem rFin12_28 : checkFinTab 12 28 dFin12_28 Vtab12 LFin12_28 = true := rfl
private theorem certFin12_28 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((28 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 28 dFin12_28 Vtab12 LFin12_28 (by omega) (by omega) (by simp [dFin12_28])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_28
private def dFin12_29 : ℤ := 444096131903424000000000
private def LFin12_29 : List (List ℤ) := [[0,-24895646934844455194040,-772365632707512946620,-335582320135165522020,-4999151312997253440,-21152618484668146980,-127987852322852820,-1352616234841062240,-161311563577216080,-157722811040826360,-102812419973704140,-259636821926286420,-2690419545934520400],[24895646934844455194040,0,49799443983960610695,4002880149167331915,905378552666031640,143137644360979660,28878770186422665,8219164903503190,13659827716563280,11884748062710285,11247638701369665,11228498284754520,8955673918398900],[772365632707512946620,-49799443983960610695,0,-538845292681095015,-73987913291941320,-13346974009648965,-5197219687196280,-3061919285603325,-2133856741195200,-2373952392720090,-2290801919023590,-2639251649937420,-2484014452151400],[335582320135165522020,-4002880149167331915,538845292681095015,0,-7327871818287384,-986273837139570,833853782246175,959382478071780,730593255221256,537970568794155,444348627824115,432534779696880,482603514663060],[4999151312997253440,-905378552666031640,73987913291941320,7327871818287384,0,-351733682001100,-186982029944280,-129216340195880,-101697706807984,-74465317261860,-53394296711840,-47228808129300,-62457682596960],[21152618484668146980,-143137644360979660,13346974009648965,986273837139570,351733682001100,0,37733971276905,50552450057690,34975115950740,18340059219930,10256567444305,15374277959460,41348018882100],[127987852322852820,-28878770186422665,5197219687196280,-833853782246175,186982029944280,-37733971276905,0,3002428686435,-4887545529120,-2699237246400,533555721690,-11590551411660,-59220150656400],[1352616234841062240,-8219164903503190,3061919285603325,-959382478071780,129216340195880,-50552450057690,-3002428686435,0,-1085719512920,-260787474150,-2091259921835,6116273302860,62175197263200],[161311563577216080,-13659827716563280,2133856741195200,-730593255221256,101697706807984,-34975115950740,4887545529120,1085719512920,0,-250646133780,239620209640,-2723870559900,-58717629443760],[157722811040826360,-11884748062710285,2373952392720090,-537970568794155,74465317261860,-18340059219930,2699237246400,260787474150,250646133780,0,501366858300,4015431108360,51976140868260],[102812419973704140,-11247638701369665,2290801919023590,-444348627824115,53394296711840,-10256567444305,-533555721690,2091259921835,-239620209640,-501366858300,0,-7861663826100,-51603613147800],[259636821926286420,-11228498284754520,2639251649937420,-432534779696880,47228808129300,-15374277959460,11590551411660,-6116273302860,2723870559900,-4015431108360,7861663826100,0,69062255469900],[2690419545934520400,-8955673918398900,2484014452151400,-482603514663060,62457682596960,-41348018882100,59220150656400,-62175197263200,58717629443760,-51976140868260,51603613147800,-69062255469900,0]]
private theorem rFin12_29 : checkFinTab 12 29 dFin12_29 Vtab12 LFin12_29 = true := rfl
private theorem certFin12_29 :
    ∃ D : ℤ, ∃ L : Fin 13 → Fin 13 → ℤ,
      0 < D ∧ (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D * ((if c = 0 then 1 else 0) - (if c = Fin.last 12 ∧ i = Fin.last 12 then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin 13, if r.val ≤ b.val then
          (-1 : ℤ) ^ r.val * (i.val.choose r.val : ℤ) *
            ((29 - c.val + i.val).choose r.val : ℤ) * ((12 - i.val).choose (b.val - r.val) : ℤ)
          else 0)) :=
  cert_of_fin_tab 12 29 dFin12_29 Vtab12 LFin12_29 (by omega) (by omega) (by simp [dFin12_29])
    (fun d hd => (List.all_eq_true.mp hVtab12) d (List.mem_range.mpr (by omega))) rFin12_29

end FermionH1Win

theorem OMA.solution : OMA.R_fermionic_k_body_purity_slater_maximal_R1.H1 := by
  intro k a hk1 hk2 hka
  interval_cases k
  · by_cases ha0 : 15 ≤ a
    · exact FermionH1Win.certInf10 a ha0
    · have halt : a < 15 := by omega
      interval_cases a
      · exact FermionH1Win.certFin10_10
      · exact FermionH1Win.certFin10_11
      · exact FermionH1Win.certFin10_12
      · exact FermionH1Win.certFin10_13
      · exact FermionH1Win.certFin10_14
  · by_cases ha0 : 20 ≤ a
    · exact FermionH1Win.certInf11 a ha0
    · have halt : a < 20 := by omega
      interval_cases a
      · exact FermionH1Win.certFin11_11
      · exact FermionH1Win.certFin11_12
      · exact FermionH1Win.certFin11_13
      · exact FermionH1Win.certFin11_14
      · exact FermionH1Win.certFin11_15
      · exact FermionH1Win.certFin11_16
      · exact FermionH1Win.certFin11_17
      · exact FermionH1Win.certFin11_18
      · exact FermionH1Win.certFin11_19
  · by_cases ha0 : 30 ≤ a
    · exact FermionH1Win.certInf12 a ha0
    · have halt : a < 30 := by omega
      interval_cases a
      · exact FermionH1Win.certFin12_12
      · exact FermionH1Win.certFin12_13
      · exact FermionH1Win.certFin12_14
      · exact FermionH1Win.certFin12_15
      · exact FermionH1Win.certFin12_16
      · exact FermionH1Win.certFin12_17
      · exact FermionH1Win.certFin12_18
      · exact FermionH1Win.certFin12_19
      · exact FermionH1Win.certFin12_20
      · exact FermionH1Win.certFin12_21
      · exact FermionH1Win.certFin12_22
      · exact FermionH1Win.certFin12_23
      · exact FermionH1Win.certFin12_24
      · exact FermionH1Win.certFin12_25
      · exact FermionH1Win.certFin12_26
      · exact FermionH1Win.certFin12_27
      · exact FermionH1Win.certFin12_28
      · exact FermionH1Win.certFin12_29
