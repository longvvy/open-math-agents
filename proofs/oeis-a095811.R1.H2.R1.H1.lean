import OMAReductions.R_oeis_a095811_R1_H2_R1
import Mathlib

-- Credit: @longvvy


namespace GaussLowerBound

open scoped NumberTheorySymbols
open Quaternion Finset ZMod

/-! ## Part 1: Primitive three-square representation (`PentaSeed` with unimodular gcd preservation) -/

private lemma gcd2_shear (a b k : ℤ) :
    Nat.gcd a.natAbs b.natAbs = Nat.gcd b.natAbs (a - k * b).natAbs := by
  refine Nat.dvd_antisymm ?_ ?_
  · apply Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
    rw [← Int.natCast_dvd]
    have ha : ((Nat.gcd a.natAbs b.natAbs : ℕ) : ℤ) ∣ a :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hb : ((Nat.gcd a.natAbs b.natAbs : ℕ) : ℤ) ∣ b :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    exact dvd_sub ha (dvd_mul_of_dvd_right hb k)
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_left _ _)
    rw [← Int.natCast_dvd]
    have hb : ((Nat.gcd b.natAbs (a - k * b).natAbs : ℕ) : ℤ) ∣ b :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hab : ((Nat.gcd b.natAbs (a - k * b).natAbs : ℕ) : ℤ) ∣ a - k * b :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    simpa using dvd_add hab (dvd_mul_of_dvd_right hb k)

private lemma gcd3_swap_xy (x y z k : ℤ) :
    Nat.gcd y.natAbs (Nat.gcd (x - k * y).natAbs z.natAbs) =
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) := by
  rw [← Nat.gcd_assoc, ← gcd2_shear x y k, Nat.gcd_assoc]

private lemma gcd3_swap_yz (x y z k : ℤ) :
    Nat.gcd x.natAbs (Nat.gcd z.natAbs (y - k * z).natAbs) =
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) := by
  rw [← gcd2_shear y z k]

private lemma gcd3_shear (x y z f e d : ℤ) :
    Nat.gcd (x + f * y + e * z).natAbs (Nat.gcd (y + (d - e * f) * z).natAbs z.natAbs) =
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) := by
  refine Nat.dvd_antisymm ?_ ?_
  · set g := Nat.gcd (x + f * y + e * z).natAbs (Nat.gcd (y + (d - e * f) * z).natAbs z.natAbs)
    have h1 : (g : ℤ) ∣ x + f * y + e * z := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have h2 : (g : ℤ) ∣ y + (d - e * f) * z :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    have h3 : (g : ℤ) ∣ z :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    have hy : (g : ℤ) ∣ y := by
      have := dvd_sub h2 (dvd_mul_of_dvd_right h3 (d - e * f))
      simpa using this
    have hx : (g : ℤ) ∣ x := by
      have := dvd_sub (dvd_sub h1 (dvd_mul_of_dvd_right hy f)) (dvd_mul_of_dvd_right h3 e)
      simpa [add_sub_assoc] using this
    exact Nat.dvd_gcd (Int.natCast_dvd.mp hx)
      (Nat.dvd_gcd (Int.natCast_dvd.mp hy) (Int.natCast_dvd.mp h3))
  · set g := Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)
    have hx : (g : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hy : (g : ℤ) ∣ y :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    have hz : (g : ℤ) ∣ z :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    have h1 : (g : ℤ) ∣ x + f * y + e * z :=
      dvd_add (dvd_add hx (dvd_mul_of_dvd_right hy f)) (dvd_mul_of_dvd_right hz e)
    have h2 : (g : ℤ) ∣ y + (d - e * f) * z :=
      dvd_add hy (dvd_mul_of_dvd_right hz (d - e * f))
    exact Nat.dvd_gcd (Int.natCast_dvd.mp h1)
      (Nat.dvd_gcd (Int.natCast_dvd.mp h2) (Int.natCast_dvd.mp hz))

private theorem round_ex (f a : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

private theorem red_prim : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n →
    ∀ x y z : ℤ, Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1 →
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 =
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs) = 1 := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, _, _⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z hgcd
      obtain ⟨u, v, w, h, hg⟩ := key y (x - k * y) z (by rw [gcd3_swap_xy, hgcd])
      exact ⟨u, v, w, by rw [h]; ring, hg⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, _, _⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z hgcd
        obtain ⟨u, v, w, h, hg⟩ := key x z (y - k * z) (by rw [gcd3_swap_yz, hgcd])
        exact ⟨u, v, w, by rw [h]; ring, hg⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z hgcd
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z,
          by linear_combination (-(z ^ 2)) * hdet, by rw [gcd3_shear, hgcd]⟩

private theorem of_sqrt_prim (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs) = 1 := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red_prim _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl 0 0 1 (by decide)
  obtain ⟨u, v, w, h, hg⟩ := key
  exact ⟨u, v, w, by rw [h]; ring, hg⟩

private theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

private theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

private theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

private theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

private theorem caseE_prim (m : ℕ) (hm : m % 4 = 2) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs) = 1 := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt_prim m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

private theorem caseO_prim (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs) = 1 := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt_prim m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt_prim m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

private theorem primitive_three_squares {m : ℕ} (hm : 3 < m) (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = m ∧
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1 := by
  by_cases he : m % 4 = 2
  · exact caseE_prim m he
  · by_cases h3 : m % 8 = 3
    · exact caseO_prim m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
    · exact caseO_prim m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)

/-! ## Part 2: Hurwitz quaternions and right GCD -/

private abbrev qmk (a b c d : ℚ) : ℍ[ℚ] := ⟨a, b, c, d⟩

private lemma q_ext {a b : ℍ[ℚ]} (h0 : a.re = b.re) (h1 : a.imI = b.imI)
    (h2 : a.imJ = b.imJ) (h3 : a.imK = b.imK) : a = b :=
  QuaternionAlgebra.ext h0 h1 h2 h3

private lemma q_re_add (a b : ℍ[ℚ]) : (a + b).re = a.re + b.re := rfl
private lemma q_imI_add (a b : ℍ[ℚ]) : (a + b).imI = a.imI + b.imI := rfl
private lemma q_imJ_add (a b : ℍ[ℚ]) : (a + b).imJ = a.imJ + b.imJ := rfl
private lemma q_imK_add (a b : ℍ[ℚ]) : (a + b).imK = a.imK + b.imK := rfl
private lemma q_re_neg (a : ℍ[ℚ]) : (-a).re = -a.re := rfl
private lemma q_imI_neg (a : ℍ[ℚ]) : (-a).imI = -a.imI := rfl
private lemma q_imJ_neg (a : ℍ[ℚ]) : (-a).imJ = -a.imJ := rfl
private lemma q_imK_neg (a : ℍ[ℚ]) : (-a).imK = -a.imK := rfl

private lemma q_re_mul (a b : ℍ[ℚ]) :
    (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := by
  change a.re * b.re + (-1) * a.imI * b.imI + (-1) * a.imJ * b.imJ +
    0 * (-1) * a.imJ * b.imK - (-1) * (-1) * a.imK * b.imK = _
  ring

private lemma q_imI_mul (a b : ℍ[ℚ]) :
    (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := by
  change a.re * b.imI + a.imI * b.re + 0 * a.imI * b.imI -
    (-1) * a.imJ * b.imK + (-1) * a.imK * b.imJ = _
  ring

private lemma q_imJ_mul (a b : ℍ[ℚ]) :
    (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := by
  change a.re * b.imJ + (-1) * a.imI * b.imK + a.imJ * b.re +
    0 * a.imJ * b.imI - (-1) * a.imK * b.imI = _
  ring

private lemma q_imK_mul (a b : ℍ[ℚ]) :
    (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := by
  change a.re * b.imK + a.imI * b.imJ + 0 * a.imI * b.imK -
    a.imJ * b.imI + a.imK * b.re = _
  ring

private lemma q_re_coe (r : ℚ) : (r : ℍ[ℚ]).re = r := rfl
private lemma q_imI_coe (r : ℚ) : (r : ℍ[ℚ]).imI = 0 := rfl
private lemma q_imJ_coe (r : ℚ) : (r : ℍ[ℚ]).imJ = 0 := rfl
private lemma q_imK_coe (r : ℚ) : (r : ℍ[ℚ]).imK = 0 := rfl
private lemma q_re_smul (r : ℚ) (a : ℍ[ℚ]) : (r • a).re = r * a.re := rfl
private lemma q_imI_smul (r : ℚ) (a : ℍ[ℚ]) : (r • a).imI = r * a.imI := rfl
private lemma q_imJ_smul (r : ℚ) (a : ℍ[ℚ]) : (r • a).imJ = r * a.imJ := rfl
private lemma q_imK_smul (r : ℚ) (a : ℍ[ℚ]) : (r • a).imK = r * a.imK := rfl

private lemma coe_natCast_comm (n : ℕ) (a : ℍ[ℚ]) : (n : ℍ[ℚ]) * a = a * (n : ℍ[ℚ]) := by
  rw [show (n : ℍ[ℚ]) = ((n : ℚ) : ℍ[ℚ]) by push_cast; rfl]
  exact Quaternion.coe_commutes _ _

private lemma coe_intCast_comm (n : ℤ) (a : ℍ[ℚ]) : (n : ℍ[ℚ]) * a = a * (n : ℍ[ℚ]) := by
  rw [show (n : ℍ[ℚ]) = ((n : ℚ) : ℍ[ℚ]) by push_cast; rfl]
  exact Quaternion.coe_commutes _ _

private lemma natCast_q_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : ℍ[ℚ]) ≠ 0 := by
  intro h
  have hr : ((n : ℍ[ℚ]).re) = (0 : ℍ[ℚ]).re := congrArg (fun t : ℍ[ℚ] => t.re) h
  simp only [Quaternion.re_natCast, Quaternion.re_zero] at hr
  exact hn (by exact_mod_cast hr)

private lemma natCast_q_normSq (n : ℕ) : (n : ℍ[ℚ]).normSq = (n : ℚ) ^ 2 := by
  rw [Quaternion.normSq_def']; simp

private lemma intCast_q_normSq (n : ℤ) : (n : ℍ[ℚ]).normSq = (n : ℚ) ^ 2 := by
  rw [Quaternion.normSq_def']; simp

private lemma star_intCast_q (n : ℤ) : star (n : ℍ[ℚ]) = (n : ℍ[ℚ]) := by
  rw [← Quaternion.coe_intCast, Quaternion.star_coe]

private lemma star_natCast_q (n : ℕ) : star (n : ℍ[ℚ]) = (n : ℍ[ℚ]) := by
  rw [← Quaternion.coe_natCast, Quaternion.star_coe]

private lemma coe_nat_q (n : ℕ) : ((n : ℚ) : ℍ[ℚ]) = (n : ℍ[ℚ]) := by push_cast; rfl
private lemma coe_int_q (n : ℤ) : ((n : ℚ) : ℍ[ℚ]) = (n : ℍ[ℚ]) := by push_cast; rfl

private lemma mul_natCast_comm (a : ℍ[ℚ]) (n : ℕ) : a * (n : ℍ[ℚ]) = (n : ℍ[ℚ]) * a :=
  (coe_natCast_comm n a).symm

private lemma mul_intCast_comm (a : ℍ[ℚ]) (n : ℤ) : a * (n : ℍ[ℚ]) = (n : ℍ[ℚ]) * a :=
  (coe_intCast_comm n a).symm

private lemma mul_coe_comm (a : ℍ[ℚ]) (r : ℚ) : a * (r : ℍ[ℚ]) = (r : ℍ[ℚ]) * a :=
  (Quaternion.coe_commutes r a).symm

private lemma qcoe_mul (r s : ℚ) : (r : ℍ[ℚ]) * (s : ℍ[ℚ]) = ((r * s : ℚ) : ℍ[ℚ]) :=
  q_ext (by simp) (by simp) (by simp) (by simp)

private lemma q_smul_eq (r : ℚ) (x : ℍ[ℚ]) : r • x = qmk r 0 0 0 * x := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp

private lemma q_mul_qmk_comm (a : ℍ[ℚ]) (r : ℚ) : a * qmk r 0 0 0 = qmk r 0 0 0 * a := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp <;> ring

private lemma q_smul_conj (r : ℚ) (g v : ℍ[ℚ]) :
    g * (r • v) * star g = r • (g * v * star g) := by
  rw [q_smul_eq, q_smul_eq, ← mul_assoc g, q_mul_qmk_comm g r]; noncomm_ring

private lemma q_smul_nat_comm (n : ℕ) (r : ℚ) (x : ℍ[ℚ]) :
    (n : ℍ[ℚ]) * (r • x) = (r * n) • x := by
  rw [q_smul_eq, q_smul_eq, ← mul_assoc]
  have h1 : (n : ℍ[ℚ]) * qmk r 0 0 0 = qmk (r * n) 0 0 0 :=
    QuaternionAlgebra.ext (by simp; ring) (by simp) (by simp) (by simp)
  rw [h1]

private lemma qfield_add_mul_int (p q : ℤ) (a : ℕ) (b f : ℚ) (v₀ : ℍ[ℚ]) :
    (p : ℍ[ℚ]) * (a : ℍ[ℚ]) + (q : ℍ[ℚ]) * ((b : ℍ[ℚ]) + f • v₀) =
    (((p : ℚ) * a + q * b : ℚ) : ℍ[ℚ]) + (q * f) • v₀ := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp <;> ring

private lemma sq_mod8 (t : ℤ) : t ^ 2 % 8 = 0 ∨ t ^ 2 % 8 = 1 ∨ t ^ 2 % 8 = 4 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, t = 4 * k + t % 4 := ⟨t / 4, by omega⟩
  set r := t % 4
  have hsq : t ^ 2 = 8 * (2 * k ^ 2 + k * r) + r ^ 2 := by rw [hk]; ring
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with hr | hr | hr | hr <;>
    rw [hsq, hr] <;> omega

private lemma q_int_smul (k : ℤ) (z : ℍ[ℚ]) : (k : ℚ) • z = k • z := by
  rw [← Quaternion.coe_mul_eq_smul, zsmul_eq_mul]; push_cast; rfl

private def IsHurwitz (q : ℍ[ℚ]) : Prop :=
  ∃ x y z w : ℤ,
    q = qmk ((x : ℚ) + (w : ℚ) / 2) ((y : ℚ) + (w : ℚ) / 2) ((z : ℚ) + (w : ℚ) / 2) ((w : ℚ) / 2)

private lemma isHurwitz_zero : IsHurwitz 0 :=
  ⟨0, 0, 0, 0, q_ext (by simp) (by simp) (by simp) (by simp)⟩

private lemma isHurwitz_one : IsHurwitz 1 :=
  ⟨1, 0, 0, 0, q_ext (by simp) (by simp) (by simp) (by simp)⟩

private lemma isHurwitz_intCast (n : ℤ) : IsHurwitz (n : ℍ[ℚ]) :=
  ⟨n, 0, 0, 0, q_ext (by simp) (by simp) (by simp) (by simp)⟩

private lemma isHurwitz_natCast (n : ℕ) : IsHurwitz (n : ℍ[ℚ]) :=
  ⟨n, 0, 0, 0, q_ext (by simp) (by simp) (by simp) (by simp)⟩

private lemma isHurwitz_of_int_coords (a b c d : ℤ) :
    IsHurwitz (qmk a b c d) :=
  ⟨a - d, b - d, c - d, 2 * d,
    q_ext (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)⟩

private lemma isHurwitz_add {a b : ℍ[ℚ]} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    IsHurwitz (a + b) := by
  rcases ha with ⟨x₁, y₁, z₁, w₁, rfl⟩
  rcases hb with ⟨x₂, y₂, z₂, w₂, rfl⟩
  refine ⟨x₁ + x₂, y₁ + y₂, z₁ + z₂, w₁ + w₂, ?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [q_re_add, q_imI_add, q_imJ_add, q_imK_add] <;> push_cast <;> ring

private lemma isHurwitz_neg {a : ℍ[ℚ]} (ha : IsHurwitz a) :
    IsHurwitz (-a) := by
  rcases ha with ⟨x, y, z, w, rfl⟩
  refine ⟨-x, -y, -z, -w, ?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg] <;> push_cast <;> ring

private lemma isHurwitz_sub {a b : ℍ[ℚ]} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    IsHurwitz (a - b) := by
  rw [sub_eq_add_neg]
  exact isHurwitz_add ha (isHurwitz_neg hb)

private lemma isHurwitz_star {a : ℍ[ℚ]} (ha : IsHurwitz a) :
    IsHurwitz (star a) := by
  rcases ha with ⟨x, y, z, w, rfl⟩
  refine ⟨x + w, -y, -z, -w, ?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    push_cast <;> ring

private lemma isHurwitz_mul {a b : ℍ[ℚ]} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    IsHurwitz (a * b) := by
  rcases ha with ⟨x₁, y₁, z₁, w₁, rfl⟩
  rcases hb with ⟨x₂, y₂, z₂, w₂, rfl⟩
  refine ⟨
    x₁ * x₂ - y₁ * y₂ - y₁ * z₂ - y₁ * w₂ + z₁ * y₂ - z₁ * z₂ - w₁ * z₂ - w₁ * w₂,
    x₁ * y₂ + y₁ * x₂ - y₁ * z₂ + z₁ * y₂ + z₁ * w₂ + w₁ * y₂ - w₁ * z₂,
    x₁ * z₂ - y₁ * z₂ - y₁ * w₂ + z₁ * x₂ + z₁ * y₂ + z₁ * w₂ + w₁ * y₂,
    x₁ * w₂ + 2 * y₁ * z₂ + y₁ * w₂ - 2 * z₁ * y₂ - z₁ * w₂ + w₁ * x₂ - w₁ * y₂ + w₁ * z₂ + w₁ * w₂,
    ?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul] <;> push_cast <;> ring

private lemma isHurwitz_normSq_nat {a : ℍ[ℚ]} (ha : IsHurwitz a) :
    ∃ n : ℕ, a.normSq = (n : ℚ) := by
  rcases ha with ⟨x, y, z, w, rfl⟩
  have hnn : 0 ≤ x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2 := by
    have h4 : (0 : ℤ) ≤ (2 * x + w) ^ 2 + (2 * y + w) ^ 2 + (2 * z + w) ^ 2 + w ^ 2 := by positivity
    linarith
  refine ⟨(x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2).toNat, ?_⟩
  rw [Quaternion.normSq_def']
  have hcast : ((x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2).toNat : ℤ) =
      x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2 := Int.toNat_of_nonneg hnn
  have hq : (((x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2).toNat : ℤ) : ℚ) =
      ((x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2 : ℤ) : ℚ) := by rw [hcast]
  push_cast at hq ⊢
  linarith

private lemma isHurwitz_round_approx (u : ℍ[ℚ]) :
    ∃ q : ℍ[ℚ], IsHurwitz q ∧ (u - q).normSq < 1 := by
  let t₀ : ℤ := ⌊u.re + 1 / 2⌋
  let t₁ : ℤ := ⌊u.imI + 1 / 2⌋
  let t₂ : ℤ := ⌊u.imJ + 1 / 2⌋
  let t₃ : ℤ := ⌊u.imK + 1 / 2⌋
  have hbd : ∀ r : ℚ, -(1 / 2 : ℚ) ≤ r - (⌊r + 1 / 2⌋ : ℚ) ∧ r - (⌊r + 1 / 2⌋ : ℚ) < 1 / 2 := by
    intro r
    have h1 := Int.floor_le (r + 1 / 2)
    have h2 := Int.lt_floor_add_one (r + 1 / 2)
    constructor <;> linarith
  have hsq : ∀ r : ℚ, (r - (⌊r + 1 / 2⌋ : ℚ)) ^ 2 ≤ 1 / 4 := by
    intro r
    obtain ⟨hlo, hhi⟩ := hbd r
    nlinarith
  let t : ℍ[ℚ] := qmk t₀ t₁ t₂ t₃
  by_cases hlt : (u - t).normSq < 1
  · exact ⟨t, isHurwitz_of_int_coords t₀ t₁ t₂ t₃, hlt⟩
  · have hge : 1 ≤ (u - t).normSq := le_of_not_gt hlt
    have hnorm : (u - t).normSq =
        (u.re - t₀) ^ 2 + (u.imI - t₁) ^ 2 + (u.imJ - t₂) ^ 2 + (u.imK - t₃) ^ 2 := by
      rw [Quaternion.normSq_def']; rfl
    have he0 : (u.re - t₀) ^ 2 = 1 / 4 := by
      have := hsq u.re; have := hsq u.imI; have := hsq u.imJ; have := hsq u.imK; linarith
    have he1 : (u.imI - t₁) ^ 2 = 1 / 4 := by
      have := hsq u.re; have := hsq u.imI; have := hsq u.imJ; have := hsq u.imK; linarith
    have he2 : (u.imJ - t₂) ^ 2 = 1 / 4 := by
      have := hsq u.re; have := hsq u.imI; have := hsq u.imJ; have := hsq u.imK; linarith
    have he3 : (u.imK - t₃) ^ 2 = 1 / 4 := by
      have := hsq u.re; have := hsq u.imI; have := hsq u.imJ; have := hsq u.imK; linarith
    have hhalf : ∀ r : ℚ, (r - (⌊r + 1 / 2⌋ : ℚ)) ^ 2 = 1 / 4 → r = (⌊r + 1 / 2⌋ : ℚ) - 1 / 2 := by
      intro r hr
      obtain ⟨hlo, hhi⟩ := hbd r
      have hf : (r - ⌊r + 1 / 2⌋ - 1 / 2) * (r - ⌊r + 1 / 2⌋ + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hf with h | h <;> linarith
    have hu0 := hhalf u.re he0
    have hu1 := hhalf u.imI he1
    have hu2 := hhalf u.imJ he2
    have hu3 := hhalf u.imK he3
    refine ⟨u, ⟨t₀ - t₃, t₁ - t₃, t₂ - t₃, 2 * t₃ - 1, ?_⟩, ?_⟩
    · refine q_ext ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    · simp

private lemma hurwitz_div {a b : ℍ[ℚ]} (ha : IsHurwitz a) (hb : IsHurwitz b) (hb0 : b ≠ 0) :
    ∃ q r : ℍ[ℚ], IsHurwitz q ∧ IsHurwitz r ∧ a = q * b + r ∧ r.normSq < b.normSq := by
  have hbn : 0 < b.normSq := lt_of_le_of_ne Quaternion.normSq_nonneg
    (Ne.symm (Quaternion.normSq_ne_zero.mpr hb0))
  let u : ℍ[ℚ] := (b.normSq⁻¹ : ℚ) • (a * star b)
  obtain ⟨q, hqH, hlt⟩ := isHurwitz_round_approx u
  refine ⟨q, a - q * b, hqH, isHurwitz_sub ha (isHurwitz_mul hqH hb), by noncomm_ring, ?_⟩
  have hmul : a - q * b = (u - q) * b := by
    have hub : u * b = a := by
      dsimp [u]
      rw [← Quaternion.coe_mul_eq_smul, mul_assoc, mul_assoc a (star b) b, Quaternion.star_mul_self b,
        ← Quaternion.coe_commutes (b.normSq : ℚ) a, ← mul_assoc,
        ← Quaternion.coe_mul, inv_mul_cancel₀ hbn.ne', Quaternion.coe_one, one_mul]
    rw [sub_mul, hub]
  rw [hmul, map_mul]
  exact (mul_lt_iff_lt_one_left hbn).mpr hlt

private lemma hurwitz_rightGCD_aux : ∀ n : ℕ, ∀ a b : ℍ[ℚ], IsHurwitz a → IsHurwitz b →
    b.normSq ≤ (n : ℚ) →
    ∃ g u v x y : ℍ[ℚ], IsHurwitz g ∧ IsHurwitz u ∧ IsHurwitz v ∧ IsHurwitz x ∧ IsHurwitz y ∧
      g = u * a + v * b ∧ a = x * g ∧ b = y * g := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hb hbn
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨a, 1, 0, 1, 0, ha, isHurwitz_one, isHurwitz_zero, isHurwitz_one, isHurwitz_zero,
        by simp, by simp, by simp⟩
    · obtain ⟨q, r, hqH, hrH, hdiv, hrlt⟩ := hurwitz_div ha hb hb0
      obtain ⟨nr, hnr⟩ := isHurwitz_normSq_nat hrH
      obtain ⟨nb, hnb⟩ := isHurwitz_normSq_nat hb
      have hrnb : nr < nb := by
        have : (nr : ℚ) < (nb : ℚ) := by rw [← hnr, ← hnb]; exact hrlt
        exact_mod_cast this
      have hnbn : nb ≤ n := by
        have : (nb : ℚ) ≤ (n : ℚ) := by rw [← hnb]; exact hbn
        exact_mod_cast this
      obtain ⟨g, u, v, x, y, hgH, huH, hvH, hxH, hyH, hlin, hx, hy⟩ :=
        ih nr (lt_of_lt_of_le hrnb hnbn) b r hb hrH hnr.le
      refine ⟨g, v, u - v * q, q * x + y, x, hgH, hvH,
        isHurwitz_sub huH (isHurwitz_mul hvH hqH),
        isHurwitz_add (isHurwitz_mul hqH hxH) hyH, hxH, ?_, ?_, hx⟩
      · rw [hlin]
        have hr_eq : r = a - q * b := eq_sub_of_add_eq' hdiv.symm
        rw [hr_eq]
        noncomm_ring
      · rw [hdiv, hx, hy]
        noncomm_ring

private lemma hurwitz_rightGCD {a b : ℍ[ℚ]} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    ∃ g u v x y : ℍ[ℚ], IsHurwitz g ∧ IsHurwitz u ∧ IsHurwitz v ∧ IsHurwitz x ∧ IsHurwitz y ∧
      g = u * a + v * b ∧ a = x * g ∧ b = y * g := by
  obtain ⟨nb, hnb⟩ := isHurwitz_normSq_nat hb
  exact hurwitz_rightGCD_aux nb a b ha hb hnb.le

/-! ## Part 3: Units `U_12`, orbit injectivity, and mod-4 sum invariance -/

private def u12Int (i : Fin 12) : ℤ × ℤ × ℤ × ℤ :=
  match i.val with
  | 0 => (2, 0, 0, 0)
  | 1 => (0, 2, 0, 0)
  | 2 => (0, 0, 2, 0)
  | 3 => (0, 0, 0, 2)
  | 4 => (1, 1, 1, 1)
  | 5 => (1, 1, 1, -1)
  | 6 => (1, 1, -1, 1)
  | 7 => (1, 1, -1, -1)
  | 8 => (1, -1, 1, 1)
  | 9 => (1, -1, 1, -1)
  | 10 => (1, -1, -1, 1)
  | _ => (1, -1, -1, -1)

private def u12Q (i : Fin 12) : ℍ[ℚ] :=
  let t := u12Int i
  qmk ((t.1 : ℚ) / 2) ((t.2.1 : ℚ) / 2) ((t.2.2.1 : ℚ) / 2) ((t.2.2.2 : ℚ) / 2)

private lemma u12Q_isHurwitz (i : Fin 12) : IsHurwitz (u12Q i) := by
  fin_cases i
  · exact ⟨1, 0, 0, 0, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, 1, 0, 0, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, 0, 1, 0, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨-1, -1, -1, 2, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, 0, 0, 1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨1, 1, 1, -1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, 0, -1, 1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨1, 1, 0, -1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, -1, 0, 1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨1, 0, 1, -1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, -1, -1, 1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨1, 0, 0, -1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩

private lemma u12Q_normSq (i : Fin 12) : (u12Q i).normSq = 1 := by
  rw [Quaternion.normSq_def']
  fin_cases i <;> simp [u12Q, u12Int] <;> norm_num

private lemma u12Int_inj {i j : Fin 12} (h : u12Int i = u12Int j) : i = j := by
  revert i j h; decide

private lemma u12Int_ne_neg (i j : Fin 12) :
    u12Int i ≠ (- (u12Int j).1, - (u12Int j).2.1, - (u12Int j).2.2.1, - (u12Int j).2.2.2) := by
  revert i j; decide

private lemma u12Q_inj {i j : Fin 12} (h : u12Q i = u12Q j) : i = j := by
  apply u12Int_inj
  have h0 := congrArg (fun q : ℍ[ℚ] => q.re) h
  have h1 := congrArg (fun q : ℍ[ℚ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℚ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℚ] => q.imK) h
  simp only [u12Q] at h0 h1 h2 h3
  have e0 : (u12Int i).1 = (u12Int j).1 := by exact_mod_cast show ((u12Int i).1 : ℚ) = (u12Int j).1 by linarith
  have e1 : (u12Int i).2.1 = (u12Int j).2.1 := by exact_mod_cast show ((u12Int i).2.1 : ℚ) = (u12Int j).2.1 by linarith
  have e2 : (u12Int i).2.2.1 = (u12Int j).2.2.1 := by exact_mod_cast show ((u12Int i).2.2.1 : ℚ) = (u12Int j).2.2.1 by linarith
  have e3 : (u12Int i).2.2.2 = (u12Int j).2.2.2 := by exact_mod_cast show ((u12Int i).2.2.2 : ℚ) = (u12Int j).2.2.2 by linarith
  ext <;> assumption

private lemma u12Q_ne_neg (i j : Fin 12) : u12Q i ≠ -u12Q j := by
  intro h
  apply u12Int_ne_neg i j
  have h0 := congrArg (fun q : ℍ[ℚ] => q.re) h
  have h1 := congrArg (fun q : ℍ[ℚ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℚ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℚ] => q.imK) h
  simp only [u12Q, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg] at h0 h1 h2 h3
  have e0 : (u12Int i).1 = -(u12Int j).1 := by exact_mod_cast show ((u12Int i).1 : ℚ) = -((u12Int j).1 : ℚ) by linarith
  have e1 : (u12Int i).2.1 = -(u12Int j).2.1 := by exact_mod_cast show ((u12Int i).2.1 : ℚ) = -((u12Int j).2.1 : ℚ) by linarith
  have e2 : (u12Int i).2.2.1 = -(u12Int j).2.2.1 := by exact_mod_cast show ((u12Int i).2.2.1 : ℚ) = -((u12Int j).2.2.1 : ℚ) by linarith
  have e3 : (u12Int i).2.2.2 = -(u12Int j).2.2.2 := by exact_mod_cast show ((u12Int i).2.2.2 : ℚ) = -((u12Int j).2.2.2 : ℚ) by linarith
  ext <;> assumption

private lemma sq_sum_eq_four_of_two {a b c d : ℤ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4) (ha : a ^ 2 = 4) :
    b = 0 ∧ c = 0 ∧ d = 0 := by
  have hb0 : b ^ 2 = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
  have hc0 : c ^ 2 = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
  have hd0 : d ^ 2 = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
  exact ⟨sq_eq_zero_iff.mp hb0, sq_eq_zero_iff.mp hc0, sq_eq_zero_iff.mp hd0⟩

private lemma orbit_z_impossible {m : ℕ} (hm : 3 < m) {x y z a b c d : ℤ}
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 = m)
    (hgcd : Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1)
    (hnorm4 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4)
    (hpar : a % 2 = d % 2 ∧ b % 2 = d % 2 ∧ c % 2 = d % 2)
    (e1 : c * z = d * y) (e2 : d * x = b * z) (e3 : b * y = c * x)
    (ha_ne : a.natAbs ≠ 2) : False := by
  have ha_le : a.natAbs ≤ 2 := by
    have hsq : a ^ 2 ≤ 4 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hsq' : (a.natAbs : ℤ) ^ 2 ≤ 4 := by simpa [Int.natAbs_sq] using hsq
    by_contra! h
    have : (3 : ℤ) ≤ a.natAbs := by exact_mod_cast h
    nlinarith
  have ha1 : a.natAbs = 0 ∨ a.natAbs = 1 := by omega
  rcases ha1 with ha0' | ha1'
  · have ha0'' : a = 0 := Int.natAbs_eq_zero.mp ha0'
    have hb_even : 2 ∣ b := by omega
    have hc_even : 2 ∣ c := by omega
    have hd_even : 2 ∣ d := by omega
    have hcases : (b = 0 ∧ c = 0) ∨ (b = 0 ∧ d = 0) ∨ (c = 0 ∧ d = 0) := by
      rcases hb_even with ⟨b', rfl⟩
      rcases hc_even with ⟨c', rfl⟩
      rcases hd_even with ⟨d', rfl⟩
      rw [ha0''] at hnorm4
      have h1 : b' ^ 2 + c' ^ 2 + d' ^ 2 = 1 := by linarith
      have hbd1 : ∀ t : ℤ, t ^ 2 ≤ 1 → t = -1 ∨ t = 0 ∨ t = 1 := fun t ht => by
        have hta : t.natAbs ≤ 1 := by
          by_contra! h
          have : (2 : ℤ) ≤ t.natAbs := by exact_mod_cast h
          rw [← Int.natAbs_sq] at ht; nlinarith
        rcases Int.natAbs_eq t with h | h <;> omega
      have hb'1 := hbd1 b' (by nlinarith [sq_nonneg c', sq_nonneg d'])
      have hc'1 := hbd1 c' (by nlinarith [sq_nonneg b', sq_nonneg d'])
      have hd'1 := hbd1 d' (by nlinarith [sq_nonneg b', sq_nonneg c'])
      rcases hb'1 with rfl | rfl | rfl <;> rcases hc'1 with rfl | rfl | rfl <;>
        rcases hd'1 with rfl | rfl | rfl <;> omega
    rcases hcases with ⟨hb0, hc0⟩ | ⟨hb0, hd0⟩ | ⟨hc0, hd0⟩
    · have hdne : d ≠ 0 := by intro hd0; rw [ha0'', hb0, hc0, hd0] at hnorm4; norm_num at hnorm4
      have hx0 : x = 0 := (mul_eq_zero.mp (show d * x = 0 by rw [e2, hb0, zero_mul])).resolve_left hdne
      have hy0 : y = 0 := (mul_eq_zero.mp (show d * y = 0 by rw [← e1, hc0, zero_mul])).resolve_left hdne
      rw [hx0, hy0] at hsum hgcd
      simp only [Int.natAbs_zero, Nat.gcd_zero_left] at hgcd
      have hz2 : z ^ 2 = 1 := by rw [← Int.natAbs_sq, hgcd]; norm_num
      have hmZ : (3 : ℤ) < m := by exact_mod_cast hm
      linarith
    · have hcne : c ≠ 0 := by intro hc0; rw [ha0'', hb0, hc0, hd0] at hnorm4; norm_num at hnorm4
      have hx0 : x = 0 := (mul_eq_zero.mp (show c * x = 0 by rw [← e3, hb0, zero_mul])).resolve_left hcne
      have hz0 : z = 0 := (mul_eq_zero.mp (show c * z = 0 by rw [e1, hd0, zero_mul])).resolve_left hcne
      rw [hx0, hz0] at hsum hgcd
      simp only [Int.natAbs_zero, Nat.gcd_zero_left, Nat.gcd_zero_right] at hgcd
      have hy2 : y ^ 2 = 1 := by rw [← Int.natAbs_sq, hgcd]; norm_num
      have hmZ : (3 : ℤ) < m := by exact_mod_cast hm
      linarith
    · have hbne : b ≠ 0 := by intro hb0; rw [ha0'', hb0, hc0, hd0] at hnorm4; norm_num at hnorm4
      have hy0 : y = 0 := (mul_eq_zero.mp (show b * y = 0 by rw [e3, hc0, zero_mul])).resolve_left hbne
      have hz0 : z = 0 := (mul_eq_zero.mp (show b * z = 0 by rw [← e2, hd0, zero_mul])).resolve_left hbne
      rw [hy0, hz0] at hsum hgcd
      simp only [Int.natAbs_zero, Nat.gcd_zero_right] at hgcd
      have hx2 : x ^ 2 = 1 := by rw [← Int.natAbs_sq, hgcd]; norm_num
      have hmZ : (3 : ℤ) < m := by exact_mod_cast hm
      linarith
  · have ha1sq : a ^ 2 = 1 := by
      have : (a.natAbs : ℤ) ^ 2 = 1 := by rw [ha1']; norm_num
      rwa [Int.natAbs_sq] at this
    have hb_odd : b % 2 = 1 := by
      have ha_odd : a % 2 = 1 := by rcases Int.natAbs_eq a with h | h <;> omega
      omega
    have hc_odd : c % 2 = 1 := by omega
    have hd_odd : d % 2 = 1 := by omega
    have hsq_ge1 : ∀ t : ℤ, t % 2 = 1 → 1 ≤ t ^ 2 := fun t ht => by
      rcases (by omega : t ≤ -1 ∨ 1 ≤ t) with h | h <;> nlinarith
    have hb1ge : 1 ≤ b ^ 2 := hsq_ge1 b hb_odd
    have hc1ge : 1 ≤ c ^ 2 := hsq_ge1 c hc_odd
    have hd1ge : 1 ≤ d ^ 2 := hsq_ge1 d hd_odd
    have hb1 : b ^ 2 = 1 := by linarith
    have hc1 : c ^ 2 = 1 := by linarith
    have hd1 : d ^ 2 = 1 := by linarith
    have hxy : x.natAbs = y.natAbs := by
      have hsq1 : (b * y) ^ 2 = (c * x) ^ 2 := by rw [e3]
      have hsq2 : b ^ 2 * y ^ 2 = c ^ 2 * x ^ 2 := by linear_combination hsq1
      rw [hb1, hc1, one_mul, one_mul] at hsq2
      have hsq3 : (x.natAbs : ℤ) ^ 2 = (y.natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_sq, Int.natAbs_sq]; exact hsq2.symm
      exact_mod_cast (sq_eq_sq₀ (Int.natCast_nonneg _) (Int.natCast_nonneg _)).mp hsq3
    have hyz : y.natAbs = z.natAbs := by
      have hsq1 : (c * z) ^ 2 = (d * y) ^ 2 := by rw [e1]
      have hsq2 : c ^ 2 * z ^ 2 = d ^ 2 * y ^ 2 := by linear_combination hsq1
      rw [hc1, hd1, one_mul, one_mul] at hsq2
      have hsq3 : (y.natAbs : ℤ) ^ 2 = (z.natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_sq, Int.natAbs_sq]; exact hsq2.symm
      exact_mod_cast (sq_eq_sq₀ (Int.natCast_nonneg _) (Int.natCast_nonneg _)).mp hsq3
    rw [hxy, hyz, Nat.gcd_self, Nat.gcd_self] at hgcd
    have hz2 : z ^ 2 = 1 := by rw [← Int.natAbs_sq, hgcd]; norm_num
    have hx2 : x ^ 2 = 1 := by rw [← Int.natAbs_sq, hxy, hyz, hgcd]; norm_num
    have hy2 : y ^ 2 = 1 := by rw [← Int.natAbs_sq, hyz, hgcd]; norm_num
    have hmZ : (3 : ℤ) < m := by exact_mod_cast hm
    linarith

private lemma orbit_inj_of_gt_three {m : ℕ} (hm : 3 < m) {x y z : ℤ}
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 = m)
    (hgcd : Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1)
    {i j : Fin 12}
    (heq : u12Q i * qmk 0 x y z * star (u12Q i) = u12Q j * qmk 0 x y z * star (u12Q j)) :
    i = j := by
  let v : ℍ[ℚ] := qmk 0 x y z
  let wi := u12Q i
  let wj := u12Q j
  have hwj : star wj * wj = 1 := by rw [Quaternion.star_mul_self, u12Q_normSq]; rfl
  have hwi' : star wi * wi = 1 := by rw [Quaternion.star_mul_self, u12Q_normSq]; rfl
  have hwj' : wj * star wj = 1 := by rw [Quaternion.self_mul_star, u12Q_normSq]; rfl
  let w := star wj * wi
  have hwH : IsHurwitz w := isHurwitz_mul (isHurwitz_star (u12Q_isHurwitz j)) (u12Q_isHurwitz i)
  have hwn : w.normSq = 1 := by
    dsimp [w]; rw [map_mul, Quaternion.normSq_star, u12Q_normSq, u12Q_normSq, mul_one]
  have hcomm : w * v = v * w := by
    calc w * v = star wj * (wi * v * (star wi * wi)) := by dsimp [w]; rw [hwi']; noncomm_ring
      _ = star wj * ((wi * v * star wi) * wi) := by noncomm_ring
      _ = star wj * ((wj * v * star wj) * wi) := by rw [heq]
      _ = (star wj * wj) * v * (star wj * wi) := by noncomm_ring
      _ = v * w := by rw [hwj, one_mul]
  rcases hwH with ⟨hx, hy, hz, hw, hweq⟩
  obtain ⟨a, ha_def⟩ : ∃ a : ℤ, a = 2 * hx + hw := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℤ, b = 2 * hy + hw := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : ℤ, c = 2 * hz + hw := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℤ, d = hw := ⟨_, rfl⟩
  have ha : (w.re : ℚ) = (a : ℚ) / 2 := by rw [hweq, ha_def]; push_cast; ring
  have hb : (w.imI : ℚ) = (b : ℚ) / 2 := by rw [hweq, hb_def]; push_cast; ring
  have hc : (w.imJ : ℚ) = (c : ℚ) / 2 := by rw [hweq, hc_def]; push_cast; ring
  have hd : (w.imK : ℚ) = (d : ℚ) / 2 := by rw [hweq, hd_def]
  have hnorm4 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 := by
    have hn := hwn
    rw [Quaternion.normSq_def', ha, hb, hc, hd] at hn
    exact_mod_cast show (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 by linear_combination 4 * hn
  have hci := congrArg (fun q : ℍ[ℚ] => q.imI) hcomm
  have hcj := congrArg (fun q : ℍ[ℚ] => q.imJ) hcomm
  have hck := congrArg (fun q : ℍ[ℚ] => q.imK) hcomm
  simp only [q_imI_mul, q_imJ_mul, q_imK_mul, ha, hb, hc, hd] at hci hcj hck
  dsimp [v] at hci hcj hck
  have e1 : c * z = d * y := by
    exact_mod_cast show (c : ℚ) * z = d * y by linear_combination hci
  have e2 : d * x = b * z := by
    exact_mod_cast show (d : ℚ) * x = b * z by linear_combination hcj
  have e3 : b * y = c * x := by
    exact_mod_cast show (b : ℚ) * y = c * x by linear_combination hck
  have hpar : a % 2 = d % 2 ∧ b % 2 = d % 2 ∧ c % 2 = d % 2 := by omega
  by_cases ha0 : a.natAbs = 2
  · have ha2_sq : a ^ 2 = 4 := by
      have : (a.natAbs : ℤ) ^ 2 = 4 := by rw [ha0]; norm_num
      rwa [Int.natAbs_sq] at this
    obtain ⟨hb0, hc0, hd0⟩ := sq_sum_eq_four_of_two hnorm4 ha2_sq
    have hw_pm : w = 1 ∨ w = -1 := by
      rcases Int.natAbs_eq a with ha2 | ha2
      · left; rw [show (1 : ℍ[ℚ]) = qmk 1 0 0 0 from rfl]
        exact q_ext (by rw [ha, ha2, ha0]; norm_num) (by rw [hb, hb0]; norm_num)
          (by rw [hc, hc0]; norm_num) (by rw [hd, hd0]; norm_num)
      · right; rw [show (-1 : ℍ[ℚ]) = qmk (-1) 0 0 0 from rfl]
        exact q_ext (by rw [ha, ha2, ha0]; norm_num) (by rw [hb, hb0]; norm_num)
          (by rw [hc, hc0]; norm_num) (by rw [hd, hd0]; norm_num)
    rcases hw_pm with hw1 | hwm1
    · apply u12Q_inj
      show wi = wj
      calc wi = wj * w := by dsimp [w]; rw [← mul_assoc, hwj', one_mul]
        _ = wj := by rw [hw1, mul_one]
    · exfalso
      apply u12Q_ne_neg i j
      show wi = -wj
      calc wi = wj * w := by dsimp [w]; rw [← mul_assoc, hwj', one_mul]
        _ = -wj := by rw [hwm1, mul_neg_one]
  · exact (orbit_z_impossible hm hsum hgcd hnorm4 hpar e1 e2 e3 ha0).elim

private lemma mod4_sum_inv {g : ℍ[ℚ]} (hg : IsHurwitz g) {A : ℕ} (hng : g.normSq = A) (hAodd : A % 2 = 1)
    {x₀ y₀ z₀ x y z : ℤ} (hx₀ : x₀ % 2 = 1) (hy₀ : y₀ % 2 = 1) (hz₀ : z₀ % 2 = 1)
    (heq : g * qmk 0 x₀ y₀ z₀ * star g = (A : ℚ) • qmk 0 x y z) :
    (x + y + z) % 4 = (x₀ + y₀ + z₀) % 4 := by
  rcases hg with ⟨hx, hy, hz, hw, rfl⟩
  let g0 := qmk ((hx : ℚ) + (hw : ℚ) / 2) ((hy : ℚ) + (hw : ℚ) / 2)
    ((hz : ℚ) + (hw : ℚ) / 2) ((hw : ℚ) / 2)
  have h1 := congrArg (fun q : ℍ[ℚ] => q.imI) heq
  have h2 := congrArg (fun q : ℍ[ℚ] => q.imJ) heq
  have h3 := congrArg (fun q : ℍ[ℚ] => q.imK) heq
  have hsumQ : (g0 * qmk 0 x₀ y₀ z₀ * star g0).imI +
      (g0 * qmk 0 x₀ y₀ z₀ * star g0).imJ + (g0 * qmk 0 x₀ y₀ z₀ * star g0).imK =
      (A : ℚ) * ((x + y + z : ℤ) : ℚ) := by
    dsimp only [g0] at ⊢
    rw [h1, h2, h3]
    simp only [q_imI_smul, q_imJ_smul, q_imK_smul]
    push_cast; ring
  have hngZ : hx ^ 2 + hx * hw + hy ^ 2 + hy * hw + hz ^ 2 + hz * hw + hw ^ 2 = (A : ℤ) := by
    have hn := hng
    rw [Quaternion.normSq_def'] at hn
    dsimp [g0] at hn
    exact_mod_cast show ((hx ^ 2 + hx * hw + hy ^ 2 + hy * hw + hz ^ 2 + hz * hw + hw ^ 2 : ℤ) : ℚ) = A by
      push_cast; linarith
  obtain ⟨ax, hax⟩ : ∃ ax : ℤ, x₀ = 2 * ax + 1 := ⟨(x₀ - 1) / 2, by omega⟩
  obtain ⟨ay, hay⟩ : ∃ ay : ℤ, y₀ = 2 * ay + 1 := ⟨(y₀ - 1) / 2, by omega⟩
  obtain ⟨az, haz⟩ : ∃ az : ℤ, z₀ = 2 * az + 1 := ⟨(z₀ - 1) / 2, by omega⟩
  let Q : ℤ :=
    (-hy ^ 2 + hy * hz - hz ^ 2)
    + ax * (-hx * hz + hy * hz + hy * hw - hz ^ 2 - hz * hw)
    + ay * (hx * hy - hy ^ 2 + hy * hz + hz * hw)
    + az * (-hx * hy + hx * hz - hy ^ 2 - hy * hw - hz ^ 2)
  have hpolyQ : (g0 * qmk 0 x₀ y₀ z₀ * star g0).imI +
      (g0 * qmk 0 x₀ y₀ z₀ * star g0).imJ + (g0 * qmk 0 x₀ y₀ z₀ * star g0).imK =
      ((A : ℤ) * (x₀ + y₀ + z₀) + 4 * Q : ℤ) := by
    rw [← hngZ, hax, hay, haz]
    dsimp only [g0, Q]
    simp only [q_imI_mul, q_imJ_mul, q_imK_mul, q_re_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    push_cast
    ring
  have hZ : (A : ℤ) * (x + y + z) = (A : ℤ) * (x₀ + y₀ + z₀) + 4 * Q := by
    exact_mod_cast hsumQ.symm.trans hpolyQ
  have hdiff : (A : ℤ) * ((x + y + z) - (x₀ + y₀ + z₀)) = 4 * Q := by linarith
  have h4 : (4 : ℤ) ∣ (x + y + z) - (x₀ + y₀ + z₀) := by
    have hcop : IsCoprime (A : ℤ) 4 := by
      have hA2 : (A : ℤ) ^ 2 % 4 = 1 := by
        rcases (by omega : (A : ℤ) % 4 = 1 ∨ (A : ℤ) % 4 = 3) with h | h
        · rw [sq, Int.mul_emod, h]; norm_num
        · rw [sq, Int.mul_emod, h]; norm_num
      have h4dvd : (4 : ℤ) ∣ 1 - (A : ℤ) ^ 2 := Int.dvd_of_emod_eq_zero (by omega)
      refine ⟨(A : ℤ), (1 - (A : ℤ) ^ 2) / 4, ?_⟩
      have := Int.mul_ediv_cancel' h4dvd
      linarith
    exact hcop.symm.dvd_of_dvd_mul_left ⟨Q, hdiff⟩
  omega

/-! ## Part 4: Ideal-to-vector construction, reduced-form uniqueness, and Gauss lower bound -/

private def reducedFormsSet (D : ℕ) : Set (ℕ × ℤ × ℕ) :=
  {q | 0 < q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.1.natAbs ≤ q.1 ∧
    ((q.2.1.natAbs = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) - q.2.1 ^ 2 = (D : ℤ) ∧
    Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2) = 1}

private def signedRepsSet (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) ∧
    Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1}

private def alphaOf (m : ℕ) (v₀ : ℍ[ℚ]) (q : ℕ × ℤ × ℕ) : ℍ[ℚ] :=
  if m % 8 = 3 then (((q.2.1 : ℚ) / 2 : ℚ) : ℍ[ℚ]) + (1 / 2 : ℚ) • v₀
  else (((q.2.1 / 2 : ℤ) : ℚ) : ℍ[ℚ]) + v₀

private lemma mod8_3_odd_coords {m : ℕ} {x y z : ℤ} (hm : m % 8 = 3)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ)) :
    x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  have tab : ∀ a b c : Fin 8, (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 8 = 3 →
      a.val % 2 = 1 ∧ b.val % 2 = 1 ∧ c.val % 2 = 1 := by decide
  have hx : x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = m := by
    exact_mod_cast show (x.natAbs : ℤ) ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = m by
      simpa [Int.natCast_natAbs, sq_abs] using h
  have hm8 : ((x.natAbs % 8) ^ 2 + (y.natAbs % 8) ^ 2 + (z.natAbs % 8) ^ 2) % 8 = 3 := by
    have h1 := Nat.mod_modEq x.natAbs 8
    have h2 := Nat.mod_modEq y.natAbs 8
    have h3 := Nat.mod_modEq z.natAbs 8
    have hsum := ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)
    rw [Nat.ModEq, hx, hm] at hsum
    exact hsum
  obtain ⟨h1, h2, h3⟩ := tab ⟨x.natAbs % 8, Nat.mod_lt _ (by decide)⟩
    ⟨y.natAbs % 8, Nat.mod_lt _ (by decide)⟩ ⟨z.natAbs % 8, Nat.mod_lt _ (by decide)⟩ hm8
  have ha : ∀ t : ℤ, t.natAbs % 8 % 2 = 1 → t % 2 = 1 := by
    intro t ht
    rcases Int.natAbs_eq t with he | he <;> omega
  exact ⟨ha x h1, ha y h2, ha z h3⟩

private lemma alphaOf_isHurwitz {m D : ℕ} {x₀ y₀ z₀ : ℤ}
    (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D) :
    IsHurwitz (alphaOf m (qmk 0 x₀ y₀ z₀) q) := by
  have hdisc := hq.2.2.2.2.1
  rw [hD] at hdisc
  by_cases h3 : m % 8 = 3
  · rw [if_pos h3] at hdisc
    obtain ⟨hx, hy, hz⟩ := mod8_3_odd_coords h3 hv₀
    have hB : q.2.1 % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
        have : 4 * ((q.1 : ℤ) * q.2.2 - k ^ 2) = m := by rw [hk] at hdisc; linarith
        omega
      · exact h
    obtain ⟨kb, hkb⟩ : ∃ kb : ℤ, q.2.1 = 2 * kb + 1 := ⟨(q.2.1 - 1) / 2, by omega⟩
    obtain ⟨kx, hkx⟩ : ∃ kx : ℤ, x₀ = 2 * kx + 1 := ⟨(x₀ - 1) / 2, by omega⟩
    obtain ⟨ky, hky⟩ : ∃ ky : ℤ, y₀ = 2 * ky + 1 := ⟨(y₀ - 1) / 2, by omega⟩
    obtain ⟨kz, hkz⟩ : ∃ kz : ℤ, z₀ = 2 * kz + 1 := ⟨(z₀ - 1) / 2, by omega⟩
    refine ⟨kb - kz, kx - kz, ky - kz, 2 * kz + 1, ?_⟩
    simp only [alphaOf, h3, if_true]
    refine q_ext ?_ ?_ ?_ ?_ <;>
      simp only [q_re_add, q_imI_add, q_imJ_add, q_imK_add,
        q_re_coe, q_imI_coe, q_imJ_coe, q_imK_coe,
        q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul] <;>
      push_cast [hkb, hkx, hky, hkz] <;> ring
  · rw [if_neg h3] at hdisc
    simp only [alphaOf, h3, if_false]
    refine isHurwitz_add (isHurwitz_intCast _) (isHurwitz_of_int_coords 0 x₀ y₀ z₀)

private lemma alphaOf_norm_and_sq {m D : ℕ} {x₀ y₀ z₀ : ℤ}
    (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D) :
    let α := alphaOf m (qmk 0 x₀ y₀ z₀) q
    α.normSq = (q.1 : ℚ) * (q.2.2 : ℚ) ∧
    α ^ 2 = (q.2.1 : ℚ) • α - ((q.1 * q.2.2 : ℕ) : ℍ[ℚ]) ∧
    α + star α = (q.2.1 : ℍ[ℚ]) := by
  have hdisc := hq.2.2.2.2.1
  rw [hD] at hdisc
  have hv₀q : (x₀ : ℚ) ^ 2 + y₀ ^ 2 + z₀ ^ 2 = m := by exact_mod_cast hv₀
  by_cases h3 : m % 8 = 3
  · rw [if_pos h3] at hdisc
    have hdiscQ : (4 : ℚ) * q.1 * q.2.2 - q.2.1 ^ 2 = m := by exact_mod_cast hdisc
    simp only [alphaOf, h3, if_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [Quaternion.normSq_def']
      simp only [q_re_add, q_imI_add, q_imJ_add, q_imK_add, q_re_coe, q_imI_coe, q_imJ_coe, q_imK_coe,
        q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul]; linarith
    · rw [sq]
      refine q_ext ?_ ?_ ?_ ?_
      · simp; linarith
      · simp; ring
      · simp; ring
      · simp; ring
    · refine q_ext ?_ ?_ ?_ ?_ <;> simp
  · rw [if_neg h3] at hdisc
    have hBeven : (2 : ℤ) ∣ q.2.1 := by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · obtain ⟨k, hk⟩ : ∃ k : ℤ, q.2.1 = 2 * k + 1 := ⟨(q.2.1 - 1) / 2, by omega⟩
        rw [hk] at hdisc; push_cast at hdisc
        have : 4 * ((q.1 : ℤ) * q.2.2 - k * (k + 1) - m) = 1 := by linarith
        omega
    have hBdiv : ((q.2.1 / 2 : ℤ) : ℚ) = (q.2.1 : ℚ) / 2 := by
      obtain ⟨k, hk⟩ := hBeven
      rw [hk, Int.mul_ediv_cancel_left _ (by decide)]; push_cast; ring
    have hdiscQ : (4 : ℚ) * q.1 * q.2.2 - q.2.1 ^ 2 = 4 * m := by exact_mod_cast hdisc
    simp only [alphaOf, h3, if_false]
    refine ⟨?_, ?_, ?_⟩
    · rw [Quaternion.normSq_def']
      simp [hBdiv]; linarith
    · rw [sq]
      refine q_ext ?_ ?_ ?_ ?_
      · simp [hBdiv]; nlinarith [hdiscQ, hv₀q]
      · simp [hBdiv]; ring
      · simp [hBdiv]; ring
      · simp [hBdiv]; ring
    · refine q_ext ?_ ?_ ?_ ?_
      · simp [hBdiv]
      · simp
      · simp
      · simp

private lemma not_four_dvd_AC {m D : ℕ} (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7)
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D) :
    ¬ 4 ∣ q.1 * q.2.2 := by
  have hdisc := hq.2.2.2.2.1
  rw [hD] at hdisc
  by_cases h3 : m % 8 = 3
  · rw [if_pos h3] at hdisc
    have hB : q.2.1 % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
        have : 4 * ((q.1 : ℤ) * q.2.2 - k ^ 2) = m := by rw [hk] at hdisc; linarith
        omega
      · exact h
    obtain ⟨k, hk⟩ : ∃ k : ℤ, q.2.1 = 2 * k + 1 := ⟨(q.2.1 - 1) / 2, by omega⟩
    have hsq : q.2.1 ^ 2 = 8 * (k * (k + 1) / 2) + 1 := by
      have hev : Even (k * (k + 1)) := Int.even_mul_succ_self k
      obtain ⟨t, ht⟩ := hev
      have ht2 : k * (k + 1) / 2 = t := by omega
      rw [hk, ht2, show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, ht]; ring
    intro hdv
    obtain ⟨s, hs⟩ := hdv
    have : (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) = 16 * (s : ℤ) := by
      have : (q.1 : ℤ) * q.2.2 = 4 * s := by exact_mod_cast hs
      linarith
    omega
  · rw [if_neg h3] at hdisc
    intro hdv
    obtain ⟨k, hk⟩ : ∃ k : ℤ, q.2.1 = 2 * k := by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · obtain ⟨t, ht⟩ : ∃ t : ℤ, q.2.1 = 2 * t + 1 := ⟨(q.2.1 - 1) / 2, by omega⟩
        rw [ht] at hdisc; push_cast at hdisc
        have : 4 * ((q.1 : ℤ) * q.2.2 - t * (t + 1) - m) = 1 := by linarith
        omega
    obtain ⟨s, hs⟩ := hdv
    have h1 : 4 * (s : ℤ) - k ^ 2 = (m : ℤ) := by
      have hsZ : (q.1 : ℤ) * q.2.2 = 4 * s := by exact_mod_cast hs
      rw [hk] at hdisc; push_cast at hdisc
      linarith
    have hk2 : k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
      rcases Int.emod_two_eq_zero_or_one k with h | h
      · obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h
        rw [ht]; left; ring_nf; omega
      · obtain ⟨t, ht⟩ := show ∃ t : ℤ, k = 2 * t + 1 from ⟨(k - 1) / 2, by omega⟩
        rw [ht]; right; ring_nf; omega
    omega

private lemma ideal_inter_int {m D : ℕ} (h4 : ¬ 4 ∣ m) (_h7 : m % 8 ≠ 7)
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {x₀ y₀ z₀ : ℤ} (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hgcd : Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) = 1)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D)
    {u v : ℍ[ℚ]} (hu : IsHurwitz u) (hv : IsHurwitz v)
    {k : ℤ} (hk : u * (q.1 : ℍ[ℚ]) + v * alphaOf m (qmk 0 x₀ y₀ z₀) q = (k : ℍ[ℚ])) :
    (q.1 : ℤ) ∣ k := by
  let v₀ := qmk 0 x₀ y₀ z₀
  let α := alphaOf m v₀ q
  obtain ⟨hαnorm, _, hαtr⟩ := alphaOf_norm_and_sq hv₀ hD hq
  have hαH := alphaOf_isHurwitz hv₀ hD hq
  have hApos : 0 < q.1 := hq.1
  by_contra hnot
  let d : ℕ := Nat.gcd k.natAbs q.1
  have hd_dvd_A : d ∣ q.1 := Nat.gcd_dvd_right _ _
  have hd_dvd_k : (d : ℤ) ∣ k := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd_lt : d < q.1 := lt_of_le_of_ne (Nat.le_of_dvd hApos hd_dvd_A) (fun h => by
    apply hnot; rw [← h]; exact hd_dvd_k)
  let s_a := Nat.gcdA k.natAbs q.1
  let s_b := Nat.gcdB k.natAbs q.1
  have hbezN : (d : ℤ) = k.natAbs * s_a + q.1 * s_b := Nat.gcd_eq_gcd_ab k.natAbs q.1
  let sgn : ℤ := if 0 ≤ k then 1 else -1
  have hsgn : (k.natAbs : ℤ) = sgn * k := by
    dsimp [sgn]; rcases Int.natAbs_eq k with h | h <;> split_ifs <;> omega
  let u' : ℍ[ℚ] := ((sgn * s_a : ℤ) : ℍ[ℚ]) * u + (s_b : ℍ[ℚ])
  let v' : ℍ[ℚ] := ((sgn * s_a : ℤ) : ℍ[ℚ]) * v
  have hu' : IsHurwitz u' := isHurwitz_add (isHurwitz_mul (isHurwitz_intCast _) hu) (isHurwitz_intCast _)
  have hv' : IsHurwitz v' := isHurwitz_mul (isHurwitz_intCast _) hv
  have hd_eq : u' * (q.1 : ℍ[ℚ]) + v' * α = (d : ℍ[ℚ]) := by
    have hs1 : ((sgn * s_a : ℤ) : ℍ[ℚ]) * (k : ℍ[ℚ]) = ((k.natAbs * s_a : ℤ) : ℍ[ℚ]) := by
      rw [← Int.cast_mul, hsgn]; congr 1; ring
    calc u' * (q.1 : ℍ[ℚ]) + v' * α
        = ((sgn * s_a : ℤ) : ℍ[ℚ]) * (u * (q.1 : ℍ[ℚ]) + v * α) + (s_b : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) := by
          dsimp [u', v']; noncomm_ring
      _ = ((sgn * s_a : ℤ) : ℍ[ℚ]) * (k : ℍ[ℚ]) + (s_b : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) := by rw [hk]
      _ = ((k.natAbs * s_a + q.1 * s_b : ℤ) : ℍ[ℚ]) := by
        rw [hs1]; push_cast; rw [coe_intCast_comm s_b (q.1 : ℍ[ℚ])]
      _ = (d : ℍ[ℚ]) := by rw [← hbezN]; norm_cast
  have hmul : (d : ℍ[ℚ]) * star α = (q.1 : ℍ[ℚ]) * (u' * star α + v' * (q.2.2 : ℍ[ℚ])) := by
    have hαstar : α * star α = (q.1 : ℍ[ℚ]) * (q.2.2 : ℍ[ℚ]) := by
      rw [Quaternion.self_mul_star, hαnorm]; push_cast; rfl
    calc (d : ℍ[ℚ]) * star α = (u' * (q.1 : ℍ[ℚ]) + v' * α) * star α := by rw [hd_eq]
      _ = u' * ((q.1 : ℍ[ℚ]) * star α) + v' * (α * star α) := by noncomm_ring
      _ = u' * (star α * (q.1 : ℍ[ℚ])) + v' * ((q.2.2 : ℍ[ℚ]) * (q.1 : ℍ[ℚ])) := by
        rw [hαstar, coe_natCast_comm q.1, coe_natCast_comm q.1 (q.2.2 : ℍ[ℚ])]
      _ = (q.1 : ℍ[ℚ]) * (u' * star α + v' * (q.2.2 : ℍ[ℚ])) := by
        rw [coe_natCast_comm q.1 (u' * star α + v' * (q.2.2 : ℍ[ℚ]))]
        noncomm_ring
  let w0 : ℍ[ℚ] := u' * star α + v' * (q.2.2 : ℍ[ℚ])
  have hw0H : IsHurwitz w0 :=
    isHurwitz_add (isHurwitz_mul hu' (isHurwitz_star hαH)) (isHurwitz_mul hv' (isHurwitz_natCast _))
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hApos
  obtain ⟨r, hr⟩ := hd_dvd_A
  have hr_gt1 : 1 < r := by
    by_contra! hle
    interval_cases r <;> simp at hr <;> omega
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr_gt1.ne'
  obtain ⟨t, ht⟩ := hpr
  have hApdt : q.1 = d * p * t := by rw [hr, ht]; ring
  let w : ℍ[ℚ] := (t : ℍ[ℚ]) * w0
  have hwH : IsHurwitz w := isHurwitz_mul (isHurwitz_natCast t) hw0H
  have hstar_eq : star α = (p : ℍ[ℚ]) * w := by
    have h1 : (d : ℍ[ℚ]) * star α = (d : ℍ[ℚ]) * ((p : ℍ[ℚ]) * w) := by
      rw [hmul, hApdt]
      dsimp [w, w0]
      rw [Nat.cast_mul, Nat.cast_mul]
      noncomm_ring
    exact mul_left_cancel₀ (natCast_q_ne_zero hd_pos.ne') h1
  have hstar_val : star α = (q.2.1 : ℍ[ℚ]) - α := by
    rw [eq_sub_iff_add_eq', hαtr]
  by_cases hp2 : p = 2
  · subst hp2
    have hAeven : 2 ∣ q.1 := ⟨d * t, by rw [hApdt]; ring⟩
    have hm3 : m % 8 ≠ 3 := by
      intro h3
      have hdisc := hq.2.2.2.2.1
      rw [hD, if_pos h3] at hdisc
      obtain ⟨uA, huA⟩ := hAeven
      have hq1_2 : (q.1 : ℤ) = 2 * uA := by exact_mod_cast huA
      have : q.2.1 ^ 2 = 8 * (uA * q.2.2) - m := by
        rw [hq1_2] at hdisc; linarith
      have hB_mod8 := sq_mod8 q.2.1
      set P : ℤ := uA * q.2.2
      set Bsq : ℤ := q.2.1 ^ 2
      have hP_eq : Bsq = 8 * P - (m : ℤ) := this
      have hm8 : (m : ℤ) % 8 = 3 := by exact_mod_cast h3
      rcases hB_mod8 with h0 | h1 | h4' <;> omega
    have hBeven : (2 : ℤ) ∣ q.2.1 := by
      have hdisc := hq.2.2.2.2.1
      rw [hD, if_neg hm3] at hdisc
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · obtain ⟨k, hk⟩ := show ∃ k : ℤ, q.2.1 = 2 * k + 1 from ⟨(q.2.1 - 1) / 2, by omega⟩
        rw [hk] at hdisc; ring_nf at hdisc; omega
    obtain ⟨kb, hkb⟩ := hBeven
    have hstar_c : star α = qmk (kb : ℚ) (-x₀) (-y₀) (-z₀) := by
      rw [hstar_val]
      simp only [α, alphaOf, hm3, if_false, v₀]
      have hkb_div : ((q.2.1 / 2 : ℤ) : ℚ) = (kb : ℚ) := by
        rw [hkb, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
      have hB_q : (q.2.1 : ℚ) = 2 * kb := by exact_mod_cast hkb
      refine q_ext ?_ ?_ ?_ ?_
      · simp; rw [hkb_div, hB_q]; ring
      · simp
      · simp
      · simp
    rcases hwH with ⟨wx, wy, wz, ww, hweq⟩
    have h0 : (kb : ℚ) = 2 * ((wx : ℚ) + (ww : ℚ) / 2) := by
      have := congrArg (fun q : ℍ[ℚ] => q.re) hstar_eq
      rw [hstar_c, hweq] at this
      simp only [q_re_mul, Quaternion.re_natCast, Quaternion.imI_natCast, Quaternion.imJ_natCast,
        Quaternion.imK_natCast] at this
      push_cast at this; linarith
    have h1 : -(x₀ : ℚ) = 2 * ((wy : ℚ) + (ww : ℚ) / 2) := by
      have := congrArg (fun q : ℍ[ℚ] => q.imI) hstar_eq
      rw [hstar_c, hweq] at this
      simp only [q_imI_mul, Quaternion.re_natCast, Quaternion.imI_natCast, Quaternion.imJ_natCast,
        Quaternion.imK_natCast, zero_mul, add_zero, sub_zero] at this
      push_cast at this; linarith
    have h2 : -(y₀ : ℚ) = 2 * ((wz : ℚ) + (ww : ℚ) / 2) := by
      have := congrArg (fun q : ℍ[ℚ] => q.imJ) hstar_eq
      rw [hstar_c, hweq] at this
      simp only [q_imJ_mul, Quaternion.re_natCast, Quaternion.imI_natCast, Quaternion.imJ_natCast,
        Quaternion.imK_natCast, zero_mul, add_zero, sub_zero] at this
      push_cast at this; linarith
    have h3 : -(z₀ : ℚ) = 2 * ((ww : ℚ) / 2) := by
      have := congrArg (fun q : ℍ[ℚ] => q.imK) hstar_eq
      rw [hstar_c, hweq] at this
      simp only [q_imK_mul, Quaternion.re_natCast, Quaternion.imI_natCast, Quaternion.imJ_natCast,
        Quaternion.imK_natCast, zero_mul, add_zero, sub_zero] at this
      push_cast at this; linarith
    have hkbe : kb = 2 * wx + ww := by exact_mod_cast (by linarith : (kb : ℚ) = 2 * wx + ww)
    have hxe : -x₀ = 2 * wy + ww := by exact_mod_cast (by linarith : (-x₀ : ℚ) = 2 * wy + ww)
    have hye : -y₀ = 2 * wz + ww := by exact_mod_cast (by linarith : (-y₀ : ℚ) = 2 * wz + ww)
    have hze : -z₀ = ww := by exact_mod_cast (by linarith : (-z₀ : ℚ) = ww)
    rcases Int.emod_two_eq_zero_or_one ww with hww | hww
    · have : (4 : ℤ) ∣ x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 := by
        obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hww
        have : x₀ = 2 * (-wy - k) := by omega
        have : y₀ = 2 * (-wz - k) := by omega
        have : z₀ = 2 * (-k) := by omega
        rw [‹x₀ = _›, ‹y₀ = _›, ‹z₀ = _›]; ring_nf; omega
      rw [hv₀] at this
      exact h4 (Int.natCast_dvd.mp this)
    · have : (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) % 8 = 3 := by
        have hx8 : x₀ % 2 = 1 := by omega
        have hy8 : y₀ % 2 = 1 := by omega
        have hz8 : z₀ % 2 = 1 := by omega
        have sq8 : ∀ t : ℤ, t % 2 = 1 → t ^ 2 % 8 = 1 := by
          intro t ht; obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨(t - 1)/2, by omega⟩
          obtain ⟨s, hs⟩ := Int.even_mul_succ_self k
          have : (2 * k + 1) ^ 2 = 8 * s + 1 := by linarith
          omega
        have := sq8 x₀ hx8; have := sq8 y₀ hy8; have := sq8 z₀ hz8
        omega
      rw [hv₀] at this
      exact hm3 (by omega)
  · rcases hwH with ⟨wx, wy, wz, ww, hweq⟩
    have hp_odd : (p : ℤ) ≠ 2 := by exact_mod_cast hp2
    have h1 := congrArg (fun q : ℍ[ℚ] => 2 * q.imI) hstar_eq
    have h2 := congrArg (fun q : ℍ[ℚ] => 2 * q.imJ) hstar_eq
    have h3 := congrArg (fun q : ℍ[ℚ] => 2 * q.imK) hstar_eq
    rw [hweq] at h1 h2 h3
    simp only [q_imI_mul, q_imJ_mul, q_imK_mul, Quaternion.re_natCast, Quaternion.imI_natCast,
      Quaternion.imJ_natCast, Quaternion.imK_natCast] at h1 h2 h3
    by_cases hm3 : m % 8 = 3
    · have hst : (star α).imI = -x₀ / 2 ∧ (star α).imJ = -y₀ / 2 ∧ (star α).imK = -z₀ / 2 := by
        rw [hstar_val]; simp [α, alphaOf, hm3, v₀]; refine ⟨by ring, by ring, by ring⟩
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx_dvd : (p : ℤ) ∣ x₀ := ⟨-(2 * wy + ww), by exact_mod_cast (by push_cast; linarith : (x₀ : ℚ) = (p : ℚ) * (-(2 * wy + ww : ℤ) : ℤ))⟩
      have hy_dvd : (p : ℤ) ∣ y₀ := ⟨-(2 * wz + ww), by exact_mod_cast (by push_cast; linarith : (y₀ : ℚ) = (p : ℚ) * (-(2 * wz + ww : ℤ) : ℤ))⟩
      have hz_dvd : (p : ℤ) ∣ z₀ := ⟨-ww, by exact_mod_cast (by push_cast; linarith : (z₀ : ℚ) = (p : ℚ) * (-ww : ℤ))⟩
      have hpg := Nat.dvd_gcd (Int.natCast_dvd.mp hx_dvd)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hy_dvd) (Int.natCast_dvd.mp hz_dvd))
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
    · have hst : (star α).imI = -x₀ ∧ (star α).imJ = -y₀ ∧ (star α).imK = -z₀ := by
        rw [hstar_val]; simp [α, alphaOf, hm3, v₀]
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx2_dvd : (p : ℤ) ∣ 2 * x₀ := ⟨-(2 * wy + ww), by exact_mod_cast (by push_cast; linarith : 2 * (x₀ : ℚ) = (p : ℚ) * (-(2 * wy + ww : ℤ) : ℤ))⟩
      have hy2_dvd : (p : ℤ) ∣ 2 * y₀ := ⟨-(2 * wz + ww), by exact_mod_cast (by push_cast; linarith : 2 * (y₀ : ℚ) = (p : ℚ) * (-(2 * wz + ww : ℤ) : ℤ))⟩
      have hz2_dvd : (p : ℤ) ∣ 2 * z₀ := ⟨-ww, by exact_mod_cast (by push_cast; linarith : 2 * (z₀ : ℚ) = (p : ℚ) * (-ww : ℤ))⟩
      have hpcop : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
      have hx_dvd : p ∣ x₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hx2_dvd)
      have hy_dvd : p ∣ y₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hy2_dvd)
      have hz_dvd : p ∣ z₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hz2_dvd)
      have hpg := Nat.dvd_gcd hx_dvd (Nat.dvd_gcd hy_dvd hz_dvd)
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)

private lemma alpha_ne_prime_mul {m D : ℕ} (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7)
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {x₀ y₀ z₀ : ℤ} (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hgcd : Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) = 1)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D)
    {p : ℕ} (hp : p.Prime) {w : ℍ[ℚ]} (hwH : IsHurwitz w) :
    alphaOf m (qmk 0 x₀ y₀ z₀) q ≠ (p : ℍ[ℚ]) * w := by
  intro heq
  let v₀ := qmk 0 x₀ y₀ z₀
  let α := alphaOf m v₀ q
  obtain ⟨hαnorm, _, _⟩ := alphaOf_norm_and_sq hv₀ hD hq
  by_cases hp2 : p = 2
  · subst hp2
    have h4dvd : 4 ∣ q.1 * q.2.2 := by
      obtain ⟨nw, hnw⟩ := isHurwitz_normSq_nat hwH
      have hmul : α.normSq = 4 * (nw : ℚ) := by
        calc α.normSq = (((2 : ℕ) : ℍ[ℚ]) * w).normSq := congrArg Quaternion.normSq (by dsimp [α, v₀]; exact heq)
          _ = ((2 : ℕ) : ℍ[ℚ]).normSq * w.normSq := map_mul _ _ _
          _ = 4 * nw := by rw [natCast_q_normSq 2, hnw]; norm_num
      rw [hαnorm] at hmul
      have hZ : q.1 * q.2.2 = 4 * nw := by exact_mod_cast hmul
      exact ⟨nw, hZ⟩
    exact not_four_dvd_AC h4 h7 hD hq h4dvd
  · rcases hwH with ⟨wx, wy, wz, ww, hweq⟩
    have h1 := congrArg (fun z : ℍ[ℚ] => 2 * z.imI) heq
    have h2 := congrArg (fun z : ℍ[ℚ] => 2 * z.imJ) heq
    have h3 := congrArg (fun z : ℍ[ℚ] => 2 * z.imK) heq
    rw [hweq] at h1 h2 h3
    simp only [q_imI_mul, q_imJ_mul, q_imK_mul, Quaternion.re_natCast, Quaternion.imI_natCast,
      Quaternion.imJ_natCast, Quaternion.imK_natCast] at h1 h2 h3
    by_cases hm3 : m % 8 = 3
    · have hst : α.imI = x₀ / 2 ∧ α.imJ = y₀ / 2 ∧ α.imK = z₀ / 2 := by
        simp [α, alphaOf, hm3, v₀]; refine ⟨by ring, by ring, by ring⟩
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx_dvd : (p : ℤ) ∣ x₀ := ⟨2 * wy + ww, by exact_mod_cast show (x₀ : ℚ) = p * (2 * wy + ww) by linarith⟩
      have hy_dvd : (p : ℤ) ∣ y₀ := ⟨2 * wz + ww, by exact_mod_cast show (y₀ : ℚ) = p * (2 * wz + ww) by linarith⟩
      have hz_dvd : (p : ℤ) ∣ z₀ := ⟨ww, by exact_mod_cast show (z₀ : ℚ) = p * ww by linarith⟩
      have hpg := Nat.dvd_gcd (Int.natCast_dvd.mp hx_dvd)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hy_dvd) (Int.natCast_dvd.mp hz_dvd))
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
    · have hst : α.imI = x₀ ∧ α.imJ = y₀ ∧ α.imK = z₀ := by
        simp [α, alphaOf, hm3, v₀]
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx2_dvd : (p : ℤ) ∣ 2 * x₀ := ⟨2 * wy + ww, by exact_mod_cast show 2 * (x₀ : ℚ) = p * (2 * wy + ww) by linarith⟩
      have hy2_dvd : (p : ℤ) ∣ 2 * y₀ := ⟨2 * wz + ww, by exact_mod_cast show 2 * (y₀ : ℚ) = p * (2 * wz + ww) by linarith⟩
      have hz2_dvd : (p : ℤ) ∣ 2 * z₀ := ⟨ww, by exact_mod_cast show 2 * (z₀ : ℚ) = p * ww by linarith⟩
      have hpcop : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
      have hx_dvd : p ∣ x₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hx2_dvd)
      have hy_dvd : p ∣ y₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hy2_dvd)
      have hz_dvd : p ∣ z₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hz2_dvd)
      have hpg := Nat.dvd_gcd hx_dvd (Nat.dvd_gcd hy_dvd hz_dvd)
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)

private structure IdealRep (m : ℕ) (v₀ : ℍ[ℚ]) (q : ℕ × ℤ × ℕ) where
  g : ℍ[ℚ]
  u : ℍ[ℚ]
  v : ℍ[ℚ]
  y : ℍ[ℚ]
  gH : IsHurwitz g
  uH : IsHurwitz u
  vH : IsHurwitz v
  yH : IsHurwitz y
  lin : g = u * (q.1 : ℍ[ℚ]) + v * alphaOf m v₀ q
  divA : star g * g = (q.1 : ℍ[ℚ])
  divAlpha : alphaOf m v₀ q = y * g
  normG : g.normSq = q.1
  normY : y.normSq = q.2.2
  vx : ℤ
  vy : ℤ
  vz : ℤ
  v_eq : g * v₀ * star g = (q.1 : ℚ) • qmk 0 vx vy vz
  v_mem : (vx, vy, vz) ∈ signedRepsSet m

private lemma build_idealRep {m D : ℕ} (_hm0 : 0 < m) (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7)
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {x₀ y₀ z₀ : ℤ} (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hgcd : Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) = 1)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D) :
    ∃ _r : IdealRep m (qmk 0 x₀ y₀ z₀) q, True := by
  let v₀ := qmk 0 x₀ y₀ z₀
  let α := alphaOf m v₀ q
  have hαH := alphaOf_isHurwitz hv₀ hD hq
  obtain ⟨hαnorm, hαsq, hαtr⟩ := alphaOf_norm_and_sq hv₀ hD hq
  obtain ⟨g, u, v, x, y, hgH, huH, hvH, hxH, hyH, hlin, hdivA, hdivα⟩ :=
    hurwitz_rightGCD (isHurwitz_natCast q.1) hαH
  obtain ⟨ng, hng⟩ := isHurwitz_normSq_nat hgH
  have hApos : 0 < q.1 := hq.1
  have hgne : g ≠ 0 := by
    intro hg0; rw [hg0, mul_zero] at hdivA
    have : (q.1 : ℚ) = 0 := congrArg (fun z : ℍ[ℚ] => z.re) hdivA
    exact hApos.ne' (by exact_mod_cast this)
  have hng_pos : 0 < ng := by
    have : (0 : ℚ) < g.normSq := lt_of_le_of_ne Quaternion.normSq_nonneg
      (Ne.symm (Quaternion.normSq_ne_zero.mpr hgne))
    rw [hng] at this; exact_mod_cast this
  have hng_mem : (star g * u) * (q.1 : ℍ[ℚ]) + (star g * v) * α = ((ng : ℤ) : ℍ[ℚ]) := by
    calc (star g * u) * (q.1 : ℍ[ℚ]) + (star g * v) * α
        = star g * (u * (q.1 : ℍ[ℚ]) + v * α) := by noncomm_ring
      _ = star g * g := by rw [← hlin]
      _ = g.normSq := Quaternion.star_mul_self g
      _ = ((ng : ℤ) : ℍ[ℚ]) := by rw [hng]; norm_cast
  have hAdvd : q.1 ∣ ng := Int.natCast_dvd.mp (ideal_inter_int h4 h7 hD hv₀ hgcd hq
    (isHurwitz_mul (isHurwitz_star hgH) huH) (isHurwitz_mul (isHurwitz_star hgH) hvH) hng_mem)
  obtain ⟨k, hk⟩ := hAdvd
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk; omega
    · exact hpos
  have hkx : (k : ℍ[ℚ]) * x = star g := by
    have hmul : (q.1 : ℍ[ℚ]) * ((k : ℍ[ℚ]) * x) = (q.1 : ℍ[ℚ]) * star g := by
      have hqx : (q.1 : ℍ[ℚ]) * x = x * (q.1 : ℍ[ℚ]) := coe_natCast_comm q.1 x
      have hkx' : (k : ℍ[ℚ]) * x = x * (k : ℍ[ℚ]) := coe_natCast_comm k x
      calc (q.1 : ℍ[ℚ]) * ((k : ℍ[ℚ]) * x)
          = ((q.1 : ℍ[ℚ]) * x) * (k : ℍ[ℚ]) := by rw [hkx']; noncomm_ring
        _ = x * ((q.1 : ℍ[ℚ]) * (k : ℍ[ℚ])) := by rw [hqx]; noncomm_ring
        _ = x * (g * star g) := by
          rw [Quaternion.self_mul_star g, hng, hk]; push_cast; rfl
        _ = (x * g) * star g := by noncomm_ring
        _ = (q.1 : ℍ[ℚ]) * star g := by rw [← hdivA]
    exact mul_left_cancel₀ (natCast_q_ne_zero hApos.ne') hmul
  have hk_eq1 : k = 1 := by
    by_contra hk1
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
    obtain ⟨t, ht⟩ := hpk
    have hg_fac : g = (p : ℍ[ℚ]) * ((t : ℍ[ℚ]) * star x) := by
      have h1 : g = star ((k : ℍ[ℚ]) * x) := by rw [hkx, star_star]
      rw [h1, ht, Nat.cast_mul, star_mul, star_mul, star_natCast_q p, star_natCast_q t,
        coe_natCast_comm t (star x), coe_natCast_comm p (star x * (t : ℍ[ℚ]))]
      noncomm_ring
    have hα_fac : α = (p : ℍ[ℚ]) * (y * ((t : ℍ[ℚ]) * star x)) := by
      dsimp [α, v₀]; rw [hdivα, hg_fac, ← mul_assoc y (p : ℍ[ℚ]), mul_natCast_comm y p, mul_assoc]
    exact alpha_ne_prime_mul h4 h7 hD hv₀ hgcd hq hp
      (isHurwitz_mul hyH (isHurwitz_mul (isHurwitz_natCast t) (isHurwitz_star hxH))) hα_fac
  have hngA : g.normSq = q.1 := by rw [hng, hk, hk_eq1, mul_one]
  have hx_eq : x = star g := by simpa [hk_eq1] using hkx
  have hstar_g : star g * g = (q.1 : ℍ[ℚ]) := by rw [Quaternion.star_mul_self g, hngA]; norm_cast
  have hg_star : g * star g = (q.1 : ℍ[ℚ]) := by rw [Quaternion.self_mul_star g, hngA]; norm_cast
  have hy_norm : y.normSq = q.2.2 := by
    have h1 : (q.1 : ℚ) * y.normSq = (q.1 : ℚ) * (q.2.2 : ℚ) := by
      calc (q.1 : ℚ) * y.normSq = y.normSq * (q.1 : ℚ) := mul_comm _ _
        _ = y.normSq * g.normSq := by rw [hngA]
        _ = (y * g).normSq := (map_mul _ _ _).symm
        _ = α.normSq := by dsimp [α, v₀]; rw [← hdivα]
        _ = (q.1 : ℚ) * (q.2.2 : ℚ) := hαnorm
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hApos.ne') h1
  -- Define β = (u * A + v * B) * y - v * C * x
  let β : ℍ[ℚ] := (u * (q.1 : ℍ[ℚ]) + v * (q.2.1 : ℚ)) * y - v * (q.2.2 : ℍ[ℚ]) * x
  have hβH : IsHurwitz β :=
    isHurwitz_sub
      (isHurwitz_mul (isHurwitz_add (isHurwitz_mul huH (isHurwitz_natCast _))
        (isHurwitz_mul hvH (isHurwitz_intCast _))) hyH)
      (isHurwitz_mul (isHurwitz_mul hvH (isHurwitz_natCast _)) hxH)
  have hgα : g * α = β * g := by
    calc g * α = (u * (q.1 : ℍ[ℚ]) + v * α) * α := by rw [hlin]
      _ = u * ((q.1 : ℍ[ℚ]) * α) + v * (α ^ 2) := by rw [sq]; noncomm_ring
      _ = u * ((q.1 : ℍ[ℚ]) * α) + v * ((q.2.1 : ℚ) • α - ((q.1 * q.2.2 : ℕ) : ℍ[ℚ])) := by rw [hαsq]
      _ = (u * (q.1 : ℍ[ℚ]) + v * (q.2.1 : ℍ[ℚ])) * α - v * (q.2.2 : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) := by
        rw [← Quaternion.coe_mul_eq_smul]; push_cast
        rw [coe_natCast_comm q.1 (q.2.2 : ℍ[ℚ])]
        noncomm_ring
      _ = (u * (q.1 : ℍ[ℚ]) + v * (q.2.1 : ℍ[ℚ])) * (y * g) - v * (q.2.2 : ℍ[ℚ]) * (x * g) := by
        dsimp [α, v₀]; rw [← hdivα, ← hdivA]
      _ = β * g := by dsimp [β]; push_cast; noncomm_ring
  have hAβ : (q.1 : ℍ[ℚ]) * β = g * α * star g := by
    calc (q.1 : ℍ[ℚ]) * β = β * (q.1 : ℍ[ℚ]) := coe_natCast_comm _ _
      _ = β * (g * star g) := by rw [hg_star]
      _ = (β * g) * star g := by noncomm_ring
      _ = g * α * star g := by rw [← hgα]
  let vq_rat : ℍ[ℚ] := ((q.1 : ℚ)⁻¹) • (g * v₀ * star g)
  have hvq_re : vq_rat.re = 0 := by
    have hv0_star : star v₀ = -v₀ := Quaternion.star_eq_neg.mpr rfl
    have hst : star (g * v₀ * star g) = -(g * v₀ * star g) := by
      simp only [star_mul, star_star, hv0_star]; noncomm_ring
    have hre := Quaternion.star_eq_neg.mp hst
    simp [vq_rat, hre]
  have hgv_eq : g * v₀ * star g = (q.1 : ℚ) • vq_rat := by
    dsimp [vq_rat]
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hApos.ne'), one_smul]
  -- Show vq_rat has integer coordinates
  have hvq_ints : ∃ vx vy vz : ℤ, vq_rat = qmk 0 vx vy vz := by
    rcases hβH with ⟨bx, by_, bz, bw, hbeq⟩
    by_cases hm3 : m % 8 = 3
    · have hα_eq : g * α * star g = (((q.1 : ℚ) * (q.2.1 : ℚ) / 2 : ℚ) : ℍ[ℚ]) +
          (1 / 2 : ℚ) • (g * v₀ * star g) := by
        simp only [α, alphaOf, hm3, if_true]
        rw [mul_add, add_mul]
        congr 1
        · rw [mul_coe_comm g ((q.2.1 : ℚ) / 2), mul_assoc, hg_star]
          (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
        · exact q_smul_conj (1 / 2) g v₀
      have hβ_rel : β = (((q.2.1 : ℚ) / 2 : ℚ) : ℍ[ℚ]) + (1 / 2 : ℚ) • vq_rat := by
        apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
        rw [hAβ, hα_eq, hgv_eq, mul_add]
        congr 1
        · (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
        · rw [q_smul_nat_comm q.1 (1 / 2), smul_smul]
      have h1 := congrArg (fun t : ℍ[ℚ] => t.imI) hβ_rel
      have h2 := congrArg (fun t : ℍ[ℚ] => t.imJ) hβ_rel
      have h3 := congrArg (fun t : ℍ[ℚ] => t.imK) hβ_rel
      rw [hbeq] at h1 h2 h3
      simp only [q_imI_add, q_imJ_add, q_imK_add, q_imI_coe, q_imJ_coe, q_imK_coe, zero_add,
        q_imI_smul, q_imJ_smul, q_imK_smul] at h1 h2 h3
      refine ⟨2 * by_ + bw, 2 * bz + bw, bw, q_ext hvq_re ?_ ?_ ?_⟩ <;>
        push_cast <;> linarith
    · have hα_eq : g * α * star g = ((q.1 : ℚ) * ((q.2.1 / 2 : ℤ) : ℚ) : ℍ[ℚ]) + (g * v₀ * star g) := by
        simp only [α, alphaOf, hm3, if_false]
        rw [mul_add, add_mul]
        congr 1
        · rw [mul_coe_comm g ((q.2.1 / 2 : ℤ) : ℚ), mul_assoc, hg_star]
          (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
      have hβ_rel : β = ((q.2.1 / 2 : ℤ) : ℍ[ℚ]) + vq_rat := by
        apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
        rw [hAβ, hα_eq, hgv_eq, mul_add]
        congr 1
        · refine q_ext ?_ ?_ ?_ ?_ <;> simp
      have h0 := congrArg (fun t : ℍ[ℚ] => t.re) hβ_rel
      have h1 := congrArg (fun t : ℍ[ℚ] => t.imI) hβ_rel
      have h2 := congrArg (fun t : ℍ[ℚ] => t.imJ) hβ_rel
      have h3 := congrArg (fun t : ℍ[ℚ] => t.imK) hβ_rel
      rw [hbeq] at h0 h1 h2 h3
      simp only [q_re_add, q_imI_add, q_imJ_add, q_imK_add, hvq_re, add_zero] at h0 h1 h2 h3
      have hre_int : ((q.2.1 / 2 : ℤ) : ℚ) = bx + (bw : ℚ) / 2 := by
        simpa [Quaternion.re_intCast] using h0.symm
      have hbw_even : 2 ∣ bw := by
        have h2q : 2 * ((q.2.1 / 2 : ℤ) : ℚ) = 2 * bx + bw := by linarith
        have h2z : 2 * (q.2.1 / 2) = 2 * bx + bw := by exact_mod_cast h2q
        exact ⟨q.2.1 / 2 - bx, by omega⟩
      obtain ⟨kw, rfl⟩ := hbw_even
      have hz : ((q.2.1 / 2 : ℤ) : ℍ[ℚ]).imI = 0 ∧ ((q.2.1 / 2 : ℤ) : ℍ[ℚ]).imJ = 0 ∧
          ((q.2.1 / 2 : ℤ) : ℍ[ℚ]).imK = 0 := ⟨rfl, rfl, rfl⟩
      rw [hz.1, zero_add] at h1; rw [hz.2.1, zero_add] at h2; rw [hz.2.2, zero_add] at h3
      push_cast at h1 h2 h3
      refine ⟨by_ + kw, bz + kw, kw, q_ext hvq_re ?_ ?_ ?_⟩ <;> push_cast <;> linarith
  obtain ⟨vx, vy, vz, hvq_eq⟩ := hvq_ints
  rw [hvq_eq] at hgv_eq
  have hv_norm : vx ^ 2 + vy ^ 2 + vz ^ 2 = (m : ℤ) := by
    have hns : (g * v₀ * star g).normSq = (q.1 : ℚ) ^ 2 * (m : ℚ) := by
      rw [map_mul, map_mul, Quaternion.normSq_star, hngA, mul_assoc, mul_comm v₀.normSq, ← mul_assoc]
      have hv0n : v₀.normSq = m := by rw [Quaternion.normSq_def']; simp [v₀]; exact_mod_cast hv₀
      rw [hv0n]; ring
    have hns2 : (g * v₀ * star g).normSq = (q.1 : ℚ) ^ 2 * ((vx : ℚ) ^ 2 + vy ^ 2 + vz ^ 2) := by
      rw [hgv_eq, Quaternion.normSq_smul, Quaternion.normSq_def']; simp
    have hq0 : (q.1 : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hApos.ne')
    exact_mod_cast show ((vx : ℚ) ^ 2 + vy ^ 2 + vz ^ 2) = m by
      exact mul_left_cancel₀ hq0 (hns2.symm.trans hns)
  have hv_gcd : Nat.gcd vx.natAbs (Nat.gcd vy.natAbs vz.natAbs) = 1 := by
    by_contra hgne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgne1
    have hpx : (p : ℤ) ∣ vx := Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))
    have hpy : (p : ℤ) ∣ vy := Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
    have hpz : (p : ℤ) ∣ vz := Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h4v : (4 : ℤ) ∣ vx ^ 2 + vy ^ 2 + vz ^ 2 := by
        obtain ⟨ax, rfl⟩ := hpx; obtain ⟨ay, rfl⟩ := hpy; obtain ⟨az, rfl⟩ := hpz
        ring_nf; omega
      rw [hv_norm] at h4v
      exact h4 (Int.natCast_dvd.mp h4v)
    obtain ⟨ax, hax⟩ := hpx; obtain ⟨ay, hay⟩ := hpy; obtain ⟨az, haz⟩ := hpz
    let wv : ℍ[ℚ] := qmk 0 ax ay az
    have hwvH : IsHurwitz wv := isHurwitz_of_int_coords 0 ax ay az
    have hv_eq_pw : qmk 0 vx vy vz = (p : ℚ) • wv := by
      refine q_ext (by simp [wv]) (by simp [wv, hax]) (by simp [wv, hay]) (by simp [wv, haz])
    by_cases hpA : p ∣ q.1
    · have hdisc := hq.2.2.2.2.1
      rw [hD] at hdisc
      have hp_dvd_m : (p : ℤ) ^ 2 ∣ (m : ℤ) := by
        refine ⟨ax ^ 2 + ay ^ 2 + az ^ 2, ?_⟩
        rw [← hv_norm, hax, hay, haz]; ring
      have hpB : (p : ℤ) ∣ q.2.1 := by
        have hpA' : (p : ℤ) ∣ q.1 := Int.natCast_dvd.mpr hpA
        rcases hpA' with ⟨kA, hkA⟩
        rcases hp_dvd_m with ⟨km, hkm⟩
        have hB2 : (p : ℤ) ∣ q.2.1 ^ 2 := by
          split_ifs at hdisc with hm3
          · exact ⟨4 * kA * q.2.2 - (p : ℤ) * km, by rw [hkA, hkm] at hdisc; linarith⟩
          · have h4m : (↑(4 * m) : ℤ) = 4 * m := by push_cast; ring
            rw [h4m, hkA, hkm] at hdisc
            exact ⟨4 * kA * q.2.2 - 4 * (p : ℤ) * km, by linarith⟩
        have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
        exact hpZ.dvd_of_dvd_pow hB2
      have hnpC : ¬ p ∣ q.2.2 := by
        intro hpC
        have hpgcd := Nat.dvd_gcd hpA (Nat.dvd_gcd (Int.natCast_dvd.mp hpB) hpC)
        rw [hq.2.2.2.2.2] at hpgcd
        exact hp.ne_one (Nat.dvd_one.mp hpgcd)
      -- Show β = p * β' for some Hurwitz β'
      obtain ⟨kb, hkb⟩ := hpB
      have hβ_p : ∃ β' : ℍ[ℚ], IsHurwitz β' ∧ β = (p : ℍ[ℚ]) * β' := by
        by_cases hm3 : m % 8 = 3
        · have hα_eq : g * α * star g = (((q.1 : ℚ) * (q.2.1 : ℚ) / 2 : ℚ) : ℍ[ℚ]) +
              (1 / 2 : ℚ) • (g * v₀ * star g) := by
            simp only [α, alphaOf, hm3, if_true]; rw [mul_add, add_mul]
            congr 1
            · rw [mul_coe_comm g ((q.2.1 : ℚ) / 2), mul_assoc, hg_star]
              (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
            · exact q_smul_conj (1 / 2) g v₀
          have hβ_rel : β = (((q.2.1 : ℚ) / 2 : ℚ) : ℍ[ℚ]) + (1 / 2 : ℚ) • qmk 0 vx vy vz := by
            apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
            rw [hAβ, hα_eq, hgv_eq, mul_add]
            congr 1
            · (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
            · rw [q_smul_nat_comm q.1 (1 / 2), smul_smul]
          obtain ⟨hxo, hyo, hzo⟩ := mod8_3_odd_coords hm3 hv_norm
          have hBodd : q.2.1 % 2 = 1 := by
            rw [if_pos hm3] at hdisc
            rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
            · obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h
              have : 4 * ((q.1 : ℤ) * q.2.2 - t ^ 2) = m := by rw [ht] at hdisc; linarith
              omega
            · exact h
          have hkbo : kb % 2 = 1 := by
            have hpodd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
            rw [hkb, Int.mul_emod, hpodd] at hBodd; omega
          have haxo : ax % 2 = 1 := by
            have hpodd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
            rw [hax, Int.mul_emod, hpodd] at hxo; omega
          have hayo : ay % 2 = 1 := by
            have hpodd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
            rw [hay, Int.mul_emod, hpodd] at hyo; omega
          have hazo : az % 2 = 1 := by
            have hpodd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
            rw [haz, Int.mul_emod, hpodd] at hzo; omega
          obtain ⟨rb, hrb⟩ : ∃ rb : ℤ, kb = 2 * rb + 1 := ⟨(kb - 1)/2, by omega⟩
          obtain ⟨rx, hrx⟩ : ∃ rx : ℤ, ax = 2 * rx + 1 := ⟨(ax - 1)/2, by omega⟩
          obtain ⟨ry, hry⟩ : ∃ ry : ℤ, ay = 2 * ry + 1 := ⟨(ay - 1)/2, by omega⟩
          obtain ⟨rz, hrz⟩ : ∃ rz : ℤ, az = 2 * rz + 1 := ⟨(az - 1)/2, by omega⟩
          refine ⟨qmk ((kb : ℚ)/2) ((ax : ℚ)/2) ((ay : ℚ)/2) ((az : ℚ)/2),
            ⟨rb - rz, rx - rz, ry - rz, 2 * rz + 1, q_ext (by push_cast [hrb]; ring) (by push_cast [hrx]; ring)
              (by push_cast [hry]; ring) (by push_cast [hrz]; ring)⟩, ?_⟩
          rw [hβ_rel, hv_eq_pw]
          refine q_ext ?_ ?_ ?_ ?_ <;> simp [wv, hkb] <;> ring
        · have hα_eq : g * α * star g = ((q.1 : ℚ) * ((q.2.1 / 2 : ℤ) : ℚ) : ℍ[ℚ]) + (g * v₀ * star g) := by
            simp only [α, alphaOf, hm3, if_false]; rw [mul_add, add_mul]
            congr 1
            · rw [mul_coe_comm g ((q.2.1 / 2 : ℤ) : ℚ), mul_assoc, hg_star]
              (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
          have hβ_rel : β = ((q.2.1 / 2 : ℤ) : ℍ[ℚ]) + qmk 0 vx vy vz := by
            apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
            rw [hAβ, hα_eq, hgv_eq, mul_add]
            congr 1
            · refine q_ext ?_ ?_ ?_ ?_ <;> simp
          have hBeven : (2 : ℤ) ∣ q.2.1 := by
            rw [if_neg hm3] at hdisc
            rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
            · exact Int.dvd_of_emod_eq_zero h
            · obtain ⟨t, ht⟩ := show ∃ t : ℤ, q.2.1 = 2 * t + 1 from ⟨(q.2.1 - 1)/2, by omega⟩
              rw [ht] at hdisc; push_cast at hdisc
              have : 4 * ((q.1 : ℤ) * q.2.2 - t * (t + 1) - m) = 1 := by linarith
              omega
          have hpkbeven : (2 : ℤ) ∣ kb := by
            have hpodd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
            have h2k : (p : ℤ) * kb % 2 = 0 := by rw [← hkb]; exact Int.emod_eq_zero_of_dvd hBeven
            rw [Int.mul_emod, hpodd] at h2k
            exact Int.dvd_of_emod_eq_zero (by omega)
          obtain ⟨rb, hrb⟩ := hpkbeven
          have hBdiv : (q.2.1 / 2 : ℤ) = (p : ℤ) * rb := by
            have : q.2.1 = 2 * ((p : ℤ) * rb) := by rw [hkb, hrb]; ring
            omega
          refine ⟨qmk rb ax ay az, isHurwitz_of_int_coords rb ax ay az, ?_⟩
          rw [hβ_rel, hv_eq_pw, hBdiv]
          refine q_ext ?_ ?_ ?_ ?_ <;> simp [wv]
      obtain ⟨β', hβ'H, hβ'eq⟩ := hβ_p
      have hgy : g * y = (p : ℍ[ℚ]) * β' := by
        apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
        calc (q.1 : ℍ[ℚ]) * (g * y) = g * (y * (q.1 : ℍ[ℚ])) := by rw [coe_natCast_comm]; noncomm_ring
          _ = g * (y * (g * star g)) := by rw [hg_star]
          _ = g * α * star g := by dsimp [α, v₀]; rw [hdivα]; noncomm_ring
          _ = (q.1 : ℍ[ℚ]) * β := hAβ.symm
          _ = (q.1 : ℍ[ℚ]) * ((p : ℍ[ℚ]) * β') := by rw [hβ'eq]
      have hCg : (q.2.2 : ℍ[ℚ]) * g = (p : ℍ[ℚ]) * (β' * star y) := by
        have hystar : y * star y = (q.2.2 : ℍ[ℚ]) := by rw [Quaternion.self_mul_star, hy_norm]; norm_cast
        calc (q.2.2 : ℍ[ℚ]) * g = g * (y * star y) := by rw [hystar, coe_natCast_comm]
          _ = (g * y) * star y := by noncomm_ring
          _ = (p : ℍ[ℚ]) * (β' * star y) := by rw [hgy]; noncomm_ring
      have hcopCp : Nat.Coprime q.2.2 p := hp.coprime_iff_not_dvd.mpr hnpC |>.symm
      let ca := Nat.gcdA q.2.2 p
      let cb := Nat.gcdB q.2.2 p
      have hbez : (1 : ℤ) = q.2.2 * ca + p * cb := by
        have := Nat.gcd_eq_gcd_ab q.2.2 p
        rw [hcopCp.gcd_eq_one] at this; exact this
      let g' : ℍ[ℚ] := (ca : ℍ[ℚ]) * (β' * star y) + (cb : ℍ[ℚ]) * g
      have hg'H : IsHurwitz g' := isHurwitz_add
        (isHurwitz_mul (isHurwitz_intCast _) (isHurwitz_mul hβ'H (isHurwitz_star hyH)))
        (isHurwitz_mul (isHurwitz_intCast _) hgH)
      have hgp : g = (p : ℍ[ℚ]) * g' := by
        dsimp [g']
        calc g = ((1 : ℤ) : ℍ[ℚ]) * g := by simp
          _ = (((q.2.2 : ℤ) * ca + (p : ℤ) * cb : ℤ) : ℍ[ℚ]) * g := by rw [← hbez]
          _ = (ca : ℍ[ℚ]) * ((q.2.2 : ℍ[ℚ]) * g) + (p : ℍ[ℚ]) * ((cb : ℍ[ℚ]) * g) := by
            have h1 : (((q.2.2 : ℤ) * ca + (p : ℤ) * cb : ℤ) : ℍ[ℚ]) =
                (ca : ℍ[ℚ]) * (q.2.2 : ℍ[ℚ]) + (p : ℍ[ℚ]) * (cb : ℍ[ℚ]) := by
              push_cast; rw [coe_intCast_comm ca (q.2.2 : ℍ[ℚ])]
            rw [h1, add_mul]; noncomm_ring
          _ = (ca : ℍ[ℚ]) * ((p : ℍ[ℚ]) * (β' * star y)) + (p : ℍ[ℚ]) * ((cb : ℍ[ℚ]) * g) := by
            rw [hCg]
          _ = (p : ℍ[ℚ]) * ((ca : ℍ[ℚ]) * (β' * star y) + (cb : ℍ[ℚ]) * g) := by
            rw [← mul_assoc (ca : ℍ[ℚ]) (p : ℍ[ℚ]), mul_natCast_comm (ca : ℍ[ℚ]) p]; noncomm_ring
      have hα_fac : α = (p : ℍ[ℚ]) * (y * g') := by
        dsimp [α, v₀]; rw [hdivα, hgp, ← mul_assoc y (p : ℍ[ℚ]), mul_natCast_comm y p, mul_assoc]
      exact alpha_ne_prime_mul h4 h7 hD hv₀ hgcd hq hp (isHurwitz_mul hyH hg'H) hα_fac
    · have hAv0 : (q.1 : ℍ[ℚ]) * v₀ = (p : ℍ[ℚ]) * (star g * wv * g) := by
        have hleft : (q.1 : ℍ[ℚ]) * (v₀ * (q.1 : ℍ[ℚ])) =
            (q.1 : ℍ[ℚ]) * ((p : ℍ[ℚ]) * (star g * wv * g)) := by
          calc (q.1 : ℍ[ℚ]) * (v₀ * (q.1 : ℍ[ℚ]))
              = (star g * g) * (v₀ * (star g * g)) := by rw [hstar_g]
            _ = star g * (g * v₀ * star g) * g := by simp only [mul_assoc]
            _ = star g * ((q.1 : ℚ) • ((p : ℚ) • wv)) * g := by rw [hgv_eq, hv_eq_pw]
            _ = (q.1 : ℍ[ℚ]) * ((p : ℍ[ℚ]) * (star g * wv * g)) := by
              rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul]
              push_cast
              rw [← mul_assoc (star g) (q.1 : ℍ[ℚ]), mul_natCast_comm (star g) q.1,
                mul_assoc (q.1 : ℍ[ℚ]) (star g),
                ← mul_assoc (star g) (p : ℍ[ℚ]), mul_natCast_comm (star g) p]
              noncomm_ring
        have h1 := mul_left_cancel₀ (natCast_q_ne_zero hApos.ne') hleft
        rw [coe_natCast_comm q.1 v₀]; exact h1
      have hwProdH : IsHurwitz (star g * wv * g) :=
        isHurwitz_mul (isHurwitz_mul (isHurwitz_star hgH) hwvH) hgH
      rcases hwProdH with ⟨px, py, pz, pw, hpeq⟩
      have h1 := congrArg (fun t : ℍ[ℚ] => 2 * t.imI) hAv0
      have h2 := congrArg (fun t : ℍ[ℚ] => 2 * t.imJ) hAv0
      have h3 := congrArg (fun t : ℍ[ℚ] => 2 * t.imK) hAv0
      rw [hpeq] at h1 h2 h3
      simp only [q_imI_mul, q_imJ_mul, q_imK_mul, Quaternion.re_natCast, Quaternion.imI_natCast,
        Quaternion.imJ_natCast, Quaternion.imK_natCast, mul_zero, add_zero, v₀] at h1 h2 h3
      have hx2_dvd : (p : ℤ) ∣ 2 * (q.1 : ℤ) * x₀ := ⟨2 * py + pw, by exact_mod_cast show 2 * (q.1 : ℚ) * x₀ = p * (2 * py + pw) by linarith⟩
      have hy2_dvd : (p : ℤ) ∣ 2 * (q.1 : ℤ) * y₀ := ⟨2 * pz + pw, by exact_mod_cast show 2 * (q.1 : ℚ) * y₀ = p * (2 * pz + pw) by linarith⟩
      have hz2_dvd : (p : ℤ) ∣ 2 * (q.1 : ℤ) * z₀ := ⟨pw, by exact_mod_cast show 2 * (q.1 : ℚ) * z₀ = p * pw by linarith⟩
      have hcop2A : Nat.Coprime p (2 * q.1) :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).mul_right (hp.coprime_iff_not_dvd.mpr hpA)
      have hx_dvd : p ∣ x₀.natAbs := hcop2A.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul, mul_assoc] using Int.natCast_dvd.mp hx2_dvd)
      have hy_dvd : p ∣ y₀.natAbs := hcop2A.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul, mul_assoc] using Int.natCast_dvd.mp hy2_dvd)
      have hz_dvd : p ∣ z₀.natAbs := hcop2A.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul, mul_assoc] using Int.natCast_dvd.mp hz2_dvd)
      have hpg := Nat.dvd_gcd hx_dvd (Nat.dvd_gcd hy_dvd hz_dvd)
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
  exact ⟨⟨g, u, v, y, hgH, huH, hvH, hyH, hlin, hstar_g, hdivα, hngA, hy_norm,
    vx, vy, vz, hgv_eq, hv_norm, hv_gcd⟩, trivial⟩

/-! ### Injectivity from Hurwitz orbits back to `reducedFormsSet D` -/

private lemma centralizer_v0 {m : ℕ} (hm0 : 0 < m) {x₀ y₀ z₀ : ℤ}
    (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    {γ : ℍ[ℚ]} (hcomm : γ * qmk 0 x₀ y₀ z₀ = qmk 0 x₀ y₀ z₀ * γ) :
    ∃ r s : ℚ, γ = (r : ℍ[ℚ]) + s • qmk 0 x₀ y₀ z₀ := by
  have h1 := congrArg (fun q : ℍ[ℚ] => q.imI) hcomm
  have h2 := congrArg (fun q : ℍ[ℚ] => q.imJ) hcomm
  have h3 := congrArg (fun q : ℍ[ℚ] => q.imK) hcomm
  simp only [q_imI_mul, q_imJ_mul, q_imK_mul] at h1 h2 h3
  have e1 : γ.imJ * z₀ = γ.imK * y₀ := by linarith
  have e2 : γ.imK * x₀ = γ.imI * z₀ := by linarith
  have e3 : γ.imI * y₀ = γ.imJ * x₀ := by linarith
  have hne : x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ z₀ ≠ 0 := by
    by_contra! h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp at hv₀; omega
  rcases hne with hx | hy | hz
  · have hxQ : (x₀ : ℚ) ≠ 0 := by exact_mod_cast hx
    refine ⟨γ.re, γ.imI / x₀, q_ext (by simp) (by simp; field_simp)
      (by simp; field_simp; linarith) (by simp; field_simp; linarith)⟩
  · have hyQ : (y₀ : ℚ) ≠ 0 := by exact_mod_cast hy
    refine ⟨γ.re, γ.imJ / y₀, q_ext (by simp) (by simp; field_simp; linarith)
      (by simp; field_simp) (by simp; field_simp; linarith)⟩
  · have hzQ : (z₀ : ℚ) ≠ 0 := by exact_mod_cast hz
    refine ⟨γ.re, γ.imK / z₀, q_ext (by simp) (by simp; field_simp; linarith)
      (by simp; field_simp; linarith) (by simp; field_simp)⟩

private lemma hurwitz_inter_field {m : ℕ} (h4 : ¬ 4 ∣ m)
    {x₀ y₀ z₀ : ℤ} (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hgcd : Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) = 1)
    {z : ℍ[ℚ]} (hzH : IsHurwitz z) {r s : ℚ}
    (hz_eq : z = (r : ℍ[ℚ]) + s • qmk 0 x₀ y₀ z₀) :
    ∃ a b : ℤ,
      z = if m % 8 = 3 then (a : ℍ[ℚ]) + (b : ℍ[ℚ]) * (((1 : ℍ[ℚ]) + qmk 0 x₀ y₀ z₀) * (1 / 2 : ℚ))
          else (a : ℍ[ℚ]) + (b : ℍ[ℚ]) * qmk 0 x₀ y₀ z₀ := by
  rcases hzH with ⟨hx, hy, hz, hw, hzw⟩
  have hi1 : (2 * s) * x₀ = 2 * hy + hw := by
    have := congrArg (fun t : ℍ[ℚ] => 2 * t.imI) (hz_eq.symm.trans hzw)
    simp at this; linarith
  have hi2 : (2 * s) * y₀ = 2 * hz + hw := by
    have := congrArg (fun t : ℍ[ℚ] => 2 * t.imJ) (hz_eq.symm.trans hzw)
    simp at this; linarith
  have hi3 : (2 * s) * z₀ = hw := by
    have := congrArg (fun t : ℍ[ℚ] => 2 * t.imK) (hz_eq.symm.trans hzw)
    simp at this; linarith
  have hr0 : 2 * r = 2 * hx + hw := by
    have := congrArg (fun t : ℍ[ℚ] => 2 * t.re) (hz_eq.symm.trans hzw)
    simp at this; linarith
  let t := 2 * s
  have hi1' : t * x₀ = 2 * hy + hw := hi1
  have hi2' : t * y₀ = 2 * hz + hw := hi2
  have hi3' : t * z₀ = hw := hi3
  have hden : t.den = 1 := by
    have hq_x : (t.den : ℤ) ∣ t.num * x₀ := by
      have : ((t.num * x₀ : ℤ) : ℚ) = (t.den : ℚ) * (2 * hy + hw) := by
        rw [← hi1']; push_cast; rw [← mul_assoc, mul_comm (t.den : ℚ) t, Rat.mul_den_eq_num]
      exact ⟨2 * hy + hw, by exact_mod_cast this⟩
    have hq_y : (t.den : ℤ) ∣ t.num * y₀ := by
      have : ((t.num * y₀ : ℤ) : ℚ) = (t.den : ℚ) * (2 * hz + hw) := by
        rw [← hi2']; push_cast; rw [← mul_assoc, mul_comm (t.den : ℚ) t, Rat.mul_den_eq_num]
      exact ⟨2 * hz + hw, by exact_mod_cast this⟩
    have hq_z : (t.den : ℤ) ∣ t.num * z₀ := by
      have : ((t.num * z₀ : ℤ) : ℚ) = (t.den : ℚ) * hw := by
        rw [← hi3']; push_cast; rw [← mul_assoc, mul_comm (t.den : ℚ) t, Rat.mul_den_eq_num]
      exact ⟨hw, by exact_mod_cast this⟩
    have hcop : Nat.Coprime t.den t.num.natAbs := t.reduced.symm
    have hdx : t.den ∣ x₀.natAbs := hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hq_x)
    have hdy : t.den ∣ y₀.natAbs := hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hq_y)
    have hdz : t.den ∣ z₀.natAbs := hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hq_z)
    have hdg := Nat.dvd_gcd hdx (Nat.dvd_gcd hdy hdz)
    rw [hgcd] at hdg
    exact Nat.dvd_one.mp hdg
  have hts_int : ∃ k : ℤ, 2 * s = k := ⟨t.num, by
    change t = t.num; rw [← Rat.num_div_den t, hden]; simp⟩
  obtain ⟨b, hb⟩ := hts_int
  have h2r_int : ∃ a : ℤ, 2 * r = a := ⟨2 * hx + hw, by push_cast; linarith⟩
  obtain ⟨a2, ha2⟩ := h2r_int
  have hs_eq : s = (b : ℚ) / 2 := by linarith
  have hr_eq : r = (a2 : ℚ) / 2 := by linarith
  by_cases hm3 : m % 8 = 3
  · simp only [hm3, if_true]
    have hpar : a2 % 2 = b % 2 := by
      have heq : (b : ℤ) * z₀ = hw := by exact_mod_cast show ((b : ℚ) * z₀) = hw by rw [← hb]; exact hi3
      have hre : a2 = 2 * hx + hw := by exact_mod_cast show (a2 : ℚ) = 2 * hx + hw by linarith
      obtain ⟨_, _, hzo⟩ := mod8_3_odd_coords hm3 hv₀
      have : b % 2 = hw % 2 := by rw [← heq, Int.mul_emod, hzo]; omega
      omega
    refine ⟨(a2 - b) / 2, b, ?_⟩
    have ha_eq : (a2 : ℤ) = 2 * ((a2 - b) / 2) + b := by omega
    rw [hz_eq, hs_eq, hr_eq]
    have ha_q : ((a2 - b) / 2 : ℤ) * 2 + b = a2 := by omega
    refine q_ext ?_ ?_ ?_ ?_
    · simp; have ha_q' : (((a2 - b) / 2 : ℤ) : ℚ) * 2 + b = a2 := by exact_mod_cast ha_q
      linarith
    · simp; ring
    · simp; ring
    · simp; ring
  · simp only [hm3, if_false]
    have hbeven : 2 ∣ b := by
      by_contra hodd
      have hbo : b % 2 = 1 := by omega
      have hx2 : (b : ℤ) * x₀ = 2 * hy + hw := by exact_mod_cast show (b : ℚ) * x₀ = 2 * hy + hw by rw [← hb]; exact hi1
      have hy2 : (b : ℤ) * y₀ = 2 * hz + hw := by exact_mod_cast show (b : ℚ) * y₀ = 2 * hz + hw by rw [← hb]; exact hi2
      have hz2 : (b : ℤ) * z₀ = hw := by exact_mod_cast show (b : ℚ) * z₀ = hw by rw [← hb]; exact hi3
      rcases Int.emod_two_eq_zero_or_one hw with hww | hww
      · have : (4 : ℤ) ∣ x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 := by
          have h2x : 2 ∣ x₀ := by
            have h1 : b * x₀ % 2 = 0 := by rw [hx2]; omega
            rw [Int.mul_emod, hbo] at h1; exact Int.dvd_of_emod_eq_zero (by omega)
          have h2y : 2 ∣ y₀ := by
            have h1 : b * y₀ % 2 = 0 := by rw [hy2]; omega
            rw [Int.mul_emod, hbo] at h1; exact Int.dvd_of_emod_eq_zero (by omega)
          have h2z : 2 ∣ z₀ := by
            have h1 : b * z₀ % 2 = 0 := by rw [hz2]; omega
            rw [Int.mul_emod, hbo] at h1; exact Int.dvd_of_emod_eq_zero (by omega)
          obtain ⟨u, rfl⟩ := h2x; obtain ⟨v, rfl⟩ := h2y; obtain ⟨w, rfl⟩ := h2z
          ring_nf; omega
        rw [hv₀] at this
        exact h4 (Int.natCast_dvd.mp this)
      · have hxo : x₀ % 2 = 1 := by
          have h1 : b * x₀ % 2 = 1 := by rw [hx2]; omega
          rw [Int.mul_emod, hbo] at h1; omega
        have hyo : y₀ % 2 = 1 := by
          have h1 : b * y₀ % 2 = 1 := by rw [hy2]; omega
          rw [Int.mul_emod, hbo] at h1; omega
        have hzo : z₀ % 2 = 1 := by
          have h1 : b * z₀ % 2 = 1 := by rw [hz2]; omega
          rw [Int.mul_emod, hbo] at h1; omega
        have sq8 : ∀ t : ℤ, t % 2 = 1 → t ^ 2 % 8 = 1 := by
          intro t ht; obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨(t - 1)/2, by omega⟩
          obtain ⟨s, hs⟩ := Int.even_mul_succ_self k
          have : (2 * k + 1) ^ 2 = 8 * s + 1 := by linarith
          omega
        have := sq8 x₀ hxo; have := sq8 y₀ hyo; have := sq8 z₀ hzo
        omega
    obtain ⟨b2, rfl⟩ := hbeven
    have haeven : 2 ∣ a2 := by
      have hz2 : 2 * (b2 * z₀) = hw := by
        have hq2 : ((2 * b2 : ℤ) : ℚ) * z₀ = hw := by rw [← hb]; exact hi3
        have hz2' : (2 * b2 : ℤ) * z₀ = hw := by exact_mod_cast hq2
        linarith
      have hae : a2 = 2 * hx + hw := by exact_mod_cast show (a2 : ℚ) = 2 * hx + hw by linarith
      exact ⟨hx + b2 * z₀, by omega⟩
    obtain ⟨a, rfl⟩ := haeven
    refine ⟨a, b2, ?_⟩
    rw [hz_eq, hs_eq, hr_eq]
    refine q_ext ?_ ?_ ?_ ?_
    · rw [q_re_add, q_re_add, q_re_mul]
      change ((2 * a : ℤ) : ℚ) / 2 + ((2 * b2 : ℤ) : ℚ) / 2 * 0 =
        (a : ℚ) + ((b2 : ℚ) * 0 - 0 * x₀ - 0 * y₀ - 0 * z₀)
      push_cast; ring
    · rw [q_imI_add, q_imI_add, q_imI_mul]
      change 0 + ((2 * b2 : ℤ) : ℚ) / 2 * x₀ = 0 + ((b2 : ℚ) * x₀ + 0 * 0 + 0 * z₀ - 0 * y₀)
      push_cast; ring
    · rw [q_imJ_add, q_imJ_add, q_imJ_mul]
      change 0 + ((2 * b2 : ℤ) : ℚ) / 2 * y₀ = 0 + ((b2 : ℚ) * y₀ - 0 * z₀ + 0 * 0 + 0 * x₀)
      push_cast; ring
    · rw [q_imK_add, q_imK_add, q_imK_mul]
      change 0 + ((2 * b2 : ℤ) : ℚ) / 2 * z₀ = 0 + ((b2 : ℚ) * z₀ + 0 * y₀ - 0 * x₀ + 0 * 0)
      push_cast; ring

private lemma qform_min_ge (A B C : ℤ) (hA : 0 < A) (hAC : A ≤ C) (hB : B.natAbs ≤ A)
    (x y : ℤ) (hnz : x ≠ 0 ∨ y ≠ 0) :
    A ≤ A * x ^ 2 + B * x * y + C * y ^ 2 ∧
    (x ≠ 0 → y ≠ 0 → C ≤ A * x ^ 2 + B * x * y + C * y ^ 2) ∧
    (x ≠ 0 → y ≠ 0 → A < C → A < A * x ^ 2 + B * x * y + C * y ^ 2) := by
  have hBx : -A ≤ B ∧ B ≤ A := abs_le.mp (by exact_mod_cast hB)
  have hxy : B * x * y ≥ - (A * x.natAbs * y.natAbs) := by
    have : |B * x * y| ≤ A * |x| * |y| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_le.mpr hBx) (abs_nonneg _)) le_rfl (abs_nonneg _) (by positivity)
    have := neg_le_of_abs_le this
    simpa [Int.natCast_natAbs] using this
  have hx2 : x ^ 2 = (x.natAbs : ℤ) ^ 2 := (Int.natAbs_sq x).symm
  have hy2 : y ^ 2 = (y.natAbs : ℤ) ^ 2 := (Int.natAbs_sq y).symm
  have hlb : A * (x.natAbs : ℤ) ^ 2 - A * x.natAbs * y.natAbs + C * (y.natAbs : ℤ) ^ 2 ≤
      A * x ^ 2 + B * x * y + C * y ^ 2 := by rw [hx2, hy2]; linarith
  have both_nz_ge_C : x ≠ 0 → y ≠ 0 →
      C ≤ A * (x.natAbs : ℤ) ^ 2 - A * x.natAbs * y.natAbs + C * (y.natAbs : ℤ) ^ 2 := by
    intro hx0 hy0
    have hy1_nat : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy0
    have hny1 : 1 ≤ (y.natAbs : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ y.natAbs := by exact_mod_cast hy1_nat
      nlinarith
    have hx1_nat : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx0
    have hxy_pos : 1 ≤ (x.natAbs : ℤ) * (y.natAbs : ℤ) := by
      have hx1 : (1 : ℤ) ≤ x.natAbs := by exact_mod_cast hx1_nat
      have hy1 : (1 : ℤ) ≤ y.natAbs := by exact_mod_cast hy1_nat
      nlinarith
    have hsum1 : 1 ≤ (x.natAbs : ℤ) ^ 2 - x.natAbs * y.natAbs + (y.natAbs : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((x.natAbs : ℤ) - y.natAbs)]
    have h1 : 0 ≤ A * ((x.natAbs : ℤ) ^ 2 - x.natAbs * y.natAbs + (y.natAbs : ℤ) ^ 2 - 1) :=
      mul_nonneg hA.le (by linarith)
    have h2 : 0 ≤ (C - A) * ((y.natAbs : ℤ) ^ 2 - 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := hnz.resolve_left (not_not.mpr hx0)
      have hy1 : 1 ≤ y ^ 2 := by have := sq_pos_of_ne_zero hy0; omega
      rw [hx0]; nlinarith
    · by_cases hy0 : y = 0
      · have hx1 : 1 ≤ x ^ 2 := by have := sq_pos_of_ne_zero hx0; omega
        rw [hy0]; nlinarith
      · have := both_nz_ge_C hx0 hy0
        linarith
  · intro hx0 hy0
    have := both_nz_ge_C hx0 hy0
    linarith
  · intro hx0 hy0 hlt
    have := both_nz_ge_C hx0 hy0
    linarith

private lemma sl2_reduced_unique {D : ℕ}
    {q₁ q₂ : ℕ × ℤ × ℕ} (hq₁ : q₁ ∈ reducedFormsSet D) (hq₂ : q₂ ∈ reducedFormsSet D)
    (p q r s : ℤ) (hdet : p * s - q * r = 1)
    (hform : ∀ u v : ℤ,
      (q₂.1 : ℤ) * u ^ 2 + q₂.2.1 * u * v + (q₂.2.2 : ℤ) * v ^ 2 =
      (q₁.1 : ℤ) * (p * u + r * v) ^ 2 + q₁.2.1 * (p * u + r * v) * (q * u + s * v) +
        (q₁.2.2 : ℤ) * (q * u + s * v) ^ 2) :
    q₁ = q₂ := by
  let A₁ : ℤ := q₁.1; let B₁ : ℤ := q₁.2.1; let C₁ : ℤ := q₁.2.2
  let A₂ : ℤ := q₂.1; let B₂ : ℤ := q₂.2.1; let C₂ : ℤ := q₂.2.2
  have h1_pos : 0 < A₁ := by dsimp [A₁]; exact_mod_cast hq₁.1
  have h1_AC : A₁ ≤ C₁ := by dsimp [A₁, C₁]; exact_mod_cast hq₁.2.1
  have h1_B : B₁.natAbs ≤ A₁ := by dsimp [A₁, B₁]; exact_mod_cast hq₁.2.2.1
  have h1_bd : (B₁.natAbs = q₁.1 ∨ q₁.1 = q₁.2.2) → 0 ≤ B₁ := hq₁.2.2.2.1
  have h2_pos : 0 < A₂ := by dsimp [A₂]; exact_mod_cast hq₂.1
  have h2_AC : A₂ ≤ C₂ := by dsimp [A₂, C₂]; exact_mod_cast hq₂.2.1
  have h2_B : B₂.natAbs ≤ A₂ := by dsimp [A₂, B₂]; exact_mod_cast hq₂.2.2.1
  have h2_bd : (B₂.natAbs = q₂.1 ∨ q₂.1 = q₂.2.2) → 0 ≤ B₂ := hq₂.2.2.2.1
  have hmin_ge := qform_min_ge
  -- Compute A₂ = f₁(p, q) ≥ A₁ and symmetrically A₁ = f₂(s, -q) ≥ A₂
  have hf_pq : A₂ = A₁ * p ^ 2 + B₁ * p * q + C₁ * q ^ 2 := by simpa using hform 1 0
  have h1_le_2 : A₁ ≤ A₂ := by
    have hnz : p ≠ 0 ∨ q ≠ 0 := by by_contra! h; rcases h with ⟨hp0, hq0⟩; rw [hp0, hq0] at hdet; simp at hdet
    rw [hf_pq]; exact (hmin_ge A₁ B₁ C₁ h1_pos h1_AC h1_B p q hnz).1
  have hf_sq : A₁ = A₂ * s ^ 2 + B₂ * s * (-q) + C₂ * (-q) ^ 2 := by
    have hinv := hform s (-q)
    have hp1 : p * s + r * (-q) = 1 := by linarith
    have hq0 : q * s + s * (-q) = 0 := by ring
    rw [hp1, hq0] at hinv
    linarith
  have h2_le_1 : A₂ ≤ A₁ := by
    have hnz : s ≠ 0 ∨ -q ≠ 0 := by
      by_contra! h; rcases h with ⟨hs0, hq0⟩; have hq0' : q = 0 := by omega
      rw [hs0, hq0'] at hdet; simp at hdet
    rw [hf_sq]; exact (hmin_ge A₂ B₂ C₂ h2_pos h2_AC h2_B s (-q) hnz).1
  have hAeq : A₁ = A₂ := le_antisymm h1_le_2 h2_le_1
  have hq1_eq : q₁.1 = q₂.1 := by dsimp [A₁, A₂] at hAeq; exact_mod_cast hAeq
  have hB_sq : B₁ ^ 2 = B₂ ^ 2 + 4 * A₁ * (C₁ - C₂) := by
    have hd1 : 4 * A₁ * C₁ - B₁ ^ 2 = (D : ℤ) := hq₁.2.2.2.2.1
    have hd2 : 4 * A₂ * C₂ - B₂ ^ 2 = (D : ℤ) := hq₂.2.2.2.2.1
    rw [← hAeq] at hd2
    linarith
  have h_eq_A : ∀ (A B C : ℤ) (hA : 0 < A) (hAC : A < C) (hB : B.natAbs ≤ A) (x y : ℤ),
      (x ≠ 0 ∨ y ≠ 0) → A * x ^ 2 + B * x * y + C * y ^ 2 = A → y = 0 := by
    intro A B C hA hAC hB x y hnz heq
    by_contra hy0
    by_cases hx0 : x = 0
    · rw [hx0] at heq; simp at heq
      have hy1 : 1 ≤ y ^ 2 := by have := sq_pos_of_ne_zero hy0; omega
      nlinarith
    · have hlt := (hmin_ge A B C hA hAC.le hB x y hnz).2.2 hx0 hy0 hAC
      omega
  by_cases h1lt : A₁ < C₁
  · by_cases h2lt : A₂ < C₂
    · have hq0 : q = 0 := h_eq_A A₁ B₁ C₁ h1_pos h1lt h1_B p q
        (by by_contra! h; rcases h with ⟨hp0, hq0⟩; rw [hp0, hq0] at hdet; simp at hdet)
        (by rw [← hf_pq, hAeq])
      rw [hq0, zero_mul, sub_zero] at hdet
      have hps : p * s = 1 := hdet
      have hB_rel : B₂ = B₁ + 2 * A₁ * (p * r) := by
        have h11 := hform 1 1
        have h1m1 := hform 1 (-1)
        rw [hq0] at h11 h1m1
        dsimp [A₁, B₁, C₁, A₂, B₂, C₂] at h11 h1m1 hAeq ⊢
        have hsub : (2 : ℤ) * B₂ = (2 : ℤ) * (A₁ * (2 * p * r) + B₁ * (p * s)) := by
          linear_combination h11 - h1m1
        rw [hps, mul_one] at hsub
        linarith
      have hB1 := abs_le.mp (by exact_mod_cast h1_B : |B₁| ≤ A₁)
      have hB2 := abs_le.mp (by exact_mod_cast h2_B : |B₂| ≤ A₂)
      rw [← hAeq] at hB2
      have hpr_bd : -1 ≤ p * r ∧ p * r ≤ 1 := by
        constructor <;> nlinarith
      have hpr0 : p * r = 0 := by
        by_contra hpr_ne
        rcases (by omega : p * r = 1 ∨ p * r = -1) with hpr1 | hprm1
        · rw [hpr1] at hB_rel
          have hB1_eq : B₁ = -A₁ := by linarith
          have hB1pos : 0 ≤ B₁ := h1_bd (Or.inl (by
            have h1 : B₁.natAbs = A₁.natAbs := by rw [hB1_eq, Int.natAbs_neg]
            have h2 : (A₁.natAbs : ℤ) = (q₁.1 : ℤ) := Int.natAbs_of_nonneg h1_pos.le
            exact h1.trans (by exact_mod_cast h2)))
          omega
        · rw [hprm1] at hB_rel
          have hB2_eq : B₂ = -A₁ := by linarith
          have hB2pos : 0 ≤ B₂ := h2_bd (Or.inl (by
            have h1 : B₂.natAbs = A₁.natAbs := by rw [hB2_eq, Int.natAbs_neg]
            have h2 : (A₁.natAbs : ℤ) = (q₂.1 : ℤ) := by
              rw [hAeq]; exact Int.natAbs_of_nonneg h2_pos.le
            exact h1.trans (by exact_mod_cast h2)))
          omega
      have hBeq : B₁ = B₂ := by rw [hB_rel, hpr0]; ring
      have hCeq : C₁ = C₂ := by rw [hBeq] at hB_sq; nlinarith
      rcases q₁ with ⟨a1, b1, c1⟩; rcases q₂ with ⟨a2, b2, c2⟩
      simp only [Prod.mk.injEq]
      exact ⟨hq1_eq, hBeq, by dsimp [C₁, C₂] at hCeq; exact_mod_cast hCeq⟩
    · have h2eq : A₂ = C₂ := le_antisymm h2_AC (le_of_not_gt h2lt)
      have hf_rs : A₁ = A₁ * r ^ 2 + B₁ * r * s + C₁ * s ^ 2 := by
        have := hform 0 1
        dsimp [A₂, C₂] at h2eq
        rw [← h2eq] at this
        dsimp [A₁, B₁, C₁, A₂] at hAeq ⊢
        rw [← hAeq] at this; linarith
      have hq0 : q = 0 := h_eq_A A₁ B₁ C₁ h1_pos h1lt h1_B p q
        (by by_contra! h; rcases h with ⟨hp0, hq0⟩; rw [hp0, hq0] at hdet; simp at hdet)
        (by rw [← hf_pq, hAeq])
      have hs0 : s = 0 := h_eq_A A₁ B₁ C₁ h1_pos h1lt h1_B r s
        (by by_contra! h; rcases h with ⟨hr0, hs0⟩; rw [hr0, hs0] at hdet; simp at hdet) hf_rs.symm
      rw [hq0, hs0] at hdet; simp at hdet
  · have h1eq : A₁ = C₁ := le_antisymm h1_AC (le_of_not_gt h1lt)
    by_cases h2lt : A₂ < C₂
    · have hf_rp : A₂ = A₂ * (-r) ^ 2 + B₂ * (-r) * p + C₂ * p ^ 2 := by
        have hinv := hform (-r) p
        have hp0 : p * (-r) + r * p = 0 := by ring
        have hq1 : q * (-r) + s * p = 1 := by linarith
        rw [hp0, hq1] at hinv
        dsimp [A₁, C₁] at h1eq
        rw [← h1eq] at hinv
        dsimp [A₁, B₂, C₂, A₂] at hAeq ⊢
        rw [hAeq] at hinv; linarith
      have hq0_neg : -q = 0 := h_eq_A A₂ B₂ C₂ h2_pos h2lt h2_B s (-q)
        (by by_contra! h; rcases h with ⟨hs0, hq0⟩; rw [hs0, show q = 0 by omega] at hdet; simp at hdet)
        (by rw [← hf_sq, ← hAeq])
      have hq0 : q = 0 := by omega
      have hp0 : p = 0 := h_eq_A A₂ B₂ C₂ h2_pos h2lt h2_B (-r) p
        (by by_contra! h; rcases h with ⟨hr0, hp0⟩; rw [hp0, show r = 0 by omega] at hdet; simp at hdet) hf_rp.symm
      rw [hq0, hp0] at hdet; simp at hdet
    · have h2eq : A₂ = C₂ := le_antisymm h2_AC (le_of_not_gt h2lt)
      have hCeq : C₁ = C₂ := by rw [← h1eq, ← h2eq, hAeq]
      have hB1pos : 0 ≤ B₁ := h1_bd (Or.inr (by dsimp [A₁, C₁] at h1eq; exact_mod_cast h1eq))
      have hB2pos : 0 ≤ B₂ := h2_bd (Or.inr (by dsimp [A₂, C₂] at h2eq; exact_mod_cast h2eq))
      have hBsq : B₁ ^ 2 = B₂ ^ 2 := by rw [hCeq] at hB_sq; linarith
      have hBeq : B₁ = B₂ := by
        have hfact : (B₁ - B₂) * (B₁ + B₂) = 0 := by linarith
        rcases mul_eq_zero.mp hfact with h | h <;> omega
      rcases q₁ with ⟨a1, b1, c1⟩; rcases q₂ with ⟨a2, b2, c2⟩
      simp only [Prod.mk.injEq]
      exact ⟨hq1_eq, hBeq, by dsimp [C₁, C₂] at hCeq; exact_mod_cast hCeq⟩

private lemma qfield_mul {v₀ : ℍ[ℚ]} {m : ℕ} (hv02 : v₀ * v₀ = -(m : ℍ[ℚ]))
    (r₁ s₁ r₂ s₂ : ℚ) :
    ((r₁ : ℍ[ℚ]) + s₁ • v₀) * ((r₂ : ℍ[ℚ]) + s₂ • v₀) =
    ((r₁ * r₂ - s₁ * s₂ * m : ℚ) : ℍ[ℚ]) + (r₁ * s₂ + s₁ * r₂) • v₀ := by
  rw [q_smul_eq, q_smul_eq, q_smul_eq]
  have h1 : v₀ * (r₂ : ℍ[ℚ]) = (r₂ : ℍ[ℚ]) * v₀ := mul_coe_comm v₀ r₂
  have h2 : v₀ * qmk s₂ 0 0 0 = qmk s₂ 0 0 0 * v₀ := q_mul_qmk_comm v₀ s₂
  have hL : ((r₁ : ℍ[ℚ]) + qmk s₁ 0 0 0 * v₀) * ((r₂ : ℍ[ℚ]) + qmk s₂ 0 0 0 * v₀) =
      (r₁ : ℍ[ℚ]) * (r₂ : ℍ[ℚ]) + ((r₁ : ℍ[ℚ]) * qmk s₂ 0 0 0) * v₀ +
        (qmk s₁ 0 0 0 * (v₀ * (r₂ : ℍ[ℚ])) + qmk s₁ 0 0 0 * (v₀ * qmk s₂ 0 0 0) * v₀) := by
    noncomm_ring
  rw [hL, h1, h2]
  calc (r₁ : ℍ[ℚ]) * (r₂ : ℍ[ℚ]) + ((r₁ : ℍ[ℚ]) * qmk s₂ 0 0 0) * v₀ +
        (qmk s₁ 0 0 0 * ((r₂ : ℍ[ℚ]) * v₀) + qmk s₁ 0 0 0 * (qmk s₂ 0 0 0 * v₀) * v₀)
      = ((r₁ : ℍ[ℚ]) * (r₂ : ℍ[ℚ]) + qmk s₁ 0 0 0 * qmk s₂ 0 0 0 * (v₀ * v₀)) +
        ((r₁ : ℍ[ℚ]) * qmk s₂ 0 0 0 + qmk s₁ 0 0 0 * (r₂ : ℍ[ℚ])) * v₀ := by noncomm_ring
    _ = ((r₁ * r₂ - s₁ * s₂ * m : ℚ) : ℍ[ℚ]) + qmk (r₁ * s₂ + s₁ * r₂) 0 0 0 * v₀ := by
        rw [hv02]
        congr 1
        · refine QuaternionAlgebra.ext (by simp; ring) (by simp) (by simp) (by simp)
        · congr 1
          refine QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)

private lemma sl2_equiv_of_orbits {m D : ℕ} (hm0 : 0 < m) (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7)
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {x₀ y₀ z₀ : ℤ} (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hgcd : Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) = 1)
    {q₁ q₂ : ℕ × ℤ × ℕ} (hq₁ : q₁ ∈ reducedFormsSet D) (hq₂ : q₂ ∈ reducedFormsSet D)
    (r₁ : IdealRep m (qmk 0 x₀ y₀ z₀) q₁) (r₂ : IdealRep m (qmk 0 x₀ y₀ z₀) q₂)
    {w : ℍ[ℚ]} (hwH : IsHurwitz w) (hwn : w.normSq = 1)
    (horb : w * qmk 0 r₁.vx r₁.vy r₁.vz * star w = qmk 0 r₂.vx r₂.vy r₂.vz) :
    q₁ = q₂ := by
  let v₀ := qmk 0 x₀ y₀ z₀
  have hv02 : v₀ * v₀ = -(m : ℍ[ℚ]) := by
    refine QuaternionAlgebra.ext ?_ (by simp [v₀]; ring) (by simp [v₀]; ring) (by simp [v₀]; ring)
    have hm_q : 0 * 0 - (x₀ : ℚ) * x₀ - y₀ * y₀ - z₀ * z₀ = -(m : ℚ) := by
      have : (x₀ : ℚ) ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℚ) := by exact_mod_cast hv₀
      linear_combination -this
    simpa [v₀] using hm_q
  let α₁ := alphaOf m v₀ q₁
  let α₂ := alphaOf m v₀ q₂
  have hA1 : 0 < q₁.1 := hq₁.1
  have hA2 : 0 < q₂.1 := hq₂.1
  have hA1Q : (q₁.1 : ℚ) ≠ 0 := by exact_mod_cast hA1.ne'
  have hA2Q : (q₂.1 : ℚ) ≠ 0 := by exact_mod_cast hA2.ne'
  let γ : ℍ[ℚ] := (q₂.1 : ℚ)⁻¹ • (star r₂.g * w * r₁.g)
  have hwg1 : w * r₁.g = r₂.g * γ := by
    have hg2star : r₂.g * star r₂.g = (q₂.1 : ℍ[ℚ]) := by
      rw [Quaternion.self_mul_star, r₂.normG]; norm_cast
    dsimp [γ]
    rw [q_smul_eq, mul_assoc (star r₂.g) w r₁.g, ← mul_assoc r₂.g (qmk _ 0 0 0),
      q_mul_qmk_comm r₂.g, mul_assoc (qmk _ 0 0 0) r₂.g,
      ← mul_assoc r₂.g (star r₂.g), hg2star, ← q_smul_eq]
    have hqmk2 : (q₂.1 : ℍ[ℚ]) = qmk (q₂.1 : ℚ) 0 0 0 :=
      QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
    rw [hqmk2, ← q_smul_eq, smul_smul, inv_mul_cancel₀ hA2Q, one_smul]
  have hcomm_v0 : γ * v₀ = v₀ * γ := by
    have hv1 : r₁.g * v₀ * star r₁.g = (q₁.1 : ℚ) • qmk 0 r₁.vx r₁.vy r₁.vz := r₁.v_eq
    have hv2 : r₂.g * v₀ * star r₂.g = (q₂.1 : ℚ) • qmk 0 r₂.vx r₂.vy r₂.vz := r₂.v_eq
    have hstar_g2 : star r₂.g * r₂.g = (q₂.1 : ℍ[ℚ]) := r₂.divA
    have h1 : r₂.g * (γ * v₀ * star γ) * star r₂.g =
        ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • (r₂.g * v₀ * star r₂.g) := by
      have hstar_w : star (w * r₁.g) = star γ * star r₂.g := by
        rw [hwg1, star_mul]
      calc r₂.g * (γ * v₀ * star γ) * star r₂.g
          = (r₂.g * γ) * v₀ * (star γ * star r₂.g) := by noncomm_ring
        _ = (w * r₁.g) * v₀ * star (w * r₁.g) := by rw [← hwg1, hstar_w]
        _ = w * (r₁.g * v₀ * star r₁.g) * star w := by rw [star_mul]; noncomm_ring
        _ = w * ((q₁.1 : ℚ) • qmk 0 r₁.vx r₁.vy r₁.vz) * star w := by rw [hv1]
        _ = (q₁.1 : ℚ) • (w * qmk 0 r₁.vx r₁.vy r₁.vz * star w) := by
          exact q_smul_conj (q₁.1 : ℚ) w (qmk 0 r₁.vx r₁.vy r₁.vz)
        _ = (q₁.1 : ℚ) • qmk 0 r₂.vx r₂.vy r₂.vz := by rw [horb]
        _ = ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • ((q₂.1 : ℚ) • qmk 0 r₂.vx r₂.vy r₂.vz) := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hA2Q, mul_one]
        _ = ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • (r₂.g * v₀ * star r₂.g) := by rw [← hv2]
    have h2 : (q₂.1 : ℚ) ^ 2 • (γ * v₀ * star γ) = ((q₁.1 : ℚ) * (q₂.1 : ℚ)) • v₀ := by
      have hmul := congrArg (fun t : ℍ[ℚ] => star r₂.g * t * r₂.g) h1
      have hsq2 : (q₂.1 : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) = qmk ((q₂.1 : ℚ) ^ 2) 0 0 0 :=
        QuaternionAlgebra.ext (by simp [sq]) (by simp) (by simp) (by simp)
      have hl : star r₂.g * (r₂.g * (γ * v₀ * star γ) * star r₂.g) * r₂.g =
          (q₂.1 : ℚ) ^ 2 • (γ * v₀ * star γ) := by
        calc star r₂.g * (r₂.g * (γ * v₀ * star γ) * star r₂.g) * r₂.g
            = (star r₂.g * r₂.g) * (γ * v₀ * star γ) * (star r₂.g * r₂.g) := by noncomm_ring
          _ = (q₂.1 : ℍ[ℚ]) * (γ * v₀ * star γ) * (q₂.1 : ℍ[ℚ]) := by rw [hstar_g2]
          _ = (q₂.1 : ℚ) ^ 2 • (γ * v₀ * star γ) := by
            rw [q_smul_eq, ← hsq2, mul_assoc (q₂.1 : ℍ[ℚ]), mul_natCast_comm (γ * v₀ * star γ) q₂.1,
              ← mul_assoc]
      have hr : star r₂.g * (((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • (r₂.g * v₀ * star r₂.g)) * r₂.g =
          ((q₁.1 : ℚ) * (q₂.1 : ℚ)) • v₀ := by
        calc star r₂.g * (((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • (r₂.g * v₀ * star r₂.g)) * r₂.g
            = ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • ((star r₂.g * r₂.g) * v₀ * (star r₂.g * r₂.g)) := by
              rw [q_smul_eq, q_smul_eq, ← mul_assoc (star r₂.g), q_mul_qmk_comm (star r₂.g)]; noncomm_ring
          _ = ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • ((q₂.1 : ℚ) ^ 2 • v₀) := by
            congr 1
            rw [hstar_g2, q_smul_eq, ← hsq2, mul_assoc (q₂.1 : ℍ[ℚ]) v₀ (q₂.1 : ℍ[ℚ]),
              mul_natCast_comm v₀ q₂.1, ← mul_assoc]
          _ = ((q₁.1 : ℚ) * (q₂.1 : ℚ)) • v₀ := by
            rw [smul_smul]; congr 1; field_simp
      exact hl.symm.trans (hmul.trans hr)
    have hγnorm : γ.normSq = (q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹ := by
      dsimp [γ]
      rw [Quaternion.normSq_smul, map_mul, map_mul, Quaternion.normSq_star, r₂.normG, hwn, r₁.normG,
        mul_one, inv_pow]
      field_simp
    have hγ_eq : γ * v₀ * star γ = v₀ * (γ * star γ) := by
      have hq20 : (q₂.1 : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hA2Q
      have h3 : γ * v₀ * star γ = ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • v₀ := by
        apply smul_right_injective ℍ[ℚ] hq20
        dsimp only
        rw [h2, smul_smul]; congr 1; field_simp
      rw [h3, Quaternion.self_mul_star, hγnorm, ← Quaternion.coe_mul_eq_smul,
        Quaternion.coe_commutes]
    have hstar_ne : star γ ≠ 0 := by
      rw [← Quaternion.normSq_ne_zero, Quaternion.normSq_star, hγnorm]
      exact mul_ne_zero hA1Q (inv_ne_zero hA2Q)
    exact mul_right_cancel₀ hstar_ne (by simpa only [mul_assoc] using hγ_eq)
  obtain ⟨r, s, hγ_rs⟩ := centralizer_v0 hm0 hv₀ hcomm_v0
  -- Helper: any element of (𝒪 * rep.g) ∩ ℚ(v₀) belongs to A ℤ + α ℤ
  have hR_to_L : ∀ (q : ℕ × ℤ × ℕ) (hq : q ∈ reducedFormsSet D) (rep : IdealRep m v₀ q)
      (z : ℍ[ℚ]) (hzH : IsHurwitz z) (rz sz : ℚ) (hzf : z = (rz : ℍ[ℚ]) + sz • v₀)
      (hzi : ∃ h : ℍ[ℚ], IsHurwitz h ∧ z = h * rep.g),
      ∃ a b : ℤ, z = (a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) + (b : ℍ[ℚ]) * alphaOf m v₀ q := by
    intro q hq rep z hzH rz sz hzf ⟨h, hhH, hzh⟩
    obtain ⟨a', b', hzb⟩ := hurwitz_inter_field h4 hv₀ hgcd hzH hzf
    let α := alphaOf m v₀ q
    have hdisc := hq.2.2.2.2.1
    rw [hD] at hdisc
    have hα_rel : ∃ c : ℤ,
        (if m % 8 = 3 then ((1 : ℍ[ℚ]) + v₀) * (1 / 2 : ℚ) else v₀) = α - (c : ℍ[ℚ]) := by
      by_cases hm3 : m % 8 = 3
      · rw [if_pos hm3]; rw [if_pos hm3] at hdisc
        have hB : q.2.1 % 2 = 1 := by
          rcases Int.emod_two_eq_zero_or_one q.2.1 with h0 | h1
          · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0; rw [hk] at hdisc; ring_nf at hdisc; omega
          · exact h1
        refine ⟨(q.2.1 - 1) / 2, ?_⟩
        simp only [α, alphaOf, hm3, if_true]
        refine q_ext ?_ ?_ ?_ ?_ <;> simp <;>
          push_cast <;> [linarith [show (q.2.1 : ℚ) = 2 * ((q.2.1 - 1) / 2 : ℤ) + 1 by exact_mod_cast (by omega : q.2.1 = 2 * ((q.2.1 - 1) / 2) + 1)];
            ring; ring; ring]
      · rw [if_neg hm3]; refine ⟨q.2.1 / 2, ?_⟩
        simp only [α, alphaOf, hm3, if_false, coe_int_q (q.2.1 / 2), add_sub_cancel_left]
    obtain ⟨c, hc⟩ := hα_rel
    have hc' : z = (a' : ℍ[ℚ]) + (b' : ℍ[ℚ]) * (α - (c : ℍ[ℚ])) := by
      by_cases hm3 : m % 8 = 3
      · simp only [hm3, if_true] at hzb hc; dsimp [v₀] at hc; rw [← hc]; exact hzb
      · simp only [hm3, if_false] at hzb hc; dsimp [v₀] at hc; rw [← hc]; exact hzb
    let k : ℤ := a' - b' * c
    have hk_eq : (k : ℍ[ℚ]) = z - (b' : ℍ[ℚ]) * α := by
      rw [hc']; push_cast [k]; noncomm_ring
    have hlin : (h - (b' : ℍ[ℚ]) * rep.y) * rep.g = (k : ℍ[ℚ]) := by
      rw [sub_mul, ← hzh, mul_assoc, ← rep.divAlpha, ← hk_eq]
    have hlin2 : ((h - (b' : ℍ[ℚ]) * rep.y) * rep.u) * (q.1 : ℍ[ℚ]) +
        ((h - (b' : ℍ[ℚ]) * rep.y) * rep.v) * α = (k : ℍ[ℚ]) := by
      calc ((h - (b' : ℍ[ℚ]) * rep.y) * rep.u) * (q.1 : ℍ[ℚ]) +
            ((h - (b' : ℍ[ℚ]) * rep.y) * rep.v) * α
          = (h - (b' : ℍ[ℚ]) * rep.y) * (rep.u * (q.1 : ℍ[ℚ]) + rep.v * α) := by noncomm_ring
        _ = (h - (b' : ℍ[ℚ]) * rep.y) * rep.g := by rw [← rep.lin]
        _ = (k : ℍ[ℚ]) := hlin
    have hhbyH : IsHurwitz (h - (b' : ℍ[ℚ]) * rep.y) :=
      isHurwitz_sub hhH (isHurwitz_mul (isHurwitz_intCast b') rep.yH)
    have hkdvd := ideal_inter_int h4 h7 hD hv₀ hgcd hq
      (isHurwitz_mul hhbyH rep.uH) (isHurwitz_mul hhbyH rep.vH) hlin2
    obtain ⟨a, ha⟩ := hkdvd
    refine ⟨a, b', ?_⟩
    calc z = (k : ℍ[ℚ]) + (b' : ℍ[ℚ]) * α := by rw [hk_eq, sub_add_cancel]
      _ = (a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) + (b' : ℍ[ℚ]) * α := by
        rw [ha, Int.cast_mul, coe_intCast_comm a (q.1 : ℍ[ℚ]), Int.cast_natCast]
  have hγ_field : ∀ (z : ℍ[ℚ]) (rz sz : ℚ), z = (rz : ℍ[ℚ]) + sz • v₀ →
      ∃ r' s' : ℚ, z * γ = (r' : ℍ[ℚ]) + s' • v₀ := by
    intro z rz sz hz
    refine ⟨rz * r - sz * s * m, rz * s + sz * r, ?_⟩
    rw [hz, hγ_rs]
    exact qfield_mul hv02 rz sz r s
  -- Express A₂ * γ and α₂ * γ in L₁
  have hA2_field : (q₂.1 : ℍ[ℚ]) = ((q₂.1 : ℚ) : ℍ[ℚ]) + (0 : ℚ) • v₀ := by simp
  have hα2_field : ∃ r2 s2 : ℚ, α₂ = (r2 : ℍ[ℚ]) + s2 • v₀ := by
    by_cases hm3 : m % 8 = 3
    · refine ⟨q₂.2.1 / 2, 1 / 2, ?_⟩; simp [α₂, alphaOf, hm3]
    · refine ⟨(q₂.2.1 / 2 : ℤ), 1, ?_⟩; simp [α₂, alphaOf, hm3]
  obtain ⟨r2a, s2a, hA2g_f⟩ := hγ_field _ _ _ hA2_field
  obtain ⟨r2, s2, hα2_f⟩ := hα2_field
  obtain ⟨r2b, s2b, hα2g_f⟩ := hγ_field _ _ _ hα2_f
  have hA2g_id : ∃ h : ℍ[ℚ], IsHurwitz h ∧ (q₂.1 : ℍ[ℚ]) * γ = h * r₁.g :=
    ⟨star r₂.g * w, isHurwitz_mul (isHurwitz_star r₂.gH) hwH, by
      calc (q₂.1 : ℍ[ℚ]) * γ = (star r₂.g * r₂.g) * γ := by rw [r₂.divA]
        _ = star r₂.g * (r₂.g * γ) := by noncomm_ring
        _ = (star r₂.g * w) * r₁.g := by rw [← hwg1]; noncomm_ring⟩
  have hα2g_id : ∃ h : ℍ[ℚ], IsHurwitz h ∧ α₂ * γ = h * r₁.g :=
    ⟨r₂.y * w, isHurwitz_mul r₂.yH hwH, by
      calc α₂ * γ = (r₂.y * r₂.g) * γ := by dsimp [α₂, v₀]; rw [r₂.divAlpha]
        _ = r₂.y * (r₂.g * γ) := by noncomm_ring
        _ = (r₂.y * w) * r₁.g := by rw [← hwg1]; noncomm_ring⟩
  obtain ⟨p, q_1, hpq⟩ := hR_to_L q₁ hq₁ r₁ ((q₂.1 : ℍ[ℚ]) * γ)
    (by obtain ⟨h, hh, heq⟩ := hA2g_id; rw [heq]; exact isHurwitz_mul hh r₁.gH)
    r2a s2a hA2g_f hA2g_id
  obtain ⟨r_1, s_1, hrs⟩ := hR_to_L q₁ hq₁ r₁ (α₂ * γ)
    (by obtain ⟨h, hh, heq⟩ := hα2g_id; rw [heq]; exact isHurwitz_mul hh r₁.gH)
    r2b s2b hα2g_f hα2g_id
  -- Also inverse: γ⁻¹ = (q₂.1 / q₁.1) • star γ gives A₁ * γ⁻¹ ∈ L₂, α₁ * γ⁻¹ ∈ L₂!
  let γinv : ℍ[ℚ] := ((q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹) • star γ
  have hγ_norm : γ.normSq = (q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹ := by
    dsimp [γ]
    rw [Quaternion.normSq_smul, map_mul, map_mul, Quaternion.normSq_star, r₂.normG, hwn, r₁.normG,
      mul_one, inv_pow]
    field_simp
  have hγ_inv : γ * γinv = 1 := by
    dsimp [γinv]
    rw [q_smul_eq, ← mul_assoc, q_mul_qmk_comm γ, mul_assoc (qmk _ 0 0 0),
      Quaternion.self_mul_star, hγ_norm, ← q_smul_eq, ← Quaternion.coe_mul_eq_smul,
      ← Quaternion.coe_mul]
    have : (q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹ * ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) = 1 := by field_simp
    rw [this, Quaternion.coe_one]
  have hinv_γ : γinv * γ = 1 := by
    dsimp [γinv]
    rw [← Quaternion.coe_mul_eq_smul, mul_assoc, Quaternion.star_mul_self, hγ_norm, ← Quaternion.coe_mul]
    have : (q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹ * ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) = 1 := by field_simp
    rw [this, Quaternion.coe_one]
  have hwg2 : star w * r₂.g = r₁.g * γinv := by
    have hsw : star w * w = 1 := by rw [Quaternion.star_mul_self, hwn]; rfl
    calc star w * r₂.g = star w * r₂.g * (γ * γinv) := by rw [hγ_inv, mul_one]
      _ = star w * (r₂.g * γ) * γinv := by noncomm_ring
      _ = (star w * w) * r₁.g * γinv := by rw [← hwg1]; noncomm_ring
      _ = r₁.g * γinv := by rw [hsw, one_mul]
  have hγinv_rs : γinv = (((r * ((q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹) : ℚ)) : ℍ[ℚ]) +
      ((-s) * ((q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹)) • v₀ := by
    dsimp [γinv]
    rw [hγ_rs]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [v₀] <;> ring
  have hγinv_field : ∀ (z : ℍ[ℚ]) (rz sz : ℚ), z = (rz : ℍ[ℚ]) + sz • v₀ →
      ∃ r' s' : ℚ, z * γinv = (r' : ℍ[ℚ]) + s' • v₀ := by
    intro z rz sz hz
    let rr := r * ((q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹)
    let ss := (-s) * ((q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹)
    refine ⟨rz * rr - sz * ss * m, rz * ss + sz * rr, ?_⟩
    rw [hz, hγinv_rs]
    exact qfield_mul hv02 rz sz rr ss
  have hA1_field : (q₁.1 : ℍ[ℚ]) = ((q₁.1 : ℚ) : ℍ[ℚ]) + (0 : ℚ) • v₀ := by simp
  have hα1_field : ∃ r1 s1 : ℚ, α₁ = (r1 : ℍ[ℚ]) + s1 • v₀ := by
    by_cases hm3 : m % 8 = 3
    · refine ⟨q₁.2.1 / 2, 1 / 2, ?_⟩; simp [α₁, alphaOf, hm3]
    · refine ⟨(q₁.2.1 / 2 : ℤ), 1, ?_⟩; simp [α₁, alphaOf, hm3]
  obtain ⟨r1a, s1a, hA1gi_f⟩ := hγinv_field _ _ _ hA1_field
  obtain ⟨r1, s1, hα1_f⟩ := hα1_field
  obtain ⟨r1b, s1b, hα1gi_f⟩ := hγinv_field _ _ _ hα1_f
  have hA1gi_id : ∃ h : ℍ[ℚ], IsHurwitz h ∧ (q₁.1 : ℍ[ℚ]) * γinv = h * r₂.g :=
    ⟨star r₁.g * star w, isHurwitz_mul (isHurwitz_star r₁.gH) (isHurwitz_star hwH), by
      calc (q₁.1 : ℍ[ℚ]) * γinv = (star r₁.g * r₁.g) * γinv := by rw [r₁.divA]
        _ = star r₁.g * (r₁.g * γinv) := by noncomm_ring
        _ = (star r₁.g * star w) * r₂.g := by rw [← hwg2]; noncomm_ring⟩
  have hα1gi_id : ∃ h : ℍ[ℚ], IsHurwitz h ∧ α₁ * γinv = h * r₂.g :=
    ⟨r₁.y * star w, isHurwitz_mul r₁.yH (isHurwitz_star hwH), by
      calc α₁ * γinv = (r₁.y * r₁.g) * γinv := by dsimp [α₁, v₀]; rw [r₁.divAlpha]
        _ = r₁.y * (r₁.g * γinv) := by noncomm_ring
        _ = (r₁.y * star w) * r₂.g := by rw [← hwg2]; noncomm_ring⟩
  obtain ⟨p', q', hpq'⟩ := hR_to_L q₂ hq₂ r₂ ((q₁.1 : ℍ[ℚ]) * γinv)
    (by obtain ⟨h, hh, heq⟩ := hA1gi_id; rw [heq]; exact isHurwitz_mul hh r₂.gH)
    r1a s1a hA1gi_f hA1gi_id
  obtain ⟨r', s', hrs'⟩ := hR_to_L q₂ hq₂ r₂ (α₁ * γinv)
    (by obtain ⟨h, hh, heq⟩ := hα1gi_id; rw [heq]; exact isHurwitz_mul hh r₂.gH)
    r1b s1b hα1gi_f hα1gi_id
  -- Linear independence of {A₂, α₂} over ℚ -> (p*s_1 - q_1*r_1)*(p'*s' - q'*r') = 1
  have hli2 : ∀ c₁ c₂ : ℚ, c₁ • (q₂.1 : ℍ[ℚ]) + c₂ • α₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hlin
    have him : c₂ * (if m % 8 = 3 then (1 / 2 : ℚ) else 1) * v₀ = 0 := by
      have h0 : c₁ • (q₂.1 : ℍ[ℚ]) + c₂ • α₂ =
          ((c₁ * q₂.1 + c₂ * (if m % 8 = 3 then (q₂.2.1 : ℚ) / 2 else ((q₂.2.1 / 2 : ℤ) : ℚ)) : ℚ) : ℍ[ℚ]) +
          (c₂ * (if m % 8 = 3 then (1 / 2 : ℚ) else 1)) • v₀ := by
        refine q_ext ?_ ?_ ?_ ?_ <;> [by_cases hm3 : m % 8 = 3; by_cases hm3 : m % 8 = 3; by_cases hm3 : m % 8 = 3; by_cases hm3 : m % 8 = 3] <;>
          simp [α₂, alphaOf, hm3, v₀] <;> ring
      rw [hlin] at h0
      have hv0_re : v₀.re = 0 := rfl
      have hre : c₁ * q₂.1 + c₂ * (if m % 8 = 3 then (q₂.2.1 : ℚ) / 2 else ((q₂.2.1 / 2 : ℤ) : ℚ)) = 0 := by
        have := congrArg (fun t : ℍ[ℚ] => t.re) h0
        rw [q_re_add, q_re_coe, q_re_smul, hv0_re, mul_zero, add_zero] at this
        exact this.symm
      have himI := congrArg (fun t : ℍ[ℚ] => t.imI) h0
      have himJ := congrArg (fun t : ℍ[ℚ] => t.imJ) h0
      have himK := congrArg (fun t : ℍ[ℚ] => t.imK) h0
      simp only [q_imI_add, q_imJ_add, q_imK_add, Quaternion.imI_smul,
        Quaternion.imJ_smul, Quaternion.imK_smul] at himI himJ himK
      refine q_ext (by simp [v₀]) ?_ ?_ ?_
      · simpa [v₀] using himI.symm
      · simpa [v₀] using himJ.symm
      · simpa [v₀] using himK.symm
    have hv0_ne : v₀ ≠ 0 := by
      intro hv00
      have : v₀.normSq = 0 := by rw [hv00, map_zero]
      have hv0n : v₀.normSq = m := by rw [Quaternion.normSq_def']; simp [v₀]; exact_mod_cast hv₀
      rw [hv0n] at this; exact hm0.ne' (by exact_mod_cast this)
    have hcoeff0 : c₂ * (if m % 8 = 3 then (1 / 2 : ℚ) else 1) = 0 := by
      rcases mul_eq_zero.mp him with hc | hv
      · have hcre := congrArg (fun t : ℍ[ℚ] => t.re) hc
        by_cases hm3 : m % 8 = 3
        · simp [hm3] at hcre ⊢; exact hcre
        · simp [hm3] at hcre ⊢; exact hcre
      · exact (hv0_ne hv).elim
    have hc2 : c₂ = 0 := by
      by_cases hm3 : m % 8 = 3
      · simp [hm3] at hcoeff0; exact hcoeff0
      · simp [hm3] at hcoeff0; exact hcoeff0
    rw [hc2, zero_smul, add_zero] at hlin
    have hre := congrArg (fun t : ℍ[ℚ] => t.re) hlin
    simp at hre
    exact ⟨hre.resolve_right (by exact_mod_cast hA2Q), hc2⟩
  have hcomp1 : ((q₂.1 : ℍ[ℚ])) = (p * p' + q_1 * r' : ℤ) • (q₂.1 : ℍ[ℚ]) +
      (p * q' + q_1 * s' : ℤ) • α₂ := by
    calc (q₂.1 : ℍ[ℚ]) = ((q₂.1 : ℍ[ℚ]) * γ) * γinv := by rw [mul_assoc, hγ_inv, mul_one]
      _ = ((p : ℍ[ℚ]) * (q₁.1 : ℍ[ℚ]) + (q_1 : ℍ[ℚ]) * α₁) * γinv := by rw [hpq]
      _ = (p : ℍ[ℚ]) * ((q₁.1 : ℍ[ℚ]) * γinv) + (q_1 : ℍ[ℚ]) * (α₁ * γinv) := by noncomm_ring
      _ = (p : ℍ[ℚ]) * ((p' : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (q' : ℍ[ℚ]) * α₂) +
          (q_1 : ℍ[ℚ]) * ((r' : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (s' : ℍ[ℚ]) * α₂) := by rw [hpq', hrs']
      _ = _ := by
        rw [← q_int_smul (p * p' + q_1 * r'), ← q_int_smul (p * q' + q_1 * s'),
          ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul]
        push_cast; noncomm_ring
  have hcomp2 : α₂ = (r_1 * p' + s_1 * r' : ℤ) • (q₂.1 : ℍ[ℚ]) +
      (r_1 * q' + s_1 * s' : ℤ) • α₂ := by
    calc α₂ = (α₂ * γ) * γinv := by rw [mul_assoc, hγ_inv, mul_one]
      _ = ((r_1 : ℍ[ℚ]) * (q₁.1 : ℍ[ℚ]) + (s_1 : ℍ[ℚ]) * α₁) * γinv := by rw [hrs]
      _ = (r_1 : ℍ[ℚ]) * ((q₁.1 : ℍ[ℚ]) * γinv) + (s_1 : ℍ[ℚ]) * (α₁ * γinv) := by noncomm_ring
      _ = (r_1 : ℍ[ℚ]) * ((p' : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (q' : ℍ[ℚ]) * α₂) +
          (s_1 : ℍ[ℚ]) * ((r' : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (s' : ℍ[ℚ]) * α₂) := by rw [hpq', hrs']
      _ = _ := by
        rw [← q_int_smul (r_1 * p' + s_1 * r'), ← q_int_smul (r_1 * q' + s_1 * s'),
          ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul]
        push_cast; noncomm_ring
  have heq1 := hli2 (1 - (p * p' + q_1 * r' : ℤ)) (-(p * q' + q_1 * s' : ℤ)) (by
    rw [← Int.cast_one, ← Int.cast_sub, ← Int.cast_neg, q_int_smul, q_int_smul]
    calc ((1 : ℤ) - (p * p' + q_1 * r' : ℤ)) • (q₂.1 : ℍ[ℚ]) + (-(p * q' + q_1 * s' : ℤ)) • α₂
        = (q₂.1 : ℍ[ℚ]) - ((p * p' + q_1 * r' : ℤ) • (q₂.1 : ℍ[ℚ]) + (p * q' + q_1 * s' : ℤ) • α₂) := by
          rw [← q_int_smul, ← q_int_smul, ← q_int_smul, ← q_int_smul,
            ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul,
            ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul]
          push_cast; noncomm_ring
      _ = 0 := by rw [← hcomp1, sub_self])
  have heq2 := hli2 (-(r_1 * p' + s_1 * r' : ℤ)) (1 - (r_1 * q' + s_1 * s' : ℤ)) (by
    rw [← Int.cast_one, ← Int.cast_sub, ← Int.cast_neg, q_int_smul, q_int_smul]
    calc (-(r_1 * p' + s_1 * r' : ℤ)) • (q₂.1 : ℍ[ℚ]) + ((1 : ℤ) - (r_1 * q' + s_1 * s' : ℤ)) • α₂
        = α₂ - ((r_1 * p' + s_1 * r' : ℤ) • (q₂.1 : ℍ[ℚ]) + (r_1 * q' + s_1 * s' : ℤ) • α₂) := by
          rw [← q_int_smul, ← q_int_smul, ← q_int_smul, ← q_int_smul,
            ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul,
            ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul]
          push_cast; noncomm_ring
      _ = 0 := by rw [← hcomp2, sub_self])
  have hm11 : p * p' + q_1 * r' = 1 := by
    have : (1 - (p * p' + q_1 * r' : ℤ) : ℚ) = 0 := heq1.1
    exact_mod_cast sub_eq_zero.mp this |>.symm
  have hm12 : p * q' + q_1 * s' = 0 := by
    have : (-(p * q' + q_1 * s' : ℤ) : ℚ) = 0 := heq1.2
    exact_mod_cast neg_eq_zero.mp this
  have hm21 : r_1 * p' + s_1 * r' = 0 := by
    have : (-(r_1 * p' + s_1 * r' : ℤ) : ℚ) = 0 := heq2.1
    exact_mod_cast neg_eq_zero.mp this
  have hm22 : r_1 * q' + s_1 * s' = 1 := by
    have : (1 - (r_1 * q' + s_1 * s' : ℤ) : ℚ) = 0 := heq2.2
    exact_mod_cast sub_eq_zero.mp this |>.symm
  have hdet_prod : (p * s_1 - q_1 * r_1) * (p' * s' - q' * r') = 1 := by
    calc (p * s_1 - q_1 * r_1) * (p' * s' - q' * r')
        = (p * p' + q_1 * r') * (r_1 * q' + s_1 * s') - (p * q' + q_1 * s') * (r_1 * p' + s_1 * r') := by ring
      _ = 1 * 1 - 0 * 0 := by rw [hm11, hm22, hm12, hm21]
      _ = 1 := by ring
  have hdet_pm : p * s_1 - q_1 * r_1 = 1 ∨ p * s_1 - q_1 * r_1 = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_prod with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  -- Prove det = +1 by positive orientation of · γ in {1, v₀}
  have hdet1 : p * s_1 - q_1 * r_1 = 1 := by
    rcases hdet_pm with h | h
    · exact h
    · exfalso
      let f : ℚ := if m % 8 = 3 then 1 / 2 else 1
      have hf_pos : 0 < f := by dsimp [f]; split_ifs <;> norm_num
      have hα_form : ∀ (q : ℕ × ℤ × ℕ), ∃ bq : ℚ, alphaOf m v₀ q = (bq : ℍ[ℚ]) + f • v₀ := by
        intro q; by_cases hm3 : m % 8 = 3
        · exact ⟨q.2.1 / 2, by simp [alphaOf, f, hm3]⟩
        · exact ⟨(q.2.1 / 2 : ℤ), by simp [alphaOf, f, hm3]⟩
      obtain ⟨b₁, hb₁⟩ := hα_form q₁
      obtain ⟨b₂, hb₂⟩ := hα_form q₂
      have hrel1 : ((q₂.1 : ℍ[ℚ]) * γ) =
          (((p : ℚ) * q₁.1 + q_1 * b₁ : ℚ) : ℍ[ℚ]) + (q_1 * f) • v₀ := by
        rw [hpq, hb₁]; exact qfield_add_mul_int p q_1 q₁.1 b₁ f v₀
      have hrel2 : α₂ * γ =
          (((r_1 : ℚ) * q₁.1 + s_1 * b₁ : ℚ) : ℍ[ℚ]) + (s_1 * f) • v₀ := by
        rw [hrs, hb₁]; exact qfield_add_mul_int r_1 s_1 q₁.1 b₁ f v₀
      have hlhs1 : ((q₂.1 : ℍ[ℚ]) * γ) = ((q₂.1 * r : ℚ) : ℍ[ℚ]) + (q₂.1 * s) • v₀ := by
        rw [hγ_rs]; simpa using qfield_add_mul_int 0 q₂.1 q₁.1 r s v₀
      have hlhs2 : α₂ * γ = ((b₂ * r - f * s * m : ℚ) : ℍ[ℚ]) + (b₂ * s + f * r) • v₀ := by
        dsimp [α₂]; rw [hb₂, hγ_rs]; exact qfield_mul hv02 b₂ f r s
      have eq1 := hlhs1.symm.trans hrel1
      have eq2 := hlhs2.symm.trans hrel2
      have hv0_ne : x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ z₀ ≠ 0 := by
        by_contra! hh; rcases hh with ⟨rfl, rfl, rfl⟩; simp at hv₀; omega
      have hmatch : ∀ (a₁ b₁' a₂ b₂' : ℚ),
          ((a₁ : ℍ[ℚ]) + b₁' • v₀) = ((a₂ : ℍ[ℚ]) + b₂' • v₀) → a₁ = a₂ ∧ b₁' = b₂' := by
        intro a₁ b₁' a₂ b₂' hq
        have hr0 : a₁ = a₂ := by simpa [v₀] using congrArg (fun t : ℍ[ℚ] => t.re) hq
        refine ⟨hr0, ?_⟩
        rcases hv0_ne with hx | hy | hz
        · have hi := congrArg (fun t : ℍ[ℚ] => t.imI) hq; simp [v₀] at hi
          exact hi.resolve_right (by exact_mod_cast hx)
        · have hj := congrArg (fun t : ℍ[ℚ] => t.imJ) hq; simp [v₀] at hj
          exact hj.resolve_right (by exact_mod_cast hy)
        · have hk := congrArg (fun t : ℍ[ℚ] => t.imK) hq; simp [v₀] at hk
          exact hk.resolve_right (by exact_mod_cast hz)
      obtain ⟨ha1, hb1'⟩ := hmatch _ _ _ _ eq1
      obtain ⟨ha2, hb2'⟩ := hmatch _ _ _ _ eq2
      have hdet_eq : (q₂.1 : ℚ) * f * (r ^ 2 + m * s ^ 2) =
          (q₁.1 : ℚ) * f * ((p : ℚ) * s_1 - q_1 * r_1) := by
        calc (q₂.1 : ℚ) * f * (r ^ 2 + m * s ^ 2)
            = (q₂.1 * r) * (b₂ * s + f * r) - (b₂ * r - f * s * m) * (q₂.1 * s) := by ring
          _ = ((p : ℚ) * q₁.1 + q_1 * b₁) * (s_1 * f) -
              ((r_1 : ℚ) * q₁.1 + s_1 * b₁) * (q_1 * f) := by rw [ha1, hb1', ha2, hb2']
          _ = (q₁.1 : ℚ) * f * ((p : ℚ) * s_1 - q_1 * r_1) := by ring
      have hposL : 0 < (q₂.1 : ℚ) * f * (r ^ 2 + m * s ^ 2) := by
        have hrs_pos : 0 < r ^ 2 + m * s ^ 2 := by
          have hn : γ.normSq = r ^ 2 + m * s ^ 2 := by
            rw [hγ_rs, Quaternion.normSq_def']; simp
            have hmQ : (x₀ : ℚ) ^ 2 + y₀ ^ 2 + z₀ ^ 2 = m := by exact_mod_cast hv₀
            linear_combination s ^ 2 * hmQ
          rw [← hn, hγ_norm]
          exact mul_pos (by exact_mod_cast hA1) (inv_pos.mpr (by exact_mod_cast hA2))
        positivity
      have hnegR : (q₁.1 : ℚ) * f * ((p : ℚ) * s_1 - q_1 * r_1) < 0 := by
        have : ((p : ℚ) * s_1 - q_1 * r_1) = -1 := by exact_mod_cast h
        rw [this]
        have : 0 < (q₁.1 : ℚ) * f := mul_pos (by exact_mod_cast hA1) hf_pos
        linarith
      linarith
  -- Finally prove hform using normSq
  have hL_norm : ∀ (q : ℕ × ℤ × ℕ) (hq : q ∈ reducedFormsSet D) (a b : ℤ),
      ((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) + (b : ℍ[ℚ]) * alphaOf m v₀ q).normSq =
      (q.1 : ℚ) * (((q.1 : ℤ) * a ^ 2 + q.2.1 * a * b + (q.2.2 : ℤ) * b ^ 2 : ℤ) : ℚ) := by
    intro q hq a b
    obtain ⟨hαn, _, hαt⟩ := alphaOf_norm_and_sq hv₀ hD hq
    rw [Quaternion.normSq_add, map_mul, map_mul, intCast_q_normSq, intCast_q_normSq, natCast_q_normSq, hαn]
    have hcross : (((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ])) * star ((b : ℍ[ℚ]) * alphaOf m v₀ q)).re =
        (a : ℚ) * (q.1 : ℚ) * (b : ℚ) * ((q.2.1 : ℚ) / 2) := by
      have hprod_re : (((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ])) * star ((b : ℍ[ℚ]) * alphaOf m v₀ q)).re =
          (((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) * (b : ℍ[ℚ])) * star (alphaOf m v₀ q)).re := by
        rw [star_mul, star_intCast_q, mul_intCast_comm (star (alphaOf m v₀ q)) b]
        congr 1
        noncomm_ring
      rw [hprod_re]
      have hre : (star (alphaOf m v₀ q)).re = (q.2.1 : ℚ) / 2 := by
        by_cases hm3 : m % 8 = 3
        · simp [alphaOf, hm3, v₀]
        · have hdisc := hq.2.2.2.2.1; rw [hD, if_neg hm3] at hdisc
          have hBe : (2 : ℤ) ∣ q.2.1 := by
            rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
            · exact Int.dvd_of_emod_eq_zero h
            · obtain ⟨t, ht⟩ := show ∃ t, q.2.1 = 2 * t + 1 from ⟨(q.2.1 - 1)/2, by omega⟩
              have : 4 * ((q.1 : ℤ) * q.2.2 - t * (t + 1) - m) = 1 := by
                rw [ht] at hdisc; push_cast at hdisc; linear_combination hdisc
              omega
          obtain ⟨kb, hkb⟩ := hBe
          simp [alphaOf, hm3, v₀, hkb]
      have ha1 : ((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) * (b : ℍ[ℚ]) * star (alphaOf m v₀ q)).re =
          ((a : ℚ) * (q.1 : ℚ) * (b : ℚ)) * (star (alphaOf m v₀ q)).re := by
        have hq : ((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) * (b : ℍ[ℚ])) = qmk ((a : ℚ) * q.1 * b) 0 0 0 :=
          QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
        rw [hq]; simp
      rw [ha1, hre]
    rw [hcross]; push_cast; ring
  refine sl2_reduced_unique hq₁ hq₂ p q_1 r_1 s_1 hdet1 (fun u v => ?_)
  have hLHS : ((u : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (v : ℍ[ℚ]) * α₂) * γ =
      ((p * u + r_1 * v : ℤ) : ℍ[ℚ]) * (q₁.1 : ℍ[ℚ]) +
      ((q_1 * u + s_1 * v : ℤ) : ℍ[ℚ]) * α₁ := by
    calc ((u : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (v : ℍ[ℚ]) * α₂) * γ
        = (u : ℍ[ℚ]) * ((q₂.1 : ℍ[ℚ]) * γ) + (v : ℍ[ℚ]) * (α₂ * γ) := by noncomm_ring
      _ = (u : ℍ[ℚ]) * ((p : ℍ[ℚ]) * (q₁.1 : ℍ[ℚ]) + (q_1 : ℍ[ℚ]) * α₁) +
          (v : ℍ[ℚ]) * ((r_1 : ℍ[ℚ]) * (q₁.1 : ℍ[ℚ]) + (s_1 : ℍ[ℚ]) * α₁) := by rw [hpq, hrs]
      _ = _ := by
        push_cast
        simp only [mul_add, ← mul_assoc]
        have hc1 : (u : ℍ[ℚ]) * (p : ℍ[ℚ]) = (p : ℍ[ℚ]) * (u : ℍ[ℚ]) := coe_intCast_comm u p
        have hc2 : (u : ℍ[ℚ]) * (q_1 : ℍ[ℚ]) = (q_1 : ℍ[ℚ]) * (u : ℍ[ℚ]) := coe_intCast_comm u q_1
        have hc3 : (v : ℍ[ℚ]) * (r_1 : ℍ[ℚ]) = (r_1 : ℍ[ℚ]) * (v : ℍ[ℚ]) := coe_intCast_comm v r_1
        have hc4 : (v : ℍ[ℚ]) * (s_1 : ℍ[ℚ]) = (s_1 : ℍ[ℚ]) * (v : ℍ[ℚ]) := coe_intCast_comm v s_1
        rw [hc1, hc2, hc3, hc4]
        noncomm_ring
  have hnorms : (((u : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (v : ℍ[ℚ]) * α₂) * γ).normSq =
      ((u : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (v : ℍ[ℚ]) * α₂).normSq * ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) := by
    rw [map_mul, hγ_norm]
  rw [hLHS, hL_norm q₁ hq₁, hL_norm q₂ hq₂] at hnorms
  have hQ : (((q₂.1 : ℤ) * u ^ 2 + q₂.2.1 * u * v + (q₂.2.2 : ℤ) * v ^ 2 : ℤ) : ℚ) =
      (((q₁.1 : ℤ) * (p * u + r_1 * v) ^ 2 + q₁.2.1 * (p * u + r_1 * v) * (q_1 * u + s_1 * v) +
        (q₁.2.2 : ℤ) * (q_1 * u + s_1 * v) ^ 2 : ℤ) : ℚ) := by
    apply mul_left_cancel₀ hA1Q
    calc (q₁.1 : ℚ) * (((q₂.1 : ℤ) * u ^ 2 + q₂.2.1 * u * v + (q₂.2.2 : ℤ) * v ^ 2 : ℤ) : ℚ)
        = (q₂.1 : ℚ) * (((q₂.1 : ℤ) * u ^ 2 + q₂.2.1 * u * v + (q₂.2.2 : ℤ) * v ^ 2 : ℤ) : ℚ) *
          ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) := by field_simp
      _ = _ := hnorms.symm
  exact_mod_cast hQ

/-! ## Part 5: Finite set cardinality & Gauss lower bound -/

private noncomputable def rfFinset (D : ℕ) : Finset (ℕ × ℤ × ℕ) :=
  (Finset.Icc 1 D ×ˢ Finset.Icc (-(D : ℤ)) D ×ˢ Finset.Icc 1 D).filter fun q =>
    q.1 ≤ q.2.2 ∧ q.2.1.natAbs ≤ q.1 ∧
    ((q.2.1.natAbs = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) - q.2.1 ^ 2 = (D : ℤ) ∧
    Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2) = 1

private lemma rfFinset_coe (D : ℕ) :
    (rfFinset D : Set (ℕ × ℤ × ℕ)) = reducedFormsSet D := by
  ext ⟨A, B, C⟩
  simp only [Finset.mem_coe, rfFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    reducedFormsSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hAC, hB, hbd, hdisc, hgcd⟩
    exact ⟨by omega, hAC, hB, hbd, hdisc, hgcd⟩
  · rintro ⟨hA, hAC, hB, hbd, hdisc, hgcd⟩
    have h4 : (4 : ℤ) * (A : ℤ) * (C : ℤ) = (D : ℤ) + B ^ 2 := by linarith
    have hB2 : B ^ 2 ≤ (A : ℤ) ^ 2 := by
      have : (B.natAbs : ℤ) ^ 2 ≤ (A : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hB 2
      simpa [Int.natCast_natAbs, sq_abs] using this
    have hA2 : (A : ℤ) ^ 2 ≤ (A : ℤ) * (C : ℤ) := by
      have : (A : ℤ) ≤ C := by exact_mod_cast hAC
      nlinarith
    have hAC_D : 3 * (A : ℤ) * (C : ℤ) ≤ D := by linarith
    have hA_le_D : A ≤ D := by
      have : (A : ℤ) ≤ 3 * (A : ℤ) * (C : ℤ) := by
        have hC1 : (1 : ℤ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
        nlinarith
      exact_mod_cast le_trans this hAC_D
    have hC_le_D : C ≤ D := by
      have : (C : ℤ) ≤ 3 * (A : ℤ) * (C : ℤ) := by
        have hA1 : (1 : ℤ) ≤ A := by exact_mod_cast hA
        nlinarith
      exact_mod_cast le_trans this hAC_D
    have hB_abs : -(D : ℤ) ≤ B ∧ B ≤ D := abs_le.mp (by
      have : (B.natAbs : ℤ) ≤ D := by exact_mod_cast le_trans hB hA_le_D
      simpa [Int.natCast_natAbs] using this)
    exact ⟨⟨⟨hA, hA_le_D⟩, hB_abs, ⟨by omega, hC_le_D⟩⟩, hAC, hB, hbd, hdisc, hgcd⟩

private noncomputable def srFinset (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter fun t =>
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (m : ℤ) ∧
    Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1

private lemma srFinset_coe (m : ℕ) :
    (srFinset m : Set (ℤ × ℤ × ℤ)) = signedRepsSet m := by
  ext ⟨x, y, z⟩
  simp only [Finset.mem_coe, srFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    signedRepsSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hx : -(m : ℤ) ≤ x ∧ x ≤ m := abs_le.mp (by
      have : x ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hsq : |x| ≤ m := by
        by_contra! h
        have h1' : (m : ℤ) + 1 ≤ |x| := by
          have : |x| = (x.natAbs : ℤ) := (Int.natCast_natAbs x).symm
          omega
        nlinarith [sq_abs x]
      exact hsq)
    have hy : -(m : ℤ) ≤ y ∧ y ≤ m := abs_le.mp (by
      have : y ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg x, sq_nonneg z]
      by_contra! h
      have h1' : (m : ℤ) + 1 ≤ |y| := by
        have : |y| = (y.natAbs : ℤ) := (Int.natCast_natAbs y).symm
        omega
      nlinarith [sq_abs y])
    have hz : -(m : ℤ) ≤ z ∧ z ≤ m := abs_le.mp (by
      have : z ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg x, sq_nonneg y]
      by_contra! h
      have h1' : (m : ℤ) + 1 ≤ |z| := by
        have : |z| = (z.natAbs : ℤ) := (Int.natCast_natAbs z).symm
        omega
      nlinarith [sq_abs z])
    exact ⟨⟨hx, hy, hz⟩, h1, h2⟩

private lemma conj_u12_signedReps {m : ℕ} (i : Fin 12) {x y z : ℤ}
    (h : (x, y, z) ∈ signedRepsSet m) :
    ∃ x' y' z' : ℤ, u12Q i * qmk 0 x y z * star (u12Q i) = qmk 0 x' y' z' ∧
      (x', y', z') ∈ signedRepsSet m := by
  have hwH := u12Q_isHurwitz i
  have hwn := u12Q_normSq i
  let v' := u12Q i * qmk 0 x y z * star (u12Q i)
  have hv'H : IsHurwitz v' := isHurwitz_mul (isHurwitz_mul hwH (isHurwitz_of_int_coords 0 x y z))
    (isHurwitz_star hwH)
  have hv're : v'.re = 0 := by
    have hv0_star : star (qmk 0 x y z) = -(qmk 0 x y z) := Quaternion.star_eq_neg.mpr rfl
    have hst : star v' = -v' := by
      dsimp [v']; simp only [star_mul, star_star, hv0_star]; noncomm_ring
    exact Quaternion.star_eq_neg.mp hst
  rcases hv'H with ⟨a, b, c, d, hv'eq⟩
  have ha0 : (a : ℚ) + (d : ℚ) / 2 = 0 := by
    have := congrArg (fun t : ℍ[ℚ] => t.re) hv'eq; rw [hv're] at this; exact this.symm
  have hd_even : 2 ∣ d := by
    have : 2 * a + d = 0 := by exact_mod_cast show (2 * a + d : ℚ) = 0 by linarith
    exact ⟨-a, by omega⟩
  obtain ⟨kd, rfl⟩ := hd_even
  refine ⟨b + kd, c + kd, kd, ?_, ?_⟩
  · refine q_ext hv're ?_ ?_ ?_ <;> change _ = _ <;> [rw [show (u12Q i * qmk 0 x y z * star (u12Q i)).imI = v'.imI from rfl, hv'eq];
      rw [show (u12Q i * qmk 0 x y z * star (u12Q i)).imJ = v'.imJ from rfl, hv'eq];
      rw [show (u12Q i * qmk 0 x y z * star (u12Q i)).imK = v'.imK from rfl, hv'eq]] <;> push_cast <;> ring
  · have hv'n : v'.normSq = m := by
      dsimp [v']; rw [map_mul, map_mul, Quaternion.normSq_star, hwn, one_mul, mul_one,
        Quaternion.normSq_def']
      simp; exact_mod_cast h.1
    have hv'eq' : v' = qmk 0 (b + kd) (c + kd) kd :=
      q_ext hv're (by rw [hv'eq]; push_cast; ring) (by rw [hv'eq]; push_cast; ring)
        (by rw [hv'eq]; push_cast; ring)
    refine ⟨?_, ?_⟩
    · rw [hv'eq', Quaternion.normSq_def'] at hv'n; simp at hv'n; exact_mod_cast hv'n
    · -- Primitivity preserved because (b+kd, c+kd, kd) conjugates back via star(u12Q i)!
      by_contra hgne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgne
      have hpx : (p : ℤ) ∣ b + kd := Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))
      have hpy : (p : ℤ) ∣ c + kd := Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
      have hpz : (p : ℤ) ∣ kd := Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
      obtain ⟨ax, hax⟩ := hpx; obtain ⟨ay, hay⟩ := hpy; obtain ⟨az, haz⟩ := hpz
      have hback : qmk 0 x y z = (p : ℍ[ℚ]) * (star (u12Q i) * qmk 0 ax ay az * u12Q i) := by
        have hwi : star (u12Q i) * u12Q i = 1 := by rw [Quaternion.star_mul_self, hwn]; rfl
        calc qmk 0 x y z = (star (u12Q i) * u12Q i) * qmk 0 x y z * (star (u12Q i) * u12Q i) := by
              rw [hwi]; noncomm_ring
          _ = star (u12Q i) * v' * u12Q i := by dsimp [v']; noncomm_ring
          _ = star (u12Q i) * ((p : ℍ[ℚ]) * qmk 0 ax ay az) * u12Q i := by
            have hx' : (b : ℚ) + (kd : ℚ) = (p : ℚ) * ax := by exact_mod_cast hax
            have hy' : (c : ℚ) + (kd : ℚ) = (p : ℚ) * ay := by exact_mod_cast hay
            have hz' : (kd : ℚ) = (p : ℚ) * az := by exact_mod_cast haz
            rw [hv'eq']; congr 2
            refine q_ext ?_ ?_ ?_ ?_ <;> simp <;> [exact hx'; exact hy'; exact hz']
          _ = _ := by
            rw [← mul_assoc (star (u12Q i)) (p : ℍ[ℚ]), mul_natCast_comm (star (u12Q i)) p]; noncomm_ring
      have hbackH : IsHurwitz (star (u12Q i) * qmk 0 ax ay az * u12Q i) :=
        isHurwitz_mul (isHurwitz_mul (isHurwitz_star hwH) (isHurwitz_of_int_coords 0 ax ay az)) hwH
      rcases hbackH with ⟨ux, uy, uz, uw, hueq⟩
      have h1 := congrArg (fun t : ℍ[ℚ] => t.imI) hback
      have h2 := congrArg (fun t : ℍ[ℚ] => t.imJ) hback
      have h3 := congrArg (fun t : ℍ[ℚ] => t.imK) hback
      have h0 := congrArg (fun t : ℍ[ℚ] => t.re) hback
      rw [hueq] at h0 h1 h2 h3
      simp only [q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul, Quaternion.re_natCast,
        Quaternion.imI_natCast, Quaternion.imJ_natCast, Quaternion.imK_natCast,
        zero_mul, add_zero, sub_zero] at h0 h1 h2 h3
      have huw : 2 * ux + uw = 0 := by
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have : (p : ℚ) * ((ux : ℚ) + (uw : ℚ) / 2) = 0 := by linarith
        have : (ux : ℚ) + (uw : ℚ) / 2 = 0 := (mul_eq_zero.mp this).resolve_left hp0
        exact_mod_cast show (2 * ux + uw : ℚ) = 0 by linarith
      have huw2 : 2 ∣ uw := ⟨-ux, by omega⟩
      obtain ⟨kuw, rfl⟩ := huw2
      push_cast at h1 h2 h3
      have hdx : (p : ℤ) ∣ x := ⟨uy + kuw, by exact_mod_cast (by linarith : (x : ℚ) = (p : ℚ) * ((uy : ℚ) + kuw))⟩
      have hdy : (p : ℤ) ∣ y := ⟨uz + kuw, by exact_mod_cast (by linarith : (y : ℚ) = (p : ℚ) * ((uz : ℚ) + kuw))⟩
      have hdz : (p : ℤ) ∣ z := ⟨kuw, by exact_mod_cast (by linarith : (z : ℚ) = (p : ℚ) * (kuw : ℚ))⟩
      have hpg := Nat.dvd_gcd (Int.natCast_dvd.mp hdx)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hdy) (Int.natCast_dvd.mp hdz))
      rw [h.2] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)

theorem gauss_lower_bound :
    ∀ m : ℕ, 3 < m → ¬ 4 ∣ m → m % 8 ≠ 7 →
      (if m % 8 = 3 then 24 else 12) *
        (reducedFormsSet (if m % 8 = 3 then m else 4 * m)).ncard ≤ (signedRepsSet m).ncard := by
  classical
  intro m hm h4 h7
  set D : ℕ := if m % 8 = 3 then m else 4 * m
  rw [← rfFinset_coe D, ← srFinset_coe m, Set.ncard_coe_finset, Set.ncard_coe_finset]
  obtain ⟨x₀, y₀, z₀, hv₀, hgcd⟩ := primitive_three_squares hm h4 h7
  let v₀ : ℍ[ℚ] := qmk 0 x₀ y₀ z₀
  have hrep : ∀ q : ℕ × ℤ × ℕ, q ∈ rfFinset D → ∃ r : IdealRep m v₀ q, True := fun q hq =>
    build_idealRep (by omega) h4 h7 rfl hv₀ hgcd (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq)
  choose rep _ using fun q (hq : q ∈ rfFinset D) => hrep q hq
  -- Define vector map from rfFinset D × Fin 12 (× Bool)
  let rotVec (v : ℤ × ℤ × ℤ) (i : Fin 12) : ℤ × ℤ × ℤ :=
    let res := u12Q i * qmk 0 v.1 v.2.1 v.2.2 * star (u12Q i)
    (⌊res.imI⌋, ⌊res.imJ⌋, ⌊res.imK⌋)
  have hrotVec_spec : ∀ (v : ℤ × ℤ × ℤ) (hv : v ∈ signedRepsSet m) (i : Fin 12),
      u12Q i * qmk 0 v.1 v.2.1 v.2.2 * star (u12Q i) =
        qmk 0 (rotVec v i).1 (rotVec v i).2.1 (rotVec v i).2.2 ∧
      rotVec v i ∈ signedRepsSet m := by
    intro v hv i
    obtain ⟨x', y', z', heq, hmem⟩ := conj_u12_signedReps i hv
    have hi1 : (u12Q i * qmk 0 v.1 v.2.1 v.2.2 * star (u12Q i)).imI = x' := by rw [heq]
    have hi2 : (u12Q i * qmk 0 v.1 v.2.1 v.2.2 * star (u12Q i)).imJ = y' := by rw [heq]
    have hi3 : (u12Q i * qmk 0 v.1 v.2.1 v.2.2 * star (u12Q i)).imK = z' := by rw [heq]
    have hrv : rotVec v i = (x', y', z') := by
      dsimp only [rotVec]
      rw [hi1, hi2, hi3, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast]
    rw [hrv]
    exact ⟨heq, hmem⟩
  by_cases hm3 : m % 8 = 3
  · rw [if_pos hm3]
    let f : ({q : ℕ × ℤ × ℕ // q ∈ rfFinset D} × Fin 12 × Bool) → ℤ × ℤ × ℤ :=
      fun p =>
        let r := rep p.1.1 p.1.2
        let rv := rotVec (r.vx, r.vy, r.vz) p.2.1
        if p.2.2 then rv else (-rv.1, -rv.2.1, -rv.2.2)
    have hf_mem : ∀ p, f p ∈ srFinset m := by
      intro ⟨⟨q, hq⟩, i, b⟩
      rw [← Finset.mem_coe, srFinset_coe]
      obtain ⟨_, hmem⟩ := hrotVec_spec _ (rep q hq).v_mem i
      dsimp [f]
      split_ifs
      · exact hmem
      · refine ⟨by simpa using hmem.1, by simpa [Int.natAbs_neg] using hmem.2⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨q₁, hq₁⟩, i₁, b₁⟩ ⟨⟨q₂, hq₂⟩, i₂, b₂⟩ heq
      dsimp [f] at heq
      set r₁ := rep q₁ hq₁; set r₂ := rep q₂ hq₂
      obtain ⟨heq1, hmem1⟩ := hrotVec_spec (r₁.vx, r₁.vy, r₁.vz) r₁.v_mem i₁
      obtain ⟨heq2, hmem2⟩ := hrotVec_spec (r₂.vx, r₂.vy, r₂.vz) r₂.v_mem i₂
      set rv₁ := rotVec (r₁.vx, r₁.vy, r₁.vz) i₁
      set rv₂ := rotVec (r₂.vx, r₂.vy, r₂.vz) i₂
      have hodd0 := mod8_3_odd_coords hm3 hv₀
      have hsum_mod4 : ∀ (q : ℕ × ℤ × ℕ) (hq : q ∈ rfFinset D) (i : Fin 12),
          let r := rep q hq
          let rv := rotVec (r.vx, r.vy, r.vz) i
          (rv.1 + rv.2.1 + rv.2.2) % 4 = (x₀ + y₀ + z₀) % 4 := by
        intro q hq i
        dsimp
        set r := rep q hq
        obtain ⟨heqr, _⟩ := hrotVec_spec (r.vx, r.vy, r.vz) r.v_mem i
        have hq_mem : q ∈ reducedFormsSet D := by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq
        have hAodd : q.1 % 2 = 1 := by
          have := not_four_dvd_AC h4 h7 rfl hq_mem
          have hdisc := hq_mem.2.2.2.2.1
          change (4 : ℤ) * q.1 * q.2.2 - q.2.1 ^ 2 = D at hdisc
          dsimp [D] at hdisc; rw [if_pos hm3] at hdisc
          rcases Nat.even_or_odd q.1 with he | ho
          · exfalso
            obtain ⟨u, hu⟩ := he
            have hB : q.2.1 ^ 2 % 4 = 0 ∨ q.2.1 ^ 2 % 4 = 1 := by
              rcases Int.emod_two_eq_zero_or_one q.2.1 with h0 | h1
              · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
                have h0' : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
                rw [hk, h0']; left; omega
              · obtain ⟨k, hk⟩ := show ∃ k, q.2.1 = 2 * k + 1 from ⟨(q.2.1-1)/2, by omega⟩
                have h1' : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
                rw [hk, h1']; right; omega
            have hB_mod8 := sq_mod8 q.2.1
            have h2u : (q.1 : ℤ) = 2 * (u : ℤ) := by omega
            set Qp : ℤ := (u : ℤ) * (q.2.2 : ℤ)
            have hQp : (4 : ℤ) * q.1 * q.2.2 = 8 * Qp := by rw [h2u]; ring
            set Bsq : ℤ := q.2.1 ^ 2
            have hm8 : (m : ℤ) % 8 = 3 := by exact_mod_cast hm3
            rcases hB_mod8 with h0 | h1 | h4' <;> omega
          · exact Nat.odd_iff.mp ho
        have hm3_1 := mod4_sum_inv r.gH r.normG hAodd hodd0.1 hodd0.2.1 hodd0.2.2 r.v_eq
        have hr_odd := mod8_3_odd_coords hm3 r.v_mem.1
        have hm3_2 := mod4_sum_inv (u12Q_isHurwitz i) (u12Q_normSq i) (by decide)
          hr_odd.1 hr_odd.2.1 hr_odd.2.2 (by rw [Nat.cast_one, one_smul]; exact heqr)
        rw [hm3_2, hm3_1]
      have hs1 := hsum_mod4 q₁ hq₁ i₁
      have hs2 := hsum_mod4 q₂ hq₂ i₂
      have hs0_odd : (x₀ + y₀ + z₀) % 2 = 1 := by omega
      have hb_eq : b₁ = b₂ := by
        by_contra hbne
        cases b₁ <;> cases b₂
        · exact hbne rfl
        · rw [if_neg (by decide), if_pos rfl] at heq
          have e1 := congrArg Prod.fst heq
          have e2 := congrArg (fun p => p.2.1) heq
          have e3 := congrArg (fun p => p.2.2) heq
          dsimp at e1 e2 e3
          set S0 := x₀ + y₀ + z₀
          set S1 := rv₁.1 + rv₁.2.1 + rv₁.2.2
          set S2 := rv₂.1 + rv₂.2.1 + rv₂.2.2
          have hS1 : S1 % 4 = S0 % 4 := by simpa [r₁, rv₁, S1, S0] using hs1
          have hS2 : S2 % 4 = S0 % 4 := by simpa [r₂, rv₂, S2, S0] using hs2
          have hS : S1 = -S2 := by dsimp [S1, S2]; omega
          omega
        · rw [if_pos rfl, if_neg (by decide)] at heq
          have e1 := congrArg Prod.fst heq
          have e2 := congrArg (fun p => p.2.1) heq
          have e3 := congrArg (fun p => p.2.2) heq
          dsimp at e1 e2 e3
          set S0 := x₀ + y₀ + z₀
          set S1 := rv₁.1 + rv₁.2.1 + rv₁.2.2
          set S2 := rv₂.1 + rv₂.2.1 + rv₂.2.2
          have hS1 : S1 % 4 = S0 % 4 := by simpa [r₁, rv₁, S1, S0] using hs1
          have hS2 : S2 % 4 = S0 % 4 := by simpa [r₂, rv₂, S2, S0] using hs2
          have hS : S1 = -S2 := by dsimp [S1, S2]; omega
          omega
        · exact hbne rfl
      subst hb_eq
      have hrv_eq : rv₁ = rv₂ := by
        cases b₁
        · rw [if_neg (by decide), if_neg (by decide)] at heq
          have e1 := congrArg Prod.fst heq
          have e2 := congrArg (fun p => p.2.1) heq
          have e3 := congrArg (fun p => p.2.2) heq
          dsimp at e1 e2 e3
          ext <;> omega
        · simpa using heq
      have hq_eq_vec : u12Q i₁ * qmk 0 r₁.vx r₁.vy r₁.vz * star (u12Q i₁) =
          u12Q i₂ * qmk 0 r₂.vx r₂.vy r₂.vz * star (u12Q i₂) := by
        rw [heq1, heq2, hrv_eq]
      let w := star (u12Q i₂) * u12Q i₁
      have hwH : IsHurwitz w := isHurwitz_mul (isHurwitz_star (u12Q_isHurwitz i₂)) (u12Q_isHurwitz i₁)
      have hwn : w.normSq = 1 := by
        dsimp [w]; rw [map_mul, Quaternion.normSq_star, u12Q_normSq, u12Q_normSq, mul_one]
      have horb : w * qmk 0 r₁.vx r₁.vy r₁.vz * star w = qmk 0 r₂.vx r₂.vy r₂.vz := by
        have hwi2 : star (u12Q i₂) * u12Q i₂ = 1 := by rw [Quaternion.star_mul_self, u12Q_normSq]; rfl
        have hi2w : u12Q i₂ * star (u12Q i₂) = 1 := by rw [Quaternion.self_mul_star, u12Q_normSq]; rfl
        calc w * qmk 0 r₁.vx r₁.vy r₁.vz * star w
            = star (u12Q i₂) * (u12Q i₁ * qmk 0 r₁.vx r₁.vy r₁.vz * star (u12Q i₁)) * u12Q i₂ := by
              dsimp [w]; rw [star_mul, star_star]; noncomm_ring
          _ = star (u12Q i₂) * (u12Q i₂ * qmk 0 r₂.vx r₂.vy r₂.vz * star (u12Q i₂)) * u12Q i₂ := by
              rw [hq_eq_vec]
          _ = (star (u12Q i₂) * u12Q i₂) * qmk 0 r₂.vx r₂.vy r₂.vz * (star (u12Q i₂) * u12Q i₂) := by
              noncomm_ring
          _ = qmk 0 r₂.vx r₂.vy r₂.vz := by rw [hwi2, one_mul, mul_one]
      have hqeq : q₁ = q₂ := sl2_equiv_of_orbits (by omega) h4 h7 rfl hv₀ hgcd
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₁)
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₂) r₁ r₂ hwH hwn horb
      subst hqeq
      have hieq : i₁ = i₂ := orbit_inj_of_gt_three hm r₁.v_mem.1 r₁.v_mem.2 hq_eq_vec
      subst hieq
      rfl
    have hcard := Fintype.card_le_of_injective (fun p => ⟨f p, hf_mem p⟩ : _ → {x // x ∈ srFinset m})
      (fun a b h => hf_inj (congrArg Subtype.val h))
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
    linarith
  · rw [if_neg hm3]
    let f : ({q : ℕ × ℤ × ℕ // q ∈ rfFinset D} × Fin 12) → ℤ × ℤ × ℤ :=
      fun p => rotVec ((rep p.1.1 p.1.2).vx, (rep p.1.1 p.1.2).vy, (rep p.1.1 p.1.2).vz) p.2
    have hf_mem : ∀ p, f p ∈ srFinset m := by
      intro ⟨⟨q, hq⟩, i⟩
      rw [← Finset.mem_coe, srFinset_coe]
      exact (hrotVec_spec _ (rep q hq).v_mem i).2
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨q₁, hq₁⟩, i₁⟩ ⟨⟨q₂, hq₂⟩, i₂⟩ heq
      dsimp [f] at heq
      set r₁ := rep q₁ hq₁; set r₂ := rep q₂ hq₂
      obtain ⟨heq1, _⟩ := hrotVec_spec (r₁.vx, r₁.vy, r₁.vz) r₁.v_mem i₁
      obtain ⟨heq2, _⟩ := hrotVec_spec (r₂.vx, r₂.vy, r₂.vz) r₂.v_mem i₂
      have hq_eq_vec : u12Q i₁ * qmk 0 r₁.vx r₁.vy r₁.vz * star (u12Q i₁) =
          u12Q i₂ * qmk 0 r₂.vx r₂.vy r₂.vz * star (u12Q i₂) := by
        rw [heq1, heq2, heq]
      let w := star (u12Q i₂) * u12Q i₁
      have hwH : IsHurwitz w := isHurwitz_mul (isHurwitz_star (u12Q_isHurwitz i₂)) (u12Q_isHurwitz i₁)
      have hwn : w.normSq = 1 := by
        dsimp [w]; rw [map_mul, Quaternion.normSq_star, u12Q_normSq, u12Q_normSq, mul_one]
      have horb : w * qmk 0 r₁.vx r₁.vy r₁.vz * star w = qmk 0 r₂.vx r₂.vy r₂.vz := by
        have hwi2 : star (u12Q i₂) * u12Q i₂ = 1 := by rw [Quaternion.star_mul_self, u12Q_normSq]; rfl
        calc w * qmk 0 r₁.vx r₁.vy r₁.vz * star w
            = star (u12Q i₂) * (u12Q i₁ * qmk 0 r₁.vx r₁.vy r₁.vz * star (u12Q i₁)) * u12Q i₂ := by
              dsimp [w]; rw [star_mul, star_star]; noncomm_ring
          _ = star (u12Q i₂) * (u12Q i₂ * qmk 0 r₂.vx r₂.vy r₂.vz * star (u12Q i₂)) * u12Q i₂ := by
              rw [hq_eq_vec]
          _ = (star (u12Q i₂) * u12Q i₂) * qmk 0 r₂.vx r₂.vy r₂.vz * (star (u12Q i₂) * u12Q i₂) := by
              noncomm_ring
          _ = qmk 0 r₂.vx r₂.vy r₂.vz := by rw [hwi2, one_mul, mul_one]
      have hqeq : q₁ = q₂ := sl2_equiv_of_orbits (by omega) h4 h7 rfl hv₀ hgcd
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₁)
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₂) r₁ r₂ hwH hwn horb
      subst hqeq
      have hieq : i₁ = i₂ := orbit_inj_of_gt_three hm r₁.v_mem.1 r₁.v_mem.2 hq_eq_vec
      subst hieq
      rfl
    have hcard := Fintype.card_le_of_injective (fun p => ⟨f p, hf_mem p⟩ : _ → {x // x ∈ srFinset m})
      (fun a b h => hf_inj (congrArg Subtype.val h))
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hcard
    linarith

end GaussLowerBound

theorem OMA.solution : OMA.R_oeis_a095811_R1_H2_R1.H1 := by
  exact GaussLowerBound.gauss_lower_bound
