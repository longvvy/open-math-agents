import OMAReductions.R_mse_95119_R1_H1_R1
import Mathlib

-- Proof of mse-95119.R1.H1.R1.H3
-- Credit: @longvvy

/-!
Proof of `mse-95119.R1.H1.R1.H3`: for any prime `p` with `p % 4 = 1`, `p % 5 = 2`, and `i : ZMod p`
with `i^2 = -1` and `(-1 - 2 * i)^(p / 2) = -1`, we have `(5 : ZMod p)^(p / 4) = i`.

Working in the commutative ring `AdjoinRoot (X^4 + X^3 + X^2 + X + 1 : Polynomial (ZMod p))`
of characteristic `p` (with root `ζ` satisfying `ζ^5 = 1`), form the quadratic and quartic
Gauss sums `g = ζ - ζ^2 - ζ^3 + ζ^4` and `G = ζ + i*ζ^2 - i*ζ^3 - ζ^4`, together with
`G' = ζ^4 - i*ζ^3 + i*ζ^2 - ζ`. Direct polynomial identities yield `G * G' = 5`, `g^2 = 5`,
and `G^2 = (-1 - 2*i) * g`, hence `G^4 = (-1 - 2*i)^2 * 5`. By Frobenius in characteristic `p`
(using `i^p = i` and `ζ^p = ζ^2`), `G^p = (-i) * G`. Comparing with
`G^p = G * (G^4)^(p/4) = G * (-1 - 2*i)^(p/2) * 5^(p/4) = G * (-5^(p/4))` and cancelling the
unit `G` (via `G' * G = 5 ≠ 0`) gives `5^(p/4) = i`.
-/

open Polynomial

theorem OMA.solution : OMA.R_mse_95119_R1_H1_R1.H3 := by
  intro p hp hp4 hp5 i hi hquad
  have : Fact p.Prime := ⟨hp⟩
  let Φ : Polynomial (ZMod p) := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  have hΦ_deg : Φ.natDegree = 4 := by
    have h1 : (X ^ 4 : Polynomial (ZMod p)).natDegree = 4 := natDegree_X_pow 4
    have h2 : (X ^ 3 + X ^ 2 + X + 1 : Polynomial (ZMod p)).natDegree ≤ 3 := by
      refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · exact natDegree_X_pow_le 3
      · exact le_trans (natDegree_X_pow_le 2) (by decide)
    have hΦ' : Φ = X ^ 4 + (X ^ 3 + X ^ 2 + X + 1) := by simp [Φ, add_assoc]
    rw [hΦ', natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  let ι : ZMod p →+* AdjoinRoot Φ := AdjoinRoot.of Φ
  let ζ : AdjoinRoot Φ := AdjoinRoot.root Φ
  have hι_inj : Function.Injective ι := by
    intro a b hab
    by_contra hne
    have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
    have h0 : AdjoinRoot.mk Φ (C (a - b)) = 0 := by
      change ι (a - b) = 0
      rw [map_sub, hab, sub_self]
    have hdvd : Φ ∣ C (a - b) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hle : Φ.natDegree ≤ (C (a - b)).natDegree :=
      natDegree_le_of_dvd hdvd (C_ne_zero.mpr hsub_ne)
    rw [hΦ_deg, natDegree_C] at hle
    omega
  have : CharP (AdjoinRoot Φ) p := charP_of_injective_ringHom hι_inj p
  have hζ_root : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hr := AdjoinRoot.eval₂_root Φ
    simpa [Φ, ζ, ι, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using hr
  have hζ5 : ζ ^ 5 = 1 := by
    have : ζ ^ 5 - 1 = (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) := by ring
    rw [hζ_root, mul_zero] at this
    exact sub_eq_zero.mp this
  have hζ6 : ζ ^ 6 = ζ := by
    calc ζ ^ 6 = ζ ^ 5 * ζ := by ring
      _ = 1 * ζ := by rw [hζ5]
      _ = ζ := one_mul _
  have hζ7 : ζ ^ 7 = ζ ^ 2 := by
    calc ζ ^ 7 = ζ ^ 5 * ζ ^ 2 := by ring
      _ = 1 * ζ ^ 2 := by rw [hζ5]
      _ = ζ ^ 2 := one_mul _
  have hζ8 : ζ ^ 8 = ζ ^ 3 := by
    calc ζ ^ 8 = ζ ^ 5 * ζ ^ 3 := by ring
      _ = 1 * ζ ^ 3 := by rw [hζ5]
      _ = ζ ^ 3 := one_mul _
  have hiR : ι i ^ 2 = -1 := by
    rw [← map_pow, hi, map_neg, map_one]
  have h5 : (5 : AdjoinRoot Φ) = ι 5 := (map_ofNat ι 5).symm
  let g : AdjoinRoot Φ := ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4
  let G : AdjoinRoot Φ := ζ + ι i * ζ ^ 2 - ι i * ζ ^ 3 - ζ ^ 4
  let G' : AdjoinRoot Φ := ζ ^ 4 - ι i * ζ ^ 3 + ι i * ζ ^ 2 - ζ
  have hGG' : G * G' = ι 5 := by
    rw [← h5]
    have hraw : G * G' =
        -ζ ^ 2 + ζ ^ 4 * ι i ^ 2 + ζ ^ 5 * 2 - ζ ^ 5 * ι i ^ 2 * 2 + ζ ^ 6 * ι i ^ 2 - ζ ^ 8 := by
      dsimp only [G, G']; ring
    rw [hraw, hζ8, hζ6, hζ5, hiR]
    linear_combination -hζ_root
  have hg2 : g ^ 2 = ι 5 := by
    rw [← h5]
    have hexp : g ^ 2 = ζ ^ 8 - 2 * ζ ^ 7 - ζ ^ 6 + 4 * ζ ^ 5 - ζ ^ 4 - 2 * ζ ^ 3 + ζ ^ 2 := by
      dsimp only [g]; ring
    rw [hexp, hζ8, hζ7, hζ6, hζ5]
    linear_combination -hζ_root
  have hG2 : G ^ 2 = ι (-1 - 2 * i) * g := by
    have hcoef : ι (-1 - 2 * i) = -1 - 2 * ι i := by
      rw [map_sub, map_neg, map_one, map_mul, map_ofNat]
    rw [hcoef]
    have hexp : G ^ 2 =
        ζ ^ 8 + 2 * ι i * ζ ^ 7 + (ι i ^ 2 - 2 * ι i) * ζ ^ 6 +
        (-2 - 2 * ι i ^ 2) * ζ ^ 5 + (ι i ^ 2 - 2 * ι i) * ζ ^ 4 +
        2 * ι i * ζ ^ 3 + ζ ^ 2 := by
      dsimp only [G]; ring
    rw [hexp, hζ8, hζ7, hζ6, hζ5, hiR]
    dsimp only [g]
    ring
  have hG4 : G ^ 4 = ι ((-1 - 2 * i) ^ 2 * 5) := by
    calc
      G ^ 4 = (G ^ 2) ^ 2 := by ring
      _ = (ι (-1 - 2 * i) * g) ^ 2 := by rw [hG2]
      _ = ι (-1 - 2 * i) ^ 2 * g ^ 2 := by ring
      _ = ι (-1 - 2 * i) ^ 2 * ι 5 := by rw [hg2]
      _ = ι ((-1 - 2 * i) ^ 2 * 5) := by rw [← map_pow, ← map_mul]
  have hζp : ζ ^ p = ζ ^ 2 := by
    have hp_eq : p = 5 * (p / 5) + 2 := by omega
    have hpow : ζ ^ p = ζ ^ (5 * (p / 5) + 2) := congrArg (ζ ^ ·) hp_eq
    rw [hpow, pow_add, pow_mul, hζ5, one_pow, one_mul]
  have hζ2p : (ζ ^ 2) ^ p = ζ ^ 4 := by
    rw [← pow_mul, mul_comm 2 p, pow_mul, hζp]; ring
  have hζ3p : (ζ ^ 3) ^ p = ζ := by
    rw [← pow_mul, mul_comm 3 p, pow_mul, hζp]
    calc (ζ ^ 2) ^ 3 = ζ ^ 6 := by ring
      _ = ζ := hζ6
  have hζ4p : (ζ ^ 4) ^ p = ζ ^ 3 := by
    rw [← pow_mul, mul_comm 4 p, pow_mul, hζp]
    calc (ζ ^ 2) ^ 4 = ζ ^ 8 := by ring
      _ = ζ ^ 3 := hζ8
  have hip : ι i ^ p = ι i := by
    have hp_eq : p = 4 * (p / 4) + 1 := by omega
    have hi4 : ι i ^ 4 = 1 := by
      calc
        ι i ^ 4 = (ι i ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hiR]
        _ = 1 := by ring
    have hpow : ι i ^ p = ι i ^ (4 * (p / 4) + 1) := congrArg (ι i ^ ·) hp_eq
    rw [hpow, pow_add, pow_mul, hi4, one_pow, one_mul, pow_one]
  have hneg1p : (-1 : AdjoinRoot Φ) ^ p = -1 := by
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    exact hp_odd.neg_one_pow
  have hGp_frob : G ^ p = ι (-i) * G := by
    have hG_sum : G = ζ + ι i * ζ ^ 2 + (-1) * (ι i * ζ ^ 3) + (-1) * ζ ^ 4 := by
      dsimp only [G]; ring
    rw [hG_sum, add_pow_char, add_pow_char, add_pow_char,
      mul_pow, mul_pow, mul_pow, mul_pow, hneg1p, hip, hζp, hζ2p, hζ3p, hζ4p]
    have hneg_i : ι (-i) = -ι i := map_neg ι i
    rw [hneg_i]
    linear_combination (ζ ^ 2 - ζ ^ 3) * hiR
  have hGp_pow : G ^ p = G * ι (-(5 : ZMod p) ^ (p / 4)) := by
    have hp_eq : p = 1 + 4 * (p / 4) := by omega
    have h24 : 2 * (p / 4) = p / 2 := by omega
    have hpow : G ^ p = G ^ (1 + 4 * (p / 4)) := congrArg (G ^ ·) hp_eq
    calc
      G ^ p = G ^ (1 + 4 * (p / 4)) := hpow
      _ = G * (G ^ 4) ^ (p / 4) := by rw [pow_add, pow_one, pow_mul]
      _ = G * (ι ((-1 - 2 * i) ^ 2 * 5)) ^ (p / 4) := by rw [hG4]
      _ = G * ι (((-1 - 2 * i) ^ 2 * 5) ^ (p / 4)) := by rw [← map_pow]
      _ = G * ι ((-1 - 2 * i) ^ (2 * (p / 4)) * 5 ^ (p / 4)) := by
            rw [mul_pow, ← pow_mul]
      _ = G * ι ((-1 - 2 * i) ^ (p / 2) * 5 ^ (p / 4)) := by rw [h24]
      _ = G * ι (-(5 : ZMod p) ^ (p / 4)) := by rw [hquad, neg_one_mul]
  have hEq : G * ι (-(5 : ZMod p) ^ (p / 4)) = G * ι (-i) := by
    rw [← hGp_pow, hGp_frob, mul_comm]
  have hmul : ι (5 * (-(5 : ZMod p) ^ (p / 4))) = ι (5 * (-i)) := by
    have h1 : G' * (G * ι (-(5 : ZMod p) ^ (p / 4))) = G' * (G * ι (-i)) :=
      congrArg (G' * ·) hEq
    rw [← mul_assoc, ← mul_assoc, mul_comm G' G, hGG', ← map_mul, ← map_mul] at h1
    exact h1
  have hz : (5 : ZMod p) * (-(5 : ZMod p) ^ (p / 4)) = (5 : ZMod p) * (-i) := hι_inj hmul
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h50
    have hdvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h50
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hneg_eq : -(5 : ZMod p) ^ (p / 4) = -i := mul_left_cancel₀ h5ne hz
  exact neg_inj.mp hneg_eq
