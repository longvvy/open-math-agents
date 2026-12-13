-- Credit: @longvvy
import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
Bang–Zsigmondy primitive prime divisor of `1 + q^e` for an odd prime `q` and `e ≥ 2`:
evaluating `Φ_{2e}` at `q` gives a divisor of `1 + q^e ∣ 2 * n` whose absolute value
strictly exceeds every prime divisor of `2 * e`, hence admits an odd prime divisor `r ∣ n`
with `orderOf (q : ZMod r) = 2 * e ∣ r - 1`.
-/

namespace Erdos1052BangZsig

open Polynomial

/- ### Unitary perfect product identity -/

private def unitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Icc 1 n | d ∣ n ∧ d.Coprime (n / d)}

private lemma sum_unitaryDivisors_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ d ∈ unitaryDivisors n, d = 2 * n := by
  have hpos : 0 < n := hn.2
  have hn_notin : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hunion : unitaryDivisors n = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [unitaryDivisors, Erdos1052.properUnitaryDivisors, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, hle⟩, hdvd, hcop⟩
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨h1, lt_of_le_of_ne hle hdn⟩, hdvd, hcop⟩
    · rintro (hdn | ⟨⟨h1, hlt⟩, hdvd, hcop⟩)
      · rw [hdn]
        exact ⟨⟨hpos, le_rfl⟩, dvd_refl n, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right n⟩
      · exact ⟨⟨h1, le_of_lt hlt⟩, hdvd, hcop⟩
  rw [hunion, Finset.sum_insert hn_notin, hn.1, two_mul]

private lemma prod_one_add_primeFactors_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hn_pos : 0 < n := hn.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  rw [← sum_unitaryDivisors_eq_two_mul hn, Finset.prod_one_add]
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro T hT
    have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    let d := ∏ p ∈ T, p ^ n.factorization p
    let d' := ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p
    have hmul : d * d' = n := by
      dsimp only [d, d']
      rw [mul_comm, Finset.prod_sdiff hTsub]
      exact Nat.prod_factorization_pow_eq_self hn_ne
    have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hTsub hp)).pos _
    have hd_dvd : d ∣ n := ⟨d', hmul.symm⟩
    have hdiv : n / d = d' := by
      rw [← hmul, Nat.mul_div_cancel_left d' hd_pos]
    have hcop : d.Coprime d' := by
      dsimp only [d, d']
      refine Nat.coprime_prod_left_iff.mpr fun p hp =>
        Nat.coprime_prod_right_iff.mpr fun r hr => ?_
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors (hTsub hp)
      have hr' : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
      have hne : p ≠ r := fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hp)
      exact ((Nat.coprime_primes hp' hr').mpr hne).pow _ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_of_dvd hn_pos hd_dvd⟩, hd_dvd, ?_⟩
    rwa [hdiv]
  · intro T₁ hT₁ T₂ hT₂ heq
    have hsub : ∀ {A B : Finset ℕ}, A ⊆ n.primeFactors → B ⊆ n.primeFactors →
        (∏ p ∈ A, p ^ n.factorization p) = (∏ p ∈ B, p ^ n.factorization p) → A ⊆ B := by
      intro A B hA hB hAB p hpA
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hA hpA)
      have hfp_pos : 0 < n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hA hpA))
      have hp_dvd_A : p ∣ ∏ r ∈ A, r ^ n.factorization r :=
        dvd_trans (dvd_pow_self p hfp_pos.ne') (Finset.dvd_prod_of_mem _ hpA)
      rw [hAB] at hp_dvd_A
      obtain ⟨r, hrB, hpr⟩ := hp_prime.prime.dvd_finsetProd_iff _ |>.mp hp_dvd_A
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (hB hrB)
      have hpr' : p ∣ r := hp_prime.dvd_of_dvd_pow hpr
      have heq_pr : p = r := (Nat.prime_dvd_prime_iff_eq hp_prime hr_prime).mp hpr'
      exact heq_pr ▸ hrB
    exact Finset.Subset.antisymm
      (hsub (Finset.mem_powerset.mp hT₁) (Finset.mem_powerset.mp hT₂) heq)
      (hsub (Finset.mem_powerset.mp hT₂) (Finset.mem_powerset.mp hT₁) heq.symm)
  · intro d hd
    simp only [unitaryDivisors, Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, _⟩, hd_dvd, hd_cop⟩ := hd
    have hd_ne : d ≠ 0 := by omega
    have hq_ne : n / d ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hd_dvd
      rw [h0, mul_zero] at this
      exact hn_ne this.symm
    have hTsub : d.primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono hd_dvd hn_ne
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr hTsub, ?_⟩
    have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hp_ndvd_q : ¬ p ∣ (n / d) := by
        intro hpq
        have hpg : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hp_dvd_d hpq
        rw [hd_cop] at hpg
        exact hp_prime.not_dvd_one hpg
      have hq_fac : (n / d).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd_q
      have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
      rw [hmul, Nat.factorization_mul hd_ne hq_ne, Finsupp.add_apply, hq_fac, add_zero]
    rw [Finset.prod_congr rfl (fun p hp => by rw [hfac_eq p hp])]
    exact Nat.prod_factorization_pow_eq_self hd_ne
  · intro _ _; rfl

/- ### Bang–Zsigmondy cyclotomic criterion -/

private lemma prime_dvd_cyclotomic_props {q m r : ℕ} (hq : 2 ≤ q) (hm : 3 ≤ m)
    (hr : r.Prime) (hrv : r ∣ ((cyclotomic m ℤ).eval (q : ℤ)).natAbs)
    (hsmall : ∃ k : ℕ, 0 < k ∧ k < m ∧ r ∣ q ^ k - 1) :
    r ∣ m ∧ ordCompl[r] m = orderOf (q : ZMod r) ∧ ordCompl[r] m < r := by
  have : Fact r.Prime := ⟨hr⟩
  have hm0 : m ≠ 0 := by omega
  let t := m.factorization r
  let u := ordCompl[r] m
  have hu_mul : r ^ t * u = m := Nat.ordProj_mul_ordCompl_eq_self m r
  have hu_not_dvd : ¬ r ∣ u := Nat.not_dvd_ordCompl hr hm0
  have : NeZero (u : ZMod r) := NeZero.of_not_dvd (ZMod r) hu_not_dvd
  have hroot_m : IsRoot (cyclotomic m (ZMod r)) (q : ZMod r) := by
    rw [IsRoot.def, ← map_cyclotomic_int m (ZMod r), eval_map,
      ← map_natCast (Int.castRingHom (ZMod r)) q, eval₂_hom, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_natAbs.mp (by exact_mod_cast hrv)
  rw [← hu_mul] at hroot_m
  have hprim : IsPrimitiveRoot (q : ZMod r) u :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (R := ZMod r)).mp hroot_m
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hu_mul; exact hm0 hu_mul.symm)
  have hord : orderOf (q : ZMod r) = u := hprim.eq_orderOf.symm
  have hq0 : (q : ZMod r) ≠ 0 := hprim.ne_zero hu_pos.ne'
  obtain ⟨k, hk0, hkm, hkdvd⟩ := hsmall
  have hpow1 : (q : ZMod r) ^ k = 1 := by
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
    have hz : ((q ^ k - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hkdvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hu_dvd_k : u ∣ k := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
  have hu_lt_m : u < m := (Nat.le_of_dvd hk0 hu_dvd_k).trans_lt hkm
  have ht_pos : 0 < t := by
    by_contra ht0
    have ht' : t = 0 := by omega
    rw [ht', pow_zero, one_mul] at hu_mul
    omega
  have hr_dvd_m : r ∣ m := (dvd_pow_self r ht_pos.ne').trans ⟨u, hu_mul.symm⟩
  have hu_dvd_pred : u ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hq0
  have hr_sub_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr.one_lt
  have hu_lt_r : u < r := (Nat.le_of_dvd hr_sub_pos hu_dvd_pred).trans_lt (Nat.sub_lt hr.pos Nat.zero_lt_one)
  exact ⟨hr_dvd_m, hord.symm, hu_lt_r⟩

private lemma modEq_geom_sum_of_odd_prime {r u : ℕ} (hr : r.Prime) (hrodd : r ≠ 2) :
    ∑ i ∈ Finset.range r, (1 + r * u) ^ i ≡ r [MOD r ^ 2] := by
  have hpow : ∀ i : ℕ, (1 + r * u) ^ i ≡ 1 + i * r * u [MOD r ^ 2] := by
    intro i
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      have hmul := ih.mul_right (1 + r * u)
      have hid : (1 + i * r * u) * (1 + r * u) = (1 + (i + 1) * r * u) + r ^ 2 * (i * u ^ 2) := by ring
      have hmod : (1 + (i + 1) * r * u) + r ^ 2 * (i * u ^ 2) ≡ 1 + (i + 1) * r * u [MOD r ^ 2] := by
        rw [Nat.modEq_iff_dvd]
        refine ⟨-(i * u ^ 2 : ℤ), ?_⟩
        push_cast; ring
      rw [pow_succ]
      exact (hmul.trans (by rw [hid])).trans hmod
  have hsum := Finset.sum_nat_mod (Finset.range r) (r ^ 2) (fun i => (1 + r * u) ^ i)
  have hsum2 : ∑ i ∈ Finset.range r, (1 + r * u) ^ i ≡ ∑ i ∈ Finset.range r, (1 + i * r * u) [MOD r ^ 2] := by
    rw [Nat.ModEq, hsum]
    have hcongr : ∑ i ∈ Finset.range r, ((1 + r * u) ^ i) % r ^ 2 =
        ∑ i ∈ Finset.range r, (1 + i * r * u) % r ^ 2 :=
      Finset.sum_congr rfl (fun i _ => hpow i)
    rw [hcongr, ← Finset.sum_nat_mod]
  have hsum_eq : ∑ i ∈ Finset.range r, (1 + i * r * u) = r + (∑ i ∈ Finset.range r, i) * r * u := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one, ← Finset.sum_mul]
  have htri : ∑ i ∈ Finset.range r, i = r * (r - 1) / 2 := Finset.sum_range_id r
  have heven_pred : 2 ∣ r - 1 := by
    obtain ⟨k, hk⟩ := hr.odd_of_ne_two hrodd
    exact ⟨k, by omega⟩
  obtain ⟨t, ht⟩ := heven_pred
  have htri_eq : ∑ i ∈ Finset.range r, i = r * t := by
    rw [htri, ht, show r * (2 * t) = 2 * (r * t) by ring, Nat.mul_div_cancel_left _ (by decide)]
  have hdiv : r ^ 2 ∣ (∑ i ∈ Finset.range r, i) * r * u := by
    rw [htri_eq]; exact ⟨t * u, by ring⟩
  have hfin : r + (∑ i ∈ Finset.range r, i) * r * u ≡ r [MOD r ^ 2] := by
    rw [Nat.modEq_iff_dvd]
    obtain ⟨c, hc⟩ := hdiv
    refine ⟨-(c : ℤ), ?_⟩
    push_cast [hc]; ring
  exact hsum2.trans (by rw [hsum_eq]; exact hfin)

private lemma cyclotomic_dvd_geom_sum_quot {m r : ℕ} (hm : 0 < m) (hr : r.Prime) (hdvd : r ∣ m) :
    cyclotomic m ℤ ∣ ∑ i ∈ Finset.range r, (X ^ (m / r)) ^ i := by
  let u := m / r
  have hu_mul : u * r = m := Nat.div_mul_cancel hdvd
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hu_mul; omega)
  have hprod_m := prod_cyclotomic_eq_X_pow_sub_one hm ℤ
  have hprod_u := prod_cyclotomic_eq_X_pow_sub_one hu_pos ℤ
  have hsub : u.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm.ne' ⟨r, hu_mul.symm⟩
  have hsdiff := Finset.prod_sdiff hsub (f := fun d => cyclotomic d ℤ)
  rw [hprod_m, hprod_u] at hsdiff
  have hgeom : (∑ i ∈ Finset.range r, (X ^ u : ℤ[X]) ^ i) * (X ^ u - 1) = X ^ m - 1 := by
    rw [geom_sum_mul, ← pow_mul, hu_mul]
  have hne0 : (X ^ u - (1 : ℤ[X])) ≠ 0 := by
    intro h
    have hdeg : (X ^ u - (1 : ℤ[X])).natDegree = u := by rw [← C_1, natDegree_X_pow_sub_C]
    rw [h, natDegree_zero] at hdeg
    omega
  have heq : (∑ i ∈ Finset.range r, (X ^ u : ℤ[X]) ^ i) =
      ∏ d ∈ m.divisors \ u.divisors, cyclotomic d ℤ :=
    mul_right_cancel₀ hne0 (hgeom.trans hsdiff.symm)
  rw [heq]
  refine Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩, ?_⟩)
  intro hmem
  have hle := Nat.le_of_dvd hu_pos (Nat.dvd_of_mem_divisors hmem)
  have hu_lt : u < m := by
    calc u = u * 1 := (mul_one u).symm
      _ < u * r := mul_lt_mul_of_pos_left hr.one_lt hu_pos
      _ = m := hu_mul
  omega

private lemma cyclotomic_dvd_prime_of_no_primitive {q m : ℕ} (hq : 2 ≤ q) (hm : 3 ≤ m)
    (hsmall : ∀ r : ℕ, r.Prime → r ∣ ((cyclotomic m ℤ).eval (q : ℤ)).natAbs →
      ∃ k : ℕ, 0 < k ∧ k < m ∧ r ∣ q ^ k - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ((cyclotomic m ℤ).eval (q : ℤ)).natAbs ∣ p := by
  let v := ((cyclotomic m ℤ).eval (q : ℤ)).natAbs
  have hv_pos : 0 < v := Int.natAbs_pos.mpr (cyclotomic_pos (by omega : 2 < m) (q : ℤ)).ne'
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hv_pos) with hv1 | hv_gt1
  · let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    refine ⟨p, hp, Nat.minFac_dvd m, ?_⟩
    change v ∣ p
    rw [← hv1]
    exact one_dvd p
  · let r := v.minFac
    have hr : r.Prime := Nat.minFac_prime hv_gt1.ne'
    have hr_dvd_v : r ∣ v := Nat.minFac_dvd v
    obtain ⟨hr_dvd_m, hr_ord, hr_u_lt⟩ := prime_dvd_cyclotomic_props hq hm hr hr_dvd_v (hsmall r hr hr_dvd_v)
    have hunique : ∀ s : ℕ, s.Prime → s ∣ v → s = r := by
      intro s hs hs_dvd_v
      obtain ⟨hs_dvd_m, _, hs_u_lt⟩ := prime_dvd_cyclotomic_props hq hm hs hs_dvd_v (hsmall s hs hs_dvd_v)
      by_contra hne
      rcases lt_or_gt_of_ne hne with _ | _
      · have hr_dvd_ord : r ∣ ordCompl[s] m := by
          have hcop : Nat.Coprime r s := hr.coprime_iff_not_dvd.mpr fun h =>
            hne ((Nat.prime_dvd_prime_iff_eq hr hs).mp h).symm
          have hdvd_mul : r ∣ s ^ m.factorization s * ordCompl[s] m := by
            rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hr_dvd_m
          exact (hcop.pow_right _).dvd_of_dvd_mul_left hdvd_mul
        have hpos_ord : 0 < ordCompl[s] m := Nat.pos_of_ne_zero fun h => by
          have := Nat.ordProj_mul_ordCompl_eq_self m s; rw [h, mul_zero] at this; omega
        have := Nat.le_of_dvd hpos_ord hr_dvd_ord
        omega
      · have hs_dvd_ord : s ∣ ordCompl[r] m := by
          have hcop : Nat.Coprime s r := hs.coprime_iff_not_dvd.mpr fun h =>
            hne ((Nat.prime_dvd_prime_iff_eq hs hr).mp h)
          have hdvd_mul : s ∣ r ^ m.factorization r * ordCompl[r] m := by
            rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hs_dvd_m
          exact (hcop.pow_right _).dvd_of_dvd_mul_left hdvd_mul
        have hpos_ord : 0 < ordCompl[r] m := Nat.pos_of_ne_zero fun h => by
          have := Nat.ordProj_mul_ordCompl_eq_self m r; rw [h, mul_zero] at this; omega
        have := Nat.le_of_dvd hpos_ord hs_dvd_ord
        omega
    have hnot_sq : ¬ r ^ 2 ∣ v := by
      by_cases hr2 : r = 2
      · rw [hr2] at hr_u_lt ⊢
        have hu_eq : ordCompl[2] m = 1 := by
          have hpos_ord : 0 < ordCompl[2] m := Nat.pos_of_ne_zero fun h => by
            have := Nat.ordProj_mul_ordCompl_eq_self m 2; rw [h, mul_zero] at this; omega
          omega
        have hm_eq : m = 2 ^ m.factorization 2 := by
          have h := Nat.ordProj_mul_ordCompl_eq_self m 2
          rw [hu_eq, mul_one] at h; exact h.symm
        have ht2 : 2 ≤ m.factorization 2 := by
          by_contra h
          have : m.factorization 2 ≤ 1 := by omega
          have : 2 ^ m.factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) this
          omega
        let k := m.factorization 2 - 1
        have hk_pos : 1 ≤ k := by omega
        have hm_succ : m = 2 ^ (k + 1) := by rw [hm_eq, show k + 1 = m.factorization 2 by omega]
        have hcyc_2 : cyclotomic (2 ^ (k + 1)) ℤ = 1 + X ^ (2 ^ k) := by
          rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
            Finset.sum_range_one, pow_zero, pow_one]
        have heval_2 : (cyclotomic m ℤ).eval (q : ℤ) = 1 + (q : ℤ) ^ (2 ^ k) := by
          rw [hm_succ, hcyc_2]; simp
        obtain ⟨j, hj⟩ := dvd_pow_self 2 (by omega : k ≠ 0)
        have hsq_plus : (1 + (q : ℤ) ^ (2 ^ k)) = ((q : ℤ) ^ j) ^ 2 + 1 := by
          rw [hj, pow_mul]; ring
        intro h4
        have h4z : (4 : ℤ) ∣ ((q : ℤ) ^ j) ^ 2 + 1 := by
          have h4v : (4 : ℤ) ∣ (cyclotomic m ℤ).eval (q : ℤ) := Int.natCast_dvd.mpr h4
          rwa [heval_2, hsq_plus] at h4v
        obtain ⟨c, hc⟩ := h4z
        have hmod4 : (((q : ℤ) ^ j) ^ 2 + 1) % 4 = 0 := by omega
        have hsq_mod : ((q : ℤ) ^ j % 4) * ((q : ℤ) ^ j % 4) % 4 = (((q : ℤ) ^ j) ^ 2) % 4 := by
          rw [sq, ← Int.mul_emod]
        have hrem0 : 0 ≤ (q : ℤ) ^ j % 4 := Int.emod_nonneg _ (by decide)
        have hrem4 : (q : ℤ) ^ j % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
        have hadd : ((((q : ℤ) ^ j) ^ 2) + 1) % 4 = ((((q : ℤ) ^ j) ^ 2) % 4 + 1) % 4 := by omega
        rw [← hsq_mod] at hadd
        interval_cases hq_rem : ((q : ℤ) ^ j % 4) <;> omega
      · have hdvd_sum := cyclotomic_dvd_geom_sum_quot (by omega : 0 < m) hr hr_dvd_m
        have hev_dvd : (cyclotomic m ℤ).eval (q : ℤ) ∣
            (∑ i ∈ Finset.range r, (X ^ (m / r) : ℤ[X]) ^ i).eval (q : ℤ) :=
          eval_dvd hdvd_sum
        have hev_nat : v ∣ ∑ i ∈ Finset.range r, (q ^ (m / r)) ^ i := by
          have h1 : (∑ i ∈ Finset.range r, (X ^ (m / r) : ℤ[X]) ^ i).eval (q : ℤ) =
              ((∑ i ∈ Finset.range r, (q ^ (m / r)) ^ i : ℕ) : ℤ) := by
            simp only [eval_finsetSum, eval_pow, eval_X]; push_cast; rfl
          rw [h1] at hev_dvd
          have hv_eq : (v : ℤ) = (cyclotomic m ℤ).eval (q : ℤ) :=
            Int.natAbs_of_nonneg (cyclotomic_pos (by omega : 2 < m) (q : ℤ)).le
          rw [← hv_eq] at hev_dvd
          exact Int.natCast_dvd.mp hev_dvd
        have hord_dvd_div : orderOf (q : ZMod r) ∣ m / r := by
          rw [← hr_ord]
          have ht1 : 1 ≤ m.factorization r :=
            Nat.succ_le_of_lt (hr.factorization_pos_of_dvd (by omega) hr_dvd_m)
          have hmul : r ^ m.factorization r * ordCompl[r] m = m :=
            Nat.ordProj_mul_ordCompl_eq_self m r
          have hdiv_eq : m / r = r ^ (m.factorization r - 1) * ordCompl[r] m := by
            let u := ordCompl[r] m
            have hu_eq : r ^ m.factorization r * u = m := hmul
            have hk1 : m.factorization r = m.factorization r - 1 + 1 := (Nat.sub_add_cancel ht1).symm
            have hpow : r ^ m.factorization r = r * r ^ (m.factorization r - 1) := by
              conv_lhs => rw [hk1, pow_succ']
            change m / r = r ^ (m.factorization r - 1) * u
            conv_lhs => rw [← hu_eq, hpow, mul_assoc]
            exact Nat.mul_div_cancel_left _ hr.pos
          rw [hdiv_eq]
          exact dvd_mul_left _ _
        have hq_mod1 : r ∣ q ^ (m / r) - 1 := by
          have hp1 : (q : ZMod r) ^ (m / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
          rw [← ZMod.natCast_eq_zero_iff]
          have hle1 : 1 ≤ q ^ (m / r) := Nat.one_le_pow _ _ (by omega)
          rw [Nat.cast_sub hle1, Nat.cast_pow, Nat.cast_one, hp1, sub_self]
        obtain ⟨u, hu⟩ := hq_mod1
        have hq_eq : q ^ (m / r) = 1 + r * u := by
          have hle1 : 1 ≤ q ^ (m / r) := Nat.one_le_pow _ _ (by omega)
          omega
        intro hr2_dvd
        have hsum_dvd : r ^ 2 ∣ ∑ i ∈ Finset.range r, (1 + r * u) ^ i := by
          rw [← hq_eq]; exact hr2_dvd.trans hev_nat
        have hmod := modEq_geom_sum_of_odd_prime (u := u) hr hr2
        have hrem0 : (∑ i ∈ Finset.range r, (1 + r * u) ^ i) % r ^ 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp hsum_dvd
        rw [Nat.ModEq, hrem0] at hmod
        have hr_lt_sq : r < r ^ 2 := by have := hr.one_lt; nlinarith
        rw [Nat.mod_eq_of_lt hr_lt_sq] at hmod
        exact hr.ne_zero hmod.symm
    have hv_dvd_r : v ∣ r := by
      refine (Nat.factorization_le_iff_dvd hv_pos.ne' hr.ne_zero).mp fun s => ?_
      by_cases hs : s = r
      · subst hs
        rw [hr.factorization_self]
        by_contra h
        have h2 : 2 ≤ v.factorization r := by omega
        exact hnot_sq ((hr.pow_dvd_iff_le_factorization hv_pos.ne').mpr h2)
      · have hs0 : v.factorization s = 0 := by
          by_contra hne0
          have hmem : s ∈ v.primeFactors := Nat.support_factorization v ▸ Finsupp.mem_support_iff.mpr hne0
          exact hs (hunique s (Nat.prime_of_mem_primeFactors hmem) (Nat.dvd_of_mem_primeFactors hmem))
        rw [hs0]; exact Nat.zero_le _
    exact ⟨r, hr, hr_dvd_m, hv_dvd_r⟩

/- ### Cyclotomic lower bound `(q - 1)^φ(m) < |Φ_m(q)|` and divisibility `Φ_{2e}(q) ∣ 1 + q^e` -/

private lemma pow_pred_lt_cyclotomic_eval {q m : ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) :
    (q - 1) ^ Nat.totient m < ((cyclotomic m ℤ).eval (q : ℤ)).natAbs := by
  have hm0 : 0 < m := by omega
  have hζ := Complex.isPrimitiveRoot_exp m hm0.ne'
  have hcyc := cyclotomic_eq_prod_X_sub_primitiveRoots hζ
  have heval_C : (((cyclotomic m ℤ).eval (q : ℤ) : ℤ) : ℂ) =
      ∏ ζ ∈ primitiveRoots m ℂ, ((q : ℂ) - ζ) := by
    have h1 := congrArg (Polynomial.eval (Int.castRingHom ℂ (q : ℤ))) hcyc
    rw [← map_cyclotomic_int m ℂ, eval_map, eval₂_hom] at h1
    simpa [eval_prod, eval_sub, eval_X, eval_C] using h1
  have hcard : (primitiveRoots m ℂ).card = Nat.totient m := by
    rw [Complex.card_primitiveRoots m]
  have hne : (primitiveRoots m ℂ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : Nat.totient m = 0 := by rw [← hcard, hemp, Finset.card_empty]
    exact (Nat.totient_pos.mpr hm0).ne' this
  have hfac : ∀ ζ ∈ primitiveRoots m ℂ, ((q - 1 : ℕ) : ℝ) < ‖(q : ℂ) - ζ‖ := by
    intro ζ hζm
    have hprim : IsPrimitiveRoot ζ m := (mem_primitiveRoots hm0).mp hζm
    have hnorm1 : ‖ζ‖ = 1 := hprim.norm'_eq_one hm0.ne'
    have hne1 : ζ ≠ 1 := by
      intro h1
      have := hprim.dvd_of_pow_eq_one 1 (by simp [h1])
      have := Nat.le_of_dvd (by decide) this
      omega
    have hre_lt : ζ.re < 1 := by
      have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq ζ
        rw [Complex.normSq_apply, hnorm1] at this
        nlinarith
      rcases lt_or_eq_of_le (show ζ.re ≤ 1 by nlinarith [sq_nonneg ζ.im]) with hlt | heq
      · exact hlt
      · exfalso
        have him0 : ζ.im = 0 := by nlinarith
        exact hne1 (Complex.ext heq him0)
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hnorm_sq : ‖(q : ℂ) - ζ‖ ^ 2 = (q : ℝ) ^ 2 - 2 * (q : ℝ) * ζ.re + 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq ζ
        rw [Complex.normSq_apply, hnorm1] at this
        nlinarith
      simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im, zero_sub]
      nlinarith
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hcast]
    have hsq_lt : ((q : ℝ) - 1) ^ 2 < ‖(q : ℂ) - ζ‖ ^ 2 := by
      rw [hnorm_sq]
      nlinarith
    nlinarith [norm_nonneg ((q : ℂ) - ζ)]
  have hprod_lt : (((q - 1 : ℕ) : ℝ) ^ Nat.totient m) <
      ∏ ζ ∈ primitiveRoots m ℂ, ‖(q : ℂ) - ζ‖ := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_lt_prod_of_nonempty (fun _ _ => by exact_mod_cast (by omega : 0 < q - 1)) hfac hne
  have hnorm_eq : ∏ ζ ∈ primitiveRoots m ℂ, ‖(q : ℂ) - ζ‖ =
      ((((cyclotomic m ℤ).eval (q : ℤ)).natAbs : ℕ) : ℝ) := by
    rw [← norm_prod, ← heval_C, Complex.norm_intCast]
    have hpos := (cyclotomic_pos (by omega : 2 < m) (q : ℤ)).le
    rw [abs_of_nonneg (by exact_mod_cast hpos)]
    exact congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hpos).symm
  rw [hnorm_eq] at hprod_lt
  exact_mod_cast hprod_lt

private lemma le_two_pow_pred : ∀ p : ℕ, 1 ≤ p → p ≤ 2 ^ (p - 1)
  | 0, h => by omega
  | 1, _ => by decide
  | p + 2, _ => by
    have ih := le_two_pow_pred (p + 1) (by omega)
    have h1 : p + 2 ≤ 2 * (p + 1) := by omega
    calc p + 2 ≤ 2 * (p + 1) := h1
      _ ≤ 2 * 2 ^ p := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (p + 1) := by rw [pow_succ']

private lemma cyclotomic_two_mul_dvd_one_add_pow {q e : ℕ} (he : 1 ≤ e) :
    ((cyclotomic (2 * e) ℤ).eval (q : ℤ)).natAbs ∣ 1 + q ^ e := by
  have he_pos : 0 < e := by omega
  have h2e_pos : 0 < 2 * e := by omega
  have hprod_2e := prod_cyclotomic_eq_X_pow_sub_one h2e_pos ℤ
  have hprod_e := prod_cyclotomic_eq_X_pow_sub_one he_pos ℤ
  have hsub : e.divisors ⊆ (2 * e).divisors := Nat.divisors_subset_of_dvd h2e_pos.ne' ⟨2, by ring⟩
  have hsdiff := Finset.prod_sdiff hsub (f := fun d => cyclotomic d ℤ)
  rw [hprod_2e, hprod_e] at hsdiff
  have hfac : (X ^ e + (1 : ℤ[X])) * (X ^ e - 1) = X ^ (2 * e) - 1 := by
    rw [two_mul, pow_add]; ring
  have hne0 : (X ^ e - (1 : ℤ[X])) ≠ 0 := by
    intro h
    have hdeg : (X ^ e - (1 : ℤ[X])).natDegree = e := by rw [← C_1, natDegree_X_pow_sub_C]
    rw [h, natDegree_zero] at hdeg; omega
  have heq : (X ^ e + (1 : ℤ[X])) = ∏ d ∈ (2 * e).divisors \ e.divisors, cyclotomic d ℤ :=
    mul_right_cancel₀ hne0 (hfac.trans hsdiff.symm)
  have hdvd_poly : cyclotomic (2 * e) ℤ ∣ X ^ e + 1 := by
    rw [heq]
    refine Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_refl (2 * e), h2e_pos.ne'⟩, ?_⟩)
    intro hmem
    have := Nat.le_of_dvd he_pos (Nat.dvd_of_mem_divisors hmem)
    omega
  have hev_dvd : (cyclotomic (2 * e) ℤ).eval (q : ℤ) ∣ ((1 + q ^ e : ℕ) : ℤ) := by
    have h := eval_dvd (x := (q : ℤ)) hdvd_poly
    simpa [add_comm] using h
  have hpos_ev : 0 ≤ (cyclotomic (2 * e) ℤ).eval (q : ℤ) := by
    by_cases h2e : 2 < 2 * e
    · exact (cyclotomic_pos h2e (q : ℤ)).le
    · have he1 : e = 1 := by omega
      subst he1
      rw [show 2 * 1 = 2 by decide, cyclotomic_two]
      simp; positivity
  have hv_eq : ((((cyclotomic (2 * e) ℤ).eval (q : ℤ)).natAbs : ℕ) : ℤ) =
      (cyclotomic (2 * e) ℤ).eval (q : ℤ) := Int.natAbs_of_nonneg hpos_ev
  rw [← hv_eq] at hev_dvd
  exact Int.natCast_dvd.mp hev_dvd

private theorem solve_H1 :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn q hq_mem hq2 he
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  set e := n.factorization q
  set m := 2 * e
  have hm4 : 4 ≤ m := by omega
  let v := ((cyclotomic m ℤ).eval (q : ℤ)).natAbs
  -- Step 1: Existence of a primitive prime divisor r of Φ_m(q)
  have hex_prim : ∃ r : ℕ, r.Prime ∧ r ∣ v ∧ ∀ k : ℕ, 0 < k → k < m → ¬ r ∣ q ^ k - 1 := by
    by_contra hno
    push Not at hno
    obtain ⟨p, hp, hpm, hvp⟩ := cyclotomic_dvd_prime_of_no_primitive (by omega : 2 ≤ q) (by omega : 3 ≤ m) hno
    have hv_le_p : v ≤ p := Nat.le_of_dvd hp.pos hvp
    have hlt : (q - 1) ^ Nat.totient m < v := pow_pred_lt_cyclotomic_eval hq3 (by omega : 3 ≤ m)
    have h2_le : 2 ^ Nat.totient m ≤ (q - 1) ^ Nat.totient m :=
      Nat.pow_le_pow_left (by omega : 2 ≤ q - 1) _
    have hp_le : p ≤ 2 ^ Nat.totient m := by
      by_cases hp2 : p = 2
      · subst hp2
        have htot2 : 2 ≤ Nat.totient m := by
          have hev := Nat.totient_even (by omega : 2 < m)
          have hpos := Nat.totient_pos.mpr (by omega : 0 < m)
          rcases hev with ⟨t, ht⟩
          omega
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ Nat.totient m := Nat.pow_le_pow_right (by decide) (by omega)
      · have htot_dvd : Nat.totient p ∣ Nat.totient m := Nat.totient_dvd_of_dvd hpm
        rw [Nat.totient_prime hp] at htot_dvd
        have htot_le : p - 1 ≤ Nat.totient m := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) htot_dvd
        exact (le_two_pow_pred p hp.pos).trans (Nat.pow_le_pow_right (by decide) htot_le)
    omega
  obtain ⟨r, hr, hrv, hprim⟩ := hex_prim
  have : Fact r.Prime := ⟨hr⟩
  -- Step 2: r ≠ 2 since q is odd so 2 ∣ q^1 - 1
  have hr2 : r ≠ 2 := by
    intro h2
    subst h2
    apply hprim 1 (by decide) (by omega)
    rw [pow_one]
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
    exact ⟨k, by omega⟩
  -- Step 3: r ∣ 1 + q^e ∣ 2 * n, hence r ∣ n and r ∈ n.primeFactors
  have hv_dvd_succ : v ∣ 1 + q ^ e := cyclotomic_two_mul_dvd_one_add_pow (by omega)
  have hr_dvd_succ : r ∣ 1 + q ^ e := dvd_trans hrv hv_dvd_succ
  have hsucc_dvd_2n : 1 + q ^ e ∣ 2 * n := by
    rw [← prod_one_add_primeFactors_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq_mem
  have hr_dvd_2n : r ∣ 2 * n := dvd_trans hr_dvd_succ hsucc_dvd_2n
  have hcop_r2 : Nat.Coprime r 2 :=
    (hr.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  have hr_dvd_n : r ∣ n := hcop_r2.dvd_of_dvd_mul_left hr_dvd_2n
  have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hr_dvd_n, hn.2.ne'⟩
  -- Step 4: orderOf (q : ZMod r) = m ∣ r - 1
  have hq0 : (q : ZMod r) ≠ 0 := by
    intro h0
    have hrq : r ∣ q := (ZMod.natCast_eq_zero_iff q r).mp h0
    have hrqe : r ∣ q ^ e := dvd_trans hrq (dvd_pow_self q (by omega))
    have hr1 : r ∣ 1 := (Nat.dvd_add_left hrqe).mp hr_dvd_succ
    exact hr.not_dvd_one hr1
  have hv_dvd_qm : v ∣ q ^ m - 1 := by
    have h1e : 1 + q ^ e ∣ q ^ m - 1 := by
      refine ⟨q ^ e - 1, ?_⟩
      have hge1 : 1 ≤ q ^ e := Nat.one_le_pow _ _ (by omega)
      have hge2 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
      zify [hge1, hge2]
      rw [show m = 2 * e from rfl, two_mul, pow_add]
      ring
    exact dvd_trans hv_dvd_succ h1e
  have hqm1 : (q : ZMod r) ^ m = 1 := by
    have hdvd : r ∣ q ^ m - 1 := dvd_trans hrv hv_dvd_qm
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
    have hz : ((q ^ m - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hord_dvd_m : orderOf (q : ZMod r) ∣ m := orderOf_dvd_of_pow_eq_one hqm1
  have hord_pos : 0 < orderOf (q : ZMod r) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, by omega, hqm1⟩)
  have hord_eq_m : orderOf (q : ZMod r) = m := by
    rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hord_dvd_m) with heq | hlt
    · exact heq
    · exfalso
      apply hprim (orderOf (q : ZMod r)) hord_pos hlt
      rw [← ZMod.natCast_eq_zero_iff]
      have h1 : 1 ≤ q ^ orderOf (q : ZMod r) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one, sub_self]
  exact ⟨r, hr_mem, hord_eq_m ▸ ZMod.orderOf_dvd_card_sub_one hq0⟩

end Erdos1052BangZsig

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1.H1 :=
  Erdos1052BangZsig.solve_H1
