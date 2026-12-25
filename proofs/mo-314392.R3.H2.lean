import OMAReductions.R_mo_314392_R3

-- Credit: @longvvy

namespace OMA.P_mo_314392_R3_H2

open Filter Finset

private lemma pow5_lt_two_pow : ∀ q : ℕ, 23 ≤ q → q ^ 5 < 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : (n + 1) ^ 5 ≤ 2 * n ^ 5 := by
      have h2 : 23 * n ^ 4 ≤ n ^ 5 := by
        calc 23 * n ^ 4 ≤ n * n ^ 4 := Nat.mul_le_mul_right _ hn
          _ = n ^ 5 := by ring
      have h3 : 23 * n ^ 3 ≤ n ^ 4 := by
        calc 23 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hn
          _ = n ^ 4 := by ring
      have h4 : 23 * n ^ 2 ≤ n ^ 3 := by
        calc 23 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
          _ = n ^ 3 := by ring
      have h5 : 23 * n ≤ n ^ 2 := by
        calc 23 * n ≤ n * n := Nat.mul_le_mul_right _ hn
          _ = n ^ 2 := by ring
      nlinarith
    calc
      (n + 1) ^ 5 ≤ 2 * n ^ 5 := h1
      _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (n + 1) := by ring

section MainProof
open scoped Classical

theorem solution_aux : OMA.R_mo_314392_R3.H2 := by
  intro m c K hm
  let C0 : ℕ := K * (m + c) + 1
  have hC0_pos : 0 < C0 := Nat.succ_pos _
  let A : ℕ := (m + c) * (2 * C0) ^ 4
  let Q0 : ℕ := max 23 (A + 1)
  rw [Filter.eventually_atTop]
  refine ⟨C0 * Q0, ?_⟩
  intro t ht
  let L : ℕ := t / C0
  have hL_ge_Q0 : Q0 ≤ L := (Nat.le_div_iff_mul_le hC0_pos).mpr (by simpa [mul_comm] using ht)
  have hL_ge_23 : 23 ≤ L := (le_max_left 23 (A + 1)).trans hL_ge_Q0
  have hL_gt_A : A < L := lt_of_lt_of_le (Nat.lt_succ_self A) ((le_max_right 23 (A + 1)).trans hL_ge_Q0)
  have hL_pos : 0 < L := by omega
  have ht_pos : 0 < t := by
    have : 1 ≤ C0 * Q0 := Nat.mul_pos hC0_pos (by omega)
    omega
  have ht_le : t ≤ 2 * C0 * L := by
    have hdiv : t < C0 * (L + 1) := by
      have := Nat.lt_mul_div_succ t hC0_pos
      simpa [L, mul_comm] using this
    have h1 : L + 1 ≤ 2 * L := by omega
    have h2 : C0 * (L + 1) ≤ C0 * (2 * L) := Nat.mul_le_mul_left C0 h1
    calc
      t ≤ C0 * (L + 1) := le_of_lt hdiv
      _ ≤ C0 * (2 * L) := h2
      _ = 2 * C0 * L := by ring
  have hpow_lt : (m + c) * t ^ 4 < 2 ^ L := by
    have ht4 : t ^ 4 ≤ (2 * C0) ^ 4 * L ^ 4 := by
      calc
        t ^ 4 ≤ (2 * C0 * L) ^ 4 := Nat.pow_le_pow_left ht_le 4
        _ = (2 * C0) ^ 4 * L ^ 4 := by ring
    have hstep1 : (m + c) * t ^ 4 ≤ A * L ^ 4 := by
      calc
        (m + c) * t ^ 4 ≤ (m + c) * ((2 * C0) ^ 4 * L ^ 4) := Nat.mul_le_mul_left _ ht4
        _ = A * L ^ 4 := by dsimp [A]; ring
    have hstep2 : A * L ^ 4 < L ^ 5 := by
      have hL4_pos : 0 < L ^ 4 := pow_pos hL_pos 4
      calc
        A * L ^ 4 < L * L ^ 4 := Nat.mul_lt_mul_of_pos_right hL_gt_A hL4_pos
        _ = L ^ 5 := by ring
    exact lt_of_le_of_lt hstep1 (lt_trans hstep2 (pow5_lt_two_pow L hL_ge_23))
  let S := (Icc 1 (t ^ 4) ×ˢ Icc 1 (t ^ 4)).filter
    (fun z => IsPrimePow (m * z.1 + c * z.2) ∧ ¬ (m * z.1 + c * z.2).Prime)
  let B := Icc 1 (t ^ 4) ×ˢ (Icc 1 ((m + c) * t ^ 2) ×ˢ range L)
  have hcard_S : S.card ≤ B.card := by
    have hex : ∀ z : ℕ × ℕ, z ∈ S →
        ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = m * z.1 + c * z.2 := by
      intro z hz
      rcases (mem_filter.mp hz).2 with ⟨hpp, hnp⟩
      rcases (isPrimePow_nat_iff _).mp hpp with ⟨p, k, hp, hk_pos, hpk⟩
      have hk_ne1 : k ≠ 1 := by
        intro h1
        subst h1
        rw [pow_one] at hpk
        exact hnp (hpk ▸ hp)
      exact ⟨p, k, hp, by omega, hpk⟩
    let pick (z : ℕ × ℕ) : ℕ × ℕ × ℕ :=
      if hz : z ∈ S then
        let p := Classical.choose (hex z hz)
        let k := Classical.choose (Classical.choose_spec (hex z hz))
        (z.2, p, k)
      else (0, 0, 0)
    have hpick : ∀ z (hz : z ∈ S), pick z =
        (z.2, Classical.choose (hex z hz), Classical.choose (Classical.choose_spec (hex z hz))) :=
      fun z hz => dif_pos hz
    apply Finset.card_le_card_of_injOn pick
    · intro z hz
      have hspec := Classical.choose_spec (Classical.choose_spec (hex z hz))
      set p := Classical.choose (hex z hz)
      set k := Classical.choose (Classical.choose_spec (hex z hz))
      have hp : p.Prime := hspec.1
      have hk2 : 2 ≤ k := hspec.2.1
      have hpk : p ^ k = m * z.1 + c * z.2 := hspec.2.2
      have hz_box := mem_product.mp (mem_filter.mp hz).1
      have hz1_le : z.1 ≤ t ^ 4 := (mem_Icc.mp hz_box.1).2
      have hz2_le : z.2 ≤ t ^ 4 := (mem_Icc.mp hz_box.2).2
      have hval_le : p ^ k ≤ (m + c) * t ^ 4 := by
        rw [hpk]
        calc
          m * z.1 + c * z.2 ≤ m * t ^ 4 + c * t ^ 4 :=
            Nat.add_le_add (Nat.mul_le_mul_left m hz1_le) (Nat.mul_le_mul_left c hz2_le)
          _ = (m + c) * t ^ 4 := by ring
      have hp_pos : 1 ≤ p := hp.one_le
      have hp_le : p ≤ (m + c) * t ^ 2 := by
        by_contra hgt
        have hgt' : (m + c) * t ^ 2 < p := Nat.lt_of_not_ge hgt
        have hsq : ((m + c) * t ^ 2) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hgt' (by decide)
        have hmc1 : 1 ≤ m + c := by omega
        have hmc_sq : m + c ≤ (m + c) ^ 2 := by nlinarith
        have hsq_ge : (m + c) * t ^ 4 ≤ ((m + c) * t ^ 2) ^ 2 := by
          calc
            (m + c) * t ^ 4 ≤ (m + c) ^ 2 * t ^ 4 := Nat.mul_le_mul_right _ hmc_sq
            _ = ((m + c) * t ^ 2) ^ 2 := by ring
        have hp2_le_pk : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        omega
      have hk_lt_L : k < L := by
        have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have h2lt : 2 ^ k < 2 ^ L := lt_of_le_of_lt (h2k.trans hval_le) hpow_lt
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2lt
      rw [hpick z hz]
      exact mem_product.mpr ⟨hz_box.2, mem_product.mpr ⟨mem_Icc.mpr ⟨hp_pos, hp_le⟩, mem_range.mpr hk_lt_L⟩⟩
    · intro z₁ hz₁ z₂ hz₂ hEq
      have hspec₁ := Classical.choose_spec (Classical.choose_spec (hex z₁ hz₁))
      have hspec₂ := Classical.choose_spec (Classical.choose_spec (hex z₂ hz₂))
      rw [hpick z₁ hz₁, hpick z₂ hz₂] at hEq
      have hv : z₁.2 = z₂.2 := congrArg Prod.fst hEq
      have hp_eq : Classical.choose (hex z₁ hz₁) = Classical.choose (hex z₂ hz₂) :=
        congrArg (fun x => x.2.1) hEq
      have hk_eq : Classical.choose (Classical.choose_spec (hex z₁ hz₁)) =
          Classical.choose (Classical.choose_spec (hex z₂ hz₂)) :=
        congrArg (fun x => x.2.2) hEq
      have hsum : m * z₁.1 + c * z₁.2 = m * z₂.1 + c * z₂.2 :=
        hspec₁.2.2.symm.trans ((congrArg₂ HPow.hPow hp_eq hk_eq).trans hspec₂.2.2)
      rw [hv] at hsum
      have hu : z₁.1 = z₂.1 := Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hsum)
      exact Prod.ext hu hv
  have hcard_B : B.card = t ^ 4 * ((m + c) * t ^ 2 * L) := by
    simp [B, card_product, Nat.card_Icc]
  have hmul : K * (m + c) * L < t := by
    have hlt1 : K * (m + c) < C0 := Nat.lt_succ_self _
    have hlt2 : K * (m + c) * L < C0 * L := Nat.mul_lt_mul_of_pos_right hlt1 hL_pos
    have hle3 : C0 * L ≤ t := Nat.mul_div_le t C0
    exact lt_of_lt_of_le hlt2 hle3
  have ht6_pos : 0 < t ^ 6 := pow_pos ht_pos 6
  calc
    K * S.card ≤ K * B.card := Nat.mul_le_mul_left K hcard_S
    _ = K * (m + c) * L * t ^ 6 := by rw [hcard_B]; ring
    _ < t * t ^ 6 := Nat.mul_lt_mul_of_pos_right hmul ht6_pos
    _ = t ^ 7 := by ring

end MainProof

end OMA.P_mo_314392_R3_H2

theorem OMA.solution : OMA.R_mo_314392_R3.H2 :=
  OMA.P_mo_314392_R3_H2.solution_aux
