-- Credit: @longvvy
import OMAReductions.R_wp_lenstra_pomerance_wagstaff_conjecture_R2

namespace OMA.P_wp_lenstra_pomerance_wagstaff_conjecture_R2_H1

open Asymptotics Filter Topology OMA.S_wp_lenstra_pomerance_wagstaff_conjecture

private def expCount (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun p => (mersenne p).Prime)).card

private lemma mersenne_injOn_pos : Set.InjOn mersenne {k : ℕ | 1 ≤ k} := by
  intro a ha b hb hab
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hpow : 2 ^ a = 2 ^ b := by
    simp only [mersenne] at hab
    omega
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow

private lemma prime_mersenne_ge_two {k : ℕ} (hk : (mersenne k).Prime) : 2 ≤ k := by
  by_contra h
  have hlt : k < 2 := by omega
  interval_cases k <;> norm_num [mersenne] at hk

private lemma count_bounds {x : ℝ} (hx : 4 ≤ x) :
    expCount ⌊Real.logb 2 x⌋₊ ≤ mersennePrimeCount x ∧
      mersennePrimeCount x ≤ expCount (⌊Real.logb 2 x⌋₊ + 1) := by
  set N : ℕ := ⌊Real.logb 2 x⌋₊
  set S : Set ℕ := {m : ℕ | (m : ℝ) < x ∧ m.Prime ∧ ∃ k : ℕ, m = mersenne k}
  let F_lo : Finset ℕ := (Finset.range (N + 1)).filter (fun p => (mersenne p).Prime)
  let F_hi : Finset ℕ := (Finset.range (N + 2)).filter (fun p => (mersenne p).Prime)
  have hxpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hsub_lo : (F_lo.image mersenne : Set ℕ) ⊆ S := by
    intro m hm
    obtain ⟨k, hk, hkm⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
    subst hkm
    obtain ⟨hkr, hkp⟩ := Finset.mem_filter.mp hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    have hk_le : (k : ℝ) ≤ Real.logb 2 x :=
      le_trans (Nat.cast_le.mpr hkN) (Nat.floor_le hlog_nn)
    have hpow_le : (2 : ℝ) ^ k ≤ x := by
      calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
        _ ≤ (2 : ℝ) ^ (Real.logb 2 x) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
        _ = x := Real.rpow_logb (by norm_num) (by norm_num) hxpos
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hcast : (mersenne k : ℝ) = (2 : ℝ) ^ k - 1 := by
      simp only [mersenne]
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact ⟨by linarith, hkp, k, rfl⟩
  have hsub_hi : S ⊆ (F_hi.image mersenne : Set ℕ) := by
    intro m ⟨hmx, hmp, k, hkm⟩
    subst hkm
    have h2k : 2 ≤ k := prime_mersenne_ge_two hmp
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hcast : (mersenne k : ℝ) = (2 : ℝ) ^ k - 1 := by
      simp only [mersenne]
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hpow_lt : (2 : ℝ) ^ k < 2 * x := by linarith
    have hk_lt : (k : ℝ) < Real.logb 2 (2 * x) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith), Real.rpow_natCast]
      exact hpow_lt
    have hlog2x : Real.logb 2 (2 * x) = Real.logb 2 x + 1 := by
      rw [Real.logb_mul (by norm_num) hxpos.ne', Real.logb_self_eq_one (by norm_num), add_comm]
    have hk_le : k ≤ N + 1 := by
      have hfl : Real.logb 2 x < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.logb 2 x)
      have : (k : ℝ) < (N : ℝ) + 2 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this : k < N + 2)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, ?_, rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmp⟩
  have hS_fin : S.Finite := (F_hi.image mersenne).finite_toSet.subset hsub_hi
  have hinj_lo : Set.InjOn mersenne (F_lo : Set ℕ) := by
    intro a ha b hb hab
    have ha' := prime_mersenne_ge_two (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := prime_mersenne_ge_two (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    exact mersenne_injOn_pos (show 1 ≤ a by omega) (show 1 ≤ b by omega) hab
  have hinj_hi : Set.InjOn mersenne (F_hi : Set ℕ) := by
    intro a ha b hb hab
    have ha' := prime_mersenne_ge_two (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := prime_mersenne_ge_two (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    exact mersenne_injOn_pos (show 1 ≤ a by omega) (show 1 ≤ b by omega) hab
  have hcard_lo : (F_lo.image mersenne : Set ℕ).ncard = expCount N := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj_lo]; rfl
  have hcard_hi : (F_hi.image mersenne : Set ℕ).ncard = expCount (N + 1) := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj_hi]; rfl
  constructor
  · calc expCount N = (F_lo.image mersenne : Set ℕ).ncard := hcard_lo.symm
      _ ≤ S.ncard := Set.ncard_le_ncard hsub_lo hS_fin
  · calc S.ncard ≤ (F_hi.image mersenne : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub_hi (F_hi.image mersenne).finite_toSet
      _ = expCount (N + 1) := hcard_hi

private lemma tendsto_logb2_atTop : Tendsto (fun x : ℝ => Real.logb 2 x) atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : (fun x : ℝ => Real.logb 2 x) = fun x => Real.log x / Real.log 2 := by
    funext x; rfl
  rw [heq]
  exact Real.tendsto_log_atTop.atTop_div_const hlog2

private lemma tendsto_logb2_shift_ratio (c : ℝ) :
    Tendsto (fun y : ℝ => Real.logb 2 (y + c) / Real.logb 2 y) atTop (𝓝 1) := by
  have h1 : Tendsto (fun y : ℝ => 1 + c / y) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h1
  have h2 : Tendsto (fun y : ℝ => Real.logb 2 (1 + c / y)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => Real.logb 2 t) 1 := by
      unfold Real.logb
      exact (Real.continuousAt_log (by norm_num)).div_const (Real.log 2)
    simpa [Function.comp_def, Real.logb_one] using hcont.tendsto.comp h1
  have h3 : Tendsto (fun y : ℝ => Real.logb 2 (1 + c / y) / Real.logb 2 y) atTop (𝓝 0) :=
    h2.div_atTop tendsto_logb2_atTop
  have h4 : Tendsto (fun y : ℝ => 1 + Real.logb 2 (1 + c / y) / Real.logb 2 y) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add h3
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop (max 2 (|c| + 1))] with y hy
  have hy2 : 2 < y := lt_of_le_of_lt (le_max_left _ _) hy
  have hyc : |c| + 1 < y := lt_of_le_of_lt (le_max_right _ _) hy
  have hy0 : y ≠ 0 := by linarith
  have h1c : 0 < 1 + c / y := by
    have hle : -(y - 1) < c := by linarith [neg_abs_le c]
    have hdiv : -(1 : ℝ) < c / y := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    linarith
  have hmul : y + c = y * (1 + c / y) := by field_simp [hy0]
  have hlogy : Real.logb 2 y ≠ 0 :=
    (Real.logb_pos (by norm_num) (by linarith)).ne'
  rw [hmul, Real.logb_mul hy0 h1c.ne', add_div, div_self hlogy]

theorem solution : OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R2.H1 := by
  intro hexp
  set c := Real.exp Real.eulerMascheroniConstant
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hN_atTop : Tendsto (fun x : ℝ => ⌊Real.logb 2 x⌋₊) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro n
    obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp tendsto_logb2_atTop (n : ℝ)
    exact ⟨B, fun x hx => Nat.le_floor (hB x hx)⟩
  have hN1_atTop : Tendsto (fun x : ℝ => ⌊Real.logb 2 x⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hN_atTop
  have hlog_lo : Tendsto (fun x : ℝ => Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) /
      Real.logb 2 (Real.logb 2 x)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_logb2_shift_ratio (-1)).comp tendsto_logb2_atTop) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
      have hy : 4 < Real.logb 2 x := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
        norm_num; linarith
      have hly : 0 < Real.logb 2 (Real.logb 2 x) := Real.logb_pos (by norm_num) (by linarith)
      have hfl : Real.logb 2 x - 1 < (⌊Real.logb 2 x⌋₊ : ℝ) :=
        Nat.sub_one_lt_floor (Real.logb 2 x)
      have hmon : Real.logb 2 (Real.logb 2 x + (-1)) ≤ Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      exact div_le_div_of_nonneg_right hmon hly.le
    · filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
      have hy : 4 < Real.logb 2 x := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
        norm_num; linarith
      have hly : 0 < Real.logb 2 (Real.logb 2 x) := Real.logb_pos (by norm_num) (by linarith)
      have hfl : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := Nat.floor_le (by linarith)
      have hfl_pos : (0 : ℝ) < (⌊Real.logb 2 x⌋₊ : ℝ) := by
        have := Nat.sub_one_lt_floor (Real.logb 2 x); linarith
      have hmon : Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 (Real.logb 2 x) :=
        Real.logb_le_logb_of_le (by norm_num) hfl_pos hfl
      exact (div_le_one hly).mpr hmon
  have hlog_hi : Tendsto (fun x : ℝ => Real.logb 2 ((⌊Real.logb 2 x⌋₊ + 1 : ℕ) : ℝ) /
      Real.logb 2 (Real.logb 2 x)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ((tendsto_logb2_shift_ratio 1).comp tendsto_logb2_atTop) ?_ ?_
    · filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
      have hy : 4 < Real.logb 2 x := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
        norm_num; linarith
      have hly : 0 < Real.logb 2 (Real.logb 2 x) := Real.logb_pos (by norm_num) (by linarith)
      have hfl : Real.logb 2 x < (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmon : Real.logb 2 (Real.logb 2 x) ≤ Real.logb 2 ((⌊Real.logb 2 x⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hfl.le
      exact (one_le_div hly).mpr hmon
    · filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
      have hy : 4 < Real.logb 2 x := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
        norm_num; linarith
      have hly : 0 < Real.logb 2 (Real.logb 2 x) := Real.logb_pos (by norm_num) (by linarith)
      have hfl : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := Nat.floor_le (by linarith)
      have hmon : Real.logb 2 ((⌊Real.logb 2 x⌋₊ + 1 : ℕ) : ℝ) ≤ Real.logb 2 (Real.logb 2 x + 1) := by
        push_cast
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      exact div_le_div_of_nonneg_right hmon hly.le
  have hlo : Tendsto (fun x : ℝ =>
      (expCount ⌊Real.logb 2 x⌋₊ : ℝ) / (c * Real.logb 2 (Real.logb 2 x))) atTop (𝓝 1) := by
    have hprod := ((hexp.comp hN_atTop).mul hlog_lo).div_const c
    rw [mul_one, div_self hc_ne] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
    have hy : 4 < Real.logb 2 x := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
      norm_num; linarith
    have hfl : 3 < (⌊Real.logb 2 x⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor (Real.logb 2 x); linarith
    have hln : Real.logb 2 (⌊Real.logb 2 x⌋₊ : ℝ) ≠ 0 :=
      (Real.logb_pos (by norm_num) (by linarith)).ne'
    have hly : Real.logb 2 (Real.logb 2 x) ≠ 0 :=
      (Real.logb_pos (by norm_num) (by linarith)).ne'
    dsimp only [Function.comp_apply, expCount]
    field_simp [hln, hly, hc_ne]
  have hhi : Tendsto (fun x : ℝ =>
      (expCount (⌊Real.logb 2 x⌋₊ + 1) : ℝ) / (c * Real.logb 2 (Real.logb 2 x))) atTop (𝓝 1) := by
    have hprod := ((hexp.comp hN1_atTop).mul hlog_hi).div_const c
    rw [mul_one, div_self hc_ne] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
    have hy : 4 < Real.logb 2 x := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
      norm_num; linarith
    have hfl : 3 < ((⌊Real.logb 2 x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; have := Nat.sub_one_lt_floor (Real.logb 2 x); linarith
    have hln : Real.logb 2 ((⌊Real.logb 2 x⌋₊ + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.logb_pos (by norm_num) (by linarith)).ne'
    have hly : Real.logb 2 (Real.logb 2 x) ≠ 0 :=
      (Real.logb_pos (by norm_num) (by linarith)).ne'
    dsimp only [Function.comp_apply, expCount]
    field_simp [hln, hly, hc_ne]
  have hmain : Tendsto (fun x : ℝ =>
      (mersennePrimeCount x : ℝ) / (c * Real.logb 2 (Real.logb 2 x))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
      have hy : 4 < Real.logb 2 x := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
        norm_num; linarith
      have hden : 0 < c * Real.logb 2 (Real.logb 2 x) :=
        mul_pos hc_pos (Real.logb_pos (by norm_num) (by linarith))
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_bounds (by linarith)).1) hden.le
    · filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
      have hy : 4 < Real.logb 2 x := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
        norm_num; linarith
      have hden : 0 < c * Real.logb 2 (Real.logb 2 x) :=
        mul_pos hc_pos (Real.logb_pos (by norm_num) (by linarith))
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_bounds (by linarith)).2) hden.le
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr hmain
  filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
  have hy : 4 < Real.logb 2 x := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
    norm_num; linarith
  exact (mul_pos hc_pos (Real.logb_pos (by norm_num) (by linarith))).ne'

end OMA.P_wp_lenstra_pomerance_wagstaff_conjecture_R2_H1

theorem OMA.solution : OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R2.H1 :=
  OMA.P_wp_lenstra_pomerance_wagstaff_conjecture_R2_H1.solution
