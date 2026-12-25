import OMAReductions.R_wp_filling_area_conjecture_R1_H1_R1

-- Credit: @longvvy

/-!
Proof of `OMA.R_wp_filling_area_conjecture_R1_H1_R1.H3`:
Existence of a finite oriented small-ball atlas and smooth partition of unity on `M` satisfying
the global Stokes lower bound `2π² - 2π²/n` for the weighted distance-function Jacobian sum.
-/

section
open MeasureTheory Set
open scoped Real ENNReal

namespace FillingArea.BdryEval

/-- The 2π-periodic triangle wave equal to `min r (2π - r)` for `r ∈ [0, 2π)`,
i.e. the arc-length distance on the circle `ℝ / 2πℤ` from `0`. -/
noncomputable def circleDist (t : ℝ) : ℝ :=
  let r := t - (2 * π) * ⌊t / (2 * π)⌋
  min r (2 * π - r)

/-- Weak / a.e. derivative of `circleDist`: `+1` on `(0, π)`, `-1` on `(π, 2π)` (mod `2π`). -/
noncomputable def circleDistDeriv (t : ℝ) : ℝ :=
  let r := t - (2 * π) * ⌊t / (2 * π)⌋
  if r < π then 1 else -1

private lemma two_pi_pos : (0 : ℝ) < 2 * π := by positivity

private lemma floor_add_two_pi (t : ℝ) :
    ⌊(t + 2 * π) / (2 * π)⌋ = ⌊t / (2 * π)⌋ + 1 := by
  rw [add_div, div_self two_pi_pos.ne', Int.floor_add_one]

lemma circleDist_periodic : Function.Periodic circleDist (2 * π) := by
  intro t
  unfold circleDist
  rw [floor_add_two_pi]
  push_cast
  congr 1 <;> ring

lemma circleDistDeriv_periodic : Function.Periodic circleDistDeriv (2 * π) := by
  intro t
  unfold circleDistDeriv
  rw [floor_add_two_pi]
  push_cast
  have : t + 2 * π - 2 * π * (↑⌊t / (2 * π)⌋ + 1) = t - 2 * π * ↑⌊t / (2 * π)⌋ := by ring
  rw [this]

lemma circleDist_eq_of_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 2 * π) :
    circleDist t = min t (2 * π - t) := by
  unfold circleDist
  have hfl : ⌊t / (2 * π)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht0 two_pi_pos.le, (div_lt_one two_pi_pos).mpr ht1⟩
  simp [hfl]

lemma circleDist_eq_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * π) :
    circleDist t = min t (2 * π - t) := by
  rcases ht1.eq_or_lt with rfl | hlt
  · have : circleDist (2 * π) = circleDist 0 := by simpa using circleDist_periodic 0
    rw [this, circleDist_eq_of_mem le_rfl two_pi_pos]
    simp [two_pi_pos.le]
  · exact circleDist_eq_of_mem ht0 hlt

lemma circleDistDeriv_eq_of_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 2 * π) :
    circleDistDeriv t = if t < π then 1 else -1 := by
  unfold circleDistDeriv
  have hfl : ⌊t / (2 * π)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht0 two_pi_pos.le, (div_lt_one two_pi_pos).mpr ht1⟩
  simp [hfl]

lemma circleDist_sub_eq_gap {x y : ℝ} (hx : x ∈ Icc 0 (2 * π)) (hy : y ∈ Icc 0 (2 * π)) :
    circleDist (y - x) = min |y - x| (2 * π - |y - x|) := by
  by_cases hle : x ≤ y
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact circleDist_eq_of_mem_Icc (sub_nonneg.mpr hle) (by linarith [hx.1, hy.2])
  · have hneg : y - x < 0 := sub_neg.mpr (lt_of_not_ge hle)
    rw [abs_of_neg hneg]
    have hper : circleDist (y - x) = circleDist (y - x + 2 * π) := (circleDist_periodic (y - x)).symm
    rw [hper, circleDist_eq_of_mem_Icc (by linarith [hx.2, hy.1]) (by linarith)]
    rw [min_comm]
    congr 1 <;> ring

lemma circleDist_nonneg (t : ℝ) : 0 ≤ circleDist t := by
  unfold circleDist
  have h0 : 0 ≤ t - 2 * π * ↑⌊t / (2 * π)⌋ := by
    linarith [(le_div_iff₀ two_pi_pos).mp (Int.floor_le (t / (2 * π)))]
  have h1 : t - 2 * π * ↑⌊t / (2 * π)⌋ < 2 * π := by
    linarith [(div_lt_iff₀ two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * π)))]
  exact le_min h0 (by linarith)

lemma circleDist_le_pi (t : ℝ) : circleDist t ≤ π := by
  unfold circleDist
  by_cases h : t - 2 * π * ↑⌊t / (2 * π)⌋ ≤ π
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

lemma abs_circleDistDeriv (t : ℝ) : |circleDistDeriv t| = 1 := by
  unfold circleDistDeriv; dsimp only; split_ifs <;> simp

lemma circleDist_eq_abs_sub_mul_two_pi (t : ℝ) :
    circleDist t = min (t - 2 * π * ⌊t / (2 * π)⌋) (2 * π - (t - 2 * π * ⌊t / (2 * π)⌋)) := rfl

/-- `circleDist` is the distance to the lattice `2πℤ`. -/
lemma circleDist_le_abs_sub_int_mul (t : ℝ) (k : ℤ) :
    circleDist t ≤ |t - k * (2 * π)| := by
  set m := ⌊t / (2 * π)⌋
  have hm0 : 0 ≤ t - m * (2 * π) := by
    linarith [(le_div_iff₀ two_pi_pos).mp (Int.floor_le (t / (2 * π)))]
  have hm1 : t - m * (2 * π) < 2 * π := by
    linarith [(div_lt_iff₀ two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * π)))]
  have hcd : circleDist t = min (t - m * (2 * π)) (2 * π - (t - m * (2 * π))) := by
    unfold circleDist; dsimp only [m]; congr 1 <;> ring
  rw [hcd]
  by_cases h1 : k ≤ m
  · have hkm : (k : ℝ) ≤ m := by exact_mod_cast h1
    refine (min_le_left _ _).trans ?_
    rw [abs_of_nonneg (by nlinarith [two_pi_pos])]
    nlinarith [two_pi_pos]
  · have hkm : (m : ℝ) + 1 ≤ k := by exact_mod_cast (Int.add_one_le_of_lt (lt_of_not_ge h1))
    refine (min_le_right _ _).trans ?_
    rw [abs_of_nonpos (by nlinarith [two_pi_pos])]
    nlinarith [two_pi_pos]

lemma exists_int_abs_sub_eq_circleDist (t : ℝ) :
    ∃ k : ℤ, |t - k * (2 * π)| = circleDist t := by
  set m := ⌊t / (2 * π)⌋
  have hm0 : 0 ≤ t - m * (2 * π) := by
    linarith [(le_div_iff₀ two_pi_pos).mp (Int.floor_le (t / (2 * π)))]
  have hm1 : t - m * (2 * π) < 2 * π := by
    linarith [(div_lt_iff₀ two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * π)))]
  have hcd : circleDist t = min (t - m * (2 * π)) (2 * π - (t - m * (2 * π))) := by
    unfold circleDist; dsimp only [m]; congr 1 <;> ring
  rw [hcd]
  by_cases h : t - m * (2 * π) ≤ 2 * π - (t - m * (2 * π))
  · refine ⟨m, ?_⟩
    rw [min_eq_left h, abs_of_nonneg hm0]
  · refine ⟨m + 1, ?_⟩
    push_cast
    rw [min_eq_right (le_of_not_ge h), abs_of_nonpos (by linarith)]
    ring

lemma lipschitzWith_circleDist : LipschitzWith 1 circleDist := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  constructor
  · obtain ⟨k, hk⟩ := exists_int_abs_sub_eq_circleDist a
    have h1 := circleDist_le_abs_sub_int_mul b k
    have h2 : |b - k * (2 * π)| - |a - k * (2 * π)| ≤ |(b - k * (2 * π)) - (a - k * (2 * π))| :=
      abs_sub_abs_le_abs_sub _ _
    have h3 : (b - k * (2 * π)) - (a - k * (2 * π)) = b - a := by ring
    rw [h3, hk, abs_sub_comm b a] at h2
    linarith
  · obtain ⟨k, hk⟩ := exists_int_abs_sub_eq_circleDist b
    have h1 := circleDist_le_abs_sub_int_mul a k
    have h2 : |a - k * (2 * π)| - |b - k * (2 * π)| ≤ |(a - k * (2 * π)) - (b - k * (2 * π))| :=
      abs_sub_abs_le_abs_sub _ _
    have h3 : (a - k * (2 * π)) - (b - k * (2 * π)) = a - b := by ring
    rw [h3, hk] at h2
    linarith

lemma continuous_circleDist : Continuous circleDist := lipschitzWith_circleDist.continuous

lemma hasDerivAt_circleDist {t : ℝ} (h0 : ∀ k : ℤ, t ≠ k * π) :
    HasDerivAt circleDist (circleDistDeriv t) t := by
  set m := ⌊t / (2 * π)⌋
  set r := t - 2 * π * m
  have hr0 : 0 ≤ r := by
    linarith [(le_div_iff₀ two_pi_pos).mp (Int.floor_le (t / (2 * π)))]
  have hr1 : r < 2 * π := by
    linarith [(div_lt_iff₀ two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * π)))]
  have hr_ne0 : r ≠ 0 := fun h => h0 (2 * m) (by push_cast; dsimp [r] at h; linarith)
  have hr_ne_pi : r ≠ π := fun h => h0 (2 * m + 1) (by push_cast; dsimp [r] at h; linarith)
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 hr_ne0.symm
  have hshift : ∀ x, circleDist x = circleDist (x - 2 * π * m) := fun x => by
    simpa [sub_eq_add_neg, mul_comm] using (circleDist_periodic.int_mul (-m) x).symm
  have hd_eq : circleDistDeriv t = if r < π then 1 else -1 := rfl
  rw [hd_eq]
  rcases lt_or_gt_of_ne hr_ne_pi with hlt | hgt
  · rw [if_pos hlt]
    have hev : circleDist =ᶠ[nhds t] fun x => x - 2 * π * m := by
      have ho : IsOpen {x : ℝ | 0 < x - 2 * π * m ∧ x - 2 * π * m < π} :=
        (isOpen_lt continuous_const (continuous_id.sub continuous_const)).inter
          (isOpen_lt (continuous_id.sub continuous_const) continuous_const)
      filter_upwards [ho.mem_nhds ⟨hr_pos, hlt⟩] with x hx
      rw [hshift x, circleDist_eq_of_mem hx.1.le (by linarith [hx.2, Real.pi_pos])]
      exact min_eq_left (by linarith [hx.2])
    exact ((hasDerivAt_id t).sub_const (2 * π * m)).congr_of_eventuallyEq hev
  · rw [if_neg (not_lt.mpr hgt.le)]
    have hev : circleDist =ᶠ[nhds t] fun x => 2 * π - (x - 2 * π * m) := by
      have ho : IsOpen {x : ℝ | π < x - 2 * π * m ∧ x - 2 * π * m < 2 * π} :=
        (isOpen_lt continuous_const (continuous_id.sub continuous_const)).inter
          (isOpen_lt (continuous_id.sub continuous_const) continuous_const)
      filter_upwards [ho.mem_nhds ⟨hgt, hr1⟩] with x hx
      rw [hshift x, circleDist_eq_of_mem (by linarith [hx.1, Real.pi_pos]) hx.2]
      exact min_eq_right (by linarith [hx.1])
    have hd : HasDerivAt (fun x : ℝ => 2 * π - (x - 2 * π * m)) (-1) t := by
      have h1 := (hasDerivAt_const t (2 * π)).sub ((hasDerivAt_id t).sub_const (2 * π * m))
      simpa [Pi.sub_def] using h1
    exact hd.congr_of_eventuallyEq hev

lemma ae_hasDerivAt_circleDist_sub (a : ℝ) :
    ∀ᵐ t ∂volume, HasDerivAt (fun u => circleDist (u - a)) (circleDistDeriv (t - a)) t := by
  have hbad : Set.Countable {t : ℝ | ∃ k : ℤ, t - a = k * π} := by
    have : {t : ℝ | ∃ k : ℤ, t - a = k * π} = (fun k : ℤ => a + k * π) '' Set.univ := by
      ext t; constructor
      · rintro ⟨k, hk⟩; exact ⟨k, trivial, by linarith⟩
      · rintro ⟨k, _, rfl⟩; exact ⟨k, by ring⟩
    rw [this]; exact Set.countable_univ.image _
  have hzero : volume {t : ℝ | ∃ k : ℤ, t - a = k * π} = 0 := hbad.measure_zero volume
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬∀ k : ℤ, t - a ≠ k * π} = 0 by
    convert hzero using 2; ext t; simp)] with t ht
  have h1 := (hasDerivAt_circleDist ht).comp t ((hasDerivAt_id t).sub_const a)
  simpa [Function.comp_def] using h1

lemma measurable_circleDistDeriv : Measurable circleDistDeriv := by
  unfold circleDistDeriv
  have hfl : Measurable (fun t : ℝ => t - 2 * π * (⌊t / (2 * π)⌋ : ℝ)) :=
    measurable_id.sub (measurable_const.mul ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.div_const _))))
  exact Measurable.ite (measurableSet_lt hfl measurable_const) measurable_const measurable_const

lemma intervalIntegrable_circleDist_mul_deriv (h : ℝ) :
    IntervalIntegrable (fun u => circleDist u * circleDistDeriv (u - h)) volume 0 (2 * π) := by
  have hmeas : Measurable (fun u => circleDist u * circleDistDeriv (u - h)) :=
    continuous_circleDist.measurable.mul (measurable_circleDistDeriv.comp (measurable_id.sub_const h))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
  refine (integrableOn_const (C := π) (hs := measure_Ioc_lt_top.ne)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, abs_circleDistDeriv, mul_one,
    abs_of_nonneg (circleDist_nonneg u)]
  exact circleDist_le_pi u

/-- Exact evaluation of `∫_0^{2π} circleDist(u) * circleDistDeriv(u - h) du = 2πh - 2h²`
for `0 < h < π`. -/
lemma integral_circleDist_mul_deriv {h : ℝ} (h0 : 0 < h) (hpi : h < π) :
    ∫ u in (0 : ℝ)..(2 * π), circleDist u * circleDistDeriv (u - h) = 2 * π * h - 2 * h ^ 2 := by
  have hI : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 2 * π →
      IntervalIntegrable (fun u => circleDist u * circleDistDeriv (u - h)) volume a b :=
    fun a b ha hab hb => (intervalIntegrable_circleDist_mul_deriv h).mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le two_pi_pos.le]; exact Icc_subset_Icc ha hb)
  have h12 : ∫ u in (0 : ℝ)..(2 * π), circleDist u * circleDistDeriv (u - h) =
      (∫ u in (0 : ℝ)..h, circleDist u * circleDistDeriv (u - h)) +
      (∫ u in h..π, circleDist u * circleDistDeriv (u - h)) +
      (∫ u in π..(π + h), circleDist u * circleDistDeriv (u - h)) +
      (∫ u in (π + h)..(2 * π), circleDist u * circleDistDeriv (u - h)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 h le_rfl h0.le (by linarith)) (hI h (2*π) h0.le (by linarith) le_rfl)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI h π h0.le hpi.le (by linarith)) (hI π (2*π) Real.pi_pos.le (by linarith) le_rfl)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI π (π+h) Real.pi_pos.le (by linarith) (by linarith)) (hI (π+h) (2*π) (by linarith) (by linarith) le_rfl)]
    ring
  rw [h12]
  have e1 : ∫ u in (0 : ℝ)..h, circleDist u * circleDistDeriv (u - h) = -(h ^ 2 / 2) := by
    have : ∫ u in (0 : ℝ)..h, circleDist u * circleDistDeriv (u - h) = ∫ u in (0 : ℝ)..h, (-u) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hbad : volume ({h} : Set ℝ) = 0 := by simp
      filter_upwards [ae_iff.mpr (show volume {u : ℝ | ¬u ≠ h} = 0 by simp [hbad])] with u hu hmem
      rw [uIoc_of_le h0.le] at hmem
      have hu_pos : 0 < u := hmem.1
      have hu_lt : u < h := lt_of_le_of_ne hmem.2 hu
      rw [circleDist_eq_of_mem hu_pos.le (by linarith), min_eq_left (by linarith)]
      have hper : circleDistDeriv (u - h) = circleDistDeriv (u - h + 2 * π) :=
        (circleDistDeriv_periodic (u - h)).symm
      rw [hper, circleDistDeriv_eq_of_mem (by linarith) (by linarith), if_neg (by linarith)]
      ring
    rw [this, intervalIntegral.integral_neg, integral_id]; ring
  have e2 : ∫ u in h..π, circleDist u * circleDistDeriv (u - h) = (π ^ 2 - h ^ 2) / 2 := by
    have : ∫ u in h..π, circleDist u * circleDistDeriv (u - h) = ∫ u in h..π, u := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hmem
      rw [uIoc_of_le hpi.le] at hmem
      rw [circleDist_eq_of_mem (by linarith [hmem.1]) (by linarith [hmem.2]), min_eq_left (by linarith [hmem.2])]
      rw [circleDistDeriv_eq_of_mem (by linarith [hmem.1]) (by linarith [hmem.2]), if_pos (by linarith [hmem.2])]
      ring
    rw [this, integral_id]
  have e3 : ∫ u in π..(π + h), circleDist u * circleDistDeriv (u - h) = (2 * π * h - h ^ 2) / 2 := by
    have : ∫ u in π..(π + h), circleDist u * circleDistDeriv (u - h) = ∫ u in π..(π + h), (2 * π - u) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hbad : volume ({π + h} : Set ℝ) = 0 := by simp
      filter_upwards [ae_iff.mpr (show volume {u : ℝ | ¬u ≠ π + h} = 0 by simp [hbad])] with u hu hmem
      rw [uIoc_of_le (by linarith)] at hmem
      have hult : u < π + h := lt_of_le_of_ne hmem.2 hu
      rw [circleDist_eq_of_mem (by linarith [hmem.1]) (by linarith [hmem.2]), min_eq_right (by linarith [hmem.1])]
      rw [circleDistDeriv_eq_of_mem (by linarith [hmem.1]) (by linarith [hmem.2]), if_pos (by linarith)]
      ring
    rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => 2 * π * u - u ^ 2 / 2)
      (f' := fun u => 2 * π - u)
      (fun u _ => by
        have h1 := ((hasDerivAt_id u).const_mul (2 * π)).sub (((hasDerivAt_pow 2 u).div_const 2))
        simpa [Pi.sub_def] using h1.congr_deriv (by norm_num))
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]; ring
  have e4 : ∫ u in (π + h)..(2 * π), circleDist u * circleDistDeriv (u - h) = -((π - h) ^ 2 / 2) := by
    have : ∫ u in (π + h)..(2 * π), circleDist u * circleDistDeriv (u - h) = ∫ u in (π + h)..(2 * π), (u - 2 * π) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hbad : volume ({2 * π} : Set ℝ) = 0 := by simp
      filter_upwards [ae_iff.mpr (show volume {u : ℝ | ¬u ≠ 2 * π} = 0 by simp [hbad])] with u hu hmem
      rw [uIoc_of_le (by linarith)] at hmem
      have hult : u < 2 * π := lt_of_le_of_ne hmem.2 hu
      rw [circleDist_eq_of_mem (by linarith [hmem.1]) hult, min_eq_right (by linarith [hmem.1])]
      rw [circleDistDeriv_eq_of_mem (by linarith [hmem.1]) (by linarith [hmem.2]), if_neg (by linarith [hmem.1])]
      ring
    rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => u ^ 2 / 2 - 2 * π * u)
      (f' := fun u => u - 2 * π)
      (fun u _ => by
        have h1 := ((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_id u).const_mul (2 * π))
        simpa [Pi.sub_def] using h1.congr_deriv (by norm_num))
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)]; ring
  rw [e1, e2, e3, e4]; ring

/-- Shifted integral equals `I(h)` by periodicity of `circleDist` and `circleDistDeriv`. -/
lemma integral_circleDist_shift {a h : ℝ} (h0 : 0 < h) (hpi : h < π) :
    ∫ u in (0 : ℝ)..(2 * π), circleDist (u - a) * circleDistDeriv (u - (a + h)) =
      2 * π * h - 2 * h ^ 2 := by
  have hper : Function.Periodic (fun u => circleDist u * circleDistDeriv (u - h)) (2 * π) := fun u => by
    dsimp; rw [circleDist_periodic u, show u + 2 * π - h = (u - h) + 2 * π by ring, circleDistDeriv_periodic]
  have hcomp : (fun u => circleDist (u - a) * circleDistDeriv (u - (a + h))) =
      fun u => (fun v => circleDist v * circleDistDeriv (v - h)) (u - a) := by
    ext u; congr 2; ring
  rw [hcomp, intervalIntegral.integral_comp_sub_right (fun v => circleDist v * circleDistDeriv (v - h)) a]
  rw [show (2 * π - a : ℝ) = (0 - a) + 2 * π by ring, hper.intervalIntegral_add_eq (0 - a) 0]
  simpa [sub_add_cancel] using integral_circleDist_mul_deriv h0 hpi

/-- Main boundary sum identity for `2n` equally spaced points `t_i = π i / n` (`n ≥ 2`). -/
theorem boundary_sum_eval {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) * ∑ i : Fin (2 * n),
      ∫ u in (0 : ℝ)..(2 * π),
        circleDist (u - (i.val : ℝ) * (π / n)) *
        circleDistDeriv (u - ((i.val + 1 : ℕ) : ℝ) * (π / n)) =
    2 * π ^ 2 - 2 * π ^ 2 / n := by
  have hpos : (0 : ℝ) < π / n := div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < n))
  have hlt : π / n < π := by
    rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)]
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    nlinarith [Real.pi_pos]
  have hterm : ∀ i : Fin (2 * n),
      ∫ u in (0 : ℝ)..(2 * π),
        circleDist (u - (i.val : ℝ) * (π / n)) *
        circleDistDeriv (u - ((i.val + 1 : ℕ) : ℝ) * (π / n)) =
      2 * π * (π / n) - 2 * (π / n) ^ 2 := fun i => by
    have : ((i.val + 1 : ℕ) : ℝ) * (π / n) = (i.val : ℝ) * (π / n) + π / n := by push_cast; ring
    rw [this]
    exact integral_circleDist_shift hpos hlt
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  push_cast
  field_simp [hn_ne]

end FillingArea.BdryEval
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.Surface

variable {N : ℕ}

/-- Smooth local left inverse for an immersion at a point. -/
lemma localLeftSmooth {φ : Plane → EuclideanSpace ℝ (Fin N)} {u : Plane}
    (h : ContDiffAt ℝ ∞ φ u) (hi : Function.Injective (fderiv ℝ φ u)) :
    ∃ g : EuclideanSpace ℝ (Fin N) → Plane,
      ContDiffAt ℝ ∞ g (φ u) ∧ ∀ᶠ z in 𝓝 u, g (φ z) = z := by
  obtain ⟨l, hl⟩ := (fderiv ℝ φ u).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := LinearMap.toContinuousLinearMap l
  have he : L.comp (fderiv ℝ φ u) =
      (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hl v
  have hLφ : ContDiffAt ℝ ∞ (L ∘ φ) u := L.contDiff.contDiffAt.comp u h
  have hd : HasStrictFDerivAt (L ∘ φ) (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) u := by
    have := (L.hasStrictFDerivAt (x := φ u)).comp u (h.hasStrictFDerivAt (by simp))
    rwa [he] at this
  have hinv_smooth : ContDiffAt ℝ ∞ (hd.localInverse (L ∘ φ) _ u) (L (φ u)) :=
    hLφ.to_localInverse (n := ∞) hd.hasFDerivAt (by simp)
  refine ⟨(hd.localInverse (L ∘ φ) _ u) ∘ L, hinv_smooth.comp (φ u) L.contDiff.contDiffAt, ?_⟩
  exact hd.eventually_left_inverse

lemma chartNear {M : Set (EuclideanSpace ℝ (Fin N))} {W : Set Plane}
    {φ : Plane → EuclideanSpace ℝ (Fin N)}
    (h : IsChart M W φ) {u : Plane} (hu : u ∈ W ∩ upperHalf)
    {s : Set Plane} (hs : s ∈ 𝓝 u) : φ '' ((W ∩ upperHalf) ∩ s) ∈ 𝓝[M] φ u := by
  obtain ⟨U, ho, he⟩ := h.2.2.2.2.2
  have hx : φ u ∈ M ∩ U := by rw [← he]; exact ⟨u, hu, rfl⟩
  let z : ↥(W ∩ upperHalf) := ⟨u, hu⟩
  have he' : map ((W ∩ upperHalf).domRestrict φ) (𝓝 z) =
      𝓝[range ((W ∩ upperHalf).domRestrict φ)] φ u := h.2.2.2.2.1.map_nhds_eq z
  rw [range_domRestrict, he, nhdsWithin_inter_of_mem' (s := M) (a := φ u) (t := U)
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx.2))] at he'
  rw [← he']
  exact Filter.mem_map.mpr (Filter.mem_of_superset
    ((continuous_subtype_val (p := fun x => x ∈ W ∩ upperHalf)).continuousAt
      (x := z) |>.preimage_mem_nhds hs)
    (fun v hv => ⟨v.val, ⟨v.property, hv⟩, rfl⟩))

/-- The 2×2 pullback Riemannian metric (Gram) matrix `G_{ij}(u) = ⟨∂_i φ(u), ∂_j φ(u)⟩`. -/
noncomputable def gramMatrix {φ : Plane → EuclideanSpace ℝ (Fin N)} (u : Plane) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => inner ℝ (fderiv ℝ φ u (EuclideanSpace.single i 1))
    (fderiv ℝ φ u (EuclideanSpace.single j 1))

/-- The Riemannian area density `√(det G(u))`. -/
noncomputable def areaDensity (φ : Plane → EuclideanSpace ℝ (Fin N)) (u : Plane) : ℝ :=
  Real.sqrt (gramMatrix (φ := φ) u).det

lemma gramMatrix_det_eq {φ : Plane → EuclideanSpace ℝ (Fin N)} (u : Plane) :
    (gramMatrix (φ := φ) u).det =
      ‖fderiv ℝ φ u (EuclideanSpace.single 0 1)‖ ^ 2 *
      ‖fderiv ℝ φ u (EuclideanSpace.single 1 1)‖ ^ 2 -
      (inner ℝ (fderiv ℝ φ u (EuclideanSpace.single 0 1))
        (fderiv ℝ φ u (EuclideanSpace.single 1 1))) ^ 2 := by
  simp only [gramMatrix, Matrix.det_fin_two, Matrix.of_apply, real_inner_self_eq_norm_sq,
    real_inner_comm (fderiv ℝ φ u (EuclideanSpace.single 1 1))]
  ring

lemma gramMatrix_det_pos {φ : Plane → EuclideanSpace ℝ (Fin N)} {u : Plane}
    (hi : Function.Injective (fderiv ℝ φ u)) :
    0 < (gramMatrix (φ := φ) u).det := by
  set v0 := fderiv ℝ φ u (EuclideanSpace.single 0 1)
  set v1 := fderiv ℝ φ u (EuclideanSpace.single 1 1)
  have h0_ne : v0 ≠ 0 := fun h => by
    have := hi (h.trans (map_zero _).symm)
    have := congrArg (fun w : Plane => w 0) this; simp at this
  have hcs := abs_real_inner_le_norm v0 v1
  have hle : (inner ℝ v0 v1) ^ 2 ≤ ‖v0‖ ^ 2 * ‖v1‖ ^ 2 := by
    calc (inner ℝ v0 v1) ^ 2 = |inner ℝ v0 v1| ^ 2 := (sq_abs _).symm
      _ ≤ (‖v0‖ * ‖v1‖) ^ 2 := by nlinarith [abs_nonneg (inner ℝ v0 v1), norm_nonneg v0, norm_nonneg v1]
      _ = ‖v0‖ ^ 2 * ‖v1‖ ^ 2 := by ring
  rw [gramMatrix_det_eq]
  refine lt_of_le_of_ne (sub_nonneg.mpr hle) fun h0 => ?_
  have heq_sq : (inner ℝ v0 v1) ^ 2 = ‖v0‖ ^ 2 * ‖v1‖ ^ 2 := by linarith
  set c := inner ℝ v0 v1 / ‖v0‖ ^ 2
  have hzero : ‖v1 - c • v0‖ ^ 2 = 0 := by
    have hn0 : ‖v0‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr h0_ne)).ne'
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, show inner ℝ v1 v0 = inner ℝ v0 v1 from real_inner_comm v0 v1]
    dsimp [c]; field_simp [hn0]; linarith
  have hdep : v1 = c • v0 := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v1 - c • v0)]))
  have hpre : fderiv ℝ φ u (EuclideanSpace.single 1 1 - c • EuclideanSpace.single 0 1) = 0 := by
    rw [map_sub, map_smul]; exact sub_eq_zero.mpr hdep
  have hlin := hi (hpre.trans (map_zero _).symm)
  have h1 := congrArg (fun w : Plane => w 1) hlin
  simp at h1

lemma areaDensity_pos {φ : Plane → EuclideanSpace ℝ (Fin N)} {u : Plane}
    (hi : Function.Injective (fderiv ℝ φ u)) :
    0 < areaDensity φ u := Real.sqrt_pos.mpr (gramMatrix_det_pos hi)

lemma continuousOn_areaDensity {W : Set Plane} {φ : Plane → EuclideanSpace ℝ (Fin N)}
    (hW : IsOpen W) (hs : ContDiffOn ℝ ∞ φ W) :
    ContinuousOn (areaDensity φ) W := by
  have hf : ContinuousOn (fderiv ℝ φ) W := hs.continuousOn_fderiv_of_isOpen hW (by simp)
  have h0 : ContinuousOn (fun u => fderiv ℝ φ u (EuclideanSpace.single 0 1)) W :=
    (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single 0 1)).continuous.comp_continuousOn hf
  have h1 : ContinuousOn (fun u => fderiv ℝ φ u (EuclideanSpace.single 1 1)) W :=
    (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single 1 1)).continuous.comp_continuousOn hf
  unfold areaDensity
  refine Real.continuous_sqrt.comp_continuousOn ?_
  have heq : (fun u => (gramMatrix (φ := φ) u).det) =
      fun u => ‖fderiv ℝ φ u (EuclideanSpace.single 0 1)‖ ^ 2 *
        ‖fderiv ℝ φ u (EuclideanSpace.single 1 1)‖ ^ 2 -
        (inner ℝ (fderiv ℝ φ u (EuclideanSpace.single 0 1))
          (fderiv ℝ φ u (EuclideanSpace.single 1 1))) ^ 2 := by
    ext u; exact gramMatrix_det_eq u
  rw [heq]
  exact (((h0.norm.pow 2).mul (h1.norm.pow 2)).sub ((h0.inner h1).pow 2))

/-- Transition map smoothness and positive Jacobian determinant between oriented charts! -/
lemma transition_smooth_and_pos_det {M : Set (EuclideanSpace ℝ (Fin N))}
    {W V : Set Plane} {φ ψ : Plane → EuclideanSpace ℝ (Fin N)}
    (hφ : IsChart M W φ) (hψ : IsChart M V ψ)
    {u v : Plane} (hu : u ∈ W ∩ upperHalf) (hv : v ∈ V ∩ upperHalf) (heq : φ u = ψ v)
    (hor : 0 < (Matrix.of fun i j : Fin 2 =>
      inner ℝ (fderiv ℝ φ u (EuclideanSpace.single i 1))
        (fderiv ℝ ψ v (EuclideanSpace.single j 1))).det) :
    ∃ T : Plane → Plane, ContDiffAt ℝ ∞ T u ∧ T u = v ∧
      (∀ᶠ z in 𝓝[upperHalf] u, z ∈ W ∧ T z ∈ V ∩ upperHalf ∧ ψ (T z) = φ z) ∧
      0 < ((Matrix.of fun i j : Fin 2 =>
        fderiv ℝ T u (EuclideanSpace.single j 1) i).det) := by
  obtain ⟨g, hg_sm, hg_inv⟩ := localLeftSmooth (hψ.2.1.contDiffAt (hψ.1.mem_nhds hv.1)) (hψ.2.2.1 v hv)
  let T : Plane → Plane := g ∘ φ
  have hT_sm : ContDiffAt ℝ ∞ T u :=
    (heq ▸ hg_sm).comp u (hφ.2.1.contDiffAt (hφ.1.mem_nhds hu.1))
  have hTu : T u = v := by change g (φ u) = v; rw [heq]; exact hg_inv.self_of_nhds
  have hnear : ∀ᶠ z in 𝓝[upperHalf] u, z ∈ W ∧ T z ∈ V ∩ upperHalf ∧ ψ (T z) = φ z := by
    have hφ_c : ContinuousAt φ u := (hφ.2.1.contDiffAt (hφ.1.mem_nhds hu.1)).continuousAt
    have hφ_in_M : ∀ᶠ z in 𝓝[upperHalf] u, φ z ∈ M := by
      obtain ⟨U, -, hU⟩ := hφ.2.2.2.2.2
      filter_upwards [nhdsWithin_le_nhds (hφ.1.mem_nhds hu.1), self_mem_nhdsWithin] with z hzW hzH
      exact (show φ z ∈ M ∩ U by rw [← hU]; exact ⟨z, ⟨hzW, hzH⟩, rfl⟩).1
    have hφ_t : Tendsto φ (𝓝[upperHalf] u) (𝓝[M] φ u) :=
      tendsto_nhdsWithin_iff.mpr ⟨hφ_c.continuousWithinAt, hφ_in_M⟩
    have himg := chartNear hψ hv (s := {w : Plane | w ∈ V ∧ g (ψ w) = w})
      (Filter.inter_mem (hψ.1.mem_nhds hv.1) hg_inv)
    rw [← heq] at himg
    filter_upwards [nhdsWithin_le_nhds (hφ.1.mem_nhds hu.1), hφ_t himg] with z hzW hz
    obtain ⟨w, ⟨⟨_, hwH⟩, hwV, hgw⟩, hzw⟩ := hz
    have hTz : T z = w := by change g (φ z) = w; rw [← hzw]; exact hgw
    exact ⟨hzW, hTz ▸ ⟨hwV, hwH⟩, by rw [hTz, hzw]⟩
  have hchain : fderiv ℝ φ u = (fderiv ℝ ψ v).comp (fderiv ℝ T u) := by
    have hψ_d : DifferentiableAt ℝ ψ v := (hψ.2.1.contDiffAt (hψ.1.mem_nhds hv.1)).differentiableAt (by simp)
    have hT_d : DifferentiableAt ℝ T u := hT_sm.differentiableAt (by simp)
    have hφ_d : DifferentiableAt ℝ φ u := (hφ.2.1.contDiffAt (hφ.1.mem_nhds hu.1)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (ψ ∘ T) ((fderiv ℝ ψ v).comp (fderiv ℝ T u)) u := by
      have := (hTu ▸ hψ_d).hasFDerivAt.comp u hT_d.hasFDerivAt
      rwa [hTu] at this
    have hev : ∀ᶠ z in 𝓝[upperHalf] u, (ψ ∘ T) z = φ z := hnear.mono fun z hz => hz.2.2
    have hd_within : HasFDerivWithinAt (ψ ∘ T) (fderiv ℝ φ u) upperHalf u :=
      hφ_d.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hev (by simp [hTu, heq])
    have hu_eq : UniqueDiffWithinAt ℝ upperHalf u := by
      have hconv : Convex ℝ upperHalf := fun a ha b hb s t hs ht _ => by
        change 0 ≤ (s • a + t • b) 1
        have ha' : 0 ≤ a 1 := ha
        have hb' : 0 ≤ b 1 := hb
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith
      have hne_int : (interior upperHalf).Nonempty := by
        have hsub : {w : Plane | 0 < w 1} ⊆ interior upperHalf :=
          interior_maximal (fun w (hw : 0 < w 1) => le_of_lt hw)
            (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
        exact ⟨EuclideanSpace.single 1 1, hsub (by change 0 < (EuclideanSpace.single 1 (1 : ℝ) : Plane) 1; simp)⟩
      exact (uniqueDiffOn_convex hconv hne_int) u hu.2
    exact (hu_eq.eq (hcomp.hasFDerivWithinAt) hd_within).symm
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => fderiv ℝ T u (EuclideanSpace.single j 1) i
  have hmat : (Matrix.of fun i j : Fin 2 =>
      inner ℝ (fderiv ℝ φ u (EuclideanSpace.single i 1)) (fderiv ℝ ψ v (EuclideanSpace.single j 1))) =
      B.transpose * gramMatrix (φ := ψ) v := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, B, gramMatrix]
    have hsum : fderiv ℝ T u (EuclideanSpace.single i 1) =
        ∑ k : Fin 2, (fderiv ℝ T u (EuclideanSpace.single i 1) k) • EuclideanSpace.single k 1 := by
      ext m; fin_cases m <;> simp [Fin.sum_univ_two]
    have hφi : fderiv ℝ φ u (EuclideanSpace.single i 1) =
        ∑ k : Fin 2, (fderiv ℝ T u (EuclideanSpace.single i 1) k) • fderiv ℝ ψ v (EuclideanSpace.single k 1) := by
      rw [hchain]; simp only [ContinuousLinearMap.comp_apply]
      conv_lhs => rw [hsum]
      simp [map_smul]
    rw [hφi, sum_inner]
    congr 1 with k
    rw [real_inner_smul_left]
  have hdet_eq : (Matrix.of fun i j : Fin 2 =>
      inner ℝ (fderiv ℝ φ u (EuclideanSpace.single i 1)) (fderiv ℝ ψ v (EuclideanSpace.single j 1))).det =
      B.det * (gramMatrix (φ := ψ) v).det := by
    rw [hmat, Matrix.det_mul, Matrix.det_transpose]
  have hB_pos : 0 < B.det := by
    have hG_pos : 0 < (gramMatrix (φ := ψ) v).det := gramMatrix_det_pos (hψ.2.2.1 v hv)
    nlinarith [hor, hdet_eq]
  exact ⟨T, hT_sm, hTu, hnear, hB_pos⟩

end FillingArea.Surface
end

section
open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal ContDiff

namespace FillingArea.Mollify

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Shift center `c = (0, 2)` so `ball c 1 ⊆ {y : Plane | 1 < y 1}`. -/
noncomputable def shiftCenter : Plane := EuclideanSpace.single 1 2

lemma ball_shiftCenter_pos {y : Plane} (hy : y ∈ ball shiftCenter 1) : 1 < y 1 := by
  rw [mem_ball, dist_eq_norm] at hy
  have hsq : (y 0) ^ 2 + (y 1 - 2) ^ 2 = ‖y - shiftCenter‖ ^ 2 := by
    have := EuclideanSpace.norm_sq_eq (y - shiftCenter)
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, shiftCenter, PiLp.sub_apply,
      PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, sub_zero] at this
    exact this.symm
  have h1 : |y 1 - 2| < 1 := by
    nlinarith [sq_abs (y 1 - 2), abs_nonneg (y 1 - 2), norm_nonneg (y - shiftCenter)]
  linarith [(abs_lt.mp h1).1]

lemma ball_shiftCenter_norm_le {y : Plane} (hy : y ∈ ball shiftCenter 1) : ‖y‖ ≤ 3 := by
  rw [mem_ball, dist_eq_norm] at hy
  have hc : ‖shiftCenter‖ = 2 := by simp [shiftCenter]
  calc ‖y‖ = ‖(y - shiftCenter) + shiftCenter‖ := by congr 1; abel
    _ ≤ ‖y - shiftCenter‖ + ‖shiftCenter‖ := norm_add_le _ _
    _ ≤ 1 + 2 := by linarith
    _ = 3 := by norm_num

private lemma fderiv_eq_zero_of_notMem_tsupport {ψ : Plane → ℝ} {y : Plane}
    (hy : y ∉ tsupport ψ) : fderiv ℝ ψ y = 0 := by
  have hev : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hy)
      fun w hw => image_eq_zero_of_notMem_tsupport hw
  exact ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev).fderiv

private lemma exists_bound_of_cs {E : Type*} [NormedAddCommGroup E] {h : Plane → E}
    (hc : Continuous h) (hcs : HasCompactSupport h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖h y‖ ≤ M := by
  obtain ⟨M, hM⟩ := hcs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
  by_cases hy : y ∈ tsupport h
  · exact (hM y hy).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right _ _

private lemma hasCompactSupport_fderiv_real {ψ : Plane → ℝ} (hcs : HasCompactSupport ψ) :
    HasCompactSupport (fderiv ℝ ψ) :=
  HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun y hy => by
    by_contra hnot
    exact hy (fderiv_eq_zero_of_notMem_tsupport hnot)

private lemma conv_change_var {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Plane → E) {ε : ℝ} (hε : 0 < ε) (u : Plane) :
    ∫ z : Plane, h (ε⁻¹ • (z - u)) = (ε ^ 2) • ∫ y : Plane, h y := by
  rw [MeasureTheory.integral_sub_right_eq_self (fun w => h (ε⁻¹ • w)) u]
  have hsm := Measure.integral_comp_smul volume h ε⁻¹
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hsm, hdim, inv_pow, inv_inv, abs_of_pos (pow_pos hε 2)]

/-- Existence of a smooth nonnegative probability kernel supported in `ball shiftCenter 1`. -/
lemma exists_mollifier_kernel :
    ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ y, 0 ≤ ρ y) ∧ (∀ y, y ∉ ball shiftCenter 1 → ρ y = 0) ∧
      (tsupport ρ ⊆ ball shiftCenter 1) ∧
      ∫ y : Plane, ρ y = 1 := by
  let b : ContDiffBump shiftCenter :=
    { rIn := 1 / 2
      rOut := 3 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hpos : 0 < ∫ y : Plane, b y := b.integral_pos
  let ρ : Plane → ℝ := fun y => (∫ z : Plane, b z)⁻¹ * b y
  refine ⟨ρ, contDiff_const.mul b.contDiff, b.hasCompactSupport.comp_left (by simp),
    fun y => mul_nonneg (inv_nonneg.mpr hpos.le) b.nonneg, ?_, ?_, ?_⟩
  · intro y hy
    have h0 : b y = 0 := b.zero_of_le_dist (by
      rw [mem_ball] at hy; push Not at hy; change (3 / 4 : ℝ) ≤ dist y shiftCenter; linarith)
    simp [ρ, h0]
  · intro y hy
    have hsub_ts : tsupport ρ ⊆ tsupport b := closure_mono fun z hz hz0 => hz (by simp [ρ, hz0])
    have h1 : y ∈ closedBall shiftCenter (3 / 4) := by rw [← b.tsupport_eq]; exact hsub_ts hy
    rw [mem_closedBall] at h1; rw [mem_ball]; linarith
  · simp only [ρ, integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- One-sided shifted mollification of `f : Plane → ℝ` at scale `ε > 0`. -/
noncomputable def mollify (ρ : Plane → ℝ) (f : Plane → ℝ) (ε : ℝ) (u : Plane) : ℝ :=
  ∫ y : Plane, ρ y * f (u + ε • y)

/-- Change of variables `z = u + ε • y`. -/
lemma mollify_eq_conv {ρ f : Plane → ℝ} {ε : ℝ} (hε : 0 < ε) (u : Plane) :
    mollify ρ f ε u = (ε ^ 2)⁻¹ * ∫ z : Plane, ρ (ε⁻¹ • (z - u)) * f z := by
  have heq : ∀ z : Plane, ρ (ε⁻¹ • (z - u)) * f z =
      (fun y => ρ y * f (u + ε • y)) (ε⁻¹ • (z - u)) := fun z => by
    have hinv : u + ε • (ε⁻¹ • (z - u)) = z := by
      rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
    exact congrArg (ρ (ε⁻¹ • (z - u)) * f ·) hinv.symm
  simp_rw [heq]
  rw [conv_change_var (fun y => ρ y * f (u + ε • y)) hε u, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos hε 2).ne', one_mul]
  rfl

/-- Uniform approximation for globally `K`-Lipschitz `f`. -/
lemma mollify_sub_le {ρ f : Plane → ℝ} {K : NNReal} {ε : ℝ}
    (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_supp : ∀ y, y ∉ ball shiftCenter 1 → ρ y = 0)
    (hρ_int : ∫ y : Plane, ρ y = 1) (hρ_c : Continuous ρ) (hρ_cs : HasCompactSupport ρ)
    (hf : LipschitzWith K f) (hε : 0 < ε) (u : Plane) :
    |mollify ρ f ε u - f u| ≤ 3 * (K : ℝ) * ε := by
  have hρ_i : Integrable ρ volume := hρ_c.integrable_of_hasCompactSupport hρ_cs
  have hint : Integrable (fun y => ρ y * f (u + ε • y)) volume :=
    (hρ_c.mul (hf.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport hρ_cs.mul_right
  have heq : mollify ρ f ε u - f u = ∫ y : Plane, ρ y * (f (u + ε • y) - f u) := by
    have hf_eq : f u = ∫ y : Plane, ρ y * f u := by rw [integral_mul_const, hρ_int, one_mul]
    rw [mollify]
    conv_lhs => rw [hf_eq]
    rw [← integral_sub hint (hρ_i.mul_const (f u))]
    congr 1 with y; ring
  rw [heq]
  calc |∫ y : Plane, ρ y * (f (u + ε • y) - f u)|
      ≤ ∫ y : Plane, |ρ y * (f (u + ε • y) - f u)| := abs_integral_le_integral_abs
    _ ≤ ∫ y : Plane, ρ y * (3 * (K : ℝ) * ε) := by
        refine integral_mono ((hint.sub (hρ_i.mul_const (f u))).abs.congr (Filter.Eventually.of_forall fun y => by
          dsimp only [Pi.sub_apply]; congr 1; ring)) (hρ_i.mul_const _) fun y => ?_
        by_cases hy : y ∈ ball shiftCenter 1
        · rw [abs_mul, abs_of_nonneg (hρ_nn y)]
          refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
          have hld : |f (u + ε • y) - f u| ≤ (K : ℝ) * ‖(u + ε • y) - u‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul (u + ε • y) u
          calc |f (u + ε • y) - f u|
              ≤ (K : ℝ) * ‖(u + ε • y) - u‖ := hld
            _ = (K : ℝ) * (ε * ‖y‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
            _ ≤ (K : ℝ) * (ε * 3) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (ball_shiftCenter_norm_le hy) hε.le) K.coe_nonneg
            _ = 3 * (K : ℝ) * ε := by ring
        · simp [hρ_supp y hy]
    _ = 3 * (K : ℝ) * ε := by rw [integral_mul_const, hρ_int, one_mul]

/-- `mollify ρ f ε` preserves the global Lipschitz constant `K`. -/
lemma lipschitzWith_mollify {ρ f : Plane → ℝ} {K : NNReal} {ε : ℝ}
    (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_int : ∫ y : Plane, ρ y = 1)
    (hρ_c : Continuous ρ) (hρ_cs : HasCompactSupport ρ)
    (hf : LipschitzWith K f) :
    LipschitzWith K (mollify ρ f ε) := by
  have hρ_i : Integrable ρ volume := hρ_c.integrable_of_hasCompactSupport hρ_cs
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.dist_eq]
  have hint_u : Integrable (fun y => ρ y * f (u + ε • y)) volume :=
    (hρ_c.mul (hf.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport hρ_cs.mul_right
  have hint_v : Integrable (fun y => ρ y * f (v + ε • y)) volume :=
    (hρ_c.mul (hf.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport hρ_cs.mul_right
  have heq : mollify ρ f ε u - mollify ρ f ε v = ∫ y : Plane, ρ y * (f (u + ε • y) - f (v + ε • y)) := by
    rw [mollify, mollify, ← integral_sub hint_u hint_v]; congr 1 with y; ring
  rw [heq]
  calc |∫ y : Plane, ρ y * (f (u + ε • y) - f (v + ε • y))|
      ≤ ∫ y : Plane, |ρ y * (f (u + ε • y) - f (v + ε • y))| := abs_integral_le_integral_abs
    _ ≤ ∫ y : Plane, ρ y * ((K : ℝ) * dist u v) := by
        refine integral_mono ((hint_u.sub hint_v).abs.congr (Filter.Eventually.of_forall fun y => by
          dsimp only [Pi.sub_apply]; congr 1; ring)) (hρ_i.mul_const _) fun y => ?_
        rw [abs_mul, abs_of_nonneg (hρ_nn y)]
        refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
        have := hf.dist_le_mul (u + ε • y) (v + ε • y)
        simpa [Real.dist_eq, dist_eq_norm, add_sub_add_right_eq_sub] using this
    _ = (K : ℝ) * dist u v := by rw [integral_mul_const, hρ_int, one_mul]

/-- General derivative formula for a convolution-type integral `x ↦ (ε²)⁻¹ * ∫ z, ψ(ε⁻¹ • (z - x)) * f z`
with `C¹` compactly supported `ψ` and continuous `f`. -/
lemma conv_hasFDerivAt {ψ f : Plane → ℝ} {ε : ℝ}
    (hψ_d : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ)
    (hf_c : Continuous f) (hε : 0 < ε) (u : Plane) :
    HasFDerivAt (fun x => (ε ^ 2)⁻¹ * ∫ z : Plane, ψ (ε⁻¹ • (z - x)) * f z)
      ((ε ^ 2)⁻¹ • ∫ z : Plane, (-(f z * ε⁻¹)) • fderiv ℝ ψ (ε⁻¹ • (z - u))) u := by
  let F : Plane → Plane → ℝ := fun x z => ψ (ε⁻¹ • (z - x)) * f z
  let F' : Plane → Plane → (Plane →L[ℝ] ℝ) := fun x z =>
    (-(f z * ε⁻¹)) • fderiv ℝ ψ (ε⁻¹ • (z - x))
  have hF_deriv : ∀ x z : Plane, HasFDerivAt (fun w => F w z) (F' x z) x := by
    intro x z
    have h1 : HasFDerivAt (fun w : Plane => z - w) (-ContinuousLinearMap.id ℝ Plane) x := by
      simpa [sub_eq_add_neg] using ((hasFDerivAt_id x).neg).const_add z
    have haff : HasFDerivAt (fun w : Plane => ε⁻¹ • (z - w))
        ((-ε⁻¹) • ContinuousLinearMap.id ℝ Plane) x := by
      have h2 := h1.const_smul (c := ε⁻¹)
      have heq_l : ε⁻¹ • (-ContinuousLinearMap.id ℝ Plane) = (-ε⁻¹) • ContinuousLinearMap.id ℝ Plane := by
        ext v; simp [neg_smul]
      rwa [heq_l] at h2
    have hψd := (hψ_d.differentiable one_ne_zero (ε⁻¹ • (z - x))).hasFDerivAt.comp x haff
    have hm := hψd.mul_const (f z)
    have heq_m : f z • (fderiv ℝ ψ (ε⁻¹ • (z - x))).comp ((-ε⁻¹) • ContinuousLinearMap.id ℝ Plane) = F' x z := by
      ext v; simp [F']; ring
    rwa [heq_m] at hm
  obtain ⟨R, hR⟩ := hψ_cs.isCompact.isBounded.subset_closedBall (0 : Plane)
  set S : Set Plane := closedBall u (ε * (max R 0 + 1) + 1)
  have hzero_out : ∀ x ∈ ball u 1, ∀ z ∉ S, F' x z = 0 := by
    intro x hx z hz
    have hnot : ε⁻¹ • (z - x) ∉ tsupport ψ := by
      intro hmem
      have hr : ‖ε⁻¹ • (z - x)‖ ≤ max R 0 := by
        have := hR hmem; rw [mem_closedBall, dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hr
      have hzx : ‖z - x‖ ≤ ε * max R 0 := by
        calc ‖z - x‖ = ε * (ε⁻¹ * ‖z - x‖) := by field_simp [hε.ne']
          _ ≤ ε * max R 0 := mul_le_mul_of_nonneg_left hr hε.le
      have hxu : ‖x - u‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
      have hzu : ‖z - u‖ ≤ ε * (max R 0 + 1) + 1 := by
        calc ‖z - u‖ = ‖(z - x) + (x - u)‖ := by congr 1; abel
          _ ≤ ‖z - x‖ + ‖x - u‖ := norm_add_le _ _
          _ ≤ ε * max R 0 + 1 := by linarith
          _ ≤ ε * (max R 0 + 1) + 1 := by linarith
      exact hz (by rw [mem_closedBall, dist_eq_norm]; exact hzu)
    simp [F', fderiv_eq_zero_of_notMem_tsupport hnot]
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_bound_of_cs (hψ_d.continuous_fderiv one_ne_zero)
    (hasCompactSupport_fderiv_real hψ_cs)
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall u (ε * (max R 0 + 1) + 1)).exists_bound_of_continuousOn hf_c.continuousOn
  let bound : Plane → ℝ := S.indicator fun _ => max Mf 0 * ε⁻¹ * Mψ
  have hbd_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  have hF_bd : ∀ᵐ z ∂volume, ∀ x ∈ ball u 1, ‖F' x z‖ ≤ bound z := by
    filter_upwards with z x hx
    by_cases hz : z ∈ S
    · simp only [bound, Set.indicator_of_mem hz, F', norm_smul, norm_neg, norm_mul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      have hfz : |f z| ≤ max Mf 0 := (hMf z hz).trans (le_max_left _ _)
      exact mul_le_mul (mul_le_mul hfz le_rfl (inv_nonneg.mpr hε.le) (le_max_right Mf 0))
        (hMψ _) (norm_nonneg _) (by positivity)
    · simp [bound, Set.indicator_of_notMem hz, hzero_out x hx z hz]
  have hF_meas : ∀ᶠ x in 𝓝 u, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x => (hψ_d.continuous.comp (by fun_prop) |>.mul hf_c).aestronglyMeasurable
  have hF_int : Integrable (F u) volume :=
    ((hψ_d.continuous.comp (by fun_prop)).mul hf_c).integrable_of_hasCompactSupport
      ((hψ_cs.comp_homeomorph ((Homeomorph.subRight u).trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne')))).mul_right)
  have hF'_meas : AEStronglyMeasurable (F' u) volume :=
    ((hf_c.mul continuous_const).neg.smul
      ((hψ_d.continuous_fderiv one_ne_zero).comp (by fun_prop))).aestronglyMeasurable
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds u zero_lt_one)
    hF_meas hF_int hF'_meas hF_bd hbd_int
    (Eventually.of_forall fun z x _ => hF_deriv x z)).const_mul (ε ^ 2)⁻¹

/-- `mollify ρ f ε` is `C¹` for any continuous `f` and `C¹` compactly supported `ρ`,
with exact derivative formula `fderiv ℝ (mollify ρ f ε) u = -ε⁻¹ • ∫ y, f (u + ε • y) • fderiv ℝ ρ y`. -/
lemma mollify_hasFDerivAt_kernel {ρ f : Plane → ℝ} {ε : ℝ}
    (hρ_d : ContDiff ℝ 1 ρ) (hρ_cs : HasCompactSupport ρ)
    (hf_c : Continuous f) (hε : 0 < ε) (u : Plane) :
    HasFDerivAt (mollify ρ f ε)
      ((-ε⁻¹) • ∫ y : Plane, f (u + ε • y) • fderiv ℝ ρ y) u := by
  have heq_conv : mollify ρ f ε = fun x => (ε ^ 2)⁻¹ * ∫ z : Plane, ρ (ε⁻¹ • (z - x)) * f z := by
    ext x; exact mollify_eq_conv hε x
  rw [heq_conv]
  have hres := conv_hasFDerivAt hρ_d hρ_cs hf_c hε u
  have hch : ∀ z : Plane, (-(f z * ε⁻¹)) • fderiv ℝ ρ (ε⁻¹ • (z - u)) =
      (fun y : Plane => (-(f (u + ε • y) * ε⁻¹)) • fderiv ℝ ρ y) (ε⁻¹ • (z - u)) := fun z => by
    have hinv : u + ε • (ε⁻¹ • (z - u)) = z := by
      rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
    exact congrArg (fun w => (-(f w * ε⁻¹)) • fderiv ℝ ρ (ε⁻¹ • (z - u))) hinv.symm
  have heq_fd : (ε ^ 2)⁻¹ • ∫ z : Plane, (-(f z * ε⁻¹)) • fderiv ℝ ρ (ε⁻¹ • (z - u)) =
      (-ε⁻¹) • ∫ y : Plane, f (u + ε • y) • fderiv ℝ ρ y := by
    simp_rw [hch]
    rw [conv_change_var (fun y : Plane => (-(f (u + ε • y) * ε⁻¹)) • fderiv ℝ ρ y) hε u,
      smul_smul, inv_mul_cancel₀ (pow_pos hε 2).ne', one_smul]
    have hpull : (fun y : Plane => (-(f (u + ε • y) * ε⁻¹)) • fderiv ℝ ρ y) =
        fun y => (-ε⁻¹) • (f (u + ε • y) • fderiv ℝ ρ y) := by
      ext y v; simp [smul_eq_mul]; ring
    rw [hpull, integral_smul]
  rwa [heq_fd] at hres

/-- Exact derivative formula for `mollify ρ f ε` for globally `K`-Lipschitz `f`
and smooth compactly supported `ρ`:
`HasFDerivAt (mollify ρ f ε) (∫ y, ρ y • fderiv ℝ f (u + ε • y)) u`! -/
lemma mollify_hasFDerivAt {ρ f : Plane → ℝ} {K : NNReal} {ε : ℝ}
    (hρ_sm : ContDiff ℝ ∞ ρ) (hρ_cs : HasCompactSupport ρ)
    (hf : LipschitzWith K f) (hε : 0 < ε) (u : Plane) :
    HasFDerivAt (mollify ρ f ε) (∫ y : Plane, ρ y • fderiv ℝ f (u + ε • y)) u := by
  have hdiff_ρ : ContDiff ℝ 1 ρ := hρ_sm.of_le (by simp)
  have heq_conv : mollify ρ f ε = fun x => (ε ^ 2)⁻¹ * ∫ z : Plane, ρ (ε⁻¹ • (z - x)) * f z := by
    ext x; exact mollify_eq_conv hε x
  rw [heq_conv]
  have hres := conv_hasFDerivAt hdiff_ρ hρ_cs hf.continuous hε u
  let F'u : Plane → (Plane →L[ℝ] ℝ) := fun z => (-(f z * ε⁻¹)) • fderiv ℝ ρ (ε⁻¹ • (z - u))
  have hF'u_int : Integrable F'u volume := by
    have hc : Continuous F'u :=
      (hf.continuous.mul continuous_const).neg.smul
        ((hdiff_ρ.continuous_fderiv one_ne_zero).comp (by fun_prop))
    have hcomp_k : IsCompact ((fun z : Plane => ε⁻¹ • (z - u)) ⁻¹' tsupport ρ) := by
      let hhomeo : Homeomorph Plane Plane :=
        (Homeomorph.subRight u).trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne'))
      exact hhomeo.isCompact_preimage.mpr hρ_cs.isCompact
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcomp_k fun z hz => ?_)
    by_contra hnot
    exact hz (by simp [F'u, fderiv_eq_zero_of_notMem_tsupport hnot])
  have hRHS_int : Integrable (fun y : Plane => ρ y • fderiv ℝ f (u + ε • y)) volume := by
    have hmeas : AEStronglyMeasurable (fun y : Plane => ρ y • fderiv ℝ f (u + ε • y)) volume :=
      hρ_sm.continuous.aestronglyMeasurable.smul
        (((measurable_fderiv ℝ f).comp (by fun_prop)).aestronglyMeasurable)
    refine (hρ_sm.continuous.norm.integrable_of_hasCompactSupport hρ_cs.norm |>.mul_const (K : ℝ)).mono' hmeas ?_
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _)
  have heq_clm : (ε ^ 2)⁻¹ • ∫ z : Plane, F'u z = ∫ y : Plane, ρ y • fderiv ℝ f (u + ε • y) := by
    ext v
    rw [smul_apply, smul_eq_mul,
      ContinuousLinearMap.integral_apply hRHS_int v,
      ContinuousLinearMap.integral_apply hF'u_int v]
    let g : Plane → ℝ := fun z => ρ (ε⁻¹ • (z - u))
    have haff_c1 : ContDiff ℝ 1 (fun z : Plane => ε⁻¹ • (z - u)) :=
      (contDiff_id.sub contDiff_const).const_smul ε⁻¹
    have hg_c1 : ContDiff ℝ 1 g := hdiff_ρ.comp haff_c1
    have hg_cs : HasCompactSupport g :=
      hρ_cs.comp_homeomorph ((Homeomorph.subRight u).trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne')))
    obtain ⟨Mg, hMg_nn, hMg⟩ := exists_bound_of_cs (hg_c1.continuous_fderiv one_ne_zero)
      (hasCompactSupport_fderiv_real hg_cs)
    have hg_lip : LipschitzWith ⟨Mg, hMg_nn⟩ g :=
      lipschitzWith_of_nnnorm_fderiv_le (hg_c1.differentiable one_ne_zero) fun z =>
        show ‖fderiv ℝ g z‖ ≤ Mg from hMg z
    have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hf hg_lip hg_cs v
    have hL : ∫ z : Plane, lineDeriv ℝ f z v * g z = ∫ z : Plane, fderiv ℝ f z v * g z := by
      refine integral_congr_ae ?_
      filter_upwards [hf.ae_differentiableAt (μ := volume)] with z hz
      rw [hz.lineDeriv_eq_fderiv]
    have hR : ∫ z : Plane, lineDeriv ℝ g z (-v) * f z = ∫ z : Plane, F'u z v := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [(hg_c1.differentiable one_ne_zero z).lineDeriv_eq_fderiv]
      have haff : HasFDerivAt (fun w : Plane => ε⁻¹ • (w - u)) (ε⁻¹ • ContinuousLinearMap.id ℝ Plane) z := by
        have h1 : HasFDerivAt (fun w : Plane => w + (-u)) (ContinuousLinearMap.id ℝ Plane) z :=
          (hasFDerivAt_id (𝕜 := ℝ) z).add_const (-u)
        have h2 : HasFDerivAt (fun w : Plane => ε⁻¹ • (w + (-u))) (ε⁻¹ • ContinuousLinearMap.id ℝ Plane) z :=
          (ContinuousLinearMap.lsmul ℝ ℝ (E := Plane) ε⁻¹).hasFDerivAt.comp z h1
        simpa [sub_eq_add_neg] using h2
      have hgd := ((hdiff_ρ.differentiable one_ne_zero (ε⁻¹ • (z - u))).hasFDerivAt.comp z haff).fderiv
      change (fderiv ℝ g z) (-v) * f z = (-(f z * ε⁻¹)) * fderiv ℝ ρ (ε⁻¹ • (z - u)) v
      rw [show g = ρ ∘ (fun w => ε⁻¹ • (w - u)) from rfl, hgd]
      simp [map_neg]; ring
    rw [← hR, ← hibp, hL]
    have hch : ∀ z : Plane, fderiv ℝ f z v * g z =
        (fun y : Plane => ρ y * fderiv ℝ f (u + ε • y) v) (ε⁻¹ • (z - u)) := fun z => by
      have hinv : u + ε • (ε⁻¹ • (z - u)) = z := by
        rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
      dsimp only [g]; rw [hinv, mul_comm]
    simp_rw [hch]
    rw [conv_change_var (fun y : Plane => ρ y * fderiv ℝ f (u + ε • y) v) hε u,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_pos hε 2).ne', one_mul]
    rfl
  rwa [heq_clm] at hres

/-- `mollify ρ f ε` is `C²` for any continuous `f` and smooth compactly supported `ρ`. -/
lemma contDiff_two_mollify {ρ f : Plane → ℝ} {ε : ℝ}
    (hρ_sm : ContDiff ℝ ∞ ρ) (hρ_cs : HasCompactSupport ρ)
    (hf_c : Continuous f) (hε : 0 < ε) :
    ContDiff ℝ 2 (mollify ρ f ε) := by
  have hρ_1 : ContDiff ℝ 1 ρ := hρ_sm.of_le (by simp)
  have hdiff : Differentiable ℝ (mollify ρ f ε) := fun u =>
    (mollify_hasFDerivAt_kernel hρ_1 hρ_cs hf_c hε u).differentiableAt
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨hdiff, by simp, ?_⟩
  let c0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let c1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let I : Fin 2 → Plane → ℝ := fun i u =>
    ∫ z : Plane, (fderiv ℝ ρ (ε⁻¹ • (z - u)) (EuclideanSpace.single i 1)) * f z
  have hfd_eq : fderiv ℝ (mollify ρ f ε) = fun u =>
      (-(ε ^ 2)⁻¹ * ε⁻¹) • (I 0 u • c0 + I 1 u • c1) := by
    ext u v
    rw [(mollify_hasFDerivAt_kernel hρ_1 hρ_cs hf_c hε u).fderiv]
    have hch : ∀ i : Fin 2,
        (ε ^ 2)⁻¹ * I i u =
        ∫ y : Plane, f (u + ε • y) * fderiv ℝ ρ y (EuclideanSpace.single i 1) := by
      intro i
      have heq : ∀ z : Plane, fderiv ℝ ρ (ε⁻¹ • (z - u)) (EuclideanSpace.single i 1) * f z =
          (fun y : Plane => f (u + ε • y) * fderiv ℝ ρ y (EuclideanSpace.single i 1)) (ε⁻¹ • (z - u)) := fun z => by
        have hinv : u + ε • (ε⁻¹ • (z - u)) = z := by
          rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
        dsimp only; rw [hinv, mul_comm]
      dsimp only [I]; simp_rw [heq]
      rw [conv_change_var (fun y : Plane => f (u + ε • y) * fderiv ℝ ρ y (EuclideanSpace.single i 1)) hε u,
        smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_pos hε 2).ne', one_mul]
    have hint : Integrable (fun y : Plane => f (u + ε • y) • fderiv ℝ ρ y) volume :=
      ((hf_c.comp (by fun_prop)).smul (hρ_1.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hρ_cs.isCompact fun y hy => by
          by_contra hnot; exact hy (by simp [fderiv_eq_zero_of_notMem_tsupport hnot]))
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    have hsplit : (fun y : Plane => f (u + ε • y) * fderiv ℝ ρ y v) =
        fun y => v 0 * (f (u + ε • y) * fderiv ℝ ρ y (EuclideanSpace.single 0 1)) +
                 v 1 * (f (u + ε • y) * fderiv ℝ ρ y (EuclideanSpace.single 1 1)) := by
      ext y; conv_lhs => rw [hv]; simp [map_add, map_smul]
      ring
    have hi0 : Integrable (fun y : Plane => f (u + ε • y) * fderiv ℝ ρ y (EuclideanSpace.single 0 1)) volume := by
      simpa using (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).integrable_comp hint
    have hi1 : Integrable (fun y : Plane => f (u + ε • y) * fderiv ℝ ρ y (EuclideanSpace.single 1 1)) volume := by
      simpa using (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).integrable_comp hint
    have hlhs : ((-ε⁻¹) • ∫ y : Plane, f (u + ε • y) • fderiv ℝ ρ y) v =
        (-ε⁻¹) * (v 0 * ((ε ^ 2)⁻¹ * I 0 u) + v 1 * ((ε ^ 2)⁻¹ * I 1 u)) := by
      rw [smul_apply, smul_eq_mul, ContinuousLinearMap.integral_apply hint v]
      have hap : (fun y : Plane => (f (u + ε • y) • fderiv ℝ ρ y) v) =
          fun y => f (u + ε • y) * fderiv ℝ ρ y v := rfl
      rw [hap, hsplit, integral_add (hi0.const_mul _) (hi1.const_mul _),
        integral_const_mul, integral_const_mul, ← hch 0, ← hch 1]
    rw [hlhs]
    simp only [smul_apply, add_apply, smul_eq_mul, c0, c1]
    change (-ε⁻¹) * (v 0 * ((ε ^ 2)⁻¹ * I 0 u) + v 1 * ((ε ^ 2)⁻¹ * I 1 u)) =
      (-(ε ^ 2)⁻¹ * ε⁻¹) * (I 0 u * v 0 + I 1 u * v 1)
    ring
  rw [hfd_eq]
  have hcomp_c1 : ∀ i : Fin 2, ContDiff ℝ 1 (I i) := by
    intro i
    let ψi : Plane → ℝ := fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1)
    have hρ_2 : ContDiff ℝ 2 ρ := hρ_sm.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have hψi_d : ContDiff ℝ 1 ψi := by
      change ContDiff ℝ 1 ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ fderiv ℝ ρ)
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
        (hρ_2.fderiv_right (m := 1) (by norm_num))
    have hψi_cs : HasCompactSupport ψi :=
      HasCompactSupport.of_support_subset_isCompact hρ_cs.isCompact fun y hy => by
        by_contra hnot
        exact hy (by simp [ψi, fderiv_eq_zero_of_notMem_tsupport hnot])
    have hd_all : ∀ u : Plane, HasFDerivAt (I i)
        (∫ z : Plane, (-(f z * ε⁻¹)) • fderiv ℝ ψi (ε⁻¹ • (z - u))) u := fun u => by
      have h := (conv_hasFDerivAt hψi_d hψi_cs hf_c hε u).const_mul (ε ^ 2)
      have hfn : (fun x => ε ^ 2 * ((ε ^ 2)⁻¹ * ∫ z : Plane, ψi (ε⁻¹ • (z - x)) * f z)) = I i := by
        ext x; dsimp only [I, ψi]; rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hε 2).ne', one_mul]
      have hder : ε ^ 2 • ((ε ^ 2)⁻¹ • ∫ z : Plane, (-(f z * ε⁻¹)) • fderiv ℝ ψi (ε⁻¹ • (z - u))) =
          ∫ z : Plane, (-(f z * ε⁻¹)) • fderiv ℝ ψi (ε⁻¹ • (z - u)) := by
        rw [smul_smul, mul_inv_cancel₀ (pow_pos hε 2).ne', one_smul]
      rwa [hfn, hder] at h
    have hcont_fd : Continuous (fun u : Plane => ∫ z : Plane, (-(f z * ε⁻¹)) • fderiv ℝ ψi (ε⁻¹ • (z - u))) := by
      have heq_cv : (fun u : Plane => ∫ z : Plane, (-(f z * ε⁻¹)) • fderiv ℝ ψi (ε⁻¹ • (z - u))) =
          fun u : Plane => (-ε) • ∫ y : Plane, f (u + ε • y) • fderiv ℝ ψi y := by
        ext u
        have hch : ∀ z : Plane, (-(f z * ε⁻¹)) • fderiv ℝ ψi (ε⁻¹ • (z - u)) =
            (fun y : Plane => (-(f (u + ε • y) * ε⁻¹)) • fderiv ℝ ψi y) (ε⁻¹ • (z - u)) := fun z => by
          have hinv : u + ε • (ε⁻¹ • (z - u)) = z := by
            rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
          exact congrArg (fun w => (-(f w * ε⁻¹)) • fderiv ℝ ψi (ε⁻¹ • (z - u))) hinv.symm
        simp_rw [hch]
        rw [conv_change_var (fun y : Plane => (-(f (u + ε • y) * ε⁻¹)) • fderiv ℝ ψi y) hε u]
        have hpull : (fun y : Plane => (-(f (u + ε • y) * ε⁻¹)) • fderiv ℝ ψi y) =
            fun y => (-ε⁻¹) • (f (u + ε • y) • fderiv ℝ ψi y) := by
          ext y v; simp [smul_eq_mul]; ring
        rw [hpull, integral_smul, smul_smul]
        congr 1; field_simp [hε.ne']
      rw [heq_cv]
      refine (continuous_const (y := (-ε))).smul ?_
      rw [continuous_iff_continuousAt]
      intro u0
      obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_bound_of_cs (hψi_d.continuous_fderiv one_ne_zero)
        (hasCompactSupport_fderiv_real hψi_cs)
      obtain ⟨R, hR⟩ := hψi_cs.isCompact.isBounded.subset_closedBall (0 : Plane)
      obtain ⟨Mf, hMf⟩ := (isCompact_closedBall u0 (ε * max R 0 + 1)).exists_bound_of_continuousOn hf_c.continuousOn
      let bd : Plane → ℝ := (closedBall (0 : Plane) (max R 0)).indicator fun _ => max Mf 0 * Mψ
      refine continuousAt_of_dominated
        (bound := bd)
        (Eventually.of_forall fun u =>
          ((hf_c.comp (by fun_prop)).smul (hψi_d.continuous_fderiv one_ne_zero)).aestronglyMeasurable)
        (Filter.eventually_of_mem (ball_mem_nhds u0 zero_lt_one) fun u hu => Eventually.of_forall fun y => by
          by_cases hy : y ∈ closedBall (0 : Plane) (max R 0)
          · simp only [bd, Set.indicator_of_mem hy, norm_smul]
            have hmem : u + ε • y ∈ closedBall u0 (ε * max R 0 + 1) := by
              rw [mem_closedBall, dist_eq_norm]
              have hu' : ‖u - u0‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hu
              have hy' : ‖y‖ ≤ max R 0 := by simpa [mem_closedBall, dist_zero_right] using hy
              calc ‖u + ε • y - u0‖ = ‖(u - u0) + ε • y‖ := by congr 1; abel
                _ ≤ ‖u - u0‖ + ‖ε • y‖ := norm_add_le _ _
                _ = ‖u - u0‖ + ε * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
                _ ≤ 1 + ε * max R 0 := by nlinarith
                _ = ε * max R 0 + 1 := by ring
            exact mul_le_mul ((hMf _ hmem).trans (le_max_left _ _)) (hMψ y)
              (norm_nonneg _) (le_max_right _ _)
          · simp only [bd, Set.indicator_of_notMem hy]
            have hnot : y ∉ tsupport ψi := fun hm => hy (by
              have := hR hm; rw [mem_closedBall, dist_zero_right] at this ⊢; exact this.trans (le_max_left _ _))
            simp [fderiv_eq_zero_of_notMem_tsupport hnot])
        ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall)
        (Eventually.of_forall fun y => ((hf_c.comp (continuous_id.add continuous_const)).smul continuous_const).continuousAt)
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun u => (hd_all u).differentiableAt, ?_⟩
    rw [show fderiv ℝ (I i) = fun u => ∫ z : Plane, (-(f z * ε⁻¹)) • fderiv ℝ ψi (ε⁻¹ • (z - u))
        from funext fun u => (hd_all u).fderiv]
    exact hcont_fd
  exact (contDiff_const (c := (-(ε ^ 2)⁻¹ * ε⁻¹))).smul
    (((hcomp_c1 0).smul (contDiff_const (c := c0))).add
     ((hcomp_c1 1).smul (contDiff_const (c := c1))))

/-- Almost everywhere gradient convergence of the one-sided shifted mollifier:
`fderiv ℝ (mollify ρ f ε) u → fderiv ℝ f u` as `ε → 0⁺` for a.e. `u : Plane`. -/
lemma ae_tendsto_fderiv_mollify {ρ f : Plane → ℝ} {K : NNReal}
    (hρ_sm : ContDiff ℝ ∞ ρ) (hρ_cs : HasCompactSupport ρ)
    (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_supp : ∀ y, y ∉ ball shiftCenter 1 → ρ y = 0)
    (hρ_int : ∫ y : Plane, ρ y = 1) (hf : LipschitzWith K f) :
    ∀ᵐ u : Plane ∂volume,
      Tendsto (fun ε : ℝ => fderiv ℝ (mollify ρ f ε) u) (𝓝[>] 0) (𝓝 (fderiv ℝ f u)) := by
  have hloc : LocallyIntegrable (fderiv ℝ f) volume := by
    intro x
    refine ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, ?_⟩
    have hmeas : AEStronglyMeasurable (fderiv ℝ f) volume := (measurable_fderiv ℝ f).aestronglyMeasurable
    exact (integrableOn_const (hs := measure_closedBall_lt_top.ne) (C := (K : ℝ))).mono' hmeas.restrict
      (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hf)
  obtain ⟨Mρ, hMρ_nn, hMρ⟩ := exists_bound_of_cs hρ_sm.continuous hρ_cs
  have hlebesgue := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := (volume : Measure Plane)) hloc 2
  filter_upwards [hlebesgue] with u hu
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, u ∈ closedBall (u + ε • shiftCenter) (2 * ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [mem_closedBall, dist_eq_norm]
    have hc : ‖shiftCenter‖ = 2 := by simp [shiftCenter]
    have heq : u - (u + ε • shiftCenter) = -(ε • shiftCenter) := by abel
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hε.le, hc]; linarith
  have havg := hu (fun ε => u + ε • shiftCenter) id tendsto_id hmem
  have hlim_zero : Tendsto (fun ε : ℝ =>
      (Mρ * Real.pi) * ⨍ z in closedBall (u + ε • shiftCenter) ε, ‖fderiv ℝ f z - fderiv ℝ f u‖ ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using havg.const_mul (Mρ * Real.pi)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_zero
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [(mollify_hasFDerivAt hρ_sm hρ_cs hf hε u).fderiv]
  have hρ_i : Integrable ρ volume := hρ_sm.continuous.integrable_of_hasCompactSupport hρ_cs
  have hint_g : Integrable (fun y : Plane => ρ y • fderiv ℝ f (u + ε • y)) volume := by
    have hmeas : AEStronglyMeasurable (fun y : Plane => ρ y • fderiv ℝ f (u + ε • y)) volume :=
      hρ_sm.continuous.aestronglyMeasurable.smul
        (((measurable_fderiv ℝ f).comp (by fun_prop)).aestronglyMeasurable)
    refine (hρ_sm.continuous.norm.integrable_of_hasCompactSupport hρ_cs.norm |>.mul_const (K : ℝ)).mono' hmeas ?_
    filter_upwards with y; rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _)
  have heq_sub : (∫ y : Plane, ρ y • fderiv ℝ f (u + ε • y)) - fderiv ℝ f u =
      ∫ y : Plane, ρ y • (fderiv ℝ f (u + ε • y) - fderiv ℝ f u) := by
    have hc_eq : fderiv ℝ f u = ∫ y : Plane, ρ y • fderiv ℝ f u := by
      rw [integral_smul_const, hρ_int, one_smul]
    conv_lhs => rw [hc_eq]
    rw [← integral_sub hint_g (hρ_i.smul_const (fderiv ℝ f u))]
    congr 1 with y; rw [smul_sub]
  rw [heq_sub]
  have hint_diff : Integrable (fun y : Plane => ‖fderiv ℝ f (u + ε • y) - fderiv ℝ f u‖)
      (volume.restrict (ball shiftCenter 1)) := by
    refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := (2 * (K : ℝ)))).mono'
      ((((measurable_fderiv ℝ f).comp (by fun_prop)).sub measurable_const).norm.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖fderiv ℝ f (u + ε • y) - fderiv ℝ f u‖
        ≤ ‖fderiv ℝ f (u + ε • y)‖ + ‖fderiv ℝ f u‖ := norm_sub_le _ _
      _ ≤ (K : ℝ) + (K : ℝ) := add_le_add (norm_fderiv_le_of_lipschitz ℝ hf) (norm_fderiv_le_of_lipschitz ℝ hf)
      _ = 2 * (K : ℝ) := by ring
  have h1 : ‖∫ y : Plane, ρ y • (fderiv ℝ f (u + ε • y) - fderiv ℝ f u)‖ ≤
      Mρ * ∫ y in ball shiftCenter 1, ‖fderiv ℝ f (u + ε • y) - fderiv ℝ f u‖ := by
    calc ‖∫ y : Plane, ρ y • (fderiv ℝ f (u + ε • y) - fderiv ℝ f u)‖
        ≤ ∫ y : Plane, ‖ρ y • (fderiv ℝ f (u + ε • y) - fderiv ℝ f u)‖ := norm_integral_le_integral_norm _
      _ = ∫ y in ball shiftCenter 1, ‖ρ y • (fderiv ℝ f (u + ε • y) - fderiv ℝ f u)‖ := by
          symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [hρ_supp y hy]
      _ ≤ ∫ y in ball shiftCenter 1, Mρ * ‖fderiv ℝ f (u + ε • y) - fderiv ℝ f u‖ := by
          refine setIntegral_mono_on ?_ (hint_diff.const_mul Mρ) measurableSet_ball fun y _ => ?_
          · exact ((hint_g.sub (hρ_i.smul_const (fderiv ℝ f u))).congr (Eventually.of_forall fun y => by
              dsimp only [Pi.sub_apply]; rw [smul_sub])).norm.integrableOn
          · rw [norm_smul, Real.norm_of_nonneg (hρ_nn y)]
            have hle : ρ y ≤ Mρ := by simpa [Real.norm_of_nonneg (hρ_nn y)] using hMρ y
            exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = Mρ * ∫ y in ball shiftCenter 1, ‖fderiv ℝ f (u + ε • y) - fderiv ℝ f u‖ := integral_const_mul _ _
  have hcv : ∫ y in ball shiftCenter 1, ‖fderiv ℝ f (u + ε • y) - fderiv ℝ f u‖ =
      (ε ^ 2)⁻¹ * ∫ z in ball (u + ε • shiftCenter) ε, ‖fderiv ℝ f z - fderiv ℝ f u‖ := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have heq : ∀ z : Plane,
        (ball (u + ε • shiftCenter) ε).indicator (fun z => ‖fderiv ℝ f z - fderiv ℝ f u‖) z =
        ((ball shiftCenter 1).indicator (fun y => ‖fderiv ℝ f (u + ε • y) - fderiv ℝ f u‖)) (ε⁻¹ • (z - u)) := fun z => by
      have hinv : u + ε • (ε⁻¹ • (z - u)) = z := by
        rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
      have hmem_iff : z ∈ ball (u + ε • shiftCenter) ε ↔ ε⁻¹ • (z - u) ∈ ball shiftCenter 1 := by
        simp only [mem_ball, dist_eq_norm]
        have hsub : z - (u + ε • shiftCenter) = ε • (ε⁻¹ • (z - u) - shiftCenter) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hε.le]
        constructor <;> intro h <;> nlinarith
      by_cases hz : z ∈ ball (u + ε • shiftCenter) ε
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem_iff.mp hz), hinv]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem_iff.mpr hz)]
    simp_rw [heq]
    rw [conv_change_var _ hε u, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_pos hε 2).ne', one_mul]
  have hvol : (volume (closedBall (u + ε • shiftCenter) ε)).toReal = Real.pi * ε ^ 2 := by
    rw [EuclideanSpace.volume_closedBall (ι := Fin 2) (u + ε • shiftCenter) ε]
    have hg : Real.Gamma (1 + 1) = 1 := by
      have := Real.Gamma_nat_eq_factorial 1; simpa using this
    rw [Fintype.card_fin]
    norm_num
    rw [ENNReal.toReal_ofReal hε.le, Real.sq_sqrt Real.pi_pos.le, mul_comm]
  have hball_le : ∫ z in ball (u + ε • shiftCenter) ε, ‖fderiv ℝ f z - fderiv ℝ f u‖ ≤
      ∫ z in closedBall (u + ε • shiftCenter) ε, ‖fderiv ℝ f z - fderiv ℝ f u‖ := by
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ => norm_nonneg _) ball_subset_closedBall.eventuallyLE
    refine (integrableOn_const (hs := measure_closedBall_lt_top.ne) (C := (2 * (K : ℝ)))).mono'
      (((measurable_fderiv ℝ f).sub measurable_const).norm.aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖fderiv ℝ f z - fderiv ℝ f u‖ ≤ ‖fderiv ℝ f z‖ + ‖fderiv ℝ f u‖ := norm_sub_le _ _
          _ ≤ (K : ℝ) + (K : ℝ) := add_le_add (norm_fderiv_le_of_lipschitz ℝ hf) (norm_fderiv_le_of_lipschitz ℝ hf)
          _ = 2 * (K : ℝ) := by ring)
  calc ‖∫ y : Plane, ρ y • (fderiv ℝ f (u + ε • y) - fderiv ℝ f u)‖
      ≤ Mρ * ((ε ^ 2)⁻¹ * ∫ z in ball (u + ε • shiftCenter) ε, ‖fderiv ℝ f z - fderiv ℝ f u‖) := by rwa [← hcv]
    _ ≤ Mρ * ((ε ^ 2)⁻¹ * ∫ z in closedBall (u + ε • shiftCenter) ε, ‖fderiv ℝ f z - fderiv ℝ f u‖) := by
        gcongr
    _ = (Mρ * Real.pi) * ⨍ z in closedBall (u + ε • shiftCenter) ε, ‖fderiv ℝ f z - fderiv ℝ f u‖ ∂volume := by
        rw [setAverage_eq, smul_eq_mul, Measure.real, hvol]
        field_simp [hε.ne', Real.pi_ne_zero]

end FillingArea.Mollify
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.AtlasStokes

variable {N : ℕ}

/-- A finite oriented open-ball atlas covering compact orientable `M`. -/
structure BallAtlas (M : Set (EuclideanSpace ℝ (Fin N))) where
  m : ℕ
  center : Fin m → Plane
  radius : Fin m → ℝ
  radius_pos : ∀ k, 0 < radius k
  φ : Fin m → Plane → EuclideanSpace ℝ (Fin N)
  U : Fin m → Set (EuclideanSpace ℝ (Fin N))
  U_open : ∀ k, IsOpen (U k)
  chart : ∀ k, IsChart M (ball (center k) (radius k)) (φ k)
  img_eq : ∀ k, φ k '' (ball (center k) (radius k) ∩ upperHalf) = M ∩ U k
  orient : ∀ j k, ∀ u ∈ ball (center j) (radius j) ∩ upperHalf,
    ∀ v ∈ ball (center k) (radius k) ∩ upperHalf, φ j u = φ k v →
    0 < (Matrix.of fun a b : Fin 2 =>
      inner ℝ (fderiv ℝ (φ j) u (EuclideanSpace.single a 1))
        (fderiv ℝ (φ k) v (EuclideanSpace.single b 1))).det
  cover : M ⊆ ⋃ k : Fin m, φ k '' (ball (center k) (radius k / 4) ∩ upperHalf)

/-- Existence of a finite oriented open-ball atlas covering compact orientable `M`. -/
lemma exists_ball_atlas {M : Set (EuclideanSpace ℝ (Fin N))}
    (hcomp : IsCompact M) (hor : IsOrientable M) :
    Nonempty (BallAtlas M) := by
  obtain ⟨A, hA_chart, hA_cov, hA_or⟩ := hor
  have hpick : ∀ p ∈ M, ∃ (u : Plane) (r : ℝ) (φ : Plane → EuclideanSpace ℝ (Fin N))
      (U U4 : Set (EuclideanSpace ℝ (Fin N))),
      0 < r ∧ IsOpen U ∧ IsOpen U4 ∧ p ∈ U4 ∧
      IsChart M (ball u r) φ ∧
      φ '' (ball u r ∩ upperHalf) = M ∩ U ∧
      φ '' (ball u (r / 4) ∩ upperHalf) = M ∩ U4 ∧
      ∃ W, (W, φ) ∈ A ∧ ball u r ⊆ W := by
    intro p hp
    obtain ⟨⟨W, φ⟩, hmemA, u, huWH, rfl⟩ := hA_cov p hp
    have hch : IsChart M W φ := hA_chart (W, φ) hmemA
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hch.1.mem_nhds huWH.1)
    obtain ⟨U0, hU0_open, hU0_eq⟩ := hch.2.2.2.2.2
    have hrel_open : ∀ s : Set Plane, IsOpen s → s ⊆ W →
        ∃ V : Set (EuclideanSpace ℝ (Fin N)), IsOpen V ∧ φ '' (s ∩ upperHalf) = M ∩ V := by
      intro s hs_open hs_sub
      have hopen_sub : IsOpen ((Subtype.val : ↥(W ∩ upperHalf) → Plane) ⁻¹' s) :=
        hs_open.preimage continuous_subtype_val
      have himg_open : IsOpen (hch.2.2.2.2.1.toHomeomorph ''
          ((Subtype.val : ↥(W ∩ upperHalf) → Plane) ⁻¹' s)) :=
        hch.2.2.2.2.1.toHomeomorph.isOpenMap _ hopen_sub
      have hsub_eq : Subtype.val '' (hch.2.2.2.2.1.toHomeomorph ''
          ((Subtype.val : ↥(W ∩ upperHalf) → Plane) ⁻¹' s)) = φ '' (s ∩ upperHalf) := by
        ext q; constructor
        · rintro ⟨_, ⟨⟨w, hwWH⟩, hws, rfl⟩, rfl⟩
          exact ⟨w, ⟨hws, hwWH.2⟩, rfl⟩
        · rintro ⟨w, ⟨hws, hwh⟩, rfl⟩
          exact ⟨⟨φ w, ⟨⟨w, ⟨hs_sub hws, hwh⟩⟩, rfl⟩⟩, ⟨⟨w, ⟨hs_sub hws, hwh⟩⟩, hws, rfl⟩, rfl⟩
      obtain ⟨V0, hV0_open, hV0_eq⟩ := isOpen_induced_iff.mp himg_open
      refine ⟨V0 ∩ U0, hV0_open.inter hU0_open, ?_⟩
      ext q; constructor
      · intro hq
        rw [← hsub_eq] at hq
        obtain ⟨⟨q', hq'r⟩, hq'm, rfl⟩ := hq
        have hq'MU : q' ∈ M ∩ U0 := by
          rw [← hU0_eq]; obtain ⟨⟨w, hw⟩, rfl⟩ := hq'r; exact ⟨w, hw, rfl⟩
        have hq'V0 : q' ∈ V0 := by
          have : (⟨q', hq'r⟩ : ↥(range ((W ∩ upperHalf).restrict φ))) ∈ Subtype.val ⁻¹' V0 :=
            hV0_eq.symm ▸ hq'm
          exact this
        exact ⟨hq'MU.1, hq'V0, hq'MU.2⟩
      · rintro ⟨hqM, hqV0, hqU0⟩
        have hqr : q ∈ range ((W ∩ upperHalf).restrict φ) := by
          have : q ∈ φ '' (W ∩ upperHalf) := hU0_eq.symm ▸ ⟨hqM, hqU0⟩
          obtain ⟨w, hw, rfl⟩ := this; exact ⟨⟨w, hw⟩, rfl⟩
        have hq'm : (⟨q, hqr⟩ : ↥(range ((W ∩ upperHalf).restrict φ))) ∈
            hch.2.2.2.2.1.toHomeomorph '' ((Subtype.val : ↥(W ∩ upperHalf) → Plane) ⁻¹' s) := by
          rw [← hV0_eq]; exact hqV0
        rw [← hsub_eq]; exact ⟨⟨q, hqr⟩, hq'm, rfl⟩
    obtain ⟨U, hU_open, hU_eq⟩ := hrel_open (ball u r) isOpen_ball hr_sub
    obtain ⟨U4, hU4_open, hU4_eq⟩ := hrel_open (ball u (r / 4)) isOpen_ball
      ((ball_subset_ball (by linarith)).trans hr_sub)
    have hchart_b : IsChart M (ball u r) φ := by
      refine ⟨isOpen_ball, hch.2.1.mono hr_sub,
        fun w hw => hch.2.2.1 w ⟨hr_sub hw.1, hw.2⟩,
        hch.2.2.2.1.mono (inter_subset_inter_left _ hr_sub), ?_, U, hU_open, hU_eq⟩
      have hemb : Topology.IsEmbedding (fun w : ↥(ball u r ∩ upperHalf) =>
          (⟨w.val, ⟨hr_sub w.property.1, w.property.2⟩⟩ : ↥(W ∩ upperHalf))) :=
        Topology.IsEmbedding.inclusion (inter_subset_inter_left _ hr_sub)
      exact hch.2.2.2.2.1.comp hemb
    have hpU4 : φ u ∈ U4 := (by have : φ u ∈ M ∩ U4 := hU4_eq ▸ ⟨u, ⟨mem_ball_self (by positivity), huWH.2⟩, rfl⟩; exact this.2)
    exact ⟨u, r, φ, U, U4, hr_pos, hU_open, hU4_open, hpU4, hchart_b, hU_eq, hU4_eq, W, hmemA, hr_sub⟩
  choose u r φ U U4 hr hUo hU4o hpU4 hch hUeq hU4eq W hWA hWsub using fun p : ↥M => hpick p.val p.property
  obtain ⟨S, hScov⟩ := hcomp.elim_finite_subcover (fun p : ↥M => U4 p) hU4o fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hpU4 ⟨x, hx⟩⟩
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let idx : Fin S.card → ↥M := fun k => (e k).val
  refine ⟨{
    m := S.card
    center := fun k => u (idx k)
    radius := fun k => r (idx k)
    radius_pos := fun k => hr (idx k)
    φ := fun k => φ (idx k)
    U := fun k => U (idx k)
    U_open := fun k => hUo (idx k)
    chart := fun k => hch (idx k)
    img_eq := fun k => hUeq (idx k)
    orient := fun j k a ha b hb hab =>
      hA_or (W (idx j), φ (idx j)) (hWA (idx j)) (W (idx k), φ (idx k)) (hWA (idx k))
        a ⟨hWsub (idx j) ha.1, ha.2⟩ b ⟨hWsub (idx k) hb.1, hb.2⟩ hab
    cover := fun x hx => by
      obtain ⟨p, hpS, hxU4⟩ := mem_iUnion₂.mp (hScov hx)
      let k : Fin S.card := e.symm ⟨p, hpS⟩
      have hidx : idx k = p := by simp [idx, k]
      refine mem_iUnion.mpr ⟨k, ?_⟩
      rw [hidx, hU4eq p]; exact ⟨hx, hxU4⟩
  }⟩

/-- Every smooth chart of a surface `M` has the exact same boundary points:
if `φ_j u = φ_k v` with `u ∈ W_j ∩ H`, `v ∈ W_k ∩ H`, then `u 1 = 0 ↔ v 1 = 0`. -/
lemma boundary_iff_of_overlap {M : Set (EuclideanSpace ℝ (Fin N))}
    {W V : Set Plane} {φ ψ : Plane → EuclideanSpace ℝ (Fin N)}
    (hφ : IsChart M W φ) (hψ : IsChart M V ψ)
    {u v : Plane} (hu : u ∈ W ∩ upperHalf) (hv : v ∈ V ∩ upperHalf) (heq : φ u = ψ v) :
    u 1 = 0 ↔ v 1 = 0 := by
  have h1 : ∀ {W1 W2 : Set Plane} {f1 f2 : Plane → EuclideanSpace ℝ (Fin N)},
      IsChart M W1 f1 → IsChart M W2 f2 →
      ∀ {a b : Plane}, a ∈ W1 ∩ upperHalf → b ∈ W2 ∩ upperHalf → f1 a = f2 b →
      0 < a 1 → 0 < b 1 := by
    intro W1 W2 f1 f2 hf1 hf2 a b ha hb hab ha_pos
    by_contra hb0
    have hb_eq : b 1 = 0 := le_antisymm (le_of_not_gt hb0) hb.2
    obtain ⟨l, hl⟩ := (fderiv ℝ f2 b).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hf2.2.2.1 b hb))
    let L := LinearMap.toContinuousLinearMap l
    have heL : L.comp (fderiv ℝ f2 b) = (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) :=
      ContinuousLinearMap.ext fun w => DFunLike.congr_fun hl w
    have hLf2 : ContDiffAt ℝ ∞ (L ∘ f2) b :=
      L.contDiff.contDiffAt.comp b (hf2.2.1.contDiffAt (hf2.1.mem_nhds hb.1))
    have hsd : HasStrictFDerivAt (L ∘ f2) (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) b := by
      have := (L.hasStrictFDerivAt (x := f2 b)).comp b
        ((hf2.2.1.contDiffAt (hf2.1.mem_nhds hb.1)).hasStrictFDerivAt (by simp))
      rwa [heL] at this
    let g := (hsd.localInverse (L ∘ f2) _ b) ∘ L
    have hg_sm : ContDiffAt ℝ ∞ g (f2 b) :=
      (hLf2.to_localInverse (n := ∞) hsd.hasFDerivAt (by simp)).comp (f2 b) L.contDiff.contDiffAt
    let T := g ∘ f1
    have hT_sm : ContDiffAt ℝ ∞ T a := (hab ▸ hg_sm).comp a (hf1.2.1.contDiffAt (hf1.1.mem_nhds ha.1))
    have hTa : T a = b := by change g (f1 a) = b; rw [hab]; exact hsd.eventually_left_inverse.self_of_nhds
    have hT_near : ∀ᶠ w in 𝓝 a, w ∈ W1 ∧ T w ∈ W2 ∩ upperHalf ∧ f2 (T w) = f1 w := by
      have hopen : W1 ∩ {w : Plane | 0 < w 1} ∈ 𝓝 a :=
        Filter.inter_mem (hf1.1.mem_nhds ha.1)
          ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).mem_nhds ha_pos)
      have hf1_t : Tendsto f1 (𝓝 a) (𝓝[M] f2 b) := by
        rw [← hab]
        refine tendsto_nhdsWithin_iff.mpr
          ⟨(hf1.2.1.contDiffAt (hf1.1.mem_nhds ha.1)).continuousAt, ?_⟩
        filter_upwards [hopen] with w ⟨hwW, hwpos⟩
        obtain ⟨U, -, hU⟩ := hf1.2.2.2.2.2
        exact (show f1 w ∈ M ∩ U by rw [← hU]; exact ⟨w, ⟨hwW, show 0 ≤ w 1 from le_of_lt hwpos⟩, rfl⟩).1
      obtain ⟨U2, hU2o, hU2e⟩ := hf2.2.2.2.2.2
      have hmem2 : f2 b ∈ M ∩ U2 := by rw [← hU2e]; exact ⟨b, hb, rfl⟩
      have he' := hf2.2.2.2.2.1.map_nhds_eq ⟨b, hb⟩
      have hrange : range ((W2 ∩ upperHalf).restrict f2) = M ∩ U2 := by
        rw [← hU2e]; ext p
        exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
      have hf2b : (W2 ∩ upperHalf).restrict f2 ⟨b, hb⟩ = f2 b := rfl
      rw [hrange, hf2b, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU2o.mem_nhds hmem2.2))] at he'
      have himg : f2 '' ((W2 ∩ upperHalf) ∩ {w : Plane | w ∈ W2 ∧ g (f2 w) = w}) ∈ 𝓝[M] f2 b := by
        rw [← he']
        exact Filter.mem_map.mpr (Filter.mem_of_superset
          ((continuous_subtype_val (p := fun w => w ∈ W2 ∩ upperHalf)).continuousAt.preimage_mem_nhds
            (Filter.inter_mem (hf2.1.mem_nhds hb.1) hsd.eventually_left_inverse))
          fun w hw => ⟨w.val, ⟨w.property, hw⟩, rfl⟩)
      filter_upwards [hopen, hf1_t himg] with w ⟨hwW, _⟩ hw
      obtain ⟨z, ⟨⟨_, hzH⟩, hzW, hgz⟩, hzw⟩ := hw
      have hTw : T w = z := by change g (f1 w) = z; rw [← hzw]; exact hgz
      exact ⟨hwW, hTw ▸ ⟨hzW, hzH⟩, by rw [hTw, hzw]⟩
    have hmin : IsLocalMin (fun w : Plane => (T w) 1) a :=
      hT_near.mono fun w hw => by dsimp only; rw [hTa, hb_eq]; exact hw.2.1.2
    have hfd_zero : fderiv ℝ (fun w : Plane => (T w) 1) a = 0 := hmin.fderiv_eq_zero
    have hfd_T : ∀ v : Plane, (fderiv ℝ T a v) 1 = 0 := fun v => by
      have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp a
        (hT_sm.differentiableAt (by simp)).hasFDerivAt).fderiv
      have := congrArg (fun L : Plane →L[ℝ] ℝ => L v) (hd.symm.trans hfd_zero)
      simpa using this
    have hchain : fderiv ℝ f1 a = (fderiv ℝ f2 b).comp (fderiv ℝ T a) := by
      have hev : (f2 ∘ T) =ᶠ[𝓝 a] f1 := hT_near.mono fun w hw => hw.2.2
      have hcomp : HasFDerivAt (f2 ∘ T) ((fderiv ℝ f2 b).comp (fderiv ℝ T a)) a := by
        have := ((hTa ▸ (hf2.2.1.contDiffAt (hf2.1.mem_nhds hb.1)).differentiableAt (by simp))).hasFDerivAt.comp a
          (hT_sm.differentiableAt (by simp)).hasFDerivAt
        rwa [hTa] at this
      exact (hcomp.congr_of_eventuallyEq hev.symm).fderiv
    let v0 := fderiv ℝ T a (EuclideanSpace.single 0 1)
    let v1 := fderiv ℝ T a (EuclideanSpace.single 1 1)
    have hdep : v0 1 = 0 ∧ v1 1 = 0 := ⟨hfd_T _, hfd_T _⟩
    have hlin : ∃ c d : ℝ, c • v0 + d • v1 = 0 ∧ (c ≠ 0 ∨ d ≠ 0) := by
      by_cases h0 : v0 0 = 0
      · exact ⟨1, 0, by ext i; fin_cases i <;> simp [h0, hdep.1, hdep.2], Or.inl one_ne_zero⟩
      · exact ⟨v1 0, -v0 0, by ext i; fin_cases i <;> simp [h0, hdep.1, hdep.2]; ring, Or.inr (neg_ne_zero.mpr h0)⟩
    obtain ⟨c, d, hceq, hcne⟩ := hlin
    have hpre : fderiv ℝ f1 a (c • EuclideanSpace.single 0 1 + d • EuclideanSpace.single 1 1) = 0 := by
      rw [hchain, ContinuousLinearMap.comp_apply, map_add, map_smul, map_smul]
      change fderiv ℝ f2 b (c • v0 + d • v1) = 0
      rw [hceq, map_zero]
    have hinj := hf1.2.2.1 a ha (hpre.trans (map_zero _).symm)
    rcases hcne with hc | hd
    · exact hc (by simpa using congrArg (fun w : Plane => w 0) hinj)
    · exact hd (by simpa using congrArg (fun w : Plane => w 1) hinj)
  constructor
  · intro hu0; by_contra hvne; exact (lt_irrefl 0) (hu0 ▸ h1 hψ hφ hv hu heq.symm (lt_of_le_of_ne hv.2 (Ne.symm hvne)))
  · intro hv0; by_contra hune; exact (lt_irrefl 0) (hv0 ▸ h1 hφ hψ hu hv heq (lt_of_le_of_ne hu.2 (Ne.symm hune)))

end FillingArea.AtlasStokes
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.BoundaryOrient

variable {N : ℕ}

/-- Smooth Jacobian chain rule in 2D:
`jac2 (f ∘ T) (g ∘ T) u = det(DT u) * jac2 f g (T u)`. -/
lemma jac2_comp {f g : Plane → ℝ} {T : Plane → Plane} {u : Plane}
    (hf : DifferentiableAt ℝ f (T u)) (hg : DifferentiableAt ℝ g (T u))
    (hT : DifferentiableAt ℝ T u) :
    (fderiv ℝ (f ∘ T) u (EuclideanSpace.single 0 1) * fderiv ℝ (g ∘ T) u (EuclideanSpace.single 1 1) -
     fderiv ℝ (f ∘ T) u (EuclideanSpace.single 1 1) * fderiv ℝ (g ∘ T) u (EuclideanSpace.single 0 1)) =
    ((fderiv ℝ T u (EuclideanSpace.single 0 1)) 0 * (fderiv ℝ T u (EuclideanSpace.single 1 1)) 1 -
     (fderiv ℝ T u (EuclideanSpace.single 1 1)) 0 * (fderiv ℝ T u (EuclideanSpace.single 0 1)) 1) *
    (fderiv ℝ f (T u) (EuclideanSpace.single 0 1) * fderiv ℝ g (T u) (EuclideanSpace.single 1 1) -
     fderiv ℝ f (T u) (EuclideanSpace.single 1 1) * fderiv ℝ g (T u) (EuclideanSpace.single 0 1)) := by
  have hcf : fderiv ℝ (f ∘ T) u = (fderiv ℝ f (T u)).comp (fderiv ℝ T u) :=
    (hf.hasFDerivAt.comp u hT.hasFDerivAt).fderiv
  have hcg : fderiv ℝ (g ∘ T) u = (fderiv ℝ g (T u)).comp (fderiv ℝ T u) :=
    (hg.hasFDerivAt.comp u hT.hasFDerivAt).fderiv
  have hexp : ∀ (h : Plane → ℝ) (i : Fin 2),
      fderiv ℝ h (T u) (fderiv ℝ T u (EuclideanSpace.single i 1)) =
      (fderiv ℝ T u (EuclideanSpace.single i 1)) 0 * fderiv ℝ h (T u) (EuclideanSpace.single 0 1) +
      (fderiv ℝ T u (EuclideanSpace.single i 1)) 1 * fderiv ℝ h (T u) (EuclideanSpace.single 1 1) := by
    intro h i
    have hv : fderiv ℝ T u (EuclideanSpace.single i 1) =
        ((fderiv ℝ T u (EuclideanSpace.single i 1)) 0) • EuclideanSpace.single 0 1 +
        ((fderiv ℝ T u (EuclideanSpace.single i 1)) 1) • EuclideanSpace.single 1 1 := by
      ext m; fin_cases m <;> simp
    conv_lhs => rw [hv]
    simp [map_add, map_smul]
  rw [hcf, hcg]
  simp only [ContinuousLinearMap.comp_apply, hexp f 0, hexp f 1, hexp g 0, hexp g 1]
  ring

/-- `LinearMap.det` of `fderiv ℝ T u` matches the explicit 2×2 formula. -/
lemma det_fderiv_eq (T : Plane → Plane) (u : Plane) :
    (fderiv ℝ T u).toLinearMap.det =
    (fderiv ℝ T u (EuclideanSpace.single 0 1)) 0 * (fderiv ℝ T u (EuclideanSpace.single 1 1)) 1 -
    (fderiv ℝ T u (EuclideanSpace.single 1 1)) 0 * (fderiv ℝ T u (EuclideanSpace.single 0 1)) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, LinearMap.toMatrix_apply]

/-- Change-of-variables invariance of `∫ jac2`:
for an orientation-preserving `C¹` diffeomorphism `T` on a measurable set `s ⊆ Plane`
with `0 < det (DT u)` everywhere on `s`:
`∫ u in s, jac2 (f ∘ T) (g ∘ T) u = ∫ v in T '' s, jac2 f g v`! -/
lemma integral_jac2_comp_eq {f g : Plane → ℝ} {T : Plane → Plane} {s : Set Plane}
    (hs : MeasurableSet s) (hT_inj : InjOn T s)
    (hT_deriv : ∀ u ∈ s, HasFDerivWithinAt T (fderiv ℝ T u) s u)
    (hT_pos : ∀ u ∈ s, 0 < (fderiv ℝ T u).toLinearMap.det)
    (hf : ∀ u ∈ s, DifferentiableAt ℝ f (T u))
    (hg : ∀ u ∈ s, DifferentiableAt ℝ g (T u))
    (hT_diff : ∀ u ∈ s, DifferentiableAt ℝ T u) :
    ∫ u in s, (fderiv ℝ (f ∘ T) u (EuclideanSpace.single 0 1) * fderiv ℝ (g ∘ T) u (EuclideanSpace.single 1 1) -
               fderiv ℝ (f ∘ T) u (EuclideanSpace.single 1 1) * fderiv ℝ (g ∘ T) u (EuclideanSpace.single 0 1)) =
    ∫ v in T '' s, (fderiv ℝ f v (EuclideanSpace.single 0 1) * fderiv ℝ g v (EuclideanSpace.single 1 1) -
                    fderiv ℝ f v (EuclideanSpace.single 1 1) * fderiv ℝ g v (EuclideanSpace.single 0 1)) := by
  let J : Plane → ℝ := fun v =>
    fderiv ℝ f v (EuclideanSpace.single 0 1) * fderiv ℝ g v (EuclideanSpace.single 1 1) -
    fderiv ℝ f v (EuclideanSpace.single 1 1) * fderiv ℝ g v (EuclideanSpace.single 0 1)
  have hcv := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs hT_deriv hT_inj J
  rw [hcv]
  refine setIntegral_congr_fun hs fun u hu => ?_
  rw [jac2_comp (hf u hu) (hg u hu) (hT_diff u hu), ← det_fderiv_eq T u,
    smul_eq_mul, abs_of_pos (hT_pos u hu)]

/-- Product rule for `jac2`: `jac2 (a * f) g = a * jac2 f g + f * jac2 a g`. -/
lemma jac2_mul_left {a f g : Plane → ℝ} {u : Plane}
    (ha : DifferentiableAt ℝ a u) (hf : DifferentiableAt ℝ f u) :
    (fderiv ℝ (a * f) u (EuclideanSpace.single 0 1) * fderiv ℝ g u (EuclideanSpace.single 1 1) -
     fderiv ℝ (a * f) u (EuclideanSpace.single 1 1) * fderiv ℝ g u (EuclideanSpace.single 0 1)) =
    a u * (fderiv ℝ f u (EuclideanSpace.single 0 1) * fderiv ℝ g u (EuclideanSpace.single 1 1) -
           fderiv ℝ f u (EuclideanSpace.single 1 1) * fderiv ℝ g u (EuclideanSpace.single 0 1)) +
    f u * (fderiv ℝ a u (EuclideanSpace.single 0 1) * fderiv ℝ g u (EuclideanSpace.single 1 1) -
           fderiv ℝ a u (EuclideanSpace.single 1 1) * fderiv ℝ g u (EuclideanSpace.single 0 1)) := by
  have hd : fderiv ℝ (a * f) u = a u • fderiv ℝ f u + f u • fderiv ℝ a u :=
    (ha.hasFDerivAt.mul hf.hasFDerivAt).fderiv
  rw [hd]; simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Boundary orientation preservation: if `T` maps `{u 1 = 0}` to `{v 1 = 0}` and `{u 1 ≥ 0}` to `{v 1 ≥ 0}`
near `u = (x, 0)` with `det (DT u) > 0`, then `∂_0 T_0 (x, 0) > 0`! -/
lemma boundary_deriv_pos {T : Plane → Plane} {x : ℝ}
    (hT_diff : DifferentiableAt ℝ T (x • (EuclideanSpace.single 0 1 : Plane)))
    (hdet : 0 < (fderiv ℝ T (x • (EuclideanSpace.single 0 1 : Plane))).toLinearMap.det)
    (hbd_zero : ∀ᶠ s in 𝓝 x, (T (s • (EuclideanSpace.single 0 1 : Plane))) 1 = 0)
    (hbd_nn : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ (T (x • (EuclideanSpace.single 0 1 : Plane) + h • (EuclideanSpace.single 1 1 : Plane))) 1) :
    0 < (fderiv ℝ T (x • (EuclideanSpace.single 0 1 : Plane)) (EuclideanSpace.single 0 1)) 0 := by
  let u : Plane := x • (EuclideanSpace.single 0 1 : Plane)
  have hu1 : u 1 = 0 := by simp [u]
  have hT1_0 : (T u) 1 = 0 := hbd_zero.self_of_nhds
  have h01 : (fderiv ℝ T u (EuclideanSpace.single 0 1)) 1 = 0 := by
    have hline : HasDerivAt (fun s : ℝ => s • (EuclideanSpace.single 0 1 : Plane)) (EuclideanSpace.single 0 1) x := by
      simpa using (hasDerivAt_id x).smul_const (EuclideanSpace.single 0 1 : Plane)
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt x
      (hT_diff.hasFDerivAt.comp_hasDerivAt x hline)
    have hzero : HasDerivAt (fun s : ℝ => (T (s • (EuclideanSpace.single 0 1 : Plane))) 1) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hbd_zero
    exact hcomp.unique hzero
  have h11 : 0 ≤ (fderiv ℝ T u (EuclideanSpace.single 1 1)) 1 := by
    have hline : HasDerivAt (fun h : ℝ => u + h • (EuclideanSpace.single 1 1 : Plane)) (EuclideanSpace.single 1 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 1 1 : Plane)).const_add u
    have hT_at : HasFDerivAt T (fderiv ℝ T u) (u + (0 : ℝ) • (EuclideanSpace.single 1 1 : Plane)) := by
      simpa using hT_diff.hasFDerivAt
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hT_at.comp_hasDerivAt (0 : ℝ) hline)
    have ht := hcomp.tendsto_slope_zero_right
    refine ge_of_tendsto ht ?_
    filter_upwards [hbd_nn, self_mem_nhdsWithin] with h hh (hpos : 0 < h)
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul,
      EuclideanSpace.proj, PiLp.proj_apply]
    change 0 ≤ h⁻¹ * ((T (u + h • EuclideanSpace.single 1 1)) 1 - (T u) 1)
    rw [hT1_0, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) hh
  rw [det_fderiv_eq T u, h01, mul_zero, sub_zero] at hdet
  nlinarith

end FillingArea.BoundaryOrient
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.SurfaceArea

variable {N : ℕ}

/-- Smooth bump partition of unity on a finite open-ball atlas:
returns `η k : Plane → ℝ` (`C^∞`, compact support in `closedBall c_k (r_k/3)`, `= 1` on `closedBall c_k (r_k/4)`,
`0 ≤ η k ≤ 1`) and the induced global functions `χ k : ℝ^N → ℝ` with `0 ≤ χ k`, `∑ k, χ k p = 1` on `M`. -/
lemma build_partition {M : Set (EuclideanSpace ℝ (Fin N))} {m : ℕ}
    (center : Fin m → Plane) (radius : Fin m → ℝ) (hpos : ∀ k, 0 < radius k)
    (φ : Fin m → Plane → EuclideanSpace ℝ (Fin N))
    (hchart : ∀ k, IsChart M (ball (center k) (radius k)) (φ k))
    (hcov : M ⊆ ⋃ k : Fin m, φ k '' (ball (center k) (radius k / 4) ∩ upperHalf)) :
    ∃ (η : Fin m → Plane → ℝ) (χ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ k, ContDiff ℝ ∞ (η k)) ∧
      (∀ k, HasCompactSupport (η k)) ∧
      (∀ k u, 0 ≤ η k u ∧ η k u ≤ 1) ∧
      (∀ k, tsupport (η k) ⊆ closedBall (center k) (radius k / 3)) ∧
      (∀ k u, u ∈ closedBall (center k) (radius k / 4) → η k u = 1) ∧
      (∀ k p, 0 ≤ χ k p) ∧
      (∀ p ∈ M, ∑ k : Fin m, χ k p = 1) ∧
      (∀ k u, u ∈ ball (center k) (radius k) ∩ upperHalf →
        χ k (φ k u) = η k u / ∑ l : Fin m,
          @dite ℝ (∃ v ∈ ball (center l) (radius l) ∩ upperHalf, φ l v = φ k u)
            (Classical.propDecidable _) (fun h => η l h.choose) (fun _ => 0)) ∧
      (∀ k p, p ∉ φ k '' (closedBall (center k) (radius k / 3) ∩ upperHalf) → χ k p = 0) := by
  let b : (k : Fin m) → ContDiffBump (center k) := fun k =>
    { rIn := radius k / 4
      rOut := radius k / 3
      rIn_pos := by linarith [hpos k]
      rIn_lt_rOut := by linarith [hpos k] }
  let η : Fin m → Plane → ℝ := fun k u => b k u
  classical
  let ξ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ := fun k p =>
    if h : ∃ v ∈ ball (center k) (radius k) ∩ upperHalf, φ k v = p then η k h.choose else 0
  let S : EuclideanSpace ℝ (Fin N) → ℝ := fun p => ∑ k : Fin m, ξ k p
  let χ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ := fun k p => ξ k p / S p
  have hS_ge_one : ∀ p ∈ M, 1 ≤ S p := by
    intro p hp
    obtain ⟨k0, u0, hu0, rfl⟩ := mem_iUnion.mp (hcov hp)
    have hu0W : u0 ∈ ball (center k0) (radius k0) ∩ upperHalf :=
      ⟨ball_subset_ball (by linarith [hpos k0]) hu0.1, hu0.2⟩
    have hex : ∃ v ∈ ball (center k0) (radius k0) ∩ upperHalf, φ k0 v = φ k0 u0 := ⟨u0, hu0W, rfl⟩
    have hch : hex.choose = u0 := (hchart k0).2.2.2.1 hex.choose_spec.1 hu0W hex.choose_spec.2
    have hξ0 : ξ k0 (φ k0 u0) = 1 := by
      simp only [ξ, dif_pos hex, hch, η]
      exact (b k0).one_of_mem_closedBall (ball_subset_closedBall hu0.1)
    calc (1 : ℝ) = ξ k0 (φ k0 u0) := hξ0.symm
      _ ≤ ∑ k : Fin m, ξ k (φ k0 u0) :=
          Finset.single_le_sum (f := fun k => ξ k (φ k0 u0)) (fun k _ => by
            dsimp only [ξ]; split_ifs with h
            · exact (b k).nonneg
            · exact le_rfl) (Finset.mem_univ k0)
  refine ⟨η, χ, fun k => (b k).contDiff, fun k => (b k).hasCompactSupport,
    fun k u => ⟨(b k).nonneg, (b k).le_one⟩,
    fun k => by rw [(b k).tsupport_eq],
    fun k u hu => (b k).one_of_mem_closedBall hu,
    fun k p => div_nonneg (by dsimp only [ξ]; split_ifs with h; exact (b k).nonneg; exact le_rfl)
      (Finset.sum_nonneg fun l _ => by dsimp only [ξ]; split_ifs with h; exact (b l).nonneg; exact le_rfl),
    fun p hp => by
      have hSp : S p ≠ 0 := by linarith [hS_ge_one p hp]
      dsimp only [χ]; rw [← Finset.sum_div]; exact div_self hSp,
    fun k u hu => by
      have hex : ∃ v ∈ ball (center k) (radius k) ∩ upperHalf, φ k v = φ k u := ⟨u, hu, rfl⟩
      have hch : hex.choose = u := (hchart k).2.2.2.1 hex.choose_spec.1 hu hex.choose_spec.2
      simp only [χ, ξ, dif_pos hex, hch, S],
    fun k p hp => by
      dsimp only [χ, ξ]; split_ifs with h
      · have hnot : h.choose ∉ closedBall (center k) (radius k / 3) := fun hm =>
          hp ⟨h.choose, ⟨hm, h.choose_spec.1.2⟩, h.choose_spec.2⟩
        have h0 : b k h.choose = 0 := (b k).zero_of_le_dist (by
          rw [mem_closedBall] at hnot; push Not at hnot; exact hnot.le)
        simp [η]; left; exact h0
      · simp⟩

end FillingArea.SurfaceArea
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.GlobalStokesLimit

variable {N : ℕ}

/-- McShane extension of a `K`-Lipschitz function on `s ⊆ Plane` to ALL of `Plane`. -/
lemma exists_lipschitz_ext {s : Set Plane} {f : Plane → ℝ} {K : NNReal}
    (hf : LipschitzOnWith K f s) :
    ∃ g : Plane → ℝ, LipschitzWith K g ∧ ∀ x ∈ s, g x = f x := by
  obtain ⟨g, hglip, hgeq⟩ := hf.extend_real
  exact ⟨g, hglip, fun x hx => (hgeq hx).symm⟩

private lemma lineDeriv_real_one_eq_deriv {f : ℝ → ℝ} {s : ℝ} (hf : DifferentiableAt ℝ f s) :
    lineDeriv ℝ f s 1 = deriv f s := by
  have h1 := (hf.hasFDerivAt.hasLineDerivAt (1 : ℝ)).lineDeriv
  have h2 := (hf.hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)).lineDeriv
  rw [h2]; simp [ContinuousLinearMap.toSpanSingleton_apply]

private lemma lineDeriv_real_neg_one_eq_neg {f : ℝ → ℝ} {s : ℝ} :
    lineDeriv ℝ f s (-1) = -lineDeriv ℝ f s 1 := by
  unfold lineDeriv
  have h : (fun t : ℝ => f (s + t • (-1 : ℝ))) = fun t : ℝ => f (s + (-t) • (1 : ℝ)) := by
    ext t; congr 2; ring
  rw [h, deriv_comp_neg (fun u : ℝ => f (s + u • (1 : ℝ))) 0, neg_zero]

/-- 1D IBP limit lemma for boundary integrals:
if `ψ : ℝ → ℝ` is `Kψ`-Lipschitz and vanishes outside `[c, d] ⊂ (a, b)`,
and `gε ε` is `C¹` converging uniformly on `[a, b]` to a `Kg`-Lipschitz function `g`
with a.e. derivative `g'`, then `∫_a^b ψ * deriv (gε ε) → ∫_a^b ψ * g'` as `ε → 0⁺`. -/
lemma tendsto_integral_mul_deriv_of_tendsto_uniform
    {a b c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    {ψ g g' : ℝ → ℝ} {gε : ℝ → ℝ → ℝ} {Kψ Kg : NNReal}
    (hψ_lip : LipschitzWith Kψ ψ)
    (hψ_supp : ∀ s : ℝ, s ∉ Icc c d → ψ s = 0)
    (hg_lip : LipschitzWith Kg g)
    (hg_deriv : ∀ᵐ s : ℝ ∂volume, HasDerivAt g (g' s) s)
    (hgε_c1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiff ℝ 1 (gε ε))
    (hgε_unif : Tendsto (fun ε => sSup ((fun s => |gε ε s - g s|) '' Icc a b)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => ∫ s in a..b, ψ s * deriv (gε ε) s) (𝓝[>] 0)
      (𝓝 (∫ s in a..b, ψ s * g' s)) := by
  have hab : a ≤ b := by linarith
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun s hs => by
      by_contra hnot; exact hs (hψ_supp s hnot)
  have hψ_ae_diff : ∀ᵐ s : ℝ ∂volume, DifferentiableAt ℝ ψ s :=
    hψ_lip.ae_differentiableAt
  have hcut_eq : ∀ (h : ℝ → ℝ), ∫ s : ℝ, ψ s * h s = ∫ s in a..b, ψ s * h s := fun h => by
    rw [intervalIntegral.integral_of_le hab]; symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
    simp [hψ_supp s fun hm => hs ⟨by linarith [hm.1], by linarith [hm.2]⟩]
  have hcut_d : ∀ (h : ℝ → ℝ), ∫ s : ℝ, deriv ψ s * h s = ∫ s in a..b, deriv ψ s * h s := fun h => by
    rw [intervalIntegral.integral_of_le hab]; symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
    have hnot : s ∉ Icc c d := fun hm => hs ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hev : ψ =ᶠ[𝓝 s] 0 :=
      Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hnot) fun t ht => hψ_supp t ht
    simp [hev.deriv_eq]
  have hibp_c1 : ∀ {ε : ℝ}, ContDiff ℝ 1 (gε ε) →
      ∫ s in a..b, ψ s * deriv (gε ε) s = -∫ s in a..b, deriv ψ s * gε ε s := by
    intro ε hc1
    set Mε : ℝ := sSup ((fun s => ‖deriv (gε ε) s‖) '' Icc a b)
    have hMε_nn : 0 ≤ Mε := Real.sSup_nonneg fun y ⟨s, _, hy⟩ => hy ▸ norm_nonneg _
    let L : NNReal := ⟨Mε, hMε_nn⟩
    have hglip_loc : LipschitzOnWith L (gε ε) (Icc a b) :=
      Convex.lipschitzOnWith_of_nnnorm_deriv_le
        (fun s _ => hc1.differentiable one_ne_zero s)
        (fun s hs => by
          show ‖deriv (gε ε) s‖ ≤ Mε
          exact le_csSup (isCompact_Icc.image (hc1.continuous_deriv le_rfl).norm).bddAbove ⟨s, hs, rfl⟩)
        (convex_Icc a b)
    let G : ℝ → ℝ := fun s => gε ε (max a (min b s))
    have hG_lip : LipschitzWith L G := LipschitzWith.of_dist_le_mul fun x y => by
      have hmx : max a (min b x) ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
      have hmy : max a (min b y) ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
      have hcl : dist (max a (min b x)) (max a (min b y)) ≤ dist x y := by
        have hmin : ∀ u v : ℝ, |min b u - min b v| ≤ |u - v| := fun u v => by
          rw [abs_le]; constructor <;> rcases le_total b u with hu | hu <;> rcases le_total b v with hv | hv <;>
            simp [min_eq_left, min_eq_right, hu, hv] <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
        have hmax : ∀ u v : ℝ, |max a u - max a v| ≤ |u - v| := fun u v => by
          rw [abs_le]; constructor <;> rcases le_total a u with hu | hu <;> rcases le_total a v with hv | hv <;>
            simp [max_eq_left, max_eq_right, hu, hv] <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
        simpa [Real.dist_eq] using (hmax (min b x) (min b y)).trans (hmin x y)
      exact (hglip_loc.dist_le_mul _ hmx _ hmy).trans (mul_le_mul_of_nonneg_left hcl L.coe_nonneg)
    have hraw := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure ℝ)) hG_lip hψ_lip hψ_cs (1 : ℝ)
    have hL_eq : ∫ s : ℝ, lineDeriv ℝ G s 1 * ψ s = ∫ s : ℝ, ψ s * deriv (gε ε) s := by
      congr 1 with s
      by_cases hs : s ∈ Icc c d
      · have hev : G =ᶠ[𝓝 s] gε ε :=
          Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [hs.1] : a < s) (by linarith [hs.2] : s < b))
            fun t ht => by simp [G, min_eq_right ht.2.le, max_eq_right ht.1.le]
        have hdG : HasDerivAt G (deriv (gε ε) s) s :=
          (hc1.differentiable one_ne_zero s).hasDerivAt.congr_of_eventuallyEq hev
        rw [lineDeriv_real_one_eq_deriv hdG.differentiableAt, hdG.deriv, mul_comm]
      · simp [hψ_supp s hs]
    have hR_eq : ∫ s : ℝ, lineDeriv ℝ ψ s (-1) * G s = -∫ s : ℝ, deriv ψ s * gε ε s := by
      rw [← integral_neg]
      refine integral_congr_ae (hψ_ae_diff.mono fun s hs => ?_)
      dsimp only
      rw [lineDeriv_real_neg_one_eq_neg, lineDeriv_real_one_eq_deriv hs, neg_mul]
      congr 1
      by_cases hsI : s ∈ Icc c d
      · simp [G, min_eq_right (by linarith [hsI.2] : s ≤ b), max_eq_right (by linarith [hsI.1] : a ≤ s)]
      · have hev : ψ =ᶠ[𝓝 s] 0 :=
          Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hsI) fun t ht => hψ_supp t ht
        simp [hev.deriv_eq]
    rw [← hcut_eq, ← hcut_d, ← hL_eq]
    calc ∫ s : ℝ, lineDeriv ℝ G s 1 * ψ s = ∫ s : ℝ, lineDeriv ℝ ψ s (-1) * G s := hraw
      _ = -∫ s : ℝ, deriv ψ s * gε ε s := hR_eq
  have hibp_g : ∫ s in a..b, ψ s * g' s = -∫ s in a..b, deriv ψ s * g s := by
    have hraw := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure ℝ)) hg_lip hψ_lip hψ_cs (1 : ℝ)
    have hL_eq : ∫ s : ℝ, lineDeriv ℝ g s 1 * ψ s = ∫ s : ℝ, ψ s * g' s :=
      integral_congr_ae (hg_deriv.mono fun s hs => by
        dsimp only
        rw [lineDeriv_real_one_eq_deriv hs.differentiableAt, hs.deriv, mul_comm])
    have hR_eq : ∫ s : ℝ, lineDeriv ℝ ψ s (-1) * g s = -∫ s : ℝ, deriv ψ s * g s := by
      rw [← integral_neg]
      refine integral_congr_ae (hψ_ae_diff.mono fun s hs => ?_)
      dsimp only
      rw [lineDeriv_real_neg_one_eq_neg, lineDeriv_real_one_eq_deriv hs, neg_mul]
    rw [← hcut_eq, ← hcut_d, ← hL_eq]
    calc ∫ s : ℝ, lineDeriv ℝ g s 1 * ψ s = ∫ s : ℝ, lineDeriv ℝ ψ s (-1) * g s := hraw
      _ = -∫ s : ℝ, deriv ψ s * g s := hR_eq
  rw [hibp_g]
  refine (Tendsto.neg ?_).congr' (hgε_c1.mono fun ε h => (hibp_c1 h).symm)
  have hdψ_bd : ∀ s : ℝ, |deriv ψ s| ≤ (Kψ : ℝ) := fun s => by
    simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hψ_lip
  have hdiff_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(∫ s in a..b, deriv ψ s * gε ε s) - ∫ s in a..b, deriv ψ s * g s| ≤
        (Kψ : ℝ) * (b - a) * sSup ((fun s => |gε ε s - g s|) '' Icc a b) := by
    filter_upwards [hgε_c1] with ε hc1
    have hmk_int : ∀ {h : ℝ → ℝ}, Continuous h →
        IntervalIntegrable (fun s => deriv ψ s * h s) volume a b := fun {h} hc => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
      refine (integrableOn_const (C := (Kψ : ℝ) * max Mg 0) (hs := measure_Ioc_lt_top.ne)).mono'
        (((measurable_deriv ψ).mul hc.measurable).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hdψ_bd s) (by
        have hb := hMg s ⟨hs.1.le, hs.2⟩; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)) (abs_nonneg _) Kψ.coe_nonneg
    have hi1 := hmk_int hc1.continuous
    have hi2 := hmk_int hg_lip.continuous
    have heq_f : (fun s => deriv ψ s * gε ε s - deriv ψ s * g s) = fun s => deriv ψ s * (gε ε s - g s) := by
      ext s; ring
    have hbd_cont : Continuous (fun s => |gε ε s - g s|) := (hc1.continuous.sub hg_lip.continuous).abs
    have hbd_bdd : BddAbove ((fun s => |gε ε s - g s|) '' Icc a b) := (isCompact_Icc.image hbd_cont).bddAbove
    calc |(∫ s in a..b, deriv ψ s * gε ε s) - ∫ s in a..b, deriv ψ s * g s|
        = |∫ s in a..b, (deriv ψ s * gε ε s - deriv ψ s * g s)| := by rw [← intervalIntegral.integral_sub hi1 hi2]
      _ = |∫ s in a..b, deriv ψ s * (gε ε s - g s)| := by rw [heq_f]
      _ ≤ ∫ s in a..b, ‖deriv ψ s * (gε ε s - g s)‖ := by
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := fun s => deriv ψ s * (gε ε s - g s)) hab
      _ ≤ ∫ s in a..b, ((Kψ : ℝ) * sSup ((fun s => |gε ε s - g s|) '' Icc a b)) := by
            refine intervalIntegral.integral_mono_on hab (by
              have h1 := (hi1.sub hi2).norm
              exact h1.congr fun s _ => by show ‖deriv ψ s * gε ε s - deriv ψ s * g s‖ = ‖deriv ψ s * (gε ε s - g s)‖; congr 1; ring)
              intervalIntegrable_const fun s hs => ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hdψ_bd s) (le_csSup hbd_bdd ⟨s, hs, rfl⟩) (abs_nonneg _) Kψ.coe_nonneg
      _ = (Kψ : ℝ) * (b - a) * sSup ((fun s => |gε ε s - g s|) '' Icc a b) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hzero : Tendsto (fun ε => (Kψ : ℝ) * (b - a) * sSup ((fun s => |gε ε s - g s|) '' Icc a b)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hgε_unif.const_mul ((Kψ : ℝ) * (b - a))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero)
  filter_upwards [hdiff_le] with ε h
  rw [Real.norm_eq_abs]
  exact h

/-- Global 1D isometry rigidity on an interval: if `|θ x - θ y| = |x - y|` for all `x, y ∈ Ioo ua ub`,
then `θ x = α + ε * x` for a constant `α` and `ε ∈ {1, -1}`! -/
lemma global_isometry_1d_affine {ua ub : ℝ} (hlt : ua < ub) {θ : ℝ → ℝ}
    (hiso : ∀ x ∈ Ioo ua ub, ∀ y ∈ Ioo ua ub, |θ x - θ y| = |x - y|) :
    ∃ (α ε : ℝ), (ε = 1 ∨ ε = -1) ∧ ∀ x ∈ Ioo ua ub, θ x = α + ε * x := by
  let u0 := (ua + ub) / 2
  let u1 := u0 + (ub - ua) / 4
  have hu0 : u0 ∈ Ioo ua ub := ⟨by dsimp [u0]; linarith, by dsimp [u0]; linarith⟩
  have hu1 : u1 ∈ Ioo ua ub := ⟨by dsimp [u1, u0]; linarith, by dsimp [u1, u0]; linarith⟩
  have hd01 : u1 - u0 ≠ 0 := by dsimp [u1]; linarith
  have habs01 : |θ u1 - θ u0| = u1 - u0 := by
    rw [hiso u1 hu1 u0 hu0, abs_of_pos (by dsimp [u1]; linarith)]
  have hsign : θ u1 - θ u0 = u1 - u0 ∨ θ u1 - θ u0 = -(u1 - u0) :=
    abs_eq (by dsimp [u1]; linarith) |>.mp habs01
  rcases hsign with hp | hm
  · refine ⟨θ u0 - u0, 1, Or.inl rfl, fun x hx => ?_⟩
    have h0 : (θ x - θ u0) ^ 2 = (x - u0) ^ 2 := by rw [← sq_abs (θ x - θ u0), ← sq_abs (x - u0), hiso x hx u0 hu0]
    have h1 : (θ x - θ u1) ^ 2 = (x - u1) ^ 2 := by rw [← sq_abs (θ x - θ u1), ← sq_abs (x - u1), hiso x hx u1 hu1]
    have : 2 * (u1 - u0) * (θ x - (θ u0 + (x - u0))) = 0 := by
      calc 2 * (u1 - u0) * (θ x - (θ u0 + (x - u0)))
          = ((θ x - θ u0) ^ 2 - (θ x - θ u1) ^ 2) - ((x - u0) ^ 2 - (x - u1) ^ 2) := by
              rw [show θ u1 = θ u0 + (u1 - u0) by linarith]; ring
        _ = 0 := by rw [h0, h1, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exfalso; exact hd01 (by linarith)
    · linarith
  · refine ⟨θ u0 + u0, -1, Or.inr rfl, fun x hx => ?_⟩
    have h0 : (θ x - θ u0) ^ 2 = (x - u0) ^ 2 := by rw [← sq_abs (θ x - θ u0), ← sq_abs (x - u0), hiso x hx u0 hu0]
    have h1 : (θ x - θ u1) ^ 2 = (x - u1) ^ 2 := by rw [← sq_abs (θ x - θ u1), ← sq_abs (x - u1), hiso x hx u1 hu1]
    have : 2 * (u1 - u0) * (θ x - (θ u0 - (x - u0))) = 0 := by
      calc 2 * (u1 - u0) * (θ x - (θ u0 - (x - u0)))
          = -((θ x - θ u0) ^ 2 - (θ x - θ u1) ^ 2) + ((x - u0) ^ 2 - (x - u1) ^ 2) := by
              rw [show θ u1 = θ u0 - (u1 - u0) by linarith]; ring
        _ = 0 := by rw [h0, h1]; ring
    rcases mul_eq_zero.mp this with h | h
    · exfalso; exact hd01 (by linarith)
    · linarith

namespace LocalGreen

noncomputable def planeEP : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma mp_planeEP :
    MeasurePreserving planeEP (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

noncomputable def mkP (x y : ℝ) : Plane := planeEP.symm (x, y)

@[simp] lemma mkP_0 (x y : ℝ) : mkP x y 0 = x := by
  have := congrArg Prod.fst (planeEP.apply_symm_apply (x, y)); exact this
@[simp] lemma mkP_1 (x y : ℝ) : mkP x y 1 = y := by
  have := congrArg Prod.snd (planeEP.apply_symm_apply (x, y)); exact this

lemma p_eq_mkP (u : Plane) : u = mkP (u 0) (u 1) := by ext i; fin_cases i <;> simp

noncomputable def pderivH (i : Fin 2) (f : Plane → ℝ) (u : Plane) : ℝ :=
  fderivWithin ℝ f upperHalf u (EuclideanSpace.single i 1)

noncomputable def jac2H (f g : Plane → ℝ) (u : Plane) : ℝ :=
  pderivH 0 f u * pderivH 1 g u - pderivH 1 f u * pderivH 0 g u

lemma uniqueDiffWithinAt_upperHalf {u : Plane} (hu : u ∈ upperHalf) :
    UniqueDiffWithinAt ℝ upperHalf u := by
  have hconv : Convex ℝ upperHalf := fun a ha b hb s t hs ht _ => by
    change 0 ≤ (s • a + t • b) 1
    have ha' : 0 ≤ a 1 := ha; have hb' : 0 ≤ b 1 := hb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
  have hne : (interior upperHalf).Nonempty := by
    have hsub : {w : Plane | 0 < w 1} ⊆ interior upperHalf :=
      interior_maximal (fun w (hw : 0 < w 1) => le_of_lt hw)
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    exact ⟨EuclideanSpace.single 1 1, hsub (show (0 : ℝ) < (EuclideanSpace.single 1 (1 : ℝ) : Plane) 1 by simp)⟩
  exact (uniqueDiffOn_convex hconv hne) u hu

def LocalContDiffH (k : WithTop ℕ∞) (f : Plane → ℝ) : Prop :=
  ∀ u ∈ upperHalf, ∃ (V : Set Plane) (f' : Plane → ℝ),
    IsOpen V ∧ u ∈ V ∧ ContDiffOn ℝ k f' V ∧ ∀ w ∈ V ∩ upperHalf, f w = f' w

lemma LocalContDiffH.pderivH_eq {k : WithTop ℕ∞} {f f' : Plane → ℝ} {V : Set Plane} {u : Plane}
    (hk : 1 ≤ k) (hu : u ∈ upperHalf) (hVo : IsOpen V) (huV : u ∈ V)
    (hf' : ContDiffOn ℝ k f' V) (heq : ∀ w ∈ V ∩ upperHalf, f w = f' w) (i : Fin 2) :
    pderivH i f u = fderiv ℝ f' u (EuclideanSpace.single i 1) := by
  have hfd' : DifferentiableAt ℝ f' u := (hf'.contDiffAt (hVo.mem_nhds huV)).differentiableAt (by
    intro h0; subst h0; norm_num at hk)
  have hev : f =ᶠ[𝓝[upperHalf] u] f' :=
    Filter.eventually_of_mem (Filter.inter_mem (nhdsWithin_le_nhds (hVo.mem_nhds huV)) self_mem_nhdsWithin)
      fun w hw => heq w hw
  have hfw := hfd'.hasFDerivAt.hasFDerivWithinAt (s := upperHalf) |>.congr_of_eventuallyEq hev (heq u ⟨huV, hu⟩)
  unfold pderivH
  rw [hfw.fderivWithin (uniqueDiffWithinAt_upperHalf hu)]

lemma LocalContDiffH.continuousOn_pderivH {k : WithTop ℕ∞} {f : Plane → ℝ}
    (hk : 1 ≤ k) (hf : LocalContDiffH k f) (i : Fin 2) :
    ContinuousOn (pderivH i f) upperHalf := by
  intro u hu
  obtain ⟨V, f', hVo, huV, hf', heq⟩ := hf u hu
  have hc : ContinuousOn (fun w => fderiv ℝ f' w (EuclideanSpace.single i 1)) V :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
      (hf'.continuousOn_fderiv_of_isOpen hVo hk)
  refine (hc.continuousAt (hVo.mem_nhds huV)).continuousWithinAt.congr_of_eventuallyEq ?_
    (LocalContDiffH.pderivH_eq hk hu hVo huV hf' heq i)
  filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (hVo.mem_nhds huV)) self_mem_nhdsWithin] with w hw
  exact LocalContDiffH.pderivH_eq hk hw.2 hVo hw.1 hf' heq i

lemma LocalContDiffH.continuousOn {k : WithTop ℕ∞} {f : Plane → ℝ} (hf : LocalContDiffH k f) :
    ContinuousOn f upperHalf := by
  intro u hu
  obtain ⟨V, f', hVo, huV, hf', heq⟩ := hf u hu
  refine (hf'.continuousOn.continuousAt (hVo.mem_nhds huV)).continuousWithinAt.congr_of_eventuallyEq ?_ (heq u ⟨huV, hu⟩)
  filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (hVo.mem_nhds huV)) self_mem_nhdsWithin] with w hw
  exact heq w hw

set_option maxHeartbeats 400000 in
theorem green_jac2H_eq_boundary {f g : Plane → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : LocalContDiffH 1 f) (hg : LocalContDiffH 2 g)
    (hsupp : ∀ u ∈ upperHalf, R ≤ ‖u‖ → f u = 0) :
    ∫ u in upperHalf, jac2H f g u = ∫ x : ℝ, f (mkP x 0) * pderivH 0 g (mkP x 0) := by
  have hH_meas : MeasurableSet upperHalf :=
    measurableSet_le measurable_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable
  let p : Plane → ℝ := fun u => f u * pderivH 1 g u
  let q : Plane → ℝ := fun u => f u * pderivH 0 g u
  have hdg_c1 : ∀ i : Fin 2, LocalContDiffH 1 (pderivH i g) := fun i u hu => by
    obtain ⟨V, g', hV, huV, hg', heq⟩ := hg u hu
    have hfder : ContDiffOn ℝ 1 (fderiv ℝ g') V := hg'.fderiv_of_isOpen hV (by decide)
    have hclm : ContDiff ℝ 1 (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1 : Plane)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1 : Plane)).contDiff
    refine ⟨V, fun w => fderiv ℝ g' w (EuclideanSpace.single i 1), hV, huV,
      hclm.comp_contDiffOn hfder,
      fun w hw => LocalContDiffH.pderivH_eq (by norm_num) hw.2 hV hw.1 hg' heq i⟩
  have hp_c1 : LocalContDiffH 1 p := fun u hu => by
    obtain ⟨V1, f', hV1, hu1, hf', heq1⟩ := hf u hu
    obtain ⟨V2, d', hV2, hu2, hd', heq2⟩ := hdg_c1 1 u hu
    exact ⟨V1 ∩ V2, fun w => f' w * d' w, hV1.inter hV2, ⟨hu1, hu2⟩,
      (hf'.mono inter_subset_left).mul (hd'.mono inter_subset_right),
      fun w hw => by dsimp only [p]; rw [heq1 w ⟨hw.1.1, hw.2⟩, heq2 w ⟨hw.1.2, hw.2⟩]⟩
  have hq_c1 : LocalContDiffH 1 q := fun u hu => by
    obtain ⟨V1, f', hV1, hu1, hf', heq1⟩ := hf u hu
    obtain ⟨V2, d', hV2, hu2, hd', heq2⟩ := hdg_c1 0 u hu
    exact ⟨V1 ∩ V2, fun w => f' w * d' w, hV1.inter hV2, ⟨hu1, hu2⟩,
      (hf'.mono inter_subset_left).mul (hd'.mono inter_subset_right),
      fun w hw => by dsimp only [q]; rw [heq1 w ⟨hw.1.1, hw.2⟩, heq2 w ⟨hw.1.2, hw.2⟩]⟩
  have hpt : ∀ u ∈ upperHalf, pderivH 0 p u - pderivH 1 q u = jac2H f g u := by
    intro u hu
    obtain ⟨V1, f', hV1, hu1, hf', heq1⟩ := hf u hu
    obtain ⟨V2, g', hV2, hu2, hg', heq2⟩ := hg u hu
    let V := V1 ∩ V2; have hVo : IsOpen V := hV1.inter hV2; have huV : u ∈ V := ⟨hu1, hu2⟩
    have hf1 : ContDiffOn ℝ 1 f' V := hf'.mono inter_subset_left
    have hg2 : ContDiffOn ℝ 2 g' V := hg'.mono inter_subset_right
    have hfder : ContDiffOn ℝ 1 (fderiv ℝ g') V := hg2.fderiv_of_isOpen hVo (by decide)
    have hdg0 : ContDiffOn ℝ 1 (fun w => fderiv ℝ g' w (EuclideanSpace.single 0 1)) V :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1 : Plane)).contDiff.comp_contDiffOn hfder
    have hdg1 : ContDiffOn ℝ 1 (fun w => fderiv ℝ g' w (EuclideanSpace.single 1 1)) V :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1 : Plane)).contDiff.comp_contDiffOn hfder
    have hp_eq := LocalContDiffH.pderivH_eq (f := p) le_rfl hu hVo huV (hf1.mul hdg1) (fun w hw => by
      dsimp only [p]; rw [heq1 w ⟨hw.1.1, hw.2⟩, LocalContDiffH.pderivH_eq (by norm_num) hw.2 hV2 hw.1.2 hg' heq2 1]) 0
    have hq_eq := LocalContDiffH.pderivH_eq (f := q) le_rfl hu hVo huV (hf1.mul hdg0) (fun w hw => by
      dsimp only [q]; rw [heq1 w ⟨hw.1.1, hw.2⟩, LocalContDiffH.pderivH_eq (by norm_num) hw.2 hV2 hw.1.2 hg' heq2 0]) 1
    have hsym : fderiv ℝ (fun w => fderiv ℝ g' w (EuclideanSpace.single 1 1)) u (EuclideanSpace.single 0 1) =
        fderiv ℝ (fun w => fderiv ℝ g' w (EuclideanSpace.single 0 1)) u (EuclideanSpace.single 1 1) := by
      have h2 := ((hg2.contDiffAt (hVo.mem_nhds huV)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.hasFDerivAt
      have hsymm := (hg2.contDiffAt (hVo.mem_nhds huV)).isSymmSndFDerivAt (by norm_num)
      have ha : fderiv ℝ (fun w => fderiv ℝ g' w (EuclideanSpace.single 1 1)) u (EuclideanSpace.single 0 1) =
          fderiv ℝ (fderiv ℝ g') u (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
        have := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).hasFDerivAt.comp u h2).fderiv
        rw [show (fun w => fderiv ℝ g' w (EuclideanSpace.single 1 1)) = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)) ∘ fderiv ℝ g' from rfl, this]; simp
      have hb : fderiv ℝ (fun w => fderiv ℝ g' w (EuclideanSpace.single 0 1)) u (EuclideanSpace.single 1 1) =
          fderiv ℝ (fderiv ℝ g') u (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
        have := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).hasFDerivAt.comp u h2).fderiv
        rw [show (fun w => fderiv ℝ g' w (EuclideanSpace.single 0 1)) = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)) ∘ fderiv ℝ g' from rfl, this]; simp
      rw [ha, hb]; exact hsymm.eq _ _
    have hd_f := (hf1.contDiffAt (hVo.mem_nhds huV)).differentiableAt one_ne_zero
    have hd_g0 := (hdg0.contDiffAt (hVo.mem_nhds huV)).differentiableAt one_ne_zero
    have hd_g1 := (hdg1.contDiffAt (hVo.mem_nhds huV)).differentiableAt one_ne_zero
    have hmul1 : fderiv ℝ (fun w => f' w * fderiv ℝ g' w (EuclideanSpace.single 1 1)) u =
        f' u • fderiv ℝ (fun w => fderiv ℝ g' w (EuclideanSpace.single 1 1)) u +
        fderiv ℝ g' u (EuclideanSpace.single 1 1) • fderiv ℝ f' u :=
      (hd_f.hasFDerivAt.mul hd_g1.hasFDerivAt).fderiv
    have hmul0 : fderiv ℝ (fun w => f' w * fderiv ℝ g' w (EuclideanSpace.single 0 1)) u =
        f' u • fderiv ℝ (fun w => fderiv ℝ g' w (EuclideanSpace.single 0 1)) u +
        fderiv ℝ g' u (EuclideanSpace.single 0 1) • fderiv ℝ f' u :=
      (hd_f.hasFDerivAt.mul hd_g0.hasFDerivAt).fderiv
    rw [hp_eq, hq_eq, hmul1, hmul0]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hsym]; unfold jac2H
    rw [LocalContDiffH.pderivH_eq le_rfl hu hV1 hu1 hf' heq1 0,
      LocalContDiffH.pderivH_eq le_rfl hu hV1 hu1 hf' heq1 1,
      LocalContDiffH.pderivH_eq (by norm_num) hu hV2 hu2 hg' heq2 0,
      LocalContDiffH.pderivH_eq (by norm_num) hu hV2 hu2 hg' heq2 1]; ring
  have hzero_out : ∀ {h : Plane → ℝ}, (∀ u ∈ upperHalf, R ≤ ‖u‖ → h u = 0) →
      ∀ u ∈ upperHalf, R + 1 ≤ ‖u‖ → h u = 0 ∧ ∀ i : Fin 2, pderivH i h u = 0 := fun {h} hz u hu hnorm => by
    have hev : h =ᶠ[𝓝[upperHalf] u] 0 :=
      Filter.eventually_of_mem (Filter.inter_mem (nhdsWithin_le_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : R < ‖u‖))) self_mem_nhdsWithin)
        fun w hw => hz w hw.2 (le_of_lt hw.1)
    refine ⟨hz u hu (by linarith), fun i => ?_⟩
    unfold pderivH
    rw [(hasFDerivWithinAt_const (0 : ℝ) u upperHalf |>.congr_of_eventuallyEq hev (hz u hu (by linarith))).fderivWithin (uniqueDiffWithinAt_upperHalf hu)]
    simp
  have hp_zero : ∀ u ∈ upperHalf, R ≤ ‖u‖ → p u = 0 := fun u hu h => by simp [p, hsupp u hu h]
  have hq_zero : ∀ u ∈ upperHalf, R ≤ ‖u‖ → q u = 0 := fun u hu h => by simp [q, hsupp u hu h]
  have hint_UH : ∀ {h : Plane → ℝ}, ContinuousOn h upperHalf → (∀ u ∈ upperHalf, R + 1 ≤ ‖u‖ → h u = 0) →
      IntegrableOn h upperHalf volume := fun {h} hc hz => by
    have hK : IsCompact (closedBall (0 : Plane) (R + 1) ∩ upperHalf) :=
      (isCompact_closedBall 0 (R + 1)).inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
    have hKm : MeasurableSet (closedBall (0 : Plane) (R + 1) ∩ upperHalf) := measurableSet_closedBall.inter hH_meas
    refine (integrable_indicator_iff hH_meas).mp ?_
    have heq : upperHalf.indicator h = (closedBall (0 : Plane) (R + 1) ∩ upperHalf).indicator h := by
      ext u; by_cases hu : u ∈ upperHalf
      · by_cases hb : u ∈ closedBall (0 : Plane) (R + 1)
        · simp [Set.indicator, hu, hb]
        · rw [mem_closedBall, dist_zero_right] at hb; push Not at hb
          simp [Set.indicator, hu, (by rwa [mem_closedBall, dist_zero_right, not_le] : u ∉ closedBall (0 : Plane) (R + 1)), hz u hu hb.le]
      · simp [Set.indicator, hu]
    rw [heq]; exact (integrable_indicator_iff hKm).mpr ((hc.mono inter_subset_right).integrableOn_compact hK)
  have hdp_int := hint_UH (hp_c1.continuousOn_pderivH le_rfl 0) fun u hu hn => (hzero_out hp_zero u hu hn).2 0
  have hdq_int := hint_UH (hq_c1.continuousOn_pderivH le_rfl 1) fun u hu hn => (hzero_out hq_zero u hu hn).2 1
  have hcomp_eq : ∀ (h : Plane → ℝ) (u : Plane),
      upperHalf.indicator h u = (if 0 ≤ (planeEP u).2 then h (mkP (planeEP u).1 (planeEP u).2) else 0) := fun h u => by
    have h1 : (planeEP u).1 = u 0 := rfl
    have h2 : (planeEP u).2 = u 1 := rfl
    rw [h1, h2, ← p_eq_mkP u]; rfl
  have hprod_of : ∀ {h : Plane → ℝ}, IntegrableOn h upperHalf volume →
      Integrable (fun r : ℝ × ℝ => if 0 ≤ r.2 then h (mkP r.1 r.2) else 0)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := fun {h} hi => by
    rw [← Measure.volume_eq_prod, ← mp_planeEP.integrable_comp_emb planeEP.measurableEmbedding]
    exact ((integrable_indicator_iff hH_meas).mpr hi).congr (Eventually.of_forall (hcomp_eq h))
  have hto_prod : ∀ {h : Plane → ℝ}, IntegrableOn h upperHalf volume →
      ∫ u in upperHalf, h u = ∫ r : ℝ × ℝ, (if 0 ≤ r.2 then h (mkP r.1 r.2) else 0) := fun {h} _ => by
    rw [← integral_indicator hH_meas, ← mp_planeEP.integral_comp planeEP.measurableEmbedding
      (fun r : ℝ × ℝ => if 0 ≤ r.2 then h (mkP r.1 r.2) else 0)]
    exact integral_congr_ae (Eventually.of_forall (hcomp_eq h))
  have hnorm_ge : ∀ x y : ℝ, |x| ≤ ‖mkP x y‖ ∧ |y| ≤ ‖mkP x y‖ := fun x y => by
    have hsq : x ^ 2 + y ^ 2 = ‖mkP x y‖ ^ 2 := by
      have := EuclideanSpace.norm_sq_eq (mkP x y); simp [Fin.sum_univ_two, pow_two] at this; linarith
    exact ⟨by nlinarith [sq_abs x, abs_nonneg x, norm_nonneg (mkP x y)],
           by nlinarith [sq_abs y, abs_nonneg y, norm_nonneg (mkP x y)]⟩
  have hI0 : ∫ u in upperHalf, pderivH 0 p u = 0 := by
    rw [hto_prod hdp_int, Measure.volume_eq_prod, integral_prod_symm _ (hprod_of hdp_int)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    change (∫ x : ℝ, if 0 ≤ y then pderivH 0 p (mkP x y) else 0) = 0
    by_cases hy : 0 ≤ y
    · simp_rw [if_pos hy]
      have hcut : ∫ x : ℝ, pderivH 0 p (mkP x y) = ∫ x in (-(R + 1))..(R + 1), pderivH 0 p (mkP x y) := by
        rw [intervalIntegral.integral_of_le (by linarith)]; symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have habs : R + 1 ≤ |x| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with h | h <;> [rw [abs_of_nonpos (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
        exact (hzero_out hp_zero (mkP x y) (by simpa [upperHalf] using hy) (habs.trans (hnorm_ge x y).1)).2 0
      have hd_x : ∀ x : ℝ, HasDerivAt (fun t : ℝ => p (mkP t y)) (pderivH 0 p (mkP x y)) x := fun x => by
        obtain ⟨V, p', hVo, hmem, hp', heq⟩ := hp_c1 (mkP x y) (by simpa [upperHalf] using hy)
        have hline : HasDerivAt (fun t : ℝ => mkP t y) (EuclideanSpace.single 0 1) x := by
          rw [show (fun t : ℝ => mkP t y) = fun t => mkP 0 y + t • EuclideanSpace.single 0 1 by
            ext t i; fin_cases i <;> simp]
          simpa using ((hasDerivAt_id x).smul_const (EuclideanSpace.single 0 1)).const_add (mkP 0 y)
        have h1 := ((hp'.contDiffAt (hVo.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hline
        have hev : (fun t : ℝ => p (mkP t y)) =ᶠ[𝓝 x] fun t => p' (mkP t y) :=
          Filter.eventually_of_mem (hline.continuousAt.preimage_mem_nhds (hVo.mem_nhds hmem))
            fun t ht => heq (mkP t y) ⟨ht, by simpa [upperHalf] using hy⟩
        rw [LocalContDiffH.pderivH_eq le_rfl (by simpa [upperHalf] using hy) hVo hmem hp' heq 0]
        exact h1.congr_of_eventuallyEq hev
      have hline_cont : Continuous (fun t : ℝ => mkP t y) := by
        have heq_l : (fun t : ℝ => mkP t y) = fun t => mkP 0 y + t • EuclideanSpace.single 0 1 := by
          ext t i; fin_cases i <;> simp
        rw [heq_l]
        exact continuous_const.add (continuous_id.smul continuous_const)
      have hc_x : Continuous (fun x : ℝ => pderivH 0 p (mkP x y)) :=
        (hp_c1.continuousOn_pderivH le_rfl 0).comp_continuous hline_cont (fun x => by simpa [upperHalf] using hy)
      rw [hcut, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd_x x) (hc_x.intervalIntegrable _ _)]
      have hn1 : R ≤ ‖mkP (R + 1) y‖ := by
        have := (hnorm_ge (R + 1) y).1; rw [abs_of_pos (by linarith)] at this; linarith
      have hn2 : R ≤ ‖mkP (-(R + 1)) y‖ := by
        have := (hnorm_ge (-(R + 1)) y).1; rw [abs_neg, abs_of_pos (by linarith)] at this; linarith
      rw [hp_zero _ (by simpa [upperHalf] using hy) hn1, hp_zero _ (by simpa [upperHalf] using hy) hn2, sub_self]
    · simp [hy]
  have hI1 : ∫ u in upperHalf, pderivH 1 q u = -∫ x : ℝ, q (mkP x 0) := by
    rw [hto_prod hdq_int, Measure.volume_eq_prod, integral_prod _ (hprod_of hdq_int)]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, (if 0 ≤ y then pderivH 1 q (mkP x y) else 0) = -q (mkP x 0) := fun x => by
      have hcut : ∫ y : ℝ, (if 0 ≤ y then pderivH 1 q (mkP x y) else 0) =
          ∫ y in (0 : ℝ)..(R + 1), pderivH 1 q (mkP x y) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        rw [show ∫ y in Ioc (0 : ℝ) (R + 1), pderivH 1 q (mkP x y) =
            ∫ y in Ioc (0 : ℝ) (R + 1), (if 0 ≤ y then pderivH 1 q (mkP x y) else 0) from
          setIntegral_congr_fun measurableSet_Ioc fun y hy => (if_pos hy.1.le).symm,
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.mpr (show (volume : Measure ℝ) {y : ℝ | ¬y ≠ 0} = 0 by simp)] with y hy
        by_cases hm : y ∈ Ioc (0 : ℝ) (R + 1)
        · rw [Set.indicator_of_mem hm, if_pos hm.1.le]
        · rw [Set.indicator_of_notMem hm]
          by_cases hle : y ≤ 0
          · exact if_neg (not_le.mpr (lt_of_le_of_ne hle hy))
          · have hgt : R + 1 < y := lt_of_not_ge fun hle' => hm ⟨lt_of_not_ge hle, hle'⟩
            rw [if_pos (by linarith)]
            exact (hzero_out hq_zero (mkP x y) (by simpa [upperHalf] using (by linarith : 0 ≤ y))
              (by have := (hnorm_ge x y).2; rw [abs_of_pos (by linarith : 0 < y)] at this; linarith)).2 1
      have hline_c : Continuous (fun t : ℝ => mkP x t) := by
        have heq_l : (fun t : ℝ => mkP x t) = fun t => mkP x 0 + t • EuclideanSpace.single 1 1 := by
          ext t i; fin_cases i <;> simp
        rw [heq_l]
        exact continuous_const.add (continuous_id.smul continuous_const)
      have hcont_y : ContinuousOn (fun y : ℝ => q (mkP x y)) (Icc 0 (R + 1)) :=
        hq_c1.continuousOn.comp hline_c.continuousOn fun y hy => by simpa [upperHalf] using hy.1
      have hd_y : ∀ y ∈ Ioo (0 : ℝ) (R + 1), HasDerivAt (fun t : ℝ => q (mkP x t)) (pderivH 1 q (mkP x y)) y := fun y hy => by
        obtain ⟨V, q', hVo, hmem, hq', heq⟩ := hq_c1 (mkP x y) (by simpa [upperHalf] using hy.1.le)
        have hline : HasDerivAt (fun t : ℝ => mkP x t) (EuclideanSpace.single 1 1) y := by
          rw [show (fun t : ℝ => mkP x t) = fun t => mkP x 0 + t • EuclideanSpace.single 1 1 by
            ext t i; fin_cases i <;> simp]
          simpa using ((hasDerivAt_id y).smul_const (EuclideanSpace.single 1 1)).const_add (mkP x 0)
        have h1 := ((hq'.contDiffAt (hVo.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt y hline
        have hev : (fun t : ℝ => q (mkP x t)) =ᶠ[𝓝 y] fun t => q' (mkP x t) :=
          Filter.eventually_of_mem (Filter.inter_mem (hline.continuousAt.preimage_mem_nhds (hVo.mem_nhds hmem)) (Ioi_mem_nhds hy.1))
            fun t ⟨htV, ht0⟩ => heq (mkP x t) ⟨htV, by simpa [upperHalf] using le_of_lt ht0⟩
        rw [LocalContDiffH.pderivH_eq le_rfl (by simpa [upperHalf] using hy.1.le) hVo hmem hq' heq 1]
        exact h1.congr_of_eventuallyEq hev
      have hi_y : IntervalIntegrable (fun y : ℝ => pderivH 1 q (mkP x y)) volume 0 (R + 1) :=
        ((hq_c1.continuousOn_pderivH le_rfl 1).comp hline_c.continuousOn fun y hy => by
          simpa [upperHalf] using (by rw [uIcc_of_le (by linarith)] at hy; exact hy.1)).intervalIntegrable
      rw [hcut, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont_y hd_y hi_y]
      have hn : R ≤ ‖mkP x (R + 1)‖ := by
        have := (hnorm_ge x (R + 1)).2; rw [abs_of_pos (by linarith)] at this; linarith
      rw [hq_zero _ (by simpa [upperHalf] using (by linarith : 0 ≤ R + 1)) hn, zero_sub]
    simp_rw [hinner]; exact integral_neg _
  rw [setIntegral_congr_fun hH_meas fun u hu => (hpt u hu).symm, integral_sub hdp_int hdq_int, hI0, hI1]; ring

end LocalGreen

end FillingArea.GlobalStokesLimit
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.BoundaryCompat

variable {N : ℕ}

private noncomputable def e0 : Plane := EuclideanSpace.single 0 1

private noncomputable def mkP0 (x : ℝ) : Plane := x • e0

private lemma mkP0_zero (x : ℝ) : mkP0 x 0 = x := by simp [mkP0, e0]
private lemma mkP0_one (x : ℝ) : mkP0 x 1 = 0 := by simp [mkP0, e0]

private lemma chord_1d {s : Set (EuclideanSpace ℝ (Fin N))} (hs : IsPreconnected s)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ s) (hy : y ∈ s) :
    ENNReal.ofReal (dist x y) ≤ μH[1] s := by
  have hl : LipschitzWith 1 (fun z => dist z y) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa using dist_dist_dist_le_left a b y
  have h := (measure_mono (μ := μH[1]) (hs.intermediate_value hy hx
    (show ContinuousOn (fun z => dist z y) s from hl.continuous.continuousOn))).trans
    (hl.hausdorffMeasure_image_le (d := 1) zero_le_one s)
  simpa [hausdorffMeasure_real, Real.volume_Icc] using h

/-- For a `C¹` injective curve `γ : ℝ → ℝ^N` on an open interval `I` with nonvanishing derivative `γ'`,
`μH[1] (γ '' Icc s1 s2) = ENNReal.ofReal (∫ t in s1..s2, ‖γ' t‖)`. -/
lemma hausdorff_image_eq_arcLength {a b : ℝ} {γ γ' : ℝ → EuclideanSpace ℝ (Fin N)}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hc : ContinuousOn γ' (Ioo a b))
    (hne : ∀ t ∈ Ioo a b, γ' t ≠ 0)
    (hinj : InjOn γ (Ioo a b))
    {s1 s2 : ℝ} (hs1 : s1 ∈ Ioo a b) (hs2 : s2 ∈ Ioo a b) (hle : s1 ≤ s2) :
    μH[1] (γ '' Icc s1 s2) = ENNReal.ofReal (∫ t in s1..s2, ‖γ' t‖) := by
  have : NullSingletonClass (μH[1] : Measure (EuclideanSpace ℝ (Fin N))) :=
    Measure.nullSingletonClass_hausdorff _ one_pos
  have hsub : Icc s1 s2 ⊆ Ioo a b := fun t ht => ⟨lt_of_lt_of_le hs1.1 ht.1, lt_of_le_of_lt ht.2 hs2.2⟩
  have hγc : ContinuousOn γ (Icc s1 s2) := fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt
  have hnc : ContinuousOn (fun t => ‖γ' t‖) (Icc s1 s2) := (hc.mono hsub).norm
  have hL_nn : 0 ≤ ∫ t in s1..s2, ‖γ' t‖ := intervalIntegral.integral_nonneg hle fun _ _ => norm_nonneg _
  rcases hle.eq_or_lt with rfl | hlt
  · simp [measure_singleton]
  let σ : ℝ → ℝ := fun t => ∫ u in s1..t, ‖γ' u‖
  have hσ_mono : MonotoneOn σ (Icc s1 s2) := fun x hx y hy hxy =>
    sub_nonneg.mp (by
      have hi : ∀ u v, u ∈ Icc s1 s2 → v ∈ Icc s1 s2 → IntervalIntegrable (fun t => ‖γ' t‖) volume u v :=
        fun u v hu hv => (hnc.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
      have := intervalIntegral.integral_add_adjacent_intervals (hi s1 x ⟨le_rfl, hlt.le⟩ hx) (hi x y hx hy)
      dsimp [σ]; rw [← this, add_sub_cancel_left]
      exact intervalIntegral.integral_nonneg hxy fun _ _ => norm_nonneg _)
  have hdist_le : ∀ x ∈ Icc s1 s2, ∀ y ∈ Icc s1 s2, x ≤ y → dist (γ x) (γ y) ≤ σ y - σ x := by
    intro x hx y hy hxy
    have hi : IntervalIntegrable γ' volume x y :=
      (hc.mono (by rw [uIcc_of_le hxy]; exact (Icc_subset_Icc hx.1 hy.2).trans hsub)).intervalIntegrable
    have hni : IntervalIntegrable (fun t => ‖γ' t‖) volume x y :=
      (hnc.mono (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx.1 hy.2)).intervalIntegrable (μ := volume)
    have hftc : γ y - γ x = ∫ t in x..y, γ' t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub (by
        rw [uIcc_of_le hxy] at ht; exact ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩))) hi).symm
    have hsub_eq : σ y - σ x = ∫ t in x..y, ‖γ' t‖ := by
      have hi1 := (hnc.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable (μ := volume)
      dsimp [σ]; rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hni, add_sub_cancel_left]
    rw [dist_eq_norm, norm_sub_rev, hftc, hsub_eq]
    exact intervalIntegral.norm_integral_le_integral_norm hxy
  have hup : μH[1] (γ '' Icc s1 s2) ≤ ENNReal.ofReal (σ s2) := by
    let g : ℝ → EuclideanSpace ℝ (Fin N) := γ ∘ Function.invFunOn σ (Icc s1 s2)
    have hge : ∀ x ∈ Icc s1 s2, g (σ x) = γ x := fun x hx => by
      obtain ⟨hu, hv⟩ := Function.invFunOn_pos (f := σ) (s := Icc s1 s2) (b := σ x) ⟨x, hx, rfl⟩
      apply dist_le_zero.mp
      rcases le_total (Function.invFunOn σ (Icc s1 s2) (σ x)) x with l | l
      · exact (hdist_le _ hu x hx l).trans (by rw [hv, sub_self])
      · rw [dist_comm]; exact (hdist_le x hx _ hu l).trans (by rw [hv, sub_self])
    have hglip : LipschitzOnWith 1 g (σ '' Icc s1 s2) :=
      lipschitzOnWith_iff_dist_le_mul.mpr fun _ ⟨x, hx, hx'⟩ _ ⟨y, hy, hy'⟩ => by
        subst hx' hy'; rw [hge x hx, hge y hy, NNReal.coe_one, one_mul, Real.dist_eq]
        rcases le_total x y with l | l
        · rw [abs_sub_comm]; exact (hdist_le x hx y hy l).trans (le_abs_self _)
        · rw [dist_comm]; exact (hdist_le y hy x hx l).trans (le_abs_self _)
    have himg : γ '' Icc s1 s2 = g '' (σ '' Icc s1 s2) := by
      rw [image_image]; exact image_congr fun x hx => (hge x hx).symm
    have hsub_s : σ '' Icc s1 s2 ⊆ Icc 0 (σ s2) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨show 0 ≤ σ x from by simpa [σ] using hσ_mono ⟨le_rfl, hlt.le⟩ hx hx.1, hσ_mono hx ⟨hlt.le, le_rfl⟩ hx.2⟩
    rw [himg]
    refine (hglip.hausdorffMeasure_image_le (d := 1) zero_le_one).trans ?_
    rw [ENNReal.coe_one, ENNReal.rpow_one, one_mul]
    exact (measure_mono hsub_s).trans (by rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero])
  have hlow : ENNReal.ofReal (σ s2) ≤ μH[1] (γ '' Icc s1 s2) := by
    obtain ⟨tmin, htmin, hmin_p⟩ := isCompact_Icc.exists_isMinOn ⟨s1, left_mem_Icc.mpr hlt.le⟩ hnc
    set m := ‖γ' tmin‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hne tmin (hsub htmin))
    have hσ_pos : 0 < σ s2 := by
      have : m * (s2 - s1) ≤ σ s2 := by
        calc m * (s2 - s1) = ∫ _ in s1..s2, m := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ ∫ t in s1..s2, ‖γ' t‖ := intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
              (hnc.mono (by rw [uIcc_of_le hlt.le])).intervalIntegrable fun t ht => hmin_p ht
      nlinarith
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set δ := min (1 / 4 : ℝ) ((ε : ℝ) / (2 * σ s2 + 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by exact_mod_cast hε) (by linarith))
    have huc : UniformContinuousOn γ' (Icc s1 s2) := isCompact_Icc.uniformContinuousOn_of_continuous (hc.mono hsub)
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc (δ * m) (mul_pos hδ_pos hm_pos)
    obtain ⟨K, hK⟩ := exists_nat_gt ((s2 - s1) / η)
    have hK_pos : 0 < K := by
      by_contra h0; push Not at h0; interval_cases K; simp at hK
      linarith [div_pos (sub_pos.mpr hlt) hη_pos]
    let x : ℕ → ℝ := fun k => s1 + (k : ℝ) * ((s2 - s1) / K)
    have hstep_pos : 0 < (s2 - s1) / K := div_pos (sub_pos.mpr hlt) (by exact_mod_cast hK_pos)
    have hstep_lt : (s2 - s1) / K < η := by
      have : (s2 - s1) / η < K := hK
      rw [div_lt_iff₀ (by exact_mod_cast hK_pos : (0 : ℝ) < K)]
      rw [div_lt_iff₀ hη_pos] at this; linarith
    have hx_mem : ∀ k ≤ K, x k ∈ Icc s1 s2 := fun k hk => by
      have hkr : (k : ℝ) ≤ K := by exact_mod_cast hk
      have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
      exact ⟨by dsimp [x]; nlinarith, by
        dsimp [x]; have := mul_le_mul_of_nonneg_right hkr hstep_pos.le
        rw [mul_div_cancel₀ _ hKR] at this; linarith⟩
    have hx_0 : x 0 = s1 := by simp [x]
    have hx_K : x K = s2 := by
      dsimp [x]; field_simp [(by exact_mod_cast hK_pos.ne' : (K : ℝ) ≠ 0)]; ring
    have hpiece : ∀ k ∈ Finset.range K,
        ENNReal.ofReal ((1 - 2 * δ) * (σ (x (k + 1)) - σ (x k))) ≤ μH[1] (γ '' Icc (x k) (x (k + 1))) := by
      intro k hk
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hxk : x k ∈ Icc s1 s2 := hx_mem k hk_lt.le
      have hxk1 : x (k + 1) ∈ Icc s1 s2 := hx_mem (k + 1) hk_lt
      have hle_k : x k ≤ x (k + 1) := by dsimp [x]; push_cast; linarith
      have hgap : x (k + 1) - x k = (s2 - s1) / K := by dsimp [x]; push_cast; ring
      have hchord := chord_1d (isPreconnected_Icc.image γ (hγc.mono (Icc_subset_Icc hxk.1 hxk1.2)))
        ⟨x k, left_mem_Icc.mpr hle_k, rfl⟩ ⟨x (k + 1), right_mem_Icc.mpr hle_k, rfl⟩
      refine (ENNReal.ofReal_le_ofReal ?_).trans hchord
      have hsub_u : ∀ t ∈ Icc (x k) (x (k + 1)), ‖γ' t - γ' (x k)‖ ≤ δ * m := fun t ht => by
        have hd' : dist t (x k) < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2, hgap, hstep_lt]
        have := hη t ⟨hxk.1.trans ht.1, ht.2.trans hxk1.2⟩ (x k) hxk hd'
        rw [dist_eq_norm] at this
        exact this.le
      have hi_γ' : IntervalIntegrable γ' volume (x k) (x (k + 1)) :=
        (hc.mono (by rw [uIcc_of_le hle_k]; exact (Icc_subset_Icc hxk.1 hxk1.2).trans hsub)).intervalIntegrable
      have hi_err : IntervalIntegrable (fun t => γ' t - γ' (x k)) volume (x k) (x (k + 1)) :=
        hi_γ'.sub intervalIntegrable_const
      have hftc : γ (x (k + 1)) - γ (x k) = (x (k + 1) - x k) • γ' (x k) + ∫ t in (x k)..(x (k + 1)), (γ' t - γ' (x k)) := by
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub (by
          rw [uIcc_of_le hle_k] at ht; exact ⟨hxk.1.trans ht.1, ht.2.trans hxk1.2⟩))) hi_γ'
        rw [← this, intervalIntegral.integral_sub hi_γ' intervalIntegrable_const,
          intervalIntegral.integral_const, add_sub_cancel]
      have herr_bd : ‖∫ t in (x k)..(x (k + 1)), (γ' t - γ' (x k))‖ ≤ δ * m * (x (k + 1) - x k) := by
        calc ‖∫ t in (x k)..(x (k + 1)), (γ' t - γ' (x k))‖
            ≤ ∫ t in (x k)..(x (k + 1)), ‖γ' t - γ' (x k)‖ := intervalIntegral.norm_integral_le_integral_norm hle_k
          _ ≤ ∫ _ in (x k)..(x (k + 1)), (δ * m) :=
              intervalIntegral.integral_mono_on hle_k hi_err.norm intervalIntegrable_const fun t ht => hsub_u t ht
          _ = δ * m * (x (k + 1) - x k) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hdist_lb : (‖γ' (x k)‖ - δ * m) * (x (k + 1) - x k) ≤ dist (γ (x k)) (γ (x (k + 1))) := by
        rw [dist_eq_norm, norm_sub_rev, hftc]
        have htri := norm_sub_le ((x (k + 1) - x k) • γ' (x k)) (-(∫ t in (x k)..(x (k + 1)), (γ' t - γ' (x k))))
        simp only [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle_k)] at htri
        have := norm_sub_le_norm_sub_add_norm_sub ((x (k + 1) - x k) • γ' (x k) + ∫ t in (x k)..(x (k + 1)), (γ' t - γ' (x k))) 0
        have hrev : ‖(x (k + 1) - x k) • γ' (x k)‖ - ‖∫ t in (x k)..(x (k + 1)), (γ' t - γ' (x k))‖ ≤
            ‖(x (k + 1) - x k) • γ' (x k) + ∫ t in (x k)..(x (k + 1)), (γ' t - γ' (x k))‖ := by
          have := norm_add_le ((x (k + 1) - x k) • γ' (x k) + ∫ t in (x k)..(x (k + 1)), (γ' t - γ' (x k)))
            (-(∫ t in (x k)..(x (k + 1)), (γ' t - γ' (x k))))
          simp only [add_neg_cancel_right, norm_neg] at this; linarith
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle_k)] at hrev
        linarith
      have hσ_ub : σ (x (k + 1)) - σ (x k) ≤ (‖γ' (x k)‖ + δ * m) * (x (k + 1) - x k) := by
        have hsub_eq : σ (x (k + 1)) - σ (x k) = ∫ t in (x k)..(x (k + 1)), ‖γ' t‖ := by
          have hi1 := (hnc.mono (by rw [uIcc_of_le hxk.1]; exact Icc_subset_Icc le_rfl hxk.2)).intervalIntegrable (μ := volume)
          have hi2 := (hnc.mono (by rw [uIcc_of_le hle_k]; exact Icc_subset_Icc hxk.1 hxk1.2)).intervalIntegrable (μ := volume)
          dsimp [σ]; rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
        rw [hsub_eq]
        calc ∫ t in (x k)..(x (k + 1)), ‖γ' t‖
            ≤ ∫ _ in (x k)..(x (k + 1)), (‖γ' (x k)‖ + δ * m) :=
              intervalIntegral.integral_mono_on hle_k
                ((hnc.mono (by rw [uIcc_of_le hle_k]; exact Icc_subset_Icc hxk.1 hxk1.2)).intervalIntegrable)
                intervalIntegrable_const fun t ht => by
                  have := norm_sub_le (γ' t) (γ' (x k))
                  have htri := norm_add_le (γ' t - γ' (x k)) (γ' (x k))
                  simp only [sub_add_cancel] at htri; linarith [hsub_u t ht]
          _ = (‖γ' (x k)‖ + δ * m) * (x (k + 1) - x k) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hmin_k : m ≤ ‖γ' (x k)‖ := hmin_p hxk
      have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
      have hstep1 : (1 - 2 * δ) * (σ (x (k + 1)) - σ (x k)) ≤ (1 - 2 * δ) * ((‖γ' (x k)‖ + δ * m) * (x (k + 1) - x k)) :=
        mul_le_mul_of_nonneg_left hσ_ub (by linarith)
      have hstep2 : (1 - 2 * δ) * (‖γ' (x k)‖ + δ * m) ≤ ‖γ' (x k)‖ - δ * m := by
        nlinarith [mul_nonneg hδ_pos.le (sub_nonneg.mpr hmin_k), mul_nonneg (mul_nonneg hδ_pos.le hδ_pos.le) hm_pos.le]
      calc (1 - 2 * δ) * (σ (x (k + 1)) - σ (x k))
          ≤ ((1 - 2 * δ) * (‖γ' (x k)‖ + δ * m)) * (x (k + 1) - x k) := by linarith
        _ ≤ (‖γ' (x k)‖ - δ * m) * (x (k + 1) - x k) := mul_le_mul_of_nonneg_right hstep2 (sub_nonneg.mpr hle_k)
        _ ≤ dist (γ (x k)) (γ (x (k + 1))) := hdist_lb
    have hsum_le : ∑ k ∈ Finset.range K, μH[1] (γ '' Icc (x k) (x (k + 1))) ≤ μH[1] (γ '' Icc s1 s2) := by
      have hind : ∀ n ≤ K, ∑ k ∈ Finset.range n, μH[1] (γ '' Icc (x k) (x (k + 1))) = μH[1] (γ '' Icc s1 (x n)) := by
        intro n hn; induction n with
        | zero => simp [hx_0, measure_singleton]
        | succ n ih =>
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hn)]
          have hxn := hx_mem n (Nat.le_of_succ_le hn)
          have hxn1 := hx_mem (n + 1) hn
          have hle_n : x n ≤ x (n + 1) := by dsimp [x]; push_cast; linarith
          have hnull : μH[1] (γ '' Icc s1 (x n) ∩ γ '' Icc (x n) (x (n + 1))) = 0 := by
            refine measure_mono_null (t := {γ (x n)}) ?_ (measure_singleton _)
            rintro _ ⟨⟨u, hu, rfl⟩, v, hv, hve⟩
            have heq := hinj (hsub ⟨hu.1, hu.2.trans hxn.2⟩) (hsub ⟨hxn.1.trans hv.1, hv.2.trans hxn1.2⟩) hve.symm
            have : u = x n := le_antisymm hu.2 (heq.symm ▸ hv.1)
            exact congrArg γ this
          have hmeas : MeasurableSet (γ '' Icc (x n) (x (n + 1))) :=
            (isCompact_Icc.image_of_continuousOn (hγc.mono (Icc_subset_Icc hxn.1 hxn1.2))).measurableSet
          have hu := measure_union_add_inter (μ := μH[1]) (γ '' Icc s1 (x n)) hmeas
          rw [hnull, add_zero, ← image_union, Icc_union_Icc_eq_Icc hxn.1 hle_n] at hu
          exact hu.symm
      rw [hind K le_rfl, hx_K]
    have hsum_lb : ENNReal.ofReal ((1 - 2 * δ) * σ s2) ≤ ∑ k ∈ Finset.range K, μH[1] (γ '' Icc (x k) (x (k + 1))) := by
      have htel : ∑ k ∈ Finset.range K, (1 - 2 * δ) * (σ (x (k + 1)) - σ (x k)) = (1 - 2 * δ) * σ s2 := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => σ (x k)) K, hx_K, hx_0]; simp [σ]
      rw [← htel, ENNReal.ofReal_sum_of_nonneg fun k hk => by
        have hk_lt := Finset.mem_range.mp hk
        exact mul_nonneg (by linarith [min_le_left (1 / 4 : ℝ) ((ε : ℝ) / (2 * σ s2 + 1))])
          (sub_nonneg.mpr (hσ_mono (hx_mem k hk_lt.le) (hx_mem (k + 1) hk_lt) (by dsimp [x]; push_cast; linarith)))]
      exact Finset.sum_le_sum hpiece
    have herr_le : ENNReal.ofReal (2 * δ * σ s2) ≤ (ε : ℝ≥0∞) := by
      have h1 : 2 * δ * σ s2 ≤ (ε : ℝ) := by
        have : δ ≤ (ε : ℝ) / (2 * σ s2 + 1) := min_le_right _ _
        have hpos : 0 < 2 * σ s2 + 1 := by linarith
        calc 2 * δ * σ s2 ≤ 2 * ((ε : ℝ) / (2 * σ s2 + 1)) * σ s2 := by nlinarith
          _ = (ε : ℝ) * (2 * σ s2 / (2 * σ s2 + 1)) := by ring
          _ ≤ (ε : ℝ) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) ε.coe_nonneg
          _ = (ε : ℝ) := mul_one _
      exact (ENNReal.ofReal_le_ofReal h1).trans (by rw [ENNReal.ofReal_coe_nnreal])
    calc ENNReal.ofReal (σ s2)
        = ENNReal.ofReal ((1 - 2 * δ) * σ s2 + 2 * δ * σ s2) := by congr 1; ring
      _ = ENNReal.ofReal ((1 - 2 * δ) * σ s2) + ENNReal.ofReal (2 * δ * σ s2) :=
          ENNReal.ofReal_add (mul_nonneg (by linarith [min_le_left (1 / 4 : ℝ) ((ε : ℝ) / (2 * σ s2 + 1))]) hσ_pos.le)
            (mul_nonneg (by positivity) hσ_pos.le)
      _ ≤ μH[1] (γ '' Icc s1 s2) + ε := add_le_add (hsum_lb.trans hsum_le) herr_le
  exact le_antisymm hup hlow

end FillingArea.BoundaryCompat
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.MinimizerGeom

variable {N : ℕ}

/-- Upper bound on intrinsic distance along a straight line segment inside a smooth chart. -/
lemma intrinsicDist_chart_segment_le
    {M : Set (EuclideanSpace ℝ (Fin N))} {W : Set Plane}
    {φ : Plane → EuclideanSpace ℝ (Fin N)}
    (hchart : IsChart M W φ) {u v : Plane}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u + t • v ∈ W ∩ upperHalf)
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ φ ((1 - t) • u + t • v)‖ ≤ C) :
    intrinsicDist M (φ u) (φ v) ≤ ENNReal.ofReal (C * ‖v - u‖) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t => φ ((1 - t) • u + t • v)
  have hseg_eq : ∀ t : ℝ, (1 - t) • u + t • v = u + t • (v - u) := fun t => by
    simp [sub_smul, smul_sub]; abel
  have hγ_cont : ContinuousOn γ (Icc 0 1) :=
    hchart.2.1.continuousOn.comp
      (((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
        (continuousOn_id.smul continuousOn_const))
      fun t ht => (hseg t ht).1
  have hγ_maps : MapsTo γ (Icc 0 1) M := by
    intro t ht
    obtain ⟨U, -, hU⟩ := hchart.2.2.2.2.2
    exact (show φ ((1 - t) • u + t • v) ∈ M ∩ U by rw [← hU]; exact ⟨_, hseg t ht, rfl⟩).1
  have hγ_0 : γ 0 = φ u := by simp [γ]
  have hγ_1 : γ 1 = φ v := by simp [γ]
  have hγ_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) ≤ (C * ‖v - u‖) * |t - s| := by
    intro s hs t ht
    have hd : ∀ r ∈ Icc (0 : ℝ) 1,
        HasDerivAt γ (fderiv ℝ φ (u + r • (v - u)) (v - u)) r := fun r hr => by
      have hline : HasDerivAt (fun x : ℝ => (1 - x) • u + x • v) (v - u) r := by
        have heq : (fun x : ℝ => (1 - x) • u + x • v) = fun x => u + x • (v - u) := funext hseg_eq
        rw [heq]
        simpa using ((hasDerivAt_id r).smul_const (v - u)).const_add u
      have hφd := (hchart.2.1.contDiffAt (hchart.1.mem_nhds (hseg r hr).1)).differentiableAt (by simp)
      have := hφd.hasFDerivAt.comp_hasDerivAt r hline
      rwa [hseg_eq r] at this
    have hnorm_bd : ∀ r ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ φ (u + r • (v - u)) (v - u)‖ ≤ C * ‖v - u‖ := fun r hr => by
      calc ‖fderiv ℝ φ (u + r • (v - u)) (v - u)‖
          ≤ ‖fderiv ℝ φ (u + r • (v - u))‖ * ‖v - u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * ‖v - u‖ := mul_le_mul_of_nonneg_right (by rw [← hseg_eq r]; exact hbd r hr) (norm_nonneg _)
    have hmvt : ‖γ s - γ t‖ ≤ (C * ‖v - u‖) * ‖s - t‖ :=
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr => (hd r hr).hasDerivWithinAt) hnorm_bd ht hs
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hmvt
  have hvar : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C * ‖v - u‖) := by
    refine iSup_le ?_
    rintro ⟨n, ⟨w, hw_mono, hw_mem⟩⟩
    calc ∑ i ∈ Finset.range n, edist (γ (w (i + 1))) (γ (w i))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal ((C * ‖v - u‖) * (w (i + 1) - w i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := hγ_lip (w (i + 1)) (hw_mem (i + 1)) (w i) (hw_mem i)
          rw [abs_of_nonpos (sub_nonpos.mpr (hw_mono (Nat.le_succ i)))] at h
          linarith
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (C * ‖v - u‖) * (w (i + 1) - w i)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ =>
            mul_nonneg (mul_nonneg hC (norm_nonneg _)) (sub_nonneg.mpr (hw_mono (Nat.le_succ i)))).symm
      _ = ENNReal.ofReal ((C * ‖v - u‖) * (w n - w 0)) := by
          congr 1; rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => w i) n]
      _ ≤ ENNReal.ofReal (C * ‖v - u‖) := ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_nonneg hC (norm_nonneg (v - u)), (hw_mem 0).1, (hw_mem n).2])
  exact iInf_le_of_le γ (iInf_le_of_le hγ_cont (iInf_le_of_le hγ_maps (iInf_le_of_le hγ_0 (iInf_le_of_le hγ_1 hvar))))

/-- Triangle inequality for `intrinsicDist M`. -/
lemma intrinsicDist_triangle {M : Set (EuclideanSpace ℝ (Fin N))}
    (x y z : EuclideanSpace ℝ (Fin N)) :
    intrinsicDist M x z ≤ intrinsicDist M x y + intrinsicDist M y z := by
  by_cases h1 : intrinsicDist M x y = ⊤
  · simp [h1]
  by_cases h2 : intrinsicDist M y z = ⊤
  · simp [h2]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
  have h1' : intrinsicDist M x y < intrinsicDist M x y + ENNReal.ofReal ((ε : ℝ) / 2) :=
    ENNReal.lt_add_right h1 (ENNReal.ofReal_pos.mpr (half_pos hε_pos)).ne'
  have h2' : intrinsicDist M y z < intrinsicDist M y z + ENNReal.ofReal ((ε : ℝ) / 2) :=
    ENNReal.lt_add_right h2 (ENNReal.ofReal_pos.mpr (half_pos hε_pos)).ne'
  obtain ⟨γ1, h11, h01, hm1, hc1, hv1⟩ := by
    unfold intrinsicDist at h1'
    simpa [iInf_lt_iff] using h1'
  obtain ⟨γ2, h12, h02, hm2, hc2, hv2⟩ := by
    unfold intrinsicDist at h2'
    simpa [iInf_lt_iff] using h2'
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t => if t ≤ 1 / 2 then γ1 (2 * t) else γ2 (2 * t - 1)
  have hγ_c1 : ContinuousOn γ (Icc 0 (1 / 2)) :=
    (hc1.comp ((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id)
      fun t ht => ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩).congr
      fun t ht => if_pos ht.2
  have hγ_c2 : ContinuousOn γ (Icc (1 / 2) 1) :=
    (hc2.comp (((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id).sub (continuousOn_const (c := (1 : ℝ))))
      fun t ht => ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩).congr fun t ht => by
      dsimp only [γ]; split_ifs with hle
      · have : t = 1 / 2 := le_antisymm hle ht.1; subst this; norm_num; rw [h11, h02]
      · rfl
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have := hγ_c1.union_of_isClosed hγ_c2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  have hγ_maps : MapsTo γ (Icc 0 1) M := fun t ht => by
    dsimp [γ]; split_ifs with hle
    · exact hm1 ⟨by linarith [ht.1], by linarith⟩
    · exact hm2 ⟨by linarith, by linarith [ht.2]⟩
  have hγ_0 : γ 0 = x := by simp [γ, h01]
  have hγ_1 : γ 1 = z := by norm_num [γ, h12]
  have hvar_add : eVariationOn γ (Icc 0 1) = eVariationOn γ (Icc 0 (1 / 2)) + eVariationOn γ (Icc (1 / 2) 1) := by
    have := eVariationOn.Icc_add_Icc (s := univ) γ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (mem_univ (1 / 2 : ℝ))
    simpa [univ_inter] using this.symm
  have hvar1 : eVariationOn γ (Icc 0 (1 / 2)) ≤ eVariationOn γ1 (Icc 0 1) := by
    refine iSup_le ?_
    rintro ⟨n, ⟨u, hu_mono, hu_mem⟩⟩
    have heq : ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) =
        ∑ i ∈ Finset.range n, edist (γ1 (2 * u (i + 1))) (γ1 (2 * u i)) :=
      Finset.sum_congr rfl fun i _ => by
        dsimp only [γ]; rw [if_pos (hu_mem (i + 1)).2, if_pos (hu_mem i).2]
    let w1 : ℕ → ℝ := fun i => 2 * u i
    rw [heq, Finset.range_eq_Ico]
    exact eVariationOn.sum_le_of_monotoneOn_Icc (f := γ1) (u := w1) (s := Icc 0 1)
      (fun a _ b _ hab => by dsimp only [w1]; linarith [hu_mono hab])
      (fun i _ => ⟨by dsimp only [w1]; linarith [(hu_mem i).1], by dsimp only [w1]; linarith [(hu_mem i).2]⟩)
  have hvar2 : eVariationOn γ (Icc (1 / 2) 1) ≤ eVariationOn γ2 (Icc 0 1) := by
    refine iSup_le ?_
    rintro ⟨n, ⟨u, hu_mono, hu_mem⟩⟩
    have heq : ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) =
        ∑ i ∈ Finset.range n, edist (γ2 (2 * u (i + 1) - 1)) (γ2 (2 * u i - 1)) :=
      Finset.sum_congr rfl fun i _ => by
        have hv : ∀ t ∈ Icc (1 / 2 : ℝ) 1, γ t = γ2 (2 * t - 1) := fun t ht => by
          dsimp only [γ]; split_ifs with hle
          · have : t = 1 / 2 := le_antisymm hle ht.1; subst this; norm_num; rw [h11, h02]
          · rfl
        rw [hv _ (hu_mem (i + 1)), hv _ (hu_mem i)]
    let w2 : ℕ → ℝ := fun i => 2 * u i - 1
    rw [heq, Finset.range_eq_Ico]
    exact eVariationOn.sum_le_of_monotoneOn_Icc (f := γ2) (u := w2) (s := Icc 0 1)
      (fun a _ b _ hab => by dsimp only [w2]; linarith [hu_mono hab])
      (fun i _ => ⟨by dsimp only [w2]; linarith [(hu_mem i).1], by dsimp only [w2]; linarith [(hu_mem i).2]⟩)
  have hle : intrinsicDist M x z ≤ eVariationOn γ (Icc 0 1) :=
    iInf_le_of_le γ (iInf_le_of_le hγ_cont (iInf_le_of_le hγ_maps (iInf_le_of_le hγ_0 (iInf_le_of_le hγ_1 le_rfl))))
  calc intrinsicDist M x z
      ≤ eVariationOn γ (Icc 0 (1 / 2)) + eVariationOn γ (Icc (1 / 2) 1) := hvar_add ▸ hle
    _ ≤ eVariationOn γ1 (Icc 0 1) + eVariationOn γ2 (Icc 0 1) := add_le_add hvar1 hvar2
    _ ≤ (intrinsicDist M x y + ENNReal.ofReal ((ε : ℝ) / 2)) + (intrinsicDist M y z + ENNReal.ofReal ((ε : ℝ) / 2)) :=
        add_le_add hv1.le hv2.le
    _ = intrinsicDist M x y + intrinsicDist M y z + (ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2)) := by abel
    _ = intrinsicDist M x y + intrinsicDist M y z + ENNReal.ofReal (ε : ℝ) := by
        rw [← ENNReal.ofReal_add (half_pos hε_pos).le (half_pos hε_pos).le, add_halves]
    _ = intrinsicDist M x y + intrinsicDist M y z + ε := by
        rw [ENNReal.ofReal_coe_nnreal]

/-- Symmetry of `intrinsicDist M`. -/
lemma intrinsicDist_comm {M : Set (EuclideanSpace ℝ (Fin N))}
    (x y : EuclideanSpace ℝ (Fin N)) :
    intrinsicDist M x y = intrinsicDist M y x := by
  have hle : ∀ a b, intrinsicDist M a b ≤ intrinsicDist M b a := fun a b => by
    refine le_iInf fun γ => le_iInf fun hc => le_iInf fun hm => le_iInf fun h0 => le_iInf fun h1 => ?_
    let γr : ℝ → EuclideanSpace ℝ (Fin N) := fun t => γ (1 - t)
    have hcr : ContinuousOn γr (Icc 0 1) :=
      hc.comp (continuousOn_const.sub continuousOn_id) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hmr : MapsTo γr (Icc 0 1) M := fun t ht => hm ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h0r : γr 0 = a := by simp [γr, h1]
    have h1r : γr 1 = b := by simp [γr, h0]
    have hvr : eVariationOn γr (Icc 0 1) ≤ eVariationOn γ (Icc 0 1) := by
      refine iSup_le ?_
      rintro ⟨n, ⟨u, hu_mono, hu_mem⟩⟩
      let w : ℕ → ℝ := fun i => if i ≤ n then 1 - u (n - i) else 1
      have hw_mono : Monotone w := fun i j hij => by
        dsimp [w]; split_ifs with h1 h2 h2
        · have : u (n - j) ≤ u (n - i) := hu_mono (by omega); linarith
        · linarith [(hu_mem (n - i)).1]
        · omega
        · exact le_rfl
      have hw_mem : ∀ i, w i ∈ Icc (0 : ℝ) 1 := fun i => by
        dsimp [w]; split_ifs with hi
        · exact ⟨by linarith [(hu_mem (n - i)).2], by linarith [(hu_mem (n - i)).1]⟩
        · exact ⟨zero_le_one, le_rfl⟩
      have heq : ∑ i ∈ Finset.range n, edist (γr (u (i + 1))) (γr (u i)) =
          ∑ i ∈ Finset.range n, edist (γ (w (i + 1))) (γ (w i)) := by
        refine Finset.sum_bij (fun i _ => n - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
        · intro i hi j hj heq; have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
        · intro j hj; have := Finset.mem_range.mp hj; exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          have hlt := Finset.mem_range.mp hi
          have hw1 : w (n - 1 - i + 1) = 1 - u i := by
            simp [w, show n - 1 - i + 1 ≤ n by omega, show n - (n - 1 - i + 1) = i by omega]
          have hw0 : w (n - 1 - i) = 1 - u (i + 1) := by
            simp [w, show n - 1 - i ≤ n by omega, show n - (n - 1 - i) = i + 1 by omega]
          rw [hw1, hw0, edist_comm]
      rw [heq, Finset.range_eq_Ico]
      exact eVariationOn.sum_le_of_monotoneOn_Icc (hw_mono.monotoneOn _) (fun i _ => hw_mem i)
    exact iInf_le_of_le γr (iInf_le_of_le hcr (iInf_le_of_le hmr (iInf_le_of_le h0r (iInf_le_of_le h1r hvr))))
  exact le_antisymm (hle x y) (hle y x)

/-- `intrinsicDist M` vanishes on the diagonal. -/
lemma intrinsicDist_self {M : Set (EuclideanSpace ℝ (Fin N))} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ M) : intrinsicDist M x x = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have hv : eVariationOn (fun _ : ℝ => x) (Icc 0 1) = 0 :=
    iSup_eq_bot.mpr (by rintro ⟨n, u, _, _⟩; simp)
  exact iInf_le_of_le (fun _ => x) (iInf_le_of_le continuousOn_const
    (iInf_le_of_le (fun _ _ => hx) (iInf_le_of_le rfl (iInf_le_of_le rfl hv.le))))

/-- Finiteness of `intrinsicDist M` along any path-connected surface `M`. -/
lemma intrinsicDist_ne_top_of_connected
    {M : Set (EuclideanSpace ℝ (Fin N))} (hsurf : IsSurfaceWithBoundary M)
    (hconn : IsConnected M) {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ M) (hy : y ∈ M) :
    intrinsicDist M x y ≠ ⊤ := by
  let S : Set (EuclideanSpace ℝ (Fin N)) := {z ∈ M | intrinsicDist M x z ≠ ⊤}
  have hloc : ∀ p ∈ M, ∃ U : Set (EuclideanSpace ℝ (Fin N)), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ M ∩ U, intrinsicDist M p q ≠ ⊤ := by
    intro p hp
    obtain ⟨W, φ, hchart, u, huWH, rfl⟩ := hsurf p hp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hchart.1.mem_nhds huWH.1)
    have hball_M : φ '' (ball u (r / 2) ∩ upperHalf) ∈ 𝓝[M] φ u := by
      obtain ⟨U, hUo, hUe⟩ := hchart.2.2.2.2.2
      have hmem : φ u ∈ M ∩ U := by rw [← hUe]; exact ⟨u, huWH, rfl⟩
      have he' := hchart.2.2.2.2.1.map_nhds_eq ⟨u, huWH⟩
      have hrange : range ((W ∩ upperHalf).restrict φ) = M ∩ U := by
        rw [← hUe]; ext p
        exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
      have hφu : (W ∩ upperHalf).restrict φ ⟨u, huWH⟩ = φ u := rfl
      rw [hrange, hφu, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hmem.2))] at he'
      rw [← he']
      exact Filter.mem_map.mpr (Filter.mem_of_superset
        ((continuous_subtype_val (p := fun w => w ∈ W ∩ upperHalf)).continuousAt.preimage_mem_nhds
          (ball_mem_nhds u (half_pos hr_pos)))
        fun w hw => ⟨w.val, ⟨hw, w.property.2⟩, rfl⟩)
    obtain ⟨t, ht, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hball_M
    obtain ⟨U, hU_s, hUo, hU_mem⟩ := _root_.mem_nhds_iff.mp ht
    have hU_sub : M ∩ U ⊆ φ '' (ball u (r / 2) ∩ upperHalf) := by
      rw [inter_comm]; exact (inter_subset_inter_left M hU_s).trans hsub
    have hcomp_b : IsCompact (closedBall u (r / 2)) := isCompact_closedBall u (r / 2)
    have hsub_W : closedBall u (r / 2) ⊆ W := (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    obtain ⟨C, hC⟩ := hcomp_b.exists_bound_of_continuousOn
      ((hchart.2.1.continuousOn_fderiv_of_isOpen hchart.1 (by simp)).mono hsub_W)
    refine ⟨U, hUo, hU_mem, fun q hq => ?_⟩
    obtain ⟨v, ⟨hv_b, hv_h⟩, rfl⟩ := hU_sub hq
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u + t • v ∈ W ∩ upperHalf := fun t ht => by
      refine ⟨hsub_W (convex_closedBall u (r / 2) (mem_closedBall_self (half_pos hr_pos).le)
        (ball_subset_closedBall hv_b) (by linarith [ht.2]) ht.1 (by ring)), ?_⟩
      change 0 ≤ ((1 - t) • u + t • v) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [show 0 ≤ u 1 from huWH.2, show 0 ≤ v 1 from hv_h, ht.1, ht.2]
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ φ ((1 - t) • u + t • v)‖ ≤ max C 0 := fun t ht => by
      have hm : (1 - t) • u + t • v ∈ closedBall u (r / 2) :=
        convex_closedBall u (r / 2) (mem_closedBall_self (half_pos hr_pos).le)
          (ball_subset_closedBall hv_b) (by linarith [ht.2]) ht.1 (by ring)
      exact (hC _ hm).trans (le_max_left _ _)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (intrinsicDist_chart_segment_le hchart hseg (le_max_right _ _) hbd)
  have hS_open : ∃ O, IsOpen O ∧ S = M ∩ O := by
    choose U hUo hpU hfin using fun p : ↥S => hloc p.val p.property.1
    refine ⟨⋃ p : ↥S, U p, isOpen_iUnion hUo, Subset.antisymm ?_ ?_⟩
    · intro z hz; exact ⟨hz.1, mem_iUnion.mpr ⟨⟨z, hz⟩, hpU ⟨z, hz⟩⟩⟩
    · rintro z ⟨hzM, hzu⟩
      obtain ⟨p, hzp⟩ := mem_iUnion.mp hzu
      exact ⟨hzM, ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨p.property.2, hfin p z ⟨hzM, hzp⟩⟩)
        (intrinsicDist_triangle x p.val z)⟩
  have hSc_open : ∃ O, IsOpen O ∧ M \ S = M ∩ O := by
    choose U hUo hpU hfin using fun p : ↥(M \ S) => hloc p.val p.property.1
    refine ⟨⋃ p : ↥(M \ S), U p, isOpen_iUnion hUo, Subset.antisymm ?_ ?_⟩
    · intro z hz; exact ⟨hz.1, mem_iUnion.mpr ⟨⟨z, hz⟩, hpU ⟨z, hz⟩⟩⟩
    · rintro z ⟨hzM, hzu⟩
      obtain ⟨p, hzp⟩ := mem_iUnion.mp hzu
      refine ⟨hzM, fun hzS => p.property.2 ?_⟩
      exact ⟨p.property.1, ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hzS.2,
        intrinsicDist_comm p.val z ▸ hfin p z ⟨hzM, hzS.1 |> fun _ => hzp⟩⟩)
        (intrinsicDist_triangle x z p.val)⟩
  obtain ⟨O1, hO1, hO1_eq⟩ := hS_open
  obtain ⟨O2, hO2, hO2_eq⟩ := hSc_open
  have hcov : M ⊆ O1 ∪ O2 := fun z hz => by
    by_cases h : z ∈ S
    · exact Or.inl (by have : z ∈ M ∩ O1 := hO1_eq ▸ h; exact this.2)
    · exact Or.inr (by have : z ∈ M ∩ O2 := hO2_eq ▸ (⟨hz, h⟩ : z ∈ M \ S); exact this.2)
  have hdisj : ¬(M ∩ (O1 ∩ O2)).Nonempty := by
    rintro ⟨z, hzM, hz1, hz2⟩
    have h1 : z ∈ S := by rw [hO1_eq]; exact ⟨hzM, hz1⟩
    have h2 : z ∈ M \ S := by rw [hO2_eq]; exact ⟨hzM, hz2⟩
    exact h2.2 h1
  have hne1 : (M ∩ O1).Nonempty := ⟨x, by show x ∈ M ∩ O1; rw [← hO1_eq]; exact ⟨hx, by simp [intrinsicDist_self hx]⟩⟩
  by_contra htop
  have hne2 : (M ∩ O2).Nonempty := ⟨y, by show y ∈ M ∩ O2; rw [← hO2_eq]; exact ⟨hy, fun hyS => hyS.2 htop⟩⟩
  exact hdisj (hconn.isPreconnected O1 O2 hO1 hO2 hcov hne1 hne2)

end FillingArea.MinimizerGeom
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.BoundaryGlue

variable {N : ℕ}

private noncomputable def e0 : Plane := EuclideanSpace.single 0 1
private noncomputable def e1 : Plane := EuclideanSpace.single 1 1
private noncomputable def mkP0 (x : ℝ) : Plane := x • e0
private lemma mkP0_0 (x : ℝ) : mkP0 x 0 = x := by simp [mkP0, e0]
private lemma mkP0_1 (x : ℝ) : mkP0 x 1 = 0 := by simp [mkP0, e0]

noncomputable def circlePer (g : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    EuclideanSpace ℝ (Fin N) := g (t - 2 * π * ⌊t / (2 * π)⌋)

lemma circlePer_periodic (g : ℝ → EuclideanSpace ℝ (Fin N)) :
    Function.Periodic (circlePer g) (2 * π) := fun t => by
  unfold circlePer; rw [add_div, div_self (by positivity : (2 * π : ℝ) ≠ 0), Int.floor_add_one]
  push_cast; congr 1; ring

lemma circlePer_eq_of_mem {g : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 2 * π) : circlePer g t = g t := by
  unfold circlePer
  have hfl : ⌊t / (2 * π)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht0 (by positivity), (div_lt_one (by positivity)).mpr ht1⟩
  simp [hfl]

lemma circlePer_eq_of_mem_Icc {g : ℝ → EuclideanSpace ℝ (Fin N)} (hseam : g 0 = g (2 * π))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * π) : circlePer g t = g t := by
  rcases ht1.eq_or_lt with rfl | hlt
  · rw [show circlePer g (2 * π) = circlePer g 0 by simpa using circlePer_periodic g 0,
      circlePer_eq_of_mem le_rfl (by positivity), hseam]
  · exact circlePer_eq_of_mem ht0 hlt

private lemma circlePer_shift (g : ℝ → EuclideanSpace ℝ (Fin N)) (k : ℤ) (t : ℝ) :
    circlePer g (t + (k : ℝ) * (2 * π)) = circlePer g t := by
  simpa [mul_comm] using (circlePer_periodic g).int_mul k t

private lemma circlePer_shift_sub (g : ℝ → EuclideanSpace ℝ (Fin N)) (k : ℤ) (t : ℝ) :
    circlePer g (t - (k : ℝ) * (2 * π)) = circlePer g t := by
  simpa [sub_eq_add_neg, mul_comm] using (circlePer_periodic g).int_mul (-k) t

lemma circlePer_continuous {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hlip : LipschitzOnWith 1 g (Icc 0 (2 * π))) (hseam : g 0 = g (2 * π)) :
    Continuous (circlePer g) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let m : ℤ := ⌊(t - 1) / (2 * π)⌋
  have ha0 : (m : ℝ) * (2 * π) ≤ t - 1 := by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((t - 1) / (2 * π)))]
  have ha1 : t - 1 < ((m : ℝ) + 1) * (2 * π) := by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((t - 1) / (2 * π)))]
  have hsh : ∀ k : ℤ, ContinuousOn (circlePer g) (Icc ((k : ℝ) * (2 * π)) (((k : ℝ) + 1) * (2 * π))) := fun k =>
    (hlip.continuousOn.comp ((continuous_id.sub continuous_const).continuousOn (f := fun x => x - (k : ℝ) * (2 * π)))
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).congr fun x hx => by
      dsimp only [Function.comp_apply]
      rw [← circlePer_shift_sub g k x, circlePer_eq_of_mem_Icc hseam (by linarith [hx.1]) (by linarith [hx.2])]
  have hu := (hsh m).union_of_isClosed (hsh (m + 1)) isClosed_Icc isClosed_Icc
  rw [show ((m + 1 : ℤ) : ℝ) * (2 * π) = ((m : ℝ) + 1) * (2 * π) by push_cast; ring,
    show (((m + 1 : ℤ) : ℝ) + 1) * (2 * π) = ((m : ℝ) + 2) * (2 * π) by push_cast; ring,
    Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hu
  exact hu.continuousAt (Icc_mem_nhds (by linarith) (by linarith [Real.pi_gt_three]))

lemma circlePer_eq_imp_int_mul {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hsimple : ∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π), x < y → g x = g y → x = 0 ∧ y = 2 * π)
    {s t : ℝ} (heq : circlePer g s = circlePer g t) :
    ∃ k : ℤ, s - t = (k : ℝ) * (2 * π) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let a : ℤ := ⌊s / (2 * π)⌋; let b : ℤ := ⌊t / (2 * π)⌋
  let s' := s - 2 * π * (a : ℝ); let t' := t - 2 * π * (b : ℝ)
  have hs0 : 0 ≤ s' := by dsimp [s', a]; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * π)))]
  have hs1 : s' < 2 * π := by dsimp [s', a]; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * π)))]
  have ht0 : 0 ≤ t' := by dsimp [t', b]; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * π)))]
  have ht1 : t' < 2 * π := by dsimp [t', b]; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * π)))]
  have hst' : s' = t' := by
    rcases lt_trichotomy s' t' with hlt | hEq | hgt
    · linarith [(hsimple s' ⟨hs0, hs1.le⟩ t' ⟨ht0, ht1.le⟩ hlt heq).2, ht1]
    · exact hEq
    · linarith [(hsimple t' ⟨ht0, ht1.le⟩ s' ⟨hs0, hs1.le⟩ hgt heq.symm).2, hs1]
  refine ⟨a - b, ?_⟩; push_cast; dsimp [s', t'] at hst'; linarith

lemma circlePer_injOn_Icc {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hsimple : ∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π), x < y → g x = g y → x = 0 ∧ y = 2 * π)
    {a b : ℝ} (hgap : b - a < 2 * π) : InjOn (circlePer g) (Icc a b) := fun x hx y hy hxy => by
  obtain ⟨k, hk⟩ := circlePer_eq_imp_int_mul hsimple hxy
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have habs : |(k : ℝ)| < 1 := by
    have : |x - y| < 2 * π := abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    rw [hk, abs_mul, abs_of_pos h2pi] at this; nlinarith
  have hk0 : k = 0 := by by_contra hne; linarith [(by exact_mod_cast Int.one_le_abs hne : (1 : ℝ) ≤ |(k : ℝ)|)]
  rw [hk0] at hk; push_cast at hk; linarith

lemma circlePer_hausdorff_Icc {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hlip : LipschitzOnWith 1 g (Icc 0 (2 * π))) (hseam : g 0 = g (2 * π))
    (hB_ge : ENNReal.ofReal (2 * π) ≤ μH[1] (g '' Icc 0 (2 * π)))
    (harc_le : ∀ {u v : ℝ}, 0 ≤ u → v ≤ 2 * π → μH[1] (g '' Icc u v) ≤ ENNReal.ofReal (v - u))
    (hlower : ∀ {C : Set (EuclideanSpace ℝ (Fin N))}, C ⊆ g '' Icc 0 (2 * π) → IsPreconnected C →
      ∀ {x y : ℝ}, x ∈ Icc 0 (2 * π) → y ∈ Icc 0 (2 * π) → x ≤ y → g x ∈ C → g y ∈ C →
      ENNReal.ofReal (min (y - x) (2 * π - (y - x))) ≤ μH[1] C)
    {x y : ℝ} (hxy : x ≤ y) (hgap : y - x ≤ π) :
    μH[1] (circlePer g '' Icc x y) = ENNReal.ofReal (y - x) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let k : ℤ := ⌊x / (2 * π)⌋
  let x' := x - (k : ℝ) * (2 * π); let y' := y - (k : ℝ) * (2 * π)
  have hx0 : 0 ≤ x' := by dsimp [x']; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * π)))]
  have hx1 : x' < 2 * π := by dsimp [x']; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * π)))]
  have hshift : circlePer g '' Icc x y = circlePer g '' Icc x' y' := by
    ext p; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t - (k : ℝ) * (2 * π), ⟨by dsimp [x']; linarith [ht.1], by dsimp [y']; linarith [ht.2]⟩, circlePer_shift_sub g k t⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t + (k : ℝ) * (2 * π), ⟨by dsimp [x'] at ht; linarith [ht.1], by dsimp [y'] at ht; linarith [ht.2]⟩, circlePer_shift g k t⟩
  rw [hshift, show y - x = y' - x' by dsimp [x', y']; ring]
  by_cases hy : y' ≤ 2 * π
  · rw [image_congr fun t ht => circlePer_eq_of_mem_Icc hseam (hx0.trans ht.1) (ht.2.trans hy)]
    refine le_antisymm (harc_le hx0 hy) ?_
    have := hlower (image_mono (Icc_subset_Icc hx0 hy))
      (isPreconnected_Icc.image g (hlip.continuousOn.mono (Icc_subset_Icc hx0 hy)))
      ⟨hx0, hx1.le⟩ ⟨hx0.trans (by linarith), hy⟩ (by linarith)
      ⟨x', left_mem_Icc.mpr (by linarith), rfl⟩ ⟨y', right_mem_Icc.mpr (by linarith), rfl⟩
    rwa [min_eq_left (by linarith)] at this
  · push Not at hy
    have hsub_u : circlePer g '' Icc x' y' = g '' Icc x' (2 * π) ∪ g '' Icc 0 (y' - 2 * π) := by
      rw [(Icc_union_Icc_eq_Icc hx1.le hy.le).symm, image_union]; congr 1
      · exact image_congr fun t ht => circlePer_eq_of_mem_Icc hseam (hx0.trans ht.1) ht.2
      · ext p; constructor
        · rintro ⟨t, ht, rfl⟩
          refine ⟨t - 2 * π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
          rw [← circlePer_eq_of_mem_Icc hseam (by linarith [ht.1]) (by linarith [ht.2]),
            show circlePer g (t - 2 * π) = circlePer g t by simpa [sub_add_cancel] using (circlePer_periodic g (t - 2 * π)).symm]
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t + 2 * π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
            rw [circlePer_periodic g t, circlePer_eq_of_mem_Icc hseam ht.1 (by linarith [ht.2])]⟩
    refine le_antisymm (by
      rw [hsub_u]; refine (measure_union_le _ _).trans ((add_le_add (harc_le hx0 le_rfl) (harc_le le_rfl (by linarith))).trans ?_)
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; exact le_of_eq (congrArg ENNReal.ofReal (by ring))) ?_
    have hB_sub : g '' Icc 0 (2 * π) ⊆ circlePer g '' Icc x' y' ∪ g '' Icc (y' - 2 * π) x' := by
      rw [hsub_u]; rintro _ ⟨t, ht, rfl⟩
      by_cases h1 : t ≤ y' - 2 * π
      · exact Or.inl (Or.inr ⟨t, ⟨ht.1, h1⟩, rfl⟩)
      · by_cases h2 : t ≤ x'
        · exact Or.inr ⟨t, ⟨le_of_not_ge h1, h2⟩, rfl⟩
        · exact Or.inl (Or.inl ⟨t, ⟨le_of_not_ge h2, ht.2⟩, rfl⟩)
    refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (calc
      ENNReal.ofReal (y' - x') + ENNReal.ofReal (x' - (y' - 2 * π))
          = ENNReal.ofReal (2 * π) := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
        _ ≤ μH[1] (g '' Icc 0 (2 * π)) := hB_ge
        _ ≤ μH[1] (circlePer g '' Icc x' y') + μH[1] (g '' Icc (y' - 2 * π) x') :=
              (measure_mono hB_sub).trans (measure_union_le _ _)
        _ ≤ μH[1] (circlePer g '' Icc x' y') + ENNReal.ofReal (x' - (y' - 2 * π)) :=
              add_le_add le_rfl (harc_le (by linarith) hx1.le))

/-- Derivative of arc-length integral on an open interval. -/
private lemma hasDerivAt_arcLen {f : ℝ → ℝ} {a b c0 s : ℝ}
    (hc : ContinuousOn f (Ioo a b)) (hc0 : c0 ∈ Ioo a b) (hs : s ∈ Ioo a b) :
    HasDerivAt (fun t => ∫ x in c0..t, f x) (f s) s := by
  let p1 := (a + s) / 2; let p2 := (s + b) / 2
  have hp : a < p1 ∧ p1 < s ∧ s < p2 ∧ p2 < b :=
    ⟨by dsimp [p1]; linarith [hs.1], by dsimp [p1]; linarith [hs.1], by dsimp [p2]; linarith [hs.2], by dsimp [p2]; linarith [hs.2]⟩
  let fe : ℝ → ℝ := fun x => f (max p1 (min p2 x))
  have hfe_c : Continuous fe :=
    (hc.mono fun x (hx : x ∈ Icc p1 p2) => ⟨hp.1.trans_le hx.1, hx.2.trans_lt hp.2.2.2⟩).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun x =>
      ⟨le_max_left _ _, max_le (hp.2.1.trans hp.2.2.1).le (min_le_left _ _)⟩
  have hd_fe : HasDerivAt (fun t => ∫ x in c0..t, fe x) (f s) s := by
    have := intervalIntegral.integral_hasDerivAt_right (hfe_c.intervalIntegrable (μ := volume) c0 s)
      (hfe_c.stronglyMeasurableAtFilter volume (𝓝 s)) hfe_c.continuousAt
    simpa [fe, min_eq_right hp.2.2.1.le, max_eq_right hp.2.1.le] using this
  have hseg : uIcc c0 s ⊆ Ioo a b := fun x hx =>
    ⟨lt_of_lt_of_le (lt_min hc0.1 hs.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hc0.2 hs.2)⟩
  have hev : (fun t => ∫ x in c0..t, f x) =ᶠ[𝓝 s]
      fun t => (∫ x in c0..s, f x) + ((∫ x in c0..t, fe x) - ∫ x in c0..s, fe x) := by
    filter_upwards [Ioo_mem_nhds hp.2.1 hp.2.2.1] with t ht
    have hst : uIcc s t ⊆ Ioo a b := fun x hx =>
      ⟨lt_trans hp.1 (lt_of_lt_of_le (lt_min hp.2.1 ht.1) hx.1),
       (lt_of_le_of_lt hx.2 (max_lt hp.2.2.1 ht.2)).trans hp.2.2.2⟩
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono hseg).intervalIntegrable (μ := volume)) ((hc.mono hst).intervalIntegrable (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hfe_c.intervalIntegrable (μ := volume) c0 s) (hfe_c.intervalIntegrable (μ := volume) s t)
    rw [← h1, ← h2, add_sub_cancel_left]; congr 1
    exact intervalIntegral.integral_congr fun x hx => by
      have hxm : x ∈ Ioo p1 p2 := ⟨lt_of_lt_of_le (lt_min hp.2.1 ht.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hp.2.2.1 ht.2)⟩
      simp [fe, min_eq_right hxm.2.le, max_eq_right hxm.1.le]
  exact ((hd_fe.sub_const _).const_add _).congr_of_eventuallyEq hev

/-- Compact distance-on-circle bound from a connected arc of `μH[1] < π / 2`. -/
private lemma circle_gap_lt {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hseam : g 0 = g (2 * π))
    (hlower : ∀ {C : Set (EuclideanSpace ℝ (Fin N))}, C ⊆ g '' Icc 0 (2 * π) → IsPreconnected C →
      ∀ {x y : ℝ}, x ∈ Icc 0 (2 * π) → y ∈ Icc 0 (2 * π) → x ≤ y → g x ∈ C → g y ∈ C →
      ENNReal.ofReal (min (y - x) (2 * π - (y - x))) ≤ μH[1] C)
    {C : Set (EuclideanSpace ℝ (Fin N))} (hCs : C ⊆ g '' Icc 0 (2 * π)) (hCc : IsPreconnected C)
    (hClt : μH[1] C < ENNReal.ofReal (π / 2)) {α0 β : ℝ}
    (h0 : circlePer g α0 ∈ C) (h1 : circlePer g β ∈ C) :
    ∃ k : ℤ, |β - α0 - (k : ℝ) * (2 * π)| < π / 2 := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let a : ℤ := ⌊α0 / (2 * π)⌋; let b : ℤ := ⌊β / (2 * π)⌋
  let x := α0 - (a : ℝ) * (2 * π); let y := β - (b : ℝ) * (2 * π)
  have hx : x ∈ Icc 0 (2 * π) := ⟨by dsimp [x, a]; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (α0 / (2 * π)))],
    by dsimp [x, a]; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (α0 / (2 * π)))]⟩
  have hy : y ∈ Icc 0 (2 * π) := ⟨by dsimp [y, b]; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (β / (2 * π)))],
    by dsimp [y, b]; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (β / (2 * π)))]⟩
  have hgx : g x ∈ C := by rw [← circlePer_eq_of_mem_Icc hseam hx.1 hx.2, circlePer_shift_sub g a α0]; exact h0
  have hgy : g y ∈ C := by rw [← circlePer_eq_of_mem_Icc hseam hy.1 hy.2, circlePer_shift_sub g b β]; exact h1
  have hmin_lt : min |y - x| (2 * π - |y - x|) < π / 2 := by
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (lt_of_le_of_lt ?_ hClt)
    rcases le_total x y with l | l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]; exact hlower hCs hCc hx hy l hgx hgy
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr l)]; exact hlower hCs hCc hy hx l hgy hgx
  rcases le_total |y - x| (2 * π - |y - x|) with hm | hm
  · rw [min_eq_left hm] at hmin_lt
    refine ⟨b - a, ?_⟩
    have : β - α0 - ((b - a : ℤ) : ℝ) * (2 * π) = y - x := by dsimp [x, y]; push_cast; ring
    rwa [this]
  · rw [min_eq_right hm] at hmin_lt
    rcases le_total x y with l | l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)] at hmin_lt
      refine ⟨b - a + 1, ?_⟩
      rw [show β - α0 - ((b - a + 1 : ℤ) : ℝ) * (2 * π) = -(2 * π - (y - x)) by dsimp [x, y]; push_cast; ring, abs_neg,
        abs_of_nonneg (by linarith [hx.1, hy.2])]; exact hmin_lt
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr l)] at hmin_lt
      refine ⟨b - a - 1, ?_⟩
      rw [show β - α0 - ((b - a - 1 : ℤ) : ℝ) * (2 * π) = 2 * π - (x - y) by dsimp [x, y]; push_cast; ring,
        abs_of_nonneg (by linarith [hy.1, hx.2])]; exact hmin_lt

lemma exists_small_ball_atlas {M : Set (EuclideanSpace ℝ (Fin N))}
    (hcomp : IsCompact M) (hor : IsOrientable M) :
    ∃ (m : ℕ) (center : Fin m → Plane) (radius : Fin m → ℝ)
      (φ : Fin m → Plane → EuclideanSpace ℝ (Fin N)) (U : Fin m → Set (EuclideanSpace ℝ (Fin N))),
      (∀ k, 0 < radius k) ∧ (∀ k, IsOpen (U k)) ∧
      (∀ k, IsChart M (ball (center k) (radius k)) (φ k)) ∧
      (∀ k, φ k '' (ball (center k) (radius k) ∩ upperHalf) = M ∩ U k) ∧
      (∀ j k, ∀ u ∈ ball (center j) (radius j) ∩ upperHalf,
        ∀ v ∈ ball (center k) (radius k) ∩ upperHalf, φ j u = φ k v →
        0 < (Matrix.of fun a b : Fin 2 =>
          inner ℝ (fderiv ℝ (φ j) u (EuclideanSpace.single a 1))
            (fderiv ℝ (φ k) v (EuclideanSpace.single b 1))).det) ∧
      (M ⊆ ⋃ k : Fin m, φ k '' (ball (center k) (radius k / 4) ∩ upperHalf)) ∧
      (∀ k, 0 < center k 1 ∧ radius k ≤ center k 1 ∨
            (center k 1 = 0 ∧
              ∀ s1 s2, s1 ∈ Ioo (center k 0 - radius k) (center k 0 + radius k) →
                s2 ∈ Ioo (center k 0 - radius k) (center k 0 + radius k) → s1 ≤ s2 →
                ∫ t in s1..s2, ‖fderiv ℝ (φ k) (mkP0 t) e0‖ < π / 2)) := by
  obtain ⟨A, hA_chart, hA_cov, hA_or⟩ := hor
  have hpick : ∀ p ∈ M, ∃ (u : Plane) (r : ℝ) (φ : Plane → EuclideanSpace ℝ (Fin N))
      (U U4 : Set (EuclideanSpace ℝ (Fin N))),
      0 < r ∧ IsOpen U ∧ IsOpen U4 ∧ p ∈ U4 ∧
      IsChart M (ball u r) φ ∧ φ '' (ball u r ∩ upperHalf) = M ∩ U ∧
      φ '' (ball u (r / 4) ∩ upperHalf) = M ∩ U4 ∧
      (0 < u 1 ∧ r ≤ u 1 ∨ (u 1 = 0 ∧
        ∀ s1 s2, s1 ∈ Ioo (u 0 - r) (u 0 + r) → s2 ∈ Ioo (u 0 - r) (u 0 + r) → s1 ≤ s2 →
          ∫ t in s1..s2, ‖fderiv ℝ φ (mkP0 t) e0‖ < π / 2)) ∧
      ∃ W, (W, φ) ∈ A ∧ ball u r ⊆ W := by
    intro p hp
    obtain ⟨⟨W, φ⟩, hmemA, u, huWH, rfl⟩ := hA_cov p hp
    have hch := hA_chart (W, φ) hmemA
    obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp (hch.1.mem_nhds huWH.1)
    have hrel_open : ∀ s : Set Plane, IsOpen s → s ⊆ W →
        ∃ V : Set (EuclideanSpace ℝ (Fin N)), IsOpen V ∧ φ '' (s ∩ upperHalf) = M ∩ V := by
      intro s hs_open hs_sub
      obtain ⟨U0, hU0_o, hU0_e⟩ := hch.2.2.2.2.2
      obtain ⟨V0, hV0_o, hV0_e⟩ := isOpen_induced_iff.mp
        (hch.2.2.2.2.1.toHomeomorph.isOpenMap _ (hs_open.preimage continuous_subtype_val))
      have hsub_eq : Subtype.val '' (hch.2.2.2.2.1.toHomeomorph '' ((Subtype.val : ↥(W ∩ upperHalf) → Plane) ⁻¹' s)) = φ '' (s ∩ upperHalf) := by
        ext q; exact ⟨by rintro ⟨_, ⟨⟨w, hw⟩, hws, rfl⟩, rfl⟩; exact ⟨w, ⟨hws, hw.2⟩, rfl⟩,
          by rintro ⟨w, ⟨hws, hwh⟩, rfl⟩; exact ⟨⟨φ w, ⟨⟨w, ⟨hs_sub hws, hwh⟩⟩, rfl⟩⟩, ⟨⟨w, ⟨hs_sub hws, hwh⟩⟩, hws, rfl⟩, rfl⟩⟩
      refine ⟨V0 ∩ U0, hV0_o.inter hU0_o, ?_⟩; ext q; constructor
      · intro hq; rw [← hsub_eq] at hq; obtain ⟨⟨q', hq'r⟩, hq'm, rfl⟩ := hq
        have hMU : q' ∈ M ∩ U0 := by rw [← hU0_e]; obtain ⟨⟨w, hw⟩, rfl⟩ := hq'r; exact ⟨w, hw, rfl⟩
        exact ⟨hMU.1, show (⟨q', hq'r⟩ : ↥(range ((W ∩ upperHalf).restrict φ))) ∈ Subtype.val ⁻¹' V0 by rw [hV0_e]; exact hq'm, hMU.2⟩
      · rintro ⟨hqM, hqV0, hqU0⟩
        have hqr : q ∈ range ((W ∩ upperHalf).restrict φ) := by
          obtain ⟨w, hw, rfl⟩ : q ∈ φ '' (W ∩ upperHalf) := by rw [hU0_e]; exact ⟨hqM, hqU0⟩
          exact ⟨⟨w, hw⟩, rfl⟩
        rw [← hsub_eq]; exact ⟨⟨q, hqr⟩, by rw [← hV0_e]; exact hqV0, rfl⟩
    have hmk_r : ∃ r : ℝ, 0 < r ∧ r ≤ r0 ∧ (0 < u 1 ∧ r ≤ u 1 ∨ (u 1 = 0 ∧
        ∀ s1 s2, s1 ∈ Ioo (u 0 - r) (u 0 + r) → s2 ∈ Ioo (u 0 - r) (u 0 + r) → s1 ≤ s2 →
          ∫ t in s1..s2, ‖fderiv ℝ φ (mkP0 t) e0‖ < π / 2)) := by
      rcases (show 0 ≤ u 1 from huWH.2).eq_or_lt with hu0 | hupos
      · have hfc : ContinuousOn (fun t : ℝ => ‖fderiv ℝ φ (mkP0 t) e0‖) (Icc (u 0 - r0 / 2) (u 0 + r0 / 2)) :=
          (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) e0).continuous.comp_continuousOn
            (hch.2.1.continuousOn_fderiv_of_isOpen hch.1 (by simp))).norm).comp
            (continuous_id.smul continuous_const).continuousOn fun t ht => hr0_sub (by
              rw [mem_ball, dist_eq_norm, show mkP0 t - u = (t - u 0) • e0 by ext i; fin_cases i <;> simp [mkP0, e0, hu0.symm],
                norm_smul, show ‖(e0 : Plane)‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs, abs_lt]
              constructor <;> linarith [ht.1, ht.2])
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
        set M1 := max C 1; have hM1 : 0 < M1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        set r := min (r0 / 2) (π / (8 * M1))
        refine ⟨r, lt_min (by positivity) (by positivity), (min_le_left _ _).trans (by linarith), Or.inr ⟨hu0.symm, fun s1 s2 hs1 hs2 hle => ?_⟩⟩
        have hsub : Icc s1 s2 ⊆ Icc (u 0 - r0 / 2) (u 0 + r0 / 2) := fun t ht =>
          ⟨by linarith [hs1.1, ht.1, min_le_left (r0 / 2) (π / (8 * M1))], by linarith [hs2.2, ht.2, min_le_left (r0 / 2) (π / (8 * M1))]⟩
        have hbd := intervalIntegral.integral_mono_on hle ((hfc.mono (by rw [uIcc_of_le hle]; exact hsub)).intervalIntegrable (μ := volume))
          intervalIntegrable_const fun t ht => by
            have := hC t (hsub ht); rw [Real.norm_of_nonneg (norm_nonneg _)] at this; exact this.trans (le_max_left C 1)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
        have h2 : 2 * r * M1 ≤ π / 4 := by
          have := mul_le_mul_of_nonneg_right (min_le_right (r0 / 2) (π / (8 * M1))) (by linarith : 0 ≤ 2 * M1)
          field_simp [hM1.ne'] at this ⊢; linarith
        nlinarith [hs1.1, hs2.2, Real.pi_pos]
      · exact ⟨min r0 (u 1), lt_min hr0_pos hupos, min_le_left _ _, Or.inl ⟨hupos, min_le_right _ _⟩⟩
    obtain ⟨r, hr_pos, hr_le, hcase⟩ := hmk_r
    have hr_sub : ball u r ⊆ W := (ball_subset_ball hr_le).trans hr0_sub
    obtain ⟨U, hU_o, hU_e⟩ := hrel_open (ball u r) isOpen_ball hr_sub
    obtain ⟨U4, hU4_o, hU4_e⟩ := hrel_open (ball u (r / 4)) isOpen_ball ((ball_subset_ball (by linarith)).trans hr_sub)
    exact ⟨u, r, φ, U, U4, hr_pos, hU_o, hU4_o,
      (show φ u ∈ M ∩ U4 from hU4_e ▸ ⟨u, ⟨mem_ball_self (by positivity), huWH.2⟩, rfl⟩).2,
      ⟨isOpen_ball, hch.2.1.mono hr_sub, fun w hw => hch.2.2.1 w ⟨hr_sub hw.1, hw.2⟩,
        hch.2.2.2.1.mono (inter_subset_inter_left _ hr_sub),
        hch.2.2.2.2.1.comp (Topology.IsEmbedding.inclusion (inter_subset_inter_left _ hr_sub)), U, hU_o, hU_e⟩,
      hU_e, hU4_e, hcase, W, hmemA, hr_sub⟩
  choose u r φ U U4 hr hUo hU4o hpU4 hch hUeq hU4eq hcase W hWA hWsub using fun p : ↥M => hpick p.val p.property
  obtain ⟨S, hScov⟩ := hcomp.elim_finite_subcover (fun p : ↥M => U4 p) hU4o fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hpU4 ⟨x, hx⟩⟩
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let idx : Fin S.card → ↥M := fun k => (e k).val
  exact ⟨S.card, fun k => u (idx k), fun k => r (idx k), fun k => φ (idx k), fun k => U (idx k),
    fun k => hr (idx k), fun k => hUo (idx k), fun k => hch (idx k), fun k => hUeq (idx k),
    fun j k a ha b hb hab => hA_or (W (idx j), φ (idx j)) (hWA (idx j)) (W (idx k), φ (idx k)) (hWA (idx k))
      a ⟨hWsub (idx j) ha.1, ha.2⟩ b ⟨hWsub (idx k) hb.1, hb.2⟩ hab,
    fun x hx => by
      obtain ⟨p, hpS, hxU4⟩ := mem_iUnion₂.mp (hScov hx)
      refine mem_iUnion.mpr ⟨e.symm ⟨p, hpS⟩, ?_⟩
      dsimp only; rw [show idx (e.symm ⟨p, hpS⟩) = p by simp [idx], hU4eq p]; exact ⟨hx, hxU4⟩,
    fun k => hcase (idx k)⟩

lemma boundary_chart_matches_circle
    {M : Set (EuclideanSpace ℝ (Fin N))} {c : Plane} {r : ℝ} {φ : Plane → EuclideanSpace ℝ (Fin N)}
    (hr : 0 < r) (hc1 : c 1 = 0) (hchart : IsChart M (ball c r) φ)
    (hsmall : ∀ s1 s2, s1 ∈ Ioo (c 0 - r) (c 0 + r) → s2 ∈ Ioo (c 0 - r) (c 0 + r) → s1 ≤ s2 →
      ∫ t in s1..s2, ‖fderiv ℝ φ (mkP0 t) e0‖ < π / 2)
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hlip : LipschitzOnWith 1 g (Icc 0 (2 * π))) (hfull : g '' Icc 0 (2 * π) = boundary M)
    (hseam : g 0 = g (2 * π))
    (hsimple : ∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π), x < y → g x = g y → x = 0 ∧ y = 2 * π)
    (hB_ge : ENNReal.ofReal (2 * π) ≤ μH[1] (g '' Icc 0 (2 * π)))
    (harc_le : ∀ {u v : ℝ}, 0 ≤ u → v ≤ 2 * π → μH[1] (g '' Icc u v) ≤ ENNReal.ofReal (v - u))
    (hlower : ∀ {C : Set (EuclideanSpace ℝ (Fin N))}, C ⊆ g '' Icc 0 (2 * π) → IsPreconnected C →
      ∀ {x y : ℝ}, x ∈ Icc 0 (2 * π) → y ∈ Icc 0 (2 * π) → x ≤ y → g x ∈ C → g y ∈ C →
      ENNReal.ofReal (min (y - x) (2 * π - (y - x))) ≤ μH[1] C)
    (hhaus : ∀ {a b : ℝ} {γ γ' : ℝ → EuclideanSpace ℝ (Fin N)},
      (∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t) → ContinuousOn γ' (Ioo a b) →
      (∀ t ∈ Ioo a b, γ' t ≠ 0) → InjOn γ (Ioo a b) →
      ∀ {s1 s2 : ℝ}, s1 ∈ Ioo a b → s2 ∈ Ioo a b → s1 ≤ s2 →
        μH[1] (γ '' Icc s1 s2) = ENNReal.ofReal (∫ t in s1..s2, ‖γ' t‖))
    (haff : ∀ {ua ub : ℝ}, ua < ub → ∀ {θ : ℝ → ℝ},
      (∀ x ∈ Ioo ua ub, ∀ y ∈ Ioo ua ub, |θ x - θ y| = |x - y|) →
      ∃ (α ε : ℝ), (ε = 1 ∨ ε = -1) ∧ ∀ x ∈ Ioo ua ub, θ x = α + ε * x)
    (hmono_anti : ∀ {a b : ℝ} {f : ℝ → ℝ}, ContinuousOn f (Icc a b) → InjOn f (Icc a b) →
      MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    ∃ (α ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      ∀ t ∈ Ioo (c 0 - r) (c 0 + r),
        φ (mkP0 t) = circlePer g (α + ε * ∫ u in (c 0)..t, ‖fderiv ℝ φ (mkP0 u) e0‖) := by
  let a := c 0 - r; let b := c 0 + r
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t => φ (mkP0 t)
  let γ' : ℝ → EuclideanSpace ℝ (Fin N) := fun t => fderiv ℝ φ (mkP0 t) e0
  have hmem_ball : ∀ t ∈ Ioo a b, mkP0 t ∈ ball c r := fun t ht => by
    rw [mem_ball, dist_eq_norm, show mkP0 t - c = (t - c 0) • e0 by ext i; fin_cases i <;> simp [mkP0, e0, hc1],
      norm_smul, show ‖(e0 : Plane)‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hγ_d : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t := fun t ht =>
    ((hchart.2.1.contDiffAt (isOpen_ball.mem_nhds (hmem_ball t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (by change HasDerivAt (fun x : ℝ => x • e0) e0 t; simpa using (hasDerivAt_id t).smul_const e0)
  have hγ'_c : ContinuousOn γ' (Ioo a b) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) e0).continuous.comp_continuousOn
      (hchart.2.1.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))).comp
      (continuous_id.smul continuous_const).continuousOn fun t ht => hmem_ball t ht
  have hγ'_ne : ∀ t ∈ Ioo a b, γ' t ≠ 0 := fun t ht h0 => by
    have he0 : e0 = 0 := hchart.2.2.1 (mkP0 t) ⟨hmem_ball t ht, show 0 ≤ mkP0 t 1 by simp [mkP0_1]⟩ (h0.trans (map_zero _).symm)
    have h1 : e0 0 = 1 := by simp [e0]
    rw [he0] at h1; exact zero_ne_one h1
  have hγ_inj : InjOn γ (Ioo a b) := fun s hs t ht hst => by
    simpa [mkP0_0] using congrArg (fun w : Plane => w 0) (hchart.2.2.2.1
      ⟨hmem_ball s hs, show 0 ≤ mkP0 s 1 by simp [mkP0_1]⟩ ⟨hmem_ball t ht, show 0 ≤ mkP0 t 1 by simp [mkP0_1]⟩ hst)
  have hγ_bd : ∀ t ∈ Ioo a b, γ t ∈ boundary M := fun t ht => ⟨ball c r, φ, hchart, mkP0 t, hmem_ball t ht, mkP0_1 t, rfl⟩
  let σ : ℝ → ℝ := fun t => ∫ u in (c 0)..t, ‖γ' u‖
  have hnc : ContinuousOn (fun u => ‖γ' u‖) (Ioo a b) := hγ'_c.norm
  have hc0 : c 0 ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hσ_diff : ∀ s1 s2, s1 ∈ Ioo a b → s2 ∈ Ioo a b → σ s2 - σ s1 = ∫ u in s1..s2, ‖γ' u‖ := fun s1 s2 hs1 hs2 => by
    have hi : ∀ x y, x ∈ Ioo a b → y ∈ Ioo a b → IntervalIntegrable (fun u => ‖γ' u‖) volume x y :=
      fun x y hx hy => (hnc.mono fun u hu => ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) hu.1, lt_of_le_of_lt hu.2 (max_lt hx.2 hy.2)⟩).intervalIntegrable (μ := volume)
    dsimp [σ]; rw [← intervalIntegral.integral_add_adjacent_intervals (hi (c 0) s1 hc0 hs1) (hi s1 s2 hs1 hs2), add_sub_cancel_left]
  have hσ_strict : StrictMonoOn σ (Ioo a b) := fun s1 hs1 s2 hs2 hlt => by
    rw [← sub_pos, hσ_diff s1 s2 hs1 hs2]
    obtain ⟨tmin, htmin, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s1, left_mem_Icc.mpr hlt.le⟩ (hnc.mono (Icc_subset_Ioo hs1.1 hs2.2))
    have hm : 0 < ‖γ' tmin‖ := norm_pos_iff.mpr (hγ'_ne tmin (Icc_subset_Ioo hs1.1 hs2.2 htmin))
    have hbd := intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
      ((hnc.mono (by rw [uIcc_of_le hlt.le]; exact Icc_subset_Ioo hs1.1 hs2.2)).intervalIntegrable (μ := volume)) fun u hu => hmin hu
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd; nlinarith
  have hσ_c : ContinuousOn σ (Ioo a b) := fun t ht => (hasDerivAt_arcLen hnc hc0 ht).continuousAt.continuousWithinAt
  obtain ⟨α0, hα0_m, hα0_e⟩ := (hfull.symm ▸ hγ_bd (c 0) hc0 : γ (c 0) ∈ g '' Icc 0 (2 * π))
  have hcp_α0 : circlePer g α0 = γ (c 0) := (circlePer_eq_of_mem_Icc hseam hα0_m.1 hα0_m.2).trans hα0_e
  have hθ_ex : ∀ t ∈ Ioo a b, ∃ θ ∈ Ioo (α0 - π / 2) (α0 + π / 2), circlePer g θ = γ t := fun t ht => by
    obtain ⟨β, hβ_m, hβ_e⟩ := (hfull.symm ▸ hγ_bd t ht : γ t ∈ g '' Icc 0 (2 * π))
    have hcp_β : circlePer g β = γ t := (circlePer_eq_of_mem_Icc hseam hβ_m.1 hβ_m.2).trans hβ_e
    have hmin_m : min t (c 0) ∈ Ioo a b := ⟨lt_min ht.1 hc0.1, (min_le_left _ _).trans_lt ht.2⟩
    have hmax_m : max t (c 0) ∈ Ioo a b := ⟨(le_max_left _ _).trans_lt' ht.1, max_lt ht.2 hc0.2⟩
    have hlen_lt : μH[1] (γ '' Icc (min t (c 0)) (max t (c 0))) < ENNReal.ofReal (π / 2) := by
      rw [hhaus hγ_d hγ'_c hγ'_ne hγ_inj hmin_m hmax_m min_le_max]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hsmall _ _ hmin_m hmax_m min_le_max)
    obtain ⟨k, hk⟩ := circle_gap_lt hseam hlower
      (by rw [hfull]; rintro _ ⟨s, hs, rfl⟩; exact hγ_bd s (Icc_subset_Ioo hmin_m.1 hmax_m.2 hs))
      (isPreconnected_Icc.image γ fun s hs => (hγ_d s (Icc_subset_Ioo hmin_m.1 hmax_m.2 hs)).continuousAt.continuousWithinAt)
      hlen_lt ⟨c 0, ⟨min_le_right _ _, le_max_right _ _⟩, hcp_α0.symm⟩ ⟨t, ⟨min_le_left _ _, le_max_left _ _⟩, hcp_β.symm⟩
    refine ⟨β - (k : ℝ) * (2 * π), ⟨by linarith [(abs_lt.mp hk).1], by linarith [(abs_lt.mp hk).2]⟩, ?_⟩
    rw [circlePer_shift_sub g k β, hcp_β]
  classical
  let θ : ℝ → ℝ := fun t => if h : t ∈ Ioo a b then (hθ_ex t h).choose else α0
  have hθ_mem : ∀ t ∈ Ioo a b, θ t ∈ Ioo (α0 - π / 2) (α0 + π / 2) := fun t ht => by simp only [θ, dif_pos ht]; exact (hθ_ex t ht).choose_spec.1
  have hθ_eq : ∀ t ∈ Ioo a b, circlePer g (θ t) = γ t := fun t ht => by simp only [θ, dif_pos ht]; exact (hθ_ex t ht).choose_spec.2
  have hI_inj := circlePer_injOn_Icc hsimple (a := α0 - π / 2) (b := α0 + π / 2) (by linarith [Real.pi_pos])
  have hI_c := (circlePer_continuous hlip hseam).continuousOn (s := Icc (α0 - π / 2) (α0 + π / 2))
  have hθ_cont : ContinuousOn θ (Ioo a b) := fun t ht => by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    let S : Set ℝ := Icc (α0 - π / 2) (α0 + π / 2) \ ball (θ t) ε
    have hS_cl : IsClosed (circlePer g '' S) :=
      ((isCompact_Icc.diff isOpen_ball).image_of_continuousOn (hI_c.mono sdiff_subset)).isClosed
    have hnot : γ t ∉ circlePer g '' S := fun ⟨s, ⟨hsK, hsn⟩, he⟩ =>
      hsn ((hI_inj hsK (Ioo_subset_Icc_self (hθ_mem t ht)) (he.trans (hθ_eq t ht).symm)) ▸ mem_ball_self hε)
    obtain ⟨δ, hδ, hδ_m⟩ := Metric.mem_nhdsWithin_iff.mp ((hγ_d t ht).continuousAt.continuousWithinAt (hS_cl.isOpen_compl.mem_nhds hnot))
    exact ⟨δ, hδ, fun u hu hdu => by_contra fun hfar =>
      hδ_m ⟨hdu, hu⟩ ⟨θ u, ⟨Ioo_subset_Icc_self (hθ_mem u hu), fun hm => by
        rw [mem_ball] at hm; exact hfar hm⟩, hθ_eq u hu⟩⟩
  have hθ_iso : ∀ t1 ∈ Ioo a b, ∀ t2 ∈ Ioo a b, |θ t2 - θ t1| = |σ t2 - σ t1| := by
    have haux : ∀ t1 ∈ Ioo a b, ∀ t2 ∈ Ioo a b, t1 ≤ t2 → |θ t2 - θ t1| = σ t2 - σ t1 := fun t1 ht1 t2 ht2 hle => by
      have hinj : InjOn θ (Ioo a b) := fun x hx y hy hxy => hγ_inj hx hy (by rw [← hθ_eq x hx, ← hθ_eq y hy, hxy])
      have hc_sub := hθ_cont.mono (Icc_subset_Ioo ht1.1 ht2.2)
      have hθ_Icc : θ '' Icc t1 t2 = Icc (min (θ t1) (θ t2)) (max (θ t1) (θ t2)) := by
        rcases hmono_anti hc_sub (hinj.mono (Icc_subset_Ioo ht1.1 ht2.2)) with hm | ha
        · rw [min_eq_left (hm ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle), max_eq_right (hm ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle)]
          exact Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact ⟨hm ⟨le_rfl, hle⟩ hs hs.1, hm hs ⟨hle, le_rfl⟩ hs.2⟩) (intermediate_value_Icc hle hc_sub)
        · rw [min_eq_right (ha ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle), max_eq_left (ha ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle)]
          exact Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact ⟨ha hs ⟨hle, le_rfl⟩ hs.2, ha ⟨le_rfl, hle⟩ hs hs.1⟩) (intermediate_value_Icc' hle hc_sub)
      have habs : max (θ t1) (θ t2) - min (θ t1) (θ t2) = |θ t2 - θ t1| := by
        rcases le_total (θ t1) (θ t2) with l | l
        · rw [max_eq_right l, min_eq_left l, abs_of_nonneg (sub_nonneg.mpr l)]
        · rw [max_eq_left l, min_eq_right l, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr l)]
      have hgap_le : max (θ t1) (θ t2) - min (θ t1) (θ t2) ≤ π := by
        linarith [lt_min (hθ_mem t1 ht1).1 (hθ_mem t2 ht2).1, max_lt (hθ_mem t1 ht1).2 (hθ_mem t2 ht2).2]
      have hθ_img : γ '' Icc t1 t2 = circlePer g '' (θ '' Icc t1 t2) := by
        rw [image_image]; exact image_congr fun s hs => (hθ_eq s (Icc_subset_Ioo ht1.1 ht2.2 hs)).symm
      exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (sub_nonneg.mpr (hσ_strict.monotoneOn ht1 ht2 hle))).mp (by
        rw [← habs, ← circlePer_hausdorff_Icc hlip hseam hB_ge harc_le hlower min_le_max hgap_le,
          ← hθ_Icc, ← hθ_img, hhaus hγ_d hγ'_c hγ'_ne hγ_inj ht1 ht2 hle, hσ_diff t1 t2 ht1 ht2])
    intro t1 ht1 t2 ht2; rcases le_total t1 t2 with l | l
    · rw [haux t1 ht1 t2 ht2 l, abs_of_nonneg (sub_nonneg.mpr (hσ_strict.monotoneOn ht1 ht2 l))]
    · rw [abs_sub_comm, haux t2 ht2 t1 ht1 l, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hσ_strict.monotoneOn ht2 ht1 l))]
  let ψ : ℝ → ℝ := fun u => θ (Function.invFunOn σ (Ioo a b) u)
  have hσ_inv : ∀ t ∈ Ioo a b, Function.invFunOn σ (Ioo a b) (σ t) = t := fun t ht => by
    obtain ⟨hm, heq⟩ := Function.invFunOn_pos (f := σ) (s := Ioo a b) (b := σ t) ⟨t, ht, rfl⟩
    exact hσ_strict.injOn hm ht heq
  have hsub_aff : ∀ s1 ∈ Ioo a b, ∀ s2 ∈ Ioo a b, s1 < s2 →
      ∃ (α ε : ℝ), (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ Ioo s1 s2, θ t = α + ε * σ t := fun s1 hs1 s2 hs2 h12 => by
    have himg : σ '' Icc s1 s2 = Icc (σ s1) (σ s2) :=
      Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact ⟨hσ_strict.monotoneOn hs1 (Icc_subset_Ioo hs1.1 hs2.2 ht) ht.1,
        hσ_strict.monotoneOn (Icc_subset_Ioo hs1.1 hs2.2 ht) hs2 ht.2⟩)
        (intermediate_value_Icc h12.le (hσ_c.mono (Icc_subset_Ioo hs1.1 hs2.2)))
    obtain ⟨α, ε, hε, hlin⟩ := haff (θ := ψ) (hσ_strict hs1 hs2 h12) fun x hx y hy => by
      obtain ⟨tx, htx, rfl⟩ := himg.symm ▸ Ioo_subset_Icc_self hx
      obtain ⟨ty, hty, rfl⟩ := himg.symm ▸ Ioo_subset_Icc_self hy
      dsimp only [ψ]; rw [hσ_inv tx (Icc_subset_Ioo hs1.1 hs2.2 htx), hσ_inv ty (Icc_subset_Ioo hs1.1 hs2.2 hty)]
      exact hθ_iso ty (Icc_subset_Ioo hs1.1 hs2.2 hty) tx (Icc_subset_Ioo hs1.1 hs2.2 htx)
    exact ⟨α, ε, hε, fun t ht => by
      simpa [ψ, hσ_inv t (Ioo_subset_Ioo hs1.1.le hs2.2.le ht)] using
        hlin (σ t) ⟨hσ_strict hs1 (Ioo_subset_Ioo hs1.1.le hs2.2.le ht) ht.1, hσ_strict (Ioo_subset_Ioo hs1.1.le hs2.2.le ht) hs2 ht.2⟩⟩
  obtain ⟨α, ε, hε, hmid⟩ := hsub_aff (c 0 - r / 2) ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    (c 0 + r / 2) ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩ (by linarith)
  refine ⟨α, ε, hε, fun t ht => ?_⟩
  let s1' := (a + min t (c 0 - r / 2)) / 2; let s2' := (max t (c 0 + r / 2) + b) / 2
  obtain ⟨α', ε', _, hbig⟩ := hsub_aff s1'
    ⟨by dsimp [s1', a]; linarith [lt_min ht.1 (by dsimp [a]; linarith : a < c 0 - r / 2)], by dsimp [s1', a, b]; linarith [min_le_right t (c 0 - r / 2)]⟩
    s2'
    ⟨by dsimp [s2', a, b]; linarith [le_max_right t (c 0 + r / 2)], by dsimp [s2', b]; linarith [max_lt ht.2 (by dsimp [b]; linarith : c 0 + r / 2 < b)]⟩
    (by dsimp [s1', s2', a, b]; linarith [min_le_right t (c 0 - r / 2), le_max_right t (c 0 + r / 2)])
  have hc0_in : c 0 ∈ Ioo s1' s2' := ⟨by dsimp [s1', a]; linarith [min_le_right t (c 0 - r / 2)], by dsimp [s2', b]; linarith [le_max_right t (c 0 + r / 2)]⟩
  have hc1_in : c 0 + r / 4 ∈ Ioo s1' s2' := ⟨by dsimp [s1', a]; linarith [min_le_right t (c 0 - r / 2)], by dsimp [s2', b]; linarith [le_max_right t (c 0 + r / 2)]⟩
  have h1 := hmid (c 0) ⟨by linarith, by linarith⟩; have h2 := hmid (c 0 + r / 4) ⟨by linarith, by linarith⟩
  have h1' := hbig (c 0) hc0_in; have h2' := hbig (c 0 + r / 4) hc1_in
  have hσ_pos : 0 < σ (c 0 + r / 4) - σ (c 0) := sub_pos.mpr (hσ_strict hc0 ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩ (by linarith))
  have hε_eq : ε' = ε := by rcases mul_eq_zero.mp (by linarith : (ε' - ε) * (σ (c 0 + r / 4) - σ (c 0)) = 0) with h | h <;> linarith
  have hα_eq : α' = α := by rw [hε_eq] at h1'; linarith
  change γ t = circlePer g (α + ε * σ t)
  rw [← hθ_eq t ht, hbig t ⟨by dsimp [s1', a]; linarith [min_le_left t (c 0 - r / 2), ht.1],
    by dsimp [s2', b]; linarith [le_max_left t (c 0 + r / 2), ht.2]⟩, hα_eq, hε_eq]

lemma boundary_sign_constant
    {M : Set (EuclideanSpace ℝ (Fin N))} (hconn : IsConnected (boundary M))
    {m : ℕ} (center : Fin m → Plane) (radius : Fin m → ℝ)
    (φ : Fin m → Plane → EuclideanSpace ℝ (Fin N)) (U : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (hpos : ∀ k, 0 < radius k) (hUo : ∀ k, IsOpen (U k))
    (hchart : ∀ k, IsChart M (ball (center k) (radius k)) (φ k))
    (himg_eq : ∀ k, φ k '' (ball (center k) (radius k) ∩ upperHalf) = M ∩ U k)
    (hor : ∀ j k, ∀ u ∈ ball (center j) (radius j) ∩ upperHalf,
      ∀ v ∈ ball (center k) (radius k) ∩ upperHalf, φ j u = φ k v →
      0 < (Matrix.of fun a b : Fin 2 =>
        inner ℝ (fderiv ℝ (φ j) u (EuclideanSpace.single a 1))
          (fderiv ℝ (φ k) v (EuclideanSpace.single b 1))).det)
    (hcov : M ⊆ ⋃ k : Fin m, φ k '' (ball (center k) (radius k / 4) ∩ upperHalf))
    (hcase : ∀ k, (0 < center k 1 ∧ radius k ≤ center k 1) ∨ center k 1 = 0)
    (hbd_iff : ∀ {W V : Set Plane} {φ ψ : Plane → EuclideanSpace ℝ (Fin N)},
      IsChart M W φ → IsChart M V ψ →
      ∀ {u v : Plane}, u ∈ W ∩ upperHalf → v ∈ V ∩ upperHalf → φ u = ψ v → (u 1 = 0 ↔ v 1 = 0))
    (hbd_pos : ∀ {T : Plane → Plane} {x : ℝ}, DifferentiableAt ℝ T (mkP0 x) →
      0 < (fderiv ℝ T (mkP0 x)).toLinearMap.det → (∀ᶠ s in 𝓝 x, (T (mkP0 s)) 1 = 0) →
      (∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ (T (mkP0 x + h • e1)) 1) → 0 < (fderiv ℝ T (mkP0 x) e0) 0)
    (htrans : ∀ {W V : Set Plane} {φ ψ : Plane → EuclideanSpace ℝ (Fin N)}
      {u v : Plane}, IsChart M W φ → IsChart M V ψ →
      u ∈ W ∩ upperHalf → v ∈ V ∩ upperHalf → φ u = ψ v →
      ∃ T : Plane → Plane, ContDiffAt ℝ ∞ T u ∧ T u = v ∧
        (∀ᶠ w in 𝓝[upperHalf] u, w ∈ W ∧ T w ∈ V ∩ upperHalf ∧ ψ (T w) = φ w) ∧
        fderiv ℝ φ u = (fderiv ℝ ψ v).comp (fderiv ℝ T u))
    (hdet_pos_of_hor : ∀ {T : Plane → Plane} {φ ψ : Plane → EuclideanSpace ℝ (Fin N)}
      {u v : Plane}, Function.Injective (fderiv ℝ ψ v) →
      fderiv ℝ φ u = (fderiv ℝ ψ v).comp (fderiv ℝ T u) →
      0 < (Matrix.of fun a b : Fin 2 =>
        inner ℝ (fderiv ℝ φ u (EuclideanSpace.single a 1))
          (fderiv ℝ ψ v (EuclideanSpace.single b 1))).det →
      0 < (fderiv ℝ T u).toLinearMap.det)
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hsimple : ∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π), x < y → g x = g y → x = 0 ∧ y = 2 * π)
    (α ε : Fin m → ℝ) (hε : ∀ k, center k 1 = 0 → ε k = 1 ∨ ε k = -1)
    (hmatch : ∀ k, center k 1 = 0 → ∀ t ∈ Ioo (center k 0 - radius k) (center k 0 + radius k),
      φ k (mkP0 t) = circlePer g (α k + ε k * ∫ u in (center k 0)..t, ‖fderiv ℝ (φ k) (mkP0 u) e0‖)) :
    ∃ ε₀ : ℝ, (ε₀ = 1 ∨ ε₀ = -1) ∧ ∀ k, center k 1 = 0 → ε k = ε₀ := by
  let Spos := ⋃ (k : Fin m) (_ : center k 1 = 0 ∧ ε k = 1), U k
  let Sneg := ⋃ (k : Fin m) (_ : center k 1 = 0 ∧ ε k = -1), U k
  have hSpos_o : IsOpen Spos := isOpen_iUnion fun k => isOpen_iUnion fun _ => hUo k
  have hSneg_o : IsOpen Sneg := isOpen_iUnion fun k => isOpen_iUnion fun _ => hUo k
  have hbd_M : ∀ p ∈ boundary M, p ∈ M := fun p ⟨_, ψ, hψ, u, huW, hu1, hpe⟩ => by
    obtain ⟨V, -, hV⟩ := hψ.2.2.2.2.2
    rw [← hpe]
    exact (show ψ u ∈ M ∩ V by rw [← hV]; exact ⟨u, ⟨huW, le_of_eq hu1.symm⟩, rfl⟩).1
  have hbd_sub : boundary M ⊆ Spos ∪ Sneg := fun p hp => by
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.mp (hcov (hbd_M p hp))
    have huW : u ∈ ball (center k) (radius k) ∩ upperHalf := ⟨ball_subset_ball (by linarith [hpos k]) hu.1, hu.2⟩
    have hu1 : u 1 = 0 := by
      obtain ⟨_, ψ, hψ, w, hwW, hw1, hwe⟩ := hp
      exact (hbd_iff (hchart k) hψ huW ⟨hwW, le_of_eq hw1.symm⟩ hwe.symm).mpr hw1
    have hck : center k 1 = 0 := by
      rcases hcase k with ⟨_, hle⟩ | h0
      · have hd := (PiLp.norm_apply_le (u - center k) 1).trans_lt (by simpa [mem_ball, dist_eq_norm] using huW.1)
        simp only [PiLp.sub_apply, hu1, zero_sub, Real.norm_eq_abs, abs_neg] at hd
        rw [abs_of_nonneg (by linarith)] at hd; linarith
      · exact h0
    have hmemU : φ k u ∈ U k := (show φ k u ∈ M ∩ U k by rw [← himg_eq k]; exact ⟨u, huW, rfl⟩).2
    exact (hε k hck).imp (fun h1 => mem_iUnion₂.mpr ⟨k, ⟨hck, h1⟩, hmemU⟩) (fun hm => mem_iUnion₂.mpr ⟨k, ⟨hck, hm⟩, hmemU⟩)
  have hdisj : Disjoint (boundary M ∩ Spos) (boundary M ∩ Sneg) := Set.disjoint_left.mpr fun p ⟨hpB, hpP⟩ ⟨_, hpN⟩ => by
    obtain ⟨j, ⟨hcj, hεj⟩, hpUj⟩ := mem_iUnion₂.mp hpP
    obtain ⟨k, ⟨hck, hεk⟩, hpUk⟩ := mem_iUnion₂.mp hpN
    obtain ⟨u, hu, hju⟩ : p ∈ φ j '' (ball (center j) (radius j) ∩ upperHalf) := by rw [himg_eq j]; exact ⟨hbd_M p hpB, hpUj⟩
    obtain ⟨v, hv, hkv⟩ : p ∈ φ k '' (ball (center k) (radius k) ∩ upperHalf) := by rw [himg_eq k]; exact ⟨hbd_M p hpB, hpUk⟩
    have hjk : φ j u = φ k v := hju.trans hkv.symm
    have hu1 : u 1 = 0 := by
      obtain ⟨_, ψ, hψ, w, hwW, hw1, hwe⟩ := hpB
      exact (hbd_iff (hchart j) hψ hu ⟨hwW, le_of_eq hw1.symm⟩ (hju.trans hwe.symm)).mpr hw1
    have hv1 : v 1 = 0 := (hbd_iff (hchart j) (hchart k) hu hv hjk).mp hu1
    obtain ⟨T, hT_sm, hTu, hT_near, hchain⟩ := htrans (hchart j) (hchart k) hu hv hjk
    have hT_diff := hT_sm.differentiableAt (by simp)
    have hdet_pos := hdet_pos_of_hor ((hchart k).2.2.1 v hv) hchain (hor j k u hu v hv hjk)
    have hu_eq : u = mkP0 (u 0) := by ext i; fin_cases i <;> simp [mkP0_0, mkP0_1, hu1]
    have hv_eq : v = mkP0 (v 0) := by ext i; fin_cases i <;> simp [mkP0_0, mkP0_1, hv1]
    have hline_t : Tendsto mkP0 (𝓝 (u 0)) (𝓝[upperHalf] u) := tendsto_nhdsWithin_iff.mpr
      ⟨by
        have hc : ContinuousAt mkP0 (u 0) := (continuous_id.smul continuous_const : Continuous (fun x : ℝ => x • e0)).continuousAt
        have he := hc.tendsto; rw [show mkP0 (u 0) = u from hu_eq.symm] at he; exact he,
       Eventually.of_forall fun s => show 0 ≤ mkP0 s 1 by simp [mkP0_1]⟩
    have hbd_zero : ∀ᶠ s in 𝓝 (u 0), (T (mkP0 s)) 1 = 0 := by
      filter_upwards [hline_t hT_near] with s ⟨hsW, hsT, hseq⟩
      exact (hbd_iff (hchart j) (hchart k) ⟨hsW, show 0 ≤ mkP0 s 1 by simp [mkP0_1]⟩ hsT hseq.symm).mp (mkP0_1 s)
    have hbd_nn : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ (T (mkP0 (u 0) + h • e1)) 1 := by
      have ht : Tendsto (fun h : ℝ => mkP0 (u 0) + h • e1) (𝓝[>] 0) (𝓝[upperHalf] u) := tendsto_nhdsWithin_iff.mpr
        ⟨by
          have hc : ContinuousAt (fun h : ℝ => mkP0 (u 0) + h • e1) 0 :=
            (continuous_const.add (continuous_id.smul continuous_const) : Continuous (fun h : ℝ => mkP0 (u 0) + h • e1)).continuousAt
          have he := hc.continuousWithinAt.tendsto (s := Ioi 0)
          rw [show mkP0 (u 0) + (0 : ℝ) • e1 = u by rw [zero_smul, add_zero]; exact hu_eq.symm] at he
          exact he,
         Eventually.mono self_mem_nhdsWithin fun h (hh : 0 < h) => show 0 ≤ (mkP0 (u 0) + h • e1) 1 by simp [mkP0_1, e1]; linarith⟩
      exact Filter.Eventually.mono (ht hT_near) fun _ hh => hh.2.1.2
    have hτ'_pos := hbd_pos (hu_eq ▸ hT_diff) (hu_eq ▸ hdet_pos) hbd_zero hbd_nn
    let τ : ℝ → ℝ := fun s => (T (mkP0 s)) 0
    let σj : ℝ → ℝ := fun s => ∫ x in (center j 0)..s, ‖fderiv ℝ (φ j) (mkP0 x) e0‖
    let σk : ℝ → ℝ := fun s => ∫ x in (center k 0)..s, ‖fderiv ℝ (φ k) (mkP0 x) e0‖
    have hτ_d : HasDerivAt τ ((fderiv ℝ T (mkP0 (u 0)) e0) 0) (u 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (u 0)
        ((hu_eq ▸ hT_diff).hasFDerivAt.comp_hasDerivAt (u 0) (by change HasDerivAt (fun x : ℝ => x • e0) e0 (u 0); simpa using (hasDerivAt_id (u 0)).smul_const e0))
    have hσ_d : ∀ i, center i 1 = 0 → ∀ {s : ℝ}, mkP0 s ∈ ball (center i) (radius i) →
        HasDerivAt (fun t => ∫ x in (center i 0)..t, ‖fderiv ℝ (φ i) (mkP0 x) e0‖) ‖fderiv ℝ (φ i) (mkP0 s) e0‖ s := fun i hci {s} hs => by
      have hs_in : s ∈ Ioo (center i 0 - radius i) (center i 0 + radius i) := by
        have := (PiLp.norm_apply_le (mkP0 s - center i) 0).trans_lt (by simpa [mem_ball, dist_eq_norm] using hs)
        simp only [PiLp.sub_apply, mkP0_0, Real.norm_eq_abs, abs_lt] at this; exact ⟨by linarith, by linarith⟩
      exact hasDerivAt_arcLen
        (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) e0).continuous.comp_continuousOn
          ((hchart i).2.1.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))).norm.comp
          (continuous_id.smul continuous_const).continuousOn fun t ht => by
            rw [mem_ball, dist_eq_norm, show mkP0 t - center i = (t - center i 0) • e0 by ext d; fin_cases d <;> simp [mkP0, e0, hci],
              norm_smul, show ‖(e0 : Plane)‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs, abs_lt]
            constructor <;> linarith [ht.1, ht.2])
        ⟨by linarith [hpos i], by linarith [hpos i]⟩ hs_in
    have hτu : τ (u 0) = v 0 := by dsimp [τ]; rw [← hu_eq, hTu]
    have hcomp_d : HasDerivAt (fun s => (α k + ε k * σk (τ s)) - (α j + ε j * σj s))
        (ε k * (‖fderiv ℝ (φ k) (mkP0 (v 0)) e0‖ * (fderiv ℝ T (mkP0 (u 0)) e0) 0) - ε j * ‖fderiv ℝ (φ j) (mkP0 (u 0)) e0‖) (u 0) := by
      have h1 := ((hτu ▸ hσ_d k hck (hv_eq ▸ hv.1)).comp (u 0) hτ_d).const_mul (ε k) |>.const_add (α k)
      rw [hτu] at h1; exact h1.sub (((hσ_d j hcj (hu_eq ▸ hu.1)).const_mul (ε j)).const_add (α j))
    have hdiff_ev : ∀ᶠ s in 𝓝 (u 0), circlePer g (α k + ε k * σk (τ s)) = circlePer g (α j + ε j * σj s) := by
      filter_upwards [hline_t hT_near, hbd_zero] with s ⟨hsW, hsT, hseq⟩ hTs1
      have hs_in : s ∈ Ioo (center j 0 - radius j) (center j 0 + radius j) := by
        have := (PiLp.norm_apply_le (mkP0 s - center j) 0).trans_lt (by simpa [mem_ball, dist_eq_norm] using hsW)
        simp only [PiLp.sub_apply, mkP0_0, Real.norm_eq_abs, abs_lt] at this; exact ⟨by linarith, by linarith⟩
      have hτs_in : τ s ∈ Ioo (center k 0 - radius k) (center k 0 + radius k) := by
        have := (PiLp.norm_apply_le (T (mkP0 s) - center k) 0).trans_lt (by simpa [mem_ball, dist_eq_norm] using hsT.1)
        simp only [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at this; exact ⟨by linarith, by linarith⟩
      rw [← hmatch k hck (τ s) hτs_in, ← (show T (mkP0 s) = mkP0 (τ s) by ext i; fin_cases i <;> simp [τ, mkP0_0, mkP0_1, hTs1]),
        hseq, hmatch j hcj s hs_in]
    obtain ⟨q0, hq0⟩ := circlePer_eq_imp_int_mul hsimple hdiff_ev.self_of_nhds
    have hconst_ev : ∀ᶠ s in 𝓝 (u 0), (α k + ε k * σk (τ s)) - (α j + ε j * σj s) = (q0 : ℝ) * (2 * π) := by
      have hc := (hcomp_d.continuousAt.sub (continuousAt_const (y := (q0 : ℝ) * (2 * π)))).abs
      have hlt : ∀ᶠ s in 𝓝 (u 0), |((α k + ε k * σk (τ s)) - (α j + ε j * σj s)) - (q0 : ℝ) * (2 * π)| < π :=
        hc.tendsto.eventually (by change Iio π ∈ 𝓝 _; dsimp only [Pi.sub_apply]; rw [hq0, sub_self, abs_zero]; exact Iio_mem_nhds Real.pi_pos)
      filter_upwards [hdiff_ev, hlt] with s hseq hsb
      obtain ⟨q, hq⟩ := circlePer_eq_imp_int_mul hsimple hseq
      have hq_eq : q = q0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |((q - q0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
        rw [hq, show (q : ℝ) * (2 * π) - (q0 : ℝ) * (2 * π) = ((q - q0 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hsb
        nlinarith [Real.pi_pos]
      rw [hq, hq_eq]
    have hder_zero := hcomp_d.unique ((hasDerivAt_const (u 0) ((q0 : ℝ) * (2 * π))).congr_of_eventuallyEq hconst_ev)
    rw [hεj, hεk] at hder_zero
    have hne_d : ∀ i, ∀ {w : Plane}, w ∈ ball (center i) (radius i) ∩ upperHalf → 0 < ‖fderiv ℝ (φ i) w e0‖ := fun i {w} hw =>
      norm_pos_iff.mpr fun h0 => by
        have he0 : e0 = 0 := (hchart i).2.2.1 w hw (h0.trans (map_zero _).symm)
        have h1 : e0 0 = 1 := by simp [e0]
        rw [he0] at h1; exact zero_ne_one h1
    nlinarith [hu_eq ▸ hne_d j hu, hv_eq ▸ hne_d k hv]
  have hpt : ∀ k, center k 1 = 0 → φ k (mkP0 (center k 0)) ∈ boundary M ∧ φ k (mkP0 (center k 0)) ∈ U k := fun k hck => by
    have hm : mkP0 (center k 0) ∈ ball (center k) (radius k) := by
      rw [mem_ball, dist_eq_norm, show mkP0 (center k 0) - center k = 0 by ext i; fin_cases i <;> simp [mkP0_0, mkP0_1, hck]]
      simp [hpos k]
    exact ⟨⟨ball (center k) (radius k), φ k, hchart k, mkP0 (center k 0), hm, mkP0_1 _, rfl⟩,
      (show φ k (mkP0 (center k 0)) ∈ M ∩ U k by rw [← himg_eq k]; exact ⟨_, ⟨hm, show 0 ≤ mkP0 (center k 0) 1 by simp [mkP0_1]⟩, rfl⟩).2⟩
  by_cases h1 : (boundary M ∩ Spos).Nonempty
  · refine ⟨1, Or.inl rfl, fun k hck => (hε k hck).resolve_right fun hkm1 => ?_⟩
    obtain ⟨z, hzB, hzP, hzN⟩ := hconn.isPreconnected Spos Sneg hSpos_o hSneg_o hbd_sub h1
      ⟨_, (hpt k hck).1, mem_iUnion₂.mpr ⟨k, ⟨hck, hkm1⟩, (hpt k hck).2⟩⟩
    exact Set.disjoint_left.mp hdisj ⟨hzB, hzP⟩ ⟨hzB, hzN⟩
  · refine ⟨-1, Or.inr rfl, fun k hck => (hε k hck).resolve_left fun hk1 => h1
      ⟨_, (hpt k hck).1, mem_iUnion₂.mpr ⟨k, ⟨hck, hk1⟩, (hpt k hck).2⟩⟩⟩

end FillingArea.BoundaryGlue
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.GlobalStokes

variable {N : ℕ}

private noncomputable def e0 : Plane := EuclideanSpace.single 0 1
private noncomputable def e1 : Plane := EuclideanSpace.single 1 1
private noncomputable def mkP0 (x : ℝ) : Plane := x • e0

/-- Lipschitz bound on `u ↦ (intrinsicDist M (φ u) p).toReal` on a convex compact subset of a chart. -/
lemma lipschitzOn_dist_chart
    {M : Set (EuclideanSpace ℝ (Fin N))} {W : Set Plane} {φ : Plane → EuclideanSpace ℝ (Fin N)}
    (hchart : IsChart M W φ) {c : Plane} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall c (r / 2) ⊆ W)
    (htri : ∀ a b d : EuclideanSpace ℝ (Fin N), intrinsicDist M a d ≤ intrinsicDist M a b + intrinsicDist M b d)
    (hcomm : ∀ a b : EuclideanSpace ℝ (Fin N), intrinsicDist M a b = intrinsicDist M b a)
    (hseg : ∀ {u v : Plane}, (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u + t • v ∈ W ∩ upperHalf) →
      ∀ {C : ℝ}, 0 ≤ C → (∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ φ ((1 - t) • u + t • v)‖ ≤ C) →
      intrinsicDist M (φ u) (φ v) ≤ ENNReal.ofReal (C * ‖v - u‖))
    (hfin : ∀ u ∈ closedBall c (r / 2) ∩ upperHalf, ∀ {p : EuclideanSpace ℝ (Fin N)}, p ∈ M →
      intrinsicDist M (φ u) p ≠ ⊤) :
    ∃ K : NNReal, ∀ p ∈ M,
      LipschitzOnWith K (fun u => (intrinsicDist M (φ u) p).toReal) (closedBall c (r / 2) ∩ upperHalf) := by
  have hfc : ContinuousOn (fun u => ‖fderiv ℝ φ u‖) (closedBall c (r / 2)) :=
    ((hchart.2.1.continuousOn_fderiv_of_isOpen hchart.1 (by simp)).mono hsub).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall c (r / 2)).exists_bound_of_continuousOn hfc
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, fun p hp => lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv => ?_⟩
  have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u + t • v ∈ closedBall c (r / 2) ∩ upperHalf := fun t ht =>
    ⟨convex_closedBall c (r / 2) hu.1 hv.1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _), by
      change 0 ≤ ((1 - t) • u + t • v) 1
      have : 0 ≤ u 1 := hu.2; have : 0 ≤ v 1 := hv.2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [ht.1, ht.2]⟩
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ φ ((1 - t) • u + t • v)‖ ≤ (K : ℝ) := fun t ht => by
    have := hC _ (hseg_in t ht).1; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  have hd_uv : intrinsicDist M (φ u) (φ v) ≤ ENNReal.ofReal ((K : ℝ) * ‖v - u‖) :=
    hseg (fun t ht => ⟨hsub (hseg_in t ht).1, (hseg_in t ht).2⟩) K.coe_nonneg hbd
  have h1 : (intrinsicDist M (φ u) p).toReal - (intrinsicDist M (φ v) p).toReal ≤ (K : ℝ) * dist u v := by
    have hle := (htri (φ u) (φ v) p).trans (add_le_add_left hd_uv _)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin v hv hp⟩) hle
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (hfin v hv hp), ENNReal.toReal_ofReal (by positivity)] at htr
    rw [dist_comm, dist_eq_norm]; linarith
  have h2 : (intrinsicDist M (φ v) p).toReal - (intrinsicDist M (φ u) p).toReal ≤ (K : ℝ) * dist u v := by
    have hle := (htri (φ v) (φ u) p).trans (add_le_add_left (hcomm (φ v) (φ u) ▸ hd_uv) _)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin u hu hp⟩) hle
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (hfin u hu hp), ENNReal.toReal_ofReal (by positivity)] at htr
    rw [dist_comm, dist_eq_norm]; linarith
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩

/-- 1D change of variables for a single boundary chart integral on a small arc (`length < π / 2`). -/
lemma boundary_chart_integral_eq
    {a b c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    {θ θ' : ℝ → ℝ} {ε₀ : ℝ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hθ_d : ∀ x ∈ Icc a b, HasDerivAt θ (θ' x) x)
    (hθ'_c : ContinuousOn θ' (Icc a b))
    (hθ'_sign : ∀ x ∈ Icc a b, (ε₀ = 1 → 0 < θ' x) ∧ (ε₀ = -1 → θ' x < 0))
    (hspan : |θ b - θ a| < π / 2)
    {H : ℝ → ℝ} (hH_per : Function.Periodic H (2 * π))
    (hH_int : IntegrableOn H (Icc (min (θ a) (θ b)) (max (θ a) (θ b))) volume)
    (hH_per_zero : ∀ u ∈ Ioc (max (θ a) (θ b)) (min (θ a) (θ b) + 2 * π), H u = 0) :
    ∫ x in a..b, H (θ x) * θ' x =
      ε₀ * ∫ u in (0 : ℝ)..(2 * π), H u := by
  have hθ_mono_or_anti : (ε₀ = 1 → StrictMonoOn θ (Icc a b)) ∧ (ε₀ = -1 → StrictAntiOn θ (Icc a b)) := by
    constructor
    · intro h1
      exact strictMonoOn_of_deriv_pos (convex_Icc a b) (fun x hx => (hθ_d x hx).continuousAt.continuousWithinAt)
        fun x hx => by rw [(hθ_d x (interior_subset hx)).deriv]; exact (hθ'_sign x (interior_subset hx)).1 h1
    · intro hm1
      exact strictAntiOn_of_deriv_neg (convex_Icc a b) (fun x hx => (hθ_d x hx).continuousAt.continuousWithinAt)
        fun x hx => by rw [(hθ_d x (interior_subset hx)).deriv]; exact (hθ'_sign x (interior_subset hx)).2 hm1
  have hθ_inj : InjOn θ (Icc a b) := by
    rcases hε₀ with h1 | hm1
    · exact (hθ_mono_or_anti.1 h1).injOn
    · exact (hθ_mono_or_anti.2 hm1).injOn
  have hθ_img : θ '' Icc a b = Icc (min (θ a) (θ b)) (max (θ a) (θ b)) := by
    have hθ_c : ContinuousOn θ (Icc a b) := fun x hx => (hθ_d x hx).continuousAt.continuousWithinAt
    rcases hε₀ with h1 | hm1
    · have hm := hθ_mono_or_anti.1 h1
      rw [min_eq_left (hm.monotoneOn ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)),
        max_eq_right (hm.monotoneOn ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))]
      refine Subset.antisymm ?_ (intermediate_value_Icc (by linarith) hθ_c)
      rintro _ ⟨x, hx, rfl⟩; exact ⟨hm.monotoneOn ⟨le_rfl, by linarith⟩ hx hx.1, hm.monotoneOn hx ⟨by linarith, le_rfl⟩ hx.2⟩
    · have ha := hθ_mono_or_anti.2 hm1
      rw [min_eq_right (ha.antitoneOn ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)),
        max_eq_left (ha.antitoneOn ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))]
      refine Subset.antisymm ?_ (intermediate_value_Icc' (by linarith) hθ_c)
      rintro _ ⟨x, hx, rfl⟩; exact ⟨ha.antitoneOn hx ⟨by linarith, le_rfl⟩ hx.2, ha.antitoneOn ⟨le_rfl, by linarith⟩ hx hx.1⟩
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun x hx => (hθ_d x hx).hasDerivWithinAt) hθ_inj H
  rw [hθ_img] at hcv
  have hcov : ∫ x in a..b, H (θ x) * θ' x = ε₀ * ∫ u in (min (θ a) (θ b))..(max (θ a) (θ b)), H u := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ b),
      intervalIntegral.integral_of_le (min_le_max : min (θ a) (θ b) ≤ max (θ a) (θ b)),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, hcv, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp only [smul_eq_mul]
    rcases hε₀ with h1 | hm1
    · rw [h1, one_mul, abs_of_pos ((hθ'_sign x hx).1 h1)]; ring
    · rw [hm1, abs_of_neg ((hθ'_sign x hx).2 hm1)]; ring
  rw [hcov]; congr 1
  set lo := min (θ a) (θ b); set hi := max (θ a) (θ b)
  have hlo_hi : lo ≤ hi := min_le_max
  have hgap : hi - lo < 2 * π := by
    have : hi - lo = |θ b - θ a| := by
      dsimp [lo, hi]; rcases le_total (θ a) (θ b) with l | l
      · rw [max_eq_right l, min_eq_left l, abs_of_nonneg (sub_nonneg.mpr l)]
      · rw [max_eq_left l, min_eq_right l, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr l)]
    linarith [Real.pi_pos]
  have hper_eq : ∫ u in (0 : ℝ)..(2 * π), H u = ∫ u in lo..(lo + 2 * π), H u := by
    simpa [zero_add] using hH_per.intervalIntegral_add_eq 0 lo
  rw [hper_eq]
  have hsplit : ∫ u in lo..(lo + 2 * π), H u =
      (∫ u in lo..hi, H u) + ∫ u in hi..(lo + 2 * π), H u := by
    have h1 : IntervalIntegrable H volume lo hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlo_hi).mpr hH_int
    have h2 : IntervalIntegrable H volume hi (lo + 2 * π) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        ((integrableOn_zero (s := Ioc hi (lo + 2 * π))).congr_fun (fun u hu => (hH_per_zero u hu).symm) measurableSet_Ioc)
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  rw [hsplit]
  have hzero_tail : ∫ u in hi..(lo + 2 * π), H u = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => hH_per_zero u hu
  rw [hzero_tail, add_zero]

end FillingArea.GlobalStokes
end

section
namespace FillingArea.Main

open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

variable {N : ℕ}

private noncomputable def e0 : Plane := EuclideanSpace.single 0 1
private noncomputable def e1 : Plane := EuclideanSpace.single 1 1
private noncomputable def mkP0 (x : ℝ) : Plane := x • e0
private noncomputable def pToC (v : Plane) : ℂ := ⟨v 0, v 1⟩

private noncomputable def jac2 (f g : Plane → ℝ) (u : Plane) : ℝ :=
  fderiv ℝ f u e0 * fderiv ℝ g u e1 - fderiv ℝ f u e1 * fderiv ℝ g u e0

private lemma plane_line_null : volume ({u : Plane | u 1 = 0} : Set Plane) = 0 := by
  let ep := FillingArea.GlobalStokesLimit.LocalGreen.planeEP
  have hmp : MeasurePreserving ep volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : {u : Plane | u 1 = 0} = ep ⁻¹' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
    ext u; simp [ep, FillingArea.GlobalStokesLimit.LocalGreen.planeEP]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma ae_pos_coord1' {W : Set Plane} (hWm : MeasurableSet W) :
    ∀ᵐ u ∂(volume.restrict (W ∩ upperHalf)), 0 < u 1 := by
  have hH : MeasurableSet upperHalf :=
    measurableSet_le measurable_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  rw [ae_restrict_iff' (hWm.inter hH)]
  have hnull : volume {u : Plane | u 1 = 0} = 0 := plane_line_null
  filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu hmem
  exact lt_of_le_of_ne hmem.2 (Ne.symm hu)


private lemma measurableSet_upperHalf' : MeasurableSet upperHalf :=
  measurableSet_le measurable_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable

private noncomputable def χPull {m : ℕ}
    (center : Fin m → Plane) (radius : Fin m → ℝ)
    (φ : Fin m → Plane → EuclideanSpace ℝ (Fin N))
    (χ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ) (k j : Fin m) (u : Plane) : ℝ :=
  @ite ℝ (u ∈ ball (center j) (radius j) ∩ upperHalf) (Classical.propDecidable _) (χ k (φ j u)) 0

private lemma smooth_chi_comp
    {M : Set (EuclideanSpace ℝ (Fin N))} {m : ℕ}
    (center : Fin m → Plane) (radius : Fin m → ℝ) (hpos : ∀ k, 0 < radius k)
    (φ : Fin m → Plane → EuclideanSpace ℝ (Fin N)) (U : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (hch : ∀ k, IsChart M (ball (center k) (radius k)) (φ k))
    (himg : ∀ k, φ k '' (ball (center k) (radius k) ∩ upperHalf) = M ∩ U k)
    (hcov : M ⊆ ⋃ k : Fin m, φ k '' (ball (center k) (radius k / 4) ∩ upperHalf))
    (η : Fin m → Plane → ℝ) (χ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ)
    (hη_sm : ∀ k, ContDiff ℝ ∞ (η k))
    (hη_bd : ∀ k u, 0 ≤ η k u ∧ η k u ≤ 1)
    (hη_supp : ∀ k, tsupport (η k) ⊆ closedBall (center k) (radius k / 3))
    (hη_one : ∀ k u, u ∈ closedBall (center k) (radius k / 4) → η k u = 1)
    (hχ_eq : ∀ k u, u ∈ ball (center k) (radius k) ∩ upperHalf →
      χ k (φ k u) = η k u / ∑ l : Fin m,
        @dite ℝ (∃ v ∈ ball (center l) (radius l) ∩ upperHalf, φ l v = φ k u)
          (Classical.propDecidable _) (fun h => η l h.choose) (fun _ => 0))
    (hχ_supp : ∀ k p, p ∉ φ k '' (closedBall (center k) (radius k / 3) ∩ upperHalf) → χ k p = 0)
    (k j : Fin m) {u : Plane} (hu : u ∈ ball (center j) (radius j) ∩ upperHalf) :
    ∃ (V : Set Plane) (f' : Plane → ℝ),
      IsOpen V ∧ u ∈ V ∧ ContDiffOn ℝ 1 f' V ∧ ∀ w ∈ V ∩ upperHalf, χ k (φ j w) = f' w := by
  -- For every chart `l`, `w ↦ ξ l (φ j w)` is locally `C^∞` around `u`!
  have hξ_loc : ∀ l : Fin m, ∃ (V : Set Plane) (g' : Plane → ℝ),
      IsOpen V ∧ u ∈ V ∧ ContDiffOn ℝ 1 g' V ∧ ∀ w ∈ V ∩ upperHalf,
        (@dite ℝ (∃ v ∈ ball (center l) (radius l) ∩ upperHalf, φ l v = φ j w)
          (Classical.propDecidable _) (fun h => η l h.choose) (fun _ => 0)) = g' w := by
    intro l
    let Kl : Set Plane := closedBall (center l) (radius l / 3) ∩ upperHalf
    have hKl_comp : IsCompact Kl :=
      (isCompact_closedBall (center l) (radius l / 3)).inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    have himg_cl : IsClosed (φ l '' Kl) :=
      (hKl_comp.image_of_continuousOn ((hch l).2.1.continuousOn.mono
        (fun w hw => ball_subset_ball (by linarith [hpos l]) (closedBall_subset_ball (by linarith [hpos l]) hw.1)))).isClosed
    by_cases hmem : φ j u ∈ φ l '' Kl
    · obtain ⟨v, hvKl, hveq⟩ := hmem
      have hvWH : v ∈ ball (center l) (radius l) ∩ upperHalf :=
        ⟨closedBall_subset_ball (by linarith [hpos l]) hvKl.1, hvKl.2⟩
      obtain ⟨gl, hgl_sm, hgl_inv⟩ := FillingArea.Surface.localLeftSmooth
        ((hch l).2.1.contDiffAt (isOpen_ball.mem_nhds hvWH.1)) ((hch l).2.2.1 v hvWH)
      let T : Plane → Plane := gl ∘ φ j
      have hT_sm : ContDiffAt ℝ ∞ T u := (hveq ▸ hgl_sm).comp u ((hch j).2.1.contDiffAt (isOpen_ball.mem_nhds hu.1))
      have hTu : T u = v := by change gl (φ j u) = v; rw [← hveq]; exact hgl_inv.self_of_nhds
      have hnear := FillingArea.Surface.chartNear (hch l) hvWH
        (Filter.inter_mem (isOpen_ball.mem_nhds hvWH.1) hgl_inv)
      have ht_j : Tendsto (φ j) (𝓝[upperHalf] u) (𝓝[M] φ l v) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by rw [hveq]; exact ((hch j).2.1.contDiffAt (isOpen_ball.mem_nhds hu.1)).continuousAt.continuousWithinAt,
           Filter.eventually_of_mem (Filter.inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hu.1)) self_mem_nhdsWithin)
             fun w hw => (show φ j w ∈ M ∩ U j by rw [← himg j]; exact ⟨w, hw, rfl⟩).1⟩
      obtain ⟨V1, hV1_nhd, hV1_sm⟩ := hT_sm.contDiffOn (m := 1) (by simp) (by simp)
      obtain ⟨V1', hV1'_s, hV1'_o, hV1'_u⟩ := _root_.mem_nhds_iff.mp hV1_nhd
      obtain ⟨V2, hV2_s, hV2_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ht_j hnear)
      obtain ⟨V2', hV2'_s, hV2'_o, hV2'_u⟩ := _root_.mem_nhds_iff.mp hV2_s
      refine ⟨ball (center j) (radius j) ∩ (V1' ∩ V2'), fun w => η l (T w),
        isOpen_ball.inter (hV1'_o.inter hV2'_o),
        ⟨hu.1, hV1'_u, hV2'_u⟩,
        ((hη_sm l).of_le (by simp)).comp_contDiffOn (hV1_sm.mono (fun w hw => hV1'_s hw.2.1)),
        fun w ⟨⟨hwB, _, hwV2'⟩, hwH⟩ => ?_⟩
      obtain ⟨z, ⟨hzWH, hzB, hgz⟩, hzw⟩ := hV2_sub ⟨hV2'_s hwV2', hwH⟩
      have hTw : T w = z := by change gl (φ j w) = z; rw [← hzw]; exact hgz
      have hex : ∃ v' ∈ ball (center l) (radius l) ∩ upperHalf, φ l v' = φ j w := ⟨z, hzWH, hzw⟩
      have hch_eq : hex.choose = z := (hch l).2.2.2.1 hex.choose_spec.1 hzWH (hex.choose_spec.2.trans hzw.symm)
      simp only [dif_pos hex, hch_eq, hTw]
    · -- `φ j u ∉ φ l '' Kl`: closed complement gives open neighborhood where `ξ l (φ j w) = 0`!
      have hopen : φ j ⁻¹' (φ l '' Kl)ᶜ ∩ ball (center j) (radius j) ∈ 𝓝 u := by
        have hc : ContinuousAt (φ j) u := ((hch j).2.1.contDiffAt (isOpen_ball.mem_nhds hu.1)).continuousAt
        exact Filter.inter_mem (hc.preimage_mem_nhds (himg_cl.isOpen_compl.mem_nhds hmem)) (isOpen_ball.mem_nhds hu.1)
      obtain ⟨V, hVs, hVo, huV⟩ := _root_.mem_nhds_iff.mp hopen
      refine ⟨V, fun _ => 0, hVo, huV, contDiffOn_const, fun w hw => ?_⟩
      have hnot : φ j w ∉ φ l '' Kl := (hVs hw.1).1
      split_ifs with h
      · have : h.choose ∉ closedBall (center l) (radius l / 3) := fun hm =>
          hnot ⟨h.choose, ⟨hm, h.choose_spec.1.2⟩, h.choose_spec.2⟩
        exact image_eq_zero_of_notMem_tsupport fun ht => this (hη_supp l ht)
      · rfl
  choose Vl gl hVlo huVl hgl_sm hgl_eq using hξ_loc
  let V : Set Plane := ⋂ l : Fin m, Vl l
  have hVo : IsOpen V := isOpen_iInter_of_finite hVlo
  have huV : u ∈ V := mem_iInter.mpr huVl
  have hsum_sm : ContDiffOn ℝ 1 (fun w => ∑ l : Fin m, gl l w) V :=
    ContDiffOn.sum fun l _ => (hgl_sm l).mono (iInter_subset Vl l)
  have hsum_ge_one : ∀ w ∈ V ∩ upperHalf, w ∈ ball (center j) (radius j) → 1 ≤ ∑ l : Fin m, gl l w := by
    intro w ⟨hwV, hwH⟩ hwB
    have hsum_eq : ∑ l : Fin m, gl l w = ∑ l : Fin m,
        @dite ℝ (∃ v ∈ ball (center l) (radius l) ∩ upperHalf, φ l v = φ j w)
          (Classical.propDecidable _) (fun h => η l h.choose) (fun _ => 0) :=
      Finset.sum_congr rfl fun l _ => (hgl_eq l w ⟨mem_iInter.mp hwV l, hwH⟩).symm
    have hM_w : φ j w ∈ M := by
      obtain ⟨Uj, -, hUj⟩ := (hch j).2.2.2.2.2
      exact (show φ j w ∈ M ∩ Uj by rw [← hUj]; exact ⟨w, ⟨hwB, hwH⟩, rfl⟩).1
    rw [hsum_eq]
    obtain ⟨l0, v0, hv0, hve0⟩ := mem_iUnion.mp (hcov hM_w)
    have hv0W : v0 ∈ ball (center l0) (radius l0) ∩ upperHalf :=
      ⟨ball_subset_ball (by linarith [hpos l0]) hv0.1, hv0.2⟩
    have hex : ∃ v ∈ ball (center l0) (radius l0) ∩ upperHalf, φ l0 v = φ j w := ⟨v0, hv0W, hve0⟩
    have hch0 : hex.choose = v0 := (hch l0).2.2.2.1 hex.choose_spec.1 hv0W (hex.choose_spec.2.trans hve0.symm)
    have h0_eq : @dite ℝ (∃ v ∈ ball (center l0) (radius l0) ∩ upperHalf, φ l0 v = φ j w)
        (Classical.propDecidable _) (fun h => η l0 h.choose) (fun _ => 0) = η l0 v0 := by
      rw [dif_pos hex]; exact congrArg (η l0) hch0
    calc (1 : ℝ) = η l0 v0 := (hη_one l0 v0 (ball_subset_closedBall hv0.1)).symm
      _ = @dite ℝ (∃ v ∈ ball (center l0) (radius l0) ∩ upperHalf, φ l0 v = φ j w)
            (Classical.propDecidable _) (fun h => η l0 h.choose) (fun _ => 0) := h0_eq.symm
      _ ≤ ∑ l : Fin m, @dite ℝ (∃ v ∈ ball (center l) (radius l) ∩ upperHalf, φ l v = φ j w)
            (Classical.propDecidable _) (fun h => η l h.choose) (fun _ => 0) :=
          Finset.single_le_sum (f := fun l => @dite ℝ (∃ v ∈ ball (center l) (radius l) ∩ upperHalf, φ l v = φ j w)
            (Classical.propDecidable _) (fun h => η l h.choose) (fun _ => 0))
            (fun l _ => by
              by_cases hl : ∃ v ∈ ball (center l) (radius l) ∩ upperHalf, φ l v = φ j w
              · rw [dif_pos hl]; exact (hη_bd l _).1
              · rw [dif_neg hl])
            (Finset.mem_univ l0)
  have hu_pos : 1 ≤ ∑ l : Fin m, gl l u := hsum_ge_one u ⟨huV, hu.2⟩ hu.1
  have hV'_nhd : (V ∩ ball (center j) (radius j)) ∩ {w : Plane | 1 / 2 < ∑ l : Fin m, gl l w} ∈ 𝓝 u :=
    Filter.inter_mem ((hVo.inter isOpen_ball).mem_nhds ⟨huV, hu.1⟩)
      ((hsum_sm.continuousOn.continuousAt (hVo.mem_nhds huV)).preimage_mem_nhds (Ioi_mem_nhds (show (1 / 2 : ℝ) < ∑ l : Fin m, gl l u by linarith)))
  obtain ⟨V', hV'_s, hV'_o, huV'⟩ := _root_.mem_nhds_iff.mp hV'_nhd
  refine ⟨V', fun w => gl k w / ∑ l : Fin m, gl l w, hV'_o, huV',
    ((hgl_sm k).mono (fun w hw => iInter_subset Vl k (hV'_s hw).1.1)).div
      (hsum_sm.mono (fun w hw => (hV'_s hw).1.1)) fun w hw => by
        have hpos : (1 / 2 : ℝ) < ∑ l : Fin m, gl l w := (hV'_s hw).2
        linarith,
    fun w ⟨hwV', hwH⟩ => ?_⟩
  have hwV : w ∈ V := (hV'_s hwV').1.1
  have hsum_pos : ∀ l : Fin m,
      (@dite ℝ (∃ v ∈ ball (center l) (radius l) ∩ upperHalf, φ l v = φ j w)
        (Classical.propDecidable _) (fun h => η l h.choose) (fun _ => 0)) = gl l w :=
    fun l => hgl_eq l w ⟨mem_iInter.mp hwV l, hwH⟩
  by_cases hmem : φ j w ∈ φ k '' (ball (center k) (radius k) ∩ upperHalf)
  · obtain ⟨v, hv, hve⟩ := hmem
    have := hχ_eq k v hv
    rw [hve] at this
    rw [this, show η k v = gl k w by
      have hex : ∃ v' ∈ ball (center k) (radius k) ∩ upperHalf, φ k v' = φ j w := ⟨v, hv, hve⟩
      have hch_eq : hex.choose = v := (hch k).2.2.2.1 hex.choose_spec.1 hv (hex.choose_spec.2.trans hve.symm)
      rw [← hsum_pos k, dif_pos hex]; exact congrArg (η k) hch_eq.symm]
    congr 1; exact Finset.sum_congr rfl fun l _ => hsum_pos l
  · have h0 := hχ_supp k (φ j w) fun ⟨v, hv, hve⟩ =>
      hmem ⟨v, ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩, hve⟩
    have hg0 : gl k w = 0 := by rw [← hsum_pos k, dif_neg (fun ⟨v, hv, hve⟩ => hmem ⟨v, hv, hve⟩)]
    simp [h0, hg0]

/-- Monotone or antitone dichotomy for continuous injections on `[a, b]` (IVT). -/
private lemma mono_or_anti_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b) := by
  by_cases hab : a < b
  · have h_tri : ∀ {x y z : ℝ}, x ∈ Icc a b → y ∈ Icc a b → z ∈ Icc a b →
        x < y → y < z → (f x < f y ↔ f y < f z) := fun {x y z} hx hy hz hxy hyz => by
      constructor <;> intro h
      · by_contra hn; have hgt : f z < f y := lt_of_le_of_ne (not_lt.mp hn) fun e => hyz.ne' (hi hz hy e)
        rcases le_total (f x) (f z) with l | l
        · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hxy.le (hc.mono (Icc_subset_Icc hx.1 hy.2)) ⟨l, hgt.le⟩
          linarith [hw.2, hi (Icc_subset_Icc hx.1 hy.2 hw) hz hwe]
        · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hyz.le (hc.mono (Icc_subset_Icc hy.1 hz.2)) ⟨l, h.le⟩
          linarith [hw.1, hi (Icc_subset_Icc hy.1 hz.2 hw) hx hwe]
      · by_contra hn; have hgt : f y < f x := lt_of_le_of_ne (not_lt.mp hn) fun e => hxy.ne' (hi hy hx e)
        rcases le_total (f x) (f z) with l | l
        · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hyz.le (hc.mono (Icc_subset_Icc hy.1 hz.2)) ⟨hgt.le, l⟩
          linarith [hw.1, hi (Icc_subset_Icc hy.1 hz.2 hw) hx hwe]
        · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hxy.le (hc.mono (Icc_subset_Icc hx.1 hy.2)) ⟨h.le, l⟩
          linarith [hw.2, hi (Icc_subset_Icc hx.1 hy.2 hw) hz hwe]
    have hsm : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc a b) → InjOn g (Icc a b) → g a < g b → MonotoneOn g (Icc a b) := by
      intro g hgc hgi hgab
      have h_tr : ∀ {x y z : ℝ}, x ∈ Icc a b → y ∈ Icc a b → z ∈ Icc a b → x < y → y < z → (g x < g y ↔ g y < g z) := by
        intro x y z hx hy hz hxy hyz
        constructor <;> intro h
        · by_contra hn; have hgt : g z < g y := lt_of_le_of_ne (not_lt.mp hn) fun e => hyz.ne' (hgi hz hy e)
          rcases le_total (g x) (g z) with l | l
          · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hxy.le (hgc.mono (Icc_subset_Icc hx.1 hy.2)) ⟨l, hgt.le⟩
            linarith [hw.2, hgi (Icc_subset_Icc hx.1 hy.2 hw) hz hwe]
          · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hyz.le (hgc.mono (Icc_subset_Icc hy.1 hz.2)) ⟨l, h.le⟩
            linarith [hw.1, hgi (Icc_subset_Icc hy.1 hz.2 hw) hx hwe]
        · by_contra hn; have hgt : g y < g x := lt_of_le_of_ne (not_lt.mp hn) fun e => hxy.ne' (hgi hy hx e)
          rcases le_total (g x) (g z) with l | l
          · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hyz.le (hgc.mono (Icc_subset_Icc hy.1 hz.2)) ⟨hgt.le, l⟩
            linarith [hw.1, hgi (Icc_subset_Icc hy.1 hz.2 hw) hx hwe]
          · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hxy.le (hgc.mono (Icc_subset_Icc hx.1 hy.2)) ⟨h.le, l⟩
            linarith [hw.2, hgi (Icc_subset_Icc hx.1 hy.2 hw) hz hwe]
      intro x hx y hy hxy
      rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
      refine le_of_lt ?_
      have h_pair : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u < v → g u < g v := fun {u v} hu hv huv => by
        by_contra hn; have hgt : g v < g u := lt_of_le_of_ne (not_lt.mp hn) fun e => huv.ne' (hgi hv hu e)
        have hstep1 : g b < g a := by
          rcases hu.1.eq_or_lt with rfl | hau
          · rcases hv.2.eq_or_lt with rfl | hvb; · linarith
            exfalso
            have hv_lt_b : g v < g b := by linarith
            exact not_lt.mpr hgt.le ((h_tr hu hv ⟨hab.le, le_rfl⟩ huv hvb).mpr hv_lt_b)
          · have h1 : g u < g a := by
              by_contra h1'; have ha_lt : g a < g u := lt_of_le_of_ne (not_lt.mp h1') fun e => hau.ne (hgi ⟨le_rfl, hab.le⟩ hu e)
              exact (lt_asymm hgt ((h_tr ⟨le_rfl, hab.le⟩ hu hv hau huv).mp ha_lt))
            rcases hv.2.eq_or_lt with rfl | hvb; · exact lt_trans hgt h1
            have h2 : g b < g v := by
              by_contra h2'; have hv_lt : g v < g b := lt_of_le_of_ne (not_lt.mp h2') fun e => hvb.ne (hgi hv ⟨hab.le, le_rfl⟩ e)
              have h3 := (h_tr hu hv ⟨hab.le, le_rfl⟩ huv hvb).mpr hv_lt; linarith
            exact lt_trans (lt_trans h2 hgt) h1
        linarith
      exact h_pair hx hy hlt
    rcases lt_or_gt_of_ne (hi.ne (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.ne) with hlt | hgt
    · exact Or.inl (hsm f hc hi hlt)
    · refine Or.inr fun x hx y hy hxy => ?_
      have := hsm (fun t => -f t) hc.neg (fun u hu v hv h => hi hu hv (neg_injective h)) (neg_lt_neg hgt) hx hy hxy
      linarith
  · left; intro x hx y hy _; have hxy : x = y := le_antisymm (by linarith [hx.2, hy.1]) (by linarith [hy.2, hx.1]); rw [hxy]

/-- Countable disjoint transition cover of `E ∩ {0 < v 1}` for oriented chart overlaps. -/
private lemma disjoint_transition_cover
    {M : Set (EuclideanSpace ℝ (Fin N))} {c1 c2 : Plane} {r1 r2 : ℝ}
    {φ1 φ2 : Plane → EuclideanSpace ℝ (Fin N)}
    (h1 : IsChart M (ball c1 r1) φ1) (h2 : IsChart M (ball c2 r2) φ2)
    (hor : ∀ u ∈ ball c1 r1 ∩ upperHalf, ∀ v ∈ ball c2 r2 ∩ upperHalf, φ1 u = φ2 v →
      0 < (Matrix.of fun a b : Fin 2 =>
        inner ℝ (fderiv ℝ φ1 u (EuclideanSpace.single a 1))
          (fderiv ℝ φ2 v (EuclideanSpace.single b 1))).det)
    {E : Set Plane} (hE_m : MeasurableSet E) (hE_sub : E ⊆ ball c1 r1 ∩ upperHalf)
    (hE_img : φ1 '' E ⊆ φ2 '' (ball c2 r2 ∩ upperHalf)) :
    ∃ (S : ℕ → Set Plane) (T : ℕ → Plane → Plane),
      (∀ n, MeasurableSet (S n)) ∧
      Pairwise (Function.onFun Disjoint S) ∧
      (∀ n, S n ⊆ E ∩ {v : Plane | 0 < v 1}) ∧
      (⋃ n, S n) = E ∩ {v : Plane | 0 < v 1} ∧
      (∀ n, InjOn (T n) (S n)) ∧
      (∀ n, ∀ v ∈ S n, ContDiffAt ℝ 1 (T n) v ∧
        T n v ∈ ball c2 r2 ∩ {w : Plane | 0 < w 1} ∧
        φ2 (T n v) = φ1 v ∧
        0 < (fderiv ℝ (T n) v).toLinearMap.det ∧
        FillingArea.Surface.areaDensity φ1 v =
          (fderiv ℝ (T n) v).toLinearMap.det * FillingArea.Surface.areaDensity φ2 (T n v) ∧
        (∀ᶠ w in 𝓝 v, w ∈ ball c1 r1 ∩ {z : Plane | 0 < z 1} ∧
          T n w ∈ ball c2 r2 ∩ {z : Plane | 0 < z 1} ∧ φ2 (T n w) = φ1 w)) := by
  let E0 := E ∩ {v : Plane | 0 < v 1}
  have hE0_m : MeasurableSet E0 :=
    hE_m.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet
  -- For every `v ∈ E0`, construct a smooth local transition `Tv` on an open ball `B(v, δ) ⊆ ball c1 r1 ∩ {0 < z 1}`.
  have hloc : ∀ v ∈ E0, ∃ (O : Set Plane) (T : Plane → Plane),
      IsOpen O ∧ v ∈ O ∧ O ⊆ ball c1 r1 ∩ {z : Plane | 0 < z 1} ∧
      InjOn T O ∧
      ∀ w ∈ O, ContDiffAt ℝ 1 T w ∧ T w ∈ ball c2 r2 ∩ {z : Plane | 0 < z 1} ∧
        φ2 (T w) = φ1 w ∧ 0 < (fderiv ℝ T w).toLinearMap.det ∧
        FillingArea.Surface.areaDensity φ1 w =
          (fderiv ℝ T w).toLinearMap.det * FillingArea.Surface.areaDensity φ2 (T w) ∧
        (∀ᶠ z in 𝓝 w, z ∈ ball c1 r1 ∩ {y : Plane | 0 < y 1} ∧
          T z ∈ ball c2 r2 ∩ {y : Plane | 0 < y 1} ∧ φ2 (T z) = φ1 z) := by
    intro v ⟨hvE, hv1⟩
    have hvW : v ∈ ball c1 r1 ∩ upperHalf := hE_sub hvE
    obtain ⟨u, huW, huv⟩ := hE_img ⟨v, hvE, rfl⟩
    have hu1 : 0 < u 1 := lt_of_le_of_ne huW.2 fun h0 =>
      (ne_of_gt hv1) ((FillingArea.AtlasStokes.boundary_iff_of_overlap h1 h2 hvW huW huv.symm).mpr h0.symm)
    obtain ⟨T, hT_sm, hTv, hT_near, hB_pos⟩ :=
      FillingArea.Surface.transition_smooth_and_pos_det h1 h2 hvW huW huv.symm (hor v hvW u huW huv.symm)
    have hnhd_eq : 𝓝[upperHalf] v = 𝓝 v := nhdsWithin_eq_nhds.mpr
      (mem_of_superset ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hv1)
        fun z (hz : 0 < z 1) => hz.le)
    rw [hnhd_eq] at hT_near
    obtain ⟨V, hV_nhd, hV_sm⟩ := hT_sm.contDiffOn (m := 1) (by simp) (by simp)
    obtain ⟨V', hV'_s, hV'_o, hvV'⟩ := _root_.mem_nhds_iff.mp hV_nhd
    have hV_sm' : ContDiffOn ℝ 1 T V' := hV_sm.mono hV'_s
    have hVn' : V' ∈ 𝓝 v := hV'_o.mem_nhds hvV'
    have hdet_eq_fn : ∀ w, (fderiv ℝ T w).toLinearMap.det =
        (fderiv ℝ T w e0) 0 * (fderiv ℝ T w e1) 1 - (fderiv ℝ T w e1) 0 * (fderiv ℝ T w e0) 1 :=
      fun w => FillingArea.BoundaryOrient.det_fderiv_eq T w
    have hopen_all : (V' ∩ (ball c1 r1 ∩ {z : Plane | 0 < z 1})) ∩
        {w : Plane | T w ∈ ball c2 r2 ∩ {z : Plane | 0 < z 1} ∧ φ2 (T w) = φ1 w} ∈ 𝓝 v := by
      have hpos_open : ball c1 r1 ∩ {z : Plane | 0 < z 1} ∈ 𝓝 v :=
        Filter.inter_mem (isOpen_ball.mem_nhds hvW.1)
          ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hv1)
      refine Filter.inter_mem (Filter.inter_mem hVn' hpos_open) ?_
      filter_upwards [hpos_open, hT_near] with w ⟨hwB, hw1⟩ ⟨_, hwT, hweq⟩
      exact ⟨⟨hwT.1, lt_of_le_of_ne hwT.2 fun h0 =>
        (ne_of_gt hw1) ((FillingArea.AtlasStokes.boundary_iff_of_overlap h1 h2 ⟨hwB, show 0 ≤ w 1 from hw1.le⟩ hwT hweq.symm).mpr h0.symm)⟩, hweq⟩
    obtain ⟨O, hOs, hOo, hvO⟩ := _root_.mem_nhds_iff.mp hopen_all
    refine ⟨O, T, hOo, hvO, fun w hw => (hOs hw).1.2, ?_, ?_⟩
    · intro x hx y hy hxy
      exact h1.2.2.2.1 ⟨(hOs hx).1.2.1, show 0 ≤ x 1 from (hOs hx).1.2.2.le⟩ ⟨(hOs hy).1.2.1, show 0 ≤ y 1 from (hOs hy).1.2.2.le⟩
        (by rw [← (hOs hx).2.2, ← (hOs hy).2.2, hxy])
    · intro w hw
      have hsm_w : ContDiffAt ℝ 1 T w := hV_sm'.contDiffAt (Filter.mem_of_superset (hOo.mem_nhds hw) fun z hz => (hOs hz).1.1)
      have hw1 : w ∈ ball c1 r1 ∩ {z : Plane | 0 < z 1} := (hOs hw).1.2
      have hTw : T w ∈ ball c2 r2 ∩ {z : Plane | 0 < z 1} := (hOs hw).2.1
      have hφw : φ2 (T w) = φ1 w := (hOs hw).2.2
      have hev_w : ∀ᶠ z in 𝓝 w, z ∈ ball c1 r1 ∩ {y : Plane | 0 < y 1} ∧
          T z ∈ ball c2 r2 ∩ {y : Plane | 0 < y 1} ∧ φ2 (T z) = φ1 z :=
        Filter.eventually_of_mem (hOo.mem_nhds hw) fun z hz => ⟨(hOs hz).1.2, (hOs hz).2.1, (hOs hz).2.2⟩
      have hchain_w : fderiv ℝ φ1 w = (fderiv ℝ φ2 (T w)).comp (fderiv ℝ T w) := by
        have hd2 := (h2.2.1.contDiffAt (isOpen_ball.mem_nhds hTw.1)).differentiableAt (by simp)
        have hcomp := hd2.hasFDerivAt.comp w (hsm_w.differentiableAt (by simp)).hasFDerivAt
        exact (hcomp.congr_of_eventuallyEq (hev_w.mono fun z hz => hz.2.2.symm)).fderiv
      have hdet_w : 0 < (fderiv ℝ T w).toLinearMap.det := by
        have hor_w := hor w ⟨hw1.1, show 0 ≤ w 1 from hw1.2.le⟩ (T w) ⟨hTw.1, show 0 ≤ (T w) 1 from hTw.2.le⟩ hφw.symm
        let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => fderiv ℝ T w (EuclideanSpace.single j 1) i
        have hmat : (Matrix.of fun i j : Fin 2 =>
            inner ℝ (fderiv ℝ φ1 w (EuclideanSpace.single i 1)) (fderiv ℝ φ2 (T w) (EuclideanSpace.single j 1))) =
            B.transpose * FillingArea.Surface.gramMatrix (φ := φ2) (T w) := by
          ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, B, FillingArea.Surface.gramMatrix]
          have hsum : fderiv ℝ T w (EuclideanSpace.single i 1) =
              ∑ k : Fin 2, (fderiv ℝ T w (EuclideanSpace.single i 1) k) • EuclideanSpace.single k 1 := by
            ext m; fin_cases m <;> simp [Fin.sum_univ_two]
          rw [hchain_w, ContinuousLinearMap.comp_apply, hsum]; simp [map_add, map_smul, inner_add_left, real_inner_smul_left, Fin.sum_univ_two]
        have hdm : (Matrix.of fun i j : Fin 2 =>
            inner ℝ (fderiv ℝ φ1 w (EuclideanSpace.single i 1)) (fderiv ℝ φ2 (T w) (EuclideanSpace.single j 1))).det =
            B.det * (FillingArea.Surface.gramMatrix (φ := φ2) (T w)).det := by
          rw [hmat, Matrix.det_mul, Matrix.det_transpose]
        have hGpos := FillingArea.Surface.gramMatrix_det_pos (h2.2.2.1 (T w) ⟨hTw.1, show 0 ≤ (T w) 1 from hTw.2.le⟩)
        have hBpos : 0 < B.det := by nlinarith [hor_w, hdm]
        have hBeq : B.det = (fderiv ℝ T w).toLinearMap.det := by
          rw [Matrix.det_fin_two, hdet_eq_fn w]; simp [B, e0, e1]
        linarith
      have harea_w : FillingArea.Surface.areaDensity φ1 w =
          (fderiv ℝ T w).toLinearMap.det * FillingArea.Surface.areaDensity φ2 (T w) := by
        let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => fderiv ℝ T w (EuclideanSpace.single j 1) i
        have hG : FillingArea.Surface.gramMatrix (φ := φ1) w =
            B.transpose * FillingArea.Surface.gramMatrix (φ := φ2) (T w) * B := by
          ext i j; simp only [FillingArea.Surface.gramMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, B]
          have hsum : ∀ a : Fin 2, fderiv ℝ φ1 w (EuclideanSpace.single a 1) =
              ∑ k : Fin 2, (fderiv ℝ T w (EuclideanSpace.single a 1) k) • fderiv ℝ φ2 (T w) (EuclideanSpace.single k 1) := fun a => by
            rw [hchain_w, ContinuousLinearMap.comp_apply,
              show fderiv ℝ T w (EuclideanSpace.single a 1) = ∑ k : Fin 2, (fderiv ℝ T w (EuclideanSpace.single a 1) k) • EuclideanSpace.single k 1 by
                ext m; fin_cases m <;> simp [Fin.sum_univ_two]]
            simp [map_add, map_smul]
          rw [hsum i, hsum j, sum_inner]
          simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
          simp [Finset.sum_mul, Finset.mul_sum]; ring_nf
        have hdetG : (FillingArea.Surface.gramMatrix (φ := φ1) w).det =
            B.det ^ 2 * (FillingArea.Surface.gramMatrix (φ := φ2) (T w)).det := by
          rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
        have hBeq : B.det = (fderiv ℝ T w).toLinearMap.det := by
          rw [Matrix.det_fin_two, hdet_eq_fn w]; simp [B, e0, e1]
        unfold FillingArea.Surface.areaDensity
        rw [hdetG, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith : 0 ≤ B.det), hBeq]
      exact ⟨hsm_w, hTw, hφw, hdet_w, harea_w, hev_w⟩
  choose Ov Tv hOvo hvOv hOsub hTinj hTprop using fun v : ↥E0 => hloc v.val v.property
  -- Extract a countable subcover of `⋃ v, Ov v` by Lindelöf property of `Plane`!
  obtain ⟨ι, hι_c, hcov_ι⟩ := TopologicalSpace.isOpen_iUnion_countable Ov hOvo
  have hE0_sub : E0 ⊆ ⋃ i : ↥ι, Ov i.val := fun v hv => by
    have : v ∈ ⋃ w : ↥E0, Ov w := mem_iUnion.mpr ⟨⟨v, hv⟩, hvOv ⟨v, hv⟩⟩
    rw [← hcov_ι] at this
    obtain ⟨w, hw, hvw⟩ := mem_iUnion₂.mp this
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, hvw⟩
  haveI : Encodable ↥ι := @Encodable.ofCountable _ hι_c
  let enc : ℕ → Option ↥ι := Encodable.decode
  let O_nat : ℕ → Set Plane := fun n => match enc n with | some i => Ov i.val | none => ∅
  let T_nat : ℕ → Plane → Plane := fun n => match enc n with | some i => Tv i.val | none => id
  let S : ℕ → Set Plane := fun n => (E0 ∩ O_nat n) \ ⋃ l < n, (E0 ∩ O_nat l)
  refine ⟨S, T_nat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hOm : ∀ k : ℕ, MeasurableSet (O_nat k) := fun k => by
      dsimp only [O_nat]; generalize enc k = o; cases o with | none => simp | some i => exact (hOvo _).measurableSet
    exact (hE0_m.inter (hOm n)).diff (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => hE0_m.inter (hOm l))
  · intro m n hmn; rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hxm hxn => hxn.2 (mem_biUnion hlt hxm.1)
    · exact Set.disjoint_left.mpr fun x hxm hxn => hxm.2 (mem_biUnion hgt hxn.1)
  · intro n x hx; exact hx.1.1
  · ext x; constructor
    · rintro hx; obtain ⟨n, hn⟩ := mem_iUnion.mp hx; exact hn.1.1
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hE0_sub hx)
      have ex : ∃ n : ℕ, x ∈ E0 ∩ O_nat n := ⟨Encodable.encode i, hx, by simp [O_nat, enc, Encodable.encodek]; exact hi⟩
      classical
      let n0 := Nat.find ex
      refine mem_iUnion.mpr ⟨n0, Nat.find_spec ex, fun hm => ?_⟩
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.mp hm
      exact Nat.find_min ex hl hxl
  · intro n; cases h : enc n with
    | none => simp [S, O_nat, h]
    | some i =>
      dsimp only [T_nat]; rw [h]
      exact (hTinj i.val).mono fun x hx => by simpa [S, O_nat, h] using hx.1.2
  · intro n v hv; cases h : enc n with
    | none => simp [S, O_nat, h] at hv
    | some i =>
      have hvO : v ∈ Ov i.val := by simpa [S, O_nat, h] using hv.1.2
      simpa [T_nat, h] using hTprop i.val v hvO

/-- Global Stokes lower bound for `2n` equally spaced boundary points (`n ≥ 2`):
`2π² - 2π²/n ≤ |∑ k, ∫_{W_k ∩ H} χ_k (φ_k u) * ((1/2) ∑ i, jac2 (f k i) (f k (nxt i)) u)|`. -/
private lemma abs_lin_jac_bound {χu Fu A0 A1 B0 B1 C0 C1 K D M : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hM : 0 ≤ M) (hχ0 : 0 ≤ χu) (hχ1 : χu ≤ 1)
    (hF : |Fu| ≤ M) (ha0 : |A0| ≤ K) (ha1 : |A1| ≤ K) (hb0 : |B0| ≤ K) (hb1 : |B1| ≤ K)
    (hc0 : |C0| ≤ D) (hc1 : |C1| ≤ D) :
    |(χu * A0 + Fu * C0) * B1 - (χu * A1 + Fu * C1) * B0| ≤ 2 * K ^ 2 + 2 * D * M * K := by
  have hj : ∀ (x0 x1 y0 y1 M1 M2 : ℝ), 0 ≤ M1 → |x0| ≤ M1 → |x1| ≤ M1 → |y0| ≤ M2 → |y1| ≤ M2 →
      |x0 * y1 - x1 * y0| ≤ 2 * M1 * M2 := fun x0 x1 y0 y1 M1 M2 hM1 hx0 hx1 hy0 hy1 => by
    calc |x0 * y1 - x1 * y0|
        ≤ |x0 * y1| + |x1 * y0| := abs_sub _ _
      _ = |x0| * |y1| + |x1| * |y0| := by rw [abs_mul, abs_mul]
      _ ≤ M1 * M2 + M1 * M2 := add_le_add (mul_le_mul hx0 hy1 (abs_nonneg _) hM1) (mul_le_mul hx1 hy0 (abs_nonneg _) hM1)
      _ = 2 * M1 * M2 := by ring
  rw [show (χu * A0 + Fu * C0) * B1 - (χu * A1 + Fu * C1) * B0 =
      χu * (A0 * B1 - A1 * B0) + Fu * (C0 * B1 - C1 * B0) by ring]
  calc |χu * (A0 * B1 - A1 * B0) + Fu * (C0 * B1 - C1 * B0)|
      ≤ |χu * (A0 * B1 - A1 * B0)| + |Fu * (C0 * B1 - C1 * B0)| := abs_add_le _ _
    _ = |χu| * |A0 * B1 - A1 * B0| + |Fu| * |C0 * B1 - C1 * B0| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * (2 * K * K) + M * (2 * D * K) := add_le_add
        (mul_le_mul (by rwa [abs_of_nonneg hχ0]) (hj A0 A1 B0 B1 K K hK ha0 ha1 hb0 hb1) (abs_nonneg _) zero_le_one)
        (mul_le_mul hF (hj C0 C1 B0 B1 D K hD hc0 hc1 hb0 hb1) (abs_nonneg _) hM)
    _ = 2 * K ^ 2 + 2 * D * M * K := by ring

set_option maxHeartbeats 800000 in
private lemma global_stokes_lower_bound
    {M : Set (EuclideanSpace ℝ (Fin N))} (hcomp : IsCompact M) (hsurf : IsSurfaceWithBoundary M)
    (hM_conn : IsConnected M) (hbd_conn : IsConnected (boundary M))
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hlip : LipschitzOnWith 1 g (Icc 0 (2 * π)))
    (hfull : g '' Icc 0 (2 * π) = boundary M)
    (hseam : g 0 = g (2 * π))
    (hsimple : ∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π), x < y → g x = g y → x = 0 ∧ y = 2 * π)
    (hdist : ∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π),
      intrinsicDist M (g x) (g y) = ENNReal.ofReal (min |y - x| (2 * π - |y - x|)))
    (hlen_eq : μH[1] (boundary M) = ENNReal.ofReal (2 * π))
    {m : ℕ} (center : Fin m → Plane) (radius : Fin m → ℝ) (hpos : ∀ k, 0 < radius k)
    (φ : Fin m → Plane → EuclideanSpace ℝ (Fin N)) (U : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (hUo : ∀ k, IsOpen (U k))
    (hch : ∀ k, IsChart M (ball (center k) (radius k)) (φ k))
    (himg : ∀ k, φ k '' (ball (center k) (radius k) ∩ upperHalf) = M ∩ U k)
    (hor_m : ∀ j k, ∀ u ∈ ball (center j) (radius j) ∩ upperHalf,
      ∀ v ∈ ball (center k) (radius k) ∩ upperHalf, φ j u = φ k v →
      0 < (Matrix.of fun a b : Fin 2 =>
        inner ℝ (fderiv ℝ (φ j) u (EuclideanSpace.single a 1))
          (fderiv ℝ (φ k) v (EuclideanSpace.single b 1))).det)
    (hcov : M ⊆ ⋃ k : Fin m, φ k '' (ball (center k) (radius k / 4) ∩ upperHalf))
    (hcase : ∀ k, 0 < center k 1 ∧ radius k ≤ center k 1 ∨
      (center k 1 = 0 ∧ ∀ s1 s2, s1 ∈ Ioo (center k 0 - radius k) (center k 0 + radius k) →
        s2 ∈ Ioo (center k 0 - radius k) (center k 0 + radius k) → s1 ≤ s2 →
        ∫ t in s1..s2, ‖fderiv ℝ (φ k) (mkP0 t) e0‖ < π / 2))
    (η : Fin m → Plane → ℝ) (χ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ)
    (hη_sm : ∀ k, ContDiff ℝ ∞ (η k))
    (hη_bd : ∀ k u, 0 ≤ η k u ∧ η k u ≤ 1)
    (hη_supp : ∀ k, tsupport (η k) ⊆ closedBall (center k) (radius k / 3))
    (hη_one : ∀ k u, u ∈ closedBall (center k) (radius k / 4) → η k u = 1)
    (hχ_nn : ∀ k p, 0 ≤ χ k p)
    (hχ_sum : ∀ p ∈ M, ∑ k : Fin m, χ k p = 1)
    (hχ_eq : ∀ k u, u ∈ ball (center k) (radius k) ∩ upperHalf →
      χ k (φ k u) = η k u / ∑ l : Fin m,
        @dite ℝ (∃ v ∈ ball (center l) (radius l) ∩ upperHalf, φ l v = φ k u)
          (Classical.propDecidable _) (fun h => η l h.choose) (fun _ => 0))
    (hχ_supp : ∀ k p, p ∉ φ k '' (closedBall (center k) (radius k / 3) ∩ upperHalf) → χ k p = 0)
    {n : ℕ} (hn : 2 ≤ n) :
    let t : Fin (2 * n) → ℝ := fun i => (i.val : ℝ) * (π / n)
    let p : Fin (2 * n) → EuclideanSpace ℝ (Fin N) := fun i => g (t i)
    let f : Fin m → Fin (2 * n) → Plane → ℝ := fun k i u => (intrinsicDist M (φ k u) (p i)).toReal
    let nxt : Fin (2 * n) → Fin (2 * n) := fun i => ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
    2 * π ^ 2 - 2 * π ^ 2 / n ≤
      |∑ k : Fin m, ∫ u in ball (center k) (radius k) ∩ upperHalf,
        χ k (φ k u) * ((1 / 2 : ℝ) * ∑ i : Fin (2 * n), jac2 (f k i) (f k (nxt i)) u)| := by
  intro t p f nxt
  have h2n_pos : 0 < 2 * n := by omega
  have ht_mem : ∀ i : Fin (2 * n), t i ∈ Ico 0 (2 * π) := fun i => by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlt : (i.val : ℝ) < 2 * n := by exact_mod_cast i.isLt
    exact ⟨by dsimp [t]; positivity, by
      dsimp [t]; rw [show (2 : ℝ) * π = (2 * n : ℝ) * (π / n) by field_simp [hn_pos.ne']]; nlinarith [div_pos Real.pi_pos hn_pos]⟩
  have hp_bd : ∀ i : Fin (2 * n), p i ∈ boundary M := fun i => hfull ▸ ⟨t i, Ico_subset_Icc_self (ht_mem i), rfl⟩
  have hp_M : ∀ i : Fin (2 * n), p i ∈ M := fun i => by
    obtain ⟨V, ψ, hψ, v, hvW, hv0, hve⟩ := hp_bd i
    obtain ⟨U', -, hU'⟩ := hψ.2.2.2.2.2
    rw [← hve]; exact (show ψ v ∈ M ∩ U' by rw [← hU']; exact ⟨v, ⟨hvW, le_of_eq hv0.symm⟩, rfl⟩).1
  have hfin_k : ∀ k u, u ∈ ball (center k) (radius k) ∩ upperHalf → ∀ q ∈ M, intrinsicDist M (φ k u) q ≠ ⊤ :=
    fun k u hu q hq => by
      obtain ⟨Uk, -, hUk⟩ := (hch k).2.2.2.2.2
      exact FillingArea.MinimizerGeom.intrinsicDist_ne_top_of_connected hsurf hM_conn
        (show φ k u ∈ M ∩ Uk by rw [← hUk]; exact ⟨u, hu, rfl⟩).1 hq
  -- Match every boundary chart to `circlePer g` and prove global sign constancy `ε₀ ∈ {1, -1}`!
  have hB_ge : ENNReal.ofReal (2 * π) ≤ μH[1] (g '' Icc 0 (2 * π)) := by rw [hfull, hlen_eq]
  have harc_le : ∀ {u v : ℝ}, 0 ≤ u → v ≤ 2 * π → μH[1] (g '' Icc u v) ≤ ENNReal.ofReal (v - u) := fun {u v} hu hv => by
    by_cases huv : u ≤ v
    · refine ((hlip.mono (Icc_subset_Icc hu hv)).hausdorffMeasure_image_le (d := 1) zero_le_one).trans ?_
      rw [ENNReal.coe_one, ENNReal.rpow_one, one_mul, hausdorffMeasure_real, Real.volume_Icc]
    · have : Icc u v = ∅ := Icc_eq_empty huv
      rw [this, image_empty, measure_empty]; simp
  have hlower_arc : ∀ {C : Set (EuclideanSpace ℝ (Fin N))}, C ⊆ g '' Icc 0 (2 * π) → IsPreconnected C →
      ∀ {x y : ℝ}, x ∈ Icc 0 (2 * π) → y ∈ Icc 0 (2 * π) → x ≤ y → g x ∈ C → g y ∈ C →
      ENNReal.ofReal (min (y - x) (2 * π - (y - x))) ≤ μH[1] C := fun {C} hCs hCc {x y} hx hy hxy hgx hgy => by
    by_contra hlt; push Not at hlt
    have hnot1 : ∃ u ∈ Ioo x y, g u ∉ C := by
      by_contra hall; push Not at hall
      have hsub : g '' Icc x y ⊆ C := by
        rintro _ ⟨u, hu, rfl⟩
        rcases hu.1.eq_or_lt with rfl | h1; · exact hgx
        rcases hu.2.eq_or_lt with rfl | h2; · exact hgy
        exact hall u ⟨h1, h2⟩
      have hge := (measure_mono hsub).trans_lt hlt
      -- `g '' [x, y]` has `μH[1] ≥ y - x` by `hB_ge` minus the complementary arcs!
      have hcov_g : g '' Icc 0 (2 * π) ⊆ g '' Icc 0 x ∪ (g '' Icc x y ∪ g '' Icc y (2 * π)) := by
        rintro _ ⟨s, hs, rfl⟩
        by_cases h1 : s ≤ x; · exact Or.inl ⟨s, ⟨hs.1, h1⟩, rfl⟩
        by_cases h2 : s ≤ y; · exact Or.inr (Or.inl ⟨s, ⟨le_of_not_ge h1, h2⟩, rfl⟩)
        exact Or.inr (Or.inr ⟨s, ⟨le_of_not_ge h2, hs.2⟩, rfl⟩)
      have hsum_le : μH[1] (g '' Icc 0 (2 * π)) ≤ μH[1] (g '' Icc 0 x) + μH[1] (g '' Icc x y) + μH[1] (g '' Icc y (2 * π)) := by
        calc μH[1] (g '' Icc 0 (2 * π))
            ≤ μH[1] (g '' Icc 0 x ∪ (g '' Icc x y ∪ g '' Icc y (2 * π))) := measure_mono hcov_g
          _ ≤ μH[1] (g '' Icc 0 x) + μH[1] (g '' Icc x y ∪ g '' Icc y (2 * π)) := measure_union_le _ _
          _ ≤ μH[1] (g '' Icc 0 x) + (μH[1] (g '' Icc x y) + μH[1] (g '' Icc y (2 * π))) := add_le_add_right (measure_union_le _ _) _
          _ = μH[1] (g '' Icc 0 x) + μH[1] (g '' Icc x y) + μH[1] (g '' Icc y (2 * π)) := (add_assoc _ _ _).symm
      have h1 := harc_le le_rfl hx.2; rw [sub_zero] at h1
      have h2 := harc_le hy.1 le_rfl
      have hadd := hB_ge.trans (hsum_le.trans (add_le_add (add_le_add h1 le_rfl) h2))
      have hfin : μH[1] (g '' Icc x y) ≠ ⊤ := ((harc_le hx.1 hy.2).trans_lt ENNReal.ofReal_lt_top).ne
      have hmin_le : ENNReal.ofReal (y - x) ≤ μH[1] (g '' Icc x y) := by
        have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩, ENNReal.ofReal_ne_top⟩) hadd
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩) ENNReal.ofReal_ne_top,
          ENNReal.toReal_add ENNReal.ofReal_ne_top hfin, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal hx.1, ENNReal.toReal_ofReal (by linarith [hy.2])] at htr
        rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal (by linarith)
      exact not_lt_of_ge ((min_le_left _ _ |> ENNReal.ofReal_le_ofReal).trans hmin_le) hge
    have hnot2 : ∃ v ∈ Ioo y (x + 2 * π), FillingArea.BoundaryGlue.circlePer g v ∉ C := by
      by_contra hall; push Not at hall
      have hsub : g '' Icc 0 x ∪ g '' Icc y (2 * π) ⊆ C := by
        rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · rcases hu.2.eq_or_lt with rfl | hlt_x; · exact hgx
          rcases hu.1.eq_or_lt with rfl | hu_pos
          · rcases hy.2.eq_or_lt with rfl | hy_lt
            · rw [hseam]; exact hgy
            · have := hall (2 * π) ⟨hy_lt, by linarith [hlt_x]⟩
              rwa [FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam (by positivity) le_rfl, ← hseam] at this
          · have := hall (u + 2 * π) ⟨by linarith [hu_pos, hy.2], by linarith [hlt_x]⟩
            rwa [FillingArea.BoundaryGlue.circlePer_periodic g u,
              FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hu.1 (hu.2.trans hx.2)] at this
        · rcases hu.1.eq_or_lt with rfl | hgt_y; · exact hgy
          rcases hu.2.eq_or_lt with rfl | hlt_2p
          · rw [← hseam]; rcases hx.1.eq_or_lt with rfl | hx_pos; · exact hgx
            have := hall (2 * π) ⟨by linarith [hgt_y], by linarith [hx_pos]⟩
            rwa [FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam (by positivity) le_rfl, ← hseam] at this
          have := hall u ⟨hgt_y, by linarith [hx.1, hlt_2p]⟩
          rwa [FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam (hy.1.trans hu.1) hu.2] at this
      have hge := (measure_mono hsub).trans_lt hlt
      have hcov_g : g '' Icc 0 (2 * π) ⊆ g '' Icc x y ∪ (g '' Icc 0 x ∪ g '' Icc y (2 * π)) := by
        rintro _ ⟨s, hs, rfl⟩
        by_cases h1 : s ≤ x; · exact Or.inr (Or.inl ⟨s, ⟨hs.1, h1⟩, rfl⟩)
        by_cases h2 : s ≤ y; · exact Or.inl ⟨s, ⟨le_of_not_ge h1, h2⟩, rfl⟩
        exact Or.inr (Or.inr ⟨s, ⟨le_of_not_ge h2, hs.2⟩, rfl⟩)
      have hsum_le : μH[1] (g '' Icc 0 (2 * π)) ≤ μH[1] (g '' Icc x y) + μH[1] (g '' Icc 0 x ∪ g '' Icc y (2 * π)) :=
        (measure_mono hcov_g).trans (measure_union_le _ _)
      have h1 := harc_le hx.1 hy.2
      have hfin : μH[1] (g '' Icc 0 x ∪ g '' Icc y (2 * π)) ≠ ⊤ :=
        ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
          ⟨(harc_le le_rfl hx.2).trans_lt ENNReal.ofReal_lt_top, (harc_le hy.1 le_rfl).trans_lt ENNReal.ofReal_lt_top⟩)).ne
      have hadd := hB_ge.trans (hsum_le.trans (add_le_add h1 le_rfl))
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩) hadd
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by linarith)] at htr
      have hmin_le : ENNReal.ofReal (2 * π - (y - x)) ≤ μH[1] (g '' Icc 0 x ∪ g '' Icc y (2 * π)) := by
        rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal (by linarith)
      exact not_lt_of_ge ((min_le_right _ _ |> ENNReal.ofReal_le_ofReal).trans hmin_le) hge
    obtain ⟨u, hu, hgu⟩ := hnot1
    obtain ⟨v, hv, hgv⟩ := hnot2
    have hK1_cl : IsClosed (FillingArea.BoundaryGlue.circlePer g '' Icc v (u + 2 * π)) :=
      (isCompact_Icc.image_of_continuousOn (FillingArea.BoundaryGlue.circlePer_continuous hlip hseam).continuousOn).isClosed
    have hK2_cl : IsClosed (FillingArea.BoundaryGlue.circlePer g '' Icc u v) :=
      (isCompact_Icc.image_of_continuousOn (FillingArea.BoundaryGlue.circlePer_continuous hlip hseam).continuousOn).isClosed
    have hsub_u : C ⊆ (FillingArea.BoundaryGlue.circlePer g '' Icc v (u + 2 * π))ᶜ ∪ (FillingArea.BoundaryGlue.circlePer g '' Icc u v)ᶜ := by
      intro q hqC; by_contra hboth
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hboth
      obtain ⟨s1, hs1, hs1e⟩ := hboth.2
      obtain ⟨s2, hs2, hs2e⟩ := hboth.1
      obtain ⟨k, hk⟩ := FillingArea.BoundaryGlue.circlePer_eq_imp_int_mul hsimple (hs1e.trans hs2e.symm)
      have hs1_ne_u : s1 ≠ u := fun h => hgu (by rw [← FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam (by linarith [hu.1, hx.1]) (by linarith [hu.2, hy.2]), ← h, hs1e]; exact hqC)
      have hs1_ne_v : s1 ≠ v := fun h => hgv (by rw [← h, hs1e]; exact hqC)
      have : (k : ℝ) * (2 * π) = s1 - s2 := hk.symm
      have hlo : -2 * π < s1 - s2 := by linarith [hs1.1, hs2.2, lt_of_le_of_ne hs1.1 hs1_ne_u.symm]
      have hhi : s1 - s2 < 0 := by linarith [hs1.2, hs2.1, lt_of_le_of_ne hs1.2 hs1_ne_v]
      have hk_neg : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      have : k < 0 := by exact_mod_cast hk_neg
      have : -1 < k := by exact_mod_cast hk_gt
      omega
    have hny : g y ∈ (FillingArea.BoundaryGlue.circlePer g '' Icc v (u + 2 * π))ᶜ := fun ⟨s, hs, hse⟩ => by
      have hcy : FillingArea.BoundaryGlue.circlePer g y = g y := FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hy.1 hy.2
      obtain ⟨k, hk⟩ := FillingArea.BoundaryGlue.circlePer_eq_imp_int_mul hsimple (hse.trans hcy.symm)
      have hlo : 0 < s - y := by linarith [hs.1, hv.1]
      have hhi : s - y < 2 * π := by linarith [hs.2, hu.2]
      have : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by nlinarith [Real.pi_pos, hk])
      have : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos, hk])
      omega
    have hnx : g x ∈ (FillingArea.BoundaryGlue.circlePer g '' Icc u v)ᶜ := fun ⟨s, hs, hse⟩ => by
      have hcx : FillingArea.BoundaryGlue.circlePer g x = g x := FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hx.1 hx.2
      obtain ⟨k, hk⟩ := FillingArea.BoundaryGlue.circlePer_eq_imp_int_mul hsimple (hse.trans hcx.symm)
      have hlo : 0 < s - x := by linarith [hs.1, hu.1]
      have hhi : s - x < 2 * π := by linarith [hs.2, hv.2]
      have : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by nlinarith [Real.pi_pos, hk])
      have : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos, hk])
      omega
    obtain ⟨q, hqC, hq1, hq2⟩ := hCc _ _ hK1_cl.isOpen_compl hK2_cl.isOpen_compl hsub_u ⟨g y, hgy, hny⟩ ⟨g x, hgx, hnx⟩
    obtain ⟨s, hs, hse⟩ := hCs hqC
    have ht_ex : ∃ t ∈ Icc u (u + 2 * π), FillingArea.BoundaryGlue.circlePer g t = q := by
      by_cases h1 : s < u
      · exact ⟨s + 2 * π, ⟨by linarith [hs.1, hu.2, hy.2], by linarith⟩,
          by rw [FillingArea.BoundaryGlue.circlePer_periodic g s, FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hs.1 hs.2, hse]⟩
      · exact ⟨s, ⟨not_lt.mp h1, by linarith [hs.2, hu.1, hx.1]⟩,
          (FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hs.1 hs.2).trans hse⟩
    obtain ⟨t, ht, hte⟩ := ht_ex
    by_cases h2 : t ≤ v
    · exact hq2 ⟨t, ⟨ht.1, h2⟩, hte⟩
    · exact hq1 ⟨t, ⟨le_of_not_ge h2, ht.2⟩, hte⟩
  have hmatch_ex : ∀ k : Fin m, center k 1 = 0 →
      ∃ (α ε : ℝ), (ε = 1 ∨ ε = -1) ∧
        ∀ s ∈ Ioo (center k 0 - radius k) (center k 0 + radius k),
          φ k (mkP0 s) = FillingArea.BoundaryGlue.circlePer g
            (α + ε * ∫ u in (center k 0)..s, ‖fderiv ℝ (φ k) (mkP0 u) e0‖) := fun k hck =>
    FillingArea.BoundaryGlue.boundary_chart_matches_circle (hpos k) hck (hch k)
      ((hcase k).resolve_left (fun ⟨h1, _⟩ => by linarith)).2 hlip hfull hseam hsimple
      hB_ge harc_le hlower_arc FillingArea.BoundaryCompat.hausdorff_image_eq_arcLength
      FillingArea.GlobalStokesLimit.global_isometry_1d_affine mono_or_anti_Icc
  classical
  let α : Fin m → ℝ := fun k => if h : center k 1 = 0 then (hmatch_ex k h).choose else 0
  let ε : Fin m → ℝ := fun k => if h : center k 1 = 0 then (hmatch_ex k h).choose_spec.choose else 1
  have hε_pm : ∀ k, center k 1 = 0 → ε k = 1 ∨ ε k = -1 := fun k h => by
    simp only [ε, dif_pos h]; exact (hmatch_ex k h).choose_spec.choose_spec.1
  have hmatch : ∀ k, center k 1 = 0 → ∀ s ∈ Ioo (center k 0 - radius k) (center k 0 + radius k),
      φ k (mkP0 s) = FillingArea.BoundaryGlue.circlePer g
        (α k + ε k * ∫ u in (center k 0)..s, ‖fderiv ℝ (φ k) (mkP0 u) e0‖) := fun k h => by
    simp only [α, ε, dif_pos h]; exact (hmatch_ex k h).choose_spec.choose_spec.2
  obtain ⟨ε₀, hε₀_pm, hε_eq⟩ := FillingArea.BoundaryGlue.boundary_sign_constant hbd_conn center radius φ U
    hpos hUo hch himg hor_m hcov (fun k => (hcase k).imp id And.left)
    (fun {_ _ _ _} h1 h2 {_ _} hu hv he => FillingArea.AtlasStokes.boundary_iff_of_overlap h1 h2 hu hv he)
    (fun hd hdet hz hnn => FillingArea.BoundaryOrient.boundary_deriv_pos hd hdet hz hnn)
    (fun {W V φ1 φ2 u v} h1 h2 hu hv he => by
      obtain ⟨gl, hgl_sm, hgl_inv⟩ := FillingArea.Surface.localLeftSmooth
        (h2.2.1.contDiffAt (h2.1.mem_nhds hv.1)) (h2.2.2.1 v hv)
      let T := gl ∘ φ1
      have hT_sm : ContDiffAt ℝ ∞ T u := (he ▸ hgl_sm).comp u (h1.2.1.contDiffAt (h1.1.mem_nhds hu.1))
      have hTu : T u = v := by change gl (φ1 u) = v; rw [he]; exact hgl_inv.self_of_nhds
      have hnear : ∀ᶠ w in 𝓝[upperHalf] u, w ∈ W ∧ T w ∈ V ∩ upperHalf ∧ φ2 (T w) = φ1 w := by
        obtain ⟨U1, -, hU1⟩ := h1.2.2.2.2.2
        have ht : Tendsto φ1 (𝓝[upperHalf] u) (𝓝[M] φ2 v) := tendsto_nhdsWithin_iff.mpr
          ⟨by rw [← he]; exact (h1.2.1.contDiffAt (h1.1.mem_nhds hu.1)).continuousAt.continuousWithinAt,
           Filter.eventually_of_mem (Filter.inter_mem (nhdsWithin_le_nhds (h1.1.mem_nhds hu.1)) self_mem_nhdsWithin)
             fun w hw => (show φ1 w ∈ M ∩ U1 by rw [← hU1]; exact ⟨w, hw, rfl⟩).1⟩
        filter_upwards [nhdsWithin_le_nhds (h1.1.mem_nhds hu.1),
          ht (FillingArea.Surface.chartNear h2 hv (Filter.inter_mem (h2.1.mem_nhds hv.1) hgl_inv))] with w hwW hw
        obtain ⟨z, ⟨⟨_, hzH⟩, hzV, hgz⟩, hzw⟩ := hw
        have hTw : T w = z := by change gl (φ1 w) = z; rw [← hzw]; exact hgz
        exact ⟨hwW, hTw ▸ ⟨hzV, hzH⟩, by rw [hTw, hzw]⟩
      have hchain : fderiv ℝ φ1 u = (fderiv ℝ φ2 v).comp (fderiv ℝ T u) := by
        have hcomp : HasFDerivAt (φ2 ∘ T) ((fderiv ℝ φ2 v).comp (fderiv ℝ T u)) u := by
          have := ((hTu ▸ (h2.2.1.contDiffAt (h2.1.mem_nhds hv.1)).differentiableAt (by simp))).hasFDerivAt.comp u
            (hT_sm.differentiableAt (by simp)).hasFDerivAt
          rwa [hTu] at this
        have hwd := ((h1.2.1.contDiffAt (h1.1.mem_nhds hu.1)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
          (s := upperHalf) |>.congr_of_eventuallyEq (hnear.mono fun w hw => hw.2.2) (by simp [hTu, he])
        exact ((FillingArea.GlobalStokesLimit.LocalGreen.uniqueDiffWithinAt_upperHalf hu.2).eq
          hcomp.hasFDerivWithinAt hwd).symm
      exact ⟨T, hT_sm, hTu, hnear, hchain⟩)
    (fun {T φ1 φ2 u v} hi hchain hor_uv => by
      let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => fderiv ℝ T u (EuclideanSpace.single j 1) i
      have hmat : (Matrix.of fun i j : Fin 2 =>
          inner ℝ (fderiv ℝ φ1 u (EuclideanSpace.single i 1)) (fderiv ℝ φ2 v (EuclideanSpace.single j 1))) =
          B.transpose * FillingArea.Surface.gramMatrix (φ := φ2) v := by
        ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, B, FillingArea.Surface.gramMatrix]
        rw [hchain, ContinuousLinearMap.comp_apply,
          show fderiv ℝ T u (EuclideanSpace.single i 1) = ∑ l : Fin 2, (fderiv ℝ T u (EuclideanSpace.single i 1) l) • EuclideanSpace.single l 1 by
            ext m; fin_cases m <;> simp [Fin.sum_univ_two]]
        simp [map_add, map_smul, inner_add_left, real_inner_smul_left, Fin.sum_univ_two]
      have hdet_eq : (Matrix.of fun i j : Fin 2 =>
          inner ℝ (fderiv ℝ φ1 u (EuclideanSpace.single i 1)) (fderiv ℝ φ2 v (EuclideanSpace.single j 1))).det =
          B.det * (FillingArea.Surface.gramMatrix (φ := φ2) v).det := by
        rw [hmat, Matrix.det_mul, Matrix.det_transpose]
      have hGpos := FillingArea.Surface.gramMatrix_det_pos hi
      have hBpos : 0 < B.det := by nlinarith [hor_uv, hdet_eq]
      have hBeq : B.det = (fderiv ℝ T u).toLinearMap.det := by
        rw [Matrix.det_fin_two, FillingArea.BoundaryOrient.det_fderiv_eq T u]; simp [B]
      linarith)
    hsimple α ε hε_pm hmatch
  -- Build one-sided mollifier kernel and Lipschitz extensions `F k i` of `f k i`!
  obtain ⟨ρ, hρ_sm, hρ_cs, hρ_nn, hρ_supp, _, hρ_int⟩ := FillingArea.Mollify.exists_mollifier_kernel
  have hK_ex : ∀ k : Fin m, ∃ K : NNReal, ∀ q ∈ M,
      LipschitzOnWith K (fun u => (intrinsicDist M (φ k u) q).toReal)
        (closedBall (center k) (radius k / 2) ∩ upperHalf) := fun k =>
    FillingArea.GlobalStokes.lipschitzOn_dist_chart (hch k) (hpos k)
      (closedBall_subset_ball (by linarith [hpos k]))
      FillingArea.MinimizerGeom.intrinsicDist_triangle FillingArea.MinimizerGeom.intrinsicDist_comm
      (fun {_ _} hseg {_} hC hbd => FillingArea.MinimizerGeom.intrinsicDist_chart_segment_le (hch k) hseg hC hbd)
      (fun u hu {q} hq => hfin_k k u ⟨closedBall_subset_ball (by linarith [hpos k]) hu.1, hu.2⟩ q hq)
  choose K hK using hK_ex
  have hF_ex : ∀ k i, ∃ G : Plane → ℝ, LipschitzWith (K k) G ∧
      ∀ u ∈ closedBall (center k) (radius k / 2) ∩ upperHalf, G u = f k i u :=
    fun k i => FillingArea.GlobalStokesLimit.exists_lipschitz_ext (hK k (p i) (hp_M i))
  choose F hF_lip hF_eq using hF_ex
  let nxt_idx : Fin (2 * n) → Fin (2 * n) := nxt
  -- Step 1: For EVERY `(k, i)`, apply Green's theorem to `χPull k k * mollify ρ (F k i) δ` and `mollify ρ (F k (nxt i)) δ`,
  -- and take `δ → 0⁺`!
  have hchi_loc_self : ∀ k u, u ∈ upperHalf → ∃ (V : Set Plane) (f' : Plane → ℝ),
      IsOpen V ∧ u ∈ V ∧ ContDiffOn ℝ 1 f' V ∧ ∀ w ∈ V ∩ upperHalf, χPull center radius φ χ k k w = f' w := by
    intro k u hu
    by_cases hB : u ∈ ball (center k) (radius k)
    · obtain ⟨V, f', hVo, huV, hf', heq⟩ :=
        smooth_chi_comp center radius hpos φ U hch himg hcov η χ hη_sm hη_bd hη_supp hη_one hχ_eq hχ_supp k k ⟨hB, hu⟩
      refine ⟨V ∩ ball (center k) (radius k), f', hVo.inter isOpen_ball, ⟨huV, hB⟩, hf'.mono inter_subset_left,
        fun w ⟨⟨hwV, hwB⟩, hwH⟩ => by simp [χPull, hwB, hwH, heq w ⟨hwV, hwH⟩]⟩
    · refine ⟨(closedBall (center k) (radius k / 3))ᶜ, fun _ => 0, isClosed_closedBall.isOpen_compl,
        fun hm => hB (closedBall_subset_ball (by linarith [hpos k]) hm), contDiffOn_const, fun w ⟨hwc, hwH⟩ => ?_⟩
      dsimp only [χPull]; split_ifs with hwB
      · exact hχ_supp k (φ k w) fun ⟨v, hv, hve⟩ => hwc ((hch k).2.2.2.1
          ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩ hwB hve ▸ hv.1)
      · rfl
  -- On `ball (center k) (radius k) ∩ upperHalf`, `χPull k k` is `0` outside `closedBall (center k) (radius k / 3)`!
  have hχPull_zero : ∀ k u, u ∈ upperHalf → u ∉ closedBall (center k) (radius k / 3) → χPull center radius φ χ k k u = 0 := by
    intro k u hu hnot; dsimp only [χPull]; split_ifs with hwB
    · exact hχ_supp k (φ k u) fun ⟨v, hv, hve⟩ => hnot ((hch k).2.2.2.1
        ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩ hwB hve ▸ hv.1)
    · rfl
  have hχPull_c1 : ∀ k, FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH 1 (χPull center radius φ χ k k) :=
    fun k u hu => let ⟨V, f', hVo, huV, hf', heq⟩ := hchi_loc_self k u hu; ⟨V, f', hVo, huV, hf'.of_le (by simp), heq⟩
  have hχPull_bd : ∀ k u, 0 ≤ χPull center radius φ χ k k u ∧ χPull center radius φ χ k k u ≤ 1 := fun k u => by
    dsimp only [χPull]; split_ifs with hu
    · refine ⟨hχ_nn k _, ?_⟩
      obtain ⟨Uk, -, hUk⟩ := (hch k).2.2.2.2.2
      have hm : φ k u ∈ M := (show φ k u ∈ M ∩ Uk by rw [← hUk]; exact ⟨u, hu, rfl⟩).1
      rw [← hχ_sum (φ k u) hm]
      exact Finset.single_le_sum (fun l _ => hχ_nn l _) (Finset.mem_univ k)
    · exact ⟨le_rfl, zero_le_one⟩
  have hlocal_limit : ∀ k : Fin m, ∀ i : Fin (2 * n),
      (∫ u in ball (center k) (radius k) ∩ upperHalf, χ k (φ k u) * jac2 (f k i) (f k (nxt i)) u) +
      (∫ u in ball (center k) (radius k) ∩ upperHalf, f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u) =
      if center k 1 = 0 then
        ε₀ * ∫ s in (0 : ℝ)..(2 * π),
          χ k (FillingArea.BoundaryGlue.circlePer g s) *
          FillingArea.BdryEval.circleDist (s - t i) *
          FillingArea.BdryEval.circleDistDeriv (s - ((i.val + 1 : ℕ) : ℝ) * (π / n))
      else 0 := by
    intro k i
    let Kk_set : Set Plane := closedBall (center k) (radius k / 3) ∩ upperHalf
    have hKk_comp : IsCompact Kk_set :=
      (isCompact_closedBall (center k) (radius k / 3)).inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    have hKk_sub : Kk_set ⊆ ball (center k) (radius k / 2) ∩ upperHalf :=
      fun u hu => ⟨closedBall_subset_ball (by linarith [hpos k]) hu.1, hu.2⟩
    have hKk_subW : Kk_set ⊆ ball (center k) (radius k) ∩ upperHalf :=
      fun u hu => ⟨closedBall_subset_ball (by linarith [hpos k]) hu.1, hu.2⟩
    have hR : 0 < ‖center k‖ + radius k + 1 := by linarith [norm_nonneg (center k), hpos k]
    have hgreen : ∀ δ : ℝ, 0 < δ →
        ∫ u in upperHalf, FillingArea.GlobalStokesLimit.LocalGreen.jac2H
          (fun u => χPull center radius φ χ k k u * FillingArea.Mollify.mollify ρ (F k i) δ u)
          (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ) u =
        ∫ x : ℝ, χPull center radius φ χ k k (FillingArea.GlobalStokesLimit.LocalGreen.mkP x 0) *
          FillingArea.Mollify.mollify ρ (F k i) δ (FillingArea.GlobalStokesLimit.LocalGreen.mkP x 0) *
          FillingArea.GlobalStokesLimit.LocalGreen.pderivH 0 (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ)
            (FillingArea.GlobalStokesLimit.LocalGreen.mkP x 0) := fun δ hδ => by
      have hm1 := FillingArea.Mollify.contDiff_two_mollify hρ_sm hρ_cs (hF_lip k i).continuous hδ
      have hm2 := FillingArea.Mollify.contDiff_two_mollify hρ_sm hρ_cs (hF_lip k (nxt i)).continuous hδ
      refine FillingArea.GlobalStokesLimit.LocalGreen.green_jac2H_eq_boundary hR ?_ ?_ ?_
      · intro u hu
        obtain ⟨V, f', hVo, huV, hf', heq⟩ := hchi_loc_self k u hu
        exact ⟨V, fun w => f' w * FillingArea.Mollify.mollify ρ (F k i) δ w, hVo, huV,
          (hf'.of_le (by simp)).mul ((hm1.of_le (by norm_num)).contDiffOn),
          fun w hw => by dsimp only; rw [heq w hw]⟩
      · intro u _; exact ⟨univ, _, isOpen_univ, mem_univ u, hm2.contDiffOn, fun _ _ => rfl⟩
      · intro u hu hn
        have hnot : u ∉ closedBall (center k) (radius k / 3) := fun hm => by
          have : ‖u‖ ≤ ‖center k‖ + radius k / 3 := by
            calc ‖u‖ = ‖(u - center k) + center k‖ := by congr 1; abel
              _ ≤ ‖u - center k‖ + ‖center k‖ := norm_add_le _ _
              _ ≤ radius k / 3 + ‖center k‖ := add_le_add (by simpa [mem_closedBall, dist_eq_norm] using hm) le_rfl
              _ = _ := by ring
          linarith [hpos k]
        simp [hχPull_zero k u hu hnot]
    -- Compute the LHS limit as `δ → 0⁺` via Dominated Convergence!
    have hD_bd : ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ Kk_set,
        |FillingArea.GlobalStokesLimit.LocalGreen.pderivH 0 (χPull center radius φ χ k k) u| ≤ D ∧
        |FillingArea.GlobalStokesLimit.LocalGreen.pderivH 1 (χPull center radius φ χ k k) u| ≤ D := by
      have hc0 := ((hχPull_c1 k).continuousOn_pderivH le_rfl 0).mono (show Kk_set ⊆ upperHalf from fun _ h => h.2)
      have hc1 := ((hχPull_c1 k).continuousOn_pderivH le_rfl 1).mono (show Kk_set ⊆ upperHalf from fun _ h => h.2)
      obtain ⟨D0, hD0⟩ := hKk_comp.exists_bound_of_continuousOn hc0
      obtain ⟨D1, hD1⟩ := hKk_comp.exists_bound_of_continuousOn hc1
      exact ⟨max (max D0 D1) 0, le_max_right _ _, fun u hu =>
        ⟨(show |FillingArea.GlobalStokesLimit.LocalGreen.pderivH 0 (χPull center radius φ χ k k) u| ≤ D0 by
            simpa [Real.norm_eq_abs] using hD0 u hu).trans ((le_max_left _ _).trans (le_max_left _ _)),
         (show |FillingArea.GlobalStokesLimit.LocalGreen.pderivH 1 (χPull center radius φ χ k k) u| ≤ D1 by
            simpa [Real.norm_eq_abs] using hD1 u hu).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
    obtain ⟨D, hD_nn, hD⟩ := hD_bd
    obtain ⟨MF, hMF⟩ := hKk_comp.exists_bound_of_continuousOn ((hF_lip k i).continuous.continuousOn)
    set MF' := max MF 0
    have h_lhs_tend : Tendsto (fun δ : ℝ =>
        ∫ u in upperHalf, FillingArea.GlobalStokesLimit.LocalGreen.jac2H
          (fun u => χPull center radius φ χ k k u * FillingArea.Mollify.mollify ρ (F k i) δ u)
          (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ) u) (𝓝[>] 0)
        (𝓝 ((∫ u in ball (center k) (radius k) ∩ upperHalf, χ k (φ k u) * jac2 (f k i) (f k (nxt i)) u) +
            (∫ u in ball (center k) (radius k) ∩ upperHalf, f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u))) := by
      let limF : Plane → ℝ := fun u =>
        χPull center radius φ χ k k u * jac2 (F k i) (F k (nxt i)) u +
        F k i u * jac2 (χPull center radius φ χ k k) (F k (nxt i)) u
      have hlim_eq : ∫ u in upperHalf, limF u =
          (∫ u in ball (center k) (radius k) ∩ upperHalf, χ k (φ k u) * jac2 (f k i) (f k (nxt i)) u) +
          (∫ u in ball (center k) (radius k) ∩ upperHalf, f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u) := by
        have hH_ae : ∀ᵐ u ∂(volume.restrict upperHalf), 0 < u 1 := by
          rw [ae_restrict_iff' measurableSet_upperHalf']
          filter_upwards [compl_mem_ae_iff.mpr plane_line_null] with u hu hmem
          exact lt_of_le_of_ne hmem (Ne.symm hu)
        have hK_cut : ∀ (h : Plane → ℝ),
            (∀ u, 0 < u 1 → u ∉ closedBall (center k) (radius k / 3) → h u = 0) →
            ∫ u in upperHalf, h u = ∫ u in ball (center k) (radius k) ∩ upperHalf, h u := fun h hz => by
          rw [← integral_indicator measurableSet_upperHalf',
            ← integral_indicator (isOpen_ball.measurableSet.inter measurableSet_upperHalf')]
          refine integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr plane_line_null] with u hu
          by_cases hH : u ∈ upperHalf
          · by_cases hB : u ∈ ball (center k) (radius k)
            · simp [Set.indicator_of_mem hH, Set.indicator_of_mem (show u ∈ ball (center k) (radius k) ∩ upperHalf from ⟨hB, hH⟩)]
            · have hnotC : u ∉ closedBall (center k) (radius k / 3) :=
                fun hm => hB (closedBall_subset_ball (by linarith [hpos k]) hm)
              simp [Set.indicator_of_mem hH, Set.indicator_of_notMem (fun hm : u ∈ ball (center k) (radius k) ∩ upperHalf => hB hm.1),
                hz u (lt_of_le_of_ne hH (Ne.symm hu)) hnotC]
          · simp [Set.indicator_of_notMem hH, Set.indicator_of_notMem (fun hm : u ∈ ball (center k) (radius k) ∩ upperHalf => hH hm.2)]
        have hχ_fderiv_zero : ∀ u, 0 < u 1 → u ∉ closedBall (center k) (radius k / 3) →
            fderiv ℝ (χPull center radius φ χ k k) u = 0 := fun u hu1 hnotC => by
          have ho : (closedBall (center k) (radius k / 3))ᶜ ∩ {w : Plane | 0 < w 1} ∈ 𝓝 u :=
            (isClosed_closedBall.isOpen_compl.inter
              (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds ⟨hnotC, hu1⟩
          have hev : χPull center radius φ χ k k =ᶠ[𝓝 u] 0 :=
            Filter.eventually_of_mem ho fun w ⟨hwc, hw1⟩ => hχPull_zero k w (show 0 ≤ w 1 from hw1.le) hwc
          exact ((hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hev).fderiv
        have hf_eq_ev : ∀ j, ∀ u, 0 < u 1 → u ∈ closedBall (center k) (radius k / 3) →
            fderiv ℝ (F k j) u = fderiv ℝ (f k j) u ∧ F k j u = f k j u := fun j u hu1 huC => by
          have ho : ball (center k) (radius k / 2) ∩ {w : Plane | 0 < w 1} ∈ 𝓝 u :=
            (isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds
              ⟨closedBall_subset_ball (by linarith [hpos k]) huC, hu1⟩
          have hev : F k j =ᶠ[𝓝 u] f k j :=
            Filter.eventually_of_mem ho fun w ⟨hwB, hw1⟩ => hF_eq k j w ⟨ball_subset_closedBall hwB, show 0 ≤ w 1 from hw1.le⟩
          exact ⟨hev.fderiv_eq, hev.self_of_nhds⟩
        have hbound_lip : ∀ {G : Plane → ℝ}, LipschitzWith (K k) G → ∀ u (j : Fin 2),
            |fderiv ℝ G u (EuclideanSpace.single j 1)| ≤ (K k : ℝ) := fun {G} hl u j => by
          have h1 := (fderiv ℝ G u).le_opNorm (EuclideanSpace.single j 1)
          have h2 : ‖fderiv ℝ G u‖ ≤ (K k : ℝ) := norm_fderiv_le_of_lipschitz ℝ hl
          have h3 : ‖(EuclideanSpace.single j (1 : ℝ) : Plane)‖ = 1 := by simp
          rw [h3, mul_one] at h1; exact (Real.norm_eq_abs _ ▸ h1).trans h2
        have hint_1 : IntegrableOn (fun u => χPull center radius φ χ k k u * jac2 (F k i) (F k (nxt i)) u) upperHalf volume := by
          have hm_j : Measurable (jac2 (F k i) (F k (nxt i))) := by
            unfold jac2
            exact (((ContinuousLinearMap.apply ℝ ℝ e0).continuous.measurable.comp (measurable_fderiv ℝ (F k i))).mul
              ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.measurable.comp (measurable_fderiv ℝ (F k (nxt i))))).sub
              (((ContinuousLinearMap.apply ℝ ℝ e1).continuous.measurable.comp (measurable_fderiv ℝ (F k i))).mul
              ((ContinuousLinearMap.apply ℝ ℝ e0).continuous.measurable.comp (measurable_fderiv ℝ (F k (nxt i)))))
          have hχ_m : AEStronglyMeasurable (χPull center radius φ χ k k) (volume.restrict upperHalf) :=
            (hχPull_c1 k).continuousOn.aestronglyMeasurable measurableSet_upperHalf'
          refine (integrable_indicator_iff measurableSet_upperHalf').mp ?_
          have hind : Integrable (Kk_set.indicator fun _ => 2 * (K k : ℝ) ^ 2) volume :=
            (integrableOn_const (hs := hKk_comp.measure_lt_top.ne)).integrable_indicator
              (measurableSet_closedBall.inter measurableSet_upperHalf')
          refine hind.mono' ((hχ_m.mul hm_j.aestronglyMeasurable.restrict |> fun h =>
            (aestronglyMeasurable_indicator_iff measurableSet_upperHalf').mpr h)) ?_
          filter_upwards with u
          by_cases hH : u ∈ upperHalf
          · by_cases hC : u ∈ closedBall (center k) (radius k / 3)
            · rw [Set.indicator_of_mem hH, Set.indicator_of_mem (show u ∈ Kk_set from ⟨hC, hH⟩), Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (hχPull_bd k u).1]
              have ha0 := hbound_lip (hF_lip k i) u 0; have ha1 := hbound_lip (hF_lip k i) u 1
              have hb0 := hbound_lip (hF_lip k (nxt i)) u 0; have hb1 := hbound_lip (hF_lip k (nxt i)) u 1
              calc χPull center radius φ χ k k u * |jac2 (F k i) (F k (nxt i)) u|
                  ≤ 1 * (|fderiv ℝ (F k i) u e0| * |fderiv ℝ (F k (nxt i)) u e1| +
                         |fderiv ℝ (F k i) u e1| * |fderiv ℝ (F k (nxt i)) u e0|) :=
                    mul_le_mul (hχPull_bd k u).2 (by dsimp only [jac2]; exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul]))
                      (abs_nonneg _) zero_le_one
                _ ≤ 1 * ((K k : ℝ) * (K k : ℝ) + (K k : ℝ) * (K k : ℝ)) := by
                    gcongr <;> exact (by assumption)
                _ = 2 * (K k : ℝ) ^ 2 := by ring
            · rw [Set.indicator_of_mem hH, Set.indicator_of_notMem (fun hm : u ∈ Kk_set => hC hm.1),
                hχPull_zero k u hH hC]; simp
          · rw [Set.indicator_of_notMem hH, Set.indicator_of_notMem (fun hm : u ∈ Kk_set => hH hm.2)]; simp
        have hint_2 : IntegrableOn (fun u => F k i u * jac2 (χPull center radius φ χ k k) (F k (nxt i)) u) upperHalf volume := by
          have hm_j : Measurable (jac2 (χPull center radius φ χ k k) (F k (nxt i))) := by
            unfold jac2
            exact (((ContinuousLinearMap.apply ℝ ℝ e0).continuous.measurable.comp (measurable_fderiv ℝ (χPull center radius φ χ k k))).mul
              ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.measurable.comp (measurable_fderiv ℝ (F k (nxt i))))).sub
              (((ContinuousLinearMap.apply ℝ ℝ e1).continuous.measurable.comp (measurable_fderiv ℝ (χPull center radius φ χ k k))).mul
              ((ContinuousLinearMap.apply ℝ ℝ e0).continuous.measurable.comp (measurable_fderiv ℝ (F k (nxt i)))))
          refine (integrable_indicator_iff measurableSet_upperHalf').mp ?_
          have hind : Integrable (Kk_set.indicator fun _ => 2 * MF' * D * (K k : ℝ)) volume :=
            (integrableOn_const (hs := hKk_comp.measure_lt_top.ne)).integrable_indicator
              (measurableSet_closedBall.inter measurableSet_upperHalf')
          refine hind.mono' ((aestronglyMeasurable_indicator_iff measurableSet_upperHalf').mpr
            (((hF_lip k i).continuous.measurable.mul hm_j).aestronglyMeasurable.restrict)) ?_
          filter_upwards [compl_mem_ae_iff.mpr plane_line_null] with u hu
          by_cases hH : u ∈ upperHalf
          · have hu1 : 0 < u 1 := lt_of_le_of_ne hH (Ne.symm hu)
            by_cases hC : u ∈ closedBall (center k) (radius k / 3)
            · rw [Set.indicator_of_mem hH, Set.indicator_of_mem (show u ∈ Kk_set from ⟨hC, hH⟩), Real.norm_eq_abs, abs_mul]
              have h0 : |F k i u| ≤ MF' := (show |F k i u| ≤ MF by simpa [Real.norm_eq_abs] using hMF u ⟨hC, hH⟩).trans (le_max_left _ _)
              have hpd : ∀ j : Fin 2, fderiv ℝ (χPull center radius φ χ k k) u (EuclideanSpace.single j 1) =
                  FillingArea.GlobalStokesLimit.LocalGreen.pderivH j (χPull center radius φ χ k k) u := fun j => by
                obtain ⟨V, f', hVo, huV, hf', heq⟩ := hchi_loc_self k u hH
                have hnhd : V ∩ {w : Plane | 0 < w 1} ∈ 𝓝 u :=
                  (hVo.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds ⟨huV, hu1⟩
                have hfd := ((hf'.contDiffAt (hVo.mem_nhds huV)).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnhd fun w ⟨hwV, hw1⟩ => heq w ⟨hwV, show 0 ≤ w 1 from hw1.le⟩)
                rw [hfd.fderiv, FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH.pderivH_eq le_rfl hH hVo huV (hf'.of_le (by simp)) heq j]
              have hdp0 : |fderiv ℝ (χPull center radius φ χ k k) u e0| ≤ D := by
                have := hpd 0; rw [show (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane) = e0 from rfl] at this
                rw [this]; exact (hD u ⟨hC, hH⟩).1
              have hdp1 : |fderiv ℝ (χPull center radius φ χ k k) u e1| ≤ D := by
                have := hpd 1; rw [show (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Plane) = e1 from rfl] at this
                rw [this]; exact (hD u ⟨hC, hH⟩).2
              have hb0 := hbound_lip (hF_lip k (nxt i)) u 0; have hb1 := hbound_lip (hF_lip k (nxt i)) u 1
              calc |F k i u| * |jac2 (χPull center radius φ χ k k) (F k (nxt i)) u|
                  ≤ MF' * (|fderiv ℝ (χPull center radius φ χ k k) u e0| * |fderiv ℝ (F k (nxt i)) u e1| +
                           |fderiv ℝ (χPull center radius φ χ k k) u e1| * |fderiv ℝ (F k (nxt i)) u e0|) :=
                    mul_le_mul h0 (by dsimp only [jac2]; exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul]))
                      (abs_nonneg _) (le_max_right _ _)
                _ ≤ MF' * (D * (K k : ℝ) + D * (K k : ℝ)) :=
                    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hdp0 hb1 (abs_nonneg _) hD_nn)
                      (mul_le_mul hdp1 hb0 (abs_nonneg _) hD_nn)) (le_max_right MF 0)
                _ = 2 * MF' * D * (K k : ℝ) := by ring
            · rw [Set.indicator_of_mem hH, Set.indicator_of_notMem (fun hm : u ∈ Kk_set => hC hm.1)]
              simp [jac2, hχ_fderiv_zero u hu1 hC]
          · rw [Set.indicator_of_notMem hH, Set.indicator_of_notMem (fun hm : u ∈ Kk_set => hH hm.2)]; simp
        dsimp only [limF]
        rw [integral_add hint_1 hint_2,
          hK_cut _ (fun u hu1 hnotC => by simp [hχPull_zero k u hu1.le hnotC]),
          hK_cut _ (fun u hu1 hnotC => by simp [jac2, hχ_fderiv_zero u hu1 hnotC])]
        congr 1
        · refine integral_congr_ae ?_
          filter_upwards [ae_pos_coord1' isOpen_ball.measurableSet,
            ae_restrict_mem (isOpen_ball.measurableSet.inter measurableSet_upperHalf')] with u hu1 huW
          by_cases hC : u ∈ closedBall (center k) (radius k / 3)
          · have e1 := (hf_eq_ev i u hu1 hC).1; have e2 := (hf_eq_ev (nxt i) u hu1 hC).1
            simp [χPull, huW.1, huW.2, jac2, e1, e2]
          · simp [hχPull_zero k u huW.2 hC, hχ_supp k (φ k u) fun ⟨v, hv, hve⟩ => hC ((hch k).2.2.2.1
              ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩ huW hve ▸ hv.1)]
        · refine integral_congr_ae ?_
          filter_upwards [ae_pos_coord1' isOpen_ball.measurableSet] with u hu1
          by_cases hC : u ∈ closedBall (center k) (radius k / 3)
          · have e1 := (hf_eq_ev i u hu1 hC).2; have e2 := (hf_eq_ev (nxt i) u hu1 hC).1
            simp [jac2, e1, e2]
          · simp [jac2, hχ_fderiv_zero u hu1 hC]
      rw [← hlim_eq]
      let gδ : ℝ → Plane → ℝ := fun δ u =>
        FillingArea.GlobalStokesLimit.LocalGreen.jac2H
          (fun w => χPull center radius φ χ k k w * FillingArea.Mollify.mollify ρ (F k i) δ w)
          (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ) u
      refine tendsto_integral_filter_of_dominated_convergence
        (Kk_set.indicator fun _ => 2 * (K k : ℝ) ^ 2 + 2 * D * (MF' + 3 * (K k : ℝ)) * (K k : ℝ)) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        have hm1 := FillingArea.Mollify.contDiff_two_mollify hρ_sm hρ_cs (hF_lip k i).continuous hδ
        have hm2 := FillingArea.Mollify.contDiff_two_mollify hρ_sm hρ_cs (hF_lip k (nxt i)).continuous hδ
        have hprod_c1 : FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH 1
            (fun w => χPull center radius φ χ k k w * FillingArea.Mollify.mollify ρ (F k i) δ w) := fun u hu => by
          obtain ⟨V, f', hVo, huV, hf', heq⟩ := hchi_loc_self k u hu
          exact ⟨V, fun w => f' w * FillingArea.Mollify.mollify ρ (F k i) δ w, hVo, huV,
            (hf'.of_le (by simp)).mul (hm1.of_le (by norm_num)).contDiffOn, fun w hw => by dsimp only; rw [heq w hw]⟩
        have hc : ContinuousOn (gδ δ) upperHalf :=
          (((hprod_c1.continuousOn_pderivH le_rfl 0).mul ((show FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH 1 _ from
              fun u _ => ⟨univ, _, isOpen_univ, mem_univ u, (hm2.of_le (by norm_num)).contDiffOn, fun _ _ => rfl⟩).continuousOn_pderivH le_rfl 1)).sub
           ((hprod_c1.continuousOn_pderivH le_rfl 1).mul ((show FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH 1 _ from
              fun u _ => ⟨univ, _, isOpen_univ, mem_univ u, (hm2.of_le (by norm_num)).contDiffOn, fun _ _ => rfl⟩).continuousOn_pderivH le_rfl 0)))
        exact hc.aestronglyMeasurable measurableSet_upperHalf'
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ ⟨hδ0, hδ1⟩
        filter_upwards [ae_restrict_mem measurableSet_upperHalf'] with u hu
        by_cases huK : u ∈ Kk_set
        · rw [Set.indicator_of_mem huK, Real.norm_eq_abs]
          have hm1 := FillingArea.Mollify.contDiff_two_mollify hρ_sm hρ_cs (hF_lip k i).continuous hδ0
          have hm2 := FillingArea.Mollify.contDiff_two_mollify hρ_sm hρ_cs (hF_lip k (nxt i)).continuous hδ0
          have hml1 := FillingArea.Mollify.lipschitzWith_mollify (ε := δ) hρ_nn hρ_int hρ_sm.continuous hρ_cs (hF_lip k i)
          have hml2 := FillingArea.Mollify.lipschitzWith_mollify (ε := δ) hρ_nn hρ_int hρ_sm.continuous hρ_cs (hF_lip k (nxt i))
          have hd_bd : ∀ {F0 : Plane → ℝ} (hl : LipschitzWith (K k) F0) (hd : DifferentiableAt ℝ F0 u) (j : Fin 2),
              |FillingArea.GlobalStokesLimit.LocalGreen.pderivH j F0 u| ≤ (K k : ℝ) := fun {F0} hl hd j => by
            unfold FillingArea.GlobalStokesLimit.LocalGreen.pderivH
            rw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (FillingArea.GlobalStokesLimit.LocalGreen.uniqueDiffWithinAt_upperHalf hu)]
            have h1 := (fderiv ℝ F0 u).le_opNorm (EuclideanSpace.single j 1)
            have h2 : ‖fderiv ℝ F0 u‖ ≤ (K k : ℝ) := norm_fderiv_le_of_lipschitz ℝ hl
            have h3 : ‖(EuclideanSpace.single j (1 : ℝ) : Plane)‖ = 1 := by simp
            rw [h3, mul_one] at h1; exact (Real.norm_eq_abs _ ▸ h1).trans h2
          have hχ_p := hD u huK
          have hF_bd : |FillingArea.Mollify.mollify ρ (F k i) δ u| ≤ MF' + 3 * (K k : ℝ) := by
            have hsub := FillingArea.Mollify.mollify_sub_le hρ_nn hρ_supp hρ_int hρ_sm.continuous hρ_cs (hF_lip k i) hδ0 u
            have h0 : |F k i u| ≤ MF' := (show |F k i u| ≤ MF by simpa [Real.norm_eq_abs] using hMF u huK).trans (le_max_left _ _)
            calc |FillingArea.Mollify.mollify ρ (F k i) δ u|
                ≤ |FillingArea.Mollify.mollify ρ (F k i) δ u - F k i u| + |F k i u| := by
                    simpa [sub_add_cancel] using abs_add_le (FillingArea.Mollify.mollify ρ (F k i) δ u - F k i u) (F k i u)
              _ ≤ 3 * (K k : ℝ) * δ + MF' := add_le_add hsub h0
              _ ≤ MF' + 3 * (K k : ℝ) := by nlinarith [hδ1, (K k).coe_nonneg]
          have hprod_d : ∀ j : Fin 2, FillingArea.GlobalStokesLimit.LocalGreen.pderivH j
              (fun w => χPull center radius φ χ k k w * FillingArea.Mollify.mollify ρ (F k i) δ w) u =
              χPull center radius φ χ k k u * FillingArea.GlobalStokesLimit.LocalGreen.pderivH j (FillingArea.Mollify.mollify ρ (F k i) δ) u +
              FillingArea.Mollify.mollify ρ (F k i) δ u * FillingArea.GlobalStokesLimit.LocalGreen.pderivH j (χPull center radius φ χ k k) u :=
            fun j => by
              obtain ⟨V, f', hVo, huV, hf', heq⟩ := hchi_loc_self k u hu
              have h1 := FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH.pderivH_eq
                (f := fun w => χPull center radius φ χ k k w * FillingArea.Mollify.mollify ρ (F k i) δ w)
                le_rfl hu hVo huV
                ((hf'.of_le (by simp)).mul (hm1.of_le (by norm_num)).contDiffOn)
                (fun w hw => congr_arg (· * FillingArea.Mollify.mollify ρ (F k i) δ w) (heq w hw)) j
              have h2 := FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH.pderivH_eq le_rfl hu hVo huV (hf'.of_le (by simp)) heq j
              have h3 := FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH.pderivH_eq le_rfl hu isOpen_univ (mem_univ u)
                (hm1.of_le (by norm_num)).contDiffOn (fun _ _ => rfl) j
              rw [h1, h2, h3]
              change (fderiv ℝ (f' * FillingArea.Mollify.mollify ρ (F k i) δ) u) (EuclideanSpace.single j 1) = _
              rw [((hf'.contDiffAt (hVo.mem_nhds huV)).differentiableAt (by simp) |>.hasFDerivAt.mul
                (hm1.differentiable (by norm_num) u).hasFDerivAt).fderiv]
              simp only [add_apply, smul_apply, smul_eq_mul, heq u ⟨huV, hu⟩]
          dsimp only [gδ, FillingArea.GlobalStokesLimit.LocalGreen.jac2H]
          rw [hprod_d 0, hprod_d 1]
          have hχ0 := hχPull_bd k u
          have ha0 := hd_bd hml1 (hm1.differentiable (by norm_num) u) 0
          have ha1 := hd_bd hml1 (hm1.differentiable (by norm_num) u) 1
          have hb0 := hd_bd hml2 (hm2.differentiable (by norm_num) u) 0
          have hb1 := hd_bd hml2 (hm2.differentiable (by norm_num) u) 1
          exact abs_lin_jac_bound (K k).coe_nonneg hD_nn
            (by linarith [le_max_right MF 0, (K k).coe_nonneg])
            hχ0.1 hχ0.2 hF_bd ha0 ha1 hb0 hb1 hχ_p.1 hχ_p.2
        · rw [Set.indicator_of_notMem huK, Real.norm_eq_abs]
          have hnotC : u ∉ closedBall (center k) (radius k / 3) := fun hm => huK ⟨hm, hu⟩
          have hev : (fun w => χPull center radius φ χ k k w * FillingArea.Mollify.mollify ρ (F k i) δ w) =ᶠ[𝓝[upperHalf] u] 0 :=
            Filter.eventually_of_mem (Filter.inter_mem (nhdsWithin_le_nhds (isClosed_closedBall.isOpen_compl.mem_nhds hnotC)) self_mem_nhdsWithin)
              fun w ⟨hwc, hwH⟩ => by simp [hχPull_zero k w hwH hwc]
          have hzero_d : ∀ j : Fin 2, FillingArea.GlobalStokesLimit.LocalGreen.pderivH j
              (fun w => χPull center radius φ χ k k w * FillingArea.Mollify.mollify ρ (F k i) δ w) u = 0 := fun j => by
            unfold FillingArea.GlobalStokesLimit.LocalGreen.pderivH
            rw [((hasFDerivWithinAt_const (0 : ℝ) u upperHalf).congr_of_eventuallyEq hev (by simp [hχPull_zero k u hu hnotC])).fderivWithin
              (FillingArea.GlobalStokesLimit.LocalGreen.uniqueDiffWithinAt_upperHalf hu)]; simp
          simp [gδ, FillingArea.GlobalStokesLimit.LocalGreen.jac2H, hzero_d]
      · exact (integrableOn_const (hs := hKk_comp.measure_lt_top.ne)).integrable_indicator
          (measurableSet_closedBall.inter measurableSet_upperHalf')
      · filter_upwards [ae_restrict_of_ae (FillingArea.Mollify.ae_tendsto_fderiv_mollify hρ_sm hρ_cs hρ_nn hρ_supp hρ_int (hF_lip k i)),
          ae_restrict_of_ae (FillingArea.Mollify.ae_tendsto_fderiv_mollify hρ_sm hρ_cs hρ_nn hρ_supp hρ_int (hF_lip k (nxt i))),
          ae_restrict_mem measurableSet_upperHalf',
          ae_restrict_of_ae (compl_mem_ae_iff.mpr plane_line_null)] with u hd1 hd2 huH hne0
        have hu1 : 0 < u 1 := lt_of_le_of_ne huH (Ne.symm hne0)
        have hmem_nhd : upperHalf ∈ 𝓝 u :=
          mem_of_superset ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hu1)
            fun w (hw : 0 < w 1) => show 0 ≤ w 1 from hw.le
        have hd_m1 : Tendsto (fun δ => FillingArea.Mollify.mollify ρ (F k i) δ u) (𝓝[>] 0) (𝓝 (F k i u)) :=
          tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
            (Eventually.mono self_mem_nhdsWithin fun δ hδ => by
              simpa [Real.norm_eq_abs] using FillingArea.Mollify.mollify_sub_le hρ_nn hρ_supp hρ_int hρ_sm.continuous hρ_cs (hF_lip k i) hδ u)
            (by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul (3 * (K k : ℝ))))
        have h_eq_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), gδ δ u =
            χPull center radius φ χ k k u * jac2 (FillingArea.Mollify.mollify ρ (F k i) δ) (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ) u +
            FillingArea.Mollify.mollify ρ (F k i) δ u * jac2 (χPull center radius φ χ k k) (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ) u := by
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          have hm1 := (FillingArea.Mollify.contDiff_two_mollify hρ_sm hρ_cs (hF_lip k i).continuous hδ).differentiable (by norm_num) u
          obtain ⟨V, f', hVo, huV, hf', heq⟩ := hchi_loc_self k u huH
          have hχd : DifferentiableAt ℝ (χPull center radius φ χ k k) u :=
            ((hf'.contDiffAt (hVo.mem_nhds huV)).differentiableAt (by simp)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Filter.inter_mem (hVo.mem_nhds huV)
                ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hu1))
                fun w ⟨hwV, hw1⟩ => heq w ⟨hwV, show 0 ≤ w 1 from hw1.le⟩)
          dsimp only [gδ, FillingArea.GlobalStokesLimit.LocalGreen.jac2H, FillingArea.GlobalStokesLimit.LocalGreen.pderivH]
          simp_rw [fderivWithin_of_mem_nhds hmem_nhd]
          have hmul := FillingArea.BoundaryOrient.jac2_mul_left (g := FillingArea.Mollify.mollify ρ (F k (nxt i)) δ) hχd hm1
          simpa [jac2, e0, e1, Pi.mul_def] using hmul
        have hcomp_t : ∀ {h : ℝ → Plane →L[ℝ] ℝ} {L : Plane →L[ℝ] ℝ}, Tendsto h (𝓝[>] 0) (𝓝 L) →
            ∀ v : Plane, Tendsto (fun δ => h δ v) (𝓝[>] 0) (𝓝 (L v)) :=
          fun ht v => ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp ht
        have hlim_t : Tendsto (fun δ =>
            χPull center radius φ χ k k u * jac2 (FillingArea.Mollify.mollify ρ (F k i) δ) (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ) u +
            FillingArea.Mollify.mollify ρ (F k i) δ u * jac2 (χPull center radius φ χ k k) (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ) u)
            (𝓝[>] 0) (𝓝 (limF u)) := by
          dsimp only [limF, jac2]
          exact ((tendsto_const_nhds.mul (((hcomp_t hd1 e0).mul (hcomp_t hd2 e1)).sub ((hcomp_t hd1 e1).mul (hcomp_t hd2 e0)))).add
            (hd_m1.mul ((tendsto_const_nhds.mul (hcomp_t hd2 e1)).sub (tendsto_const_nhds.mul (hcomp_t hd2 e0)))))
        exact hlim_t.congr' (h_eq_ev.mono fun δ h => h.symm)
    -- Compute the RHS limit as `δ → 0⁺`!
    have h_rhs_tend : Tendsto (fun δ : ℝ =>
        ∫ x : ℝ, χPull center radius φ χ k k (FillingArea.GlobalStokesLimit.LocalGreen.mkP x 0) *
          FillingArea.Mollify.mollify ρ (F k i) δ (FillingArea.GlobalStokesLimit.LocalGreen.mkP x 0) *
          FillingArea.GlobalStokesLimit.LocalGreen.pderivH 0 (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ)
            (FillingArea.GlobalStokesLimit.LocalGreen.mkP x 0)) (𝓝[>] 0)
        (𝓝 (if center k 1 = 0 then
          ε₀ * ∫ s in (0 : ℝ)..(2 * π),
            χ k (FillingArea.BoundaryGlue.circlePer g s) *
            FillingArea.BdryEval.circleDist (s - t i) *
            FillingArea.BdryEval.circleDistDeriv (s - ((i.val + 1 : ℕ) : ℝ) * (π / n))
        else 0)) := by
      have hmkP_eq : ∀ x : ℝ, FillingArea.GlobalStokesLimit.LocalGreen.mkP x 0 = mkP0 x := fun x => by
        ext j; fin_cases j <;> simp [mkP0, e0]
      simp_rw [hmkP_eq]
      by_cases hck : center k 1 = 0
      · rw [if_pos hck]
        let a := center k 0 - radius k / 2
        let b := center k 0 + radius k / 2
        let c := center k 0 - radius k / 3
        let d := center k 0 + radius k / 3
        have hac : a < c := by dsimp [a, c]; linarith [hpos k]
        have hcd : c ≤ d := by dsimp [c, d]; linarith [hpos k]
        have hdb : d < b := by dsimp [d, b]; linarith [hpos k]
        have hmem_ab : ∀ x ∈ Icc a b, mkP0 x ∈ closedBall (center k) (radius k / 2) ∩ upperHalf := fun x hx =>
          ⟨by rw [mem_closedBall, dist_eq_norm, show mkP0 x - center k = (x - center k 0) • e0 by
                ext j; fin_cases j <;> simp [mkP0, e0, hck], norm_smul, show ‖(e0 : Plane)‖ = 1 by simp [e0],
                mul_one, Real.norm_eq_abs, abs_le]; dsimp [a, b] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩,
           show 0 ≤ mkP0 x 1 by simp [mkP0, e0]⟩
        have hψ_supp : ∀ x : ℝ, x ∉ Icc c d → χPull center radius φ χ k k (mkP0 x) = 0 := fun x hx =>
          hχPull_zero k (mkP0 x) (show 0 ≤ mkP0 x 1 by simp [mkP0, e0]) fun hm => by
            have := (PiLp.norm_apply_le (mkP0 x - center k) 0).trans (by simpa [mem_closedBall, dist_eq_norm] using hm)
            simp only [PiLp.sub_apply, mkP0, e0, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply,
              ↓reduceIte, mul_one, Real.norm_eq_abs, abs_le] at this
            exact hx ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
        let ψ0 : ℝ → ℝ := fun x => χPull center radius φ χ k k (mkP0 x)
        let ψ : ℝ → ℝ := fun x => ψ0 x * F k i (mkP0 x)
        let σk : ℝ → ℝ := fun x => ∫ u in (center k 0)..x, ‖fderiv ℝ (φ k) (mkP0 u) e0‖
        let θ : ℝ → ℝ := fun x => α k + ε₀ * σk x
        let θ' : ℝ → ℝ := fun x => ε₀ * ‖fderiv ℝ (φ k) (mkP0 x) e0‖
        have hεk_eq : ε k = ε₀ := hε_eq k hck
        have hθ_d : ∀ x ∈ Icc a b, HasDerivAt θ (θ' x) x := fun x hx => by
          have hx_in : x ∈ Ioo (center k 0 - radius k) (center k 0 + radius k) := by
            dsimp [a, b] at hx; exact ⟨by linarith [hx.1, hpos k], by linarith [hx.2, hpos k]⟩
          have hnc : ContinuousOn (fun u => ‖fderiv ℝ (φ k) (mkP0 u) e0‖) (Ioo (center k 0 - radius k) (center k 0 + radius k)) :=
            (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) e0).continuous.comp_continuousOn
              ((hch k).2.1.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))).norm).comp
              (continuous_id.smul continuous_const).continuousOn fun u hu => by
                rw [mem_ball, dist_eq_norm, show mkP0 u - center k = (u - center k 0) • e0 by
                  ext j; fin_cases j <;> simp [mkP0, e0, hck], norm_smul, show ‖(e0 : Plane)‖ = 1 by simp [e0],
                  mul_one, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hσ_d : HasDerivAt σk ‖fderiv ℝ (φ k) (mkP0 x) e0‖ x := by
            let p1 := (center k 0 - radius k + x) / 2; let p2 := (x + (center k 0 + radius k)) / 2
            have hp1_gt : center k 0 - radius k < p1 := by dsimp [p1]; linarith [hx_in.1]
            have hp1_lt : p1 < x := by dsimp [p1]; linarith [hx_in.1]
            have hp2_gt : x < p2 := by dsimp [p2]; linarith [hx_in.2]
            have hp2_lt : p2 < center k 0 + radius k := by dsimp [p2]; linarith [hx_in.2]
            let fe : ℝ → ℝ := fun u => ‖fderiv ℝ (φ k) (mkP0 (max p1 (min p2 u))) e0‖
            have hfe_c : Continuous fe := hnc.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
              fun u => ⟨lt_of_lt_of_le hp1_gt (le_max_left _ _),
                        lt_of_le_of_lt (max_le (le_of_lt (lt_trans hp1_lt hp2_gt)) (min_le_left _ _)) hp2_lt⟩
            have hd_fe : HasDerivAt (fun s => ∫ u in (center k 0)..s, fe u) (fe x) x :=
              intervalIntegral.integral_hasDerivAt_right (hfe_c.intervalIntegrable _ _)
                (hfe_c.stronglyMeasurableAtFilter _ _) hfe_c.continuousAt
            rw [show fe x = ‖fderiv ℝ (φ k) (mkP0 x) e0‖ by simp [fe, min_eq_right hp2_gt.le, max_eq_right hp1_lt.le]] at hd_fe
            have hev : (fun s => ∫ u in (center k 0)..s, ‖fderiv ℝ (φ k) (mkP0 u) e0‖) =ᶠ[𝓝 x]
                fun s => (∫ u in (center k 0)..x, ‖fderiv ℝ (φ k) (mkP0 u) e0‖) +
                  ((∫ u in (center k 0)..s, fe u) - ∫ u in (center k 0)..x, fe u) := by
              filter_upwards [Ioo_mem_nhds hp1_lt hp2_gt] with s hs
              have hseg : uIcc (center k 0) x ⊆ Ioo (center k 0 - radius k) (center k 0 + radius k) := fun u hu =>
                ⟨lt_of_lt_of_le (lt_min (by linarith [hpos k]) hx_in.1) hu.1,
                 lt_of_le_of_lt hu.2 (max_lt (by linarith [hpos k]) hx_in.2)⟩
              have hxs : uIcc x s ⊆ Ioo (center k 0 - radius k) (center k 0 + radius k) := fun u hu =>
                ⟨lt_trans hp1_gt (lt_of_lt_of_le (lt_min hp1_lt hs.1) hu.1),
                 lt_trans (lt_of_le_of_lt hu.2 (max_lt hp2_gt hs.2)) hp2_lt⟩
              have h1 := intervalIntegral.integral_add_adjacent_intervals
                ((hnc.mono hseg).intervalIntegrable (μ := volume)) ((hnc.mono hxs).intervalIntegrable (μ := volume))
              have h2 := intervalIntegral.integral_add_adjacent_intervals
                (hfe_c.intervalIntegrable (μ := volume) (center k 0) x) (hfe_c.intervalIntegrable (μ := volume) x s)
              rw [← h1, ← h2, add_sub_cancel_left]; congr 1
              exact intervalIntegral.integral_congr fun u hu => by
                have hum : u ∈ Ioo p1 p2 :=
                  ⟨lt_of_lt_of_le (lt_min hp1_lt hs.1) hu.1, lt_of_le_of_lt hu.2 (max_lt hp2_gt hs.2)⟩
                simp [fe, min_eq_right hum.2.le, max_eq_right hum.1.le]
            exact ((hd_fe.sub_const _).const_add _).congr_of_eventuallyEq hev
          exact (hσ_d.const_mul ε₀).const_add (α k)
        have hθ'_c : ContinuousOn θ' (Icc a b) :=
          continuousOn_const.mul ((((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) e0).continuous.comp_continuousOn
            ((hch k).2.1.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))).norm).comp
            (continuous_id.smul continuous_const).continuousOn fun u hu =>
              closedBall_subset_ball (by linarith [hpos k]) (hmem_ab u hu).1)
        have hθ'_sign : ∀ x ∈ Icc a b, (ε₀ = 1 → 0 < θ' x) ∧ (ε₀ = -1 → θ' x < 0) := fun x hx => by
          have hpos_d : 0 < ‖fderiv ℝ (φ k) (mkP0 x) e0‖ := norm_pos_iff.mpr fun h0 => by
            have he0 := (hch k).2.2.1 (mkP0 x) ⟨closedBall_subset_ball (by linarith [hpos k]) (hmem_ab x hx).1, (hmem_ab x hx).2⟩
              (h0.trans (map_zero _).symm)
            have h1 : e0 0 = 1 := by simp [e0]
            rw [he0] at h1; exact zero_ne_one h1
          exact ⟨fun h1 => by dsimp [θ']; rw [h1, one_mul]; exact hpos_d,
            fun hm1 => by dsimp [θ']; rw [hm1]; linarith [hpos_d]⟩
        have hspan : |θ b - θ a| < π / 2 := by
          have hab_le : a ≤ b := by linarith [hac, hcd, hdb]
          have hsmall := ((hcase k).resolve_left (fun ⟨h1, _⟩ => by linarith)).2 a b
            ⟨by dsimp [a]; linarith [hpos k], by dsimp [a]; linarith [hpos k]⟩
            ⟨by dsimp [b]; linarith [hpos k], by dsimp [b]; linarith [hpos k]⟩ hab_le
          have hdiff : θ b - θ a = ε₀ * ∫ u in a..b, ‖fderiv ℝ (φ k) (mkP0 u) e0‖ := by
            have hnc_ab : ContinuousOn (fun u => ‖fderiv ℝ (φ k) (mkP0 u) e0‖) (Icc a b) :=
              (hθ'_c.abs).congr fun u _ => by
                dsimp [θ']; rw [abs_mul, abs_of_nonneg (norm_nonneg _)]; rcases hε₀_pm with h | h <;> simp [h]
            have hi : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → IntervalIntegrable (fun u => ‖fderiv ℝ (φ k) (mkP0 u) e0‖) volume x y :=
              fun x y hx hy => (hnc_ab.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
            dsimp [θ, σk]
            have hsub_eq : (α k + ε₀ * ∫ u in (center k 0)..b, ‖fderiv ℝ (φ k) (mkP0 u) e0‖) -
                (α k + ε₀ * ∫ u in (center k 0)..a, ‖fderiv ℝ (φ k) (mkP0 u) e0‖) =
                ε₀ * ((∫ u in (center k 0)..b, ‖fderiv ℝ (φ k) (mkP0 u) e0‖) -
                  ∫ u in (center k 0)..a, ‖fderiv ℝ (φ k) (mkP0 u) e0‖) := by ring
            rw [hsub_eq]; congr 1
            have := intervalIntegral.integral_add_adjacent_intervals
              (hi (center k 0) a ⟨by dsimp [a]; linarith [hpos k], by dsimp [b]; linarith [hpos k]⟩ ⟨le_rfl, hab_le⟩)
              (hi a b ⟨le_rfl, hab_le⟩ ⟨hab_le, le_rfl⟩)
            linarith [this]
          rw [hdiff, abs_mul, show |ε₀| = 1 by rcases hε₀_pm with h | h <;> simp [h], one_mul,
            abs_of_nonneg (intervalIntegral.integral_nonneg (by dsimp [a, b]; linarith [hpos k]) fun _ _ => norm_nonneg _)]
          exact hsmall
        have hF_bd_eq : ∀ j, ∀ x ∈ Icc a b, F k j (mkP0 x) = FillingArea.BdryEval.circleDist (θ x - t j) := fun j x hx => by
          rw [hF_eq k j (mkP0 x) (hmem_ab x hx)]
          dsimp only [f]
          have hm := hmatch k hck x (by dsimp [a, b] at hx; exact ⟨by linarith [hx.1, hpos k], by linarith [hx.2, hpos k]⟩)
          rw [hεk_eq] at hm
          rw [hm]
          let r_θ : ℝ := θ x - (2 * π) * ⌊θ x / (2 * π)⌋
          have hr_m : r_θ ∈ Icc 0 (2 * π) := ⟨by dsimp [r_θ]; linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.floor_le (θ x / (2 * π)))],
            by dsimp [r_θ]; linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.lt_floor_add_one (θ x / (2 * π)))]⟩
          have hcp : FillingArea.BoundaryGlue.circlePer g (θ x) = g r_θ := by
            rw [← FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hr_m.1 hr_m.2]
            simpa [r_θ, sub_eq_add_neg, mul_comm] using
              (FillingArea.BoundaryGlue.circlePer_periodic g).int_mul (-⌊θ x / (2 * π)⌋) (θ x) |>.symm
          rw [hcp, show p j = g (t j) from rfl, hdist r_θ hr_m (t j) (Ico_subset_Icc_self (ht_mem j)),
            ENNReal.toReal_ofReal (by
              have : |t j - r_θ| ≤ 2 * π := abs_le.mpr ⟨by linarith [(ht_mem j).1, hr_m.2], by linarith [(ht_mem j).2, hr_m.1]⟩
              exact le_min (abs_nonneg _) (by linarith)),
            ← FillingArea.BdryEval.circleDist_sub_eq_gap hr_m (Ico_subset_Icc_self (ht_mem j))]
          have hper : FillingArea.BdryEval.circleDist (θ x - t j) = FillingArea.BdryEval.circleDist (r_θ - t j) := by
            have := (FillingArea.BdryEval.circleDist_periodic.int_mul (-⌊θ x / (2 * π)⌋) (θ x - t j)).symm
            rw [show θ x - t j + ↑(-⌊θ x / (2 * π)⌋) * (2 * π) = r_θ - t j by dsimp [r_θ]; push_cast; ring] at this
            exact this
          have hneg : FillingArea.BdryEval.circleDist (t j - r_θ) = FillingArea.BdryEval.circleDist (r_θ - t j) := by
            have h1 := FillingArea.BdryEval.circleDist_sub_eq_gap hr_m (Ico_subset_Icc_self (ht_mem j))
            have h2 := FillingArea.BdryEval.circleDist_sub_eq_gap (Ico_subset_Icc_self (ht_mem j)) hr_m
            rw [h1, h2, abs_sub_comm]
          rw [hneg, hper]
        let g1 : ℝ → ℝ := fun x => FillingArea.BdryEval.circleDist (θ x - t (nxt i))
        let g1' : ℝ → ℝ := fun x => FillingArea.BdryEval.circleDistDeriv (θ x - t (nxt i)) * θ' x
        have hnxt_eq : t (nxt i) = ((i.val + 1 : ℕ) : ℝ) * (π / n) ∨
            (i.val + 1 = 2 * n ∧ t (nxt i) = 0 ∧ ((i.val + 1 : ℕ) : ℝ) * (π / n) = 2 * π) := by
          by_cases hlt : i.val + 1 < 2 * n
          · left; dsimp [t, nxt]; rw [Nat.mod_eq_of_lt hlt]
          · right; have heq : i.val + 1 = 2 * n := by omega
            refine ⟨heq, by dsimp [t, nxt]; rw [heq, Nat.mod_self]; simp, ?_⟩
            rw [heq]; push_cast; have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            field_simp [hn_ne]
        have hderiv_eq : ∀ x : ℝ, FillingArea.BdryEval.circleDistDeriv (θ x - t (nxt i)) =
            FillingArea.BdryEval.circleDistDeriv (θ x - ((i.val + 1 : ℕ) : ℝ) * (π / n)) := fun x => by
          rcases hnxt_eq with h | ⟨_, h0, h2p⟩
          · rw [h]
          · rw [h0, h2p, sub_zero, show θ x - 2 * π = θ x + (-1 : ℤ) * (2 * π) by push_cast; ring,
              FillingArea.BdryEval.circleDistDeriv_periodic.int_mul (-1) (θ x)]
        -- Finish using `tendsto_integral_mul_deriv_of_tendsto_uniform` + `boundary_chart_integral_eq`!
        let H : ℝ → ℝ := fun s =>
          χ k (FillingArea.BoundaryGlue.circlePer g s) *
          FillingArea.BdryEval.circleDist (s - t i) *
          FillingArea.BdryEval.circleDistDeriv (s - ((i.val + 1 : ℕ) : ℝ) * (π / n))
        have hH_per : Function.Periodic H (2 * π) := fun s => by
          dsimp only [H]
          rw [FillingArea.BoundaryGlue.circlePer_periodic g s,
            show s + 2 * π - t i = (s - t i) + 2 * π by ring, FillingArea.BdryEval.circleDist_periodic,
            show s + 2 * π - ((i.val + 1 : ℕ) : ℝ) * (π / n) = (s - ((i.val + 1 : ℕ) : ℝ) * (π / n)) + 2 * π by ring,
            FillingArea.BdryEval.circleDistDeriv_periodic]
        have hθ_inj : InjOn θ (Icc a b) := by
          rcases hε₀_pm with h1 | hm1
          · exact (strictMonoOn_of_deriv_pos (convex_Icc a b) (fun x hx => (hθ_d x hx).continuousAt.continuousWithinAt)
              fun x hx => by rw [(hθ_d x (interior_subset hx)).deriv]; exact (hθ'_sign x (interior_subset hx)).1 h1).injOn
          · exact (strictAntiOn_of_deriv_neg (convex_Icc a b) (fun x hx => (hθ_d x hx).continuousAt.continuousWithinAt)
              fun x hx => by rw [(hθ_d x (interior_subset hx)).deriv]; exact (hθ'_sign x (interior_subset hx)).2 hm1).injOn
        have hab_lt : a < b := lt_trans hac (lt_of_le_of_lt hcd hdb)
        have hθ_img : θ '' Icc a b = Icc (min (θ a) (θ b)) (max (θ a) (θ b)) := by
          have hθ_c : ContinuousOn θ (Icc a b) := fun x hx => (hθ_d x hx).continuousAt.continuousWithinAt
          rcases hε₀_pm with h1 | hm1
          · have hm := strictMonoOn_of_deriv_pos (convex_Icc a b) hθ_c fun x hx => by
              rw [(hθ_d x (interior_subset hx)).deriv]; exact (hθ'_sign x (interior_subset hx)).1 h1
            have hle_ab := hm.monotoneOn ⟨le_rfl, hab_lt.le⟩ ⟨hab_lt.le, le_rfl⟩ hab_lt.le
            rw [min_eq_left hle_ab, max_eq_right hle_ab]
            exact Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hm.monotoneOn ⟨le_rfl, hab_lt.le⟩ hx hx.1, hm.monotoneOn hx ⟨hab_lt.le, le_rfl⟩ hx.2⟩)
              (intermediate_value_Icc hab_lt.le hθ_c)
          · have ha := strictAntiOn_of_deriv_neg (convex_Icc a b) hθ_c fun x hx => by
              rw [(hθ_d x (interior_subset hx)).deriv]; exact (hθ'_sign x (interior_subset hx)).2 hm1
            have hle_ba := ha.antitoneOn ⟨le_rfl, hab_lt.le⟩ ⟨hab_lt.le, le_rfl⟩ hab_lt.le
            rw [min_eq_right hle_ba, max_eq_left hle_ba]
            exact Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact ⟨ha.antitoneOn hx ⟨hab_lt.le, le_rfl⟩ hx.2, ha.antitoneOn ⟨le_rfl, hab_lt.le⟩ hx hx.1⟩)
              (intermediate_value_Icc' hab_lt.le hθ_c)
        have hθ_strict : ∀ x ∈ Icc c d, min (θ a) (θ b) < θ x ∧ θ x < max (θ a) (θ b) := fun x hx => by
          have hxab : x ∈ Icc a b := ⟨by linarith [hac, hx.1], by linarith [hdb, hx.2]⟩
          rcases hε₀_pm with h1 | hm1
          · have hm := strictMonoOn_of_deriv_pos (convex_Icc a b) (fun y hy => (hθ_d y hy).continuousAt.continuousWithinAt)
              fun y hy => by rw [(hθ_d y (interior_subset hy)).deriv]; exact (hθ'_sign y (interior_subset hy)).1 h1
            have hle_ab := hm.monotoneOn ⟨le_rfl, hab_lt.le⟩ ⟨hab_lt.le, le_rfl⟩ hab_lt.le
            rw [min_eq_left hle_ab, max_eq_right hle_ab]
            exact ⟨hm ⟨le_rfl, hab_lt.le⟩ hxab (by linarith [hac, hx.1]), hm hxab ⟨hab_lt.le, le_rfl⟩ (by linarith [hdb, hx.2])⟩
          · have ha := strictAntiOn_of_deriv_neg (convex_Icc a b) (fun y hy => (hθ_d y hy).continuousAt.continuousWithinAt)
              fun y hy => by rw [(hθ_d y (interior_subset hy)).deriv]; exact (hθ'_sign y (interior_subset hy)).2 hm1
            have hle_ba := ha.antitoneOn ⟨le_rfl, hab_lt.le⟩ ⟨hab_lt.le, le_rfl⟩ hab_lt.le
            rw [min_eq_right hle_ba, max_eq_left hle_ba]
            exact ⟨ha hxab ⟨hab_lt.le, le_rfl⟩ (by linarith [hdb, hx.2]), ha ⟨le_rfl, hab_lt.le⟩ hxab (by linarith [hac, hx.1])⟩
        have hH_zero : ∀ s ∈ Ioc (max (θ a) (θ b)) (min (θ a) (θ b) + 2 * π), H s = 0 := fun s hs => by
          dsimp only [H]
          have hχ0 : χ k (FillingArea.BoundaryGlue.circlePer g s) = 0 := by
            refine hχ_supp k _ fun ⟨v, hv, hve⟩ => ?_
            have hv1 : v 1 = 0 := by
              have hbd_s : FillingArea.BoundaryGlue.circlePer g s ∈ boundary M := by
                let r_s := s - (2 * π) * ⌊s / (2 * π)⌋
                have hr_m : r_s ∈ Icc 0 (2 * π) := ⟨by dsimp [r_s]; linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.floor_le (s / (2 * π)))],
                  by dsimp [r_s]; linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.lt_floor_add_one (s / (2 * π)))]⟩
                have hcp : FillingArea.BoundaryGlue.circlePer g s = g r_s := by
                  rw [← FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hr_m.1 hr_m.2]
                  simpa [r_s, sub_eq_add_neg, mul_comm] using
                    (FillingArea.BoundaryGlue.circlePer_periodic g).int_mul (-⌊s / (2 * π)⌋) s |>.symm
                rw [hcp, ← hfull]; exact ⟨r_s, hr_m, rfl⟩
              obtain ⟨_, ψ', hψ', w, hwW, hw1, hwe⟩ := hbd_s
              exact (FillingArea.AtlasStokes.boundary_iff_of_overlap (hch k) hψ'
                ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩ ⟨hwW, le_of_eq hw1.symm⟩ (hve.trans hwe.symm)).mpr hw1
            have hv_eq : v = mkP0 (v 0) := by ext j; fin_cases j <;> simp [mkP0, e0, hv1]
            have hv0_in : v 0 ∈ Icc c d := by
              have := (PiLp.norm_apply_le (v - center k) 0).trans (by simpa [mem_closedBall, dist_eq_norm] using hv.1)
              simp only [PiLp.sub_apply, Real.norm_eq_abs, abs_le] at this
              exact ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
            have hcp_eq := hmatch k hck (v 0) (by dsimp [c, d] at hv0_in; exact ⟨by linarith [hv0_in.1, hpos k], by linarith [hv0_in.2, hpos k]⟩)
            rw [hεk_eq, ← hv_eq, hve] at hcp_eq
            obtain ⟨q, hq⟩ := FillingArea.BoundaryGlue.circlePer_eq_imp_int_mul hsimple hcp_eq
            have hθv := hθ_strict (v 0) hv0_in
            have hq_eq : s - θ (v 0) = (q : ℝ) * (2 * π) := hq
            have hlo : 0 < (q : ℝ) * (2 * π) := by linarith [hs.1, hθv.2]
            have hhi : (q : ℝ) * (2 * π) < 2 * π := by linarith [hs.2, hθv.1]
            have : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by nlinarith [Real.pi_pos])
            have : q < 1 := by exact_mod_cast (show (q : ℝ) < 1 by nlinarith [Real.pi_pos])
            omega
          simp [hχ0]
        have hH_int : IntegrableOn H (Icc (min (θ a) (θ b)) (max (θ a) (θ b))) volume := by
          have hmH : Measurable H := by
            have hχ_m : Measurable (fun s => χ k (FillingArea.BoundaryGlue.circlePer g s)) := by
              -- `circlePer g` is continuous and `χ k ∘ circlePer g` is continuous on `boundary M`!
              refine (continuous_iff_continuousAt.mpr fun s => ?_).measurable
              have hc_cp := (FillingArea.BoundaryGlue.circlePer_continuous hlip hseam).continuousAt (x := s)
              by_cases hmem : FillingArea.BoundaryGlue.circlePer g s ∈ φ k '' (closedBall (center k) (radius k / 3) ∩ upperHalf)
              · obtain ⟨v, hv, hve⟩ := hmem
                obtain ⟨V, f', hVo, hvV, hf', heq⟩ := smooth_chi_comp center radius hpos φ U hch himg hcov η χ hη_sm hη_bd hη_supp hη_one hχ_eq hχ_supp k k
                  ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩
                have hnear := FillingArea.Surface.chartNear (hch k) ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩ (hVo.mem_nhds hvV)
                rw [hve] at hnear
                have hbd_M : ∀ r, FillingArea.BoundaryGlue.circlePer g r ∈ M := fun r => by
                  let r0 := r - (2 * π) * ⌊r / (2 * π)⌋
                  have hr0 : r0 ∈ Icc 0 (2 * π) := ⟨by dsimp [r0]; linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.floor_le (r / (2 * π)))],
                    by dsimp [r0]; linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.lt_floor_add_one (r / (2 * π)))]⟩
                  have hcp : FillingArea.BoundaryGlue.circlePer g r = g r0 := by
                    rw [← FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hr0.1 hr0.2]
                    simpa [r0, sub_eq_add_neg, mul_comm] using (FillingArea.BoundaryGlue.circlePer_periodic g).int_mul (-⌊r / (2 * π)⌋) r |>.symm
                  rw [hcp]
                  obtain ⟨V', ψ', hψ', w, hwW, hw1, hwe⟩ := (hfull ▸ ⟨r0, hr0, rfl⟩ : g r0 ∈ boundary M)
                  obtain ⟨U', -, hU'⟩ := hψ'.2.2.2.2.2
                  rw [← hwe]; exact (show ψ' w ∈ M ∩ U' by rw [← hU']; exact ⟨w, ⟨hwW, le_of_eq hw1.symm⟩, rfl⟩).1
                have ht_s : Tendsto (FillingArea.BoundaryGlue.circlePer g) (𝓝 s) (𝓝[M] FillingArea.BoundaryGlue.circlePer g s) :=
                  tendsto_nhdsWithin_iff.mpr ⟨hc_cp, Eventually.of_forall hbd_M⟩
                have hgl_c : ContinuousAt (fun r => χ k (FillingArea.BoundaryGlue.circlePer g r)) s := by
                  obtain ⟨gl, hgl_sm, hgl_inv⟩ := FillingArea.Surface.localLeftSmooth
                    ((hch k).2.1.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith [hpos k]) hv.1)))
                    ((hch k).2.2.1 v ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩)
                  have hev : (fun r => χ k (FillingArea.BoundaryGlue.circlePer g r)) =ᶠ[𝓝 s] fun r => f' (gl (FillingArea.BoundaryGlue.circlePer g r)) := by
                    have hnear2 := FillingArea.Surface.chartNear (hch k) ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩
                      (Filter.inter_mem (hVo.mem_nhds hvV) hgl_inv)
                    rw [hve] at hnear2
                    filter_upwards [ht_s hnear2] with r ⟨w, ⟨hwWH, hwV, hgw⟩, hwe⟩
                    rw [← hwe, hgw, heq w ⟨hwV, hwWH.2⟩]
                  have h1c : ContinuousAt (fun r => gl (FillingArea.BoundaryGlue.circlePer g r)) s :=
                    (hve ▸ hgl_sm.continuousAt).comp hc_cp
                  have hfc : ContinuousAt (fun r => f' (gl (FillingArea.BoundaryGlue.circlePer g r))) s :=
                    (hf'.contDiffAt (hVo.mem_nhds hvV)).continuousAt.comp_of_eq h1c
                      (by change gl (FillingArea.BoundaryGlue.circlePer g s) = v; rw [← hve]; exact hgl_inv.self_of_nhds)
                  exact hfc.congr hev.symm
                exact hgl_c
              · have hcl : IsClosed (φ k '' (closedBall (center k) (radius k / 3) ∩ upperHalf)) :=
                  (hKk_comp.image_of_continuousOn ((hch k).2.1.continuousOn.mono fun w hw =>
                    closedBall_subset_ball (by linarith [hpos k]) hw.1)).isClosed
                exact continuousAt_const.congr (Filter.eventually_of_mem (hc_cp.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hmem))
                  fun r hr => (hχ_supp k _ hr).symm)
            exact (hχ_m.mul (FillingArea.BdryEval.continuous_circleDist.measurable.comp (measurable_id.sub_const _))).mul
              (FillingArea.BdryEval.measurable_circleDistDeriv.comp (measurable_id.sub_const _))
          refine (integrableOn_const (C := π) (hs := measure_Icc_lt_top.ne)).mono' hmH.aestronglyMeasurable.restrict ?_
          filter_upwards with s
          dsimp only [H]; rw [Real.norm_eq_abs, abs_mul, abs_mul, FillingArea.BdryEval.abs_circleDistDeriv, mul_one,
            abs_of_nonneg (hχ_nn k _), abs_of_nonneg (FillingArea.BdryEval.circleDist_nonneg _)]
          have hχ_le1 : χ k (FillingArea.BoundaryGlue.circlePer g s) ≤ 1 := by
            let r0 := s - (2 * π) * ⌊s / (2 * π)⌋
            have hr0 : r0 ∈ Icc 0 (2 * π) := ⟨by dsimp [r0]; linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.floor_le (s / (2 * π)))],
              by dsimp [r0]; linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.lt_floor_add_one (s / (2 * π)))]⟩
            have hcp : FillingArea.BoundaryGlue.circlePer g s = g r0 := by
              rw [← FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hr0.1 hr0.2]
              simpa [r0, sub_eq_add_neg, mul_comm] using (FillingArea.BoundaryGlue.circlePer_periodic g).int_mul (-⌊s / (2 * π)⌋) s |>.symm
            have hM : FillingArea.BoundaryGlue.circlePer g s ∈ M := by
              rw [hcp]
              obtain ⟨V', ψ', hψ', w, hwW, hw1, hwe⟩ := (hfull ▸ ⟨r0, hr0, rfl⟩ : g r0 ∈ boundary M)
              obtain ⟨U', -, hU'⟩ := hψ'.2.2.2.2.2
              rw [← hwe]; exact (show ψ' w ∈ M ∩ U' by rw [← hU']; exact ⟨w, ⟨hwW, le_of_eq hw1.symm⟩, rfl⟩).1
            rw [← hχ_sum _ hM]; exact Finset.single_le_sum (fun l _ => hχ_nn l _) (Finset.mem_univ k)
          exact (mul_le_mul hχ_le1 (FillingArea.BdryEval.circleDist_le_pi _) (FillingArea.BdryEval.circleDist_nonneg _) zero_le_one).trans (by linarith)
        have hcv_b := FillingArea.GlobalStokes.boundary_chart_integral_eq hac hcd hdb hε₀_pm hθ_d hθ'_c hθ'_sign hspan hH_per hH_int hH_zero
        rw [← hcv_b]
        have hψ_lip_ex : ∃ Kψ : NNReal, LipschitzWith Kψ ψ := by
          have hc1 : FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH 1 (χPull center radius φ χ k k) := hχPull_c1 k
          have hψ0_lip : ∃ K0 : NNReal, LipschitzWith K0 ψ0 := by
            have hd_bd : ∃ L0 : ℝ, 0 ≤ L0 ∧ ∀ x ∈ Icc a b, |FillingArea.GlobalStokesLimit.LocalGreen.pderivH 0 (χPull center radius φ χ k k) (mkP0 x)| ≤ L0 := by
              have hc0 := (hc1.continuousOn_pderivH le_rfl 0).comp (continuous_id.smul continuous_const).continuousOn fun x hx => (hmem_ab x hx).2
              obtain ⟨L0, hL0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc0
              exact ⟨max L0 0, le_max_right _ _, fun x hx =>
                (Real.norm_eq_abs _ ▸ hL0 x hx).trans (le_max_left _ _)⟩
            obtain ⟨L0, hL0_nn, hL0⟩ := hd_bd
            refine ⟨⟨L0, hL0_nn⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
            have hline_lip : ∀ u v, u ∈ Icc a b → v ∈ Icc a b → |ψ0 u - ψ0 v| ≤ L0 * |u - v| := fun u v hu hv => by
              have hhd : ∀ s ∈ Icc a b, HasDerivAt ψ0 (FillingArea.GlobalStokesLimit.LocalGreen.pderivH 0 (χPull center radius φ χ k k) (mkP0 s)) s := fun s hs => by
                obtain ⟨V, f', hVo, hmem, hf', heq⟩ := hc1 (mkP0 s) (hmem_ab s hs).2
                have hline : HasDerivAt mkP0 e0 s := by change HasDerivAt (fun x : ℝ => x • e0) e0 s; simpa using (hasDerivAt_id s).smul_const e0
                have h1 := ((hf'.contDiffAt (hVo.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hline
                rw [FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH.pderivH_eq le_rfl (hmem_ab s hs).2 hVo hmem hf' heq 0]
                exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hline.continuousAt.preimage_mem_nhds (hVo.mem_nhds hmem))
                  fun r hr => heq (mkP0 r) ⟨hr, show 0 ≤ mkP0 r 1 by simp [mkP0, e0]⟩)
              simpa [Real.dist_eq] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
                (fun s hs => (hhd s hs).hasDerivWithinAt) (fun s hs => by simpa [Real.norm_eq_abs] using hL0 s hs) hv hu
            have hcl : ∀ s, ψ0 s = ψ0 (max a (min b s)) := fun s => by
              by_cases hs : s ∈ Icc a b
              · simp [min_eq_right hs.2, max_eq_right hs.1]
              · have hnot : s ∉ Icc c d := fun hm => hs ⟨by linarith [hm.1], by linarith [hm.2]⟩
                have hm_not : max a (min b s) ∉ Icc c d := fun hm => by
                  simp only [mem_Icc, not_and_or, not_le] at hs
                  rcases hs with h | h
                  · have : max a (min b s) = a := by simp [min_eq_right (by linarith : s ≤ b), max_eq_left h.le]
                    rw [this] at hm; linarith [hm.1]
                  · have : max a (min b s) = b := by simp [min_eq_left h.le, max_eq_right (by linarith : a ≤ b)]
                    rw [this] at hm; linarith [hm.2]
                rw [show ψ0 s = 0 from hψ_supp s hnot, show ψ0 (max a (min b s)) = 0 from hψ_supp _ hm_not]
            rw [Real.dist_eq, Real.dist_eq, hcl x, hcl y]
            have hmx : max a (min b x) ∈ Icc a b := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
            have hmy : max a (min b y) ∈ Icc a b := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
            have hcl_l : |max a (min b x) - max a (min b y)| ≤ |x - y| := by
              have h1 : ∀ u v : ℝ, |max a u - max a v| ≤ |u - v| := fun u v => by
                rw [abs_le]; rcases le_total a u with h | h <;> rcases le_total a v with h' | h' <;>
                  simp only [max_eq_left, max_eq_right, h, h'] <;>
                  exact ⟨by linarith [neg_le_abs (u - v), abs_nonneg (u - v)], by linarith [le_abs_self (u - v), abs_nonneg (u - v)]⟩
              have h2 : |min b x - min b y| ≤ |x - y| := by
                rw [abs_le]; rcases le_total b x with h | h <;> rcases le_total b y with h' | h' <;>
                  simp only [min_eq_left, min_eq_right, h, h'] <;>
                  exact ⟨by linarith [neg_le_abs (x - y), abs_nonneg (x - y)], by linarith [le_abs_self (x - y), abs_nonneg (x - y)]⟩
              exact (h1 _ _).trans h2
            exact (hline_lip _ _ hmx hmy).trans (mul_le_mul_of_nonneg_left hcl_l hL0_nn)
          obtain ⟨K0, hK0⟩ := hψ0_lip
          obtain ⟨MFb, hMFb⟩ := isCompact_Icc.exists_bound_of_continuousOn
            ((hF_lip k i).continuous.comp (continuous_id.smul continuous_const : Continuous mkP0)).continuousOn
          set M' := max MFb 0
          refine ⟨⟨(K0 : ℝ) * M' + (K k : ℝ), by positivity⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
          rw [Real.dist_eq, Real.dist_eq]
          have hFx_bd : ∀ s, |ψ0 s * F k i (mkP0 s) - ψ0 y * F k i (mkP0 y)| ≤ ((K0 : ℝ) * M' + (K k : ℝ)) * |s - y| := fun s => by
            by_cases hyI : y ∈ Icc a b
            · have hFy : |F k i (mkP0 y)| ≤ M' := by
                have hb : ‖(F k i ∘ mkP0) y‖ ≤ MFb := hMFb y hyI
                rw [Function.comp_apply, Real.norm_eq_abs] at hb
                exact hb.trans (le_max_left _ _)
              have hψs_bd : |ψ0 s| ≤ 1 := by
                have := hχPull_bd k (mkP0 s); rw [abs_of_nonneg this.1]; exact this.2
              calc |ψ0 s * F k i (mkP0 s) - ψ0 y * F k i (mkP0 y)|
                  = |(ψ0 s - ψ0 y) * F k i (mkP0 y) + ψ0 s * (F k i (mkP0 s) - F k i (mkP0 y))| := by congr 1; ring
                _ ≤ |ψ0 s - ψ0 y| * |F k i (mkP0 y)| + |ψ0 s| * |F k i (mkP0 s) - F k i (mkP0 y)| :=
                    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
                _ ≤ ((K0 : ℝ) * |s - y|) * M' + 1 * ((K k : ℝ) * |s - y|) := by
                    gcongr
                    · simpa [Real.dist_eq] using hK0.dist_le_mul s y
                    · have := (hF_lip k i).dist_le_mul (mkP0 s) (mkP0 y)
                      rw [Real.dist_eq, dist_eq_norm, show mkP0 s - mkP0 y = (s - y) • e0 by
                        ext j; fin_cases j <;> simp [mkP0, e0], norm_smul, show ‖(e0 : Plane)‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs] at this
                      exact this
                _ = ((K0 : ℝ) * M' + (K k : ℝ)) * |s - y| := by ring
            · by_cases hsI : s ∈ Icc a b
              · rw [abs_sub_comm (ψ0 s * _), abs_sub_comm s y]
                have hFs : |F k i (mkP0 s)| ≤ M' := by
                  have hb : ‖(F k i ∘ mkP0) s‖ ≤ MFb := hMFb s hsI
                  rw [Function.comp_apply, Real.norm_eq_abs] at hb
                  exact hb.trans (le_max_left _ _)
                have hψy_bd : |ψ0 y| ≤ 1 := by
                  have := hχPull_bd k (mkP0 y); rw [abs_of_nonneg this.1]; exact this.2
                calc |ψ0 y * F k i (mkP0 y) - ψ0 s * F k i (mkP0 s)|
                    = |(ψ0 y - ψ0 s) * F k i (mkP0 s) + ψ0 y * (F k i (mkP0 y) - F k i (mkP0 s))| := by congr 1; ring
                  _ ≤ |ψ0 y - ψ0 s| * |F k i (mkP0 s)| + |ψ0 y| * |F k i (mkP0 y) - F k i (mkP0 s)| :=
                      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
                  _ ≤ ((K0 : ℝ) * |y - s|) * M' + 1 * ((K k : ℝ) * |y - s|) := by
                      gcongr
                      · simpa [Real.dist_eq] using hK0.dist_le_mul y s
                      · have := (hF_lip k i).dist_le_mul (mkP0 y) (mkP0 s)
                        rw [Real.dist_eq, dist_eq_norm, show mkP0 y - mkP0 s = (y - s) • e0 by
                          ext j; fin_cases j <;> simp [mkP0, e0], norm_smul, show ‖(e0 : Plane)‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs] at this
                        exact this
                  _ = ((K0 : ℝ) * M' + (K k : ℝ)) * |y - s| := by ring
              · rw [show ψ0 s = 0 from hψ_supp s fun hm => hsI ⟨by linarith [hm.1], by linarith [hm.2]⟩,
                  show ψ0 y = 0 from hψ_supp y fun hm => hyI ⟨by linarith [hm.1], by linarith [hm.2]⟩]
                simp; positivity
          exact hFx_bd x
        obtain ⟨Kψ, hKψ⟩ := hψ_lip_ex
        let gε : ℝ → ℝ → ℝ := fun δ x => FillingArea.Mollify.mollify ρ (F k (nxt i)) δ (mkP0 x)
        let g0 : ℝ → ℝ := fun x => F k (nxt i) (mkP0 x)
        have hg0_lip : LipschitzWith (K k) g0 := LipschitzWith.of_dist_le_mul fun x y => by
          have h := (hF_lip k (nxt i)).dist_le_mul (mkP0 x) (mkP0 y)
          rw [dist_eq_norm (mkP0 x) (mkP0 y), show mkP0 x - mkP0 y = (x - y) • e0 by ext j; fin_cases j <;> simp [mkP0, e0],
            norm_smul, show ‖(e0 : Plane)‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs] at h
          simpa [g0, Real.dist_eq] using h
        have hg0_deriv : ∀ᵐ x : ℝ ∂volume, HasDerivAt g0 (if x ∈ Icc a b then g1' x else deriv g0 x) x := by
          have hbad : volume {x : ℝ | x ∈ Icc a b ∧ ∃ z : ℤ, θ x - t (nxt i) = (z : ℝ) * π} = 0 := by
            have hcnt : {x : ℝ | x ∈ Icc a b ∧ ∃ z : ℤ, θ x - t (nxt i) = (z : ℝ) * π}.Countable := by
              have hinj : Function.Injective (fun x : ↥{x : ℝ | x ∈ Icc a b ∧ ∃ z : ℤ, θ x - t (nxt i) = (z : ℝ) * π} => x.property.2.choose) :=
                fun x y hxy => Subtype.ext (hθ_inj x.property.1 y.property.1 (by
                  have hx' := x.property.2.choose_spec; have hy' := y.property.2.choose_spec
                  have : θ x.val - t (nxt i) = θ y.val - t (nxt i) := by
                    dsimp only at hxy; rw [hx', hy', hxy]
                  linarith))
              exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)
            exact hcnt.measure_zero volume
          have hend : volume ({a, b} : Set ℝ) = 0 := by
            change volume ({a} ∪ {b} : Set ℝ) = 0
            exact measure_union_null (by simp) (by simp)
          filter_upwards [compl_mem_ae_iff.mpr hbad, compl_mem_ae_iff.mpr hend, hg0_lip.ae_differentiableAt] with x hx hne_ab hdx
          by_cases hxI : x ∈ Ioo a b
          · rw [if_pos (Ioo_subset_Icc_self hxI)]
            have hne : ∀ z : ℤ, θ x - t (nxt i) ≠ (z : ℝ) * π := fun z hz => hx ⟨Ioo_subset_Icc_self hxI, z, hz⟩
            have hd_c := (FillingArea.BdryEval.hasDerivAt_circleDist hne).comp x ((hθ_d x (Ioo_subset_Icc_self hxI)).sub_const (t (nxt i)))
            have hev : g0 =ᶠ[𝓝 x] fun r => FillingArea.BdryEval.circleDist (θ r - t (nxt i)) :=
              Filter.eventually_of_mem (Ioo_mem_nhds hxI.1 hxI.2) fun r hr => hF_bd_eq (nxt i) r (Ioo_subset_Icc_self hr)
            exact hd_c.congr_of_eventuallyEq hev
          · have hnotC : x ∉ Icc a b := fun hxC => by
              simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne_ab
              exact hxI ⟨lt_of_le_of_ne hxC.1 (Ne.symm (show x ≠ a from hne_ab.1)), lt_of_le_of_ne hxC.2 hne_ab.2⟩
            rw [if_neg hnotC]; exact hdx.hasDerivAt
        have h_ibp := FillingArea.GlobalStokesLimit.tendsto_integral_mul_deriv_of_tendsto_uniform hac hcd hdb
          hKψ (fun x hx => by simp [ψ, ψ0, hψ_supp x hx]) hg0_lip hg0_deriv
          (Eventually.mono self_mem_nhdsWithin fun δ hδ =>
            ((FillingArea.Mollify.contDiff_two_mollify hρ_sm hρ_cs (hF_lip k (nxt i)).continuous hδ).of_le (by norm_num)).comp
              (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e0).contDiff)
          (squeeze_zero' (Eventually.of_forall fun _ => Real.sSup_nonneg fun _ ⟨_, _, hy⟩ => hy ▸ abs_nonneg _)
            (Eventually.mono self_mem_nhdsWithin fun δ hδ => csSup_le ⟨_, ⟨a, ⟨le_rfl, by linarith⟩, rfl⟩⟩ fun _ ⟨s, _, hy⟩ => by
              rw [← hy]; exact FillingArea.Mollify.mollify_sub_le hρ_nn hρ_supp hρ_int hρ_sm.continuous hρ_cs (hF_lip k (nxt i)) hδ (mkP0 s))
            (by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul (3 * (K k : ℝ))))
        -- Rewrite target integral `∫ a..b, ψ x * g' x = ∫ a..b, H (θ x) * θ' x`!
        have htarget : ∫ x in a..b, ψ x * (if x ∈ Icc a b then g1' x else deriv g0 x) = ∫ x in a..b, H (θ x) * θ' x := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [uIcc_of_le (by linarith)] at hx
          rw [if_pos hx]; dsimp only [ψ, ψ0, g1', H]
          rw [show χPull center radius φ χ k k (mkP0 x) = χ k (FillingArea.BoundaryGlue.circlePer g (θ x)) by
            have hm_b : mkP0 x ∈ ball (center k) (radius k) ∩ upperHalf :=
              ⟨closedBall_subset_ball (by linarith [hpos k]) (hmem_ab x hx).1, (hmem_ab x hx).2⟩
            simp only [χPull, hm_b, if_pos, and_self]
            have hm := hmatch k hck x (by dsimp [a, b] at hx; exact ⟨by linarith [hx.1, hpos k], by linarith [hx.2, hpos k]⟩)
            rw [hεk_eq] at hm; rw [hm]]
          rw [hF_bd_eq i x hx, hderiv_eq]; ring
        rw [htarget] at h_ibp
        -- Connect `h_ibp` to the original RHS integral (difference is `O(δ) → 0`!).
        have h_diff_0 : Tendsto (fun δ : ℝ =>
            (∫ x : ℝ, ψ0 x * FillingArea.Mollify.mollify ρ (F k i) δ (mkP0 x) *
              FillingArea.GlobalStokesLimit.LocalGreen.pderivH 0 (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ) (mkP0 x)) -
            ∫ x in a..b, ψ x * deriv (gε δ) x) (𝓝[>] 0) (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun δ => (b - a) * (3 * (K k : ℝ) * (K k : ℝ)) * δ) ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
            have hcut : ∫ x : ℝ, ψ0 x * FillingArea.Mollify.mollify ρ (F k i) δ (mkP0 x) *
                FillingArea.GlobalStokesLimit.LocalGreen.pderivH 0 (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ) (mkP0 x) =
                ∫ x in a..b, ψ0 x * FillingArea.Mollify.mollify ρ (F k i) δ (mkP0 x) * deriv (gε δ) x := by
              rw [intervalIntegral.integral_of_le (by linarith)]; symm
              refine (setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_).trans
                (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
                  have hnot : x ∉ Icc c d := fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
                  simp [ψ0, hψ_supp x hnot])
              have hm2 := FillingArea.Mollify.contDiff_two_mollify hρ_sm hρ_cs (hF_lip k (nxt i)).continuous hδ
              have hpd := FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH.pderivH_eq le_rfl (show 0 ≤ mkP0 x 1 by simp [mkP0, e0])
                isOpen_univ (mem_univ _) (hm2.of_le (by norm_num)).contDiffOn (fun _ _ => rfl) 0
              have hdg : deriv (gε δ) x = fderiv ℝ (FillingArea.Mollify.mollify ρ (F k (nxt i)) δ) (mkP0 x) e0 :=
                ((hm2.differentiable (by norm_num) (mkP0 x)).hasFDerivAt.comp_hasDerivAt x
                  (by change HasDerivAt (fun r : ℝ => r • e0) e0 x; simpa using (hasDerivAt_id x).smul_const e0)).deriv
              rw [hpd, hdg]; rfl
            rw [hcut]
            have hml2 := FillingArea.Mollify.lipschitzWith_mollify (ε := δ) hρ_nn hρ_int hρ_sm.continuous hρ_cs (hF_lip k (nxt i))
            have hd_gε_lip : ∀ x, |deriv (gε δ) x| ≤ (K k : ℝ) := fun x => by
              have h1 : LipschitzWith (K k) (gε δ) := LipschitzWith.of_dist_le_mul fun u v => by
                have h := hml2.dist_le_mul (mkP0 u) (mkP0 v)
                rw [dist_eq_norm (mkP0 u) (mkP0 v), show mkP0 u - mkP0 v = (u - v) • e0 by ext j; fin_cases j <;> simp [mkP0, e0],
                  norm_smul, show ‖(e0 : Plane)‖ = 1 by simp [e0], mul_one, Real.norm_eq_abs] at h
                simpa [gε, Real.dist_eq] using h
              simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz h1
            have hm2 := FillingArea.Mollify.contDiff_two_mollify hρ_sm hρ_cs (hF_lip k (nxt i)).continuous hδ
            have hm1 := FillingArea.Mollify.contDiff_two_mollify hρ_sm hρ_cs (hF_lip k i).continuous hδ
            have hi1 : IntervalIntegrable (fun x => ψ0 x * FillingArea.Mollify.mollify ρ (F k i) δ (mkP0 x) * deriv (gε δ) x) volume a b := by
              have hcψ0 : ContinuousOn ψ0 (Icc a b) := (hχPull_c1 k).continuousOn.comp (continuous_id.smul continuous_const).continuousOn
                fun x hx => (hmem_ab x hx).2
              have hcg : Continuous (deriv (gε δ)) :=
                ((hm2.of_le (by norm_num)).comp (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e0).contDiff).continuous_deriv le_rfl
              exact ((hcψ0.mul (hm1.continuous.comp (continuous_id.smul continuous_const)).continuousOn).mul hcg.continuousOn).intervalIntegrable_of_Icc (by linarith)
            have hi2 : IntervalIntegrable (fun x => ψ x * deriv (gε δ) x) volume a b :=
              (hKψ.continuous.mul (((hm2.of_le (by norm_num)).comp
                (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e0).contDiff).continuous_deriv le_rfl)).intervalIntegrable _ _
            rw [← intervalIntegral.integral_sub hi1 hi2]
            calc ‖∫ x in a..b, (ψ0 x * FillingArea.Mollify.mollify ρ (F k i) δ (mkP0 x) * deriv (gε δ) x - ψ x * deriv (gε δ) x)‖
                ≤ ∫ x in a..b, ‖ψ0 x * (FillingArea.Mollify.mollify ρ (F k i) δ (mkP0 x) - F k i (mkP0 x)) * deriv (gε δ) x‖ := by
                    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
                    refine intervalIntegral.integral_congr fun x _ => ?_; dsimp only [ψ]; congr 1; ring
              _ ≤ ∫ _ in a..b, (3 * (K k : ℝ) * δ * (K k : ℝ)) := by
                    refine intervalIntegral.integral_mono_on (by linarith)
                      ((hi1.sub hi2).norm.congr fun x _ => by dsimp only [ψ]; congr 1; ring)
                      intervalIntegrable_const fun x _ => ?_
                    rw [Real.norm_eq_abs, abs_mul, abs_mul]
                    have hψ0_1 : |ψ0 x| ≤ 1 := by have := hχPull_bd k (mkP0 x); rw [abs_of_nonneg this.1]; exact this.2
                    calc |ψ0 x| * |FillingArea.Mollify.mollify ρ (F k i) δ (mkP0 x) - F k i (mkP0 x)| * |deriv (gε δ) x|
                        ≤ 1 * (3 * (K k : ℝ) * δ) * (K k : ℝ) :=
                          mul_le_mul (mul_le_mul hψ0_1
                            (FillingArea.Mollify.mollify_sub_le hρ_nn hρ_supp hρ_int hρ_sm.continuous hρ_cs (hF_lip k i) hδ (mkP0 x))
                            (abs_nonneg _) zero_le_one) (hd_gε_lip x) (abs_nonneg _) (by positivity)
                      _ = 3 * (K k : ℝ) * δ * (K k : ℝ) := by ring
              _ = (b - a) * (3 * (K k : ℝ) * (K k : ℝ)) * δ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          · have ht0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
            simpa using ht0.const_mul ((b - a) * (3 * (K k : ℝ) * (K k : ℝ)))
        have hsum_t := h_diff_0.add h_ibp
        rw [zero_add] at hsum_t
        exact hsum_t.congr fun δ => sub_add_cancel _ _
      · rw [if_neg hck]
        have hgt := ((hcase k).resolve_right (fun ⟨h0, _⟩ => hck h0))
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun δ => ?_)
        symm; refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
        have hnot : mkP0 x ∉ ball (center k) (radius k) := fun hm => by
          have hd := (PiLp.norm_apply_le (mkP0 x - center k) 1).trans_lt (by simpa [mem_ball, dist_eq_norm] using hm)
          simp only [PiLp.sub_apply, mkP0, e0, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, zero_sub, Real.norm_eq_abs, abs_neg] at hd
          exact not_le_of_gt (by simpa [abs_of_pos hgt.1] using hd) hgt.2
        simp [χPull, hnot]
    exact tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ))
      (h_lhs_tend.congr' (Eventually.mono (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) fun δ hδ => hgreen δ hδ))
      h_rhs_tend
  -- Step 2: Sum over `k`, cancel cross-terms via `disjoint_transition_cover`, and sum over `i` via `boundary_sum_eval`!
  let Ej : Fin m → Set (EuclideanSpace ℝ (Fin N)) := fun j =>
    (M ∩ U j) \ ⋃ (l : Fin m) (_ : l < j), (M ∩ U l)
  have hEj_m : ∀ j, MeasurableSet (Ej j) := fun j =>
    (hcomp.isClosed.measurableSet.inter (hUo j).measurableSet).diff
      (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
        hcomp.isClosed.measurableSet.inter (hUo l).measurableSet)
  have hEj_disj : Pairwise (Function.onFun Disjoint Ej) := fun l j hlj => by
    rcases lt_or_gt_of_ne hlj with hlt | hgt
    · exact Set.disjoint_left.mpr fun q hql hqj => hqj.2 (mem_biUnion hlt hql.1)
    · exact Set.disjoint_left.mpr fun q hql hqj => hql.2 (mem_biUnion hgt hqj.1)
  have hEj_sub : ∀ j, Ej j ⊆ M ∩ U j := fun _ => sdiff_subset
  have hMU_union : ∀ k, M ∩ U k = ⋃ j : Fin m, (M ∩ U k) ∩ Ej j := fun k => by
    ext q; constructor
    · intro hq
      have hex : ∃ a : ℕ, ∃ ha : a < m, q ∈ M ∩ U ⟨a, ha⟩ := ⟨k.val, k.isLt, hq⟩
      let a0 := Nat.find hex; have ha0 := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨⟨a0, ha0.1⟩, hq, ha0.2, fun hm => ?_⟩
      obtain ⟨l, hl, hql⟩ := mem_iUnion₂.mp hm; exact Nat.find_min hex hl ⟨l.isLt, hql⟩
    · intro hq; obtain ⟨j, hj⟩ := mem_iUnion.mp hq; exact hj.1
  let Fkj : Fin m → Fin m → Set Plane := fun k j => (ball (center k) (radius k) ∩ upperHalf) ∩ φ k ⁻¹' Ej j
  let Gjk : Fin m → Fin m → Set Plane := fun j k => (ball (center j) (radius j) ∩ upperHalf) ∩ φ j ⁻¹' ((M ∩ U k) ∩ Ej j)
  have hFkj_m : ∀ k j, MeasurableSet (Fkj k j) := fun k j => by
    have hm_W : MeasurableSet (ball (center k) (radius k) ∩ upperHalf) :=
      isOpen_ball.measurableSet.inter measurableSet_upperHalf'
    have himg_e : Subtype.val '' (((ball (center k) (radius k) ∩ upperHalf).domRestrict (φ k)) ⁻¹' Ej j) = Fkj k j := by
      ext u; exact ⟨by rintro ⟨⟨v, hv⟩, h, rfl⟩; exact ⟨hv, h⟩, by rintro ⟨hu, h⟩; exact ⟨⟨u, hu⟩, h, rfl⟩⟩
    rw [← himg_e]
    exact (MeasurableEmbedding.subtype_coe hm_W).measurableSet_image.mpr
      ((hEj_m j).preimage (hch k).2.2.2.2.1.continuous.measurable)
  have hGjk_m : ∀ j k, MeasurableSet (Gjk j k) := fun j k => by
    have hm_W : MeasurableSet (ball (center j) (radius j) ∩ upperHalf) :=
      isOpen_ball.measurableSet.inter measurableSet_upperHalf'
    have himg_e : Subtype.val '' (((ball (center j) (radius j) ∩ upperHalf).domRestrict (φ j)) ⁻¹' ((M ∩ U k) ∩ Ej j)) = Gjk j k := by
      ext v; exact ⟨by rintro ⟨⟨u, hu⟩, h, rfl⟩; exact ⟨hu, h⟩, by rintro ⟨hv, h⟩; exact ⟨⟨v, hv⟩, h, rfl⟩⟩
    rw [← himg_e]
    exact (MeasurableEmbedding.subtype_coe hm_W).measurableSet_image.mpr
      (((hcomp.isClosed.measurableSet.inter (hUo k).measurableSet).inter (hEj_m j)).preimage (hch j).2.2.2.2.1.continuous.measurable)
  have hFkj_disj : ∀ k, Pairwise (Function.onFun Disjoint (Fkj k)) := fun k l j hlj =>
    Set.disjoint_left.mpr fun u hul huj => Set.disjoint_left.mp (hEj_disj hlj) hul.2 huj.2
  have hFkj_union : ∀ k, (⋃ j : Fin m, Fkj k j) = ball (center k) (radius k) ∩ upperHalf := fun k => by
    ext u; constructor
    · intro hu; obtain ⟨j, hj⟩ := mem_iUnion.mp hu; exact hj.1
    · intro hu; obtain ⟨j, hj⟩ := mem_iUnion.mp ((hMU_union k) ▸ (himg k ▸ ⟨u, hu, rfl⟩ : φ k u ∈ M ∩ U k))
      exact mem_iUnion.mpr ⟨j, hu, hj.2⟩
  have hGjk_img : ∀ j k, φ j '' Gjk j k = (M ∩ U k) ∩ Ej j := fun j k => by
    ext q; exact ⟨by rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv, fun ⟨hMU, hEj⟩ => by
      obtain ⟨v, hv, rfl⟩ := (himg j).symm ▸ hEj_sub j hEj; exact ⟨v, ⟨hv, hMU, hEj⟩, rfl⟩⟩
  have h_cross_int : ∀ k i, IntegrableOn (fun u => f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u)
      (ball (center k) (radius k) ∩ upperHalf) volume := fun k i => by
    let Kk_set := closedBall (center k) (radius k / 3) ∩ upperHalf
    have hKk_comp : IsCompact Kk_set := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    have hc0 := ((hχPull_c1 k).continuousOn_pderivH le_rfl 0).mono (show Kk_set ⊆ upperHalf from fun _ h => h.2)
    have hc1 := ((hχPull_c1 k).continuousOn_pderivH le_rfl 1).mono (show Kk_set ⊆ upperHalf from fun _ h => h.2)
    obtain ⟨D0, hD0⟩ := hKk_comp.exists_bound_of_continuousOn hc0
    obtain ⟨D1, hD1⟩ := hKk_comp.exists_bound_of_continuousOn hc1
    set D := max (max D0 D1) 0
    obtain ⟨MF, hMF⟩ := hKk_comp.exists_bound_of_continuousOn (hF_lip k i).continuous.continuousOn
    set MF' := max MF 0
    have hm_W : MeasurableSet (ball (center k) (radius k) ∩ upperHalf) :=
      isOpen_ball.measurableSet.inter measurableSet_upperHalf'
    have hm_j : Measurable (jac2 (χPull center radius φ χ k k) (F k (nxt i))) := by
      unfold jac2
      exact (((ContinuousLinearMap.apply ℝ ℝ e0).continuous.measurable.comp (measurable_fderiv ℝ (χPull center radius φ χ k k))).mul
        ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.measurable.comp (measurable_fderiv ℝ (F k (nxt i))))).sub
        (((ContinuousLinearMap.apply ℝ ℝ e1).continuous.measurable.comp (measurable_fderiv ℝ (χPull center radius φ χ k k))).mul
        ((ContinuousLinearMap.apply ℝ ℝ e0).continuous.measurable.comp (measurable_fderiv ℝ (F k (nxt i)))))
    have hI_F : IntegrableOn (fun u => F k i u * jac2 (χPull center radius φ χ k k) (F k (nxt i)) u)
        (ball (center k) (radius k) ∩ upperHalf) volume := by
      refine (integrable_indicator_iff hm_W).mp ?_
      refine ((integrableOn_const (C := 2 * MF' * D * (K k : ℝ)) (hs := hKk_comp.measure_lt_top.ne)).integrable_indicator
        (measurableSet_closedBall.inter measurableSet_upperHalf')).mono'
        ((aestronglyMeasurable_indicator_iff hm_W).mpr (((hF_lip k i).continuous.measurable.mul hm_j).aestronglyMeasurable.restrict)) ?_
      filter_upwards [compl_mem_ae_iff.mpr plane_line_null] with u hu
      by_cases hW : u ∈ ball (center k) (radius k) ∩ upperHalf
      · have hu1 : 0 < u 1 := lt_of_le_of_ne hW.2 (Ne.symm hu)
        by_cases hC : u ∈ closedBall (center k) (radius k / 3)
        · rw [Set.indicator_of_mem hW, Set.indicator_of_mem (show u ∈ Kk_set from ⟨hC, hW.2⟩), Real.norm_eq_abs, abs_mul]
          have h0 : |F k i u| ≤ MF' := (Real.norm_eq_abs _ ▸ hMF u ⟨hC, hW.2⟩).trans (le_max_left _ _)
          have hpd : ∀ l : Fin 2, fderiv ℝ (χPull center radius φ χ k k) u (EuclideanSpace.single l 1) =
              FillingArea.GlobalStokesLimit.LocalGreen.pderivH l (χPull center radius φ χ k k) u := fun l => by
            obtain ⟨V, f', hVo, huV, hf', heq⟩ := hchi_loc_self k u hW.2
            have hfd := ((hf'.contDiffAt (hVo.mem_nhds huV)).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
              (Filter.eventually_of_mem ((hVo.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds ⟨huV, hu1⟩)
                fun w ⟨hwV, hw1⟩ => heq w ⟨hwV, show 0 ≤ w 1 from hw1.le⟩)
            rw [hfd.fderiv, FillingArea.GlobalStokesLimit.LocalGreen.LocalContDiffH.pderivH_eq le_rfl hW.2 hVo huV (hf'.of_le (by simp)) heq l]
          have hd0 : |fderiv ℝ (χPull center radius φ χ k k) u e0| ≤ D := by
            have := hpd 0; rw [show (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane) = e0 from rfl] at this
            rw [this]; exact (Real.norm_eq_abs _ ▸ hD0 u ⟨hC, hW.2⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
          have hd1 : |fderiv ℝ (χPull center radius φ χ k k) u e1| ≤ D := by
            have := hpd 1; rw [show (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Plane) = e1 from rfl] at this
            rw [this]; exact (Real.norm_eq_abs _ ▸ hD1 u ⟨hC, hW.2⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
          have hbl : ∀ l : Fin 2, |fderiv ℝ (F k (nxt i)) u (EuclideanSpace.single l 1)| ≤ (K k : ℝ) := fun l => by
            have h1 := (fderiv ℝ (F k (nxt i)) u).le_opNorm (EuclideanSpace.single l 1)
            have h2 : ‖fderiv ℝ (F k (nxt i)) u‖ ≤ (K k : ℝ) := norm_fderiv_le_of_lipschitz ℝ (hF_lip k (nxt i))
            rw [show ‖(EuclideanSpace.single l (1 : ℝ) : Plane)‖ = 1 by simp, mul_one] at h1
            exact (Real.norm_eq_abs _ ▸ h1).trans h2
          calc |F k i u| * |jac2 (χPull center radius φ χ k k) (F k (nxt i)) u|
              ≤ MF' * (|fderiv ℝ (χPull center radius φ χ k k) u e0| * |fderiv ℝ (F k (nxt i)) u e1| +
                       |fderiv ℝ (χPull center radius φ χ k k) u e1| * |fderiv ℝ (F k (nxt i)) u e0|) :=
                mul_le_mul h0 (by dsimp only [jac2]; exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul]))
                  (abs_nonneg _) (le_max_right _ _)
            _ ≤ MF' * (D * (K k : ℝ) + D * (K k : ℝ)) := by gcongr; exact hbl 1; exact hbl 0
            _ = 2 * MF' * D * (K k : ℝ) := by ring
        · rw [Set.indicator_of_mem hW, Set.indicator_of_notMem (fun hm : u ∈ Kk_set => hC hm.1)]
          have hfz : fderiv ℝ (χPull center radius φ χ k k) u = 0 :=
            ((hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isClosed_closedBall.isOpen_compl.inter
                (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds ⟨hC, hu1⟩)
                fun w ⟨hwc, hw1⟩ => hχPull_zero k w (show 0 ≤ w 1 from hw1.le) hwc)).fderiv
          simp [jac2, hfz]
      · rw [Set.indicator_of_notMem hW, Set.indicator_of_notMem (fun hm : u ∈ Kk_set => hW ⟨closedBall_subset_ball (by linarith [hpos k]) hm.1, hm.2⟩)]; simp
    refine hI_F.congr_fun_ae ?_
    filter_upwards [ae_pos_coord1' isOpen_ball.measurableSet] with u hu1
    by_cases hC : u ∈ closedBall (center k) (radius k / 3)
    · have ho : ball (center k) (radius k / 2) ∩ {w : Plane | 0 < w 1} ∈ 𝓝 u :=
        (isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds
          ⟨closedBall_subset_ball (by linarith [hpos k]) hC, hu1⟩
      have e1 : F k i u = f k i u := hF_eq k i u ⟨closedBall_subset_closedBall (by linarith [hpos k]) hC, hu1.le⟩
      have e2 : fderiv ℝ (F k (nxt i)) u = fderiv ℝ (f k (nxt i)) u :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ho fun w ⟨hwB, hw1⟩ => hF_eq k (nxt i) w ⟨ball_subset_closedBall hwB, show 0 ≤ w 1 from hw1.le⟩)
      simp [jac2, e1, e2]
    · have hfz : fderiv ℝ (χPull center radius φ χ k k) u = 0 :=
        ((hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_closedBall.isOpen_compl.inter
            (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds ⟨hC, hu1⟩)
            fun w ⟨hwc, hw1⟩ => hχPull_zero k w (show 0 ≤ w 1 from hw1.le) hwc)).fderiv
      simp [jac2, hfz]
  have h_main_int : ∀ k i, IntegrableOn (fun u => χ k (φ k u) * jac2 (f k i) (f k (nxt i)) u)
      (ball (center k) (radius k) ∩ upperHalf) volume := fun k i => by
    let Kk_set := closedBall (center k) (radius k / 3) ∩ upperHalf
    have hKk_comp : IsCompact Kk_set := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    have hm_W : MeasurableSet (ball (center k) (radius k) ∩ upperHalf) :=
      isOpen_ball.measurableSet.inter measurableSet_upperHalf'
    have hm_j : Measurable (jac2 (F k i) (F k (nxt i))) := by
      unfold jac2
      exact (((ContinuousLinearMap.apply ℝ ℝ e0).continuous.measurable.comp (measurable_fderiv ℝ (F k i))).mul
        ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.measurable.comp (measurable_fderiv ℝ (F k (nxt i))))).sub
        (((ContinuousLinearMap.apply ℝ ℝ e1).continuous.measurable.comp (measurable_fderiv ℝ (F k i))).mul
        ((ContinuousLinearMap.apply ℝ ℝ e0).continuous.measurable.comp (measurable_fderiv ℝ (F k (nxt i)))))
    have hI_F : IntegrableOn (fun u => χPull center radius φ χ k k u * jac2 (F k i) (F k (nxt i)) u)
        (ball (center k) (radius k) ∩ upperHalf) volume := by
      refine (integrable_indicator_iff hm_W).mp ?_
      refine ((integrableOn_const (C := 2 * (K k : ℝ) ^ 2) (hs := hKk_comp.measure_lt_top.ne)).integrable_indicator
        (measurableSet_closedBall.inter measurableSet_upperHalf')).mono'
        ((aestronglyMeasurable_indicator_iff hm_W).mpr
          ((((hχPull_c1 k).continuousOn.mono (show ball (center k) (radius k) ∩ upperHalf ⊆ upperHalf from fun _ h => h.2)).aestronglyMeasurable hm_W).mul hm_j.aestronglyMeasurable.restrict)) ?_
      filter_upwards with u
      by_cases hW : u ∈ ball (center k) (radius k) ∩ upperHalf
      · by_cases hC : u ∈ closedBall (center k) (radius k / 3)
        · rw [Set.indicator_of_mem hW, Set.indicator_of_mem (show u ∈ Kk_set from ⟨hC, hW.2⟩), Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hχPull_bd k u).1]
          have hbl : ∀ j l : Fin 2, |fderiv ℝ (F k (if j = 0 then i else nxt i)) u (EuclideanSpace.single l 1)| ≤ (K k : ℝ) := fun j l => by
            have h1 := (fderiv ℝ (F k (if j = 0 then i else nxt i)) u).le_opNorm (EuclideanSpace.single l 1)
            have h2 : ‖fderiv ℝ (F k (if j = 0 then i else nxt i)) u‖ ≤ (K k : ℝ) := norm_fderiv_le_of_lipschitz ℝ (hF_lip k (if j = 0 then i else nxt i))
            rw [show ‖(EuclideanSpace.single l (1 : ℝ) : Plane)‖ = 1 by simp, mul_one] at h1
            exact (Real.norm_eq_abs _ ▸ h1).trans h2
          calc χPull center radius φ χ k k u * |jac2 (F k i) (F k (nxt i)) u|
              ≤ 1 * (|fderiv ℝ (F k i) u e0| * |fderiv ℝ (F k (nxt i)) u e1| +
                     |fderiv ℝ (F k i) u e1| * |fderiv ℝ (F k (nxt i)) u e0|) :=
                mul_le_mul (hχPull_bd k u).2 (by dsimp only [jac2]; exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul]))
                  (abs_nonneg _) zero_le_one
            _ ≤ 1 * ((K k : ℝ) * (K k : ℝ) + (K k : ℝ) * (K k : ℝ)) := by
                have h00 : |fderiv ℝ (F k i) u e0| ≤ (K k : ℝ) := by simpa [e0] using hbl 0 0
                have h11 : |fderiv ℝ (F k (nxt i)) u e1| ≤ (K k : ℝ) := by simpa [e1] using hbl 1 1
                have h01 : |fderiv ℝ (F k i) u e1| ≤ (K k : ℝ) := by simpa [e1] using hbl 0 1
                have h10 : |fderiv ℝ (F k (nxt i)) u e0| ≤ (K k : ℝ) := by simpa [e0] using hbl 1 0
                have hKnn : 0 ≤ (K k : ℝ) := (K k).coe_nonneg
                rw [one_mul, one_mul]
                exact add_le_add (mul_le_mul h00 h11 (abs_nonneg _) hKnn) (mul_le_mul h01 h10 (abs_nonneg _) hKnn)
            _ = 2 * (K k : ℝ) ^ 2 := by ring
        · rw [Set.indicator_of_mem hW, Set.indicator_of_notMem (fun hm : u ∈ Kk_set => hC hm.1), hχPull_zero k u hW.2 hC]; simp
      · rw [Set.indicator_of_notMem hW, Set.indicator_of_notMem (fun hm : u ∈ Kk_set => hW ⟨closedBall_subset_ball (by linarith [hpos k]) hm.1, hm.2⟩)]; simp
    refine hI_F.congr_fun_ae ?_
    filter_upwards [ae_pos_coord1' isOpen_ball.measurableSet, ae_restrict_mem hm_W] with u hu1 huW
    by_cases hC : u ∈ closedBall (center k) (radius k / 3)
    · have ho : ball (center k) (radius k / 2) ∩ {w : Plane | 0 < w 1} ∈ 𝓝 u :=
        (isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds
          ⟨closedBall_subset_ball (by linarith [hpos k]) hC, hu1⟩
      have e1 : fderiv ℝ (F k i) u = fderiv ℝ (f k i) u :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ho fun w ⟨hwB, hw1⟩ => hF_eq k i w ⟨ball_subset_closedBall hwB, show 0 ≤ w 1 from hw1.le⟩)
      have e2 : fderiv ℝ (F k (nxt i)) u = fderiv ℝ (f k (nxt i)) u :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ho fun w ⟨hwB, hw1⟩ => hF_eq k (nxt i) w ⟨ball_subset_closedBall hwB, show 0 ≤ w 1 from hw1.le⟩)
      simp [χPull, huW.1, huW.2, jac2, e1, e2]
    · simp [hχPull_zero k u huW.2 hC, hχ_supp k (φ k u) fun ⟨v, hv, hve⟩ => hC ((hch k).2.2.2.1
        ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩ huW hve ▸ hv.1)]
  have hcross_zero : ∀ i : Fin (2 * n),
      ∑ k : Fin m, ∫ u in ball (center k) (radius k) ∩ upperHalf,
        f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u = 0 := by
    intro i
    have hsplit : ∀ k : Fin m,
        ∫ u in ball (center k) (radius k) ∩ upperHalf, f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u =
        ∑ j : Fin m, ∫ u in Fkj k j, f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u := fun k => by
      have hsplit_eq : (⋃ j : Fin m, Fkj k j) = ball (center k) (radius k) ∩ upperHalf := hFkj_union k
      rw [← hsplit_eq, integral_iUnion_fintype (hFkj_m k) (hFkj_disj k) (fun j => (h_cross_int k i).mono_set (by rw [← hsplit_eq]; exact subset_iUnion _ j))]
    have hcv_cross : ∀ j k : Fin m,
        IntegrableOn (fun v => f j i v * jac2 (χPull center radius φ χ k j) (f j (nxt i)) v) (Gjk j k) volume ∧
        ∫ u in Fkj k j, f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u =
        ∫ v in Gjk j k, f j i v * jac2 (χPull center radius φ χ k j) (f j (nxt i)) v := fun j k => by
      obtain ⟨S, T, hSm, hSdisj, hSsub, hSunion, hTinj, hTprop⟩ :=
        disjoint_transition_cover (hch j) (hch k) (hor_m j k) (hGjk_m j k) (fun _ h => h.1)
          (by rw [hGjk_img j k, himg k]; exact inter_subset_left)
      have hcut_G : Gjk j k =ᵐ[volume] Set.inter (Gjk j k) {v : Plane | 0 < v 1} :=
        ae_eq_set.mpr ⟨measure_mono_null (t := ({v : Plane | v 1 = 0} : Set Plane)) (fun v ⟨hv, hn⟩ =>
          le_antisymm (not_lt.mp fun h => hn ⟨hv, h⟩) hv.1.2) plane_line_null,
          measure_mono_null (t := (∅ : Set Plane)) (fun _ ⟨⟨hv, _⟩, hn⟩ => False.elim (hn hv)) measure_empty⟩
      have hcut_F : Fkj k j =ᵐ[volume] Set.inter (Fkj k j) {u : Plane | 0 < u 1} :=
        ae_eq_set.mpr ⟨measure_mono_null (t := ({u : Plane | u 1 = 0} : Set Plane)) (fun u ⟨hu, hn⟩ =>
          le_antisymm (not_lt.mp fun h => hn ⟨hu, h⟩) hu.1.2) plane_line_null,
          measure_mono_null (t := (∅ : Set Plane)) (fun _ ⟨⟨hu, _⟩, hn⟩ => False.elim (hn hu)) measure_empty⟩
      have hchart_meas_img : ∀ {W1 W2 : Set Plane} {ψ1 ψ2 : Plane → EuclideanSpace ℝ (Fin N)}
          {U1 : Set (EuclideanSpace ℝ (Fin N))} {A : Set Plane},
          IsChart M W1 ψ1 → IsChart M W2 ψ2 →
          ψ1 '' (W1 ∩ upperHalf) = M ∩ U1 → IsOpen U1 →
          MeasurableSet A → A ⊆ W1 ∩ upperHalf →
          MeasurableSet ((W2 ∩ upperHalf) ∩ ψ2 ⁻¹' (ψ1 '' A)) := by
        intro W1 W2 ψ1 ψ2 U1 A hψ1 hψ2 h1e hU1o hAm hAsub
        -- `ψ1 '' A` is Borel in `ℝ^N` because `ψ1` is a homeomorphism from `W1 ∩ H` onto `M ∩ U1` (Borel!).
        have hW1_m : MeasurableSet (W1 ∩ upperHalf) := hψ1.1.measurableSet.inter measurableSet_upperHalf'
        have hW2_m : MeasurableSet (W2 ∩ upperHalf) := hψ2.1.measurableSet.inter measurableSet_upperHalf'
        have hMU1_m : MeasurableSet (M ∩ U1) := hcomp.isClosed.measurableSet.inter hU1o.measurableSet
        let he1 := hψ1.2.2.2.2.1.toHomeomorph
        have hA_sub_m : MeasurableSet ((Subtype.val : ↥(W1 ∩ upperHalf) → Plane) ⁻¹' A) :=
          hAm.preimage continuous_subtype_val.measurable
        have hImg_sub_m : MeasurableSet (he1 '' ((Subtype.val : ↥(W1 ∩ upperHalf) → Plane) ⁻¹' A)) := by
          have : he1 '' ((Subtype.val : ↥(W1 ∩ upperHalf) → Plane) ⁻¹' A) =
              he1.symm ⁻¹' ((Subtype.val : ↥(W1 ∩ upperHalf) → Plane) ⁻¹' A) := by
            ext x; exact ⟨fun ⟨y, hy, hye⟩ => by rw [← hye]; simpa [Set.mem_preimage] using hy,
              fun hx => ⟨he1.symm x, hx, he1.apply_symm_apply x⟩⟩
          rw [this]; exact hA_sub_m.preimage he1.symm.continuous.measurable
        have hrng_eq : range ((W1 ∩ upperHalf).restrict ψ1) = M ∩ U1 := by
          rw [← h1e]; ext q; exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
        have hψ1A_m : MeasurableSet (ψ1 '' A) := by
          have : Subtype.val '' (he1 '' ((Subtype.val : ↥(W1 ∩ upperHalf) → Plane) ⁻¹' A)) = ψ1 '' A := by
            ext q; exact ⟨by rintro ⟨_, ⟨⟨x, hx⟩, hxA, rfl⟩, rfl⟩; exact ⟨x, hxA, (by simp [he1]; rfl : (he1 ⟨x, hx⟩ : EuclideanSpace ℝ (Fin N)) = ψ1 x).symm⟩,
              by rintro ⟨x, hxA, rfl⟩; exact ⟨⟨ψ1 x, ⟨⟨x, hAsub hxA⟩, rfl⟩⟩, ⟨⟨x, hAsub hxA⟩, hxA, Subtype.ext (by simp [he1]; rfl)⟩, rfl⟩⟩
          rw [← this]
          exact (MeasurableEmbedding.subtype_coe (hrng_eq ▸ hMU1_m)).measurableSet_image.mpr hImg_sub_m
        have : Subtype.val '' (((W2 ∩ upperHalf).domRestrict ψ2) ⁻¹' (ψ1 '' A)) =
            (W2 ∩ upperHalf) ∩ ψ2 ⁻¹' (ψ1 '' A) := by
          ext u; exact ⟨by rintro ⟨⟨v, hv⟩, h, rfl⟩; exact ⟨hv, h⟩, by rintro ⟨hu, h⟩; exact ⟨⟨u, hu⟩, h, rfl⟩⟩
        rw [← this]
        exact (MeasurableEmbedding.subtype_coe hW2_m).measurableSet_image.mpr
          (hψ1A_m.preimage hψ2.2.2.2.2.1.continuous.measurable)
      have himg_S : ∀ l, MeasurableSet (T l '' S l) ∧ T l '' S l ⊆ Fkj k j ∩ {u : Plane | 0 < u 1} := fun l => by
        refine ⟨?_, by rintro _ ⟨v, hv, rfl⟩; have hp := hTprop l v hv; exact ⟨⟨⟨hp.2.1.1, show 0 ≤ (T l v) 1 from hp.2.1.2.le⟩, show φ k (T l v) ∈ Ej j by rw [hp.2.2.1]; exact (hSsub l hv).1.2.2⟩, hp.2.1.2⟩⟩
        have heq_img : T l '' S l =
            ((ball (center k) (radius k) ∩ upperHalf) ∩ φ k ⁻¹' (φ j '' S l)) ∩ {u : Plane | 0 < u 1} := by
          ext u; constructor
          · rintro ⟨v, hv, rfl⟩; have hp := hTprop l v hv
            exact ⟨⟨⟨hp.2.1.1, show 0 ≤ (T l v) 1 from hp.2.1.2.le⟩, ⟨v, hv, hp.2.2.1.symm⟩⟩, hp.2.1.2⟩
          · rintro ⟨⟨huW, v, hv, hve⟩, _⟩; have hp := hTprop l v hv
            exact ⟨v, hv, (hch k).2.2.2.1 ⟨hp.2.1.1, show 0 ≤ (T l v) 1 from hp.2.1.2.le⟩ huW (hp.2.2.1.trans hve)⟩
        rw [heq_img]
        exact (hchart_meas_img (hch j) (hch k) (himg j) (hUo j) (hSm l) fun _ hv => (hSsub l hv).1.1).inter
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet
      have hTS_disj : Pairwise (Function.onFun Disjoint fun l => T l '' S l) := fun l1 l2 hne =>
        Set.disjoint_left.mpr fun u ⟨v1, hv1, he1⟩ ⟨v2, hv2, he2⟩ => by
          have hv1_eq : φ j v1 = φ j v2 := by rw [← (hTprop l1 v1 hv1).2.2.1, he1, ← he2, (hTprop l2 v2 hv2).2.2.1]
          exact Set.disjoint_left.mp (hSdisj hne) hv1 ((hch j).2.2.2.1 (hSsub l1 hv1).1.1 (hSsub l2 hv2).1.1 hv1_eq ▸ hv2)
      have hTS_union : (⋃ l, T l '' S l) = Fkj k j ∩ {u : Plane | 0 < u 1} := by
        ext u; constructor
        · intro hu; obtain ⟨l, hl⟩ := mem_iUnion.mp hu; exact (himg_S l).2 hl
        · rintro ⟨⟨huW, huEj⟩, hu1⟩
          obtain ⟨v, hvW, hvφ⟩ := (himg j).symm ▸ hEj_sub j huEj
          have hv1 : 0 < v 1 := lt_of_le_of_ne hvW.2 fun h0 =>
            (ne_of_gt hu1) ((FillingArea.AtlasStokes.boundary_iff_of_overlap (hch j) (hch k) hvW huW hvφ).mp h0.symm)
          have hvG : v ∈ Gjk j k ∩ {v : Plane | 0 < v 1} := ⟨⟨hvW, show φ j v ∈ M ∩ U k from hvφ.symm ▸ (show φ k u ∈ M ∩ U k by rw [← himg k]; exact ⟨u, huW, rfl⟩), show φ j v ∈ Ej j from hvφ.symm ▸ huEj⟩, hv1⟩
          obtain ⟨l, hl⟩ := mem_iUnion.mp (by rw [hSunion]; exact hvG)
          refine mem_iUnion.mpr ⟨l, v, hl, ?_⟩
          exact (hch k).2.2.2.1 ⟨(hTprop l v hl).2.1.1, show 0 ≤ (T l v) 1 from (hTprop l v hl).2.1.2.le⟩ huW ((hTprop l v hl).2.2.1.trans hvφ)
      have hcross_ae : ∀ l v, v ∈ S l →
          |(fderiv ℝ (T l) v).toLinearMap.det| *
            (f k i (T l v) * jac2 (χPull center radius φ χ k k) (f k (nxt i)) (T l v)) =
          f j i v * jac2 (χPull center radius φ χ k j) (f j (nxt i)) v := fun l v hv => by
        have hp := hTprop l v hv
        have hTd := hp.1.differentiableAt (by simp)
        have hχd : DifferentiableAt ℝ (χPull center radius φ χ k k) (T l v) := by
          obtain ⟨V, f', hVo, huV, hf', heq⟩ := hchi_loc_self k (T l v) (show 0 ≤ (T l v) 1 from hp.2.1.2.le)
          exact ((hf'.contDiffAt (hVo.mem_nhds huV)).differentiableAt (by simp)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Filter.inter_mem (hVo.mem_nhds huV)
              ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hp.2.1.2))
              fun w ⟨hwV, hw1⟩ => heq w ⟨hwV, show 0 ≤ w 1 from hw1.le⟩)
        have hfd_eq_χ : fderiv ℝ (χPull center radius φ χ k j) v =
            fderiv ℝ (χPull center radius φ χ k k ∘ T l) v :=
          Filter.EventuallyEq.fderiv_eq (hp.2.2.2.2.2.mono fun w ⟨hw1, hw2, hwe⟩ => by
            have hw1H : 0 ≤ w 1 := hw1.2.le
            have hw2H : 0 ≤ (T l w) 1 := hw2.2.le
            have h1m : w ∈ ball (center j) (radius j) ∩ upperHalf := ⟨hw1.1, hw1H⟩
            have h2m : T l w ∈ ball (center k) (radius k) ∩ upperHalf := ⟨hw2.1, hw2H⟩
            change χPull center radius φ χ k j w = χPull center radius φ χ k k (T l w)
            rw [χPull, χPull, if_pos h1m, if_pos h2m, hwe])
        have hfd_eq_f : ∀ a, fderiv ℝ (f j a) v = fderiv ℝ (f k a ∘ T l) v := fun a =>
          Filter.EventuallyEq.fderiv_eq (hp.2.2.2.2.2.mono fun w ⟨_, _, hwe⟩ => by
            change (intrinsicDist M (φ j w) (p a)).toReal = (intrinsicDist M (φ k (T l w)) (p a)).toReal
            rw [hwe])
        rw [abs_of_pos hp.2.2.2.1, show f j i v = f k i (T l v) by simp [f, hp.2.2.1]]
        have hmul_eq : (fderiv ℝ (T l) v).toLinearMap.det * jac2 (χPull center radius φ χ k k) (f k (nxt i)) (T l v) =
            jac2 (χPull center radius φ χ k j) (f j (nxt i)) v := by
          have hdet_eq : (fderiv ℝ (T l) v).toLinearMap.det =
              (fderiv ℝ (T l) v e0) 0 * (fderiv ℝ (T l) v e1) 1 -
              (fderiv ℝ (T l) v e1) 0 * (fderiv ℝ (T l) v e0) 1 := FillingArea.BoundaryOrient.det_fderiv_eq (T l) v
          by_cases hdf : DifferentiableAt ℝ (f k (nxt i)) (T l v)
          · have hj := FillingArea.BoundaryOrient.jac2_comp hχd hdf hTd
            rw [hdet_eq]; dsimp only [jac2]; rw [hfd_eq_χ, hfd_eq_f (nxt i)]
            exact hj.symm
          · have hndf : ¬DifferentiableAt ℝ (f k (nxt i) ∘ T l) v := fun h => by
              have hinj : Function.Injective (fderiv ℝ (T l) v).toLinearMap := fun x y hxy => by
                have hz : (fderiv ℝ (T l) v) (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hxy
                have heq_v : x - y = (x - y) 0 • e0 + (x - y) 1 • e1 := by ext j; fin_cases j <;> simp [e0, e1]
                rw [heq_v, map_add, map_smul, map_smul] at hz
                have h0 : (x - y) 0 * (fderiv ℝ (T l) v e0) 0 + (x - y) 1 * (fderiv ℝ (T l) v e1) 0 = 0 := by
                  simpa using congrArg (fun p : Plane => p 0) hz
                have h1 : (x - y) 0 * (fderiv ℝ (T l) v e0) 1 + (x - y) 1 * (fderiv ℝ (T l) v e1) 1 = 0 := by
                  simpa using congrArg (fun p : Plane => p 1) hz
                have hdet := hp.2.2.2.1.ne'
                rw [FillingArea.BoundaryOrient.det_fderiv_eq (T l) v] at hdet
                have hd0 : (x - y) 0 = 0 := by
                  have : (x - y) 0 * ((fderiv ℝ (T l) v e0) 0 * (fderiv ℝ (T l) v e1) 1 -
                      (fderiv ℝ (T l) v e1) 0 * (fderiv ℝ (T l) v e0) 1) = 0 := by
                    linear_combination (fderiv ℝ (T l) v e1) 1 * h0 - (fderiv ℝ (T l) v e1) 0 * h1
                  exact (mul_eq_zero.mp this).resolve_right hdet
                have hd1 : (x - y) 1 = 0 := by
                  have : (x - y) 1 * ((fderiv ℝ (T l) v e0) 0 * (fderiv ℝ (T l) v e1) 1 -
                      (fderiv ℝ (T l) v e1) 0 * (fderiv ℝ (T l) v e0) 1) = 0 := by
                    linear_combination (fderiv ℝ (T l) v e0) 0 * h1 - (fderiv ℝ (T l) v e0) 1 * h0
                  exact (mul_eq_zero.mp this).resolve_right hdet
                ext j; fin_cases j
                · exact sub_eq_zero.mp hd0
                · exact sub_eq_zero.mp hd1
              have hs := hp.1.hasStrictFDerivAt (by simp)
              let A : Plane ≃ₗ[ℝ] Plane := LinearEquiv.ofBijective (fderiv ℝ (T l) v).toLinearMap
                ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
              have hsd : HasStrictFDerivAt (T l) (A.toContinuousLinearEquiv : Plane →L[ℝ] Plane) v := by
                have heqA : (A.toContinuousLinearEquiv : Plane →L[ℝ] Plane) = fderiv ℝ (T l) v := by
                  ext x j; rfl
                rwa [heqA]
              have hev : (f k (nxt i) ∘ T l) ∘ (hsd.localInverse (T l) _ v) =ᶠ[𝓝 (T l v)] f k (nxt i) :=
                hsd.eventually_right_inverse.mono fun w hw => by simp [Function.comp_apply, hw]
              have h' : DifferentiableAt ℝ (f k (nxt i) ∘ T l) (hsd.localInverse (T l) A.toContinuousLinearEquiv v (T l v)) := by
                rw [hsd.localInverse_apply_image]; exact h
              exact hdf ((h'.comp (T l v) (hsd.to_localInverse.differentiableAt)).congr_of_eventuallyEq hev.symm)
            have hf0 : fderiv ℝ (f k (nxt i)) (T l v) = 0 := fderiv_zero_of_not_differentiableAt hdf
            have hf1 : fderiv ℝ (f k (nxt i) ∘ T l) v = 0 := fderiv_zero_of_not_differentiableAt hndf
            dsimp only [jac2]; rw [hfd_eq_f (nxt i), hf0, hf1]; simp
        rw [← mul_assoc, mul_comm _ (f k i (T l v)), mul_assoc, hmul_eq]
      have h_int_G : IntegrableOn (fun v => f j i v * jac2 (χPull center radius φ χ k j) (f j (nxt i)) v)
          (Gjk j k ∩ {v : Plane | 0 < v 1}) volume := by
        have hi_l : ∀ l, IntegrableOn (fun v => f j i v * jac2 (χPull center radius φ χ k j) (f j (nxt i)) v) (S l) volume := fun l => by
          have hi_F : IntegrableOn (fun u => f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u) (T l '' S l) volume :=
            (h_cross_int k i).mono_set ((himg_S l).2.trans (inter_subset_left.trans fun _ h => h.1))
          have hpull := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hSm l)
            (fun v hv => ((hTprop l v hv).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) (hTinj l)
            (fun u => f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u)).mp hi_F
          exact hpull.congr_fun (fun v hv => by simpa [smul_eq_mul] using hcross_ae l v hv) (hSm l)
        rw [← hSunion]
        refine ⟨aestronglyMeasurable_iUnion_iff.mpr fun l => (hi_l l).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_enorm, lintegral_iUnion hSm hSdisj]
        have hF_fin : ∫⁻ u in (⋃ l, T l '' S l), ‖f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u‖ₑ ≠ ⊤ := by
          have h := ((h_cross_int k i).mono_set (show (⋃ l, T l '' S l) ⊆ ball (center k) (radius k) ∩ upperHalf by
            rw [hTS_union]; exact inter_subset_left.trans fun _ h => h.1)).hasFiniteIntegral
          rw [hasFiniteIntegral_iff_enorm] at h; exact h.ne
        rw [lintegral_iUnion (fun l => (himg_S l).1) hTS_disj] at hF_fin
        have heq_ts : (∑' l, ∫⁻ v in S l, ‖f j i v * jac2 (χPull center radius φ χ k j) (f j (nxt i)) v‖ₑ) =
            ∑' l, ∫⁻ u in T l '' S l, ‖f k i u * jac2 (χPull center radius φ χ k k) (f k (nxt i)) u‖ₑ := tsum_congr fun l => by
          rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hSm l)
            (fun v hv => ((hTprop l v hv).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) (hTinj l)]
          refine setLIntegral_congr_fun (hSm l) fun v hv => ?_
          rw [← hcross_ae l v hv, enorm_mul, Real.enorm_eq_ofReal (abs_nonneg _)]
        rw [heq_ts]; exact hF_fin.lt_top
      refine ⟨(integrableOn_congr_set_ae hcut_G).mpr h_int_G, ?_⟩
      rw [setIntegral_congr_set hcut_F, setIntegral_congr_set hcut_G]
      change ∫ u in Fkj k j ∩ {u : Plane | 0 < u 1}, _ = ∫ v in Gjk j k ∩ {v : Plane | 0 < v 1}, _
      rw [← hTS_union, ← hSunion,
        integral_iUnion (fun l => (himg_S l).1) hTS_disj (by rw [hTS_union]; exact (h_cross_int k i).mono_set (inter_subset_left.trans fun _ h => h.1)),
        integral_iUnion hSm hSdisj (by rw [hSunion]; exact h_int_G)]
      refine tsum_congr fun l => ?_
      rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume (hSm l)
        (fun v hv => ((hTprop l v hv).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) (hTinj l)]
      exact setIntegral_congr_fun (hSm l) fun v hv => by simpa [smul_eq_mul] using hcross_ae l v hv
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [(hcv_cross j _).2]
    -- On `Fkj j j`, `χPull k j = 0` outside `Gjk j k`, and `∑_k χPull k j = 1` identically on `ball (center j) (radius j) ∩ upperHalf`!
    have hzero_ext : ∀ k : Fin m,
        ∫ v in Gjk j k, f j i v * jac2 (χPull center radius φ χ k j) (f j (nxt i)) v =
        ∫ v in Fkj j j, f j i v * jac2 (χPull center radius φ χ k j) (f j (nxt i)) v := fun k => by
      rw [← integral_indicator (hGjk_m j k), ← integral_indicator (hFkj_m j j)]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr plane_line_null] with v hv
      by_cases hvG : v ∈ Gjk j k
      · simp [Set.indicator_of_mem hvG, Set.indicator_of_mem (show v ∈ Fkj j j from ⟨hvG.1, hvG.2.2⟩)]
      · simp only [Set.indicator_of_notMem hvG]
        by_cases hvF : v ∈ Fkj j j
        · simp only [Set.indicator_of_mem hvF]
          have hv1 : 0 < v 1 := lt_of_le_of_ne hvF.1.2 (Ne.symm hv)
          have hnot : φ j v ∉ φ k '' (closedBall (center k) (radius k / 3) ∩ upperHalf) := fun hm => by
            have := image_mono (f := φ k) (s := closedBall (center k) (radius k / 3) ∩ upperHalf)
              (t := ball (center k) (radius k) ∩ upperHalf)
              (fun w hw => ⟨closedBall_subset_ball (by linarith [hpos k]) hw.1, hw.2⟩) hm
            rw [himg k] at this; exact hvG ⟨hvF.1, this, hvF.2⟩
          have hcl : IsClosed (φ k '' (closedBall (center k) (radius k / 3) ∩ upperHalf)) :=
            ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
              |>.image_of_continuousOn ((hch k).2.1.continuousOn.mono fun w hw => closedBall_subset_ball (by linarith [hpos k]) hw.1)).isClosed
          have ho := Filter.inter_mem (Filter.inter_mem (isOpen_ball.mem_nhds hvF.1.1)
            ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hv1))
            (((hch j).2.1.contDiffAt (isOpen_ball.mem_nhds hvF.1.1)).continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hnot))
          have hfz : fderiv ℝ (χPull center radius φ χ k j) v = 0 :=
            ((hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq
              (Filter.eventually_of_mem ho fun w ⟨⟨hwB, hw1⟩, hwn⟩ => by
                have hwH : 0 ≤ w 1 := hw1.le
                have hwm : w ∈ ball (center j) (radius j) ∩ upperHalf := ⟨hwB, hwH⟩
                simp [χPull, hwm, hχ_supp k (φ j w) hwn])).fderiv
          simp [jac2, hfz]
        · simp [Set.indicator_of_notMem hvF]
    simp_rw [hzero_ext]
    have h_int_kj : ∀ k : Fin m, IntegrableOn (fun v => f j i v * jac2 (χPull center radius φ χ k j) (f j (nxt i)) v)
        (Fkj j j) volume := fun k => by
      have hsub : Gjk j k ⊆ Fkj j j := fun _ h => ⟨h.1, h.2.2⟩
      have hcut_G : Gjk j k =ᵐ[volume] Set.inter (Gjk j k) {v : Plane | 0 < v 1} :=
        ae_eq_set.mpr ⟨measure_mono_null (t := ({v : Plane | v 1 = 0} : Set Plane)) (fun v ⟨hv, hn⟩ =>
          le_antisymm (not_lt.mp fun h => hn ⟨hv, h⟩) (show 0 ≤ v 1 from hv.1.2)) plane_line_null,
          measure_mono_null (t := (∅ : Set Plane)) (fun _ ⟨⟨hv, _⟩, hn⟩ => False.elim (hn hv)) measure_empty⟩
      have hiG : IntegrableOn (fun v => f j i v * jac2 (χPull center radius φ χ k j) (f j (nxt i)) v) (Gjk j k) volume :=
        (hcv_cross j k).1
      refine (integrable_indicator_iff (hFkj_m j j)).mp (((integrable_indicator_iff (hGjk_m j k)).mpr hiG).congr ?_)
      filter_upwards [compl_mem_ae_iff.mpr plane_line_null] with v hv
      by_cases hvG : v ∈ Gjk j k
      · simp [Set.indicator_of_mem hvG, Set.indicator_of_mem (hsub hvG)]
      · simp only [Set.indicator_of_notMem hvG]
        by_cases hvF : v ∈ Fkj j j
        · simp only [Set.indicator_of_mem hvF]
          have hv1 : 0 < v 1 := lt_of_le_of_ne hvF.1.2 (Ne.symm hv)
          have hnot : φ j v ∉ φ k '' (closedBall (center k) (radius k / 3) ∩ upperHalf) := fun hm => by
            have := image_mono (f := φ k) (s := closedBall (center k) (radius k / 3) ∩ upperHalf)
              (t := ball (center k) (radius k) ∩ upperHalf)
              (fun w hw => ⟨closedBall_subset_ball (by linarith [hpos k]) hw.1, hw.2⟩) hm
            rw [himg k] at this; exact hvG ⟨hvF.1, this, hvF.2⟩
          have hcl : IsClosed (φ k '' (closedBall (center k) (radius k / 3) ∩ upperHalf)) :=
            ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
              |>.image_of_continuousOn ((hch k).2.1.continuousOn.mono fun w hw => closedBall_subset_ball (by linarith [hpos k]) hw.1)).isClosed
          have ho := Filter.inter_mem (Filter.inter_mem (isOpen_ball.mem_nhds hvF.1.1)
            ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hv1))
            (((hch j).2.1.contDiffAt (isOpen_ball.mem_nhds hvF.1.1)).continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hnot))
          have hfz : fderiv ℝ (χPull center radius φ χ k j) v = 0 :=
            ((hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq
              (Filter.eventually_of_mem ho fun w ⟨⟨hwB, hw1⟩, hwn⟩ => by
                have hwH : 0 ≤ w 1 := hw1.le
                have hwm : w ∈ ball (center j) (radius j) ∩ upperHalf := ⟨hwB, hwH⟩
                simp [χPull, hwm, hχ_supp k (φ j w) hwn])).fderiv
          simp [jac2, hfz]
        · simp [Set.indicator_of_notMem hvF]
    rw [← integral_finset_sum _ fun k _ => h_int_kj k]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [compl_mem_ae_iff.mpr plane_line_null] with v hv hvF
    have hv1 : 0 < v 1 := lt_of_le_of_ne hvF.1.2 (Ne.symm hv)
    rw [← Finset.mul_sum]
    have hsum0 : ∑ k : Fin m, jac2 (χPull center radius φ χ k j) (f j (nxt i)) v = 0 := by
      have hd_k : ∀ k : Fin m, DifferentiableAt ℝ (χPull center radius φ χ k j) v := fun k => by
        obtain ⟨V, f', hVo, hvV, hf', heq⟩ := smooth_chi_comp center radius hpos φ U hch himg hcov η χ hη_sm hη_bd hη_supp hη_one hχ_eq hχ_supp k j hvF.1
        exact ((hf'.contDiffAt (hVo.mem_nhds hvV)).differentiableAt (by simp)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Filter.inter_mem (Filter.inter_mem (hVo.mem_nhds hvV) (isOpen_ball.mem_nhds hvF.1.1))
            ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hv1))
            fun w ⟨⟨hwV, hwB⟩, hw1⟩ => by
              have hwH : 0 ≤ w 1 := hw1.le
              have hwm : w ∈ ball (center j) (radius j) ∩ upperHalf := ⟨hwB, hwH⟩
              rw [χPull, if_pos hwm, heq w ⟨hwV, hwH⟩])
      have hfd_sum : ∑ k : Fin m, fderiv ℝ (χPull center radius φ χ k j) v = 0 := by
        rw [← (HasFDerivAt.fun_sum fun k _ => (hd_k k).hasFDerivAt).fderiv]
        have hev : (fun w => ∑ k : Fin m, χPull center radius φ χ k j w) =ᶠ[𝓝 v] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Filter.inter_mem (isOpen_ball.mem_nhds hvF.1.1)
            ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds hv1))
            fun w ⟨hwB, hw1⟩ => by
              have hwH : 0 ≤ w 1 := hw1.le
              have hwm : w ∈ ball (center j) (radius j) ∩ upperHalf := ⟨hwB, hwH⟩
              simp only [χPull, hwm, ite_true]
              exact hχ_sum (φ j w) (by obtain ⟨Uj, -, hUj⟩ := (hch j).2.2.2.2.2; exact (show φ j w ∈ M ∩ Uj by rw [← hUj]; exact ⟨w, hwm, rfl⟩).1)
        exact ((hasFDerivAt_const (1 : ℝ) v).congr_of_eventuallyEq hev).fderiv
      have h0 : ∑ k : Fin m, fderiv ℝ (χPull center radius φ χ k j) v e0 = 0 := by
        have := congrArg (fun L : Plane →L[ℝ] ℝ => L e0) hfd_sum; simpa [ContinuousLinearMap.sum_apply] using this
      have h1 : ∑ k : Fin m, fderiv ℝ (χPull center radius φ χ k j) v e1 = 0 := by
        have := congrArg (fun L : Plane →L[ℝ] ℝ => L e1) hfd_sum; simpa [ContinuousLinearMap.sum_apply] using this
      dsimp only [jac2]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h0, h1]; ring
    simp [hsum0]
  have hsum_i : ∀ i : Fin (2 * n),
      ∑ k : Fin m, ∫ u in ball (center k) (radius k) ∩ upperHalf, χ k (φ k u) * jac2 (f k i) (f k (nxt i)) u =
      ε₀ * ∫ s in (0 : ℝ)..(2 * π),
        FillingArea.BdryEval.circleDist (s - t i) *
        FillingArea.BdryEval.circleDistDeriv (s - ((i.val + 1 : ℕ) : ℝ) * (π / n)) := fun i => by
    have hsum_l := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => hlocal_limit k i
    rw [Finset.sum_add_distrib, hcross_zero i, add_zero] at hsum_l
    rw [hsum_l]
    have hzero_int : ∀ k : Fin m, center k 1 ≠ 0 → ∀ s : ℝ, χ k (FillingArea.BoundaryGlue.circlePer g s) = 0 := fun k hne s => by
      have hgt := (hcase k).resolve_right (fun ⟨h0, _⟩ => hne h0)
      refine hχ_supp k _ fun ⟨v, hv, hve⟩ => ?_
      have hv1 : v 1 = 0 := by
        let r0 := s - (2 * π) * ⌊s / (2 * π)⌋
        have hr0 : r0 ∈ Icc 0 (2 * π) := ⟨by dsimp [r0]; linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.floor_le (s / (2 * π)))],
          by dsimp [r0]; linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.lt_floor_add_one (s / (2 * π)))]⟩
        have hcp : FillingArea.BoundaryGlue.circlePer g s = g r0 := by
          rw [← FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hr0.1 hr0.2]
          simpa [r0, sub_eq_add_neg, mul_comm] using (FillingArea.BoundaryGlue.circlePer_periodic g).int_mul (-⌊s / (2 * π)⌋) s |>.symm
        obtain ⟨_, ψ', hψ', w, hwW, hw1, hwe⟩ := (hcp ▸ hfull ▸ ⟨r0, hr0, rfl⟩ : FillingArea.BoundaryGlue.circlePer g s ∈ boundary M)
        exact (FillingArea.AtlasStokes.boundary_iff_of_overlap (hch k) hψ'
          ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩ ⟨hwW, le_of_eq hw1.symm⟩ (hve.trans hwe.symm)).mpr hw1
      have hd := (PiLp.norm_apply_le (v - center k) 1).trans (by simpa [mem_closedBall, dist_eq_norm] using hv.1)
      simp only [PiLp.sub_apply, hv1, zero_sub, Real.norm_eq_abs, abs_neg] at hd
      rw [abs_of_pos hgt.1] at hd; linarith [hgt.2, hpos k]
    have hite : ∀ k : Fin m,
        (if center k 1 = 0 then ε₀ * ∫ s in (0 : ℝ)..(2 * π),
          χ k (FillingArea.BoundaryGlue.circlePer g s) * FillingArea.BdryEval.circleDist (s - t i) *
          FillingArea.BdryEval.circleDistDeriv (s - ((i.val + 1 : ℕ) : ℝ) * (π / n)) else 0) =
        ε₀ * ∫ s in (0 : ℝ)..(2 * π),
          χ k (FillingArea.BoundaryGlue.circlePer g s) * (FillingArea.BdryEval.circleDist (s - t i) *
          FillingArea.BdryEval.circleDistDeriv (s - ((i.val + 1 : ℕ) : ℝ) * (π / n))) := fun k => by
      split_ifs with h
      · congr 1; exact intervalIntegral.integral_congr fun s _ => by ring
      · simp [hzero_int k h]
    simp_rw [hite]; rw [← Finset.mul_sum]; congr 1
    rw [← intervalIntegral.integral_finset_sum fun k _ => by
      have hχ_m : Measurable (fun s => χ k (FillingArea.BoundaryGlue.circlePer g s)) := by
        refine (continuous_iff_continuousAt.mpr fun s => ?_).measurable
        have hc_cp := (FillingArea.BoundaryGlue.circlePer_continuous hlip hseam).continuousAt (x := s)
        by_cases hmem : FillingArea.BoundaryGlue.circlePer g s ∈ φ k '' (closedBall (center k) (radius k / 3) ∩ upperHalf)
        · obtain ⟨v, hv, hve⟩ := hmem
          obtain ⟨V, f', hVo, hvV, hf', heq⟩ := smooth_chi_comp center radius hpos φ U hch himg hcov η χ hη_sm hη_bd hη_supp hη_one hχ_eq hχ_supp k k
            ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩
          obtain ⟨gl, hgl_sm, hgl_inv⟩ := FillingArea.Surface.localLeftSmooth
            ((hch k).2.1.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith [hpos k]) hv.1)))
            ((hch k).2.2.1 v ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩)
          have hnear := FillingArea.Surface.chartNear (hch k) ⟨closedBall_subset_ball (by linarith [hpos k]) hv.1, hv.2⟩
            (Filter.inter_mem (hVo.mem_nhds hvV) hgl_inv)
          rw [hve] at hnear
          have hbd_M : ∀ r, FillingArea.BoundaryGlue.circlePer g r ∈ M := fun r => by
            let r0 := r - (2 * π) * ⌊r / (2 * π)⌋
            have hr0 : r0 ∈ Icc 0 (2 * π) := ⟨by dsimp [r0]; linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.floor_le (r / (2 * π)))],
              by dsimp [r0]; linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.lt_floor_add_one (r / (2 * π)))]⟩
            have hcp : FillingArea.BoundaryGlue.circlePer g r = g r0 := by
              rw [← FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hr0.1 hr0.2]
              simpa [r0, sub_eq_add_neg, mul_comm] using (FillingArea.BoundaryGlue.circlePer_periodic g).int_mul (-⌊r / (2 * π)⌋) r |>.symm
            rw [hcp]
            obtain ⟨V', ψ', hψ', w, hwW, hw1, hwe⟩ := (hfull ▸ ⟨r0, hr0, rfl⟩ : g r0 ∈ boundary M)
            obtain ⟨U', -, hU'⟩ := hψ'.2.2.2.2.2
            rw [← hwe]; exact (show ψ' w ∈ M ∩ U' by rw [← hU']; exact ⟨w, ⟨hwW, le_of_eq hw1.symm⟩, rfl⟩).1
          have ht_s : Tendsto (FillingArea.BoundaryGlue.circlePer g) (𝓝 s) (𝓝[M] FillingArea.BoundaryGlue.circlePer g s) :=
            tendsto_nhdsWithin_iff.mpr ⟨hc_cp, Eventually.of_forall hbd_M⟩
          have hev : (fun r => χ k (FillingArea.BoundaryGlue.circlePer g r)) =ᶠ[𝓝 s] fun r => f' (gl (FillingArea.BoundaryGlue.circlePer g r)) := by
            filter_upwards [ht_s hnear] with r ⟨w, ⟨hwWH, hwV, hgw⟩, hwe⟩
            rw [← hwe, hgw, heq w ⟨hwV, hwWH.2⟩]
          have h1 : ContinuousAt (fun r => gl (FillingArea.BoundaryGlue.circlePer g r)) s :=
            (hve ▸ hgl_sm.continuousAt).comp hc_cp
          exact ((hf'.contDiffAt (hVo.mem_nhds hvV)).continuousAt.comp_of_eq h1
            (by change gl (FillingArea.BoundaryGlue.circlePer g s) = v; rw [← hve]; exact hgl_inv.self_of_nhds)).congr hev.symm
        · have hcl : IsClosed (φ k '' (closedBall (center k) (radius k / 3) ∩ upperHalf)) :=
            ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
              |>.image_of_continuousOn ((hch k).2.1.continuousOn.mono fun w hw => closedBall_subset_ball (by linarith [hpos k]) hw.1)).isClosed
          exact continuousAt_const.congr (Filter.eventually_of_mem (hc_cp.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hmem))
            fun r hr => (hχ_supp k _ hr).symm)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      have hm_int : Measurable (fun s : ℝ =>
          χ k (FillingArea.BoundaryGlue.circlePer g s) *
          (FillingArea.BdryEval.circleDist (s - t i) *
           FillingArea.BdryEval.circleDistDeriv (s - ((i.val + 1 : ℕ) : ℝ) * (π / n)))) :=
        hχ_m.mul ((FillingArea.BdryEval.continuous_circleDist.measurable.comp (measurable_id.sub_const _)).mul
          (FillingArea.BdryEval.measurable_circleDistDeriv.comp (measurable_id.sub_const _)))
      refine (integrableOn_const (C := π) (hs := measure_Ioc_lt_top.ne)).mono' hm_int.aestronglyMeasurable.restrict ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, abs_mul, FillingArea.BdryEval.abs_circleDistDeriv, mul_one,
        abs_of_nonneg (hχ_nn k _), abs_of_nonneg (FillingArea.BdryEval.circleDist_nonneg _)]
      have hχ1 : χ k (FillingArea.BoundaryGlue.circlePer g s) ≤ 1 := by
        let r0 := s - (2 * π) * ⌊s / (2 * π)⌋
        have hr0 : r0 ∈ Icc 0 (2 * π) := ⟨by dsimp [r0]; linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.floor_le (s / (2 * π)))],
          by dsimp [r0]; linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.lt_floor_add_one (s / (2 * π)))]⟩
        have hcp : FillingArea.BoundaryGlue.circlePer g s = g r0 := by
          rw [← FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hr0.1 hr0.2]
          simpa [r0, sub_eq_add_neg, mul_comm] using (FillingArea.BoundaryGlue.circlePer_periodic g).int_mul (-⌊s / (2 * π)⌋) s |>.symm
        have hM : FillingArea.BoundaryGlue.circlePer g s ∈ M := by
          rw [hcp]
          obtain ⟨V', ψ', hψ', w, hwW, hw1, hwe⟩ := (hfull ▸ ⟨r0, hr0, rfl⟩ : g r0 ∈ boundary M)
          obtain ⟨U', -, hU'⟩ := hψ'.2.2.2.2.2
          rw [← hwe]; exact (show ψ' w ∈ M ∩ U' by rw [← hU']; exact ⟨w, ⟨hwW, le_of_eq hw1.symm⟩, rfl⟩).1
        rw [← hχ_sum _ hM]; exact Finset.single_le_sum (fun l _ => hχ_nn l _) (Finset.mem_univ k)
      exact (mul_le_mul hχ1 (FillingArea.BdryEval.circleDist_le_pi _) (FillingArea.BdryEval.circleDist_nonneg _) zero_le_one).trans (by linarith)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← Finset.sum_mul, hχ_sum _ (by
      let r0 := s - (2 * π) * ⌊s / (2 * π)⌋
      have hr0 : r0 ∈ Icc 0 (2 * π) := ⟨by dsimp [r0]; linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.floor_le (s / (2 * π)))],
        by dsimp [r0]; linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).mp (Int.lt_floor_add_one (s / (2 * π)))]⟩
      have hcp : FillingArea.BoundaryGlue.circlePer g s = g r0 := by
        rw [← FillingArea.BoundaryGlue.circlePer_eq_of_mem_Icc hseam hr0.1 hr0.2]
        simpa [r0, sub_eq_add_neg, mul_comm] using (FillingArea.BoundaryGlue.circlePer_periodic g).int_mul (-⌊s / (2 * π)⌋) s |>.symm
      rw [hcp]
      obtain ⟨V', ψ', hψ', w, hwW, hw1, hwe⟩ := (hfull ▸ ⟨r0, hr0, rfl⟩ : g r0 ∈ boundary M)
      obtain ⟨U', -, hU'⟩ := hψ'.2.2.2.2.2
      rw [← hwe]; exact (show ψ' w ∈ M ∩ U' by rw [← hU']; exact ⟨w, ⟨hwW, le_of_eq hw1.symm⟩, rfl⟩).1), one_mul]
  have htotal :
      ∑ k : Fin m, ∫ u in ball (center k) (radius k) ∩ upperHalf,
        χ k (φ k u) * ((1 / 2 : ℝ) * ∑ i : Fin (2 * n), jac2 (f k i) (f k (nxt i)) u) =
      ε₀ * (2 * π ^ 2 - 2 * π ^ 2 / n) := by
    have hpull : ∀ k : Fin m,
        ∫ u in ball (center k) (radius k) ∩ upperHalf,
          χ k (φ k u) * ((1 / 2 : ℝ) * ∑ i : Fin (2 * n), jac2 (f k i) (f k (nxt i)) u) =
        (1 / 2 : ℝ) * ∑ i : Fin (2 * n),
          ∫ u in ball (center k) (radius k) ∩ upperHalf, χ k (φ k u) * jac2 (f k i) (f k (nxt i)) u := fun k => by
      rw [show (fun u => χ k (φ k u) * ((1 / 2 : ℝ) * ∑ i : Fin (2 * n), jac2 (f k i) (f k (nxt i)) u)) =
          fun u => (1 / 2 : ℝ) * ∑ i : Fin (2 * n), χ k (φ k u) * jac2 (f k i) (f k (nxt i)) u by
            funext u; rw [← mul_assoc, mul_comm (χ k (φ k u)), mul_assoc, Finset.mul_sum],
        integral_const_mul, integral_finset_sum _ fun i _ => h_main_int k i]
    simp_rw [hpull]; rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hsum_i, ← Finset.mul_sum]
    rw [show (1 / 2 : ℝ) * (ε₀ * ∑ i : Fin (2 * n), ∫ s in (0 : ℝ)..(2 * π),
        FillingArea.BdryEval.circleDist (s - t i) *
        FillingArea.BdryEval.circleDistDeriv (s - ((i.val + 1 : ℕ) : ℝ) * (π / n))) =
      ε₀ * ((1 / 2 : ℝ) * ∑ i : Fin (2 * n), ∫ s in (0 : ℝ)..(2 * π),
        FillingArea.BdryEval.circleDist (s - t i) *
        FillingArea.BdryEval.circleDistDeriv (s - ((i.val + 1 : ℕ) : ℝ) * (π / n))) by ring,
      FillingArea.BdryEval.boundary_sum_eval hn]
  rw [htotal, abs_mul, show |ε₀| = 1 by rcases hε₀_pm with h | h <;> simp [h], one_mul,
    abs_of_nonneg (by
      have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : 2 * π ^ 2 / n ≤ 2 * π ^ 2 := div_le_self (by positivity) (by linarith)
      linarith)]


theorem global_stokes_sol : OMA.R_wp_filling_area_conjecture_R1_H1_R1.H3 := by
  intro N M g n hcomp hsurf hor hM_conn hbd_conn hlip hfull hseam hsimple hdist hlen_eq hn
  obtain ⟨m, center, radius, φ, U, hpos, hUo, hch, himg, hor_m, hcov, hcase⟩ :=
    FillingArea.BoundaryGlue.exists_small_ball_atlas hcomp hor
  obtain ⟨η, χ, hη_sm, _, hη_bd, hη_supp, hη_one, hχ_nn, hχ_sum, hχ_eq, hχ_supp⟩ :=
    FillingArea.SurfaceArea.build_partition center radius hpos φ hch hcov
  have hχ_cont : ∀ j k, ContinuousOn (fun v => χ k (φ j v)) (ball (center j) (radius j) ∩ upperHalf) := fun j k v hv => by
    obtain ⟨V, f', hVo, hvV, hf', heq⟩ := smooth_chi_comp center radius hpos φ U hch himg hcov η χ hη_sm hη_bd hη_supp hη_one hχ_eq hχ_supp k j hv
    exact ((hf'.contDiffAt (hVo.mem_nhds hvV)).continuousAt.continuousWithinAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Filter.inter_mem (nhdsWithin_le_nhds (hVo.mem_nhds hvV)) self_mem_nhdsWithin)
        fun w ⟨hwV, hw⟩ => heq w ⟨hwV, hw.2⟩) (heq v ⟨hvV, hv.2⟩)
  have hstokes := global_stokes_lower_bound hcomp hsurf hM_conn hbd_conn hlip hfull hseam hsimple hdist hlen_eq
    center radius hpos φ U hUo hch himg hor_m hcov hcase η χ hη_sm hη_bd hη_supp hη_one hχ_nn hχ_sum hχ_eq hχ_supp hn
  exact ⟨m, center, radius, φ, U, χ, hpos, hUo, hch, himg, hor_m, hχ_nn, hχ_sum, hχ_supp, hχ_cont, hstokes⟩

end FillingArea.Main
end

theorem OMA.solution : OMA.R_wp_filling_area_conjecture_R1_H1_R1.H3 := FillingArea.Main.global_stokes_sol
