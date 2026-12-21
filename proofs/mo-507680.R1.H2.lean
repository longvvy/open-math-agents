-- Credit: @longvvy
import OMAReductions.R_mo_507680_R1

open scoped BigOperators

namespace BS1996

/-! ## Section 1: Pure Complex & Real Inequalities (2-Circle Stability + 4-Tuple Miracle) -/

section ComplexHelpers

/-- Real helper: `|exp (2 * t) - 1| ≤ 2 * |t| * exp (2 * max 0 t)`. -/
lemma abs_exp_two_sub_one_le (t : ℝ) :
    |Real.exp (2 * t) - 1| ≤ 2 * |t| * Real.exp (2 * max 0 t) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, max_eq_right ht]
    have h1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    have h2 : Real.exp (-(2 * t)) ≥ 1 - 2 * t := by
      have := Real.add_one_le_exp (-(2 * t)); linarith
    have h3 : Real.exp (2 * t) * Real.exp (-(2 * t)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (2 * t)]
  · push Not at ht
    rw [abs_of_neg ht, max_eq_left ht.le, mul_zero, Real.exp_zero, mul_one]
    have h1 : Real.exp (2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    have h2 := Real.add_one_le_exp (2 * t)
    linarith

lemma abs_sub_add_abs_add_le (u v : ℝ) : |u - v| + |u + v| ≤ 2 * max |u| |v| := by
  rcases le_total |u| |v| with h | h <;> simp only [max_eq_right h, max_eq_left h]
  · cases abs_cases u <;> cases abs_cases v <;> cases abs_cases (u - v) <;>
      cases abs_cases (u + v) <;> linarith
  · cases abs_cases u <;> cases abs_cases v <;> cases abs_cases (u - v) <;>
      cases abs_cases (u + v) <;> linarith

/-- Golden 2-circle inequality (same-sign imaginary parts):
    `|z₂ - z₁|² ≤ (||A|² - 1| · max 1 |B| + ||B|² - 1| · max 1 |A|) · |z₁| · |1 - z₁| · M₁`. -/
lemma two_circle_golden_sq {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hw₁ : 1 - z₁ ≠ 0)
    (him : 0 ≤ z₁.im * z₂.im) :
    ‖z₂ - z₁‖ ^ 2 ≤
      (|‖z₂ / z₁‖ ^ 2 - 1| * max 1 ‖(1 - z₂) / (1 - z₁)‖ +
       |‖(1 - z₂) / (1 - z₁)‖ ^ 2 - 1| * max 1 ‖z₂ / z₁‖) *
      ‖z₁‖ * ‖1 - z₁‖ * max 1 (max ‖z₁‖ ‖1 - z₁‖) := by
  set a := z₁.re; set b := z₁.im; set c := z₂.re; set d := z₂.im
  set r₁ := ‖z₁‖; set s₁ := ‖1 - z₁‖
  set A := ‖z₂ / z₁‖; set B := ‖(1 - z₂) / (1 - z₁)‖
  set M₁ := max 1 (max r₁ s₁)
  set p := A ^ 2 - 1; set q := B ^ 2 - 1
  have hr₁ : 0 < r₁ := norm_pos_iff.mpr hz₁
  have hs₁ : 0 < s₁ := norm_pos_iff.mpr hw₁
  have hr₁_le : r₁ ≤ M₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hs₁_le : s₁ ≤ M₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz₁_sq : r₁ ^ 2 = a ^ 2 + b ^ 2 := hnorm_sq z₁
  have hw₁_sq : s₁ ^ 2 = (1 - a) ^ 2 + b ^ 2 := by
    have := hnorm_sq (1 - z₁); simpa [a, b] using this
  have hA_sq : A ^ 2 * r₁ ^ 2 = c ^ 2 + d ^ 2 := by
    have hdiv : A = ‖z₂‖ / r₁ := by simp [A, r₁]
    rw [hdiv, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr₁.ne'), hnorm_sq z₂]
  have hB_sq : B ^ 2 * s₁ ^ 2 = (1 - c) ^ 2 + d ^ 2 := by
    have hdiv : B = ‖1 - z₂‖ / s₁ := by simp [B, s₁]
    rw [hdiv, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs₁.ne')]
    have := hnorm_sq (1 - z₂); simpa [c, d] using this
  have hp_eq : p * r₁ ^ 2 = (c ^ 2 - a ^ 2) + (d ^ 2 - b ^ 2) := by
    dsimp [p]; linarith [hA_sq, hz₁_sq]
  have hq_eq : q * s₁ ^ 2 = ((1 - c) ^ 2 - (1 - a) ^ 2) + (d ^ 2 - b ^ 2) := by
    dsimp [q]; linarith [hB_sq, hw₁_sq]
  have hca : 2 * (c - a) = p * r₁ ^ 2 - q * s₁ ^ 2 := by linarith [hp_eq, hq_eq]
  have hdb_sq : d ^ 2 - b ^ 2 =
      p * r₁ ^ 2 * (1 - (c + a) / 2) + q * s₁ ^ 2 * ((c + a) / 2) := by
    nlinarith [hp_eq, hca]
  have hca_sq : (c - a) ^ 2 =
      p * r₁ ^ 2 * ((c - a) / 2) - q * s₁ ^ 2 * ((c - a) / 2) := by
    nlinarith [hca]
  have ha_le : |a| ≤ r₁ := Complex.abs_re_le_norm z₁
  have hc_le : |c| ≤ A * r₁ := by
    have : ‖z₂‖ = A * r₁ := by
      have hdiv : A = ‖z₂‖ / r₁ := by simp [A, r₁]
      rw [hdiv, div_mul_cancel₀ _ hr₁.ne']
    exact this ▸ Complex.abs_re_le_norm z₂
  have h1a_le : |1 - a| ≤ s₁ := by simpa [a] using Complex.abs_re_le_norm (1 - z₁)
  have h1c_le : |1 - c| ≤ B * s₁ := by
    have : ‖1 - z₂‖ = B * s₁ := by
      have hdiv : B = ‖1 - z₂‖ / s₁ := by simp [B, s₁]
      rw [hdiv, div_mul_cancel₀ _ hs₁.ne']
    simpa [c] using this ▸ Complex.abs_re_le_norm (1 - z₂)
  have hsum1 : |1 - (c + a) / 2| + |(c - a) / 2| ≤ max 1 B * s₁ := by
    have h1 := abs_sub_add_abs_add_le (1 - c) (1 - a)
    have heq1 : |(1 - c) - (1 - a)| = |c - a| := by rw [← abs_neg]; ring_nf
    have heq2 : |(1 - c) + (1 - a)| = |2 - (c + a)| := by ring_nf
    rw [heq1, heq2] at h1
    have h2 : max |1 - c| |1 - a| ≤ max 1 B * s₁ :=
      max_le (h1c_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs₁.le))
        (h1a_le.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 B) hs₁.le))
    have h3 : |1 - (c + a) / 2| = |2 - (c + a)| / 2 := by
      rw [show 1 - (c + a) / 2 = (2 - (c + a)) / 2 by ring, abs_div]; norm_num
    have h4 : |(c - a) / 2| = |c - a| / 2 := by rw [abs_div]; norm_num
    linarith
  have hsum2 : |(c + a) / 2| + |(c - a) / 2| ≤ max 1 A * r₁ := by
    have h1 := abs_sub_add_abs_add_le c a
    have h2 : max |c| |a| ≤ max 1 A * r₁ :=
      max_le (hc_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr₁.le))
        (ha_le.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 A) hr₁.le))
    have h3 : |(c + a) / 2| = |c + a| / 2 := by rw [abs_div]; norm_num
    have h4 : |(c - a) / 2| = |c - a| / 2 := by rw [abs_div]; norm_num
    linarith
  have hdist_sq : ‖z₂ - z₁‖ ^ 2 ≤ (c - a) ^ 2 + |d ^ 2 - b ^ 2| := by
    have h1 : ‖z₂ - z₁‖ ^ 2 = (c - a) ^ 2 + (d - b) ^ 2 := by
      have := hnorm_sq (z₂ - z₁); simpa [a, b, c, d] using this
    have h2 : (d - b) ^ 2 ≤ |d ^ 2 - b ^ 2| := by
      have : (d - b) ^ 2 ≤ |d - b| * |d + b| := by
        rw [← sq_abs (d - b), sq]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rcases mul_nonneg_iff.mp him with ⟨hb0, hd0⟩ | ⟨hb0, hd0⟩
        · rw [abs_of_nonneg (by linarith : 0 ≤ d + b)]
          cases abs_cases (d - b) <;> linarith
        · rw [abs_of_nonpos (by linarith : d + b ≤ 0)]
          cases abs_cases (d - b) <;> linarith
      rwa [← abs_mul, show (d - b) * (d + b) = d ^ 2 - b ^ 2 by ring] at this
    linarith
  have hca_le : (c - a) ^ 2 ≤
      |p| * r₁ ^ 2 * |(c - a) / 2| + |q| * s₁ ^ 2 * |(c - a) / 2| := by
    rw [hca_sq]
    calc p * r₁ ^ 2 * ((c - a) / 2) - q * s₁ ^ 2 * ((c - a) / 2)
        ≤ |p * r₁ ^ 2 * ((c - a) / 2)| + |q * s₁ ^ 2 * ((c - a) / 2)| := by
          linarith [le_abs_self (p * r₁ ^ 2 * ((c - a) / 2)),
                    neg_le_abs (q * s₁ ^ 2 * ((c - a) / 2))]
      _ = |p| * r₁ ^ 2 * |(c - a) / 2| + |q| * s₁ ^ 2 * |(c - a) / 2| := by
          simp [abs_mul, abs_of_nonneg (sq_nonneg r₁), abs_of_nonneg (sq_nonneg s₁)]
  have hdb_le : |d ^ 2 - b ^ 2| ≤
      |p| * r₁ ^ 2 * |1 - (c + a) / 2| + |q| * s₁ ^ 2 * |(c + a) / 2| := by
    rw [hdb_sq]
    calc |p * r₁ ^ 2 * (1 - (c + a) / 2) + q * s₁ ^ 2 * ((c + a) / 2)|
        ≤ |p * r₁ ^ 2 * (1 - (c + a) / 2)| + |q * s₁ ^ 2 * ((c + a) / 2)| := abs_add_le _ _
      _ = |p| * r₁ ^ 2 * |1 - (c + a) / 2| + |q| * s₁ ^ 2 * |(c + a) / 2| := by
          simp [abs_mul, abs_of_nonneg (sq_nonneg r₁), abs_of_nonneg (sq_nonneg s₁)]
  calc ‖z₂ - z₁‖ ^ 2
      ≤ |p| * r₁ ^ 2 * (|1 - (c + a) / 2| + |(c - a) / 2|) +
        |q| * s₁ ^ 2 * (|(c + a) / 2| + |(c - a) / 2|) := by linarith
    _ ≤ |p| * r₁ ^ 2 * (max 1 B * s₁) + |q| * s₁ ^ 2 * (max 1 A * r₁) := by gcongr
    _ = (|p| * max 1 B * r₁ + |q| * max 1 A * s₁) * (r₁ * s₁) := by ring
    _ ≤ (|p| * max 1 B * M₁ + |q| * max 1 A * M₁) * (r₁ * s₁) := by gcongr
    _ = (|p| * max 1 B + |q| * max 1 A) * r₁ * s₁ * M₁ := by ring

private lemma one_add_sq_le_two_max_sq {x : ℝ} (hx : 0 ≤ x) :
    1 + x ^ 2 ≤ 2 * (max 1 x) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (max 1 x) ^ 2 := one_le_pow₀ (le_max_left 1 x)
  have h2 : x ^ 2 ≤ (max 1 x) ^ 2 := pow_le_pow_left₀ hx (le_max_right 1 x) 2
  linarith

private lemma avg_sq_le {u v : ℝ} : ((u + v) / 2) ^ 2 ≤ (u ^ 2 + v ^ 2) / 2 := by
  nlinarith [sq_nonneg (u - v)]

private lemma cs_pair_sq_le (p q u₁ u₂ v₁ v₂ R₁ R₂ : ℝ)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hu : u₁ ^ 2 + u₂ ^ 2 ≤ R₁ ^ 2) (hv : v₁ ^ 2 + v₂ ^ 2 ≤ R₂ ^ 2) :
    (p * u₁ + q * v₁) ^ 2 + (p * u₂ + q * v₂) ^ 2 ≤ (|p| * R₁ + |q| * R₂) ^ 2 := by
  have hcross : (u₁ * v₁ + u₂ * v₂) ^ 2 ≤ (R₁ * R₂) ^ 2 := by
    calc (u₁ * v₁ + u₂ * v₂) ^ 2
        ≤ (u₁ ^ 2 + u₂ ^ 2) * (v₁ ^ 2 + v₂ ^ 2) := by nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]
      _ ≤ R₁ ^ 2 * R₂ ^ 2 := mul_le_mul hu hv (by positivity) (by positivity)
      _ = (R₁ * R₂) ^ 2 := by ring
  have hdot : |u₁ * v₁ + u₂ * v₂| ≤ R₁ * R₂ :=
    le_of_sq_le_sq (by rw [sq_abs]; exact hcross) (mul_nonneg hR₁ hR₂)
  have hmul : p * q * (u₁ * v₁ + u₂ * v₂) ≤ |p| * |q| * (R₁ * R₂) := by
    calc p * q * (u₁ * v₁ + u₂ * v₂) ≤ |p * q * (u₁ * v₁ + u₂ * v₂)| := le_abs_self _
      _ = |p| * |q| * |u₁ * v₁ + u₂ * v₂| := by simp [abs_mul]
      _ ≤ |p| * |q| * (R₁ * R₂) := mul_le_mul_of_nonneg_left hdot (by positivity)
  have hp2 : p ^ 2 * (u₁ ^ 2 + u₂ ^ 2) ≤ |p| ^ 2 * R₁ ^ 2 := by
    rw [sq_abs]; exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have hq2 : q ^ 2 * (v₁ ^ 2 + v₂ ^ 2) ≤ |q| ^ 2 * R₂ ^ 2 := by
    rw [sq_abs]; exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  calc (p * u₁ + q * v₁) ^ 2 + (p * u₂ + q * v₂) ^ 2
      = p ^ 2 * (u₁ ^ 2 + u₂ ^ 2) + q ^ 2 * (v₁ ^ 2 + v₂ ^ 2) + 2 * (p * q * (u₁ * v₁ + u₂ * v₂)) := by ring
    _ ≤ |p| ^ 2 * R₁ ^ 2 + |q| ^ 2 * R₂ ^ 2 + 2 * (|p| * |q| * (R₁ * R₂)) := by linarith
    _ = (|p| * R₁ + |q| * R₂) ^ 2 := by ring

/-- Exact 1.000 Cauchy–Schwarz transverse 2-circle inequality! -/
lemma two_circle_transverse_le {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hw₁ : 1 - z₁ ≠ 0)
    (him : 0 ≤ z₁.im * z₂.im) :
    ‖z₂ - z₁‖ * |z₁.im| ≤
      (|‖z₂ / z₁‖ ^ 2 - 1| * max 1 ‖(1 - z₂) / (1 - z₁)‖ +
       |‖(1 - z₂) / (1 - z₁)‖ ^ 2 - 1| * max 1 ‖z₂ / z₁‖) *
      ‖z₁‖ * ‖1 - z₁‖ * max 1 (max ‖z₁‖ ‖1 - z₁‖) := by
  set a := z₁.re; set b := z₁.im; set c := z₂.re; set d := z₂.im
  set r₁ := ‖z₁‖; set s₁ := ‖1 - z₁‖
  set A := ‖z₂ / z₁‖; set B := ‖(1 - z₂) / (1 - z₁)‖
  set M₁ := max 1 (max r₁ s₁)
  set p := A ^ 2 - 1; set q := B ^ 2 - 1
  have hr₁ : 0 < r₁ := norm_pos_iff.mpr hz₁
  have hs₁ : 0 < s₁ := norm_pos_iff.mpr hw₁
  have hr₁_le : r₁ ≤ M₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hs₁_le : s₁ ≤ M₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz₁_sq : r₁ ^ 2 = a ^ 2 + b ^ 2 := hnorm_sq z₁
  have hw₁_sq : s₁ ^ 2 = (1 - a) ^ 2 + b ^ 2 := by
    have := hnorm_sq (1 - z₁); simpa [a, b] using this
  have hA_sq : A ^ 2 * r₁ ^ 2 = c ^ 2 + d ^ 2 := by
    have hdiv : A = ‖z₂‖ / r₁ := by simp [A, r₁]
    rw [hdiv, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr₁.ne'), hnorm_sq z₂]
  have hB_sq : B ^ 2 * s₁ ^ 2 = (1 - c) ^ 2 + d ^ 2 := by
    have hdiv : B = ‖1 - z₂‖ / s₁ := by simp [B, s₁]
    rw [hdiv, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs₁.ne')]
    have := hnorm_sq (1 - z₂); simpa [c, d] using this
  have hp_eq : p * r₁ ^ 2 = (c ^ 2 - a ^ 2) + (d ^ 2 - b ^ 2) := by
    dsimp [p]; linarith [hA_sq, hz₁_sq]
  have hq_eq : q * s₁ ^ 2 = ((1 - c) ^ 2 - (1 - a) ^ 2) + (d ^ 2 - b ^ 2) := by
    dsimp [q]; linarith [hB_sq, hw₁_sq]
  have hca : 2 * (c - a) = p * r₁ ^ 2 - q * s₁ ^ 2 := by linarith [hp_eq, hq_eq]
  have hdb_sq : d ^ 2 - b ^ 2 =
      p * r₁ ^ 2 * (1 - (c + a) / 2) + q * s₁ ^ 2 * ((c + a) / 2) := by
    nlinarith [hp_eq, hca]
  have hbd_sq : (d - b) ^ 2 * b ^ 2 ≤ (d ^ 2 - b ^ 2) ^ 2 := by
    have hsum_ge : b ^ 2 ≤ (d + b) ^ 2 := by nlinarith [him]
    calc (d - b) ^ 2 * b ^ 2 ≤ (d - b) ^ 2 * (d + b) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg _)
      _ = (d ^ 2 - b ^ 2) ^ 2 := by ring
  have hlhs_sq : (‖z₂ - z₁‖ * |b|) ^ 2 ≤ b ^ 2 * (c - a) ^ 2 + (d ^ 2 - b ^ 2) ^ 2 := by
    have h1 : ‖z₂ - z₁‖ ^ 2 = (c - a) ^ 2 + (d - b) ^ 2 := by
      have := hnorm_sq (z₂ - z₁); simpa [a, b, c, d] using this
    rw [mul_pow, sq_abs, h1]; nlinarith [hbd_sq]
  -- Exact Cauchy–Schwarz: (p*u₁ + q*v₁)² + (p*u₂ + q*v₂)² ≤ (|p|*R₁ + |q|*R₂)²
  set u₁ := r₁ ^ 2 * (b / 2)
  set u₂ := r₁ ^ 2 * (1 - (c + a) / 2)
  set v₁ := -(s₁ ^ 2 * (b / 2))
  set v₂ := s₁ ^ 2 * ((c + a) / 2)
  have hcs_eq : b ^ 2 * (c - a) ^ 2 + (d ^ 2 - b ^ 2) ^ 2 =
      (p * u₁ + q * v₁) ^ 2 + (p * u₂ + q * v₂) ^ 2 := by
    have h1 : b * (c - a) = p * u₁ + q * v₁ := by
      dsimp [u₁, v₁]
      calc b * (c - a) = (b / 2) * (2 * (c - a)) := by ring
        _ = (b / 2) * (p * r₁ ^ 2 - q * s₁ ^ 2) := by rw [hca]
        _ = p * (r₁ ^ 2 * (b / 2)) + q * -(s₁ ^ 2 * (b / 2)) := by ring
    have h2 : d ^ 2 - b ^ 2 = p * u₂ + q * v₂ := by dsimp [u₂, v₂]; linarith [hdb_sq]
    rw [← h1, ← h2]; ring
  have hu_le : u₁ ^ 2 + u₂ ^ 2 ≤ (r₁ ^ 2 * max 1 B * s₁) ^ 2 := by
    have h1 : (1 - (c + a) / 2) ^ 2 ≤ ((1 - a) ^ 2 + (1 - c) ^ 2) / 2 := by
      have := avg_sq_le (u := 1 - a) (v := 1 - c)
      rwa [show (1 - a + (1 - c)) / 2 = 1 - (c + a) / 2 by ring] at this
    have h2 : b ^ 2 / 4 + (1 - (c + a) / 2) ^ 2 ≤ s₁ ^ 2 / 2 + B ^ 2 * s₁ ^ 2 / 2 := by
      linarith [h1, hw₁_sq, hB_sq, sq_nonneg b, sq_nonneg d]
    have h3 : (1 : ℝ) + B ^ 2 ≤ 2 * (max 1 B) ^ 2 := one_add_sq_le_two_max_sq (norm_nonneg _)
    have heq : u₁ ^ 2 + u₂ ^ 2 = r₁ ^ 4 * (b ^ 2 / 4 + (1 - (c + a) / 2) ^ 2) := by
      dsimp [u₁, u₂]; ring
    rw [heq]
    calc r₁ ^ 4 * (b ^ 2 / 4 + (1 - (c + a) / 2) ^ 2)
        ≤ r₁ ^ 4 * (s₁ ^ 2 * (1 + B ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr₁.le 4)
      _ ≤ r₁ ^ 4 * (s₁ ^ 2 * (max 1 B) ^ 2) :=
          mul_le_mul_of_nonneg_left (by
            have := mul_le_mul_of_nonneg_left h3 (sq_nonneg s₁); linarith) (pow_nonneg hr₁.le 4)
      _ = (r₁ ^ 2 * max 1 B * s₁) ^ 2 := by ring
  have hv_le : v₁ ^ 2 + v₂ ^ 2 ≤ (s₁ ^ 2 * max 1 A * r₁) ^ 2 := by
    have h1 : ((c + a) / 2) ^ 2 ≤ (a ^ 2 + c ^ 2) / 2 := by
      have := avg_sq_le (u := a) (v := c)
      rwa [add_comm a c] at this
    have h2 : b ^ 2 / 4 + ((c + a) / 2) ^ 2 ≤ r₁ ^ 2 / 2 + A ^ 2 * r₁ ^ 2 / 2 := by
      linarith [h1, hz₁_sq, hA_sq, sq_nonneg b, sq_nonneg d]
    have h3 : (1 : ℝ) + A ^ 2 ≤ 2 * (max 1 A) ^ 2 := one_add_sq_le_two_max_sq (norm_nonneg _)
    have heq : v₁ ^ 2 + v₂ ^ 2 = s₁ ^ 4 * (b ^ 2 / 4 + ((c + a) / 2) ^ 2) := by
      dsimp [v₁, v₂]; ring
    rw [heq]
    calc s₁ ^ 4 * (b ^ 2 / 4 + ((c + a) / 2) ^ 2)
        ≤ s₁ ^ 4 * (r₁ ^ 2 * (1 + A ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hs₁.le 4)
      _ ≤ s₁ ^ 4 * (r₁ ^ 2 * (max 1 A) ^ 2) :=
          mul_le_mul_of_nonneg_left (by
            have := mul_le_mul_of_nonneg_left h3 (sq_nonneg r₁); linarith) (pow_nonneg hs₁.le 4)
      _ = (s₁ ^ 2 * max 1 A * r₁) ^ 2 := by ring
  set R₁ := r₁ ^ 2 * max 1 B * s₁
  set R₂ := s₁ ^ 2 * max 1 A * r₁
  have hR₁_nn : 0 ≤ R₁ := by positivity
  have hR₂_nn : 0 ≤ R₂ := by positivity
  have hcs_final : (p * u₁ + q * v₁) ^ 2 + (p * u₂ + q * v₂) ^ 2 ≤ (|p| * R₁ + |q| * R₂) ^ 2 :=
    cs_pair_sq_le p q u₁ u₂ v₁ v₂ R₁ R₂ hR₁_nn hR₂_nn hu_le hv_le
  have hsq_final : (‖z₂ - z₁‖ * |b|) ^ 2 ≤ ((|p| * max 1 B + |q| * max 1 A) * r₁ * s₁ * M₁) ^ 2 := by
    have hRle : |p| * R₁ + |q| * R₂ ≤ (|p| * max 1 B + |q| * max 1 A) * r₁ * s₁ * M₁ := by
      dsimp [R₁, R₂]
      calc |p| * (r₁ ^ 2 * max 1 B * s₁) + |q| * (s₁ ^ 2 * max 1 A * r₁)
          = (|p| * max 1 B * r₁ + |q| * max 1 A * s₁) * (r₁ * s₁) := by ring
        _ ≤ (|p| * max 1 B * M₁ + |q| * max 1 A * M₁) * (r₁ * s₁) := by gcongr
        _ = (|p| * max 1 B + |q| * max 1 A) * r₁ * s₁ * M₁ := by ring
    exact hlhs_sq.trans (hcs_eq.le.trans (hcs_final.trans
      (pow_le_pow_left₀ (by positivity) hRle 2)))
  exact le_of_sq_le_sq hsq_final (by positivity)

/-- Factor bound `(|A² - 1| max 1 B + |B² - 1| max 1 A) ≤ 2 η exp (2 t⁺ + 2 s⁺)`. -/
lemma pq_factor_le_exp {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    |A ^ 2 - 1| * max 1 B + |B ^ 2 - 1| * max 1 A ≤
      2 * (|Real.log A| + |Real.log B|) * Real.exp (2 * max 0 (Real.log A) + 2 * max 0 (Real.log B)) := by
  set t := Real.log A; set s := Real.log B
  have hAeq : A = Real.exp t := (Real.exp_log hA).symm
  have hBeq : B = Real.exp s := (Real.exp_log hB).symm
  have hA2 : A ^ 2 = Real.exp (2 * t) := by rw [hAeq, ← Real.exp_nat_mul]; ring_nf
  have hB2 : B ^ 2 = Real.exp (2 * s) := by rw [hBeq, ← Real.exp_nat_mul]; ring_nf
  have hmax_exp : ∀ x : ℝ, max 1 (Real.exp x) ≤ Real.exp (2 * max 0 x) := fun x =>
    max_le (Real.one_le_exp (by linarith [le_max_left 0 x]))
      (Real.exp_le_exp.mpr (by linarith [le_max_left 0 x, le_max_right 0 x]))
  have hmaxB : max 1 B ≤ Real.exp (2 * max 0 s) := hBeq ▸ hmax_exp s
  have hmaxA : max 1 A ≤ Real.exp (2 * max 0 t) := hAeq ▸ hmax_exp t
  rw [hA2, hB2]
  have h1 := mul_le_mul (abs_exp_two_sub_one_le t) hmaxB (by positivity) (by positivity)
  have h2 := mul_le_mul (abs_exp_two_sub_one_le s) hmaxA (by positivity) (by positivity)
  rw [mul_assoc, ← Real.exp_add] at h1
  rw [mul_assoc, ← Real.exp_add, add_comm (2 * max 0 s)] at h2
  linarith

/-- Symmetric `G_ij = ‖z₁ - z₂‖² / √(‖z₁‖‖1-z₁‖‖z₂‖‖1-z₂‖)`. -/
noncomputable def Gc (z₁ z₂ : ℂ) : ℝ :=
  ‖z₁ - z₂‖ ^ 2 / Real.sqrt (‖z₁‖ * ‖1 - z₁‖ * ‖z₂‖ * ‖1 - z₂‖)

/-- Trivial cap `B1`: `Gc z₁ z₂ ≤ 4 · exp η`. -/
lemma Gc_le_four_exp {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hw₁ : 1 - z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) (hw₂ : 1 - z₂ ≠ 0) :
    Gc z₁ z₂ ≤ 4 * Real.exp (|Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖|) := by
  have hr₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
  have hs₁ : 0 < ‖1 - z₁‖ := norm_pos_iff.mpr hw₁
  have hr₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
  have hs₂ : 0 < ‖1 - z₂‖ := norm_pos_iff.mpr hw₂
  have hden : 0 < Real.sqrt (‖z₁‖ * ‖1 - z₁‖ * ‖z₂‖ * ‖1 - z₂‖) := by positivity
  rw [Gc, div_le_iff₀ hden]
  set r₁ := ‖z₁‖; set s₁ := ‖1 - z₁‖; set r₂ := ‖z₂‖; set s₂ := ‖1 - z₂‖
  have hlogA : |Real.log (r₂ / r₁)| = |Real.log ‖z₂ / z₁‖| := by rw [norm_div]
  have hlogB : |Real.log (s₂ / s₁)| = |Real.log ‖(1 - z₂) / (1 - z₁)‖| := by rw [norm_div]
  rw [← hlogA, ← hlogB]
  have hratio_gen : ∀ u v : ℝ, 0 < u → 0 < v →
      (u + v) ^ 2 ≤ 4 * Real.exp |Real.log (v / u)| * (u * v) := by
    intro u v hu hv
    have h1 : v / u ≤ Real.exp |Real.log (v / u)| := by
      have := Real.exp_le_exp.mpr (le_abs_self (Real.log (v / u)))
      rwa [Real.exp_log (div_pos hv hu)] at this
    have h2 : u / v ≤ Real.exp |Real.log (v / u)| := by
      have hle : Real.log (u / v) ≤ |Real.log (v / u)| := by
        rw [Real.log_div hu.ne' hv.ne', Real.log_div hv.ne' hu.ne']
        linarith [neg_le_abs (Real.log v - Real.log u)]
      have := Real.exp_le_exp.mpr hle
      rwa [Real.exp_log (div_pos hu hv)] at this
    have h3 : 1 ≤ Real.exp |Real.log (v / u)| := Real.one_le_exp (abs_nonneg _)
    have hid : (u + v) ^ 2 = (v / u + 2 + u / v) * (u * v) := by field_simp; ring
    rw [hid]; gcongr; linarith
  rcases le_total (r₁ * r₂) (s₁ * s₂) with h | h
  · have hsq : r₁ * r₂ ≤ Real.sqrt (r₁ * s₁ * r₂ * s₂) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ r₁ * r₂)]
      exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hr₁.le hr₂.le])
    have htri : ‖z₁ - z₂‖ ≤ r₁ + r₂ := norm_sub_le z₁ z₂
    have hexp_le : Real.exp |Real.log (r₂ / r₁)| ≤
        Real.exp (|Real.log (r₂ / r₁)| + |Real.log (s₂ / s₁)|) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg (Real.log (s₂ / s₁))])
    calc ‖z₁ - z₂‖ ^ 2 ≤ (r₁ + r₂) ^ 2 := by gcongr
      _ ≤ 4 * Real.exp |Real.log (r₂ / r₁)| * (r₁ * r₂) := hratio_gen r₁ r₂ hr₁ hr₂
      _ ≤ 4 * Real.exp (|Real.log (r₂ / r₁)| + |Real.log (s₂ / s₁)|) *
          Real.sqrt (r₁ * s₁ * r₂ * s₂) := by gcongr
  · have hsq : s₁ * s₂ ≤ Real.sqrt (r₁ * s₁ * r₂ * s₂) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ s₁ * s₂)]
      exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hs₁.le hs₂.le])
    have htri : ‖z₁ - z₂‖ ≤ s₁ + s₂ := by
      have : z₁ - z₂ = (1 - z₂) - (1 - z₁) := by ring
      rw [this]; linarith [norm_sub_le (1 - z₂) (1 - z₁)]
    have hexp_le : Real.exp |Real.log (s₂ / s₁)| ≤
        Real.exp (|Real.log (r₂ / r₁)| + |Real.log (s₂ / s₁)|) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg (Real.log (r₂ / r₁))])
    calc ‖z₁ - z₂‖ ^ 2 ≤ (s₁ + s₂) ^ 2 := by gcongr
      _ ≤ 4 * Real.exp |Real.log (s₂ / s₁)| * (s₁ * s₂) := hratio_gen s₁ s₂ hs₁ hs₂
      _ ≤ 4 * Real.exp (|Real.log (r₂ / r₁)| + |Real.log (s₂ / s₁)|) *
          Real.sqrt (r₁ * s₁ * r₂ * s₂) := by gcongr

/-- Symmetrized `W1`: if `z₁.im * z₂.im ≥ 0`, then `Gc z₁ z₂ ≤ 2 · u₁₂`. -/
lemma Gc_le_two_u {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hw₁ : 1 - z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) (hw₂ : 1 - z₂ ≠ 0) (him : 0 ≤ z₁.im * z₂.im) :
    Gc z₁ z₂ ≤ 2 * (|Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖|) *
      Real.exp (|Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖|) *
      Real.sqrt (max 1 (max ‖z₁‖ ‖1 - z₁‖) * max 1 (max ‖z₂‖ ‖1 - z₂‖)) := by
  set r₁ := ‖z₁‖; set s₁ := ‖1 - z₁‖; set r₂ := ‖z₂‖; set s₂ := ‖1 - z₂‖
  set M₁ := max 1 (max r₁ s₁); set M₂ := max 1 (max r₂ s₂)
  set t := Real.log ‖z₂ / z₁‖; set s := Real.log ‖(1 - z₂) / (1 - z₁)‖
  set η := |t| + |s|
  have hr₁ : 0 < r₁ := norm_pos_iff.mpr hz₁
  have hs₁ : 0 < s₁ := norm_pos_iff.mpr hw₁
  have hr₂ : 0 < r₂ := norm_pos_iff.mpr hz₂
  have hs₂ : 0 < s₂ := norm_pos_iff.mpr hw₂
  have h1 : ‖z₂ - z₁‖ ^ 2 ≤ 2 * η * Real.exp (2 * max 0 t + 2 * max 0 s) * (r₁ * s₁ * M₁) := by
    have hg := two_circle_golden_sq hz₁ hw₁ him
    have hp := pq_factor_le_exp (norm_pos_iff.mpr (div_ne_zero hz₂ hz₁))
                                (norm_pos_iff.mpr (div_ne_zero hw₂ hw₁))
    calc ‖z₂ - z₁‖ ^ 2
        ≤ (|‖z₂ / z₁‖ ^ 2 - 1| * max 1 ‖(1 - z₂) / (1 - z₁)‖ +
           |‖(1 - z₂) / (1 - z₁)‖ ^ 2 - 1| * max 1 ‖z₂ / z₁‖) * (r₁ * s₁ * M₁) := by linarith [hg]
      _ ≤ (2 * η * Real.exp (2 * max 0 t + 2 * max 0 s)) * (r₁ * s₁ * M₁) := by gcongr
  have hneg_t : Real.log ‖z₁ / z₂‖ = -t := by
    dsimp [t]; rw [norm_div, norm_div, Real.log_div hr₁.ne' hr₂.ne', Real.log_div hr₂.ne' hr₁.ne']; ring
  have hneg_s : Real.log ‖(1 - z₁) / (1 - z₂)‖ = -s := by
    dsimp [s]; rw [norm_div, norm_div, Real.log_div hs₁.ne' hs₂.ne', Real.log_div hs₂.ne' hs₁.ne']; ring
  have h2 : ‖z₂ - z₁‖ ^ 2 ≤ 2 * η * Real.exp (2 * max 0 (-t) + 2 * max 0 (-s)) * (r₂ * s₂ * M₂) := by
    have hg := two_circle_golden_sq hz₂ hw₂ (by linarith : 0 ≤ z₂.im * z₁.im)
    have hp := pq_factor_le_exp (norm_pos_iff.mpr (div_ne_zero hz₁ hz₂))
                                (norm_pos_iff.mpr (div_ne_zero hw₁ hw₂))
    rw [norm_sub_rev] at hg
    rw [hneg_t, hneg_s, abs_neg, abs_neg] at hp
    calc ‖z₂ - z₁‖ ^ 2
        ≤ (|‖z₁ / z₂‖ ^ 2 - 1| * max 1 ‖(1 - z₁) / (1 - z₂)‖ +
           |‖(1 - z₁) / (1 - z₂)‖ ^ 2 - 1| * max 1 ‖z₁ / z₂‖) * (r₂ * s₂ * M₂) := by linarith [hg]
      _ ≤ (2 * η * Real.exp (2 * max 0 (-t) + 2 * max 0 (-s))) * (r₂ * s₂ * M₂) := by gcongr
  have hprod : (‖z₂ - z₁‖ ^ 2) ^ 2 ≤
      (2 * η * Real.exp η * Real.sqrt (M₁ * M₂)) ^ 2 * (r₁ * s₁ * r₂ * s₂) := by
    have hexp_comb : Real.exp (2 * max 0 t + 2 * max 0 s) * Real.exp (2 * max 0 (-t) + 2 * max 0 (-s)) =
        Real.exp (2 * η) := by
      rw [← Real.exp_add]; congr 1
      have ht_abs : max 0 t + max 0 (-t) = |t| := by cases le_total 0 t <;> simp [abs_of_nonneg, abs_of_nonpos, *]
      have hs_abs : max 0 s + max 0 (-s) = |s| := by cases le_total 0 s <;> simp [abs_of_nonneg, abs_of_nonpos, *]
      linarith
    calc (‖z₂ - z₁‖ ^ 2) ^ 2 = ‖z₂ - z₁‖ ^ 2 * ‖z₂ - z₁‖ ^ 2 := sq _
      _ ≤ (2 * η * Real.exp (2 * max 0 t + 2 * max 0 s) * (r₁ * s₁ * M₁)) *
          (2 * η * Real.exp (2 * max 0 (-t) + 2 * max 0 (-s)) * (r₂ * s₂ * M₂)) :=
            mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = 4 * η ^ 2 * (Real.exp (2 * max 0 t + 2 * max 0 s) * Real.exp (2 * max 0 (-t) + 2 * max 0 (-s))) *
          (M₁ * M₂) * (r₁ * s₁ * r₂ * s₂) := by ring
      _ = 4 * η ^ 2 * Real.exp (2 * η) * (M₁ * M₂) * (r₁ * s₁ * r₂ * s₂) := by rw [hexp_comb]
      _ = (2 * η * Real.exp η * Real.sqrt (M₁ * M₂)) ^ 2 * (r₁ * s₁ * r₂ * s₂) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]; ring_nf
  have hden : 0 < Real.sqrt (r₁ * s₁ * r₂ * s₂) := by positivity
  rw [Gc, norm_sub_rev, div_le_iff₀ hden]
  have hsq : (‖z₂ - z₁‖ ^ 2) ^ 2 ≤
      (2 * η * Real.exp η * Real.sqrt (M₁ * M₂) * Real.sqrt (r₁ * s₁ * r₂ * s₂)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hprod
  exact le_of_sq_le_sq hsq (by positivity)

/-- Symmetrized `W2`: if `z₁.im * z₂.im ≥ 0`, then `Gc z₁ z₂ · (s₁ * s₂) ≤ 4 · u₁₂²`. -/
lemma Gc_mul_sin_le_four_u_sq {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hw₁ : 1 - z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) (hw₂ : 1 - z₂ ≠ 0) (him : 0 ≤ z₁.im * z₂.im) :
    Gc z₁ z₂ * (|z₁.im| / Real.sqrt (‖z₁‖ * ‖1 - z₁‖)) *
               (|z₂.im| / Real.sqrt (‖z₂‖ * ‖1 - z₂‖)) ≤
      4 * ((|Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖|) *
           Real.exp (|Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖|) *
           Real.sqrt (max 1 (max ‖z₁‖ ‖1 - z₁‖) * max 1 (max ‖z₂‖ ‖1 - z₂‖))) ^ 2 := by
  set r₁ := ‖z₁‖; set s₁ := ‖1 - z₁‖; set r₂ := ‖z₂‖; set s₂ := ‖1 - z₂‖
  set M₁ := max 1 (max r₁ s₁); set M₂ := max 1 (max r₂ s₂)
  set t := Real.log ‖z₂ / z₁‖; set s := Real.log ‖(1 - z₂) / (1 - z₁)‖
  set η := |t| + |s|
  have hr₁ : 0 < r₁ := norm_pos_iff.mpr hz₁
  have hs₁ : 0 < s₁ := norm_pos_iff.mpr hw₁
  have hr₂ : 0 < r₂ := norm_pos_iff.mpr hz₂
  have hs₂ : 0 < s₂ := norm_pos_iff.mpr hw₂
  have h1 : ‖z₂ - z₁‖ * |z₁.im| ≤
      2 * η * Real.exp (2 * max 0 t + 2 * max 0 s) * (r₁ * s₁ * M₁) := by
    have ht := two_circle_transverse_le hz₁ hw₁ him
    have hp := pq_factor_le_exp (norm_pos_iff.mpr (div_ne_zero hz₂ hz₁))
                                (norm_pos_iff.mpr (div_ne_zero hw₂ hw₁))
    calc ‖z₂ - z₁‖ * |z₁.im|
        ≤ (|‖z₂ / z₁‖ ^ 2 - 1| * max 1 ‖(1 - z₂) / (1 - z₁)‖ +
           |‖(1 - z₂) / (1 - z₁)‖ ^ 2 - 1| * max 1 ‖z₂ / z₁‖) * (r₁ * s₁ * M₁) := by linarith [ht]
      _ ≤ (2 * η * Real.exp (2 * max 0 t + 2 * max 0 s)) * (r₁ * s₁ * M₁) := by gcongr
  have hneg_t : Real.log ‖z₁ / z₂‖ = -t := by
    dsimp [t]; rw [norm_div, norm_div, Real.log_div hr₁.ne' hr₂.ne', Real.log_div hr₂.ne' hr₁.ne']; ring
  have hneg_s : Real.log ‖(1 - z₁) / (1 - z₂)‖ = -s := by
    dsimp [s]; rw [norm_div, norm_div, Real.log_div hs₁.ne' hs₂.ne', Real.log_div hs₂.ne' hs₁.ne']; ring
  have h2 : ‖z₂ - z₁‖ * |z₂.im| ≤
      2 * η * Real.exp (2 * max 0 (-t) + 2 * max 0 (-s)) * (r₂ * s₂ * M₂) := by
    have ht := two_circle_transverse_le hz₂ hw₂ (by linarith : 0 ≤ z₂.im * z₁.im)
    have hp := pq_factor_le_exp (norm_pos_iff.mpr (div_ne_zero hz₁ hz₂))
                                (norm_pos_iff.mpr (div_ne_zero hw₁ hw₂))
    rw [norm_sub_rev] at ht
    rw [hneg_t, hneg_s, abs_neg, abs_neg] at hp
    calc ‖z₂ - z₁‖ * |z₂.im|
        ≤ (|‖z₁ / z₂‖ ^ 2 - 1| * max 1 ‖(1 - z₁) / (1 - z₂)‖ +
           |‖(1 - z₁) / (1 - z₂)‖ ^ 2 - 1| * max 1 ‖z₁ / z₂‖) * (r₂ * s₂ * M₂) := by linarith [ht]
      _ ≤ (2 * η * Real.exp (2 * max 0 (-t) + 2 * max 0 (-s))) * (r₂ * s₂ * M₂) := by gcongr
  have hexp_comb : Real.exp (2 * max 0 t + 2 * max 0 s) * Real.exp (2 * max 0 (-t) + 2 * max 0 (-s)) =
      Real.exp (2 * η) := by
    rw [← Real.exp_add]; congr 1
    have ht_abs : max 0 t + max 0 (-t) = |t| := by cases le_total 0 t <;> simp [abs_of_nonneg, abs_of_nonpos, *]
    have hs_abs : max 0 s + max 0 (-s) = |s| := by cases le_total 0 s <;> simp [abs_of_nonneg, abs_of_nonpos, *]
    linarith
  have hprod : ‖z₂ - z₁‖ ^ 2 * |z₁.im| * |z₂.im| ≤
      4 * η ^ 2 * Real.exp (2 * η) * (M₁ * M₂) * (r₁ * s₁ * r₂ * s₂) := by
    calc ‖z₂ - z₁‖ ^ 2 * |z₁.im| * |z₂.im|
        = (‖z₂ - z₁‖ * |z₁.im|) * (‖z₂ - z₁‖ * |z₂.im|) := by ring
      _ ≤ (2 * η * Real.exp (2 * max 0 t + 2 * max 0 s) * (r₁ * s₁ * M₁)) *
          (2 * η * Real.exp (2 * max 0 (-t) + 2 * max 0 (-s)) * (r₂ * s₂ * M₂)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 4 * η ^ 2 * (Real.exp (2 * max 0 t + 2 * max 0 s) * Real.exp (2 * max 0 (-t) + 2 * max 0 (-s))) *
          (M₁ * M₂) * (r₁ * s₁ * r₂ * s₂) := by ring
      _ = 4 * η ^ 2 * Real.exp (2 * η) * (M₁ * M₂) * (r₁ * s₁ * r₂ * s₂) := by rw [hexp_comb]
  have hsq1 : Real.sqrt (r₁ * s₁) * Real.sqrt (r₂ * s₂) = Real.sqrt (r₁ * s₁ * r₂ * s₂) := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  have hlhs : Gc z₁ z₂ * (|z₁.im| / Real.sqrt (r₁ * s₁)) * (|z₂.im| / Real.sqrt (r₂ * s₂)) =
      (‖z₂ - z₁‖ ^ 2 * |z₁.im| * |z₂.im|) / (r₁ * s₁ * r₂ * s₂) := by
    rw [Gc, norm_sub_rev]
    calc ‖z₂ - z₁‖ ^ 2 / Real.sqrt (r₁ * s₁ * r₂ * s₂) * (|z₁.im| / Real.sqrt (r₁ * s₁)) *
          (|z₂.im| / Real.sqrt (r₂ * s₂))
        = (‖z₂ - z₁‖ ^ 2 * |z₁.im| * |z₂.im|) /
          (Real.sqrt (r₁ * s₁ * r₂ * s₂) * (Real.sqrt (r₁ * s₁) * Real.sqrt (r₂ * s₂))) := by ring
      _ = (‖z₂ - z₁‖ ^ 2 * |z₁.im| * |z₂.im|) / (Real.sqrt (r₁ * s₁ * r₂ * s₂) * Real.sqrt (r₁ * s₁ * r₂ * s₂)) := by
          rw [hsq1]
      _ = (‖z₂ - z₁‖ ^ 2 * |z₁.im| * |z₂.im|) / (r₁ * s₁ * r₂ * s₂) := by
          rw [Real.mul_self_sqrt (by positivity)]
  rw [hlhs, div_le_iff₀ (by positivity)]
  calc ‖z₂ - z₁‖ ^ 2 * |z₁.im| * |z₂.im|
      ≤ 4 * η ^ 2 * Real.exp (2 * η) * (M₁ * M₂) * (r₁ * s₁ * r₂ * s₂) := hprod
    _ = 4 * (η * Real.exp η * Real.sqrt (M₁ * M₂)) ^ 2 * (r₁ * s₁ * r₂ * s₂) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]; ring_nf

/-- Opposite-sign `B2`: if `z₁.im * z₂.im < 0`, then `Gc z₁ z₂ ≤ 2 · u₁₂ + 4 · s₁ * s₂`. -/
lemma Gc_le_two_u_add_sin {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hw₁ : 1 - z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) (hw₂ : 1 - z₂ ≠ 0) (him : z₁.im * z₂.im < 0) :
    Gc z₁ z₂ ≤ 2 * (|Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖|) *
      Real.exp (|Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖|) *
      Real.sqrt (max 1 (max ‖z₁‖ ‖1 - z₁‖) * max 1 (max ‖z₂‖ ‖1 - z₂‖)) +
      4 * (|z₁.im| / Real.sqrt (‖z₁‖ * ‖1 - z₁‖)) *
          (|z₂.im| / Real.sqrt (‖z₂‖ * ‖1 - z₂‖)) := by
  set z₂' := starRingEnd ℂ z₂
  have hnorm_z₂' : ‖z₂'‖ = ‖z₂‖ := Complex.norm_conj z₂
  have hnorm_w₂' : ‖1 - z₂'‖ = ‖1 - z₂‖ := by
    have : 1 - z₂' = starRingEnd ℂ (1 - z₂) := by simp [z₂']
    rw [this, Complex.norm_conj]
  have hz₂' : z₂' ≠ 0 := by rwa [ne_eq, ← norm_eq_zero, hnorm_z₂', norm_eq_zero]
  have hw₂' : 1 - z₂' ≠ 0 := by rwa [ne_eq, ← norm_eq_zero, hnorm_w₂', norm_eq_zero]
  have him' : 0 ≤ z₁.im * z₂'.im := by simp only [z₂', Complex.conj_im]; linarith
  have hW1 := Gc_le_two_u hz₁ hw₁ hz₂' hw₂' him'
  have hGc_split : Gc z₁ z₂ = Gc z₁ z₂' +
      4 * (|z₁.im| / Real.sqrt (‖z₁‖ * ‖1 - z₁‖)) *
          (|z₂.im| / Real.sqrt (‖z₂‖ * ‖1 - z₂‖)) := by
    have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hdiff : ‖z₁ - z₂‖ ^ 2 = ‖z₁ - z₂'‖ ^ 2 + 4 * |z₁.im| * |z₂.im| := by
      have h1 := hnorm_sq (z₁ - z₂)
      have h2 := hnorm_sq (z₁ - z₂')
      have hprod : |z₁.im| * |z₂.im| = -(z₁.im * z₂.im) := by
        rw [← abs_mul, abs_of_neg him]
      simp only [z₂', Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] at h1 h2
      linarith
    have hsq1 : Real.sqrt (‖z₁‖ * ‖1 - z₁‖) * Real.sqrt (‖z₂‖ * ‖1 - z₂‖) =
        Real.sqrt (‖z₁‖ * ‖1 - z₁‖ * ‖z₂‖ * ‖1 - z₂‖) := by
      rw [← Real.sqrt_mul (by positivity)]; ring_nf
    simp only [Gc, hnorm_z₂', hnorm_w₂', hdiff, add_div]
    congr 1
    calc 4 * |z₁.im| * |z₂.im| / Real.sqrt (‖z₁‖ * ‖1 - z₁‖ * ‖z₂‖ * ‖1 - z₂‖)
        = 4 * (|z₁.im| * |z₂.im|) / (Real.sqrt (‖z₁‖ * ‖1 - z₁‖) * Real.sqrt (‖z₂‖ * ‖1 - z₂‖)) := by
            rw [hsq1]; ring
      _ = 4 * (|z₁.im| / Real.sqrt (‖z₁‖ * ‖1 - z₁‖)) *
          (|z₂.im| / Real.sqrt (‖z₂‖ * ‖1 - z₂‖)) := by ring
  rw [hGc_split]
  have heq_u : |Real.log ‖z₂' / z₁‖| + |Real.log ‖(1 - z₂') / (1 - z₁)‖| =
      |Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖| := by
    simp [hnorm_z₂', hnorm_w₂']
  rw [heq_u, hnorm_z₂', hnorm_w₂'] at hW1
  linarith

/-- One-line log linearization: for any `x > 0` and `x₀ > 0`, `log x ≤ log x₀ + x / x₀ - 1`. -/
lemma log_le_linear {x x₀ : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) :
    Real.log x ≤ Real.log x₀ + x / x₀ - 1 := by
  have := Real.log_le_sub_one_of_pos (div_pos hx hx₀)
  rw [Real.log_div hx.ne' hx₀.ne'] at this
  linarith

private lemma hnum_Q_const :
    (Real.log 512 + 3 * (Real.log (3 / 111.5) - 1)) / 4 ≤ -190 / 100 := by
  have hx₀_pos : (0 : ℝ) < 3 / 111.5 := by norm_num
  have hl2 : Real.log 2 < 0.69315 := by linarith [Real.log_two_lt_d9]
  have h512 : Real.log 512 = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; norm_num
  have hlx0 : Real.log (3 / 111.5) ≤ -3.615 := by
    have : Real.exp 3.615 ≤ 1 / (3 / 111.5) := by
      have he1 : Real.exp 1 < 2.718282 := by linarith [Real.exp_one_lt_d9]
      have h3 : Real.exp 3 < 2.718282 ^ 3 := by
        rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      have h0615 : Real.exp 0.615 < 1.85 := by
        have h := Real.exp_bound (show |0.615| ≤ 1 by norm_num) (n := 6) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith [abs_sub_le_iff.mp h]
      have hcomb : Real.exp 3.615 = Real.exp 3 * Real.exp 0.615 := by
        rw [← Real.exp_add]; norm_num
      rw [hcomb]
      calc Real.exp 3 * Real.exp 0.615
          ≤ 2.718282 ^ 3 * 1.85 := mul_le_mul h3.le h0615.le (Real.exp_pos _).le (by norm_num)
        _ ≤ 1 / (3 / 111.5) := by norm_num
    have hlog := Real.log_le_log (Real.exp_pos 3.615) this
    rw [Real.log_exp, Real.log_div one_ne_zero hx₀_pos.ne', Real.log_one, zero_sub] at hlog
    linarith
  linarith

private lemma four_tuple_alg_le {u₁₂ u₃₄ u₁₄ u₂₃ eu mu : ℝ}
    (hu₁₂ : 0 ≤ u₁₂) (hu₃₄ : 0 ≤ u₃₄) (hu₁₄ : 0 ≤ u₁₄) (hu₂₃ : 0 ≤ u₂₃) (heu : 0 < eu)
    (hS1 : u₁₂ * u₃₄ ≤ 4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu))
    (hS2 : u₁₄ * u₂₃ ≤ 4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu))
    (hsum : u₁₄ + u₂₃ ≤ 4 * eu * Real.exp (4 * eu + 2 * mu)) :
    16 * u₁₂ * u₃₄ * u₁₄ * u₂₃ + 32 * u₁₂ * u₃₄ * u₁₄ + 32 * u₁₂ * u₃₄ * u₂₃ +
      256 * u₁₂ ^ 2 * u₃₄ ^ 2 ≤ 512 * eu ^ 3 * Real.exp (4 * mu + 16.5 * eu) := by
  have hsq_exp : (4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu)) * (4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu)) =
      16 * eu ^ 4 * Real.exp (4 * mu + 8 * eu) := by
    rw [show (4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu)) * (4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu)) =
        16 * eu ^ 4 * (Real.exp (4 * eu + 2 * mu) * Real.exp (4 * eu + 2 * mu)) by ring, ← Real.exp_add]
    congr 2; ring
  have h16 : 16 * u₁₂ * u₃₄ * u₁₄ * u₂₃ ≤ 256 * eu ^ 4 * Real.exp (4 * mu + 8 * eu) := by
    have h := mul_le_mul hS1 hS2 (mul_nonneg hu₁₄ hu₂₃) (by positivity)
    rw [hsq_exp] at h
    calc 16 * u₁₂ * u₃₄ * u₁₄ * u₂₃ = 16 * ((u₁₂ * u₃₄) * (u₁₄ * u₂₃)) := by ring
      _ ≤ 16 * (16 * eu ^ 4 * Real.exp (4 * mu + 8 * eu)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 256 * eu ^ 4 * Real.exp (4 * mu + 8 * eu) := by ring
  have h32 : 32 * u₁₂ * u₃₄ * u₁₄ + 32 * u₁₂ * u₃₄ * u₂₃ ≤
      512 * eu ^ 3 * Real.exp (4 * mu + 8 * eu) := by
    have h := mul_le_mul hS1 hsum (add_nonneg hu₁₄ hu₂₃) (by positivity)
    have heq : (4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu)) * (4 * eu * Real.exp (4 * eu + 2 * mu)) =
        16 * eu ^ 3 * Real.exp (4 * mu + 8 * eu) := by
      rw [show (4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu)) * (4 * eu * Real.exp (4 * eu + 2 * mu)) =
          16 * eu ^ 3 * (Real.exp (4 * eu + 2 * mu) * Real.exp (4 * eu + 2 * mu)) by ring, ← Real.exp_add]
      congr 2; ring
    rw [heq] at h
    calc 32 * u₁₂ * u₃₄ * u₁₄ + 32 * u₁₂ * u₃₄ * u₂₃ = 32 * ((u₁₂ * u₃₄) * (u₁₄ + u₂₃)) := by ring
      _ ≤ 32 * (16 * eu ^ 3 * Real.exp (4 * mu + 8 * eu)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 512 * eu ^ 3 * Real.exp (4 * mu + 8 * eu) := by ring
  have h256 : 256 * u₁₂ ^ 2 * u₃₄ ^ 2 ≤ 4096 * eu ^ 4 * Real.exp (4 * mu + 8 * eu) := by
    have h := mul_le_mul hS1 hS1 (mul_nonneg hu₁₂ hu₃₄) (by positivity)
    rw [hsq_exp] at h
    calc 256 * u₁₂ ^ 2 * u₃₄ ^ 2 = 256 * ((u₁₂ * u₃₄) * (u₁₂ * u₃₄)) := by ring
      _ ≤ 256 * (16 * eu ^ 4 * Real.exp (4 * mu + 8 * eu)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 4096 * eu ^ 4 * Real.exp (4 * mu + 8 * eu) := by ring
  have hpoly : 512 * eu ^ 3 + 4352 * eu ^ 4 ≤ 512 * eu ^ 3 * Real.exp (8.5 * eu) := by
    have h1 : 1 + 8.5 * eu ≤ Real.exp (8.5 * eu) := by linarith [Real.add_one_le_exp (8.5 * eu)]
    calc 512 * eu ^ 3 + 4352 * eu ^ 4 = 512 * eu ^ 3 * (1 + 8.5 * eu) := by ring
      _ ≤ 512 * eu ^ 3 * Real.exp (8.5 * eu) := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc _ ≤ (512 * eu ^ 3 + 4352 * eu ^ 4) * Real.exp (4 * mu + 8 * eu) := by linarith
    _ ≤ (512 * eu ^ 3 * Real.exp (8.5 * eu)) * Real.exp (4 * mu + 8 * eu) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = 512 * eu ^ 3 * Real.exp (4 * mu + 16.5 * eu) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Exact 4-tuple miracle inequality. -/
lemma four_tuple_log_le {z₁ z₂ z₃ z₄ : ℂ}
    (hz₁ : z₁ ≠ 0) (hw₁ : 1 - z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) (hw₂ : 1 - z₂ ≠ 0)
    (hz₃ : z₃ ≠ 0) (hw₃ : 1 - z₃ ≠ 0)
    (hz₄ : z₄ ≠ 0) (hw₄ : 1 - z₄ ≠ 0)
    (hi₁ : 0 ≤ z₁.im) (hi₂ : 0 ≤ z₂.im) (hi₃ : z₃.im < 0) (hi₄ : z₄.im < 0)
    (hd₁₂ : z₁ ≠ z₂) (hd₃₄ : z₃ ≠ z₄)
    {e₁ e₂ e₃ e₄ m₁ m₂ m₃ m₄ : ℝ}
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃) (he₄ : 0 ≤ e₄)
    (hη₁₂ : |Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖| ≤ e₁ + e₂)
    (hη₃₄ : |Real.log ‖z₄ / z₃‖| + |Real.log ‖(1 - z₄) / (1 - z₃)‖| ≤ e₃ + e₄)
    (hη₁₄ : |Real.log ‖z₄ / z₁‖| + |Real.log ‖(1 - z₄) / (1 - z₁)‖| ≤ e₁ + e₄)
    (hη₂₃ : |Real.log ‖z₃ / z₂‖| + |Real.log ‖(1 - z₃) / (1 - z₂)‖| ≤ e₂ + e₃)
    (hM₁ : Real.log (max 1 (max ‖z₁‖ ‖1 - z₁‖)) ≤ m₁)
    (hM₂ : Real.log (max 1 (max ‖z₂‖ ‖1 - z₂‖)) ≤ m₂)
    (hM₃ : Real.log (max 1 (max ‖z₃‖ ‖1 - z₃‖)) ≤ m₃)
    (hM₄ : Real.log (max 1 (max ‖z₄‖ ‖1 - z₄‖)) ≤ m₄) :
    (Real.log (Gc z₁ z₂) + Real.log (Gc z₃ z₄) +
     Real.log (Gc z₁ z₄) + Real.log (Gc z₂ z₃)) / 4 ≤
      (-190 / 100 : ℝ) + (m₁ + m₂ + m₃ + m₄) / 4 + 32 * ((e₁ + e₂ + e₃ + e₄) / 4) := by
  set E := e₁ + e₂ + e₃ + e₄
  set eu := E / 4
  set mu := (m₁ + m₂ + m₃ + m₄) / 4
  set s₁ := |z₁.im| / Real.sqrt (‖z₁‖ * ‖1 - z₁‖)
  set s₂ := |z₂.im| / Real.sqrt (‖z₂‖ * ‖1 - z₂‖)
  set s₃ := |z₃.im| / Real.sqrt (‖z₃‖ * ‖1 - z₃‖)
  set s₄ := |z₄.im| / Real.sqrt (‖z₄‖ * ‖1 - z₄‖)
  have hs_le1 : ∀ z : ℂ, z ≠ 0 → 1 - z ≠ 0 →
      |z.im| / Real.sqrt (‖z‖ * ‖1 - z‖) ≤ 1 := by
    intro z hz hw
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hs : 0 < ‖1 - z‖ := norm_pos_iff.mpr hw
    rw [div_le_one (by positivity)]
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have h2 : |z.im| ≤ ‖1 - z‖ := by simpa using Complex.abs_im_le_norm (1 - z)
    rw [← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) hr.le)
  have hs₁_0 : 0 ≤ s₁ := by positivity
  have hs₂_0 : 0 ≤ s₂ := by positivity
  have hs₃_0 : 0 ≤ s₃ := by positivity
  have hs₄_0 : 0 ≤ s₄ := by positivity
  have hs₁_1 : s₁ ≤ 1 := hs_le1 z₁ hz₁ hw₁
  have hs₂_1 : s₂ ≤ 1 := hs_le1 z₂ hz₂ hw₂
  have hs₃_1 : s₃ ≤ 1 := hs_le1 z₃ hz₃ hw₃
  have hs₄_1 : s₄ ≤ 1 := hs_le1 z₄ hz₄ hw₄
  have hGpos : ∀ a b : ℂ, a ≠ 0 → 1 - a ≠ 0 → b ≠ 0 → 1 - b ≠ 0 → a ≠ b → 0 < Gc a b := by
    intro a b ha hwa hb hwb hab
    unfold Gc
    exact div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) 2) (by positivity)
  have hG₁₂_pos := hGpos z₁ z₂ hz₁ hw₁ hz₂ hw₂ hd₁₂
  have hG₃₄_pos := hGpos z₃ z₄ hz₃ hw₃ hz₄ hw₄ hd₃₄
  have hG₁₄_pos := hGpos z₁ z₄ hz₁ hw₁ hz₄ hw₄ (by intro h; rw [h] at hi₁; linarith)
  have hG₂₃_pos := hGpos z₂ z₃ hz₂ hw₂ hz₃ hw₃ (by intro h; rw [h] at hi₂; linarith)
  let U : ℝ → ℝ → ℝ → ℝ → ℝ := fun ea eb ma mb =>
    (ea + eb) * Real.exp (ea + eb) * Real.exp ((ma + mb) / 2)
  have hU_nonneg : ∀ ea eb ma mb, 0 ≤ ea → 0 ≤ eb → 0 ≤ U ea eb ma mb := by
    intro ea eb ma mb hea heb; dsimp [U]; positivity
  have hsqrt_M : ∀ (a b : ℂ) (ma mb : ℝ),
      Real.log (max 1 (max ‖a‖ ‖1 - a‖)) ≤ ma →
      Real.log (max 1 (max ‖b‖ ‖1 - b‖)) ≤ mb →
      Real.sqrt (max 1 (max ‖a‖ ‖1 - a‖) * max 1 (max ‖b‖ ‖1 - b‖)) ≤ Real.exp ((ma + mb) / 2) := by
    intro a b ma mb ha hb
    have hMa : 0 < max 1 (max ‖a‖ ‖1 - a‖) := by positivity
    have hMb : 0 < max 1 (max ‖b‖ ‖1 - b‖) := by positivity
    have ha' : max 1 (max ‖a‖ ‖1 - a‖) ≤ Real.exp ma := by
      rw [← Real.exp_log hMa]; exact Real.exp_le_exp.mpr ha
    have hb' : max 1 (max ‖b‖ ‖1 - b‖) ≤ Real.exp mb := by
      rw [← Real.exp_log hMb]; exact Real.exp_le_exp.mpr hb
    calc Real.sqrt (max 1 (max ‖a‖ ‖1 - a‖) * max 1 (max ‖b‖ ‖1 - b‖))
        ≤ Real.sqrt (Real.exp ma * Real.exp mb) := Real.sqrt_le_sqrt (mul_le_mul ha' hb' hMb.le (Real.exp_pos ma).le)
      _ = Real.sqrt (Real.exp ((ma + mb) / 2) ^ 2) := by
          rw [← Real.exp_add, sq, ← Real.exp_add]; ring_nf
      _ = Real.exp ((ma + mb) / 2) := Real.sqrt_sq (Real.exp_pos _).le
  have hW1_gen : ∀ (a b : ℂ) (ea eb ma mb : ℝ),
      a ≠ 0 → 1 - a ≠ 0 → b ≠ 0 → 1 - b ≠ 0 → 0 ≤ a.im * b.im →
      |Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖| ≤ ea + eb →
      Real.log (max 1 (max ‖a‖ ‖1 - a‖)) ≤ ma →
      Real.log (max 1 (max ‖b‖ ‖1 - b‖)) ≤ mb →
      Gc a b ≤ 2 * U ea eb ma mb := by
    intro a b ea eb ma mb ha hwa hb hwb him hη hma hmb
    have h := Gc_le_two_u ha hwa hb hwb him
    have hsm := hsqrt_M a b ma mb hma hmb
    have hexp := Real.exp_le_exp.mpr hη
    have hη_nn : 0 ≤ |Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖| := by positivity
    have heab_nn : 0 ≤ ea + eb := hη_nn.trans hη
    calc Gc a b ≤ 2 * (|Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖|) *
            Real.exp (|Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖|) *
            Real.sqrt (max 1 (max ‖a‖ ‖1 - a‖) * max 1 (max ‖b‖ ‖1 - b‖)) := h
      _ ≤ 2 * (ea + eb) * Real.exp (ea + eb) * Real.exp ((ma + mb) / 2) := by
            apply mul_le_mul _ hsm (by positivity) (by positivity)
            apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
            linarith
      _ = 2 * U ea eb ma mb := by dsimp [U]; ring
  have hW2_gen : ∀ (a b : ℂ) (ea eb ma mb : ℝ),
      a ≠ 0 → 1 - a ≠ 0 → b ≠ 0 → 1 - b ≠ 0 → 0 ≤ a.im * b.im →
      |Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖| ≤ ea + eb →
      Real.log (max 1 (max ‖a‖ ‖1 - a‖)) ≤ ma →
      Real.log (max 1 (max ‖b‖ ‖1 - b‖)) ≤ mb →
      Gc a b * (|a.im| / Real.sqrt (‖a‖ * ‖1 - a‖)) *
               (|b.im| / Real.sqrt (‖b‖ * ‖1 - b‖)) ≤ 4 * U ea eb ma mb ^ 2 := by
    intro a b ea eb ma mb ha hwa hb hwb him hη hma hmb
    have h := Gc_mul_sin_le_four_u_sq ha hwa hb hwb him
    have hsm := hsqrt_M a b ma mb hma hmb
    have hexp := Real.exp_le_exp.mpr hη
    have hη_nn : 0 ≤ |Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖| := by positivity
    have heab_nn : 0 ≤ ea + eb := hη_nn.trans hη
    have hbase : (|Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖|) *
        Real.exp (|Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖|) *
        Real.sqrt (max 1 (max ‖a‖ ‖1 - a‖) * max 1 (max ‖b‖ ‖1 - b‖)) ≤ U ea eb ma mb := by
      dsimp [U]
      apply mul_le_mul _ hsm (by positivity) (by positivity)
      exact mul_le_mul hη hexp (Real.exp_pos _).le heab_nn
    calc Gc a b * _ * _ ≤ 4 * _ ^ 2 := h
      _ ≤ 4 * U ea eb ma mb ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase 2) (by norm_num)
  have hB2_gen : ∀ (a b : ℂ) (ea eb ma mb : ℝ),
      a ≠ 0 → 1 - a ≠ 0 → b ≠ 0 → 1 - b ≠ 0 → a.im * b.im ≤ 0 →
      |Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖| ≤ ea + eb →
      Real.log (max 1 (max ‖a‖ ‖1 - a‖)) ≤ ma →
      Real.log (max 1 (max ‖b‖ ‖1 - b‖)) ≤ mb →
      Gc a b ≤ 2 * U ea eb ma mb +
        4 * (|a.im| / Real.sqrt (‖a‖ * ‖1 - a‖)) * (|b.im| / Real.sqrt (‖b‖ * ‖1 - b‖)) := by
    intro a b ea eb ma mb ha hwa hb hwb him hη hma hmb
    rcases lt_or_eq_of_le him with hlt | heq0
    · have h := Gc_le_two_u_add_sin ha hwa hb hwb hlt
      have hsm := hsqrt_M a b ma mb hma hmb
      have hexp := Real.exp_le_exp.mpr hη
      have hη_nn : 0 ≤ |Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖| := by positivity
      have heab_nn : 0 ≤ ea + eb := hη_nn.trans hη
      have hbase : 2 * (|Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖|) *
          Real.exp (|Real.log ‖b / a‖| + |Real.log ‖(1 - b) / (1 - a)‖|) *
          Real.sqrt (max 1 (max ‖a‖ ‖1 - a‖) * max 1 (max ‖b‖ ‖1 - b‖)) ≤ 2 * U ea eb ma mb := by
        dsimp [U]
        rw [show 2 * ((ea + eb) * Real.exp (ea + eb) * Real.exp ((ma + mb) / 2)) =
            2 * (ea + eb) * Real.exp (ea + eb) * Real.exp ((ma + mb) / 2) by ring]
        apply mul_le_mul _ hsm (by positivity) (by positivity)
        exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith)
      linarith
    · have h := hW1_gen a b ea eb ma mb ha hwa hb hwb (by linarith) hη hma hmb
      have hnn : 0 ≤ 4 * (|a.im| / Real.sqrt (‖a‖ * ‖1 - a‖)) * (|b.im| / Real.sqrt (‖b‖ * ‖1 - b‖)) := by positivity
      linarith
  have hW1_12 := hW1_gen z₁ z₂ e₁ e₂ m₁ m₂ hz₁ hw₁ hz₂ hw₂ (mul_nonneg hi₁ hi₂) hη₁₂ hM₁ hM₂
  have hW1_34 := hW1_gen z₃ z₄ e₃ e₄ m₃ m₄ hz₃ hw₃ hz₄ hw₄ (mul_nonneg_of_nonpos_of_nonpos hi₃.le hi₄.le) hη₃₄ hM₃ hM₄
  have hW2_12 := hW2_gen z₁ z₂ e₁ e₂ m₁ m₂ hz₁ hw₁ hz₂ hw₂ (mul_nonneg hi₁ hi₂) hη₁₂ hM₁ hM₂
  have hW2_34 := hW2_gen z₃ z₄ e₃ e₄ m₃ m₄ hz₃ hw₃ hz₄ hw₄ (mul_nonneg_of_nonpos_of_nonpos hi₃.le hi₄.le) hη₃₄ hM₃ hM₄
  have hB2_14 := hB2_gen z₁ z₄ e₁ e₄ m₁ m₄ hz₁ hw₁ hz₄ hw₄ (mul_nonpos_of_nonneg_of_nonpos hi₁ hi₄.le) hη₁₄ hM₁ hM₄
  have hB2_23 := hB2_gen z₂ z₃ e₂ e₃ m₂ m₃ hz₂ hw₂ hz₃ hw₃ (mul_nonpos_of_nonneg_of_nonpos hi₂ hi₃.le) hη₂₃ hM₂ hM₃
  set u₁₂ := U e₁ e₂ m₁ m₂; set u₃₄ := U e₃ e₄ m₃ m₄
  set u₁₄ := U e₁ e₄ m₁ m₄; set u₂₃ := U e₂ e₃ m₂ m₃
  have hu₁₂ := hU_nonneg e₁ e₂ m₁ m₂ he₁ he₂
  have hu₃₄ := hU_nonneg e₃ e₄ m₃ m₄ he₃ he₄
  have hu₁₄ := hU_nonneg e₁ e₄ m₁ m₄ he₁ he₄
  have hu₂₃ := hU_nonneg e₂ e₃ m₂ m₃ he₂ he₃
  have hP_le : Gc z₁ z₂ * Gc z₃ z₄ * Gc z₁ z₄ * Gc z₂ z₃ ≤
      16 * u₁₂ * u₃₄ * u₁₄ * u₂₃ +
      32 * u₁₂ * u₃₄ * u₁₄ +
      32 * u₁₂ * u₃₄ * u₂₃ +
      256 * u₁₂ ^ 2 * u₃₄ ^ 2 := by
    have h1234 := mul_le_mul hW1_12 hW1_34 hG₃₄_pos.le (by positivity)
    have hT1 : Gc z₁ z₂ * Gc z₃ z₄ * (2 * u₁₄) * (2 * u₂₃) ≤ 16 * u₁₂ * u₃₄ * u₁₄ * u₂₃ := by
      calc Gc z₁ z₂ * Gc z₃ z₄ * (2 * u₁₄) * (2 * u₂₃)
          = (Gc z₁ z₂ * Gc z₃ z₄) * (4 * u₁₄ * u₂₃) := by ring
        _ ≤ (2 * u₁₂ * (2 * u₃₄)) * (4 * u₁₄ * u₂₃) :=
            mul_le_mul_of_nonneg_right h1234 (by positivity)
        _ = 16 * u₁₂ * u₃₄ * u₁₄ * u₂₃ := by ring
    have hT2 : Gc z₁ z₂ * Gc z₃ z₄ * (2 * u₁₄) * (4 * s₂ * s₃) ≤ 32 * u₁₂ * u₃₄ * u₁₄ := by
      have hs23 : s₂ * s₃ ≤ 1 := by simpa using mul_le_mul hs₂_1 hs₃_1 hs₃_0 (by norm_num)
      calc Gc z₁ z₂ * Gc z₃ z₄ * (2 * u₁₄) * (4 * s₂ * s₃)
          = (Gc z₁ z₂ * Gc z₃ z₄) * (8 * u₁₄) * (s₂ * s₃) := by ring
        _ ≤ (2 * u₁₂ * (2 * u₃₄)) * (8 * u₁₄) * 1 := by
            apply mul_le_mul _ hs23 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h1234 (by positivity)
        _ = 32 * u₁₂ * u₃₄ * u₁₄ := by ring
    have hT3 : Gc z₁ z₂ * Gc z₃ z₄ * (4 * s₁ * s₄) * (2 * u₂₃) ≤ 32 * u₁₂ * u₃₄ * u₂₃ := by
      have hs14 : s₁ * s₄ ≤ 1 := by simpa using mul_le_mul hs₁_1 hs₄_1 hs₄_0 (by norm_num)
      calc Gc z₁ z₂ * Gc z₃ z₄ * (4 * s₁ * s₄) * (2 * u₂₃)
          = (Gc z₁ z₂ * Gc z₃ z₄) * (8 * u₂₃) * (s₁ * s₄) := by ring
        _ ≤ (2 * u₁₂ * (2 * u₃₄)) * (8 * u₂₃) * 1 := by
            apply mul_le_mul _ hs14 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h1234 (by positivity)
        _ = 32 * u₁₂ * u₃₄ * u₂₃ := by ring
    have hT4 : Gc z₁ z₂ * Gc z₃ z₄ * (4 * s₁ * s₄) * (4 * s₂ * s₃) ≤ 256 * u₁₂ ^ 2 * u₃₄ ^ 2 := by
      have h := mul_le_mul hW2_12 hW2_34 (by positivity) (by positivity)
      calc Gc z₁ z₂ * Gc z₃ z₄ * (4 * s₁ * s₄) * (4 * s₂ * s₃)
          = 16 * ((Gc z₁ z₂ * s₁ * s₂) * (Gc z₃ z₄ * s₃ * s₄)) := by ring
        _ ≤ 16 * (4 * u₁₂ ^ 2 * (4 * u₃₄ ^ 2)) := mul_le_mul_of_nonneg_left h (by norm_num)
        _ = 256 * u₁₂ ^ 2 * u₃₄ ^ 2 := by ring
    have hB : Gc z₁ z₄ * Gc z₂ z₃ ≤ (2 * u₁₄ + 4 * s₁ * s₄) * (2 * u₂₃ + 4 * s₂ * s₃) :=
      mul_le_mul hB2_14 hB2_23 hG₂₃_pos.le (by positivity)
    calc Gc z₁ z₂ * Gc z₃ z₄ * Gc z₁ z₄ * Gc z₂ z₃
        = (Gc z₁ z₂ * Gc z₃ z₄) * (Gc z₁ z₄ * Gc z₂ z₃) := by ring
      _ ≤ (Gc z₁ z₂ * Gc z₃ z₄) * ((2 * u₁₄ + 4 * s₁ * s₄) * (2 * u₂₃ + 4 * s₂ * s₃)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = Gc z₁ z₂ * Gc z₃ z₄ * (2 * u₁₄) * (2 * u₂₃) +
          Gc z₁ z₂ * Gc z₃ z₄ * (2 * u₁₄) * (4 * s₂ * s₃) +
          Gc z₁ z₂ * Gc z₃ z₄ * (4 * s₁ * s₄) * (2 * u₂₃) +
          Gc z₁ z₂ * Gc z₃ z₄ * (4 * s₁ * s₄) * (4 * s₂ * s₃) := by ring
      _ ≤ _ := by linarith
  have heu_pos : 0 < eu := by
    by_contra h; push Not at h
    have he10 : e₁ = 0 := by dsimp [eu, E] at h; linarith
    have he20 : e₂ = 0 := by dsimp [eu, E] at h; linarith
    have : Gc z₁ z₂ ≤ 0 := by simpa [U, u₁₂, he10, he20] using hW1_12
    linarith
  have ham1 : (e₁ + e₂) * (e₃ + e₄) ≤ 4 * eu ^ 2 := by
    have hsq : 0 ≤ ((e₁ + e₂) - (e₃ + e₄)) ^ 2 := sq_nonneg _
    have hE : (e₁ + e₂) + (e₃ + e₄) = 4 * eu := by dsimp [eu, E]; ring
    linarith [show ((e₁ + e₂) + (e₃ + e₄)) ^ 2 - ((e₁ + e₂) - (e₃ + e₄)) ^ 2 =
      4 * ((e₁ + e₂) * (e₃ + e₄)) by ring, congrArg (· ^ 2) hE]
  have ham2 : (e₁ + e₄) * (e₂ + e₃) ≤ 4 * eu ^ 2 := by
    have hsq : 0 ≤ ((e₁ + e₄) - (e₂ + e₃)) ^ 2 := sq_nonneg _
    have hE : (e₁ + e₄) + (e₂ + e₃) = 4 * eu := by dsimp [eu, E]; ring
    linarith [show ((e₁ + e₄) + (e₂ + e₃)) ^ 2 - ((e₁ + e₄) - (e₂ + e₃)) ^ 2 =
      4 * ((e₁ + e₄) * (e₂ + e₃)) by ring, congrArg (· ^ 2) hE]
  have hS1 : u₁₂ * u₃₄ ≤ 4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu) := by
    dsimp [u₁₂, u₃₄, U]
    calc (e₁ + e₂) * Real.exp (e₁ + e₂) * Real.exp ((m₁ + m₂) / 2) *
          ((e₃ + e₄) * Real.exp (e₃ + e₄) * Real.exp ((m₃ + m₄) / 2))
        = (e₁ + e₂) * (e₃ + e₄) *
          (Real.exp (e₁ + e₂) * Real.exp (e₃ + e₄) *
           (Real.exp ((m₁ + m₂) / 2) * Real.exp ((m₃ + m₄) / 2))) := by ring
      _ = (e₁ + e₂) * (e₃ + e₄) * Real.exp (4 * eu + 2 * mu) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; dsimp [eu, mu, E]; ring
      _ ≤ 4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu) := by gcongr
  have hS2 : u₁₄ * u₂₃ ≤ 4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu) := by
    dsimp [u₁₄, u₂₃, U]
    calc (e₁ + e₄) * Real.exp (e₁ + e₄) * Real.exp ((m₁ + m₄) / 2) *
          ((e₂ + e₃) * Real.exp (e₂ + e₃) * Real.exp ((m₂ + m₃) / 2))
        = (e₁ + e₄) * (e₂ + e₃) *
          (Real.exp (e₁ + e₄) * Real.exp (e₂ + e₃) *
           (Real.exp ((m₁ + m₄) / 2) * Real.exp ((m₂ + m₃) / 2))) := by ring
      _ = (e₁ + e₄) * (e₂ + e₃) * Real.exp (4 * eu + 2 * mu) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; dsimp [eu, mu, E]; ring
      _ ≤ 4 * eu ^ 2 * Real.exp (4 * eu + 2 * mu) := by gcongr
  have hsum_1423 : u₁₄ + u₂₃ ≤ 4 * eu * Real.exp (4 * eu + 2 * mu) := by
    have hm1_nn : 0 ≤ m₁ := (Real.log_nonneg (le_max_left 1 _)).trans hM₁
    have hm2_nn : 0 ≤ m₂ := (Real.log_nonneg (le_max_left 1 _)).trans hM₂
    have hm3_nn : 0 ≤ m₃ := (Real.log_nonneg (le_max_left 1 _)).trans hM₃
    have hm4_nn : 0 ≤ m₄ := (Real.log_nonneg (le_max_left 1 _)).trans hM₄
    have h14 : u₁₄ ≤ (e₁ + e₄) * Real.exp (4 * eu + 2 * mu) := by
      dsimp [u₁₄, U]; rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by dsimp [eu, mu, E]; linarith)
    have h23 : u₂₃ ≤ (e₂ + e₃) * Real.exp (4 * eu + 2 * mu) := by
      dsimp [u₂₃, U]; rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by dsimp [eu, mu, E]; linarith)
    have hesum : e₁ + e₄ + (e₂ + e₃) = 4 * eu := by dsimp [eu, E]; ring
    calc u₁₄ + u₂₃ ≤ (e₁ + e₄) * Real.exp (4 * eu + 2 * mu) + (e₂ + e₃) * Real.exp (4 * eu + 2 * mu) := add_le_add h14 h23
      _ = (e₁ + e₄ + (e₂ + e₃)) * Real.exp (4 * eu + 2 * mu) := by ring
      _ = 4 * eu * Real.exp (4 * eu + 2 * mu) := by rw [hesum]
  have hP_final : Gc z₁ z₂ * Gc z₃ z₄ * Gc z₁ z₄ * Gc z₂ z₃ ≤
      512 * eu ^ 3 * Real.exp (4 * mu + 16.5 * eu) :=
    hP_le.trans (four_tuple_alg_le hu₁₂ hu₃₄ hu₁₄ hu₂₃ heu_pos hS1 hS2 hsum_1423)
  have hlog_P : Real.log (Gc z₁ z₂) + Real.log (Gc z₃ z₄) +
      Real.log (Gc z₁ z₄) + Real.log (Gc z₂ z₃) ≤
      Real.log 512 + 3 * Real.log eu + 4 * mu + 16.5 * eu := by
    have hlhs : Real.log (Gc z₁ z₂) + Real.log (Gc z₃ z₄) +
        Real.log (Gc z₁ z₄) + Real.log (Gc z₂ z₃) =
        Real.log (Gc z₁ z₂ * Gc z₃ z₄ * Gc z₁ z₄ * Gc z₂ z₃) := by
      rw [Real.log_mul (by positivity) hG₂₃_pos.ne',
          Real.log_mul (by positivity) hG₁₄_pos.ne',
          Real.log_mul hG₁₂_pos.ne' hG₃₄_pos.ne']
    rw [hlhs]
    calc Real.log (Gc z₁ z₂ * Gc z₃ z₄ * Gc z₁ z₄ * Gc z₂ z₃)
        ≤ Real.log (512 * eu ^ 3 * Real.exp (4 * mu + 16.5 * eu)) :=
          Real.log_le_log (by positivity) hP_final
      _ = Real.log 512 + 3 * Real.log eu + (4 * mu + 16.5 * eu) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
              Real.log_mul (by norm_num) (pow_pos heu_pos 3).ne',
              Real.log_pow, Real.log_exp]; ring
      _ = Real.log 512 + 3 * Real.log eu + 4 * mu + 16.5 * eu := by ring
  set x₀ : ℝ := 3 / 111.5
  have hx₀_pos : 0 < x₀ := by norm_num [x₀]
  have hlin := log_le_linear heu_pos hx₀_pos
  have hnum : (Real.log 512 + 3 * (Real.log x₀ - 1)) / 4 ≤ -190 / 100 := hnum_Q_const
  have hlin_eu : 3 * (eu / x₀) + 16.5 * eu = 128 * eu := by norm_num [x₀]; ring
  linarith

/-- One-line `W1` bound for unpaired pairs `(S₂, S₁ ∪ S₂)`. -/
lemma W1_log_le {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hw₁ : 1 - z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) (hw₂ : 1 - z₂ ≠ 0) (him : 0 ≤ z₁.im * z₂.im) (hd : z₁ ≠ z₂)
    {e₁ e₂ m₁ m₂ : ℝ} (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hη : |Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖| ≤ e₁ + e₂)
    (hM₁ : Real.log (max 1 (max ‖z₁‖ ‖1 - z₁‖)) ≤ m₁)
    (hM₂ : Real.log (max 1 (max ‖z₂‖ ‖1 - z₂‖)) ≤ m₂) :
    Real.log (Gc z₁ z₂) ≤ (-301 / 100 : ℝ) + (m₁ + m₂) / 2 + 32 * ((e₁ + e₂) / 2) := by
  set eu := (e₁ + e₂) / 2
  set mu := (m₁ + m₂) / 2
  have hGpos : 0 < Gc z₁ z₂ := by
    unfold Gc; exact div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hd)) 2) (by positivity)
  have hW1 := Gc_le_two_u hz₁ hw₁ hz₂ hw₂ him
  have heu_pos : 0 < eu := by
    by_contra h; push Not at h
    have he12 : e₁ + e₂ = 0 := by dsimp [eu] at h; linarith
    have h0 : |Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖| = 0 :=
      le_antisymm (hη.trans he12.le) (by positivity)
    rw [h0] at hW1
    simp only [mul_zero, zero_mul] at hW1
    linarith
  have hsm : Real.sqrt (max 1 (max ‖z₁‖ ‖1 - z₁‖) * max 1 (max ‖z₂‖ ‖1 - z₂‖)) ≤ Real.exp mu := by
    have hMa : 0 < max 1 (max ‖z₁‖ ‖1 - z₁‖) := by positivity
    have hMb : 0 < max 1 (max ‖z₂‖ ‖1 - z₂‖) := by positivity
    have ha' : max 1 (max ‖z₁‖ ‖1 - z₁‖) ≤ Real.exp m₁ := by
      rw [← Real.exp_log hMa]; exact Real.exp_le_exp.mpr hM₁
    have hb' : max 1 (max ‖z₂‖ ‖1 - z₂‖) ≤ Real.exp m₂ := by
      rw [← Real.exp_log hMb]; exact Real.exp_le_exp.mpr hM₂
    calc _ ≤ Real.sqrt (Real.exp m₁ * Real.exp m₂) := Real.sqrt_le_sqrt (mul_le_mul ha' hb' hMb.le (Real.exp_pos m₁).le)
      _ = Real.sqrt (Real.exp mu ^ 2) := by rw [← Real.exp_add, sq, ← Real.exp_add]; congr 2; dsimp [mu]; ring
      _ = Real.exp mu := Real.sqrt_sq (Real.exp_pos _).le
  have hbound : Gc z₁ z₂ ≤ 4 * eu * Real.exp (2 * eu) * Real.exp mu := by
    have hexp := Real.exp_le_exp.mpr hη
    calc Gc z₁ z₂ ≤ 2 * (|Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖|) *
            Real.exp (|Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖|) *
            Real.sqrt (max 1 (max ‖z₁‖ ‖1 - z₁‖) * max 1 (max ‖z₂‖ ‖1 - z₂‖)) := hW1
      _ ≤ 2 * (e₁ + e₂) * Real.exp (e₁ + e₂) * Real.exp mu := by gcongr
      _ = 4 * eu * Real.exp (2 * eu) * Real.exp mu := by dsimp [eu]; ring_nf
  have hlog : Real.log (Gc z₁ z₂) ≤ Real.log 4 + Real.log eu + 2 * eu + mu := by
    calc Real.log (Gc z₁ z₂)
        ≤ Real.log (4 * eu * Real.exp (2 * eu) * Real.exp mu) := Real.log_le_log hGpos hbound
      _ = Real.log 4 + Real.log eu + 2 * eu + mu := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
              Real.log_mul (by positivity) (Real.exp_pos _).ne',
              Real.log_mul (by norm_num) heu_pos.ne', Real.log_exp, Real.log_exp]
  set x₀ : ℝ := 1 / 30
  have hx₀_pos : 0 < x₀ := by norm_num [x₀]
  have hlin := log_le_linear heu_pos hx₀_pos
  have hnum : Real.log 4 + Real.log x₀ - 1 ≤ -301 / 100 := by
    have hl2 : Real.log 2 < 0.69315 := by linarith [Real.log_two_lt_d9]
    have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hl30 : 3.401 ≤ Real.log 30 := by
      have : Real.exp 3.401 ≤ 30 := by
        have he1 : Real.exp 1 < 2.718282 := by linarith [Real.exp_one_lt_d9]
        have h3 : Real.exp 3 < 2.718282 ^ 3 := by
          rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
        have h0401 : Real.exp 0.401 < 1.4935 := by
          have h := Real.exp_bound (show |0.401| ≤ 1 by norm_num) (n := 6) (by norm_num)
          norm_num [Finset.sum_range_succ, Nat.factorial] at h
          linarith [abs_sub_le_iff.mp h]
        have hcomb : Real.exp 3.401 = Real.exp 3 * Real.exp 0.401 := by rw [← Real.exp_add]; norm_num
        rw [hcomb]; nlinarith [Real.exp_pos 3, Real.exp_pos 0.401]
      have hlog := Real.log_le_log (Real.exp_pos 3.401) this
      rwa [Real.log_exp] at hlog
    have hlx0 : Real.log x₀ = -Real.log 30 := by
      rw [show x₀ = (30 : ℝ)⁻¹ by norm_num [x₀], Real.log_inv]
    linarith
  have hlin_eu : eu / x₀ + 2 * eu = 32 * eu := by norm_num [x₀]; ring
  linarith

/-- Trivial `B1` log bound for distinct points. -/
lemma B1_log_le {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hw₁ : 1 - z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) (hw₂ : 1 - z₂ ≠ 0) (hd : z₁ ≠ z₂)
    {e₁ e₂ : ℝ} (hη : |Real.log ‖z₂ / z₁‖| + |Real.log ‖(1 - z₂) / (1 - z₁)‖| ≤ e₁ + e₂) :
    Real.log (Gc z₁ z₂) ≤ Real.log 4 + (e₁ + e₂) := by
  have hGpos : 0 < Gc z₁ z₂ := by
    unfold Gc; exact div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hd)) 2) (by positivity)
  have h : Gc z₁ z₂ ≤ 4 * Real.exp (e₁ + e₂) :=
    (Gc_le_four_exp hz₁ hw₁ hz₂ hw₂).trans (by gcongr)
  calc Real.log (Gc z₁ z₂) ≤ Real.log (4 * Real.exp (e₁ + e₂)) := Real.log_le_log hGpos h
    _ = Real.log 4 + (e₁ + e₂) := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

end ComplexHelpers

/-! ## Section 2: Combinatorial S₁ + S₂ + T Decomposition -/

section Combinatorics

private lemma sum_offDiag_fst {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) :
    ∑ p ∈ s.offDiag, f p.1 = ∑ i ∈ s, (s.card - 1) • f i := by
  have h1 : s.offDiag = s.biUnion (fun i => (s.erase i).image (fun j => (i, j))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb, hab⟩; exact ⟨a, ha, b, ⟨hab.symm, hb⟩, rfl, rfl⟩
    · rintro ⟨i, hi, j, ⟨hji, hj⟩, rfl, rfl⟩; exact ⟨hi, hj, hji.symm⟩
  rw [h1, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl; intro i hi
    rw [Finset.sum_image (fun j₁ _ j₂ _ h => congrArg Prod.snd h)]
    change ∑ _j ∈ s.erase i, f i = _
    rw [Finset.sum_const, Finset.card_erase_of_mem hi]
  · intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    simp only [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨j₁, _, rfl⟩
    rcases hp2 with ⟨j₂, _, h⟩
    exact hne (congrArg Prod.fst h).symm

private lemma sum_offDiag_snd {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) :
    ∑ p ∈ s.offDiag, f p.2 = ∑ p ∈ s.offDiag, f p.1 :=
  Finset.sum_bij (fun p _ => p.swap)
    (fun p hp => by
      simp only [Finset.mem_offDiag] at hp ⊢
      exact ⟨hp.2.1, hp.1, Ne.symm hp.2.2⟩)
    (fun _ _ _ _ h => Prod.swap_inj.mp h)
    (fun p hp => ⟨p.swap, by
      simp only [Finset.mem_offDiag] at hp ⊢
      exact ⟨hp.2.1, hp.1, Ne.symm hp.2.2⟩, Prod.swap_swap p⟩)
    (fun _ _ => rfl)

private lemma sum_offDiag_avg {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∑ p ∈ s.offDiag, (f p.1 + f p.2) / 2 = ((s.card : ℝ) - 1) * ∑ i ∈ s, f i := by
  have hfst : ∑ p ∈ s.offDiag, f p.1 = ((s.card : ℝ) - 1) * ∑ i ∈ s, f i := by
    rw [sum_offDiag_fst]
    by_cases hs : s = ∅
    · simp [hs]
    · have h1 : 1 ≤ s.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [nsmul_eq_mul, Nat.cast_sub h1]; norm_num
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_offDiag_snd, hfst]; ring

private lemma sum_offDiag_cross {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → α → ℝ) :
    ∑ ab ∈ s.offDiag ×ˢ t.offDiag, f ab.1.1 ab.2.2 =
      ((s.card : ℝ) - 1) * ((t.card : ℝ) - 1) * ∑ p ∈ s ×ˢ t, f p.1 p.2 := by
  have hsplit : ∀ (u : Finset α) (g : α × α → ℝ),
      ∑ p ∈ u.offDiag, g p = ∑ i ∈ u, ∑ j ∈ u.erase i, g (i, j) := by
    intro u g
    have h1 : u.offDiag = u.biUnion (fun i => (u.erase i).image (fun j => (i, j))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨ha, hb, hab⟩; exact ⟨a, ha, b, ⟨hab.symm, hb⟩, rfl, rfl⟩
      · rintro ⟨i, hi, j, ⟨hji, hj⟩, rfl, rfl⟩; exact ⟨hi, hj, hji.symm⟩
    rw [h1, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      simp only [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨j₁, _, rfl⟩
      rcases hp2 with ⟨j₂, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  by_cases hs : s = ∅
  · simp [hs]
  by_cases ht : t = ∅
  · simp [ht]
  have hs1 : 1 ≤ s.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  have ht1 : 1 ≤ t.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
  rw [Finset.sum_product, Finset.sum_product]
  calc ∑ p ∈ s.offDiag, ∑ r ∈ t.offDiag, f p.1 r.2
      = ∑ i ∈ s, ∑ _j ∈ s.erase i, ∑ k ∈ t, ∑ l ∈ t.erase k, f i l := by
        rw [hsplit s]; apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        exact hsplit t (fun r => f i r.2)
    _ = ∑ i ∈ s, ((s.card : ℝ) - 1) * ∑ k ∈ t, ((∑ l ∈ t, f i l) - f i k) := by
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul, Nat.cast_sub hs1]
        have hsum_er : ∑ k ∈ t, ∑ l ∈ t.erase k, f i l = ∑ k ∈ t, ((∑ l ∈ t, f i l) - f i k) :=
          Finset.sum_congr rfl fun k hk => Finset.sum_erase_eq_sub hk
        rw [hsum_er]; push_cast; ring
    _ = ∑ i ∈ s, ((s.card : ℝ) - 1) * (((t.card : ℝ) - 1) * ∑ l ∈ t, f i l) := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    _ = ((s.card : ℝ) - 1) * ((t.card : ℝ) - 1) * ∑ i ∈ s, ∑ l ∈ t, f i l := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring

private lemma avg_sos_final (q d : ℝ) (hq : 0 ≤ q) (hd : 0 ≤ d) (hM : 120 ≤ 2 * q + d) :
    (4 * q ^ 2 * (-190 / 100) + (1038 / 100) * q) +
      (d * (d - 1) * (-301 / 100)) +
      2 * (d * q * (-301 / 100)) +
      2 * (d * q * (139 / 100)) ≤
    (2 * q + d) * ((2 * q + d) - 1) * (-151 / 100) := by
  have h1 : 1 ≤ (2 * q + d) / 120 := by linarith
  have hlin_q : (736 / 100) * q ≤ (736 / 100) * q * ((2 * q + d) / 120) := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (736 / 100) * q by positivity); linarith
  have hlin_d : (150 / 100) * d ≤ (150 / 100) * d * ((2 * q + d) / 120) := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (150 / 100) * d by positivity); linarith
  have hsos : 0 ≤ (119 / 100 * q - 115 / 100 * d) ^ 2 +
      (2 / 100) * q ^ 2 + (2 / 100) * q * d + (16 / 100) * d ^ 2 := by positivity
  nlinarith [mul_nonneg hq hd]

/-- Key finite-set averaging lemma (`M ≥ 120`, average `≤ -1.51`). -/
lemma avg_four_tuple_bound {α : Type*} [DecidableEq α]
    (A : Finset α) (g : α → α → ℝ) (m e : α → ℝ)
    (P : α → Prop) [DecidablePred P]
    (hM : 120 ≤ A.card)
    (hg_sym : ∀ i j, g i j = g j i)
    (hm_nn : ∀ i ∈ A, 0 ≤ m i)
    (he_nn : ∀ i ∈ A, 0 ≤ e i)
    (hQ : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, ∀ l ∈ A,
      P i → P j → ¬ P k → ¬ P l → i ≠ j → k ≠ l →
      g i j + g k l + g i l + g j k ≤
        4 * (-190 / 100 : ℝ) + (m i + m j + m k + m l) + 32 * (e i + e j + e k + e l))
    (hW : ∀ i ∈ A, ∀ j ∈ A, (P i ↔ P j) → i ≠ j →
      g i j ≤ (-301 / 100 : ℝ) + (m i + m j) / 2 + 32 * ((e i + e j) / 2))
    (hB : ∀ i ∈ A, ∀ k ∈ A, P i → ¬ P k →
      g i k ≤ (139 / 100 : ℝ) + (e i + e k)) :
    (∑ p ∈ A.offDiag, g p.1 p.2) ≤
      (A.card : ℝ) * ((A.card : ℝ) - 1) * (-151 / 100 : ℝ) +
      ((A.card : ℝ) - 1) * (∑ i ∈ A, m i) +
      32 * ((A.card : ℝ) - 1) * (∑ i ∈ A, e i) := by
  let h : α → α → ℝ := fun i j => g i j - (m i + m j) / 2 - 32 * ((e i + e j) / 2)
  have hsum_shift : ∑ p ∈ A.offDiag, h p.1 p.2 =
      (∑ p ∈ A.offDiag, g p.1 p.2) - ((A.card : ℝ) - 1) * (∑ i ∈ A, m i) -
      32 * ((A.card : ℝ) - 1) * (∑ i ∈ A, e i) := by
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_offDiag_avg]; ring
  suffices hgoal : ∑ p ∈ A.offDiag, h p.1 p.2 ≤
      (A.card : ℝ) * ((A.card : ℝ) - 1) * (-151 / 100 : ℝ) by linarith
  have hh_sym : ∀ i j, h i j = h j i := fun i j => by dsimp [h]; rw [hg_sym]; ring
  have hh_W : ∀ i ∈ A, ∀ j ∈ A, (P i ↔ P j) → i ≠ j → h i j ≤ (-301 / 100 : ℝ) := by
    intro i hi j hj hp hij; dsimp [h]; linarith [hW i hi j hj hp hij]
  have hh_B : ∀ i ∈ A, ∀ k ∈ A, P i → ¬ P k → h i k ≤ (139 / 100 : ℝ) := by
    intro i hi k hk hpi hpk; dsimp [h]
    linarith [hB i hi k hk hpi hpk, hm_nn i hi, hm_nn k hk, he_nn i hi, he_nn k hk]
  have hh_Q : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, ∀ l ∈ A,
      P i → P j → ¬ P k → ¬ P l → i ≠ j → k ≠ l →
      h i j + h k l + h i l + h j k ≤ 4 * (-190 / 100 : ℝ) := by
    intro i hi j hj k hk l hl hpi hpj hpk hpl hij hkl
    dsimp [h]; linarith [hQ i hi j hj k hk l hl hpi hpj hpk hpl hij hkl]
  suffices hmain : ∀ (S T : Finset α), Disjoint S T → S ∪ T = A → T.card ≤ S.card →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → h i j ≤ (-301 / 100 : ℝ)) →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → h i j ≤ (-301 / 100 : ℝ)) →
      (∀ i ∈ S, ∀ k ∈ T, h i k ≤ (139 / 100 : ℝ)) →
      (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ T, ∀ l ∈ T, i ≠ j → k ≠ l →
        h i j + h k l + h i l + h j k ≤ 4 * (-190 / 100 : ℝ)) →
      ∑ p ∈ A.offDiag, h p.1 p.2 ≤ (A.card : ℝ) * ((A.card : ℝ) - 1) * (-151 / 100 : ℝ) by
    set A1 := A.filter P
    set A2 := A.filter (fun x => ¬ P x)
    have hdisj : Disjoint A1 A2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : A1 ∪ A2 = A := by
      ext x; simp only [A1, A2, Finset.mem_union, Finset.mem_filter]; tauto
    rcases le_total A2.card A1.card with hle | hle
    · exact hmain A1 A2 hdisj hunion hle
        (fun i hi j hj hij => hh_W i (Finset.mem_of_mem_filter _ hi) j (Finset.mem_of_mem_filter _ hj)
          (by simp [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hij)
        (fun i hi j hj hij => hh_W i (Finset.mem_of_mem_filter _ hi) j (Finset.mem_of_mem_filter _ hj)
          (by simp [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hij)
        (fun i hi k hk => hh_B i (Finset.mem_of_mem_filter _ hi) k (Finset.mem_of_mem_filter _ hk)
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2)
        (fun i hi j hj k hk l hl hij hkl =>
          hh_Q i (Finset.mem_of_mem_filter _ hi) j (Finset.mem_of_mem_filter _ hj)
               k (Finset.mem_of_mem_filter _ hk) l (Finset.mem_of_mem_filter _ hl)
               (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
               (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2 hij hkl)
    · exact hmain A2 A1 hdisj.symm (by rw [Finset.union_comm]; exact hunion) hle
        (fun i hi j hj hij => hh_W i (Finset.mem_of_mem_filter _ hi) j (Finset.mem_of_mem_filter _ hj)
          (by simp [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hij)
        (fun i hi j hj hij => hh_W i (Finset.mem_of_mem_filter _ hi) j (Finset.mem_of_mem_filter _ hj)
          (by simp [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]) hij)
        (fun i hi k hk => by
          rw [hh_sym]
          exact hh_B k (Finset.mem_of_mem_filter _ hk) i (Finset.mem_of_mem_filter _ hi)
            (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hi).2)
        (fun i hi j hj k hk l hl hij hkl => by
          have := hh_Q k (Finset.mem_of_mem_filter _ hk) l (Finset.mem_of_mem_filter _ hl)
                       i (Finset.mem_of_mem_filter _ hi) j (Finset.mem_of_mem_filter _ hj)
                       (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2
                       (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hkl hij
          linarith [hh_sym i l, hh_sym j k])
  intro S T hdisj hunion hTS hWS hWT hBST hQST
  obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq hTS
  set S2 := S \ S1
  have hS_disj : Disjoint S1 S2 := Finset.disjoint_sdiff
  have hS_union : S1 ∪ S2 = S := Finset.union_sdiff_of_subset hS1_sub
  set q := T.card; set d := S2.card
  have hqS1 : S1.card = q := hS1_card
  have hM_eq : A.card = 2 * q + d := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hS_union,
        Finset.card_union_of_disjoint hS_disj, hqS1]; omega
  have hsum_split : ∑ p ∈ A.offDiag, h p.1 p.2 =
      (∑ p ∈ S1.offDiag, h p.1 p.2) +
      (∑ p ∈ T.offDiag, h p.1 p.2) +
      2 * (∑ p ∈ S1 ×ˢ T, h p.1 p.2) +
      (∑ p ∈ S2.offDiag, h p.1 p.2) +
      2 * (∑ p ∈ S2 ×ˢ S1, h p.1 p.2) +
      2 * (∑ p ∈ S2 ×ˢ T, h p.1 p.2) := by
    have hoff_union : ∀ (X Y : Finset α), Disjoint X Y →
        ∑ p ∈ (X ∪ Y).offDiag, h p.1 p.2 =
        (∑ p ∈ X.offDiag, h p.1 p.2) + (∑ p ∈ Y.offDiag, h p.1 p.2) +
        2 * (∑ p ∈ X ×ˢ Y, h p.1 p.2) := by
      intro X Y hXY
      have hswap : ∑ p ∈ Y ×ˢ X, h p.1 p.2 = ∑ p ∈ X ×ˢ Y, h p.1 p.2 :=
        Finset.sum_bij (fun p _ => p.swap)
          (fun p hp => by simp at hp ⊢; exact ⟨hp.2, hp.1⟩)
          (fun _ _ _ _ heq => Prod.swap_inj.mp heq)
          (fun p hp => ⟨p.swap, by simp at hp ⊢; exact ⟨hp.2, hp.1⟩, Prod.swap_swap p⟩)
          (fun p _ => hh_sym p.1 p.2)
      have hset : (X ∪ Y).offDiag = X.offDiag ∪ Y.offDiag ∪ (X ×ˢ Y) ∪ (Y ×ˢ X) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_product]
        constructor
        · rintro ⟨ha | ha, hb | hb, hab⟩
          · left; left; left; exact ⟨ha, hb, hab⟩
          · left; right; exact ⟨ha, hb⟩
          · right; exact ⟨ha, hb⟩
          · left; left; right; exact ⟨ha, hb, hab⟩
        · rintro (((⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩)
          · exact ⟨Or.inl ha, Or.inl hb, hab⟩
          · exact ⟨Or.inr ha, Or.inr hb, hab⟩
          · exact ⟨Or.inl ha, Or.inr hb, fun heq => Finset.disjoint_left.mp hXY ha (heq ▸ hb)⟩
          · exact ⟨Or.inr ha, Or.inl hb, fun heq => Finset.disjoint_left.mp hXY hb (heq ▸ ha)⟩
      rw [hset]
      have hd1 : Disjoint X.offDiag Y.offDiag :=
        Finset.disjoint_left.mpr fun p hp1 hp2 =>
          Finset.disjoint_left.mp hXY (Finset.mem_offDiag.mp hp1).1 (Finset.mem_offDiag.mp hp2).1
      have hd2 : Disjoint (X.offDiag ∪ Y.offDiag) (X ×ˢ Y) :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => by
          rcases Finset.mem_union.mp hp1 with h1 | h2
          · exact Finset.disjoint_left.mp hXY (Finset.mem_offDiag.mp h1).2.1 (Finset.mem_product.mp hp2).2
          · exact Finset.disjoint_left.mp hXY (Finset.mem_product.mp hp2).1 (Finset.mem_offDiag.mp h2).1
      have hd3 : Disjoint (X.offDiag ∪ Y.offDiag ∪ X ×ˢ Y) (Y ×ˢ X) :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => by
          rcases Finset.mem_union.mp hp1 with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Finset.disjoint_left.mp hXY (Finset.mem_offDiag.mp h1).1 (Finset.mem_product.mp hp2).1
            · exact Finset.disjoint_left.mp hXY (Finset.mem_product.mp hp2).2 (Finset.mem_offDiag.mp h2).2.1
          · exact Finset.disjoint_left.mp hXY (Finset.mem_product.mp h3).1 (Finset.mem_product.mp hp2).1
      rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1, hswap]; ring
    rw [← hunion, hoff_union S T hdisj, ← hS_union, hoff_union S1 S2 hS_disj]
    have hprod_split : ∑ p ∈ (S1 ∪ S2) ×ˢ T, h p.1 p.2 =
        (∑ p ∈ S1 ×ˢ T, h p.1 p.2) + (∑ p ∈ S2 ×ˢ T, h p.1 p.2) := by
      rw [Finset.union_product, Finset.sum_union (Finset.disjoint_left.mpr fun p hp1 hp2 =>
        Finset.disjoint_left.mp hS_disj (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1)]
    have hswap_S : ∑ p ∈ S1 ×ˢ S2, h p.1 p.2 = ∑ p ∈ S2 ×ˢ S1, h p.1 p.2 :=
      Finset.sum_bij (fun p _ => p.swap)
        (fun p hp => by simp at hp ⊢; exact ⟨hp.2, hp.1⟩)
        (fun _ _ _ _ heq => Prod.swap_inj.mp heq)
        (fun p hp => ⟨p.swap, by simp at hp ⊢; exact ⟨hp.2, hp.1⟩, Prod.swap_swap p⟩)
        (fun p _ => hh_sym p.1 p.2)
    rw [hprod_split, hswap_S]; ring
  rw [hsum_split]
  have hB_S2S2 : ∑ p ∈ S2.offDiag, h p.1 p.2 ≤ (d : ℝ) * ((d : ℝ) - 1) * (-301 / 100 : ℝ) := by
    calc ∑ p ∈ S2.offDiag, h p.1 p.2
        ≤ ∑ _p ∈ S2.offDiag, (-301 / 100 : ℝ) :=
          Finset.sum_le_sum fun p hp =>
            hWS p.1 (Finset.mem_sdiff.mp (Finset.mem_offDiag.mp hp).1).1
                p.2 (Finset.mem_sdiff.mp (Finset.mem_offDiag.mp hp).2.1).1
                (Finset.mem_offDiag.mp hp).2.2
      _ = (S2.offDiag.card : ℝ) * (-301 / 100 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (d : ℝ) * ((d : ℝ) - 1) * (-301 / 100 : ℝ) := by
          rw [Finset.offDiag_card]; congr 1
          change ((d * d - d : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1)
          rw [Nat.cast_sub (Nat.le_mul_self d)]; push_cast; ring
  have hB_S2S1 : ∑ p ∈ S2 ×ˢ S1, h p.1 p.2 ≤ (d : ℝ) * (q : ℝ) * (-301 / 100 : ℝ) := by
    calc ∑ p ∈ S2 ×ˢ S1, h p.1 p.2
        ≤ ∑ _p ∈ S2 ×ˢ S1, (-301 / 100 : ℝ) :=
          Finset.sum_le_sum fun p hp =>
            hWS p.1 (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).1
                p.2 (hS1_sub (Finset.mem_product.mp hp).2)
                (fun heq => Finset.disjoint_left.mp hS_disj (Finset.mem_product.mp hp).2
                  (heq ▸ (Finset.mem_product.mp hp).1))
      _ = (d : ℝ) * (q : ℝ) * (-301 / 100 : ℝ) := by
          rw [Finset.sum_const, Finset.card_product, hqS1, nsmul_eq_mul]; push_cast; ring
  have hB_S2T : ∑ p ∈ S2 ×ˢ T, h p.1 p.2 ≤ (d : ℝ) * (q : ℝ) * (139 / 100 : ℝ) := by
    calc ∑ p ∈ S2 ×ˢ T, h p.1 p.2
        ≤ ∑ _p ∈ S2 ×ˢ T, (139 / 100 : ℝ) :=
          Finset.sum_le_sum fun p hp =>
            hBST p.1 (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).1
                 p.2 (Finset.mem_product.mp hp).2
      _ = (d : ℝ) * (q : ℝ) * (139 / 100 : ℝ) := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
  have hB_ST : (∑ p ∈ S1.offDiag, h p.1 p.2) + (∑ p ∈ T.offDiag, h p.1 p.2) +
      2 * (∑ p ∈ S1 ×ˢ T, h p.1 p.2) ≤
      4 * (q : ℝ) ^ 2 * (-190 / 100 : ℝ) + (1038 / 100 : ℝ) * (q : ℝ) := by
    by_cases hq2 : 2 ≤ q
    · have hc1 : (S1.offDiag.card : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
        rw [Finset.offDiag_card, hqS1, Nat.cast_sub (Nat.le_mul_self q)]; push_cast; ring
      have hc2 : (T.offDiag.card : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
        rw [Finset.offDiag_card]
        change ((q * q - q : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) - 1)
        rw [Nat.cast_sub (Nat.le_mul_self q)]; push_cast; ring
      have hQsum : ∑ ab ∈ S1.offDiag ×ˢ T.offDiag,
          (h ab.1.1 ab.1.2 + h ab.2.1 ab.2.2 + h ab.1.1 ab.2.2 + h ab.1.2 ab.2.1) ≤
          (q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2 * (4 * (-190 / 100 : ℝ)) := by
        calc _ ≤ ∑ _ab ∈ S1.offDiag ×ˢ T.offDiag, (4 * (-190 / 100 : ℝ)) :=
              Finset.sum_le_sum fun ab hab =>
                hQST ab.1.1 (hS1_sub (Finset.mem_offDiag.mp (Finset.mem_product.mp hab).1).1)
                     ab.1.2 (hS1_sub (Finset.mem_offDiag.mp (Finset.mem_product.mp hab).1).2.1)
                     ab.2.1 (Finset.mem_offDiag.mp (Finset.mem_product.mp hab).2).1
                     ab.2.2 (Finset.mem_offDiag.mp (Finset.mem_product.mp hab).2).2.1
                     (Finset.mem_offDiag.mp (Finset.mem_product.mp hab).1).2.2
                     (Finset.mem_offDiag.mp (Finset.mem_product.mp hab).2).2.2
          _ = ((S1.offDiag.card : ℝ) * (T.offDiag.card : ℝ)) * (4 * (-190 / 100 : ℝ)) := by
              rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
          _ = (q : ℝ) ^ 2 * ((q : ℝ) - 1) ^ 2 * (4 * (-190 / 100 : ℝ)) := by rw [hc1, hc2]; ring
      have hterm1 : ∑ ab ∈ S1.offDiag ×ˢ T.offDiag, h ab.1.1 ab.1.2 =
          (q : ℝ) * ((q : ℝ) - 1) * ∑ p ∈ S1.offDiag, h p.1 p.2 := by
        rw [Finset.sum_product]; simp only [Finset.sum_const, nsmul_eq_mul, hc2]; rw [← Finset.mul_sum]
      have hterm2 : ∑ ab ∈ S1.offDiag ×ˢ T.offDiag, h ab.2.1 ab.2.2 =
          (q : ℝ) * ((q : ℝ) - 1) * ∑ p ∈ T.offDiag, h p.1 p.2 := by
        rw [Finset.sum_product_right]; simp only [Finset.sum_const, nsmul_eq_mul, hc1]; rw [← Finset.mul_sum]
      have hterm3 : ∑ ab ∈ S1.offDiag ×ˢ T.offDiag, h ab.1.1 ab.2.2 =
          ((q : ℝ) - 1) ^ 2 * ∑ p ∈ S1 ×ˢ T, h p.1 p.2 := by
        have := sum_offDiag_cross S1 T h
        rw [hqS1] at this; linarith
      have hterm4 : ∑ ab ∈ S1.offDiag ×ˢ T.offDiag, h ab.1.2 ab.2.1 =
          ((q : ℝ) - 1) ^ 2 * ∑ p ∈ S1 ×ˢ T, h p.1 p.2 := by
        rw [← hterm3]
        exact Finset.sum_bij (fun ab _ => (ab.1.swap, ab.2.swap))
          (fun ab hab => by
            simp only [Finset.mem_product, Finset.mem_offDiag] at hab ⊢
            exact ⟨⟨hab.1.2.1, hab.1.1, Ne.symm hab.1.2.2⟩, ⟨hab.2.2.1, hab.2.1, Ne.symm hab.2.2.2⟩⟩)
          (fun _ _ _ _ heq => Prod.ext (Prod.swap_inj.mp (congrArg Prod.fst heq))
                                       (Prod.swap_inj.mp (congrArg Prod.snd heq)))
          (fun ab hab => ⟨(ab.1.swap, ab.2.swap), by
            simp only [Finset.mem_product, Finset.mem_offDiag] at hab ⊢
            exact ⟨⟨hab.1.2.1, hab.1.1, Ne.symm hab.1.2.2⟩, ⟨hab.2.2.1, hab.2.1, Ne.symm hab.2.2.2⟩⟩,
            by simp⟩)
          (fun _ _ => rfl)
      have hexp : ∑ ab ∈ S1.offDiag ×ˢ T.offDiag,
          (h ab.1.1 ab.1.2 + h ab.2.1 ab.2.2 + h ab.1.1 ab.2.2 + h ab.1.2 ab.2.1) =
          (q : ℝ) * ((q : ℝ) - 1) * (∑ p ∈ S1.offDiag, h p.1 p.2 + ∑ p ∈ T.offDiag, h p.1 p.2) +
          2 * ((q : ℝ) - 1) ^ 2 * ∑ p ∈ S1 ×ˢ T, h p.1 p.2 := by
        simp only [Finset.sum_add_distrib, hterm1, hterm2, hterm3, hterm4]; ring
      rw [hexp] at hQsum
      have hqm1_pos : 0 < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        linarith
      have hq_pos : 0 < (q : ℝ) := by linarith
      have hdiv : (∑ p ∈ S1.offDiag, h p.1 p.2 + ∑ p ∈ T.offDiag, h p.1 p.2) +
          2 * (((q : ℝ) - 1) / (q : ℝ)) * (∑ p ∈ S1 ×ˢ T, h p.1 p.2) ≤
          4 * (q : ℝ) * ((q : ℝ) - 1) * (-190 / 100 : ℝ) := by
        have hpos : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos hq_pos hqm1_pos
        rw [show (∑ p ∈ S1.offDiag, h p.1 p.2 + ∑ p ∈ T.offDiag, h p.1 p.2) +
            2 * (((q : ℝ) - 1) / (q : ℝ)) * (∑ p ∈ S1 ×ˢ T, h p.1 p.2) =
            ((q : ℝ) * ((q : ℝ) - 1) * (∑ p ∈ S1.offDiag, h p.1 p.2 + ∑ p ∈ T.offDiag, h p.1 p.2) +
            2 * ((q : ℝ) - 1) ^ 2 * ∑ p ∈ S1 ×ˢ T, h p.1 p.2) / ((q : ℝ) * ((q : ℝ) - 1)) by
            field_simp]
        rw [div_le_iff₀ hpos]; linarith
      have hB_S1T : ∑ p ∈ S1 ×ˢ T, h p.1 p.2 ≤ (q : ℝ) ^ 2 * (139 / 100 : ℝ) := by
        calc ∑ p ∈ S1 ×ˢ T, h p.1 p.2
            ≤ ∑ _p ∈ S1 ×ˢ T, (139 / 100 : ℝ) :=
              Finset.sum_le_sum fun p hp => hBST p.1 (hS1_sub (Finset.mem_product.mp hp).1) p.2 (Finset.mem_product.mp hp).2
          _ = (q : ℝ) ^ 2 * (139 / 100 : ℝ) := by
              rw [Finset.sum_const, Finset.card_product, hqS1, nsmul_eq_mul]; push_cast; ring
      have hrem : 2 * (1 / (q : ℝ)) * (∑ p ∈ S1 ×ˢ T, h p.1 p.2) ≤ 2 * (q : ℝ) * (139 / 100 : ℝ) := by
        have hnn : 0 ≤ 2 * (1 / (q : ℝ)) := mul_nonneg (by norm_num) (one_div_nonneg.mpr hq_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hB_S1T hnn
        have heq : 2 * (1 / (q : ℝ)) * ((q : ℝ) ^ 2 * (139 / 100 : ℝ)) = 2 * (q : ℝ) * (139 / 100 : ℝ) := by
          field_simp
        exact hmul.trans_eq heq
      have hcomb : 2 * (∑ p ∈ S1 ×ˢ T, h p.1 p.2) =
          2 * (((q : ℝ) - 1) / (q : ℝ)) * (∑ p ∈ S1 ×ˢ T, h p.1 p.2) +
          2 * (1 / (q : ℝ)) * (∑ p ∈ S1 ×ˢ T, h p.1 p.2) := by
        field_simp; ring
      rw [hcomb]
      calc (∑ p ∈ S1.offDiag, h p.1 p.2 + ∑ p ∈ T.offDiag, h p.1 p.2) +
              (2 * (((q : ℝ) - 1) / (q : ℝ)) * ∑ p ∈ S1 ×ˢ T, h p.1 p.2 +
               2 * (1 / (q : ℝ)) * ∑ p ∈ S1 ×ˢ T, h p.1 p.2)
          = ((∑ p ∈ S1.offDiag, h p.1 p.2 + ∑ p ∈ T.offDiag, h p.1 p.2) +
              2 * (((q : ℝ) - 1) / (q : ℝ)) * ∑ p ∈ S1 ×ˢ T, h p.1 p.2) +
            2 * (1 / (q : ℝ)) * ∑ p ∈ S1 ×ˢ T, h p.1 p.2 := by ring
        _ ≤ 4 * (q : ℝ) * ((q : ℝ) - 1) * (-190 / 100 : ℝ) + 2 * (q : ℝ) * (139 / 100 : ℝ) :=
            add_le_add hdiv hrem
        _ = 4 * (q : ℝ) ^ 2 * (-190 / 100 : ℝ) + (1038 / 100 : ℝ) * (q : ℝ) := by ring
    · have hq_cases : q = 0 ∨ q = 1 := by omega
      rcases hq_cases with hq0 | hq1
      · have hS1e : S1 = ∅ := Finset.card_eq_zero.mp (by rw [hqS1, hq0])
        have hTe : T = ∅ := Finset.card_eq_zero.mp hq0
        simp [hS1e, hTe, hq0]
      · have hcS1 : S1.offDiag = ∅ := by rw [← Finset.card_eq_zero, Finset.offDiag_card, hqS1, hq1]
        have hcT : T.offDiag = ∅ := by
          rw [← Finset.card_eq_zero, Finset.offDiag_card]
          change q * q - q = 0; rw [hq1]
        rw [hcS1, hcT]; simp only [Finset.sum_empty, zero_add]
        have hB1 : ∑ p ∈ S1 ×ˢ T, h p.1 p.2 ≤ (139 / 100 : ℝ) := by
          calc ∑ p ∈ S1 ×ˢ T, h p.1 p.2
              ≤ ∑ _p ∈ S1 ×ˢ T, (139 / 100 : ℝ) :=
                Finset.sum_le_sum fun p hp => hBST p.1 (hS1_sub (Finset.mem_product.mp hp).1) p.2 (Finset.mem_product.mp hp).2
            _ = (139 / 100 : ℝ) := by
                rw [Finset.sum_const, Finset.card_product, hqS1]
                change (q * q) • (139 / 100 : ℝ) = _; rw [hq1]; norm_num
        simp only [hq1, Nat.cast_one]; linarith
  have hM_ge : (120 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hM
  have hM_r : (A.card : ℝ) = 2 * (q : ℝ) + (d : ℝ) := by exact_mod_cast hM_eq
  rw [hM_r] at hM_ge ⊢
  have hfinal := avg_sos_final (q : ℝ) (d : ℝ) (Nat.cast_nonneg q) (Nat.cast_nonneg d) hM_ge
  linarith [hB_ST, hB_S2S2, hB_S2S1, hB_S2T, hfinal]

end Combinatorics

/-! ## Section 3: Beukers–Schlickewei Hypergeometric Polynomials (Exact Reverse Symmetry!) -/

section Hypergeometric

open Polynomial

/-- Exact Chu–Vandermonde identity: `∑_{k=0}^m (-1)^k C(b+1+c, m-k) C(b+k, b) = C(c, m)`. -/
lemma chu_vandermonde_int (b c m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k * ((Nat.choose (b + 1 + c) (m - k) * Nat.choose (b + k) b : ℕ) : ℤ) =
      (Nat.choose c m : ℤ) := by
  induction m generalizing b c with
  | zero => simp
  | succ m' ihm =>
    induction b generalizing c with
    | zero =>
      have hsum : ∑ k ∈ Finset.range (m' + 2),
          (-1 : ℤ) ^ k * (Nat.choose (c + 1) (m' + 1 - k) : ℤ) = (Nat.choose c (m' + 1) : ℤ) := by
        clear ihm
        induction m' with
        | zero => simp [Finset.sum_range_succ, Nat.choose_succ_succ]
        | succ m'' ih2 =>
          rw [Finset.sum_range_succ' _ (m'' + 2)]
          have hstep : ∑ k ∈ Finset.range (m'' + 2),
              (-1 : ℤ) ^ (k + 1) * (Nat.choose (c + 1) (m'' + 2 - (k + 1)) : ℤ) =
              -(∑ k ∈ Finset.range (m'' + 2),
                (-1 : ℤ) ^ k * (Nat.choose (c + 1) (m'' + 1 - k) : ℤ)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro k _
            rw [pow_succ, show m'' + 2 - (k + 1) = m'' + 1 - k by omega]; ring
          rw [hstep, ih2, pow_zero, one_mul, Nat.sub_zero, Nat.choose_succ_succ]
          push_cast; ring
      convert hsum using 2 with k
      simp [add_comm 1 c]
    | succ b' ihb =>
      have hstep : ∑ k ∈ Finset.range (m' + 2),
          (-1 : ℤ) ^ k * ((Nat.choose (b' + 2 + c) (m' + 1 - k) * Nat.choose (b' + 1 + k) (b' + 1) : ℕ) : ℤ) =
          (∑ k ∈ Finset.range (m' + 2),
            (-1 : ℤ) ^ k * ((Nat.choose (b' + 2 + c) (m' + 1 - k) * Nat.choose (b' + k) b' : ℕ) : ℤ)) +
          (∑ k ∈ Finset.range (m' + 2),
            (-1 : ℤ) ^ k * ((Nat.choose (b' + 2 + c) (m' + 1 - k) * Nat.choose (b' + k) (b' + 1) : ℕ) : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _
        rw [show b' + 1 + k = (b' + k) + 1 by omega, Nat.choose_succ_succ]
        push_cast; ring
      rw [show (b' + 1) + 1 + c = b' + 2 + c by omega, hstep]
      have h1 : ∑ k ∈ Finset.range (m' + 2),
          (-1 : ℤ) ^ k * ((Nat.choose (b' + 2 + c) (m' + 1 - k) * Nat.choose (b' + k) b' : ℕ) : ℤ) =
          (Nat.choose (c + 1) (m' + 1) : ℤ) := by
        rw [show b' + 2 + c = b' + 1 + (c + 1) by omega]
        exact ihb (c + 1)
      have h2 : ∑ k ∈ Finset.range (m' + 2),
          (-1 : ℤ) ^ k * ((Nat.choose (b' + 2 + c) (m' + 1 - k) * Nat.choose (b' + k) (b' + 1) : ℕ) : ℤ) =
          -(Nat.choose c m' : ℤ) := by
        rw [Finset.sum_range_succ' _ (m' + 1)]
        have hzero : Nat.choose b' (b' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp only [add_zero, hzero, mul_zero, Nat.cast_zero]
        have hshift : ∑ k ∈ Finset.range (m' + 1),
            (-1 : ℤ) ^ (k + 1) * ((Nat.choose (b' + 2 + c) (m' + 1 - (k + 1)) * Nat.choose (b' + (k + 1)) (b' + 1) : ℕ) : ℤ) =
            -(∑ k ∈ Finset.range (m' + 1),
              (-1 : ℤ) ^ k * ((Nat.choose ((b' + 1) + 1 + c) (m' - k) * Nat.choose ((b' + 1) + k) (b' + 1) : ℕ) : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro k _
          rw [pow_succ, show m' + 1 - (k + 1) = m' - k by omega,
              show b' + 2 + c = (b' + 1) + 1 + c by omega,
              show b' + (k + 1) = (b' + 1) + k by omega]; ring
        rw [hshift, ihm (b' + 1) c]
      rw [h1, h2, Nat.choose_succ_succ]; push_cast; ring

/-- Hockey-stick / Vandermonde identity: `∑_{r=0}^m C(a+r, a) C(b+m-r, b) = C(a+b+m+1, m)`. -/
private lemma vandermonde_upper (a b m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), Nat.choose (a + r) a * Nat.choose (b + (m - r)) b =
      Nat.choose (a + b + m + 1) m := by
  induction m generalizing a b with
  | zero => simp
  | succ m' ih =>
    induction a generalizing b with
    | zero =>
      simp only [Nat.choose_zero_right, one_mul, zero_add]
      have hhs : ∀ d t : ℕ, ∑ r ∈ Finset.range (t + 1), Nat.choose (d + (t - r)) d =
          Nat.choose (d + t + 1) t := by
        intro d t
        induction t with
        | zero => simp
        | succ t' iht =>
          rw [Finset.sum_range_succ' _ (t' + 1)]
          have hstep : ∑ r ∈ Finset.range (t' + 1), Nat.choose (d + (t' + 1 - (r + 1))) d =
              ∑ r ∈ Finset.range (t' + 1), Nat.choose (d + (t' - r)) d := by
            apply Finset.sum_congr rfl; intro r _
            rw [show t' + 1 - (r + 1) = t' - r by omega]
          rw [hstep, iht, Nat.sub_zero,
              show d + (t' + 1) + 1 = (d + t' + 1) + 1 by omega,
              Nat.choose_succ_succ (d + t' + 1) t',
              show d + t' + 1 = d + (t' + 1) by omega,
              Nat.choose_symm_add]
      exact hhs b (m' + 1)
    | succ a' iha =>
      have hsplit : ∑ r ∈ Finset.range (m' + 2), Nat.choose (a' + 1 + r) (a' + 1) * Nat.choose (b + (m' + 1 - r)) b =
          (∑ r ∈ Finset.range (m' + 2), Nat.choose (a' + r) a' * Nat.choose (b + (m' + 1 - r)) b) +
          (∑ r ∈ Finset.range (m' + 2), Nat.choose (a' + r) (a' + 1) * Nat.choose (b + (m' + 1 - r)) b) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        rw [show a' + 1 + r = (a' + r) + 1 by omega, Nat.choose_succ_succ]; ring
      rw [hsplit, iha b]
      have hshift : ∑ r ∈ Finset.range (m' + 2), Nat.choose (a' + r) (a' + 1) * Nat.choose (b + (m' + 1 - r)) b =
          ∑ r ∈ Finset.range (m' + 1), Nat.choose (a' + 1 + r) (a' + 1) * Nat.choose (b + (m' - r)) b := by
        rw [Finset.sum_range_succ' _ (m' + 1)]
        simp only [add_zero, Nat.choose_eq_zero_of_lt (show a' < a' + 1 by omega), zero_mul]
        apply Finset.sum_congr rfl; intro r _
        rw [show a' + (r + 1) = a' + 1 + r by omega, show m' + 1 - (r + 1) = m' - r by omega]
      rw [hshift, ih (a' + 1) b,
          show a' + 1 + b + (m' + 1) + 1 = (a' + b + m' + 2) + 1 by omega,
          show a' + b + (m' + 1) + 1 = a' + b + m' + 2 by omega,
          show a' + 1 + b + m' + 1 = a' + b + m' + 2 by omega,
          Nat.choose_succ_succ (a' + b + m' + 2) m']; ring

/-- `P_n(X) = ∑_{k=0}^n (-1)^k C(3n+1, n-k) C(n+k, n) X^k`. -/
noncomputable def Ppoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    monomial k ((-1 : ℤ) ^ k * ((Nat.choose (3 * n + 1) (n - k) * Nat.choose (n + k) n : ℕ) : ℤ))

/-- `H_n(X) = X^{2n+1} * P_n(X)`. -/
noncomputable def Hpoly (n : ℕ) : Polynomial ℤ :=
  X ^ (2 * n + 1) * Ppoly n

/-- `R_n(X) = H_n(X) + (-1)^n * H_n(1 - X)`. -/
noncomputable def Rpoly (n : ℕ) : Polynomial ℤ :=
  Hpoly n + (-1 : ℤ) ^ n • (Hpoly n).comp (1 - X)

/-- `Q_n(X) = (-1)^n * P_n(1 - X)`. -/
noncomputable def Qpoly (n : ℕ) : Polynomial ℤ :=
  (-1 : ℤ) ^ n • (Ppoly n).comp (1 - X)

/-- Explicit reverse polynomial `R_n'(X) = ∑_{k=0}^n (-1)^(n-k) C(3n+1, k) C(2n-k, n) X^k`. -/
noncomputable def Rpoly' (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    monomial k ((-1 : ℤ) ^ (n - k) * ((Nat.choose (3 * n + 1) k * Nat.choose (2 * n - k) n : ℕ) : ℤ))

private lemma iterate_derivative_zero (m : ℕ) :
    (derivative : Polynomial ℤ →ₗ[ℤ] Polynomial ℤ)^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_derivative_add (m : ℕ) (p q : Polynomial ℤ) :
    derivative^[m] (p + q) = derivative^[m] p + derivative^[m] q := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply', Function.iterate_succ_apply']

private lemma iterate_derivative_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → Polynomial ℤ) :
    derivative^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, derivative^[m] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterate_derivative_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_derivative_add, ih]

private lemma iterate_derivative_smul (m : ℕ) (c : ℤ) (p : Polynomial ℤ) :
    derivative^[m] (c • p) = c • derivative^[m] p := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

private lemma iterate_derivative_monomial' (m d : ℕ) (c : ℤ) :
    derivative^[m] (monomial d c) = monomial (d - m) (c * (d.descFactorial m : ℤ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_monomial,
        Nat.descFactorial_succ, show d - k - 1 = d - (k + 1) by omega]
    by_cases h : k < d
    · congr 1; push_cast; ring
    · have h0 : d - k = 0 := by omega
      simp [h0]

private lemma iterate_derivative_comp_one_sub (m : ℕ) (p : Polynomial ℤ) :
    derivative^[m] (p.comp (1 - X)) = (-1 : ℤ) ^ m • (derivative^[m] p).comp (1 - X) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, derivative_comp,
        show derivative (1 - X : Polynomial ℤ) = -1 by simp,
        neg_one_mul, ← neg_one_smul ℤ ((derivative (derivative^[k] p)).comp (1 - X)),
        smul_smul, Function.iterate_succ_apply', pow_succ]

private lemma coeff_iterate_derivative (m : ℕ) (q : Polynomial ℤ) (k : ℕ) :
    (derivative^[m] q).coeff k = q.coeff (k + m) * ((k + m).descFactorial m : ℤ) := by
  induction m generalizing k with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih,
        show k + 1 + r = k + (r + 1) by omega, Nat.descFactorial_succ,
        show k + (r + 1) - r = k + 1 by omega]
    push_cast; ring

lemma iterate_derivative_Hpoly (n : ℕ) :
    derivative^[n + 1] (Hpoly n) =
      (((3 * n + 1).factorial / (n.factorial * n.factorial) : ℕ) : ℤ) •
        (X ^ n * (1 - X) ^ n) := by
  have hdvd : n.factorial * n.factorial ∣ (3 * n + 1).factorial := by
    have h2 : n.factorial * (2 * n + 1).factorial ∣ (3 * n + 1).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n + 1 by omega),
          show 3 * n + 1 - n = 2 * n + 1 by omega]
      exact ⟨Nat.choose (3 * n + 1) n, by ring⟩
    exact (Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial (by omega))).trans h2
  have hLHS : derivative^[n + 1] (Hpoly n) =
      ∑ k ∈ Finset.range (n + 1),
        monomial (n + k) ((-1 : ℤ) ^ k *
          ((Nat.choose (3 * n + 1) (n - k) * Nat.choose (n + k) n *
            (2 * n + 1 + k).descFactorial (n + 1) : ℕ) : ℤ)) := by
    unfold Hpoly Ppoly
    rw [Finset.mul_sum, iterate_derivative_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [X_pow_mul_monomial, iterate_derivative_monomial',
        show k + (2 * n + 1) - (n + 1) = n + k by omega,
        show k + (2 * n + 1) = 2 * n + 1 + k by omega]
    congr 1; push_cast; ring
  rw [hLHS, show (1 - X : Polynomial ℤ) = (-X) + 1 by ring, add_pow,
      Finset.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro k hk
  simp only [Finset.mem_range] at hk
  have hcoeff : Nat.choose (3 * n + 1) (n - k) * Nat.choose (n + k) n *
      (2 * n + 1 + k).descFactorial (n + 1) =
      ((3 * n + 1).factorial / (n.factorial * n.factorial)) * Nat.choose n k := by
    have hA := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ 3 * n + 1 by omega)
    have hB := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + k by omega)
    have hC := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
    have hH : (2 * n + 1 + k).descFactorial (n + 1) * (n + k).factorial =
        (2 * n + 1 + k).factorial := by
      have := Nat.factorial_mul_descFactorial (show n + 1 ≤ 2 * n + 1 + k by omega)
      rw [show 2 * n + 1 + k - (n + 1) = n + k by omega] at this
      linarith
    have hdiv : ((3 * n + 1).factorial / (n.factorial * n.factorial)) * (n.factorial * n.factorial) =
        (3 * n + 1).factorial := Nat.div_mul_cancel hdvd
    have hpos : 0 < n.factorial * n.factorial * k.factorial * (n - k).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [show 3 * n + 1 - (n - k) = 2 * n + 1 + k by omega] at hA
    rw [show n + k - n = k by omega] at hB
    calc Nat.choose (3 * n + 1) (n - k) * Nat.choose (n + k) n *
            (2 * n + 1 + k).descFactorial (n + 1) *
            (n.factorial * n.factorial * k.factorial * (n - k).factorial)
        = (Nat.choose (3 * n + 1) (n - k) * (n - k).factorial) *
          (Nat.choose (n + k) n * n.factorial * k.factorial) *
          (2 * n + 1 + k).descFactorial (n + 1) * n.factorial := by ring
      _ = (Nat.choose (3 * n + 1) (n - k) * (n - k).factorial) *
          ((2 * n + 1 + k).descFactorial (n + 1) * (n + k).factorial) * n.factorial := by rw [hB]; ring
      _ = (Nat.choose (3 * n + 1) (n - k) * (n - k).factorial * (2 * n + 1 + k).factorial) *
          n.factorial := by rw [hH]
      _ = (3 * n + 1).factorial * n.factorial := by rw [hA]
      _ = ((3 * n + 1).factorial / (n.factorial * n.factorial)) *
          (n.factorial * n.factorial) * n.factorial := by rw [hdiv]
      _ = ((3 * n + 1).factorial / (n.factorial * n.factorial)) *
          (Nat.choose n k * k.factorial * (n - k).factorial) * (n.factorial * n.factorial) := by
            rw [hC]; ring
      _ = ((3 * n + 1).factorial / (n.factorial * n.factorial)) * Nat.choose n k *
          (n.factorial * n.factorial * k.factorial * (n - k).factorial) := by ring
  rw [hcoeff]
  have hrhs : X ^ n * ((-X) ^ k * (1 : Polynomial ℤ) ^ (n - k) * (Nat.choose n k : Polynomial ℤ)) =
      monomial (n + k) ((-1 : ℤ) ^ k * (Nat.choose n k : ℤ)) := by
    rw [one_pow, mul_one, show (-X : Polynomial ℤ) = (-1 : Polynomial ℤ) * X by ring, mul_pow,
        ← C_mul_X_pow_eq_monomial]
    simp only [C_mul, C_pow, C_neg, map_one, C_eq_natCast, pow_add]; ring
  rw [hrhs, smul_monomial]; congr 1; push_cast; ring

lemma iterate_derivative_Rpoly (n : ℕ) : derivative^[n + 1] (Rpoly n) = 0 := by
  unfold Rpoly
  rw [iterate_derivative_add, iterate_derivative_smul, iterate_derivative_comp_one_sub,
      iterate_derivative_Hpoly]
  have hcomp : (X ^ n * (1 - X) ^ n : Polynomial ℤ).comp (1 - X) = X ^ n * (1 - X) ^ n := by
    simp only [mul_comp, pow_comp, X_comp, sub_comp, one_comp]
    rw [show (1 - (1 - X) : Polynomial ℤ) = X by ring, mul_comm]
  rw [smul_comp, hcomp, smul_smul, ← pow_add, show n + (n + 1) = 2 * n + 1 by omega]
  have hodd : (-1 : ℤ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hodd, neg_one_smul, add_neg_cancel]

lemma Rpoly_natDegree_le (n : ℕ) : (Rpoly n).natDegree ≤ n := by
  by_contra hlt; push Not at hlt
  set p := Rpoly n
  have hd : (derivative^[n + 1] p).coeff (p.natDegree - (n + 1)) =
      p.leadingCoeff * (p.natDegree.descFactorial (n + 1) : ℤ) := by
    rw [coeff_iterate_derivative, show p.natDegree - (n + 1) + (n + 1) = p.natDegree by omega]; rfl
  rw [iterate_derivative_Rpoly, coeff_zero] at hd
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun hp0 => by
    rw [hp0, natDegree_zero] at hlt; omega
  have hdf : (p.natDegree.descFactorial (n + 1) : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hlt).ne'
  exact mul_ne_zero hlc hdf hd.symm

/-- Exact hypergeometric identity: `X^(2n+1) * P_n(X) + (1-X)^(2n+1) * Q_n(X) = R_n(X)`. -/
lemma hypergeometric_identity (n : ℕ) :
    X ^ (2 * n + 1) * Ppoly n + (1 - X) ^ (2 * n + 1) * Qpoly n = Rpoly n := by
  unfold Rpoly Hpoly Qpoly
  simp only [mul_comp, pow_comp, X_comp, mul_smul_comm]

/-- **MIRACLE**: `Rpoly n = Rpoly' n` (i.e. `R_n` is literally the reverse of `P_n`!) -/
lemma Rpoly_eq_Rpoly' (n : ℕ) : Rpoly n = Rpoly' n := by
  -- Show `(derivative^[m] (Rpoly n)).eval 0 = (derivative^[m] (Rpoly' n)).eval 0` for all `m ≤ n`!
  have heval_H : ∀ m ≤ n,
      (derivative^[m] (Hpoly n)).eval 1 =
        (m.factorial : ℤ) * ((Nat.choose (3 * n + 1) m * Nat.choose (2 * n - m) n : ℕ) : ℤ) := by
    intro m hm
    unfold Hpoly Ppoly
    rw [Finset.mul_sum, iterate_derivative_sum, eval_finset_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (derivative^[m] (X ^ (2 * n + 1) * monomial k ((-1 : ℤ) ^ k *
          ((Nat.choose (3 * n + 1) (n - k) * Nat.choose (n + k) n : ℕ) : ℤ)))).eval 1 =
        (m.factorial : ℤ) * (Nat.choose (3 * n + 1) m : ℤ) *
          ((-1 : ℤ) ^ k * ((Nat.choose (3 * n + 1 - m) (n - k) * Nat.choose (n + k) n : ℕ) : ℤ)) := by
      intro k hk; simp only [Finset.mem_range] at hk
      rw [X_pow_mul_monomial, iterate_derivative_monomial', eval_monomial, one_pow, mul_one,
          show k + (2 * n + 1) = 2 * n + 1 + k by omega]
      have hdesc : (2 * n + 1 + k).descFactorial m = m.factorial * Nat.choose (2 * n + 1 + k) m := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      have hbin : Nat.choose (3 * n + 1) (n - k) * Nat.choose (2 * n + 1 + k) m =
          Nat.choose (3 * n + 1) m * Nat.choose (3 * n + 1 - m) (n - k) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ 3 * n + 1 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * n + 1 + k by omega)
        have h3 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * n + 1 by omega)
        have h4 := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ 3 * n + 1 - m by omega)
        rw [show 3 * n + 1 - (n - k) = 2 * n + 1 + k by omega] at h1
        rw [show 3 * n + 1 - m - (n - k) = 2 * n + 1 + k - m by omega] at h4
        apply Nat.eq_of_mul_eq_mul_right (show 0 < (n - k).factorial * m.factorial * (2 * n + 1 + k - m).factorial by positivity)
        calc Nat.choose (3 * n + 1) (n - k) * Nat.choose (2 * n + 1 + k) m *
                ((n - k).factorial * m.factorial * (2 * n + 1 + k - m).factorial)
            = Nat.choose (3 * n + 1) (n - k) * (n - k).factorial *
              (Nat.choose (2 * n + 1 + k) m * m.factorial * (2 * n + 1 + k - m).factorial) := by ring
          _ = Nat.choose (3 * n + 1) (n - k) * (n - k).factorial * (2 * n + 1 + k).factorial := by rw [h2]
          _ = (3 * n + 1).factorial := h1
          _ = Nat.choose (3 * n + 1) m * m.factorial * (3 * n + 1 - m).factorial := h3.symm
          _ = Nat.choose (3 * n + 1) m * m.factorial *
              (Nat.choose (3 * n + 1 - m) (n - k) * (n - k).factorial * (2 * n + 1 + k - m).factorial) := by rw [← h4]
          _ = Nat.choose (3 * n + 1) m * Nat.choose (3 * n + 1 - m) (n - k) *
              ((n - k).factorial * m.factorial * (2 * n + 1 + k - m).factorial) := by ring
      rw [hdesc]; push_cast
      calc (-1 : ℤ) ^ k * (Nat.choose (3 * n + 1) (n - k) * Nat.choose (n + k) n) *
              (m.factorial * Nat.choose (2 * n + 1 + k) m)
          = (m.factorial : ℤ) * (-1 : ℤ) ^ k * (Nat.choose (n + k) n : ℤ) *
              ((Nat.choose (3 * n + 1) (n - k) * Nat.choose (2 * n + 1 + k) m : ℕ) : ℤ) := by push_cast; ring
        _ = (m.factorial : ℤ) * (-1 : ℤ) ^ k * (Nat.choose (n + k) n : ℤ) *
              ((Nat.choose (3 * n + 1) m * Nat.choose (3 * n + 1 - m) (n - k) : ℕ) : ℤ) := by rw [hbin]
        _ = (m.factorial : ℤ) * (Nat.choose (3 * n + 1) m : ℤ) *
              ((-1 : ℤ) ^ k * (Nat.choose (3 * n + 1 - m) (n - k) * Nat.choose (n + k) n)) := by push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hcv := chu_vandermonde_int n (2 * n - m) n
    rw [show n + 1 + (2 * n - m) = 3 * n + 1 - m by omega] at hcv
    rw [hcv]; push_cast; ring
  have hcoeff_eq : ∀ m ≤ n, (Rpoly n).coeff m = (Rpoly' n).coeff m := by
    intro m hm
    have hLHS : (derivative^[m] (Rpoly n)).eval 0 =
        (m.factorial : ℤ) * ((Rpoly n).coeff m) := by
      rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, mul_comm]
    have hH0 : (derivative^[m] (Hpoly n)).eval 0 = 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add]
      unfold Hpoly; rw [coeff_X_pow_mul', if_neg (by omega), zero_mul]
    have hRHS : (derivative^[m] (Rpoly n)).eval 0 =
        (-1 : ℤ) ^ (n - m) * (m.factorial : ℤ) *
          ((Nat.choose (3 * n + 1) m * Nat.choose (2 * n - m) n : ℕ) : ℤ) := by
      unfold Rpoly
      rw [iterate_derivative_add, eval_add, hH0, zero_add, iterate_derivative_smul,
          iterate_derivative_comp_one_sub, smul_smul, eval_smul, eval_comp,
          eval_sub, eval_one, eval_X, sub_zero, smul_eq_mul, heval_H m hm, ← pow_add]
      have hsign : (-1 : ℤ) ^ (n + m) = (-1 : ℤ) ^ (n - m) := by
        rw [show n + m = (n - m) + 2 * m by omega, pow_add, pow_mul]; norm_num
      rw [hsign]; ring
    have hR' : (Rpoly' n).coeff m =
        (-1 : ℤ) ^ (n - m) * ((Nat.choose (3 * n + 1) m * Nat.choose (2 * n - m) n : ℕ) : ℤ) := by
      unfold Rpoly'; rw [finset_sum_coeff, Finset.sum_eq_single m]
      · simp
      · intro k _ hk; simp [coeff_monomial, hk]
      · intro h; simp only [Finset.mem_range] at h; omega
    have hpos : (m.factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    apply mul_left_cancel₀ hpos
    rw [← hLHS, hRHS, hR']; ring
  ext m
  by_cases hm : m ≤ n
  · exact hcoeff_eq m hm
  · have hdeg1 : (Rpoly n).natDegree < m := lt_of_le_of_lt (Rpoly_natDegree_le n) (by omega)
    have hdeg2 : (Rpoly' n).natDegree < m := by
      refine lt_of_le_of_lt ?_ (by omega : n < m)
      unfold Rpoly'; refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]; refine ⟨Nat.zero_le n, fun k hk => ?_⟩
      exact (natDegree_monomial_le _).trans (by simp only [Finset.mem_range] at hk; omega)
    rw [coeff_eq_zero_of_natDegree_lt hdeg1, coeff_eq_zero_of_natDegree_lt hdeg2]

lemma Ppoly_natDegree_le (n : ℕ) : (Ppoly n).natDegree ≤ n := by
  unfold Ppoly; refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]; refine ⟨Nat.zero_le n, fun k hk => ?_⟩
  exact (natDegree_monomial_le _).trans (by simp only [Finset.mem_range] at hk; omega)

lemma Qpoly_natDegree_le (n : ℕ) : (Qpoly n).natDegree ≤ n := by
  unfold Qpoly; refine (natDegree_smul_le _ _).trans ?_
  refine natDegree_comp_le.trans ?_
  have h1 : (1 - X : Polynomial ℤ).natDegree ≤ 1 := by
    rw [sub_eq_add_neg]; exact (natDegree_add_le _ _).trans (by simp)
  exact (Nat.mul_le_mul (Ppoly_natDegree_le n) h1).trans (by omega)

lemma Ppoly_eval_zero (n : ℕ) : (Ppoly n).eval 0 = (Nat.choose (3 * n + 1) n : ℤ) := by
  unfold Ppoly; rw [eval_finset_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [eval_monomial, zero_pow hk]
  · intro h; simp at h

lemma Rpoly_eval_zero (n : ℕ) : (Rpoly n).eval 0 = (-1 : ℤ) ^ n * (Nat.choose (2 * n) n : ℤ) := by
  rw [Rpoly_eq_Rpoly']; unfold Rpoly'; rw [eval_finset_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [eval_monomial, zero_pow hk]
  · intro h; simp at h

/-- Key identity: `P_n(X) = ∑_{j=0}^n C(n+j, n) C(2n-j, n) (1 - X)^j`. -/
lemma Ppoly_eq_sum_one_sub (n : ℕ) :
    Ppoly n = ∑ j ∈ Finset.range (n + 1),
      ((Nat.choose (n + j) n * Nat.choose (2 * n - j) n : ℕ) : ℤ) • (1 - X) ^ j := by
  ext k
  rw [finset_sum_coeff]; simp only [coeff_smul, smul_eq_mul]
  by_cases hk : k ≤ n
  · have hLHS : (Ppoly n).coeff k =
        (-1 : ℤ) ^ k * ((Nat.choose (3 * n + 1) (n - k) * Nat.choose (n + k) n : ℕ) : ℤ) := by
      unfold Ppoly; rw [finset_sum_coeff, Finset.sum_eq_single k]
      · simp
      · intro i _ hi; simp [coeff_monomial, hi]
      · intro h; simp only [Finset.mem_range] at h; omega
    rw [hLHS]
    have hcoeff_pow : ∀ j : ℕ, ((1 - X : Polynomial ℤ) ^ j).coeff k =
        (-1 : ℤ) ^ k * (Nat.choose j k : ℤ) := by
      intro j
      rw [show (1 - X : Polynomial ℤ) = (-X) + 1 by ring, add_pow, finset_sum_coeff]
      by_cases hkj : k ≤ j
      · rw [Finset.sum_eq_single k]
        · rw [one_pow, mul_one, show (-X : Polynomial ℤ) = C (-1) * X by simp, mul_pow,
              ← C_pow, mul_comm (C ((-1 : ℤ) ^ k)), mul_assoc, coeff_X_pow_mul', if_pos (le_refl k)]
          rw [Nat.sub_self, ← C_eq_natCast, coeff_C_mul, coeff_C_zero]
        · intro i _ hi
          rw [one_pow, mul_one, show (-X : Polynomial ℤ) = C (-1) * X by simp, mul_pow,
              ← C_pow, mul_assoc, coeff_C_mul]; simp [coeff_X_pow, hi.symm]
        · intro h; simp only [Finset.mem_range] at h; omega
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp only [Nat.cast_zero, mul_zero]
        apply Finset.sum_eq_zero; intro i hi; simp only [Finset.mem_range] at hi
        rw [one_pow, mul_one, show (-X : Polynomial ℤ) = C (-1) * X by simp, mul_pow,
            ← C_pow, mul_assoc, coeff_C_mul]; simp [coeff_X_pow, (show i ≠ k by omega).symm]
    simp_rw [hcoeff_pow]
    have hRHS_nat : ∑ j ∈ Finset.range (n + 1),
        Nat.choose (n + j) n * Nat.choose (2 * n - j) n * Nat.choose j k =
        Nat.choose (n + k) n * Nat.choose (3 * n + 1) (n - k) := by
      have hfilter : ∑ j ∈ Finset.range (n + 1),
          Nat.choose (n + j) n * Nat.choose (2 * n - j) n * Nat.choose j k =
          ∑ r ∈ Finset.range (n - k + 1),
            Nat.choose (n + (k + r)) n * Nat.choose (2 * n - (k + r)) n * Nat.choose (k + r) k := by
        rw [← Finset.sum_filter_of_ne (p := fun j => k ≤ j)
          (fun j _ hne => by
            by_contra hlt; push Not at hlt
            exact hne (by rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]))]
        symm
        exact Finset.sum_bij (fun r _ => k + r)
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp only [Finset.mem_range] at hr; omega), by omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun j hj => ⟨j - k, Finset.mem_range.mpr (by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            have := (Finset.mem_filter.mp hj).2; omega),
            by have := (Finset.mem_filter.mp hj).2; omega⟩)
          (fun _ _ => rfl)
      rw [hfilter]
      have hfact : ∀ r ∈ Finset.range (n - k + 1),
          Nat.choose (n + (k + r)) n * Nat.choose (2 * n - (k + r)) n * Nat.choose (k + r) k =
          Nat.choose (n + k) n * (Nat.choose (n + k + r) (n + k) * Nat.choose (n + (n - k - r)) n) := by
        intro r hr; simp only [Finset.mem_range] at hr
        have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + (k + r) by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + r by omega)
        have h3 := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + k by omega)
        have h4 := Nat.choose_mul_factorial_mul_factorial (show n + k ≤ n + k + r by omega)
        rw [show n + (k + r) - n = k + r by omega] at h1
        rw [show k + r - k = r by omega] at h2
        rw [show n + k - n = k by omega] at h3
        rw [show n + k + r - (n + k) = r by omega] at h4
        have hsub : 2 * n - (k + r) = n + (n - k - r) := by omega
        have hmid : Nat.choose (n + (k + r)) n * Nat.choose (k + r) k =
            Nat.choose (n + k) n * Nat.choose (n + k + r) (n + k) := by
          apply Nat.eq_of_mul_eq_mul_right (show 0 < n.factorial * k.factorial * r.factorial by positivity)
          calc Nat.choose (n + (k + r)) n * Nat.choose (k + r) k * (n.factorial * k.factorial * r.factorial)
              = Nat.choose (n + (k + r)) n * n.factorial * (Nat.choose (k + r) k * k.factorial * r.factorial) := by ring
            _ = Nat.choose (n + (k + r)) n * n.factorial * (k + r).factorial := by rw [h2]
            _ = (n + (k + r)).factorial := h1
            _ = (n + k + r).factorial := by rw [show n + (k + r) = n + k + r by omega]
            _ = Nat.choose (n + k + r) (n + k) * (n + k).factorial * r.factorial := h4.symm
            _ = Nat.choose (n + k + r) (n + k) * (Nat.choose (n + k) n * n.factorial * k.factorial) * r.factorial := by rw [← h3]
            _ = Nat.choose (n + k) n * Nat.choose (n + k + r) (n + k) * (n.factorial * k.factorial * r.factorial) := by ring
        rw [hsub]; linear_combination hmid * Nat.choose (n + (n - k - r)) n
      rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, vandermonde_upper (n + k) n (n - k)]
      congr 1
      rw [show n + k + n + (n - k) + 1 = 3 * n + 1 by omega]
    calc (-1 : ℤ) ^ k * ((Nat.choose (3 * n + 1) (n - k) * Nat.choose (n + k) n : ℕ) : ℤ)
        = (-1 : ℤ) ^ k * ((Nat.choose (n + k) n * Nat.choose (3 * n + 1) (n - k) : ℕ) : ℤ) := by ring
      _ = (-1 : ℤ) ^ k * ((∑ j ∈ Finset.range (n + 1),
            Nat.choose (n + j) n * Nat.choose (2 * n - j) n * Nat.choose j k : ℕ) : ℤ) := by rw [← hRHS_nat]
      _ = ∑ j ∈ Finset.range (n + 1),
            ((Nat.choose (n + j) n * Nat.choose (2 * n - j) n : ℕ) : ℤ) *
            ((-1 : ℤ) ^ k * (Nat.choose j k : ℤ)) := by
            push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  · have hLHS : (Ppoly n).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Ppoly_natDegree_le n) (by omega))
    rw [hLHS]; symm; apply Finset.sum_eq_zero; intro j hj; simp only [Finset.mem_range] at hj
    have hdeg : ((1 - X : Polynomial ℤ) ^ j).natDegree < k := by
      calc ((1 - X : Polynomial ℤ) ^ j).natDegree ≤ j * (1 - X : Polynomial ℤ).natDegree := natDegree_pow_le
        _ ≤ j * 1 := Nat.mul_le_mul_left _ (by rw [sub_eq_add_neg]; exact (natDegree_add_le _ _).trans (by simp))
        _ < k := by omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]

/-- Sum of hypergeometric coefficients: `∑_{j=0}^n C(n+j, n) C(2n-j, n) = C(3n+1, n)`. -/
lemma sum_Fcoeff (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), Nat.choose (n + j) n * Nat.choose (2 * n - j) n =
      Nat.choose (3 * n + 1) n := by
  have hev := congrArg (Polynomial.eval 0) (Ppoly_eq_sum_one_sub n)
  rw [Ppoly_eval_zero, eval_finset_sum] at hev
  simp only [eval_smul, eval_pow, eval_sub, eval_one, eval_X, sub_zero, one_pow, smul_eq_mul, mul_one] at hev
  exact_mod_cast hev.symm

/-- Exact homogeneous identity for `R_n(X)`:
    `R_n(X) = ∑_{j=0}^n C(n+j, n) C(2n-j, n) (X - 1)^j X^{n-j}`. -/
lemma Rpoly_eq_sum_hom (n : ℕ) :
    Rpoly n = ∑ j ∈ Finset.range (n + 1),
      ((Nat.choose (n + j) n * Nat.choose (2 * n - j) n : ℕ) : ℤ) • ((X - 1) ^ j * X ^ (n - j)) := by
  -- Evaluate both sides via `aeval`? Even simpler: substitute `X ↦ X⁻¹` in `P_n(X)`!
  -- Actually compare coefficients of `X^k` directly for `k ≤ n` using `Rpoly_eq_Rpoly'`:
  rw [Rpoly_eq_Rpoly']
  ext k
  have hrev_P : (Rpoly' n).coeff k = if k ≤ n then (Ppoly n).coeff (n - k) else 0 := by
    by_cases hk : k ≤ n
    · rw [if_pos hk]; unfold Rpoly' Ppoly
      rw [finset_sum_coeff, finset_sum_coeff, Finset.sum_eq_single k, Finset.sum_eq_single (n - k)]
      · simp [show n - (n - k) = k by omega, show n + (n - k) = 2 * n - k by omega]
      · intro i _ hi; simp [coeff_monomial, hi]
      · intro h; simp only [Finset.mem_range] at h; omega
      · intro i _ hi; simp [coeff_monomial, hi]
      · intro h; simp only [Finset.mem_range] at h; omega
    · rw [if_neg hk]; unfold Rpoly'; rw [finset_sum_coeff]
      apply Finset.sum_eq_zero; intro i hi; simp only [Finset.mem_range] at hi
      simp [coeff_monomial, (show i ≠ k by omega)]
  rw [hrev_P, finset_sum_coeff]
  by_cases hk : k ≤ n
  · rw [if_pos hk, Ppoly_eq_sum_one_sub, finset_sum_coeff]
    apply Finset.sum_congr rfl; intro j hj; simp only [Finset.mem_range] at hj
    simp only [coeff_smul, smul_eq_mul]; congr 1
    -- Show coeff_{n-k} ((1-X)^j) = coeff_k ((X-1)^j * X^(n-j))!
    have hL : ((1 - X : Polynomial ℤ) ^ j).coeff (n - k) = (-1 : ℤ) ^ (n - k) * (Nat.choose j (n - k) : ℤ) := by
      rw [show (1 - X : Polynomial ℤ) = (-X) + 1 by ring, add_pow, finset_sum_coeff]
      by_cases hle : n - k ≤ j
      · rw [Finset.sum_eq_single (n - k)]
        · rw [one_pow, mul_one, show (-X : Polynomial ℤ) = C (-1) * X by simp, mul_pow,
              ← C_pow, mul_assoc, coeff_C_mul, ← C_eq_natCast, mul_comm (X ^ _), coeff_C_mul,
              coeff_X_pow_self, mul_one]
        · intro i _ hi
          rw [one_pow, mul_one, show (-X : Polynomial ℤ) = C (-1) * X by simp, mul_pow,
              ← C_pow, mul_assoc, coeff_C_mul]; simp [coeff_X_pow, hi.symm]
        · intro h; simp only [Finset.mem_range] at h; omega
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp only [Nat.cast_zero, mul_zero]
        apply Finset.sum_eq_zero; intro i hi; simp only [Finset.mem_range] at hi
        rw [one_pow, mul_one, show (-X : Polynomial ℤ) = C (-1) * X by simp, mul_pow,
            ← C_pow, mul_assoc, coeff_C_mul]; simp [coeff_X_pow, (show i ≠ n - k by omega).symm]
    have hR : ((X - 1 : Polynomial ℤ) ^ j * X ^ (n - j)).coeff k =
        if n - j ≤ k then (-1 : ℤ) ^ (j - (k - (n - j))) * (Nat.choose j (k - (n - j)) : ℤ) else 0 := by
      rw [mul_comm, coeff_X_pow_mul']
      split_ifs with hle
      · rw [sub_eq_add_neg, add_pow, finset_sum_coeff]
        by_cases hkj : k - (n - j) ≤ j
        · rw [Finset.sum_eq_single (k - (n - j))]
          · rw [show (-1 : Polynomial ℤ) = C (-1) by simp, ← C_pow,
                ← C_eq_natCast, show X ^ (k - (n - j)) * C ((-1 : ℤ) ^ (j - (k - (n - j)))) * C (Nat.choose j (k - (n - j)) : ℤ) =
                  C ((-1 : ℤ) ^ (j - (k - (n - j))) * (Nat.choose j (k - (n - j)) : ℤ)) * X ^ (k - (n - j)) by
                  rw [map_mul]; ring,
                coeff_C_mul, coeff_X_pow_self, mul_one]
          · intro i _ hi
            rw [show (-1 : Polynomial ℤ) = C (-1) by simp, ← C_pow, ← C_eq_natCast,
                show X ^ i * C ((-1 : ℤ) ^ (j - i)) * C (Nat.choose j i : ℤ) =
                  C ((-1 : ℤ) ^ (j - i) * (Nat.choose j i : ℤ)) * X ^ i by rw [map_mul]; ring,
                coeff_C_mul, coeff_X_pow, if_neg hi.symm, mul_zero]
          · intro h; simp only [Finset.mem_range] at h; omega
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp only [Nat.cast_zero, mul_zero]
          apply Finset.sum_eq_zero; intro i hi; simp only [Finset.mem_range] at hi
          rw [show (-1 : Polynomial ℤ) = C (-1) by simp, ← C_pow, ← C_eq_natCast,
              show X ^ i * C ((-1 : ℤ) ^ (j - i)) * C (Nat.choose j i : ℤ) =
                C ((-1 : ℤ) ^ (j - i) * (Nat.choose j i : ℤ)) * X ^ i by rw [map_mul]; ring,
              coeff_C_mul, coeff_X_pow, if_neg (show k - (n - j) ≠ i by omega), mul_zero]
      · rfl
    rw [hL, hR]
    split_ifs with hle
    · rw [show j - (k - (n - j)) = n - k by omega,
          ← Nat.choose_symm_of_eq_add (show j = (k - (n - j)) + (n - k) by omega)]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [if_neg hk]; symm; apply Finset.sum_eq_zero; intro j hj; simp only [Finset.mem_range] at hj
    simp only [coeff_smul, smul_eq_mul]
    have hdeg : ((X - 1 : Polynomial ℤ) ^ j * X ^ (n - j)).natDegree < k := by
      have h1 : (X - 1 : Polynomial ℤ).natDegree ≤ 1 := by
        rw [sub_eq_add_neg]; exact (natDegree_add_le _ _).trans (by simp)
      calc ((X - 1 : Polynomial ℤ) ^ j * X ^ (n - j)).natDegree
          ≤ ((X - 1 : Polynomial ℤ) ^ j).natDegree + (X ^ (n - j) : Polynomial ℤ).natDegree := natDegree_mul_le
        _ ≤ j * 1 + (n - j) := Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left j h1)) (natDegree_X_pow_le _)
        _ < k := by omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]

/-- Exact sharp archimedean bound for `P_n(A)`, `Q_n(A)`, AND `R_n(A)` (`≤ C(3n+1, n) * M^n`!!). -/
lemma norm_eval_Ppoly_le {K : Type*} [NormedField K] [CharZero K] (n : ℕ) (A : K) :
    ‖(Ppoly n).eval₂ (Int.castRingHom K) A‖ ≤
      (Nat.choose (3 * n + 1) n : ℝ) * (max 1 (max ‖A‖ ‖1 - A‖)) ^ n := by
  have hnat_le : ∀ k : ℕ, ‖(k : K)‖ ≤ (k : ℝ) := fun k => by
    induction k with
    | zero => simp
    | succ m ih => push_cast; exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  set M := max 1 (max ‖A‖ ‖1 - A‖)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hB : ‖1 - A‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  rw [Ppoly_eq_sum_one_sub, eval₂_finsetSum]
  calc _ ≤ ∑ j ∈ Finset.range (n + 1),
          ‖(((Nat.choose (n + j) n * Nat.choose (2 * n - j) n : ℕ) : ℤ) • (1 - X : Polynomial ℤ) ^ j).eval₂ (Int.castRingHom K) A‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          (Nat.choose (n + j) n * Nat.choose (2 * n - j) n : ℝ) * M ^ n := by
        apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_range] at hj
        rw [zsmul_eq_mul, ← C_eq_intCast, eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_one, eval₂_X,
            norm_mul, norm_pow, Int.cast_natCast, map_natCast]
        have hc := hnat_le (Nat.choose (n + j) n * Nat.choose (2 * n - j) n)
        have hp : ‖1 - A‖ ^ j ≤ M ^ n :=
          (pow_le_pow_left₀ (norm_nonneg _) hB j).trans (pow_le_pow_right₀ hM1 (by omega))
        push_cast at hc ⊢
        exact mul_le_mul hc hp (by positivity) (by positivity)
    _ = (∑ j ∈ Finset.range (n + 1), (Nat.choose (n + j) n * Nat.choose (2 * n - j) n : ℝ)) * M ^ n := by
        rw [← Finset.sum_mul]
    _ = (Nat.choose (3 * n + 1) n : ℝ) * M ^ n := by congr 1; exact_mod_cast sum_Fcoeff n

lemma norm_eval_Qpoly_le {K : Type*} [NormedField K] [CharZero K] (n : ℕ) (A : K) :
    ‖(Qpoly n).eval₂ (Int.castRingHom K) A‖ ≤
      (Nat.choose (3 * n + 1) n : ℝ) * (max 1 (max ‖A‖ ‖1 - A‖)) ^ n := by
  unfold Qpoly
  rw [zsmul_eq_mul, ← C_eq_intCast, eval₂_mul, eval₂_C, eval₂_comp, eval₂_sub, eval₂_one, eval₂_X,
      norm_mul]
  have h1 : ‖(Int.castRingHom K) (((-1 : ℤ) ^ n : ℤ) : ℤ)‖ = 1 := by
    simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
  rw [show ‖(Int.castRingHom K) _‖ = 1 from by simp [map_pow, map_neg, map_one], one_mul]
  have h := norm_eval_Ppoly_le n (1 - A)
  rwa [show 1 - (1 - A) = A by ring, max_comm ‖1 - A‖ ‖A‖] at h

lemma norm_eval_Rpoly_le {K : Type*} [NormedField K] [CharZero K] (n : ℕ) (A : K) :
    ‖(Rpoly n).eval₂ (Int.castRingHom K) A‖ ≤
      (Nat.choose (3 * n + 1) n : ℝ) * (max 1 (max ‖A‖ ‖1 - A‖)) ^ n := by
  have hnat_le : ∀ k : ℕ, ‖(k : K)‖ ≤ (k : ℝ) := fun k => by
    induction k with
    | zero => simp
    | succ m ih => push_cast; exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  set M := max 1 (max ‖A‖ ‖1 - A‖)
  have hA : ‖A‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hB : ‖A - 1‖ ≤ M := by
    rw [norm_sub_rev]; exact (le_max_right _ _).trans (le_max_right _ _)
  rw [Rpoly_eq_sum_hom]
  rw [Polynomial.eval₂_finsetSum (Int.castRingHom K) _]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (n + 1),
          ‖(((Nat.choose (n + j) n * Nat.choose (2 * n - j) n : ℕ) : ℤ) • ((X - 1 : Polynomial ℤ) ^ j * X ^ (n - j))).eval₂ (Int.castRingHom K) A‖
      ≤ ∑ j ∈ Finset.range (n + 1),
          (Nat.choose (n + j) n * Nat.choose (2 * n - j) n : ℝ) * M ^ n := by
        apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_range] at hj
        rw [zsmul_eq_mul, ← C_eq_intCast, eval₂_mul, eval₂_C, eval₂_mul, eval₂_pow, eval₂_pow, eval₂_sub, eval₂_one, eval₂_X,
            norm_mul, norm_mul, norm_pow, norm_pow, eq_intCast, Int.cast_natCast]
        have hc := hnat_le (Nat.choose (n + j) n * Nat.choose (2 * n - j) n)
        have hp : ‖A - 1‖ ^ j * ‖A‖ ^ (n - j) ≤ M ^ n := by
          calc ‖A - 1‖ ^ j * ‖A‖ ^ (n - j) ≤ M ^ j * M ^ (n - j) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB j) (pow_le_pow_left₀ (norm_nonneg _) hA (n - j))
                  (by positivity) (by positivity)
            _ = M ^ n := by rw [← pow_add, show j + (n - j) = n by omega]
        push_cast at hc ⊢
        exact mul_le_mul hc hp (by positivity) (by positivity)
    _ = (∑ j ∈ Finset.range (n + 1), (Nat.choose (n + j) n * Nat.choose (2 * n - j) n : ℝ)) * M ^ n := by
        rw [← Finset.sum_mul]
    _ = (Nat.choose (3 * n + 1) n : ℝ) * M ^ n := by congr 1; exact_mod_cast sum_Fcoeff n

/-- Exact binomial bound: `C(3n+1, n) ≤ 2 * (27 / 4)^n` (actually `≤ 2^ (3n+1) = 2 * 8^n`,
    even sharper via `8^n` is already tiny: `log(2 * 8^n) / n → log 8 = 2.08`!!). -/
lemma choose_3n1_le_pow_eight (n : ℕ) : Nat.choose (3 * n + 1) n ≤ 2 * 8 ^ n := by
  calc Nat.choose (3 * n + 1) n
      ≤ ∑ k ∈ Finset.range (3 * n + 2), Nat.choose (3 * n + 1) k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    _ = 2 ^ (3 * n + 1) := Nat.sum_range_choose (3 * n + 1)
    _ = 2 * 8 ^ n := by rw [pow_succ, pow_mul]; ring_nf

/-- Wronskian `W_{n+1}(X) = X^2 * R_n(X) * P_{n+1}(X) - P_n(X) * R_{n+1}(X)`. -/
noncomputable def Wronskian (n : ℕ) : Polynomial ℤ :=
  X ^ 2 * Rpoly n * Ppoly (n + 1) - Ppoly n * Rpoly (n + 1)

lemma Wronskian_roots {K : Type*} [Field K] [CharZero K] (n : ℕ) (A : K)
    (hW : (Wronskian n).eval₂ (Int.castRingHom K) A = 0) :
    A = 1 ∨ A ^ 2 - A + 1 = 0 := by
  -- 1. Show (1 - X)^(2n+1) ∣ Wronskian n in Polynomial ℤ!
  have hmul_W : X ^ (2 * n + 1) * Wronskian n =
      (1 - X) ^ (2 * n + 1) * (Qpoly n * Rpoly (n + 1) - (1 - X) ^ 2 * Rpoly n * Qpoly (n + 1)) := by
    have h1 := hypergeometric_identity n
    have h2 := hypergeometric_identity (n + 1)
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega] at h2
    unfold Wronskian
    rw [show X ^ (2 * n + 1) * (X ^ 2 * Rpoly n * Ppoly (n + 1) - Ppoly n * Rpoly (n + 1)) =
        X ^ 2 * Rpoly n * (X ^ (2 * n + 1) * Ppoly (n + 1)) -
        Rpoly (n + 1) * (X ^ (2 * n + 1) * Ppoly n) by ring]
    have h1' : X ^ (2 * n + 1) * Ppoly n = Rpoly n - (1 - X) ^ (2 * n + 1) * Qpoly n := by
      linear_combination h1
    have h2' : X ^ 2 * (X ^ (2 * n + 1) * Ppoly (n + 1)) = Rpoly (n + 1) - (1 - X) ^ (2 * n + 1) * ((1 - X) ^ 2 * Qpoly (n + 1)) := by
      linear_combination h2
    calc X ^ 2 * Rpoly n * (X ^ (2 * n + 1) * Ppoly (n + 1)) - Rpoly (n + 1) * (X ^ (2 * n + 1) * Ppoly n)
        = Rpoly n * (X ^ 2 * (X ^ (2 * n + 1) * Ppoly (n + 1))) - Rpoly (n + 1) * (X ^ (2 * n + 1) * Ppoly n) := by ring
      _ = Rpoly n * (Rpoly (n + 1) - (1 - X) ^ (2 * n + 1) * ((1 - X) ^ 2 * Qpoly (n + 1))) -
          Rpoly (n + 1) * (Rpoly n - (1 - X) ^ (2 * n + 1) * Qpoly n) := by rw [h1', h2']
      _ = (1 - X) ^ (2 * n + 1) * (Qpoly n * Rpoly (n + 1) - (1 - X) ^ 2 * Rpoly n * Qpoly (n + 1)) := by ring
  have hcop : IsCoprime (X ^ (2 * n + 1) : Polynomial ℤ) ((1 - X) ^ (2 * n + 1)) :=
    (show IsCoprime (X : Polynomial ℤ) (1 - X) from ⟨1, 1, by ring⟩).pow
  have hdvd_1 : (1 - X) ^ (2 * n + 1) ∣ Wronskian n :=
    hcop.symm.dvd_of_dvd_mul_left ⟨Qpoly n * Rpoly (n + 1) - (1 - X) ^ 2 * Rpoly n * Qpoly (n + 1), hmul_W⟩
  obtain ⟨U, hU_eq⟩ := hdvd_1
  -- 2. Bound degree of U: deg U ≤ 2!
  have hW_deg : (Wronskian n).natDegree ≤ 2 * n + 3 := by
    unfold Wronskian
    have h1 : (X ^ 2 * Rpoly n * Ppoly (n + 1)).natDegree ≤ 2 * n + 3 := by
      calc _ ≤ (X ^ 2 * Rpoly n).natDegree + (Ppoly (n + 1)).natDegree := natDegree_mul_le
        _ ≤ (2 + n) + (n + 1) := Nat.add_le_add
            (natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le 2) (Rpoly_natDegree_le n)))
            (Ppoly_natDegree_le (n + 1))
        _ = 2 * n + 3 := by omega
    have h2 : (Ppoly n * Rpoly (n + 1)).natDegree ≤ 2 * n + 1 := by
      calc _ ≤ (Ppoly n).natDegree + (Rpoly (n + 1)).natDegree := natDegree_mul_le
        _ ≤ n + (n + 1) := Nat.add_le_add (Ppoly_natDegree_le n) (Rpoly_natDegree_le (n + 1))
        _ = 2 * n + 1 := by omega
    exact (natDegree_sub_le _ _).trans (max_le h1 (by omega))
  have hU_ne : U ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hU_eq
    have hev0 := congrArg (Polynomial.eval 0) hU_eq
    rw [eval_zero] at hev0
    unfold Wronskian at hev0
    simp only [eval_sub, eval_mul, eval_pow, eval_X, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
               zero_sub, neg_eq_zero, Ppoly_eval_zero, Rpoly_eval_zero] at hev0
    have h1 : (Nat.choose (3 * n + 1) n : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : n ≤ 3 * n + 1)).ne'
    have h2 : ((-1 : ℤ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3 : (Nat.choose (2 * (n + 1)) (n + 1) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : n + 1 ≤ 2 * (n + 1))).ne'
    exact mul_ne_zero h1 (mul_ne_zero h2 h3) hev0
  have h1X_deg : ((1 - X : Polynomial ℤ) ^ (2 * n + 1)).natDegree = 2 * n + 1 := by
    have h1 : (1 - X : Polynomial ℤ).natDegree = 1 := by
      rw [show (1 - X : Polynomial ℤ) = C (-1) * X + C 1 by simp; ring]
      exact natDegree_linear (by norm_num)
    rw [natDegree_pow, h1, mul_one]
  have h1X_ne : ((1 - X : Polynomial ℤ) ^ (2 * n + 1)) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at h1X_deg; omega
  have hU_deg : U.natDegree ≤ 2 := by
    have := natDegree_mul h1X_ne hU_ne
    rw [← hU_eq, h1X_deg] at this; omega
  -- 3. Show (X^2 - X + 1) ∣ U via exact modByMonic in Polynomial ℤ!
  have hcyc : ∀ (m : ℕ), X ^ 2 - X + 1 ∣ Rpoly m - X ^ (2 * m) * Ppoly m := by
    intro m
    -- Since X^2 - X + 1 is monic, work in Polynomial ℤ ⧸ Ideal.span {X^2 - X + 1}!
    set I := Ideal.span ({X ^ 2 - X + 1} : Set (Polynomial ℤ))
    set q := Ideal.Quotient.mk I
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    set ω := q X
    have hω_sq : ω ^ 2 - ω + 1 = 0 := by
      have : q (X ^ 2 - X + 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simpa [ω] using this
    have hω_inv : ω * (1 - ω) = 1 := by linear_combination -hω_sq
    have hω_cube : ω ^ 3 = -1 := by linear_combination (ω + 1) * hω_sq
    have hneg1 : (-1 : Polynomial ℤ ⧸ I) = ω ^ 3 := hω_cube.symm
    -- Key relation: q(R_m) = (-1)^m * ω^m * q(Q_m) (from R_m = X^m P_m(1/X) and Q_m = (-1)^m P_m(1-X))!
    have hRQ : q (Rpoly m) = (-1) ^ m * ω ^ m * q (Qpoly m) := by
      have hPR : ∀ p : Polynomial ℤ, p = Ppoly m →
          q (Rpoly m) = ω ^ m * q ((Ppoly m).comp (1 - X)) := by
        intro _ _
        rw [Rpoly_eq_Rpoly']; unfold Rpoly' Ppoly
        rw [map_sum, sum_comp, map_sum, Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => m - k)
          (fun k hk => Finset.mem_range.mpr (by simp only [Finset.mem_range] at hk; omega))
          (fun k₁ hk₁ k₂ hk₂ h => by simp only [Finset.mem_range] at hk₁ hk₂; omega)
          (fun k hk => ⟨m - k, Finset.mem_range.mpr (by simp only [Finset.mem_range] at hk; omega),
            by simp only [Finset.mem_range] at hk; omega⟩)
          (fun k hk => ?_)
        simp only [Finset.mem_range] at hk
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
            show m - (m - k) = k by omega, show m + (m - k) = 2 * m - k by omega]
        simp only [map_mul, map_pow, mul_comp, C_comp, pow_comp, X_comp, map_sub, map_one]
        have hpow_one : ω ^ (m - k) * (1 - ω) ^ (m - k) = 1 := by
          rw [← mul_pow, hω_inv, one_pow]
        set C_k := q (C (-1)) ^ (m - k) * q (C ↑((3 * m + 1).choose k * (2 * m - k).choose m))
        change C_k * ω ^ k = ω ^ m * (C_k * (1 - ω) ^ (m - k))
        calc C_k * ω ^ k = C_k * ω ^ k * (ω ^ (m - k) * (1 - ω) ^ (m - k)) := by rw [hpow_one, mul_one]
          _ = C_k * (ω ^ k * ω ^ (m - k)) * (1 - ω) ^ (m - k) := by ring
          _ = ω ^ m * (C_k * (1 - ω) ^ (m - k)) := by rw [← pow_add, show k + (m - k) = m by omega]; ring
      rw [hPR (Ppoly m) rfl]; unfold Qpoly
      simp only [zsmul_eq_mul, map_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      have hsq1 : ((-1 : Polynomial ℤ ⧸ I) ^ m) * ((-1) ^ m) = 1 := by
        rw [← mul_pow]; norm_num
      calc ω ^ m * q ((Ppoly m).comp (1 - X))
          = ((-1) ^ m * (-1) ^ m) * ω ^ m * q ((Ppoly m).comp (1 - X)) := by rw [hsq1, one_mul]
        _ = (-1) ^ m * ω ^ m * ((-1) ^ m * q ((Ppoly m).comp (1 - X))) := by ring
    -- Apply hypergeometric_identity at ω:
    have hid := congrArg q (hypergeometric_identity m)
    simp only [map_add, map_mul, map_pow, map_sub, map_one] at hid
    change ω ^ (2 * m + 1) * q (Ppoly m) + (1 - ω) ^ (2 * m + 1) * q (Qpoly m) = q (Rpoly m) at hid
    -- Multiply hid by ω^(2m+1):
    have hpow_id : ω ^ (2 * m + 1) * (1 - ω) ^ (2 * m + 1) = 1 := by rw [← mul_pow, hω_inv, one_pow]
    have hstep1 : ω ^ (2 * m + 1) * q (Rpoly m) =
        ω ^ (4 * m + 2) * q (Ppoly m) + q (Qpoly m) := by
      have := congrArg (ω ^ (2 * m + 1) * ·) hid
      rw [mul_add, ← mul_assoc, ← mul_assoc, hpow_id, one_mul, ← pow_add,
          show (2 * m + 1) + (2 * m + 1) = 4 * m + 2 by omega] at this
      exact this.symm
    have hω6 : ω ^ 6 = 1 := by
      calc ω ^ 6 = (ω ^ 3) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hω_cube]
        _ = 1 := by norm_num
    have hQ_eq : q (Qpoly m) = ω ^ (2 * m) * q (Rpoly m) := by
      rw [hRQ]
      have h1 : (-1 : Polynomial ℤ ⧸ I) ^ m = ω ^ (3 * m) := by rw [pow_mul, hω_cube]
      rw [h1]
      symm
      calc ω ^ (2 * m) * (ω ^ (3 * m) * ω ^ m * q (Qpoly m))
          = (ω ^ 6) ^ m * q (Qpoly m) := by
              rw [← pow_mul, show 6 * m = 2 * m + 3 * m + m by omega, pow_add, pow_add]; ring
        _ = q (Qpoly m) := by rw [hω6, one_pow, one_mul]
    have hid := congrArg q (hypergeometric_identity m)
    simp only [map_add, map_mul, map_pow, map_sub, map_one] at hid
    change ω ^ (2 * m + 1) * q (Ppoly m) + (1 - ω) ^ (2 * m + 1) * q (Qpoly m) = q (Rpoly m) at hid
    rw [hQ_eq] at hid
    have hcoeff_R : (1 - ω) ^ (2 * m + 1) * ω ^ (2 * m) = -ω ^ 2 := by
      have h1w : (1 - ω : Polynomial ℤ ⧸ I) = -ω ^ 2 := by linear_combination hω_sq
      rw [h1w]
      have hnegpow : (-ω ^ 2) ^ (2 * m + 1) = (-1) ^ (2 * m + 1) * ω ^ (4 * m + 2) := by
        rw [show -ω ^ 2 = (-1 : Polynomial ℤ ⧸ I) * ω ^ 2 by ring, mul_pow, ← pow_mul]; ring_nf
      rw [hnegpow]
      have hodd : (-1 : Polynomial ℤ ⧸ I) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd, mul_assoc, ← pow_add, show 4 * m + 2 + 2 * m = 6 * m + 2 by omega,
          pow_add, pow_mul, hω6, one_pow, one_mul]
      ring
    rw [show (1 - ω) ^ (2 * m + 1) * (ω ^ (2 * m) * q (Rpoly m)) =
        ((1 - ω) ^ (2 * m + 1) * ω ^ (2 * m)) * q (Rpoly m) by ring, hcoeff_R] at hid
    have hstep : ω ^ (2 * m + 1) * q (Ppoly m) = ω * q (Rpoly m) := by
      linear_combination hid + hω_sq * q (Rpoly m)
    have hfin : q (Rpoly m) = ω ^ (2 * m) * q (Ppoly m) := by
      have := congrArg ((1 - ω) * ·) hstep
      rw [show (1 - ω) * (ω ^ (2 * m + 1) * q (Ppoly m)) =
            (ω * (1 - ω)) * (ω ^ (2 * m) * q (Ppoly m)) by rw [pow_succ]; ring,
          show (1 - ω) * (ω * q (Rpoly m)) = (ω * (1 - ω)) * q (Rpoly m) by ring,
          hω_inv, one_mul, one_mul] at this
      exact this.symm
    change q (Rpoly m - X ^ (2 * m) * Ppoly m) = 0
    simp only [map_sub, map_mul, map_pow]
    change q (Rpoly m) - ω ^ (2 * m) * q (Ppoly m) = 0
    exact sub_eq_zero.mpr hfin
  have hdvd_Wcyc : X ^ 2 - X + 1 ∣ Wronskian n := by
    have h1 := hcyc n
    have h2 := hcyc (n + 1)
    have hW_eq : Wronskian n =
        X ^ 2 * (Rpoly n - X ^ (2 * n) * Ppoly n) * Ppoly (n + 1) -
        Ppoly n * (Rpoly (n + 1) - X ^ (2 * (n + 1)) * Ppoly (n + 1)) := by
      unfold Wronskian; ring
    rw [hW_eq]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _) (dvd_mul_of_dvd_right h2 _)
  have hcop2 : IsCoprime ((1 - X : Polynomial ℤ) ^ (2 * n + 1)) (X ^ 2 - X + 1) :=
    (show IsCoprime (1 - X : Polynomial ℤ) (X ^ 2 - X + 1) from ⟨X, 1, by ring⟩).pow_left
  have hdvd_U : X ^ 2 - X + 1 ∣ U := by
    rw [hU_eq] at hdvd_Wcyc
    exact hcop2.symm.dvd_of_dvd_mul_left hdvd_Wcyc
  obtain ⟨c, hc_eq⟩ := hdvd_U
  have hc_deg : c.natDegree = 0 := by
    have hcyc_deg : (X ^ 2 - X + 1 : Polynomial ℤ).natDegree = 2 := by
      rw [show (X ^ 2 - X + 1 : Polynomial ℤ) = X ^ 2 + (C (-1) * X + C 1) by simp; ring]
      compute_degree!
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc_eq; exact hU_ne hc_eq
    have hcyc_ne : (X ^ 2 - X + 1 : Polynomial ℤ) ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hcyc_deg; omega
    have := natDegree_mul hcyc_ne hc_ne
    rw [← hc_eq, hcyc_deg] at this; omega
  have hc_C : c = C (c.coeff 0) := eq_C_of_natDegree_eq_zero hc_deg
  have hc_ne0 : c.coeff 0 ≠ 0 := by
    intro h0; rw [hc_C, h0, map_zero, mul_zero] at hc_eq; exact hU_ne hc_eq
  rw [hU_eq, hc_eq, hc_C] at hW
  simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_add, eval₂_one, eval₂_X, eval₂_C] at hW
  rcases mul_eq_zero.mp hW with h1 | h2
  · left; have := eq_zero_of_pow_eq_zero h1; exact (sub_eq_zero.mp this).symm
  · rcases mul_eq_zero.mp h2 with h2a | h2b
    · right; exact h2a
    · exact absurd (by simpa using h2b : c.coeff 0 = 0) hc_ne0

end Hypergeometric

/-! ## Section 4: Volume Packing & Cone Covering in Finite-Dimensional Normed Spaces -/

section Packing

/-- Standard ball covering / packing bound in any finite-dimensional real normed space:
    if `A ⊆ closedBall 0 R` is `ρ`-separated (`∀ x ≠ y ∈ A, ρ ≤ ‖x - y‖`),
    then `A.card ≤ (1 + 2 * R / ρ) ^ (finrank ℝ E)`.
    Notice: for `R = 0`, `A` has at most 1 element, and `(1 + 0)^d = 1`! -/
lemma card_separated_le_of_subset_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : Finset E) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hsub : ∀ x ∈ A, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ρ ≤ ‖x - y‖) :
    (A.card : ℝ) ≤ (1 + 2 * R / ρ) ^ Module.finrank ℝ E := by
  classical
  by_cases hnt : Nontrivial E
  · have : Nontrivial E := hnt
    let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
    have hdisj : Set.PairwiseDisjoint (A : Set E) (fun x => Metric.ball x (ρ / 2)) := by
      intro x hx y hy hxy
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
      have hlt : ‖x - y‖ < ρ := by
        calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by abel_nf
          _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
          _ = ‖z - x‖ + ‖z - y‖ := by rw [norm_sub_rev]
          _ < ρ / 2 + ρ / 2 := add_lt_add hzx hzy
          _ = ρ := by ring
      exact not_le_of_gt hlt (hsep x hx y hy hxy)
    have hsub_big : (⋃ x ∈ A, Metric.ball x (ρ / 2)) ⊆ Metric.ball (0 : E) (R + ρ / 2) := by
      intro z hz
      simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
      rcases hz with ⟨x, hx, hzx⟩
      calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ < ρ / 2 + R := add_lt_add_of_lt_of_le hzx (hsub x hx)
        _ = R + ρ / 2 := by ring
    have hmeas_union : μ (⋃ x ∈ A, Metric.ball x (ρ / 2)) = ∑ x ∈ A, μ (Metric.ball x (ρ / 2)) :=
      MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
    have hle_big : ∑ x ∈ A, μ (Metric.ball x (ρ / 2)) ≤ μ (Metric.ball (0 : E) (R + ρ / 2)) := by
      rw [← hmeas_union]; exact MeasureTheory.measure_mono hsub_big
    have hball_eq : ∀ (x : E) (r : ℝ), 0 ≤ r →
        μ (Metric.ball x r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) 1) :=
      fun x r hr => μ.addHaar_ball x hr
    have hunit_pos : 0 < μ (Metric.ball (0 : E) 1) :=
      Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self one_pos⟩
    have hunit_ne_top : μ (Metric.ball (0 : E) 1) ≠ ⊤ :=
      (Metric.isBounded_ball.measure_lt_top (μ := μ)).ne
    have hsum_eq : ∑ x ∈ A, μ (Metric.ball x (ρ / 2)) =
        (A.card : ENNReal) * ENNReal.ofReal ((ρ / 2) ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) 1) := by
      have : ∀ x ∈ A, μ (Metric.ball x (ρ / 2)) =
          ENNReal.ofReal ((ρ / 2) ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) 1) :=
        fun x _ => hball_eq x (ρ / 2) (by linarith)
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hsum_eq, hball_eq 0 (R + ρ / 2) (by linarith)] at hle_big
    have hcancel : (A.card : ENNReal) * ENNReal.ofReal ((ρ / 2) ^ Module.finrank ℝ E) ≤
        ENNReal.ofReal ((R + ρ / 2) ^ Module.finrank ℝ E) := by
      rw [mul_comm _ (μ (Metric.ball (0 : E) 1)), mul_comm _ (μ (Metric.ball (0 : E) 1))] at hle_big
      exact (ENNReal.mul_le_mul_iff_right hunit_pos.ne' hunit_ne_top).mp hle_big
    have hreal : (A.card : ℝ) * (ρ / 2) ^ Module.finrank ℝ E ≤ (R + ρ / 2) ^ Module.finrank ℝ E := by
      rw [← ENNReal.ofReal_natCast A.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcancel
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
    have hpos_pow : 0 < (ρ / 2) ^ Module.finrank ℝ E := by positivity
    calc (A.card : ℝ) ≤ (R + ρ / 2) ^ Module.finrank ℝ E / (ρ / 2) ^ Module.finrank ℝ E :=
          (le_div_iff₀ hpos_pow).mpr hreal
      _ = ((R + ρ / 2) / (ρ / 2)) ^ Module.finrank ℝ E := (div_pow _ _ _).symm
      _ = (1 + 2 * R / ρ) ^ Module.finrank ℝ E := by congr 1; field_simp; ring
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton E := hnt
    have hcard : A.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
    have h1 : (1 : ℝ) ≤ 1 + 2 * R / ρ := by
      have : 0 ≤ 2 * R / ρ := by positivity
      linarith
    calc (A.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      _ ≤ (1 + 2 * R / ρ) ^ Module.finrank ℝ E := one_le_pow₀ h1

/-- Existence of a maximal `ρ`-separated subset covering `S ⊆ closedBall 0 R`:
    there exists `C ⊆ S` with `C.card ≤ (1 + 2 * R / ρ) ^ (finrank ℝ E)` such that
    every `x ∈ S` is within distance `< ρ` of some `c ∈ C`. -/
lemma exists_ball_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Finset E) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hsub : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∃ C : Finset E, C ⊆ S ∧
      (C.card : ℝ) ≤ (1 + 2 * R / ρ) ^ Module.finrank ℝ E ∧
      ∀ x ∈ S, ∃ c ∈ C, ‖x - c‖ < ρ := by
  classical
  let valid : Finset (Finset E) :=
    S.powerset.filter (fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ρ ≤ ‖x - y‖)
  have hne : valid.Nonempty := ⟨∅, by simp [valid]⟩
  obtain ⟨C, hC_mem, hC_max⟩ := valid.exists_max_image Finset.card hne
  have hC_sub : C ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hC_mem).1
  have hC_sep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ρ ≤ ‖x - y‖ := (Finset.mem_filter.mp hC_mem).2
  refine ⟨C, hC_sub, card_separated_le_of_subset_closedBall C hR hρ (fun x hx => hsub x (hC_sub hx)) hC_sep, ?_⟩
  intro x hx
  by_contra hnone
  push Not at hnone
  have hx_not : x ∉ C := by
    intro hxc
    have := hnone x hxc
    simp only [sub_self, norm_zero] at this
    linarith
  have hins_mem : insert x C ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hC_sub), ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact hnone b hb'
    · rw [norm_sub_rev]; exact hnone a ha'
    · exact hC_sep a ha' b hb' hab
  have hcard_le := hC_max (insert x C) hins_mem
  rw [Finset.card_insert_of_notMem hx_not] at hcard_le
  omega

/-- Cone covering of a finite set of nonzero vectors in a finite-dimensional real normed space:
    given `δ > 0`, there exists `C : Finset E` of unit vectors with
    `C.card ≤ (1 + 4 / δ) ^ (finrank ℝ E)` such that for every `x ∈ S`, there is `c ∈ C` with
    `‖(‖x‖⁻¹ • x) - c‖ < δ / 2`.
    Hence any two vectors assigned to the same center `c` satisfy
    `‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ < δ`! -/
lemma exists_cone_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : Finset E) (h0 : ∀ x ∈ S, x ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Finset E, (C.card : ℝ) ≤ (1 + 4 / δ) ^ Module.finrank ℝ E ∧
      ∀ x ∈ S, ∃ c ∈ C, ‖(‖x‖⁻¹ • x) - c‖ < δ / 2 := by
  classical
  let U := S.image (fun x => ‖x‖⁻¹ • x)
  have hU_sub : ∀ u ∈ U, ‖u‖ ≤ 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h0 x hx))]
  obtain ⟨C, _, hC_card, hC_cov⟩ := exists_ball_cover U (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 < δ / 2) hU_sub
  refine ⟨C, ?_, fun x hx => hC_cov _ (Finset.mem_image_of_mem _ hx)⟩
  convert hC_card using 2; field_simp; ring

/-- Helper: if `S` can be covered by `C` balls of radius `ρ` (so `‖x - c‖ < ρ`) and each ball
    contains at most `M` elements of `S`, then `S.card ≤ M * C.card`. -/
lemma card_le_of_ball_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S C : Finset E) {ρ : ℝ} (M : ℕ)
    (hcov : ∀ x ∈ S, ∃ c ∈ C, ‖x - c‖ < ρ)
    (hball : ∀ c ∈ C, (S.filter (fun x => ‖x - c‖ < ρ)).card ≤ M) :
    S.card ≤ M * C.card := by
  classical
  have hsub : S ⊆ C.biUnion (fun c => S.filter (fun x => ‖x - c‖ < ρ)) := by
    intro x hx
    rcases hcov x hx with ⟨c, hc, hxc⟩
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hx, hxc⟩⟩
  calc S.card ≤ (C.biUnion (fun c => S.filter (fun x => ‖x - c‖ < ρ))).card := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ C, (S.filter (fun x => ‖x - c‖ < ρ)).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, M := Finset.sum_le_sum hball
    _ = M * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Packing

/-! ## Section 5: Base Case `r = 0` and Zariski Specialization `ℝ → NumberField` -/

section Specialization

/-- Base case `r = 0`: `x^m = ±1, y^m = ±1, x + y = 1` has NO real solutions! -/
lemma card_zero_rank_eq_zero (g : Fin 0 → ℝˣ × ℝˣ) :
    let S := {p : ℝ × ℝ | p.1 + p.2 = 1 ∧
      ∃ z : ℝˣ × ℝˣ, ((z.1 : ℝ), (z.2 : ℝ)) = p ∧
        ∃ m : ℕ, 0 < m ∧ z ^ m ∈ Subgroup.closure (Set.range g)}
    S = ∅ := by
  intro S
  ext ⟨x, y⟩
  simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hsum, ⟨z1, z2⟩, hz_eq, m, hm, hmem⟩
  have hrange : Set.range g = ∅ := by simp
  rw [hrange, Subgroup.closure_empty, Subgroup.mem_bot] at hmem
  have h1 : ((z1 : ℝ)) ^ m = 1 := by
    have := congrArg (fun p : ℝˣ × ℝˣ => (p.1 : ℝ)) hmem
    simpa using this
  have h2 : ((z2 : ℝ)) ^ m = 1 := by
    have := congrArg (fun p : ℝˣ × ℝˣ => (p.2 : ℝ)) hmem
    simpa using this
  have hunit : ∀ a : ℝ, a ^ m = 1 → a = 1 ∨ a = -1 := by
    intro a ha
    have habs : |a| ^ m = 1 := by rw [← abs_pow, ha, abs_one]
    have h1' : |a| = 1 := by
      rcases lt_trichotomy |a| 1 with hlt | heq | hgt
      · exfalso; have := pow_lt_one₀ (abs_nonneg a) hlt hm.ne'; linarith
      · exact heq
      · exfalso; have := one_lt_pow₀ hgt hm.ne'; linarith
    exact abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1'
  have hx : x = (z1 : ℝ) := (congrArg Prod.fst hz_eq).symm
  have hy : y = (z2 : ℝ) := (congrArg Prod.snd hz_eq).symm
  rw [hx, hy] at hsum
  rcases hunit (z1 : ℝ) h1 with h1' | h1' <;> rcases hunit (z2 : ℝ) h2 with h2' | h2' <;> linarith

/-- Tiny helper: any field quotient of a finite-type `ℚ`-algebra is a `NumberField` (Zariski's Lemma). -/
private lemma numberField_of_finiteType_field (K : Type*) [Field K] [Algebra ℚ K]
    [Algebra.FiniteType ℚ K] : NumberField K := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hfin : Module.Finite ℚ K := finite_of_finite_type_of_isJacobsonRing ℚ K
  have hfd : @Module.Finite ℚ K _ _ (DivisionRing.toRatAlgebra.toModule) := by
    have heq : (inferInstance : Algebra ℚ K) = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    exact heq ▸ hfin
  exact { to_charZero := inferInstance, to_finiteDimensional := hfd }

/-- Helper: finite-set specialization from `ℝ` to a `NumberField K` via Zariski's Lemma. -/
lemma specialize_to_number_field {r : ℕ} (g : Fin r → ℝˣ × ℝˣ)
    (F : Finset (ℝ × ℝ))
    (hF : ∀ p ∈ F, p.1 + p.2 = 1 ∧
      ∃ z : ℝˣ × ℝˣ, ((z.1 : ℝ), (z.2 : ℝ)) = p ∧
        ∃ m : ℕ, 0 < m ∧ z ^ m ∈ Subgroup.closure (Set.range g)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (a b : Fin r → K) (F' : Finset (K × K)),
      (∀ i, a i ≠ 0 ∧ b i ≠ 0) ∧
      F'.card = F.card ∧
      (∀ u ∈ F', u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ u.1 + u.2 = 1 ∧
        ∃ (m : ℕ) (e : Fin r → ℤ), 0 < m ∧
          u.1 ^ m = ∏ i : Fin r, (a i) ^ (e i) ∧
          u.2 ^ m = ∏ i : Fin r, (b i) ^ (e i)) := by
  classical
  -- First extract `(z_p, m_p, e_p)` for each `p ∈ F`!
  have hmem_rep : ∀ z : ℝˣ × ℝˣ, z ∈ Subgroup.closure (Set.range g) →
      ∃ e : Fin r → ℤ, z = ∏ i : Fin r, (g i) ^ (e i) := by
    intro z hz
    -- Subgroup.closure (Set.range g) is commutative, so elements are finite products of g_i^{e_i}!
    induction hz using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      simp
    | one =>
      exact ⟨fun _ => 0, by simp⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨ex, rfl⟩; rcases ihy with ⟨ey, rfl⟩
      refine ⟨fun i => ex i + ey i, ?_⟩
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _; exact (zpow_add (g i) (ex i) (ey i)).symm
    | inv x _ ihx =>
      rcases ihx with ⟨ex, rfl⟩
      refine ⟨fun i => -ex i, ?_⟩
      rw [← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl; intro i _; exact (zpow_neg (g i) (ex i)).symm
  have hdata : ∀ p : ℝ × ℝ, p ∈ F →
      ∃ (m : ℕ) (e : Fin r → ℤ), 0 < m ∧
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 = 1 ∧
        p.1 ^ m = ∏ i : Fin r, ((g i).1 : ℝ) ^ (e i) ∧
        p.2 ^ m = ∏ i : Fin r, ((g i).2 : ℝ) ^ (e i) := by
    intro p hp
    rcases hF p hp with ⟨hsum, z, hz, m, hm, hcl⟩
    rcases hmem_rep (z ^ m) hcl with ⟨e, he⟩
    have h1 : p.1 = (z.1 : ℝ) := (congrArg Prod.fst hz).symm
    have h2 : p.2 = (z.2 : ℝ) := (congrArg Prod.snd hz).symm
    refine ⟨m, e, hm, h1 ▸ z.1.ne_zero, h2 ▸ z.2.ne_zero, hsum, ?_, ?_⟩
    · rw [h1]
      have hfst := congrArg (fun q : ℝˣ × ℝˣ => (q.1 : ℝ)) he
      have hL : ((z ^ m).1 : ℝ) = (z.1 : ℝ) ^ m := by
        change ((Units.coeHom ℝ).comp (MonoidHom.fst ℝˣ ℝˣ)) (z ^ m) = _
        rw [map_pow]; rfl
      have hR : ((∏ i : Fin r, (g i) ^ (e i)).1 : ℝ) = ∏ i : Fin r, ((g i).1 : ℝ) ^ (e i) := by
        change ((Units.coeHom ℝ).comp (MonoidHom.fst ℝˣ ℝˣ)) (∏ i : Fin r, (g i) ^ (e i)) = _
        rw [map_prod]; apply Finset.prod_congr rfl; intro i _; rw [map_zpow]; rfl
      rw [← hL, ← hR]; exact hfst
    · rw [h2]
      have hsnd := congrArg (fun q : ℝˣ × ℝˣ => (q.2 : ℝ)) he
      have hL : ((z ^ m).2 : ℝ) = (z.2 : ℝ) ^ m := by
        change ((Units.coeHom ℝ).comp (MonoidHom.snd ℝˣ ℝˣ)) (z ^ m) = _
        rw [map_pow]; rfl
      have hR : ((∏ i : Fin r, (g i) ^ (e i)).2 : ℝ) = ∏ i : Fin r, ((g i).2 : ℝ) ^ (e i) := by
        change ((Units.coeHom ℝ).comp (MonoidHom.snd ℝˣ ℝˣ)) (∏ i : Fin r, (g i) ^ (e i)) = _
        rw [map_prod]; apply Finset.prod_congr rfl; intro i _; rw [map_zpow]; rfl
      rw [← hL, ← hR]; exact hsnd
  -- Build a finite generating set G_set ⊆ ℝ containing:
  --  g_i.1, g_i.2, g_i.1⁻¹, g_i.2⁻¹
  --  p.1, p.2, p.1⁻¹, p.2⁻¹ for p ∈ F
  --  (p.1 - q.1)⁻¹ for p ≠ q ∈ F (note p.1 + p.2 = 1 = q.1 + q.2 => p ≠ q ↔ p.1 ≠ q.1!)
  let G_gen : Finset ℝ :=
    (Finset.univ.biUnion fun i : Fin r =>
      ({((g i).1 : ℝ), ((g i).2 : ℝ), ((g i).1 : ℝ)⁻¹, ((g i).2 : ℝ)⁻¹} : Finset ℝ)) ∪
    (F.biUnion fun p => ({p.1, p.2, p.1⁻¹, p.2⁻¹} : Finset ℝ)) ∪
    ((F.offDiag).image fun pq => (pq.1.1 - pq.2.1)⁻¹)
  let C : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (G_gen : Set ℝ)
  have hft : Algebra.FiniteType ℚ C := Algebra.FiniteType.adjoin_of_finite G_gen.finite_toSet
  -- Pick a maximal ideal 𝔪 of C!
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal C
  letI : 𝔪.IsMaximal := h𝔪
  -- K := C ⧸ 𝔪 is a field, finite over ℚ (by Zariski's Lemma!), and CharZero!
  letI : Field (C ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  haveI : Algebra.FiniteType ℚ (C ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ 𝔪) Ideal.Quotient.mk_surjective
  haveI : NumberField (C ⧸ 𝔪) := numberField_of_finiteType_field (C ⧸ 𝔪)
  let φ : C →+* (C ⧸ 𝔪) := Ideal.Quotient.mk 𝔪
  -- Helper: any element x ∈ G_gen lifts to C and maps to a nonzero element of K if x⁻¹ ∈ G_gen!
  have hmemC : ∀ x ∈ G_gen, x ∈ C := fun x hx => Algebra.subset_adjoin hx
  have hφ_ne : ∀ (x : ℝ) (hx : x ∈ C) (hxi : x⁻¹ ∈ C), x ≠ 0 → φ ⟨x, hx⟩ ≠ 0 := by
    intro x hx hxi hx0 h0
    have hmul : (⟨x, hx⟩ : C) * ⟨x⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have := congrArg φ hmul
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hgi1 : ∀ i, ((g i).1 : ℝ) ∈ C := fun i => hmemC _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩)))
  have hgi2 : ∀ i, ((g i).2 : ℝ) ∈ C := fun i => hmemC _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩)))
  have hgi1i : ∀ i, ((g i).1 : ℝ)⁻¹ ∈ C := fun i => hmemC _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩)))
  have hgi2i : ∀ i, ((g i).2 : ℝ)⁻¹ ∈ C := fun i => hmemC _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩)))
  have hp1 : ∀ p ∈ F, p.1 ∈ C := fun p hp => hmemC _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩)))
  have hp2 : ∀ p ∈ F, p.2 ∈ C := fun p hp => hmemC _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩)))
  have hp1i : ∀ p ∈ F, p.1⁻¹ ∈ C := fun p hp => hmemC _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩)))
  have hp2i : ∀ p ∈ F, p.2⁻¹ ∈ C := fun p hp => hmemC _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, by simp⟩)))
  let a : Fin r → (C ⧸ 𝔪) := fun i => φ ⟨((g i).1 : ℝ), hgi1 i⟩
  let b : Fin r → (C ⧸ 𝔪) := fun i => φ ⟨((g i).2 : ℝ), hgi2 i⟩
  have hab_ne : ∀ i, a i ≠ 0 ∧ b i ≠ 0 := fun i =>
    ⟨hφ_ne _ (hgi1 i) (hgi1i i) (g i).1.ne_zero, hφ_ne _ (hgi2 i) (hgi2i i) (g i).2.ne_zero⟩
  let mapF : ℝ × ℝ → (C ⧸ 𝔪) × (C ⧸ 𝔪) := fun p =>
    if hp : p ∈ F then (φ ⟨p.1, hp1 p hp⟩, φ ⟨p.2, hp2 p hp⟩) else (0, 0)
  let F' := F.image mapF
  have hinj : Set.InjOn mapF (F : Set (ℝ × ℝ)) := by
    intro p hp q hq heq
    by_contra hne
    have hpx : p.1 ≠ q.1 := by
      intro hx
      have hps := (hF p hp).1; have hqs := (hF q hq).1
      exact hne (Prod.ext hx (by linarith))
    have hdiff_inv : (p.1 - q.1)⁻¹ ∈ C := hmemC _ (by
      simp only [G_gen, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag]
      right; exact ⟨(p, q), ⟨hp, hq, hne⟩, rfl⟩)
    have hdiff_ne : φ ⟨p.1 - q.1, C.sub_mem (hp1 p hp) (hp1 q hq)⟩ ≠ 0 :=
      hφ_ne _ (C.sub_mem (hp1 p hp) (hp1 q hq)) hdiff_inv (sub_ne_zero.mpr hpx)
    have hfst : φ ⟨p.1, hp1 p hp⟩ = φ ⟨q.1, hp1 q hq⟩ := by
      have hp' : p ∈ F := hp
      have hq' : q ∈ F := hq
      have := congrArg Prod.fst heq
      dsimp only [mapF] at this
      rw [dif_pos hp', dif_pos hq'] at this
      exact this
    apply hdiff_ne
    change φ (⟨p.1, hp1 p hp⟩ - ⟨q.1, hp1 q hq⟩) = 0
    rw [map_sub, hfst, sub_self]
  refine ⟨C ⧸ 𝔪, inferInstance, inferInstance, a, b, F', hab_ne,
          Finset.card_image_of_injOn hinj, ?_⟩
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
  rcases hdata p hp with ⟨m, e, hm, hx0, hy0, hsum, hxe, hye⟩
  simp only [mapF, dif_pos hp]
  refine ⟨hφ_ne _ (hp1 p hp) (hp1i p hp) hx0, hφ_ne _ (hp2 p hp) (hp2i p hp) hy0, ?_, m, e, hm, ?_, ?_⟩
  · change φ (⟨p.1, hp1 p hp⟩ + ⟨p.2, hp2 p hp⟩) = 1
    have : (⟨p.1, hp1 p hp⟩ + ⟨p.2, hp2 p hp⟩ : C) = 1 := Subtype.ext hsum
    rw [this, map_one]
  · -- Lift product formula `p.1^m = ∏ (g i).1^(e i)` through `φ` using units of `C`!
    let gu : Fin r → Cˣ := fun i => ⟨⟨((g i).1 : ℝ), hgi1 i⟩, ⟨((g i).1 : ℝ)⁻¹, hgi1i i⟩,
      Subtype.ext (mul_inv_cancel₀ (g i).1.ne_zero), Subtype.ext (inv_mul_cancel₀ (g i).1.ne_zero)⟩
    have hC_eq : (⟨p.1, hp1 p hp⟩ : C) ^ m = ((∏ i : Fin r, (gu i) ^ (e i) : Cˣ) : C) := by
      apply Subtype.ext
      have hR : (((∏ i : Fin r, (gu i) ^ (e i) : Cˣ) : C) : ℝ) = ∏ i : Fin r, ((g i).1 : ℝ) ^ (e i) := by
        change ((C.val.toMonoidHom).comp (Units.coeHom C)) (∏ i : Fin r, (gu i) ^ (e i)) = _
        rw [map_prod]; apply Finset.prod_congr rfl; intro i _; rw [map_zpow]; rfl
      rw [hR]; exact hxe
    have hφ_eq := congrArg φ hC_eq
    rw [map_pow] at hφ_eq
    rw [hφ_eq]
    change ((Units.coeHom (C ⧸ 𝔪)).comp (Units.map φ.toMonoidHom)) (∏ i : Fin r, (gu i) ^ (e i)) = _
    rw [map_prod]; apply Finset.prod_congr rfl; intro i _; rw [map_zpow]; rfl
  · let gu : Fin r → Cˣ := fun i => ⟨⟨((g i).2 : ℝ), hgi2 i⟩, ⟨((g i).2 : ℝ)⁻¹, hgi2i i⟩,
      Subtype.ext (mul_inv_cancel₀ (g i).2.ne_zero), Subtype.ext (inv_mul_cancel₀ (g i).2.ne_zero)⟩
    have hC_eq : (⟨p.2, hp2 p hp⟩ : C) ^ m = ((∏ i : Fin r, (gu i) ^ (e i) : Cˣ) : C) := by
      apply Subtype.ext
      have hR : (((∏ i : Fin r, (gu i) ^ (e i) : Cˣ) : C) : ℝ) = ∏ i : Fin r, ((g i).2 : ℝ) ^ (e i) := by
        change ((C.val.toMonoidHom).comp (Units.coeHom C)) (∏ i : Fin r, (gu i) ^ (e i)) = _
        rw [map_prod]; apply Finset.prod_congr rfl; intro i _; rw [map_zpow]; rfl
      rw [hR]; exact hye
    have hφ_eq := congrArg φ hC_eq
    rw [map_pow] at hφ_eq
    rw [hφ_eq]
    change ((Units.coeHom (C ⧸ 𝔪)).comp (Units.map φ.toMonoidHom)) (∏ i : Fin r, (gu i) ^ (e i)) = _
    rw [map_prod]; apply Finset.prod_congr rfl; intro i _; rw [map_zpow]; rfl

end Specialization

/-! ## Section 6: Places, Product Formula, Height Norm, Quotient `E'`, and Main Number-Field Bound -/

section PlacesHelpers

variable {K : Type*} [Field K] [NumberField K]

/-- Weight of a place in `InfinitePlace K ⊕ S_fin`. -/
noncomputable def placeWeight (S_fin : Finset (NumberField.FinitePlace K)) :
    NumberField.InfinitePlace K ⊕ S_fin → ℝ
  | Sum.inl σ => (σ.mult : ℝ) / (Module.finrank ℚ K : ℝ)
  | Sum.inr _ => 1 / (Module.finrank ℚ K : ℝ)

/-- Absolute value of `x ∈ K` at a place in `InfinitePlace K ⊕ S_fin`. -/
noncomputable def placeAbs (S_fin : Finset (NumberField.FinitePlace K))
    (p : NumberField.InfinitePlace K ⊕ S_fin) (x : K) : ℝ :=
  match p with
  | Sum.inl σ => σ x
  | Sum.inr v => v.val x

lemma placeWeight_pos (S_fin : Finset (NumberField.FinitePlace K))
    (p : NumberField.InfinitePlace K ⊕ S_fin) : 0 < placeWeight S_fin p := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  cases p with
  | inl σ =>
    dsimp [placeWeight]
    exact div_pos (by exact_mod_cast σ.mult_pos) hd
  | inr _ =>
    dsimp [placeWeight]
    exact div_pos one_pos hd

lemma sum_inf_placeWeight (S_fin : Finset (NumberField.FinitePlace K)) :
    ∑ σ : NumberField.InfinitePlace K, placeWeight S_fin (Sum.inl σ) = 1 := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  simp only [placeWeight, ← Finset.sum_div]
  rw [show (∑ σ : NumberField.InfinitePlace K, (σ.mult : ℝ)) = (Module.finrank ℚ K : ℝ) by
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := K)]
  exact div_self hd

lemma placeAbs_pos (S_fin : Finset (NumberField.FinitePlace K))
    (p : NumberField.InfinitePlace K ⊕ S_fin) {x : K} (hx : x ≠ 0) :
    0 < placeAbs S_fin p x := by
  cases p with
  | inl σ => exact σ.pos_iff.mpr hx
  | inr v => exact v.val.1.pos hx

lemma placeAbs_mul (S_fin : Finset (NumberField.FinitePlace K))
    (p : NumberField.InfinitePlace K ⊕ S_fin) (x y : K) :
    placeAbs S_fin p (x * y) = placeAbs S_fin p x * placeAbs S_fin p y := by
  cases p with
  | inl σ => exact map_mul σ x y
  | inr v => exact map_mul v.val x y

lemma placeAbs_inv (S_fin : Finset (NumberField.FinitePlace K))
    (p : NumberField.InfinitePlace K ⊕ S_fin) (x : K) :
    placeAbs S_fin p x⁻¹ = (placeAbs S_fin p x)⁻¹ := by
  cases p with
  | inl σ => exact map_inv₀ σ x
  | inr v => exact map_inv₀ v.val x

lemma placeAbs_div (S_fin : Finset (NumberField.FinitePlace K))
    (p : NumberField.InfinitePlace K ⊕ S_fin) (x y : K) :
    placeAbs S_fin p (x / y) = placeAbs S_fin p x / placeAbs S_fin p y := by
  cases p with
  | inl σ => exact map_div₀ σ x y
  | inr v => exact map_div₀ v.val x y

lemma placeAbs_pow (S_fin : Finset (NumberField.FinitePlace K))
    (p : NumberField.InfinitePlace K ⊕ S_fin) (x : K) (n : ℕ) :
    placeAbs S_fin p (x ^ n) = (placeAbs S_fin p x) ^ n := by
  cases p with
  | inl σ => exact map_pow σ x n
  | inr v => exact map_pow v.val x n

lemma placeAbs_zpow (S_fin : Finset (NumberField.FinitePlace K))
    (p : NumberField.InfinitePlace K ⊕ S_fin) (x : K) (n : ℤ) :
    placeAbs S_fin p (x ^ n) = (placeAbs S_fin p x) ^ n := by
  cases p with
  | inl σ => exact map_zpow₀ σ x n
  | inr v => exact map_zpow₀ v.val x n

lemma placeAbs_one (S_fin : Finset (NumberField.FinitePlace K))
    (p : NumberField.InfinitePlace K ⊕ S_fin) :
    placeAbs S_fin p 1 = 1 := by
  cases p with
  | inl σ => exact map_one σ
  | inr v => exact map_one v.val

/-- Product formula in logarithmic form for `S_fin`-integers `z ≠ 0`:
    if `∀ v ∉ S_fin, v z ≤ 1`, then `∑_p w_p * log |z|_p ≥ 0` (with equality when `∀ v ∉ S_fin, v z = 1`). -/
lemma sum_log_placeAbs_ge_zero (S_fin : Finset (NumberField.FinitePlace K))
    {z : K} (hz : z ≠ 0)
    (hint : ∀ v : NumberField.FinitePlace K, v ∉ S_fin → v z ≤ 1) :
    0 ≤ ∑ p : NumberField.InfinitePlace K ⊕ S_fin, placeWeight S_fin p * Real.log (placeAbs S_fin p z) := by
  classical
  have hprod := NumberField.prod_abs_eq_one hz
  have hfin_supp : (Function.mulSupport (fun v : NumberField.FinitePlace K => v z)).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hz
  have hfin_eq : ∏ᶠ (v : NumberField.FinitePlace K), v z =
      (∏ v ∈ S_fin, v z) * ∏ v ∈ hfin_supp.toFinset \ S_fin, v z := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S_fin ∪ hfin_supp.toFinset)
      (fun v hv => Finset.mem_union_right _ (hfin_supp.mem_toFinset.mpr hv))]
    have hsplit : S_fin ∪ hfin_supp.toFinset = S_fin ∪ (hfin_supp.toFinset \ S_fin) := by
      ext v; simp
    rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  have hout_le : ∏ v ∈ hfin_supp.toFinset \ S_fin, v z ≤ 1 := by
    apply Finset.prod_le_one
    · intro v _; exact v.1.nonneg z
    · intro v hv; exact hint v (Finset.mem_sdiff.mp hv).2
  have hS_prod_ge : 1 ≤ (∏ σ : NumberField.InfinitePlace K, σ z ^ σ.mult) * (∏ v ∈ S_fin, v z) := by
    set P_inf : ℝ := ∏ σ : NumberField.InfinitePlace K, σ z ^ σ.mult
    set P_S : ℝ := ∏ v ∈ S_fin, v z
    set P_out : ℝ := ∏ v ∈ hfin_supp.toFinset \ S_fin, v z
    have hnn : 0 ≤ P_inf * P_S :=
      mul_nonneg (Finset.prod_nonneg fun σ _ => pow_nonneg (σ.1.nonneg z) _)
                 (Finset.prod_nonneg fun v _ => v.1.nonneg z)
    have hprod' : (P_inf * P_S) * P_out = 1 := by
      dsimp only [P_inf, P_S, P_out]; rw [mul_assoc, ← hfin_eq]; exact hprod
    calc (1 : ℝ) = (P_inf * P_S) * P_out := hprod'.symm
      _ ≤ (P_inf * P_S) * 1 := mul_le_mul_of_nonneg_left hout_le hnn
      _ = P_inf * P_S := mul_one _
  have hlog_ge : 0 ≤ Real.log ((∏ σ : NumberField.InfinitePlace K, σ z ^ σ.mult) * (∏ v ∈ S_fin, v z)) :=
    Real.log_nonneg hS_prod_ge
  have hlog_eq : Real.log ((∏ σ : NumberField.InfinitePlace K, σ z ^ σ.mult) * (∏ v ∈ S_fin, v z)) =
      (Module.finrank ℚ K : ℝ) *
      ∑ p : NumberField.InfinitePlace K ⊕ S_fin, placeWeight S_fin p * Real.log (placeAbs S_fin p z) := by
    have hvpos : ∀ v : NumberField.FinitePlace K, 0 < v z := fun v => v.1.pos hz
    have hp1 : 0 < ∏ σ : NumberField.InfinitePlace K, σ z ^ σ.mult :=
      Finset.prod_pos fun σ _ => pow_pos (σ.pos_iff.mpr hz) _
    have hp2 : 0 < ∏ v ∈ S_fin, v z := Finset.prod_pos fun v _ => hvpos v
    have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    rw [Real.log_mul hp1.ne' hp2.ne',
        Real.log_prod (fun σ _ => (pow_pos (σ.pos_iff.mpr hz) _).ne'),
        Real.log_prod (fun v _ => (hvpos v).ne')]
    simp_rw [Real.log_pow]
    rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro σ _
      simp only [placeWeight, placeAbs]; field_simp
    · rw [← Finset.sum_attach S_fin]
      apply Finset.sum_congr rfl; intro v _
      simp only [placeWeight, placeAbs]; field_simp
  rw [hlog_eq] at hlog_ge
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  exact nonneg_of_mul_nonneg_right hlog_ge hd

lemma sum_log_placeAbs_eq_zero (S_fin : Finset (NumberField.FinitePlace K))
    {z : K} (hz : z ≠ 0)
    (hunit : ∀ v : NumberField.FinitePlace K, v ∉ S_fin → v z = 1) :
    ∑ p : NumberField.InfinitePlace K ⊕ S_fin, placeWeight S_fin p * Real.log (placeAbs S_fin p z) = 0 := by
  have h1 := sum_log_placeAbs_ge_zero S_fin hz (fun v hv => (hunit v hv).le)
  have h2 := sum_log_placeAbs_ge_zero S_fin (inv_ne_zero hz) (fun v hv => by rw [map_inv₀, hunit v hv, inv_one])
  have hneg : ∑ p : NumberField.InfinitePlace K ⊕ S_fin, placeWeight S_fin p * Real.log (placeAbs S_fin p z⁻¹) =
      -(∑ p : NumberField.InfinitePlace K ⊕ S_fin, placeWeight S_fin p * Real.log (placeAbs S_fin p z)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro p _
    rw [placeAbs_inv, Real.log_inv]; ring
  linarith

/-- One-line height of a single element: `h₁(x) = ∑_p w_p * max 0 (log |x|_p)`. -/
noncomputable def h1 (S_fin : Finset (NumberField.FinitePlace K)) (x : K) : ℝ :=
  ∑ p : NumberField.InfinitePlace K ⊕ S_fin, placeWeight S_fin p * max 0 (Real.log (placeAbs S_fin p x))

/-- Projective height of `(1, x, y)`: `h2(x, y) = ∑_p w_p * max 0 (max (log |x|_p) (log |y|_p))`. -/
noncomputable def h2 (S_fin : Finset (NumberField.FinitePlace K)) (x y : K) : ℝ :=
  ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
    placeWeight S_fin p * max 0 (max (Real.log (placeAbs S_fin p x)) (Real.log (placeAbs S_fin p y)))

lemma h1_eq_half_abs (S_fin : Finset (NumberField.FinitePlace K)) {x : K} (hx : x ≠ 0)
    (hunit : ∀ v : NumberField.FinitePlace K, v ∉ S_fin → v x = 1) :
    h1 S_fin x = (1 / 2 : ℝ) * ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
      placeWeight S_fin p * |Real.log (placeAbs S_fin p x)| := by
  have h0 := sum_log_placeAbs_eq_zero S_fin hx hunit
  have hmax : ∀ t : ℝ, max 0 t = (|t| + t) / 2 := fun t => by
    cases le_total 0 t with
    | inl h => rw [max_eq_right h, abs_of_nonneg h]; ring
    | inr h => rw [max_eq_left h, abs_of_nonpos h]; ring
  unfold h1
  simp_rw [hmax]
  calc ∑ p, placeWeight S_fin p * ((|Real.log (placeAbs S_fin p x)| + Real.log (placeAbs S_fin p x)) / 2)
      = (1 / 2 : ℝ) * ∑ p, (placeWeight S_fin p * |Real.log (placeAbs S_fin p x)| +
          placeWeight S_fin p * Real.log (placeAbs S_fin p x)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
    _ = (1 / 2 : ℝ) * (∑ p, placeWeight S_fin p * |Real.log (placeAbs S_fin p x)| +
          ∑ p, placeWeight S_fin p * Real.log (placeAbs S_fin p x)) := by rw [Finset.sum_add_distrib]
    _ = (1 / 2 : ℝ) * ∑ p, placeWeight S_fin p * |Real.log (placeAbs S_fin p x)| := by
        rw [h0, add_zero]

lemma h2_nonneg (S_fin : Finset (NumberField.FinitePlace K)) (x y : K) : 0 ≤ h2 S_fin x y :=
  Finset.sum_nonneg fun p _ => mul_nonneg (placeWeight_pos S_fin p).le (le_max_left _ _)

/-- **1-line 2-point separation bound**: for distinct `S_fin`-unit solutions `x₁+y₁=1`, `x₂+y₂=1`,
    with `a = x₂/x₁, b = y₂/y₁`: `h2(x₁, y₁) ≤ h2(a, b) + log 2`. -/
lemma h2_le_ratio_add_log_two (S_fin : Finset (NumberField.FinitePlace K))
    {x₁ y₁ x₂ y₂ : K}
    (hx₁ : x₁ ≠ 0) (hy₁ : y₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₂ : y₂ ≠ 0)
    (h1 : x₁ + y₁ = 1) (h2eq : x₂ + y₂ = 1) (hne : (x₁, y₁) ≠ (x₂, y₂))
    (hu₁ : ∀ v : NumberField.FinitePlace K, v ∉ S_fin → v x₁ = 1 ∧ v y₁ = 1)
    (hu₂ : ∀ v : NumberField.FinitePlace K, v ∉ S_fin → v x₂ = 1 ∧ v y₂ = 1) :
    h2 S_fin x₁ y₁ ≤ h2 S_fin (x₂ / x₁) (y₂ / y₁) + Real.log 2 := by
  set a := x₂ / x₁; set b := y₂ / y₁
  have ha0 : a ≠ 0 := div_ne_zero hx₂ hx₁
  have hb0 : b ≠ 0 := div_ne_zero hy₂ hy₁
  have hab_ne : a - b ≠ 0 := by
    intro h0
    have hab : a = b := sub_eq_zero.mp h0
    have hx_eq : x₂ = a * x₁ := (div_mul_cancel₀ x₂ hx₁).symm
    have hy_eq : y₂ = a * y₁ := by rw [hab]; exact (div_mul_cancel₀ y₂ hy₁).symm
    have ha1 : a = 1 := by
      have : a * (x₁ + y₁) = 1 := by rw [mul_add, ← hx_eq, ← hy_eq, h2eq]
      rw [h1, mul_one] at this; exact this
    rw [ha1, one_mul] at hx_eq hy_eq
    exact hne (Prod.ext hx_eq.symm hy_eq.symm)
  have hx1_eq : x₁ = (1 - b) / (a - b) := by
    have : a * x₁ + b * y₁ = 1 := by
      simp [a, b, div_mul_cancel₀ _ hx₁, div_mul_cancel₀ _ hy₁, h2eq]
    field_simp [hab_ne]; linear_combination this - b * h1
  have hy1_eq : y₁ = (a - 1) / (a - b) := by
    have : a * x₁ + b * y₁ = 1 := by
      simp [a, b, div_mul_cancel₀ _ hx₁, div_mul_cancel₀ _ hy₁, h2eq]
    field_simp [hab_ne]; linear_combination a * h1 - this
  -- Use product formula for (a - b)⁻¹ (note a - b is an S_fin-integer? Wait: a, b are S_fin-units!)
  -- In fact, directly bound max(1, |x₁|_p, |y₁|_p) * |a - b|_p = max(|a-b|_p, |1-b|_p, |a-1|_p)
  --   ≤ 2_arch * max(1, |a|_p, |b|_p)!
  have hlog_max : ∀ {u v : ℝ}, 0 < u → 0 < v → Real.log (max u v) = max (Real.log u) (Real.log v) := by
    intro u v hu hv
    rcases le_total u v with h | h
    · rw [max_eq_right h, max_eq_right (Real.log_le_log hu h)]
    · rw [max_eq_left h, max_eq_left (Real.log_le_log hv h)]
  have hlocal : ∀ p : NumberField.InfinitePlace K ⊕ S_fin,
      max 0 (max (Real.log (placeAbs S_fin p x₁)) (Real.log (placeAbs S_fin p y₁))) +
        Real.log (placeAbs S_fin p (a - b)) ≤
      max 0 (max (Real.log (placeAbs S_fin p a)) (Real.log (placeAbs S_fin p b))) +
        (match p with | Sum.inl _ => Real.log 2 | Sum.inr _ => 0) := by
    intro p
    set Mab := max 1 (max (placeAbs S_fin p a) (placeAbs S_fin p b))
    have hMab_pos : 0 < Mab := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1M : 1 ≤ Mab := le_max_left _ _
    have haM : placeAbs S_fin p a ≤ Mab := (le_max_left _ _).trans (le_max_right _ _)
    have hbM : placeAbs S_fin p b ≤ Mab := (le_max_right _ _).trans (le_max_right _ _)
    have hlogM : Real.log Mab = max 0 (max (Real.log (placeAbs S_fin p a)) (Real.log (placeAbs S_fin p b))) := by
      have ha_p := placeAbs_pos S_fin p ha0
      have hb_p := placeAbs_pos S_fin p hb0
      rw [hlog_max one_pos (lt_of_lt_of_le ha_p (le_max_left _ _)), Real.log_one, hlog_max ha_p hb_p]
    have hmul_log : max 0 (max (Real.log (placeAbs S_fin p x₁)) (Real.log (placeAbs S_fin p y₁))) +
        Real.log (placeAbs S_fin p (a - b)) =
        Real.log (max (placeAbs S_fin p (a - b)) (max (placeAbs S_fin p (1 - b)) (placeAbs S_fin p (a - 1)))) := by
      have hab_p := placeAbs_pos S_fin p hab_ne
      have hx1_p := placeAbs_pos S_fin p hx₁
      have hy1_p := placeAbs_pos S_fin p hy₁
      have hLHS_log : max 0 (max (Real.log (placeAbs S_fin p x₁)) (Real.log (placeAbs S_fin p y₁))) =
          Real.log (max 1 (max (placeAbs S_fin p x₁) (placeAbs S_fin p y₁))) := by
        rw [hlog_max one_pos (lt_of_lt_of_le hx1_p (le_max_left _ _)), Real.log_one, hlog_max hx1_p hy1_p]
      rw [hLHS_log, ← Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne' hab_p.ne']
      congr 1
      have h1' : 1 * placeAbs S_fin p (a - b) = placeAbs S_fin p (a - b) := one_mul _
      have h2' : placeAbs S_fin p x₁ * placeAbs S_fin p (a - b) = placeAbs S_fin p (1 - b) := by
        rw [← placeAbs_mul, hx1_eq, div_mul_cancel₀ _ hab_ne]
      have h3' : placeAbs S_fin p y₁ * placeAbs S_fin p (a - b) = placeAbs S_fin p (a - 1) := by
        rw [← placeAbs_mul, hy1_eq, div_mul_cancel₀ _ hab_ne]
      rw [max_mul_of_nonneg _ _ hab_p.le, max_mul_of_nonneg _ _ hab_p.le, h1', h2', h3']
    rw [hmul_log, ← hlogM]
    cases p with
    | inl σ =>
      have htri : ∀ u v : K, σ (u - v) ≤ σ u + σ v := fun u v => by
        rw [sub_eq_add_neg]; exact (σ.1.add_le u (-v)).trans (by rw [map_neg_eq_map]; rfl)
      have hbound : max (σ (a - b)) (max (σ (1 - b)) (σ (a - 1))) ≤ 2 * Mab := by
        change σ a ≤ Mab at haM; change σ b ≤ Mab at hbM
        exact max_le (by linarith [htri a b]) (max_le (by linarith [htri 1 b, map_one σ]) (by linarith [htri a 1, map_one σ]))
      calc Real.log _ ≤ Real.log (2 * Mab) :=
            Real.log_le_log (lt_of_lt_of_le (placeAbs_pos S_fin (Sum.inl σ) hab_ne) (le_max_left _ _)) hbound
        _ = Real.log Mab + Real.log 2 := by rw [Real.log_mul (by norm_num) hMab_pos.ne']; ring
    | inr v =>
      have htri : ∀ u w : K, v.val (u - w) ≤ max (v.val u) (v.val w) := fun u w => by
        rw [sub_eq_add_neg]; exact (v.val.add_le u (-w)).trans (by simp [map_neg_eq_map])
      have hbound : max (v.val (a - b)) (max (v.val (1 - b)) (v.val (a - 1))) ≤ Mab := by
        change v.val a ≤ Mab at haM; change v.val b ≤ Mab at hbM
        exact max_le ((htri a b).trans (max_le haM hbM))
          (max_le ((htri 1 b).trans (by rw [map_one v.val]; exact max_le h1M hbM))
                  ((htri a 1).trans (by rw [map_one v.val]; exact max_le haM h1M)))
      change Real.log (max (v.val (a - b)) (max (v.val (1 - b)) (v.val (a - 1)))) ≤ Real.log Mab + 0
      rw [add_zero]
      exact Real.log_le_log (lt_of_lt_of_le (v.val.1.pos hab_ne) (le_max_left _ _)) hbound
  have hsum_le : ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
        placeWeight S_fin p *
          (max 0 (max (Real.log (placeAbs S_fin p x₁)) (Real.log (placeAbs S_fin p y₁))) +
           Real.log (placeAbs S_fin p (a - b))) ≤
      ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
        placeWeight S_fin p *
          (max 0 (max (Real.log (placeAbs S_fin p a)) (Real.log (placeAbs S_fin p b))) +
           (match p with | Sum.inl _ => Real.log 2 | Sum.inr _ => 0)) :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hlocal p) (placeWeight_pos S_fin p).le
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum_le
  have hlog2 : ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
      placeWeight S_fin p * (match p with | Sum.inl _ => Real.log 2 | Sum.inr _ => 0) = Real.log 2 := by
    rw [Fintype.sum_sum_type]; simp only [mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul,
      sum_inf_placeWeight, one_mul]
  rw [hlog2] at hsum_le
  have hprod_ge : 0 ≤ ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
      placeWeight S_fin p * Real.log (placeAbs S_fin p (a - b)) :=
    sum_log_placeAbs_ge_zero S_fin hab_ne fun v hv => by
      have htri : v (a - b) ≤ max (v a) (v b) := by
        rw [sub_eq_add_neg]; exact (v.add_le a (-b)).trans (by simp [map_neg_eq_map])
      have hva : v a = 1 := by simp [a, map_div₀, (hu₁ v hv).1, (hu₂ v hv).1]
      have hvb : v b = 1 := by simp [b, map_div₀, (hu₁ v hv).2, (hu₂ v hv).2]
      rw [hva, hvb, max_self] at htri; exact htri
  unfold h2; linarith

end PlacesHelpers

/-! ## Section 7: Final Arithmetic Inequality `≤ 2 ^ (8 * (r + 1))` -/

lemma final_count_le_pow (r : ℕ) (hr : 1 ≤ r) :
    2 * (120 * 251 ^ r + 252 ^ r + 225 ^ r + 121 ^ r + 58 ^ r + 26 * 65 ^ r) ≤
      2 ^ (8 * (r + 1)) := by
  have hrw : ∀ n : ℕ, 2 ^ (8 * (n + 1)) = 256 ^ (n + 1) := fun n => by
    rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul]
  rw [hrw]
  suffices h : ∀ k : ℕ, 1 ≤ k →
      2 * (120 * 251 ^ k + 252 ^ k + 225 ^ k + 121 ^ k + 58 ^ k + 26 * 65 ^ k) ≤ 256 ^ (k + 1) from
    h r hr
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 120 * 251 ^ (k + 1) + 252 ^ (k + 1) + 225 ^ (k + 1) + 121 ^ (k + 1) +
          58 ^ (k + 1) + 26 * 65 ^ (k + 1) ≤
        252 * (120 * 251 ^ k + 252 ^ k + 225 ^ k + 121 ^ k + 58 ^ k + 26 * 65 ^ k) := by
      have h1 : 251 ^ (k + 1) ≤ 252 * 251 ^ k := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : 252 ^ (k + 1) = 252 * 252 ^ k := pow_succ' _ _
      have h3 : 225 ^ (k + 1) ≤ 252 * 225 ^ k := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
      have h4 : 121 ^ (k + 1) ≤ 252 * 121 ^ k := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
      have h5 : 58 ^ (k + 1) ≤ 252 * 58 ^ k := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
      have h6 : 65 ^ (k + 1) ≤ 252 * 65 ^ k := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
      omega
    calc 2 * (120 * 251 ^ (k + 1) + 252 ^ (k + 1) + 225 ^ (k + 1) + 121 ^ (k + 1) +
            58 ^ (k + 1) + 26 * 65 ^ (k + 1))
        ≤ 252 * (2 * (120 * 251 ^ k + 252 ^ k + 225 ^ k + 121 ^ k + 58 ^ k + 26 * 65 ^ k)) := by
          have := Nat.mul_le_mul_left 2 hstep; omega
      _ ≤ 252 * 256 ^ (k + 1) := Nat.mul_le_mul_left 252 ih
      _ ≤ 256 * 256 ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 256 ^ (k + 2) := by rw [← pow_succ']

/-- Helper: log(2) bounds in exact rationals. -/
lemma log_two_gt_06931 : (6931 / 10000 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma log_two_lt_06932 : Real.log 2 < (6932 / 10000 : ℝ) := by
  linarith [Real.log_two_lt_d9]

/-- Elementary shell counting bound in any cone:
    if `T ⊆ (a, b]` (`a > 0`) satisfies `y ≤ (1 + η) * x` for no distinct pair `x ≤ y ∈ T`,
    and `(1 + η)^N * a ≥ b`, then `T.card ≤ N`. -/
lemma card_geom_shell_le {α : Type*} (T : Finset α) (f : α → ℝ) {a b η : ℝ} (N : ℕ)
    (ha : 0 < a) (hη : 0 < η)
    (hmem : ∀ x ∈ T, a < f x ∧ f x < b)
    (hgap : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → f x ≤ f y → (1 + η) * f x < f y)
    (hcov : b ≤ (1 + η) ^ N * a) :
    T.card ≤ N := by
  classical
  have hlog_pos : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  let bucket : α → ℕ := fun x => Nat.floor (Real.log (f x / a) / Real.log (1 + η))
  have hmaps : ∀ x ∈ T, bucket x ∈ Finset.range N := by
    intro x hx
    rw [Finset.mem_range]
    have hfx := hmem x hx
    have h1 : 0 ≤ Real.log (f x / a) / Real.log (1 + η) :=
      div_nonneg (Real.log_nonneg ((one_le_div ha).mpr hfx.1.le)) hlog_pos.le
    have hlt : Real.log (f x / a) / Real.log (1 + η) < N := by
      rw [div_lt_iff₀ hlog_pos]
      have hdiv_lt : f x / a < (1 + η) ^ N := (div_lt_iff₀ ha).mpr (hfx.2.trans_le hcov)
      have := Real.log_lt_log (div_pos (ha.trans hfx.1) ha) hdiv_lt
      rwa [Real.log_pow] at this
    exact (Nat.floor_lt h1).mpr hlt
  have hinj : Set.InjOn bucket (T : Set α) := by
    intro x hx y hy heq
    by_contra hne
    have hsym : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → f u ≤ f v → bucket u < bucket v := by
      intro u hu v hv huv hle
      have hfu := hmem u hu; have hfv := hmem v hv
      have hg := hgap u hu v hv huv hle
      have hstep : Real.log (f u / a) / Real.log (1 + η) + 1 < Real.log (f v / a) / Real.log (1 + η) := by
        have hlt' : (1 + η) * (f u / a) < f v / a := by
          rw [mul_div_assoc']; exact div_lt_div_of_pos_right hg ha
        have hlog' := Real.log_lt_log (mul_pos (by linarith) (div_pos (ha.trans hfu.1) ha)) hlt'
        rw [Real.log_mul (by linarith) (div_pos (ha.trans hfu.1) ha).ne'] at hlog'
        have hdiv := div_lt_div_of_pos_right hlog' hlog_pos
        rw [add_div, div_self hlog_pos.ne'] at hdiv; linarith
      have hu_nn : 0 ≤ Real.log (f u / a) / Real.log (1 + η) :=
        div_nonneg (Real.log_nonneg ((one_le_div ha).mpr hfu.1.le)) hlog_pos.le
      have hv_ge : ((bucket u + 1 : ℕ) : ℝ) ≤ Real.log (f v / a) / Real.log (1 + η) := by
        push_cast; have := Nat.floor_le hu_nn; linarith
      exact Nat.lt_of_succ_le (Nat.le_floor hv_ge)
    rcases le_total (f x) (f y) with hle | hle
    · have := hsym x hx y hy hne hle; omega
    · have := hsym y hy x hx (Ne.symm hne) hle; omega
  calc T.card = (T.image bucket).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range N).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ = N := Finset.card_range N

section Glue

/-- 4-line finite-place bound for `G_v(x₁, x₂)`:
    `log (v(x₁ - x₂)² / √(v x₁ * v y₁ * v x₂ * v y₂)) ≤ (1/2) * (|log (v(x₂/x₁))| + |log (v(y₂/y₁))|)`. -/
lemma fin_place_Gc_le {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K)
    {x₁ y₁ x₂ y₂ : K}
    (hx₁ : x₁ ≠ 0) (hy₁ : y₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₂ : y₂ ≠ 0)
    (h1 : x₁ + y₁ = 1) (h2 : x₂ + y₂ = 1) (hne : x₁ ≠ x₂) :
    Real.log (v (x₁ - x₂) ^ 2 / Real.sqrt (v x₁ * v y₁ * v x₂ * v y₂)) ≤
      (1 / 2 : ℝ) * (|Real.log (v (x₂ / x₁))| + |Real.log (v (y₂ / y₁))|) := by
  set a := x₂ / x₁; set b := y₂ / y₁
  have h1a : x₁ - x₂ = x₁ * (1 - a) := by dsimp [a]; field_simp
  have hb1 : x₁ - x₂ = y₁ * (b - 1) := by dsimp [b]; field_simp; linear_combination h1 - h2
  have hvx1 : 0 < v x₁ := v.1.pos hx₁
  have hvy1 : 0 < v y₁ := v.1.pos hy₁
  have hvx2 : 0 < v x₂ := v.1.pos hx₂
  have hvy2 : 0 < v y₂ := v.1.pos hy₂
  have hva : 0 < v a := v.1.pos (div_ne_zero hx₂ hx₁)
  have hvb : 0 < v b := v.1.pos (div_ne_zero hy₂ hy₁)
  have hsub_p : 0 < v (x₁ - x₂) := v.1.pos (sub_ne_zero.mpr hne)
  have hnum : v (x₁ - x₂) ^ 2 = v x₁ * v y₁ * v (1 - a) * v (b - 1) := by
    rw [sq, show v (x₁ - x₂) * v (x₁ - x₂) = v (x₁ * (1 - a)) * v (y₁ * (b - 1)) by
      rw [← h1a, ← hb1], map_mul, map_mul]; ring
  have hden : Real.sqrt (v x₁ * v y₁ * v x₂ * v y₂) =
      v x₁ * v y₁ * Real.sqrt (v a) * Real.sqrt (v b) := by
    have hx2_eq : v x₂ = v x₁ * v a := by rw [← map_mul, mul_div_cancel₀ _ hx₁]
    have hy2_eq : v y₂ = v y₁ * v b := by rw [← map_mul, mul_div_cancel₀ _ hy₁]
    rw [hx2_eq, hy2_eq, show v x₁ * v y₁ * (v x₁ * v a) * (v y₁ * v b) =
        (v x₁ * v y₁) ^ 2 * (v a * v b) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_mul hva.le]; ring
  have hfac : ∀ {t : ℝ}, 0 < t → ∀ {u : ℝ}, 0 < u → u ≤ max 1 t →
      Real.log (u / Real.sqrt t) ≤ (1 / 2 : ℝ) * |Real.log t| := by
    intro t ht u hu hle
    have h1' : Real.log (u / Real.sqrt t) ≤ Real.log (max 1 t / Real.sqrt t) :=
      Real.log_le_log (div_pos hu (Real.sqrt_pos.mpr ht))
        (div_le_div_of_nonneg_right hle (Real.sqrt_pos.mpr ht).le)
    refine h1'.trans ?_
    rw [Real.log_div (lt_of_lt_of_le one_pos (le_max_left _ _)).ne' (Real.sqrt_pos.mpr ht).ne',
        Real.log_sqrt ht.le]
    rcases le_total 1 t with h | h
    · rw [max_eq_right h, abs_of_nonneg (Real.log_nonneg h)]; linarith
    · rw [max_eq_left h, Real.log_one, abs_of_nonpos (Real.log_nonpos ht.le h)]; linarith
  have h1a_le : v (1 - a) ≤ max 1 (v a) := by
    rw [sub_eq_add_neg]; exact (v.add_le 1 (-a)).trans (by simp [map_neg_eq_map])
  have hb1_le : v (b - 1) ≤ max 1 (v b) := by
    rw [sub_eq_add_neg]; exact (v.add_le b (-1)).trans (by simp [map_neg_eq_map, max_comm])
  have h1a_p : 0 < v (1 - a) := by
    have : 0 < v x₁ * v (1 - a) := by rw [← map_mul, ← h1a]; exact hsub_p
    exact pos_of_mul_pos_right this hvx1.le
  have hb1_p : 0 < v (b - 1) := by
    have : 0 < v y₁ * v (b - 1) := by rw [← map_mul, ← hb1]; exact hsub_p
    exact pos_of_mul_pos_right this hvy1.le
  have heq : v (x₁ - x₂) ^ 2 / Real.sqrt (v x₁ * v y₁ * v x₂ * v y₂) =
      (v (1 - a) / Real.sqrt (v a)) * (v (b - 1) / Real.sqrt (v b)) := by
    rw [hnum, hden]; field_simp
  rw [heq, Real.log_mul (by positivity) (by positivity)]
  linarith [hfac hva h1a_p h1a_le, hfac hvb hb1_p hb1_le]

/-- 2-to-1 circle intersection lemma: if two complex numbers have the same distance to `0` and `1`,
    then they are equal or complex conjugates! -/
lemma eq_or_conj_of_norm_eq {z w : ℂ} (h0 : ‖z‖ = ‖w‖) (h1 : ‖1 - z‖ = ‖1 - w‖) :
    w = z ∨ w = star z := by
  have hnorm_sq : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := fun u => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz0 := hnorm_sq z; have hw0 := hnorm_sq w
  have hz1 : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by simpa using hnorm_sq (1 - z)
  have hw1 : ‖1 - w‖ ^ 2 = (1 - w.re) ^ 2 + w.im ^ 2 := by simpa using hnorm_sq (1 - w)
  have hre : w.re = z.re := by nlinarith [congrArg (· ^ 2) h0, congrArg (· ^ 2) h1]
  have him_sq : w.im ^ 2 = z.im ^ 2 := by nlinarith [congrArg (· ^ 2) h0, hre]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · left; exact Complex.ext hre him
  · right; exact Complex.ext hre him

/-- Quotient seminorm space helper: given a seminorm `N` on `E`, build a `NormedAddCommGroup`
    and `NormedSpace ℝ` on `E ⧸ {x | N x = 0}` with `‖mk x‖ = N x`. -/
def zeroSubmodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : E → ℝ) (h0 : N 0 = 0) (hadd : ∀ x y, N (x + y) ≤ N x + N y)
    (hsmul : ∀ (c : ℝ) x, N (c • x) = |c| * N x) (hnn : ∀ x, 0 ≤ N x) :
    Submodule ℝ E where
  carrier := {x | N x = 0}
  zero_mem' := h0
  add_mem' := fun {x y} hx hy => le_antisymm ((hadd x y).trans (by rw [hx, hy, add_zero])) (hnn _)
  smul_mem' := fun c {x} hx => by
    change N (c • x) = 0; rw [hsmul, show N x = 0 from hx, mul_zero]

end Glue

/-! ## Section 8: Small-Ball Bound, Hypergeometric Gap Theorem, Main Number-Field Theorem -/

section Assembly

private lemma norm_eval₂_int_poly_le_ultrametric {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (p : Polynomial ℤ) (n : ℕ) (hdeg : p.natDegree ≤ n) (A : K) :
    v (p.eval₂ (Int.castRingHom K) A) ≤ (max 1 (max (v A) (v (1 - A)))) ^ n := by
  set M := max 1 (max (v A) (v (1 - A)))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hA : v A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hB : ∀ m : ℤ, v (m : K) ≤ 1 := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one]
      exact (v.add_le _ _).trans (max_le (by exact ih) (by simp))
    | pred k ih =>
      rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
      exact (v.add_le _ _).trans (max_le (by exact ih) (by simp [map_neg_eq_map]))
  rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom K) (lt_of_le_of_lt hdeg (Nat.lt_succ_self n)) A]
  have hsum_le : ∀ (s : Finset ℕ) (f : ℕ → K),
      (∀ k ∈ s, v (f k) ≤ M ^ n) → v (∑ k ∈ s, f k) ≤ M ^ n := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp [pow_nonneg (zero_le_one.trans hM1) n]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (v.add_le _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk)))
  apply hsum_le
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [map_mul, map_pow]
  calc v (Int.castRingHom K (p.coeff k)) * v A ^ k
      ≤ 1 * M ^ n := mul_le_mul (hB (p.coeff k))
          ((pow_le_pow_left₀ (v.1.nonneg A) hA k).trans (pow_le_pow_right₀ hM1 (by omega)))
          (by positivity) (by norm_num)
    _ = M ^ n := one_mul _

/-- Hypergeometric Gap Theorem (Beukers–Schlickewei §3):
    For any `n : ℕ` and any two `S_fin`-unit solutions `(A, B)` and `(x, y)` with `A + B = 1`, `x + y = 1`,
    let `a = x / A^(2n+1)`, `b = y / B^(2n+1)`, and `Δ_n = a * Q_n(A) - b * P_n(A)`.
    If `Δ_n ≠ 0`, then `(n + 1) * h2(A, B) ≤ h2(a, b) + (3 * n + 2) * log 2`. -/
lemma hypergeometric_gap_of_ne {K : Type*} [Field K] [NumberField K]
    (S_fin : Finset (NumberField.FinitePlace K))
    {A B x y : K} (n : ℕ)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hAB : A + B = 1) (hxy : x + y = 1)
    (huA : ∀ v : NumberField.FinitePlace K, v ∉ S_fin → v A = 1 ∧ v B = 1)
    (hux : ∀ v : NumberField.FinitePlace K, v ∉ S_fin → v x = 1 ∧ v y = 1)
    (hΔ_ne : (x / A ^ (2 * n + 1)) * (Qpoly n).eval₂ (Int.castRingHom K) A -
             (y / B ^ (2 * n + 1)) * (Ppoly n).eval₂ (Int.castRingHom K) A ≠ 0) :
    ((n + 1 : ℕ) : ℝ) * h2 S_fin A B ≤
      h2 S_fin (x / A ^ (2 * n + 1)) (y / B ^ (2 * n + 1)) + ((3 * n + 2 : ℕ) : ℝ) * Real.log 2 := by
  set a := x / A ^ (2 * n + 1)
  set b := y / B ^ (2 * n + 1)
  set Pn := (Ppoly n).eval₂ (Int.castRingHom K) A
  set Qn := (Qpoly n).eval₂ (Int.castRingHom K) A
  set Rn := (Rpoly n).eval₂ (Int.castRingHom K) A
  set Δ := a * Qn - b * Pn
  have hB_eq : B = 1 - A := by linear_combination hAB
  have hid : A ^ (2 * n + 1) * Pn + B ^ (2 * n + 1) * Qn = Rn := by
    have := congrArg (Polynomial.eval₂ (Int.castRingHom K) A) (hypergeometric_identity n)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
               Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X] at this
    rwa [← hB_eq] at this
  have hΔB : Δ * B ^ (2 * n + 1) = a * Rn - Pn := by
    have hb_mul : b * B ^ (2 * n + 1) = y := div_mul_cancel₀ y (pow_ne_zero _ hB0)
    have ha_mul : a * A ^ (2 * n + 1) = x := div_mul_cancel₀ x (pow_ne_zero _ hA0)
    calc Δ * B ^ (2 * n + 1) = a * (B ^ (2 * n + 1) * Qn) - (b * B ^ (2 * n + 1)) * Pn := by ring
      _ = a * (Rn - A ^ (2 * n + 1) * Pn) - y * Pn := by rw [hb_mul, show B ^ (2 * n + 1) * Qn = Rn - A ^ (2 * n + 1) * Pn by linear_combination hid]
      _ = a * Rn - (a * A ^ (2 * n + 1) + y) * Pn := by ring
      _ = a * Rn - Pn := by rw [ha_mul, hxy, one_mul]
  have hΔA : Δ * A ^ (2 * n + 1) = Qn - b * Rn := by
    have hb_mul : b * B ^ (2 * n + 1) = y := div_mul_cancel₀ y (pow_ne_zero _ hB0)
    have ha_mul : a * A ^ (2 * n + 1) = x := div_mul_cancel₀ x (pow_ne_zero _ hA0)
    calc Δ * A ^ (2 * n + 1) = (a * A ^ (2 * n + 1)) * Qn - b * (A ^ (2 * n + 1) * Pn) := by ring
      _ = x * Qn - b * (Rn - B ^ (2 * n + 1) * Qn) := by rw [ha_mul, show A ^ (2 * n + 1) * Pn = Rn - B ^ (2 * n + 1) * Qn by linear_combination hid]
      _ = (x + b * B ^ (2 * n + 1)) * Qn - b * Rn := by ring
      _ = Qn - b * Rn := by rw [hb_mul, hxy, one_mul]
  -- Δ⁻¹ is an S_fin-integer? Wait: Δ is an S_fin-integer! So ∑_p w_p log |Δ|_p ≥ 0!
  have hint_Δ : ∀ v : NumberField.FinitePlace K, v ∉ S_fin → v Δ ≤ 1 := by
    intro v hv
    have hA1 := (huA v hv).1; have hB1 := (huA v hv).2
    have hx1 := (hux v hv).1; have hy1 := (hux v hv).2
    have ha1 : v a = 1 := by simp [a, map_div₀, map_pow, hx1, hA1]
    have hb1 : v b = 1 := by simp [b, map_div₀, map_pow, hy1, hB1]
    have hM1 : max 1 (max (v A) (v (1 - A))) = 1 := by rw [← hB_eq, hA1, hB1]; simp
    have hP1 : v Pn ≤ 1 := by simpa [hM1] using norm_eval₂_int_poly_le_ultrametric v (Ppoly n) n (Ppoly_natDegree_le n) A
    have hQ1 : v Qn ≤ 1 := by simpa [hM1] using norm_eval₂_int_poly_le_ultrametric v (Qpoly n) n (Qpoly_natDegree_le n) A
    rw [show Δ = a * Qn + (-(b * Pn)) by dsimp [Δ]; ring]
    refine (v.add_le _ _).trans (max_le ?_ ?_)
    · rw [map_mul, ha1, one_mul]; exact hQ1
    · rw [map_neg_eq_map, map_mul, hb1, one_mul]; exact hP1
  have hprod_ge : 0 ≤ ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
      placeWeight S_fin p * Real.log (placeAbs S_fin p Δ) :=
    sum_log_placeAbs_ge_zero S_fin hΔ_ne hint_Δ
  -- Local upper bound at every place p ∈ S_all (swapping A and B so max(|A|_p, |B|_p) = M_p!):
  have hlocal : ∀ p : NumberField.InfinitePlace K ⊕ S_fin,
      Real.log (placeAbs S_fin p Δ) ≤
        max 0 (max (Real.log (placeAbs S_fin p a)) (Real.log (placeAbs S_fin p b))) -
        ((n + 1 : ℕ) : ℝ) * max 0 (max (Real.log (placeAbs S_fin p A)) (Real.log (placeAbs S_fin p B))) +
        (match p with | Sum.inl _ => ((3 * n + 2 : ℕ) : ℝ) * Real.log 2 | Sum.inr _ => 0) := by
    intro p
    have hlog_max : ∀ {u w : ℝ}, 0 < u → 0 < w → Real.log (max u w) = max (Real.log u) (Real.log w) := by
      intro u w hu hw
      rcases le_total u w with h | h
      · rw [max_eq_right h, max_eq_right (Real.log_le_log hu h)]
      · rw [max_eq_left h, max_eq_left (Real.log_le_log hw h)]
    set MAB := max 1 (max (placeAbs S_fin p A) (placeAbs S_fin p B))
    set Mab := max 1 (max (placeAbs S_fin p a) (placeAbs S_fin p b))
    have hMAB_p : 0 < MAB := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hMab_p : 0 < Mab := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hlogMAB : Real.log MAB = max 0 (max (Real.log (placeAbs S_fin p A)) (Real.log (placeAbs S_fin p B))) := by
      have hpA := placeAbs_pos S_fin p hA0; have hpB := placeAbs_pos S_fin p hB0
      rw [hlog_max one_pos (lt_of_lt_of_le hpA (le_max_left _ _)), Real.log_one, hlog_max hpA hpB]
    have hlogMab : Real.log Mab = max 0 (max (Real.log (placeAbs S_fin p a)) (Real.log (placeAbs S_fin p b))) := by
      have hpa := placeAbs_pos S_fin p (div_ne_zero hx0 (pow_ne_zero (2 * n + 1) hA0))
      have hpb := placeAbs_pos S_fin p (div_ne_zero hy0 (pow_ne_zero (2 * n + 1) hB0))
      rw [hlog_max one_pos (lt_of_lt_of_le hpa (le_max_left _ _)), Real.log_one, hlog_max hpa hpb]
    rw [← hlogMAB, ← hlogMab]
    cases p with
    | inl σ =>
      let φ : K →+* ℂ := σ.embedding
      have hnorm : ∀ z : K, ‖φ z‖ = σ z := fun z => NumberField.InfinitePlace.norm_embedding_eq σ z
      have heval_eq : ∀ q : Polynomial ℤ,
          φ (q.eval₂ (Int.castRingHom K) A) = q.eval₂ (Int.castRingHom ℂ) (φ A) := fun q => by
        rw [Polynomial.hom_eval₂]; congr 1; ext m; simp
      have hM_eq : max 1 (max ‖φ A‖ ‖1 - φ A‖) = MAB := by
        simp only [MAB, placeAbs, ← hnorm, hB_eq, map_sub, map_one]
      have hP_le : σ Pn ≤ (Nat.choose (3 * n + 1) n : ℝ) * MAB ^ n := by
        rw [← hnorm, heval_eq, ← hM_eq]; exact norm_eval_Ppoly_le n (φ A)
      have hQ_le : σ Qn ≤ (Nat.choose (3 * n + 1) n : ℝ) * MAB ^ n := by
        rw [← hnorm, heval_eq, ← hM_eq]; exact norm_eval_Qpoly_le n (φ A)
      have hR_le : σ Rn ≤ (Nat.choose (3 * n + 1) n : ℝ) * MAB ^ n := by
        rw [← hnorm, heval_eq, ← hM_eq]; exact norm_eval_Rpoly_le n (φ A)
      have hC_le : 2 * (Nat.choose (3 * n + 1) n : ℝ) ≤ (2 : ℝ) ^ (3 * n + 2) := by
        have := choose_3n1_le_pow_eight n
        have h1 : (Nat.choose (3 * n + 1) n : ℝ) ≤ 2 * (8 : ℝ) ^ n := by exact_mod_cast this
        calc 2 * (Nat.choose (3 * n + 1) n : ℝ) ≤ 4 * (8 : ℝ) ^ n := by linarith
          _ = (2 : ℝ) ^ (3 * n + 2) := by rw [pow_add, pow_mul]; norm_num; ring
      have htri : ∀ u w : K, σ (u - w) ≤ σ u + σ w := fun u w => by
        rw [sub_eq_add_neg]; exact (σ.1.add_le u (-w)).trans (by rw [map_neg_eq_map]; rfl)
      have hbound : σ Δ ≤ (2 : ℝ) ^ (3 * n + 2) * Mab * MAB ^ n / MAB ^ (2 * n + 1) := by
        by_cases hM1 : MAB = 1
        · rw [hM1, one_pow, one_pow, mul_one, div_one]
          have h1 : σ Δ ≤ σ a * σ Qn + σ b * σ Pn := by
            have := htri (a * Qn) (b * Pn); simpa [map_mul] using this
          have haM : σ a ≤ Mab := (le_max_left _ _).trans (le_max_right _ _)
          have hbM : σ b ≤ Mab := (le_max_right _ _).trans (le_max_right _ _)
          rw [hM1, one_pow, mul_one] at hP_le hQ_le
          have hsum : σ a * σ Qn + σ b * σ Pn ≤ 2 * (Nat.choose (3 * n + 1) n : ℝ) * Mab := by
            have hA' := mul_le_mul haM hQ_le (σ.1.nonneg _) hMab_p.le
            have hB' := mul_le_mul hbM hP_le (σ.1.nonneg _) hMab_p.le
            linarith
          exact h1.trans (hsum.trans (mul_le_mul_of_nonneg_right hC_le hMab_p.le))
        · have hmax_eq : MAB = max (σ A) (σ B) := by
            dsimp [MAB, placeAbs] at hM1 ⊢
            rcases le_total 1 (max (σ A) (σ B)) with h | h
            · exact max_eq_right h
            · exfalso; exact hM1 (max_eq_left h)
          rcases le_total (σ B) (σ A) with hBA | hAB'
          · have hA_M : σ A = MAB := by rw [hmax_eq, max_eq_left hBA]
            have hnum : σ Δ * MAB ^ (2 * n + 1) ≤ (2 : ℝ) ^ (3 * n + 2) * Mab * MAB ^ n := by
              conv_lhs => rw [← hA_M]
              rw [← map_pow, ← map_mul, hΔA]
              have h1 := htri Qn (b * Rn); rw [map_mul] at h1
              have hbM : σ b ≤ Mab := (le_max_right _ _).trans (le_max_right _ _)
              have h1M : 1 ≤ Mab := le_max_left _ _
              have hsum : σ Qn + σ b * σ Rn ≤ 2 * (Nat.choose (3 * n + 1) n : ℝ) * Mab * MAB ^ n := by
                have hA' := mul_le_mul h1M hQ_le (σ.1.nonneg _) hMab_p.le
                have hB' := mul_le_mul hbM hR_le (σ.1.nonneg _) hMab_p.le
                linarith
              exact h1.trans (hsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hMab_p.le) (pow_nonneg hMAB_p.le n)))
            exact (le_div_iff₀ (by positivity)).mpr hnum
          · have hB_M : σ B = MAB := by rw [hmax_eq, max_eq_right hAB']
            have hnum : σ Δ * MAB ^ (2 * n + 1) ≤ (2 : ℝ) ^ (3 * n + 2) * Mab * MAB ^ n := by
              conv_lhs => rw [← hB_M]
              rw [← map_pow, ← map_mul, hΔB]
              have h1 := htri (a * Rn) Pn; rw [map_mul] at h1
              have haM : σ a ≤ Mab := (le_max_left _ _).trans (le_max_right _ _)
              have h1M : 1 ≤ Mab := le_max_left _ _
              have hsum : σ a * σ Rn + σ Pn ≤ 2 * (Nat.choose (3 * n + 1) n : ℝ) * Mab * MAB ^ n := by
                have hA' := mul_le_mul haM hR_le (σ.1.nonneg _) hMab_p.le
                have hB' := mul_le_mul h1M hP_le (σ.1.nonneg _) hMab_p.le
                linarith
              exact h1.trans (hsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hMab_p.le) (pow_nonneg hMAB_p.le n)))
            exact (le_div_iff₀ (by positivity)).mpr hnum
      have hlog := Real.log_le_log (σ.pos_iff.mpr hΔ_ne) hbound
      rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) hMab_p.ne',
          Real.log_pow, Real.log_pow, Real.log_pow] at hlog
      change Real.log (σ Δ) ≤ _
      push_cast at hlog ⊢; linarith
    | inr v =>
      have hM_eq : max 1 (max (v.val A) (v.val (1 - A))) = MAB := by
        simp only [MAB, placeAbs, hB_eq]
      have hP_le : v.val Pn ≤ MAB ^ n := by
        rw [← hM_eq]; exact norm_eval₂_int_poly_le_ultrametric v.val (Ppoly n) n (Ppoly_natDegree_le n) A
      have hQ_le : v.val Qn ≤ MAB ^ n := by
        rw [← hM_eq]; exact norm_eval₂_int_poly_le_ultrametric v.val (Qpoly n) n (Qpoly_natDegree_le n) A
      have hR_le : v.val Rn ≤ MAB ^ n := by
        rw [← hM_eq]; exact norm_eval₂_int_poly_le_ultrametric v.val (Rpoly n) n (Rpoly_natDegree_le n) A
      have htri : ∀ u w : K, v.val (u - w) ≤ max (v.val u) (v.val w) := fun u w => by
        rw [sub_eq_add_neg]; exact (v.val.add_le u (-w)).trans (by simp [map_neg_eq_map])
      have hbound : v.val Δ ≤ Mab * MAB ^ n / MAB ^ (2 * n + 1) := by
        by_cases hM1 : MAB = 1
        · rw [hM1, one_pow, one_pow, mul_one, div_one]
          have h1 := htri (a * Qn) (b * Pn); rw [map_mul, map_mul] at h1
          have haM : v.val a ≤ Mab := (le_max_left _ _).trans (le_max_right _ _)
          have hbM : v.val b ≤ Mab := (le_max_right _ _).trans (le_max_right _ _)
          rw [hM1, one_pow] at hP_le hQ_le
          exact h1.trans (max_le ((mul_le_mul haM hQ_le (v.val.1.nonneg _) hMab_p.le).trans_eq (mul_one _))
                                 ((mul_le_mul hbM hP_le (v.val.1.nonneg _) hMab_p.le).trans_eq (mul_one _)))
        · have hmax_eq : MAB = max (v.val A) (v.val B) := by
            dsimp [MAB, placeAbs] at hM1 ⊢
            rcases le_total 1 (max (v.val A) (v.val B)) with h | h
            · exact max_eq_right h
            · exfalso; exact hM1 (max_eq_left h)
          rcases le_total (v.val B) (v.val A) with hBA | hAB'
          · have hA_M : v.val A = MAB := by rw [hmax_eq, max_eq_left hBA]
            have hnum : v.val Δ * MAB ^ (2 * n + 1) ≤ Mab * MAB ^ n := by
              conv_lhs => rw [← hA_M]
              rw [← map_pow, ← map_mul, hΔA]
              have h1 := htri Qn (b * Rn); rw [map_mul] at h1
              have hbM : v.val b ≤ Mab := (le_max_right _ _).trans (le_max_right _ _)
              have h1M : 1 ≤ Mab := le_max_left _ _
              have h1' : v.val Qn ≤ Mab * MAB ^ n := by
                have := mul_le_mul h1M hQ_le (v.val.1.nonneg _) hMab_p.le; rwa [one_mul] at this
              have h2' : v.val b * v.val Rn ≤ Mab * MAB ^ n :=
                mul_le_mul hbM hR_le (v.val.1.nonneg _) hMab_p.le
              exact h1.trans (max_le h1' h2')
            exact (le_div_iff₀ (by positivity)).mpr hnum
          · have hB_M : v.val B = MAB := by rw [hmax_eq, max_eq_right hAB']
            have hnum : v.val Δ * MAB ^ (2 * n + 1) ≤ Mab * MAB ^ n := by
              conv_lhs => rw [← hB_M]
              rw [← map_pow, ← map_mul, hΔB]
              have h1 := htri (a * Rn) Pn; rw [map_mul] at h1
              have haM : v.val a ≤ Mab := (le_max_left _ _).trans (le_max_right _ _)
              have h1M : 1 ≤ Mab := le_max_left _ _
              have h1' : v.val a * v.val Rn ≤ Mab * MAB ^ n :=
                mul_le_mul haM hR_le (v.val.1.nonneg _) hMab_p.le
              have h2' : v.val Pn ≤ Mab * MAB ^ n := by
                have := mul_le_mul h1M hP_le (v.val.1.nonneg _) hMab_p.le; rwa [one_mul] at this
              exact h1.trans (max_le h1' h2')
            exact (le_div_iff₀ (by positivity)).mpr hnum
      have hlog := Real.log_le_log (v.val.1.pos hΔ_ne) hbound
      rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hMab_p.ne' (by positivity), Real.log_pow, Real.log_pow] at hlog
      change Real.log (v.val Δ) ≤ Real.log Mab - ((n + 1 : ℕ) : ℝ) * Real.log MAB + 0
      refine hlog.trans_eq ?_
      push_cast; ring
  have hsum_le : ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
        placeWeight S_fin p * Real.log (placeAbs S_fin p Δ) ≤
      ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
        placeWeight S_fin p *
          (max 0 (max (Real.log (placeAbs S_fin p a)) (Real.log (placeAbs S_fin p b))) -
           ((n + 1 : ℕ) : ℝ) * max 0 (max (Real.log (placeAbs S_fin p A)) (Real.log (placeAbs S_fin p B))) +
           (match p with | Sum.inl _ => ((3 * n + 2 : ℕ) : ℝ) * Real.log 2 | Sum.inr _ => 0)) :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hlocal p) (placeWeight_pos S_fin p).le
  have hlog2_sum : ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
      placeWeight S_fin p * (match p with | Sum.inl _ => ((3 * n + 2 : ℕ) : ℝ) * Real.log 2 | Sum.inr _ => 0) =
      ((3 * n + 2 : ℕ) : ℝ) * Real.log 2 := by
    rw [Fintype.sum_sum_type]; simp only [mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_mul,
      sum_inf_placeWeight, one_mul]
  have hsplit_rhs : ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
      placeWeight S_fin p *
        (max 0 (max (Real.log (placeAbs S_fin p a)) (Real.log (placeAbs S_fin p b))) -
         ((n + 1 : ℕ) : ℝ) * max 0 (max (Real.log (placeAbs S_fin p A)) (Real.log (placeAbs S_fin p B))) +
         (match p with | Sum.inl _ => ((3 * n + 2 : ℕ) : ℝ) * Real.log 2 | Sum.inr _ => 0)) =
      h2 S_fin a b - ((n + 1 : ℕ) : ℝ) * h2 S_fin A B + ((3 * n + 2 : ℕ) : ℝ) * Real.log 2 := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hlog2_sum]
    have hmid : ∑ p, placeWeight S_fin p * (((n + 1 : ℕ) : ℝ) * max 0 (max (Real.log (placeAbs S_fin p A)) (Real.log (placeAbs S_fin p B)))) =
        ((n + 1 : ℕ) : ℝ) * h2 S_fin A B := by
      unfold h2; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
    have hfirst : ∑ p, placeWeight S_fin p * max 0 (max (Real.log (placeAbs S_fin p a)) (Real.log (placeAbs S_fin p b))) =
        h2 S_fin a b := rfl
    rw [hfirst, hmid]
  rw [hsplit_rhs] at hsum_le
  linarith

/-- If `u.1^2 - u.1 + 1 = 0` and `u.1 + u.2 = 1` (both nonzero `S_fin`-units), then `h2 S_fin u.1 u.2 = 0`. -/
lemma h2_eq_zero_of_cyc {K : Type*} [Field K] [NumberField K]
    (S_fin : Finset (NumberField.FinitePlace K)) {A B : K}
    (hAB : A + B = 1) (hcyc : A ^ 2 - A + 1 = 0) :
    h2 S_fin A B = 0 := by
  have hB : B = 1 - A := by linear_combination hAB
  have hA3 : A ^ 3 = -1 := by linear_combination (A + 1) * hcyc
  have hA6 : A ^ 6 = 1 := by calc A ^ 6 = (A ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hA3]
    _ = 1 := by norm_num
  have hAB_mul : A * B = 1 := by rw [hB]; linear_combination -hcyc
  have hB6 : B ^ 6 = 1 := by
    have : (A * B) ^ 6 = 1 := by rw [hAB_mul, one_pow]
    rw [mul_pow, hA6, one_mul] at this; exact this
  unfold h2
  apply Finset.sum_eq_zero; intro p _
  have hpA6 : placeAbs S_fin p A ^ 6 = 1 := by rw [← placeAbs_pow, hA6, placeAbs_one]
  have hpB6 : placeAbs S_fin p B ^ 6 = 1 := by rw [← placeAbs_pow, hB6, placeAbs_one]
  have hpos1 : ∀ {t : ℝ}, 0 ≤ t → t ^ 6 = 1 → t = 1 := fun {t} ht h6 => by
    rcases lt_trichotomy t 1 with hlt | heq | hgt
    · exfalso; linarith [pow_lt_one₀ ht hlt (by norm_num : 6 ≠ 0)]
    · exact heq
    · exfalso; linarith [one_lt_pow₀ hgt (by norm_num : 6 ≠ 0)]
  have hA1 : placeAbs S_fin p A = 1 := hpos1 (by cases p with | inl σ => exact σ.1.nonneg _ | inr v => exact v.val.1.nonneg _) hpA6
  have hB1 : placeAbs S_fin p B = 1 := hpos1 (by cases p with | inl σ => exact σ.1.nonneg _ | inr v => exact v.val.1.nonneg _) hpB6
  simp [hA1, hB1]

/-- Small-ball contradiction lemma: if `A : Finset (K × K)` consists of `≥ 120` distinct
    `S_fin`-unit solutions to `x + y = 1` with `∑_p w_p (|log |x_u|_p - c_p.1| + |log |y_u|_p - c_p.2|) < 0.0230`
    and `h2(u) ≤ log 2 + 0.0230`, we derive a contradiction! -/
lemma small_ball_false {K : Type*} [Field K] [NumberField K]
    (S_fin : Finset (NumberField.FinitePlace K))
    (A : Finset (K × K))
    (c : (NumberField.InfinitePlace K ⊕ S_fin) → ℝ × ℝ)
    (hM : 120 ≤ A.card)
    (hsol : ∀ u ∈ A, u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ u.1 + u.2 = 1 ∧
      ∀ v : NumberField.FinitePlace K, v ∉ S_fin → v u.1 = 1 ∧ v u.2 = 1)
    (hball : ∀ u ∈ A, ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
      placeWeight S_fin p * (|Real.log (placeAbs S_fin p u.1) - (c p).1| +
                             |Real.log (placeAbs S_fin p u.2) - (c p).2|) < 230 / 10000)
    (hht : ∀ u ∈ A, h2 S_fin u.1 u.2 ≤ Real.log 2 + 230 / 10000) :
    False := by
  classical
  let g_p : (NumberField.InfinitePlace K ⊕ S_fin) → (K × K) → (K × K) → ℝ := fun p u w =>
    Real.log (placeAbs S_fin p (u.1 - w.1) ^ 2 /
      Real.sqrt (placeAbs S_fin p u.1 * placeAbs S_fin p u.2 *
                 placeAbs S_fin p w.1 * placeAbs S_fin p w.2))
  let m_p : (NumberField.InfinitePlace K ⊕ S_fin) → (K × K) → ℝ := fun p u =>
    max 0 (max (Real.log (placeAbs S_fin p u.1)) (Real.log (placeAbs S_fin p u.2)))
  let e_p : (NumberField.InfinitePlace K ⊕ S_fin) → (K × K) → ℝ := fun p u =>
    |Real.log (placeAbs S_fin p u.1) - (c p).1| + |Real.log (placeAbs S_fin p u.2) - (c p).2|
  have hne_fst : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → u.1 ≠ w.1 := fun u hu w hw hne h1 =>
    hne (Prod.ext h1 (by linear_combination (hsol u hu).2.2.1 - (hsol w hw).2.2.1 - h1))
  -- 1. Product formula lower bound: for every distinct u, w ∈ A, ∑_p w_p g_p u w ≥ 0!
  have hpf_pair : ∀ pq ∈ A.offDiag,
      0 ≤ ∑ p : NumberField.InfinitePlace K ⊕ S_fin, placeWeight S_fin p * g_p p pq.1 pq.2 := by
    intro ⟨u, w⟩ hmem
    have hu := (Finset.mem_offDiag.mp hmem).1
    have hw := (Finset.mem_offDiag.mp hmem).2.1
    have hne := (Finset.mem_offDiag.mp hmem).2.2
    have h1 := hne_fst u hu w hw hne
    have hsu := hsol u hu; have hsw := hsol w hw
    have hpf_sub : 0 ≤ ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
        placeWeight S_fin p * Real.log (placeAbs S_fin p (u.1 - w.1)) :=
      sum_log_placeAbs_ge_zero S_fin (sub_ne_zero.mpr h1) fun v hv => by
        rw [sub_eq_add_neg]; exact (v.add_le _ _).trans (by simp [map_neg_eq_map, (hsu.2.2.2 v hv).1, (hsw.2.2.2 v hv).1])
    have hpf_u1 := sum_log_placeAbs_eq_zero S_fin hsu.1 (fun v hv => (hsu.2.2.2 v hv).1)
    have hpf_u2 := sum_log_placeAbs_eq_zero S_fin hsu.2.1 (fun v hv => (hsu.2.2.2 v hv).2)
    have hpf_w1 := sum_log_placeAbs_eq_zero S_fin hsw.1 (fun v hv => (hsw.2.2.2 v hv).1)
    have hpf_w2 := sum_log_placeAbs_eq_zero S_fin hsw.2.1 (fun v hv => (hsw.2.2.2 v hv).2)
    have heq : ∑ p : NumberField.InfinitePlace K ⊕ S_fin, placeWeight S_fin p * g_p p u w =
        2 * (∑ p, placeWeight S_fin p * Real.log (placeAbs S_fin p (u.1 - w.1))) -
        (1 / 2 : ℝ) * (∑ p, placeWeight S_fin p * Real.log (placeAbs S_fin p u.1) +
                       ∑ p, placeWeight S_fin p * Real.log (placeAbs S_fin p u.2) +
                       ∑ p, placeWeight S_fin p * Real.log (placeAbs S_fin p w.1) +
                       ∑ p, placeWeight S_fin p * Real.log (placeAbs S_fin p w.2)) := by
      have hterm : ∀ p : NumberField.InfinitePlace K ⊕ S_fin,
          g_p p u w = 2 * Real.log (placeAbs S_fin p (u.1 - w.1)) -
            (1 / 2 : ℝ) * (Real.log (placeAbs S_fin p u.1) + Real.log (placeAbs S_fin p u.2) +
                           Real.log (placeAbs S_fin p w.1) + Real.log (placeAbs S_fin p w.2)) := by
        intro p
        have hp_s := placeAbs_pos S_fin p (sub_ne_zero.mpr h1)
        have hpu1 := placeAbs_pos S_fin p hsu.1; have hpu2 := placeAbs_pos S_fin p hsu.2.1
        have hpw1 := placeAbs_pos S_fin p hsw.1; have hpw2 := placeAbs_pos S_fin p hsw.2.1
        dsimp [g_p]
        rw [Real.log_div (pow_pos hp_s 2).ne' (by positivity), Real.log_pow,
            Real.log_sqrt (by positivity),
            Real.log_mul (by positivity) hpw2.ne',
            Real.log_mul (by positivity) hpw1.ne',
            Real.log_mul hpu1.ne' hpu2.ne']
        push_cast; ring
      simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
      rw [show ∑ p, placeWeight S_fin p * (2 * Real.log (placeAbs S_fin p (u.1 - w.1))) =
            2 * ∑ p, placeWeight S_fin p * Real.log (placeAbs S_fin p (u.1 - w.1)) by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring]
      rw [show ∑ p, placeWeight S_fin p * ((1 / 2 : ℝ) * Real.log (placeAbs S_fin p u.1)) =
            (1 / 2 : ℝ) * ∑ p, placeWeight S_fin p * Real.log (placeAbs S_fin p u.1) by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring]
      rw [show ∑ p, placeWeight S_fin p * ((1 / 2 : ℝ) * Real.log (placeAbs S_fin p u.2)) =
            (1 / 2 : ℝ) * ∑ p, placeWeight S_fin p * Real.log (placeAbs S_fin p u.2) by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring]
      rw [show ∑ p, placeWeight S_fin p * ((1 / 2 : ℝ) * Real.log (placeAbs S_fin p w.1)) =
            (1 / 2 : ℝ) * ∑ p, placeWeight S_fin p * Real.log (placeAbs S_fin p w.1) by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring]
      rw [show ∑ p, placeWeight S_fin p * ((1 / 2 : ℝ) * Real.log (placeAbs S_fin p w.2)) =
            (1 / 2 : ℝ) * ∑ p, placeWeight S_fin p * Real.log (placeAbs S_fin p w.2) by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring]
    rw [heq, hpf_u1, hpf_u2, hpf_w1, hpf_w2]; linarith
  have hLHS_ge : 0 ≤ ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
      placeWeight S_fin p * ∑ pq ∈ A.offDiag, g_p p pq.1 pq.2 := by
    have hsw : ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
        placeWeight S_fin p * ∑ pq ∈ A.offDiag, g_p p pq.1 pq.2 =
        ∑ pq ∈ A.offDiag, ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
          placeWeight S_fin p * g_p p pq.1 pq.2 := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hsw]; exact Finset.sum_nonneg hpf_pair
  -- 2. Upper bound at each archimedean place σ using `avg_four_tuple_bound`!
  have harch_bound : ∀ σ : NumberField.InfinitePlace K,
      ∑ pq ∈ A.offDiag, g_p (Sum.inl σ) pq.1 pq.2 ≤
        (A.card : ℝ) * ((A.card : ℝ) - 1) * (-151 / 100 : ℝ) +
        ((A.card : ℝ) - 1) * (∑ u ∈ A, m_p (Sum.inl σ) u) +
        32 * ((A.card : ℝ) - 1) * (∑ u ∈ A, e_p (Sum.inl σ) u) := by
    intro σ
    let φ : K →+* ℂ := σ.embedding
    have hnorm : ∀ z : K, ‖φ z‖ = σ z := fun z => NumberField.InfinitePlace.norm_embedding_eq σ z
    have h1φ : ∀ u ∈ A, 1 - φ u.1 = φ u.2 := fun u hu => by
      rw [← map_one φ, ← map_sub]; exact congrArg φ (by linear_combination -(hsol u hu).2.2.1)
    have hg_eq : ∀ u ∈ A, ∀ w ∈ A, g_p (Sum.inl σ) u w = Real.log (Gc (φ u.1) (φ w.1)) := by
      intro u hu w hw
      dsimp [g_p, Gc, placeAbs]
      rw [h1φ u hu, h1φ w hw, ← map_sub, hnorm, hnorm, hnorm, hnorm, hnorm]
    have hη_tri : ∀ u ∈ A, ∀ w ∈ A,
        |Real.log ‖φ w.1 / φ u.1‖| + |Real.log ‖(1 - φ w.1) / (1 - φ u.1)‖| ≤
        e_p (Sum.inl σ) u + e_p (Sum.inl σ) w := by
      intro u hu w hw
      rw [h1φ u hu, h1φ w hw, norm_div, norm_div, hnorm, hnorm, hnorm, hnorm,
          Real.log_div (σ.pos_iff.mpr (hsol w hw).1).ne' (σ.pos_iff.mpr (hsol u hu).1).ne',
          Real.log_div (σ.pos_iff.mpr (hsol w hw).2.1).ne' (σ.pos_iff.mpr (hsol u hu).2.1).ne']
      dsimp [e_p, placeAbs]
      have htri : ∀ x y t : ℝ, |x - y| ≤ |y - t| + |x - t| := fun x y t => by
        calc |x - y| = |(x - t) - (y - t)| := by ring_nf
          _ ≤ |x - t| + |y - t| := abs_sub _ _
          _ = |y - t| + |x - t| := add_comm _ _
      linarith [htri (Real.log (σ w.1)) (Real.log (σ u.1)) (c (Sum.inl σ)).1,
                htri (Real.log (σ w.2)) (Real.log (σ u.2)) (c (Sum.inl σ)).2]
    have hM_eq : ∀ u ∈ A, Real.log (max 1 (max ‖φ u.1‖ ‖1 - φ u.1‖)) ≤ m_p (Sum.inl σ) u := by
      intro u hu
      have hlog_max : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.log (max a b) = max (Real.log a) (Real.log b) := by
        intro a b ha hb
        rcases le_total a b with h | h
        · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
        · rw [max_eq_left h, max_eq_left (Real.log_le_log hb h)]
      rw [h1φ u hu, hnorm, hnorm]
      have hp1 := σ.pos_iff.mpr (hsol u hu).1; have hp2 := σ.pos_iff.mpr (hsol u hu).2.1
      rw [hlog_max one_pos (lt_of_lt_of_le hp1 (le_max_left _ _)), Real.log_one, hlog_max hp1 hp2]
      exact le_rfl
    have hne_φ : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → φ u.1 ≠ φ w.1 := fun u hu w hw hne h =>
      hne_fst u hu w hw hne (φ.injective h)
    have hnz_φ : ∀ u ∈ A, φ u.1 ≠ 0 ∧ 1 - φ u.1 ≠ 0 := fun u hu =>
      ⟨map_ne_zero_iff φ φ.injective |>.mpr (hsol u hu).1,
       by rw [h1φ u hu]; exact map_ne_zero_iff φ φ.injective |>.mpr (hsol u hu).2.1⟩
    refine avg_four_tuple_bound A (g_p (Sum.inl σ)) (m_p (Sum.inl σ)) (e_p (Sum.inl σ))
      (fun u => 0 ≤ (φ u.1).im) hM ?_ ?_ ?_ ?_ ?_ ?_
    · intro u w; dsimp [g_p]
      have hsub_eq : placeAbs S_fin (Sum.inl σ) (u.1 - w.1) = placeAbs S_fin (Sum.inl σ) (w.1 - u.1) := by
        dsimp [placeAbs]
        rw [show u.1 - w.1 = -(w.1 - u.1) by ring]
        exact map_neg_eq_map σ.1 (w.1 - u.1)
      rw [hsub_eq]; congr 2; ring
    · intro u _; exact le_max_left _ _
    · intro u _; dsimp [e_p]; positivity
    · intro i hi j hj k hk l hl hpi hpj hpk hpl hij hkl
      push Not at hpk hpl
      rw [hg_eq i hi j hj, hg_eq k hk l hl, hg_eq i hi l hl, hg_eq j hj k hk]
      have hQ := four_tuple_log_le (hnz_φ i hi).1 (hnz_φ i hi).2 (hnz_φ j hj).1 (hnz_φ j hj).2
        (hnz_φ k hk).1 (hnz_φ k hk).2 (hnz_φ l hl).1 (hnz_φ l hl).2
        hpi hpj hpk hpl (hne_φ i hi j hj hij) (hne_φ k hk l hl hkl)
        (by dsimp [e_p]; positivity) (by dsimp [e_p]; positivity)
        (by dsimp [e_p]; positivity) (by dsimp [e_p]; positivity)
        (hη_tri i hi j hj) (hη_tri k hk l hl) (hη_tri i hi l hl) (hη_tri j hj k hk)
        (hM_eq i hi) (hM_eq j hj) (hM_eq k hk) (hM_eq l hl)
      linarith
    · intro i hi j hj hiff hij
      rw [hg_eq i hi j hj]
      have him : 0 ≤ (φ i.1).im * (φ j.1).im := by
        by_cases hpi : 0 ≤ (φ i.1).im
        · exact mul_nonneg hpi (hiff.mp hpi)
        · push Not at hpi
          have hpj : (φ j.1).im < 0 := by by_contra h; push Not at h; exact hpi.not_ge (hiff.mpr h)
          exact mul_nonneg_of_nonpos_of_nonpos hpi.le hpj.le
      exact W1_log_le (hnz_φ i hi).1 (hnz_φ i hi).2 (hnz_φ j hj).1 (hnz_φ j hj).2
        him (hne_φ i hi j hj hij)
        (by dsimp [e_p]; positivity) (by dsimp [e_p]; positivity)
        (hη_tri i hi j hj) (hM_eq i hi) (hM_eq j hj)
    · intro i hi k hk _ _
      by_cases hik : i = k
      · subst hik; dsimp [g_p, e_p]; simp only [sub_self, placeAbs, map_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.log_zero]
        linarith [abs_nonneg (Real.log (σ i.1) - (c (Sum.inl σ)).1), abs_nonneg (Real.log (σ i.2) - (c (Sum.inl σ)).2)]
      · rw [hg_eq i hi k hk]
        have hB := B1_log_le (hnz_φ i hi).1 (hnz_φ i hi).2 (hnz_φ k hk).1 (hnz_φ k hk).2
          (hne_φ i hi k hk hik) (hη_tri i hi k hk)
        have hl4 : Real.log 4 ≤ 139 / 100 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          linarith [log_two_lt_06932]
        linarith
  -- 3. Upper bound at each finite place v ∈ S_fin!
  have hfin_bound : ∀ v : S_fin,
      ∑ pq ∈ A.offDiag, g_p (Sum.inr v) pq.1 pq.2 ≤
        ((A.card : ℝ) - 1) * (∑ u ∈ A, e_p (Sum.inr v) u) := by
    intro v
    calc ∑ pq ∈ A.offDiag, g_p (Sum.inr v) pq.1 pq.2
        ≤ ∑ pq ∈ A.offDiag, (e_p (Sum.inr v) pq.1 + e_p (Sum.inr v) pq.2) / 2 := by
          apply Finset.sum_le_sum; intro ⟨u, w⟩ hmem
          have hu := (Finset.mem_offDiag.mp hmem).1
          have hw := (Finset.mem_offDiag.mp hmem).2.1
          have hne := (Finset.mem_offDiag.mp hmem).2.2
          have hfg := fin_place_Gc_le v.val (hsol u hu).1 (hsol u hu).2.1 (hsol w hw).1 (hsol w hw).2.1
            (hsol u hu).2.2.1 (hsol w hw).2.2.1 (hne_fst u hu w hw hne)
          have htri : ∀ x y t : ℝ, |x - y| ≤ |y - t| + |x - t| := fun x y t => by
            calc |x - y| = |(x - t) - (y - t)| := by ring_nf
              _ ≤ |x - t| + |y - t| := abs_sub _ _
              _ = |y - t| + |x - t| := add_comm _ _
          have h1 : |Real.log (v.val (w.1 / u.1))| + |Real.log (v.val (w.2 / u.2))| ≤
              e_p (Sum.inr v) u + e_p (Sum.inr v) w := by
            have hld1 : Real.log (v.val (w.1 / u.1)) = Real.log (v.val w.1) - Real.log (v.val u.1) := by
              rw [show v.val (w.1 / u.1) = v.val w.1 / v.val u.1 from map_div₀ v.val.1 w.1 u.1]
              exact Real.log_div (v.val.1.pos (hsol w hw).1).ne' (v.val.1.pos (hsol u hu).1).ne'
            have hld2 : Real.log (v.val (w.2 / u.2)) = Real.log (v.val w.2) - Real.log (v.val u.2) := by
              rw [show v.val (w.2 / u.2) = v.val w.2 / v.val u.2 from map_div₀ v.val.1 w.2 u.2]
              exact Real.log_div (v.val.1.pos (hsol w hw).2.1).ne' (v.val.1.pos (hsol u hu).2.1).ne'
            rw [hld1, hld2]; dsimp [e_p, placeAbs]
            linarith [htri (Real.log (v.val w.1)) (Real.log (v.val u.1)) (c (Sum.inr v)).1,
                      htri (Real.log (v.val w.2)) (Real.log (v.val u.2)) (c (Sum.inr v)).2]
          dsimp [g_p, placeAbs]; linarith
      _ = ((A.card : ℝ) - 1) * (∑ u ∈ A, e_p (Sum.inr v) u) := sum_offDiag_avg A _
  -- 4. Combine archimedean + finite places!
  have hcomb : ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
        placeWeight S_fin p * ∑ pq ∈ A.offDiag, g_p p pq.1 pq.2 ≤
      (A.card : ℝ) * ((A.card : ℝ) - 1) * (-151 / 100 : ℝ) +
      ((A.card : ℝ) - 1) * (∑ u ∈ A, h2 S_fin u.1 u.2) +
      32 * ((A.card : ℝ) - 1) * (∑ u ∈ A, ∑ p, placeWeight S_fin p * e_p p u) := by
    rw [Fintype.sum_sum_type]
    have hA1 : ∑ σ : NumberField.InfinitePlace K,
          placeWeight S_fin (Sum.inl σ) * ∑ pq ∈ A.offDiag, g_p (Sum.inl σ) pq.1 pq.2 ≤
        (A.card : ℝ) * ((A.card : ℝ) - 1) * (-151 / 100 : ℝ) +
        ((A.card : ℝ) - 1) * (∑ σ, placeWeight S_fin (Sum.inl σ) * ∑ u ∈ A, m_p (Sum.inl σ) u) +
        32 * ((A.card : ℝ) - 1) * (∑ σ, placeWeight S_fin (Sum.inl σ) * ∑ u ∈ A, e_p (Sum.inl σ) u) := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (NumberField.InfinitePlace K))) fun σ _ =>
        mul_le_mul_of_nonneg_left (harch_bound σ) (placeWeight_pos S_fin (Sum.inl σ)).le
      simp only [mul_add, Finset.sum_add_distrib] at h
      rw [← Finset.sum_mul, sum_inf_placeWeight, one_mul] at h
      have h1 : ∑ σ : NumberField.InfinitePlace K, placeWeight S_fin (Sum.inl σ) * (((A.card : ℝ) - 1) * ∑ u ∈ A, m_p (Sum.inl σ) u) =
          ((A.card : ℝ) - 1) * ∑ σ, placeWeight S_fin (Sum.inl σ) * ∑ u ∈ A, m_p (Sum.inl σ) u := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
      have h2' : ∑ σ : NumberField.InfinitePlace K, placeWeight S_fin (Sum.inl σ) * (32 * ((A.card : ℝ) - 1) * ∑ u ∈ A, e_p (Sum.inl σ) u) =
          32 * ((A.card : ℝ) - 1) * ∑ σ, placeWeight S_fin (Sum.inl σ) * ∑ u ∈ A, e_p (Sum.inl σ) u := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
      linarith
    have hF1 : ∑ v : S_fin,
          placeWeight S_fin (Sum.inr v) * ∑ pq ∈ A.offDiag, g_p (Sum.inr v) pq.1 pq.2 ≤
        ((A.card : ℝ) - 1) * (∑ v : S_fin, placeWeight S_fin (Sum.inr v) * ∑ u ∈ A, e_p (Sum.inr v) u) := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset S_fin)) fun v _ =>
        mul_le_mul_of_nonneg_left (hfin_bound v) (placeWeight_pos S_fin (Sum.inr v)).le
      calc _ ≤ ∑ v : S_fin, placeWeight S_fin (Sum.inr v) * (((A.card : ℝ) - 1) * ∑ u ∈ A, e_p (Sum.inr v) u) := h
        _ = ((A.card : ℝ) - 1) * ∑ v : S_fin, placeWeight S_fin (Sum.inr v) * ∑ u ∈ A, e_p (Sum.inr v) u := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
    have hm_nn_f : 0 ≤ ∑ v : S_fin, placeWeight S_fin (Sum.inr v) * ∑ u ∈ A, m_p (Sum.inr v) u :=
      Finset.sum_nonneg fun v _ => mul_nonneg (placeWeight_pos S_fin _).le (Finset.sum_nonneg fun u _ => le_max_left _ _)
    have he_nn_f : 0 ≤ ∑ v : S_fin, placeWeight S_fin (Sum.inr v) * ∑ u ∈ A, e_p (Sum.inr v) u :=
      Finset.sum_nonneg fun v _ => mul_nonneg (placeWeight_pos S_fin _).le (Finset.sum_nonneg fun u _ => by dsimp [e_p]; positivity)
    have hAm1_nn : 0 ≤ (A.card : ℝ) - 1 := by
      have : (120 : ℝ) ≤ A.card := by exact_mod_cast hM
      linarith
    have hm_tot : ∑ u ∈ A, h2 S_fin u.1 u.2 =
        (∑ σ : NumberField.InfinitePlace K, placeWeight S_fin (Sum.inl σ) * ∑ u ∈ A, m_p (Sum.inl σ) u) +
        (∑ v : S_fin, placeWeight S_fin (Sum.inr v) * ∑ u ∈ A, m_p (Sum.inr v) u) := by
      calc ∑ u ∈ A, h2 S_fin u.1 u.2
          = ∑ p : NumberField.InfinitePlace K ⊕ S_fin, ∑ u ∈ A, placeWeight S_fin p * m_p p u := Finset.sum_comm
        _ = ∑ p : NumberField.InfinitePlace K ⊕ S_fin, placeWeight S_fin p * ∑ u ∈ A, m_p p u := by
            apply Finset.sum_congr rfl; intro p _; rw [← Finset.mul_sum]
        _ = _ := Fintype.sum_sum_type _
    have he_tot : ∑ u ∈ A, ∑ p, placeWeight S_fin p * e_p p u =
        (∑ σ : NumberField.InfinitePlace K, placeWeight S_fin (Sum.inl σ) * ∑ u ∈ A, e_p (Sum.inl σ) u) +
        (∑ v : S_fin, placeWeight S_fin (Sum.inr v) * ∑ u ∈ A, e_p (Sum.inr v) u) := by
      calc ∑ u ∈ A, ∑ p : NumberField.InfinitePlace K ⊕ S_fin, placeWeight S_fin p * e_p p u
          = ∑ p : NumberField.InfinitePlace K ⊕ S_fin, ∑ u ∈ A, placeWeight S_fin p * e_p p u := Finset.sum_comm
        _ = ∑ p : NumberField.InfinitePlace K ⊕ S_fin, placeWeight S_fin p * ∑ u ∈ A, e_p p u := by
            apply Finset.sum_congr rfl; intro p _; rw [← Finset.mul_sum]
        _ = _ := Fintype.sum_sum_type _
    rw [hm_tot, he_tot]
    linarith [mul_nonneg hAm1_nn hm_nn_f, mul_nonneg hAm1_nn he_nn_f]
  have hm_sum : ∑ u ∈ A, h2 S_fin u.1 u.2 ≤ (A.card : ℝ) * (Real.log 2 + 230 / 10000) := by
    calc _ ≤ ∑ _u ∈ A, (Real.log 2 + 230 / 10000) := Finset.sum_le_sum hht
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have he_sum : ∑ u ∈ A, ∑ p, placeWeight S_fin p * e_p p u ≤ (A.card : ℝ) * (230 / 10000) := by
    calc _ ≤ ∑ _u ∈ A, (230 / 10000 : ℝ) := Finset.sum_le_sum fun u hu => (hball u hu).le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hM_pos : (0 : ℝ) < (A.card : ℝ) * ((A.card : ℝ) - 1) := by
    have : (120 : ℝ) ≤ A.card := by exact_mod_cast hM
    nlinarith
  have hcoef : (-151 / 100 : ℝ) + (Real.log 2 + 230 / 10000) + 32 * (230 / 10000) < 0 := by
    linarith [log_two_lt_06932]
  have hAm1_nn : 0 ≤ (A.card : ℝ) - 1 := by
    have : (120 : ℝ) ≤ A.card := by exact_mod_cast hM
    linarith
  have htot : 0 ≤ (A.card : ℝ) * ((A.card : ℝ) - 1) *
      ((-151 / 100 : ℝ) + (Real.log 2 + 230 / 10000) + 32 * (230 / 10000)) := by
    have h1 := mul_le_mul_of_nonneg_left hm_sum hAm1_nn
    have h2' := mul_le_mul_of_nonneg_left he_sum (by linarith : 0 ≤ 32 * ((A.card : ℝ) - 1))
    linarith
  nlinarith

/-- Opaque wrapper around `(Fin r → ℝ) ⧸ W` so Mathlib's quotient `SeminormedAddCommGroup`
    instance never collides with our custom height norm. -/
private def BSQuot {r : ℕ} (W : Submodule ℝ (Fin r → ℝ)) : Type := (Fin r → ℝ) ⧸ W

private instance instAddCommGroupBSQuot {r : ℕ} (W : Submodule ℝ (Fin r → ℝ)) :
    AddCommGroup (BSQuot W) :=
  inferInstanceAs (AddCommGroup ((Fin r → ℝ) ⧸ W))

private instance instModuleBSQuot {r : ℕ} (W : Submodule ℝ (Fin r → ℝ)) :
    Module ℝ (BSQuot W) :=
  inferInstanceAs (Module ℝ ((Fin r → ℝ) ⧸ W))

private def BSQuot.mk {r : ℕ} (W : Submodule ℝ (Fin r → ℝ)) (ξ : Fin r → ℝ) : BSQuot W :=
  Submodule.Quotient.mk ξ

private def BSQuot.equiv {r : ℕ} (W : Submodule ℝ (Fin r → ℝ)) :
    BSQuot W ≃ₗ[ℝ] (Fin r → ℝ) ⧸ W :=
  LinearEquiv.refl ℝ ((Fin r → ℝ) ⧸ W)

/-- Helper lemma: bound the large shell `N > 2.20` via cone covering (`65^r` cones, `≤ 26` points per cone). -/
private lemma large_cone_bound {K : Type*} [Field K] [NumberField K]
    (S_fin : Finset (NumberField.FinitePlace K))
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [FiniteDimensional ℝ E'] {r : ℕ} (hfin_E' : Module.finrank ℝ E' ≤ r)
    (A : Finset (K × K))
    (qmap : K × K → E')
    (Nfn : K × K → ℝ)
    (hnorm_qmap : ∀ u, ‖qmap u‖ = Nfn u)
    (hnorm_sub : ∀ u w, ‖qmap w - qmap u‖ = Nfn (w) - Nfn (u) ∨ True)
    (hsol : ∀ u ∈ A, u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ u.1 + u.2 = 1 ∧ ∀ v ∉ S_fin, v u.1 = 1 ∧ v u.2 = 1)
    (hN_le_2h2 : ∀ u ∈ A, Nfn u ≤ 2 * h2 S_fin u.1 u.2)
    (hh2_ratio_le_q : ∀ u ∈ A, ∀ w ∈ A, ∀ n : ℕ,
      h2 S_fin (w.1 / u.1 ^ n) (w.2 / u.2 ^ n) ≤ ‖qmap w - (n : ℝ) • qmap u‖)
    (h2_sep_q : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → Nfn u ≤ 2 * (‖qmap w - qmap u‖ + Real.log 2)) :
    (A.filter (fun u => 220 / 100 < Nfn u)).card ≤ 26 * 65 ^ r := by
  classical
  have _ := hnorm_sub
  let T := A.filter (fun u => 220 / 100 < Nfn u)
  let U := T.image qmap
  have hU0 : ∀ x ∈ U, x ≠ 0 := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have hpos : (0 : ℝ) < ‖qmap u‖ := by rw [hnorm_qmap]; linarith only [(Finset.mem_filter.mp hu).2]
    exact norm_pos_iff.mp hpos
  obtain ⟨C, hC_card, hC_cov⟩ := exists_cone_cover U hU0 (by norm_num : (0 : ℝ) < 1 / 16)
  have hT_le : T.card ≤ 26 * C.card := by
    have hsub : T ⊆ C.biUnion (fun c => T.filter (fun u => ‖‖qmap u‖⁻¹ • qmap u - c‖ < 1 / 32)) := by
      intro u hu
      rcases hC_cov (qmap u) (Finset.mem_image_of_mem _ hu) with ⟨c, hc, hd⟩
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hu, by linarith only [hd]⟩⟩
    calc T.card ≤ ∑ c ∈ C, (T.filter (fun u => ‖‖qmap u‖⁻¹ • qmap u - c‖ < 1 / 32)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, 26 := Finset.sum_le_sum fun c _ => by
          let Kcone := T.filter (fun u => ‖‖qmap u‖⁻¹ • qmap u - c‖ < 1 / 32)
          have hangle : ∀ u ∈ Kcone, ∀ w ∈ Kcone,
              ‖‖qmap w‖⁻¹ • qmap w - ‖qmap u‖⁻¹ • qmap u‖ < 1 / 16 := fun u hu w hw => by
            calc _ = ‖(‖qmap w‖⁻¹ • qmap w - c) - (‖qmap u‖⁻¹ • qmap u - c)‖ := by abel_nf
              _ ≤ ‖‖qmap w‖⁻¹ • qmap w - c‖ + ‖‖qmap u‖⁻¹ • qmap u - c‖ := norm_sub_le _ _
              _ < 1 / 32 + 1 / 32 := add_lt_add (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hu).2
              _ = 1 / 16 := by norm_num
          have hcone_dist : ∀ u ∈ Kcone, ∀ w ∈ Kcone, ∀ (t : ℝ),
              ‖qmap w - t • qmap u‖ ≤ |Nfn w - t * Nfn u| + Nfn w / 16 := by
            intro u hu w hw t
            have hNu : 0 < Nfn u := by linarith only [(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2]
            have hNw : 0 < Nfn w := by linarith only [(Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2]
            have heq : qmap w - t • qmap u =
                (Nfn w - t * Nfn u) • (‖qmap u‖⁻¹ • qmap u) +
                Nfn w • (‖qmap w‖⁻¹ • qmap w - ‖qmap u‖⁻¹ • qmap u) := by
              have h1 : Nfn w • (‖qmap w‖⁻¹ • qmap w) = qmap w := by
                rw [smul_smul, ← hnorm_qmap w, mul_inv_cancel₀ (by rw [hnorm_qmap]; exact hNw.ne'), one_smul]
              have h2' : Nfn u • (‖qmap u‖⁻¹ • qmap u) = qmap u := by
                rw [smul_smul, ← hnorm_qmap u, mul_inv_cancel₀ (by rw [hnorm_qmap]; exact hNu.ne'), one_smul]
              rw [sub_smul, smul_sub, h1, show (t * Nfn u) • (‖qmap u‖⁻¹ • qmap u) = t • (Nfn u • (‖qmap u‖⁻¹ • qmap u)) from mul_smul _ _ _, h2']; abel
            rw [heq]
            have hun : ‖‖qmap u‖⁻¹ • qmap u‖ = 1 := by
              rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by rw [hnorm_qmap]; exact hNu.ne')]
            calc _ ≤ ‖(Nfn w - t * Nfn u) • (‖qmap u‖⁻¹ • qmap u)‖ +
                     ‖Nfn w • (‖qmap w‖⁻¹ • qmap w - ‖qmap u‖⁻¹ • qmap u)‖ := norm_add_le _ _
              _ = |Nfn w - t * Nfn u| +
                  Nfn w * ‖‖qmap w‖⁻¹ • qmap w - ‖qmap u‖⁻¹ • qmap u‖ := by
                  rw [norm_smul (Nfn w - t * Nfn u), norm_smul (Nfn w), hun, mul_one,
                      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hNw]
              _ ≤ |Nfn w - t * Nfn u| + Nfn w * (1 / 16) := by
                  gcongr; exact (hangle u hu w hw).le
              _ = _ := by ring
          have hstep : ∀ u ∈ Kcone, ∀ w ∈ Kcone, ∀ η : ℝ, 0 < η →
              u ≠ w → Nfn u ≤ Nfn w →
              Real.log 2 < (1 / 2 - η - (1 + η) / 16) * Nfn u →
              (1 + η) * Nfn u < Nfn w := by
            intro u hu w hw η _ hne hle hcond
            by_contra hcon; push Not at hcon
            have hcd := hcone_dist u hu w hw 1
            rw [one_smul, one_mul, abs_of_nonneg (sub_nonneg.mpr hle)] at hcd
            have hsep := h2_sep_q u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
              w (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1 hne
            linarith only [hcd, hsep, hcon, hcond]
          have hgap_cone : ∀ u ∈ Kcone, ∀ w ∈ Kcone, 12 ≤ Nfn u → Nfn w < 20 * Nfn u := by
            intro u hu w hw hNu12
            by_contra hge; push Not at hge
            have hNu_pos : 0 < Nfn u := by linarith only [hNu12]
            set lam := Nfn w / Nfn u
            have hlam_ge : 20 ≤ lam := (le_div_iff₀ hNu_pos).mpr hge
            let n := (Nat.floor lam - 1) / 2
            have hn_ge : 9 ≤ n := by
              have hf : 20 ≤ Nat.floor lam := Nat.le_floor (by exact_mod_cast hlam_ge)
              omega
            have hlam_lo : ((2 * n + 1 : ℕ) : ℝ) ≤ lam := by
              have hfl : (Nat.floor lam : ℝ) ≤ lam := Nat.floor_le (by linarith only [hlam_ge])
              have : 2 * n + 1 ≤ Nat.floor lam := by
                have hf : 20 ≤ Nat.floor lam := Nat.le_floor (by exact_mod_cast hlam_ge)
                omega
              exact (by exact_mod_cast this : ((2 * n + 1 : ℕ) : ℝ) ≤ (Nat.floor lam : ℝ)).trans hfl
            have hlam_hi : lam < ((2 * n + 3 : ℕ) : ℝ) := by
              have hfl : lam < (Nat.floor lam : ℝ) + 1 := Nat.lt_floor_add_one lam
              have : Nat.floor lam + 1 ≤ 2 * n + 3 := by
                have hf : 20 ≤ Nat.floor lam := Nat.le_floor (by exact_mod_cast hlam_ge)
                omega
              exact hfl.trans_le (by exact_mod_cast this)
            have huA := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
            have hwA := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
            have hne_pair : ∃ k : ℕ, (k = n ∨ k = n + 1) ∧
                (w.1 / u.1 ^ (2 * k + 1)) * (Qpoly k).eval₂ (Int.castRingHom K) u.1 -
                (w.2 / u.2 ^ (2 * k + 1)) * (Ppoly k).eval₂ (Int.castRingHom K) u.1 ≠ 0 := by
              by_contra hall; push Not at hall
              have h0n := hall n (Or.inl rfl)
              have h0s := hall (n + 1) (Or.inr rfl)
              have hAB : u.1 + u.2 = 1 := (hsol u huA).2.2.1
              have hxy : w.1 + w.2 = 1 := (hsol w hwA).2.2.1
              have hu1 : u.1 ≠ 0 := (hsol u huA).1; have hu2 : u.2 ≠ 0 := (hsol u huA).2.1
              have hw1 : w.1 ≠ 0 := (hsol w hwA).1
              have hrel : ∀ k : ℕ,
                  (w.1 / u.1 ^ (2 * k + 1)) * (Qpoly k).eval₂ (Int.castRingHom K) u.1 -
                  (w.2 / u.2 ^ (2 * k + 1)) * (Ppoly k).eval₂ (Int.castRingHom K) u.1 = 0 →
                  (w.1 / u.1 ^ (2 * k + 1)) * (Rpoly k).eval₂ (Int.castRingHom K) u.1 =
                  (Ppoly k).eval₂ (Int.castRingHom K) u.1 := by
                intro k hk
                have hid : u.1 ^ (2 * k + 1) * (Ppoly k).eval₂ (Int.castRingHom K) u.1 +
                    u.2 ^ (2 * k + 1) * (Qpoly k).eval₂ (Int.castRingHom K) u.1 =
                    (Rpoly k).eval₂ (Int.castRingHom K) u.1 := by
                  have := congrArg (Polynomial.eval₂ (Int.castRingHom K) u.1) (hypergeometric_identity k)
                  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
                             Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X] at this
                  rwa [show 1 - u.1 = u.2 by linear_combination -hAB] at this
                have hbm : (w.2 / u.2 ^ (2 * k + 1)) * u.2 ^ (2 * k + 1) = w.2 := div_mul_cancel₀ _ (pow_ne_zero _ hu2)
                have ham : (w.1 / u.1 ^ (2 * k + 1)) * u.1 ^ (2 * k + 1) = w.1 := div_mul_cancel₀ _ (pow_ne_zero _ hu1)
                have := congrArg (· * u.2 ^ (2 * k + 1)) hk
                rw [zero_mul] at this
                linear_combination -(w.1 / u.1 ^ (2 * k + 1)) * hid + this +
                  (Ppoly k).eval₂ (Int.castRingHom K) u.1 * (ham + hbm + hxy)
              have hr1 := hrel n h0n
              have hr2 := hrel (n + 1) h0s
              have hshift : w.1 / u.1 ^ (2 * n + 1) = u.1 ^ 2 * (w.1 / u.1 ^ (2 * (n + 1) + 1)) := by
                rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; field_simp [hu1]; ring
              have hW0 : (Wronskian n).eval₂ (Int.castRingHom K) u.1 = 0 := by
                unfold Wronskian
                simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
                have han_ne : w.1 / u.1 ^ (2 * (n + 1) + 1) ≠ 0 := div_ne_zero hw1 (pow_ne_zero _ hu1)
                apply mul_left_cancel₀ han_ne; rw [mul_zero]
                rw [show w.1 / u.1 ^ (2 * (n + 1) + 1) *
                      (u.1 ^ 2 * (Rpoly n).eval₂ (Int.castRingHom K) u.1 * (Ppoly (n + 1)).eval₂ (Int.castRingHom K) u.1 -
                       (Ppoly n).eval₂ (Int.castRingHom K) u.1 * (Rpoly (n + 1)).eval₂ (Int.castRingHom K) u.1) =
                    ((u.1 ^ 2 * (w.1 / u.1 ^ (2 * (n + 1) + 1))) * (Rpoly n).eval₂ (Int.castRingHom K) u.1) *
                      (Ppoly (n + 1)).eval₂ (Int.castRingHom K) u.1 -
                    (Ppoly n).eval₂ (Int.castRingHom K) u.1 *
                      ((w.1 / u.1 ^ (2 * (n + 1) + 1)) * (Rpoly (n + 1)).eval₂ (Int.castRingHom K) u.1) by ring]
                rw [← hshift, hr1, hr2]; ring
              rcases Wronskian_roots n u.1 hW0 with h1 | hcyc
              · exact hu2 (by linear_combination hAB - h1)
              · have hz := h2_eq_zero_of_cyc S_fin hAB hcyc
                linarith only [hN_le_2h2 u huA, hz, hNu12]
            obtain ⟨k, hk_case, hk_ne⟩ := hne_pair
            have hgap := hypergeometric_gap_of_ne S_fin k (hsol u huA).1 (hsol u huA).2.1
              (hsol w hwA).1 (hsol w hwA).2.1 (hsol u huA).2.2.1 (hsol w hwA).2.2.1
              (hsol u huA).2.2.2 (hsol w hwA).2.2.2 hk_ne
            have hhr := hh2_ratio_le_q u huA w hwA (2 * k + 1)
            have hcd := hcone_dist u hu w hw ((2 * k + 1 : ℕ) : ℝ)
            have hdiff_le : |Nfn w - ((2 * k + 1 : ℕ) : ℝ) * Nfn u| ≤ 2 * Nfn u := by
              have hNw_eq : Nfn w = lam * Nfn u := by dsimp [lam]; field_simp
              rw [hNw_eq, show lam * Nfn u - ((2 * k + 1 : ℕ) : ℝ) * Nfn u =
                  (lam - ((2 * k + 1 : ℕ) : ℝ)) * Nfn u by ring, abs_mul, abs_of_pos hNu_pos]
              apply mul_le_mul_of_nonneg_right _ hNu_pos.le
              rw [abs_le]
              rcases hk_case with rfl | rfl <;> constructor <;> push_cast at hlam_lo hlam_hi ⊢ <;> linarith only [hlam_lo, hlam_hi]
            have hNw_le : Nfn w ≤ ((2 * k + 3 : ℕ) : ℝ) * Nfn u := by
              have hNw_eq : Nfn w = lam * Nfn u := by dsimp [lam]; field_simp
              rw [hNw_eq]; apply mul_le_mul_of_nonneg_right _ hNu_pos.le
              rcases hk_case with rfl | rfl <;> push_cast at hlam_lo hlam_hi ⊢ <;> linarith only [hlam_lo, hlam_hi]
            have hk_ge9 : (9 : ℝ) ≤ (k : ℝ) := by
              have : 9 ≤ k := by rcases hk_case with rfl | rfl <;> omega
              exact_mod_cast this
            have hN_2h : Nfn u ≤ 2 * h2 S_fin u.1 u.2 := hN_le_2h2 u huA
            have hlog2 := log_two_lt_06932
            push_cast at hgap hhr hcd hdiff_le hNw_le
            have hlhs : ((k : ℝ) + 1) * (Nfn u / 2) ≤ ((k : ℝ) + 1) * h2 S_fin u.1 u.2 :=
              mul_le_mul_of_nonneg_left (by linarith only [hN_2h]) (by linarith only [hk_ge9])
            have hrhs : ((k : ℝ) + 1) * h2 S_fin u.1 u.2 ≤
                (2 + (2 * (k : ℝ) + 3) / 16) * Nfn u + (3 * (k : ℝ) + 2) * (6932 / 10000) := by
              have h_a : h2 S_fin (w.1 / u.1 ^ (2 * k + 1)) (w.2 / u.2 ^ (2 * k + 1)) ≤
                  (2 + (2 * (k : ℝ) + 3) / 16) * Nfn u := by
                linarith only [hhr, hcd, hdiff_le, hNw_le]
              have h_b : (3 * (k : ℝ) + 2) * Real.log 2 ≤ (3 * (k : ℝ) + 2) * (6932 / 10000) :=
                mul_le_mul_of_nonneg_left hlog2.le (by linarith only [hk_ge9])
              linarith only [hgap, h_a, h_b]
            have hcomb : (3 * (k : ℝ) - 27 / 2) * Nfn u ≤ 8 * ((3 * (k : ℝ) + 2) * (6932 / 10000)) := by
              linarith only [hlhs, hrhs]
            have hcoef_pos : 0 ≤ 3 * (k : ℝ) - 27 / 2 := by linarith only [hk_ge9]
            have h12 : (3 * (k : ℝ) - 27 / 2) * 12 ≤ (3 * (k : ℝ) - 27 / 2) * Nfn u :=
              mul_le_mul_of_nonneg_left hNu12 hcoef_pos
            linarith only [hcomb, h12, hk_ge9]
          let K1 := Kcone.filter (fun u => Nfn u < 425 / 100)
          let K2 := Kcone.filter (fun u => 425 / 100 ≤ Nfn u ∧ Nfn u < 12)
          let K3 := Kcone.filter (fun u => 12 ≤ Nfn u)
          have hK1 : K1.card ≤ 7 := by
            refine card_geom_shell_le K1 Nfn 7 (a := 220 / 100) (b := 425 / 100) (η := 1 / 10)
              (by norm_num) (by norm_num)
              (fun u hu => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2,
                            (Finset.mem_filter.mp hu).2⟩)
              (fun u hu w hw hne hle => hstep u (Finset.mem_filter.mp hu).1 w (Finset.mem_filter.mp hw).1 (1 / 10) (by norm_num) hne hle
                (by linarith only [log_two_lt_06932, (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2]))
              (by norm_num)
          have hK2 : K2.card ≤ 5 := by
            refine card_geom_shell_le K2 Nfn 5 (a := 424 / 100) (b := 12) (η := 1 / 4)
              (by norm_num) (by norm_num)
              (fun u hu => ⟨by linarith only [(Finset.mem_filter.mp hu).2.1], (Finset.mem_filter.mp hu).2.2⟩)
              (fun u hu w hw hne hle => hstep u (Finset.mem_filter.mp hu).1 w (Finset.mem_filter.mp hw).1 (1 / 4) (by norm_num) hne hle
                (by linarith only [log_two_lt_06932, (Finset.mem_filter.mp hu).2.1]))
              (by norm_num)
          have hK3 : K3.card ≤ 14 := by
            by_cases hne3 : K3.Nonempty
            · obtain ⟨u0, hu0, hmin⟩ := K3.exists_min_image Nfn hne3
              have hu0_12 : 12 ≤ Nfn u0 := (Finset.mem_filter.mp hu0).2
              refine card_geom_shell_le K3 Nfn 14 (a := Nfn u0 - 1 / 100)
                (b := 20 * Nfn u0) (η := 1 / 4)
                (by linarith only [hu0_12]) (by norm_num)
                (fun u hu => ⟨by linarith only [hmin u hu],
                              hgap_cone u0 (Finset.mem_filter.mp hu0).1 u (Finset.mem_filter.mp hu).1 hu0_12⟩)
                (fun u hu w hw hne hle => hstep u (Finset.mem_filter.mp hu).1 w (Finset.mem_filter.mp hw).1 (1 / 4) (by norm_num) hne hle
                  (by linarith only [log_two_lt_06932, (Finset.mem_filter.mp hu).2]))
                (by have hpow : (22 : ℝ) ≤ (1 + 1 / 4 : ℝ) ^ 14 := by norm_num
                    have h1 : (22 : ℝ) * (Nfn u0 - 1 / 100) ≤ (1 + 1 / 4 : ℝ) ^ 14 * (Nfn u0 - 1 / 100) :=
                      mul_le_mul_of_nonneg_right hpow (by linarith only [hu0_12])
                    linarith only [h1, hu0_12])
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne3]; simp
          have hKsub : Kcone ⊆ K1 ∪ K2 ∪ K3 := by
            intro u hu
            by_cases h1 : Nfn u < 425 / 100
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h1⟩))
            · by_cases h2' : Nfn u < 12
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, by linarith only [h1], h2'⟩))
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, by linarith only [h2']⟩)
          calc Kcone.card ≤ (K1 ∪ K2 ∪ K3).card := Finset.card_le_card hKsub
            _ ≤ (K1 ∪ K2).card + K3.card := Finset.card_union_le _ _
            _ ≤ K1.card + K2.card + K3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ 7 + 5 + 14 := by omega
            _ = 26 := by norm_num
      _ = 26 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hC_nat : C.card ≤ 65 ^ r := by
    have h65 : (1 + 4 / (1 / 16 : ℝ)) = 65 := by norm_num
    have h2' : (C.card : ℝ) ≤ (65 : ℝ) ^ r := by
      rw [h65] at hC_card
      exact hC_card.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 65) hfin_E')
    exact_mod_cast h2'
  exact hT_le.trans (Nat.mul_le_mul_left 26 hC_nat)

/-- Main Beukers–Schlickewei (1996) bound in a `NumberField K`:
    for `r ≥ 1`, any finite set `F'` of solutions to `x + y = 1` with `x^m ∈ ⟨a⟩, y^m ∈ ⟨b⟩`
    has `F'.card ≤ 2 ^ (8 * (r + 1))`. -/
lemma main_number_field_bound {K : Type*} [Field K] [NumberField K] {r : ℕ} (hr : 1 ≤ r)
    (a b : Fin r → K) (hab : ∀ i, a i ≠ 0 ∧ b i ≠ 0)
    (F' : Finset (K × K))
    (hF' : ∀ u ∈ F', u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ u.1 + u.2 = 1 ∧
      ∃ (m : ℕ) (e : Fin r → ℤ), 0 < m ∧
        u.1 ^ m = ∏ i : Fin r, (a i) ^ (e i) ∧
        u.2 ^ m = ∏ i : Fin r, (b i) ^ (e i)) :
    F'.card ≤ 2 ^ (8 * (r + 1)) := by
  classical
  -- 1. Build finite set of bad places `S_fin`.
  let S_fin : Finset (NumberField.FinitePlace K) :=
    Finset.univ.biUnion fun i : Fin r =>
      (NumberField.FinitePlace.hasFiniteMulSupport (hab i).1).toFinset ∪
      (NumberField.FinitePlace.hasFiniteMulSupport (hab i).2).toFinset
  have hab_unit : ∀ i : Fin r, ∀ v : NumberField.FinitePlace K, v ∉ S_fin → v (a i) = 1 ∧ v (b i) = 1 := by
    intro i v hv
    constructor
    · by_contra hne
      apply hv; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _
        ((NumberField.FinitePlace.hasFiniteMulSupport (hab i).1).mem_toFinset.mpr hne)⟩
    · by_contra hne
      apply hv; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _
        ((NumberField.FinitePlace.hasFiniteMulSupport (hab i).2).mem_toFinset.mpr hne)⟩
  have hF'_unit : ∀ u ∈ F', ∀ v : NumberField.FinitePlace K, v ∉ S_fin → v u.1 = 1 ∧ v u.2 = 1 := by
    intro u hu v hv
    rcases hF' u hu with ⟨_, _, _, m, e, hm, hx, hy⟩
    have hpow1 : ∀ t : ℝ, 0 ≤ t → t ^ m = 1 → t = 1 := fun t ht htm => by
      rcases lt_trichotomy t 1 with hlt | heq | hgt
      · exfalso; linarith [pow_lt_one₀ ht hlt hm.ne']
      · exact heq
      · exfalso; linarith [one_lt_pow₀ hgt hm.ne']
    constructor
    · refine hpow1 (v u.1) (v.1.nonneg _) ?_
      rw [← map_pow, hx, map_prod]
      apply Finset.prod_eq_one; intro i _; rw [map_zpow₀, (hab_unit i v hv).1, one_zpow]
    · refine hpow1 (v u.2) (v.1.nonneg _) ?_
      rw [← map_pow, hy, map_prod]
      apply Finset.prod_eq_one; intro i _; rw [map_zpow₀, (hab_unit i v hv).2, one_zpow]
  -- 2. Define linear map `Φ : (Fin r → ℝ) → (S_all → ℝ × ℝ)` and seminorm `N`!
  let Φ : (Fin r → ℝ) → (NumberField.InfinitePlace K ⊕ S_fin) → ℝ × ℝ := fun ξ p =>
    (∑ i : Fin r, ξ i * Real.log (placeAbs S_fin p (a i)),
     ∑ i : Fin r, ξ i * Real.log (placeAbs S_fin p (b i)))
  let N : (Fin r → ℝ) → ℝ := fun ξ =>
    (1 / 2 : ℝ) * ∑ p : NumberField.InfinitePlace K ⊕ S_fin,
      placeWeight S_fin p * (|(Φ ξ p).1| + |(Φ ξ p).2|)
  have hΦ_add : ∀ ξ η p, Φ (ξ + η) p = ((Φ ξ p).1 + (Φ η p).1, (Φ ξ p).2 + (Φ η p).2) := by
    intro ξ η p; ext <;> simp [Φ, add_mul, Finset.sum_add_distrib]
  have hΦ_smul : ∀ (t : ℝ) ξ p, Φ (t • ξ) p = (t * (Φ ξ p).1, t * (Φ ξ p).2) := by
    intro t ξ p; ext <;> simp [Φ, mul_assoc, Finset.mul_sum]
  have hΦ_zero : ∀ p, Φ 0 p = (0, 0) := fun p => by ext <;> simp [Φ]
  have hN_zero : N 0 = 0 := by simp [N, hΦ_zero]
  have hN_nn : ∀ ξ, 0 ≤ N ξ := fun ξ =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => mul_nonneg (placeWeight_pos S_fin p).le (by positivity))
  have hN_add : ∀ ξ η, N (ξ + η) ≤ N ξ + N η := fun ξ η => by
    dsimp [N]
    calc (1 / 2 : ℝ) * ∑ p, placeWeight S_fin p * (|(Φ (ξ + η) p).1| + |(Φ (ξ + η) p).2|)
        ≤ (1 / 2 : ℝ) * ∑ p, placeWeight S_fin p * ((|(Φ ξ p).1| + |(Φ η p).1|) + (|(Φ ξ p).2| + |(Φ η p).2|)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro p _
          apply mul_le_mul_of_nonneg_left _ (placeWeight_pos S_fin p).le
          rw [hΦ_add]; linarith [abs_add_le (Φ ξ p).1 (Φ η p).1, abs_add_le (Φ ξ p).2 (Φ η p).2]
      _ = _ := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro p _; ring
  have hN_smul : ∀ (t : ℝ) ξ, N (t • ξ) = |t| * N ξ := fun t ξ => by
    dsimp [N]
    have : ∀ p, |(Φ (t • ξ) p).1| + |(Φ (t • ξ) p).2| = |t| * (|(Φ ξ p).1| + |(Φ ξ p).2|) := by
      intro p; rw [hΦ_smul, abs_mul, abs_mul]; ring
    simp_rw [this]
    rw [show ∑ p, placeWeight S_fin p * (|t| * (|(Φ ξ p).1| + |(Φ ξ p).2|)) =
        |t| * ∑ p, placeWeight S_fin p * (|(Φ ξ p).1| + |(Φ ξ p).2|) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring]; ring
  -- 3. Build finite-dimensional normed quotient `E' := BSQuot W` (zero instance diamond with Mathlib's sup-norm quotient)!
  let W : Submodule ℝ (Fin r → ℝ) := zeroSubmodule N hN_zero hN_add hN_smul hN_nn
  let E' := BSQuot W
  let qnorm : E' → ℝ := Quotient.lift N fun ξ η hrel => by
    have hz : N (ξ - η) = 0 := by
      have hmem : ξ - η ∈ W := (Submodule.quotientRel_def W).mp hrel
      exact hmem
    have h1 : N ξ ≤ N η := by
      have := hN_add (ξ - η) η; rw [sub_add_cancel, hz, zero_add] at this; exact this
    have h2' : N η ≤ N ξ := by
      have := hN_add (η - ξ) ξ
      rw [sub_add_cancel, show η - ξ = (-1 : ℝ) • (ξ - η) by simp, hN_smul, hz] at this
      simp at this; exact this
    exact le_antisymm h1 h2'
  letI : NormedAddCommGroup E' :=
    { norm := qnorm
      dist := fun x y => qnorm (x - y)
      dist_self := fun x => by
        rw [sub_self]; exact hN_zero
      dist_comm := fun x y => by
        exact Quotient.inductionOn₂ x y fun ξ η => by
          change N (ξ - η) = N (η - ξ)
          rw [show ξ - η = (-1 : ℝ) • (η - ξ) by simp, hN_smul]; simp
      dist_triangle := fun x y z => by
        exact Quotient.inductionOn₃ x y z fun ξ η ζ => by
          change N (ξ - ζ) ≤ N (ξ - η) + N (η - ζ)
          rw [show ξ - ζ = (ξ - η) + (η - ζ) by abel]; exact hN_add _ _
      eq_of_dist_eq_zero := fun {x y} hxy => by
        have : x - y = 0 := Quotient.inductionOn₂ x y (fun ξ η h => by
          change N (ξ - η) = 0 at h
          exact (Submodule.Quotient.mk_eq_zero W).mpr h) hxy
        exact sub_eq_zero.mp this
      dist_eq := fun x y => by
        change qnorm (x - y) = qnorm (-x + y)
        rw [show -x + y = -(x - y) by abel]
        exact Quotient.inductionOn (x - y) fun ξ => by
          change N ξ = N (-ξ)
          rw [show -ξ = (-1 : ℝ) • ξ by simp, hN_smul]; simp }
  letI : NormedSpace ℝ E' :=
    { norm_smul_le := fun t x =>
        Quotient.inductionOn x fun ξ => by
          show N (t • ξ) ≤ ‖t‖ * N ξ
          rw [hN_smul, Real.norm_eq_abs] }
  letI : MeasurableSpace E' := borel E'
  haveI : BorelSpace E' := ⟨rfl⟩
  haveI : FiniteDimensional ℝ E' := Module.Finite.equiv (BSQuot.equiv W).symm
  have hfin_E' : Module.finrank ℝ E' ≤ r :=
    (BSQuot.equiv W).finrank_eq.trans_le ((Submodule.finrank_quotient_le W).trans_eq (Module.finrank_fin_fun ℝ))
  -- 4. Map each `u ∈ F'` to `ξ u : Fin r → ℝ`!
  let ξ_of : K × K → (Fin r → ℝ) := fun u =>
    if hu : u ∈ F' then
      let m := (hF' u hu).2.2.2.choose
      let e := (hF' u hu).2.2.2.choose_spec.choose
      fun i => (e i : ℝ) / (m : ℝ)
    else 0
  have hΦ_ξ : ∀ u ∈ F', ∀ p : NumberField.InfinitePlace K ⊕ S_fin,
      Φ (ξ_of u) p = (Real.log (placeAbs S_fin p u.1), Real.log (placeAbs S_fin p u.2)) := by
    intro u hu p
    have hm : 0 < (hF' u hu).2.2.2.choose := (hF' u hu).2.2.2.choose_spec.choose_spec.1
    have hx : u.1 ^ (hF' u hu).2.2.2.choose = ∏ i : Fin r, (a i) ^ ((hF' u hu).2.2.2.choose_spec.choose i) :=
      (hF' u hu).2.2.2.choose_spec.choose_spec.2.1
    have hy : u.2 ^ (hF' u hu).2.2.2.choose = ∏ i : Fin r, (b i) ^ ((hF' u hu).2.2.2.choose_spec.choose i) :=
      (hF' u hu).2.2.2.choose_spec.choose_spec.2.2
    have hlog_pow_prod : ∀ {z : K} {c : Fin r → K}, z ≠ 0 → (∀ i, c i ≠ 0) →
        z ^ (hF' u hu).2.2.2.choose = ∏ i : Fin r, (c i) ^ ((hF' u hu).2.2.2.choose_spec.choose i) →
        ∑ i : Fin r, ((hF' u hu).2.2.2.choose_spec.choose i : ℝ) / ((hF' u hu).2.2.2.choose : ℝ) *
          Real.log (placeAbs S_fin p (c i)) = Real.log (placeAbs S_fin p z) := by
      intro z c hz hc heq
      have h1 := congrArg (fun t => Real.log (placeAbs S_fin p t)) heq
      rw [placeAbs_pow, Real.log_pow] at h1
      have hprod_p : placeAbs S_fin p (∏ i : Fin r, (c i) ^ ((hF' u hu).2.2.2.choose_spec.choose i)) =
          ∏ i : Fin r, (placeAbs S_fin p (c i)) ^ ((hF' u hu).2.2.2.choose_spec.choose i) := by
        cases p with
        | inl σ => simp only [placeAbs, map_prod, map_zpow₀]
        | inr v => simp only [placeAbs, map_prod, map_zpow₀]
      rw [hprod_p, Real.log_prod (fun i _ => (zpow_pos (placeAbs_pos S_fin p (hc i)) _).ne')] at h1
      simp_rw [Real.log_zpow] at h1
      have hm_ne : ((hF' u hu).2.2.2.choose : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hsum_eq : ∑ i : Fin r, ((hF' u hu).2.2.2.choose_spec.choose i : ℝ) / ((hF' u hu).2.2.2.choose : ℝ) *
            Real.log (placeAbs S_fin p (c i)) =
          (∑ i : Fin r, ((hF' u hu).2.2.2.choose_spec.choose i : ℝ) * Real.log (placeAbs S_fin p (c i))) /
            ((hF' u hu).2.2.2.choose : ℝ) := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum_eq, ← h1]; field_simp
    ext <;> dsimp [Φ, ξ_of] <;> simp only [dif_pos hu]
    · exact hlog_pow_prod (hF' u hu).1 (fun i => (hab i).1) hx
    · exact hlog_pow_prod (hF' u hu).2.1 (fun i => (hab i).2) hy
  let qmap : K × K → E' := fun u => BSQuot.mk W (ξ_of u)
  -- Norm relations: h2(u) ≤ N(ξ_u) ≤ 2 * h2(u) and h2(w/u) ≤ N(ξ_w - ξ_u)!
  have hnorm_qmap : ∀ u : K × K, ‖qmap u‖ = N (ξ_of u) := fun _ => rfl
  have hnorm_sub : ∀ u w : K × K, ‖qmap w - qmap u‖ = N (ξ_of w - ξ_of u) := fun _ _ => rfl
  have hN_eq_h1 : ∀ u ∈ F', N (ξ_of u) = h1 S_fin u.1 + h1 S_fin u.2 := by
    intro u hu
    rw [h1_eq_half_abs S_fin (hF' u hu).1 (fun v hv => (hF'_unit u hu v hv).1),
        h1_eq_half_abs S_fin (hF' u hu).2.1 (fun v hv => (hF'_unit u hu v hv).2)]
    dsimp [N]; rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro p _
    rw [hΦ_ξ u hu p]; ring
  have hh2_le_N : ∀ u ∈ F', h2 S_fin u.1 u.2 ≤ N (ξ_of u) := by
    intro u hu; rw [hN_eq_h1 u hu]; unfold h2 h1
    rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro p _
    rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ (placeWeight_pos S_fin p).le
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (max_le (by linarith [le_max_right 0 (Real.log (placeAbs S_fin p u.1)), le_max_left 0 (Real.log (placeAbs S_fin p u.2))])
              (by linarith [le_max_left 0 (Real.log (placeAbs S_fin p u.1)), le_max_right 0 (Real.log (placeAbs S_fin p u.2))]))
  have hN_le_2h2 : ∀ u ∈ F', N (ξ_of u) ≤ 2 * h2 S_fin u.1 u.2 := by
    intro u hu; rw [hN_eq_h1 u hu]; unfold h2 h1
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; apply Finset.sum_le_sum; intro p _
    rw [← mul_add, show 2 * (placeWeight S_fin p * max 0 (max (Real.log (placeAbs S_fin p u.1)) (Real.log (placeAbs S_fin p u.2)))) =
        placeWeight S_fin p * (2 * max 0 (max (Real.log (placeAbs S_fin p u.1)) (Real.log (placeAbs S_fin p u.2)))) by ring]
    apply mul_le_mul_of_nonneg_left _ (placeWeight_pos S_fin p).le
    have h1' : max 0 (Real.log (placeAbs S_fin p u.1)) ≤
        max 0 (max (Real.log (placeAbs S_fin p u.1)) (Real.log (placeAbs S_fin p u.2))) :=
      max_le_max_left 0 (le_max_left _ _)
    have h2' : max 0 (Real.log (placeAbs S_fin p u.2)) ≤
        max 0 (max (Real.log (placeAbs S_fin p u.1)) (Real.log (placeAbs S_fin p u.2))) :=
      max_le_max_left 0 (le_max_right _ _)
    linarith
  have hh2_ratio_le_N : ∀ u ∈ F', ∀ w ∈ F', ∀ n : ℕ,
      h2 S_fin (w.1 / u.1 ^ n) (w.2 / u.2 ^ n) ≤ N (ξ_of w - (n : ℝ) • ξ_of u) := by
    intro u hu w hw n
    have hu1_p := (hF' u hu).1; have hu2_p := (hF' u hu).2.1
    have hw1_p := (hF' w hw).1; have hw2_p := (hF' w hw).2.1
    have h1_eq : h1 S_fin (w.1 / u.1 ^ n) + h1 S_fin (w.2 / u.2 ^ n) = N (ξ_of w - (n : ℝ) • ξ_of u) := by
      rw [h1_eq_half_abs S_fin (div_ne_zero hw1_p (pow_ne_zero _ hu1_p))
            (fun v hv => by simp [map_div₀, map_pow, (hF'_unit w hw v hv).1, (hF'_unit u hu v hv).1]),
          h1_eq_half_abs S_fin (div_ne_zero hw2_p (pow_ne_zero _ hu2_p))
            (fun v hv => by simp [map_div₀, map_pow, (hF'_unit w hw v hv).2, (hF'_unit u hu v hv).2])]
      dsimp [N]; rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro p _
      have hΦsub : Φ (ξ_of w - (n : ℝ) • ξ_of u) p =
          (Real.log (placeAbs S_fin p (w.1 / u.1 ^ n)), Real.log (placeAbs S_fin p (w.2 / u.2 ^ n))) := by
        rw [sub_eq_add_neg, show -((n : ℝ) • ξ_of u) = (-(n : ℝ)) • ξ_of u by simp,
            hΦ_add, hΦ_smul, hΦ_ξ w hw p, hΦ_ξ u hu p]
        ext <;> simp [placeAbs_div, placeAbs_pow, Real.log_div, Real.log_pow,
          (placeAbs_pos S_fin p hw1_p).ne', (placeAbs_pos S_fin p hu1_p).ne',
          (placeAbs_pos S_fin p hw2_p).ne', (placeAbs_pos S_fin p hu2_p).ne'] <;> ring
      rw [hΦsub]; ring
    rw [← h1_eq]; unfold h2 h1
    rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro p _
    rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ (placeWeight_pos S_fin p).le
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (max_le (by linarith [le_max_right 0 (Real.log (placeAbs S_fin p (w.1 / u.1 ^ n))), le_max_left 0 (Real.log (placeAbs S_fin p (w.2 / u.2 ^ n)))])
              (by linarith [le_max_left 0 (Real.log (placeAbs S_fin p (w.1 / u.1 ^ n))), le_max_right 0 (Real.log (placeAbs S_fin p (w.2 / u.2 ^ n)))]))
  -- 5. 2-to-1 circle fiber bound: pick one representative `A ⊆ F'` for `V = F'.image qmap`, so `F'.card ≤ 2 * A.card`!
  let V := F'.image qmap
  have hrep_ex : ∀ v ∈ V, ∃ u ∈ F', qmap u = v := fun v hv => Finset.mem_image.mp hv
  let rep : E' → K × K := fun v => if hv : v ∈ V then (hrep_ex v hv).choose else (0, 0)
  have hrep_mem : ∀ v ∈ V, rep v ∈ F' := fun v hv => by simp [rep, hv]; exact (hrep_ex v hv).choose_spec.1
  have hrep_eq : ∀ v ∈ V, qmap (rep v) = v := fun v hv => by simp [rep, hv]; exact (hrep_ex v hv).choose_spec.2
  let A := V.image rep
  have hA_sub : A ⊆ F' := Finset.image_subset_iff.mpr hrep_mem
  have hA_card : A.card = V.card := Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq => by
    rw [← hrep_eq v₁ hv₁, ← hrep_eq v₂ hv₂, heq]
  have hF'_le_2A : F'.card ≤ 2 * A.card := by
    rw [hA_card]
    have hfib : ∀ v ∈ V, (F'.filter (fun u => qmap u = v)).card ≤ 2 := by
      intro v hv
      have hne_inf : Nonempty (NumberField.InfinitePlace K) := by
        have hpos : 0 < Fintype.card (NumberField.InfinitePlace K) := by
          by_contra h0; push Not at h0
          have he : IsEmpty (NumberField.InfinitePlace K) := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
          have := NumberField.InfinitePlace.sum_mult_eq (K := K)
          simp at this; exact (Module.finrank_pos (R := ℚ) (M := K)).ne' this.symm
        exact Fintype.card_pos_iff.mp hpos
      obtain ⟨σ⟩ := hne_inf
      let u0 := rep v
      have hu0 := hrep_mem v hv
      let Sfib := F'.filter (fun u => qmap u = v)
      have hcard_img : Sfib.card = (Sfib.image (fun w => σ.embedding w.1)).card :=
        (Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq => by
          have h1 := σ.embedding.injective heq
          exact Prod.ext h1 (by linear_combination (hF' w₁ (Finset.mem_filter.mp hw₁).1).2.2.1 -
            (hF' w₂ (Finset.mem_filter.mp hw₂).1).2.2.1 - h1)).symm
      rw [hcard_img]
      have hsub2 : Sfib.image (fun w => σ.embedding w.1) ⊆ {σ.embedding u0.1, star (σ.embedding u0.1)} := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        have hwF := (Finset.mem_filter.mp hw).1
        have hwq := (Finset.mem_filter.mp hw).2
        have hdiff0 : N (ξ_of w - ξ_of u0) = 0 := by
          rw [← hnorm_sub, hwq, hrep_eq v hv, sub_self]; exact hN_zero
        have hΦ_eq : (Φ (ξ_of w - ξ_of u0) (Sum.inl σ)).1 = 0 ∧ (Φ (ξ_of w - ξ_of u0) (Sum.inl σ)).2 = 0 := by
          dsimp [N] at hdiff0
          have hsum0 := (mul_eq_zero.mp hdiff0).resolve_left (by norm_num)
          have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
            mul_nonneg (placeWeight_pos S_fin p).le (by positivity)).mp hsum0 (Sum.inl σ) (Finset.mem_univ _)
          have habs0 := (mul_eq_zero.mp hterm0).resolve_left (placeWeight_pos S_fin (Sum.inl σ)).ne'
          exact ⟨abs_eq_zero.mp (by linarith [abs_nonneg (Φ (ξ_of w - ξ_of u0) (Sum.inl σ)).1, abs_nonneg (Φ (ξ_of w - ξ_of u0) (Sum.inl σ)).2]),
                 abs_eq_zero.mp (by linarith [abs_nonneg (Φ (ξ_of w - ξ_of u0) (Sum.inl σ)).1, abs_nonneg (Φ (ξ_of w - ξ_of u0) (Sum.inl σ)).2])⟩
        have hlog1 : Real.log (σ w.1) = Real.log (σ u0.1) := by
          have := hΦ_eq.1
          rw [sub_eq_add_neg, show -ξ_of u0 = (-1 : ℝ) • ξ_of u0 by simp, hΦ_add, hΦ_smul, hΦ_ξ w hwF, hΦ_ξ u0 hu0] at this
          dsimp [placeAbs] at this; linarith
        have hlog2 : Real.log (σ w.2) = Real.log (σ u0.2) := by
          have := hΦ_eq.2
          rw [sub_eq_add_neg, show -ξ_of u0 = (-1 : ℝ) • ξ_of u0 by simp, hΦ_add, hΦ_smul, hΦ_ξ w hwF, hΦ_ξ u0 hu0] at this
          dsimp [placeAbs] at this; linarith
        have hn0 : ‖σ.embedding u0.1‖ = ‖σ.embedding w.1‖ := by
          rw [NumberField.InfinitePlace.norm_embedding_eq, NumberField.InfinitePlace.norm_embedding_eq]
          exact (Real.log_injOn_pos (σ.pos_iff.mpr (hF' u0 hu0).1) (σ.pos_iff.mpr (hF' w hwF).1) hlog1.symm)
        have hn1 : ‖1 - σ.embedding u0.1‖ = ‖1 - σ.embedding w.1‖ := by
          have h1u : 1 - σ.embedding u0.1 = σ.embedding u0.2 := by
            rw [← map_one σ.embedding, ← map_sub]; exact congrArg σ.embedding (by linear_combination -(hF' u0 hu0).2.2.1)
          have h1w : 1 - σ.embedding w.1 = σ.embedding w.2 := by
            rw [← map_one σ.embedding, ← map_sub]; exact congrArg σ.embedding (by linear_combination -(hF' w hwF).2.2.1)
          rw [h1u, h1w, NumberField.InfinitePlace.norm_embedding_eq, NumberField.InfinitePlace.norm_embedding_eq]
          exact (Real.log_injOn_pos (σ.pos_iff.mpr (hF' u0 hu0).2.1) (σ.pos_iff.mpr (hF' w hwF).2.1) hlog2.symm)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact eq_or_conj_of_norm_eq hn0 hn1
      exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
    have hpart : F' ⊆ V.biUnion (fun v => F'.filter (fun u => qmap u = v)) := by
      intro u hu; exact Finset.mem_biUnion.mpr ⟨qmap u, Finset.mem_image_of_mem _ hu, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
    calc F'.card ≤ ∑ v ∈ V, (F'.filter (fun u => qmap u = v)).card := (Finset.card_le_card hpart).trans Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ V, 2 := Finset.sum_le_sum hfib
      _ = 2 * V.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- 6. Partition A into 6 shells and bound each!
  have h2_sep : ∀ u ∈ A, ∀ w ∈ A, u ≠ w → N (ξ_of u) ≤ 2 * (N (ξ_of w - ξ_of u) + Real.log 2) := by
    intro u hu w hw hne
    have h1 := h2_le_ratio_add_log_two S_fin (hF' u (hA_sub hu)).1 (hF' u (hA_sub hu)).2.1
      (hF' w (hA_sub hw)).1 (hF' w (hA_sub hw)).2.1 (hF' u (hA_sub hu)).2.2.1 (hF' w (hA_sub hw)).2.2.1 hne
      (hF'_unit u (hA_sub hu)) (hF'_unit w (hA_sub hw))
    have h2' := hh2_ratio_le_N u (hA_sub hu) w (hA_sub hw) 1
    simp only [pow_one, Nat.cast_one, one_smul] at h2'
    linarith [hN_le_2h2 u (hA_sub hu)]
  -- Helper: shell covering bound for Mid shells (`≤ 1` point per ball!)
  have hmid_shell : ∀ (R_lo R_hi ρ : ℝ) (base : ℕ),
      0 ≤ R_hi → 0 < ρ →
      2 * (2 * ρ + Real.log 2) ≤ R_lo →
      1 + 2 * R_hi / ρ ≤ (base : ℝ) →
      (A.filter (fun u => R_lo < N (ξ_of u) ∧ N (ξ_of u) ≤ R_hi)).card ≤ base ^ r := by
    intro R_lo R_hi ρ base hR_hi hρ hlo hbase
    let T := A.filter (fun u => R_lo < N (ξ_of u) ∧ N (ξ_of u) ≤ R_hi)
    let U := T.image qmap
    have hU_sub : ∀ x ∈ U, ‖x‖ ≤ R_hi := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      exact (Finset.mem_filter.mp hu).2.2
    obtain ⟨C, _, hC_card, hC_cov⟩ := exists_ball_cover U hR_hi hρ hU_sub
    have hT_card : T.card ≤ 1 * C.card := by
      have hcard_eq : T.card = U.card := (Finset.card_image_of_injOn fun u hu w hw heq => by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hw).1 with ⟨v₂, hv₂, rfl⟩
        have : v₁ = v₂ := by rw [← hrep_eq v₁ hv₁, ← hrep_eq v₂ hv₂]; exact heq
        rw [this]).symm
      rw [hcard_eq]
      refine card_le_of_ball_cover U C 1 hC_cov fun c _ => ?_
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      by_contra hne
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨w, hw, rfl⟩
      have huw : u ≠ w := fun h => hne (congrArg qmap h)
      have hdist : N (ξ_of w - ξ_of u) < 2 * ρ := by
        change ‖qmap w - qmap u‖ < 2 * ρ
        calc ‖qmap w - qmap u‖ = ‖(qmap w - c) - (qmap u - c)‖ := by abel_nf
          _ ≤ ‖qmap w - c‖ + ‖qmap u - c‖ := norm_sub_le _ _
          _ < ρ + ρ := add_lt_add (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
          _ = 2 * ρ := by ring
      have := h2_sep u (Finset.mem_filter.mp hu).1 w (Finset.mem_filter.mp hw).1 huw
      linarith [(Finset.mem_filter.mp hu).2.1]
    have hC_nat : C.card ≤ base ^ r := by
      have h1 : (1 : ℝ) ≤ (base : ℝ) := by
        have : 0 ≤ 2 * R_hi / ρ := by positivity
        linarith
      have h2' : (C.card : ℝ) ≤ (base : ℝ) ^ r :=
        hC_card.trans ((pow_le_pow_left₀ (by positivity) hbase _).trans (pow_le_pow_right₀ h1 hfin_E'))
      exact_mod_cast h2'
    linarith
  -- Shell 0: Small (`N ≤ 1.4323`) -> `≤ 120 * 251^r`
  have hS_small : (A.filter (fun u => N (ξ_of u) ≤ 14323 / 10000)).card ≤ 120 * 251 ^ r := by
    let T := A.filter (fun u => N (ξ_of u) ≤ 14323 / 10000)
    let U := T.image qmap
    obtain ⟨C, hC_sub, hC_card, hC_cov⟩ := exists_ball_cover U (by norm_num : (0 : ℝ) ≤ 14323 / 10000)
      (by norm_num : (0 : ℝ) < 115 / 10000)
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2)
    have hT_le : T.card ≤ 120 * C.card := by
      have hsub : T ⊆ C.biUnion (fun c => T.filter (fun u => ‖qmap u - c‖ < 115 / 10000)) := by
        intro u hu; rcases hC_cov (qmap u) (Finset.mem_image_of_mem _ hu) with ⟨c, hc, hdist⟩
        exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hu, hdist⟩⟩
      calc T.card ≤ ∑ c ∈ C, (T.filter (fun u => ‖qmap u - c‖ < 115 / 10000)).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ C, 120 := Finset.sum_le_sum fun c hc => by
            by_contra hgt; push Not at hgt
            let B := T.filter (fun u => ‖qmap u - c‖ < 115 / 10000)
            have hB_gt : 120 < B.card := hgt
            rcases Finset.mem_image.mp (hC_sub hc) with ⟨u_c, _, hc_eq⟩
            exact small_ball_false S_fin B (Φ (ξ_of u_c)) hB_gt.le
              (fun u hu => let h := hF' u (hA_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1);
                ⟨h.1, h.2.1, h.2.2.1, hF'_unit u (hA_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1)⟩)
              (fun u hu => by
                have hdist : N (ξ_of u - ξ_of u_c) < 115 / 10000 := by
                  have h' := (Finset.mem_filter.mp hu).2
                  rw [← hc_eq, hnorm_sub] at h'; exact h'
                have heq_sum : ∑ p, placeWeight S_fin p * (|Real.log (placeAbs S_fin p u.1) - (Φ (ξ_of u_c) p).1| +
                    |Real.log (placeAbs S_fin p u.2) - (Φ (ξ_of u_c) p).2|) = 2 * N (ξ_of u - ξ_of u_c) := by
                  dsimp [N]
                  have : ∀ p, Φ (ξ_of u - ξ_of u_c) p =
                      (Real.log (placeAbs S_fin p u.1) - (Φ (ξ_of u_c) p).1,
                       Real.log (placeAbs S_fin p u.2) - (Φ (ξ_of u_c) p).2) := fun p => by
                    rw [sub_eq_add_neg, show -ξ_of u_c = (-1 : ℝ) • ξ_of u_c by simp, hΦ_add, hΦ_smul,
                        hΦ_ξ u (hA_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1) p]
                    ext <;> ring
                  simp_rw [this]; ring
                linarith)
              (fun u hu => by
                obtain ⟨w, hw, hwu⟩ : ∃ w ∈ B, w ≠ u := by
                  have hne_er : (B.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega)
                  rcases hne_er with ⟨w, hw⟩; exact ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw⟩
                have hdist : N (ξ_of w - ξ_of u) < 230 / 10000 := by
                  change ‖qmap w - qmap u‖ < 230 / 10000
                  calc ‖qmap w - qmap u‖ = ‖(qmap w - c) - (qmap u - c)‖ := by abel_nf
                    _ ≤ ‖qmap w - c‖ + ‖qmap u - c‖ := norm_sub_le _ _
                    _ < 115 / 10000 + 115 / 10000 := add_lt_add (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hu).2
                    _ = 230 / 10000 := by norm_num
                have huF := hA_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
                have hwF := hA_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
                have h1 := h2_le_ratio_add_log_two S_fin (hF' u huF).1 (hF' u huF).2.1
                  (hF' w hwF).1 (hF' w hwF).2.1 (hF' u huF).2.2.1 (hF' w hwF).2.2.1 hwu.symm
                  (hF'_unit u huF) (hF'_unit w hwF)
                have h2' := hh2_ratio_le_N u huF w hwF 1
                simp only [pow_one, Nat.cast_one, one_smul] at h2'
                linarith)
        _ = 120 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hC_nat : C.card ≤ 251 ^ r := by
      have h2' : (C.card : ℝ) ≤ (251 : ℝ) ^ r :=
        hC_card.trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : 1 + 2 * (14323 / 10000 : ℝ) / (115 / 10000) ≤ 251) _).trans
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 251) hfin_E'))
      exact_mod_cast h2'
    exact hT_le.trans (Nat.mul_le_mul_left 120 hC_nat)
  -- Shells 1–4: Mid1a, Mid1b, Mid2, Mid3
  have hS_m1a : (A.filter (fun u => 14323 / 10000 < N (ξ_of u) ∧ N (ξ_of u) ≤ 144 / 100)).card ≤ 252 ^ r :=
    hmid_shell (14323 / 10000) (144 / 100) (115 / 10000) 252 (by norm_num) (by norm_num)
      (by linarith [Real.log_two_lt_d9]) (by norm_num)
  have hS_m1b : (A.filter (fun u => 144 / 100 < N (ξ_of u) ∧ N (ξ_of u) ≤ 150 / 100)).card ≤ 225 ^ r :=
    hmid_shell (144 / 100) (150 / 100) (134 / 10000) 225 (by norm_num) (by norm_num)
      (by linarith [log_two_lt_06932]) (by norm_num)
  have hS_m2 : (A.filter (fun u => 150 / 100 < N (ξ_of u) ∧ N (ξ_of u) ≤ 170 / 100)).card ≤ 121 ^ r :=
    hmid_shell (150 / 100) (170 / 100) (284 / 10000) 121 (by norm_num) (by norm_num)
      (by linarith [log_two_lt_06932]) (by norm_num)
  have hS_m3 : (A.filter (fun u => 170 / 100 < N (ξ_of u) ∧ N (ξ_of u) ≤ 220 / 100)).card ≤ 58 ^ r :=
    hmid_shell (170 / 100) (220 / 100) (784 / 10000) 58 (by norm_num) (by norm_num)
      (by linarith [log_two_lt_06932]) (by norm_num)
  -- Shell 5: Large (`N > 2.20`) -> `≤ 26 * 65^r`!
  have hS_large : (A.filter (fun u => 220 / 100 < N (ξ_of u))).card ≤ 26 * 65 ^ r :=
    large_cone_bound S_fin hfin_E' A qmap (fun u => N (ξ_of u)) hnorm_qmap (fun _ _ => Or.inr trivial)
      (fun u hu => let h := hF' u (hA_sub hu); ⟨h.1, h.2.1, h.2.2.1, hF'_unit u (hA_sub hu)⟩)
      (fun u hu => hN_le_2h2 u (hA_sub hu))
      (fun u hu w hw n => hh2_ratio_le_N u (hA_sub hu) w (hA_sub hw) n)
      (fun u hu w hw hne => by rw [hnorm_sub]; exact h2_sep u hu w hw hne)
  -- 7. Combine all 6 shells + 2-to-1 bound + `final_count_le_pow`!
  have hA_cov : A ⊆
      A.filter (fun u => N (ξ_of u) ≤ 14323 / 10000) ∪
      A.filter (fun u => 14323 / 10000 < N (ξ_of u) ∧ N (ξ_of u) ≤ 144 / 100) ∪
      A.filter (fun u => 144 / 100 < N (ξ_of u) ∧ N (ξ_of u) ≤ 150 / 100) ∪
      A.filter (fun u => 150 / 100 < N (ξ_of u) ∧ N (ξ_of u) ≤ 170 / 100) ∪
      A.filter (fun u => 170 / 100 < N (ξ_of u) ∧ N (ξ_of u) ≤ 220 / 100) ∪
      A.filter (fun u => 220 / 100 < N (ξ_of u)) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h0 : N (ξ_of u) ≤ 14323 / 10000
    · left; left; left; left; left; exact ⟨hu, h0⟩
    by_cases h1 : N (ξ_of u) ≤ 144 / 100
    · left; left; left; left; right; exact ⟨hu, by linarith only [h0], h1⟩
    by_cases h2' : N (ξ_of u) ≤ 150 / 100
    · left; left; left; right; exact ⟨hu, by linarith only [h1], h2'⟩
    by_cases h3 : N (ξ_of u) ≤ 170 / 100
    · left; left; right; exact ⟨hu, by linarith only [h2'], h3⟩
    by_cases h4 : N (ξ_of u) ≤ 220 / 100
    · left; right; exact ⟨hu, by linarith only [h3], h4⟩
    · right; exact ⟨hu, by linarith only [h4]⟩
  have hA_le : A.card ≤ 120 * 251 ^ r + 252 ^ r + 225 ^ r + 121 ^ r + 58 ^ r + 26 * 65 ^ r := by
    calc A.card ≤ _ := Finset.card_le_card hA_cov
      _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _)) _)
      _ ≤ _ := by omega
  exact hF'_le_2A.trans ((Nat.mul_le_mul_left 2 hA_le).trans (final_count_le_pow r hr))

end Assembly

end BS1996

theorem OMA.solution : OMA.R_mo_507680_R1.H2 := by
  intro r g S
  by_cases hr : r = 0
  · subst hr
    have hS0 : S = ∅ := BS1996.card_zero_rank_eq_zero g
    rw [hS0]; simp
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
    have hfin_bound : ∀ F : Finset (ℝ × ℝ), (F : Set (ℝ × ℝ)) ⊆ S → F.card ≤ 2 ^ (8 * (r + 1)) := by
      intro F hF
      obtain ⟨K, _, _, a, b, F', hab, hcard, hF'⟩ := BS1996.specialize_to_number_field g F (fun p hp => hF hp)
      rw [← hcard]
      exact BS1996.main_number_field_bound hr1 a b hab F' hF'
    have hS_fin : S.Finite := by
      by_contra hinf
      obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 ^ (8 * (r + 1)) + 1)
      have := hfin_bound F hFS
      omega
    refine ⟨hS_fin, ?_⟩
    rw [Nat.card_eq_card_finite_toFinset hS_fin]
    exact hfin_bound hS_fin.toFinset (by simp)
