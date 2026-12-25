-- Credit: @longvvy
import OMAReductions.R_InscribedSquare_inscribed_rectangle_problem_R1

namespace OMA.P_InscribedSquare_inscribed_rectangle_problem_R1_H1

open Topology InscribedSquare
open scoped EuclideanGeometry

private lemma isRectangle_rotate {a b c d : ℝ²} {r : ℝ}
    (h : IsRectangle a b c d r) : IsRectangle b c d a r⁻¹ where
  diagonal_midpoints_eq := by
    rw [add_comm c a, ← h.diagonal_midpoints_eq]
  diagonal_lengths_eq := by
    rw [dist_comm c a, ← h.diagonal_lengths_eq]
  a_ne_b := h.b_ne_c
  b_ne_c := by
    intro hcd
    apply h.a_ne_b
    have hmid := h.diagonal_midpoints_eq
    rw [hcd] at hmid
    exact add_right_cancel hmid
  has_ratio := by
    have hcd_eq : dist c d = dist a b := by
      have hsub : c - d = b - a := by
        have hmid := h.diagonal_midpoints_eq
        calc
          c - d = (a + c) - a - d := by abel
          _ = (b + d) - a - d := by rw [hmid]
          _ = b - a := by abel
      rw [dist_eq_norm, hsub, ← dist_eq_norm, dist_comm]
    rw [hcd_eq, ← h.has_ratio, inv_div]

private lemma isRectangle_unscale {a b c d v : ℝ²} {s r : ℝ} (hs : 0 < s)
    (h : IsRectangle (s • (a - v)) (s • (b - v)) (s • (c - v)) (s • (d - v)) r) :
    IsRectangle a b c d r where
  diagonal_midpoints_eq := by
    have h1 := h.diagonal_midpoints_eq
    rw [← smul_add, ← smul_add] at h1
    have h2 : (a - v) + (c - v) = (b - v) + (d - v) := smul_right_injective ℝ² hs.ne' h1
    calc
      a + c = (a - v) + (c - v) + (v + v) := by abel
      _ = (b - v) + (d - v) + (v + v) := by rw [h2]
      _ = b + d := by abel
  diagonal_lengths_eq := by
    have h1 := h.diagonal_lengths_eq
    have hdist : ∀ x y : ℝ², dist (s • (x - v)) (s • (y - v)) = s * dist x y := fun x y => by
      rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs.le,
        ← dist_eq_norm]
    rw [hdist, hdist] at h1
    exact mul_left_cancel₀ hs.ne' h1
  a_ne_b := fun hab => h.a_ne_b (by rw [hab])
  b_ne_c := fun hbc => h.b_ne_c (by rw [hbc])
  has_ratio := by
    have h1 := h.has_ratio
    have hdist : ∀ x y : ℝ², dist (s • (x - v)) (s • (y - v)) = s * dist x y := fun x y => by
      rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs.le,
        ← dist_eq_norm]
    rw [hdist, hdist, mul_div_mul_left _ _ hs.ne'] at h1
    exact h1

private lemma circle_one_ne_neg_one : (1 : Circle) ≠ (-1 : Circle) := by
  intro h
  have hv : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg Subtype.val h
  norm_num at hv

end OMA.P_InscribedSquare_inscribed_rectangle_problem_R1_H1

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_rectangle_problem_R1.H1 := by
  open Topology InscribedSquare in
  open scoped EuclideanGeometry in
  intro hnorm γ hγ r hr
  set v : ℝ² := γ 1
  set L : ℝ := dist (γ 1) (γ (-1))
  have hL : 0 < L := dist_pos.mpr fun h =>
    OMA.P_InscribedSquare_inscribed_rectangle_problem_R1_H1.circle_one_ne_neg_one (hγ.injective h)
  have hLinv : 0 < L⁻¹ := inv_pos.mpr hL
  let φ : ℝ² ≃ₜ ℝ² := (Homeomorph.subRight v).trans (Homeomorph.smulOfNeZero L⁻¹ hLinv.ne')
  let γ' : Circle → ℝ² := fun t => L⁻¹ • (γ t - v)
  have hγ'_eq : γ' = φ ∘ γ := rfl
  have hγ' : IsEmbedding γ' := by
    rw [hγ'_eq]
    exact φ.isEmbedding.comp hγ
  have hγ'1 : γ' 1 = 0 := by
    simp [γ', v]
  have hγ'dist : dist (γ' 1) (γ' (-1)) = 1 := by
    rw [hγ'1, dist_zero_left]
    simp only [γ', v, norm_smul, Real.norm_of_nonneg hLinv.le, ← dist_eq_norm, dist_comm (γ (-1)) (γ 1)]
    exact inv_mul_cancel₀ hL.ne'
  by_cases hr1 : 1 ≤ r
  · obtain ⟨t₁, t₂, t₃, t₄, hrect⟩ := hnorm γ' hγ' hγ'1 hγ'dist r hr1
    exact ⟨t₁, t₂, t₃, t₄,
      OMA.P_InscribedSquare_inscribed_rectangle_problem_R1_H1.isRectangle_unscale hLinv hrect⟩
  · have hr_lt : r < 1 := not_le.mp hr1
    have hrinv : 1 ≤ r⁻¹ := one_le_inv₀ hr |>.mpr hr_lt.le
    obtain ⟨t₁, t₂, t₃, t₄, hrect⟩ := hnorm γ' hγ' hγ'1 hγ'dist r⁻¹ hrinv
    have hrect' := OMA.P_InscribedSquare_inscribed_rectangle_problem_R1_H1.isRectangle_unscale hLinv hrect
    have hrot := OMA.P_InscribedSquare_inscribed_rectangle_problem_R1_H1.isRectangle_rotate hrect'
    rw [inv_inv] at hrot
    exact ⟨t₂, t₃, t₄, t₁, hrot⟩
