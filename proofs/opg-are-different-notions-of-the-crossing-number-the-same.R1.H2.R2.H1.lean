-- Credit: @longvvy
import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2

/-!
# Eliminating a Repeated Crossing When One Edge Meets No Third Edge

Given a good drawing `F` of the twice-subdivided graph `K`, suppose edges `a` and `b`
cross at two distinct interior points `z ≠ w`, share no endpoints, and `a` crosses no
third edge. We construct a good drawing `E` of `K` with `E.crossingPairs.ncard ≤ F.crossingPairs.ncard`
and `E.crossings.ncard < F.crossings.ncard` without invoking the Jordan Curve Theorem:

1. Isolate the crossing window `[s₁, s₂]` on `a` and `[t₁, t₂]` on `b`, and pick collars
   `0 < s₀ < s₁ < s₂ < s₃ < 1` and `0 < t₁' < t₁ < t₂ < t₂' < 1` so that
   `K_conn = β([t₁', t₁]) ∪ α([s₁, s₂]) ∪ β([t₂, t₂'])` avoids all other edges, vertices,
   and `α([0, s₀]) ∪ α([s₃, 1])`.
2. Replace `α([s₀, s₃])` by a simple polygonal path `P_a` (trimmed via first/last contact
   with `α([0, s₀])` and `α([s₃, 1])`), staying disjoint from other edges, vertices, and
   `β([0, t₁']) ∪ β([t₂', 1])`.
3. Connect `β(t₁')` to `β(t₂')` by a simple polygonal path `P_b` in the open complement of
   other edges, vertices, and `α([0, u₁]) ∪ α([u₂, 1])` (trimmed against `β([0, t₁'])`
   and `β([t₂', 1])`).
4. If `|P_a ∩ P_b| ≥ 2`, take the first and last contacts `q₁ ≠ q₂` along `P_b`, subdivide
   `P_a` at `q₁, q₂`, and replace the middle of `P_b` by a tiny parallel miter-offset along
   `P_a` from `q₁` to `q₂` (plus a single straight transverse bridge through `q₂` if `P_b`
   leaves on the opposite side), then loop-erase to a simple polyline `P_b'` meeting `P_a`
   in at most `{q₂}`.
-/

open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2
open Set

namespace RepeatedCrossingReroute

/-! ### Part 1: Elementary 2D Geometry, Rotations, Miters, and Rays -/

private abbrev mkP (x y : ℝ) : P := WithLp.toLp 2 ![x, y]

private def rot90 (v : P) : P := mkP (-v 1) (v 0)

private lemma inner_eq (u v : P) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

private lemma norm_sq_eq (u : P) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma rot90_apply_zero (v : P) : rot90 v 0 = -v 1 := rfl
private lemma rot90_apply_one (v : P) : rot90 v 1 = v 0 := rfl

private lemma rot90_add (u v : P) : rot90 (u + v) = rot90 u + rot90 v := by
  ext i; fin_cases i <;> (simp [rot90, mkP]; try ring)

private lemma rot90_smul (c : ℝ) (u : P) : rot90 (c • u) = c • rot90 u := by
  ext i; fin_cases i <;> simp [rot90, mkP]

private lemma rot90_neg (u : P) : rot90 (-u) = -rot90 u := by
  ext i; fin_cases i <;> simp [rot90, mkP]

private lemma rot90_rot90 (u : P) : rot90 (rot90 u) = -u := by
  ext i; fin_cases i <;> simp [rot90, mkP]

private lemma inner_rot90_self (u : P) : inner ℝ (rot90 u) u = 0 := by
  rw [inner_eq]; simp [rot90]; ring

private lemma inner_self_rot90 (u : P) : inner ℝ u (rot90 u) = 0 := by
  rw [inner_eq]; simp [rot90]; ring

private lemma inner_rot90_left (u v : P) : inner ℝ (rot90 u) v = -inner ℝ u (rot90 v) := by
  rw [inner_eq, inner_eq]; simp [rot90]

private lemma inner_rot90_right (u v : P) : inner ℝ u (rot90 v) = -inner ℝ v (rot90 u) := by
  rw [inner_eq, inner_eq]; simp [rot90]; ring

private lemma inner_rot90_rot90 (u v : P) : inner ℝ (rot90 u) (rot90 v) = inner ℝ u v := by
  rw [inner_eq, inner_eq]; simp [rot90]; ring

private lemma norm_rot90 (u : P) : ‖rot90 u‖ = ‖u‖ := by
  have hsq : ‖rot90 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]; simp [rot90]; ring
  nlinarith [norm_nonneg (rot90 u), norm_nonneg u]

private lemma inner_eq_zero_of_ortho_2d {u v : P} (hu : ‖u‖ = 1)
    (h : inner ℝ v (rot90 u) = 0) : v = (inner ℝ v u) • u := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_eq u; rw [hu] at this; linarith
  rw [inner_eq] at h
  simp only [rot90_apply_zero, rot90_apply_one] at h
  ext i; fin_cases i
  · change v 0 = (inner ℝ v u) * u 0
    rw [inner_eq]; linear_combination -v 0 * h1 - u 1 * h
  · change v 1 = (inner ℝ v u) * u 1
    rw [inner_eq]; linear_combination -v 1 * h1 + u 0 * h

private lemma ortho_decomp_2d {b v : P} (hb : b ≠ 0) (h : inner ℝ v b = 0) :
    ∃ c : ℝ, v = c • rot90 b := by
  have hpos : 0 < b 0 ^ 2 + b 1 ^ 2 := by
    have hbp : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hsq := norm_sq_eq b
    nlinarith
  refine ⟨(inner ℝ v (rot90 b)) / (b 0 ^ 2 + b 1 ^ 2), ?_⟩
  rw [inner_eq] at h
  ext i; fin_cases i
  · change v 0 = (inner ℝ v (rot90 b) / (b 0 ^ 2 + b 1 ^ 2)) * (-b 1)
    rw [inner_eq]; simp only [rot90_apply_zero, rot90_apply_one]
    field_simp [hpos.ne']; linear_combination b 0 * h
  · change v 1 = (inner ℝ v (rot90 b) / (b 0 ^ 2 + b 1 ^ 2)) * (b 0)
    rw [inner_eq]; simp only [rot90_apply_zero, rot90_apply_one]
    field_simp [hpos.ne']; linear_combination b 1 * h

private lemma one_add_inner_pos {u v : P} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ -v) :
    0 < 1 + inner ℝ u v := by
  have hne0 : u + v ≠ 0 := by
    intro h
    apply hne
    exact eq_neg_of_add_eq_zero_left h
  have hpos : 0 < ‖u + v‖ ^ 2 := by
    have := norm_pos_iff.mpr hne0
    positivity
  have hexp : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := by
    rw [norm_add_sq_real]
  rw [hu, hv] at hexp
  linarith

private noncomputable def unitVec (p q : P) : P := (‖q - p‖)⁻¹ • (q - p)

private lemma norm_unitVec {p q : P} (h : p ≠ q) : ‖unitVec p q‖ = 1 := by
  have hne : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [unitVec, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hne]

private lemma sub_eq_norm_smul_unitVec (p q : P) : q - p = ‖q - p‖ • unitVec p q := by
  by_cases h : p = q
  · subst h; simp [unitVec]
  · have hne : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
    rw [unitVec, smul_smul, mul_inv_cancel₀ hne, one_smul]

private lemma div_norm_smul_sub (r : ℝ) (p q : P) :
    (r / ‖q - p‖) • (q - p) = r • unitVec p q := by
  rw [unitVec, smul_smul, div_eq_mul_inv]

private noncomputable def miter (σ : ℝ) (u₁ u₂ : P) : P :=
  (σ / (1 + inner ℝ u₁ u₂)) • (rot90 u₁ + rot90 u₂)

private lemma inner_miter_left {σ : ℝ} {u₁ u₂ : P} (hσ : σ = 1 ∨ σ = -1)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ ≠ -u₂) :
    inner ℝ (miter σ u₁ u₂) (σ • rot90 u₁) = 1 := by
  have hd : 0 < 1 + inner ℝ u₁ u₂ := one_add_inner_pos hu₁ hu₂ hne
  rw [miter, inner_smul_left, inner_smul_right, inner_add_left,
    inner_rot90_rot90, inner_rot90_rot90, real_inner_self_eq_norm_sq, hu₁, one_pow,
    real_inner_comm u₂ u₁]
  simp only [conj_trivial]
  have hd' : 1 + inner ℝ u₂ u₁ ≠ 0 := by rw [real_inner_comm]; exact hd.ne'
  rcases hσ with rfl | rfl <;> field_simp [hd']

private lemma convex_comb_ne_zero_of_pos {lam a b : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : (1 - lam) * a + lam * b ≠ 0 := by
  by_cases h : lam = 0
  · subst h; linarith
  · have hpos : 0 < lam := lt_of_le_of_ne h0 (Ne.symm h)
    nlinarith

private lemma convex_comb_ne_zero_of_neg {lam a b : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ha : a < 0) (hb : b < 0) : (1 - lam) * a + lam * b ≠ 0 := by
  by_cases h : lam = 0
  · subst h; linarith
  · have hpos : 0 < lam := lt_of_le_of_ne h0 (Ne.symm h)
    nlinarith

private lemma inner_miter_right {σ : ℝ} {u₁ u₂ : P} (hσ : σ = 1 ∨ σ = -1)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hne : u₁ ≠ -u₂) :
    inner ℝ (miter σ u₁ u₂) (σ • rot90 u₂) = 1 := by
  have hd : 0 < 1 + inner ℝ u₁ u₂ := one_add_inner_pos hu₁ hu₂ hne
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [miter, inner_smul_left, inner_smul_right, inner_add_left,
    inner_rot90_rot90, inner_rot90_rot90, real_inner_self_eq_norm_sq, hu₂, one_pow]
  simp only [conj_trivial]
  field_simp [hd.ne']
  nlinarith

private lemma miter_eq_smul_rot_sum (σ : ℝ) (u₁ u₂ : P) :
    miter σ u₁ u₂ = (σ / (1 + inner ℝ u₁ u₂)) • rot90 (u₁ + u₂) := by
  rw [miter, rot90_add]

private lemma mem_segment_iff {x y p : P} :
    p ∈ segment ℝ x y ↔ ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ p = (1 - t) • x + t • y := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
    have : a = 1 - b := by linarith
    rw [this]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩

/-- Two-ray complement connector lemma: given incoming/outgoing unit directions `u_in, u_out`
with `u_in ≠ -u_out`, any nonzero vector `v` avoiding the two rays `{-t u_in | t ≥ 0}` and
`{t u_out | t ≥ 0}` lies on one side `σ ∈ {1, -1}` such that the straight segment from
`ρ • v` to `η • miter σ u_in u_out` avoids both rays for ALL `ρ > 0, η > 0`. -/
private lemma ray_connector {u_in u_out v : P}
    (hin : ‖u_in‖ = 1) (hout : ‖u_out‖ = 1) (hne : u_in ≠ -u_out) (hv0 : v ≠ 0)
    (hnot_in : ∀ t : ℝ, 0 ≤ t → v ≠ (-t) • u_in)
    (hnot_out : ∀ t : ℝ, 0 ≤ t → v ≠ t • u_out) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ ρ η : ℝ, 0 < ρ → 0 < η →
        ∀ p ∈ segment ℝ (ρ • v) (η • miter σ u_in u_out),
          (∀ t : ℝ, 0 ≤ t → p ≠ (-t) • u_in) ∧ (∀ t : ℝ, 0 ≤ t → p ≠ t • u_out) := by
  have hd : 0 < 1 + inner ℝ u_in u_out := one_add_inner_pos hin hout hne
  let b := u_in + u_out
  have hb_in : inner ℝ u_in b = 1 + inner ℝ u_in u_out := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hin, one_pow]
  have hb_out : inner ℝ u_out b = 1 + inner ℝ u_in u_out := by
    rw [inner_add_right, real_inner_self_eq_norm_sq, hout, one_pow, real_inner_comm]
    ring
  have hb_m : ∀ σ : ℝ, inner ℝ (miter σ u_in u_out) b = 0 := by
    intro σ
    rw [miter_eq_smul_rot_sum, inner_smul_left, inner_rot90_self, mul_zero]
  have hnin_m : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → inner ℝ (miter σ u_in u_out) (rot90 u_in) = σ := by
    intro σ hσ
    have h1 := inner_miter_left hσ hin hout hne
    rw [inner_smul_right] at h1
    rcases hσ with rfl | rfl <;> linarith
  have hnout_m : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → inner ℝ (miter σ u_in u_out) (rot90 u_out) = σ := by
    intro σ hσ
    have h1 := inner_miter_right hσ hin hout hne
    rw [inner_smul_right] at h1
    rcases hσ with rfl | rfl <;> linarith
  -- Split on the sign of `inner ℝ v b`
  rcases lt_trichotomy (inner ℝ v b) 0 with hlt | heq | hgt
  · -- Case 1: `inner v b < 0`; then `inner v (rot90 u_in) ≠ 0`
    have hni_ne : inner ℝ v (rot90 u_in) ≠ 0 := by
      intro h0
      have hv_eq := inner_eq_zero_of_ortho_2d hin h0
      have hdot : inner ℝ v b = inner ℝ v u_in * (1 + inner ℝ u_in u_out) := by
        conv_lhs => rw [hv_eq]
        rw [inner_smul_left, hb_in]; simp
      have hneg : inner ℝ v u_in < 0 := by nlinarith
      exact hnot_in (-inner ℝ v u_in) (by linarith) (by rw [neg_neg]; exact hv_eq)
    rcases lt_or_gt_of_ne hni_ne with hni | hni
    · refine ⟨-1, Or.inr rfl, fun ρ η hρ hη p hp => ?_⟩
      obtain ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩ := mem_segment_iff.mp hp
      constructor
      · intro t _ heq'
        have hi := congrArg (fun x => inner ℝ x (rot90 u_in)) heq'
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_left, hnin_m (-1) (Or.inr rfl), inner_self_rot90] at hi
        simp only [conj_trivial, mul_zero] at hi
        have hterm : ρ * inner ℝ v (rot90 u_in) < 0 := mul_neg_of_pos_of_neg hρ hni
        exact convex_comb_ne_zero_of_neg hlam0 hlam1 hterm (by linarith) hi
      · intro t ht heq'
        by_cases h1 : lam = 1
        · subst h1
          have hi := congrArg (fun x => inner ℝ x (rot90 u_out)) heq'
          simp only [sub_self, zero_smul, zero_add, one_smul] at hi
          rw [inner_smul_left, inner_smul_left, hnout_m (-1) (Or.inr rfl), inner_self_rot90] at hi
          simp only [conj_trivial, mul_zero] at hi
          linarith
        · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 h1
          have hi := congrArg (fun x => inner ℝ x b) heq'
          rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
            inner_smul_left, hb_m (-1), hb_out] at hi
          simp only [conj_trivial, mul_zero, add_zero] at hi
          have hpos1 : 0 < (1 - lam) * ρ := mul_pos (sub_pos.mpr hlam_lt) hρ
          nlinarith [mul_nonneg ht hd.le]
    · refine ⟨1, Or.inl rfl, fun ρ η hρ hη p hp => ?_⟩
      obtain ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩ := mem_segment_iff.mp hp
      constructor
      · intro t _ heq'
        have hi := congrArg (fun x => inner ℝ x (rot90 u_in)) heq'
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_left, hnin_m 1 (Or.inl rfl), inner_self_rot90] at hi
        simp only [conj_trivial, mul_zero] at hi
        have hterm : 0 < ρ * inner ℝ v (rot90 u_in) := mul_pos hρ hni
        exact convex_comb_ne_zero_of_pos hlam0 hlam1 hterm (by linarith) hi
      · intro t ht heq'
        by_cases h1 : lam = 1
        · subst h1
          have hi := congrArg (fun x => inner ℝ x (rot90 u_out)) heq'
          simp only [sub_self, zero_smul, zero_add, one_smul] at hi
          rw [inner_smul_left, inner_smul_left, hnout_m 1 (Or.inl rfl), inner_self_rot90] at hi
          simp only [conj_trivial, mul_zero] at hi
          linarith
        · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 h1
          have hi := congrArg (fun x => inner ℝ x b) heq'
          rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
            inner_smul_left, hb_m 1, hb_out] at hi
          simp only [conj_trivial, mul_zero, add_zero] at hi
          have hpos1 : 0 < (1 - lam) * ρ := mul_pos (sub_pos.mpr hlam_lt) hρ
          nlinarith [mul_nonneg ht hd.le]
  · -- Case 2: `inner v b = 0`, so `v = c • rot90 b` with `c ≠ 0`
    have hb0 : b ≠ 0 := by
      intro h0
      exact hne (eq_neg_of_add_eq_zero_left h0)
    obtain ⟨c, rfl⟩ := ortho_decomp_2d hb0 heq
    have hc0 : c ≠ 0 := by
      intro h0; subst h0; simp at hv0
    have hrot_in : inner ℝ (rot90 b) (rot90 u_in) = 1 + inner ℝ u_in u_out := by
      rw [inner_rot90_rot90, real_inner_comm, hb_in]
    have hrot_out : inner ℝ (rot90 b) (rot90 u_out) = 1 + inner ℝ u_in u_out := by
      rw [inner_rot90_rot90, real_inner_comm, hb_out]
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · refine ⟨-1, Or.inr rfl, fun ρ η hρ hη p hp => ?_⟩
      obtain ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩ := mem_segment_iff.mp hp
      have hterm : ρ * (c * (1 + inner ℝ u_in u_out)) < 0 :=
        mul_neg_of_pos_of_neg hρ (mul_neg_of_neg_of_pos hc hd)
      constructor
      · intro t _ heq'
        have hi := congrArg (fun x => inner ℝ x (rot90 u_in)) heq'
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_left, hrot_in, hnin_m (-1) (Or.inr rfl), inner_self_rot90] at hi
        simp only [conj_trivial, mul_zero] at hi
        exact convex_comb_ne_zero_of_neg hlam0 hlam1 hterm (by linarith) hi
      · intro t _ heq'
        have hi := congrArg (fun x => inner ℝ x (rot90 u_out)) heq'
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_left, hrot_out, hnout_m (-1) (Or.inr rfl), inner_self_rot90] at hi
        simp only [conj_trivial, mul_zero] at hi
        exact convex_comb_ne_zero_of_neg hlam0 hlam1 hterm (by linarith) hi
    · refine ⟨1, Or.inl rfl, fun ρ η hρ hη p hp => ?_⟩
      obtain ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩ := mem_segment_iff.mp hp
      have hterm : 0 < ρ * (c * (1 + inner ℝ u_in u_out)) :=
        mul_pos hρ (mul_pos hc hd)
      constructor
      · intro t _ heq'
        have hi := congrArg (fun x => inner ℝ x (rot90 u_in)) heq'
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_left, hrot_in, hnin_m 1 (Or.inl rfl), inner_self_rot90] at hi
        simp only [conj_trivial, mul_zero] at hi
        exact convex_comb_ne_zero_of_pos hlam0 hlam1 hterm (by linarith) hi
      · intro t _ heq'
        have hi := congrArg (fun x => inner ℝ x (rot90 u_out)) heq'
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_left, hrot_out, hnout_m 1 (Or.inl rfl), inner_self_rot90] at hi
        simp only [conj_trivial, mul_zero] at hi
        exact convex_comb_ne_zero_of_pos hlam0 hlam1 hterm (by linarith) hi
  · -- Case 3: `inner v b > 0`; then `inner v (rot90 u_out) ≠ 0`
    have hno_ne : inner ℝ v (rot90 u_out) ≠ 0 := by
      intro h0
      have hv_eq := inner_eq_zero_of_ortho_2d hout h0
      have hdot : inner ℝ v b = inner ℝ v u_out * (1 + inner ℝ u_in u_out) := by
        conv_lhs => rw [hv_eq]
        rw [inner_smul_left, hb_out]; simp
      have hpos' : 0 < inner ℝ v u_out := by nlinarith
      exact hnot_out (inner ℝ v u_out) hpos'.le hv_eq
    rcases lt_or_gt_of_ne hno_ne with hno | hno
    · refine ⟨-1, Or.inr rfl, fun ρ η hρ hη p hp => ?_⟩
      obtain ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩ := mem_segment_iff.mp hp
      constructor
      · intro t ht heq'
        by_cases h1 : lam = 1
        · subst h1
          have hi := congrArg (fun x => inner ℝ x (rot90 u_in)) heq'
          simp only [sub_self, zero_smul, zero_add, one_smul] at hi
          rw [inner_smul_left, inner_smul_left, hnin_m (-1) (Or.inr rfl), inner_self_rot90] at hi
          simp only [conj_trivial, mul_zero] at hi
          linarith
        · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 h1
          have hi := congrArg (fun x => inner ℝ x b) heq'
          rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
            inner_smul_left, hb_m (-1), hb_in] at hi
          simp only [conj_trivial, mul_zero, add_zero] at hi
          have hpos1 : 0 < (1 - lam) * ρ := mul_pos (sub_pos.mpr hlam_lt) hρ
          nlinarith [mul_nonneg ht hd.le]
      · intro t _ heq'
        have hi := congrArg (fun x => inner ℝ x (rot90 u_out)) heq'
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_left, hnout_m (-1) (Or.inr rfl), inner_self_rot90] at hi
        simp only [conj_trivial, mul_zero] at hi
        have hterm : ρ * inner ℝ v (rot90 u_out) < 0 := mul_neg_of_pos_of_neg hρ hno
        exact convex_comb_ne_zero_of_neg hlam0 hlam1 hterm (by linarith) hi
    · refine ⟨1, Or.inl rfl, fun ρ η hρ hη p hp => ?_⟩
      obtain ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩ := mem_segment_iff.mp hp
      constructor
      · intro t ht heq'
        by_cases h1 : lam = 1
        · subst h1
          have hi := congrArg (fun x => inner ℝ x (rot90 u_in)) heq'
          simp only [sub_self, zero_smul, zero_add, one_smul] at hi
          rw [inner_smul_left, inner_smul_left, hnin_m 1 (Or.inl rfl), inner_self_rot90] at hi
          simp only [conj_trivial, mul_zero] at hi
          linarith
        · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 h1
          have hi := congrArg (fun x => inner ℝ x b) heq'
          rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
            inner_smul_left, hb_m 1, hb_in] at hi
          simp only [conj_trivial, mul_zero, add_zero] at hi
          have hpos1 : 0 < (1 - lam) * ρ := mul_pos (sub_pos.mpr hlam_lt) hρ
          nlinarith [mul_nonneg ht hd.le]
      · intro t _ heq'
        have hi := congrArg (fun x => inner ℝ x (rot90 u_out)) heq'
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_left, hnout_m 1 (Or.inl rfl), inner_self_rot90] at hi
        simp only [conj_trivial, mul_zero] at hi
        have hterm : 0 < ρ * inner ℝ v (rot90 u_out) := mul_pos hρ hno
        exact convex_comb_ne_zero_of_pos hlam0 hlam1 hterm (by linarith) hi

/-- The straight bridge from `η • miter σ u_in u_out` to `η • miter (-σ) u_in u_out`
meets the two rays ONLY at the origin `0`. -/
private lemma miter_bridge_meets_rays_only_zero {σ : ℝ} {u_in u_out : P}
    (hσ : σ = 1 ∨ σ = -1) (hin : ‖u_in‖ = 1) (hout : ‖u_out‖ = 1) (hne : u_in ≠ -u_out)
    {η : ℝ} (_hη : 0 < η) {p : P}
    (hp : p ∈ segment ℝ (η • miter σ u_in u_out) (η • miter (-σ) u_in u_out))
    (hray : (∃ t : ℝ, 0 ≤ t ∧ p = (-t) • u_in) ∨ (∃ t : ℝ, 0 ≤ t ∧ p = t • u_out)) :
    p = 0 := by
  have hm_neg : miter (-σ) u_in u_out = -miter σ u_in u_out := by
    rw [miter, miter, neg_div, neg_smul]
  obtain ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩ := mem_segment_iff.mp hp
  rw [hm_neg, smul_neg] at hray ⊢
  have hcomb : (1 - lam) • (η • miter σ u_in u_out) + lam • -(η • miter σ u_in u_out) =
      ((1 - 2 * lam) * η) • miter σ u_in u_out := by
    rw [smul_neg, ← sub_eq_add_neg, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
  rw [hcomb] at hray ⊢
  have hcoef : (1 - 2 * lam) * η = 0 := by
    rcases hray with ⟨t, _, heq⟩ | ⟨t, _, heq⟩
    · have hi := congrArg (fun x => inner ℝ x (σ • rot90 u_in)) heq
      rw [inner_smul_left, inner_miter_left hσ hin hout hne, inner_smul_left, inner_smul_right,
        inner_self_rot90] at hi
      simp only [conj_trivial, mul_one, mul_zero] at hi
      exact hi
    · have hi := congrArg (fun x => inner ℝ x (σ • rot90 u_out)) heq
      rw [inner_smul_left, inner_miter_right hσ hin hout hne, inner_smul_left, inner_smul_right,
        inner_self_rot90] at hi
      simp only [conj_trivial, mul_one, mul_zero] at hi
      exact hi
  rw [hcoef, zero_smul]

/-- Offset segment disjointness: for an edge `[p, q]` of length `L > 0` with unit direction `u`,
adjacent incoming/outgoing unit directions `u_prev ≠ -u`, `u ≠ -u_next`, and `η > 0` small enough
that `η * (‖m₀‖ + ‖m₁‖) < L`, the offset segment `[p + η • m₀, q + η • m₁]` is disjoint from
the line through `p, q` and from both adjacent rays `{p - t u_prev | t ≥ 0}` and
`{q + t u_next | t ≥ 0}`. -/
private lemma offset_seg_disjoint_local {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {p q u_prev u_next : P} (hpq : p ≠ q)
    (hprev : ‖u_prev‖ = 1) (hnext : ‖u_next‖ = 1)
    (hne_prev : u_prev ≠ -unitVec p q) (hne_next : unitVec p q ≠ -u_next)
    {η : ℝ} (hη : 0 < η)
    (hη_small : η * (‖miter σ u_prev (unitVec p q)‖ + ‖miter σ (unitVec p q) u_next‖) < ‖q - p‖) :
    let u := unitVec p q
    let m₀ := miter σ u_prev u
    let m₁ := miter σ u u_next
    ∀ x ∈ segment ℝ (p + η • m₀) (q + η • m₁),
      x ∉ segment ℝ p q ∧
      (∀ t : ℝ, 0 ≤ t → x ≠ p - t • u_prev) ∧
      (∀ t : ℝ, 0 ≤ t → x ≠ q + t • u_next) := by
  intro u m₀ m₁ x hx
  have hu : ‖u‖ = 1 := norm_unitVec hpq
  have hqp : q - p = ‖q - p‖ • u := sub_eq_norm_smul_unitVec p q
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let n := σ • rot90 u
  let n_prev := σ • rot90 u_prev
  let n_next := σ • rot90 u_next
  have hm₀_n : inner ℝ m₀ n = 1 := inner_miter_right hσ hprev hu hne_prev
  have hm₀_prev : inner ℝ m₀ n_prev = 1 := inner_miter_left hσ hprev hu hne_prev
  have hm₁_n : inner ℝ m₁ n = 1 := inner_miter_left hσ hu hnext hne_next
  have hm₁_next : inner ℝ m₁ n_next = 1 := inner_miter_right hσ hu hnext hne_next
  have hu_n : inner ℝ u n = 0 := by rw [inner_smul_right, inner_self_rot90, mul_zero]
  have hqp_n : inner ℝ (q - p) n = 0 := by rw [hqp, inner_smul_left, hu_n, mul_zero]
  obtain ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩ := mem_segment_iff.mp hx
  -- Signed normal coordinate of x relative to p is η
  have hx_n : inner ℝ (((1 - lam) • (p + η • m₀) + lam • (q + η • m₁)) - p) n = η := by
    have hdiff : ((1 - lam) • (p + η • m₀) + lam • (q + η • m₁)) - p =
        lam • (q - p) + ((1 - lam) * η) • m₀ + (lam * η) • m₁ := by
      module
    rw [hdiff, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      hqp_n, hm₀_n, hm₁_n]
    simp only [conj_trivial, mul_zero, zero_add, mul_one]
    ring
  -- Along-u displacement of (q + η m₁) - (p + η m₀) is positive!
  have hdelta_eq : (q + η • m₁) - (p + η • m₀) =
      (‖q - p‖ + η * inner ℝ (m₁ - m₀) u) • u := by
    have hperp : inner ℝ ((q + η • m₁) - (p + η • m₀)) (rot90 u) = 0 := by
      have h1 : (q + η • m₁) - (p + η • m₀) = (q - p) + η • m₁ - η • m₀ := by abel
      rw [h1, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
      have hqp_r : inner ℝ (q - p) (rot90 u) = 0 := by
        rw [hqp, inner_smul_left, inner_self_rot90, mul_zero]
      have hm₀_r : inner ℝ m₀ (rot90 u) = σ := by
        have := hm₀_n; rw [inner_smul_right] at this; rcases hσ with rfl | rfl <;> linarith
      have hm₁_r : inner ℝ m₁ (rot90 u) = σ := by
        have := hm₁_n; rw [inner_smul_right] at this; rcases hσ with rfl | rfl <;> linarith
      rw [hqp_r, hm₀_r, hm₁_r]; simp
    have hproj := inner_eq_zero_of_ortho_2d hu hperp
    have hdot : inner ℝ ((q + η • m₁) - (p + η • m₀)) u =
        ‖q - p‖ + η * inner ℝ (m₁ - m₀) u := by
      have h1 : (q + η • m₁) - (p + η • m₀) = (q - p) + η • (m₁ - m₀) := by module
      have hqp_u : inner ℝ (q - p) u = ‖q - p‖ := by
        conv_lhs => rw [hqp]
        rw [inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp
      rw [h1, inner_add_left, inner_smul_left, hqp_u]; simp
    rw [hdot] at hproj
    exact hproj
  have hLpos : 0 < ‖q - p‖ + η * inner ℝ (m₁ - m₀) u := by
    have hcs : |inner ℝ (m₁ - m₀) u| ≤ ‖m₁ - m₀‖ * ‖u‖ := abs_real_inner_le_norm _ _
    rw [hu, mul_one] at hcs
    have htri : ‖m₁ - m₀‖ ≤ ‖m₁‖ + ‖m₀‖ := norm_sub_le m₁ m₀
    have hle : -(‖m₀‖ + ‖m₁‖) ≤ inner ℝ (m₁ - m₀) u := by
      have := neg_abs_le (inner ℝ (m₁ - m₀) u); linarith
    nlinarith
  have hdisp_from_p : ((1 - lam) • (p + η • m₀) + lam • (q + η • m₁)) - p =
      η • m₀ + (lam * (‖q - p‖ + η * inner ℝ (m₁ - m₀) u)) • u := by
    have h1 : ((1 - lam) • (p + η • m₀) + lam • (q + η • m₁)) - p =
        η • m₀ + lam • ((q + η • m₁) - (p + η • m₀)) := by module
    rw [h1, hdelta_eq, smul_smul]
  have hdisp_from_q : ((1 - lam) • (p + η • m₀) + lam • (q + η • m₁)) - q =
      η • m₁ - ((1 - lam) * (‖q - p‖ + η * inner ℝ (m₁ - m₀) u)) • u := by
    have h1 : ((1 - lam) • (p + η • m₀) + lam • (q + η • m₁)) - q =
        η • m₁ - (1 - lam) • ((q + η • m₁) - (p + η • m₀)) := by module
    rw [h1, hdelta_eq, smul_smul]
  refine ⟨?_, ?_, ?_⟩
  · -- Disjoint from `segment ℝ p q`
    intro hseg
    obtain ⟨t, _, ht⟩ := mem_segment_iff.mp hseg
    have hd1 : ((1 - t) • p + t • q) - p = t • (q - p) := by module
    have hi := congrArg (fun z => inner ℝ (z - p) n) ht
    rw [hx_n, hd1, inner_smul_left, hqp_n, mul_zero] at hi
    linarith
  · -- Disjoint from `{p - t u_prev | t ≥ 0}`
    intro t ht heq
    have hsub : ((1 - lam) • (p + η • m₀) + lam • (q + η • m₁)) - p = (-t) • u_prev := by
      rw [heq]; module
    have hs_nonneg : 0 ≤ lam * (‖q - p‖ + η * inner ℝ (m₁ - m₀) u) :=
      mul_nonneg hlam0 hLpos.le
    by_cases hsign : 0 ≤ inner ℝ u n_prev
    · have hu_prev_n : inner ℝ u_prev n_prev = 0 := by
        dsimp only [n_prev]; rw [inner_smul_right, inner_self_rot90, mul_zero]
      have hi := congrArg (fun z => inner ℝ z n_prev) (hdisp_from_p.symm.trans hsub)
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, hm₀_prev, hu_prev_n] at hi
      simp only [conj_trivial, mul_one, mul_zero] at hi
      nlinarith
    · push Not at hsign
      have hskew : inner ℝ u_prev n = -inner ℝ u n_prev := by
        dsimp only [n, n_prev]
        rw [inner_smul_right, inner_smul_right, inner_rot90_right]
        ring
      have hi := congrArg (fun z => inner ℝ z n) hsub
      rw [hx_n, inner_smul_left, hskew] at hi
      simp only [conj_trivial] at hi
      nlinarith
  · -- Disjoint from `{q + t u_next | t ≥ 0}`
    intro t ht heq
    have hsub : ((1 - lam) • (p + η • m₀) + lam • (q + η • m₁)) - q = t • u_next := by
      rw [heq]; module
    have hx_nq : inner ℝ (((1 - lam) • (p + η • m₀) + lam • (q + η • m₁)) - q) n = η := by
      have h1 : (((1 - lam) • (p + η • m₀) + lam • (q + η • m₁)) - q) =
          (((1 - lam) • (p + η • m₀) + lam • (q + η • m₁)) - p) - (q - p) := by abel
      rw [h1, inner_sub_left, hx_n, hqp_n, sub_zero]
    have hs'_nonneg : 0 ≤ (1 - lam) * (‖q - p‖ + η * inner ℝ (m₁ - m₀) u) :=
      mul_nonneg (sub_nonneg.mpr hlam1) hLpos.le
    by_cases hsign : inner ℝ u_next n ≤ 0
    · have hi := congrArg (fun z => inner ℝ z n) hsub
      rw [hx_nq, inner_smul_left] at hi
      simp only [conj_trivial] at hi
      nlinarith
    · push Not at hsign
      have hskew : inner ℝ u n_next = -inner ℝ u_next n := by
        dsimp only [n, n_next]
        rw [inner_smul_right, inner_smul_right, inner_rot90_right]
        ring
      have hu_next_n : inner ℝ u_next n_next = 0 := by
        dsimp only [n_next]; rw [inner_smul_right, inner_self_rot90, mul_zero]
      have hi := congrArg (fun z => inner ℝ z n_next) (hdisp_from_q.symm.trans hsub)
      rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left, hm₁_next,
        hskew, hu_next_n] at hi
      simp only [conj_trivial, mul_one, mul_zero] at hi
      nlinarith

/-! ### Part 2: Segment Paths, Simple Polylines, Subdivision, and Loop-Erasure -/

private def segPath (x y : P) : Path x y where
  toFun t := (1 - (t : ℝ)) • x + (t : ℝ) • y
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma segPath_range (x y : P) : Set.range (segPath x y) = segment ℝ x y := by
  ext p
  rw [mem_segment_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(t : ℝ), ⟨unitInterval.nonneg t, unitInterval.le_one t⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

private lemma segPath_inj {x y : P} (h : x ≠ y) : Function.Injective (segPath x y) := by
  intro s t hst
  have h1 : ((s : ℝ) - (t : ℝ)) • (y - x) = 0 := by
    have : (1 - (s : ℝ)) • x + (s : ℝ) • y - ((1 - (t : ℝ)) • x + (t : ℝ) • y) = 0 :=
      sub_eq_zero.mpr hst
    convert this using 1; module
  rcases smul_eq_zero.mp h1 with hst' | hxy
  · exact Subtype.ext (sub_eq_zero.mp hst')
  · exact (h (sub_eq_zero.mp hxy).symm).elim

private lemma seg_subsegment_left {x y p : P} (hp : p ∈ segment ℝ x y) :
    segment ℝ x p ⊆ segment ℝ x y :=
  (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hp

private lemma seg_subsegment_right {x y p : P} (hp : p ∈ segment ℝ x y) :
    segment ℝ p y ⊆ segment ℝ x y :=
  (convex_segment x y).segment_subset hp (right_mem_segment ℝ x y)

private lemma seg_split_inter {x y p : P} (hxy : x ≠ y) (hp : p ∈ segment ℝ x y) :
    ∀ q ∈ segment ℝ x p, q ∈ segment ℝ p y → q = p := by
  obtain ⟨tp, ⟨htp0, htp1⟩, rfl⟩ := mem_segment_iff.mp hp
  intro q hq1 hq2
  obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := mem_segment_iff.mp hq1
  obtain ⟨b, ⟨hb0, hb1⟩, heq⟩ := mem_segment_iff.mp hq2
  have hdiff : ((a * tp) - (tp + b * (1 - tp))) • (y - x) = 0 := by
    have h0 : ((1 - a) • x + a • ((1 - tp) • x + tp • y)) -
        ((1 - b) • ((1 - tp) • x + tp • y) + b • y) = 0 := sub_eq_zero.mpr heq
    convert h0 using 1; module
  rcases smul_eq_zero.mp hdiff with hsc | hyx
  · have hlin : (1 - a) * tp + b * (1 - tp) = 0 := by linarith
    have h1 : 0 ≤ (1 - a) * tp := mul_nonneg (by linarith) htp0
    have h2 : 0 ≤ b * (1 - tp) := mul_nonneg hb0 (by linarith)
    have ha_tp : (1 - a) * tp = 0 := by linarith
    have hb_tp : b * (1 - tp) = 0 := by linarith
    have hq_eq : ((1 - a) • x + a • ((1 - tp) • x + tp • y)) - ((1 - tp) • x + tp • y) =
        -((1 - a) * tp) • (y - x) := by module
    rw [ha_tp, neg_zero, zero_smul] at hq_eq
    exact sub_eq_zero.mp hq_eq
  · exact (hxy (sub_eq_zero.mp hyx).symm).elim

private lemma seg_split_union {x y p : P} (hp : p ∈ segment ℝ x y) :
    segment ℝ x p ∪ segment ℝ p y = segment ℝ x y := by
  apply Subset.antisymm (union_subset (seg_subsegment_left hp) (seg_subsegment_right hp))
  obtain ⟨tp, ⟨htp0, htp1⟩, rfl⟩ := mem_segment_iff.mp hp
  intro q hq
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_segment_iff.mp hq
  by_cases hle : t ≤ tp
  · left
    by_cases htpz : tp = 0
    · have ht0' : t = 0 := by linarith
      subst htpz; subst ht0'
      simp
    · have htp_pos : 0 < tp := lt_of_le_of_ne htp0 (Ne.symm htpz)
      rw [mem_segment_iff]
      refine ⟨t / tp, ⟨div_nonneg ht0 htp_pos.le, (div_le_one htp_pos).mpr hle⟩, ?_⟩
      have hcancel : (t / tp) * tp = t := div_mul_cancel₀ t htpz
      have h1 : (1 - t / tp) • x + (t / tp) • ((1 - tp) • x + tp • y) =
          (1 - (t / tp) * tp) • x + ((t / tp) * tp) • y := by module
      rw [h1, hcancel]
  · right
    push Not at hle
    have h1m_pos : 0 < 1 - tp := by linarith
    rw [mem_segment_iff]
    refine ⟨(t - tp) / (1 - tp),
      ⟨div_nonneg (by linarith) h1m_pos.le, (div_le_one h1m_pos).mpr (by linarith)⟩, ?_⟩
    set s := (t - tp) / (1 - tp)
    have hcancel : s * (1 - tp) = t - tp := div_mul_cancel₀ _ h1m_pos.ne'
    have h1 : (1 - s) • ((1 - tp) • x + tp • y) + s • y =
        (1 - (tp + s * (1 - tp))) • x + (tp + s * (1 - tp)) • y := by module
    rw [h1, hcancel]
    congr 1 <;> ring_nf

private lemma left_not_mem_seg_right {x y p : P} (hxy : x ≠ y) (hp : p ∈ segment ℝ x y)
    (hpx : p ≠ x) : x ∉ segment ℝ p y := by
  intro hx
  have := seg_split_inter hxy hp x (left_mem_segment ℝ x p) hx
  exact hpx this.symm

private lemma right_not_mem_seg_left {x y p : P} (hxy : x ≠ y) (hp : p ∈ segment ℝ x y)
    (hpy : p ≠ y) : y ∉ segment ℝ x p := by
  intro hy
  have := seg_split_inter hxy hp y hy (right_mem_segment ℝ p y)
  exact hpy this.symm

private lemma unitVec_not_neg_of_seg_inter {a b c : P} (hab : a ≠ b) (hbc : b ≠ c)
    (hinter : ∀ p ∈ segment ℝ a b, p ∈ segment ℝ b c → p = b) :
    unitVec a b ≠ -unitVec b c := by
  intro hneg
  set r := min ‖b - a‖ ‖c - b‖
  have hr : 0 < r := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hbc.symm))
  let p := b + (r / 2) • unitVec b c
  have hp_ne : p ≠ b := by
    intro h
    have h1 : (r / 2) • unitVec b c = 0 := by
      have := sub_eq_zero.mpr h; simpa [p] using this
    rcases smul_eq_zero.mp h1 with h2 | h2
    · linarith
    · have := norm_unitVec hbc; rw [h2, norm_zero] at this; norm_num at this
  have hp_bc : p ∈ segment ℝ b c := by
    rw [mem_segment_iff]
    refine ⟨(r / 2) / ‖c - b‖, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hbc.symm))]
      have : r ≤ ‖c - b‖ := min_le_right _ _
      linarith
    · have h1 : (1 - (r / 2) / ‖c - b‖) • b + ((r / 2) / ‖c - b‖) • c =
          b + ((r / 2) / ‖c - b‖) • (c - b) := by module
      rw [h1, div_norm_smul_sub]
  have hp_ab : p ∈ segment ℝ a b := by
    rw [mem_segment_iff]
    refine ⟨1 - (r / 2) / ‖b - a‖, ⟨?_, ?_⟩, ?_⟩
    · have : r ≤ ‖b - a‖ := min_le_left _ _
      have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
      rw [sub_nonneg, div_le_one hpos]; linarith
    · have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
      have : 0 ≤ (r / 2) / ‖b - a‖ := by positivity
      linarith
    · have h1 : (1 - (1 - (r / 2) / ‖b - a‖)) • a + (1 - (r / 2) / ‖b - a‖) • b =
          b - ((r / 2) / ‖b - a‖) • (b - a) := by module
      rw [h1, div_norm_smul_sub, hneg, smul_neg, sub_neg_eq_add]
  exact hp_ne (hinter p hp_ab hp_bc)

/-- A simple (non-self-intersecting) finite polygonal path in the plane. -/
private structure Polyline where
  n : ℕ
  hn : 0 < n
  v : Fin (n + 1) → P
  step_ne : ∀ i : Fin n, v i.castSucc ≠ v i.succ
  simple : ∀ i j : Fin n, i < j →
    ∀ p ∈ segment ℝ (v i.castSucc) (v i.succ),
      p ∈ segment ℝ (v j.castSucc) (v j.succ) →
      j.val = i.val + 1 ∧ p = v i.succ

private def Polyline.seg (Q : Polyline) (i : Fin Q.n) : Set P :=
  segment ℝ (Q.v i.castSucc) (Q.v i.succ)

private def Polyline.range (Q : Polyline) : Set P :=
  ⋃ i : Fin Q.n, Q.seg i

private lemma Polyline.isCompact_seg (Q : Polyline) (i : Fin Q.n) : IsCompact (Q.seg i) := by
  rw [Polyline.seg, ← segPath_range]
  exact isCompact_range (segPath _ _).continuous

private lemma Polyline.isCompact_range (Q : Polyline) : IsCompact Q.range :=
  isCompact_iUnion Q.isCompact_seg

private lemma Polyline.isClosed_range (Q : Polyline) : IsClosed Q.range :=
  Q.isCompact_range.isClosed

private lemma Polyline.start_mem_range (Q : Polyline) : Q.v 0 ∈ Q.range := by
  refine mem_iUnion.mpr ⟨⟨0, Q.hn⟩, ?_⟩
  exact left_mem_segment ℝ _ _

private lemma Polyline.end_mem_range (Q : Polyline) : Q.v (Fin.last Q.n) ∈ Q.range := by
  refine mem_iUnion.mpr ⟨⟨Q.n - 1, Nat.sub_lt Q.hn Nat.one_pos⟩, ?_⟩
  have heq : (⟨Q.n - 1, Nat.sub_lt Q.hn Nat.one_pos⟩ : Fin Q.n).succ = Fin.last Q.n := by
    ext; simp only [Fin.val_succ, Fin.val_last]; have := Q.hn; omega
  rw [Polyline.seg, heq]
  exact right_mem_segment ℝ _ _

private lemma Polyline.vertex_mem_seg_iff (Q : Polyline) (k : Fin (Q.n + 1)) (i : Fin Q.n) :
    Q.v k ∈ Q.seg i ↔ k = i.castSucc ∨ k = i.succ := by
  constructor
  · intro hk
    by_contra hne
    push Not at hne
    by_cases hkn : k.val < Q.n
    · let j : Fin Q.n := ⟨k.val, hkn⟩
      have hkj : Q.v k ∈ Q.seg j := by
        have : k = j.castSucc := by ext; rfl
        rw [this]; exact left_mem_segment ℝ _ _
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · obtain ⟨hj, hp⟩ := Q.simple i j hlt _ hk hkj
        have : k = i.succ := by ext; exact hj
        exact hne.2 this
      · exact hne.1 (by ext; rfl)
      · obtain ⟨hi, hp⟩ := Q.simple j i hgt _ hkj hk
        have hstep : Q.v j.castSucc = Q.v j.succ := by
          have : k = j.castSucc := by ext; rfl
          rw [← this]; exact hp
        exact Q.step_ne j hstep
    · have hklast : k = Fin.last Q.n := by ext; simp; omega
      let j : Fin Q.n := ⟨Q.n - 1, Nat.sub_lt Q.hn Nat.one_pos⟩
      have hj_succ : j.succ = k := by ext; simp [j, hklast]; omega
      have hkj : Q.v k ∈ Q.seg j := by rw [Polyline.seg, hj_succ]; exact right_mem_segment ℝ _ _
      rcases lt_or_eq_of_le (show i.val ≤ j.val by simp [j]; omega) with hlt | heq
      · obtain ⟨hji, hp⟩ := Q.simple i j hlt _ hk hkj
        have : i.succ = j.castSucc := by ext; simp [hji]
        have hstep : Q.v j.castSucc = Q.v j.succ := by rw [← this, ← hp, hj_succ]
        exact Q.step_ne j hstep
      · have hij : i = j := Fin.ext heq
        exact hne.2 (hij ▸ hj_succ.symm)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

private lemma Polyline.start_ne_end (Q : Polyline) : Q.v 0 ≠ Q.v (Fin.last Q.n) := by
  intro h
  have hmem : Q.v (Fin.last Q.n) ∈ Q.seg ⟨0, Q.hn⟩ := by
    rw [← h]; exact left_mem_segment ℝ _ _
  rw [Q.vertex_mem_seg_iff] at hmem
  rcases hmem with h1 | h1
  · have := congrArg Fin.val h1; simp only [Fin.val_last, Fin.val_castSucc] at this; have := Q.hn; omega
  · have hlen : Q.n = 1 := by have := congrArg Fin.val h1; simp only [Fin.val_last, Fin.val_succ] at this; omega
    have hstep := Q.step_ne ⟨0, Q.hn⟩
    have hlast : (⟨0, Q.hn⟩ : Fin Q.n).succ = Fin.last Q.n := by ext; simp [hlen]
    rw [hlast] at hstep
    exact hstep h

private def Polyline.single {x y : P} (h : x ≠ y) : Polyline where
  n := 1
  hn := Nat.one_pos
  v := fun i => if i.val = 0 then x else y
  step_ne := fun i => by
    simp [h]
  simple := fun i j hij => by omega

private lemma fin_rev_zero (n : ℕ) : (0 : Fin (n + 1)).rev = Fin.last n := by ext; simp
private lemma fin_rev_last (n : ℕ) : (Fin.last n).rev = 0 := by ext; simp

private lemma Polyline.single_range {x y : P} (h : x ≠ y) :
    (Polyline.single h).range = segment ℝ x y := by
  ext p
  simp only [Polyline.range, Polyline.seg, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    have h0 : i.val = 0 := by have := i.isLt; dsimp [Polyline.single] at this; omega
    have hi0 : i = ⟨0, Nat.one_pos⟩ := Fin.ext h0
    subst hi0
    simpa [Polyline.single] using hi
  · intro hp
    exact ⟨⟨0, Nat.one_pos⟩, by simpa [Polyline.single] using hp⟩

/-- Reverse a simple polyline. -/
private def Polyline.rev (Q : Polyline) : Polyline where
  n := Q.n
  hn := Q.hn
  v := fun k => Q.v k.rev
  step_ne := fun i => by
    have h1 : i.castSucc.rev = i.rev.succ := by ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    have h2 : i.succ.rev = i.rev.castSucc := by ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    rw [h1, h2]
    exact (Q.step_ne i.rev).symm
  simple := fun i j hij p hpi hpj => by
    have h1 : i.castSucc.rev = i.rev.succ := by ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    have h2 : i.succ.rev = i.rev.castSucc := by ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    have h3 : j.castSucc.rev = j.rev.succ := by ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    have h4 : j.succ.rev = j.rev.castSucc := by ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    rw [h1, h2, segment_symm] at hpi
    rw [h3, h4, segment_symm] at hpj
    have hlt : j.rev < i.rev := by
      change j.rev.val < i.rev.val; simp only [Fin.val_rev]; omega
    obtain ⟨hidx, hp⟩ := Q.simple j.rev i.rev hlt p hpj hpi
    have hji : j.val = i.val + 1 := by simp only [Fin.val_rev] at hidx; omega
    refine ⟨hji, ?_⟩
    have h5 : j.rev.succ = i.succ.rev := by ext; simp only [Fin.val_rev, Fin.val_succ]; omega
    rw [hp, h5]

private lemma Polyline.rev_v_zero (Q : Polyline) : Q.rev.v 0 = Q.v (Fin.last Q.n) := by
  change Q.v (Fin.rev 0) = Q.v (Fin.last Q.n)
  congr 1

private lemma Polyline.rev_v_last (Q : Polyline) : Q.rev.v (Fin.last Q.rev.n) = Q.v 0 := by
  change Q.v (Fin.rev (Fin.last Q.n)) = Q.v 0
  congr 1; ext; simp only [Fin.val_rev, Fin.val_last, Fin.val_zero]; omega

private lemma Polyline.rev_range (Q : Polyline) : Q.rev.range = Q.range := by
  ext p
  simp only [Polyline.range, Polyline.seg, Polyline.rev, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    have h1 : i.castSucc.rev = i.rev.succ := by ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    have h2 : i.succ.rev = i.rev.castSucc := by ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    rw [h1, h2, segment_symm] at hi
    exact hi
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    have h1 : i.rev.castSucc.rev = i.succ := by ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    have h2 : i.rev.succ.rev = i.castSucc := by ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
    rw [h1, h2, segment_symm]
    exact hi

/-- Convert a simple polyline into an injective `Path` with the same range. -/
private lemma Polyline.exists_path (Q : Polyline) :
    ∃ f : Path (Q.v 0) (Q.v (Fin.last Q.n)), Function.Injective f ∧ Set.range f = Q.range := by
  -- Induction on `m = Q.n`
  suffices ∀ (m : ℕ) (hm : 0 < m) (Q : Polyline), Q.n = m →
      ∃ f : Path (Q.v 0) (Q.v (Fin.last Q.n)), Function.Injective f ∧ Set.range f = Q.range by
    exact this Q.n Q.hn Q rfl
  intro m
  induction m with
  | zero => intro hm; omega
  | succ k ih =>
    intro hm Q hQ
    by_cases hk : k = 0
    · subst hk
      have h0 : (⟨0, Q.hn⟩ : Fin Q.n).castSucc = 0 := by ext; rfl
      have h1 : (⟨0, Q.hn⟩ : Fin Q.n).succ = Fin.last Q.n := by ext; simp [hQ]
      have hne : Q.v 0 ≠ Q.v (Fin.last Q.n) := by
        simpa [h0, h1] using Q.step_ne ⟨0, Q.hn⟩
      refine ⟨segPath _ _, segPath_inj hne, ?_⟩
      rw [segPath_range]
      ext p
      simp only [Polyline.range, Polyline.seg, mem_iUnion]
      constructor
      · intro hp; exact ⟨⟨0, Q.hn⟩, by simpa [h0, h1] using hp⟩
      · rintro ⟨i, hi⟩
        have hi0 : i = ⟨0, Q.hn⟩ := by ext; simp; omega
        subst hi0; simpa [h0, h1] using hi
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      let Q' : Polyline := {
        n := k
        hn := hkpos
        v := fun i => Q.v ⟨i.val, by omega⟩
        step_ne := fun i => Q.step_ne ⟨i.val, by omega⟩
        simple := fun i j hij p hpi hpj => by
          obtain ⟨hidx, hp⟩ := Q.simple ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij p hpi hpj
          exact ⟨hidx, hp⟩
      }
      obtain ⟨f', hf'_inj, hf'_ran⟩ := ih hkpos Q' rfl
      let lastSeg : Fin Q.n := ⟨k, by omega⟩
      have hlast0 : lastSeg.castSucc = ⟨k, by omega⟩ := by ext; rfl
      have hlast1 : lastSeg.succ = Fin.last Q.n := by ext; simp [lastSeg, hQ]
      have hne_last : Q.v lastSeg.castSucc ≠ Q.v lastSeg.succ := Q.step_ne lastSeg
      let g : Path (Q'.v (Fin.last k)) (Q.v (Fin.last Q.n)) :=
        (segPath (Q.v lastSeg.castSucc) (Q.v lastSeg.succ)).cast rfl (congrArg Q.v hlast1.symm)
      have hg_inj : Function.Injective g := segPath_inj hne_last
      have hg_ran : Set.range g = Q.seg lastSeg := segPath_range _ _
      have h0_eq : Q'.v 0 = Q.v 0 := rfl
      refine ⟨(f'.trans g).cast h0_eq rfl, injective_join f' g hf'_inj hg_inj ?_, ?_⟩
      · intro w hw1 hw2
        rw [hf'_ran] at hw1
        rw [hg_ran] at hw2
        obtain ⟨i, hi⟩ := mem_iUnion.mp hw1
        have hi_lt : i.val < k := i.isLt
        have hlt : (⟨i.val, by omega⟩ : Fin Q.n) < lastSeg := by
          change i.val < k; exact hi_lt
        obtain ⟨hidx, hp⟩ := Q.simple ⟨i.val, by omega⟩ lastSeg hlt w hi hw2
        have heq_v : (⟨i.val, by omega⟩ : Fin Q.n).succ = ⟨k, by omega⟩ := by
          ext; simp [lastSeg] at hidx ⊢; omega
        rw [hp, heq_v]; rfl
      · change Set.range (f'.trans g) = Q.range
        rw [Path.trans_range, hf'_ran, hg_ran]
        ext p
        simp only [mem_union, Polyline.range, Polyline.seg, mem_iUnion]
        constructor
        · rintro (⟨i, hi⟩ | hp)
          · exact ⟨⟨i.val, by have := i.isLt; dsimp [Q'] at this; omega⟩, hi⟩
          · exact ⟨lastSeg, hp⟩
        · rintro ⟨i, hi⟩
          by_cases hik : i.val < k
          · left; exact ⟨⟨i.val, hik⟩, hi⟩
          · right
            have : i = lastSeg := by ext; simp [lastSeg]; omega
            rwa [← this]

/-- Prefix of a simple polyline from `Q.v 0` up to a point `p ∈ Q.range` with `p ≠ Q.v 0`. -/
private lemma Polyline.exists_prefix (Q : Polyline) {p : P} (hp : p ∈ Q.range) (hne : p ≠ Q.v 0) :
    ∃ Q' : Polyline, Q'.v 0 = Q.v 0 ∧ Q'.v (Fin.last Q'.n) = p ∧ Q'.range ⊆ Q.range := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hp
  by_cases hp_eq : p = Q.v k.castSucc
  · have hkpos : 0 < k.val := by
      by_contra h0
      have : k.castSucc = 0 := by ext; simp; omega
      exact hne (hp_eq.trans (congrArg Q.v this))
    let Q' : Polyline := {
      n := k.val
      hn := hkpos
      v := fun i => Q.v ⟨i.val, by omega⟩
      step_ne := fun i => Q.step_ne ⟨i.val, by omega⟩
      simple := fun i j hij q hqi hqj => Q.simple ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij q hqi hqj
    }
    refine ⟨Q', rfl, hp_eq.symm, ?_⟩
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    have hi_lt : i.val < Q.n := lt_trans i.isLt k.isLt
    exact mem_iUnion.mpr ⟨⟨i.val, hi_lt⟩, hi⟩
  · let Q' : Polyline := {
      n := k.val + 1
      hn := Nat.succ_pos k.val
      v := fun i => if h : i.val ≤ k.val then Q.v ⟨i.val, by omega⟩ else p
      step_ne := fun i => by
        by_cases hik : i.val < k.val
        · have h1 : i.val ≤ k.val := hik.le
          have h2 : i.val + 1 ≤ k.val := hik
          simp only [Fin.val_castSucc, Fin.val_succ, dif_pos h1, dif_pos h2]
          exact Q.step_ne ⟨i.val, by omega⟩
        · have hik' : i.val = k.val := by omega
          have h1 : i.val ≤ k.val := by omega
          have h2 : ¬ i.val + 1 ≤ k.val := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, dif_pos h1, dif_neg h2]
          have : (⟨i.val, by omega⟩ : Fin (Q.n + 1)) = k.castSucc := by ext; exact hik'
          rw [this]; exact Ne.symm hp_eq
      simple := fun i j hij q hqi hqj => by
        have hi_lt : i.val < k.val := by
          have : i.val < j.val := hij; omega
        have hi1 : i.val ≤ k.val := hi_lt.le
        have hi2 : i.val + 1 ≤ k.val := hi_lt
        simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hi1, dif_pos hi2] at hqi
        by_cases hjk : j.val < k.val
        · have hj1 : j.val ≤ k.val := hjk.le
          have hj2 : j.val + 1 ≤ k.val := hjk
          simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hj1, dif_pos hj2] at hqj
          obtain ⟨hidx, hq⟩ := Q.simple ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij q hqi hqj
          refine ⟨hidx, ?_⟩
          simp only [Fin.val_succ, dif_pos hi2]
          exact hq
        · have hjk' : j.val = k.val := by omega
          have hj1 : j.val ≤ k.val := by omega
          have hj2 : ¬ j.val + 1 ≤ k.val := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hj1, dif_neg hj2] at hqj
          have hqj' : q ∈ Q.seg k := seg_subsegment_left hk (by
            have : (⟨j.val, by omega⟩ : Fin (Q.n + 1)) = k.castSucc := by ext; exact hjk'
            rwa [← this])
          obtain ⟨hidx, hq⟩ := Q.simple ⟨i.val, by omega⟩ k (by change i.val < k.val; exact hi_lt) q hqi hqj'
          have hk_eq : k.val = i.val + 1 := hidx
          refine ⟨by omega, ?_⟩
          simp only [Fin.val_succ, dif_pos hi2]
          exact hq
    }
    refine ⟨Q', by simp [Q'], by simp [Q'], ?_⟩
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    have hi_le_k : i.val ≤ k.val := by have := i.isLt; dsimp [Q'] at this; omega
    by_cases hik : i.val < k.val
    · have h1 : i.val ≤ k.val := hik.le
      have h2 : i.val + 1 ≤ k.val := hik
      simp only [Polyline.seg, Q', Fin.val_castSucc, Fin.val_succ, dif_pos h1, dif_pos h2] at hi
      exact mem_iUnion.mpr ⟨⟨i.val, by omega⟩, hi⟩
    · have hik' : i.val = k.val := by omega
      have h1 : i.val ≤ k.val := by omega
      have h2 : ¬ i.val + 1 ≤ k.val := by omega
      simp only [Polyline.seg, Q', Fin.val_castSucc, Fin.val_succ, dif_pos h1, dif_neg h2] at hi
      refine mem_iUnion.mpr ⟨k, seg_subsegment_left hk ?_⟩
      have : (⟨i.val, by omega⟩ : Fin (Q.n + 1)) = k.castSucc := by ext; exact hik'
      rwa [← this]

/-- Suffix of a simple polyline from `p ∈ Q.range` (with `p ≠ Q.v (Fin.last Q.n)`) to `Q.v (Fin.last Q.n)`. -/
private lemma Polyline.exists_suffix (Q : Polyline) {p : P} (hp : p ∈ Q.range)
    (hne : p ≠ Q.v (Fin.last Q.n)) :
    ∃ Q' : Polyline, Q'.v 0 = p ∧ Q'.v (Fin.last Q'.n) = Q.v (Fin.last Q.n) ∧ Q'.range ⊆ Q.range := by
  have hp' : p ∈ Q.rev.range := by rwa [Q.rev_range]
  have hne' : p ≠ Q.rev.v 0 := by rwa [Q.rev_v_zero]
  obtain ⟨R, hR0, hR1, hRsub⟩ := Q.rev.exists_prefix hp' hne'
  refine ⟨R.rev, ?_, ?_, ?_⟩
  · rw [R.rev_v_zero]; exact hR1
  · rw [R.rev_v_last, hR0, Q.rev_v_zero]
  · rw [R.rev_range]; exact hRsub.trans Q.rev_range.subset

/-- Append a segment `[Q.v (Fin.last Q.n), c]` to a simple polyline `Q` when the segment meets
`Q.range` only at `Q.v (Fin.last Q.n)`. -/
private def Polyline.appendSeg (Q : Polyline) {c : P} (hc : Q.v (Fin.last Q.n) ≠ c)
    (hinter : ∀ q ∈ Q.range, q ∈ segment ℝ (Q.v (Fin.last Q.n)) c → q = Q.v (Fin.last Q.n)) :
    Polyline where
  n := Q.n + 1
  hn := Nat.succ_pos Q.n
  v := fun i => if h : i.val ≤ Q.n then Q.v ⟨i.val, by omega⟩ else c
  step_ne := fun i => by
    by_cases hi : i.val < Q.n
    · simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hi.le, dif_pos (Nat.succ_le_of_lt hi)]
      exact Q.step_ne ⟨i.val, hi⟩
    · have hi' : i.val = Q.n := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hi'.le, dif_neg (show ¬ i.val + 1 ≤ Q.n by omega)]
      have : (⟨i.val, by omega⟩ : Fin (Q.n + 1)) = Fin.last Q.n := by ext; simp [hi']
      rw [this]; exact hc
  simple := fun i j hij q hqi hqj => by
    have hi : i.val < Q.n := by have : i.val < j.val := hij; omega
    simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hi.le, dif_pos (Nat.succ_le_of_lt hi)] at hqi
    by_cases hj : j.val < Q.n
    · simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hj.le, dif_pos (Nat.succ_le_of_lt hj)] at hqj
      obtain ⟨hidx, hq⟩ := Q.simple ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij q hqi hqj
      refine ⟨hidx, ?_⟩
      simp only [Fin.val_succ, dif_pos (Nat.succ_le_of_lt hi)]; exact hq
    · have hj' : j.val = Q.n := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hj'.le,
        dif_neg (show ¬ j.val + 1 ≤ Q.n by omega)] at hqj
      have hlast_eq : (⟨j.val, by omega⟩ : Fin (Q.n + 1)) = Fin.last Q.n := by ext; simp [hj']
      rw [hlast_eq] at hqj
      have hq_last : q = Q.v (Fin.last Q.n) :=
        hinter q (mem_iUnion.mpr ⟨⟨i.val, hi⟩, hqi⟩) hqj
      subst hq_last
      have hmem := (Q.vertex_mem_seg_iff (Fin.last Q.n) ⟨i.val, hi⟩).mp hqi
      rcases hmem with h1 | h1
      · have := congrArg Fin.val h1; simp at this; omega
      · have hi_last : i.val + 1 = Q.n := by have := congrArg Fin.val h1; simp at this; exact this.symm
        refine ⟨by omega, ?_⟩
        simp only [Fin.val_succ, dif_pos (Nat.succ_le_of_lt hi)]
        exact congrArg Q.v (Fin.ext (by simp [hi_last]))

private lemma Polyline.appendSeg_range (Q : Polyline) {c : P} (hc : Q.v (Fin.last Q.n) ≠ c)
    (hinter : ∀ q ∈ Q.range, q ∈ segment ℝ (Q.v (Fin.last Q.n)) c → q = Q.v (Fin.last Q.n)) :
    (Q.appendSeg hc hinter).range = Q.range ∪ segment ℝ (Q.v (Fin.last Q.n)) c := by
  ext p
  simp only [Polyline.range, Polyline.seg, Polyline.appendSeg, mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i.val < Q.n
    · left
      simp only [Fin.val_castSucc, Fin.val_succ, dif_pos h.le, dif_pos (Nat.succ_le_of_lt h)] at hi
      exact ⟨⟨i.val, h⟩, hi⟩
    · right
      have hi' : i.val = Q.n := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hi'.le,
        dif_neg (show ¬ i.val + 1 ≤ Q.n by omega)] at hi
      have hlast : (⟨i.val, by omega⟩ : Fin (Q.n + 1)) = Fin.last Q.n := by ext; simp [hi']
      rwa [hlast] at hi
  · rintro (⟨i, hi⟩ | hp)
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      simp only [Fin.val_castSucc, Fin.val_succ, dif_pos i.isLt.le, dif_pos (Nat.succ_le_of_lt i.isLt)]
      exact hi
    · refine ⟨⟨Q.n, Nat.lt_succ_self Q.n⟩, ?_⟩
      simp only [Fin.val_castSucc, Fin.val_succ, dif_pos le_rfl,
        dif_neg (show ¬ Q.n + 1 ≤ Q.n by omega)]
      exact hp

/-- Subdivide a simple polyline `Q` by inserting an interior point `p ∈ Q.range` as an explicit vertex
(if `p` is not already a vertex), preserving endpoints, exact range, and all existing vertices. -/
private lemma Polyline.subdivide (Q : Polyline) {p : P} (hp : p ∈ Q.range) :
    ∃ Q' : Polyline, Q'.v 0 = Q.v 0 ∧ Q'.v (Fin.last Q'.n) = Q.v (Fin.last Q.n) ∧
      Q'.range = Q.range ∧ (∃ k : Fin (Q'.n + 1), Q'.v k = p) ∧
      (∀ j : Fin (Q.n + 1), ∃ j' : Fin (Q'.n + 1), Q'.v j' = Q.v j) := by
  by_cases hv : ∃ k : Fin (Q.n + 1), Q.v k = p
  · exact ⟨Q, rfl, rfl, rfl, hv, fun j => ⟨j, rfl⟩⟩
  · push Not at hv
    obtain ⟨m, hm⟩ := mem_iUnion.mp hp
    have hpm0 : p ≠ Q.v m.castSucc := (hv m.castSucc).symm
    have hpm1 : p ≠ Q.v m.succ := (hv m.succ).symm
    let Q' : Polyline := {
      n := Q.n + 1
      hn := Nat.succ_pos Q.n
      v := fun i =>
        if h1 : i.val ≤ m.val then Q.v ⟨i.val, by omega⟩
        else if h2 : i.val = m.val + 1 then p
        else Q.v ⟨i.val - 1, by omega⟩
      step_ne := fun i => by
        by_cases hlt : i.val < m.val
        · simp only [Fin.val_castSucc, Fin.val_succ, dif_pos hlt.le, dif_pos (Nat.succ_le_of_lt hlt)]
          exact Q.step_ne ⟨i.val, by omega⟩
        · by_cases heq : i.val = m.val
          · simp only [Fin.val_castSucc, Fin.val_succ, dif_pos heq.le,
              dif_neg (show ¬ i.val + 1 ≤ m.val by omega), dif_pos (show i.val + 1 = m.val + 1 by omega)]
            have : (⟨i.val, by omega⟩ : Fin (Q.n + 1)) = m.castSucc := by ext; exact heq
            rw [this]; exact hpm0.symm
          · by_cases heq1 : i.val = m.val + 1
            · simp only [Fin.val_castSucc, Fin.val_succ,
                dif_neg (show ¬ i.val ≤ m.val by omega), dif_pos heq1,
                dif_neg (show ¬ i.val + 1 ≤ m.val by omega),
                dif_neg (show ¬ i.val + 1 = m.val + 1 by omega)]
              have : (⟨i.val + 1 - 1, by omega⟩ : Fin (Q.n + 1)) = m.succ := by ext; simp [heq1]
              rw [this]; exact hpm1
            · simp only [Fin.val_castSucc, Fin.val_succ,
                dif_neg (show ¬ i.val ≤ m.val by omega), dif_neg heq1,
                dif_neg (show ¬ i.val + 1 ≤ m.val by omega),
                dif_neg (show ¬ i.val + 1 = m.val + 1 by omega)]
              have hstep := Q.step_ne ⟨i.val - 1, by omega⟩
              have hA : (⟨i.val - 1, by omega⟩ : Fin Q.n).castSucc = ⟨i.val - 1, by omega⟩ := rfl
              have hB : (⟨i.val - 1, by omega⟩ : Fin Q.n).succ = ⟨i.val + 1 - 1, by omega⟩ := by
                ext; simp; omega
              simpa [hA, hB] using hstep
      simple := fun i j hij q hqi hqj => by
        -- Map each segment index in Q' to its parent segment index in Q
        have hparent : ∀ (r : Fin (Q.n + 1)),
            (∃ hr : r.val < m.val, segment ℝ (if h1 : r.val ≤ m.val then Q.v ⟨r.val, by omega⟩ else if h2 : r.val = m.val + 1 then p else Q.v ⟨r.val - 1, by omega⟩)
                (if h1 : r.val + 1 ≤ m.val then Q.v ⟨r.val + 1, by omega⟩ else if h2 : r.val + 1 = m.val + 1 then p else Q.v ⟨r.val + 1 - 1, by omega⟩) =
              Q.seg ⟨r.val, lt_trans hr m.isLt⟩) ∨
            (r.val = m.val ∧ segment ℝ (if h1 : r.val ≤ m.val then Q.v ⟨r.val, by omega⟩ else if h2 : r.val = m.val + 1 then p else Q.v ⟨r.val - 1, by omega⟩)
                (if h1 : r.val + 1 ≤ m.val then Q.v ⟨r.val + 1, by omega⟩ else if h2 : r.val + 1 = m.val + 1 then p else Q.v ⟨r.val + 1 - 1, by omega⟩) =
              segment ℝ (Q.v m.castSucc) p) ∨
            (r.val = m.val + 1 ∧ segment ℝ (if h1 : r.val ≤ m.val then Q.v ⟨r.val, by omega⟩ else if h2 : r.val = m.val + 1 then p else Q.v ⟨r.val - 1, by omega⟩)
                (if h1 : r.val + 1 ≤ m.val then Q.v ⟨r.val + 1, by omega⟩ else if h2 : r.val + 1 = m.val + 1 then p else Q.v ⟨r.val + 1 - 1, by omega⟩) =
              segment ℝ p (Q.v m.succ)) ∨
            (m.val + 1 < r.val ∧ segment ℝ (if h1 : r.val ≤ m.val then Q.v ⟨r.val, by omega⟩ else if h2 : r.val = m.val + 1 then p else Q.v ⟨r.val - 1, by omega⟩)
                (if h1 : r.val + 1 ≤ m.val then Q.v ⟨r.val + 1, by omega⟩ else if h2 : r.val + 1 = m.val + 1 then p else Q.v ⟨r.val + 1 - 1, by omega⟩) =
              Q.seg ⟨r.val - 1, by have := r.isLt; omega⟩) := by
          intro r
          by_cases h1 : r.val < m.val
          · left; refine ⟨h1, ?_⟩
            simp only [dif_pos h1.le, dif_pos (Nat.succ_le_of_lt h1)]; rfl
          · by_cases h2 : r.val = m.val
            · right; left; refine ⟨h2, ?_⟩
              simp only [dif_pos h2.le, dif_neg (show ¬ r.val + 1 ≤ m.val by omega),
                dif_pos (show r.val + 1 = m.val + 1 by omega)]
              have : (⟨r.val, by omega⟩ : Fin (Q.n + 1)) = m.castSucc := by ext; exact h2
              rw [this]
            · by_cases h3 : r.val = m.val + 1
              · right; right; left; refine ⟨h3, ?_⟩
                simp only [dif_neg (show ¬ r.val ≤ m.val by omega), dif_pos h3,
                  dif_neg (show ¬ r.val + 1 ≤ m.val by omega),
                  dif_neg (show ¬ r.val + 1 = m.val + 1 by omega)]
                have : (⟨r.val + 1 - 1, by omega⟩ : Fin (Q.n + 1)) = m.succ := by ext; simp [h3]
                rw [this]
              · right; right; right; refine ⟨by omega, ?_⟩
                simp only [dif_neg (show ¬ r.val ≤ m.val by omega), dif_neg h3,
                  dif_neg (show ¬ r.val + 1 ≤ m.val by omega),
                  dif_neg (show ¬ r.val + 1 = m.val + 1 by omega)]
                have hA : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin Q.n).castSucc = ⟨r.val - 1, by have := r.isLt; omega⟩ := rfl
                have hB : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin Q.n).succ = ⟨r.val + 1 - 1, by have := r.isLt; omega⟩ := by
                  ext; simp; omega
                simp [Polyline.seg, hA, hB]
        simp only [Fin.val_castSucc, Fin.val_succ] at hqi hqj ⊢
        rcases hparent i with ⟨hi, hsi⟩ | ⟨hi, hsi⟩ | ⟨hi, hsi⟩ | ⟨hi, hsi⟩ <;>
        rcases hparent j with ⟨hj, hsj⟩ | ⟨hj, hsj⟩ | ⟨hj, hsj⟩ | ⟨hj, hsj⟩
        -- 16 cases, most eliminated by `hij : i.val < j.val`
        · rw [hsi] at hqi; rw [hsj] at hqj
          obtain ⟨hidx, hq⟩ := Q.simple ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij q hqi hqj
          exact ⟨hidx, by simp only [dif_pos (Nat.succ_le_of_lt hi)]; exact hq⟩
        · rw [hsi] at hqi; rw [hsj] at hqj
          have hqj' := seg_subsegment_left hm hqj
          obtain ⟨hidx, hq⟩ := Q.simple ⟨i.val, by omega⟩ m (by change i.val < m.val; exact hi) q hqi hqj'
          have hidx' : m.val = i.val + 1 := hidx
          exact ⟨by omega, by simp only [dif_pos (Nat.succ_le_of_lt hi)]; exact hq⟩
        · rw [hsi] at hqi; rw [hsj] at hqj
          have hqj' := seg_subsegment_right hm hqj
          obtain ⟨hidx, hq⟩ := Q.simple ⟨i.val, by omega⟩ m (by change i.val < m.val; exact hi) q hqi hqj'
          have hq_m : q = Q.v m.castSucc := by
            rw [hq]; congr 1; ext; simp [hidx]
          exact (left_not_mem_seg_right (Q.step_ne m) hm hpm0 (hq_m ▸ hqj)).elim
        · rw [hsi] at hqi; rw [hsj] at hqj
          obtain ⟨hidx, hq⟩ := Q.simple ⟨i.val, by omega⟩ ⟨j.val - 1, by omega⟩ (by change i.val < j.val - 1; omega) q hqi hqj
          have hidx' : j.val - 1 = i.val + 1 := hidx
          omega
        · omega
        · omega
        · rw [hsi] at hqi; rw [hsj] at hqj
          refine ⟨by omega, ?_⟩
          simp only [dif_neg (show ¬ i.val + 1 ≤ m.val by omega),
            dif_pos (show i.val + 1 = m.val + 1 by omega)]
          exact seg_split_inter (Q.step_ne m) hm q hqi hqj
        · rw [hsi] at hqi; rw [hsj] at hqj
          have hqi' := seg_subsegment_left hm hqi
          obtain ⟨hidx, hq⟩ := Q.simple m ⟨j.val - 1, by omega⟩ (by change m.val < j.val - 1; omega) q hqi' hqj
          exact (right_not_mem_seg_left (Q.step_ne m) hm hpm1 (hq ▸ hqi)).elim
        · omega
        · omega
        · omega
        · rw [hsi] at hqi; rw [hsj] at hqj
          have hqi' := seg_subsegment_right hm hqi
          obtain ⟨hidx, hq⟩ := Q.simple m ⟨j.val - 1, by omega⟩ (by change m.val < j.val - 1; omega) q hqi' hqj
          have hidx' : j.val - 1 = m.val + 1 := hidx
          refine ⟨by omega, ?_⟩
          simp only [dif_neg (show ¬ i.val + 1 ≤ m.val by omega),
            dif_neg (show ¬ i.val + 1 = m.val + 1 by omega)]
          have : (⟨i.val + 1 - 1, by omega⟩ : Fin (Q.n + 1)) = m.succ := by ext; simp [hi]
          rw [this]; exact hq
        · omega
        · omega
        · omega
        · rw [hsi] at hqi; rw [hsj] at hqj
          obtain ⟨hidx, hq⟩ := Q.simple ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by change i.val - 1 < j.val - 1; omega) q hqi hqj
          have hidx' : j.val - 1 = (i.val - 1) + 1 := hidx
          refine ⟨by omega, ?_⟩
          simp only [dif_neg (show ¬ i.val + 1 ≤ m.val by omega),
            dif_neg (show ¬ i.val + 1 = m.val + 1 by omega)]
          have : (⟨i.val + 1 - 1, by omega⟩ : Fin (Q.n + 1)) = (⟨i.val - 1, by omega⟩ : Fin Q.n).succ := by
            ext; simp; omega
          rw [this]; exact hq
    }
    refine ⟨Q', ?_, ?_, ?_, ⟨⟨m.val + 1, by dsimp [Q']; omega⟩, by simp [Q']⟩, ?_⟩
    · simp [Q']
    · simp only [Q']
      rw [dif_neg (by simp only [Fin.val_last]; omega), dif_neg (by simp only [Fin.val_last]; omega)]
      exact congrArg Q.v (Fin.ext (by simp))
    · ext q
      simp only [Polyline.range, Polyline.seg, Q', mem_iUnion]
      constructor
      · rintro ⟨r, hr⟩
        simp only [Fin.val_castSucc, Fin.val_succ] at hr
        by_cases h1 : r.val < m.val
        · simp only [dif_pos h1.le, dif_pos (Nat.succ_le_of_lt h1)] at hr
          exact ⟨⟨r.val, by omega⟩, hr⟩
        · by_cases h2 : r.val = m.val
          · simp only [dif_pos h2.le, dif_neg (show ¬ r.val + 1 ≤ m.val by omega),
              dif_pos (show r.val + 1 = m.val + 1 by omega)] at hr
            have : (⟨r.val, by omega⟩ : Fin (Q.n + 1)) = m.castSucc := by ext; exact h2
            rw [this] at hr
            exact ⟨m, seg_subsegment_left hm hr⟩
          · by_cases h3 : r.val = m.val + 1
            · simp only [dif_neg (show ¬ r.val ≤ m.val by omega), dif_pos h3,
                dif_neg (show ¬ r.val + 1 ≤ m.val by omega),
                dif_neg (show ¬ r.val + 1 = m.val + 1 by omega)] at hr
              have : (⟨r.val + 1 - 1, by omega⟩ : Fin (Q.n + 1)) = m.succ := by ext; simp [h3]
              rw [this] at hr
              exact ⟨m, seg_subsegment_right hm hr⟩
            · simp only [dif_neg (show ¬ r.val ≤ m.val by omega), dif_neg h3,
                dif_neg (show ¬ r.val + 1 ≤ m.val by omega),
                dif_neg (show ¬ r.val + 1 = m.val + 1 by omega)] at hr
              have hA : (⟨r.val - 1, by omega⟩ : Fin Q.n).castSucc = ⟨r.val - 1, by omega⟩ := rfl
              have hB : (⟨r.val - 1, by omega⟩ : Fin Q.n).succ = ⟨r.val + 1 - 1, by omega⟩ := by
                ext; simp; omega
              exact ⟨⟨r.val - 1, by omega⟩, by simpa [hA, hB] using hr⟩
      · rintro ⟨r, hr⟩
        by_cases h1 : r.val < m.val
        · refine ⟨⟨r.val, by omega⟩, ?_⟩
          simp only [Fin.val_castSucc, Fin.val_succ, dif_pos h1.le, dif_pos (Nat.succ_le_of_lt h1)]
          exact hr
        · by_cases h2 : r.val = m.val
          · have hrm : r = m := Fin.ext h2
            subst hrm
            rw [← seg_split_union hm] at hr
            rcases hr with hr1 | hr2
            · refine ⟨⟨r.val, by omega⟩, ?_⟩
              simp only [Fin.val_castSucc, Fin.val_succ, dif_pos le_rfl,
                dif_neg (show ¬ r.val + 1 ≤ r.val by omega)]
              exact hr1
            · refine ⟨⟨r.val + 1, by omega⟩, ?_⟩
              simp only [Fin.val_castSucc, Fin.val_succ,
                dif_neg (show ¬ r.val + 1 ≤ r.val by omega),
                dif_neg (show ¬ r.val + 1 + 1 ≤ r.val by omega),
                dif_neg (show ¬ r.val + 1 + 1 = r.val + 1 by omega)]
              have : (⟨r.val + 1 + 1 - 1, by omega⟩ : Fin (Q.n + 1)) = r.succ := by ext; simp
              rwa [this]
          · refine ⟨⟨r.val + 1, by omega⟩, ?_⟩
            simp only [Fin.val_castSucc, Fin.val_succ,
              dif_neg (show ¬ r.val + 1 ≤ m.val by omega),
              dif_neg (show ¬ r.val + 1 = m.val + 1 by omega),
              dif_neg (show ¬ r.val + 1 + 1 ≤ m.val by omega),
              dif_neg (show ¬ r.val + 1 + 1 = m.val + 1 by omega)]
            have hA : (⟨r.val + 1 - 1, by omega⟩ : Fin (Q.n + 1)) = r.castSucc := by ext; simp
            have hB : (⟨r.val + 1 + 1 - 1, by omega⟩ : Fin (Q.n + 1)) = r.succ := by ext; simp
            rwa [hA, hB]
    · intro j
      by_cases h1 : j.val ≤ m.val
      · refine ⟨⟨j.val, by dsimp [Q']; omega⟩, ?_⟩
        simp only [Q', dif_pos h1]
      · refine ⟨⟨j.val + 1, by dsimp [Q']; omega⟩, ?_⟩
        simp only [Q', dif_neg (show ¬ j.val + 1 ≤ m.val by omega),
          dif_neg (show ¬ j.val + 1 = m.val + 1 by omega)]
        exact congrArg Q.v (Fin.ext (by simp))

/-- Range of a finite polygonal chain represented as a list of vertices. -/
private def chainRange : List P → Set P
  | [] => ∅
  | [_] => ∅
  | a :: b :: rest => segment ℝ a b ∪ chainRange (b :: rest)

private lemma chainRange_append_single {L : List P} {y c : P} (hlast : L.getLast? = some y) :
    chainRange (L ++ [c]) = chainRange L ∪ segment ℝ y c := by
  induction L with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [chainRange]
    | cons b tail =>
      have hlast' : (b :: tail).getLast? = some y := by simpa using hlast
      change segment ℝ a b ∪ chainRange ((b :: tail) ++ [c]) = _
      rw [ih hlast']
      simp [chainRange, union_assoc]

private lemma chainRange_append {L₁ L₂ : List P} {x y : P}
    (h1 : L₁.getLast? = some x) (h2 : L₂.head? = some y) :
    chainRange (L₁ ++ L₂) = chainRange L₁ ∪ segment ℝ x y ∪ chainRange L₂ := by
  induction L₁ with
  | nil => simp at h1
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h1
      subst h1
      cases L₂ with
      | nil => simp at h2
      | cons b tail =>
        simp only [List.head?_cons, Option.some.injEq] at h2
        subst h2
        simp [chainRange]
    | cons b tail =>
      have h1' : (b :: tail).getLast? = some x := by simpa using h1
      change segment ℝ a b ∪ chainRange ((b :: tail) ++ L₂) = _
      rw [ih h1']
      simp [chainRange, union_assoc]

private lemma ofFn_head? {m : ℕ} (g : Fin (m + 1) → P) :
    (List.ofFn g).head? = some (g 0) := by
  rw [List.ofFn_succ]; rfl

private lemma ofFn_getLast? {m : ℕ} (g : Fin (m + 1) → P) :
    (List.ofFn g).getLast? = some (g (Fin.last m)) := by
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn,
    Nat.lt_succ_self, ↓reduceDIte, Fin.last]

private lemma chainRange_ofFn :
    ∀ (m : ℕ) (g : Fin (m + 1) → P),
      chainRange (List.ofFn g) = ⋃ i : Fin m, segment ℝ (g i.castSucc) (g i.succ) := by
  intro m
  induction m with
  | zero =>
    intro g
    simp [List.ofFn_succ, chainRange]
  | succ k ih =>
    intro g
    rw [List.ofFn_succ]
    have hcons : List.ofFn (fun i : Fin (k + 1) => g i.succ) =
        g (0 : Fin (k + 1)).succ :: List.ofFn (fun i : Fin k => g i.succ.succ) := by
      rw [List.ofFn_succ]
    rw [hcons, chainRange, ← hcons, ih (fun i => g i.succ)]
    ext p
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hp | ⟨i, hi⟩)
      · exact ⟨0, hp⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.cases ?_ ?_ i
      · intro hi; exact Or.inl hi
      · intro j hi; exact Or.inr ⟨j, hi⟩

/-- Loop-erasure: any finite polygonal chain from `x` to `y` (`x ≠ y`) contains a simple polyline
from `x` to `y`. -/
private lemma simplifyChain :
    ∀ (L : List P) {x y : P}, L.head? = some x → L.getLast? = some y →
      x = y ∨ ∃ Q : Polyline, Q.v 0 = x ∧ Q.v (Fin.last Q.n) = y ∧ Q.range ⊆ chainRange L := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _ _ h; simp at h
  | append_singleton L c ih =>
    intro x y hx hy
    have hyc : c = y := by simpa using hy
    subst c
    cases L with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hx
      exact Or.inl hx.symm
    | cons a rest =>
      have hxa : a = x := by simpa using hx
      subst a
      have hne : (x :: rest) ≠ [] := List.cons_ne_nil _ _
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_isSome.mpr hne |> Option.isSome_iff_ne_none.mp)
      have hchain : chainRange ((x :: rest) ++ [y]) = chainRange (x :: rest) ∪ segment ℝ b y :=
        chainRange_append_single hb
      by_cases hxy : x = y
      · exact Or.inl hxy
      · right
        rcases ih (x := x) (y := b) (by simp) hb with hxb | ⟨Q, hQ0, hQ1, hQsub⟩
        · subst hxb
          refine ⟨Polyline.single hxy, by simp [Polyline.single], by simp [Polyline.single], ?_⟩
          rw [Polyline.single_range, hchain]
          exact subset_union_right
        · by_cases hyQ : y ∈ Q.range
          · obtain ⟨Q', h0, h1, hsub⟩ := Q.exists_prefix hyQ (by rw [hQ0]; exact Ne.symm hxy)
            exact ⟨Q', h0.trans hQ0, h1, hsub.trans (hQsub.trans (hchain ▸ subset_union_left))⟩
          · -- Take the last time `segPath b y` hits `Q.range`
            have hcl : IsClosed ((segPath b y) ⁻¹' Q.range) :=
              Q.isClosed_range.preimage (segPath b y).continuous
            have hne_hit : ((segPath b y) ⁻¹' Q.range).Nonempty :=
              ⟨0, by simp [segPath, ← hQ1, Q.end_mem_range]⟩
            obtain ⟨t, ht_mem, ht_max⟩ := hcl.isCompact.exists_isGreatest hne_hit
            let p := segPath b y t
            have hp_mem : p ∈ Q.range := ht_mem
            have hp_seg : p ∈ segment ℝ b y := segPath_range b y ▸ mem_range_self t
            have hpy : p ≠ y := fun he => hyQ (he ▸ hp_mem)
            have hseg_inter : ∀ q ∈ Q.range, q ∈ segment ℝ p y → q = p := by
              intro q hqQ hqseg
              have hq_by : q ∈ segment ℝ b y := seg_subsegment_right hp_seg hqseg
              rw [← segPath_range] at hq_by
              obtain ⟨s, rfl⟩ := hq_by
              have hst : s ≤ t := ht_max hqQ
              have hq_bp : segPath b y s ∈ segment ℝ b p := by
                have hts : 0 ≤ (t : ℝ) := unitInterval.nonneg t
                by_cases ht0 : (t : ℝ) = 0
                · have hs0 : (s : ℝ) = 0 := le_antisymm (ht0 ▸ hst) (unitInterval.nonneg s)
                  have : s = t := Subtype.ext (hs0.trans ht0.symm)
                  rw [this]; exact right_mem_segment ℝ b p
                · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne hts (Ne.symm ht0)
                  rw [mem_segment_iff]
                  refine ⟨(s : ℝ) / (t : ℝ), ⟨div_nonneg (unitInterval.nonneg s) htpos.le,
                    (div_le_one htpos).mpr hst⟩, ?_⟩
                  have hcan : ((s : ℝ) / (t : ℝ)) * (t : ℝ) = (s : ℝ) := div_mul_cancel₀ _ ht0
                  change (1 - (s : ℝ)) • b + (s : ℝ) • y =
                    (1 - (s : ℝ) / (t : ℝ)) • b + ((s : ℝ) / (t : ℝ)) • ((1 - (t : ℝ)) • b + (t : ℝ) • y)
                  have h1 : (1 - (s : ℝ) / (t : ℝ)) • b + ((s : ℝ) / (t : ℝ)) • ((1 - (t : ℝ)) • b + (t : ℝ) • y) =
                      (1 - ((s : ℝ) / (t : ℝ)) * (t : ℝ)) • b + (((s : ℝ) / (t : ℝ)) * (t : ℝ)) • y := by module
                  rw [h1, hcan]
              have hby : b ≠ y := fun he => hyQ (he ▸ hQ1 ▸ Q.end_mem_range)
              exact seg_split_inter hby hp_seg _ hq_bp hqseg
            by_cases hpx : p = x
            · subst hpx
              refine ⟨Polyline.single hxy, by simp [Polyline.single], by simp [Polyline.single], ?_⟩
              rw [Polyline.single_range, hchain]
              exact (seg_subsegment_right hp_seg).trans subset_union_right
            · obtain ⟨Q', hQ'0, hQ'1, hQ'sub⟩ := Q.exists_prefix hp_mem (by rw [hQ0]; exact hpx)
              have hne' : Q'.v (Fin.last Q'.n) ≠ y := by rwa [hQ'1]
              have hinter' : ∀ q ∈ Q'.range, q ∈ segment ℝ (Q'.v (Fin.last Q'.n)) y →
                  q = Q'.v (Fin.last Q'.n) := by
                intro q hq1 hq2
                rw [hQ'1] at hq2 ⊢
                exact hseg_inter q (hQ'sub hq1) hq2
              let Q'' := Q'.appendSeg hne' hinter'
              refine ⟨Q'', by simp [Q'', Polyline.appendSeg, hQ'0, hQ0],
                by simp [Q'', Polyline.appendSeg], ?_⟩
              rw [Q'.appendSeg_range hne' hinter', hQ'1, hchain]
              exact union_subset_union (hQ'sub.trans hQsub) (seg_subsegment_right hp_seg)

/-- Any two distinct points in a connected subset of an open set `U ⊆ ℝ²` can be joined by a
simple polyline inside `U`. -/
private lemma exists_polyline_in_open {U K : Set P} (hU : IsOpen U) (hK : IsConnected K)
    (hKU : K ⊆ U) {x y : P} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    ∃ Q : Polyline, Q.v 0 = x ∧ Q.v (Fin.last Q.n) = y ∧ Q.range ⊆ U := by
  let S : Set P := {z ∈ U | ∃ L : List P, L.head? = some x ∧ L.getLast? = some z ∧ chainRange L ⊆ U}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzU, L, hL0, hL1, hLU⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    refine ⟨r, hr, fun w hw => ⟨hball hw, L ++ [w], ?_, by simp, ?_⟩⟩
    · cases L with
      | nil => simp at hL0
      | cons a rest => simpa using hL0
    · rw [chainRange_append_single hL1]
      refine union_subset hLU ?_
      exact ((convex_ball z r).segment_subset (Metric.mem_ball_self hr) hw).trans hball
  have hSc_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzU, hzS⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    refine ⟨r, hr, fun w hw => ⟨hball hw, fun hwS => hzS ?_⟩⟩
    obtain ⟨_, L, hL0, hL1, hLU⟩ := hwS
    refine ⟨hzU, L ++ [z], ?_, by simp, ?_⟩
    · cases L with
      | nil => simp at hL0
      | cons a rest => simpa using hL0
    · rw [chainRange_append_single hL1]
      refine union_subset hLU ?_
      exact ((convex_ball z r).segment_subset hw (Metric.mem_ball_self hr)).trans hball
  have hxS : x ∈ S := ⟨hKU hx, [x], rfl, rfl, by simp [chainRange]⟩
  have hK_sub : K ⊆ S := by
    by_contra hnot
    obtain ⟨w, hwK, hwS⟩ := not_subset.mp hnot
    have hdisj : Disjoint (K ∩ S) (K ∩ (U \ S)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2
    have hcov : K ⊆ S ∪ (U \ S) := fun z hz => by
      by_cases h : z ∈ S
      · exact Or.inl h
      · exact Or.inr ⟨hKU hz, h⟩
    have hnon1 : (K ∩ S).Nonempty := ⟨x, hx, hxS⟩
    have hnon2 : (K ∩ (U \ S)).Nonempty := ⟨w, hwK, hKU hwK, hwS⟩
    have hconn := hK.2
    have hne_inter := hconn S (U \ S) hS_open hSc_open hcov hnon1 hnon2
    obtain ⟨p, hpK, hpS, _, hpNS⟩ := hne_inter
    exact hpNS hpS
  obtain ⟨_, L, hL0, hL1, hLU⟩ := hK_sub hy
  rcases simplifyChain L hL0 hL1 with h | ⟨Q, hQ0, hQ1, hQsub⟩
  · exact (hxy h).elim
  · exact ⟨Q, hQ0, hQ1, hQsub.trans hLU⟩

/-! ### Part 3: Splicing a Path with a Polyline -/

private lemma subpath_inj {x y : P} (f : Path x y) (hf : Function.Injective f)
    {a b : unitInterval} (hab : a < b) :
    Function.Injective (f.subpath a b) := by
  intro u v huv
  have h1 := congrArg Subtype.val (hf huv)
  simp only [Icc.convexComb] at h1
  have hba : (b : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have h2 : ((u : ℝ) - (v : ℝ)) * ((b : ℝ) - (a : ℝ)) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact Subtype.ext (sub_eq_zero.mp h3)
  · exact (hba h3).elim

/-- Trim a polyline `Q` from `f s₀` to `f s₃` against `f|[0, s₀]` and `f|[s₃, 1]` using first and
last contact points. -/
private lemma trim_polyline_to_path {x y : P} (f : Path x y) (hf : Function.Injective f)
    {s₀ s₃ : unitInterval} (_hs₀ : 0 < s₀) (hs : s₀ < s₃) (_hs₃ : s₃ < 1)
    (Q : Polyline) (hQ0 : Q.v 0 = f s₀) (hQ1 : Q.v (Fin.last Q.n) = f s₃)
    (hxQ : x ∉ Q.range) (hyQ : y ∉ Q.range) :
    ∃ (u₁ u₂ : unitInterval) (P_mid : Polyline),
      0 < u₁ ∧ u₁ ≤ s₀ ∧ s₃ ≤ u₂ ∧ u₂ < 1 ∧
      P_mid.v 0 = f u₁ ∧ P_mid.v (Fin.last P_mid.n) = f u₂ ∧
      P_mid.range ⊆ Q.range ∧
      (∀ p ∈ P_mid.range, p ∈ f '' Icc 0 u₁ → p = f u₁) ∧
      (∀ p ∈ P_mid.range, p ∈ f '' Icc u₂ 1 → p = f u₂) := by
  -- First hit of f|[0, s₀] on Q.range
  have hcl1 : IsClosed (Icc (0 : unitInterval) s₀ ∩ f ⁻¹' Q.range) :=
    isClosed_Icc.inter (Q.isClosed_range.preimage f.continuous)
  have hne1 : (Icc (0 : unitInterval) s₀ ∩ f ⁻¹' Q.range).Nonempty :=
    ⟨s₀, ⟨unitInterval.nonneg', le_rfl⟩, show f s₀ ∈ Q.range from hQ0 ▸ Q.start_mem_range⟩
  obtain ⟨u₁, ⟨hu₁_icc, hu₁_mem⟩, hu₁_min⟩ := hcl1.isCompact.exists_isLeast hne1
  have hu₁_pos : 0 < u₁ := lt_of_le_of_ne unitInterval.nonneg' (by
    intro he; subst he; exact hxQ (f.source ▸ hu₁_mem))
  have hfu₁_ne : f u₁ ≠ Q.v (Fin.last Q.n) := by
    rw [hQ1]; exact hf.ne (lt_of_le_of_lt hu₁_icc.2 hs).ne
  obtain ⟨Q₁, hQ₁0, hQ₁1, hQ₁sub⟩ := Q.exists_suffix hu₁_mem hfu₁_ne
  -- Last hit of f|[s₃, 1] on Q₁.range
  have hcl2 : IsClosed (Icc s₃ (1 : unitInterval) ∩ f ⁻¹' Q₁.range) :=
    isClosed_Icc.inter (Q₁.isClosed_range.preimage f.continuous)
  have hne2 : (Icc s₃ (1 : unitInterval) ∩ f ⁻¹' Q₁.range).Nonempty :=
    ⟨s₃, ⟨le_rfl, unitInterval.le_one'⟩, show f s₃ ∈ Q₁.range from (hQ₁1.trans hQ1) ▸ Q₁.end_mem_range⟩
  obtain ⟨u₂, ⟨hu₂_icc, hu₂_mem⟩, hu₂_max⟩ := hcl2.isCompact.exists_isGreatest hne2
  have hu₂_lt1 : u₂ < 1 := lt_of_le_of_ne unitInterval.le_one' (by
    intro he; subst he; exact hyQ (hQ₁sub (f.target ▸ hu₂_mem)))
  have hfu₂_ne : f u₂ ≠ Q₁.v 0 := by
    rw [hQ₁0]; exact hf.ne (lt_of_le_of_lt hu₁_icc.2 (lt_of_lt_of_le hs hu₂_icc.1)).ne'
  obtain ⟨P_mid, hP0, hP1, hPsub⟩ := Q₁.exists_prefix hu₂_mem hfu₂_ne
  refine ⟨u₁, u₂, P_mid, hu₁_pos, hu₁_icc.2, hu₂_icc.1, hu₂_lt1, hP0.trans hQ₁0, hP1,
    hPsub.trans hQ₁sub, ?_, ?_⟩
  · rintro p hp ⟨t, ht, rfl⟩
    have ht_in : t ∈ Icc (0 : unitInterval) s₀ ∩ f ⁻¹' Q.range :=
      ⟨⟨ht.1, ht.2.trans hu₁_icc.2⟩, hQ₁sub (hPsub hp)⟩
    have hle : u₁ ≤ t := hu₁_min ht_in
    rw [le_antisymm ht.2 hle]
  · rintro p hp ⟨t, ht, rfl⟩
    have ht_in : t ∈ Icc s₃ (1 : unitInterval) ∩ f ⁻¹' Q₁.range :=
      ⟨⟨hu₂_icc.1.trans ht.1, ht.2⟩, hPsub hp⟩
    have hge : t ≤ u₂ := hu₂_max ht_in
    rw [le_antisymm hge ht.1]

/-- Splice `f|[0, u₁]`, `g`, and `f|[u₂, 1]` into a single injective `Path x y`. -/
private lemma join_three_paths {x y : P} (f : Path x y) (hf : Function.Injective f)
    {u₁ u₂ : unitInterval} (hu₁ : 0 < u₁) (hu : u₁ < u₂) (hu₂ : u₂ < 1)
    (g : Path (f u₁) (f u₂)) (hg : Function.Injective g)
    (h1 : ∀ p ∈ Set.range g, p ∈ f '' Icc 0 u₁ → p = f u₁)
    (h2 : ∀ p ∈ Set.range g, p ∈ f '' Icc u₂ 1 → p = f u₂) :
    ∃ h : Path x y, Function.Injective h ∧
      Set.range h = f '' Icc 0 u₁ ∪ Set.range g ∪ f '' Icc u₂ 1 := by
  let f1 : Path x (f u₁) := (f.subpath 0 u₁).cast f.source.symm rfl
  let f2 : Path (f u₂) y := (f.subpath u₂ 1).cast rfl f.target.symm
  have hf1_inj : Function.Injective f1 := subpath_inj f hf hu₁
  have hf2_inj : Function.Injective f2 := subpath_inj f hf hu₂
  have hf1_ran : Set.range f1 = f '' Icc 0 u₁ := f.range_subpath_of_le 0 u₁ hu₁.le
  have hf2_ran : Set.range f2 = f '' Icc u₂ 1 := f.range_subpath_of_le u₂ 1 hu₂.le
  have h12_inj : Function.Injective (f1.trans g) :=
    injective_join f1 g hf1_inj hg (fun w hw1 hw2 => h1 w hw2 (hf1_ran ▸ hw1))
  refine ⟨(f1.trans g).trans f2, injective_join (f1.trans g) f2 h12_inj hf2_inj ?_, ?_⟩
  · intro w hw1 hw2
    rw [Path.trans_range, hf1_ran] at hw1
    rw [hf2_ran] at hw2
    rcases hw1 with ⟨s, hs, rfl⟩ | hwg
    · obtain ⟨t, ht, hst⟩ := hw2
      have := hf hst.symm
      subst this
      exact (lt_of_le_of_lt hs.2 (lt_of_lt_of_le hu ht.1)).false.elim
    · exact h2 w hwg hw2
  · rw [Path.trans_range, Path.trans_range, hf1_ran, hf2_ran]

/-! ### Part 4: Polygonal Rerouting Along `P_a` to Achieve `|P_a ∩ P_b'| ≤ 1` -/

/-- Minimum positive distance from a compact set to a disjoint closed set. -/
private lemma exists_pos_dist_compact_closed {A B : Set P} (hA : IsCompact A) (hB : IsClosed B)
    (hdisj : Disjoint A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨1, one_pos, fun _ h => h.elim⟩
  have hopen : IsOpen Bᶜ := hB.isOpen_compl
  have hsub : A ⊆ Bᶜ := fun a ha h => Set.disjoint_left.mp hdisj ha h
  have hcov : ∀ a ∈ A, ∃ r : ℝ, 0 < r ∧ Metric.ball a (2 * r) ⊆ Bᶜ := by
    intro a ha
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hopen a (hsub ha)
    exact ⟨R / 2, half_pos hR, by rwa [mul_div_cancel₀ _ (two_ne_zero)]⟩
  choose r hr_pos hr_ball using hcov
  have hcover : A ⊆ ⋃ a : {x // x ∈ A}, Metric.ball a.1 (r a.1 a.2) := fun a ha =>
    mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (hr_pos a ha)⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover
    (fun a : {x // x ∈ A} => Metric.ball a.1 (r a.1 a.2))
    (fun _ => Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAne
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hs ha₀)
    exact ⟨i, hi⟩
  let δ := s.inf' hs_ne (fun a => r a.1 a.2)
  have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun a _ => hr_pos a.1 a.2
  refine ⟨δ, hδ, fun a ha b hb => ?_⟩
  obtain ⟨i, hi, hai⟩ := mem_iUnion₂.mp (hs ha)
  have hle : δ ≤ r i.1 i.2 := Finset.inf'_le (fun a => r a.1 a.2) hi
  have h2r : 2 * r i.1 i.2 ≤ dist b i.1 := by
    by_contra hlt; push Not at hlt
    exact hr_ball i.1 i.2 (Metric.mem_ball.mpr hlt) hb
  have htri : dist b i.1 ≤ dist a b + dist a i.1 := by
    rw [dist_comm a b]; exact dist_triangle b a i.1
  have hai' : dist a i.1 < r i.1 i.2 := Metric.mem_ball.mp hai
  linarith

/-- Unit direction vector of segment `j` of a polyline `A`. -/
private noncomputable def Polyline.uSeg (A : Polyline) (j : Fin A.n) : P :=
  unitVec (A.v j.castSucc) (A.v j.succ)

private lemma Polyline.norm_uSeg (A : Polyline) (j : Fin A.n) : ‖A.uSeg j‖ = 1 :=
  norm_unitVec (A.step_ne j)

private lemma Polyline.uSeg_not_neg (A : Polyline) {k : ℕ} (hk0 : 0 < k) (hkn : k < A.n) :
    A.uSeg ⟨k - 1, by omega⟩ ≠ -A.uSeg ⟨k, hkn⟩ := by
  let jL : Fin A.n := ⟨k - 1, by omega⟩
  let jR : Fin A.n := ⟨k, hkn⟩
  have hsucc : jL.succ = jR.castSucc := by ext; simp [jL, jR]; omega
  have hne1 : A.v jL.castSucc ≠ A.v jR.castSucc := by rw [← hsucc]; exact A.step_ne jL
  have hne2 : A.v jR.castSucc ≠ A.v jR.succ := A.step_ne jR
  have hinter : ∀ p ∈ segment ℝ (A.v jL.castSucc) (A.v jR.castSucc),
      p ∈ segment ℝ (A.v jR.castSucc) (A.v jR.succ) → p = A.v jR.castSucc := by
    intro p hp1 hp2
    rw [← hsucc] at hp1
    have hlt : jL < jR := by change k - 1 < k; omega
    obtain ⟨_, hp⟩ := A.simple jL jR hlt p hp1 hp2
    rwa [← hsucc]
  have hres := unitVec_not_neg_of_seg_inter hne1 hne2 hinter
  have h1 : A.uSeg jL = unitVec (A.v jL.castSucc) (A.v jR.castSucc) := by
    dsimp [Polyline.uSeg]; rw [hsucc]
  change A.uSeg jL ≠ -A.uSeg jR
  rw [h1]
  exact hres

/-- Miter offset vector at interior vertex `k` of a polyline `A`. -/
private noncomputable def Polyline.mVec (A : Polyline) (σ : ℝ) (k : Fin (A.n + 1)) : P :=
  if h : 0 < k.val ∧ k.val < A.n then
    miter σ (A.uSeg ⟨k.val - 1, by omega⟩) (A.uSeg ⟨k.val, h.2⟩)
  else 0

/-- Any point of `A.range` avoiding all segments non-incident to interior vertex `idx` lies on
one of the two rays from `A.v idx` along the incident segments. -/
private lemma Polyline.mem_rays_at_vertex (A : Polyline) {idx : Fin (A.n + 1)}
    (h0 : 0 < idx.val) (hn : idx.val < A.n) {x : P} (hxA : x ∈ A.range)
    (hfar : ∀ l : Fin A.n, l.val + 1 ≠ idx.val → l.val ≠ idx.val → x ∉ A.seg l) :
    (∃ t : ℝ, 0 ≤ t ∧ x - A.v idx = (-t) • A.uSeg ⟨idx.val - 1, by omega⟩) ∨
    (∃ t : ℝ, 0 ≤ t ∧ x - A.v idx = t • A.uSeg ⟨idx.val, hn⟩) := by
  obtain ⟨l, hl⟩ := mem_iUnion.mp hxA
  by_cases h1 : l.val + 1 = idx.val
  · left
    let jL : Fin A.n := ⟨idx.val - 1, by omega⟩
    have hl_eq : l = jL := by ext; simp [jL]; omega
    rw [hl_eq] at hl
    have hsucc : jL.succ = idx := by ext; simp [jL]; omega
    obtain ⟨t, ⟨ht0, ht1⟩, hxt⟩ := mem_segment_iff.mp hl
    refine ⟨(1 - t) * ‖A.v jL.succ - A.v jL.castSucc‖, mul_nonneg (by linarith) (norm_nonneg _), ?_⟩
    have h2 : x - A.v jL.succ = -(1 - t) • (A.v jL.succ - A.v jL.castSucc) := by rw [hxt]; module
    have hsub := sub_eq_norm_smul_unitVec (A.v jL.castSucc) (A.v jL.succ)
    conv_lhs => rw [← hsucc, h2, hsub]
    rw [smul_smul, neg_mul]; rfl
  · by_cases h2 : l.val = idx.val
    · right
      let jR : Fin A.n := ⟨idx.val, hn⟩
      have hl_eq : l = jR := by ext; simp [jR]; exact h2
      rw [hl_eq] at hl
      have hcast : jR.castSucc = idx := by ext; simp [jR]
      obtain ⟨t, ⟨ht0, ht1⟩, hxt⟩ := mem_segment_iff.mp hl
      refine ⟨t * ‖A.v jR.succ - A.v jR.castSucc‖, mul_nonneg ht0 (norm_nonneg _), ?_⟩
      have h3 : x - A.v jR.castSucc = t • (A.v jR.succ - A.v jR.castSucc) := by rw [hxt]; module
      have hsub := sub_eq_norm_smul_unitVec (A.v jR.castSucc) (A.v jR.succ)
      conv_lhs => rw [← hcast, h3, hsub]
      rw [smul_smul]; rfl
    · exact (hfar l h1 h2 hl).elim

/-- If segment `[w, A.v idx]` meets `A.range` only at `A.v idx`, then `unitVec (A.v idx) w`
avoids both incident rays of `A` at `idx`. -/
private lemma Polyline.incoming_avoids_rays (A : Polyline) {idx : Fin (A.n + 1)}
    (h0 : 0 < idx.val) (hn : idx.val < A.n) {w : P} (hqw : A.v idx ≠ w)
    (hseg_only : ∀ x ∈ segment ℝ w (A.v idx), x ∈ A.range → x = A.v idx) :
    (∀ t : ℝ, 0 ≤ t → unitVec (A.v idx) w ≠ (-t) • A.uSeg ⟨idx.val - 1, by omega⟩) ∧
    (∀ t : ℝ, 0 ≤ t → unitVec (A.v idx) w ≠ t • A.uSeg ⟨idx.val, hn⟩) := by
  let q := A.v idx
  let jL : Fin A.n := ⟨idx.val - 1, by omega⟩
  let jR : Fin A.n := ⟨idx.val, hn⟩
  have hjL_succ : jL.succ = idx := by ext; simp [jL]; omega
  have hjR_cast : jR.castSucc = idx := by ext; simp [jR]
  constructor
  · intro t ht heq
    have ht1 : t = 1 := by
      have h1 := congrArg (fun x => ‖x‖) heq
      rw [norm_unitVec hqw, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht,
        A.norm_uSeg jL, mul_one] at h1
      exact h1.symm
    subst ht1
    set r := min ‖w - q‖ ‖A.v jL.succ - A.v jL.castSucc‖ / 2
    have hr : 0 < r := half_pos (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hqw.symm))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (A.step_ne jL).symm)))
    let x := q + r • unitVec q w
    have hx_ne : x ≠ q := by
      intro h; have h1 : r • unitVec q w = 0 := by simpa [x] using sub_eq_zero.mpr h
      rcases smul_eq_zero.mp h1 with h2 | h2
      · linarith
      · have := norm_unitVec hqw; rw [h2, norm_zero] at this; norm_num at this
    have hx_wq : x ∈ segment ℝ w q := by
      rw [segment_symm, mem_segment_iff]
      refine ⟨r / ‖w - q‖, ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hqw.symm))]
        have : r ≤ ‖w - q‖ / 2 := by
          dsimp [r]; linarith [min_le_left ‖w - q‖ ‖A.v jL.succ - A.v jL.castSucc‖]
        linarith [norm_nonneg (w - q)]
      · have h1 : (1 - r / ‖w - q‖) • q + (r / ‖w - q‖) • w = q + (r / ‖w - q‖) • (w - q) := by module
        rw [h1, div_norm_smul_sub]
    have hx_segL : x ∈ A.seg jL := by
      rw [Polyline.seg, mem_segment_iff]
      set L := ‖A.v jL.succ - A.v jL.castSucc‖
      have hLpos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (A.step_ne jL).symm)
      refine ⟨1 - r / L, ⟨?_, ?_⟩, ?_⟩
      · have : r ≤ L / 2 := by
          dsimp [r, L]; linarith [min_le_right ‖w - q‖ ‖A.v jL.succ - A.v jL.castSucc‖]
        rw [sub_nonneg, div_le_one hLpos]; linarith
      · have : 0 ≤ r / L := by positivity
        linarith
      · have h1 : (1 - (1 - r / L)) • A.v jL.castSucc + (1 - r / L) • A.v jL.succ =
            A.v jL.succ - (r / L) • (A.v jL.succ - A.v jL.castSucc) := by module
        rw [h1, div_norm_smul_sub]
        have huL : unitVec (A.v jL.castSucc) (A.v jL.succ) = A.uSeg jL := rfl
        rw [huL, hjL_succ]
        change q + r • unitVec q w = q - r • A.uSeg jL
        rw [heq, neg_one_smul, smul_neg, sub_eq_add_neg]
    exact hx_ne (hseg_only x hx_wq (mem_iUnion.mpr ⟨jL, hx_segL⟩))
  · intro t ht heq
    have ht1 : t = 1 := by
      have h1 := congrArg (fun x => ‖x‖) heq
      rw [norm_unitVec hqw, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
        A.norm_uSeg jR, mul_one] at h1
      exact h1.symm
    subst ht1
    set r := min ‖w - q‖ ‖A.v jR.succ - A.v jR.castSucc‖ / 2
    have hr : 0 < r := half_pos (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hqw.symm))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (A.step_ne jR).symm)))
    let x := q + r • unitVec q w
    have hx_ne : x ≠ q := by
      intro h; have h1 : r • unitVec q w = 0 := by simpa [x] using sub_eq_zero.mpr h
      rcases smul_eq_zero.mp h1 with h2 | h2
      · linarith
      · have := norm_unitVec hqw; rw [h2, norm_zero] at this; norm_num at this
    have hx_wq : x ∈ segment ℝ w q := by
      rw [segment_symm, mem_segment_iff]
      refine ⟨r / ‖w - q‖, ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hqw.symm))]
        have : r ≤ ‖w - q‖ / 2 := by
          dsimp [r]; linarith [min_le_left ‖w - q‖ ‖A.v jR.succ - A.v jR.castSucc‖]
        linarith [norm_nonneg (w - q)]
      · have h1 : (1 - r / ‖w - q‖) • q + (r / ‖w - q‖) • w = q + (r / ‖w - q‖) • (w - q) := by module
        rw [h1, div_norm_smul_sub]
    have hx_segR : x ∈ A.seg jR := by
      rw [Polyline.seg, mem_segment_iff]
      set L := ‖A.v jR.succ - A.v jR.castSucc‖
      have hLpos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (A.step_ne jR).symm)
      refine ⟨r / L, ⟨by positivity, ?_⟩, ?_⟩
      · have : r ≤ L / 2 := by
          dsimp [r, L]; linarith [min_le_right ‖w - q‖ ‖A.v jR.succ - A.v jR.castSucc‖]
        rw [div_le_one hLpos]; linarith
      · have h1 : (1 - r / L) • A.v jR.castSucc + (r / L) • A.v jR.succ =
            A.v jR.castSucc + (r / L) • (A.v jR.succ - A.v jR.castSucc) := by module
        rw [h1, div_norm_smul_sub]
        have huR : unitVec (A.v jR.castSucc) (A.v jR.succ) = A.uSeg jR := rfl
        rw [huR, hjR_cast]
        change q + r • unitVec q w = q + r • A.uSeg jR
        rw [heq, one_smul]
    exact hx_ne (hseg_only x hx_wq (mem_iUnion.mpr ⟨jR, hx_segR⟩))

/-- An interior offset segment of `A` is disjoint from `A.range` when `η` is small enough. -/
private lemma Polyline.offset_seg_disjoint (A : Polyline) {σ η d_nonadj : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hη : 0 < η)
    (hd_nonadj : ∀ j l : Fin A.n, j.val + 1 < l.val ∨ l.val + 1 < j.val →
      ∀ x ∈ A.seg j, ∀ y ∈ A.seg l, d_nonadj ≤ dist x y)
    {j : Fin A.n} (hj_pos : 0 < j.val) (hj_lt : j.val + 1 < A.n)
    (hη_far : η * ‖A.mVec σ j.castSucc‖ < d_nonadj ∧ η * ‖A.mVec σ j.succ‖ < d_nonadj)
    (hη_len : η * (‖A.mVec σ j.castSucc‖ + ‖A.mVec σ j.succ‖) < ‖A.v j.succ - A.v j.castSucc‖) :
    Disjoint (segment ℝ (A.v j.castSucc + η • A.mVec σ j.castSucc)
      (A.v j.succ + η • A.mVec σ j.succ)) A.range := by
  rw [Set.disjoint_left]
  intro x hx hxA
  obtain ⟨l, hl⟩ := mem_iUnion.mp hxA
  by_cases hfar : j.val + 1 < l.val ∨ l.val + 1 < j.val
  · obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_segment_iff.mp hx
    let y := (1 - t) • A.v j.castSucc + t • A.v j.succ
    have hy : y ∈ A.seg j := mem_segment_iff.mpr ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hd := hd_nonadj j l hfar y hy _ hl
    have hxy : dist ((1 - t) • (A.v j.castSucc + η • A.mVec σ j.castSucc) +
        t • (A.v j.succ + η • A.mVec σ j.succ)) y < d_nonadj := by
      rw [dist_eq_norm]
      have hdiff : ((1 - t) • (A.v j.castSucc + η • A.mVec σ j.castSucc) +
          t • (A.v j.succ + η • A.mVec σ j.succ)) - y =
          ((1 - t) * η) • A.mVec σ j.castSucc + (t * η) • A.mVec σ j.succ := by dsimp [y]; module
      rw [hdiff]
      have htri := norm_add_le (((1 - t) * η) • A.mVec σ j.castSucc) ((t * η) • A.mVec σ j.succ)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by linarith) hη.le),
        abs_of_nonneg (mul_nonneg ht0 hη.le)] at htri
      have h1 : (1 - t) * (η * ‖A.mVec σ j.castSucc‖) + t * (η * ‖A.mVec σ j.succ‖) < d_nonadj := by
        by_cases ht : t = 0
        · subst ht; linarith [hη_far.1]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
          nlinarith [hη_far.1, hη_far.2]
      linarith
    rw [dist_comm] at hxy
    linarith
  · let jPrev : Fin A.n := ⟨j.val - 1, by omega⟩
    let jNext : Fin A.n := ⟨j.val + 1, hj_lt⟩
    have hm0_eq : A.mVec σ j.castSucc = miter σ (A.uSeg jPrev) (A.uSeg j) := by
      simp only [Polyline.mVec, Fin.val_castSucc, hj_pos, j.isLt, and_self, dite_true, jPrev]
    have hm1_eq : A.mVec σ j.succ = miter σ (A.uSeg j) (A.uSeg jNext) := by
      simp only [Polyline.mVec, Fin.val_succ, show 0 < j.val + 1 by omega, hj_lt, and_self, dite_true]
      congr 1
    have hη_sm : η * (‖miter σ (A.uSeg jPrev) (unitVec (A.v j.castSucc) (A.v j.succ))‖ +
        ‖miter σ (unitVec (A.v j.castSucc) (A.v j.succ)) (A.uSeg jNext)‖) <
        ‖A.v j.succ - A.v j.castSucc‖ := by
      change η * (‖miter σ (A.uSeg jPrev) (A.uSeg j)‖ + ‖miter σ (A.uSeg j) (A.uSeg jNext)‖) < _
      rwa [← hm0_eq, ← hm1_eq]
    have hx' : x ∈ segment ℝ (A.v j.castSucc + η • miter σ (A.uSeg jPrev) (unitVec (A.v j.castSucc) (A.v j.succ)))
        (A.v j.succ + η • miter σ (unitVec (A.v j.castSucc) (A.v j.succ)) (A.uSeg jNext)) := by
      change x ∈ segment ℝ (A.v j.castSucc + η • miter σ (A.uSeg jPrev) (A.uSeg j))
        (A.v j.succ + η • miter σ (A.uSeg j) (A.uSeg jNext))
      rwa [← hm0_eq, ← hm1_eq]
    have hloc := offset_seg_disjoint_local hσ (A.step_ne j) (A.norm_uSeg jPrev) (A.norm_uSeg jNext)
      (A.uSeg_not_neg hj_pos j.isLt)
      (by simpa [Polyline.uSeg, jNext] using A.uSeg_not_neg (k := j.val + 1) (by omega) hj_lt)
      hη hη_sm x hx'
    by_cases hlj : l = j
    · rw [hlj] at hl; exact hloc.1 hl
    · by_cases hlprev : l = jPrev
      · rw [hlprev] at hl
        have hsucc : jPrev.succ = j.castSucc := by ext; simp [jPrev]; omega
        obtain ⟨t, ⟨ht0, ht1⟩, hxt⟩ := mem_segment_iff.mp hl
        have hsub := sub_eq_norm_smul_unitVec (A.v jPrev.castSucc) (A.v jPrev.succ)
        have hxeq : x = A.v j.castSucc - ((1 - t) * ‖A.v jPrev.succ - A.v jPrev.castSucc‖) • A.uSeg jPrev := by
          have h1 : x = A.v jPrev.succ - (1 - t) • (A.v jPrev.succ - A.v jPrev.castSucc) := by rw [hxt]; module
          calc x = A.v jPrev.succ - (1 - t) • (A.v jPrev.succ - A.v jPrev.castSucc) := h1
            _ = A.v jPrev.succ - (1 - t) • (‖A.v jPrev.succ - A.v jPrev.castSucc‖ • A.uSeg jPrev) := by
              conv_lhs => rw [hsub]
              rfl
            _ = A.v j.castSucc - ((1 - t) * ‖A.v jPrev.succ - A.v jPrev.castSucc‖) • A.uSeg jPrev := by rw [hsucc, smul_smul]
        exact hloc.2.1 _ (mul_nonneg (by linarith) (norm_nonneg _)) hxeq
      · have hlnext : l = jNext := by
          ext; simp only [jNext]
          have hne1 : l.val ≠ j.val := fun h => hlj (Fin.ext h)
          have hne2 : l.val ≠ j.val - 1 := fun h => hlprev (Fin.ext h)
          omega
        rw [hlnext] at hl
        have hcast : jNext.castSucc = j.succ := by ext; simp [jNext]
        obtain ⟨t, ⟨ht0, ht1⟩, hxt⟩ := mem_segment_iff.mp hl
        have hsub := sub_eq_norm_smul_unitVec (A.v jNext.castSucc) (A.v jNext.succ)
        have hxeq : x = A.v j.succ + (t * ‖A.v jNext.succ - A.v jNext.castSucc‖) • A.uSeg jNext := by
          have h1 : x = A.v jNext.castSucc + t • (A.v jNext.succ - A.v jNext.castSucc) := by rw [hxt]; module
          calc x = A.v jNext.castSucc + t • (A.v jNext.succ - A.v jNext.castSucc) := h1
            _ = A.v jNext.castSucc + t • (‖A.v jNext.succ - A.v jNext.castSucc‖ • A.uSeg jNext) := by
              conv_lhs => rw [hsub]
              rfl
            _ = A.v j.succ + (t * ‖A.v jNext.succ - A.v jNext.castSucc‖) • A.uSeg jNext := by rw [hcast, smul_smul]
        exact hloc.2.2 _ (mul_nonneg ht0 (norm_nonneg _)) hxeq

/-- Assemble the rerouted polygonal chain and loop-erase it to a simple polyline meeting `Pa.range`
in at most `{A.v i₂}`. -/
private lemma assemble_rerouted_polyline (Pa Pb A : Polyline) {Open_mid : Set P}
    {k₁ k₂ : Fin Pb.n} {i₁ i₂ : Fin (A.n + 1)} (hi₁_lt_i₂ : i₁ < i₂)
    {z₁ z₂ : P} {σ₁ σ₂ η : ℝ}
    (hk₁_min : ∀ k : Fin Pb.n, k < k₁ → Disjoint (Pb.seg k) Pa.range)
    (hk₂_max : ∀ k : Fin Pb.n, k₂ < k → Disjoint (Pb.seg k) Pa.range)
    (hseg_pre_z1 : segment ℝ (Pb.v k₁.castSucc) z₁ ⊆ Pb.range ∧
      Disjoint (segment ℝ (Pb.v k₁.castSucc) z₁) Pa.range)
    (hseg_z2_suf : segment ℝ z₂ (Pb.v k₂.succ) ⊆ Pb.range ∧
      Disjoint (segment ℝ z₂ (Pb.v k₂.succ)) Pa.range)
    (hconn1_ok : segment ℝ z₁ (A.v i₁ + η • A.mVec σ₁ i₁) ⊆ Open_mid ∧
      Disjoint (segment ℝ z₁ (A.v i₁ + η • A.mVec σ₁ i₁)) Pa.range)
    (hconn2_ok : segment ℝ (A.v i₂ + η • A.mVec σ₂ i₂) z₂ ⊆ Open_mid ∧
      Disjoint (segment ℝ (A.v i₂ + η • A.mVec σ₂ i₂) z₂) Pa.range)
    (hbridge_ok : segment ℝ (A.v i₂ + η • A.mVec σ₁ i₂) (A.v i₂ + η • A.mVec σ₂ i₂) ⊆ Open_mid ∧
      ∀ x ∈ segment ℝ (A.v i₂ + η • A.mVec σ₁ i₂) (A.v i₂ + η • A.mVec σ₂ i₂), x ∈ Pa.range → x = A.v i₂)
    (hoff_ok : ∀ (j : Fin A.n), i₁.val ≤ j.val → j.val < i₂.val →
      segment ℝ (A.v j.castSucc + η • A.mVec σ₁ j.castSucc) (A.v j.succ + η • A.mVec σ₁ j.succ) ⊆ Open_mid ∧
      Disjoint (segment ℝ (A.v j.castSucc + η • A.mVec σ₁ j.castSucc) (A.v j.succ + η • A.mVec σ₁ j.succ)) Pa.range) :
    ∃ Pb' : Polyline,
      Pb'.v 0 = Pb.v 0 ∧ Pb'.v (Fin.last Pb'.n) = Pb.v (Fin.last Pb.n) ∧
      Pb'.range ⊆ Pb.range ∪ Open_mid ∧
      (Pb'.range ∩ Pa.range).Subsingleton := by
  let gPre : Fin (k₁.val + 1) → P := fun i => Pb.v ⟨i.val, by omega⟩
  let gOff : Fin ((i₂.val - i₁.val) + 1) → P := fun d =>
    A.v ⟨i₁.val + d.val, by omega⟩ + η • A.mVec σ₁ ⟨i₁.val + d.val, by omega⟩
  let gSuf : Fin ((Pb.n - k₂.val - 1) + 1) → P := fun d =>
    Pb.v ⟨k₂.val + 1 + d.val, by omega⟩
  let L_pre : List P := List.ofFn gPre
  let L_off_core : List P := List.ofFn gOff
  let L_suf : List P := List.ofFn gSuf
  let L_mid : List P := [z₁] ++ L_off_core ++ [A.v i₂ + η • A.mVec σ₂ i₂, z₂]
  let L : List P := L_pre ++ L_mid ++ L_suf
  have hL_pre_head : L_pre.head? = some (Pb.v 0) := by
    rw [ofFn_head?]; rfl
  have hL_pre_last : L_pre.getLast? = some (Pb.v k₁.castSucc) := by
    rw [ofFn_getLast?]; rfl
  have hL_off_head : L_off_core.head? = some (A.v i₁ + η • A.mVec σ₁ i₁) := by
    rw [ofFn_head?]
    have hidx : (⟨i₁.val + (0 : Fin ((i₂.val - i₁.val) + 1)).val, by omega⟩ : Fin (A.n + 1)) = i₁ := by
      ext; simp
    change some (A.v ⟨i₁.val + (0 : Fin ((i₂.val - i₁.val) + 1)).val, _⟩ +
      η • A.mVec σ₁ ⟨i₁.val + (0 : Fin ((i₂.val - i₁.val) + 1)).val, _⟩) = _
    rw [hidx]
  have hL_off_last : L_off_core.getLast? = some (A.v i₂ + η • A.mVec σ₁ i₂) := by
    rw [ofFn_getLast?]
    have hidx : (⟨i₁.val + (Fin.last (i₂.val - i₁.val)).val, by omega⟩ : Fin (A.n + 1)) = i₂ := by
      ext; simp; omega
    change some (A.v ⟨i₁.val + (Fin.last (i₂.val - i₁.val)).val, _⟩ +
      η • A.mVec σ₁ ⟨i₁.val + (Fin.last (i₂.val - i₁.val)).val, _⟩) = _
    rw [hidx]
  have hL_suf_head : L_suf.head? = some (Pb.v k₂.succ) := by
    rw [ofFn_head?]; rfl
  have hL_suf_last : L_suf.getLast? = some (Pb.v (Fin.last Pb.n)) := by
    rw [ofFn_getLast?]
    congr 1; exact congrArg Pb.v (Fin.ext (by simp; omega))
  have hL_mid_head : L_mid.head? = some z₁ := rfl
  have hL_mid_last : L_mid.getLast? = some z₂ := by
    rw [show L_mid = ([z₁] ++ L_off_core) ++ [A.v i₂ + η • A.mVec σ₂ i₂, z₂] from rfl,
      List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have hL_head : L.head? = some (Pb.v 0) := by
    dsimp [L]
    rw [List.append_assoc, List.head?_append_of_ne_nil _ (by intro h; rw [h] at hL_pre_head; simp at hL_pre_head)]
    exact hL_pre_head
  have hL_last : L.getLast? = some (Pb.v (Fin.last Pb.n)) := by
    dsimp [L]
    rw [List.getLast?_append_of_ne_nil _ (by intro h; rw [h] at hL_suf_head; simp at hL_suf_head)]
    exact hL_suf_last
  have hCR_pre : chainRange L_pre ⊆ Pb.range ∧ Disjoint (chainRange L_pre) Pa.range := by
    rw [chainRange_ofFn]
    constructor
    · refine iUnion_subset fun i => subset_iUnion_of_subset ⟨i.val, by omega⟩ Subset.rfl
    · rw [Set.disjoint_iUnion_left]
      intro i
      exact hk₁_min ⟨i.val, by omega⟩ (by change i.val < k₁.val; exact i.isLt)
  have hCR_suf : chainRange L_suf ⊆ Pb.range ∧ Disjoint (chainRange L_suf) Pa.range := by
    rw [chainRange_ofFn]
    constructor
    · refine iUnion_subset fun d => subset_iUnion_of_subset ⟨k₂.val + 1 + d.val, by omega⟩ Subset.rfl
    · rw [Set.disjoint_iUnion_left]
      intro d
      exact hk₂_max ⟨k₂.val + 1 + d.val, by omega⟩ (by change k₂.val < k₂.val + 1 + d.val; omega)
  have hCR_off : chainRange L_off_core ⊆ Open_mid ∧ Disjoint (chainRange L_off_core) Pa.range := by
    rw [chainRange_ofFn]
    constructor
    · refine iUnion_subset fun d => ?_
      let j : Fin A.n := ⟨i₁.val + d.val, by omega⟩
      have hseg_eq : segment ℝ (gOff d.castSucc) (gOff d.succ) =
          segment ℝ (A.v j.castSucc + η • A.mVec σ₁ j.castSucc) (A.v j.succ + η • A.mVec σ₁ j.succ) := by
        have h1 : (⟨i₁.val + d.val, by omega⟩ : Fin (A.n + 1)) = j.castSucc := by ext; simp [j]
        have h2 : (⟨i₁.val + (d.val + 1), by omega⟩ : Fin (A.n + 1)) = j.succ := by ext; simp [j]; omega
        dsimp [gOff]; rw [h1, h2]
      rw [hseg_eq]
      exact (hoff_ok j (by simp [j]) (by simp [j]; omega)).1
    · rw [Set.disjoint_iUnion_left]
      intro d
      let j : Fin A.n := ⟨i₁.val + d.val, by omega⟩
      have hseg_eq : segment ℝ (gOff d.castSucc) (gOff d.succ) =
          segment ℝ (A.v j.castSucc + η • A.mVec σ₁ j.castSucc) (A.v j.succ + η • A.mVec σ₁ j.succ) := by
        have h1 : (⟨i₁.val + d.val, by omega⟩ : Fin (A.n + 1)) = j.castSucc := by ext; simp [j]
        have h2 : (⟨i₁.val + (d.val + 1), by omega⟩ : Fin (A.n + 1)) = j.succ := by ext; simp [j]; omega
        dsimp [gOff]; rw [h1, h2]
      rw [hseg_eq]
      exact (hoff_ok j (by simp [j]) (by simp [j]; omega)).2
  have hCR_mid : chainRange L_mid =
      segment ℝ z₁ (A.v i₁ + η • A.mVec σ₁ i₁) ∪ chainRange L_off_core ∪
      segment ℝ (A.v i₂ + η • A.mVec σ₁ i₂) (A.v i₂ + η • A.mVec σ₂ i₂) ∪
      segment ℝ (A.v i₂ + η • A.mVec σ₂ i₂) z₂ := by
    have h1 : ([z₁] ++ L_off_core).getLast? = some (A.v i₂ + η • A.mVec σ₁ i₂) := by
      rw [List.getLast?_append_of_ne_nil _ (by intro h; rw [h] at hL_off_head; simp at hL_off_head)]
      exact hL_off_last
    rw [show L_mid = ([z₁] ++ L_off_core) ++ [A.v i₂ + η • A.mVec σ₂ i₂, z₂] from rfl,
      chainRange_append h1 (by rfl), chainRange_append (by rfl) hL_off_head]
    simp [chainRange, union_assoc]
  have hCR_L : chainRange L =
      chainRange L_pre ∪ segment ℝ (Pb.v k₁.castSucc) z₁ ∪ chainRange L_mid ∪
      segment ℝ z₂ (Pb.v k₂.succ) ∪ chainRange L_suf := by
    dsimp [L]
    have h1 : (L_pre ++ L_mid).getLast? = some z₂ := by
      rw [List.getLast?_append_of_ne_nil _ (by simp [L_mid])]; exact hL_mid_last
    rw [chainRange_append h1 hL_suf_head, chainRange_append hL_pre_last hL_mid_head]
  have hL_sub : chainRange L ⊆ Pb.range ∪ Open_mid := by
    intro x hx
    rw [hCR_L, hCR_mid] at hx
    rcases hx with ((((h | h) | (((h | h) | h) | h)) | h) | h)
    · exact Or.inl (hCR_pre.1 h)
    · exact Or.inl (hseg_pre_z1.1 h)
    · exact Or.inr (hconn1_ok.1 h)
    · exact Or.inr (hCR_off.1 h)
    · exact Or.inr (hbridge_ok.1 h)
    · exact Or.inr (hconn2_ok.1 h)
    · exact Or.inl (hseg_z2_suf.1 h)
    · exact Or.inl (hCR_suf.1 h)
  have hL_inter : ∀ x ∈ chainRange L, x ∈ Pa.range → x = A.v i₂ := by
    intro x hx hxA
    rw [hCR_L, hCR_mid] at hx
    rcases hx with ((((h | h) | (((h | h) | h) | h)) | h) | h)
    · exact (Set.disjoint_left.mp hCR_pre.2 h hxA).elim
    · exact (Set.disjoint_left.mp hseg_pre_z1.2 h hxA).elim
    · exact (Set.disjoint_left.mp hconn1_ok.2 h hxA).elim
    · exact (Set.disjoint_left.mp hCR_off.2 h hxA).elim
    · exact hbridge_ok.2 x h hxA
    · exact (Set.disjoint_left.mp hconn2_ok.2 h hxA).elim
    · exact (Set.disjoint_left.mp hseg_z2_suf.2 h hxA).elim
    · exact (Set.disjoint_left.mp hCR_suf.2 h hxA).elim
  rcases simplifyChain L hL_head hL_last with h | ⟨Pb', hPb'0, hPb'1, hPb'sub⟩
  · exact (Pb.start_ne_end h).elim
  · refine ⟨Pb', hPb'0, hPb'1, hPb'sub.trans hL_sub, ?_⟩
    intro x hx y hy
    rw [hL_inter x (hPb'sub hx.1) hx.2, hL_inter y (hPb'sub hy.1) hy.2]

/-- Locate the first and last contact points `q₁ ≠ q₂` of `Pb` along `Pa.range`. -/
private lemma first_last_contact (Pa Pb : Polyline)
    (hb_ends_not_a : Pb.v 0 ∉ Pa.range ∧ Pb.v (Fin.last Pb.n) ∉ Pa.range)
    (hsub0 : ¬ (Pb.range ∩ Pa.range).Subsingleton) :
    ∃ (k₁ k₂ : Fin Pb.n) (q₁ q₂ : P),
      q₁ ∈ Pa.range ∧ q₂ ∈ Pa.range ∧
      q₁ ∈ Pb.seg k₁ ∧ q₂ ∈ Pb.seg k₂ ∧
      q₁ ≠ Pb.v k₁.castSucc ∧ q₂ ≠ Pb.v k₂.succ ∧ q₁ ≠ q₂ ∧
      (∀ k : Fin Pb.n, k < k₁ → Disjoint (Pb.seg k) Pa.range) ∧
      (∀ k : Fin Pb.n, k₂ < k → Disjoint (Pb.seg k) Pa.range) ∧
      (∀ p ∈ segment ℝ (Pb.v k₁.castSucc) q₁, p ∈ Pa.range → p = q₁) ∧
      (∀ p ∈ segment ℝ q₂ (Pb.v k₂.succ), p ∈ Pa.range → p = q₂) := by
  classical
  have hne_inter : (Pb.range ∩ Pa.range).Nonempty := by
    by_contra h
    exact hsub0 (Set.not_nonempty_iff_eq_empty.mp h ▸ subsingleton_empty)
  let hitIdx : Finset (Fin Pb.n) := Finset.univ.filter fun k => (Pb.seg k ∩ Pa.range).Nonempty
  have hhit_ne : hitIdx.Nonempty := by
    obtain ⟨p, hpB, hpA⟩ := hne_inter
    obtain ⟨k, hk⟩ := mem_iUnion.mp hpB
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨p, hk, hpA⟩⟩⟩
  let k₁ : Fin Pb.n := hitIdx.min' hhit_ne
  let k₂ : Fin Pb.n := hitIdx.max' hhit_ne
  have hk₁_mem : (Pb.seg k₁ ∩ Pa.range).Nonempty := (Finset.mem_filter.mp (Finset.min'_mem hitIdx hhit_ne)).2
  have hk₂_mem : (Pb.seg k₂ ∩ Pa.range).Nonempty := (Finset.mem_filter.mp (Finset.max'_mem hitIdx hhit_ne)).2
  have hk₁_min : ∀ k : Fin Pb.n, k < k₁ → Disjoint (Pb.seg k) Pa.range := by
    intro k hk
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hmem : k ∈ hitIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ k, Set.nonempty_iff_ne_empty.mpr hne⟩
    exact (not_le_of_gt hk) (Finset.min'_le hitIdx k hmem)
  have hk₂_max : ∀ k : Fin Pb.n, k₂ < k → Disjoint (Pb.seg k) Pa.range := by
    intro k hk
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hmem : k ∈ hitIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ k, Set.nonempty_iff_ne_empty.mpr hne⟩
    exact (not_le_of_gt hk) (Finset.le_max' hitIdx k hmem)
  let f₁ := segPath (Pb.v k₁.castSucc) (Pb.v k₁.succ)
  let f₂ := segPath (Pb.v k₂.castSucc) (Pb.v k₂.succ)
  have hf₁_ne : (f₁ ⁻¹' Pa.range).Nonempty := by
    obtain ⟨p, hp1, hpA⟩ := hk₁_mem
    rw [Polyline.seg, ← segPath_range] at hp1
    obtain ⟨t, rfl⟩ := hp1
    exact ⟨t, hpA⟩
  have hf₂_ne : (f₂ ⁻¹' Pa.range).Nonempty := by
    obtain ⟨p, hp2, hpA⟩ := hk₂_mem
    rw [Polyline.seg, ← segPath_range] at hp2
    obtain ⟨t, rfl⟩ := hp2
    exact ⟨t, hpA⟩
  obtain ⟨τ₁, hτ₁_mem, hτ₁_min⟩ :=
    (Pa.isClosed_range.preimage f₁.continuous).isCompact.exists_isLeast hf₁_ne
  obtain ⟨τ₂, hτ₂_mem, hτ₂_max⟩ :=
    (Pa.isClosed_range.preimage f₂.continuous).isCompact.exists_isGreatest hf₂_ne
  let q₁ : P := f₁ τ₁
  let q₂ : P := f₂ τ₂
  have hbk₁_not_a : Pb.v k₁.castSucc ∉ Pa.range := by
    by_cases hk0 : k₁.val = 0
    · have : k₁.castSucc = 0 := by ext; exact hk0
      rw [this]; exact hb_ends_not_a.1
    · let prev : Fin Pb.n := ⟨k₁.val - 1, by omega⟩
      have hlt : prev < k₁ := by change k₁.val - 1 < k₁.val; omega
      have hsucc : prev.succ = k₁.castSucc := by ext; simp [prev]; omega
      intro hmem
      exact Set.disjoint_left.mp (hk₁_min prev hlt) (hsucc ▸ right_mem_segment ℝ _ _) hmem
  have hbk₂_not_a : Pb.v k₂.succ ∉ Pa.range := by
    by_cases hklast : k₂.val + 1 = Pb.n
    · have : k₂.succ = Fin.last Pb.n := by ext; simp [hklast]
      rw [this]; exact hb_ends_not_a.2
    · let next : Fin Pb.n := ⟨k₂.val + 1, by omega⟩
      have hgt : k₂ < next := by change k₂.val < k₂.val + 1; omega
      have hcast : next.castSucc = k₂.succ := by ext; simp [next]
      intro hmem
      exact Set.disjoint_left.mp (hk₂_max next hgt) (hcast ▸ left_mem_segment ℝ _ _) hmem
  have hq₁_ne_start : q₁ ≠ Pb.v k₁.castSucc := fun he => hbk₁_not_a (he ▸ hτ₁_mem)
  have hq₂_ne_end : q₂ ≠ Pb.v k₂.succ := fun he => hbk₂_not_a (he ▸ hτ₂_mem)
  have hq₁_mem_seg : q₁ ∈ Pb.seg k₁ := by
    rw [Polyline.seg, ← segPath_range]; exact mem_range_self τ₁
  have hq₂_mem_seg : q₂ ∈ Pb.seg k₂ := by
    rw [Polyline.seg, ← segPath_range]; exact mem_range_self τ₂
  have hq₁_ne_q₂ : q₁ ≠ q₂ := by
    intro heq
    apply hsub0
    intro p hp r hr
    suffices h1 : ∀ z ∈ Pb.range ∩ Pa.range, z = q₁ by rw [h1 p hp, h1 r hr]
    rintro z ⟨hzB, hzA⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hzB
    have hk_ge : k₁ ≤ k := by
      by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp (hk₁_min k hlt) hk hzA
    have hk_le : k ≤ k₂ := by
      by_contra hgt; push Not at hgt
      exact Set.disjoint_left.mp (hk₂_max k hgt) hk hzA
    by_cases hk12 : k₁ = k₂
    · have hkk : k = k₁ := le_antisymm (hk12 ▸ hk_le) hk_ge
      subst hkk
      rw [Polyline.seg, ← segPath_range] at hk
      obtain ⟨s, rfl⟩ := hk
      have hfeq : ∀ u : unitInterval, f₁ u = f₂ u := fun u => by simp [f₁, f₂, segPath, hk12]
      have hs1 : τ₁ ≤ s := hτ₁_min hzA
      have hs2 : s ≤ τ₂ := hτ₂_max (show f₂ s ∈ Pa.range by rw [← hfeq s]; exact hzA)
      have hτ12 : τ₁ = τ₂ := segPath_inj (Pb.step_ne k₁) (heq.trans (hfeq τ₂).symm)
      rw [le_antisymm (hτ12 ▸ hs2) hs1]
    · have hk1lt2 : k₁ < k₂ := lt_of_le_of_ne (hk_ge.trans hk_le) hk12
      obtain ⟨hidx, hqv⟩ := Pb.simple k₁ k₂ hk1lt2 q₁ hq₁_mem_seg (heq ▸ hq₂_mem_seg)
      have hτ₁_one : τ₁ = 1 := segPath_inj (Pb.step_ne k₁) (hqv.trans f₁.target.symm)
      have hτ₂_zero : τ₂ = 0 := by
        have hcs : k₂.castSucc = k₁.succ := by ext; simp [hidx]
        exact segPath_inj (Pb.step_ne k₂) (heq.symm.trans (hqv.trans (by rw [← hcs]; exact f₂.source.symm)))
      have hk_cases : k = k₁ ∨ k = k₂ := by
        rcases eq_or_lt_of_le hk_ge with rfl | hgt
        · exact Or.inl rfl
        · right; ext; omega
      rcases hk_cases with rfl | rfl
      · rw [Polyline.seg, ← segPath_range] at hk
        obtain ⟨s, rfl⟩ := hk
        have hs1 : τ₁ ≤ s := hτ₁_min hzA
        have hs_one : s = 1 := le_antisymm unitInterval.le_one' (hτ₁_one ▸ hs1)
        rw [hs_one, ← hτ₁_one]
      · rw [Polyline.seg, ← segPath_range] at hk
        obtain ⟨s, rfl⟩ := hk
        have hs2 : s ≤ τ₂ := hτ₂_max hzA
        have hs_zero : s = 0 := le_antisymm (hτ₂_zero ▸ hs2) unitInterval.nonneg'
        rw [hs_zero, ← hτ₂_zero]; exact heq.symm
  have hseg1_only : ∀ p ∈ segment ℝ (Pb.v k₁.castSucc) q₁, p ∈ Pa.range → p = q₁ := by
    intro p hp hpA
    have hp_seg : p ∈ Pb.seg k₁ := seg_subsegment_left hq₁_mem_seg hp
    rw [Polyline.seg, ← segPath_range] at hp_seg
    obtain ⟨s, rfl⟩ := hp_seg
    have hs_ge : τ₁ ≤ s := hτ₁_min hpA
    have hs_le : s ≤ τ₁ := by
      obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ := mem_segment_iff.mp hp
      have hlin : (a * (τ₁ : ℝ) - (s : ℝ)) • (Pb.v k₁.succ - Pb.v k₁.castSucc) = 0 := by
        have h0 : ((1 - a) • Pb.v k₁.castSucc + a • ((1 - (τ₁ : ℝ)) • Pb.v k₁.castSucc + (τ₁ : ℝ) • Pb.v k₁.succ)) -
            ((1 - (s : ℝ)) • Pb.v k₁.castSucc + (s : ℝ) • Pb.v k₁.succ) = 0 := sub_eq_zero.mpr ha.symm
        convert h0 using 1; module
      rcases smul_eq_zero.mp hlin with hsc | hne0
      · have hs_eq : (s : ℝ) = a * (τ₁ : ℝ) := by linarith
        show (s : ℝ) ≤ (τ₁ : ℝ)
        rw [hs_eq]; nlinarith [unitInterval.nonneg τ₁]
      · exact ((Pb.step_ne k₁) (sub_eq_zero.mp hne0).symm).elim
    rw [le_antisymm hs_le hs_ge]
  have hseg2_only : ∀ p ∈ segment ℝ q₂ (Pb.v k₂.succ), p ∈ Pa.range → p = q₂ := by
    intro p hp hpA
    have hp_seg : p ∈ Pb.seg k₂ := seg_subsegment_right hq₂_mem_seg hp
    rw [Polyline.seg, ← segPath_range] at hp_seg
    obtain ⟨s, rfl⟩ := hp_seg
    have hs_le : s ≤ τ₂ := hτ₂_max hpA
    have hs_ge : τ₂ ≤ s := by
      obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ := mem_segment_iff.mp hp
      have hlin : (((τ₂ : ℝ) + a * (1 - (τ₂ : ℝ))) - (s : ℝ)) • (Pb.v k₂.succ - Pb.v k₂.castSucc) = 0 := by
        have h0 : ((1 - a) • ((1 - (τ₂ : ℝ)) • Pb.v k₂.castSucc + (τ₂ : ℝ) • Pb.v k₂.succ) + a • Pb.v k₂.succ) -
            ((1 - (s : ℝ)) • Pb.v k₂.castSucc + (s : ℝ) • Pb.v k₂.succ) = 0 := sub_eq_zero.mpr ha.symm
        convert h0 using 1; module
      rcases smul_eq_zero.mp hlin with hsc | hne0
      · have hs_eq : (s : ℝ) = (τ₂ : ℝ) + a * (1 - (τ₂ : ℝ)) := by linarith
        show (τ₂ : ℝ) ≤ (s : ℝ)
        rw [hs_eq]; nlinarith [unitInterval.le_one τ₂]
      · exact ((Pb.step_ne k₂) (sub_eq_zero.mp hne0).symm).elim
    rw [le_antisymm hs_le hs_ge]
  exact ⟨k₁, k₂, q₁, q₂, hτ₁_mem, hτ₂_mem, hq₁_mem_seg, hq₂_mem_seg,
    hq₁_ne_start, hq₂_ne_end, hq₁_ne_q₂, hk₁_min, hk₂_max, hseg1_only, hseg2_only⟩

/-- Subdivide `Pa` at `q₁, q₂`, orient `A` so `q₁ = A.v i₁`, `q₂ = A.v i₂` with `0 < i₁ < i₂ < A.n`,
and extract positive separation constants `δ_open, d_nonadj, R₁, R₂`. -/
private lemma reroute_subdivide_and_sep (Pa Pb : Polyline) {Open_mid : Set P}
    (hOpen : IsOpen Open_mid)
    (ha_ends_not_b : Pa.v 0 ∉ Pb.range ∧ Pa.v (Fin.last Pa.n) ∉ Pb.range)
    (ha_int_open : ∀ p ∈ Pa.range, p ≠ Pa.v 0 → p ≠ Pa.v (Fin.last Pa.n) → p ∈ Open_mid)
    {k₁ k₂ : Fin Pb.n} {q₁ q₂ : P}
    (hτ₁_mem : q₁ ∈ Pa.range) (hτ₂_mem : q₂ ∈ Pa.range)
    (hq₁_mem_seg : q₁ ∈ Pb.seg k₁) (hq₂_mem_seg : q₂ ∈ Pb.seg k₂) (hq₁_ne_q₂ : q₁ ≠ q₂) :
    ∃ (A : Polyline) (i₁ i₂ : Fin (A.n + 1)) (δ_open d_nonadj R₁ R₂ : ℝ),
      A.range = Pa.range ∧ i₁ < i₂ ∧ A.v i₁ = q₁ ∧ A.v i₂ = q₂ ∧
      0 < i₁.val ∧ i₂.val < A.n ∧
      0 < δ_open ∧ 0 < d_nonadj ∧ 0 < R₁ ∧ 0 < R₂ ∧
      (∀ (j : Fin A.n), i₁.val ≤ j.val → j.val < i₂.val →
        ∀ a ∈ A.seg j, ∀ x : P, dist x a < δ_open → x ∈ Open_mid) ∧
      (∀ x : P, dist x q₁ < δ_open → x ∈ Open_mid) ∧
      (∀ x : P, dist x q₂ < δ_open → x ∈ Open_mid) ∧
      (∀ j l : Fin A.n, j.val + 1 < l.val ∨ l.val + 1 < j.val →
        ∀ x ∈ A.seg j, ∀ y ∈ A.seg l, d_nonadj ≤ dist x y) ∧
      (∀ x : P, dist x q₁ < R₁ → ∀ l : Fin A.n, l.val + 1 ≠ i₁.val → l.val ≠ i₁.val → x ∉ A.seg l) ∧
      (∀ x : P, dist x q₂ < R₂ → ∀ l : Fin A.n, l.val + 1 ≠ i₂.val → l.val ≠ i₂.val → x ∉ A.seg l) := by
  classical
  obtain ⟨Pa1, hPa1_0, hPa1_1, hPa1_ran, ⟨idx1_raw, hidx1_raw⟩, _⟩ := Pa.subdivide hτ₁_mem
  obtain ⟨Pa2, hPa2_0, hPa2_1, hPa2_ran, ⟨idx2_raw, hidx2_raw⟩, hPa2_keep⟩ :=
    Pa1.subdivide (hPa1_ran.symm ▸ hτ₂_mem)
  obtain ⟨idx1_in2, hidx1_in2⟩ := hPa2_keep idx1_raw
  have hPa2_ran' : Pa2.range = Pa.range := hPa2_ran.trans hPa1_ran
  have hPa2_v1 : Pa2.v idx1_in2 = q₁ := hidx1_in2.trans hidx1_raw
  have hPa2_v2 : Pa2.v idx2_raw = q₂ := hidx2_raw
  have hidx_ne : idx1_in2 ≠ idx2_raw := fun h => hq₁_ne_q₂ (by rw [← hPa2_v1, h, hPa2_v2])
  obtain ⟨A, hA_ran, hA_ends, i₁, i₂, hi₁_lt_i₂, hAi₁, hAi₂⟩ :
      ∃ (A : Polyline), A.range = Pa.range ∧
        (∀ p, (p = A.v 0 ∨ p = A.v (Fin.last A.n)) ↔ (p = Pa.v 0 ∨ p = Pa.v (Fin.last Pa.n))) ∧
        ∃ i₁ i₂ : Fin (A.n + 1), i₁ < i₂ ∧ A.v i₁ = q₁ ∧ A.v i₂ = q₂ := by
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · refine ⟨Pa2, hPa2_ran', fun p => by rw [hPa2_0, hPa1_0, hPa2_1, hPa1_1], idx1_in2, idx2_raw, hlt, hPa2_v1, hPa2_v2⟩
    · refine ⟨Pa2.rev, Pa2.rev_range.trans hPa2_ran', ?_, idx1_in2.rev, idx2_raw.rev, ?_, ?_, ?_⟩
      · intro p
        rw [Pa2.rev_v_zero, Pa2.rev_v_last, hPa2_0, hPa1_0, hPa2_1, hPa1_1]
        tauto
      · change idx1_in2.rev.val < idx2_raw.rev.val
        simp; omega
      · simp [Polyline.rev, hPa2_v1]
      · simp [Polyline.rev, hPa2_v2]
  have hi₁_pos : 0 < i₁.val := by
    by_contra h0
    have h0' : i₁ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hq1_end : q₁ = Pa.v 0 ∨ q₁ = Pa.v (Fin.last Pa.n) :=
      (hA_ends q₁).mp (Or.inl (by rw [← hAi₁, h0']))
    have hq1_in_b : q₁ ∈ Pb.range := mem_iUnion.mpr ⟨k₁, hq₁_mem_seg⟩
    rcases hq1_end with h | h
    · exact ha_ends_not_b.1 (h ▸ hq1_in_b)
    · exact ha_ends_not_b.2 (h ▸ hq1_in_b)
  have hi₂_lt : i₂.val < A.n := by
    by_contra h0
    have h0' : i₂ = Fin.last A.n := by ext; simp; omega
    have hq2_end : q₂ = Pa.v 0 ∨ q₂ = Pa.v (Fin.last Pa.n) :=
      (hA_ends q₂).mp (Or.inr (by rw [← hAi₂, h0']))
    have hq2_in_b : q₂ ∈ Pb.range := mem_iUnion.mpr ⟨k₂, hq₂_mem_seg⟩
    rcases hq2_end with h | h
    · exact ha_ends_not_b.1 (h ▸ hq2_in_b)
    · exact ha_ends_not_b.2 (h ▸ hq2_in_b)
  let R_range : Set P := ⋃ (j : Fin A.n) (_ : i₁.val ≤ j.val ∧ j.val < i₂.val), A.seg j
  have hR_compact : IsCompact R_range := by
    refine isCompact_iUnion fun j => ?_
    by_cases h : i₁.val ≤ j.val ∧ j.val < i₂.val
    · simpa [h] using A.isCompact_seg j
    · simp [h]
  have hR_sub_open : R_range ⊆ Open_mid := by
    intro p hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    obtain ⟨⟨hj1, hj2⟩, hpj⟩ := mem_iUnion.mp hj
    have hpA : p ∈ Pa.range := hA_ran ▸ mem_iUnion.mpr ⟨j, hpj⟩
    refine ha_int_open p hpA ?_ ?_
    · intro h0
      have : p = A.v 0 ∨ p = A.v (Fin.last A.n) := (hA_ends p).mpr (Or.inl h0)
      rcases this with h | h
      · rw [h, A.vertex_mem_seg_iff] at hpj
        rcases hpj with he | he <;> (have := congrArg Fin.val he; simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ] at this; omega)
      · rw [h, A.vertex_mem_seg_iff] at hpj
        rcases hpj with he | he <;> (have := congrArg Fin.val he; simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ] at this; omega)
    · intro h1
      have : p = A.v 0 ∨ p = A.v (Fin.last A.n) := (hA_ends p).mpr (Or.inr h1)
      rcases this with h | h
      · rw [h, A.vertex_mem_seg_iff] at hpj
        rcases hpj with he | he <;> (have := congrArg Fin.val he; simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ] at this; omega)
      · rw [h, A.vertex_mem_seg_iff] at hpj
        rcases hpj with he | he <;> (have := congrArg Fin.val he; simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ] at this; omega)
  obtain ⟨δ_open, hδ_open_pos, hδ_open⟩ :=
    exists_pos_dist_compact_closed hR_compact hOpen.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr hR_sub_open)
  have hball_open : ∀ a ∈ R_range, ∀ x : P, dist x a < δ_open → x ∈ Open_mid := by
    intro a ha x hx
    by_contra hnot
    have := hδ_open a ha x hnot
    rw [dist_comm] at hx
    linarith
  have hq₁_in_R : q₁ ∈ R_range := by
    refine mem_iUnion.mpr ⟨⟨i₁.val, by omega⟩, mem_iUnion.mpr ⟨⟨le_rfl, hi₁_lt_i₂⟩, ?_⟩⟩
    rw [← hAi₁]; exact left_mem_segment ℝ _ _
  have hq₂_in_R : q₂ ∈ R_range := by
    refine mem_iUnion.mpr ⟨⟨i₂.val - 1, by omega⟩, mem_iUnion.mpr ⟨⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩⟩
    have hsucc : (⟨i₂.val - 1, by omega⟩ : Fin A.n).succ = i₂ := by ext; simp; omega
    rw [Polyline.seg, hsucc, ← hAi₂]; exact right_mem_segment ℝ _ _
  have hnonadj_pair : ∀ p : Fin A.n × Fin A.n,
      ∃ d : ℝ, 0 < d ∧ (p.1.val + 1 < p.2.val ∨ p.2.val + 1 < p.1.val →
        ∀ x ∈ A.seg p.1, ∀ y ∈ A.seg p.2, d ≤ dist x y) := by
    rintro ⟨j, l⟩
    by_cases hfar : j.val + 1 < l.val ∨ l.val + 1 < j.val
    · have hdisj : Disjoint (A.seg j) (A.seg l) := by
        rw [Set.disjoint_left]
        intro x hxj hxl
        rcases hfar with h1 | h2
        · obtain ⟨hidx, _⟩ := A.simple j l (by change j.val < l.val; omega) x hxj hxl
          omega
        · obtain ⟨hidx, _⟩ := A.simple l j (by change l.val < j.val; omega) x hxl hxj
          omega
      obtain ⟨d, hd, hsep⟩ :=
        exists_pos_dist_compact_closed (A.isCompact_seg j) (A.isCompact_seg l).isClosed hdisj
      exact ⟨d, hd, fun _ => hsep⟩
    · exact ⟨1, one_pos, fun h => (hfar h).elim⟩
  choose d_pair hd_pair_pos hd_pair using hnonadj_pair
  have huniv_ne : (Finset.univ : Finset (Fin A.n × Fin A.n)).Nonempty :=
    ⟨(⟨0, A.hn⟩, ⟨0, A.hn⟩), Finset.mem_univ _⟩
  let d_nonadj : ℝ := Finset.univ.inf' huniv_ne d_pair
  have hd_nonadj_pos : 0 < d_nonadj := (Finset.lt_inf'_iff huniv_ne).mpr fun p _ => hd_pair_pos p
  have hd_nonadj : ∀ j l : Fin A.n, j.val + 1 < l.val ∨ l.val + 1 < j.val →
      ∀ x ∈ A.seg j, ∀ y ∈ A.seg l, d_nonadj ≤ dist x y := by
    intro j l hfar x hx y hy
    exact (Finset.inf'_le d_pair (Finset.mem_univ (j, l))).trans (hd_pair (j, l) hfar x hx y hy)
  let FarSeg (idx : Fin (A.n + 1)) : Set P :=
    ⋃ (l : Fin A.n) (_ : l.val + 1 ≠ idx.val ∧ l.val ≠ idx.val), A.seg l
  have hFar_closed : ∀ idx : Fin (A.n + 1), IsClosed (FarSeg idx) := by
    intro idx
    refine isClosed_iUnion_of_finite fun l => ?_
    by_cases h : l.val + 1 ≠ idx.val ∧ l.val ≠ idx.val
    · simpa [h] using (A.isCompact_seg l).isClosed
    · simp [h]
  have hnot_Far : ∀ idx : Fin (A.n + 1), A.v idx ∉ FarSeg idx := by
    intro idx hmem
    obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
    obtain ⟨⟨h1, h2⟩, hseg⟩ := mem_iUnion.mp hl
    rw [A.vertex_mem_seg_iff] at hseg
    rcases hseg with he | he
    · exact h2 (congrArg Fin.val he).symm
    · exact h1 (congrArg Fin.val he).symm
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := exists_pos_dist_compact_closed isCompact_singleton
    (hFar_closed i₁) (Set.disjoint_singleton_left.mpr (hnot_Far i₁))
  obtain ⟨R₂, hR₂_pos, hR₂⟩ := exists_pos_dist_compact_closed isCompact_singleton
    (hFar_closed i₂) (Set.disjoint_singleton_left.mpr (hnot_Far i₂))
  have hball_q₁_far : ∀ x : P, dist x q₁ < R₁ → ∀ l : Fin A.n,
      l.val + 1 ≠ i₁.val → l.val ≠ i₁.val → x ∉ A.seg l := by
    intro x hx l h1 h2 hxl
    have hfar : x ∈ FarSeg i₁ := mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨⟨h1, h2⟩, hxl⟩⟩
    have := hR₁ (A.v i₁) rfl x hfar
    rw [hAi₁, dist_comm] at this
    linarith
  have hball_q₂_far : ∀ x : P, dist x q₂ < R₂ → ∀ l : Fin A.n,
      l.val + 1 ≠ i₂.val → l.val ≠ i₂.val → x ∉ A.seg l := by
    intro x hx l h1 h2 hxl
    have hfar : x ∈ FarSeg i₂ := mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨⟨h1, h2⟩, hxl⟩⟩
    have := hR₂ (A.v i₂) rfl x hfar
    rw [hAi₂, dist_comm] at this
    linarith
  exact ⟨A, i₁, i₂, δ_open, d_nonadj, R₁, R₂, hA_ran, hi₁_lt_i₂, hAi₁, hAi₂, hi₁_pos, hi₂_lt,
    hδ_open_pos, hd_nonadj_pos, hR₁_pos, hR₂_pos,
    fun j hj1 hj2 a ha x hx => hball_open a (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨⟨hj1, hj2⟩, ha⟩⟩) x hx,
    hball_open q₁ hq₁_in_R, hball_open q₂ hq₂_in_R, hd_nonadj, hball_q₁_far, hball_q₂_far⟩

/-- Core polygonal rerouting lemma: given two simple polylines `Pa` and `Pb`, where the endpoints
of each avoid the other, and `Pa`'s interior lies in an open set `Open_mid` avoiding `B_ends`,
we can replace `Pb` by a simple polyline `Pb'` with the same endpoints that stays inside
`Pb.range ∪ Open_mid` and meets `Pa.range` in at most ONE point! -/
private lemma reroute_polyline (Pa Pb : Polyline) {Open_mid : Set P}
    (hOpen : IsOpen Open_mid)
    (ha_ends_not_b : Pa.v 0 ∉ Pb.range ∧ Pa.v (Fin.last Pa.n) ∉ Pb.range)
    (hb_ends_not_a : Pb.v 0 ∉ Pa.range ∧ Pb.v (Fin.last Pb.n) ∉ Pa.range)
    (ha_int_open : ∀ p ∈ Pa.range, p ≠ Pa.v 0 → p ≠ Pa.v (Fin.last Pa.n) → p ∈ Open_mid) :
    ∃ Pb' : Polyline,
      Pb'.v 0 = Pb.v 0 ∧ Pb'.v (Fin.last Pb'.n) = Pb.v (Fin.last Pb.n) ∧
      Pb'.range ⊆ Pb.range ∪ Open_mid ∧
      (Pb'.range ∩ Pa.range).Subsingleton := by
  classical
  -- If `Pb.range ∩ Pa.range` is already subsingleton, keep `Pb`!
  by_cases hsub0 : (Pb.range ∩ Pa.range).Subsingleton
  · exact ⟨Pb, rfl, rfl, subset_union_left, hsub0⟩
  obtain ⟨k₁, k₂, q₁, q₂, hτ₁_mem, hτ₂_mem, hq₁_mem_seg, hq₂_mem_seg,
    hq₁_ne_start, hq₂_ne_end, hq₁_ne_q₂, hk₁_min, hk₂_max, hseg1_only, hseg2_only⟩ :=
    first_last_contact Pa Pb hb_ends_not_a hsub0
  obtain ⟨A, i₁, i₂, δ_open, d_nonadj, R₁, R₂, hA_ran, hi₁_lt_i₂, hAi₁, hAi₂, hi₁_pos, hi₂_lt,
    hδ_open_pos, hd_nonadj_pos, hR₁_pos, hR₂_pos,
    hball_seg, hball_q₁, hball_q₂, hd_nonadj, hball_q₁_far, hball_q₂_far⟩ :=
    reroute_subdivide_and_sep Pa Pb hOpen ha_ends_not_b ha_int_open
      hτ₁_mem hτ₂_mem hq₁_mem_seg hq₂_mem_seg hq₁_ne_q₂
  -- Incoming and outgoing unit vectors and miter vectors at every interior vertex of `A`
  -- Incoming direction `v₁` from `q₁` toward `Pb.v k₁.castSucc`, and outgoing `v₂` from `q₂` toward `Pb.v k₂.succ`
  let v₁ : P := unitVec q₁ (Pb.v k₁.castSucc)
  let v₂ : P := unitVec q₂ (Pb.v k₂.succ)
  have hv₁_norm : ‖v₁‖ = 1 := norm_unitVec hq₁_ne_start
  have hv₂_norm : ‖v₂‖ = 1 := norm_unitVec hq₂_ne_end
  have hv₁_ne0 : v₁ ≠ 0 := by intro h; rw [h, norm_zero] at hv₁_norm; norm_num at hv₁_norm
  have hv₂_ne0 : v₂ ≠ 0 := by intro h; rw [h, norm_zero] at hv₂_norm; norm_num at hv₂_norm
  obtain ⟨hv₁_not_in, hv₁_not_out⟩ :=
    A.incoming_avoids_rays hi₁_pos (by omega) (hAi₁.symm ▸ hq₁_ne_start)
      (fun x hx hA => by rw [hAi₁] at hx ⊢; exact hseg1_only x hx (hA_ran ▸ hA))
  obtain ⟨hv₂_not_in, hv₂_not_out⟩ :=
    A.incoming_avoids_rays (by omega) hi₂_lt (hAi₂.symm ▸ hq₂_ne_end)
      (fun x hx hA => by rw [hAi₂] at hx ⊢; exact hseg2_only x (by rwa [segment_symm]) (hA_ran ▸ hA))
  rw [hAi₁] at hv₁_not_in hv₁_not_out
  rw [hAi₂] at hv₂_not_in hv₂_not_out
  -- Apply `ray_connector` at `q₁` and `q₂`
  obtain ⟨σ₁, hσ₁, hconn₁⟩ := ray_connector (A.norm_uSeg ⟨i₁.val - 1, by omega⟩)
    (A.norm_uSeg ⟨i₁.val, by omega⟩) (A.uSeg_not_neg hi₁_pos (by omega))
    hv₁_ne0 hv₁_not_in hv₁_not_out
  obtain ⟨σ₂, hσ₂, hconn₂⟩ := ray_connector (A.norm_uSeg ⟨i₂.val - 1, by omega⟩)
    (A.norm_uSeg ⟨i₂.val, hi₂_lt⟩) (A.uSeg_not_neg (by omega) hi₂_lt)
    hv₂_ne0 hv₂_not_in hv₂_not_out
  -- Choose uniform miter bound `M > 0`, minimum segment length `L_min > 0`, and tiny `η, ρ > 0`
  obtain ⟨M, hM_pos, hM_bound1, hM_bound2⟩ :
      ∃ M : ℝ, 0 < M ∧ (∀ k : Fin (A.n + 1), ‖A.mVec σ₁ k‖ < M) ∧ (∀ k : Fin (A.n + 1), ‖A.mVec σ₂ k‖ < M) := by
    refine ⟨1 + (Finset.univ.sup' ⟨i₁, Finset.mem_univ i₁⟩ fun k : Fin (A.n + 1) =>
        max ‖A.mVec σ₁ k‖ ‖A.mVec σ₂ k‖), ?_, ?_, ?_⟩
    · have h1 : (0 : ℝ) ≤ max ‖A.mVec σ₁ i₁‖ ‖A.mVec σ₂ i₁‖ := le_max_of_le_left (norm_nonneg _)
      have h2 := Finset.le_sup' (f := fun k : Fin (A.n + 1) => max ‖A.mVec σ₁ k‖ ‖A.mVec σ₂ k‖) (Finset.mem_univ i₁)
      linarith
    · intro k
      have h1 : ‖A.mVec σ₁ k‖ ≤ max ‖A.mVec σ₁ k‖ ‖A.mVec σ₂ k‖ := le_max_left _ _
      have h2 := Finset.le_sup' (f := fun k : Fin (A.n + 1) => max ‖A.mVec σ₁ k‖ ‖A.mVec σ₂ k‖) (Finset.mem_univ k)
      linarith
    · intro k
      have h1 : ‖A.mVec σ₂ k‖ ≤ max ‖A.mVec σ₁ k‖ ‖A.mVec σ₂ k‖ := le_max_right _ _
      have h2 := Finset.le_sup' (f := fun k : Fin (A.n + 1) => max ‖A.mVec σ₁ k‖ ‖A.mVec σ₂ k‖) (Finset.mem_univ k)
      linarith
  obtain ⟨L_min, hL_min_pos, hL_min⟩ :
      ∃ L_min : ℝ, 0 < L_min ∧ ∀ j : Fin A.n, L_min ≤ ‖A.v j.succ - A.v j.castSucc‖ := by
    have hSeg_ne : (Finset.univ : Finset (Fin A.n)).Nonempty := ⟨⟨0, A.hn⟩, Finset.mem_univ _⟩
    exact ⟨Finset.univ.inf' hSeg_ne fun j : Fin A.n => ‖A.v j.succ - A.v j.castSucc‖,
      (Finset.lt_inf'_iff hSeg_ne).mpr fun j _ => norm_pos_iff.mpr (sub_ne_zero.mpr (A.step_ne j).symm),
      fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩
  let eps_all : ℝ := min (min δ_open d_nonadj) (min (min R₁ R₂) (L_min / 2))
  have heps_pos : 0 < eps_all :=
    lt_min (lt_min hδ_open_pos hd_nonadj_pos) (lt_min (lt_min hR₁_pos hR₂_pos) (half_pos hL_min_pos))
  let η : ℝ := eps_all / (2 * M)
  have hη_pos : 0 < η := div_pos heps_pos (by linarith)
  have hηM_lt : η * M < eps_all := by
    have h1 : η * M = eps_all / 2 := by dsimp [η]; field_simp [hM_pos.ne']
    linarith
  let ρ : ℝ := min (min ‖Pb.v k₁.castSucc - q₁‖ ‖Pb.v k₂.succ - q₂‖) eps_all / 2
  have hρ_pos : 0 < ρ := half_pos (lt_min (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hq₁_ne_start.symm))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hq₂_ne_end.symm))) heps_pos)
  have hρ_lt_eps : ρ < eps_all := by
    have : ρ ≤ eps_all / 2 := by dsimp [ρ]; linarith [min_le_right (min ‖Pb.v k₁.castSucc - q₁‖ ‖Pb.v k₂.succ - q₂‖) eps_all]
    linarith
  have hρ_lt_1 : ρ < ‖Pb.v k₁.castSucc - q₁‖ := by
    have h1 : ρ ≤ ‖Pb.v k₁.castSucc - q₁‖ / 2 := by
      dsimp [ρ]
      have hmin : min (min ‖Pb.v k₁.castSucc - q₁‖ ‖Pb.v k₂.succ - q₂‖) eps_all ≤ ‖Pb.v k₁.castSucc - q₁‖ :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hq₁_ne_start.symm)]
  have hρ_lt_2 : ρ < ‖Pb.v k₂.succ - q₂‖ := by
    have h1 : ρ ≤ ‖Pb.v k₂.succ - q₂‖ / 2 := by
      dsimp [ρ]
      have hmin : min (min ‖Pb.v k₁.castSucc - q₁‖ ‖Pb.v k₂.succ - q₂‖) eps_all ≤ ‖Pb.v k₂.succ - q₂‖ :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hq₂_ne_end.symm)]
  let z₁ : P := q₁ + ρ • v₁
  let z₂ : P := q₂ + ρ • v₂
  -- Properties of `z₁` and `z₂`
  have hz₁_in_seg : z₁ ∈ segment ℝ (Pb.v k₁.castSucc) q₁ := by
    rw [segment_symm, mem_segment_iff]
    refine ⟨ρ / ‖Pb.v k₁.castSucc - q₁‖, ⟨by positivity, (div_le_one (by linarith)).mpr hρ_lt_1.le⟩, ?_⟩
    have h1 : (1 - ρ / ‖Pb.v k₁.castSucc - q₁‖) • q₁ + (ρ / ‖Pb.v k₁.castSucc - q₁‖) • Pb.v k₁.castSucc =
        q₁ + (ρ / ‖Pb.v k₁.castSucc - q₁‖) • (Pb.v k₁.castSucc - q₁) := by module
    rw [h1, div_norm_smul_sub]
  have hz₁_ne_q₁ : z₁ ≠ q₁ := by
    intro h; have h1 : ρ • v₁ = 0 := by simpa [z₁] using sub_eq_zero.mpr h
    rcases smul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exact hv₁_ne0 h2
  have hz₂_in_seg : z₂ ∈ segment ℝ q₂ (Pb.v k₂.succ) := by
    rw [mem_segment_iff]
    refine ⟨ρ / ‖Pb.v k₂.succ - q₂‖, ⟨by positivity, (div_le_one (by linarith)).mpr hρ_lt_2.le⟩, ?_⟩
    have h1 : (1 - ρ / ‖Pb.v k₂.succ - q₂‖) • q₂ + (ρ / ‖Pb.v k₂.succ - q₂‖) • Pb.v k₂.succ =
        q₂ + (ρ / ‖Pb.v k₂.succ - q₂‖) • (Pb.v k₂.succ - q₂) := by module
    rw [h1, div_norm_smul_sub]
  have hz₂_ne_q₂ : z₂ ≠ q₂ := by
    intro h; have h1 : ρ • v₂ = 0 := by simpa [z₂] using sub_eq_zero.mpr h
    rcases smul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exact hv₂_ne0 h2
  -- Helper: segment `[q + a, q + b]` stays inside `Metric.ball q r` when `‖a‖ < r` and `‖b‖ < r`
  have hseg_in_ball : ∀ (q a b : P) (r : ℝ), ‖a‖ < r → ‖b‖ < r →
      ∀ x ∈ segment ℝ (q + a) (q + b), dist x q < r := by
    intro q a b r ha hb x hx
    have ha' : q + a ∈ Metric.ball q r := by simpa [Metric.mem_ball, dist_eq_norm] using ha
    have hb' : q + b ∈ Metric.ball q r := by simpa [Metric.mem_ball, dist_eq_norm] using hb
    exact Metric.mem_ball.mp ((convex_ball q r).segment_subset ha' hb' hx)
  -- Segment `[z₁, q₁ + η m(σ₁, i₁)]` lies in `Open_mid` and avoids `Pa.range`
  have hconn1_ok : segment ℝ z₁ (q₁ + η • A.mVec σ₁ i₁) ⊆ Open_mid ∧
      Disjoint (segment ℝ z₁ (q₁ + η • A.mVec σ₁ i₁)) Pa.range := by
    have hda : ‖ρ • v₁‖ < eps_all := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hv₁_norm, mul_one]; exact hρ_lt_eps
    have hdb : ‖η • A.mVec σ₁ i₁‖ < eps_all := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      exact (mul_lt_mul_of_pos_left (hM_bound1 i₁) hη_pos).trans hηM_lt
    have heps_open : eps_all ≤ δ_open := (min_le_left _ _).trans (min_le_left _ _)
    have heps_R₁ : eps_all ≤ R₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    refine ⟨fun x hx => hball_q₁ x ((hseg_in_ball q₁ _ _ eps_all hda hdb x hx).trans_le heps_open), ?_⟩
    rw [Set.disjoint_left]
    intro x hx hxA
    rw [← hA_ran] at hxA
    have hdist : dist x q₁ < R₁ := (hseg_in_ball q₁ _ _ eps_all hda hdb x hx).trans_le heps_R₁
    have hshift : x - q₁ ∈ segment ℝ (ρ • v₁) (η • miter σ₁ (A.uSeg ⟨i₁.val - 1, by omega⟩) (A.uSeg ⟨i₁.val, by omega⟩)) := by
      obtain ⟨t, ht, rfl⟩ := mem_segment_iff.mp hx
      rw [mem_segment_iff]
      refine ⟨t, ht, ?_⟩
      have hm_eq : A.mVec σ₁ i₁ = miter σ₁ (A.uSeg ⟨i₁.val - 1, by omega⟩) (A.uSeg ⟨i₁.val, by omega⟩) := by
        simp only [Polyline.mVec, hi₁_pos, show i₁.val < A.n by omega, and_self, dite_true]
      rw [hm_eq]; dsimp [z₁]; module
    obtain ⟨hnot_in, hnot_out⟩ := hconn₁ ρ η hρ_pos hη_pos (x - q₁) hshift
    rcases A.mem_rays_at_vertex hi₁_pos (by omega) hxA (hball_q₁_far x hdist) with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
    · exact hnot_in t ht (hAi₁ ▸ heq)
    · exact hnot_out t ht (hAi₁ ▸ heq)
  -- Segment `[q₂ + η m(σ₂, i₂), z₂]` lies in `Open_mid` and avoids `Pa.range`
  have hconn2_ok : segment ℝ (q₂ + η • A.mVec σ₂ i₂) z₂ ⊆ Open_mid ∧
      Disjoint (segment ℝ (q₂ + η • A.mVec σ₂ i₂) z₂) Pa.range := by
    have hda : ‖ρ • v₂‖ < eps_all := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hv₂_norm, mul_one]; exact hρ_lt_eps
    have hdb : ‖η • A.mVec σ₂ i₂‖ < eps_all := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      exact (mul_lt_mul_of_pos_left (hM_bound2 i₂) hη_pos).trans hηM_lt
    have heps_open : eps_all ≤ δ_open := (min_le_left _ _).trans (min_le_left _ _)
    have heps_R₂ : eps_all ≤ R₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [segment_symm]
    refine ⟨fun x hx => hball_q₂ x ((hseg_in_ball q₂ _ _ eps_all hda hdb x hx).trans_le heps_open), ?_⟩
    rw [Set.disjoint_left]
    intro x hx hxA
    rw [← hA_ran] at hxA
    have hdist : dist x q₂ < R₂ := (hseg_in_ball q₂ _ _ eps_all hda hdb x hx).trans_le heps_R₂
    have hshift : x - q₂ ∈ segment ℝ (ρ • v₂) (η • miter σ₂ (A.uSeg ⟨i₂.val - 1, by omega⟩) (A.uSeg ⟨i₂.val, hi₂_lt⟩)) := by
      obtain ⟨t, ht, rfl⟩ := mem_segment_iff.mp hx
      rw [mem_segment_iff]
      refine ⟨t, ht, ?_⟩
      have hm_eq : A.mVec σ₂ i₂ = miter σ₂ (A.uSeg ⟨i₂.val - 1, by omega⟩) (A.uSeg ⟨i₂.val, hi₂_lt⟩) := by
        simp only [Polyline.mVec, show 0 < i₂.val by omega, hi₂_lt, and_self, dite_true]
      rw [hm_eq]; dsimp [z₂]; module
    obtain ⟨hnot_in, hnot_out⟩ := hconn₂ ρ η hρ_pos hη_pos (x - q₂) hshift
    rcases A.mem_rays_at_vertex (by omega) hi₂_lt hxA (hball_q₂_far x hdist) with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
    · exact hnot_in t ht (hAi₂ ▸ heq)
    · exact hnot_out t ht (hAi₂ ▸ heq)
  -- Bridge segment `[q₂ + η m(σ₁, i₂), q₂ + η m(σ₂, i₂)]` lies in `Open_mid` and meets `Pa.range` only in `{q₂}`
  have hbridge_ok : segment ℝ (q₂ + η • A.mVec σ₁ i₂) (q₂ + η • A.mVec σ₂ i₂) ⊆ Open_mid ∧
      ∀ x ∈ segment ℝ (q₂ + η • A.mVec σ₁ i₂) (q₂ + η • A.mVec σ₂ i₂), x ∈ Pa.range → x = q₂ := by
    have hd1 : ‖η • A.mVec σ₁ i₂‖ < eps_all := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      exact (mul_lt_mul_of_pos_left (hM_bound1 i₂) hη_pos).trans hηM_lt
    have hd2 : ‖η • A.mVec σ₂ i₂‖ < eps_all := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      exact (mul_lt_mul_of_pos_left (hM_bound2 i₂) hη_pos).trans hηM_lt
    have heps_open : eps_all ≤ δ_open := (min_le_left _ _).trans (min_le_left _ _)
    have heps_R₂ : eps_all ≤ R₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨fun x hx => hball_q₂ x ((hseg_in_ball q₂ _ _ eps_all hd1 hd2 x hx).trans_le heps_open), ?_⟩
    intro x hx hxA
    by_cases hsame : σ₁ = σ₂
    · subst hsame
      rw [segment_same] at hx
      have hx_eq : x = q₂ + η • A.mVec σ₁ i₂ := hx
      exfalso
      exact Set.disjoint_left.mp hconn2_ok.2 (hx_eq ▸ left_mem_segment ℝ _ _) hxA
    · have hneg : σ₂ = -σ₁ := by
        rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl
        · exact (hsame rfl).elim
        · norm_num
        · norm_num
        · exact (hsame rfl).elim
      rw [← hA_ran] at hxA
      have hdist : dist x q₂ < R₂ := (hseg_in_ball q₂ _ _ eps_all hd1 hd2 x hx).trans_le heps_R₂
      have hshift : x - q₂ ∈ segment ℝ (η • miter σ₁ (A.uSeg ⟨i₂.val - 1, by omega⟩) (A.uSeg ⟨i₂.val, hi₂_lt⟩))
          (η • miter (-σ₁) (A.uSeg ⟨i₂.val - 1, by omega⟩) (A.uSeg ⟨i₂.val, hi₂_lt⟩)) := by
        obtain ⟨t, ht, rfl⟩ := mem_segment_iff.mp hx
        rw [mem_segment_iff]
        refine ⟨t, ht, ?_⟩
        have hm1 : A.mVec σ₁ i₂ = miter σ₁ (A.uSeg ⟨i₂.val - 1, by omega⟩) (A.uSeg ⟨i₂.val, hi₂_lt⟩) := by
          simp only [Polyline.mVec, show 0 < i₂.val by omega, hi₂_lt, and_self, dite_true]
        have hm2 : A.mVec σ₂ i₂ = miter (-σ₁) (A.uSeg ⟨i₂.val - 1, by omega⟩) (A.uSeg ⟨i₂.val, hi₂_lt⟩) := by
          rw [hneg]; simp only [Polyline.mVec, show 0 < i₂.val by omega, hi₂_lt, and_self, dite_true]
        rw [hm1, hm2]; module
      have hray := A.mem_rays_at_vertex (by omega) hi₂_lt hxA (hball_q₂_far x hdist)
      rw [hAi₂] at hray
      exact sub_eq_zero.mp (miter_bridge_meets_rays_only_zero hσ₁
        (A.norm_uSeg ⟨i₂.val - 1, by omega⟩) (A.norm_uSeg ⟨i₂.val, hi₂_lt⟩)
        (A.uSeg_not_neg (by omega) hi₂_lt) hη_pos hshift hray)
  -- Each offset segment `[A.v j.castSucc + η m(σ₁, j.castSucc), A.v j.succ + η m(σ₁, j.succ)]`
  -- for `i₁ ≤ j < i₂` lies in `Open_mid` and is disjoint from `Pa.range`
  have hoff_ok : ∀ (j : Fin A.n), i₁.val ≤ j.val → j.val < i₂.val →
      segment ℝ (A.v j.castSucc + η • A.mVec σ₁ j.castSucc) (A.v j.succ + η • A.mVec σ₁ j.succ) ⊆ Open_mid ∧
      Disjoint (segment ℝ (A.v j.castSucc + η • A.mVec σ₁ j.castSucc) (A.v j.succ + η • A.mVec σ₁ j.succ)) Pa.range := by
    intro j hj1 hj2
    have hj_pos : 0 < j.val := by omega
    have hj_lt : j.val + 1 < A.n := by omega
    have heps_open : eps_all ≤ δ_open := (min_le_left _ _).trans (min_le_left _ _)
    have heps_nonadj : eps_all ≤ d_nonadj := (min_le_left _ _).trans (min_le_right _ _)
    have heps_L : eps_all ≤ L_min / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hL_j : L_min ≤ ‖A.v j.succ - A.v j.castSucc‖ := hL_min j
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_segment_iff.mp hx
      let y := (1 - t) • A.v j.castSucc + t • A.v j.succ
      have hy : y ∈ A.seg j := mem_segment_iff.mpr ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine hball_seg j hj1 hj2 y hy _ ?_
      rw [dist_eq_norm]
      have hdiff : ((1 - t) • (A.v j.castSucc + η • A.mVec σ₁ j.castSucc) + t • (A.v j.succ + η • A.mVec σ₁ j.succ)) - y =
          ((1 - t) * η) • A.mVec σ₁ j.castSucc + (t * η) • A.mVec σ₁ j.succ := by dsimp [y]; module
      rw [hdiff]
      have htri := norm_add_le (((1 - t) * η) • A.mVec σ₁ j.castSucc) ((t * η) • A.mVec σ₁ j.succ)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by linarith) hη_pos.le),
        abs_of_nonneg (mul_nonneg ht0 hη_pos.le)] at htri
      have h1 : (1 - t) * η * ‖A.mVec σ₁ j.castSucc‖ + t * η * ‖A.mVec σ₁ j.succ‖ < η * M := by
        have hM1 : η * ‖A.mVec σ₁ j.castSucc‖ < η * M := mul_lt_mul_of_pos_left (hM_bound1 j.castSucc) hη_pos
        have hM2 : η * ‖A.mVec σ₁ j.succ‖ < η * M := mul_lt_mul_of_pos_left (hM_bound1 j.succ) hη_pos
        have h_eq : (1 - t) * η * ‖A.mVec σ₁ j.castSucc‖ + t * η * ‖A.mVec σ₁ j.succ‖ =
            (1 - t) * (η * ‖A.mVec σ₁ j.castSucc‖) + t * (η * ‖A.mVec σ₁ j.succ‖) := by ring
        rw [h_eq]
        by_cases ht : t = 0
        · subst ht; linarith
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
          nlinarith
      exact (htri.trans_lt h1).trans (hηM_lt.trans_le heps_open)
    · rw [← hA_ran]
      refine A.offset_seg_disjoint hσ₁ hη_pos hd_nonadj hj_pos hj_lt ⟨?_, ?_⟩ ?_
      · exact ((mul_lt_mul_of_pos_left (hM_bound1 j.castSucc) hη_pos).trans hηM_lt).trans_le heps_nonadj
      · exact ((mul_lt_mul_of_pos_left (hM_bound1 j.succ) hη_pos).trans hηM_lt).trans_le heps_nonadj
      · have h1 : ‖A.mVec σ₁ j.castSucc‖ + ‖A.mVec σ₁ j.succ‖ < 2 * M := by
          linarith [hM_bound1 j.castSucc, hM_bound1 j.succ]
        have h2 : η * (‖A.mVec σ₁ j.castSucc‖ + ‖A.mVec σ₁ j.succ‖) < η * (2 * M) :=
          mul_lt_mul_of_pos_left h1 hη_pos
        have h3 : η * (2 * M) = eps_all := by dsimp [η]; field_simp [hM_pos.ne']
        linarith
  have hseg_pre_z1 : segment ℝ (Pb.v k₁.castSucc) z₁ ⊆ Pb.range ∧
      Disjoint (segment ℝ (Pb.v k₁.castSucc) z₁) Pa.range := by
    refine ⟨(seg_subsegment_left hz₁_in_seg).trans
      ((seg_subsegment_left hq₁_mem_seg).trans (subset_iUnion_of_subset k₁ Subset.rfl)), ?_⟩
    rw [Set.disjoint_left]
    intro x hx hxA
    have hxq₁ := hseg1_only x (seg_subsegment_left hz₁_in_seg hx) hxA
    exact right_not_mem_seg_left hq₁_ne_start.symm hz₁_in_seg hz₁_ne_q₁ (hxq₁ ▸ hx)
  have hseg_z2_suf : segment ℝ z₂ (Pb.v k₂.succ) ⊆ Pb.range ∧
      Disjoint (segment ℝ z₂ (Pb.v k₂.succ)) Pa.range := by
    refine ⟨(seg_subsegment_right hz₂_in_seg).trans
      ((seg_subsegment_right hq₂_mem_seg).trans (subset_iUnion_of_subset k₂ Subset.rfl)), ?_⟩
    rw [Set.disjoint_left]
    intro x hx hxA
    have hxq₂ := hseg2_only x (seg_subsegment_right hz₂_in_seg hx) hxA
    exact left_not_mem_seg_right hq₂_ne_end hz₂_in_seg hz₂_ne_q₂ (hxq₂ ▸ hx)
  have hconn1_ok' : segment ℝ z₁ (A.v i₁ + η • A.mVec σ₁ i₁) ⊆ Open_mid ∧
      Disjoint (segment ℝ z₁ (A.v i₁ + η • A.mVec σ₁ i₁)) Pa.range := by
    rw [hAi₁]; exact hconn1_ok
  have hconn2_ok' : segment ℝ (A.v i₂ + η • A.mVec σ₂ i₂) z₂ ⊆ Open_mid ∧
      Disjoint (segment ℝ (A.v i₂ + η • A.mVec σ₂ i₂) z₂) Pa.range := by
    rw [hAi₂]; exact hconn2_ok
  have hbridge_ok' : segment ℝ (A.v i₂ + η • A.mVec σ₁ i₂) (A.v i₂ + η • A.mVec σ₂ i₂) ⊆ Open_mid ∧
      ∀ x ∈ segment ℝ (A.v i₂ + η • A.mVec σ₁ i₂) (A.v i₂ + η • A.mVec σ₂ i₂), x ∈ Pa.range → x = A.v i₂ := by
    rw [hAi₂]; exact hbridge_ok
  exact assemble_rerouted_polyline Pa Pb A hi₁_lt_i₂ hk₁_min hk₂_max hseg_pre_z1 hseg_z2_suf
    hconn1_ok' hconn2_ok' hbridge_ok' hoff_ok

/-! ### Part 5: Drawing Surgery and Crossing Count Reduction -/

private lemma inner_eq_arc_image {W : Type} {K : SimpleGraph W} (D : Drawing K)
    (d : K.Dart) :
    D.inner d.edge = (D.arc d) '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
  ext p
  simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, t, ht, rfl⟩
    rcases (SimpleGraph.dart_edge_eq_iff r d).mp hr with rfl | rfl
    · exact ⟨t, ht, rfl⟩
    · refine ⟨unitInterval.symm t, ?_, ?_⟩
      · constructor <;> simp only [unitInterval.coe_symm_eq] <;> linarith [ht.1, ht.2]
      · rw [D.arc_symm]; rfl
  · rintro ⟨t, ht, rfl⟩
    exact ⟨d, rfl, t, ht, rfl⟩

/-- Main general reduction: if a finite simple graph `K` has a good drawing `F` in which edges
`a, b` share no vertices, cross at least twice (`z ≠ w`), and `a` crosses no third edge, then
there is a good drawing `E` with `E.crossingPairs.ncard ≤ F.crossingPairs.ncard` and
`E.crossings.ncard < F.crossings.ncard`. -/
private lemma eliminate_repeated_pair {W : Type} [Fintype W] (K : SimpleGraph W)
    (F : Drawing K) (hF : F.Good) (a b : Sym2 W)
    (hab : (a, b) ∈ F.crossingPairs)
    (honly : ∀ c, (a, c) ∈ F.crossingPairs → c = b)
    (hdisj_ends : ∀ x ∈ a, ∀ y ∈ b, x ≠ y)
    (z w : P) (hzw : z ≠ w) (hz : (a, b, z) ∈ F.crossings) (hw : (a, b, w) ∈ F.crossings) :
    ∃ E : Drawing K, E.Good ∧ E.crossingPairs.ncard ≤ F.crossingPairs.ncard ∧
      E.crossings.ncard < F.crossings.ncard := by
  classical
  have ha_mem : a ∈ K.edgeSet := hab.1
  have hb_mem : b ∈ K.edgeSet := hab.2.1
  have hab_ne : a ≠ b := hab.2.2.1
  -- Pick darts `da` for `a` and `db` for `b`
  have hex_dart : ∀ e ∈ K.edgeSet, ∃ d : K.Dart, d.edge = e := by
    intro e he
    induction e using Sym2.ind with
    | _ x y => exact ⟨⟨(x, y), he⟩, rfl⟩
  obtain ⟨da, hda⟩ := hex_dart a ha_mem
  obtain ⟨db, hdb⟩ := hex_dart b hb_mem
  let α := F.arc da
  let β := F.arc db
  have hα_inj : Function.Injective α := F.arc_inj da
  have hβ_inj : Function.Injective β := F.arc_inj db
  have hinner_a : F.inner a = α '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
    rw [← hda]; exact inner_eq_arc_image F da
  have hinner_b : F.inner b = β '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
    rw [← hdb]; exact inner_eq_arc_image F db
  -- Compact set `Bad` = all vertices and all other edges
  let Bad : Set P := Set.range F.pos ∪ ⋃ (d : K.Dart) (_ : d.edge ≠ a ∧ d.edge ≠ b), Set.range (F.arc d)
  have hBad_closed : IsClosed Bad := by
    refine (Set.finite_range F.pos).isClosed.union ?_
    refine isClosed_iUnion_of_finite fun d => ?_
    by_cases h : d.edge ≠ a ∧ d.edge ≠ b
    · simpa [h] using (isCompact_range (F.arc d).continuous).isClosed
    · simp [h]
  have hinner_a_not_Bad : ∀ p ∈ F.inner a, p ∉ Bad := by
    intro p hp hbad
    rcases hbad with hpos | hother
    · exact not_pos F hp hpos
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hother
      obtain ⟨⟨hda', hdb'⟩, hpd⟩ := mem_iUnion.mp hd
      rcases arc_parts F d p hpd with h1 | h1 | h1
      · exact not_pos F hp ⟨d.fst, h1.symm⟩
      · exact not_pos F hp ⟨d.snd, h1.symm⟩
      · have hpair : (a, d.edge) ∈ F.crossingPairs :=
          ⟨ha_mem, d.edge_mem, hda'.symm, ⟨p, hp, h1⟩⟩
        exact hdb' (honly d.edge hpair)
  -- Endpoints of `α` avoid `range β` and vice versa
  have hα_end_not_β : α 0 ∉ Set.range β ∧ α 1 ∉ Set.range β := by
    have haux : ∀ v ∈ a, F.pos v ∉ Set.range β := by
      intro v hv hmem
      rcases arc_parts F db (F.pos v) hmem with h1 | h1 | h1
      · exact hdisj_ends v hv db.fst (hdb ▸ Sym2.mem_mk_left db.fst db.snd) (F.pos_inj h1)
      · exact hdisj_ends v hv db.snd (hdb ▸ Sym2.mem_mk_right db.fst db.snd) (F.pos_inj h1)
      · exact not_pos F h1 ⟨v, rfl⟩
    exact ⟨by rw [α.source]; exact haux da.fst (hda ▸ Sym2.mem_mk_left da.fst da.snd),
      by rw [α.target]; exact haux da.snd (hda ▸ Sym2.mem_mk_right da.fst da.snd)⟩
  have hβ_end_not_α : β 0 ∉ Set.range α ∧ β 1 ∉ Set.range α := by
    have haux : ∀ v ∈ b, F.pos v ∉ Set.range α := by
      intro v hv hmem
      rcases arc_parts F da (F.pos v) hmem with h1 | h1 | h1
      · exact hdisj_ends da.fst (hda ▸ Sym2.mem_mk_left da.fst da.snd) v hv (F.pos_inj h1.symm)
      · exact hdisj_ends da.snd (hda ▸ Sym2.mem_mk_right da.fst da.snd) v hv (F.pos_inj h1.symm)
      · exact not_pos F h1 ⟨v, rfl⟩
    exact ⟨by rw [β.source]; exact haux db.fst (hdb ▸ Sym2.mem_mk_left db.fst db.snd),
      by rw [β.target]; exact haux db.snd (hdb ▸ Sym2.mem_mk_right db.fst db.snd)⟩
  -- Crossing windows `[s₁, s₂]` on `α` and `[t₁, t₂]` on `β`
  let S_a : Set unitInterval := α ⁻¹' Set.range β
  let T_b : Set unitInterval := β ⁻¹' Set.range α
  have hSa_cl : IsClosed S_a := (isCompact_range β.continuous).isClosed.preimage α.continuous
  have hTb_cl : IsClosed T_b := (isCompact_range α.continuous).isClosed.preimage β.continuous
  obtain ⟨sz, hsz_ioo, hsz_eq⟩ := (hinner_a ▸ hz.2.2.2.1)
  obtain ⟨sw, hsw_ioo, hsw_eq⟩ := (hinner_a ▸ hw.2.2.2.1)
  obtain ⟨tz, htz_ioo, htz_eq⟩ := (hinner_b ▸ hz.2.2.2.2)
  obtain ⟨tw, htw_ioo, htw_eq⟩ := (hinner_b ▸ hw.2.2.2.2)
  dsimp only at hsz_eq hsw_eq htz_eq htw_eq
  have hsz_Sa : sz ∈ S_a := ⟨tz, htz_eq.trans hsz_eq.symm⟩
  have hsw_Sa : sw ∈ S_a := ⟨tw, htw_eq.trans hsw_eq.symm⟩
  have htz_Tb : tz ∈ T_b := ⟨sz, hsz_eq.trans htz_eq.symm⟩
  have htw_Tb : tw ∈ T_b := ⟨sw, hsw_eq.trans htw_eq.symm⟩
  obtain ⟨s₁, hs₁_mem, hs₁_min⟩ := hSa_cl.isCompact.exists_isLeast ⟨sz, hsz_Sa⟩
  obtain ⟨s₂, hs₂_mem, hs₂_max⟩ := hSa_cl.isCompact.exists_isGreatest ⟨sz, hsz_Sa⟩
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hTb_cl.isCompact.exists_isLeast ⟨tz, htz_Tb⟩
  obtain ⟨t₂, ht₂_mem, ht₂_max⟩ := hTb_cl.isCompact.exists_isGreatest ⟨tz, htz_Tb⟩
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne unitInterval.nonneg' (by
    intro he; subst he; exact hα_end_not_β.1 hs₁_mem)
  have hs₂_lt1 : s₂ < 1 := lt_of_le_of_ne unitInterval.le_one' (by
    intro he; subst he; exact hα_end_not_β.2 hs₂_mem)
  have hs₁_lt_s₂ : s₁ < s₂ := by
    have hne : sz ≠ sw := fun h => hzw (by rw [← hsz_eq, h, hsw_eq])
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_of_le_of_lt (hs₁_min hsz_Sa) (lt_of_lt_of_le h (hs₂_max hsw_Sa))
    · exact lt_of_le_of_lt (hs₁_min hsw_Sa) (lt_of_lt_of_le h (hs₂_max hsz_Sa))
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne unitInterval.nonneg' (by
    intro he; subst he; exact hβ_end_not_α.1 ht₁_mem)
  have ht₂_lt1 : t₂ < 1 := lt_of_le_of_ne unitInterval.le_one' (by
    intro he; subst he; exact hβ_end_not_α.2 ht₂_mem)
  have ht₁_lt_t₂ : t₁ < t₂ := by
    have hne : tz ≠ tw := fun h => hzw (by rw [← htz_eq, h, htw_eq])
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_of_le_of_lt (ht₁_min htz_Tb) (lt_of_lt_of_le h (ht₂_max htw_Tb))
    · exact lt_of_le_of_lt (ht₁_min htw_Tb) (lt_of_lt_of_le h (ht₂_max htz_Tb))
  -- Choose `0 < s₀ < s₁ < s₂ < s₃ < 1`
  obtain ⟨s₀, hs₀_pos, hs₀_lt⟩ := exists_between hs₁_pos
  obtain ⟨s₃, hs₃_gt, hs₃_lt1⟩ := exists_between hs₂_lt1
  -- Open set `U₁ = (Bad ∪ α([0, s₀]) ∪ α([s₃, 1]))ᶜ` contains `α([s₁, s₂])`
  let U₁ : Set P := (Bad ∪ α '' Icc 0 s₀ ∪ α '' Icc s₃ 1)ᶜ
  have hU₁_open : IsOpen U₁ :=
    ((hBad_closed.union (isCompact_Icc.image α.continuous).isClosed).union
      (isCompact_Icc.image α.continuous).isClosed).isOpen_compl
  have hα_mid_U₁ : α '' Icc s₁ s₂ ⊆ U₁ := by
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩ hbad
    rcases hbad with (hB | ⟨u, hu, heq⟩) | ⟨u, hu, heq⟩
    · have hs_ioo : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hs₁_pos hs1, lt_of_le_of_lt hs2 hs₂_lt1⟩
      exact hinner_a_not_Bad (α s) (hinner_a ▸ ⟨s, hs_ioo, rfl⟩) hB
    · have := hα_inj heq; subst this
      exact (lt_of_le_of_lt hu.2 (lt_of_lt_of_le hs₀_lt hs1)).false
    · have := hα_inj heq; subst this
      exact (lt_of_le_of_lt hs2 (lt_of_lt_of_le hs₃_gt hu.1)).false
  have hβt₁_in_αmid : β t₁ ∈ α '' Icc s₁ s₂ := by
    obtain ⟨r, hr⟩ := ht₁_mem
    have hr_Sa : r ∈ S_a := ⟨t₁, hr.symm⟩
    exact ⟨r, ⟨hs₁_min hr_Sa, hs₂_max hr_Sa⟩, hr⟩
  have hβt₂_in_αmid : β t₂ ∈ α '' Icc s₁ s₂ := by
    obtain ⟨r, hr⟩ := ht₂_mem
    have hr_Sa : r ∈ S_a := ⟨t₂, hr.symm⟩
    exact ⟨r, ⟨hs₁_min hr_Sa, hs₂_max hr_Sa⟩, hr⟩
  -- Choose `0 < t₁' < t₁` and `t₂ < t₂' < 1` so `β([t₁', t₁]) ⊆ U₁` and `β([t₂, t₂']) ⊆ U₁`
  have hβ_pre_U₁ : IsOpen (β ⁻¹' U₁) := hU₁_open.preimage β.continuous
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.isOpen_iff.mp hβ_pre_U₁ t₁ (hα_mid_U₁ hβt₁_in_αmid)
  obtain ⟨ε₂, hε₂_pos, hε₂_ball⟩ := Metric.isOpen_iff.mp hβ_pre_U₁ t₂ (hα_mid_U₁ hβt₂_in_αmid)
  let t₁' : unitInterval := ⟨max ((t₁ : ℝ) / 2) ((t₁ : ℝ) - ε₁ / 2), by
    constructor
    · exact le_max_of_le_left (half_pos ht₁_pos).le
    · exact max_le (by linarith [unitInterval.le_one t₁]) (by linarith [unitInterval.le_one t₁])⟩
  have ht₁'_pos : 0 < t₁' := show (0 : ℝ) < max ((t₁ : ℝ) / 2) ((t₁ : ℝ) - ε₁ / 2) from
    lt_of_lt_of_le (half_pos ht₁_pos) (le_max_left _ _)
  have ht₁'_lt : t₁' < t₁ := show max ((t₁ : ℝ) / 2) ((t₁ : ℝ) - ε₁ / 2) < (t₁ : ℝ) from
    max_lt (half_lt_self ht₁_pos) (by linarith)
  have hβ_col1 : β '' Icc t₁' t₁ ⊆ U₁ := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    apply hε₁_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (show (t : ℝ) ≤ (t₁ : ℝ) from ht2))]
    have : (t₁ : ℝ) - ε₁ / 2 ≤ (t : ℝ) := (le_max_right _ _).trans ht1
    linarith
  let t₂' : unitInterval := ⟨min (((t₂ : ℝ) + 1) / 2) ((t₂ : ℝ) + ε₂ / 2), by
    constructor
    · exact le_min (by linarith [unitInterval.nonneg t₂]) (by linarith [unitInterval.nonneg t₂])
    · exact min_le_of_left_le (by linarith [unitInterval.le_one t₂])⟩
  have ht₂'_gt : t₂ < t₂' := show (t₂ : ℝ) < min (((t₂ : ℝ) + 1) / 2) ((t₂ : ℝ) + ε₂ / 2) from
    lt_min (by linarith [show (t₂ : ℝ) < 1 from ht₂_lt1]) (by linarith)
  have ht₂'_lt1 : t₂' < 1 := show min (((t₂ : ℝ) + 1) / 2) ((t₂ : ℝ) + ε₂ / 2) < (1 : ℝ) from
    lt_of_le_of_lt (min_le_left _ _) (by linarith [show (t₂ : ℝ) < 1 from ht₂_lt1])
  have hβ_col2 : β '' Icc t₂ t₂' ⊆ U₁ := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    apply hε₂_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (show (t₂ : ℝ) ≤ (t : ℝ) from ht1))]
    have : (t : ℝ) ≤ (t₂ : ℝ) + ε₂ / 2 := (show (t : ℝ) ≤ (t₂' : ℝ) from ht2).trans (min_le_right _ _)
    linarith
  -- Connected bridge `K_conn = β([t₁', t₁]) ∪ α([s₁, s₂]) ∪ β([t₂, t₂']) ⊆ U₁`
  let K_conn : Set P := β '' Icc t₁' t₁ ∪ α '' Icc s₁ s₂ ∪ β '' Icc t₂ t₂'
  have hK_conn_sub : K_conn ⊆ U₁ :=
    union_subset (union_subset hβ_col1 hα_mid_U₁) hβ_col2
  have hK_conn_connected : IsConnected K_conn := by
    have hc1 : IsConnected (β '' Icc t₁' t₁) :=
      (isConnected_Icc ht₁'_lt.le).image β β.continuous.continuousOn
    have hc2 : IsConnected (α '' Icc s₁ s₂) :=
      (isConnected_Icc hs₁_lt_s₂.le).image α α.continuous.continuousOn
    have hc3 : IsConnected (β '' Icc t₂ t₂') :=
      (isConnected_Icc ht₂'_gt.le).image β β.continuous.continuousOn
    have hc12 : IsConnected (β '' Icc t₁' t₁ ∪ α '' Icc s₁ s₂) :=
      IsConnected.union ⟨β t₁, ⟨t₁, ⟨ht₁'_lt.le, le_rfl⟩, rfl⟩, hβt₁_in_αmid⟩ hc1 hc2
    exact IsConnected.union ⟨β t₂, Or.inr hβt₂_in_αmid, ⟨t₂, ⟨le_rfl, ht₂'_gt.le⟩, rfl⟩⟩ hc12 hc3
  -- `B_ends = β([0, t₁']) ∪ β([t₂', 1])` is compact and disjoint from `range α`
  let B_ends : Set P := β '' Icc 0 t₁' ∪ β '' Icc t₂' 1
  have hB_ends_closed : IsClosed B_ends :=
    (isCompact_Icc.image β.continuous).isClosed.union (isCompact_Icc.image β.continuous).isClosed
  have hB_ends_disj_α : Disjoint B_ends (Set.range α) := by
    rw [Set.disjoint_left]
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hαm
    · exact (lt_of_le_of_lt ht.2 ht₁'_lt).not_ge (ht₁_min hαm)
    · exact (lt_of_lt_of_le ht₂'_gt ht.1).not_ge (ht₂_max hαm)
  -- Step 3: Replace `α([s₀, s₃])` by a simple polyline `Pa` in `W_a = (Bad ∪ B_ends)ᶜ`
  let W_a : Set P := (Bad ∪ B_ends)ᶜ
  have hWa_open : IsOpen W_a := (hBad_closed.union hB_ends_closed).isOpen_compl
  have hα_s03_Wa : α '' Icc s₀ s₃ ⊆ W_a := by
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩ (hbad | hbend)
    · have hs_ioo : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hs₀_pos hs1, lt_of_le_of_lt hs2 hs₃_lt1⟩
      exact hinner_a_not_Bad (α s) (hinner_a ▸ ⟨s, hs_ioo, rfl⟩) hbad
    · exact Set.disjoint_left.mp hB_ends_disj_α hbend ⟨s, rfl⟩
  have hs₀_lt_s₃ : s₀ < s₃ := hs₀_lt.trans (hs₁_lt_s₂.trans hs₃_gt)
  obtain ⟨Qa, hQa0, hQa1, hQa_sub⟩ := exists_polyline_in_open hWa_open
    ((isConnected_Icc hs₀_lt_s₃.le).image α α.continuous.continuousOn)
    hα_s03_Wa ⟨s₀, ⟨le_rfl, hs₀_lt_s₃.le⟩, rfl⟩ ⟨s₃, ⟨hs₀_lt_s₃.le, le_rfl⟩, rfl⟩
    (hα_inj.ne hs₀_lt_s₃.ne)
  have hα0_not_Qa : F.pos da.fst ∉ Qa.range := fun h =>
    hQa_sub h (Or.inl (Or.inl ⟨da.fst, rfl⟩))
  have hα1_not_Qa : F.pos da.snd ∉ Qa.range := fun h =>
    hQa_sub h (Or.inl (Or.inl ⟨da.snd, rfl⟩))
  obtain ⟨u₁, u₂, Pa, hu₁_pos, hu₁_le, hu₂_ge, hu₂_lt1, hPa0, hPa1, hPa_sub, hPa_hit1, hPa_hit2⟩ :=
    trim_polyline_to_path α hα_inj hs₀_pos hs₀_lt_s₃ hs₃_lt1 Qa hQa0 hQa1 hα0_not_Qa hα1_not_Qa
  have hu₁_lt_u₂ : u₁ < u₂ := lt_of_le_of_lt hu₁_le (lt_of_lt_of_le hs₀_lt_s₃ hu₂_ge)
  obtain ⟨pPa, hpPa_inj, hpPa_ran⟩ := Pa.exists_path
  let pPa' : Path (α u₁) (α u₂) := pPa.cast hPa0.symm hPa1.symm
  obtain ⟨α_new, hα_new_inj, hα_new_ran⟩ :=
    join_three_paths α hα_inj hu₁_pos hu₁_lt_u₂ hu₂_lt1 pPa' hpPa_inj
      (fun p hp => hPa_hit1 p (hpPa_ran ▸ hp)) (fun p hp => hPa_hit2 p (hpPa_ran ▸ hp))
  have hα_new_ran' : Set.range α_new = α '' Icc 0 u₁ ∪ Pa.range ∪ α '' Icc u₂ 1 := by
    rw [hα_new_ran]; change _ = _; rw [← hpPa_ran]; rfl
  -- Step 4: Connect `β t₁'` to `β t₂'` by a simple polyline `Pb` in `Open_b`
  let A_ends : Set P := α '' Icc 0 u₁ ∪ α '' Icc u₂ 1
  have hA_ends_closed : IsClosed A_ends :=
    (isCompact_Icc.image α.continuous).isClosed.union (isCompact_Icc.image α.continuous).isClosed
  let Open_b : Set P := (Bad ∪ A_ends)ᶜ
  have hOpen_b : IsOpen Open_b := (hBad_closed.union hA_ends_closed).isOpen_compl
  have hU₁_sub_Open_b : U₁ ⊆ Open_b := by
    intro p hp hbad
    apply hp
    rcases hbad with hB | (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact Or.inl (Or.inl hB)
    · exact Or.inl (Or.inr ⟨s, ⟨hs.1, hs.2.trans hu₁_le⟩, rfl⟩)
    · exact Or.inr ⟨s, ⟨hu₂_ge.trans hs.1, hs.2⟩, rfl⟩
  have ht₁'_lt_t₂' : t₁' < t₂' := ht₁'_lt.trans (ht₁_lt_t₂.trans ht₂'_gt)
  obtain ⟨Qb, hQb0, hQb1, hQb_sub⟩ := exists_polyline_in_open hOpen_b hK_conn_connected
    (hK_conn_sub.trans hU₁_sub_Open_b)
    (Or.inl (Or.inl ⟨t₁', ⟨le_rfl, ht₁'_lt.le⟩, rfl⟩))
    (Or.inr ⟨t₂', ⟨ht₂'_gt.le, le_rfl⟩, rfl⟩)
    (hβ_inj.ne ht₁'_lt_t₂'.ne)
  have hβ0_not_Qb : F.pos db.fst ∉ Qb.range := fun h =>
    hQb_sub h (Or.inl (Or.inl ⟨db.fst, rfl⟩))
  have hβ1_not_Qb : F.pos db.snd ∉ Qb.range := fun h =>
    hQb_sub h (Or.inl (Or.inl ⟨db.snd, rfl⟩))
  obtain ⟨v₁, v₂, Pb, hv₁_pos, hv₁_le, hv₂_ge, hv₂_lt1, hPb0, hPb1, hPb_sub, hPb_hit1, hPb_hit2⟩ :=
    trim_polyline_to_path β hβ_inj ht₁'_pos ht₁'_lt_t₂' ht₂'_lt1 Qb hQb0 hQb1 hβ0_not_Qb hβ1_not_Qb
  have hv₁_lt_v₂ : v₁ < v₂ := lt_of_le_of_lt hv₁_le (lt_of_lt_of_le ht₁'_lt_t₂' hv₂_ge)
  -- Step 5: Reroute `Pb` along `Pa` inside `Open_mid := (Bad ∪ A_ends ∪ B_ends)ᶜ`!
  let Open_mid : Set P := (Bad ∪ A_ends ∪ B_ends)ᶜ
  have hOpen_mid : IsOpen Open_mid :=
    ((hBad_closed.union hA_ends_closed).union hB_ends_closed).isOpen_compl
  have hPa_sub_Wa : Pa.range ⊆ W_a := hPa_sub.trans hQa_sub
  have hPb_sub_Ob : Pb.range ⊆ Open_b := hPb_sub.trans hQb_sub
  have ha_ends_not_b : Pa.v 0 ∉ Pb.range ∧ Pa.v (Fin.last Pa.n) ∉ Pb.range := by
    constructor
    · intro h; exact hPb_sub_Ob h (Or.inr (Or.inl ⟨u₁, ⟨unitInterval.nonneg', le_rfl⟩, hPa0.symm⟩))
    · intro h; exact hPb_sub_Ob h (Or.inr (Or.inr ⟨u₂, ⟨le_rfl, unitInterval.le_one'⟩, hPa1.symm⟩))
  have hb_ends_not_a : Pb.v 0 ∉ Pa.range ∧ Pb.v (Fin.last Pb.n) ∉ Pa.range := by
    constructor
    · intro h; exact hPa_sub_Wa h (Or.inr (Or.inl ⟨v₁, ⟨unitInterval.nonneg', hv₁_le⟩, hPb0.symm⟩))
    · intro h; exact hPa_sub_Wa h (Or.inr (Or.inr ⟨v₂, ⟨hv₂_ge, unitInterval.le_one'⟩, hPb1.symm⟩))
  have ha_int_open : ∀ p ∈ Pa.range, p ≠ Pa.v 0 → p ≠ Pa.v (Fin.last Pa.n) → p ∈ Open_mid := by
    intro p hp hp0 hp1 hbad
    rcases hbad with (hB | (hA1 | hA2)) | hBend
    · exact hPa_sub_Wa hp (Or.inl hB)
    · exact hp0 ((hPa_hit1 p hp hA1).trans hPa0.symm)
    · exact hp1 ((hPa_hit2 p hp hA2).trans hPa1.symm)
    · exact hPa_sub_Wa hp (Or.inr hBend)
  obtain ⟨Pb', hPb'0, hPb'1, hPb'_sub, hPb'_inter⟩ :=
    reroute_polyline Pa Pb hOpen_mid ha_ends_not_b hb_ends_not_a ha_int_open
  -- Build `β_new` from `β|[0, v₁]`, `Pb'`, and `β|[v₂, 1]`
  obtain ⟨pPb', hpPb'_inj, hpPb'_ran⟩ := Pb'.exists_path
  let pPb'' : Path (β v₁) (β v₂) := pPb'.cast (hPb'0.trans hPb0).symm (hPb'1.trans hPb1).symm
  have hPb'_sub_Ob : Pb'.range ⊆ Open_b := by
    intro p hp
    rcases hPb'_sub hp with h1 | h2
    · exact hPb_sub_Ob h1
    · intro hbad; exact h2 (Or.inl hbad)
  have hPb'_hit1 : ∀ p ∈ Pb'.range, p ∈ β '' Icc 0 v₁ → p = β v₁ := by
    intro p hp hp1
    rcases hPb'_sub hp with h1 | h2
    · exact hPb_hit1 p h1 hp1
    · exfalso
      obtain ⟨t, ht, rfl⟩ := hp1
      exact h2 (Or.inr (Or.inl ⟨t, ⟨ht.1, ht.2.trans hv₁_le⟩, rfl⟩))
  have hPb'_hit2 : ∀ p ∈ Pb'.range, p ∈ β '' Icc v₂ 1 → p = β v₂ := by
    intro p hp hp2
    rcases hPb'_sub hp with h1 | h2
    · exact hPb_hit2 p h1 hp2
    · exfalso
      obtain ⟨t, ht, rfl⟩ := hp2
      exact h2 (Or.inr (Or.inr ⟨t, ⟨hv₂_ge.trans ht.1, ht.2⟩, rfl⟩))
  obtain ⟨β_new, hβ_new_inj, hβ_new_ran⟩ :=
    join_three_paths β hβ_inj hv₁_pos hv₁_lt_v₂ hv₂_lt1 pPb'' hpPb'_inj
      (fun p hp => hPb'_hit1 p (hpPb'_ran ▸ hp)) (fun p hp => hPb'_hit2 p (hpPb'_ran ▸ hp))
  have hβ_new_ran' : Set.range β_new = β '' Icc 0 v₁ ∪ Pb'.range ∪ β '' Icc v₂ 1 := by
    rw [hβ_new_ran]; change _ = _; rw [← hpPb'_ran]; rfl
  -- Verify `α_new` and `β_new` avoid `range F.pos` on `(0, 1)`
  have hα_new_avoids : ∀ t : unitInterval, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → α_new t ∉ Set.range F.pos := by
    intro t ht hpos
    obtain ⟨h0, h1⟩ := interior_ne hα_new_inj ht
    have hmem : α_new t ∈ α '' Icc 0 u₁ ∪ Pa.range ∪ α '' Icc u₂ 1 := hα_new_ran' ▸ mem_range_self t
    rcases hmem with (⟨s, hs, heq⟩ | hp) | ⟨s, hs, heq⟩
    · have hs0 : (0 : unitInterval) < s := lt_of_le_of_ne hs.1 (fun h => h0 (by rw [← heq, ← h, α.source]))
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 (hu₁_lt_u₂.trans hu₂_lt1)
      exact F.arc_avoids da s ⟨hs0, hs1⟩ (heq ▸ hpos)
    · exact hPa_sub_Wa hp (Or.inl (Or.inl hpos))
    · have hs0 : (0 : unitInterval) < s := lt_of_lt_of_le (hu₁_pos.trans hu₁_lt_u₂) hs.1
      have hs1 : s < 1 := lt_of_le_of_ne hs.2 (fun h => h1 (by rw [← heq, h, α.target]))
      exact F.arc_avoids da s ⟨hs0, hs1⟩ (heq ▸ hpos)
  have hβ_new_avoids : ∀ t : unitInterval, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → β_new t ∉ Set.range F.pos := by
    intro t ht hpos
    obtain ⟨h0, h1⟩ := interior_ne hβ_new_inj ht
    have hmem : β_new t ∈ β '' Icc 0 v₁ ∪ Pb'.range ∪ β '' Icc v₂ 1 := hβ_new_ran' ▸ mem_range_self t
    rcases hmem with (⟨s, hs, heq⟩ | hp) | ⟨s, hs, heq⟩
    · have hs0 : (0 : unitInterval) < s := lt_of_le_of_ne hs.1 (fun h => h0 (by rw [← heq, ← h, β.source]))
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 (hv₁_lt_v₂.trans hv₂_lt1)
      exact F.arc_avoids db s ⟨hs0, hs1⟩ (heq ▸ hpos)
    · exact hPb'_sub_Ob hp (Or.inl (Or.inl hpos))
    · have hs0 : (0 : unitInterval) < s := lt_of_lt_of_le (hv₁_pos.trans hv₁_lt_v₂) hs.1
      have hs1 : s < 1 := lt_of_le_of_ne hs.2 (fun h => h1 (by rw [← heq, h, β.target]))
      exact F.arc_avoids db s ⟨hs0, hs1⟩ (heq ▸ hpos)
  -- Step 6: Construct `E : Drawing K` by updating only the arcs of `a` and `b`
  have hda_ne_symm : da ≠ da.symm := fun h => da.fst_ne_snd (congrArg (fun r => r.fst) h)
  have hdb_ne_symm : db ≠ db.symm := fun h => db.fst_ne_snd (congrArg (fun r => r.fst) h)
  have hda_ne_db : da ≠ db := fun h => hab_ne (hda.symm.trans ((congrArg SimpleGraph.Dart.edge h).trans hdb))
  have hda_ne_dbs : da ≠ db.symm := fun h => hab_ne (hda.symm.trans ((congrArg SimpleGraph.Dart.edge h).trans (db.edge_symm.trans hdb)))
  have hdas_ne_db : da.symm ≠ db := fun h => hab_ne ((da.edge_symm.trans hda).symm.trans ((congrArg SimpleGraph.Dart.edge h).trans hdb))
  have hdas_ne_dbs : da.symm ≠ db.symm := fun h => hda_ne_db (by simpa using congrArg SimpleGraph.Dart.symm h)
  let newArc (d : K.Dart) : Path (F.pos d.fst) (F.pos d.snd) :=
    if h1 : d = da then α_new.cast (congrArg (fun r => F.pos r.fst) h1) (congrArg (fun r => F.pos r.snd) h1)
    else if h2 : d = da.symm then α_new.symm.cast (congrArg (fun r => F.pos r.fst) h2) (congrArg (fun r => F.pos r.snd) h2)
    else if h3 : d = db then β_new.cast (congrArg (fun r => F.pos r.fst) h3) (congrArg (fun r => F.pos r.snd) h3)
    else if h4 : d = db.symm then β_new.symm.cast (congrArg (fun r => F.pos r.fst) h4) (congrArg (fun r => F.pos r.snd) h4)
    else F.arc d
  let E : Drawing K := {
    pos := F.pos
    pos_inj := F.pos_inj
    arc := newArc
    arc_inj := fun d => by
      dsimp only [newArc]
      split_ifs with h1 h2 h3 h4
      · exact hα_new_inj
      · exact reverse_inj α_new hα_new_inj
      · exact hβ_new_inj
      · exact reverse_inj β_new hβ_new_inj
      · exact F.arc_inj d
    arc_symm := fun d => by
      dsimp only [newArc]
      by_cases h1 : d = da
      · subst h1
        simp only [dif_neg hda_ne_symm.symm]
        rfl
      · by_cases h2 : d = da.symm
        · subst h2
          simp only [SimpleGraph.Dart.symm_symm, dif_neg hda_ne_symm.symm]
          exact α_new.symm_symm.symm
        · by_cases h3 : d = db
          · subst h3
            simp only [dif_neg hda_ne_db.symm, dif_neg hdas_ne_db.symm,
              dif_neg hda_ne_dbs.symm, dif_neg hdas_ne_dbs.symm,
              dif_neg hdb_ne_symm.symm]
            rfl
          · by_cases h4 : d = db.symm
            · subst h4
              simp only [SimpleGraph.Dart.symm_symm, dif_neg hda_ne_db.symm, dif_neg hdas_ne_db.symm,
                dif_neg hda_ne_dbs.symm, dif_neg hdas_ne_dbs.symm,
                dif_neg hdb_ne_symm.symm]
              exact β_new.symm_symm.symm
            · have hs1 : d.symm ≠ da := fun h => h2 (by simpa using congrArg SimpleGraph.Dart.symm h)
              have hs2 : d.symm ≠ da.symm := fun h => h1 (by simpa using congrArg SimpleGraph.Dart.symm h)
              have hs3 : d.symm ≠ db := fun h => h4 (by simpa using congrArg SimpleGraph.Dart.symm h)
              have hs4 : d.symm ≠ db.symm := fun h => h3 (by simpa using congrArg SimpleGraph.Dart.symm h)
              simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4,
                dif_neg hs1, dif_neg hs2, dif_neg hs3, dif_neg hs4]
              exact F.arc_symm d
    arc_avoids := fun d t ht => by
      dsimp only [newArc]
      split_ifs with h1 h2 h3 h4
      · exact hα_new_avoids t ht
      · exact hα_new_avoids (unitInterval.symm t)
          ⟨by simp only [unitInterval.coe_symm_eq]; linarith [ht.2],
           by simp only [unitInterval.coe_symm_eq]; linarith [ht.1]⟩
      · exact hβ_new_avoids t ht
      · exact hβ_new_avoids (unitInterval.symm t)
          ⟨by simp only [unitInterval.coe_symm_eq]; linarith [ht.2],
           by simp only [unitInterval.coe_symm_eq]; linarith [ht.1]⟩
      · exact F.arc_avoids d t ht
  }
  -- Compute `E.inner e` for all edges `e`
  have hE_inner_a : E.inner a = α_new '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
    rw [← hda, inner_eq_arc_image E da]
    simp [E, newArc]
  have hE_inner_b : E.inner b = β_new '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
    rw [← hdb, inner_eq_arc_image E db]
    simp [E, newArc, hda_ne_db.symm, hdas_ne_db.symm]
  have hE_inner_other : ∀ e ∈ K.edgeSet, e ≠ a → e ≠ b → E.inner e = F.inner e := by
    intro e he hea heb
    obtain ⟨d, hd⟩ := hex_dart e he
    rw [← hd, inner_eq_arc_image E d, inner_eq_arc_image F d]
    have h1 : d ≠ da := fun h => hea (hd.symm.trans ((congrArg SimpleGraph.Dart.edge h).trans hda))
    have h2 : d ≠ da.symm := fun h => hea (hd.symm.trans ((congrArg SimpleGraph.Dart.edge h).trans (da.edge_symm.trans hda)))
    have h3 : d ≠ db := fun h => heb (hd.symm.trans ((congrArg SimpleGraph.Dart.edge h).trans hdb))
    have h4 : d ≠ db.symm := fun h => heb (hd.symm.trans ((congrArg SimpleGraph.Dart.edge h).trans (db.edge_symm.trans hdb)))
    simp [E, newArc, h1, h2, h3, h4]
  -- Key intersection properties in `E`
  have hEa_not_Bad : ∀ p ∈ E.inner a, p ∉ Bad := by
    intro p hp hbad
    rw [hE_inner_a] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    obtain ⟨h0, h1⟩ := interior_ne hα_new_inj ht
    have hmem : α_new t ∈ α '' Icc 0 u₁ ∪ Pa.range ∪ α '' Icc u₂ 1 := hα_new_ran' ▸ mem_range_self t
    rcases hmem with (⟨s, hs, heq⟩ | hpa) | ⟨s, hs, heq⟩
    · have hs0 : (0 : unitInterval) < s := lt_of_le_of_ne hs.1 (fun h => h0 (by rw [← heq, ← h, α.source]))
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 (hu₁_lt_u₂.trans hu₂_lt1)
      exact hinner_a_not_Bad (α s) (hinner_a ▸ ⟨s, ⟨hs0, hs1⟩, rfl⟩) (heq ▸ hbad)
    · exact hPa_sub_Wa hpa (Or.inl hbad)
    · have hs0 : (0 : unitInterval) < s := lt_of_lt_of_le (hu₁_pos.trans hu₁_lt_u₂) hs.1
      have hs1 : s < 1 := lt_of_le_of_ne hs.2 (fun h => h1 (by rw [← heq, h, α.target]))
      exact hinner_a_not_Bad (α s) (hinner_a ▸ ⟨s, ⟨hs0, hs1⟩, rfl⟩) (heq ▸ hbad)
  have hEa_other_empty : ∀ c ∈ K.edgeSet, c ≠ a → c ≠ b → E.inner a ∩ E.inner c = ∅ := by
    intro c hc hca hcb
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨hpa, hpc⟩
    rw [hE_inner_other c hc hca hcb] at hpc
    obtain ⟨d, hd⟩ := hex_dart c hc
    have hpc_in_Bad : p ∈ Bad := by
      right
      refine mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨⟨hd.symm ▸ hca, hd.symm ▸ hcb⟩, ?_⟩⟩
      rw [← hd, inner_eq_arc_image F d] at hpc
      obtain ⟨t, _, rfl⟩ := hpc
      exact mem_range_self t
    exact hEa_not_Bad p hpa hpc_in_Bad
  have hEb_other_sub : ∀ c ∈ K.edgeSet, c ≠ a → c ≠ b → E.inner b ∩ E.inner c ⊆ F.inner b ∩ F.inner c := by
    intro c hc hca hcb p ⟨hpb, hpc⟩
    rw [hE_inner_other c hc hca hcb] at hpc
    refine ⟨?_, hpc⟩
    obtain ⟨d, hd⟩ := hex_dart c hc
    have hpc_in_Bad : p ∈ Bad := by
      right
      refine mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨⟨hd.symm ▸ hca, hd.symm ▸ hcb⟩, ?_⟩⟩
      rw [← hd, inner_eq_arc_image F d] at hpc
      obtain ⟨t, _, rfl⟩ := hpc
      exact mem_range_self t
    rw [hE_inner_b] at hpb
    obtain ⟨t, ht, rfl⟩ := hpb
    obtain ⟨h0, h1⟩ := interior_ne hβ_new_inj ht
    have hmem : β_new t ∈ β '' Icc 0 v₁ ∪ Pb'.range ∪ β '' Icc v₂ 1 := hβ_new_ran' ▸ mem_range_self t
    rcases hmem with (⟨s, hs, heq⟩ | hpb') | ⟨s, hs, heq⟩
    · have hs0 : (0 : unitInterval) < s := lt_of_le_of_ne hs.1 (fun h => h0 (by rw [← heq, ← h, β.source]))
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 (hv₁_lt_v₂.trans hv₂_lt1)
      exact hinner_b ▸ ⟨s, ⟨hs0, hs1⟩, heq⟩
    · exact (hPb'_sub_Ob hpb' (Or.inl hpc_in_Bad)).elim
    · have hs0 : (0 : unitInterval) < s := lt_of_lt_of_le (hv₁_pos.trans hv₁_lt_v₂) hs.1
      have hs1 : s < 1 := lt_of_le_of_ne hs.2 (fun h => h1 (by rw [← heq, h, β.target]))
      exact hinner_b ▸ ⟨s, ⟨hs0, hs1⟩, heq⟩
  have hEab_subsingleton : (E.inner a ∩ E.inner b).Subsingleton := by
    have hsub : E.inner a ∩ E.inner b ⊆ Pb'.range ∩ Pa.range := by
      rintro p ⟨hpa, hpb⟩
      have hpa' : p ∈ α '' Icc 0 u₁ ∪ Pa.range ∪ α '' Icc u₂ 1 := by
        rw [hE_inner_a] at hpa; obtain ⟨t, _, rfl⟩ := hpa; exact hα_new_ran' ▸ mem_range_self t
      have hpb' : p ∈ β '' Icc 0 v₁ ∪ Pb'.range ∪ β '' Icc v₂ 1 := by
        rw [hE_inner_b] at hpb; obtain ⟨t, _, rfl⟩ := hpb; exact hβ_new_ran' ▸ mem_range_self t
      have hp_in_Pa : p ∈ Pa.range := by
        rcases hpa' with (hA1 | hPa) | hA2
        · exfalso
          rcases hpb' with (⟨s, hs, rfl⟩ | hPb) | ⟨s, hs, rfl⟩
          · obtain ⟨r, _, heq⟩ := hA1
            exact Set.disjoint_left.mp hB_ends_disj_α (Or.inl ⟨s, ⟨hs.1, hs.2.trans hv₁_le⟩, rfl⟩) ⟨r, heq⟩
          · exact hPb'_sub_Ob hPb (Or.inr (Or.inl hA1))
          · obtain ⟨r, _, heq⟩ := hA1
            exact Set.disjoint_left.mp hB_ends_disj_α (Or.inr ⟨s, ⟨hv₂_ge.trans hs.1, hs.2⟩, rfl⟩) ⟨r, heq⟩
        · exact hPa
        · exfalso
          rcases hpb' with (⟨s, hs, rfl⟩ | hPb) | ⟨s, hs, rfl⟩
          · obtain ⟨r, _, heq⟩ := hA2
            exact Set.disjoint_left.mp hB_ends_disj_α (Or.inl ⟨s, ⟨hs.1, hs.2.trans hv₁_le⟩, rfl⟩) ⟨r, heq⟩
          · exact hPb'_sub_Ob hPb (Or.inr (Or.inr hA2))
          · obtain ⟨r, _, heq⟩ := hA2
            exact Set.disjoint_left.mp hB_ends_disj_α (Or.inr ⟨s, ⟨hv₂_ge.trans hs.1, hs.2⟩, rfl⟩) ⟨r, heq⟩
      have hp_in_Pb' : p ∈ Pb'.range := by
        rcases hpb' with (⟨s, hs, rfl⟩ | hPb) | ⟨s, hs, rfl⟩
        · exact (hPa_sub_Wa hp_in_Pa (Or.inr (Or.inl ⟨s, ⟨hs.1, hs.2.trans hv₁_le⟩, rfl⟩))).elim
        · exact hPb
        · exact (hPa_sub_Wa hp_in_Pa (Or.inr (Or.inr ⟨s, ⟨hv₂_ge.trans hs.1, hs.2⟩, rfl⟩))).elim
      exact ⟨hp_in_Pb', hp_in_Pa⟩
    exact hPb'_inter.anti hsub
  -- Compare `E.crossings` and `F.crossings`
  let T_old : Set (Sym2 W × Sym2 W × P) :=
    {t ∈ F.crossings | (t.1 = a ∧ t.2.1 = b) ∨ (t.1 = b ∧ t.2.1 = a)}
  let H_new : Set (Sym2 W × Sym2 W × P) :=
    (fun p => (a, b, p)) '' (E.inner a ∩ E.inner b) ∪ (fun p => (b, a, p)) '' (E.inner a ∩ E.inner b)
  have hH_fin : H_new.Finite := (hEab_subsingleton.finite.image _).union (hEab_subsingleton.finite.image _)
  have hH_card : H_new.ncard ≤ 2 := by
    have hle1 : ∀ {s : Set (Sym2 W × Sym2 W × P)}, s.Subsingleton → s.ncard ≤ 1 := fun hs => by
      rcases hs.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
    have h1 : ((fun p => (a, b, p)) '' (E.inner a ∩ E.inner b)).ncard ≤ 1 :=
      hle1 (hEab_subsingleton.image _)
    have h2 : ((fun p => (b, a, p)) '' (E.inner a ∩ E.inner b)).ncard ≤ 1 :=
      hle1 (hEab_subsingleton.image _)
    exact (Set.ncard_union_le _ _).trans (by omega)
  have hT_sub : T_old ⊆ F.crossings := fun _ h => h.1
  have hT_fin : T_old.Finite := hF.subset hT_sub
  have hT_card : 4 ≤ T_old.ncard := by
    let S4 : Set (Sym2 W × Sym2 W × P) := {(a, b, z), (a, b, w), (b, a, z), (b, a, w)}
    have hS4_sub : S4 ⊆ T_old := by
      rintro t (rfl | rfl | rfl | rfl)
      · exact ⟨hz, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hw, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨hb_mem, ha_mem, hab_ne.symm, hz.2.2.2.2, hz.2.2.2.1⟩, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨⟨hb_mem, ha_mem, hab_ne.symm, hw.2.2.2.2, hw.2.2.2.1⟩, Or.inr ⟨rfl, rfl⟩⟩
    have hS4_card : S4.ncard = 4 := by
      have h1 : (a, b, z) ∉ ({(a, b, w), (b, a, z), (b, a, w)} : Set _) := by
        simp [hzw, hab_ne]
      have h2 : (a, b, w) ∉ ({(b, a, z), (b, a, w)} : Set _) := by
        simp [hab_ne]
      have h3 : (b, a, z) ∉ ({(b, a, w)} : Set _) := by
        simp [hzw]
      dsimp [S4]
      rw [Set.ncard_insert_of_notMem h1 (by simp),
        Set.ncard_insert_of_notMem h2 (by simp),
        Set.ncard_insert_of_notMem h3 (Set.finite_singleton _),
        Set.ncard_singleton]
    exact hS4_card ▸ Set.ncard_le_ncard hS4_sub hT_fin
  have hE_cross_sub : E.crossings ⊆ (F.crossings \ T_old) ∪ H_new := by
    rintro ⟨e₁, e₂, p⟩ ⟨he₁, he₂, hne, hp₁, hp₂⟩
    by_cases h1a : e₁ = a
    · subst h1a
      by_cases h2b : e₂ = b
      · subst h2b; exact Or.inr (Or.inl ⟨p, ⟨hp₁, hp₂⟩, rfl⟩)
      · exfalso
        have hemp := hEa_other_empty e₂ he₂ hne.symm h2b
        exact Set.eq_empty_iff_forall_notMem.mp hemp p ⟨hp₁, hp₂⟩
    · by_cases h2a : e₂ = a
      · subst h2a
        by_cases h1b : e₁ = b
        · subst h1b; exact Or.inr (Or.inr ⟨p, ⟨hp₂, hp₁⟩, rfl⟩)
        · exfalso
          have hemp := hEa_other_empty e₁ he₁ hne h1b
          exact Set.eq_empty_iff_forall_notMem.mp hemp p ⟨hp₂, hp₁⟩
      · left
        refine ⟨⟨he₁, he₂, hne, ?_⟩, fun ht => by rcases ht.2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction⟩
        by_cases h1b : e₁ = b
        · subst h1b
          exact hEb_other_sub e₂ he₂ h2a hne.symm ⟨hp₁, hp₂⟩
        · by_cases h2b : e₂ = b
          · subst h2b
            have h := hEb_other_sub e₁ he₁ h1a hne ⟨hp₂, hp₁⟩
            exact ⟨h.2, h.1⟩
          · rw [hE_inner_other e₁ he₁ h1a h1b] at hp₁
            rw [hE_inner_other e₂ he₂ h2a h2b] at hp₂
            exact ⟨hp₁, hp₂⟩
  have hE_good : E.Good := ((hF.sdiff).union hH_fin).subset hE_cross_sub
  have hE_pairs_sub : E.crossingPairs ⊆ F.crossingPairs := by
    rintro ⟨e₁, e₂⟩ ⟨he₁, he₂, hne, p, hp₁, hp₂⟩
    rcases hE_cross_sub (show (e₁, e₂, p) ∈ E.crossings from ⟨he₁, he₂, hne, hp₁, hp₂⟩) with
      ⟨hFmem, _⟩ | (⟨q, _, heq⟩ | ⟨q, _, heq⟩)
    · exact ⟨he₁, he₂, hne, p, hFmem.2.2.2⟩
    · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      exact hab
    · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      exact ⟨hb_mem, ha_mem, hab_ne.symm, z, hz.2.2.2.2, hz.2.2.2.1⟩
  have hF_pairs_fin : F.crossingPairs.Finite := by
    apply (hF.image (fun t => (t.1, t.2.1))).subset
    rintro ⟨i, j⟩ ⟨hi, hj, hne, p, hp⟩
    exact ⟨(i, j, p), ⟨hi, hj, hne, hp⟩, rfl⟩
  have hE_pairs_le : E.crossingPairs.ncard ≤ F.crossingPairs.ncard :=
    Set.ncard_le_ncard hE_pairs_sub hF_pairs_fin
  have hE_cross_lt : E.crossings.ncard < F.crossings.ncard := by
    have h1 : E.crossings.ncard ≤ ((F.crossings \ T_old) ∪ H_new).ncard :=
      Set.ncard_le_ncard hE_cross_sub ((hF.sdiff).union hH_fin)
    have h2 : ((F.crossings \ T_old) ∪ H_new).ncard ≤ (F.crossings \ T_old).ncard + H_new.ncard :=
      Set.ncard_union_le _ _
    have h3 : (F.crossings \ T_old).ncard + T_old.ncard = F.crossings.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hT_sub hF
    omega
  exact ⟨E, hE_good, hE_pairs_le, hE_cross_lt⟩

end RepeatedCrossingReroute

theorem OMA.solution :
    OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R2.H1 := by
  classical
  intro V _ G J _ K _ F hF _ hmatch _ ⟨a, b, hab, honly, z, w, hzw, hz, hw⟩
  have hba : (b, a) ∈ F.crossingPairs :=
    ⟨hab.2.1, hab.1, hab.2.2.1.symm, z, hz.2.2.2.2, hz.2.2.2.1⟩
  have hdisj_ends : ∀ x ∈ a, ∀ y ∈ b, x ≠ y := fun x hx y hy =>
    (hmatch a b b a hab hba hab.2.2.1 x hx y hy).1
  exact RepeatedCrossingReroute.eliminate_repeated_pair K F hF a b hab honly hdisj_ends z w hzw hz hw

