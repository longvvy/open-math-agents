import OMAReductions.R_wp_filling_area_conjecture_R1_H1_R1

-- Credit: @longvvy

/-!
Proof of `OMA.R_wp_filling_area_conjecture_R1_H1_R1.H2`:
Pointwise a.e. polygon area bound inside any smooth chart `φ` of a compact smooth topological disk.
-/

section
open MeasureTheory Set Filter Topology
open scoped Real

namespace FillingArea.FourPoint

/-- Real plane used throughout the filling-area proof. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Isometry linear map between `Plane` and `ℂ`. -/
noncomputable def planeToComplex : Plane →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨v 0, v 1⟩
      map_add' := fun u v => Complex.ext (by simp) (by simp)
      map_smul' := fun r v => Complex.ext (by simp) (by simp) }

@[simp] lemma planeToComplex_re (v : Plane) : (planeToComplex v).re = v 0 := rfl
@[simp] lemma planeToComplex_im (v : Plane) : (planeToComplex v).im = v 1 := rfl

lemma planeToComplex_norm (v : Plane) : ‖planeToComplex v‖ = ‖v‖ := by
  have h1 : ‖planeToComplex v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two]
  have h2 : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, pow_two]
  nlinarith [norm_nonneg (planeToComplex v), norm_nonneg v]

lemma planeToComplex_injective : Function.Injective planeToComplex := by
  intro u v h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- A continuous angle lift of a curve `γ : Icc 0 1 → ℂ` avoiding `0`. -/
def IsAngleLift (γ : ℝ → ℂ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc 0 1) ∧ ∀ t ∈ Icc 0 1, γ t = ‖γ t‖ * Complex.exp (θ t * Complex.I)

private lemma im_int_mul_two_pi_I (k : ℤ) :
    ((k : ℂ) * (2 * ↑π * Complex.I)).im = k * (2 * π) := by
  rw [show (k : ℂ) * (2 * ↑π * Complex.I) = ((k * (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp

private lemma exp_add_int_two_pi_I (z : ℂ) (k : ℤ) :
    Complex.exp (z + (k : ℂ) * (2 * ↑π * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Helper: multiply polar representations. -/
private lemma polar_mul {w z : ℂ} {α β : ℝ}
    (hw : w = ‖w‖ * Complex.exp (α * Complex.I))
    (hz : z = ‖z‖ * Complex.exp (β * Complex.I)) :
    w * z = ‖w * z‖ * Complex.exp ((α + β : ℝ) * Complex.I) := by
  calc w * z = (‖w‖ * Complex.exp (α * Complex.I)) * (‖z‖ * Complex.exp (β * Complex.I)) := by
          conv_lhs => rw [hw, hz]
    _ = ((‖w‖ * ‖z‖ : ℝ) : ℂ) * (Complex.exp (α * Complex.I) * Complex.exp (β * Complex.I)) := by
          push_cast; ring
    _ = ‖w * z‖ * Complex.exp ((α + β : ℝ) * Complex.I) := by
          rw [← norm_mul, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Existence of a continuous angle lift on `[0, 1]` for any continuous curve in `ℂ \ {0}`. -/
lemma exists_angleLift {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc 0 1))
    (hne : ∀ t ∈ Icc 0 1, γ t ≠ 0) :
    ∃ θ : ℝ → ℝ, IsAngleLift γ θ := by
  have huc : UniformContinuousOn γ (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  obtain ⟨m, hm_pos, hm_lb⟩ : ∃ m > 0, ∀ t ∈ Icc 0 1, m ≤ ‖γ t‖ := by
    obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_norm.comp_continuousOn hcont)
    exact ⟨‖γ t0‖, norm_pos_iff.mpr (hne t0 ht0), fun t ht => hmin ht⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc m hm_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  have hstep_lt : (1 : ℝ) / N < δ := by
    rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < N), mul_comm, ← div_lt_iff₀ hδ_pos]
  have local_lift : ∀ a b θ₀ : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → b - a < δ →
      γ a = ‖γ a‖ * Complex.exp (θ₀ * Complex.I) →
      ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc a b) ∧ φ a = θ₀ ∧
        ∀ t ∈ Icc a b, γ t = ‖γ t‖ * Complex.exp (φ t * Complex.I) := by
    intro a b θ₀ ha hab hb hba hga
    let q : ℝ → ℂ := fun t => γ t / γ a
    have hq_cont : ContinuousOn q (Icc a b) :=
      (hcont.mono (Icc_subset_Icc ha hb)).div_const (γ a)
    have hq_re_pos : ∀ t ∈ Icc a b, 0 < (q t).re := by
      intro t ht
      have hdist : ‖γ t - γ a‖ < m := by
        have := hδ t ⟨ha.trans ht.1, ht.2.trans hb⟩ a ⟨ha, hab.trans hb⟩ (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2])
        simpa [dist_eq_norm] using this
      have hq1 : ‖q t - 1‖ < 1 := by
        have hga_ne : γ a ≠ 0 := hne a ⟨ha, hab.trans hb⟩
        have : q t - 1 = (γ t - γ a) / γ a := by
          dsimp [q]; field_simp [hga_ne]
        rw [this, norm_div, div_lt_one (norm_pos_iff.mpr hga_ne)]
        exact hdist.trans_le (hm_lb a ⟨ha, hab.trans hb⟩)
      have hre : |(q t).re - 1| < 1 := by
        calc |(q t).re - 1| = |(q t - 1).re| := by simp
          _ ≤ ‖q t - 1‖ := Complex.abs_re_le_norm _
          _ < 1 := hq1
      linarith [(abs_lt.mp hre).1]
    let φ : ℝ → ℝ := fun t => θ₀ + Complex.arg (q t)
    refine ⟨φ, ?_, ?_, ?_⟩
    · refine continuousOn_const.add ?_
      intro t ht
      exact ((Complex.continuousAt_arg (Or.inl (hq_re_pos t ht))).comp_continuousWithinAt (hq_cont t ht))
    · have hqa : q a = 1 := div_self (hne a ⟨ha, hab.trans hb⟩)
      simp [φ, hqa]
    · intro t ht
      have hga_ne : γ a ≠ 0 := hne a ⟨ha, hab.trans hb⟩
      have hm_eq := polar_mul (w := γ a) (z := q t) hga (Complex.norm_mul_exp_arg_mul_I (q t)).symm
      rw [mul_div_cancel₀ _ hga_ne] at hm_eq
      exact hm_eq
  have glue : ∀ k : ℕ, k ≤ N →
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 ((k : ℝ) / N)) ∧
        ∀ t ∈ Icc 0 ((k : ℝ) / N), γ t = ‖γ t‖ * Complex.exp (θ t * Complex.I) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => Complex.arg (γ 0), continuousOn_const, ?_⟩
      intro t ht
      have h0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      rw [h0]
      exact (Complex.norm_mul_exp_arg_mul_I (γ 0)).symm
    | succ k ih =>
      obtain ⟨θ1, hcont1, hlift1⟩ := ih (Nat.le_of_succ_le hk)
      set a : ℝ := (k : ℝ) / N
      set b : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
      have hb1 : b ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < N)).mpr (by exact_mod_cast hk)
      have hba : b - a < δ := by
        have : b - a = 1 / N := by dsimp [a, b]; push_cast; ring
        rw [this]; exact hstep_lt
      obtain ⟨φ, hφcont, hφa, hφlift⟩ :=
        local_lift a b (θ1 a) ha0 hab hb1 hba (hlift1 a ⟨ha0, le_rfl⟩)
      let θ : ℝ → ℝ := fun t => if t ≤ a then θ1 t else φ t
      refine ⟨θ, ?_, ?_⟩
      · have hIcc : Icc 0 b = Icc 0 a ∪ Icc a b := (Icc_union_Icc_eq_Icc ha0 hab).symm
        rw [hIcc]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact hcont1.congr fun t ht => if_pos ht.2
        · refine hφcont.congr fun t ht => ?_
          by_cases hle : t ≤ a
          · have : t = a := le_antisymm hle ht.1
            subst this; simp [θ, hφa]
          · simp [θ, hle]
      · intro t ht
        by_cases hle : t ≤ a
        · simp only [θ, if_pos hle]; exact hlift1 t ⟨ht.1, hle⟩
        · simp only [θ, if_neg hle]; exact hφlift t ⟨(lt_of_not_ge hle).le, ht.2⟩
  obtain ⟨θ, hc, hl⟩ := glue N le_rfl
  rw [div_self (by positivity : (N : ℝ) ≠ 0)] at hc hl
  exact ⟨θ, hc, hl⟩

/-- Any two angle lifts of the same curve differ by an integer multiple of `2π`. -/
lemma angleLift_sub_eq_const {γ : ℝ → ℂ} {θ₁ θ₂ : ℝ → ℝ}
    (h1 : IsAngleLift γ θ₁) (h2 : IsAngleLift γ θ₂) (hne : ∀ t ∈ Icc 0 1, γ t ≠ 0) :
    ∃ k : ℤ, ∀ t ∈ Icc 0 1, θ₁ t - θ₂ t = k * (2 * π) := by
  have hdiff : ∀ t ∈ Icc 0 1, ∃ k : ℤ, θ₁ t - θ₂ t = k * (2 * π) := by
    intro t ht
    have hnorm_ne : (‖γ t‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (hne t ht))
    have heq : Complex.exp (θ₁ t * Complex.I) = Complex.exp (θ₂ t * Complex.I) :=
      mul_left_cancel₀ hnorm_ne ((h1.2 t ht).symm.trans (h2.2 t ht))
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    refine ⟨k, ?_⟩
    have hre_k := congrArg Complex.im hk
    rw [Complex.add_im, im_int_mul_two_pi_I] at hre_k
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at hre_k
    linarith
  obtain ⟨k, hk⟩ := hdiff 0 (left_mem_Icc.mpr zero_le_one)
  refine ⟨k, fun t ht => ?_⟩
  let g : ℝ → ℝ := fun s => (θ₁ s - θ₂ s) / (2 * π)
  have hg_cont : ContinuousOn g (Icc 0 1) := (h1.1.sub h2.1).div_const _
  have hg_int : ∀ s ∈ Icc 0 1, ∃ n : ℤ, g s = n := by
    intro s hs
    obtain ⟨n, hn⟩ := hdiff s hs
    exact ⟨n, by dsimp [g]; rw [hn]; field_simp [Real.pi_ne_zero]⟩
  have h0 : g 0 = k := by dsimp [g]; rw [hk]; field_simp [Real.pi_ne_zero]
  have hconst : g t = k := by
    by_contra hne_k
    obtain ⟨n, hn⟩ := hg_int t ht
    rw [hn] at hne_k
    rcases lt_or_gt_of_ne (Ne.symm hne_k) with hlt | hgt
    · have hmid : ((k : ℝ) + 1/2) ∈ Icc (g 0) (g t) := by
        rw [h0, hn]; constructor <;>
          linarith [show (k : ℝ) + 1 ≤ n by exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast hlt)]
      obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht.1 (hg_cont.mono (Icc_subset_Icc le_rfl ht.2)) hmid
      obtain ⟨m, hm⟩ := hg_int s ⟨hs.1, hs.2.trans ht.2⟩
      rw [hm] at hs_eq
      have : (2 * k + 1 : ℤ) = 2 * m := by
        have : (2 * (k : ℝ) + 1) = 2 * (m : ℝ) := by linarith
        exact_mod_cast this
      omega
    · have hmid : ((n : ℝ) + 1/2) ∈ Icc (g t) (g 0) := by
        rw [h0, hn]; constructor <;>
          linarith [show (n : ℝ) + 1 ≤ k by exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast hgt)]
      obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc' ht.1 (hg_cont.mono (Icc_subset_Icc le_rfl ht.2)) hmid
      obtain ⟨m, hm⟩ := hg_int s ⟨hs.1, hs.2.trans ht.2⟩
      rw [hm] at hs_eq
      have : (2 * n + 1 : ℤ) = 2 * m := by
        have : (2 * (n : ℝ) + 1) = 2 * (m : ℝ) := by linarith
        exact_mod_cast this
      omega
  dsimp [g] at hconst
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  linarith [(div_eq_iff h2pi).mp hconst]

/-- Net angle change `θ(1) - θ(0)` (equals `2π * windingNumber` for closed curves). -/
noncomputable def angleChange (γ : ℝ → ℂ) : ℝ :=
  open Classical in
  if h : ∃ θ, IsAngleLift γ θ then (h.choose 1 - h.choose 0) else 0

lemma angleChange_eq {γ : ℝ → ℂ} {θ : ℝ → ℝ} (hθ : IsAngleLift γ θ)
    (hne : ∀ t ∈ Icc 0 1, γ t ≠ 0) :
    angleChange γ = θ 1 - θ 0 := by
  have hex : ∃ θ', IsAngleLift γ θ' := ⟨θ, hθ⟩
  unfold angleChange
  classical
  rw [dif_pos hex]
  obtain ⟨k, hk⟩ := angleLift_sub_eq_const hex.choose_spec hθ hne
  linarith [hk 0 (left_mem_Icc.mpr zero_le_one), hk 1 (right_mem_Icc.mpr zero_le_one)]

/-- Homotopy invariance of `angleChange` for closed curves in `ℂ \ {0}`. -/
theorem angleChange_eq_of_homotopy {H : ℝ × ℝ → ℂ}
    (hcont : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hne : ∀ p ∈ Icc 0 1 ×ˢ Icc 0 1, H p ≠ 0)
    (hclosed : ∀ s ∈ Icc 0 1, H (s, 0) = H (s, 1)) :
    angleChange (fun t => H (0, t)) = angleChange (fun t => H (1, t)) := by
  have huc : UniformContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
  obtain ⟨m, hm_pos, hm_lb⟩ : ∃ m > 0, ∀ p ∈ Icc 0 1 ×ˢ Icc 0 1, m ≤ ‖H p‖ := by
    obtain ⟨p0, hp0, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩⟩
      (continuous_norm.comp_continuousOn hcont)
    exact ⟨‖H p0‖, norm_pos_iff.mpr (hne p0 hp0), fun p hp => hmin hp⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc m hm_pos
  have hloc : ∀ s₀ ∈ Icc 0 1, ∀ s ∈ Icc 0 1, |s - s₀| < δ →
      angleChange (fun t => H (s, t)) = angleChange (fun t => H (s₀, t)) := by
    intro s₀ hs₀ s hs hdist
    have hs₀_c : ContinuousOn (fun t => H (s₀, t)) (Icc 0 1) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs₀, ht⟩)
    have hs_c : ContinuousOn (fun t => H (s, t)) (Icc 0 1) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs, ht⟩)
    have hs₀_ne : ∀ t ∈ Icc 0 1, H (s₀, t) ≠ 0 := fun t ht => hne (s₀, t) ⟨hs₀, ht⟩
    have hs_ne : ∀ t ∈ Icc 0 1, H (s, t) ≠ 0 := fun t ht => hne (s, t) ⟨hs, ht⟩
    obtain ⟨θ₀, hθ₀⟩ := exists_angleLift hs₀_c hs₀_ne
    let q : ℝ → ℂ := fun t => H (s, t) / H (s₀, t)
    have hq_re_pos : ∀ t ∈ Icc 0 1, 0 < (q t).re := by
      intro t ht
      have hH_dist : ‖H (s, t) - H (s₀, t)‖ < m := by
        have hp_dist : dist (s, t) (s₀, t) < δ := by
          simpa [Prod.dist_eq, Real.dist_eq] using hdist
        simpa [dist_eq_norm] using hδ (s, t) ⟨hs, ht⟩ (s₀, t) ⟨hs₀, ht⟩ hp_dist
      have hq1 : ‖q t - 1‖ < 1 := by
        have hne0 := hs₀_ne t ht
        have : q t - 1 = (H (s, t) - H (s₀, t)) / H (s₀, t) := by
          dsimp [q]; field_simp [hne0]
        rw [this, norm_div, div_lt_one (norm_pos_iff.mpr hne0)]
        exact hH_dist.trans_le (hm_lb (s₀, t) ⟨hs₀, ht⟩)
      have hre : |(q t).re - 1| < 1 := by
        calc |(q t).re - 1| = |(q t - 1).re| := by simp
          _ ≤ ‖q t - 1‖ := Complex.abs_re_le_norm _
          _ < 1 := hq1
      linarith [(abs_lt.mp hre).1]
    let θ : ℝ → ℝ := fun t => θ₀ t + Complex.arg (q t)
    have hθ : IsAngleLift (fun t => H (s, t)) θ := by
      constructor
      · refine hθ₀.1.add ?_
        have hq_c : ContinuousOn q (Icc 0 1) := hs_c.div hs₀_c hs₀_ne
        intro t ht
        exact (Complex.continuousAt_arg (Or.inl (hq_re_pos t ht))).comp_continuousWithinAt (hq_c t ht)
      · intro t ht
        have hne0 := hs₀_ne t ht
        have hm_eq := polar_mul (w := H (s₀, t)) (z := q t) (hθ₀.2 t ht)
          (Complex.norm_mul_exp_arg_mul_I (q t)).symm
        rw [mul_div_cancel₀ _ hne0] at hm_eq
        exact hm_eq
    rw [angleChange_eq hθ hs_ne, angleChange_eq hθ₀ hs₀_ne]
    have hq01 : q 0 = q 1 := by dsimp [q]; rw [hclosed s hs, hclosed s₀ hs₀]
    dsimp [θ]; rw [hq01]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  have hstep_lt : (1 : ℝ) / N < δ := by
    rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < N), mul_comm, ← div_lt_iff₀ hδ_pos]
  have chain : ∀ k : ℕ, k ≤ N →
      angleChange (fun t => H (0, t)) = angleChange (fun t => H ((k : ℝ) / N, t)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk)]
      symm
      apply hloc ((k : ℝ) / N) ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_succ_le hk)⟩
        (((k + 1 : ℕ) : ℝ) / N) ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
      have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; ring
      rw [this, abs_of_pos (by positivity)]
      exact hstep_lt
  simpa [div_self (show (N : ℝ) ≠ 0 by positivity)] using chain N le_rfl

lemma angleChange_const_mul {c : ℂ} (hc : c ≠ 0) {γ : ℝ → ℂ}
    (hcont : ContinuousOn γ (Icc 0 1)) (hne : ∀ t ∈ Icc 0 1, γ t ≠ 0) :
    angleChange (fun t => c * γ t) = angleChange γ := by
  obtain ⟨θ, hθ⟩ := exists_angleLift hcont hne
  let θ' : ℝ → ℝ := fun t => Complex.arg c + θ t
  have hθ' : IsAngleLift (fun t => c * γ t) θ' :=
    ⟨continuousOn_const.add hθ.1, fun t ht =>
      polar_mul (Complex.norm_mul_exp_arg_mul_I c).symm (hθ.2 t ht)⟩
  rw [angleChange_eq hθ' (fun t ht => mul_ne_zero hc (hne t ht)), angleChange_eq hθ hne]
  dsimp [θ']; ring

lemma angleChange_conj {γ : ℝ → ℂ}
    (hcont : ContinuousOn γ (Icc 0 1)) (hne : ∀ t ∈ Icc 0 1, γ t ≠ 0) :
    angleChange (fun t => starRingEnd ℂ (γ t)) = -angleChange γ := by
  obtain ⟨θ, hθ⟩ := exists_angleLift hcont hne
  have hθ' : IsAngleLift (fun t => starRingEnd ℂ (γ t)) (fun t => -θ t) := by
    refine ⟨hθ.1.neg, fun t ht => ?_⟩
    have := congrArg (starRingEnd ℂ) (hθ.2 t ht)
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I] at this
    simpa [RCLike.norm_conj] using this
  rw [angleChange_eq hθ' (fun t ht => by simp [hne t ht]), angleChange_eq hθ hne]
  ring

/-- Parameterize the boundary of `[-1, 1] × [-1, 1]` by `t ∈ [0, 1]` going CCW. -/
noncomputable def sqBoundary (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1/4 then (-1 + 8 * t, -1)
  else if t ≤ 1/2 then (1, -1 + 8 * (t - 1/4))
  else if t ≤ 3/4 then (1 - 8 * (t - 1/2), 1)
  else (-1, 1 - 8 * (t - 3/4))

lemma sqBoundary_mem (t : ℝ) (ht : t ∈ Icc 0 1) : sqBoundary t ∈ Icc (-1) 1 ×ˢ Icc (-1) 1 := by
  unfold sqBoundary
  split_ifs <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [ht.1, ht.2]

lemma sqBoundary_zero : sqBoundary 0 = (-1, -1) := by unfold sqBoundary; norm_num
lemma sqBoundary_one : sqBoundary 1 = (-1, -1) := by unfold sqBoundary; norm_num

lemma continuousOn_sqBoundary : ContinuousOn sqBoundary (Icc 0 1) := by
  have h1 : ContinuousOn sqBoundary (Icc 0 (1/4) ∪ (Icc (1/4) (1/2) ∪ (Icc (1/2) (3/4) ∪ Icc (3/4) 1))) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc (isClosed_Icc.union (isClosed_Icc.union isClosed_Icc))
    · exact (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => (-1 + 8 * t, (-1 : ℝ)))).congr
        fun t ht => by unfold sqBoundary; rw [if_pos ht.2]
    · refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc (isClosed_Icc.union isClosed_Icc)
      · exact (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), -1 + 8 * (t - 1/4)))).congr
          fun t ht => by
            unfold sqBoundary
            by_cases h : t ≤ 1/4
            · have : t = 1/4 := le_antisymm h ht.1; subst this; norm_num
            · rw [if_neg h, if_pos ht.2]
      · refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => (1 - 8 * (t - 1/2), (1 : ℝ)))).congr
            fun t ht => by
              unfold sqBoundary
              by_cases h1 : t ≤ 1/4
              · exfalso; linarith [ht.1]
              · by_cases h2 : t ≤ 1/2
                · have : t = 1/2 := le_antisymm h2 ht.1; subst this; norm_num
                · rw [if_neg h1, if_neg h2, if_pos ht.2]
        · exact (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => ((-1 : ℝ), 1 - 8 * (t - 3/4)))).congr
            fun t ht => by
              unfold sqBoundary
              by_cases h1 : t ≤ 1/4
              · exfalso; linarith [ht.1]
              · by_cases h2 : t ≤ 1/2
                · exfalso; linarith [ht.1]
                · by_cases h3 : t ≤ 3/4
                  · have : t = 3/4 := le_antisymm h3 ht.1; subst this; norm_num
                  · rw [if_neg h1, if_neg h2, if_neg h3]
  refine h1.mono fun t ht => ?_
  by_cases h1 : t ≤ 1/4
  · exact Or.inl ⟨ht.1, h1⟩
  · by_cases h2 : t ≤ 1/2
    · exact Or.inr (Or.inl ⟨(lt_of_not_ge h1).le, h2⟩)
    · by_cases h3 : t ≤ 3/4
      · exact Or.inr (Or.inr (Or.inl ⟨(lt_of_not_ge h2).le, h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨(lt_of_not_ge h3).le, ht.2⟩))

/-- A continuous nonvanishing map on the whole square `[-1, 1]²` has `angleChange = 0` on its boundary. -/
lemma angleChange_sqBoundary_eq_zero {F : ℝ × ℝ → ℂ}
    (hcont : ContinuousOn F (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hne : ∀ p ∈ Icc (-1) 1 ×ˢ Icc (-1) 1, F p ≠ 0) :
    angleChange (fun t => F (sqBoundary t)) = 0 := by
  let H : ℝ × ℝ → ℂ := fun p => F ((1 - p.1) • sqBoundary p.2)
  have hmem : MapsTo (fun p : ℝ × ℝ => (1 - p.1) • sqBoundary p.2)
      (Icc 0 1 ×ˢ Icc 0 1) (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    intro p hp
    have hb := sqBoundary_mem p.2 hp.2
    have hc0 : 0 ≤ 1 - p.1 := sub_nonneg.mpr hp.1.2
    have hc1 : 1 - p.1 ≤ 1 := by linarith [hp.1.1]
    exact ⟨⟨by dsimp [Prod.smul_fst]; nlinarith [hb.1.1], by dsimp [Prod.smul_fst]; nlinarith [hb.1.2]⟩,
           ⟨by dsimp [Prod.smul_snd]; nlinarith [hb.2.1], by dsimp [Prod.smul_snd]; nlinarith [hb.2.2]⟩⟩
  have hH_cont : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := by
    refine hcont.comp ?_ hmem
    exact (continuousOn_const.sub continuousOn_fst).smul
      (continuousOn_sqBoundary.comp continuousOn_snd fun p hp => hp.2)
  have hH_ne : ∀ p ∈ Icc 0 1 ×ˢ Icc 0 1, H p ≠ 0 := fun p hp => hne _ (hmem hp)
  have hH_closed : ∀ s ∈ Icc 0 1, H (s, 0) = H (s, 1) := fun s _ => by
    simp [H, sqBoundary_zero, sqBoundary_one]
  have heq := angleChange_eq_of_homotopy hH_cont hH_ne hH_closed
  have h0 : (fun t => H (0, t)) = fun t => F (sqBoundary t) := by ext t; simp [H]
  have h1 : (fun t => H (1, t)) = fun _ => F (0, 0) := by
    ext t; simp [H]; rfl
  rw [h0, h1] at heq
  rw [heq]
  have hlift : IsAngleLift (fun _ => F (0, 0)) (fun _ => Complex.arg (F (0, 0))) :=
    ⟨continuousOn_const, fun _ _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  rw [angleChange_eq hlift (fun _ _ => hne (0, 0) ⟨by norm_num, by norm_num⟩)]
  ring

/-- The standard map `(s, t) ↦ (s : ℂ) + (t : ℂ) * I` has `angleChange = 2π` on `sqBoundary`. -/
lemma angleChange_sqBoundary_id :
    angleChange (fun t => ((sqBoundary t).1 : ℂ) + ((sqBoundary t).2 : ℂ) * Complex.I) = 2 * π := by
  let ψ : ℝ → ℝ := fun t =>
    if t ≤ 1/4 then -π / 2 + Real.arctan (-1 + 8 * t)
    else if t ≤ 1/2 then Real.arctan (-1 + 8 * (t - 1/4))
    else if t ≤ 3/4 then π / 2 + Real.arctan (8 * (t - 1/2) - 1)
    else π + Real.arctan (8 * (t - 3/4) - 1)
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
    have h : ContinuousOn ψ
        (Icc 0 (1/4) ∪ (Icc (1/4) (1/2) ∪ (Icc (1/2) (3/4) ∪ Icc (3/4) 1))) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc (isClosed_Icc.union (isClosed_Icc.union isClosed_Icc))
      · exact (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => -π / 2 + Real.arctan (-1 + 8 * t))).congr
          fun t ht => by unfold ψ; rw [if_pos ht.2]
      · refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc (isClosed_Icc.union isClosed_Icc)
        · exact (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => Real.arctan (-1 + 8 * (t - 1/4)))).congr
            fun t ht => by
              unfold ψ
              by_cases h1 : t ≤ 1/4
              · have : t = 1/4 := le_antisymm h1 ht.1; subst this
                norm_num [Real.arctan_neg, Real.arctan_one]; ring
              · rw [if_neg h1, if_pos ht.2]
        · refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
          · exact (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => π / 2 + Real.arctan (8 * (t - 1/2) - 1))).congr
              fun t ht => by
                unfold ψ
                by_cases h1 : t ≤ 1/4
                · exfalso; linarith [ht.1]
                · by_cases h2 : t ≤ 1/2
                  · have : t = 1/2 := le_antisymm h2 ht.1; subst this
                    norm_num [Real.arctan_neg, Real.arctan_one]; ring
                  · rw [if_neg h1, if_neg h2, if_pos ht.2]
          · exact (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ => π + Real.arctan (8 * (t - 3/4) - 1))).congr
              fun t ht => by
                unfold ψ
                by_cases h1 : t ≤ 1/4
                · exfalso; linarith [ht.1]
                · by_cases h2 : t ≤ 1/2
                  · exfalso; linarith [ht.1]
                  · by_cases h3 : t ≤ 3/4
                    · have : t = 3/4 := le_antisymm h3 ht.1; subst this
                      norm_num [Real.arctan_neg, Real.arctan_one]; ring
                    · rw [if_neg h1, if_neg h2, if_neg h3]
    refine h.mono fun t ht => ?_
    by_cases h1 : t ≤ 1/4
    · exact Or.inl ⟨ht.1, h1⟩
    · by_cases h2 : t ≤ 1/2
      · exact Or.inr (Or.inl ⟨(lt_of_not_ge h1).le, h2⟩)
      · by_cases h3 : t ≤ 3/4
        · exact Or.inr (Or.inr (Or.inl ⟨(lt_of_not_ge h2).le, h3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨(lt_of_not_ge h3).le, ht.2⟩))
  have hlift : IsAngleLift (fun t => ((sqBoundary t).1 : ℂ) + ((sqBoundary t).2 : ℂ) * Complex.I) ψ := by
    refine ⟨hψ_cont, fun t _ => ?_⟩
    rw [Complex.exp_mul_I]
    have hcos_at : ∀ a : ℝ, Real.cos (Real.arctan a) = 1 / Real.sqrt (a ^ 2 + 1) := fun a => by
      rw [Real.cos_arctan, add_comm]
    have hsin_at : ∀ a : ℝ, Real.sin (Real.arctan a) = a / Real.sqrt (a ^ 2 + 1) := fun a => by
      rw [Real.sin_arctan, add_comm]
    have hsqrt_pos : ∀ a : ℝ, Real.sqrt (a ^ 2 + 1) ≠ 0 := fun a =>
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hnorm_pair : ∀ (x y : ℝ), ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := fun x y => by
      have : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pow_two]
      nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I), Real.sqrt_nonneg (x ^ 2 + y ^ 2),
        Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)]
    by_cases h1 : t ≤ 1 / 4
    · have hs : sqBoundary t = (-1 + 8 * t, -1) := by unfold sqBoundary; rw [if_pos h1]
      have hp : ψ t = -π / 2 + Real.arctan (-1 + 8 * t) := by unfold ψ; rw [if_pos h1]
      set a := -1 + 8 * t
      dsimp only; rw [hs, hp, hnorm_pair a (-1)]
      have hsq : a ^ 2 + (-1 : ℝ) ^ 2 = a ^ 2 + 1 := by ring
      rw [hsq]
      have hcs : Real.cos (-π / 2 + Real.arctan a) = Real.sin (Real.arctan a) := by
        rw [Real.cos_add, show Real.cos (-π / 2) = 0 by simp [neg_div, Real.cos_neg],
            show Real.sin (-π / 2) = -1 by simp [neg_div, Real.sin_neg]]; ring
      have hsn : Real.sin (-π / 2 + Real.arctan a) = -Real.cos (Real.arctan a) := by
        rw [Real.sin_add, show Real.cos (-π / 2) = 0 by simp [neg_div, Real.cos_neg],
            show Real.sin (-π / 2) = -1 by simp [neg_div, Real.sin_neg]]; ring
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcs, hsn, hsin_at, hcos_at]
      push_cast; field_simp [hsqrt_pos a]
    · by_cases h2 : t ≤ 1 / 2
      · have hs : sqBoundary t = (1, -1 + 8 * (t - 1 / 4)) := by unfold sqBoundary; rw [if_neg h1, if_pos h2]
        have hp : ψ t = Real.arctan (-1 + 8 * (t - 1 / 4)) := by unfold ψ; rw [if_neg h1, if_pos h2]
        set a := -1 + 8 * (t - 1 / 4)
        dsimp only; rw [hs, hp, hnorm_pair 1 a]
        have hsq : (1 : ℝ) ^ 2 + a ^ 2 = a ^ 2 + 1 := by ring
        rw [hsq, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_at, hsin_at]
        push_cast; field_simp [hsqrt_pos a]
      · by_cases h3 : t ≤ 3 / 4
        · have hs : sqBoundary t = (1 - 8 * (t - 1 / 2), 1) := by unfold sqBoundary; rw [if_neg h1, if_neg h2, if_pos h3]
          have hp : ψ t = π / 2 + Real.arctan (8 * (t - 1 / 2) - 1) := by unfold ψ; rw [if_neg h1, if_neg h2, if_pos h3]
          set a := 8 * (t - 1 / 2) - 1
          dsimp only; rw [hs, hp, show (1 - 8 * (t - 1 / 2) : ℝ) = -a by dsimp [a]; ring, hnorm_pair (-a) 1]
          have hsq : (-a) ^ 2 + (1 : ℝ) ^ 2 = a ^ 2 + 1 := by ring
          rw [hsq]
          have hcs : Real.cos (π / 2 + Real.arctan a) = -Real.sin (Real.arctan a) := by
            rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
          have hsn : Real.sin (π / 2 + Real.arctan a) = Real.cos (Real.arctan a) := by
            rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcs, hsn, hsin_at, hcos_at]
          push_cast; field_simp [hsqrt_pos a]
        · have hs : sqBoundary t = (-1, 1 - 8 * (t - 3 / 4)) := by unfold sqBoundary; rw [if_neg h1, if_neg h2, if_neg h3]
          have hp : ψ t = π + Real.arctan (8 * (t - 3 / 4) - 1) := by unfold ψ; rw [if_neg h1, if_neg h2, if_neg h3]
          set a := 8 * (t - 3 / 4) - 1
          dsimp only; rw [hs, hp, show (1 - 8 * (t - 3 / 4) : ℝ) = -a by dsimp [a]; ring, hnorm_pair (-1) (-a)]
          have hsq : (-1 : ℝ) ^ 2 + (-a) ^ 2 = a ^ 2 + 1 := by ring
          rw [hsq]
          have hcs : Real.cos (π + Real.arctan a) = -Real.cos (Real.arctan a) := by
            rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring
          have hsn : Real.sin (π + Real.arctan a) = -Real.sin (Real.arctan a) := by
            rw [Real.sin_add, Real.cos_pi, Real.sin_pi]; ring
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcs, hsn, hcos_at, hsin_at]
          push_cast; field_simp [hsqrt_pos a]
  have hne : ∀ t ∈ Icc 0 1, ((sqBoundary t).1 : ℂ) + ((sqBoundary t).2 : ℂ) * Complex.I ≠ 0 := by
    intro t _ h
    have hre : (sqBoundary t).1 = 0 := by simpa using congrArg Complex.re h
    have him : (sqBoundary t).2 = 0 := by simpa using congrArg Complex.im h
    unfold sqBoundary at hre him
    split_ifs at hre him <;> dsimp only at hre him <;> linarith
  rw [angleChange_eq hlift hne]
  norm_num [ψ, Real.arctan_neg, Real.arctan_one]
  ring

private lemma strict_convex_comb_lt_one {u v w : ℂ} {a lam : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) (hw : ‖w‖ ≤ 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ‖((1 - lam : ℝ) : ℂ) * w + (lam : ℂ) * ((a : ℂ) * u + ((1 - a : ℝ) : ℂ) * v)‖ < 1 := by
  set m : ℂ := (a : ℂ) * u + ((1 - a : ℝ) : ℂ) * v
  have hm_lt : ‖m‖ < 1 := by
    have hsq : ‖m‖ ^ 2 < 1 := by
      have h1 : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
      have hid : ‖m‖ ^ 2 = a * ‖u‖ ^ 2 + (1 - a) * ‖v‖ ^ 2 - a * (1 - a) * ‖u - v‖ ^ 2 := by
        simp only [m, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hid, hu, hv]
      have hpos : 0 < a * (1 - a) * ‖u - v‖ ^ 2 := mul_pos (mul_pos ha0 (sub_pos.mpr ha1)) h1
      linarith
    nlinarith [norm_nonneg m]
  calc ‖((1 - lam : ℝ) : ℂ) * w + (lam : ℂ) * m‖
      ≤ ‖((1 - lam : ℝ) : ℂ) * w‖ + ‖(lam : ℂ) * m‖ := norm_add_le _ _
    _ = (1 - lam) * ‖w‖ + lam * ‖m‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hlam1), Real.norm_of_nonneg hlam0.le]
    _ < (1 - lam) * 1 + lam * 1 := by nlinarith
    _ = 1 := by ring

private lemma exp_ne_of_cyclic {a b : ℝ} (hab : a < b) (hba : b < a + 2 * π) :
    Complex.exp (a * Complex.I) ≠ Complex.exp (b * Complex.I) := by
  intro heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have h2 := congrArg Complex.im hk
  rw [Complex.add_im, im_int_mul_two_pi_I] at h2
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at h2
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith)
    have : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith)
    omega
  subst hk0; norm_num at h2; linarith

/-- Key lemma: the chord difference map on `∂([-1,1]²)` for ANY 4 strictly cyclic angles
has `angleChange = -2π ≠ 0`. -/
lemma angleChange_chords_ne_zero {θ0 θ1 θ2 θ3 : ℝ}
    (h01 : θ0 < θ1) (h12 : θ1 < θ2) (h23 : θ2 < θ3) (h30 : θ3 < θ0 + 2 * π) :
    let p0 := Complex.exp (θ0 * Complex.I)
    let p1 := Complex.exp (θ1 * Complex.I)
    let p2 := Complex.exp (θ2 * Complex.I)
    let p3 := Complex.exp (θ3 * Complex.I)
    let α0 := fun s : ℝ => (((1 - s) / 2 : ℝ) : ℂ) * p0 + (((1 + s) / 2 : ℝ) : ℂ) * p2
    let β0 := fun t : ℝ => (((1 - t) / 2 : ℝ) : ℂ) * p1 + (((1 + t) / 2 : ℝ) : ℂ) * p3
    angleChange (fun u => α0 (sqBoundary u).1 - β0 (sqBoundary u).2) = -(2 * π) := by
  intro p0 p1 p2 p3 α0 β0
  let φ0 : ℝ → ℝ := fun _ => θ0
  let φ1 : ℝ → ℝ := fun r => (1 - r) * θ1 + r * (θ0 + π / 2)
  let φ2 : ℝ → ℝ := fun r => (1 - r) * θ2 + r * (θ0 + π)
  let φ3 : ℝ → ℝ := fun r => (1 - r) * θ3 + r * (θ0 + 3 * π / 2)
  let q : (ℝ → ℝ) → ℝ → ℂ := fun φ r => Complex.exp (φ r * Complex.I)
  let H : ℝ × ℝ → ℂ := fun x =>
    let p := sqBoundary x.2
    ((((1 - p.1) / 2 : ℝ) : ℂ) * q φ0 x.1 + (((1 + p.1) / 2 : ℝ) : ℂ) * q φ2 x.1) -
    ((((1 - p.2) / 2 : ℝ) : ℂ) * q φ1 x.1 + (((1 + p.2) / 2 : ℝ) : ℂ) * q φ3 x.1)
  have hH_cont : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := by
    have hq_c : ∀ φ, Continuous φ → ContinuousOn (fun x : ℝ × ℝ => q φ x.1) (Icc 0 1 ×ˢ Icc 0 1) :=
      fun φ hφ => (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp hφ).mul continuous_const))).comp continuous_fst |>.continuousOn
    have hp1 : ContinuousOn (fun x : ℝ × ℝ => (((1 - (sqBoundary x.2).1) / 2 : ℝ) : ℂ)) (Icc 0 1 ×ˢ Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.sub (continuous_fst.comp_continuousOn (continuousOn_sqBoundary.comp continuousOn_snd fun x hx => hx.2))).div_const _)
    have hp2 : ContinuousOn (fun x : ℝ × ℝ => (((1 + (sqBoundary x.2).1) / 2 : ℝ) : ℂ)) (Icc 0 1 ×ˢ Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.add (continuous_fst.comp_continuousOn (continuousOn_sqBoundary.comp continuousOn_snd fun x hx => hx.2))).div_const _)
    have hq1' : ContinuousOn (fun x : ℝ × ℝ => (((1 - (sqBoundary x.2).2) / 2 : ℝ) : ℂ)) (Icc 0 1 ×ˢ Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.sub (continuous_snd.comp_continuousOn (continuousOn_sqBoundary.comp continuousOn_snd fun x hx => hx.2))).div_const _)
    have hq2' : ContinuousOn (fun x : ℝ × ℝ => (((1 + (sqBoundary x.2).2) / 2 : ℝ) : ℂ)) (Icc 0 1 ×ˢ Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.add (continuous_snd.comp_continuousOn (continuousOn_sqBoundary.comp continuousOn_snd fun x hx => hx.2))).div_const _)
    exact ((hp1.mul (hq_c φ0 continuous_const)).add (hp2.mul (hq_c φ2 (by continuity)))).sub
      ((hq1'.mul (hq_c φ1 (by continuity))).add (hq2'.mul (hq_c φ3 (by continuity))))
  have hH_ne : ∀ x ∈ Icc 0 1 ×ˢ Icc 0 1, H x ≠ 0 := by
    rintro ⟨r, u⟩ ⟨hr, hu⟩
    have h01r : φ0 r < φ1 r := by dsimp [φ0, φ1]; nlinarith [hr.1, hr.2, Real.pi_pos]
    have h12r : φ1 r < φ2 r := by dsimp [φ1, φ2]; nlinarith [hr.1, hr.2, Real.pi_pos]
    have h23r : φ2 r < φ3 r := by dsimp [φ2, φ3]; nlinarith [hr.1, hr.2, Real.pi_pos]
    have h30r : φ3 r < φ0 r + 2 * π := by dsimp [φ0, φ3]; nlinarith [hr.1, hr.2, Real.pi_pos]
    have hne01 := exp_ne_of_cyclic h01r (by linarith)
    have hne02 := exp_ne_of_cyclic (h01r.trans h12r) (by linarith)
    have hne03 := exp_ne_of_cyclic ((h01r.trans h12r).trans h23r) h30r
    have hne12 := exp_ne_of_cyclic h12r (by linarith)
    have hne13 := exp_ne_of_cyclic (h12r.trans h23r) (by linarith)
    have hne23 := exp_ne_of_cyclic h23r (by linarith)
    have hseg_lt : ∀ {a b : ℝ}, Complex.exp (a * Complex.I) ≠ Complex.exp (b * Complex.I) →
        ∀ s ∈ Ioo (-1) 1,
        ‖(((1 - s) / 2 : ℝ) : ℂ) * Complex.exp (a * Complex.I) + (((1 + s) / 2 : ℝ) : ℂ) * Complex.exp (b * Complex.I)‖ < 1 := by
      intro a b hab s hs
      have h := strict_convex_comb_lt_one (w := 0) (lam := 1) (a := (1 - s) / 2)
        (Complex.norm_exp_ofReal_mul_I a) (Complex.norm_exp_ofReal_mul_I b) hab (by simp)
        (by linarith [hs.2]) (by linarith [hs.1]) zero_lt_one le_rfl
      convert h using 2; push_cast; ring
    set p := sqBoundary u
    have hp := sqBoundary_mem u hu
    have hbd : p.1 = -1 ∨ p.1 = 1 ∨ p.2 = -1 ∨ p.2 = 1 := by
      dsimp [p]; unfold sqBoundary; split_ifs <;> simp
    refine sub_ne_zero.mpr fun heq => ?_
    rcases hbd with hs | hs | ht | ht
    · rw [hs] at heq
      have hL : (((1 - (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ0 r + (((1 + (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ2 r = q φ0 r := by
        push_cast; ring
      rw [hL] at heq
      rcases eq_or_lt_of_le hp.2.1 with ht0 | ht_gt
      · rw [← ht0] at heq
        have hR : (((1 - (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ1 r + (((1 + (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ3 r = q φ1 r := by
          push_cast; ring
        rw [hR] at heq; exact hne01 heq
      · rcases eq_or_lt_of_le hp.2.2 with ht1 | ht_lt
        · rw [ht1] at heq
          have hR : (((1 - (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ1 r + (((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ3 r = q φ3 r := by
            push_cast; ring
          rw [hR] at heq; exact hne03 heq
        · have := hseg_lt hne13 p.2 ⟨ht_gt, ht_lt⟩
          rw [← heq, Complex.norm_exp_ofReal_mul_I] at this; exact lt_irrefl 1 this
    · rw [hs] at heq
      have hL : (((1 - (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ0 r + (((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ2 r = q φ2 r := by
        push_cast; ring
      rw [hL] at heq
      rcases eq_or_lt_of_le hp.2.1 with ht0 | ht_gt
      · rw [← ht0] at heq
        have hR : (((1 - (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ1 r + (((1 + (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ3 r = q φ1 r := by
          push_cast; ring
        rw [hR] at heq; exact hne12 heq.symm
      · rcases eq_or_lt_of_le hp.2.2 with ht1 | ht_lt
        · rw [ht1] at heq
          have hR : (((1 - (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ1 r + (((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ3 r = q φ3 r := by
            push_cast; ring
          rw [hR] at heq; exact hne23 heq
        · have := hseg_lt hne13 p.2 ⟨ht_gt, ht_lt⟩
          rw [← heq, Complex.norm_exp_ofReal_mul_I] at this; exact lt_irrefl 1 this
    · rw [ht] at heq
      have hR : (((1 - (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ1 r + (((1 + (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ3 r = q φ1 r := by
        push_cast; ring
      rw [hR] at heq
      rcases eq_or_lt_of_le hp.1.1 with hs0 | hs_gt
      · rw [← hs0] at heq
        have hL : (((1 - (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ0 r + (((1 + (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ2 r = q φ0 r := by
          push_cast; ring
        rw [hL] at heq; exact hne01 heq
      · rcases eq_or_lt_of_le hp.1.2 with hs1 | hs_lt
        · rw [hs1] at heq
          have hL : (((1 - (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ0 r + (((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ2 r = q φ2 r := by
            push_cast; ring
          rw [hL] at heq; exact hne12 heq.symm
        · have := hseg_lt hne02 p.1 ⟨hs_gt, hs_lt⟩
          rw [heq, Complex.norm_exp_ofReal_mul_I] at this; exact lt_irrefl 1 this
    · rw [ht] at heq
      have hR : (((1 - (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ1 r + (((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ3 r = q φ3 r := by
        push_cast; ring
      rw [hR] at heq
      rcases eq_or_lt_of_le hp.1.1 with hs0 | hs_gt
      · rw [← hs0] at heq
        have hL : (((1 - (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ0 r + (((1 + (-1 : ℝ)) / 2 : ℝ) : ℂ) * q φ2 r = q φ0 r := by
          push_cast; ring
        rw [hL] at heq; exact hne03 heq
      · rcases eq_or_lt_of_le hp.1.2 with hs1 | hs_lt
        · rw [hs1] at heq
          have hL : (((1 - (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ0 r + (((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) * q φ2 r = q φ2 r := by
            push_cast; ring
          rw [hL] at heq; exact hne23 heq
        · have := hseg_lt hne02 p.1 ⟨hs_gt, hs_lt⟩
          rw [heq, Complex.norm_exp_ofReal_mul_I] at this; exact lt_irrefl 1 this
  have hH_closed : ∀ r ∈ Icc 0 1, H (r, 0) = H (r, 1) := fun r _ => by
    simp [H, sqBoundary_zero, sqBoundary_one]
  have heq := angleChange_eq_of_homotopy hH_cont hH_ne hH_closed
  have h0 : (fun u => H (0, u)) = fun u => α0 (sqBoundary u).1 - β0 (sqBoundary u).2 := by
    ext u; simp [H, α0, β0, q, φ0, φ1, φ2, φ3, p0, p1, p2, p3]
  have h1 : (fun u => H (1, u)) = fun u => (-p0) * starRingEnd ℂ (((sqBoundary u).1 : ℂ) + ((sqBoundary u).2 : ℂ) * Complex.I) := by
    ext u
    have e1 : Complex.exp (((θ0 + π / 2 : ℝ) : ℂ) * Complex.I) = p0 * Complex.I := by
      rw [show ((θ0 + π / 2 : ℝ) : ℂ) * Complex.I = (θ0 : ℂ) * Complex.I + ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul, p0]
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have e2 : Complex.exp (((θ0 + π : ℝ) : ℂ) * Complex.I) = -p0 := by
      rw [show ((θ0 + π : ℝ) : ℂ) * Complex.I = (θ0 : ℂ) * Complex.I + (π : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have e3 : Complex.exp (((θ0 + 3 * π / 2 : ℝ) : ℂ) * Complex.I) = -p0 * Complex.I := by
      rw [show ((θ0 + 3 * π / 2 : ℝ) : ℂ) * Complex.I = ((θ0 + π : ℝ) : ℂ) * Complex.I + ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, e2, Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
    simp only [H, q, φ0, φ1, φ2, φ3, sub_self, zero_mul, one_mul, zero_add]
    rw [e1, e2, e3, map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [h0, h1] at heq
  rw [heq]
  have hid_c : ContinuousOn (fun u => ((sqBoundary u).1 : ℂ) + ((sqBoundary u).2 : ℂ) * Complex.I) (Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuous_fst.comp_continuousOn continuousOn_sqBoundary)).add
      ((Complex.continuous_ofReal.comp_continuousOn (continuous_snd.comp_continuousOn continuousOn_sqBoundary)).mul continuousOn_const)
  have hid_ne : ∀ u ∈ Icc 0 1, ((sqBoundary u).1 : ℂ) + ((sqBoundary u).2 : ℂ) * Complex.I ≠ 0 := by
    intro u _ h
    have hre : (sqBoundary u).1 = 0 := by simpa using congrArg Complex.re h
    have him : (sqBoundary u).2 = 0 := by simpa using congrArg Complex.im h
    unfold sqBoundary at hre him
    split_ifs at hre him <;> dsimp only at hre him <;> linarith
  rw [angleChange_const_mul (c := -p0) (γ := fun u => starRingEnd ℂ (((sqBoundary u).1 : ℂ) + ((sqBoundary u).2 : ℂ) * Complex.I))
      (neg_ne_zero.mpr (Complex.exp_ne_zero _))
      (Complex.continuous_conj.comp_continuousOn hid_c)
      (fun u hu => by exact (map_ne_zero (starRingEnd ℂ)).mpr (hid_ne u hu)),
    angleChange_conj hid_c hid_ne, angleChange_sqBoundary_id]

/-- Four-point crossing theorem on the closed unit disk in `ℂ`. -/
theorem four_point_crossing_complex {p0 p1 p2 p3 : ℂ}
    {θ0 θ1 θ2 θ3 : ℝ}
    (h01 : θ0 < θ1) (h12 : θ1 < θ2) (h23 : θ2 < θ3) (h30 : θ3 < θ0 + 2 * π)
    (hp0 : p0 = Complex.exp (θ0 * Complex.I))
    (hp1 : p1 = Complex.exp (θ1 * Complex.I))
    (hp2 : p2 = Complex.exp (θ2 * Complex.I))
    (hp3 : p3 = Complex.exp (θ3 * Complex.I))
    {α β : ℝ → ℂ}
    (hα_cont : ContinuousOn α (Icc (-1) 1))
    (hβ_cont : ContinuousOn β (Icc (-1) 1))
    (hα_mem : ∀ s ∈ Icc (-1) 1, ‖α s‖ ≤ 1)
    (hβ_mem : ∀ t ∈ Icc (-1) 1, ‖β t‖ ≤ 1)
    (hα0 : α (-1) = p0) (hα1 : α 1 = p2)
    (hβ0 : β (-1) = p1) (hβ1 : β 1 = p3) :
    ∃ s ∈ Icc (-1) 1, ∃ t ∈ Icc (-1) 1, α s = β t := by
  by_contra hdisj
  push Not at hdisj
  let α0 : ℝ → ℂ := fun s => (((1 - s) / 2 : ℝ) : ℂ) * p0 + (((1 + s) / 2 : ℝ) : ℂ) * p2
  let β0 : ℝ → ℂ := fun t => (((1 - t) / 2 : ℝ) : ℂ) * p1 + (((1 + t) / 2 : ℝ) : ℂ) * p3
  let F : ℝ × ℝ → ℂ := fun p => α p.1 - β p.2
  have hF_cont : ContinuousOn F (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
    (hα_cont.comp continuousOn_fst fun p hp => hp.1).sub
      (hβ_cont.comp continuousOn_snd fun p hp => hp.2)
  have hF_ne : ∀ p ∈ Icc (-1) 1 ×ˢ Icc (-1) 1, F p ≠ 0 :=
    fun p hp => sub_ne_zero.mpr (hdisj p.1 hp.1 p.2 hp.2)
  have hzero : angleChange (fun u => F (sqBoundary u)) = 0 :=
    angleChange_sqBoundary_eq_zero hF_cont hF_ne
  let H : ℝ × ℝ → ℂ := fun x =>
    let p := sqBoundary x.2
    (((1 - x.1 : ℝ) : ℂ) * α p.1 + (x.1 : ℂ) * α0 p.1) -
    (((1 - x.1 : ℝ) : ℂ) * β p.2 + (x.1 : ℂ) * β0 p.2)
  have hH_cont : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := by
    have h1l : ContinuousOn (fun x : ℝ × ℝ => ((1 - x.1 : ℝ) : ℂ)) (Icc 0 1 ×ˢ Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub continuousOn_fst)
    have hl : ContinuousOn (fun x : ℝ × ℝ => (x.1 : ℂ)) (Icc 0 1 ×ˢ Icc 0 1) :=
      Complex.continuous_ofReal.comp_continuousOn continuousOn_fst
    have hsq1 : ContinuousOn (fun x : ℝ × ℝ => (sqBoundary x.2).1) (Icc 0 1 ×ˢ Icc 0 1) :=
      continuous_fst.comp_continuousOn (continuousOn_sqBoundary.comp continuousOn_snd fun x hx => hx.2)
    have hsq2 : ContinuousOn (fun x : ℝ × ℝ => (sqBoundary x.2).2) (Icc 0 1 ×ˢ Icc 0 1) :=
      continuous_snd.comp_continuousOn (continuousOn_sqBoundary.comp continuousOn_snd fun x hx => hx.2)
    have hαc : ContinuousOn (fun x : ℝ × ℝ => α (sqBoundary x.2).1) (Icc 0 1 ×ˢ Icc 0 1) :=
      hα_cont.comp hsq1 fun x hx => (sqBoundary_mem x.2 hx.2).1
    have hβc : ContinuousOn (fun x : ℝ × ℝ => β (sqBoundary x.2).2) (Icc 0 1 ×ˢ Icc 0 1) :=
      hβ_cont.comp hsq2 fun x hx => (sqBoundary_mem x.2 hx.2).2
    have hα0c : ContinuousOn (fun x : ℝ × ℝ => α0 (sqBoundary x.2).1) (Icc 0 1 ×ˢ Icc 0 1) :=
      ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.sub hsq1).div_const _)).mul continuousOn_const).add
        ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.add hsq1).div_const _)).mul continuousOn_const)
    have hβ0c : ContinuousOn (fun x : ℝ × ℝ => β0 (sqBoundary x.2).2) (Icc 0 1 ×ˢ Icc 0 1) :=
      ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.sub hsq2).div_const _)).mul continuousOn_const).add
        ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.add hsq2).div_const _)).mul continuousOn_const)
    exact ((h1l.mul hαc).add (hl.mul hα0c)).sub ((h1l.mul hβc).add (hl.mul hβ0c))
  have hH_ne : ∀ x ∈ Icc 0 1 ×ˢ Icc 0 1, H x ≠ 0 := by
    rintro ⟨lam, u⟩ ⟨hlam, hu⟩
    set p := sqBoundary u
    have hp := sqBoundary_mem u hu
    rcases eq_or_lt_of_le hlam.1 with hlam0 | hlam_pos
    · dsimp only at hlam0
      have : H (lam, u) = F p := by simp [H, F, ← hlam0, p]
      rw [this]; exact hF_ne p hp
    · have hne01 : p0 ≠ p1 := hp0 ▸ hp1 ▸ exp_ne_of_cyclic h01 (by linarith)
      have hne02 : p0 ≠ p2 := hp0 ▸ hp2 ▸ exp_ne_of_cyclic (h01.trans h12) (by linarith)
      have hne03 : p0 ≠ p3 := hp0 ▸ hp3 ▸ exp_ne_of_cyclic ((h01.trans h12).trans h23) h30
      have hne12 : p1 ≠ p2 := hp1 ▸ hp2 ▸ exp_ne_of_cyclic h12 (by linarith)
      have hne13 : p1 ≠ p3 := hp1 ▸ hp3 ▸ exp_ne_of_cyclic (h12.trans h23) (by linarith)
      have hne23 : p2 ≠ p3 := hp2 ▸ hp3 ▸ exp_ne_of_cyclic h23 (by linarith)
      have hn0 : ‖p0‖ = 1 := hp0 ▸ Complex.norm_exp_ofReal_mul_I _
      have hn1 : ‖p1‖ = 1 := hp1 ▸ Complex.norm_exp_ofReal_mul_I _
      have hn2 : ‖p2‖ = 1 := hp2 ▸ Complex.norm_exp_ofReal_mul_I _
      have hn3 : ‖p3‖ = 1 := hp3 ▸ Complex.norm_exp_ofReal_mul_I _
      have hα_lt : ∀ s ∈ Ioo (-1) 1, ‖((1 - lam : ℝ) : ℂ) * α s + (lam : ℂ) * α0 s‖ < 1 := fun s hs => by
        have h := strict_convex_comb_lt_one (a := (1 - s) / 2) hn0 hn2 hne02 (hα_mem s ⟨hs.1.le, hs.2.le⟩)
          (by linarith [hs.2]) (by linarith [hs.1]) hlam_pos hlam.2
        convert h using 2; dsimp [α0]; push_cast; ring
      have hβ_lt : ∀ t ∈ Ioo (-1) 1, ‖((1 - lam : ℝ) : ℂ) * β t + (lam : ℂ) * β0 t‖ < 1 := fun t ht => by
        have h := strict_convex_comb_lt_one (a := (1 - t) / 2) hn1 hn3 hne13 (hβ_mem t ⟨ht.1.le, ht.2.le⟩)
          (by linarith [ht.2]) (by linarith [ht.1]) hlam_pos hlam.2
        convert h using 2; dsimp [β0]; push_cast; ring
      have hα_m1 : ((1 - lam : ℝ) : ℂ) * α (-1) + (lam : ℂ) * α0 (-1) = p0 := by
        rw [hα0]; dsimp [α0]; push_cast; ring
      have hα_p1 : ((1 - lam : ℝ) : ℂ) * α 1 + (lam : ℂ) * α0 1 = p2 := by
        rw [hα1]; dsimp [α0]; push_cast; ring
      have hβ_m1 : ((1 - lam : ℝ) : ℂ) * β (-1) + (lam : ℂ) * β0 (-1) = p1 := by
        rw [hβ0]; dsimp [β0]; push_cast; ring
      have hβ_p1 : ((1 - lam : ℝ) : ℂ) * β 1 + (lam : ℂ) * β0 1 = p3 := by
        rw [hβ1]; dsimp [β0]; push_cast; ring
      have hbd : p.1 = -1 ∨ p.1 = 1 ∨ p.2 = -1 ∨ p.2 = 1 := by
        dsimp [p]; unfold sqBoundary; split_ifs <;> simp
      refine sub_ne_zero.mpr fun heq => ?_
      change ((1 - lam : ℝ) : ℂ) * α p.1 + (lam : ℂ) * α0 p.1 = ((1 - lam : ℝ) : ℂ) * β p.2 + (lam : ℂ) * β0 p.2 at heq
      rcases hbd with hs | hs | ht | ht
      · rw [hs, hα_m1] at heq
        rcases eq_or_lt_of_le hp.2.1 with ht0 | ht_gt
        · rw [← ht0, hβ_m1] at heq; exact hne01 heq
        · rcases eq_or_lt_of_le hp.2.2 with ht1 | ht_lt
          · rw [ht1, hβ_p1] at heq; exact hne03 heq
          · have := hβ_lt p.2 ⟨ht_gt, ht_lt⟩; rw [← heq, hn0] at this; exact lt_irrefl 1 this
      · rw [hs, hα_p1] at heq
        rcases eq_or_lt_of_le hp.2.1 with ht0 | ht_gt
        · rw [← ht0, hβ_m1] at heq; exact hne12 heq.symm
        · rcases eq_or_lt_of_le hp.2.2 with ht1 | ht_lt
          · rw [ht1, hβ_p1] at heq; exact hne23 heq
          · have := hβ_lt p.2 ⟨ht_gt, ht_lt⟩; rw [← heq, hn2] at this; exact lt_irrefl 1 this
      · rw [ht, hβ_m1] at heq
        rcases eq_or_lt_of_le hp.1.1 with hs0 | hs_gt
        · rw [← hs0, hα_m1] at heq; exact hne01 heq
        · rcases eq_or_lt_of_le hp.1.2 with hs1 | hs_lt
          · rw [hs1, hα_p1] at heq; exact hne12 heq.symm
          · have := hα_lt p.1 ⟨hs_gt, hs_lt⟩; rw [heq, hn1] at this; exact lt_irrefl 1 this
      · rw [ht, hβ_p1] at heq
        rcases eq_or_lt_of_le hp.1.1 with hs0 | hs_gt
        · rw [← hs0, hα_m1] at heq; exact hne03 heq
        · rcases eq_or_lt_of_le hp.1.2 with hs1 | hs_lt
          · rw [hs1, hα_p1] at heq; exact hne23 heq
          · have := hα_lt p.1 ⟨hs_gt, hs_lt⟩; rw [heq, hn3] at this; exact lt_irrefl 1 this
  have hH_closed : ∀ lam ∈ Icc 0 1, H (lam, 0) = H (lam, 1) := fun lam _ => by
    simp [H, sqBoundary_zero, sqBoundary_one]
  have heq := angleChange_eq_of_homotopy hH_cont hH_ne hH_closed
  have h0 : (fun u => H (0, u)) = fun u => F (sqBoundary u) := by ext u; simp [H, F]
  have h1 : (fun u => H (1, u)) = fun u => α0 (sqBoundary u).1 - β0 (sqBoundary u).2 := by ext u; simp [H]
  rw [h0, h1, hzero] at heq
  have hval := angleChange_chords_ne_zero h01 h12 h23 h30
  dsimp [α0, β0] at heq
  rw [hp0, hp1, hp2, hp3] at heq
  linarith [heq, hval, Real.pi_pos]

/-- Normalize an angle `x : ℝ` into `[0, 2π)`. -/
noncomputable def modTwoPi (x : ℝ) : ℝ :=
  x - 2 * π * ⌊x / (2 * π)⌋

lemma modTwoPi_mem (x : ℝ) : modTwoPi x ∈ Ico 0 (2 * π) := by
  unfold modTwoPi
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  exact ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * π)))],
         by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * π)))]⟩

lemma exp_modTwoPi_mul_I (x : ℝ) :
    Complex.exp ((modTwoPi x : ℂ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I) := by
  unfold modTwoPi
  rw [show ((x - 2 * π * ↑⌊x / (2 * π)⌋ : ℝ) : ℂ) * Complex.I =
      (x : ℂ) * Complex.I + ((-⌊x / (2 * π)⌋ : ℤ) : ℂ) * (2 * ↑π * Complex.I) by push_cast; ring]
  exact exp_add_int_two_pi_I _ _

/-- Elementary inequality: for any `r` unit vectors in strictly increasing cyclic order on `S¹`,
`|(1/2) ∑_{j : Fin r} sin(θ_{j+1 mod r} - θ_j)| ≤ π`. -/
lemma polygon_area_le_pi_of_strict_mono {r : ℕ} (θ : Fin r → ℝ)
    (hmono : ∀ i j : Fin r, i < j → θ i < θ j)
    (hbd : ∀ i : Fin r, 0 ≤ θ i ∧ θ i < 2 * π) :
    |(1 / 2 : ℝ) * ∑ i : Fin r,
      Real.sin (θ ⟨(i.val + 1) % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))⟩ - θ i)| ≤ π := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Real.pi_pos.le]
  let Δ : Fin r → ℝ := fun i =>
    if h : i.val + 1 < r then θ ⟨i.val + 1, h⟩ - θ i
    else (θ ⟨0, hr⟩ + 2 * π) - θ i
  have hΔ_nn : ∀ i : Fin r, 0 ≤ Δ i := by
    intro i; dsimp [Δ]
    split_ifs with h
    · exact sub_nonneg.mpr (hmono i ⟨i.val + 1, h⟩ (by simp [Fin.lt_def])).le
    · linarith [(hbd ⟨0, hr⟩).1, (hbd i).2]
  have hsin_eq : ∀ i : Fin r,
      Real.sin (θ ⟨(i.val + 1) % r, Nat.mod_lt _ hr⟩ - θ i) = Real.sin (Δ i) := by
    intro i; dsimp [Δ]
    split_ifs with h
    · have hidx : (⟨(i.val + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨i.val + 1, h⟩ :=
        Fin.ext (Nat.mod_eq_of_lt h)
      rw [hidx]
    · have heq : (i.val + 1) % r = 0 := by
        have : i.val + 1 = r := by omega
        rw [this, Nat.mod_self]
      have hidx : (⟨(i.val + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨0, hr⟩ := Fin.ext heq
      rw [hidx, show θ ⟨0, hr⟩ + 2 * π - θ i = (θ ⟨0, hr⟩ - θ i) + 2 * π by ring, Real.sin_add_two_pi]
  have hsum_Δ : ∑ i : Fin r, Δ i = 2 * π := by
    have htele : ∀ k : ℕ, (hk : k ≤ r) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < k), Δ i =
        if h : k < r then θ ⟨k, h⟩ - θ ⟨0, hr⟩ else 2 * π := by
      intro k hk
      induction k with
      | zero => simp [hr]
      | succ k ih =>
        have hklt : k < r := Nat.lt_of_succ_le hk
        have hfilt : Finset.univ.filter (fun i : Fin r => i.val < k + 1) =
            insert ⟨k, hklt⟩ (Finset.univ.filter (fun i : Fin r => i.val < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp), ih hklt.le, dif_pos hklt]
        dsimp [Δ]
        by_cases h1 : k + 1 < r
        · rw [dif_pos h1, dif_pos h1]; ring
        · rw [dif_neg h1, dif_neg h1]; ring
    have := htele r le_rfl
    have hall : Finset.univ.filter (fun i : Fin r => i.val < r) = Finset.univ := by
      ext i; simp
    rw [hall, dif_neg (lt_irrefl r)] at this
    exact this
  simp_rw [hsin_eq]
  have hsum_le : ∑ i : Fin r, Real.sin (Δ i) ≤ 2 * π :=
    (Finset.sum_le_sum fun i _ => Real.sin_le (hΔ_nn i)).trans_eq hsum_Δ
  have hsum_ge : -(2 * π) ≤ ∑ i : Fin r, Real.sin (Δ i) := by
    by_cases hbig : ∃ j : Fin r, π ≤ Δ j
    · obtain ⟨j, hj⟩ := hbig
      have hother_nn : ∀ i : Fin r, i ≠ j → 0 ≤ Real.sin (Δ i) := fun i hij => by
        have hle_pi : Δ i ≤ π := by
          have := Finset.add_le_sum (s := Finset.univ) (f := Δ) (fun k _ => hΔ_nn k)
            (Finset.mem_univ i) (Finset.mem_univ j) hij
          linarith [hsum_Δ]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (hΔ_nn i) hle_pi
      have hj_le : -Δ j ≤ Real.sin (Δ j) := by
        have h1 : Δ j ≤ 2 * π := by
          have := Finset.single_le_sum (f := Δ) (fun k _ => hΔ_nn k) (Finset.mem_univ j)
          linarith [hsum_Δ]
        have h2 : -Real.sin (Δ j) = Real.sin (2 * π - Δ j) := by
          rw [show 2 * π - Δ j = -(Δ j) + 2 * π by ring, Real.sin_add_two_pi, Real.sin_neg]
        linarith [Real.sin_le (show 0 ≤ 2 * π - Δ j by linarith)]
      calc -(2 * π) ≤ -Δ j := by
            have := Finset.single_le_sum (f := Δ) (fun k _ => hΔ_nn k) (Finset.mem_univ j)
            linarith [hsum_Δ]
        _ ≤ Real.sin (Δ j) := hj_le
        _ ≤ ∑ i : Fin r, Real.sin (Δ i) := by
            have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j})
              (fun i _ hi => hother_nn i (by simpa using hi))
            simpa using this
    · push Not at hbig
      have : 0 ≤ ∑ i : Fin r, Real.sin (Δ i) :=
        Finset.sum_nonneg fun i _ => Real.sin_nonneg_of_nonneg_of_le_pi (hΔ_nn i) (hbig i).le
      linarith [Real.pi_pos]
  rw [abs_le]
  constructor <;> linarith

lemma det_exp_sub (a b : ℝ) :
    (Complex.exp (a * Complex.I)).re * (Complex.exp (b * Complex.I)).im -
    (Complex.exp (a * Complex.I)).im * (Complex.exp (b * Complex.I)).re = Real.sin (b - a) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  rw [Real.sin_sub]; ring

/-- 2D determinant of two complex numbers. -/
def cdet (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

lemma cdet_self (x : ℂ) : cdet x x = 0 := by dsimp [cdet]; ring

/-- Cyclic sum of `cdet(v i, v (i+1 mod m))`. -/
def cycDetSum {m : ℕ} (hm : 0 < m) (v : Fin m → ℂ) : ℝ :=
  ∑ i : Fin m, cdet (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)

/-- Main algebraic theorem for Module 2:
For any `v : Fin m → ℂ` with `‖v i‖ = 1` satisfying non-interlacing of equal values and
cyclic interlacing of distinct quadruples, `|(1/2) * cycDetSum hm v| ≤ π`. -/
theorem polygon_area_le_pi_of_non_interlacing {m : ℕ} (hm : 0 < m)
    (v : Fin m → ℂ) (hunit : ∀ i, ‖v i‖ = 1)
    (hnon_int : ∀ a b c d : Fin m, a < b → b < c → c < d →
      ¬(v a = v c ∧ v b ≠ v a ∧ v d ≠ v a) ∧ ¬(v b = v d ∧ v a ≠ v b ∧ v c ≠ v b))
    (hinter : ∀ a b c d : Fin m, a < b → b < c → c < d →
      v a ≠ v b → v a ≠ v c → v a ≠ v d → v b ≠ v c → v b ≠ v d → v c ≠ v d →
      ∀ θa θb θc θd : ℝ,
        θa ∈ Ico 0 (2 * π) → θb ∈ Ico 0 (2 * π) → θc ∈ Ico 0 (2 * π) → θd ∈ Ico 0 (2 * π) →
        v a = Complex.exp (θa * Complex.I) → v b = Complex.exp (θb * Complex.I) →
        v c = Complex.exp (θc * Complex.I) → v d = Complex.exp (θd * Complex.I) →
        ((θa < θb ∧ θb < θc ∧ θc < θd) ∨ (θb < θc ∧ θc < θd ∧ θd < θa) ∨
         (θc < θd ∧ θd < θa ∧ θa < θb) ∨ (θd < θa ∧ θa < θb ∧ θb < θc) ∨
         (θa < θd ∧ θd < θc ∧ θc < θb) ∨ (θd < θc ∧ θc < θb ∧ θb < θa) ∨
         (θc < θb ∧ θb < θa ∧ θa < θd) ∨ (θb < θa ∧ θa < θd ∧ θd < θc))) :
    |(1 / 2 : ℝ) * cycDetSum hm v| ≤ π := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hsmall : m ≤ 2
    · match m, hm, hsmall with
      | 0, hm0, _ => omega
      | 1, _, _ => simp [cycDetSum, cdet_self]; exact Real.pi_pos.le
      | 2, hm2, _ =>
        have : cycDetSum hm2 v = cdet (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) +
            cdet (v ⟨1, by omega⟩) (v ⟨0, by omega⟩) := by
          simp [cycDetSum, Fin.sum_univ_two]
        have hzero : cdet (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) +
            cdet (v ⟨1, by omega⟩) (v ⟨0, by omega⟩) = 0 := by dsimp [cdet]; ring
        rw [this, hzero]; simp [Real.pi_pos.le]
    · have hm3 : 3 ≤ m := by omega
      by_cases hdup : ∃ i : Fin m, v i = v ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
      · obtain ⟨k, hk⟩ := hdup
        have hmp : 0 < m - 1 := by omega
        let emb : Fin (m - 1) → Fin m := fun j =>
          if h : j.val < k.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
        have hemb_mono : ∀ i j : Fin (m - 1), i < j → emb i < emb j := by
          intro i j hij; dsimp [emb]; split_ifs <;> simp only [Fin.lt_def] <;> omega
        let v' : Fin (m - 1) → ℂ := fun j => v (emb j)
        have hsum_eq : cycDetSum hmp v' = cycDetSum hm v := by
          have hskip : ∀ j : Fin (m - 1),
              cdet (v' j) (v' ⟨(j.val + 1) % (m - 1), Nat.mod_lt _ hmp⟩) =
              cdet (v (emb j)) (v ⟨((emb j).val + 1) % m, Nat.mod_lt _ hm⟩) := by
            intro j
            change cdet (v (emb j)) (v (emb ⟨(j.val + 1) % (m - 1), Nat.mod_lt _ hmp⟩)) =
              cdet (v (emb j)) (v ⟨((emb j).val + 1) % m, Nat.mod_lt _ hm⟩)
            by_cases h1 : j.val + 1 = k.val
            · have hL : emb ⟨(j.val + 1) % (m - 1), Nat.mod_lt _ hmp⟩ = ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩ := by
                by_cases hkm : k.val + 1 = m
                · have hmod1 : (j.val + 1) % (m - 1) = 0 := by rw [h1, show k.val = m - 1 by omega, Nat.mod_self]
                  have hmod2 : (k.val + 1) % m = 0 := by rw [hkm, Nat.mod_self]
                  simp only [emb, hmod1, show 0 < k.val by omega, ↓reduceDIte]
                  exact Fin.ext (by dsimp only; exact hmod2.symm)
                · have hm1 : (j.val + 1) % (m - 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
                  simp only [emb, hm1, show ¬(j.val + 1 < k.val) by omega, ↓reduceDIte]
                  exact Fin.ext (by dsimp only; rw [h1, Nat.mod_eq_of_lt (by omega : k.val + 1 < m)])
              have hR : (⟨((emb j).val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = k := by
                simp only [emb, show j.val < k.val by omega, ↓reduceDIte]
                exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < m), h1])
              rw [hL, hR, ← hk]
            · by_cases h2 : j.val < k.val
              · have heq : emb ⟨(j.val + 1) % (m - 1), Nat.mod_lt _ hmp⟩ =
                    ⟨((emb j).val + 1) % m, Nat.mod_lt _ hm⟩ := by
                  have hm1 : (j.val + 1) % (m - 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
                  simp only [emb, h2, hm1, show j.val + 1 < k.val by omega, ↓reduceDIte]
                  exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < m)])
                rw [heq]
              · by_cases hlast : j.val + 1 = m - 1
                · have hmod1 : (j.val + 1) % (m - 1) = 0 := by rw [hlast, Nat.mod_self]
                  have hmod2 : ((emb j).val + 1) % m = 0 := by
                    simp only [emb, h2, ↓reduceDIte]
                    rw [show j.val + 1 + 1 = m by omega, Nat.mod_self]
                  by_cases hk0 : k.val = 0
                  · have hL : emb ⟨(j.val + 1) % (m - 1), Nat.mod_lt _ hmp⟩ = ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩ := by
                      simp only [emb, hmod1, show ¬(0 < k.val) by omega, ↓reduceDIte]
                      exact Fin.ext (by dsimp only; rw [hk0, Nat.mod_eq_of_lt (by omega : 0 + 1 < m)])
                    have hR : (⟨((emb j).val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = k :=
                      Fin.ext (by dsimp only; rw [hmod2, hk0])
                    rw [hL, hR, ← hk]
                  · have heq : emb ⟨(j.val + 1) % (m - 1), Nat.mod_lt _ hmp⟩ =
                        ⟨((emb j).val + 1) % m, Nat.mod_lt _ hm⟩ := by
                      simp only [emb, hmod1, show 0 < k.val by omega, ↓reduceDIte]
                      exact Fin.ext (by dsimp only; exact hmod2.symm)
                    rw [heq]
                · have heq : emb ⟨(j.val + 1) % (m - 1), Nat.mod_lt _ hmp⟩ =
                      ⟨((emb j).val + 1) % m, Nat.mod_lt _ hm⟩ := by
                    have hm1 : (j.val + 1) % (m - 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
                    simp only [emb, h2, hm1, show ¬(j.val + 1 < k.val) by omega, ↓reduceDIte]
                    exact Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < m)])
                  rw [heq]
          dsimp [cycDetSum]
          have hrem : ∑ i : Fin m, cdet (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) =
              ∑ i ∈ Finset.univ.erase k, cdet (v i) (v ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← hk, cdet_self, zero_add]
          rw [hrem]
          refine Finset.sum_bij (fun j _ => emb j) ?_ ?_ ?_ ?_
          · intro j _
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            dsimp [emb]; split_ifs <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp only at this <;> omega
          · intro j1 _ j2 _ heq
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · exact (hemb_mono j1 j2 h).ne heq
            · exact (hemb_mono j2 j1 h).ne heq.symm
          · intro i hi
            have hik : i ≠ k := (Finset.mem_erase.mp hi).1
            by_cases hlt : i.val < k.val
            · exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, by simp only [emb, hlt, ↓reduceDIte]⟩
            · exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _,
                by simp only [emb, show ¬(i.val - 1 < k.val) by have : i.val ≠ k.val := fun e => hik (Fin.ext e); omega, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)⟩
          · intro j _; exact hskip j
        rw [← hsum_eq]
        refine ih (m - 1) (by omega) hmp v' (fun j => hunit (emb j)) ?_ ?_
        · intro a b c d hab hbc hcd
          exact hnon_int _ _ _ _ (hemb_mono a b hab) (hemb_mono b c hbc) (hemb_mono c d hcd)
        · intro a b c d hab hbc hcd
          exact hinter _ _ _ _ (hemb_mono a b hab) (hemb_mono b c hbc) (hemb_mono c d hcd)
      · -- No consecutive duplicates (including wrap-around)!
        push Not at hdup
        have hinj_v : Function.Injective v := by
          have haux : ∀ i j : Fin m, i < j → v i = v j → False := by
            intro i j hlt heq
            have hstep : i.val + 1 < j.val := by
              by_contra hge
              have : j.val = i.val + 1 := by
                have : i.val < j.val := hlt; omega
              have hmod : (i.val + 1) % m = j.val := by rw [← this, Nat.mod_eq_of_lt j.isLt]
              exact hdup i (heq.trans (congrArg v (Fin.ext hmod.symm)))
            have hb_ne : v ⟨i.val + 1, by omega⟩ ≠ v i := by
              have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              have := hdup i
              rw [show (⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨i.val + 1, by omega⟩ from Fin.ext hmod] at this
              exact this.symm
            by_cases hj : j.val + 1 < m
            · have hd_ne : v ⟨j.val + 1, hj⟩ ≠ v i := by
                have hmod : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt hj
                have := hdup j
                rw [show (⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨j.val + 1, hj⟩ from Fin.ext hmod] at this
                exact fun e => this (heq.symm.trans e.symm)
              exact (hnon_int i ⟨i.val + 1, by omega⟩ j ⟨j.val + 1, hj⟩
                (by simp [Fin.lt_def]) (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def])).1
                ⟨heq, hb_ne, hd_ne⟩
            · have hjm : j.val = m - 1 := by omega
              have hi0 : 0 < i.val := by
                by_contra h0
                have : i.val = 0 := by omega
                have hmod : (j.val + 1) % m = 0 := by
                  have : j.val + 1 = m := by omega
                  rw [this, Nat.mod_self]
                exact hdup j (heq.symm.trans (congrArg v (Fin.ext (by dsimp only; omega))))
              have ha_ne : v ⟨0, hm⟩ ≠ v i := by
                have hmod : (j.val + 1) % m = 0 := by
                  have : j.val + 1 = m := by omega
                  rw [this, Nat.mod_self]
                have := hdup j
                rw [show (⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ from Fin.ext hmod] at this
                exact fun e => this (heq.symm.trans e.symm)
              exact (hnon_int ⟨0, hm⟩ i ⟨i.val + 1, by omega⟩ j
                (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]) (by simp [Fin.lt_def]; omega)).2
                ⟨heq, ha_ne, hb_ne⟩
          intro i j heq
          rcases lt_trichotomy i j with h | h | h
          · exact False.elim (haux i j h heq)
          · exact h
          · exact False.elim (haux j i h heq.symm)
        let w : Fin m → ℂ := fun i => starRingEnd ℂ (v ⟨0, hm⟩) * v i
        have hdet_eq : ∀ x y : ℂ, cdet (starRingEnd ℂ (v ⟨0, hm⟩) * x) (starRingEnd ℂ (v ⟨0, hm⟩) * y) = cdet x y := by
          intro x y
          have hns : (v ⟨0, hm⟩).re ^ 2 + (v ⟨0, hm⟩).im ^ 2 = 1 := by
            have hsq : ‖v ⟨0, hm⟩‖ ^ 2 = 1 := by rw [hunit ⟨0, hm⟩]; norm_num
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
            linarith [sq (v ⟨0, hm⟩).re, sq (v ⟨0, hm⟩).im]
          simp only [cdet, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
          linear_combination (x.re * y.im - x.im * y.re) * hns
        have hsum_w : cycDetSum hm v = cycDetSum hm w := by
          dsimp [cycDetSum, w]; congr 1 with i; exact (hdet_eq _ _).symm
        rw [hsum_w]
        let θ : Fin m → ℝ := fun i => modTwoPi (Complex.arg (w i))
        have hw_unit : ∀ i, ‖w i‖ = 1 := fun i => by
          dsimp [w]; rw [norm_mul, RCLike.norm_conj, hunit, hunit, mul_one]
        have hw_exp : ∀ i, w i = Complex.exp (θ i * Complex.I) := fun i => by
          dsimp [θ]; rw [exp_modTwoPi_mul_I]
          simpa [hw_unit i] using (Complex.norm_mul_exp_arg_mul_I (w i)).symm
        have hθ0 : θ ⟨0, hm⟩ = 0 := by
          have hw0 : w ⟨0, hm⟩ = 1 := by
            dsimp [w]
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit ⟨0, hm⟩]; norm_num
          simp [θ, hw0, modTwoPi]
        have hθ_bd : ∀ i, 0 ≤ θ i ∧ θ i < 2 * π := fun i => modTwoPi_mem (Complex.arg (w i))
        have hθ_inj : Function.Injective θ := by
          intro i j hij
          have hweq : w i = w j := by rw [hw_exp i, hw_exp j, hij]
          have hne : starRingEnd ℂ (v ⟨0, hm⟩) ≠ 0 := by
            intro hz; have := hunit ⟨0, hm⟩; rw [← RCLike.norm_conj, hz] at this; norm_num at this
          exact hinj_v (mul_left_cancel₀ hne hweq)
        have hθ_pos : ∀ i : Fin m, 0 < i.val → 0 < θ i := fun i hi =>
          lt_of_le_of_ne (hθ_bd i).1 fun h => by
            have : i = ⟨0, hm⟩ := hθ_inj (h.symm.trans hθ0.symm)
            have := congrArg Fin.val this; dsimp only at this; omega
        have hθ_inter : ∀ b c d : Fin m, 0 < b.val → b < c → c < d →
            (θ b < θ c ∧ θ c < θ d) ∨ (θ d < θ c ∧ θ c < θ b) := by
          intro b c d hb hbc hcd
          have h0b : (⟨0, hm⟩ : Fin m) < b := by simp [Fin.lt_def, hb]
          let α := Complex.arg (v ⟨0, hm⟩)
          let ψ : Fin m → ℝ := fun i => modTwoPi (α + θ i)
          have hv_exp : ∀ i, v i = Complex.exp (ψ i * Complex.I) := fun i => by
            dsimp [ψ]; rw [exp_modTwoPi_mul_I]
            have h1 : Complex.exp ((α + θ i : ℝ) * Complex.I) =
                Complex.exp (α * Complex.I) * Complex.exp (θ i * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [h1, ← hw_exp i]
            have hv0 : v ⟨0, hm⟩ = Complex.exp (α * Complex.I) := by
              simpa [hunit ⟨0, hm⟩] using (Complex.norm_mul_exp_arg_mul_I (v ⟨0, hm⟩)).symm
            rw [← hv0]; dsimp [w]
            rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit ⟨0, hm⟩]; norm_num
          have hint := hinter ⟨0, hm⟩ b c d h0b hbc hcd
            (hinj_v.ne h0b.ne) (hinj_v.ne (h0b.trans hbc).ne) (hinj_v.ne ((h0b.trans hbc).trans hcd).ne)
            (hinj_v.ne hbc.ne) (hinj_v.ne (hbc.trans hcd).ne) (hinj_v.ne hcd.ne)
            (ψ ⟨0, hm⟩) (ψ b) (ψ c) (ψ d)
            (modTwoPi_mem _) (modTwoPi_mem _) (modTwoPi_mem _) (modTwoPi_mem _)
            (hv_exp _) (hv_exp _) (hv_exp _) (hv_exp _)
          have hcyc_shift : ∀ {x y z : ℝ}, x ∈ Ico 0 (2 * π) → y ∈ Ico 0 (2 * π) → z ∈ Ico 0 (2 * π) →
              x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → y ≠ z → x ≠ z →
              ((modTwoPi (α + 0) < modTwoPi (α + x) ∧ modTwoPi (α + x) < modTwoPi (α + y) ∧ modTwoPi (α + y) < modTwoPi (α + z)) ∨
               (modTwoPi (α + x) < modTwoPi (α + y) ∧ modTwoPi (α + y) < modTwoPi (α + z) ∧ modTwoPi (α + z) < modTwoPi (α + 0)) ∨
               (modTwoPi (α + y) < modTwoPi (α + z) ∧ modTwoPi (α + z) < modTwoPi (α + 0) ∧ modTwoPi (α + 0) < modTwoPi (α + x)) ∨
               (modTwoPi (α + z) < modTwoPi (α + 0) ∧ modTwoPi (α + 0) < modTwoPi (α + x) ∧ modTwoPi (α + x) < modTwoPi (α + y))) →
              x < y ∧ y < z := by
            intro x y z hx hy hz hx0 hy0 hz0 hxy hyz hxz h
            have hrel : ∀ u ∈ Ico 0 (2 * π),
                modTwoPi (α + u) = if u < 2 * π - modTwoPi α then modTwoPi α + u else modTwoPi α + u - 2 * π := by
              intro u hu
              set a := modTwoPi α
              have ha := modTwoPi_mem α
              have hper : modTwoPi (α + u) = modTwoPi (a + u) := by
                unfold modTwoPi
                set k := ⌊α / (2 * π)⌋
                have : (α + u) / (2 * π) = (a + u) / (2 * π) + k := by
                  dsimp [a, modTwoPi]; field_simp [Real.pi_ne_zero]; ring
                rw [this, Int.floor_add_intCast]; push_cast; dsimp [a, modTwoPi]; ring
              rw [hper]; unfold modTwoPi
              by_cases hlt : u < 2 * π - a
              · rw [if_pos hlt]
                have hf : ⌊(a + u) / (2 * π)⌋ = 0 :=
                  Int.floor_eq_zero_iff.mpr ⟨div_nonneg (by linarith [ha.1, hu.1]) (by positivity),
                    (div_lt_one (by positivity)).mpr (by linarith)⟩
                rw [hf]; norm_num
              · rw [if_neg hlt]
                have hf : ⌊(a + u) / (2 * π)⌋ = 1 :=
                  Int.floor_eq_iff.mpr ⟨by norm_num; exact (le_div_iff₀ (by positivity)).mpr (by linarith),
                    by norm_num; exact (div_lt_iff₀ (by positivity)).mpr (by linarith [ha.2, hu.2])⟩
                rw [hf]; norm_num
            have ha0 : modTwoPi (α + 0) = modTwoPi α := by rw [add_zero]
            have hlt_a := hrel x hx; have hlt_b := hrel y hy; have hlt_c := hrel z hz
            rw [ha0] at h
            have ha_mem := modTwoPi_mem α
            rw [hlt_a, hlt_b, hlt_c] at h
            split_ifs at h <;> rcases h with h|h|h|h <;> first | exact ⟨by linarith, by linarith⟩ | linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, ha_mem.1, ha_mem.2]
          dsimp [ψ] at hint
          rw [hθ0] at hint
          have hS1 := hcyc_shift (hθ_bd b) (hθ_bd c) (hθ_bd d) (hθ_pos b hb).ne' (hθ_pos c (by omega)).ne' (hθ_pos d (by omega)).ne' (hθ_inj.ne hbc.ne) (hθ_inj.ne hcd.ne) (hθ_inj.ne (hbc.trans hcd).ne)
          have hS2 := hcyc_shift (hθ_bd d) (hθ_bd c) (hθ_bd b) (hθ_pos d (by omega)).ne' (hθ_pos c (by omega)).ne' (hθ_pos b hb).ne' (hθ_inj.ne hcd.ne.symm) (hθ_inj.ne hbc.ne.symm) (hθ_inj.ne (hbc.trans hcd).ne.symm)
          rcases hint with h|h|h|h|h|h|h|h
          · exact Or.inl (hS1 (Or.inl h))
          · exact Or.inl (hS1 (Or.inr (Or.inl h)))
          · exact Or.inl (hS1 (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inl (hS1 (Or.inr (Or.inr (Or.inr h))))
          · exact Or.inr (hS2 (Or.inl h))
          · exact Or.inr (hS2 (Or.inr (Or.inl h)))
          · exact Or.inr (hS2 (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (hS2 (Or.inr (Or.inr (Or.inr h))))
        have hsum_sin : cycDetSum hm w = ∑ i : Fin m,
            Real.sin (θ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ - θ i) := by
          dsimp [cycDetSum, cdet]; congr 1 with i
          rw [hw_exp i, hw_exp ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩, det_exp_sub]
        rw [hsum_sin]
        have h12_ne : θ ⟨1, by omega⟩ ≠ θ ⟨2, by omega⟩ := hθ_inj.ne (by simp [Fin.ext_iff])
        rcases lt_or_gt_of_ne h12_ne with h12_lt | h12_gt
        · have hstep : ∀ k : ℕ, (hk : k + 1 < m) → 1 ≤ k →
              θ ⟨k, by omega⟩ < θ ⟨k + 1, hk⟩ := by
            intro k hk hk1
            induction k using Nat.strongRecOn with
            | ind k ihk =>
              rcases eq_or_lt_of_le hk1 with rfl | hk2
              · exact h12_lt
              · have hprev : θ ⟨1, by omega⟩ < θ ⟨k, by omega⟩ := by
                  have hchain : ∀ d : ℕ, (hd : 1 + d < m) → 0 < d → d ≤ k - 1 →
                      θ ⟨1, by omega⟩ < θ ⟨1 + d, hd⟩ := by
                    intro d hd hdp hdle; induction d with
                    | zero => omega
                    | succ d ihd =>
                      rcases Nat.eq_zero_or_pos d with rfl | hdp'
                      · exact h12_lt
                      · exact (ihd (by omega) hdp' (by omega)).trans (ihk (1 + d) (by omega) (by omega) (by omega))
                  have h1 := hchain (k - 1) (by omega) (by omega) le_rfl
                  convert h1 using 2; exact Fin.ext (by dsimp only; omega)
                have hint := hθ_inter ⟨1, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩
                  (by norm_num) (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def])
                rcases hint with h | h
                · exact h.2
                · linarith
          have hmono : ∀ i j : Fin m, i < j → θ i < θ j := by
            intro i j hij
            rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
            · have : i = ⟨0, hm⟩ := Fin.ext hi0
              rw [this, hθ0]; exact hθ_pos j (by have : i.val < j.val := hij; omega)
            · have : ∀ d : ℕ, (hd : i.val + d < m) → 0 < d → θ i < θ ⟨i.val + d, hd⟩ := by
                intro d hd hdp; induction d with
                | zero => omega
                | succ d ihd =>
                  rcases Nat.eq_zero_or_pos d with rfl | hdp'
                  · exact hstep i.val hd hipos
                  · exact (ihd (by omega) hdp').trans (hstep (i.val + d) (by omega) (by omega))
              have hval : j = ⟨i.val + (j.val - i.val), by have : i.val < j.val := hij; omega⟩ :=
                Fin.ext (by dsimp only; have : i.val < j.val := hij; omega)
              rw [hval]; exact this (j.val - i.val) (by have : i.val < j.val := hij; omega) (by have : i.val < j.val := hij; omega)
          exact polygon_area_le_pi_of_strict_mono θ hmono hθ_bd
        · let θ' : Fin m → ℝ := fun i => if i.val = 0 then 0 else 2 * π - θ i
          have hθ'_bd : ∀ i : Fin m, 0 ≤ θ' i ∧ θ' i < 2 * π := fun i => by
            dsimp [θ']; split_ifs with h0
            · exact ⟨le_rfl, by positivity⟩
            · exact ⟨by linarith [(hθ_bd i).2], by linarith [hθ_pos i (by omega)]⟩
          have hstep : ∀ k : ℕ, (hk : k + 1 < m) → 1 ≤ k →
              θ ⟨k + 1, hk⟩ < θ ⟨k, by omega⟩ := by
            intro k hk hk1
            induction k using Nat.strongRecOn with
            | ind k ihk =>
              rcases eq_or_lt_of_le hk1 with rfl | hk2
              · exact h12_gt
              · have hprev : θ ⟨k, by omega⟩ < θ ⟨1, by omega⟩ := by
                  have hchain : ∀ d : ℕ, (hd : 1 + d < m) → 0 < d → d ≤ k - 1 →
                      θ ⟨1 + d, hd⟩ < θ ⟨1, by omega⟩ := by
                    intro d hd hdp hdle; induction d with
                    | zero => omega
                    | succ d ihd =>
                      rcases Nat.eq_zero_or_pos d with rfl | hdp'
                      · exact h12_gt
                      · exact (ihk (1 + d) (by omega) (by omega) (by omega)).trans (ihd (by omega) hdp' (by omega))
                  have h1 := hchain (k - 1) (by omega) (by omega) le_rfl
                  convert h1 using 2; exact Fin.ext (by dsimp only; omega)
                have hint := hθ_inter ⟨1, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩
                  (by norm_num) (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def])
                rcases hint with h | h
                · linarith
                · exact h.1
          have hmono : ∀ i j : Fin m, i < j → θ' i < θ' j := by
            intro i j hij
            dsimp [θ']
            rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
            · rw [if_pos hi0, if_neg (by have : i.val < j.val := hij; omega)]
              linarith [(hθ_bd j).2]
            · rw [if_neg (by omega), if_neg (by have : i.val < j.val := hij; omega)]
              have hdec : ∀ d : ℕ, (hd : i.val + d < m) → 0 < d → θ ⟨i.val + d, hd⟩ < θ i := by
                intro d hd hdp; induction d with
                | zero => omega
                | succ d ihd =>
                  rcases Nat.eq_zero_or_pos d with rfl | hdp'
                  · exact hstep i.val hd hipos
                  · exact (hstep (i.val + d) (by omega) (by omega)).trans (ihd (by omega) hdp')
              have hval : j = ⟨i.val + (j.val - i.val), by have : i.val < j.val := hij; omega⟩ :=
                Fin.ext (by dsimp only; have : i.val < j.val := hij; omega)
              have hlt := hdec (j.val - i.val) (by have : i.val < j.val := hij; omega) (by have : i.val < j.val := hij; omega)
              rw [← hval] at hlt; linarith
          have hsin_neg : ∀ i : Fin m,
              Real.sin (θ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ - θ i) =
              -Real.sin (θ' ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ - θ' i) := by
            intro i
            dsimp [θ']
            by_cases h1 : i.val = 0 <;> by_cases h2 : (i.val + 1) % m = 0
            · exfalso; rw [h1, Nat.mod_eq_of_lt (by omega : 0 + 1 < m)] at h2; omega
            · rw [if_pos h1, if_neg h2]
              have : θ i = 0 := by rw [show i = ⟨0, hm⟩ from Fin.ext h1, hθ0]
              rw [this, sub_zero, sub_zero,
                show 2 * π - θ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ = -θ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ + 2 * π by ring,
                Real.sin_add_two_pi, Real.sin_neg, neg_neg]
            · rw [if_neg h1, if_pos h2]
              have : θ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ = 0 := by
                rw [show (⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ from Fin.ext h2, hθ0]
              rw [this, zero_sub, zero_sub,
                show -(2 * π - θ i) = θ i + (-1 : ℤ) * (2 * π) by push_cast; ring,
                Real.sin_add_int_mul_two_pi, Real.sin_neg]
            · rw [if_neg h1, if_neg h2]
              rw [show (2 * π - θ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) - (2 * π - θ i) =
                  -(θ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ - θ i) by ring, Real.sin_neg, neg_neg]
          have hsum_neg : (∑ i : Fin m, Real.sin (θ ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ - θ i)) =
              -(∑ i : Fin m, Real.sin (θ' ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩ - θ' i)) := by
            rw [← Finset.sum_neg_distrib]; congr 1 with i; exact hsin_neg i
          rw [hsum_neg, mul_neg, abs_neg]
          exact polygon_area_le_pi_of_strict_mono θ' hmono hθ'_bd

end FillingArea.FourPoint
end

section
open Set Filter Topology Metric
open scoped Real

namespace FillingArea.InvarianceOfDomain

/-- Any continuous nonvanishing loop `ω : ℝ → ℂ` on `[0, 1]` that is antiperiodic
(`ω (t + 1 / 2) = -ω t` for `t ∈ [0, 1 / 2]`) has `angleChange ω ≠ 0` (in fact `2(2k+1)π`). -/
lemma angleChange_odd_ne_zero {ω : ℝ → ℂ}
    (hcont : ContinuousOn ω (Icc 0 1))
    (hne : ∀ t ∈ Icc 0 1, ω t ≠ 0)
    (hodd : ∀ t ∈ Icc 0 (1 / 2), ω (t + 1 / 2) = -ω t) :
    FillingArea.FourPoint.angleChange ω ≠ 0 := by
  obtain ⟨θ, hθ⟩ := FillingArea.FourPoint.exists_angleLift hcont hne
  rw [FillingArea.FourPoint.angleChange_eq hθ hne]
  have hexp_eq : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      Complex.exp (((θ (t + 1 / 2) - θ t - π : ℝ) : ℂ) * Complex.I) = 1 := by
    intro t ht
    have h1 := hθ.2 (t + 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := hθ.2 t ⟨ht.1, by linarith [ht.2]⟩
    have h3 := hodd t ht
    have hnorm : ‖ω (t + 1 / 2)‖ = ‖ω t‖ := by rw [h3, norm_neg]
    have hne0 : (‖ω t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hne t ⟨ht.1, by linarith [ht.2]⟩)).ne'
    have hrel : Complex.exp ((θ (t + 1 / 2) : ℂ) * Complex.I) = -Complex.exp ((θ t : ℂ) * Complex.I) := by
      have : (‖ω t‖ : ℂ) * Complex.exp ((θ (t + 1 / 2) : ℂ) * Complex.I) =
          (‖ω t‖ : ℂ) * (-Complex.exp ((θ t : ℂ) * Complex.I)) := by
        calc (‖ω t‖ : ℂ) * Complex.exp ((θ (t + 1 / 2) : ℂ) * Complex.I)
            = (‖ω (t + 1 / 2)‖ : ℂ) * Complex.exp ((θ (t + 1 / 2) : ℂ) * Complex.I) := by rw [hnorm]
          _ = ω (t + 1 / 2) := h1.symm
          _ = -ω t := h3
          _ = -((‖ω t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) := congrArg Neg.neg h2
          _ = (‖ω t‖ : ℂ) * (-Complex.exp ((θ t : ℂ) * Complex.I)) := by ring
      exact mul_left_cancel₀ hne0 this
    rw [show ((θ (t + 1 / 2) - θ t - π : ℝ) : ℂ) * Complex.I =
        (θ (t + 1 / 2) : ℂ) * Complex.I - (θ t : ℂ) * Complex.I - (π : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I, hrel]
    have he := Complex.exp_ne_zero ((θ t : ℂ) * Complex.I)
    field_simp [he]
  have hconst : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      ∃ k : ℤ, θ (t + 1 / 2) - θ t = (2 * k + 1 : ℝ) * π := by
    intro t ht
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp_eq t ht)
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have hd_cont : ContinuousOn (fun t => (θ (t + 1 / 2) - θ t) / (2 * π)) (Icc 0 (1 / 2)) :=
    (((hθ.1.comp (continuousOn_id.add continuousOn_const) fun t ht => ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩).sub
      (hθ.1.mono (Icc_subset_Icc_right (by norm_num))))).div_const _
  obtain ⟨k0, hk0⟩ := hconst 0 ⟨le_rfl, by norm_num⟩
  obtain ⟨k1, hk1⟩ := hconst (1 / 2) ⟨by norm_num, le_rfl⟩
  have hk_eq : k0 = k1 := by
    by_contra hne_k
    have hdiff : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        ((θ (t + 1 / 2) - θ t) / (2 * π) - ((k0 : ℝ) + 1 / 2)) ∈ (Set.range (Int.cast : ℤ → ℝ)) := by
      intro t ht
      obtain ⟨k, hk⟩ := hconst t ht
      exact ⟨k - k0, by push_cast; rw [hk]; field_simp [Real.pi_ne_zero]; ring⟩
    have hsub_c : ContinuousOn (fun t => (θ (t + 1 / 2) - θ t) / (2 * π) - ((k0 : ℝ) + 1 / 2)) (Icc 0 (1 / 2)) :=
      hd_cont.sub continuousOn_const
    have hval0 : (θ (0 + 1 / 2) - θ 0) / (2 * π) - ((k0 : ℝ) + 1 / 2) = 0 := by
      rw [hk0]; field_simp [Real.pi_ne_zero]; ring
    have hval1 : (θ (1 / 2 + 1 / 2) - θ (1 / 2)) / (2 * π) - ((k0 : ℝ) + 1 / 2) = ((k1 - k0 : ℤ) : ℝ) := by
      rw [hk1]; push_cast; field_simp [Real.pi_ne_zero]; ring
    have hhalf_ne : ((k1 - k0 : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (Ne.symm hne_k)
    rcases lt_or_gt_of_ne hhalf_ne with hlt | hgt
    · have hle : ((k1 - k0 : ℤ) : ℝ) ≤ -1 := by
        have hltz : k1 - k0 < 0 := by exact_mod_cast hlt
        have : k1 - k0 ≤ -1 := by omega
        exact_mod_cast this
      obtain ⟨t, ht, htm⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hsub_c
        (show (-(1 / 2 : ℝ)) ∈ Icc ((θ (1 / 2 + 1 / 2) - θ (1 / 2)) / (2 * π) - ((k0 : ℝ) + 1 / 2))
          ((θ (0 + 1 / 2) - θ 0) / (2 * π) - ((k0 : ℝ) + 1 / 2)) from ⟨by linarith [hval1], by linarith [hval0]⟩)
      obtain ⟨m, hm⟩ := hdiff t ht
      have htm' : (θ (t + 1 / 2) - θ t) / (2 * π) - ((k0 : ℝ) + 1 / 2) = -(1 / 2 : ℝ) := htm
      rw [← hm] at htm'
      have h1' : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
      have h2' : m < (0 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 0)
      omega
    · have hge : (1 : ℝ) ≤ ((k1 - k0 : ℤ) : ℝ) := by
        have hgtz : 0 < k1 - k0 := by exact_mod_cast hgt
        have : 1 ≤ k1 - k0 := by omega
        exact_mod_cast this
      obtain ⟨t, ht, htm⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hsub_c
        (show (1 / 2 : ℝ) ∈ Icc ((θ (0 + 1 / 2) - θ 0) / (2 * π) - ((k0 : ℝ) + 1 / 2))
          ((θ (1 / 2 + 1 / 2) - θ (1 / 2)) / (2 * π) - ((k0 : ℝ) + 1 / 2)) from ⟨by linarith [hval0], by linarith [hval1]⟩)
      obtain ⟨m, hm⟩ := hdiff t ht
      have htm' : (θ (t + 1 / 2) - θ t) / (2 * π) - ((k0 : ℝ) + 1 / 2) = (1 / 2 : ℝ) := htm
      rw [← hm] at htm'
      have h1' : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
      have h2' : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      omega
  have hsum : θ 1 - θ 0 = 2 * ((2 * k0 + 1 : ℤ) : ℝ) * π := by
    have h1 : θ 1 - θ (1 / 2) = (2 * k1 + 1 : ℝ) * π := by
      have := hk1; rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at this
    have h0 : θ (1 / 2) - θ 0 = (2 * k0 + 1 : ℝ) * π := by simpa using hk0
    subst hk_eq; push_cast; linarith
  rw [hsum]
  have hz : (2 * k0 + 1 : ℤ) ≠ 0 := by omega
  have hr : ((2 * k0 + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hz
  exact mul_ne_zero (mul_ne_zero two_ne_zero hr) Real.pi_ne_zero

/-- **2D Brouwer Invariance of Domain**: for any continuous injective map
`f : ℂ → ℂ` on `closedBall 0 r` (`r > 0`), `f 0` lies in the interior of `f '' closedBall 0 r`. -/
theorem mem_interior_image_closedBall {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (closedBall 0 r))
    (hinj : InjOn f (closedBall 0 r)) :
    f 0 ∈ interior (f '' closedBall 0 r) := by
  let e : ℝ → ℂ := fun t => (r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)
  have he_norm : ∀ t : ℝ, ‖e t‖ = r := fun t => by
    dsimp [e]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have he_cont : Continuous e := by fun_prop
  have he_closed : e 0 = e 1 := by
    dsimp [e]; rw [show ((2 * π * 0 : ℝ) : ℂ) * Complex.I = 0 by simp,
      show ((2 * π * 1 : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; ring,
      Complex.exp_zero, Complex.exp_two_pi_mul_I]
  have he_odd : ∀ t : ℝ, e (t + 1 / 2) = -e t := fun t => by
    dsimp [e]
    rw [show ((2 * π * (t + 1 / 2) : ℝ) : ℂ) * Complex.I =
        ((2 * π * t : ℝ) : ℂ) * Complex.I + (π : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  let H : ℝ × ℝ → ℂ := fun p =>
    f (((1 - p.1 / 2 : ℝ) : ℂ) * e p.2) - f (((-(p.1 / 2) : ℝ) : ℂ) * e p.2)
  have hmem1 : MapsTo (fun p : ℝ × ℝ => ((1 - p.1 / 2 : ℝ) : ℂ) * e p.2)
      (Icc 0 1 ×ˢ Icc 0 1) (closedBall 0 r) := fun p hp => by
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hp.1.2]), he_norm]
    nlinarith [hp.1.1]
  have hmem2 : MapsTo (fun p : ℝ × ℝ => ((-(p.1 / 2) : ℝ) : ℂ) * e p.2)
      (Icc 0 1 ×ˢ Icc 0 1) (closedBall 0 r) := fun p hp => by
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (by linarith [hp.1.1]), he_norm]
    nlinarith [hp.1.2]
  have hH_cont : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) :=
    (hcont.comp ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.div_const 2))).mul
      (he_cont.comp continuous_snd)).continuousOn hmem1).sub
    (hcont.comp ((Complex.continuous_ofReal.comp (continuous_fst.div_const 2).neg).mul
      (he_cont.comp continuous_snd)).continuousOn hmem2)
  have hH_ne : ∀ p ∈ Icc 0 1 ×ˢ Icc 0 1, H p ≠ 0 := fun p hp heq => by
    have harg := hinj (hmem1 hp) (hmem2 hp) (sub_eq_zero.mp heq)
    have hsub : e p.2 = 0 := by
      have : ((1 - p.1 / 2 : ℝ) : ℂ) * e p.2 - ((-(p.1 / 2) : ℝ) : ℂ) * e p.2 = e p.2 := by
        push_cast; ring
      dsimp only at harg
      rw [← this, harg, sub_self]
    have := he_norm p.2; rw [hsub, norm_zero] at this; linarith
  have hH_closed : ∀ s ∈ Icc 0 1, H (s, 0) = H (s, 1) := fun s _ => by
    simp [H, he_closed]
  have hwind_ne : FillingArea.FourPoint.angleChange (fun t => f (e t) - f 0) ≠ 0 := by
    have h0 : (fun t => H (0, t)) = fun t => f (e t) - f 0 := by ext t; simp [H]
    rw [← h0, FillingArea.FourPoint.angleChange_eq_of_homotopy hH_cont hH_ne hH_closed]
    refine angleChange_odd_ne_zero ?_ ?_ ?_
    · exact hH_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨right_mem_Icc.mpr zero_le_one, ht⟩
    · exact fun t ht => hH_ne (1, t) ⟨right_mem_Icc.mpr zero_le_one, ht⟩
    · intro t _; simp only [H, he_odd]; norm_num
  have hS_comp : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hdist_c : ContinuousOn (fun t => ‖f (e t) - f 0‖) (Icc 0 1) :=
    ((hcont.comp he_cont.continuousOn (fun t _ => by simp [mem_closedBall, dist_zero_right, he_norm])).sub
      continuousOn_const).norm
  obtain ⟨t0, ht0, hmin⟩ := hS_comp.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hdist_c
  set δ := ‖f (e t0) - f 0‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => by
    have hz : e t0 = 0 := hinj (by simp [mem_closedBall, dist_zero_right, he_norm]) (mem_closedBall_self hr.le) heq
    have hn := he_norm t0; rw [hz, norm_zero] at hn; linarith)
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds (f 0) hδ_pos) fun w hw => ?_)
  by_contra hnot
  have hzero_w : FillingArea.FourPoint.angleChange (fun t => f (e t) - w) = 0 := by
    let K : ℝ × ℝ → ℂ := fun p => f (((1 - p.1 : ℝ) : ℂ) * e p.2) - w
    have hKm : MapsTo (fun p : ℝ × ℝ => ((1 - p.1 : ℝ) : ℂ) * e p.2)
        (Icc 0 1 ×ˢ Icc 0 1) (closedBall 0 r) := fun p hp => by
      rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hp.1.2]), he_norm]
      nlinarith [hp.1.1]
    have hKc : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1) :=
      (hcont.comp ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
        (he_cont.comp continuous_snd)).continuousOn hKm).sub continuousOn_const
    have hKne : ∀ p ∈ Icc 0 1 ×ˢ Icc 0 1, K p ≠ 0 := fun p hp heq =>
      hnot ⟨_, hKm hp, sub_eq_zero.mp heq⟩
    have hKcl : ∀ s ∈ Icc 0 1, K (s, 0) = K (s, 1) := fun s _ => by simp [K, he_closed]
    have h0 : (fun t => K (0, t)) = fun t => f (e t) - w := by ext t; simp [K]
    rw [← h0, FillingArea.FourPoint.angleChange_eq_of_homotopy hKc hKne hKcl]
    have h1 : (fun t => K (1, t)) = fun _ => f 0 - w := by ext t; simp [K]
    rw [h1]
    have hlift : FillingArea.FourPoint.IsAngleLift (fun _ => f 0 - w) (fun _ => Complex.arg (f 0 - w)) :=
      ⟨continuousOn_const, fun _ _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    rw [FillingArea.FourPoint.angleChange_eq hlift (fun _ _ => sub_ne_zero.mpr fun heq =>
      hnot ⟨0, mem_closedBall_self hr.le, heq⟩)]
    ring
  let L : ℝ × ℝ → ℂ := fun p => f (e p.2) - (((1 - p.1 : ℝ) : ℂ) * f 0 + (p.1 : ℂ) * w)
  have hLc : ContinuousOn L (Icc 0 1 ×ˢ Icc 0 1) :=
    (hcont.comp (he_cont.comp continuous_snd).continuousOn
      fun p _ => by simp [mem_closedBall, dist_zero_right, he_norm]).sub
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).continuousOn
  have hLne : ∀ p ∈ Icc 0 1 ×ˢ Icc 0 1, L p ≠ 0 := fun p hp heq => by
    have h1 : ‖f (e p.2) - f 0‖ ≥ δ := hmin hp.2
    have h2 : f (e p.2) - f 0 = (p.1 : ℂ) * (w - f 0) := by
      have := sub_eq_zero.mp heq
      rw [this]; push_cast; ring
    have h3 : ‖(p.1 : ℂ) * (w - f 0)‖ < δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.1]
      have hw' : ‖w - f 0‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw
      nlinarith [hp.1.2, norm_nonneg (w - f 0)]
    linarith [congrArg norm h2]
  have hLcl : ∀ s ∈ Icc 0 1, L (s, 0) = L (s, 1) := fun s _ => by simp [L, he_closed]
  have heq_w := FillingArea.FourPoint.angleChange_eq_of_homotopy hLc hLne hLcl
  have h0 : (fun t => L (0, t)) = fun t => f (e t) - f 0 := by ext t; simp [L]
  have h1 : (fun t => L (1, t)) = fun t => f (e t) - w := by ext t; simp [L]
  rw [h0, h1] at heq_w
  exact hwind_ne (heq_w.trans hzero_w)

end FillingArea.InvarianceOfDomain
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
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.ChartArea

variable {N : ℕ}

/-- Linear Jacobian factor: for any injective continuous linear map `T : Plane →L[ℝ] EuclideanSpace ℝ (Fin N)`,
there exists a linear isometry `L : Plane →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)` and a linear map
`A : Plane →ₗ[ℝ] Plane` with `T = L ∘ A` and `|det A| = √(det G(T))`. -/
lemma factor_injective_clm (T : Plane →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hi : Function.Injective T) :
    ∃ (L : Plane →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) (A : Plane →ₗ[ℝ] Plane),
      (∀ v, T v = L (A v)) ∧
      |LinearMap.det A| = Real.sqrt (Matrix.of fun i j : Fin 2 =>
        inner ℝ (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1))).det := by
  set v0 := T (EuclideanSpace.single 0 1)
  set v1 := T (EuclideanSpace.single 1 1)
  have h0_ne : v0 ≠ 0 := fun h => by
    have := hi (h.trans (map_zero _).symm)
    have := congrArg (fun w : Plane => w 0) this; simp at this
  set r0 := ‖v0‖
  have hr0_pos : 0 < r0 := norm_pos_iff.mpr h0_ne
  set e0 := r0⁻¹ • v0
  have he0_norm : ‖e0‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0_pos.le), inv_mul_cancel₀ hr0_pos.ne']
  set c := inner ℝ v1 e0
  set w1 := v1 - c • e0
  have hw1_orth : inner ℝ w1 e0 = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he0_norm]
    dsimp [c]; ring
  have hw1_ne : w1 ≠ 0 := fun h => by
    have hv1 : v1 = (c * r0⁻¹) • v0 := by
      have : v1 = c • e0 := sub_eq_zero.mp h
      rw [this, smul_smul]
    have hpre : T (EuclideanSpace.single 1 1 - (c * r0⁻¹) • EuclideanSpace.single 0 1) = 0 := by
      rw [map_sub, map_smul]; exact sub_eq_zero.mpr hv1
    have := congrArg (fun w : Plane => w 1) (hi (hpre.trans (map_zero _).symm))
    simp at this
  set r1 := ‖w1‖
  have hr1_pos : 0 < r1 := norm_pos_iff.mpr hw1_ne
  set e1 := r1⁻¹ • w1
  have he1_norm : ‖e1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_cancel₀ hr1_pos.ne']
  have he01_orth : inner ℝ e0 e1 = 0 := by
    rw [real_inner_comm, real_inner_smul_left, hw1_orth, mul_zero]
  let L_lin : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun p => p 0 • e0 + p 1 • e1
      map_add' := fun p q => by simp [add_smul]; abel
      map_smul' := fun s p => by simp [smul_add, smul_smul] }
  let L : Plane →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toLinearMap := L_lin
      norm_map' := fun p => by
        change ‖p 0 • e0 + p 1 • e1‖ = ‖p‖
        have hsq : ‖p 0 • e0 + p 1 • e1‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
          rw [norm_add_sq_real, norm_smul (p 0) e0, norm_smul (p 1) e1,
            Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
            he0_norm, he1_norm, real_inner_smul_left, real_inner_smul_right, he01_orth]; ring
        have hp : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, pow_two]
        nlinarith [norm_nonneg (p 0 • e0 + p 1 • e1), norm_nonneg p] }
  let A : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => (p 0 * r0 + p 1 * c) • EuclideanSpace.single 0 1 +
                        (p 1 * r1) • EuclideanSpace.single 1 1
      map_add' := fun p q => by simp [add_mul, add_smul]; abel
      map_smul' := fun s p => by simp [mul_assoc, smul_add, smul_smul, mul_add] }
  refine ⟨L, A, ?_, ?_⟩
  · intro p
    have hp : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hp]
    simp only [map_add, map_smul]
    change p 0 • v0 + p 1 • v1 =
      (A p) 0 • e0 + (A p) 1 • e1
    have hA0 : (A p) 0 = p 0 * r0 + p 1 * c := by simp [A]
    have hA1 : (A p) 1 = p 1 * r1 := by simp [A]
    rw [hA0, hA1]
    have hv0 : v0 = r0 • e0 := by dsimp [e0]; rw [smul_smul, mul_inv_cancel₀ hr0_pos.ne', one_smul]
    have hv1 : v1 = c • e0 + r1 • e1 := by
      have : r1 • e1 = w1 := by dsimp [e1]; rw [smul_smul, mul_inv_cancel₀ hr1_pos.ne', one_smul]
      rw [this]; dsimp [w1]; abel
    rw [hv0, hv1]; simp [add_smul, smul_add, smul_smul]; abel
  · have hdetA : LinearMap.det A = r0 * r1 := by
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b]
      have hmat : LinearMap.toMatrix b b A = Matrix.of ![![r0, c], ![0, r1]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [b, A, LinearMap.toMatrix_apply]
      rw [hmat, Matrix.det_fin_two]; simp
    have hdetG : (Matrix.of fun i j : Fin 2 =>
        inner ℝ (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1))).det =
        (r0 * r1) ^ 2 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, real_inner_self_eq_norm_sq]
      have hinner : inner ℝ v0 v1 = r0 * c := by
        have hv0 : v0 = r0 • e0 := by dsimp [e0]; rw [smul_smul, mul_inv_cancel₀ hr0_pos.ne', one_smul]
        rw [hv0, real_inner_smul_left, real_inner_comm]
      have hnv1 : ‖v1‖ ^ 2 = c ^ 2 + r1 ^ 2 := by
        have hv1 : v1 = c • e0 + r1 • e1 := by
          have : r1 • e1 = w1 := by dsimp [e1]; rw [smul_smul, mul_inv_cancel₀ hr1_pos.ne', one_smul]
          rw [this]; dsimp [w1]; abel
        rw [hv1, norm_add_sq_real, norm_smul c e0, norm_smul r1 e1,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
          he0_norm, he1_norm, real_inner_smul_left, real_inner_smul_right, he01_orth]; ring
      have hcomm : inner ℝ v1 v0 = inner ℝ v0 v1 := real_inner_comm v0 v1
      show r0 ^ 2 * ‖v1‖ ^ 2 - inner ℝ v0 v1 * inner ℝ v1 v0 = (r0 * r1) ^ 2
      rw [hnv1, hcomm, hinner]; ring
    rw [hdetA, hdetG, abs_of_pos (mul_pos hr0_pos hr1_pos), Real.sqrt_sq (mul_pos hr0_pos hr1_pos).le]

/-- Hausdorff measure bound for an injective linear map `T : Plane →L[ℝ] ℝ^N`:
`√(det G(T)) * volume E ≤ (π / 4) * μH[2] (T '' E)`. -/
lemma linear_area_le_hausdorff (T : Plane →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hi : Function.Injective T) (E : Set Plane)
    (hiso : ∀ s : Set Plane, volume s ≤ ENNReal.ofReal (Real.pi / 4) * μH[2] s) :
    ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin 2 =>
      inner ℝ (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1))).det) * volume E ≤
    ENNReal.ofReal (Real.pi / 4) * μH[2] (T '' E) := by
  obtain ⟨L, A, hLA, hdet⟩ := factor_injective_clm T hi
  have himg : T '' E = L '' (A '' E) := by
    rw [← image_comp]; exact image_congr fun v _ => hLA v
  rw [himg, L.isometry.hausdorffMeasure_image (Or.inl (by norm_num))]
  have hvol : volume (A '' E) = ENNReal.ofReal |LinearMap.det A| * volume E :=
    MeasureTheory.Measure.addHaar_image_linearMap volume A E
  rw [← hdet, ← hvol]
  exact hiso (A '' E)

end FillingArea.ChartArea
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.AreaFormula

variable {N : ℕ}

/-- Lower operator-norm bound for an injective linear map `T : Plane →L[ℝ] ℝ^N`:
there exists `c > 0` with `c * ‖v‖ ≤ ‖T v‖` for all `v : Plane`. -/
lemma exists_lower_bound_injective_clm (T : Plane →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hi : Function.Injective T) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Plane, c * ‖v‖ ≤ ‖T v‖ := by
  have hcomp : IsCompact (sphere (0 : Plane) 1) := isCompact_sphere 0 1
  have hne : (sphere (0 : Plane) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨v0, hv0, hmin⟩ := hcomp.exists_isMinOn hne (T.continuous.norm.continuousOn)
  have hpos : 0 < ‖T v0‖ := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have := hi (h0.trans (map_zero T).symm)
    rw [mem_sphere, dist_zero_right, this, norm_zero] at hv0
    norm_num at hv0
  refine ⟨‖T v0‖, hpos, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : Plane) 1 := by
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    have hle : ‖T v0‖ ≤ ‖T (‖v‖⁻¹ • v)‖ := hmin hu
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)] at hle
    calc ‖T v0‖ * ‖v‖ ≤ (‖v‖⁻¹ * ‖T v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hle hn.le
      _ = ‖T v‖ := by field_simp [hn.ne']

end FillingArea.AreaFormula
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

namespace FillingArea.GlobalStokesLimit

variable {N : ℕ}

/-- McShane extension of a `K`-Lipschitz function on `s ⊆ Plane` to ALL of `Plane`. -/
lemma exists_lipschitz_ext {s : Set Plane} {f : Plane → ℝ} {K : NNReal}
    (hf : LipschitzOnWith K f s) :
    ∃ g : Plane → ℝ, LipschitzWith K g ∧ ∀ x ∈ s, g x = f x := by
  obtain ⟨g, hglip, hgeq⟩ := hf.extend_real
  exact ⟨g, hglip, fun x hx => (hgeq hx).symm⟩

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

end LocalGreen
end FillingArea.GlobalStokesLimit
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.Minimizers

variable {N : ℕ}

/-- Lower semicontinuity of `eVariationOn` under pointwise convergence on `Icc 0 1`. -/
lemma eVariationOn_le_of_tendsto {X : Type*} [PseudoEMetricSpace X]
    {γ : ℕ → ℝ → X} {σ : ℝ → X} {C : ℝ≥0∞}
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => γ k t) atTop (𝓝 (σ t)))
    (hbd : ∀ k, eVariationOn (γ k) (Icc 0 1) ≤ C) :
    eVariationOn σ (Icc 0 1) ≤ C := by
  refine iSup_le ?_
  rintro ⟨n, ⟨u, hu_mono, hu_mem⟩⟩
  have hconv : Tendsto (fun k => ∑ i ∈ Finset.range n, edist (γ k (u (i + 1))) (γ k (u i)))
      atTop (𝓝 (∑ i ∈ Finset.range n, edist (σ (u (i + 1))) (σ (u i)))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (hlim (u (i + 1)) (hu_mem (i + 1))).edist (hlim (u i) (hu_mem i))
  refine le_of_tendsto hconv (Eventually.of_forall fun k => ?_)
  rw [Finset.range_eq_Ico]
  exact (eVariationOn.sum_le_of_monotoneOn_Icc (hu_mono.monotoneOn _) (fun i _ => hu_mem i)).trans (hbd k)

/-- Countable diagonal extraction on a compact metric space `M` (for an equicontinuous sequence
of maps `Icc 0 1 → M`). -/
lemma arzela_ascoli_compact {X : Type*} [MetricSpace X] {M : Set X} (hM : IsCompact M)
    {γ : ℕ → ℝ → X} {L : ℝ} (hL : 0 ≤ L)
    (hmem : ∀ k, MapsTo (γ k) (Icc 0 1) M)
    (hlip : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ k s) (γ k t) ≤ L * |t - s|) :
    ∃ (sub : ℕ → ℕ) (σ : ℝ → X), StrictMono sub ∧ ContinuousOn σ (Icc 0 1) ∧
      MapsTo σ (Icc 0 1) M ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (σ s) (σ t) ≤ L * |t - s|) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => γ (sub k) t) atTop (𝓝 (σ t)) := by
  let D : Set ℝ := (Rat.cast '' (univ : Set ℚ)) ∩ Icc 0 1
  have hD_count : D.Countable := (Set.countable_univ.image _).mono inter_subset_left
  have hD_ne : D.Nonempty := ⟨0, ⟨0, trivial, by norm_num⟩, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨d, hd_range⟩ := hD_count.exists_eq_range hD_ne
  have hd_mem : ∀ n, d n ∈ Icc (0 : ℝ) 1 := fun n => by
    have : d n ∈ D := hd_range ▸ mem_range_self n
    exact this.2
  have hd_dense : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ n, |d n - t| < ε := by
    intro t ht ε hε
    have hlow : ∃ q : ℚ, (q : ℝ) ∈ Icc (max 0 (t - ε / 2)) (min 1 (t + ε / 2)) := by
      rcases eq_or_lt_of_le (show max 0 (t - ε / 2) ≤ min 1 (t + ε / 2) by
        refine max_le ?_ ?_ <;> refine le_min ?_ ?_ <;> linarith [ht.1, ht.2, hε]) with heq | hlt
      · rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · exact ⟨0, by norm_num; linarith⟩
        · rcases eq_or_lt_of_le ht.2 with rfl | hlt1
          · exact ⟨1, by norm_num; linarith⟩
          · exfalso
            have h1 : t - ε / 2 ≤ max 0 (t - ε / 2) := le_max_right _ _
            have h2 : min 1 (t + ε / 2) ≤ t + ε / 2 := min_le_right _ _
            have h3 : max 0 (t - ε / 2) = 0 ∨ max 0 (t - ε / 2) = t - ε / 2 := max_choice _ _
            have h4 : min 1 (t + ε / 2) = 1 ∨ min 1 (t + ε / 2) = t + ε / 2 := min_choice _ _
            rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> linarith
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        exact ⟨q, hq1.le, hq2.le⟩
    obtain ⟨q, hq1, hq2⟩ := hlow
    have hqD : (q : ℝ) ∈ D := ⟨⟨q, trivial, rfl⟩,
      (le_max_left 0 _).trans hq1, hq2.trans (min_le_left 1 _)⟩
    rw [hd_range] at hqD
    obtain ⟨n, hn⟩ := hqD
    refine ⟨n, ?_⟩
    rw [hn, abs_lt]
    constructor <;> linarith [le_max_right 0 (t - ε / 2), min_le_right 1 (t + ε / 2)]
  have step : ∀ (n : ℕ) (g : ℕ → ℕ), StrictMono g →
      ∃ (h : ℕ → ℕ) (y : X), StrictMono h ∧ y ∈ M ∧
        Tendsto (fun k => γ (g (h k)) (d n)) atTop (𝓝 y) := by
    intro n g _
    obtain ⟨y, hyM, h, hh_mono, hh_lim⟩ :=
      hM.tendsto_subseq (fun k => hmem (g k) (hd_mem n))
    exact ⟨h, y, hh_mono, hyM, hh_lim⟩
  let seqData : (n : ℕ) → {g : ℕ → ℕ // StrictMono g} :=
    Nat.rec ⟨id, strictMono_id⟩ fun n prev =>
      let s := step n prev.val prev.property
      ⟨prev.val ∘ s.choose, prev.property.comp s.choose_spec.choose_spec.1⟩
  have hconv_d : ∀ n, ∃ y ∈ M, Tendsto (fun k => γ ((seqData (n + 1)).val k) (d n)) atTop (𝓝 y) := by
    intro n
    have s := (step n (seqData n).val (seqData n).property).choose_spec
    exact ⟨s.choose, s.choose_spec.2.1, s.choose_spec.2.2⟩
  have hsub_mono_step : ∀ n m, n ≤ m → ∃ r : ℕ → ℕ, StrictMono r ∧ (seqData m).val = (seqData n).val ∘ r := by
    intro n m hnm
    induction hnm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k h ih =>
      obtain ⟨r, hr, heq⟩ := ih
      let hstep := (step k (seqData k).val (seqData k).property).choose
      have hhstep := (step k (seqData k).val (seqData k).property).choose_spec.choose_spec.1
      exact ⟨r ∘ hstep, hr.comp hhstep, by
        change (seqData k).val ∘ hstep = (seqData n).val ∘ (r ∘ hstep)
        rw [heq]; rfl⟩
  let sub : ℕ → ℕ := fun k => (seqData k).val k
  have hsub_strict : StrictMono sub := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    let prev := seqData k
    have hs := (step k prev.val prev.property).choose_spec.choose_spec
    let h := (step k prev.val prev.property).choose
    have hk : k < h (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hs.1.id_le (k + 1))
    exact prev.property hk
  have hsub_d : ∀ n, ∃ y ∈ M, Tendsto (fun k => γ (sub k) (d n)) atTop (𝓝 y) := by
    intro n
    obtain ⟨y, hyM, hlim⟩ := hconv_d n
    refine ⟨y, hyM, ?_⟩
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hlim ε hε
    refine ⟨max K (n + 1), fun k hk => ?_⟩
    obtain ⟨r, hr, heq⟩ := hsub_mono_step (n + 1) k ((le_max_right K (n + 1)).trans hk)
    have hidx : sub k = (seqData (n + 1)).val (r k) := congrFun heq k
    rw [hidx]
    exact hK (r k) (((le_max_left K (n + 1)).trans hk).trans (hr.id_le k))
  have hsub_all : ∀ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ M, Tendsto (fun k => γ (sub k) t) atTop (𝓝 y) := by
    intro t ht
    have hcauchy : CauchySeq (fun k => γ (sub k) t) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := hd_dense t ht (ε / (4 * (L + 1))) (by positivity)
      obtain ⟨y, _, hy⟩ := hsub_d n
      rw [Metric.tendsto_atTop] at hy
      obtain ⟨K, hK⟩ := hy (ε / 4) (by positivity)
      refine ⟨K, fun i hi j hj => ?_⟩
      have h1 : dist (γ (sub i) t) (γ (sub i) (d n)) ≤ L * |d n - t| := hlip _ t ht (d n) (hd_mem n)
      have h2 : dist (γ (sub j) t) (γ (sub j) (d n)) ≤ L * |d n - t| := hlip _ t ht (d n) (hd_mem n)
      have hLdt : L * |d n - t| < ε / 4 := by
        calc L * |d n - t| ≤ (L + 1) * |d n - t| := by nlinarith [abs_nonneg (d n - t)]
          _ < (L + 1) * (ε / (4 * (L + 1))) := by nlinarith
          _ = ε / 4 := by field_simp [show L + 1 ≠ 0 by positivity]
      have hi' : dist (γ (sub i) (d n)) y < ε / 4 := hK i hi
      have hj' : dist y (γ (sub j) (d n)) < ε / 4 := by rw [dist_comm]; exact hK j hj
      calc dist (γ (sub i) t) (γ (sub j) t)
          ≤ dist (γ (sub i) t) (γ (sub i) (d n)) + dist (γ (sub i) (d n)) (γ (sub j) t) := dist_triangle _ _ _
        _ ≤ dist (γ (sub i) t) (γ (sub i) (d n)) +
            (dist (γ (sub i) (d n)) y + dist y (γ (sub j) (d n)) + dist (γ (sub j) (d n)) (γ (sub j) t)) := by
            linarith [dist_triangle (γ (sub i) (d n)) y (γ (sub j) t),
              dist_triangle y (γ (sub j) (d n)) (γ (sub j) t)]
        _ < ε / 4 + (ε / 4 + ε / 4 + ε / 4) := by
            rw [dist_comm (γ (sub j) (d n)) (γ (sub j) t)]; linarith
        _ = ε := by ring
    have hcauchy_sub : CauchySeq (fun k => (⟨γ (sub k) t, hmem (sub k) ht⟩ : ↥M)) := by
      rw [Metric.cauchySeq_iff] at hcauchy ⊢
      exact hcauchy
    have : CompleteSpace ↥M := hM.isComplete.completeSpace_coe
    obtain ⟨⟨y, hyM⟩, hy⟩ := cauchySeq_tendsto_of_complete hcauchy_sub
    exact ⟨y, hyM, tendsto_subtype_rng.mp hy⟩
  choose σ hσ_mem hσ_lim using fun t : ↥(Icc (0 : ℝ) 1) => hsub_all t.val t.property
  let y0 : X := σ ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let σg : ℝ → X := fun t => if h : t ∈ Icc (0 : ℝ) 1 then σ ⟨t, h⟩ else y0
  have hσg_mem : MapsTo σg (Icc 0 1) M := fun t ht => by
    simp only [σg, dif_pos ht]; exact hσ_mem ⟨t, ht⟩
  have hσg_lim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => γ (sub k) t) atTop (𝓝 (σg t)) :=
    fun t ht => by simp only [σg, dif_pos ht]; exact hσ_lim ⟨t, ht⟩
  have hσg_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (σg s) (σg t) ≤ L * |t - s| := by
    intro s hs t ht
    refine le_of_tendsto ((hσg_lim s hs).dist (hσg_lim t ht)) (Eventually.of_forall fun k => ?_)
    exact hlip (sub k) s hs t ht
  have hσg_cont : ContinuousOn σg (Icc 0 1) := by
    refine LipschitzOnWith.continuousOn (K := ⟨L, hL⟩) fun s hs t ht => ?_
    rw [edist_dist, edist_dist]
    have : L * dist s t = L * |t - s| := by rw [Real.dist_eq, abs_sub_comm]
    calc ENNReal.ofReal (dist (σg s) (σg t))
        ≤ ENNReal.ofReal (L * |t - s|) := ENNReal.ofReal_le_ofReal (hσg_lip s hs t ht)
      _ = ENNReal.ofReal L * ENNReal.ofReal (dist s t) := by
          rw [← this, ENNReal.ofReal_mul hL]
      _ = (NNReal.mk L hL : ℝ≥0∞) * ENNReal.ofReal (dist s t) := by
          rw [ENNReal.ofReal_eq_coe_nnreal hL]
  exact ⟨sub, σg, hsub_strict, hσg_cont, hσg_mem, hσg_lip, hσg_lim⟩

/-- Arc-length reparameterization of a finite-length continuous curve `γ : Icc 0 1 → X`
into a curve `γ̃ : Icc 0 1 → X` with `dist (γ̃ s) (γ̃ t) ≤ L * |t - s|` and
`eVariationOn γ̃ (Icc 0 1) ≤ L`. -/
lemma reparam_lipschitz {X : Type*} [MetricSpace X] {γ : ℝ → X}
    (hcont : ContinuousOn γ (Icc 0 1))
    (hfin : eVariationOn γ (Icc 0 1) ≠ ⊤) :
    ∃ γr : ℝ → X, ContinuousOn γr (Icc 0 1) ∧ γr 0 = γ 0 ∧ γr 1 = γ 1 ∧
      γr '' Icc 0 1 ⊆ γ '' Icc 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γr s) (γr t) ≤ (eVariationOn γ (Icc 0 1)).toReal * |t - s|) ∧
      eVariationOn γr (Icc 0 1) ≤ ENNReal.ofReal (eVariationOn γ (Icc 0 1)).toReal := by
  set L := (eVariationOn γ (Icc 0 1)).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  by_cases hL0 : L = 0
  · have hconst : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ 0 := by
      intro t ht
      have h0 : eVariationOn γ (Icc 0 1) = 0 := by
        rw [← ENNReal.ofReal_toReal hfin, show (eVariationOn γ (Icc 0 1)).toReal = 0 from hL0, ENNReal.ofReal_zero]
      have hed : edist (γ 0) (γ t) = 0 :=
        nonpos_iff_eq_zero.mp ((eVariationOn.edist_le γ (left_mem_Icc.mpr zero_le_one) ht).trans_eq h0)
      exact (edist_eq_zero.mp hed).symm
    refine ⟨fun _ => γ 0, continuousOn_const, rfl, (hconst 1 (right_mem_Icc.mpr zero_le_one)).symm,
      ?_, fun _ _ _ _ => by simp [hL0], by
        rw [hL0, ENNReal.ofReal_zero]
        refine le_of_eq (iSup_eq_bot.mpr ?_)
        rintro ⟨n, u, _, _⟩
        simp⟩
    rintro _ ⟨t, _, rfl⟩; exact ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    let p : ℝ → ℝ := fun t => (eVariationOn γ (Icc 0 t)).toReal / L
    have hvar_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
        eVariationOn γ (Icc 0 a) ≤ eVariationOn γ (Icc 0 b) :=
      fun _ hab _ => eVariationOn.mono γ (Icc_subset_Icc_right hab)
    have hvar_fin : ∀ t ∈ Icc (0 : ℝ) 1, eVariationOn γ (Icc 0 t) ≠ ⊤ :=
      fun t ht => ne_top_of_le_ne_top hfin (eVariationOn.mono γ (Icc_subset_Icc_right ht.2))
    have hvar_add : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
        eVariationOn γ (Icc 0 b) = eVariationOn γ (Icc 0 a) + eVariationOn γ (Icc a b) := by
      intro a b ha hab hb
      have heq := eVariationOn.Icc_add_Icc (s := univ) γ ha hab (mem_univ a)
      simpa [univ_inter] using heq.symm
    have hp0 : p 0 = 0 := by simp [p]
    have hp1 : p 1 = 1 := by dsimp [p, L]; exact div_self hL_pos.ne'
    have hp_mono : MonotoneOn p (Icc 0 1) := by
      intro a ha b hb hab
      exact div_le_div_of_nonneg_right
        (ENNReal.toReal_mono (hvar_fin b hb) (hvar_mono ha.1 hab hb.2)) hL_nn
    have hdist_le_p : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        dist (γ a) (γ b) ≤ L * (p b - p a) := by
      intro a b ha hb hab
      have h1 : edist (γ a) (γ b) ≤ eVariationOn γ (Icc a b) :=
        eVariationOn.edist_le γ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      have h2 : eVariationOn γ (Icc 0 b) = eVariationOn γ (Icc 0 a) + eVariationOn γ (Icc a b) :=
        hvar_add ha.1 hab hb.2
      have hfin_ab : eVariationOn γ (Icc a b) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (eVariationOn.mono γ (Icc_subset_Icc ha.1 hb.2))
      have htr : (eVariationOn γ (Icc a b)).toReal =
          (eVariationOn γ (Icc 0 b)).toReal - (eVariationOn γ (Icc 0 a)).toReal := by
        have := congrArg ENNReal.toReal h2
        rw [ENNReal.toReal_add (hvar_fin a ha) hfin_ab] at this
        linarith
      calc dist (γ a) (γ b) = (edist (γ a) (γ b)).toReal := (by rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg])
        _ ≤ (eVariationOn γ (Icc a b)).toReal := ENNReal.toReal_mono hfin_ab h1
        _ = L * (p b - p a) := by dsimp [p]; rw [htr]; field_simp [hL_pos.ne']
    have hp_cont : ContinuousOn p (Icc 0 1) := by
      have hv_cont : ContinuousOn (fun t => (eVariationOn γ (Icc 0 t)).toReal) (Icc 0 1) := by
        rw [Metric.continuousOn_iff]
        intro t ht ε hε
        have hright : ∀ η > 0, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, t ≤ u → u - t < δ →
            (eVariationOn γ (Icc 0 u)).toReal - (eVariationOn γ (Icc 0 t)).toReal < η := by
          intro η hη
          by_cases ht1 : t = 1
          · refine ⟨1, zero_lt_one, fun u hu htu _ => by
              have : u = 1 := le_antisymm hu.2 (ht1 ▸ htu)
              rw [this, ht1, sub_self]; exact hη⟩
          · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
            have hvt1_fin : eVariationOn γ (Icc t 1) ≠ ⊤ :=
              ne_top_of_le_ne_top hfin (eVariationOn.mono γ (Icc_subset_Icc ht.1 le_rfl))
            by_cases hv0 : (eVariationOn γ (Icc t 1)).toReal = 0
            · refine ⟨1, zero_lt_one, fun u hu htu _ => ?_⟩
              have hle : eVariationOn γ (Icc t u) ≤ eVariationOn γ (Icc t 1) :=
                eVariationOn.mono γ (Icc_subset_Icc_right hu.2)
              have htr : (eVariationOn γ (Icc t u)).toReal ≤ 0 :=
                (ENNReal.toReal_mono hvt1_fin hle).trans_eq hv0
              have heq := congrArg ENNReal.toReal (hvar_add ht.1 htu hu.2)
              rw [ENNReal.toReal_add (hvar_fin t ht) (ne_top_of_le_ne_top hvt1_fin hle)] at heq
              linarith
            · have hvpos : 0 < (eVariationOn γ (Icc t 1)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv0)
              have hlt : ENNReal.ofReal ((eVariationOn γ (Icc t 1)).toReal - η / 2) < eVariationOn γ (Icc t 1) := by
                conv_rhs => rw [← ENNReal.ofReal_toReal hvt1_fin]
                exact (ENNReal.ofReal_lt_ofReal_iff hvpos).mpr (by linarith)
              obtain ⟨⟨n, ⟨s, hs_mono, hs_mem⟩⟩, hsn⟩ := lt_iSup_iff.mp hlt
              have hsn_real : (eVariationOn γ (Icc t 1)).toReal - η / 2 <
                  ∑ i ∈ Finset.range n, dist (γ (s (i + 1))) (γ (s i)) := by
                have hsum_eq : ∑ i ∈ Finset.range n, edist (γ (s (i + 1))) (γ (s i)) =
                    ENNReal.ofReal (∑ i ∈ Finset.range n, dist (γ (s (i + 1))) (γ (s i))) := by
                  simp_rw [edist_dist]
                  exact (ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg).symm
                rw [hsum_eq] at hsn
                exact lt_of_not_ge fun hle => not_le_of_gt hsn (ENNReal.ofReal_le_ofReal hle)
              have hcont_t := (Metric.continuousWithinAt_iff.mp (hcont t ht)) (η / 2) (half_pos hη)
              obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont_t
              by_cases hall : ∀ i ≤ n, s i = t
              · have : ∑ i ∈ Finset.range n, dist (γ (s (i + 1))) (γ (s i)) = 0 :=
                  Finset.sum_eq_zero fun i hi => by
                    rw [hall (i + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi)),
                        hall i (Nat.le_of_lt (Finset.mem_range.mp hi)), dist_self]
                rw [this] at hsn_real
                refine ⟨1, zero_lt_one, fun u hu htu _ => ?_⟩
                have hle : eVariationOn γ (Icc t u) ≤ eVariationOn γ (Icc t 1) :=
                  eVariationOn.mono γ (Icc_subset_Icc_right hu.2)
                have htr := ENNReal.toReal_mono hvt1_fin hle
                have heq := congrArg ENNReal.toReal (hvar_add ht.1 htu hu.2)
                rw [ENNReal.toReal_add (hvar_fin t ht) (ne_top_of_le_ne_top hvt1_fin hle)] at heq
                linarith
              · push Not at hall
                let k := Nat.find hall
                have hk_le : k ≤ n := (Nat.find_spec hall).1
                have hk_gt : t < s k := lt_of_le_of_ne (hs_mem k).1 (Ne.symm (Nat.find_spec hall).2)
                have hk_prev : ∀ i < k, s i = t := fun i hi => by
                  have h := Nat.find_min hall hi; push Not at h; exact h (hi.le.trans hk_le)
                refine ⟨min δ₁ (s k - t), lt_min hδ₁_pos (sub_pos.mpr hk_gt), fun u hu htu hud => ?_⟩
                have hu_lt_sk : u < s k := by linarith [min_le_right δ₁ (s k - t)]
                have hu_dist : dist (γ u) (γ t) < η / 2 :=
                  hδ₁ hu (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)]; exact hud.trans_le (min_le_left _ _))
                let s' : ℕ → ℝ := fun i => if i < k then u else s i
                have hs'_mono : Monotone s' := by
                  intro i j hij; dsimp [s']; split_ifs with h1 h2 h2
                  · exact le_rfl
                  · exact hu_lt_sk.le.trans (hs_mono (by omega))
                  · omega
                  · exact hs_mono hij
                have hs'_mem : ∀ i, s' i ∈ Icc u 1 := fun i => by
                  dsimp [s']; split_ifs with hi
                  · exact ⟨le_rfl, hu.2⟩
                  · exact ⟨hu_lt_sk.le.trans (hs_mono (by omega)), (hs_mem i).2⟩
                have hsum_le : ∑ i ∈ Finset.range n, dist (γ (s' (i + 1))) (γ (s' i)) ≤
                    (eVariationOn γ (Icc u 1)).toReal := by
                  have he : ∑ i ∈ Finset.range n, edist (γ (s' (i + 1))) (γ (s' i)) ≤ eVariationOn γ (Icc u 1) := by
                    rw [Finset.range_eq_Ico]
                    exact eVariationOn.sum_le_of_monotoneOn_Icc (hs'_mono.monotoneOn _) (fun i _ => hs'_mem i)
                  have hvu1_fin : eVariationOn γ (Icc u 1) ≠ ⊤ :=
                    ne_top_of_le_ne_top hfin (eVariationOn.mono γ (Icc_subset_Icc hu.1 le_rfl))
                  have htr := ENNReal.toReal_mono hvu1_fin he
                  have hs_eq : (∑ i ∈ Finset.range n, edist (γ (s' (i + 1))) (γ (s' i))).toReal =
                      ∑ i ∈ Finset.range n, dist (γ (s' (i + 1))) (γ (s' i)) := by
                    simp_rw [edist_dist]
                    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg,
                      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => dist_nonneg)]
                  rwa [hs_eq] at htr
                have hsum_diff : ∑ i ∈ Finset.range n, dist (γ (s (i + 1))) (γ (s i)) - η / 2 ≤
                    ∑ i ∈ Finset.range n, dist (γ (s' (i + 1))) (γ (s' i)) := by
                  by_cases hk0 : k = 0
                  · have : ∀ i, s' i = s i := fun i => by simp [s', hk0]
                    simp_rw [this]; linarith
                  · have hk1_lt : k - 1 < n := by omega
                    have hcongr : ∀ i ∈ Finset.range n, i ≠ k - 1 →
                        dist (γ (s (i + 1))) (γ (s i)) = dist (γ (s' (i + 1))) (γ (s' i)) := by
                      intro i _ hne
                      by_cases hi : i + 1 < k
                      · simp [s', hi, show i < k by omega, hk_prev (i + 1) hi, hk_prev i (by omega)]
                      · have : ¬(i < k) := by omega
                        simp [s', hi, this]
                    have hsub : ∑ i ∈ Finset.range n, dist (γ (s (i + 1))) (γ (s i)) -
                        ∑ i ∈ Finset.range n, dist (γ (s' (i + 1))) (γ (s' i)) =
                        dist (γ (s k)) (γ (s (k - 1))) - dist (γ (s' k)) (γ (s' (k - 1))) := by
                      rw [← Finset.sum_sub_distrib,
                        Finset.sum_eq_single (k - 1)
                          (fun i hi hne => by rw [hcongr i hi hne, sub_self])
                          (fun h => absurd (Finset.mem_range.mpr hk1_lt) h)]
                      simp [show k - 1 + 1 = k by omega]
                    have hterm : dist (γ (s k)) (γ (s (k - 1))) - dist (γ (s' k)) (γ (s' (k - 1))) ≤
                        dist (γ u) (γ t) := by
                      have hsk : s' k = s k := by simp [s']
                      have hsp : s' (k - 1) = u := by simp [s', show k - 1 < k by omega]
                      have hst : s (k - 1) = t := hk_prev (k - 1) (by omega)
                      rw [hsk, hsp, hst]
                      linarith [dist_triangle (γ (s k)) (γ u) (γ t)]
                    linarith
                have hadd_tu : (eVariationOn γ (Icc t 1)).toReal =
                    (eVariationOn γ (Icc t u)).toReal + (eVariationOn γ (Icc u 1)).toReal := by
                  have h1 := eVariationOn.Icc_add_Icc γ (s := univ) htu hu.2 (mem_univ u)
                  simp only [univ_inter] at h1
                  have h2 := congrArg ENNReal.toReal h1.symm
                  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hvt1_fin (eVariationOn.mono γ (Icc_subset_Icc_right hu.2)))
                    (ne_top_of_le_ne_top hvt1_fin (eVariationOn.mono γ (Icc_subset_Icc_left htu)))] at h2
                  exact h2
                have hadd_0u : (eVariationOn γ (Icc 0 u)).toReal - (eVariationOn γ (Icc 0 t)).toReal =
                    (eVariationOn γ (Icc t u)).toReal := by
                  have h2 := congrArg ENNReal.toReal (hvar_add ht.1 htu hu.2)
                  rw [ENNReal.toReal_add (hvar_fin t ht)
                    (ne_top_of_le_ne_top hfin (eVariationOn.mono γ (Icc_subset_Icc ht.1 hu.2)))] at h2
                  linarith
                linarith
        have hleft : ∀ η > 0, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, u ≤ t → t - u < δ →
            (eVariationOn γ (Icc 0 t)).toReal - (eVariationOn γ (Icc 0 u)).toReal < η := by
          intro η hη
          by_cases hv0 : (eVariationOn γ (Icc 0 t)).toReal = 0
          · refine ⟨1, zero_lt_one, fun u hu hut _ => ?_⟩
            have hle := ENNReal.toReal_mono (hvar_fin t ht) (hvar_mono hu.1 hut ht.2)
            linarith [ENNReal.toReal_nonneg (a := eVariationOn γ (Icc 0 u))]
          · have hvpos : 0 < (eVariationOn γ (Icc 0 t)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv0)
            have hlt : ENNReal.ofReal ((eVariationOn γ (Icc 0 t)).toReal - η / 2) < eVariationOn γ (Icc 0 t) := by
              conv_rhs => rw [← ENNReal.ofReal_toReal (hvar_fin t ht)]
              exact (ENNReal.ofReal_lt_ofReal_iff hvpos).mpr (by linarith)
            obtain ⟨⟨n, ⟨s, hs_mono, hs_mem⟩⟩, hsn⟩ := lt_iSup_iff.mp hlt
            have hsn_real : (eVariationOn γ (Icc 0 t)).toReal - η / 2 <
                ∑ i ∈ Finset.range n, dist (γ (s (i + 1))) (γ (s i)) := by
              have hsum_eq : ∑ i ∈ Finset.range n, edist (γ (s (i + 1))) (γ (s i)) =
                  ENNReal.ofReal (∑ i ∈ Finset.range n, dist (γ (s (i + 1))) (γ (s i))) := by
                simp_rw [edist_dist]
                exact (ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg).symm
              rw [hsum_eq] at hsn
              exact lt_of_not_ge fun hle => not_le_of_gt hsn (ENNReal.ofReal_le_ofReal hle)
            obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := (Metric.continuousWithinAt_iff.mp (hcont t ht)) (η / 2) (half_pos hη)
            by_cases hall : ∀ i ≤ n, s i = t
            · have : ∑ i ∈ Finset.range n, dist (γ (s (i + 1))) (γ (s i)) = 0 :=
                Finset.sum_eq_zero fun i hi => by
                  rw [hall (i + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi)),
                      hall i (Nat.le_of_lt (Finset.mem_range.mp hi)), dist_self]
              rw [this] at hsn_real
              refine ⟨1, zero_lt_one, fun u _ _ _ => by linarith [ENNReal.toReal_nonneg (a := eVariationOn γ (Icc 0 u))]⟩
            · -- Wait: pick the largest index `k ≤ n` with `s k < t`!
              let S := (Finset.range (n + 1)).filter fun i => s i < t
              have hS_ne : S.Nonempty := by
                push Not at hall; obtain ⟨i, hi, hne⟩ := hall
                exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), lt_of_le_of_ne (hs_mem i).2 hne⟩⟩
              let k := S.max' hS_ne
              have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
              have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
              have hk_lt : s k < t := hk_mem.2
              have hk_after : ∀ i, k < i → i ≤ n → s i = t := fun i hki hin => by
                by_contra hne
                have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), lt_of_le_of_ne (hs_mem i).2 hne⟩
                exact absurd (Finset.le_max' S i hiS) (not_le.mpr hki)
              refine ⟨min δ₁ (t - s k), lt_min hδ₁_pos (sub_pos.mpr hk_lt), fun u hu hut hud => ?_⟩
              have hsk_lt_u : s k < u := by linarith [min_le_right δ₁ (t - s k)]
              have hu_dist : dist (γ t) (γ u) < η / 2 := by
                rw [dist_comm]
                exact hδ₁ hu (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hut)]; linarith [min_le_left δ₁ (t - s k)])
              let s' : ℕ → ℝ := fun i => if i ≤ k then s i else u
              have hs'_mono : Monotone s' := by
                intro i j hij; dsimp [s']; split_ifs with h1 h2 h2
                · exact hs_mono hij
                · exact (hs_mono h1).trans hsk_lt_u.le
                · omega
                · exact le_rfl
              have hs'_mem : ∀ i, s' i ∈ Icc 0 u := fun i => by
                dsimp [s']; split_ifs with hi
                · exact ⟨(hs_mem i).1, (hs_mono hi).trans hsk_lt_u.le⟩
                · exact ⟨hu.1, le_rfl⟩
              have hsum_le : ∑ i ∈ Finset.range n, dist (γ (s' (i + 1))) (γ (s' i)) ≤
                  (eVariationOn γ (Icc 0 u)).toReal := by
                have he : ∑ i ∈ Finset.range n, edist (γ (s' (i + 1))) (γ (s' i)) ≤ eVariationOn γ (Icc 0 u) := by
                  rw [Finset.range_eq_Ico]
                  exact eVariationOn.sum_le_of_monotoneOn_Icc (hs'_mono.monotoneOn _) (fun i _ => hs'_mem i)
                have htr := ENNReal.toReal_mono (hvar_fin u hu) he
                have hs_eq : (∑ i ∈ Finset.range n, edist (γ (s' (i + 1))) (γ (s' i))).toReal =
                    ∑ i ∈ Finset.range n, dist (γ (s' (i + 1))) (γ (s' i)) := by
                  simp_rw [edist_dist]
                  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg,
                    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => dist_nonneg)]
                rwa [hs_eq] at htr
              have hsum_diff : ∑ i ∈ Finset.range n, dist (γ (s (i + 1))) (γ (s i)) - η / 2 ≤
                  ∑ i ∈ Finset.range n, dist (γ (s' (i + 1))) (γ (s' i)) := by
                by_cases hkn : k = n
                · have : ∀ i ∈ Finset.range n, s' i = s i ∧ s' (i + 1) = s (i + 1) := fun i hi => by
                    have := Finset.mem_range.mp hi; simp [s', show i ≤ k by omega, show i + 1 ≤ k by omega]
                  have heq_s : ∑ i ∈ Finset.range n, dist (γ (s' (i + 1))) (γ (s' i)) =
                      ∑ i ∈ Finset.range n, dist (γ (s (i + 1))) (γ (s i)) :=
                    Finset.sum_congr rfl fun i hi => by rw [(this i hi).1, (this i hi).2]
                  linarith
                · have hk_lt_n : k < n := lt_of_le_of_ne hk_le hkn
                  have hcongr : ∀ i ∈ Finset.range n, i ≠ k →
                      dist (γ (s (i + 1))) (γ (s i)) = dist (γ (s' (i + 1))) (γ (s' i)) := by
                    intro i hi hne
                    by_cases hi1 : i + 1 ≤ k
                    · simp [s', hi1, show i ≤ k by omega]
                    · have hgt : k < i := by omega
                      have h1 := hk_after i hgt (by have := Finset.mem_range.mp hi; omega)
                      have h2 := hk_after (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega)
                      simp [s', hi1, show ¬(i ≤ k) by omega, h1, h2]
                  have hsub : ∑ i ∈ Finset.range n, dist (γ (s (i + 1))) (γ (s i)) -
                      ∑ i ∈ Finset.range n, dist (γ (s' (i + 1))) (γ (s' i)) =
                      dist (γ (s (k + 1))) (γ (s k)) - dist (γ (s' (k + 1))) (γ (s' k)) := by
                    rw [← Finset.sum_sub_distrib,
                      Finset.sum_eq_single k
                        (fun i hi hne => by rw [hcongr i hi hne, sub_self])
                        (fun h => absurd (Finset.mem_range.mpr hk_lt_n) h)]
                  have hterm : dist (γ (s (k + 1))) (γ (s k)) - dist (γ (s' (k + 1))) (γ (s' k)) ≤
                      dist (γ t) (γ u) := by
                    have hs1 : s (k + 1) = t := hk_after (k + 1) (Nat.lt_succ_self k) (by omega)
                    have hs'1 : s' (k + 1) = u := by simp [s']
                    have hs'k : s' k = s k := by simp [s']
                    rw [hs1, hs'1, hs'k]
                    linarith [dist_triangle (γ t) (γ u) (γ (s k))]
                  linarith
              linarith
        obtain ⟨δR, hδR_pos, hδR⟩ := hright ε hε
        obtain ⟨δL, hδL_pos, hδL⟩ := hleft ε hε
        refine ⟨min δR δL, lt_min hδR_pos hδL_pos, fun u hu hud => ?_⟩
        rw [Real.dist_eq] at hud ⊢
        rcases le_total t u with htu | hut
        · have hge : 0 ≤ (eVariationOn γ (Icc 0 u)).toReal - (eVariationOn γ (Icc 0 t)).toReal :=
            sub_nonneg.mpr (ENNReal.toReal_mono (hvar_fin u hu) (hvar_mono ht.1 htu hu.2))
          rw [abs_of_nonneg hge]
          exact hδR u hu htu (by rw [abs_of_nonneg (sub_nonneg.mpr htu)] at hud; exact hud.trans_le (min_le_left _ _))
        · have hle : (eVariationOn γ (Icc 0 u)).toReal - (eVariationOn γ (Icc 0 t)).toReal ≤ 0 :=
            sub_nonpos.mpr (ENNReal.toReal_mono (hvar_fin t ht) (hvar_mono hu.1 hut ht.2))
          rw [abs_of_nonpos hle]
          linarith [hδL u hu hut (by rw [abs_of_nonpos (sub_nonpos.mpr hut)] at hud; linarith [min_le_right δR δL])]
      exact hv_cont.div_const L
    have hsurj : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, p t = s := by
      intro s hs
      exact intermediate_value_Icc zero_le_one hp_cont (by rwa [hp0, hp1])
    choose q hq_mem hq_eq using fun s : ↥(Icc (0 : ℝ) 1) => hsurj s.val s.property
    let γr : ℝ → X := fun s => if h : s ∈ Icc (0 : ℝ) 1 then γ (q ⟨s, h⟩) else γ 0
    have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γr s) (γr t) ≤ L * |t - s| := by
      intro s hs t ht
      simp only [γr, dif_pos hs, dif_pos ht]
      rcases le_total (q ⟨s, hs⟩) (q ⟨t, ht⟩) with hle | hle
      · have := hdist_le_p (hq_mem ⟨s, hs⟩) (hq_mem ⟨t, ht⟩) hle
        rw [hq_eq, hq_eq] at this
        exact this.trans (by nlinarith [le_abs_self (t - s)])
      · have := hdist_le_p (hq_mem ⟨t, ht⟩) (hq_mem ⟨s, hs⟩) hle
        rw [hq_eq, hq_eq, dist_comm] at this
        rw [abs_sub_comm]
        exact this.trans (by nlinarith [le_abs_self (s - t)])
    have hγr_cont : ContinuousOn γr (Icc 0 1) := by
      refine LipschitzOnWith.continuousOn (K := ⟨L, hL_nn⟩) fun s hs t ht => ?_
      rw [edist_dist, edist_dist]
      calc ENNReal.ofReal (dist (γr s) (γr t))
          ≤ ENNReal.ofReal (L * |t - s|) := ENNReal.ofReal_le_ofReal (hlip s hs t ht)
        _ = ENNReal.ofReal L * ENNReal.ofReal (dist s t) := by
            rw [Real.dist_eq, abs_sub_comm, ENNReal.ofReal_mul hL_nn]
        _ = (NNReal.mk L hL_nn : ℝ≥0∞) * ENNReal.ofReal (dist s t) := by
            rw [ENNReal.ofReal_eq_coe_nnreal hL_nn]
    have h0 : γr 0 = γ 0 := by
      have := hdist_le_p (left_mem_Icc.mpr zero_le_one) (hq_mem ⟨0, left_mem_Icc.mpr zero_le_one⟩)
        (hq_mem ⟨0, left_mem_Icc.mpr zero_le_one⟩).1
      rw [hp0, hq_eq] at this
      simp only [γr, dif_pos (left_mem_Icc.mpr zero_le_one)]
      exact (dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)).symm
    have h1 : γr 1 = γ 1 := by
      have := hdist_le_p (hq_mem ⟨1, right_mem_Icc.mpr zero_le_one⟩) (right_mem_Icc.mpr zero_le_one)
        (hq_mem ⟨1, right_mem_Icc.mpr zero_le_one⟩).2
      rw [hp1, hq_eq] at this
      simp only [γr, dif_pos (right_mem_Icc.mpr zero_le_one)]
      exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
    have hvar : eVariationOn γr (Icc 0 1) ≤ ENNReal.ofReal L := by
      refine iSup_le ?_
      rintro ⟨n, ⟨u, hu_mono, hu_mem⟩⟩
      calc ∑ i ∈ Finset.range n, edist (γr (u (i + 1))) (γr (u i))
          ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (L * (u (i + 1) - u i)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [edist_dist]
            refine ENNReal.ofReal_le_ofReal ?_
            have h := hlip (u (i + 1)) (hu_mem (i + 1)) (u i) (hu_mem i)
            rw [abs_of_nonpos (sub_nonpos.mpr (hu_mono (Nat.le_succ i)))] at h
            linarith
        _ = ENNReal.ofReal (∑ i ∈ Finset.range n, L * (u (i + 1) - u i)) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hL_nn (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))).symm
        _ = ENNReal.ofReal (L * (u n - u 0)) := by
            congr 1; rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => u i) n]
        _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal (by nlinarith [(hu_mem 0).1, (hu_mem n).2])
    refine ⟨γr, hγr_cont, h0, h1, ?_, hlip, hvar⟩
    rintro _ ⟨s, hs, rfl⟩; simp only [γr, dif_pos hs]; exact ⟨q ⟨s, hs⟩, hq_mem ⟨s, hs⟩, rfl⟩

end FillingArea.Minimizers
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

namespace FillingArea.MinimizerVel

variable {N : ℕ}

/-- Existence of a constant-speed minimizing curve `σ` from `x` to `y` in compact `M`,
given `intrinsicDist M x y ≠ ⊤`. -/
lemma exists_minimizing_curve {M : Set (EuclideanSpace ℝ (Fin N))} (hM : IsCompact M)
    {x y : EuclideanSpace ℝ (Fin N)} (hfin : intrinsicDist M x y ≠ ⊤)
    (hreparam : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin N)},
      ContinuousOn γ (Icc 0 1) → eVariationOn γ (Icc 0 1) ≠ ⊤ →
      ∃ γr : ℝ → EuclideanSpace ℝ (Fin N), ContinuousOn γr (Icc 0 1) ∧ γr 0 = γ 0 ∧ γr 1 = γ 1 ∧
        γr '' Icc 0 1 ⊆ γ '' Icc 0 1 ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γr s) (γr t) ≤ (eVariationOn γ (Icc 0 1)).toReal * |t - s|) ∧
        eVariationOn γr (Icc 0 1) ≤ ENNReal.ofReal (eVariationOn γ (Icc 0 1)).toReal)
    (haa : ∀ {γ : ℕ → ℝ → EuclideanSpace ℝ (Fin N)} {L : ℝ}, 0 ≤ L →
      (∀ k, MapsTo (γ k) (Icc 0 1) M) →
      (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ k s) (γ k t) ≤ L * |t - s|) →
      ∃ (sub : ℕ → ℕ) (σ : ℝ → EuclideanSpace ℝ (Fin N)), StrictMono sub ∧ ContinuousOn σ (Icc 0 1) ∧
        MapsTo σ (Icc 0 1) M ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (σ s) (σ t) ≤ L * |t - s|) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => γ (sub k) t) atTop (𝓝 (σ t)))
    (hlsc : ∀ {γ : ℕ → ℝ → EuclideanSpace ℝ (Fin N)} {σ : ℝ → EuclideanSpace ℝ (Fin N)} {C : ℝ≥0∞},
      (∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => γ k t) atTop (𝓝 (σ t))) →
      (∀ k, eVariationOn (γ k) (Icc 0 1) ≤ C) → eVariationOn σ (Icc 0 1) ≤ C) :
    let L := (intrinsicDist M x y).toReal
    ∃ σ : ℝ → EuclideanSpace ℝ (Fin N), ContinuousOn σ (Icc 0 1) ∧ MapsTo σ (Icc 0 1) M ∧
      σ 0 = x ∧ σ 1 = y ∧
      eVariationOn σ (Icc 0 1) = intrinsicDist M x y ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (σ s) (σ t) ≤ L * |t - s|) := by
  intro L
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hex_k : ∀ k : ℕ, ∃ γ : ℝ → EuclideanSpace ℝ (Fin N),
      ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) M ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ (L + 1 / ((k : ℝ) + 1)) * |t - s|) ∧
      eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (L + 1 / ((k : ℝ) + 1)) := by
    intro k
    have hlt : intrinsicDist M x y < intrinsicDist M x y + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨γ0, h10, h00, hm0, hc0, hv0⟩ := by
      unfold intrinsicDist at hlt
      simpa [iInf_lt_iff] using hlt
    have hv0_fin : eVariationOn γ0 (Icc 0 1) ≠ ⊤ :=
      ne_top_of_lt (hv0.trans_le (le_of_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, ENNReal.ofReal_lt_top⟩)))
    obtain ⟨γr, hcr, h0r, h1r, hsubr, hlipr, hvr⟩ := hreparam hc0 hv0_fin
    have htr : (eVariationOn γ0 (Icc 0 1)).toReal ≤ L + 1 / ((k : ℝ) + 1) := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hv0.le
      rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h1
      simpa [one_div] using h1
    refine ⟨γr, hcr, fun t ht => hm0.image_subset (hsubr ⟨t, ht, rfl⟩), h0r.trans h00, h1r.trans h10,
      fun s hs t ht => (hlipr s hs t ht).trans (mul_le_mul_of_nonneg_right htr (abs_nonneg _)),
      hvr.trans (ENNReal.ofReal_le_ofReal htr)⟩
  choose γ hγc hγm hγ0 hγ1 hγlip hγvar using hex_k
  obtain ⟨sub, σ, hsub_mono, hσc, hσm, hσlip1, hσlim⟩ := haa (L := L + 1) (by linarith) hγm
    (fun k s hs t ht => (hγlip k s hs t ht).trans (mul_le_mul_of_nonneg_right
      (by linarith [show (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 by rw [div_le_one (by positivity)]; linarith])
      (abs_nonneg _)))
  have hσ0 : σ 0 = x := tendsto_nhds_unique (hσlim 0 (left_mem_Icc.mpr zero_le_one))
    (by simp_rw [hγ0]; exact tendsto_const_nhds)
  have hσ1 : σ 1 = y := tendsto_nhds_unique (hσlim 1 (right_mem_Icc.mpr zero_le_one))
    (by simp_rw [hγ1]; exact tendsto_const_nhds)
  have hσlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (σ s) (σ t) ≤ L * |t - s| := by
    intro s hs t ht
    have hlim_rhs : Tendsto (fun k => (L + 1 / ((sub k : ℝ) + 1)) * |t - s|) atTop (𝓝 (L * |t - s|)) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((sub k : ℝ) + 1)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).comp
          hsub_mono.tendsto_atTop |>.congr fun k => by simp [Nat.cast_add]
      simpa using (tendsto_const_nhds.add h0).mul_const |t - s|
    exact le_of_tendsto_of_tendsto ((hσlim s hs).dist (hσlim t ht)) hlim_rhs
      (Eventually.of_forall fun k => hγlip (sub k) s hs t ht)
  have hvar_le : eVariationOn σ (Icc 0 1) ≤ intrinsicDist M x y := by
    have hvar_le_k : ∀ k : ℕ, eVariationOn σ (Icc 0 1) ≤ ENNReal.ofReal (L + 1 / ((k : ℝ) + 1)) := by
      intro k
      refine hlsc (γ := fun m => γ (sub (m + k))) (fun t ht => (hσlim t ht).comp (tendsto_add_atTop_nat k)) ?_
      intro m
      refine (hγvar (sub (m + k))).trans (ENNReal.ofReal_le_ofReal ?_)
      have hge : k ≤ sub (m + k) := le_trans (Nat.le_add_left k m) (hsub_mono.id_le (m + k))
      have : (1 : ℝ) / ((sub (m + k) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hge 1)
      linarith
    have hlim_rhs : Tendsto (fun k : ℕ => ENNReal.ofReal (L + 1 / ((k : ℝ) + 1))) atTop (𝓝 (ENNReal.ofReal L)) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun k => by simp [Nat.cast_add]
      simpa using tendsto_const_nhds.add h0
    have := ge_of_tendsto hlim_rhs (Eventually.of_forall hvar_le_k)
    rwa [ENNReal.ofReal_toReal hfin] at this
  have hvar_ge : intrinsicDist M x y ≤ eVariationOn σ (Icc 0 1) :=
    iInf_le_of_le σ (iInf_le_of_le hσc (iInf_le_of_le hσm (iInf_le_of_le hσ0 (iInf_le_of_le hσ1 le_rfl))))
  exact ⟨σ, hσc, hσm, hσ0, hσ1, le_antisymm hvar_le hvar_ge, hσlip⟩

/-- Along any constant-speed minimizing curve `σ` from `x` to `y` of length `L = d_M(x, y)`,
`d_M(σ t, y) = L * (1 - t)` and `d_M(x, σ t) = L * t` for all `t ∈ [0, 1]`. -/
lemma dist_along_minimizer {M : Set (EuclideanSpace ℝ (Fin N))}
    {x y : EuclideanSpace ℝ (Fin N)} {σ : ℝ → EuclideanSpace ℝ (Fin N)}
    (_hfin : intrinsicDist M x y ≠ ⊤)
    (hcont : ContinuousOn σ (Icc 0 1)) (hmaps : MapsTo σ (Icc 0 1) M)
    (h0 : σ 0 = x) (h1 : σ 1 = y)
    (_hvar : eVariationOn σ (Icc 0 1) = intrinsicDist M x y)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (σ s) (σ t) ≤ (intrinsicDist M x y).toReal * |t - s|)
    (htri : ∀ a b c : EuclideanSpace ℝ (Fin N), intrinsicDist M a c ≤ intrinsicDist M a b + intrinsicDist M b c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (intrinsicDist M (σ t) y).toReal = (intrinsicDist M x y).toReal * (1 - t) ∧
    (intrinsicDist M x (σ t)).toReal = (intrinsicDist M x y).toReal * t := by
  set L := (intrinsicDist M x y).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hsub_le : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      intrinsicDist M (σ a) (σ b) ≤ ENNReal.ofReal (L * (b - a)) := by
    intro a b ha hb hab
    let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun s => σ ((1 - s) * a + s * b)
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * a + s * b ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨by nlinarith [ha.1, hb.1, hs.1, hs.2], by nlinarith [ha.2, hb.2, hs.1, hs.2]⟩
    have hγc : ContinuousOn γ (Icc 0 1) :=
      hcont.comp (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
        (continuousOn_id.mul continuousOn_const)) hmem
    have hγm : MapsTo γ (Icc 0 1) M := fun s hs => hmaps (hmem s hs)
    have hγ0 : γ 0 = σ a := by simp [γ]
    have hγ1 : γ 1 = σ b := by simp [γ]
    have hγv : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (L * (b - a)) := by
      refine iSup_le ?_
      rintro ⟨n, ⟨u, hu_mono, hu_mem⟩⟩
      calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
          ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (L * (b - a) * (u (i + 1) - u i)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
            have h := hlip _ (hmem _ (hu_mem (i + 1))) _ (hmem _ (hu_mem i))
            have hdiff : ((1 - u i) * a + u i * b) - ((1 - u (i + 1)) * a + u (i + 1) * b) =
                -(b - a) * (u (i + 1) - u i) := by ring
            rw [hdiff, abs_of_nonpos (by nlinarith [hu_mono (Nat.le_succ i)])] at h
            linarith
        _ = ENNReal.ofReal (∑ i ∈ Finset.range n, L * (b - a) * (u (i + 1) - u i)) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ =>
              mul_nonneg (mul_nonneg hL_nn (sub_nonneg.mpr hab)) (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))).symm
        _ = ENNReal.ofReal (L * (b - a) * (u n - u 0)) := by
            congr 1; rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => u i) n]
        _ ≤ ENNReal.ofReal (L * (b - a)) := ENNReal.ofReal_le_ofReal (by
            nlinarith [mul_nonneg hL_nn (sub_nonneg.mpr hab), (hu_mem 0).1, (hu_mem n).2])
    exact iInf_le_of_le γ (iInf_le_of_le hγc (iInf_le_of_le hγm (iInf_le_of_le hγ0 (iInf_le_of_le hγ1 hγv))))
  have hle1 : intrinsicDist M (σ t) y ≤ ENNReal.ofReal (L * (1 - t)) := by
    rw [← h1]; exact hsub_le ht (right_mem_Icc.mpr zero_le_one) ht.2
  have hle2 : intrinsicDist M x (σ t) ≤ ENNReal.ofReal (L * t) := by
    rw [← h0]; simpa using hsub_le (left_mem_Icc.mpr zero_le_one) ht ht.1
  have hr1 : (intrinsicDist M (σ t) y).toReal ≤ L * (1 - t) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1
    rwa [ENNReal.toReal_ofReal (mul_nonneg hL_nn (sub_nonneg.mpr ht.2))] at this
  have hr2 : (intrinsicDist M x (σ t)).toReal ≤ L * t := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle2
    rwa [ENNReal.toReal_ofReal (mul_nonneg hL_nn ht.1)] at this
  have hsum : L ≤ (intrinsicDist M x (σ t)).toReal + (intrinsicDist M (σ t) y).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle2, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle1⟩)
      (htri x (σ t) y)
    rwa [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle2)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle1)] at this
  exact ⟨by linarith, by linarith⟩

/-- Key 6-line Cauchy–Schwarz lemma: at an interior chart point `u ∈ W ∩ {u 1 > 0}` where
`f_p(v) = (intrinsicDist M (φ v) p).toReal` is differentiable with `φ u ≠ p`,
if `g : Plane → ℝ` is the Riemannian gradient of `f_p ∘ φ` at `u` (i.e. `⟨Dφ g, Dφ v⟩ = df(v)`),
and `σ` is a constant-speed minimizing curve from `φ u` to `p` of length `L = f_p(u) > 0`,
with local chart lift `c(t)` (`φ (c t) = σ t` near `0`), then:
1. `‖Dφ u g‖ = 1`
2. `HasDerivWithinAt c (-(L • g)) (Ici 0) 0`! -/
theorem hasDerivWithinAt_minimizer
    {M : Set (EuclideanSpace ℝ (Fin N))} {W : Set Plane}
    {φ : Plane → EuclideanSpace ℝ (Fin N)}
    (hchart : IsChart M W φ)
    {u : Plane} (huW : u ∈ W) (hu_int : 0 < u 1)
    {p : EuclideanSpace ℝ (Fin N)} (hfin : intrinsicDist M (φ u) p ≠ ⊤)
    (hpos : 0 < (intrinsicDist M (φ u) p).toReal)
    {g : Plane}
    (hg_def : ∀ v : Plane, inner ℝ (fderiv ℝ φ u g) (fderiv ℝ φ u v) =
      fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u v)
    (hf_diff : DifferentiableAt ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u)
    {σ : ℝ → EuclideanSpace ℝ (Fin N)} {c : ℝ → Plane}
    (hdist_t : ∀ t ∈ Icc (0 : ℝ) 1,
      (intrinsicDist M (σ t) p).toReal = (intrinsicDist M (φ u) p).toReal * (1 - t))
    (hσ_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (σ s) (σ t) ≤ (intrinsicDist M (φ u) p).toReal * |t - s|)
    (hσ0 : σ 0 = φ u) (hc0 : c 0 = u)
    (hc_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ W ∧ 0 < (c t) 1 ∧ φ (c t) = σ t)
    (hc_cont : Tendsto c (𝓝[>] 0) (𝓝 u))
    (hlow : ∃ c0 : ℝ, 0 < c0 ∧ ∀ v : Plane, c0 * ‖v‖ ≤ ‖fderiv ℝ φ u v‖)
    (hseg_le : ∀ {a b : Plane}, (∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ W ∩ upperHalf) →
      ∀ {C : ℝ}, 0 ≤ C → (∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ φ ((1 - t) • a + t • b)‖ ≤ C) →
      intrinsicDist M (φ a) (φ b) ≤ ENNReal.ofReal (C * ‖b - a‖))
    (htri : ∀ a b z : EuclideanSpace ℝ (Fin N), intrinsicDist M a z ≤ intrinsicDist M a b + intrinsicDist M b z)
    (hcomm : ∀ a b : EuclideanSpace ℝ (Fin N), intrinsicDist M a b = intrinsicDist M b a) :
    ‖fderiv ℝ φ u g‖ = 1 ∧ HasDerivWithinAt c (-((intrinsicDist M (φ u) p).toReal • g)) (Ici 0) 0 := by
  set L := (intrinsicDist M (φ u) p).toReal
  set T := fderiv ℝ φ u
  have hφ_d : DifferentiableAt ℝ φ u := (hchart.2.1.contDiffAt (hchart.1.mem_nhds huW)).differentiableAt (by simp)
  have hφ_fd_c : ContinuousAt (fderiv ℝ φ) u :=
    (hchart.2.1.continuousOn_fderiv_of_isOpen hchart.1 (by simp)).continuousAt (hchart.1.mem_nhds huW)
  obtain ⟨c0, hc0_pos, hc0_lb⟩ := hlow
  have hnorm_le : ‖T g‖ ≤ 1 := by
    have hdir : ∀ v : Plane, |fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u v| ≤ ‖T v‖ := by
      intro v
      refine le_of_forall_pos_le_add fun ε0 hε0 => ?_
      set ε := ε0 / (‖v‖ + 1)
      have hε : 0 < ε := by positivity
      have hopen : W ∩ {w : Plane | 0 < w 1} ∈ 𝓝 u :=
        Filter.inter_mem (hchart.1.mem_nhds huW)
          ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).mem_nhds hu_int)
      have hball : ∃ r > 0, ball u r ⊆ W ∩ {w : Plane | 0 < w 1} ∧
          ∀ w ∈ ball u r, ‖fderiv ℝ φ w - T‖ ≤ ε := by
        have h1 : ∀ᶠ w in 𝓝 u, w ∈ W ∩ {w : Plane | 0 < w 1} ∧ ‖fderiv ℝ φ w - T‖ ≤ ε := by
          filter_upwards [hopen, Metric.tendsto_nhds.mp hφ_fd_c ε hε] with w hw hd
          exact ⟨hw, (by simpa [dist_eq_norm] using hd : ‖fderiv ℝ φ w - T‖ < ε).le⟩
        obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h1
        exact ⟨r, hr, fun w hw => (hsub hw).1, fun w hw => (hsub hw).2⟩
      obtain ⟨r, hr_pos, hr_sub, hr_fd⟩ := hball
      have hlip_s : ∀ᶠ t : ℝ in 𝓝[>] 0,
          |(intrinsicDist M (φ (u + t • v)) p).toReal - (intrinsicDist M (φ u) p).toReal| ≤
            (‖T v‖ + ε * ‖v‖) * t := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < r / (‖v‖ + 1) by positivity))] with t (ht0 : 0 < t) (htr : t < r / (‖v‖ + 1))
        have hmem_t : ∀ s ∈ Icc (0 : ℝ) 1, u + (s * t) • v ∈ ball u r := fun s hs => by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (mul_nonneg hs.1 ht0.le)]
          calc s * t * ‖v‖ ≤ t * ‖v‖ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht0.le hs.2) (norm_nonneg v)
            _ < t * (‖v‖ + 1) := by nlinarith [ht0]
            _ < (r / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_right htr (by positivity)
            _ = r := div_mul_cancel₀ r (by positivity)
        have hseg_v : intrinsicDist M (φ u) (φ (u + t • v)) ≤ ENNReal.ofReal ((‖T v‖ + ε * ‖v‖) * t) := by
          let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun s => φ (u + (s * t) • v)
          have hγc : ContinuousOn γ (Icc 0 1) :=
            hchart.2.1.continuousOn.comp (by fun_prop) fun s hs => (hr_sub (hmem_t s hs)).1
          have hγm : MapsTo γ (Icc 0 1) M := fun s hs => by
            obtain ⟨U, -, hU⟩ := hchart.2.2.2.2.2
            exact (show φ (u + (s * t) • v) ∈ M ∩ U by
              rw [← hU]; exact ⟨_, ⟨(hr_sub (hmem_t s hs)).1, show 0 ≤ (u + (s * t) • v) 1 from le_of_lt (hr_sub (hmem_t s hs)).2⟩, rfl⟩).1
          have hγd : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ φ (u + (s * t) • v) (t • v)‖ ≤ (‖T v‖ + ε * ‖v‖) * t := fun s hs => by
            have hdiff := hr_fd _ (hmem_t s hs)
            calc ‖fderiv ℝ φ (u + (s * t) • v) (t • v)‖
                = t * ‖fderiv ℝ φ (u + (s * t) • v) v‖ := by rw [map_smul, norm_smul, Real.norm_of_nonneg ht0.le]
              _ = t * ‖T v + (fderiv ℝ φ (u + (s * t) • v) - T) v‖ := by congr 2; simp
              _ ≤ t * (‖T v‖ + ‖(fderiv ℝ φ (u + (s * t) • v) - T) v‖) :=
                  mul_le_mul_of_nonneg_left (norm_add_le _ _) ht0.le
              _ ≤ t * (‖T v‖ + ‖fderiv ℝ φ (u + (s * t) • v) - T‖ * ‖v‖) :=
                  mul_le_mul_of_nonneg_left (add_le_add_right (ContinuousLinearMap.le_opNorm _ _) _) ht0.le
              _ ≤ t * (‖T v‖ + ε * ‖v‖) :=
                  mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hdiff (norm_nonneg v)) _) ht0.le
              _ = (‖T v‖ + ε * ‖v‖) * t := by ring
          have hγ_lip : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
              dist (γ a) (γ b) ≤ ((‖T v‖ + ε * ‖v‖) * t) * |b - a| := fun a ha b hb => by
            have hm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := γ) (f' := fun s => fderiv ℝ φ (u + (s * t) • v) (t • v))
              (fun s hs => by
                have hline : HasDerivAt (fun x : ℝ => u + (x * t) • v) (t • v) s := by
                  simpa using (((hasDerivAt_id s).mul_const t).smul_const v).const_add u
                exact ((hchart.2.1.contDiffAt (hchart.1.mem_nhds (hr_sub (hmem_t s hs)).1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hline
                |>.hasDerivWithinAt)
              hγd hb ha
            simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using hm
          have hγv : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal ((‖T v‖ + ε * ‖v‖) * t) := by
            refine iSup_le ?_; rintro ⟨n, ⟨w, hw_mono, hw_mem⟩⟩
            have hC_nn : 0 ≤ (‖T v‖ + ε * ‖v‖) * t := by positivity
            calc ∑ i ∈ Finset.range n, edist (γ (w (i + 1))) (γ (w i))
                ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (((‖T v‖ + ε * ‖v‖) * t) * (w (i + 1) - w i)) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
                  have h := hγ_lip _ (hw_mem (i + 1)) _ (hw_mem i)
                  rw [abs_of_nonpos (sub_nonpos.mpr (hw_mono (Nat.le_succ i)))] at h; linarith
              _ = ENNReal.ofReal (((‖T v‖ + ε * ‖v‖) * t) * (w n - w 0)) := by
                  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hC_nn (sub_nonneg.mpr (hw_mono (Nat.le_succ i)))]
                  congr 1; rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => w i) n]
              _ ≤ ENNReal.ofReal ((‖T v‖ + ε * ‖v‖) * t) :=
                  ENNReal.ofReal_le_ofReal (by nlinarith [hC_nn, (hw_mem 0).1, (hw_mem n).2])
          exact iInf_le_of_le γ (iInf_le_of_le hγc (iInf_le_of_le hγm (iInf_le_of_le (by simp [γ]) (iInf_le_of_le (by simp [γ]) hγv))))
        have hfin_u : intrinsicDist M (φ (u + t • v)) p ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hseg_v, hfin⟩)
            (hcomm (φ (u + t • v)) (φ u) ▸ htri (φ (u + t • v)) (φ u) p)
        have hd1 : (intrinsicDist M (φ (u + t • v)) p).toReal - (intrinsicDist M (φ u) p).toReal ≤ (‖T v‖ + ε * ‖v‖) * t := by
          have hle := (htri (φ (u + t • v)) (φ u) p).trans
            (add_le_add_left (hcomm (φ (u + t • v)) (φ u) ▸ hseg_v) _)
          have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin⟩) hle
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin, ENNReal.toReal_ofReal (by positivity)] at h1; linarith
        have hd2 : (intrinsicDist M (φ u) p).toReal - (intrinsicDist M (φ (u + t • v)) p).toReal ≤ (‖T v‖ + ε * ‖v‖) * t := by
          have hle := (htri (φ u) (φ (u + t • v)) p).trans (add_le_add_left hseg_v _)
          have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin_u⟩) hle
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_u, ENNReal.toReal_ofReal (by positivity)] at h1; linarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hderiv : Tendsto (fun t : ℝ => t⁻¹ * ((intrinsicDist M (φ (u + t • v)) p).toReal - (intrinsicDist M (φ u) p).toReal))
          (𝓝[>] 0) (𝓝 (fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u v)) := by
        have hline : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
        have hf_at : HasFDerivAt (fun w => (intrinsicDist M (φ w) p).toReal)
            (fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u) (u + (0 : ℝ) • v) := by
          simpa using hf_diff.hasFDerivAt
        have hd := (hf_at.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero_right
        simpa [smul_eq_mul] using hd
      have hle_lim : |fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u v| ≤ ‖T v‖ + ε * ‖v‖ :=
        le_of_tendsto hderiv.abs (by
          filter_upwards [hlip_s, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
          rw [abs_mul, abs_of_pos (inv_pos.mpr ht0)]
          calc t⁻¹ * |(intrinsicDist M (φ (u + t • v)) p).toReal - (intrinsicDist M (φ u) p).toReal|
              ≤ t⁻¹ * ((‖T v‖ + ε * ‖v‖) * t) := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr ht0.le)
            _ = ‖T v‖ + ε * ‖v‖ := by field_simp [ht0.ne'])
      have hεv : ε * ‖v‖ ≤ ε0 := by
        dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hsq := hdir g
    rw [← hg_def g, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hsq
    nlinarith [norm_nonneg (T g)]
  have hvel : Tendsto (fun t : ℝ => t⁻¹ • (c t - u)) (𝓝[>] 0) (𝓝 (-(L • g))) := by
    have hsq_zero : Tendsto (fun t : ℝ => ‖T (t⁻¹ • (c t - u) + L • g)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc_bd : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖c t - u‖ ≤ (2 * L / c0) * t := by
        have hlo : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖φ (c t) - φ u - T (c t - u)‖ ≤ (c0 / 2) * ‖c t - u‖ := by
          have := (hφ_d.hasFDerivAt.isLittleO.def (half_pos hc0_pos))
          exact hc_cont.eventually this
        filter_upwards [hc_eq, hlo, self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)] with t ⟨_, _, hφt⟩ hlt (ht0 : 0 < t) (ht1 : t ≤ 1)
        have hσt : ‖φ (c t) - φ u‖ ≤ L * t := by
          rw [hφt, ← hσ0]
          simpa [dist_eq_norm, abs_of_pos ht0] using hσ_lip t ⟨ht0.le, ht1⟩ 0 (left_mem_Icc.mpr zero_le_one)
        have hlb : c0 * ‖c t - u‖ ≤ ‖T (c t - u)‖ := hc0_lb (c t - u)
        have htr : ‖T (c t - u)‖ ≤ ‖φ (c t) - φ u‖ + ‖φ (c t) - φ u - T (c t - u)‖ := by
          have : T (c t - u) = (φ (c t) - φ u) - (φ (c t) - φ u - T (c t - u)) := by abel
          calc ‖T (c t - u)‖ = ‖(φ (c t) - φ u) - (φ (c t) - φ u - T (c t - u))‖ := congrArg norm this
            _ ≤ ‖φ (c t) - φ u‖ + ‖φ (c t) - φ u - T (c t - u)‖ := norm_sub_le _ _
        have hhalf : (c0 / 2) * ‖c t - u‖ ≤ L * t := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hc0_pos]; linarith
      have hterm1 : Tendsto (fun t : ℝ => ‖φ (c t) - φ u - T (c t - u)‖ / t) (𝓝[>] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,
            ‖φ (c t) - φ u - T (c t - u)‖ ≤ (ε * c0 / (4 * L)) * ‖c t - u‖ :=
          hc_cont.eventually (hφ_d.hasFDerivAt.isLittleO.def (by positivity))
        filter_upwards [hsmall, hc_bd, self_mem_nhdsWithin] with t hs hb (ht0 : 0 < t)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) ht0.le)]
        calc ‖φ (c t) - φ u - T (c t - u)‖ / t
            ≤ ((ε * c0 / (4 * L)) * ((2 * L / c0) * t)) / t :=
              div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left hb (by positivity))) ht0.le
          _ = ε / 2 := by field_simp [hpos.ne', hc0_pos.ne', ht0.ne']; ring
          _ < ε := half_lt_self hε
      have hterm2 : Tendsto (fun t : ℝ =>
          ((intrinsicDist M (φ (c t)) p).toReal - (intrinsicDist M (φ u) p).toReal -
            fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u (c t - u)) / t) (𝓝[>] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,
            ‖(intrinsicDist M (φ (c t)) p).toReal - (intrinsicDist M (φ u) p).toReal -
              fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u (c t - u)‖ ≤
              (ε * c0 / (4 * L)) * ‖c t - u‖ :=
          hc_cont.eventually (hf_diff.hasFDerivAt.isLittleO.def (by positivity))
        filter_upwards [hsmall, hc_bd, self_mem_nhdsWithin] with t hs hb (ht0 : 0 < t)
        rw [Real.norm_eq_abs] at hs
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht0]
        calc |(intrinsicDist M (φ (c t)) p).toReal - (intrinsicDist M (φ u) p).toReal -
                fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u (c t - u)| / t
            ≤ ((ε * c0 / (4 * L)) * ((2 * L / c0) * t)) / t :=
              div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left hb (by positivity))) ht0.le
          _ = ε / 2 := by field_simp [hpos.ne', hc0_pos.ne', ht0.ne']; ring
          _ < ε := half_lt_self hε
      let U : ℝ → ℝ := fun t =>
        (L + ‖φ (c t) - φ u - T (c t - u)‖ / t) ^ 2 +
        2 * L * (-L - ((intrinsicDist M (φ (c t)) p).toReal - (intrinsicDist M (φ u) p).toReal -
          fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u (c t - u)) / t) + L ^ 2
      have hU_lim : Tendsto U (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t => (L + ‖φ (c t) - φ u - T (c t - u)‖ / t) ^ 2) (𝓝[>] 0) (𝓝 (L ^ 2)) := by
          simpa using ((tendsto_const_nhds (x := L)).add hterm1).pow 2
        have h2 : Tendsto (fun t => 2 * L * (-L - ((intrinsicDist M (φ (c t)) p).toReal -
            (intrinsicDist M (φ u) p).toReal -
            fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u (c t - u)) / t)) (𝓝[>] 0) (𝓝 (2 * L * (-L))) := by
          simpa using (tendsto_const_nhds (x := 2 * L)).mul ((tendsto_const_nhds (x := (-L))).sub hterm2)
        have h3 := (h1.add h2).add (tendsto_const_nhds (x := L ^ 2))
        have hzero : L ^ 2 + 2 * L * (-L) + L ^ 2 = 0 := by ring
        rwa [hzero] at h3
      refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hU_lim
      filter_upwards [hc_eq, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)] with t ⟨_, _, hφt⟩ (ht0 : 0 < t) (ht1 : t ≤ 1)
      have hσt : ‖φ (c t) - φ u‖ ≤ L * t := by
        rw [hφt, ← hσ0]
        simpa [dist_eq_norm, abs_of_pos ht0] using hσ_lip t ⟨ht0.le, ht1⟩ 0 (left_mem_Icc.mpr zero_le_one)
      have h1 : ‖T (t⁻¹ • (c t - u))‖ ≤ L + ‖φ (c t) - φ u - T (c t - u)‖ / t := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
        have htr : ‖T (c t - u)‖ ≤ ‖φ (c t) - φ u‖ + ‖φ (c t) - φ u - T (c t - u)‖ := by
          have : T (c t - u) = (φ (c t) - φ u) - (φ (c t) - φ u - T (c t - u)) := by abel
          calc ‖T (c t - u)‖ = ‖(φ (c t) - φ u) - (φ (c t) - φ u - T (c t - u))‖ := congrArg norm this
            _ ≤ ‖φ (c t) - φ u‖ + ‖φ (c t) - φ u - T (c t - u)‖ := norm_sub_le _ _
        calc t⁻¹ * ‖T (c t - u)‖ ≤ t⁻¹ * (L * t + ‖φ (c t) - φ u - T (c t - u)‖) :=
              mul_le_mul_of_nonneg_left (htr.trans (add_le_add_left hσt _)) (inv_nonneg.mpr ht0.le)
          _ = L + ‖φ (c t) - φ u - T (c t - u)‖ / t := by field_simp [ht0.ne']
      have h2 : inner ℝ (T g) (T (t⁻¹ • (c t - u))) =
          -L - ((intrinsicDist M (φ (c t)) p).toReal - (intrinsicDist M (φ u) p).toReal -
            fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u (c t - u)) / t := by
        rw [hg_def, map_smul, smul_eq_mul, hφt, hdist_t t ⟨ht0.le, ht1⟩]
        field_simp [ht0.ne']; ring
      rw [map_add T (t⁻¹ • (c t - u)) (L • g), norm_add_sq_real, map_smul T L g,
        norm_smul L (T g), Real.norm_of_nonneg hpos.le, mul_pow,
        real_inner_smul_right, real_inner_comm (T g) (T (t⁻¹ • (c t - u))), h2]
      have hsq1 : ‖T (t⁻¹ • (c t - u))‖ ^ 2 ≤ (L + ‖φ (c t) - φ u - T (c t - u)‖ / t) ^ 2 := by
        nlinarith [norm_nonneg (T (t⁻¹ • (c t - u))), div_nonneg (norm_nonneg (φ (c t) - φ u - T (c t - u))) ht0.le]
      have hsq2 : ‖T g‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (T g)]
      dsimp [U]; nlinarith
    have hnorm_zero : Tendsto (fun t : ℝ => ‖t⁻¹ • (c t - u) - (-(L • g))‖) (𝓝[>] 0) (𝓝 0) := by
      have hT_zero : Tendsto (fun t : ℝ => ‖T (t⁻¹ • (c t - u) + L • g)‖) (𝓝[>] 0) (𝓝 0) := by
        have hsq' : Tendsto (fun t : ℝ => Real.sqrt (‖T (t⁻¹ • (c t - u) + L • g)‖ ^ 2)) (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
        rw [Real.sqrt_zero] at hsq'
        exact hsq'.congr fun t => Real.sqrt_sq (norm_nonneg _)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (by simpa using hT_zero.const_mul c0⁻¹)
      have heq : t⁻¹ • (c t - u) - (-(L • g)) = t⁻¹ • (c t - u) + L • g := sub_neg_eq_add _ _
      rw [heq]
      exact (le_inv_mul_iff₀ hc0_pos).mpr (by
        have h := hc0_lb (t⁻¹ • (c t - u) + L • g)
        simpa only [map_add, map_smul, map_sub] using h)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero
  have hnorm_eq : ‖T g‖ = 1 := by
    have hinner_lim : Tendsto (fun t : ℝ => inner ℝ (T g) (T (t⁻¹ • (c t - u)))) (𝓝[>] 0) (𝓝 (-L * ‖T g‖ ^ 2)) := by
      have := (T.continuous.continuousAt.tendsto.comp hvel)
      have h2 := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := T g)) this
      have heq : inner ℝ (T g) (T (-(L • g))) = -L * ‖T g‖ ^ 2 := by
        rw [map_neg, map_smul, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
      rw [heq] at h2
      exact h2
    have hinner_lim2 : Tendsto (fun t : ℝ => inner ℝ (T g) (T (t⁻¹ • (c t - u)))) (𝓝[>] 0) (𝓝 (-L)) := by
      have hterm2 : Tendsto (fun t : ℝ =>
          ((intrinsicDist M (φ (c t)) p).toReal - (intrinsicDist M (φ u) p).toReal -
            fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u (c t - u)) / t) (𝓝[>] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hc_bd : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖c t - u‖ ≤ (2 * L / c0) * t := by
          have hlo : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖φ (c t) - φ u - T (c t - u)‖ ≤ (c0 / 2) * ‖c t - u‖ :=
            hc_cont.eventually (hφ_d.hasFDerivAt.isLittleO.def (half_pos hc0_pos))
          filter_upwards [hc_eq, hlo, self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)] with t ⟨_, _, hφt⟩ hlt (ht0 : 0 < t) (ht1 : t ≤ 1)
          have hσt : ‖φ (c t) - φ u‖ ≤ L * t := by
            rw [hφt, ← hσ0]
            simpa [dist_eq_norm, abs_of_pos ht0] using hσ_lip t ⟨ht0.le, ht1⟩ 0 (left_mem_Icc.mpr zero_le_one)
          have hlb : c0 * ‖c t - u‖ ≤ ‖T (c t - u)‖ := hc0_lb (c t - u)
          have htr : ‖T (c t - u)‖ ≤ ‖φ (c t) - φ u‖ + ‖φ (c t) - φ u - T (c t - u)‖ := by
            have : T (c t - u) = (φ (c t) - φ u) - (φ (c t) - φ u - T (c t - u)) := by abel
            calc ‖T (c t - u)‖ = ‖(φ (c t) - φ u) - (φ (c t) - φ u - T (c t - u))‖ := congrArg norm this
              _ ≤ ‖φ (c t) - φ u‖ + ‖φ (c t) - φ u - T (c t - u)‖ := norm_sub_le _ _
          have : (c0 / 2) * ‖c t - u‖ ≤ L * t := by linarith
          rw [div_mul_eq_mul_div, le_div_iff₀ hc0_pos]; linarith
        have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,
            ‖(intrinsicDist M (φ (c t)) p).toReal - (intrinsicDist M (φ u) p).toReal -
              fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u (c t - u)‖ ≤
              (ε * c0 / (4 * L)) * ‖c t - u‖ :=
          hc_cont.eventually (hf_diff.hasFDerivAt.isLittleO.def (by positivity))
        filter_upwards [hsmall, hc_bd, self_mem_nhdsWithin] with t hs hb (ht0 : 0 < t)
        rw [Real.norm_eq_abs] at hs
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht0]
        calc |(intrinsicDist M (φ (c t)) p).toReal - (intrinsicDist M (φ u) p).toReal -
                fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u (c t - u)| / t
            ≤ ((ε * c0 / (4 * L)) * ((2 * L / c0) * t)) / t :=
              div_le_div_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left hb (by positivity))) ht0.le
          _ = ε / 2 := by field_simp [hpos.ne', hc0_pos.ne', ht0.ne']; ring
          _ < ε := half_lt_self hε
      have hbase : Tendsto (fun t : ℝ => -L - ((intrinsicDist M (φ (c t)) p).toReal - (intrinsicDist M (φ u) p).toReal -
          fderiv ℝ (fun w => (intrinsicDist M (φ w) p).toReal) u (c t - u)) / t) (𝓝[>] 0) (𝓝 (-L)) := by
        simpa using (tendsto_const_nhds (x := (-L))).sub hterm2
      refine hbase.congr' ?_
      filter_upwards [hc_eq, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)] with t ⟨_, _, hφt⟩ (ht0 : 0 < t) (ht1 : t ≤ 1)
      rw [hg_def, map_smul, smul_eq_mul, hφt, hdist_t t ⟨ht0.le, ht1⟩]
      field_simp [ht0.ne']; ring
    have heq := tendsto_nhds_unique hinner_lim hinner_lim2
    have hsq : ‖T g‖ ^ 2 = 1 := by nlinarith [hpos]
    nlinarith [norm_nonneg (T g)]
  have hderiv : HasDerivWithinAt c (-(L • g)) (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hIoi : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne, eq_comm]
    rw [hIoi]
    refine hvel.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    simp [slope_def_module, hc0]
  exact ⟨hnorm_eq, hderiv⟩

end FillingArea.MinimizerVel
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.PointwiseBound

variable {N : ℕ}

/-- Given a linear factorization `T = L ∘ A` with `L : Plane →ₗᵢ[ℝ] ℝ^N` and invertible
`A : Plane →ₗ[ℝ] Plane`, compute the Riemannian gradient `g` of a linear functional
`ℓ : Plane →L[ℝ] ℝ` explicitly: `⟨T g, T v⟩ = ℓ v` for all `v : Plane`! -/
lemma exists_riemannianGrad
    (T : Plane →L[ℝ] EuclideanSpace ℝ (Fin N))
    (L : Plane →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (A : Plane ≃ₗ[ℝ] Plane)
    (hLA : ∀ v, T v = L (A v))
    (ℓ : Plane →L[ℝ] ℝ) :
    ∃ g : Plane,
      (∀ v : Plane, inner ℝ (T g) (T v) = ℓ v) ∧
      (∀ i : Fin 2, A g i = ℓ (A.symm (EuclideanSpace.single i 1))) := by
  let w : Plane :=
    ℓ (A.symm (EuclideanSpace.single 0 1)) • EuclideanSpace.single 0 1 +
    ℓ (A.symm (EuclideanSpace.single 1 1)) • EuclideanSpace.single 1 1
  refine ⟨A.symm w, ?_, ?_⟩
  · intro v
    rw [hLA, hLA, L.inner_map_map, A.apply_symm_apply]
    have hAv : A v = (A v 0) • EuclideanSpace.single 0 1 + (A v 1) • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    have hv : v = (A v 0) • A.symm (EuclideanSpace.single 0 1) + (A v 1) • A.symm (EuclideanSpace.single 1 1) := by
      have := congrArg A.symm hAv; simpa [map_add, map_smul] using this
    rw [hAv, inner_add_right, inner_add_left, inner_add_left]
    conv_rhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, real_inner_smul_right,
      EuclideanSpace.inner_single_right, conj_trivial,
      PiLp.smul_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  · intro i
    rw [A.apply_symm_apply]
    fin_cases i <;> simp [w]

/-- Exact 2D Jacobian formula in terms of orthonormalized Riemannian gradients:
`jac2 f₁ f₂ u = (det A) * ((A g₁) 0 * (A g₂) 1 - (A g₁) 1 * (A g₂) 0)`. -/
lemma jac2_eq_det_mul_cdet
    (T : Plane →L[ℝ] EuclideanSpace ℝ (Fin N))
    (L : Plane →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (A : Plane ≃ₗ[ℝ] Plane)
    (hLA : ∀ v, T v = L (A v))
    {f1 f2 : Plane → ℝ} {u : Plane} {g1 g2 : Plane}
    (hg1 : ∀ v : Plane, inner ℝ (T g1) (T v) = fderiv ℝ f1 u v)
    (hg2 : ∀ v : Plane, inner ℝ (T g2) (T v) = fderiv ℝ f2 u v) :
    (fderiv ℝ f1 u (EuclideanSpace.single 0 1) * fderiv ℝ f2 u (EuclideanSpace.single 1 1) -
     fderiv ℝ f1 u (EuclideanSpace.single 1 1) * fderiv ℝ f2 u (EuclideanSpace.single 0 1)) =
    LinearMap.det A.toLinearMap *
      ((A g1) 0 * (A g2) 1 - (A g1) 1 * (A g2) 0) := by
  have hev : ∀ (g : Plane) (k : Fin 2),
      inner ℝ (T g) (T (EuclideanSpace.single k 1)) =
        (A g) 0 * (A (EuclideanSpace.single k 1)) 0 + (A g) 1 * (A (EuclideanSpace.single k 1)) 1 := by
    intro g k
    rw [hLA, hLA, L.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  rw [← hg1, ← hg1, ← hg2, ← hg2, hev g1 0, hev g2 1, hev g1 1, hev g2 0]
  have hdetA : LinearMap.det A.toLinearMap =
      (A (EuclideanSpace.single 0 1)) 0 * (A (EuclideanSpace.single 1 1)) 1 -
      (A (EuclideanSpace.single 0 1)) 1 * (A (EuclideanSpace.single 1 1)) 0 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [b, LinearMap.toMatrix_apply]
    ring
  rw [hdetA]; ring

private lemma hasDerivWithinAt_comp_mul_Ici {c : ℝ → Plane} {v : Plane} {a : ℝ}
    (ha : 0 ≤ a) (hc : HasDerivWithinAt c v (Ici 0) 0) :
    HasDerivWithinAt (fun t : ℝ => c (t * a)) (a • v) (Ici 0) 0 := by
  have hlin : HasDerivWithinAt (fun t : ℝ => t * a) a (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).hasDerivWithinAt
  have h0 : (0 : ℝ) * a = 0 := zero_mul a
  have hmaps : MapsTo (fun t : ℝ => t * a) (Ici 0) (Ici 0) := fun t ht => mul_nonneg ht ha
  have hc' : HasFDerivWithinAt c (ContinuousLinearMap.toSpanSingleton ℝ v) (Ici 0) (0 * a) := by
    rw [h0]; exact hc.hasFDerivWithinAt
  have hcomp := hc'.comp (0 : ℝ) hlin.hasFDerivWithinAt hmaps
  have hres := hcomp.hasDerivWithinAt
  have hdv : ((ContinuousLinearMap.toSpanSingleton ℝ v).comp
      (ContinuousLinearMap.toSpanSingleton ℝ a)) (1 : ℝ) = a • v := by
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [hdv] at hres
  exact hres

set_option maxHeartbeats 400000 in
/-- Splicing lemma: if two constant-speed minimizing curves `σ₁, σ₂` from `φ u` to `p₁, p₂`
intersect at `σ₁ t₁ = σ₂ t₂` with `0 < t₁, t₂`, then their Riemannian gradients agree: `g₁ = g₂`! -/
theorem eq_grad_of_inter
    {M : Set (EuclideanSpace ℝ (Fin N))} {W : Set Plane}
    {φ : Plane → EuclideanSpace ℝ (Fin N)}
    (hchart : IsChart M W φ)
    {u : Plane} (huW : u ∈ W) (hu_int : 0 < u 1)
    {p1 p2 : EuclideanSpace ℝ (Fin N)}
    (hfin1 : intrinsicDist M (φ u) p1 ≠ ⊤) (hfin2 : intrinsicDist M (φ u) p2 ≠ ⊤)
    (hpos1 : 0 < (intrinsicDist M (φ u) p1).toReal)
    (hpos2 : 0 < (intrinsicDist M (φ u) p2).toReal)
    {g1 g2 : Plane}
    {σ1 σ2 : ℝ → EuclideanSpace ℝ (Fin N)} {c1 c2 : ℝ → Plane}
    (hc1_0 : c1 0 = u) (hc2_0 : c2 0 = u)
    (hc1_d : HasDerivWithinAt c1 (-((intrinsicDist M (φ u) p1).toReal • g1)) (Ici 0) 0)
    (hc2_d : HasDerivWithinAt c2 (-((intrinsicDist M (φ u) p2).toReal • g2)) (Ici 0) 0)
    (hc1_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), c1 t ∈ W ∧ 0 < (c1 t) 1 ∧ φ (c1 t) = σ1 t)
    (hc2_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), c2 t ∈ W ∧ 0 < (c2 t) 1 ∧ φ (c2 t) = σ2 t)
    (hσ1_c : ContinuousOn σ1 (Icc 0 1)) (hσ2_c : ContinuousOn σ2 (Icc 0 1))
    (hσ1_m : MapsTo σ1 (Icc 0 1) M) (hσ2_m : MapsTo σ2 (Icc 0 1) M)
    (hσ1_0 : σ1 0 = φ u) (hσ1_1 : σ1 1 = p1)
    (hσ2_0 : σ2 0 = φ u) (hσ2_1 : σ2 1 = p2)
    (hσ1_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (σ1 s) (σ1 t) ≤ (intrinsicDist M (φ u) p1).toReal * |t - s|)
    (hσ2_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (σ2 s) (σ2 t) ≤ (intrinsicDist M (φ u) p2).toReal * |t - s|)
    (hdist1 : ∀ t ∈ Icc (0 : ℝ) 1,
      (intrinsicDist M (σ1 t) p1).toReal = (intrinsicDist M (φ u) p1).toReal * (1 - t) ∧
      (intrinsicDist M (φ u) (σ1 t)).toReal = (intrinsicDist M (φ u) p1).toReal * t)
    (hdist2 : ∀ t ∈ Icc (0 : ℝ) 1,
      (intrinsicDist M (σ2 t) p2).toReal = (intrinsicDist M (φ u) p2).toReal * (1 - t) ∧
      (intrinsicDist M (φ u) (σ2 t)).toReal = (intrinsicDist M (φ u) p2).toReal * t)
    (hvel_of_min : ∀ (τ : ℝ → EuclideanSpace ℝ (Fin N)) (c : ℝ → Plane),
      ContinuousOn τ (Icc 0 1) → MapsTo τ (Icc 0 1) M → τ 0 = φ u → τ 1 = p2 →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (τ s) (τ t) ≤ (intrinsicDist M (φ u) p2).toReal * |t - s|) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        (intrinsicDist M (τ t) p2).toReal = (intrinsicDist M (φ u) p2).toReal * (1 - t)) →
      c 0 = u → (∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ W ∧ 0 < (c t) 1 ∧ φ (c t) = τ t) →
      Tendsto c (𝓝[>] 0) (𝓝 u) →
      HasDerivWithinAt c (-((intrinsicDist M (φ u) p2).toReal • g2)) (Ici 0) 0)
    (htri : ∀ a b z : EuclideanSpace ℝ (Fin N), intrinsicDist M a z ≤ intrinsicDist M a b + intrinsicDist M b z)
    {t1 t2 : ℝ} (ht1 : t1 ∈ Ioc (0 : ℝ) 1) (ht2 : t2 ∈ Ioc (0 : ℝ) 1)
    (hmeet : σ1 t1 = σ2 t2) :
    g1 = g2 := by
  set L1 := (intrinsicDist M (φ u) p1).toReal
  set L2 := (intrinsicDist M (φ u) p2).toReal
  have hlen : L1 * t1 = L2 * t2 := by
    have h1 := (hdist1 t1 ⟨ht1.1.le, ht1.2⟩).2
    have h2 := (hdist2 t2 ⟨ht2.1.le, ht2.2⟩).2
    rw [hmeet] at h1
    exact h1.symm.trans h2
  let τ : ℝ → EuclideanSpace ℝ (Fin N) := fun t =>
    if t ≤ t2 then σ1 (t * (t1 / t2)) else σ2 t
  let cτ : ℝ → Plane := fun t =>
    if t ≤ t2 then c1 (t * (t1 / t2)) else c2 t
  have hτ_c1 : ContinuousOn τ (Icc 0 t2) :=
    (hσ1_c.comp (continuousOn_id.mul continuousOn_const) fun t ht =>
      ⟨mul_nonneg ht.1 (div_nonneg ht1.1.le ht2.1.le),
       by have := mul_le_mul_of_nonneg_right ht.2 (div_nonneg ht1.1.le ht2.1.le)
          rw [mul_div_cancel₀ t1 ht2.1.ne'] at this; exact this.trans ht1.2⟩).congr
      fun t ht => if_pos ht.2
  have hτ_c2 : ContinuousOn τ (Icc t2 1) :=
    (hσ2_c.mono (Icc_subset_Icc_left ht2.1.le)).congr fun t ht => by
      dsimp only [τ]; split_ifs with hle
      · have : t = t2 := le_antisymm hle ht.1; subst this
        rw [mul_div_cancel₀ t1 ht2.1.ne', hmeet]
      · rfl
  have hτ_cont : ContinuousOn τ (Icc 0 1) := by
    have := hτ_c1.union_of_isClosed hτ_c2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc ht2.1.le ht2.2] at this
  have hτ_maps : MapsTo τ (Icc 0 1) M := fun t ht => by
    dsimp only [τ]; split_ifs with hle
    · refine hσ1_m ⟨mul_nonneg ht.1 (div_nonneg ht1.1.le ht2.1.le), ?_⟩
      have := mul_le_mul_of_nonneg_right hle (div_nonneg ht1.1.le ht2.1.le)
      rw [mul_div_cancel₀ t1 ht2.1.ne'] at this; exact this.trans ht1.2
    · exact hσ2_m ht
  have hτ_0 : τ 0 = φ u := by simp [τ, ht2.1.le, hσ1_0]
  have hτ_1 : τ 1 = p2 := by
    dsimp only [τ]; split_ifs with hle
    · have : t2 = 1 := le_antisymm ht2.2 hle; subst this
      rw [one_mul, div_one, hmeet, hσ2_1]
    · exact hσ2_1
  have hratio : L1 * (t1 / t2) = L2 := by
    rw [mul_div_assoc', hlen, mul_div_cancel_right₀ L2 ht2.1.ne']
  have hτ_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (τ s) (τ t) ≤ L2 * |t - s| := by
    intro s hs t ht
    have haux : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → dist (τ a) (τ b) ≤ L2 * (b - a) := by
      intro a ha b hb hab
      by_cases hb2 : b ≤ t2
      · have ha2 : a ≤ t2 := hab.trans hb2
        simp only [τ, if_pos ha2, if_pos hb2]
        have ha_m : a * (t1 / t2) ∈ Icc 0 1 :=
          ⟨mul_nonneg ha.1 (div_nonneg ht1.1.le ht2.1.le),
           by have := mul_le_mul_of_nonneg_right ha2 (div_nonneg ht1.1.le ht2.1.le)
              rw [mul_div_cancel₀ t1 ht2.1.ne'] at this; exact this.trans ht1.2⟩
        have hb_m : b * (t1 / t2) ∈ Icc 0 1 :=
          ⟨mul_nonneg hb.1 (div_nonneg ht1.1.le ht2.1.le),
           by have := mul_le_mul_of_nonneg_right hb2 (div_nonneg ht1.1.le ht2.1.le)
              rw [mul_div_cancel₀ t1 ht2.1.ne'] at this; exact this.trans ht1.2⟩
        have h := hσ1_lip _ ha_m _ hb_m
        have hdiff : b * (t1 / t2) - a * (t1 / t2) = (b - a) * (t1 / t2) := by ring
        rw [hdiff, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hab) (div_nonneg ht1.1.le ht2.1.le))] at h
        calc dist (σ1 (a * (t1 / t2))) (σ1 (b * (t1 / t2)))
            ≤ L1 * ((b - a) * (t1 / t2)) := h
          _ = (L1 * (t1 / t2)) * (b - a) := by ring
          _ = L2 * (b - a) := by rw [hratio]
      · by_cases ha2 : a ≤ t2
        · have hmid1 : dist (τ a) (σ2 t2) ≤ L2 * (t2 - a) := by
            simp only [τ, if_pos ha2, ← hmeet]
            have ha_m : a * (t1 / t2) ∈ Icc 0 1 :=
              ⟨mul_nonneg ha.1 (div_nonneg ht1.1.le ht2.1.le),
               by have := mul_le_mul_of_nonneg_right ha2 (div_nonneg ht1.1.le ht2.1.le)
                  rw [mul_div_cancel₀ t1 ht2.1.ne'] at this; exact this.trans ht1.2⟩
            have h := hσ1_lip _ ha_m t1 ⟨ht1.1.le, ht1.2⟩
            have hdiff : t1 - a * (t1 / t2) = (t2 - a) * (t1 / t2) := by field_simp [ht2.1.ne']
            rw [hdiff, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ha2) (div_nonneg ht1.1.le ht2.1.le))] at h
            calc dist (σ1 (a * (t1 / t2))) (σ1 t1)
                ≤ L1 * ((t2 - a) * (t1 / t2)) := h
              _ = (L1 * (t1 / t2)) * (t2 - a) := by ring
              _ = L2 * (t2 - a) := by rw [hratio]
          have hmid2 : dist (σ2 t2) (τ b) ≤ L2 * (b - t2) := by
            simp only [τ, if_neg hb2]
            simpa [abs_of_nonneg (show 0 ≤ b - t2 by linarith)] using hσ2_lip t2 ⟨ht2.1.le, ht2.2⟩ b hb
          linarith [dist_triangle (τ a) (σ2 t2) (τ b)]
        · simp only [τ, if_neg ha2, if_neg hb2]
          simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using hσ2_lip a ha b hb
    rcases le_total s t with hst | hts
    · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using haux s hs t ht hst
    · rw [dist_comm, abs_sub_comm]; simpa [abs_of_nonneg (sub_nonneg.mpr hts)] using haux t ht s hs hts
  have hτ_dist : ∀ t ∈ Icc (0 : ℝ) 1, (intrinsicDist M (τ t) p2).toReal = L2 * (1 - t) := by
    intro t ht
    by_cases hle : t ≤ t2
    · -- Wait: `σ1` is minimizing to `q`, and `τ|_{[t, 1]}` has length `≤ L2 * (1 - t)`!
      simp only [τ, if_pos hle]
      have h1 := (hdist1 (t * (t1 / t2)) ⟨mul_nonneg ht.1 (div_nonneg ht1.1.le ht2.1.le),
        by have := mul_le_mul_of_nonneg_right hle (div_nonneg ht1.1.le ht2.1.le)
           rw [mul_div_cancel₀ t1 ht2.1.ne'] at this; exact this.trans ht1.2⟩).2
      have h_ut : (intrinsicDist M (φ u) (σ1 (t * (t1 / t2)))).toReal = L2 * t := by
        rw [h1]; calc L1 * (t * (t1 / t2)) = (L1 * (t1 / t2)) * t := by ring
          _ = L2 * t := by rw [hratio]
      have hsub_le : intrinsicDist M (τ t) p2 ≤ ENNReal.ofReal (L2 * (1 - t)) := by
        let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun s => τ ((1 - s) * t + s * 1)
        have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * t + s * 1 ∈ Icc (0 : ℝ) 1 := fun s hs =>
          ⟨by nlinarith [ht.1, hs.1, hs.2], by nlinarith [ht.2, hs.1, hs.2]⟩
        have hγc : ContinuousOn γ (Icc 0 1) :=
          hτ_cont.comp (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
            (continuousOn_id.mul continuousOn_const)) hmem
        have hγv : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (L2 * (1 - t)) := by
          refine iSup_le ?_; rintro ⟨n, ⟨w, hw_mono, hw_mem⟩⟩
          calc ∑ i ∈ Finset.range n, edist (γ (w (i + 1))) (γ (w i))
              ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (L2 * (1 - t) * (w (i + 1) - w i)) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
                have h := hτ_lip _ (hmem _ (hw_mem (i + 1))) _ (hmem _ (hw_mem i))
                have hdiff : ((1 - w i) * t + w i * 1) - ((1 - w (i + 1)) * t + w (i + 1) * 1) =
                    -(1 - t) * (w (i + 1) - w i) := by ring
                rw [hdiff, abs_of_nonpos (by nlinarith [ht.2, hw_mono (Nat.le_succ i)])] at h
                linarith
            _ = ENNReal.ofReal (∑ i ∈ Finset.range n, L2 * (1 - t) * (w (i + 1) - w i)) :=
                (ENNReal.ofReal_sum_of_nonneg fun i _ =>
                  mul_nonneg (mul_nonneg hpos2.le (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr (hw_mono (Nat.le_succ i)))).symm
            _ = ENNReal.ofReal (L2 * (1 - t) * (w n - w 0)) := by
                congr 1; rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => w i) n]
            _ ≤ ENNReal.ofReal (L2 * (1 - t)) := ENNReal.ofReal_le_ofReal (by
                nlinarith [mul_nonneg hpos2.le (sub_nonneg.mpr ht.2), (hw_mem 0).1, (hw_mem n).2])
        exact iInf_le_of_le γ (iInf_le_of_le hγc (iInf_le_of_le (fun s hs => hτ_maps (hmem s hs))
          (iInf_le_of_le (by simp [γ]) (iInf_le_of_le (by simp [γ, hτ_1]) hγv))))
      have hfin_ut : intrinsicDist M (φ u) (σ1 (t * (t1 / t2))) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.ofReal_ne_top) (by
          let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun s => σ1 (s * (t * (t1 / t2)))
          have hm1 : t * (t1 / t2) ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg ht.1 (div_nonneg ht1.1.le ht2.1.le),
             by have := mul_le_mul_of_nonneg_right hle (div_nonneg ht1.1.le ht2.1.le)
                rw [mul_div_cancel₀ t1 ht2.1.ne'] at this; exact this.trans ht1.2⟩
          have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s * (t * (t1 / t2)) ∈ Icc (0 : ℝ) 1 := fun s hs =>
            ⟨mul_nonneg hs.1 hm1.1, by nlinarith [hs.2, hm1.1, hm1.2]⟩
          have hγv : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (L2 * t) := by
            refine iSup_le ?_; rintro ⟨n, ⟨w, hw_mono, hw_mem⟩⟩
            calc ∑ i ∈ Finset.range n, edist (γ (w (i + 1))) (γ (w i))
                ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (L2 * t * (w (i + 1) - w i)) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
                  have h := hσ1_lip _ (hmem _ (hw_mem (i + 1))) _ (hmem _ (hw_mem i))
                  have hdiff : w i * (t * (t1 / t2)) - w (i + 1) * (t * (t1 / t2)) =
                      -(t * (t1 / t2)) * (w (i + 1) - w i) := by ring
                  rw [hdiff, abs_of_nonpos (by nlinarith [hm1.1, hw_mono (Nat.le_succ i)])] at h
                  calc dist (γ (w (i + 1))) (γ (w i))
                      ≤ L1 * (t * (t1 / t2) * (w (i + 1) - w i)) := by dsimp only [γ]; linarith
                    _ = (L1 * (t1 / t2)) * t * (w (i + 1) - w i) := by ring
                    _ = L2 * t * (w (i + 1) - w i) := by rw [hratio]
              _ = ENNReal.ofReal (L2 * t * (w n - w 0)) := by
                  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
                    mul_nonneg (mul_nonneg hpos2.le ht.1) (sub_nonneg.mpr (hw_mono (Nat.le_succ i)))]
                  congr 1; rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => w i) n]
              _ ≤ ENNReal.ofReal (L2 * t) := ENNReal.ofReal_le_ofReal (by
                  nlinarith [mul_nonneg hpos2.le ht.1, (hw_mem 0).1, (hw_mem n).2])
          exact iInf_le_of_le γ (iInf_le_of_le (hσ1_c.comp (continuousOn_id.mul continuousOn_const) hmem)
            (iInf_le_of_le (fun s hs => hσ1_m (hmem s hs))
              (iInf_le_of_le (by simp [γ, hσ1_0]) (iInf_le_of_le (by simp [γ]) hγv)))))
      have hfin_tp : intrinsicDist M (τ t) p2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsub_le
      have hup : (intrinsicDist M (τ t) p2).toReal ≤ L2 * (1 - t) := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub_le
        rwa [ENNReal.toReal_ofReal (mul_nonneg hpos2.le (sub_nonneg.mpr ht.2))] at this
      have hlow : L2 ≤ (intrinsicDist M (φ u) (τ t)).toReal + (intrinsicDist M (τ t) p2).toReal := by
        have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨by simpa [τ, if_pos hle] using hfin_ut, hfin_tp⟩)
          (htri (φ u) (τ t) p2)
        rwa [ENNReal.toReal_add (by simpa [τ, if_pos hle] using hfin_ut) hfin_tp] at this
      have heq_ut : (intrinsicDist M (φ u) (τ t)).toReal = L2 * t := by simpa [τ, if_pos hle] using h_ut
      have hres : (intrinsicDist M (τ t) p2).toReal = L2 * (1 - t) := by linarith
      simpa only [τ, if_pos hle] using hres
    · simp only [τ, if_neg hle]; exact (hdist2 t ht).1
  have hcτ_0 : cτ 0 = u := by simp [cτ, ht2.1.le, hc1_0]
  have hcτ_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), cτ t ∈ W ∧ 0 < (cτ t) 1 ∧ φ (cτ t) = τ t := by
    have hscale : Tendsto (fun t : ℝ => t * (t1 / t2)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).mul_const (t1 / t2),
         by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact mul_pos ht (div_pos ht1.1 ht2.1)⟩
    filter_upwards [hscale.eventually hc1_eq, nhdsWithin_le_nhds (Iic_mem_nhds ht2.1)] with t ht (hle : t ≤ t2)
    simpa [cτ, τ, if_pos hle] using ht
  have hcτ_tend : Tendsto cτ (𝓝[>] 0) (𝓝 u) := by
    have hscale : Tendsto (fun t : ℝ => t * (t1 / t2)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).mul_const (t1 / t2),
         by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact mul_pos ht (div_pos ht1.1 ht2.1)⟩
    have hc1_t : Tendsto c1 (𝓝[>] 0) (𝓝 u) :=
      (hc1_d.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono 0 (Ioi_subset_Ici le_rfl))).trans (by rw [hc1_0])
    refine (hc1_t.comp hscale).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds ht2.1)] with t (hle : t ≤ t2)
    simp [cτ, if_pos hle]
  have hd_g2 : HasDerivWithinAt cτ (-(L2 • g2)) (Ici 0) 0 :=
    hvel_of_min τ cτ hτ_cont hτ_maps hτ_0 hτ_1 hτ_lip hτ_dist hcτ_0 hcτ_eq hcτ_tend
  have hd_g1 : HasDerivWithinAt cτ (-(L2 • g1)) (Ici 0) 0 := by
    have hcomp := hasDerivWithinAt_comp_mul_Ici (div_nonneg ht1.1.le ht2.1.le) hc1_d
    have heq_v : (t1 / t2) • (-(L1 • g1)) = -(L2 • g1) := by
      rw [smul_neg, smul_smul, mul_comm, hratio]
    rw [heq_v] at hcomp
    refine hcomp.congr_of_eventuallyEq ?_ (by simp [cτ, ht2.1.le])
    filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds ht2.1)] with t (hle : t ≤ t2)
    simp [cτ, if_pos hle]
  have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq hd_g1.hasFDerivWithinAt hd_g2.hasFDerivWithinAt
  have hL2_ne : L2 ≠ 0 := hpos2.ne'
  have : L2 • g1 = L2 • g2 := neg_injective (by simpa using congrArg (fun M => M (1 : ℝ)) heq)
  exact smul_right_injective Plane hL2_ne this

end FillingArea.PointwiseBound
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.CrossingBridge

variable {N : ℕ}

/-- Linear equivalence from `Plane` to `ℂ` preserving norm and Euclidean inner product. -/
noncomputable def planeToC (v : Plane) : ℂ := ⟨v 0, v 1⟩

lemma planeToC_norm (v : Plane) : ‖planeToC v‖ = ‖v‖ := by
  have hsq : ‖planeToC v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
    simp [planeToC, Fin.sum_univ_two, pow_two]
  nlinarith [norm_nonneg (planeToC v), norm_nonneg v]

lemma planeToC_cont : Continuous planeToC := by
  have h0 : Continuous (fun v : Plane => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun v : Plane => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact ((Complex.continuous_ofReal.comp h0).add ((Complex.continuous_ofReal.comp h1).mul (continuous_const (y := Complex.I)))).congr
    fun v => Complex.ext (by simp [planeToC]) (by simp [planeToC])

/-- Homeomorphism `M ≃ₜ closedBall (0 : Plane) 1` maps `boundary M` onto `sphere (0 : Plane) 1`!
Proof via 2D Brouwer invariance of domain (`h_iod`). -/
theorem boundary_homeo_sphere
    {M : Set (EuclideanSpace ℝ (Fin N))} (hsurf : IsSurfaceWithBoundary M)
    (e : ↥M ≃ₜ ↥(closedBall (0 : Plane) 1))
    (h_iod : ∀ {f : ℂ → ℂ} {r : ℝ}, 0 < r → ContinuousOn f (closedBall 0 r) →
      InjOn f (closedBall 0 r) → f 0 ∈ interior (f '' closedBall 0 r)) :
    (fun p : ↥M => (e p).val) '' {p : ↥M | p.val ∈ boundary M} =
    sphere (0 : Plane) 1 := by
  let cToP : ℂ → Plane := fun z =>
    z.re • (EuclideanSpace.single 0 1 : Plane) + z.im • (EuclideanSpace.single 1 1 : Plane)
  have hcToP_norm : ∀ z : ℂ, ‖cToP z‖ = ‖z‖ := fun z => by
    have hsq : ‖cToP z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [cToP, Fin.sum_univ_two, pow_two]
    nlinarith [norm_nonneg (cToP z), norm_nonneg z]
  have hpc : ∀ z : ℂ, planeToC (cToP z) = z := fun z => Complex.ext (by simp [planeToC, cToP]) (by simp [planeToC, cToP])
  have hcp : ∀ v : Plane, cToP (planeToC v) = v := fun v => by ext i; fin_cases i <;> simp [planeToC, cToP]
  have hcToP_add : ∀ a b : ℂ, cToP (a + b) = cToP a + cToP b := fun a b => by
    ext i; fin_cases i <;> simp [cToP]
  have hcToP_c : Continuous cToP :=
    (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)
  have hbd_sub : ∀ p : ↥M, p.val ∈ boundary M → (e p).val ∈ sphere (0 : Plane) 1 := by
    intro p hp
    have hle : ‖(e p).val‖ ≤ 1 := by
      have := (e p).property
      rwa [mem_closedBall, dist_zero_right] at this
    rw [mem_sphere, dist_zero_right]
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨W, φ, hch, u, huW, hu1, hφu⟩ := hp
    have huWH : u ∈ W ∩ upperHalf := ⟨huW, show 0 ≤ u 1 from hu1.ge⟩
    obtain ⟨U, hUo, hUe⟩ := hch.2.2.2.2.2
    have hpU : p.val ∈ U := (by rw [← hUe]; exact ⟨u, huWH, hφu⟩ : p.val ∈ M ∩ U).2
    have hopen_pre : IsOpen {q : ↥(closedBall (0 : Plane) 1) | (e.symm q).val ∈ U} :=
      hUo.preimage (continuous_subtype_val.comp e.symm.continuous)
    obtain ⟨r0, hr0_pos, hr0⟩ := Metric.mem_nhds_iff.mp
      (hopen_pre.mem_nhds (by show (e.symm (e p)).val ∈ U; rwa [e.symm_apply_apply]))
    set r := min (r0 / 2) ((1 - ‖(e p).val‖) / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr0_pos) (half_pos (sub_pos.mpr hlt))
    let q0 : ℂ := planeToC (e p).val
    have hmem_cb : ∀ z ∈ closedBall (0 : ℂ) r, cToP (q0 + z) ∈ closedBall (0 : Plane) 1 := fun z hz => by
      rw [mem_closedBall, dist_zero_right]
      have hz' : ‖z‖ ≤ r := by rwa [mem_closedBall, dist_zero_right] at hz
      have hsub : cToP (q0 + z) = (e p).val + cToP z := by rw [hcToP_add, hcp]
      rw [hsub]
      calc ‖(e p).val + cToP z‖ ≤ ‖(e p).val‖ + ‖cToP z‖ := norm_add_le _ _
        _ = ‖(e p).val‖ + ‖z‖ := by rw [hcToP_norm]
        _ ≤ ‖(e p).val‖ + (1 - ‖(e p).val‖) / 2 := by linarith [min_le_right (r0 / 2) ((1 - ‖(e p).val‖) / 2)]
        _ ≤ 1 := by linarith
    have hmem_U : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r), (e.symm ⟨cToP (q0 + z), hmem_cb z hz⟩).val ∈ U := fun z hz => by
      refine hr0 ?_
      change dist (⟨cToP (q0 + z), hmem_cb z hz⟩ : ↥(closedBall (0 : Plane) 1)) (e p) < r0
      rw [Subtype.dist_eq, dist_eq_norm]
      have hsub : cToP (q0 + z) - (e p).val = cToP z := by rw [hcToP_add, hcp, add_sub_cancel_left]
      rw [hsub, hcToP_norm]
      have hz' : ‖z‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hz
      linarith [min_le_left (r0 / 2) ((1 - ‖(e p).val‖) / 2)]
    let invφ := hch.2.2.2.2.1.toHomeomorph.symm
    let toDom : (z : ℂ) → (h : z ∈ closedBall (0 : ℂ) r) → ↥(range ((W ∩ upperHalf).restrict φ)) :=
      fun z h =>
        let q := e.symm ⟨cToP (q0 + z), hmem_cb z h⟩
        ⟨q.val, by
          have : q.val ∈ φ '' (W ∩ upperHalf) := by rw [hUe]; exact ⟨q.property, hmem_U z h⟩
          obtain ⟨w, hw, hwe⟩ := this; exact ⟨⟨w, hw⟩, hwe⟩⟩
    classical
    let f : ℂ → ℂ := fun z =>
      if h : z ∈ closedBall (0 : ℂ) r then planeToC (invφ (toDom z h)).val else 0
    have hf0 : f 0 = planeToC u := by
      have h0m : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr_pos.le
      simp only [f, dif_pos h0m]
      have hq : e.symm ⟨cToP (q0 + 0), hmem_cb 0 h0m⟩ = p := by
        have : (⟨cToP (q0 + 0), hmem_cb 0 h0m⟩ : ↥(closedBall (0 : Plane) 1)) = e p :=
          Subtype.ext (by simp [q0, hcp])
        rw [this, e.symm_apply_apply]
      have hdom : toDom 0 h0m = ⟨p.val, ⟨⟨u, huWH⟩, hφu⟩⟩ := Subtype.ext (by change (e.symm _).val = p.val; rw [hq])
      have hu_eq : (invφ ⟨p.val, ⟨⟨u, huWH⟩, hφu⟩⟩).val = u := by
        have hfw : invφ.symm ⟨u, huWH⟩ = ⟨p.val, ⟨⟨u, huWH⟩, hφu⟩⟩ := Subtype.ext hφu
        exact congrArg Subtype.val (invφ.apply_eq_iff_eq_symm_apply.mpr hfw.symm)
      rw [hdom, hu_eq]
    have hf_cont : ContinuousOn f (closedBall 0 r) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub : Continuous (fun w : ↥(closedBall (0 : ℂ) r) => planeToC (invφ (toDom w.val w.property)).val) :=
        planeToC_cont.comp (continuous_subtype_val.comp (invφ.continuous.comp
          ((continuous_subtype_val.comp (e.symm.continuous.comp
            ((hcToP_c.comp (continuous_const.add continuous_subtype_val)).subtype_mk
              fun w => hmem_cb w.val w.property))).subtype_mk _)))
      exact hsub.congr fun w => by show _ = f w.val; simp only [f, dif_pos w.property]
    have hf_inj : InjOn f (closedBall 0 r) := fun z1 hz1 z2 hz2 heq => by
      simp only [f, dif_pos hz1, dif_pos hz2] at heq
      have h1 : (invφ (toDom z1 hz1)).val = (invφ (toDom z2 hz2)).val := by
        have := congrArg cToP heq; simpa [hcp] using this
      have h2 : (toDom z1 hz1).val = (toDom z2 hz2).val := by
        have := congrArg (fun w => (invφ.symm w).val) (Subtype.ext h1)
        simpa only [Homeomorph.symm_apply_apply] using this
      have h3 : cToP (q0 + z1) = cToP (q0 + z2) :=
        congrArg Subtype.val (e.symm.injective (Subtype.ext h2))
      have := congrArg planeToC h3; simpa [hpc] using this
    have hint := h_iod hr_pos hf_cont hf_inj
    rw [hf0] at hint
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hlow : planeToC u - ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ f '' closedBall 0 r :=
      hδ (by
        rw [mem_ball, dist_eq_norm]
        have hsub : planeToC u - ((δ / 2 : ℝ) : ℂ) * Complex.I - planeToC u = -(((δ / 2 : ℝ) : ℂ) * Complex.I) := by ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ_pos).le, Complex.norm_I, mul_one]
        linarith)
    obtain ⟨z, hz, hfz⟩ := hlow
    simp only [f, dif_pos hz] at hfz
    have him : (invφ (toDom z hz)).val 1 = -(δ / 2) := by
      have := congrArg Complex.im hfz; simpa [planeToC, hu1] using this
    have hge : 0 ≤ (invφ (toDom z hz)).val 1 := (invφ (toDom z hz)).property.2
    linarith
  have hsup : sphere (0 : Plane) 1 ⊆ (fun p : ↥M => (e p).val) '' {p : ↥M | p.val ∈ boundary M} := by
    intro y hy
    have hy_cb : y ∈ closedBall (0 : Plane) 1 := sphere_subset_closedBall hy
    let p : ↥M := e.symm ⟨y, hy_cb⟩
    refine ⟨p, ?_, by simp [p]⟩
    by_contra hnot_bd
    obtain ⟨W, φ, hch, u, huWH, hφu⟩ := hsurf p.val p.property
    have hu_pos : 0 < u 1 := lt_of_le_of_ne huWH.2 fun h0 =>
      hnot_bd ⟨W, φ, hch, u, huWH.1, h0.symm, hφu⟩
    obtain ⟨U, -, hUe⟩ := hch.2.2.2.2.2
    obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhds_iff.mp (hch.1.mem_nhds huWH.1)
    set r := min (r1 / 2) (u 1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr1_pos) (half_pos hu_pos)
    have hmem_W : ∀ z ∈ closedBall (0 : ℂ) r, u + cToP z ∈ W ∩ upperHalf := fun z hz => by
      have hz' : ‖z‖ ≤ r := by rwa [mem_closedBall, dist_zero_right] at hz
      refine ⟨hr1 (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hcToP_norm]; linarith [min_le_left (r1 / 2) (u 1 / 2)]), ?_⟩
      change 0 ≤ (u + cToP z) 1
      have hcoord : (u + cToP z) 1 = u 1 + z.im := by simp [cToP]
      rw [hcoord]
      have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      linarith [(abs_le.mp him).1, min_le_right (r1 / 2) (u 1 / 2)]
    have hmem_M : ∀ z ∈ closedBall (0 : ℂ) r, φ (u + cToP z) ∈ M := fun z hz =>
      (by rw [← hUe]; exact ⟨u + cToP z, hmem_W z hz, rfl⟩ : φ (u + cToP z) ∈ M ∩ U).1
    classical
    let f : ℂ → ℂ := fun z =>
      if h : z ∈ closedBall (0 : ℂ) r then
        planeToC (e ⟨φ (u + cToP z), hmem_M z h⟩).val
      else 0
    have hf0 : f 0 = planeToC y := by
      have h0m : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr_pos.le
      simp only [f, dif_pos h0m]
      have : (⟨φ (u + cToP 0), hmem_M 0 h0m⟩ : ↥M) = p := Subtype.ext (by simp [cToP, hφu])
      rw [this]; simp [p]
    have hf_cont : ContinuousOn f (closedBall 0 r) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hφc : Continuous (fun w : ↥(closedBall (0 : ℂ) r) => φ (u + cToP w.val)) :=
        continuousOn_univ.mp (hch.2.1.continuousOn.comp
          (continuous_const.add (hcToP_c.comp continuous_subtype_val)).continuousOn
          fun w _ => (hmem_W w.val w.property).1)
      have hsub : Continuous (fun w : ↥(closedBall (0 : ℂ) r) =>
          planeToC (e ⟨φ (u + cToP w.val), hmem_M w.val w.property⟩).val) :=
        planeToC_cont.comp (continuous_subtype_val.comp (e.continuous.comp (hφc.subtype_mk _)))
      exact hsub.congr fun w => by show _ = f w.val; simp only [f, dif_pos w.property]
    have hf_inj : InjOn f (closedBall 0 r) := fun z1 hz1 z2 hz2 heq => by
      simp only [f, dif_pos hz1, dif_pos hz2] at heq
      have h1 : (e ⟨φ (u + cToP z1), hmem_M z1 hz1⟩).val = (e ⟨φ (u + cToP z2), hmem_M z2 hz2⟩).val := by
        have := congrArg cToP heq; simpa [hcp] using this
      have h2 : φ (u + cToP z1) = φ (u + cToP z2) := congrArg Subtype.val (e.injective (Subtype.ext h1))
      have h3 : u + cToP z1 = u + cToP z2 := hch.2.2.2.1 (hmem_W z1 hz1) (hmem_W z2 hz2) h2
      have := congrArg planeToC (add_left_cancel h3); simpa [hpc] using this
    have hint := h_iod hr_pos hf_cont hf_inj
    rw [hf0] at hint
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hyn : ‖y‖ = 1 := by rwa [mem_sphere, dist_zero_right] at hy
    have hpy_n : ‖planeToC y‖ = 1 := by rw [planeToC_norm, hyn]
    let w : ℂ := ((1 + δ / 2 : ℝ) : ℂ) * planeToC y
    have hw_in : w ∈ f '' closedBall 0 r := hδ (by
      rw [mem_ball, dist_eq_norm]
      have : w - planeToC y = ((δ / 2 : ℝ) : ℂ) * planeToC y := by dsimp [w]; push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ_pos).le, hpy_n]; linarith)
    obtain ⟨z, hz, hfz⟩ := hw_in
    simp only [f, dif_pos hz] at hfz
    have hle : ‖w‖ ≤ 1 := by
      rw [← hfz, planeToC_norm]
      have := (e ⟨φ (u + cToP z), hmem_M z hz⟩).property
      rwa [mem_closedBall, dist_zero_right] at this
    have hgt : 1 < ‖w‖ := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + δ / 2), hpy_n]; linarith
    linarith
  exact Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact hbd_sub p hp) hsup

end FillingArea.CrossingBridge
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.PointwiseAssembly

variable {N : ℕ}

private noncomputable def pToC (v : Plane) : ℂ := ⟨v 0, v 1⟩

private lemma pToC_norm (v : Plane) : ‖pToC v‖ = ‖v‖ := by
  have hsq : ‖pToC v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
    simp [pToC, Fin.sum_univ_two, pow_two]
  nlinarith [norm_nonneg (pToC v), norm_nonneg v]

private lemma pToC_cont : Continuous pToC := by
  have h0 : Continuous (fun v : Plane => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun v : Plane => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact ((Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul (continuous_const (y := Complex.I)))).congr
    fun v => Complex.ext (by simp [pToC]) (by simp [pToC])

private noncomputable def cToP' (z : ℂ) : Plane :=
  z.re • (EuclideanSpace.single 0 1 : Plane) + z.im • (EuclideanSpace.single 1 1 : Plane)

private lemma cToP'_norm (z : ℂ) : ‖cToP' z‖ = ‖z‖ := by
  have hsq : ‖cToP' z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [cToP', Fin.sum_univ_two, pow_two]
  nlinarith [norm_nonneg (cToP' z), norm_nonneg z]

private lemma pToC_cToP' (z : ℂ) : pToC (cToP' z) = z :=
  Complex.ext (by simp [pToC, cToP']) (by simp [pToC, cToP'])

private lemma cToP'_pToC (v : Plane) : cToP' (pToC v) = v := by
  ext i; fin_cases i <;> simp [pToC, cToP']

private lemma cToP'_cont : Continuous cToP' :=
  (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)

private noncomputable def mod2pi (x : ℝ) : ℝ :=
  x - 2 * π * ⌊x / (2 * π)⌋

private lemma mod2pi_mem_Ico (x : ℝ) : mod2pi x ∈ Ico 0 (2 * π) := by
  unfold mod2pi
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  exact ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * π)))],
    by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * π)))]⟩

private lemma exp_mod2pi (x : ℝ) : Complex.exp ((mod2pi x : ℝ) * Complex.I) = Complex.exp ((x : ℝ) * Complex.I) := by
  unfold mod2pi
  rw [show ((x - 2 * π * ⌊x / (2 * π)⌋ : ℝ) : ℂ) * Complex.I =
      (x : ℂ) * Complex.I - (⌊x / (2 * π)⌋ : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

private lemma exists_angle_Ico {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ α ∈ Ico 0 (2 * π), z = Complex.exp ((α : ℝ) * Complex.I) := by
  refine ⟨mod2pi (Complex.arg z), mod2pi_mem_Ico _, ?_⟩
  rw [exp_mod2pi]
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at this
  exact this.symm

private lemma exp_ne_of_disjoint_arcs {a1 b1 a2 b2 : ℝ}
    (h12 : b1 < a2) (hwrap : b2 < a1 + 2 * π)
    {s : ℝ} (hs : s ∈ Icc a1 b1) {t : ℝ} (ht : t ∈ Icc a2 b2) :
    Complex.exp ((s : ℝ) * Complex.I) ≠ Complex.exp ((t : ℝ) * Complex.I) := by
  intro heq
  have hst : s < t := lt_of_le_of_lt hs.2 (lt_of_lt_of_le h12 ht.1)
  have hlt : t - s < 2 * π := by linarith [hs.1, ht.2, hwrap]
  have h1 : Complex.exp (((t - s : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show ((t - s : ℝ) : ℂ) * Complex.I = (t : ℂ) * Complex.I - (s : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
  have hk_eq : t - s = (k : ℝ) * (2 * π) := by linarith
  have hk_pos : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h1' : (0 : ℤ) < k := by exact_mod_cast hk_pos
  have h2' : k < (1 : ℤ) := by exact_mod_cast hk_lt
  omega

/-- If `z_n → exp (α0 * I)` with `‖z_n‖ = 1` and `α0 ∈ Ioo a b`, `b - a < 2π`, then eventually
`z_n = exp (α * I)` for some `α ∈ Ioo a b`. -/
private lemma eventually_exp_mem_Ioo {ι : Type*} {l : Filter ι} {z : ι → ℂ} {α0 a b : ℝ}
    (hα0 : α0 ∈ Ioo a b) (hgap : b - a < 2 * π)
    (hnorm : ∀ᶠ i in l, ‖z i‖ = 1)
    (htend : Tendsto z l (𝓝 (Complex.exp ((α0 : ℝ) * Complex.I)))) :
    ∀ᶠ i in l, ∃ α ∈ Ioo a b, z i = Complex.exp ((α : ℝ) * Complex.I) := by
  set δ := min (α0 - a) (b - α0)
  have hδ_pos : 0 < δ := lt_min (by linarith [hα0.1]) (by linarith [hα0.2])
  have hδ_lt : δ < π := by linarith [min_le_left (α0 - a) (b - α0), min_le_right (α0 - a) (b - α0)]
  let r : ι → ℂ := fun i => z i * Complex.exp ((-α0 : ℝ) * Complex.I)
  have hr_t : Tendsto r l (𝓝 (1 : ℂ)) := by
    have := htend.mul_const (Complex.exp ((-α0 : ℝ) * Complex.I))
    have h1 : Complex.exp ((α0 : ℝ) * Complex.I) * Complex.exp ((-α0 : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rwa [h1] at this
  have harg_t : Tendsto (fun i => Complex.arg (r i)) l (𝓝 (0 : ℝ)) := by
    have hc : ContinuousAt Complex.arg (1 : ℂ) := Complex.continuousAt_arg (Or.inl (by norm_num))
    exact (by simpa [Complex.arg_one] using hc.tendsto.comp hr_t : Tendsto (Complex.arg ∘ r) l (𝓝 0))
  filter_upwards [hnorm, harg_t.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos)] with i hni harg
  refine ⟨α0 + Complex.arg (r i), ⟨by linarith [harg.1, min_le_left (α0 - a) (b - α0)],
    by linarith [harg.2, min_le_right (α0 - a) (b - α0)]⟩, ?_⟩
  have hnr : ‖r i‖ = 1 := by
    dsimp [r]; rw [norm_mul, hni, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre := Complex.norm_mul_exp_arg_mul_I (r i)
  rw [hnr, Complex.ofReal_one, one_mul] at hre
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, hre]
  dsimp [r]
  calc z i = z i * 1 := (mul_one _).symm
    _ = z i * (Complex.exp ((α0 : ℂ) * Complex.I) * Complex.exp (((-α0 : ℝ) : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; simp
    _ = Complex.exp ((α0 : ℂ) * Complex.I) * (z i * Complex.exp (((-α0 : ℝ) : ℂ) * Complex.I)) := by ring

/-- Two disjoint open-interior closed arcs separating `{-va, -vc}` from `{-vb, -vd}` when `va = vc`. -/
lemma exists_separating_arcs_eq {va vb vd : ℂ}
    (hva : ‖va‖ = 1) (hvb : ‖vb‖ = 1) (hvd : ‖vd‖ = 1)
    (hba : vb ≠ va) (hda : vd ≠ va) :
    ∃ (a1 b1 a2 b2 : ℝ), a1 < b1 ∧ b1 < a2 ∧ a2 < b2 ∧ b2 < a1 + 2 * π ∧
      (∃ α ∈ Ioo a1 b1, -va = Complex.exp ((α : ℝ) * Complex.I)) ∧
      (∃ α ∈ Ioo a2 b2, -vb = Complex.exp ((α : ℝ) * Complex.I)) ∧
      (∃ α ∈ Ioo a2 b2, -vd = Complex.exp ((α : ℝ) * Complex.I)) := by
  obtain ⟨αa, _, hαa⟩ := exists_angle_Ico (show ‖-va‖ = 1 by rwa [norm_neg])
  obtain ⟨αb, _, hαb⟩ := exists_angle_Ico (show ‖-vb‖ = 1 by rwa [norm_neg])
  obtain ⟨αd, _, hαd⟩ := exists_angle_Ico (show ‖-vd‖ = 1 by rwa [norm_neg])
  set βb := mod2pi (αb - αa)
  set βd := mod2pi (αd - αa)
  have hβb_m : βb ∈ Ico 0 (2 * π) := mod2pi_mem_Ico _
  have hβd_m : βd ∈ Ico 0 (2 * π) := mod2pi_mem_Ico _
  have hβb_pos : 0 < βb := lt_of_le_of_ne hβb_m.1 fun h0 => hba <| neg_injective <| by
    rw [hαb, hαa, show αb = αa + (αb - αa) by ring, Complex.ofReal_add, add_mul, Complex.exp_add,
      ← exp_mod2pi (αb - αa), show mod2pi (αb - αa) = 0 from h0.symm]; simp
  have hβd_pos : 0 < βd := lt_of_le_of_ne hβd_m.1 fun h0 => hda <| neg_injective <| by
    rw [hαd, hαa, show αd = αa + (αd - αa) by ring, Complex.ofReal_add, add_mul, Complex.exp_add,
      ← exp_mod2pi (αd - αa), show mod2pi (αd - αa) = 0 from h0.symm]; simp
  set δ := min (min βb βd) (min (2 * π - βb) (2 * π - βd)) / 3
  have hδ_pos : 0 < δ :=
    div_pos (lt_min (lt_min hβb_pos hβd_pos) (lt_min (by linarith [hβb_m.2]) (by linarith [hβd_m.2]))) (by norm_num)
  have hδ1 : δ < βb / 2 := by
    have : δ ≤ βb / 3 := by dsimp [δ]; linarith [min_le_left (min βb βd) (min (2 * π - βb) (2 * π - βd)), min_le_left βb βd]
    linarith
  have hδ2 : δ < βd / 2 := by
    have : δ ≤ βd / 3 := by dsimp [δ]; linarith [min_le_left (min βb βd) (min (2 * π - βb) (2 * π - βd)), min_le_right βb βd]
    linarith
  have hδ3 : δ < (2 * π - βb) / 2 := by
    have : δ ≤ (2 * π - βb) / 3 := by dsimp [δ]; linarith [min_le_right (min βb βd) (min (2 * π - βb) (2 * π - βd)), min_le_left (2 * π - βb) (2 * π - βd)]
    linarith
  have hδ4 : δ < (2 * π - βd) / 2 := by
    have : δ ≤ (2 * π - βd) / 3 := by dsimp [δ]; linarith [min_le_right (min βb βd) (min (2 * π - βb) (2 * π - βd)), min_le_right (2 * π - βb) (2 * π - βd)]
    linarith
  refine ⟨αa - δ, αa + δ, αa + 2 * δ, αa + 2 * π - 2 * δ, by linarith, by linarith, by linarith [Real.pi_pos], by linarith,
    ⟨αa, ⟨by linarith, by linarith⟩, hαa⟩,
    ⟨αa + βb, ⟨by linarith, by linarith⟩, by
      rw [hαb, show αb = αa + (αb - αa) by ring, Complex.ofReal_add, add_mul, Complex.exp_add,
        ← exp_mod2pi (αb - αa), ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]⟩,
    ⟨αa + βd, ⟨by linarith, by linarith⟩, by
      rw [hαd, show αd = αa + (αd - αa) by ring, Complex.ofReal_add, add_mul, Complex.exp_add,
        ← exp_mod2pi (αd - αa), ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]⟩⟩

set_option maxHeartbeats 800000 in
/-- Two disjoint open-interior closed arcs separating `{-va, -vc}` from `{-vb, -vd}` when they
are pairwise distinct and NOT cyclically interlaced! -/
lemma exists_separating_arcs_distinct {va vb vc vd : ℂ}
    (hva : ‖va‖ = 1) (hvb : ‖vb‖ = 1) (hvc : ‖vc‖ = 1) (hvd : ‖vd‖ = 1)
    (hnot_int : ∀ θa θb θc θd : ℝ,
      θa ∈ Ico 0 (2 * π) → θb ∈ Ico 0 (2 * π) → θc ∈ Ico 0 (2 * π) → θd ∈ Ico 0 (2 * π) →
      va = Complex.exp (θa * Complex.I) → vb = Complex.exp (θb * Complex.I) →
      vc = Complex.exp (θc * Complex.I) → vd = Complex.exp (θd * Complex.I) →
      ¬((θa < θb ∧ θb < θc ∧ θc < θd) ∨ (θb < θc ∧ θc < θd ∧ θd < θa) ∨
        (θc < θd ∧ θd < θa ∧ θa < θb) ∨ (θd < θa ∧ θa < θb ∧ θb < θc) ∨
        (θa < θd ∧ θd < θc ∧ θc < θb) ∨ (θd < θc ∧ θc < θb ∧ θb < θa) ∨
        (θc < θb ∧ θb < θa ∧ θa < θd) ∨ (θb < θa ∧ θa < θd ∧ θd < θc)))
    (hab : va ≠ vb) (hac : va ≠ vc) (had : va ≠ vd)
    (hbc : vb ≠ vc) (hbd : vb ≠ vd) (hcd : vc ≠ vd) :
    ∃ (a1 b1 a2 b2 : ℝ), a1 < b1 ∧ b1 < a2 ∧ a2 < b2 ∧ b2 < a1 + 2 * π ∧
      (∃ α ∈ Ioo a1 b1, -va = Complex.exp ((α : ℝ) * Complex.I)) ∧
      (∃ α ∈ Ioo a1 b1, -vc = Complex.exp ((α : ℝ) * Complex.I)) ∧
      (∃ α ∈ Ioo a2 b2, -vb = Complex.exp ((α : ℝ) * Complex.I)) ∧
      (∃ α ∈ Ioo a2 b2, -vd = Complex.exp ((α : ℝ) * Complex.I)) := by
  obtain ⟨αa, hαam, hαa⟩ := exists_angle_Ico (show ‖-va‖ = 1 by rwa [norm_neg])
  obtain ⟨αb, hαbm, hαb⟩ := exists_angle_Ico (show ‖-vb‖ = 1 by rwa [norm_neg])
  obtain ⟨αc, hαcm, hαc⟩ := exists_angle_Ico (show ‖-vc‖ = 1 by rwa [norm_neg])
  obtain ⟨αd, hαdm, hαd⟩ := exists_angle_Ico (show ‖-vd‖ = 1 by rwa [norm_neg])
  have hne_pair : ∀ {x y : ℝ}, Complex.exp ((x : ℝ) * Complex.I) ≠ Complex.exp ((y : ℝ) * Complex.I) → x ≠ y :=
    fun hxy he => hxy (by rw [he])
  have hab_e : αa ≠ αb := hne_pair (by rw [← hαa, ← hαb]; exact fun h => hab (neg_injective h))
  have hac_e : αa ≠ αc := hne_pair (by rw [← hαa, ← hαc]; exact fun h => hac (neg_injective h))
  have had_e : αa ≠ αd := hne_pair (by rw [← hαa, ← hαd]; exact fun h => had (neg_injective h))
  have hni_neg : ¬((αa < αb ∧ αb < αc ∧ αc < αd) ∨ (αb < αc ∧ αc < αd ∧ αd < αa) ∨
      (αc < αd ∧ αd < αa ∧ αa < αb) ∨ (αd < αa ∧ αa < αb ∧ αb < αc) ∨
      (αa < αd ∧ αd < αc ∧ αc < αb) ∨ (αd < αc ∧ αc < αb ∧ αb < αa) ∨
      (αc < αb ∧ αb < αa ∧ αa < αd) ∨ (αb < αa ∧ αa < αd ∧ αd < αc)) := by
    have hshift : ∀ α : ℝ, -Complex.exp ((α : ℝ) * Complex.I) = Complex.exp ((mod2pi (α + π) : ℝ) * Complex.I) := fun α => by
      rw [exp_mod2pi, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have hmod_lt : ∀ x : ℝ, x ∈ Ico 0 (2 * π) →
        mod2pi (x + π) = x + (if x < π then π else -π) := fun x hx => by
      unfold mod2pi; split_ifs with hlt
      · have : ⌊(x + π) / (2 * π)⌋ = 0 := Int.floor_eq_zero_iff.mpr
          ⟨div_nonneg (by linarith [hx.1, Real.pi_pos]) (by positivity),
           (div_lt_one (by positivity)).mpr (by linarith [Real.pi_pos])⟩
        rw [this]; push_cast; ring
      · have : ⌊(x + π) / (2 * π)⌋ = 1 := Int.floor_eq_iff.mpr
          ⟨by norm_num; rw [one_le_div (by positivity)]; linarith [not_lt.mp hlt, Real.pi_pos],
           by norm_num; rw [div_lt_iff₀ (by positivity)]; linarith [hx.2, Real.pi_pos]⟩
        rw [this]; push_cast; ring
    have hcyc_shift : ∀ {x1 x2 x3 x4 : ℝ},
        x1 ∈ Ico 0 (2 * π) → x2 ∈ Ico 0 (2 * π) → x3 ∈ Ico 0 (2 * π) → x4 ∈ Ico 0 (2 * π) →
        x1 < x2 → x2 < x3 → x3 < x4 →
        let y1 := mod2pi (x1 + π); let y2 := mod2pi (x2 + π)
        let y3 := mod2pi (x3 + π); let y4 := mod2pi (x4 + π)
        (y1 < y2 ∧ y2 < y3 ∧ y3 < y4) ∨ (y2 < y3 ∧ y3 < y4 ∧ y4 < y1) ∨
        (y3 < y4 ∧ y4 < y1 ∧ y1 < y2) ∨ (y4 < y1 ∧ y1 < y2 ∧ y2 < y3) := by
      intro x1 x2 x3 x4 h1 h2 h3 h4 h12 h23 h34
      dsimp only; rw [hmod_lt x1 h1, hmod_lt x2 h2, hmod_lt x3 h3, hmod_lt x4 h4]
      split_ifs <;> first
        | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
        | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith [h1.1, h4.2]⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith [h1.1, h4.2], by linarith⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨by linarith [h1.1, h4.2], by linarith, by linarith⟩))
        | linarith
    intro hor
    have hbad := hnot_int (mod2pi (αa + π)) (mod2pi (αb + π)) (mod2pi (αc + π)) (mod2pi (αd + π))
      (mod2pi_mem_Ico _) (mod2pi_mem_Ico _) (mod2pi_mem_Ico _) (mod2pi_mem_Ico _)
      (by rw [← hshift, ← hαa, neg_neg]) (by rw [← hshift, ← hαb, neg_neg])
      (by rw [← hshift, ← hαc, neg_neg]) (by rw [← hshift, ← hαd, neg_neg])
    rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rcases hcyc_shift hαam hαbm hαcm hαdm h1 h2 h3 with h | h | h | h
      · exact hbad (Or.inl h)
      · exact hbad (Or.inr (Or.inl h))
      · exact hbad (Or.inr (Or.inr (Or.inl h)))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rcases hcyc_shift hαbm hαcm hαdm hαam h1 h2 h3 with h | h | h | h
      · exact hbad (Or.inr (Or.inl h))
      · exact hbad (Or.inr (Or.inr (Or.inl h)))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact hbad (Or.inl h)
    · rcases hcyc_shift hαcm hαdm hαam hαbm h1 h2 h3 with h | h | h | h
      · exact hbad (Or.inr (Or.inr (Or.inl h)))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact hbad (Or.inl h)
      · exact hbad (Or.inr (Or.inl h))
    · rcases hcyc_shift hαdm hαam hαbm hαcm h1 h2 h3 with h | h | h | h
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact hbad (Or.inl h)
      · exact hbad (Or.inr (Or.inl h))
      · exact hbad (Or.inr (Or.inr (Or.inl h)))
    · rcases hcyc_shift hαam hαdm hαcm hαbm h1 h2 h3 with h | h | h | h
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · rcases hcyc_shift hαdm hαcm hαbm hαam h1 h2 h3 with h | h | h | h
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · rcases hcyc_shift hαcm hαbm hαam hαdm h1 h2 h3 with h | h | h | h
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · rcases hcyc_shift hαbm hαam hαdm hαcm h1 h2 h3 with h | h | h | h
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  set βc := mod2pi (αc - αa)
  set βb := mod2pi (αb - αa)
  set βd := mod2pi (αd - αa)
  have hβc_m : βc ∈ Ico 0 (2 * π) := mod2pi_mem_Ico _
  have hβb_m : βb ∈ Ico 0 (2 * π) := mod2pi_mem_Ico _
  have hβd_m : βd ∈ Ico 0 (2 * π) := mod2pi_mem_Ico _
  have hexp_eq : ∀ αx : ℝ, Complex.exp (((αa + mod2pi (αx - αa) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((αx : ℝ) * Complex.I) := fun αx => by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, exp_mod2pi, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, add_sub_cancel]
  have hβc_pos : 0 < βc := lt_of_le_of_ne hβc_m.1 fun h0 => by
    have h1 : Complex.exp ((αa : ℝ) * Complex.I) = Complex.exp ((αc : ℝ) * Complex.I) := by
      have := hexp_eq αc; rwa [show mod2pi (αc - αa) = 0 from h0.symm, add_zero] at this
    exact hac_e (by by_contra hn; exact hac (neg_injective (by rw [hαa, hαc, h1])))
  have hβb_pos : 0 < βb := lt_of_le_of_ne hβb_m.1 fun h0 => by
    have h1 : Complex.exp ((αa : ℝ) * Complex.I) = Complex.exp ((αb : ℝ) * Complex.I) := by
      have := hexp_eq αb; rwa [show mod2pi (αb - αa) = 0 from h0.symm, add_zero] at this
    exact hab (neg_injective (by rw [hαa, hαb, h1]))
  have hβd_pos : 0 < βd := lt_of_le_of_ne hβd_m.1 fun h0 => by
    have h1 : Complex.exp ((αa : ℝ) * Complex.I) = Complex.exp ((αd : ℝ) * Complex.I) := by
      have := hexp_eq αd; rwa [show mod2pi (αd - αa) = 0 from h0.symm, add_zero] at this
    exact had (neg_injective (by rw [hαa, hαd, h1]))
  have hβbc_ne : βb ≠ βc := fun h => by
    have h1 : Complex.exp ((αb : ℝ) * Complex.I) = Complex.exp ((αc : ℝ) * Complex.I) := by
      rw [← hexp_eq αb, ← hexp_eq αc]; exact congrArg (fun t => Complex.exp (((αa + t : ℝ) : ℂ) * Complex.I)) h
    exact hbc (neg_injective (by rw [hαb, hαc, h1]))
  have hβdc_ne : βd ≠ βc := fun h => by
    have h1 : Complex.exp ((αd : ℝ) * Complex.I) = Complex.exp ((αc : ℝ) * Complex.I) := by
      rw [← hexp_eq αd, ← hexp_eq αc]; exact congrArg (fun t => Complex.exp (((αa + t : ℝ) : ℂ) * Complex.I)) h
    exact hcd (neg_injective (by rw [hαd, hαc, h1])).symm
  have hsame : (βc < βb ∧ βc < βd) ∨ (βb < βc ∧ βd < βc) := by
    by_contra hsplit; push Not at hsplit
    have hbet : (βb < βc ∧ βc < βd) ∨ (βd < βc ∧ βc < βb) := by
      rcases lt_or_gt_of_ne hβbc_ne with h1 | h1 <;> rcases lt_or_gt_of_ne hβdc_ne with h2 | h2
      · linarith [hsplit.2 h1]
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · linarith [hsplit.1 h1]
    have hmod_r : ∀ x : ℝ, x ∈ Ico 0 (2 * π) →
        mod2pi (x - αa) = x - αa + (if αa ≤ x then 0 else 2 * π) := fun x hx => by
      unfold mod2pi; split_ifs with hle
      · have : ⌊(x - αa) / (2 * π)⌋ = 0 := Int.floor_eq_zero_iff.mpr
          ⟨div_nonneg (sub_nonneg.mpr hle) (by positivity),
           (div_lt_one (by positivity)).mpr (by linarith [hαam.1, hx.2])⟩
        rw [this]; push_cast; ring
      · have : ⌊(x - αa) / (2 * π)⌋ = -1 := Int.floor_eq_iff.mpr
          ⟨by norm_num; rw [le_div_iff₀ (by positivity)]; linarith [hx.1, hαam.2],
           by norm_num; exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hle)) (by positivity)⟩
        rw [this]; push_cast; ring
    dsimp only [βb, βc, βd] at hbet
    rw [hmod_r αb hαbm, hmod_r αc hαcm, hmod_r αd hαdm] at hbet
    have h_ab : αa < αb ∨ αb < αa := lt_or_gt_of_ne hab_e
    have h_ac : αa < αc ∨ αc < αa := lt_or_gt_of_ne hac_e
    have h_ad : αa < αd ∨ αd < αa := lt_or_gt_of_ne had_e
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h_ab with hab' | hab' <;>
      rcases h_ac with hac' | hac' <;> rcases h_ad with had' | had' <;>
      (try simp only [if_pos hab'.le] at h1) <;> (try simp only [if_pos hab'.le] at h2) <;>
      (try simp only [if_neg (not_le_of_gt hab')] at h1) <;> (try simp only [if_neg (not_le_of_gt hab')] at h2) <;>
      (try simp only [if_pos hac'.le] at h1) <;> (try simp only [if_pos hac'.le] at h2) <;>
      (try simp only [if_neg (not_le_of_gt hac')] at h1) <;> (try simp only [if_neg (not_le_of_gt hac')] at h2) <;>
      (try simp only [if_pos had'.le] at h1) <;> (try simp only [if_pos had'.le] at h2) <;>
      (try simp only [if_neg (not_le_of_gt had')] at h1) <;> (try simp only [if_neg (not_le_of_gt had')] at h2) <;>
      apply hni_neg <;>
      first
        | exact False.elim (by linarith [hαam.1, hαam.2, hαbm.1, hαbm.2, hαcm.1, hαcm.2, hαdm.1, hαdm.2])
        | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
        | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩))))))
  rcases hsame with ⟨hcb, hcd'⟩ | ⟨hbc', hdc'⟩
  · set m1 := min βb βd; set m2 := max βb βd
    set δ := min (min (m1 - βc) (2 * π - m2)) βc / 3
    have hδ : 0 < δ := div_pos (lt_min (lt_min (by dsimp [m1]; linarith [lt_min hcb hcd'])
      (by dsimp [m2]; linarith [max_lt hβb_m.2 hβd_m.2])) hβc_pos) (by norm_num)
    have hδ1 : δ ≤ (m1 - βc) / 3 := by dsimp [δ]; linarith [min_le_left (min (m1 - βc) (2 * π - m2)) βc, min_le_left (m1 - βc) (2 * π - m2)]
    have hδ2 : δ ≤ (2 * π - m2) / 3 := by dsimp [δ]; linarith [min_le_left (min (m1 - βc) (2 * π - m2)) βc, min_le_right (m1 - βc) (2 * π - m2)]
    have hδ3 : δ ≤ βc / 3 := by dsimp [δ]; linarith [min_le_right (min (m1 - βc) (2 * π - m2)) βc]
    refine ⟨αa - δ, αa + βc + δ, αa + m1 - δ, αa + m2 + δ, by linarith, by linarith,
      by dsimp [m1, m2]; linarith [min_le_max (a := βb) (b := βd)], by linarith,
      ⟨αa, ⟨by linarith, by linarith⟩, hαa⟩,
      ⟨αa + βc, ⟨by linarith, by linarith⟩, by rw [hαc, hexp_eq]⟩,
      ⟨αa + βb, ⟨by linarith [min_le_left βb βd], by linarith [le_max_left βb βd]⟩, by rw [hαb, hexp_eq]⟩,
      ⟨αa + βd, ⟨by linarith [min_le_right βb βd], by linarith [le_max_right βb βd]⟩, by rw [hαd, hexp_eq]⟩⟩
  · set m1 := min βb βd; set m2 := max βb βd
    set δ := min (min m1 (βc - m2)) (2 * π - βc) / 3
    have hδ : 0 < δ := div_pos (lt_min (lt_min (lt_min hβb_pos hβd_pos)
      (by dsimp [m2]; linarith [max_lt hbc' hdc'])) (by linarith [hβc_m.2])) (by norm_num)
    have hδ1 : δ ≤ m1 / 3 := by dsimp [δ]; linarith [min_le_left (min m1 (βc - m2)) (2 * π - βc), min_le_left m1 (βc - m2)]
    have hδ2 : δ ≤ (βc - m2) / 3 := by dsimp [δ]; linarith [min_le_left (min m1 (βc - m2)) (2 * π - βc), min_le_right m1 (βc - m2)]
    have hδ3 : δ ≤ (2 * π - βc) / 3 := by dsimp [δ]; linarith [min_le_right (min m1 (βc - m2)) (2 * π - βc)]
    refine ⟨αa + βc - δ, αa + 2 * π + δ, αa + 2 * π + m1 - δ, αa + 2 * π + m2 + δ, by linarith, by linarith,
      by dsimp [m1, m2]; linarith [min_le_max (a := βb) (b := βd)], by linarith,
      ⟨αa + 2 * π, ⟨by linarith, by linarith⟩, by
        rw [hαa, show ((αa + 2 * π : ℝ) : ℂ) * Complex.I = (αa : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]⟩,
      ⟨αa + βc, ⟨by linarith, by linarith⟩, by rw [hαc, hexp_eq]⟩,
      ⟨αa + 2 * π + βb, ⟨by linarith [min_le_left βb βd], by linarith [le_max_left βb βd]⟩, by
        rw [hαb, show ((αa + 2 * π + βb : ℝ) : ℂ) * Complex.I = ((αa + βb : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_eq]⟩,
      ⟨αa + 2 * π + βd, ⟨by linarith [min_le_right βb βd], by linarith [le_max_right βb βd]⟩, by
        rw [hαd, show ((αa + 2 * π + βd : ℝ) : ℂ) * Complex.I = ((αa + βd : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_eq]⟩⟩

/-- Build a continuous path `[-1, 1] → ℂ` joining `p0` to `p1` via `σ0` (reversed),
an arc of angles from `α0` to `α1` on the ellipse `φ '' {w | ‖A(w - u)‖ = ε}`, and `σ1`. -/
private noncomputable def splicePath
    {M : Set (EuclideanSpace ℝ (Fin N))} (e : ↥M ≃ₜ ↥(closedBall (0 : Plane) 1))
    (φ : Plane → EuclideanSpace ℝ (Fin N)) (u : Plane) (A : Plane ≃ₗ[ℝ] Plane) (ε : ℝ)
    (σ0 σ1 : ℝ → EuclideanSpace ℝ (Fin N)) (t0 t1 α0 α1 : ℝ)
    (harc : ∀ θ ∈ Icc (min α0 α1) (max α0 α1), φ (u + ε • A.symm (cToP' (Complex.exp ((θ : ℝ) * Complex.I)))) ∈ M)
    (hσ0 : MapsTo σ0 (Icc 0 1) M) (hσ1 : MapsTo σ1 (Icc 0 1) M)
    (s : ℝ) : ℂ :=
  if h1 : s ≤ -1 / 2 then
    let τ := t0 + (-1 / 2 - s) * (2 * (1 - t0))
    pToC (e ⟨σ0 (max 0 (min 1 τ)), hσ0 ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩).val
  else if h2 : s ≤ 1 / 2 then
    let θ := (1 / 2 - s) * α0 + (1 / 2 + s) * α1
    have hθ : θ ∈ Icc (min α0 α1) (max α0 α1) := by
      have ha : 0 ≤ (1 / 2 - s) := by linarith
      have hb : 0 ≤ (1 / 2 + s) := by linarith
      exact ⟨by dsimp [θ]; nlinarith [min_le_left α0 α1, min_le_right α0 α1],
        by dsimp [θ]; nlinarith [le_max_left α0 α1, le_max_right α0 α1]⟩
    pToC (e ⟨φ (u + ε • A.symm (cToP' (Complex.exp ((θ : ℝ) * Complex.I)))), harc θ hθ⟩).val
  else
    let τ := t1 + (s - 1 / 2) * (2 * (1 - t1))
    pToC (e ⟨σ1 (max 0 (min 1 τ)), hσ1 ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩).val

private lemma comb_mem_Icc {a b x y t : ℝ} (ht1 : -1 / 2 ≤ t) (ht2 : t ≤ 1 / 2)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : (1 / 2 - t) * x + (1 / 2 + t) * y ∈ Icc a b :=
  ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

set_option maxHeartbeats 1200000 in
/-- **Unified Crossing Lemma**: if `a < b < c < d` are cyclically ordered boundary points and
two disjoint closed arcs on `S¹` contain `-v_a, -v_c` and `-v_b, -v_d` in their interiors, then
some minimizing curve from `{a, c}` meets some minimizing curve from `{b, d}` away from `φ u`! -/
lemma exists_inter_of_separating_arcs
    {M : Set (EuclideanSpace ℝ (Fin N))} {W : Set Plane}
    {φ : Plane → EuclideanSpace ℝ (Fin N)}
    (hchart : IsChart M W φ)
    {u : Plane} (huW : u ∈ W) (hu_int : 0 < u 1)
    (e : ↥M ≃ₜ ↥(closedBall (0 : Plane) 1))
    (hchart_near : ∀ {s : Set Plane}, s ∈ 𝓝 u → φ '' ((W ∩ upperHalf) ∩ s) ∈ 𝓝[M] φ u)
    (hbd_not_int : ∀ w ∈ W ∩ upperHalf, 0 < w 1 → φ w ∉ boundary M)
    (A : Plane ≃ₗ[ℝ] Plane)
    (h_four : ∀ {p0 p1 p2 p3 : ℂ} {θ0 θ1 θ2 θ3 : ℝ},
      θ0 < θ1 → θ1 < θ2 → θ2 < θ3 → θ3 < θ0 + 2 * π →
      p0 = Complex.exp (θ0 * Complex.I) → p1 = Complex.exp (θ1 * Complex.I) →
      p2 = Complex.exp (θ2 * Complex.I) → p3 = Complex.exp (θ3 * Complex.I) →
      ∀ {α β : ℝ → ℂ}, ContinuousOn α (Icc (-1) 1) → ContinuousOn β (Icc (-1) 1) →
      (∀ s ∈ Icc (-1) 1, ‖α s‖ ≤ 1) → (∀ t ∈ Icc (-1) 1, ‖β t‖ ≤ 1) →
      α (-1) = p0 → α 1 = p2 → β (-1) = p1 → β 1 = p3 →
      ∃ s ∈ Icc (-1) 1, ∃ t ∈ Icc (-1) 1, α s = β t)
    {pa pb pc pd : EuclideanSpace ℝ (Fin N)}
    (hpM : pa ∈ M ∧ pb ∈ M ∧ pc ∈ M ∧ pd ∈ M)
    (hpbd : pa ∈ boundary M ∧ pb ∈ boundary M ∧ pc ∈ boundary M ∧ pd ∈ boundary M)
    {θa θb θc θd : ℝ} (h01 : θa < θb) (h12 : θb < θc) (h23 : θc < θd) (h30 : θd < θa + 2 * π)
    (hza : pToC (e ⟨pa, hpM.1⟩).val = Complex.exp (θa * Complex.I))
    (hzb : pToC (e ⟨pb, hpM.2.1⟩).val = Complex.exp (θb * Complex.I))
    (hzc : pToC (e ⟨pc, hpM.2.2.1⟩).val = Complex.exp (θc * Complex.I))
    (hzd : pToC (e ⟨pd, hpM.2.2.2⟩).val = Complex.exp (θd * Complex.I))
    {σa σb σc σd : ℝ → EuclideanSpace ℝ (Fin N)} {ca cb cc cd : ℝ → Plane}
    {ga gb gc gd : Plane} {La Lb Lc Ld : ℝ}
    (hLa : 0 < La) (hLb : 0 < Lb) (hLc : 0 < Lc) (hLd : 0 < Ld)
    (hva : ‖A ga‖ = 1) (hvb : ‖A gb‖ = 1) (hvc : ‖A gc‖ = 1) (hvd : ‖A gd‖ = 1)
    (hσa : ContinuousOn σa (Icc 0 1) ∧ MapsTo σa (Icc 0 1) M ∧ σa 0 = φ u ∧ σa 1 = pa ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, σa t ≠ φ u) ∧ ca 0 = u ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ca t ∈ W ∧ 0 < (ca t) 1 ∧ φ (ca t) = σa t) ∧
      HasDerivWithinAt ca (-(La • ga)) (Ici 0) 0)
    (hσb : ContinuousOn σb (Icc 0 1) ∧ MapsTo σb (Icc 0 1) M ∧ σb 0 = φ u ∧ σb 1 = pb ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, σb t ≠ φ u) ∧ cb 0 = u ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), cb t ∈ W ∧ 0 < (cb t) 1 ∧ φ (cb t) = σb t) ∧
      HasDerivWithinAt cb (-(Lb • gb)) (Ici 0) 0)
    (hσc : ContinuousOn σc (Icc 0 1) ∧ MapsTo σc (Icc 0 1) M ∧ σc 0 = φ u ∧ σc 1 = pc ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, σc t ≠ φ u) ∧ cc 0 = u ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), cc t ∈ W ∧ 0 < (cc t) 1 ∧ φ (cc t) = σc t) ∧
      HasDerivWithinAt cc (-(Lc • gc)) (Ici 0) 0)
    (hσd : ContinuousOn σd (Icc 0 1) ∧ MapsTo σd (Icc 0 1) M ∧ σd 0 = φ u ∧ σd 1 = pd ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, σd t ≠ φ u) ∧ cd 0 = u ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), cd t ∈ W ∧ 0 < (cd t) 1 ∧ φ (cd t) = σd t) ∧
      HasDerivWithinAt cd (-(Ld • gd)) (Ici 0) 0)
    {a1 b1 a2 b2 : ℝ} (h12_arc : b1 < a2) (hwrap_arc : b2 < a1 + 2 * π)
    (harc_a : ∃ α ∈ Ioo a1 b1, -pToC (A ga) = Complex.exp ((α : ℝ) * Complex.I))
    (harc_c : ∃ α ∈ Ioo a1 b1, -pToC (A gc) = Complex.exp ((α : ℝ) * Complex.I))
    (harc_b : ∃ α ∈ Ioo a2 b2, -pToC (A gb) = Complex.exp ((α : ℝ) * Complex.I))
    (harc_d : ∃ α ∈ Ioo a2 b2, -pToC (A gd) = Complex.exp ((α : ℝ) * Complex.I)) :
    (∃ t1 ∈ Ioc (0 : ℝ) 1, ∃ t2 ∈ Ioc (0 : ℝ) 1, σa t1 = σb t2) ∨
    (∃ t1 ∈ Ioc (0 : ℝ) 1, ∃ t2 ∈ Ioc (0 : ℝ) 1, σa t1 = σd t2) ∨
    (∃ t1 ∈ Ioc (0 : ℝ) 1, ∃ t2 ∈ Ioc (0 : ℝ) 1, σc t1 = σb t2) ∨
    (∃ t1 ∈ Ioc (0 : ℝ) 1, ∃ t2 ∈ Ioc (0 : ℝ) 1, σc t1 = σd t2) := by
  obtain ⟨rW, hrW_pos, hrW⟩ := Metric.mem_nhds_iff.mp (hchart.1.mem_nhds huW)
  set r0 := min (rW / 2) (u 1 / 2)
  have hr0_pos : 0 < r0 := lt_min (half_pos hrW_pos) (half_pos hu_int)
  have hAinv_c : Continuous A.symm := LinearMap.continuous_of_finiteDimensional A.symm.toLinearMap
  have hA_c : Continuous A := LinearMap.continuous_of_finiteDimensional A.toLinearMap
  obtain ⟨Kinv, hKinv_pos, hKinv⟩ : ∃ K : ℝ, 0 < K ∧ ∀ v : Plane, ‖A.symm v‖ ≤ K * ‖v‖ := by
    let L := LinearMap.toContinuousLinearMap A.symm.toLinearMap
    refine ⟨max ‖L‖ 1, by positivity, fun v => ?_⟩
    exact (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  set ε0 := r0 / Kinv
  have hε0_pos : 0 < ε0 := div_pos hr0_pos hKinv_pos
  have hball_sub : ∀ {ε : ℝ}, 0 < ε → ε ≤ ε0 →
      ∀ w : Plane, ‖A (w - u)‖ ≤ ε → w ∈ W ∧ 0 < w 1 := fun {ε} _ hε w hw => by
    have hnw : ‖w - u‖ ≤ r0 := by
      calc ‖w - u‖ = ‖A.symm (A (w - u))‖ := by rw [A.symm_apply_apply]
        _ ≤ Kinv * ‖A (w - u)‖ := hKinv _
        _ ≤ Kinv * ε0 := by nlinarith
        _ = r0 := mul_div_cancel₀ r0 hKinv_pos.ne'
    refine ⟨hrW (by rw [mem_ball, dist_eq_norm]; linarith [min_le_left (rW / 2) (u 1 / 2)]), ?_⟩
    have hcoord : |w 1 - u 1| ≤ ‖w - u‖ := by
      have := EuclideanSpace.norm_sq_eq (w - u)
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at this
      nlinarith [sq_abs (w 1 - u 1), abs_nonneg (w 1 - u 1), norm_nonneg (w - u)]
    linarith [(abs_le.mp hcoord).1, min_le_right (rW / 2) (u 1 / 2)]
  have hexit : ∀ {σ : ℝ → EuclideanSpace ℝ (Fin N)} {c : ℝ → Plane} {g : Plane} {L : ℝ}
      {p : EuclideanSpace ℝ (Fin N)} {a b : ℝ},
      a < b → b - a < 2 * π →
      0 < L → ‖A g‖ = 1 → p ∈ boundary M →
      ContinuousOn σ (Icc 0 1) → MapsTo σ (Icc 0 1) M → σ 0 = φ u → σ 1 = p →
      (∀ t ∈ Ioc (0 : ℝ) 1, σ t ≠ φ u) → c 0 = u →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ W ∧ 0 < (c t) 1 ∧ φ (c t) = σ t) →
      HasDerivWithinAt c (-(L • g)) (Ici 0) 0 →
      (∃ α ∈ Ioo a b, -pToC (A g) = Complex.exp ((α : ℝ) * Complex.I)) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∃ tstar ∈ Ioo (0 : ℝ) 1, ∃ α ∈ Ioo a b,
          ‖A (c tstar - u)‖ = ε ∧ φ (c tstar) = σ tstar ∧
          c tstar ∈ W ∩ upperHalf ∧
          pToC (ε⁻¹ • A (c tstar - u)) = Complex.exp ((α : ℝ) * Complex.I) ∧
          (∀ t ∈ Ioc tstar 1, σ t ∉ φ '' {w : Plane | ‖A (w - u)‖ ≤ ε}) := by
    intro σ c g L p a b hab hgap hL hAg hp_bd hσc hσm hσ0 hσ1 hne_u hc0 hc_eq hc_d ⟨α0, hα0_m, hα0_e⟩
    have hc_cont0 : Tendsto c (𝓝[>] 0) (𝓝 u) :=
      (hc_d.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono 0 (Ioi_subset_Ici le_rfl))).trans (by rw [hc0])
    let E : ℝ → Set Plane := fun ε => {w : Plane | ‖A (w - u)‖ ≤ ε}
    let S : ℝ → Set ℝ := fun ε => {t ∈ Icc (0 : ℝ) 1 | σ t ∈ φ '' E ε}
    let tstar : ℝ → ℝ := fun ε => sSup (S ε)
    have hE_comp : ∀ {ε : ℝ}, 0 < ε → ε ≤ ε0 → IsCompact (E ε) := fun {ε} hε hε' => by
      have heq : E ε = (fun z : Plane => u + A.symm z) '' closedBall (0 : Plane) ε := by
        ext w; constructor
        · intro hw; exact ⟨A (w - u), by rw [mem_closedBall, dist_zero_right]; exact hw, by simp⟩
        · rintro ⟨z, hz, rfl⟩
          change ‖A (u + A.symm z - u)‖ ≤ ε
          simpa [mem_closedBall, dist_zero_right] using hz
      rw [heq]; exact (isCompact_closedBall 0 ε).image (continuous_const.add hAinv_c)
    have hφE_comp : ∀ {ε : ℝ}, 0 < ε → ε ≤ ε0 → IsCompact (φ '' E ε) := fun {ε} hε hε' =>
      (hE_comp hε hε').image_of_continuousOn
        (hchart.2.1.continuousOn.mono fun w hw => (hball_sub hε hε' w hw).1)
    have hS_spec : ∀ {ε : ℝ}, 0 < ε → ε ≤ ε0 →
        tstar ε ∈ Ioo (0 : ℝ) 1 ∧ σ (tstar ε) ∈ φ '' E ε ∧
        (∀ t ∈ Ioc (tstar ε) 1, σ t ∉ φ '' E ε) := fun {ε} hε hε' => by
      have h0S : (0 : ℝ) ∈ S ε := ⟨⟨le_rfl, zero_le_one⟩, u, by simp [E, hε.le], hσ0.symm⟩
      have hS_cl : IsClosed (S ε) :=
        hσc.preimage_isClosed_of_isClosed isClosed_Icc (hφE_comp hε hε').isClosed
      have hS_bdd : BddAbove (S ε) := ⟨1, fun _ ht => ht.1.2⟩
      have hmem : tstar ε ∈ S ε := hS_cl.csSup_mem ⟨0, h0S⟩ hS_bdd
      have hpos : 0 < tstar ε := by
        have ht_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ S ε := by
          filter_upwards [hc_eq, hc_cont0.eventually ((isOpen_lt (hA_c.comp (continuous_id.sub continuous_const)).norm continuous_const).mem_nhds
            (show ‖A (u - u)‖ < ε by simp [hε])),
            self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)] with t ⟨_, _, hφt⟩ hlt (ht0 : 0 < t) (ht1 : t ≤ 1)
          exact ⟨⟨ht0.le, ht1⟩, c t, le_of_lt hlt, hφt⟩
        obtain ⟨t1, ht1_m, ht1_pos⟩ := (ht_ev.and self_mem_nhdsWithin).exists
        exact lt_of_lt_of_le ht1_pos (le_csSup hS_bdd ht1_m)
      have hlt1 : tstar ε < 1 := lt_of_le_of_ne hmem.1.2 fun h1 => by
        obtain ⟨w, hw, hwe⟩ := hmem.2
        have hwb := hball_sub hε hε' w hw
        exact hbd_not_int w ⟨hwb.1, hwb.2.le⟩ hwb.2 (by rw [hwe, h1, hσ1]; exact hp_bd)
      have hno : ∀ t ∈ Ioc (tstar ε) 1, σ t ∉ φ '' E ε := fun t ht hm =>
        not_le_of_gt ht.1 (le_csSup hS_bdd ⟨⟨(hpos.trans ht.1).le, ht.2⟩, hm⟩)
      exact ⟨⟨hpos, hlt1⟩, hmem.2, hno⟩
    have htstar_t0 : Tendsto tstar (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun δ hδ => ?_, ?_⟩
      · set δ' := min δ 1
        have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
        have hK_comp : IsCompact (σ '' Icc δ' 1) := isCompact_Icc.image_of_continuousOn (hσc.mono (Icc_subset_Icc_left hδ'_pos.le))
        have hnot : φ u ∉ σ '' Icc δ' 1 := fun ⟨t, ht, hte⟩ => hne_u t ⟨hδ'_pos.trans_le ht.1, ht.2⟩ hte
        obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp (hK_comp.isClosed.isOpen_compl.mem_nhds hnot)
        have hφ_c : ContinuousAt φ u := (hchart.2.1.contDiffAt (hchart.1.mem_nhds huW)).continuousAt
        obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.mem_nhds_iff.mp (hφ_c.preimage_mem_nhds (ball_mem_nhds (φ u) hη_pos))
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hε0_pos (div_pos hρ_pos hKinv_pos)))] with ε (hε : 0 < ε) (hε_lt : ε < min ε0 (ρ / Kinv))
        have hε0 : ε ≤ ε0 := (hε_lt.trans_le (min_le_left _ _)).le
        have hsp := hS_spec hε hε0
        have hlt_δ' : tstar ε < δ' := by
          by_contra hge; push Not at hge
          obtain ⟨w, hw, hwe⟩ := hsp.2.1
          have hnw : ‖w - u‖ < ρ := by
            calc ‖w - u‖ = ‖A.symm (A (w - u))‖ := by rw [A.symm_apply_apply]
              _ ≤ Kinv * ‖A (w - u)‖ := hKinv _
              _ ≤ Kinv * ε := mul_le_mul_of_nonneg_left hw hKinv_pos.le
              _ < ρ := by
                have : ε < ρ / Kinv := hε_lt.trans_le (min_le_right _ _)
                nlinarith [div_mul_cancel₀ ρ hKinv_pos.ne']
          exact hη (hwe ▸ hρ (by rwa [mem_ball, dist_eq_norm])) ⟨tstar ε, ⟨hge, hsp.1.2.le⟩, rfl⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hsp.1.1]
        exact lt_of_lt_of_le hlt_δ' (min_le_left δ 1)
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hε0_pos)] with ε (hε : 0 < ε) hε0
        exact (hS_spec hε hε0).1.1
    have hbd_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        tstar ε ∈ Ioo (0 : ℝ) 1 ∧ φ (c (tstar ε)) = σ (tstar ε) ∧
        c (tstar ε) ∈ W ∩ upperHalf ∧ ‖A (c (tstar ε) - u)‖ = ε ∧
        (∀ t ∈ Ioc (tstar ε) 1, σ t ∉ φ '' E ε) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hε0_pos),
        htstar_t0.eventually hc_eq] with ε (hε : 0 < ε) hε0 ⟨hcW, hc_pos, hφc⟩
      have hsp := hS_spec hε hε0
      have hle : ‖A (c (tstar ε) - u)‖ ≤ ε := by
        obtain ⟨w, hw, hwe⟩ := hsp.2.1
        have hwb := hball_sub hε hε0 w hw
        have heq_w : w = c (tstar ε) := hchart.2.2.2.1 ⟨hwb.1, hwb.2.le⟩ ⟨hcW, hc_pos.le⟩ (hwe.trans hφc.symm)
        rwa [← heq_w]
      have heq_ε : ‖A (c (tstar ε) - u)‖ = ε := by
        refine le_antisymm hle ?_
        by_contra hlt; push Not at hlt
        let Uo : Set Plane := {w : Plane | ‖A (w - u)‖ < ε}
        have hUo : IsOpen Uo := isOpen_lt (hA_c.comp (continuous_id.sub continuous_const)).norm continuous_const
        have hnear_t : φ '' ((W ∩ upperHalf) ∩ Uo) ∈ 𝓝[M] φ (c (tstar ε)) := by
          obtain ⟨U, hUopen, hUeq⟩ := hchart.2.2.2.2.2
          have hx : φ (c (tstar ε)) ∈ M ∩ U := by rw [← hUeq]; exact ⟨c (tstar ε), ⟨hcW, hc_pos.le⟩, rfl⟩
          have he' := hchart.2.2.2.2.1.map_nhds_eq ⟨c (tstar ε), ⟨hcW, hc_pos.le⟩⟩
          change map ((W ∩ upperHalf).domRestrict φ) _ = 𝓝[range ((W ∩ upperHalf).domRestrict φ)] φ (c (tstar ε)) at he'
          rw [range_domRestrict, hUeq,
            nhdsWithin_inter_of_mem' (s := M) (a := φ (c (tstar ε))) (t := U)
              (mem_nhdsWithin_of_mem_nhds (hUopen.mem_nhds hx.2))] at he'
          rw [← he']
          exact Filter.mem_map.mpr (Filter.mem_of_superset
            ((continuous_subtype_val (p := fun w => w ∈ W ∩ upperHalf)).continuousAt.preimage_mem_nhds (hUo.mem_nhds hlt))
            fun w hw => ⟨w.val, ⟨w.property, hw⟩, rfl⟩)
        have hσ_t : Tendsto σ (𝓝[>] (tstar ε)) (𝓝[M] φ (c (tstar ε))) := by
          rw [hφc]
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · exact (hσc.continuousWithinAt ⟨hsp.1.1.le, hsp.1.2.le⟩).tendsto.mono_left
              (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (by
                filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hsp.1.2)] with t (ht0 : tstar ε < t) (ht1 : t ≤ 1)
                exact ⟨hsp.1.1.le.trans ht0.le, ht1⟩)))
          · filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds hsp.1.2), self_mem_nhdsWithin] with t ht1 (ht0 : tstar ε < t)
            exact hσm ⟨(hsp.1.1.trans ht0).le, ht1⟩
        have hev : ∀ᶠ t : ℝ in 𝓝[>] (tstar ε), σ t ∈ φ '' ((W ∩ upperHalf) ∩ Uo) ∧ tstar ε < t ∧ t ≤ 1 :=
          (hσ_t.eventually hnear_t).and ((show ∀ᶠ t : ℝ in 𝓝[>] (tstar ε), tstar ε < t from self_mem_nhdsWithin).and
            (nhdsWithin_le_nhds (Iic_mem_nhds hsp.1.2)))
        obtain ⟨t1, ⟨w, ⟨_, hwu⟩, hwe⟩, ht1_gt, ht1_le⟩ := hev.exists
        exact hsp.2.2 t1 ⟨ht1_gt, ht1_le⟩ ⟨w, show ‖A (w - u)‖ ≤ ε from le_of_lt hwu, hwe⟩
      exact ⟨hsp.1, hφc, ⟨hcW, hc_pos.le⟩, heq_ε, hsp.2.2⟩
    have hdir_t : Tendsto (fun ε : ℝ => pToC (ε⁻¹ • A (c (tstar ε) - u))) (𝓝[>] 0)
        (𝓝 (Complex.exp ((α0 : ℝ) * Complex.I))) := by
      rw [← hα0_e]
      have hslope : Tendsto (fun ε : ℝ => (tstar ε)⁻¹ • A (c (tstar ε) - u)) (𝓝[>] 0) (𝓝 (-(L • A g))) := by
        have hd : Tendsto (fun t : ℝ => t⁻¹ • (c t - u)) (𝓝[>] 0) (𝓝 (-(L • g))) := by
          have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hc_d).mono_left
            (nhdsWithin_mono (0 : ℝ) fun t (ht : 0 < t) => ⟨ht.le, ht.ne'⟩)
          exact hs.congr fun t => by simp [slope_def_module, hc0]
        have hcomp := (hA_c.continuousAt.tendsto.comp hd).comp htstar_t0
        simpa [Function.comp_def, map_smul, map_neg] using hcomp
      have hratio : Tendsto (fun ε : ℝ => ε / tstar ε) (𝓝[>] 0) (𝓝 L) := by
        have hn := hslope.norm
        have hnorm_lim : ‖-(L • A g)‖ = L := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hL.le, hAg, mul_one]
        rw [hnorm_lim] at hn
        refine hn.congr' ?_
        filter_upwards [hbd_ev, self_mem_nhdsWithin] with ε ⟨hI, _, _, heq_ε, _⟩ (hε : 0 < ε)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hI.1.le), heq_ε, div_eq_inv_mul]
      have hdir_p : Tendsto (fun ε : ℝ => ε⁻¹ • A (c (tstar ε) - u)) (𝓝[>] 0) (𝓝 (-(A g))) := by
        have hmul := (hratio.inv₀ hL.ne').smul hslope
        have hlim : L⁻¹ • -(L • A g) = -(A g) := by rw [smul_neg, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
        rw [hlim] at hmul
        refine hmul.congr' ?_
        filter_upwards [hbd_ev, self_mem_nhdsWithin] with ε ⟨hI, _, _, _, _⟩ (hε : 0 < ε)
        rw [smul_smul]
        have hsc : (ε / tstar ε)⁻¹ * (tstar ε)⁻¹ = ε⁻¹ := by field_simp [hI.1.ne', hε.ne']
        rw [hsc]
      exact (pToC_cont.continuousAt.tendsto.comp hdir_p).trans (by
        have : pToC (-(A g)) = -pToC (A g) := Complex.ext rfl rfl
        rw [this])
    have hnorm_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖pToC (ε⁻¹ • A (c (tstar ε) - u))‖ = 1 := by
      filter_upwards [hbd_ev, self_mem_nhdsWithin] with ε ⟨_, _, _, heq_ε, _⟩ (hε : 0 < ε)
      rw [pToC_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), heq_ε, inv_mul_cancel₀ hε.ne']
    filter_upwards [hbd_ev, eventually_exp_mem_Ioo hα0_m hgap hnorm_ev hdir_t] with ε h1 ⟨α, hαm, hαe⟩
    exact ⟨tstar ε, h1.1, α, hαm, h1.2.2.2.1, h1.2.1, h1.2.2.1, hαe, h1.2.2.2.2⟩
  have hga_ex := hexit (lt_trans harc_a.choose_spec.1.1 harc_a.choose_spec.1.2)
    (by linarith [h12_arc, hwrap_arc, harc_b.choose_spec.1.1, harc_b.choose_spec.1.2])
    hLa hva hpbd.1 hσa.1 hσa.2.1 hσa.2.2.1 hσa.2.2.2.1 hσa.2.2.2.2.1 hσa.2.2.2.2.2.1 hσa.2.2.2.2.2.2.1 hσa.2.2.2.2.2.2.2 harc_a
  have hgb_ex := hexit (lt_trans harc_b.choose_spec.1.1 harc_b.choose_spec.1.2)
    (by linarith [h12_arc, hwrap_arc, harc_a.choose_spec.1.1, harc_a.choose_spec.1.2])
    hLb hvb hpbd.2.1 hσb.1 hσb.2.1 hσb.2.2.1 hσb.2.2.2.1 hσb.2.2.2.2.1 hσb.2.2.2.2.2.1 hσb.2.2.2.2.2.2.1 hσb.2.2.2.2.2.2.2 harc_b
  have hgc_ex := hexit (lt_trans harc_c.choose_spec.1.1 harc_c.choose_spec.1.2)
    (by linarith [h12_arc, hwrap_arc, harc_b.choose_spec.1.1, harc_b.choose_spec.1.2])
    hLc hvc hpbd.2.2.1 hσc.1 hσc.2.1 hσc.2.2.1 hσc.2.2.2.1 hσc.2.2.2.2.1 hσc.2.2.2.2.2.1 hσc.2.2.2.2.2.2.1 hσc.2.2.2.2.2.2.2 harc_c
  have hgd_ex := hexit (lt_trans harc_d.choose_spec.1.1 harc_d.choose_spec.1.2)
    (by linarith [h12_arc, hwrap_arc, harc_a.choose_spec.1.1, harc_a.choose_spec.1.2])
    hLd hvd hpbd.2.2.2 hσd.1 hσd.2.1 hσd.2.2.1 hσd.2.2.2.1 hσd.2.2.2.2.1 hσd.2.2.2.2.2.1 hσd.2.2.2.2.2.2.1 hσd.2.2.2.2.2.2.2 harc_d
  have hpick : ∃ ε : ℝ, ((_ ∧ _) ∧ _ ∧ _) :=
    ((hga_ex.and (hgb_ex.and (hgc_ex.and hgd_ex))).and
      ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Iic_mem_nhds hε0_pos)))).exists
  obtain ⟨ε, ⟨⟨ta, hta, αa, hαa_m, hna, hφa, hca_m, hea, hnoa⟩,
    ⟨tb, htb, αb, hαb_m, hnb, hφb, hcb_m, heb, hnob⟩,
    ⟨tc, htc, αc, hαc_m, hnc, hφc, hcc_m, hec, hnoc⟩,
    ⟨td, htd, αd, hαd_m, hnd, hφd, hcd_m, hed, hnod⟩⟩, hε_pos, hε0⟩ := hpick
  let arcPt : ℝ → EuclideanSpace ℝ (Fin N) := fun θ =>
    φ (u + ε • A.symm (cToP' (Complex.exp ((θ : ℝ) * Complex.I))))
  have harc_w : ∀ θ : ℝ, ‖A (u + ε • A.symm (cToP' (Complex.exp ((θ : ℝ) * Complex.I))) - u)‖ = ε := fun θ => by
    have : u + ε • A.symm (cToP' (Complex.exp ((θ : ℝ) * Complex.I))) - u =
        ε • A.symm (cToP' (Complex.exp ((θ : ℝ) * Complex.I))) := by abel
    rw [this, map_smul, A.apply_symm_apply, norm_smul, Real.norm_of_nonneg hε_pos.le,
      cToP'_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
  have harc_M : ∀ θ : ℝ, arcPt θ ∈ M := fun θ => by
    have hwb := hball_sub hε_pos hε0 _ (harc_w θ).le
    obtain ⟨U, -, hUe⟩ := hchart.2.2.2.2.2
    exact (by rw [← hUe]; exact ⟨_, ⟨hwb.1, hwb.2.le⟩, rfl⟩ : arcPt θ ∈ M ∩ U).1
  have harc_eq : ∀ {c : Plane} {α : ℝ}, pToC (ε⁻¹ • A (c - u)) = Complex.exp ((α : ℝ) * Complex.I) →
      φ c = arcPt α := fun {c α} h => by
    congr 1
    have h1 : ε⁻¹ • A (c - u) = cToP' (Complex.exp ((α : ℝ) * Complex.I)) := by rw [← h, cToP'_pToC]
    have h2 : A (c - u) = ε • cToP' (Complex.exp ((α : ℝ) * Complex.I)) := by
      have := congrArg (ε • ·) h1; rwa [smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul] at this
    have h3 : c - u = ε • A.symm (cToP' (Complex.exp ((α : ℝ) * Complex.I))) := by
      have := congrArg A.symm h2; simpa [map_smul] using this
    exact eq_add_of_sub_eq' h3
  have harc_cont : Continuous (fun θ : ℝ => pToC (e ⟨arcPt θ, harc_M θ⟩).val) := by
    have hinner : Continuous (fun θ : ℝ => u + ε • A.symm (cToP' (Complex.exp ((θ : ℝ) * Complex.I)))) :=
      continuous_const.add ((hAinv_c.comp (cToP'_cont.comp (by fun_prop))).const_smul ε)
    have hφc : Continuous (fun θ : ℝ => arcPt θ) :=
      continuousOn_univ.mp (hchart.2.1.continuousOn.comp hinner.continuousOn
        fun θ _ => (hball_sub hε_pos hε0 _ (harc_w θ).le).1)
    exact pToC_cont.comp (continuous_subtype_val.comp (e.continuous.comp (hφc.subtype_mk harc_M)))
  let α := splicePath e φ u A ε σa σc ta tc αa αc (fun θ _ => harc_M θ) hσa.2.1 hσc.2.1
  let β := splicePath e φ u A ε σb σd tb td αb αd (fun θ _ => harc_M θ) hσb.2.1 hσd.2.1
  have hsp_cont : ∀ {σ0 σ1 : ℝ → EuclideanSpace ℝ (Fin N)} {t0 t1 α0 α1 : ℝ},
      t0 ∈ Ioo (0 : ℝ) 1 → t1 ∈ Ioo (0 : ℝ) 1 →
      ∀ (h0 : MapsTo σ0 (Icc 0 1) M) (h1 : MapsTo σ1 (Icc 0 1) M),
      ContinuousOn σ0 (Icc 0 1) → ContinuousOn σ1 (Icc 0 1) →
      σ0 t0 = arcPt α0 → σ1 t1 = arcPt α1 →
      ContinuousOn (splicePath e φ u A ε σ0 σ1 t0 t1 α0 α1 (fun θ _ => harc_M θ) h0 h1) (Icc (-1) 1) := by
    intro σ0 σ1 t0 t1 α0 α1 ht0 ht1 h0 h1 hc0 hc1 hσ0_eq hc1_eq
    have hL : ContinuousOn (splicePath e φ u A ε σ0 σ1 t0 t1 α0 α1 (fun θ _ => harc_M θ) h0 h1) (Icc (-1) (-1 / 2)) := by
      have hτc : Continuous (fun s : ℝ => max 0 (min 1 (t0 + (-1 / 2 - s) * (2 * (1 - t0))))) := by fun_prop
      have hs0 : Continuous (fun s : ℝ => σ0 (max 0 (min 1 (t0 + (-1 / 2 - s) * (2 * (1 - t0)))))) :=
        continuousOn_univ.mp (hc0.comp hτc.continuousOn fun _ _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
      exact (pToC_cont.comp (continuous_subtype_val.comp (e.continuous.comp
        (hs0.subtype_mk fun s => h0 ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)))).continuousOn.congr
        fun s hs => by simp [splicePath, hs.2]
    have hM_c : ContinuousOn (splicePath e φ u A ε σ0 σ1 t0 t1 α0 α1 (fun θ _ => harc_M θ) h0 h1) (Icc (-1 / 2) (1 / 2)) := by
      have hm : Continuous (fun s : ℝ => pToC (e ⟨arcPt ((1 / 2 - s) * α0 + (1 / 2 + s) * α1), harc_M _⟩).val) :=
        harc_cont.comp (by fun_prop)
      refine hm.continuousOn.congr fun s hs => ?_
      dsimp only [splicePath]
      split_ifs with h1' h2'
      · have hs_eq : s = -1 / 2 := le_antisymm h1' hs.1; subst hs_eq
        simp only [sub_self, zero_mul, add_zero, max_eq_right ht0.1.le, min_eq_right ht0.2.le]
        have : (1 / 2 - (-1 / 2 : ℝ)) * α0 + (1 / 2 + (-1 / 2 : ℝ)) * α1 = α0 := by ring
        rw [this]; exact congrArg (fun x => pToC (e x).val) (Subtype.ext (by dsimp only; exact hσ0_eq))
      · rfl
      · linarith [hs.2]
    have hR : ContinuousOn (splicePath e φ u A ε σ0 σ1 t0 t1 α0 α1 (fun θ _ => harc_M θ) h0 h1) (Icc (1 / 2) 1) := by
      have hτc : Continuous (fun s : ℝ => max 0 (min 1 (t1 + (s - 1 / 2) * (2 * (1 - t1))))) := by fun_prop
      have hs1 : Continuous (fun s : ℝ => σ1 (max 0 (min 1 (t1 + (s - 1 / 2) * (2 * (1 - t1)))))) :=
        continuousOn_univ.mp (hc1.comp hτc.continuousOn fun _ _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
      refine (pToC_cont.comp (continuous_subtype_val.comp (e.continuous.comp
        (hs1.subtype_mk fun s => h1 ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)))).continuousOn.congr fun s hs => ?_
      dsimp only [splicePath]
      split_ifs with h1' h2'
      · linarith [hs.1]
      · have hs_eq : s = 1 / 2 := le_antisymm h2' hs.1; subst hs_eq
        refine congrArg (fun x => pToC (e x).val) (Subtype.ext ?_)
        change arcPt ((1 / 2 - (1 / 2 : ℝ)) * α0 + (1 / 2 + (1 / 2 : ℝ)) * α1) =
          σ1 (max 0 (min 1 (t1 + ((1 / 2 : ℝ) - 1 / 2) * (2 * (1 - t1)))))
        have hth : (1 / 2 - (1 / 2 : ℝ)) * α0 + (1 / 2 + (1 / 2 : ℝ)) * α1 = α1 := by ring
        have htm : max (0 : ℝ) (min 1 (t1 + ((1 / 2 : ℝ) - 1 / 2) * (2 * (1 - t1)))) = t1 := by
          rw [show t1 + ((1 / 2 : ℝ) - 1 / 2) * (2 * (1 - t1)) = t1 by ring, min_eq_right ht1.2.le, max_eq_right ht1.1.le]
        rw [hth, htm, hc1_eq]
      · rfl
    have h12' := hL.union_of_isClosed hM_c isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h12'
    have h123 := h12'.union_of_isClosed hR isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h123
  have hα_cont := hsp_cont hta htc hσa.2.1 hσc.2.1 hσa.1 hσc.1 (hφa.symm.trans (harc_eq hea)) (hφc.symm.trans (harc_eq hec))
  have hβ_cont := hsp_cont htb htd hσb.2.1 hσd.2.1 hσb.1 hσd.1 (hφb.symm.trans (harc_eq heb)) (hφd.symm.trans (harc_eq hed))
  have hα_bd : ∀ s ∈ Icc (-1 : ℝ) 1, ‖α s‖ ≤ 1 := fun s _ => by
    dsimp only [α, splicePath]; split_ifs <;> (rw [pToC_norm]; simpa only [mem_closedBall, dist_zero_right] using (e _).property)
  have hβ_bd : ∀ t ∈ Icc (-1 : ℝ) 1, ‖β t‖ ≤ 1 := fun t _ => by
    dsimp only [β, splicePath]; split_ifs <;> (rw [pToC_norm]; simpa only [mem_closedBall, dist_zero_right] using (e _).property)
  have hα0 : α (-1) = Complex.exp (θa * Complex.I) := by
    rw [← hza]; dsimp only [α, splicePath]; rw [dif_pos (by norm_num)]
    refine congrArg (fun x => pToC (e x).val) (Subtype.ext ?_)
    have he1 : max (0 : ℝ) (min 1 (ta + (-1 / 2 - (-1 : ℝ)) * (2 * (1 - ta)))) = 1 := by
      have : ta + (-1 / 2 - (-1 : ℝ)) * (2 * (1 - ta)) = 1 := by ring
      rw [this]; norm_num
    change σa (max 0 (min 1 (ta + (-1 / 2 - (-1 : ℝ)) * (2 * (1 - ta))))) = pa
    rw [he1, hσa.2.2.2.1]
  have hα1 : α 1 = Complex.exp (θc * Complex.I) := by
    rw [← hzc]; dsimp only [α, splicePath]; rw [dif_neg (by norm_num), dif_neg (by norm_num)]
    refine congrArg (fun x => pToC (e x).val) (Subtype.ext ?_)
    have he1 : max (0 : ℝ) (min 1 (tc + ((1 : ℝ) - 1 / 2) * (2 * (1 - tc)))) = 1 := by
      have : tc + ((1 : ℝ) - 1 / 2) * (2 * (1 - tc)) = 1 := by ring
      rw [this]; norm_num
    change σc (max 0 (min 1 (tc + ((1 : ℝ) - 1 / 2) * (2 * (1 - tc))))) = pc
    rw [he1, hσc.2.2.2.1]
  have hβ0 : β (-1) = Complex.exp (θb * Complex.I) := by
    rw [← hzb]; dsimp only [β, splicePath]; rw [dif_pos (by norm_num)]
    refine congrArg (fun x => pToC (e x).val) (Subtype.ext ?_)
    have he1 : max (0 : ℝ) (min 1 (tb + (-1 / 2 - (-1 : ℝ)) * (2 * (1 - tb)))) = 1 := by
      have : tb + (-1 / 2 - (-1 : ℝ)) * (2 * (1 - tb)) = 1 := by ring
      rw [this]; norm_num
    change σb (max 0 (min 1 (tb + (-1 / 2 - (-1 : ℝ)) * (2 * (1 - tb))))) = pb
    rw [he1, hσb.2.2.2.1]
  have hβ1 : β 1 = Complex.exp (θd * Complex.I) := by
    rw [← hzd]; dsimp only [β, splicePath]; rw [dif_neg (by norm_num), dif_neg (by norm_num)]
    refine congrArg (fun x => pToC (e x).val) (Subtype.ext ?_)
    have he1 : max (0 : ℝ) (min 1 (td + ((1 : ℝ) - 1 / 2) * (2 * (1 - td)))) = 1 := by
      have : td + ((1 : ℝ) - 1 / 2) * (2 * (1 - td)) = 1 := by ring
      rw [this]; norm_num
    change σd (max 0 (min 1 (td + ((1 : ℝ) - 1 / 2) * (2 * (1 - td))))) = pd
    rw [he1, hσd.2.2.2.1]
  obtain ⟨s, hs, t, ht, hst⟩ := h_four h01 h12 h23 h30 rfl rfl rfl rfl hα_cont hβ_cont hα_bd hβ_bd hα0 hα1 hβ0 hβ1
  have harc_disj : ∀ {θ1 θ2 : ℝ}, θ1 ∈ Icc a1 b1 → θ2 ∈ Icc a2 b2 → arcPt θ1 ≠ arcPt θ2 := fun {θ1 θ2} h1 h2 heq => by
    have hw1 := hball_sub hε_pos hε0 _ (harc_w θ1).le
    have hw2 := hball_sub hε_pos hε0 _ (harc_w θ2).le
    have hinv := hchart.2.2.2.1 ⟨hw1.1, hw1.2.le⟩ ⟨hw2.1, hw2.2.le⟩ heq
    have := congrArg (fun w => pToC (ε⁻¹ • A (w - u))) hinv
    have hs1 : ε⁻¹ • A (u + ε • A.symm (cToP' (Complex.exp ((θ1 : ℝ) * Complex.I))) - u) = cToP' (Complex.exp ((θ1 : ℝ) * Complex.I)) := by
      simp [map_smul, smul_smul, inv_mul_cancel₀ hε_pos.ne']
    have hs2 : ε⁻¹ • A (u + ε • A.symm (cToP' (Complex.exp ((θ2 : ℝ) * Complex.I))) - u) = cToP' (Complex.exp ((θ2 : ℝ) * Complex.I)) := by
      simp [map_smul, smul_smul, inv_mul_cancel₀ hε_pos.ne']
    rw [hs1, hs2, pToC_cToP', pToC_cToP'] at this
    exact exp_ne_of_disjoint_arcs h12_arc hwrap_arc h1 h2 this
  have hpeq : ∀ {x y : ↥M}, pToC (e x).val = pToC (e y).val → x.val = y.val := fun {x y} h =>
    congrArg Subtype.val (e.injective (Subtype.ext (by rw [← cToP'_pToC (e x).val, ← cToP'_pToC (e y).val, h])))
  have hτ_mem : ∀ {s0 t0 : ℝ}, t0 ∈ Ioo (0 : ℝ) 1 → s0 ∈ Icc (-1 : ℝ) (-1 / 2) →
      let τ := t0 + (-1 / 2 - s0) * (2 * (1 - t0))
      τ ∈ Icc t0 1 ∧ max 0 (min 1 τ) = τ := fun {s0 t0} ht0 hs0 => by
    have hge : t0 ≤ t0 + (-1 / 2 - s0) * (2 * (1 - t0)) := by nlinarith [hs0.2, ht0.2]
    have hle : t0 + (-1 / 2 - s0) * (2 * (1 - t0)) ≤ 1 := by nlinarith [hs0.1, ht0.2]
    exact ⟨⟨hge, hle⟩, by rw [min_eq_right hle, max_eq_right (ht0.1.le.trans hge)]⟩
  have hτ_memR : ∀ {s0 t0 : ℝ}, t0 ∈ Ioo (0 : ℝ) 1 → s0 ∈ Icc (1 / 2 : ℝ) 1 →
      let τ := t0 + (s0 - 1 / 2) * (2 * (1 - t0))
      τ ∈ Icc t0 1 ∧ max 0 (min 1 τ) = τ := fun {s0 t0} ht0 hs0 => by
    have hge : t0 ≤ t0 + (s0 - 1 / 2) * (2 * (1 - t0)) := by nlinarith [hs0.1, ht0.2]
    have hle : t0 + (s0 - 1 / 2) * (2 * (1 - t0)) ≤ 1 := by nlinarith [hs0.2, ht0.2]
    exact ⟨⟨hge, hle⟩, by rw [min_eq_right hle, max_eq_right (ht0.1.le.trans hge)]⟩
  by_cases hs1 : s ≤ -1 / 2
  · have hτs := hτ_mem hta ⟨hs.1, hs1⟩
    by_cases ht1 : t ≤ -1 / 2
    · have hτt := hτ_mem htb ⟨ht.1, ht1⟩
      dsimp only [α, β, splicePath] at hst
      rw [dif_pos hs1, dif_pos ht1] at hst
      exact Or.inl ⟨_, ⟨hta.1.trans_le hτs.1.1, hτs.1.2⟩, _, ⟨htb.1.trans_le hτt.1.1, hτt.1.2⟩, by
        have := hpeq hst; simpa only [hτs.2, hτt.2] using this⟩
    · by_cases ht2 : t ≤ 1 / 2
      · exfalso
        dsimp only [α, β, splicePath] at hst
        rw [dif_pos hs1, dif_neg ht1, dif_pos ht2] at hst
        have hm := hpeq hst; simp only [hτs.2] at hm
        set θt := (1 / 2 - t) * αb + (1 / 2 + t) * αd
        have hθt : θt ∈ Icc a2 b2 := comb_mem_Icc (le_of_not_ge ht1) ht2 hαb_m hαd_m
        rcases hτs.1.1.eq_or_lt with heq_t | hlt_t
        · exact harc_disj ⟨hαa_m.1.le, hαa_m.2.le⟩ hθt (by rw [← harc_eq hea, hφa, heq_t, hm])
        · exact hnoa _ ⟨hlt_t, hτs.1.2⟩ ⟨_, (harc_w θt).le, hm.symm⟩
      · have hτt := hτ_memR htd ⟨le_of_not_ge ht2, ht.2⟩
        dsimp only [α, β, splicePath] at hst
        rw [dif_pos hs1, dif_neg ht1, dif_neg ht2] at hst
        exact Or.inr (Or.inl ⟨_, ⟨hta.1.trans_le hτs.1.1, hτs.1.2⟩, _, ⟨htd.1.trans_le hτt.1.1, hτt.1.2⟩, by
          have := hpeq hst; simpa only [hτs.2, hτt.2] using this⟩)
  · by_cases hs2 : s ≤ 1 / 2
    · exfalso
      set θs := (1 / 2 - s) * αa + (1 / 2 + s) * αc
      have hθs : θs ∈ Icc a1 b1 := comb_mem_Icc (le_of_not_ge hs1) hs2 hαa_m hαc_m
      by_cases ht1 : t ≤ -1 / 2
      · have hτt := hτ_mem htb ⟨ht.1, ht1⟩
        dsimp only [α, β, splicePath] at hst
        rw [dif_neg hs1, dif_pos hs2, dif_pos ht1] at hst
        have hm := hpeq hst; simp only [hτt.2] at hm
        rcases hτt.1.1.eq_or_lt with heq_t | hlt_t
        · exact harc_disj hθs ⟨hαb_m.1.le, hαb_m.2.le⟩
            (by rw [show arcPt θs = σb (tb + (-1 / 2 - t) * (2 * (1 - tb))) from hm, ← heq_t, ← hφb, harc_eq heb])
        · exact hnob _ ⟨hlt_t, hτt.1.2⟩ ⟨_, (harc_w θs).le, hm⟩
      · by_cases ht2 : t ≤ 1 / 2
        · dsimp only [α, β, splicePath] at hst
          rw [dif_neg hs1, dif_pos hs2, dif_neg ht1, dif_pos ht2] at hst
          set θt := (1 / 2 - t) * αb + (1 / 2 + t) * αd
          have hθt : θt ∈ Icc a2 b2 := comb_mem_Icc (le_of_not_ge ht1) ht2 hαb_m hαd_m
          exact harc_disj hθs hθt (hpeq hst)
        · have hτt := hτ_memR htd ⟨le_of_not_ge ht2, ht.2⟩
          dsimp only [α, β, splicePath] at hst
          rw [dif_neg hs1, dif_pos hs2, dif_neg ht1, dif_neg ht2] at hst
          have hm := hpeq hst; simp only [hτt.2] at hm
          rcases hτt.1.1.eq_or_lt with heq_t | hlt_t
          · exact harc_disj hθs ⟨hαd_m.1.le, hαd_m.2.le⟩
              (by rw [show arcPt θs = σd (td + (t - 1 / 2) * (2 * (1 - td))) from hm, ← heq_t, ← hφd, harc_eq hed])
          · exact hnod _ ⟨hlt_t, hτt.1.2⟩ ⟨_, (harc_w θs).le, hm⟩
    · have hτs := hτ_memR htc ⟨le_of_not_ge hs2, hs.2⟩
      by_cases ht1 : t ≤ -1 / 2
      · have hτt := hτ_mem htb ⟨ht.1, ht1⟩
        dsimp only [α, β, splicePath] at hst
        rw [dif_neg hs1, dif_neg hs2, dif_pos ht1] at hst
        exact Or.inr (Or.inr (Or.inl ⟨_, ⟨htc.1.trans_le hτs.1.1, hτs.1.2⟩, _, ⟨htb.1.trans_le hτt.1.1, hτt.1.2⟩, by
          have := hpeq hst; simpa only [hτs.2, hτt.2] using this⟩))
      · by_cases ht2 : t ≤ 1 / 2
        · exfalso
          dsimp only [α, β, splicePath] at hst
          rw [dif_neg hs1, dif_neg hs2, dif_neg ht1, dif_pos ht2] at hst
          have hm := hpeq hst; simp only [hτs.2] at hm
          set θt := (1 / 2 - t) * αb + (1 / 2 + t) * αd
          have hθt : θt ∈ Icc a2 b2 := comb_mem_Icc (le_of_not_ge ht1) ht2 hαb_m hαd_m
          rcases hτs.1.1.eq_or_lt with heq_t | hlt_t
          · exact harc_disj ⟨hαc_m.1.le, hαc_m.2.le⟩ hθt (by rw [← harc_eq hec, hφc, heq_t, hm])
          · exact hnoc _ ⟨hlt_t, hτs.1.2⟩ ⟨_, (harc_w θt).le, hm.symm⟩
        · have hτt := hτ_memR htd ⟨le_of_not_ge ht2, ht.2⟩
          dsimp only [α, β, splicePath] at hst
          rw [dif_neg hs1, dif_neg hs2, dif_neg ht1, dif_neg ht2] at hst
          exact Or.inr (Or.inr (Or.inr ⟨_, ⟨htc.1.trans_le hτs.1.1, hτs.1.2⟩, _, ⟨htd.1.trans_le hτt.1.1, hτt.1.2⟩, by
            have := hpeq hst; simpa only [hτs.2, hτt.2] using this⟩))

end FillingArea.PointwiseAssembly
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
open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace FillingArea.PointwiseGlue

variable {N : ℕ}

private noncomputable def e0 : Plane := EuclideanSpace.single 0 1
private noncomputable def e1 : Plane := EuclideanSpace.single 1 1
private noncomputable def pToC (v : Plane) : ℂ := ⟨v 0, v 1⟩
private noncomputable def cToP (z : ℂ) : Plane := z.re • e0 + z.im • e1

private lemma pToC_norm (v : Plane) : ‖pToC v‖ = ‖v‖ := by
  have hsq : ‖pToC v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
    simp [pToC, Fin.sum_univ_two, pow_two]
  nlinarith [norm_nonneg (pToC v), norm_nonneg v]

private lemma cToP_norm (z : ℂ) : ‖cToP z‖ = ‖z‖ := by
  have hsq : ‖cToP z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [cToP, e0, e1, Fin.sum_univ_two, pow_two]
  nlinarith [norm_nonneg (cToP z), norm_nonneg z]

private lemma pToC_cToP (z : ℂ) : pToC (cToP z) = z := Complex.ext (by simp [pToC, cToP, e0, e1]) (by simp [pToC, cToP, e0, e1])
private lemma cToP_pToC (v : Plane) : cToP (pToC v) = v := by
  ext i; fin_cases i
  · change (pToC v).re * (1 : ℝ) + (pToC v).im * (0 : ℝ) = v 0; simp [pToC]
  · change (pToC v).re * (0 : ℝ) + (pToC v).im * (1 : ℝ) = v 1; simp [pToC]

private lemma pToC_cont : Continuous pToC :=
  ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add
    ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mul (continuous_const (y := Complex.I)))).congr
    fun v => Complex.ext (by simp [pToC]) (by simp [pToC])

private lemma cToP_cont : Continuous cToP :=
  (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)

/-- Angle in `[0, 2π)` of a unit complex number. -/
noncomputable def arg01 (z : ℂ) : ℝ :=
  if 0 ≤ z.im then Real.arccos z.re else 2 * π - Real.arccos z.re

lemma arg01_mem_Ico {z : ℂ} (hz : ‖z‖ = 1) : arg01 z ∈ Ico 0 (2 * π) := by
  have hre : -1 ≤ z.re ∧ z.re ≤ 1 := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  have h0 : 0 ≤ Real.arccos z.re := Real.arccos_nonneg z.re
  have hpi : Real.arccos z.re ≤ π := Real.arccos_le_pi z.re
  unfold arg01; split_ifs with h
  · exact ⟨h0, by linarith [Real.pi_pos]⟩
  · have hpos : 0 < Real.arccos z.re := by
      by_contra h0'; push Not at h0'
      have heq0 : Real.arccos z.re = 0 := le_antisymm h0' h0
      have hre1 : z.re = 1 := by rw [← Real.cos_arccos hre.1 hre.2, heq0, Real.cos_zero]
      have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq z; rw [Complex.normSq_apply, hz] at this; nlinarith
      have : z.im = 0 := by nlinarith
      exact h this.ge
    exact ⟨by linarith, by linarith⟩

lemma exp_arg01 {z : ℂ} (hz : ‖z‖ = 1) : Complex.exp ((arg01 z : ℝ) * Complex.I) = z := by
  have hre : -1 ≤ z.re ∧ z.re ≤ 1 := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z; rw [Complex.normSq_apply, hz] at this; nlinarith
  have hsin_eq : Real.sin (Real.arccos z.re) = |z.im| := by
    have hs := Real.sin_arccos z.re
    rw [hs, show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    unfold arg01; split_ifs with h
    · exact Real.cos_arccos hre.1 hre.2
    · rw [show 2 * π - Real.arccos z.re = -Real.arccos z.re + 2 * π by ring, Real.cos_add_two_pi, Real.cos_neg]
      exact Real.cos_arccos hre.1 hre.2
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
    unfold arg01; split_ifs with h
    · rw [hsin_eq, abs_of_nonneg h]
    · push Not at h
      rw [show 2 * π - Real.arccos z.re = -Real.arccos z.re + 2 * π by ring, Real.sin_add_two_pi, Real.sin_neg,
        hsin_eq, abs_of_neg h, neg_neg]

lemma continuousOn_arg01_slit : ContinuousOn arg01 {z : ℂ | ‖z‖ = 1 ∧ z ≠ 1} := by
  intro z ⟨hzn, hz1⟩
  have hre : Continuous fun w : ℂ => Real.arccos w.re := Real.continuous_arccos.comp Complex.continuous_re
  by_cases him : 0 < z.im
  · have hopen : {w : ℂ | 0 < w.im} ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds him
    refine (hre.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [hopen] with w hw; simp [arg01, hw.le]
  · by_cases him' : z.im < 0
    · have hopen : {w : ℂ | w.im < 0} ∈ 𝓝 z := (isOpen_lt Complex.continuous_im continuous_const).mem_nhds him'
      refine (((continuous_const (y := 2 * π)).sub hre).continuousAt.congr ?_).continuousWithinAt
      filter_upwards [hopen] with w hw; simp [arg01, not_le_of_gt hw]
    · have him0 : z.im = 0 := le_antisymm (not_lt.mp him) (not_lt.mp him')
      have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq z; rw [Complex.normSq_apply, hzn] at this; nlinarith
      have hre_m1 : z.re = -1 := by
        rcases sq_eq_one_iff.mp (by nlinarith : z.re ^ 2 = 1) with h1 | hm1
        · exfalso; exact hz1 (Complex.ext h1 him0)
        · exact hm1
      have hval : arg01 z = π := by simp [arg01, him0, hre_m1]
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hrc : ContinuousAt (fun w : ℂ => Real.arccos w.re) z := hre.continuousAt
      obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp (hrc.tendsto.eventually (Metric.ball_mem_nhds (Real.arccos z.re) hε))
      refine ⟨δ, hδ, fun w _ hdw => ?_⟩
      have hdist : |Real.arccos w.re - π| < ε := by
        have := h hdw
        change dist (Real.arccos w.re) (Real.arccos z.re) < ε at this
        rwa [Real.dist_eq, hre_m1, Real.arccos_neg_one] at this
      rw [Real.dist_eq, hval]; unfold arg01; split_ifs
      · exact hdist
      · rw [show 2 * π - Real.arccos w.re - π = -(Real.arccos w.re - π) by ring, abs_neg]; exact hdist

/-- Adjust a disk homeomorphism `e : M ≃ₜ closedBall 0 1` by a rotation and optional reflection
so that `t ↦ pToC (e' (g t))` runs strictly counterclockwise starting at `1 = exp (0 * I)`. -/
lemma exists_ccw_homeo
    {M : Set (EuclideanSpace ℝ (Fin N))}
    (e : ↥M ≃ₜ ↥(closedBall (0 : Plane) 1))
    (hbd_eq : (fun p : ↥M => (e p).val) '' {p : ↥M | p.val ∈ boundary M} = sphere (0 : Plane) 1)
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hlip : LipschitzOnWith 1 g (Icc 0 (2 * π)))
    (hfull : g '' Icc 0 (2 * π) = boundary M)
    (hsimple : ∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π), x < y → g x = g y → x = 0 ∧ y = 2 * π) :
    ∃ (e' : ↥M ≃ₜ ↥(closedBall (0 : Plane) 1)) (θ : ℝ → ℝ),
      (∀ t ∈ Ico 0 (2 * π), ∃ hM : g t ∈ M, pToC (e' ⟨g t, hM⟩).val = Complex.exp ((θ t : ℝ) * Complex.I)) ∧
      (∀ t ∈ Ico 0 (2 * π), θ t ∈ Ico 0 (2 * π)) ∧
      StrictMonoOn θ (Ico 0 (2 * π)) ∧
      ((fun p : ↥M => (e' p).val) '' {p : ↥M | p.val ∈ boundary M} = sphere (0 : Plane) 1) := by
  have hgM : ∀ t ∈ Icc 0 (2 * π), g t ∈ M := by
    intro t ht
    have hbd : g t ∈ boundary M := hfull ▸ ⟨t, ht, rfl⟩
    obtain ⟨W, ψ, hψ, u, huW, hu1, hψu⟩ := hbd
    obtain ⟨U, -, hU⟩ := hψ.2.2.2.2.2
    rw [← hψu]
    exact (show ψ u ∈ M ∩ U by rw [← hU]; exact ⟨u, ⟨huW, le_of_eq hu1.symm⟩, rfl⟩).1
  let p0 : ↥M := ⟨g 0, hgM 0 ⟨le_rfl, by positivity⟩⟩
  let w0 : ℂ := pToC (e p0).val
  have hw0_n : ‖w0‖ = 1 := by
    have : (e p0).val ∈ sphere (0 : Plane) 1 := hbd_eq ▸ ⟨p0, hfull ▸ ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, rfl⟩
    rw [mem_sphere, dist_zero_right] at this
    change ‖pToC (e p0).val‖ = 1; rw [pToC_norm]; exact this
  have hw0_ne : w0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hw0_n; norm_num at hw0_n
  let rot : ↥(closedBall (0 : Plane) 1) ≃ₜ ↥(closedBall (0 : Plane) 1) :=
    { toFun := fun q => ⟨cToP (w0⁻¹ * pToC q.val), by
        rw [mem_closedBall, dist_zero_right, cToP_norm, norm_mul, norm_inv, hw0_n, inv_one, one_mul, pToC_norm]
        have := q.property; rwa [mem_closedBall, dist_zero_right] at this⟩
      invFun := fun q => ⟨cToP (w0 * pToC q.val), by
        rw [mem_closedBall, dist_zero_right, cToP_norm, norm_mul, hw0_n, one_mul, pToC_norm]
        have := q.property; rwa [mem_closedBall, dist_zero_right] at this⟩
      left_inv := fun q => Subtype.ext (by simp [pToC_cToP, hw0_ne, cToP_pToC])
      right_inv := fun q => Subtype.ext (by simp [pToC_cToP, hw0_ne, cToP_pToC])
      continuous_toFun := (cToP_cont.comp (continuous_const.mul (pToC_cont.comp continuous_subtype_val))).subtype_mk fun q => by
        rw [mem_closedBall, dist_zero_right]; dsimp only [Function.comp_apply, Pi.mul_apply]
        rw [cToP_norm, norm_mul, norm_inv, hw0_n, inv_one, one_mul, pToC_norm]
        exact mem_closedBall_zero_iff.mp q.property
      continuous_invFun := (cToP_cont.comp (continuous_const.mul (pToC_cont.comp continuous_subtype_val))).subtype_mk fun q => by
        rw [mem_closedBall, dist_zero_right]; dsimp only [Function.comp_apply, Pi.mul_apply]
        rw [cToP_norm, norm_mul, hw0_n, one_mul, pToC_norm]
        exact mem_closedBall_zero_iff.mp q.property }
  let er : ↥M ≃ₜ ↥(closedBall (0 : Plane) 1) := e.trans rot
  have hbd_er : (fun p : ↥M => (er p).val) '' {p : ↥M | p.val ∈ boundary M} = sphere (0 : Plane) 1 := by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : (e p).val ∈ sphere (0 : Plane) 1 := hbd_eq ▸ ⟨p, hp, rfl⟩
      rw [mem_sphere, dist_zero_right] at hp' ⊢
      change ‖cToP (w0⁻¹ * pToC (e p).val)‖ = 1
      rw [cToP_norm, norm_mul, norm_inv, hw0_n, inv_one, one_mul, pToC_norm, hp']
    · intro hq
      have hq' : cToP (w0 * pToC q) ∈ sphere (0 : Plane) 1 := by
        rw [mem_sphere, dist_zero_right] at hq ⊢
        rw [cToP_norm, norm_mul, hw0_n, one_mul, pToC_norm, hq]
      obtain ⟨p, hp, hpe⟩ := hbd_eq.symm ▸ hq'
      dsimp only at hpe
      refine ⟨p, hp, ?_⟩
      change cToP (w0⁻¹ * pToC (e p).val) = q
      rw [hpe, pToC_cToP, inv_mul_cancel_left₀ hw0_ne, cToP_pToC]
  let θ0 : ℝ → ℝ := fun t => if h : t ∈ Icc 0 (2 * π) then arg01 (pToC (er ⟨g t, hgM t h⟩).val) else 0
  have hθ0_0 : θ0 0 = 0 := by
    have hm : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
    simp only [θ0, dif_pos hm]
    have hv : pToC (er ⟨g 0, hgM 0 hm⟩).val = 1 := by
      change pToC (cToP (w0⁻¹ * w0)) = 1; rw [pToC_cToP, inv_mul_cancel₀ hw0_ne]
    simp [hv, arg01]
  have hnorm_er : ∀ t (ht : t ∈ Icc 0 (2 * π)), ‖pToC (er ⟨g t, hgM t ht⟩).val‖ = 1 := fun t ht => by
    have : (er ⟨g t, hgM t ht⟩).val ∈ sphere (0 : Plane) 1 := hbd_er ▸ ⟨⟨g t, hgM t ht⟩, hfull ▸ ⟨t, ht, rfl⟩, rfl⟩
    rw [mem_sphere, dist_zero_right] at this; rw [pToC_norm]; exact this
  have hne1 : ∀ t (ht : t ∈ Ioo 0 (2 * π)), pToC (er ⟨g t, hgM t (Ioo_subset_Icc_self ht)⟩).val ≠ 1 := fun t ht h1 => by
    have h0m : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
    have hv0 : pToC (er ⟨g 0, hgM 0 h0m⟩).val = 1 := by
      change pToC (cToP (w0⁻¹ * w0)) = 1; rw [pToC_cToP, inv_mul_cancel₀ hw0_ne]
    have heq_er : er ⟨g t, hgM t (Ioo_subset_Icc_self ht)⟩ = er ⟨g 0, hgM 0 h0m⟩ :=
      Subtype.ext (by have := congrArg cToP (h1.trans hv0.symm); simpa [cToP_pToC] using this)
    have hge : g 0 = g t := (congrArg Subtype.val (er.injective heq_er)).symm
    have hres := hsimple 0 h0m t (Ioo_subset_Icc_self ht) ht.1 hge
    linarith [hres.2, ht.2]
  have hθ0_exp : ∀ t (ht : t ∈ Ico 0 (2 * π)),
      pToC (er ⟨g t, hgM t (Ico_subset_Icc_self ht)⟩).val = Complex.exp ((θ0 t : ℝ) * Complex.I) := fun t ht => by
    simp only [θ0, dif_pos (Ico_subset_Icc_self ht)]
    exact (exp_arg01 (hnorm_er t (Ico_subset_Icc_self ht))).symm
  have hθ0_pos : ∀ t ∈ Ioo 0 (2 * π), 0 < θ0 t := fun t ht => by
    have h0 := (arg01_mem_Ico (hnorm_er t (Ioo_subset_Icc_self ht))).1
    have hnn : 0 ≤ θ0 t := by dsimp only [θ0]; rw [dif_pos (Ioo_subset_Icc_self ht)]; exact h0
    refine lt_of_le_of_ne hnn fun heq => ?_
    have := hθ0_exp t ⟨ht.1.le, ht.2⟩
    rw [← heq] at this; simp at this
    exact hne1 t ht this
  have hθ0_c : ContinuousOn θ0 (Ioo 0 (2 * π)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hgc : Continuous (fun w : ↥(Ioo (0 : ℝ) (2 * π)) =>
        pToC (er ⟨g w.val, hgM w.val (Ioo_subset_Icc_self w.property)⟩).val) :=
      pToC_cont.comp (continuous_subtype_val.comp (er.continuous.comp
        ((continuousOn_iff_continuous_domRestrict.mp (hlip.continuousOn.mono Ioo_subset_Icc_self)).subtype_mk fun w =>
        hgM w.val (Ioo_subset_Icc_self w.property))))
    have harg := continuousOn_arg01_slit.comp_continuous hgc fun w => ⟨hnorm_er w.val (Ioo_subset_Icc_self w.property), hne1 w.val w.property⟩
    exact harg.congr fun w => by
      dsimp only [Function.comp_apply, Set.domRestrict_apply, θ0]
      rw [dif_pos (Ioo_subset_Icc_self w.property)]
  have hθ0_inj : InjOn θ0 (Ioo 0 (2 * π)) := fun s hs t ht hst => by
    have heq : er ⟨g s, hgM s (Ioo_subset_Icc_self hs)⟩ = er ⟨g t, hgM t (Ioo_subset_Icc_self ht)⟩ :=
      Subtype.ext (by
        have h1 : pToC (er ⟨g s, hgM s (Ioo_subset_Icc_self hs)⟩).val =
            pToC (er ⟨g t, hgM t (Ioo_subset_Icc_self ht)⟩).val :=
          (hθ0_exp s ⟨hs.1.le, hs.2⟩).trans (by rw [hst]; exact (hθ0_exp t ⟨ht.1.le, ht.2⟩).symm)
        have := congrArg cToP h1; simpa only [cToP_pToC] using this)
    have hge : g s = g t := congrArg Subtype.val (er.injective heq)
    rcases lt_trichotomy s t with hlt | hEq | hgt
    · linarith [(hsimple s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht) hlt hge).1, hs.1]
    · exact hEq
    · linarith [(hsimple t (Ioo_subset_Icc_self ht) s (Ioo_subset_Icc_self hs) hgt hge.symm).1, ht.1]
  have hmono_or_anti : StrictMonoOn θ0 (Ioo 0 (2 * π)) ∨ StrictAntiOn θ0 (Ioo 0 (2 * π)) := by
    have hsm : ∀ (f : ℝ → ℝ), ContinuousOn f (Ioo 0 (2 * π)) → InjOn f (Ioo 0 (2 * π)) →
        (∃ x ∈ Ioo 0 (2 * π), ∃ y ∈ Ioo 0 (2 * π), x < y ∧ f x < f y) → StrictMonoOn f (Ioo 0 (2 * π)) := by
      intro f hfc hfi ⟨x0, hx0, y0, hy0, hxy0, hfx0⟩
      have h_tri : ∀ {a b c : ℝ}, a ∈ Ioo 0 (2 * π) → b ∈ Ioo 0 (2 * π) → c ∈ Ioo 0 (2 * π) →
          a < b → b < c → (f a < f b ↔ f b < f c) := fun {a b c} ha hb hc hab hbc => by
        constructor <;> intro h
        · by_contra hn; have hgt : f c < f b := lt_of_le_of_ne (not_lt.mp hn) fun e => hbc.ne' (hfi hc hb e)
          rcases le_total (f a) (f c) with l | l
          · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hab.le (hfc.mono (Icc_subset_Ioo ha.1 hb.2)) ⟨l, hgt.le⟩
            linarith [hw.2, hfi (Icc_subset_Ioo ha.1 hb.2 hw) hc hwe]
          · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hbc.le (hfc.mono (Icc_subset_Ioo hb.1 hc.2)) ⟨l, h.le⟩
            linarith [hw.1, hfi (Icc_subset_Ioo hb.1 hc.2 hw) ha hwe]
        · by_contra hn; have hgt : f b < f a := lt_of_le_of_ne (not_lt.mp hn) fun e => hab.ne' (hfi hb ha e)
          rcases le_total (f a) (f c) with l | l
          · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hbc.le (hfc.mono (Icc_subset_Ioo hb.1 hc.2)) ⟨hgt.le, l⟩
            linarith [hw.1, hfi (Icc_subset_Ioo hb.1 hc.2 hw) ha hwe]
          · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hab.le (hfc.mono (Icc_subset_Ioo ha.1 hb.2)) ⟨h.le, l⟩
            linarith [hw.2, hfi (Icc_subset_Ioo ha.1 hb.2 hw) hc hwe]
      have h_pair : ∀ {a b : ℝ}, a ∈ Ioo 0 (2 * π) → b ∈ Ioo 0 (2 * π) → a < b → f a < f b := by
        intro a b ha hb hab
        have h_from : ∀ {p q : ℝ}, p ∈ Ioo 0 (2 * π) → q ∈ Ioo 0 (2 * π) → p < q → f p < f q →
            ∀ {r : ℝ}, r ∈ Ioo 0 (2 * π) → q < r → f q < f r := fun hp hq hpq hfpq _ hr hqr =>
          (h_tri hp hq hr hpq hqr).mp hfpq
        have h_back : ∀ {p q : ℝ}, p ∈ Ioo 0 (2 * π) → q ∈ Ioo 0 (2 * π) → p < q → f p < f q →
            ∀ {r : ℝ}, r ∈ Ioo 0 (2 * π) → r < p → f r < f p := fun hp hq hpq hfpq _ hr hrp =>
          (h_tri hr hp hq hrp hpq).mpr hfpq
        have h_mid : ∀ {p q : ℝ}, p ∈ Ioo 0 (2 * π) → q ∈ Ioo 0 (2 * π) → p < q → f p < f q →
            ∀ {r : ℝ}, r ∈ Ioo 0 (2 * π) → p < r → r < q → f p < f r ∧ f r < f q := fun {p q} hp hq hpq hfpq {r} hr hpr hrq => by
          have h1 : f p < f r := by
            by_contra hn; have hlt : f r < f p := lt_of_le_of_ne (not_lt.mp hn) fun e => hpr.ne' (hfi hr hp e)
            obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hrq.le (hfc.mono (Icc_subset_Ioo hr.1 hq.2)) ⟨hlt.le, hfpq.le⟩
            linarith [hw.1, hfi (Icc_subset_Ioo hr.1 hq.2 hw) hp hwe]
          exact ⟨h1, (h_tri hp hr hq hpr hrq).mp h1⟩
        have h_ge : ∀ {r : ℝ}, r ∈ Ioo 0 (2 * π) → x0 < r → f x0 < f r := fun {r} hr hxr => by
          rcases lt_trichotomy r y0 with h | rfl | h
          · exact (h_mid hx0 hy0 hxy0 hfx0 hr hxr h).1
          · exact hfx0
          · exact hfx0.trans (h_from hx0 hy0 hxy0 hfx0 hr h)
        have h_le : ∀ {r : ℝ}, r ∈ Ioo 0 (2 * π) → r < x0 → f r < f x0 := fun {r} hr hrx =>
          h_back hx0 hy0 hxy0 hfx0 hr hrx
        rcases lt_trichotomy a x0 with hax | rfl | hxa
        · rcases lt_trichotomy b x0 with hbx | rfl | hxb
          · exact (h_mid ha hx0 hax (h_le ha hax) hb hab hbx).1
          · exact h_le ha hax
          · exact (h_le ha hax).trans (h_ge hb hxb)
        · exact h_ge hb hab
        · exact (h_mid hx0 hb (hxa.trans hab) (h_ge hb (hxa.trans hab)) ha hxa hab).2
      exact fun a ha b hb hab => h_pair ha hb hab
    have hpi_m : π ∈ Ioo 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    have h1_m : π / 2 ∈ Ioo 0 (2 * π) := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hne : θ0 (π / 2) ≠ θ0 π := fun e => (by linarith [Real.pi_pos] : π / 2 ≠ π) (hθ0_inj h1_m hpi_m e)
    rcases lt_or_gt_of_ne hne with hinc | hdec
    · exact Or.inl (hsm θ0 hθ0_c hθ0_inj ⟨π / 2, h1_m, π, hpi_m, by linarith [Real.pi_pos], hinc⟩)
    · have hsm' := hsm (fun t => -θ0 t) hθ0_c.neg (fun a ha b hb e => hθ0_inj ha hb (neg_injective e))
        ⟨π / 2, h1_m, π, hpi_m, by linarith [Real.pi_pos], neg_lt_neg hdec⟩
      exact Or.inr fun a ha b hb hab => neg_lt_neg_iff.mp (hsm' ha hb hab)
  rcases hmono_or_anti with hmono | hanti
  · refine ⟨er, θ0, fun t ht => ⟨hgM t (Ico_subset_Icc_self ht), hθ0_exp t ht⟩,
      fun t ht => by simp only [θ0, dif_pos (Ico_subset_Icc_self ht)]; exact arg01_mem_Ico (hnorm_er t (Ico_subset_Icc_self ht)),
      fun s hs t ht hst => by
        rcases hs.1.eq_or_lt with rfl | hsp
        · rw [hθ0_0]; exact hθ0_pos t ⟨hst, ht.2⟩
        · exact hmono ⟨hsp, hs.2⟩ ⟨hsp.trans hst, ht.2⟩ hst,
      hbd_er⟩
  · -- Conjugate `er`!
    let conjH : ↥(closedBall (0 : Plane) 1) ≃ₜ ↥(closedBall (0 : Plane) 1) :=
      { toFun := fun q => ⟨cToP (starRingEnd ℂ (pToC q.val)), by
          rw [mem_closedBall, dist_zero_right, cToP_norm, Complex.norm_conj, pToC_norm]
          have := q.property; rwa [mem_closedBall, dist_zero_right] at this⟩
        invFun := fun q => ⟨cToP (starRingEnd ℂ (pToC q.val)), by
          rw [mem_closedBall, dist_zero_right, cToP_norm, Complex.norm_conj, pToC_norm]
          have := q.property; rwa [mem_closedBall, dist_zero_right] at this⟩
        left_inv := fun q => Subtype.ext (by simp [pToC_cToP, cToP_pToC])
        right_inv := fun q => Subtype.ext (by simp [pToC_cToP, cToP_pToC])
        continuous_toFun := (cToP_cont.comp (Complex.continuous_conj.comp (pToC_cont.comp continuous_subtype_val))).subtype_mk fun q => by
          rw [mem_closedBall, dist_zero_right]; dsimp only [Function.comp_apply]
          rw [cToP_norm, Complex.norm_conj, pToC_norm]
          exact mem_closedBall_zero_iff.mp q.property
        continuous_invFun := (cToP_cont.comp (Complex.continuous_conj.comp (pToC_cont.comp continuous_subtype_val))).subtype_mk fun q => by
          rw [mem_closedBall, dist_zero_right]; dsimp only [Function.comp_apply]
          rw [cToP_norm, Complex.norm_conj, pToC_norm]
          exact mem_closedBall_zero_iff.mp q.property }
    let ec := er.trans conjH
    let θ1 : ℝ → ℝ := fun t => if t = 0 then 0 else 2 * π - θ0 t
    have hθ0_lt : ∀ t ∈ Ioo 0 (2 * π), θ0 t < 2 * π := fun t ht => by
      dsimp only [θ0]; rw [dif_pos (Ioo_subset_Icc_self ht)]
      exact (arg01_mem_Ico (hnorm_er t (Ioo_subset_Icc_self ht))).2
    refine ⟨ec, θ1, fun t ht => ⟨hgM t (Ico_subset_Icc_self ht), ?_⟩, fun t ht => ?_, fun s hs t ht hst => ?_, ?_⟩
    · change pToC (cToP (starRingEnd ℂ (pToC (er ⟨g t, hgM t (Ico_subset_Icc_self ht)⟩).val))) = Complex.exp ((θ1 t : ℝ) * Complex.I)
      rw [pToC_cToP, hθ0_exp t ht]
      dsimp only [θ1]; split_ifs with h0
      · subst h0; rw [hθ0_0]; simp
      · rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, Complex.exp_sub]
        have h2pi_e : Complex.exp ((2 : ℂ) * (π : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
        rw [h2pi_e, one_div, ← Complex.exp_neg, ← Complex.conj_ofReal]
        rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
    · dsimp only [θ1]; split_ifs with h0
      · exact ⟨le_rfl, by positivity⟩
      · have htp : t ∈ Ioo 0 (2 * π) := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), ht.2⟩
        exact ⟨by linarith [hθ0_lt t htp], by linarith [hθ0_pos t htp]⟩
    · dsimp only [θ1]
      rcases hs.1.eq_or_lt with rfl | hsp
      · rw [if_pos rfl, if_neg hst.ne']; linarith [hθ0_lt t ⟨hst, ht.2⟩]
      · rw [if_neg hsp.ne', if_neg (hsp.trans hst).ne']
        linarith [hanti ⟨hsp, hs.2⟩ ⟨hsp.trans hst, ht.2⟩ hst]
    · ext q; constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' : (er p).val ∈ sphere (0 : Plane) 1 := hbd_er ▸ ⟨p, hp, rfl⟩
        rw [mem_sphere, dist_zero_right] at hp' ⊢
        change ‖cToP (starRingEnd ℂ (pToC (er p).val))‖ = 1
        rw [cToP_norm, Complex.norm_conj, pToC_norm, hp']
      · intro hq
        have hq' : cToP (starRingEnd ℂ (pToC q)) ∈ sphere (0 : Plane) 1 := by
          rw [mem_sphere, dist_zero_right] at hq ⊢
          rw [cToP_norm, Complex.norm_conj, pToC_norm, hq]
        obtain ⟨p, hp, hpe⟩ := hbd_er.symm ▸ hq'
        dsimp only at hpe
        exact ⟨p, hp, by change cToP (starRingEnd ℂ (pToC (er p).val)) = q; rw [hpe, pToC_cToP, Complex.conj_conj, cToP_pToC]⟩

end FillingArea.PointwiseGlue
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

private lemma linearEquiv_of_injective_plane (T : Plane →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hi : Function.Injective T) :
    ∃ (L : Plane →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) (A : Plane ≃ₗ[ℝ] Plane),
      (∀ v, T v = L (A v)) ∧
      |LinearMap.det A.toLinearMap| = Real.sqrt (FillingArea.Surface.gramMatrix (φ := fun w => T w) 0).det := by
  obtain ⟨L, A0, hLA, hdet⟩ := FillingArea.ChartArea.factor_injective_clm T hi
  have hA_inj : Function.Injective A0 := fun x y hxy =>
    hi (by rw [hLA x, hLA y, hxy])
  have hA_surj : Function.Surjective A0 := LinearMap.injective_iff_surjective.mp hA_inj
  refine ⟨L, LinearEquiv.ofBijective A0 ⟨hA_inj, hA_surj⟩, hLA, ?_⟩
  change |LinearMap.det A0| = _
  rw [hdet]; congr 2; ext i j
  simp [FillingArea.Surface.gramMatrix, T.hasFDerivAt.fderiv]

private lemma measurableSet_upperHalf' : MeasurableSet upperHalf :=
  measurableSet_le measurable_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable

/-- A smooth compact surface chart `φ` maps `W ∩ {0 < u 1}` outside `boundary M`. -/
private lemma interior_not_boundary {M : Set (EuclideanSpace ℝ (Fin N))} {W : Set Plane}
    {φ : Plane → EuclideanSpace ℝ (Fin N)} (hch : IsChart M W φ)
    {u : Plane} (hu : u ∈ W ∩ upperHalf) (hpos : 0 < u 1) : φ u ∉ boundary M := by
  rintro ⟨V, ψ, hψ, v, hvW, hv0, hve⟩
  have := (FillingArea.AtlasStokes.boundary_iff_of_overlap hch hψ hu ⟨hvW, le_of_eq hv0.symm⟩ hve.symm).mpr hv0
  linarith

/-- Pointwise a.e. polygon area bound inside a single smooth chart `φ` on `W ∩ upperHalf`. -/
private lemma pointwise_ae_bound_chart
    {M : Set (EuclideanSpace ℝ (Fin N))} (hcomp : IsCompact M) (hsurf : IsSurfaceWithBoundary M)
    (he : ↥M ≃ₜ ↥(closedBall (0 : Plane) 1))
    {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hlip : LipschitzOnWith 1 g (Icc 0 (2 * π)))
    (hfull : g '' Icc 0 (2 * π) = boundary M)
    (hseam : g 0 = g (2 * π))
    (hsimple : ∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π), x < y → g x = g y → x = 0 ∧ y = 2 * π)
    (hdist : ∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π),
      intrinsicDist M (g x) (g y) = ENNReal.ofReal (min |y - x| (2 * π - |y - x|)))
    {W : Set Plane} {φ : Plane → EuclideanSpace ℝ (Fin N)} (hch : IsChart M W φ)
    {n : ℕ} (hn : 2 ≤ n) :
    let t : Fin (2 * n) → ℝ := fun i => (i.val : ℝ) * (π / n)
    let p : Fin (2 * n) → EuclideanSpace ℝ (Fin N) := fun i => g (t i)
    let f : Fin (2 * n) → Plane → ℝ := fun i u => (intrinsicDist M (φ u) (p i)).toReal
    ∀ᵐ u ∂(volume.restrict (W ∩ upperHalf)),
      |(1 / 2 : ℝ) * ∑ i : Fin (2 * n), jac2 (f i) (f ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩) u| ≤
        π * FillingArea.Surface.areaDensity φ u := by
  intro t p f
  have h2n_pos : 0 < 2 * n := by omega
  have ht_mem : ∀ i : Fin (2 * n), t i ∈ Ico 0 (2 * π) := fun i => by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlt : (i.val : ℝ) < 2 * n := by exact_mod_cast i.isLt
    exact ⟨by dsimp [t]; positivity, by
      dsimp [t]; rw [show (2 : ℝ) * π = (2 * n : ℝ) * (π / n) by field_simp [hn_pos.ne']]; nlinarith [div_pos Real.pi_pos hn_pos]⟩
  have hp_bd : ∀ i : Fin (2 * n), p i ∈ boundary M := fun i =>
    hfull ▸ ⟨t i, Ico_subset_Icc_self (ht_mem i), rfl⟩
  have hp_M : ∀ i : Fin (2 * n), p i ∈ M := fun i => by
    obtain ⟨V, ψ, hψ, v, hvW, hv0, hve⟩ := hp_bd i
    obtain ⟨U, -, hU⟩ := hψ.2.2.2.2.2
    rw [← hve]; exact (show ψ v ∈ M ∩ U by rw [← hU]; exact ⟨v, ⟨hvW, le_of_eq hv0.symm⟩, rfl⟩).1
  have hM_conn : IsConnected M := by
    have hcp : IsPreconnected (univ : Set ↥(closedBall (0 : Plane) 1)) := by
      haveI : PreconnectedSpace ↥(closedBall (0 : Plane) 1) :=
        isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : Plane) 1).isPreconnected
      exact isPreconnected_univ
    have h1 : IsConnected (he.symm '' (univ : Set ↥(closedBall (0 : Plane) 1))) :=
      ⟨⟨he.symm ⟨0, mem_closedBall_self zero_le_one⟩, ⟨⟨0, mem_closedBall_self zero_le_one⟩, trivial, rfl⟩⟩,
        hcp.image he.symm he.symm.continuous.continuousOn⟩
    simpa [image_univ, Subtype.range_coe] using h1.image Subtype.val continuous_subtype_val.continuousOn
  -- Adjust `e` to be CCW on `boundary M`!
  have hbd_eq : (fun q : ↥M => (he q).val) '' {q : ↥M | q.val ∈ boundary M} = sphere (0 : Plane) 1 :=
    FillingArea.CrossingBridge.boundary_homeo_sphere hsurf he fun hr hc hi =>
      FillingArea.InvarianceOfDomain.mem_interior_image_closedBall hr hc hi
  obtain ⟨e', θ, hθ_exp, hθ_Ico, hθ_mono, hbd_e'⟩ :=
    FillingArea.PointwiseGlue.exists_ccw_homeo he hbd_eq hlip hfull hsimple
  -- Almost every `u ∈ W ∩ upperHalf` has `0 < u 1` AND all `f i` differentiable at `u`!
  have h_ae_diff : ∀ᵐ u ∂(volume.restrict (W ∩ upperHalf)), ∀ i : Fin (2 * n), DifferentiableAt ℝ (f i) u := by
    let Q : Set (ℚ × ℚ × ℚ) := {q | 0 < (q.2.2 : ℝ) ∧
      closedBall (FillingArea.GlobalStokesLimit.LocalGreen.mkP (q.1 : ℝ) (q.2.1 : ℝ)) (q.2.2 : ℝ) ⊆ W ∩ {w : Plane | 0 < w 1}}
    have hcov : W ∩ {w : Plane | 0 < w 1} ⊆
        ⋃ q : ↥Q, ball (FillingArea.GlobalStokesLimit.LocalGreen.mkP (q.val.1 : ℝ) (q.val.2.1 : ℝ)) (q.val.2.2 : ℝ) := by
      intro w ⟨hwW, hw1⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
        ((hch.1.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds ⟨hwW, hw1⟩)
      obtain ⟨rq, hrq1, hrq2⟩ := exists_rat_btwn (show 0 < r / 4 by positivity)
      obtain ⟨xq, hxq1, hxq2⟩ := exists_rat_btwn (show w 0 - rq / 2 < w 0 + rq / 2 by linarith)
      obtain ⟨yq, hyq1, hyq2⟩ := exists_rat_btwn (show w 1 - rq / 2 < w 1 + rq / 2 by linarith)
      let c := FillingArea.GlobalStokesLimit.LocalGreen.mkP (xq : ℝ) (yq : ℝ)
      have hcw_sq : ‖c - w‖ ^ 2 = ((xq : ℝ) - w 0) ^ 2 + ((yq : ℝ) - w 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, c, pow_two]
      have hcw_lt : ‖c - w‖ < (rq : ℝ) := by
        have h1 : |((xq : ℝ) - w 0)| < (rq : ℝ) / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have h2 : |((yq : ℝ) - w 1)| < (rq : ℝ) / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have : ‖c - w‖ ^ 2 < ((rq : ℝ)) ^ 2 := by
          nlinarith [sq_abs ((xq : ℝ) - w 0), sq_abs ((yq : ℝ) - w 1), hcw_sq]
        nlinarith [norm_nonneg (c - w), show (0 : ℝ) < rq by exact_mod_cast hrq1]
      have hsub : closedBall c (rq : ℝ) ⊆ W ∩ {z : Plane | 0 < z 1} := fun z hz => hr_sub (by
        rw [mem_ball, dist_eq_norm]
        have hzc : ‖z - c‖ ≤ (rq : ℝ) := by simpa [mem_closedBall, dist_eq_norm] using hz
        calc ‖z - w‖ = ‖(z - c) + (c - w)‖ := by congr 1; abel
          _ ≤ ‖z - c‖ + ‖c - w‖ := norm_add_le _ _
          _ < 2 * (rq : ℝ) := by linarith
          _ < r := by linarith)
      refine mem_iUnion.mpr ⟨⟨(xq, yq, rq), hrq1, hsub⟩, ?_⟩
      rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hcw_lt
    have hfin_chart : ∀ u ∈ W ∩ upperHalf, ∀ q ∈ M, intrinsicDist M (φ u) q ≠ ⊤ := fun u hu q hq => by
      obtain ⟨U, -, hU⟩ := hch.2.2.2.2.2
      exact FillingArea.MinimizerGeom.intrinsicDist_ne_top_of_connected hsurf hM_conn
        (show φ u ∈ M ∩ U by rw [← hU]; exact ⟨u, hu, rfl⟩).1 hq
    have hball_ae : ∀ q : ↥Q, ∀ᵐ u ∂(volume.restrict (ball (FillingArea.GlobalStokesLimit.LocalGreen.mkP (q.val.1 : ℝ) (q.val.2.1 : ℝ)) (q.val.2.2 : ℝ))),
        ∀ i : Fin (2 * n), DifferentiableAt ℝ (f i) u := by
      intro q
      let c := FillingArea.GlobalStokesLimit.LocalGreen.mkP (q.val.1 : ℝ) (q.val.2.1 : ℝ)
      let rq : ℝ := q.val.2.2
      have hsub_UH : closedBall c rq ⊆ W ∩ upperHalf := fun z hz => ⟨(q.property.2 hz).1, show 0 ≤ z 1 from le_of_lt (q.property.2 hz).2⟩
      obtain ⟨K, hK⟩ := FillingArea.GlobalStokes.lipschitzOn_dist_chart hch (c := c) (r := 2 * rq)
        (by linarith [q.property.1]) (fun z hz => (q.property.2 (by rwa [mul_div_cancel_left₀ rq two_ne_zero] at hz)).1)
        FillingArea.MinimizerGeom.intrinsicDist_triangle FillingArea.MinimizerGeom.intrinsicDist_comm
        (fun {_ _} hseg {_} hC hbd => FillingArea.MinimizerGeom.intrinsicDist_chart_segment_le hch hseg hC hbd)
        (fun u hu {y} hy => hfin_chart u ⟨(q.property.2 (by simpa [mul_div_cancel_left₀] using hu.1)).1, hu.2⟩ y hy)
      refine ae_all_iff.mpr fun i => ?_
      obtain ⟨g_ext, hg_lip, hg_eq⟩ := FillingArea.GlobalStokesLimit.exists_lipschitz_ext
        ((hK (p i) (hp_M i)).mono (show closedBall c rq ⊆ closedBall c (2 * rq / 2) ∩ upperHalf by
          intro z hz; exact ⟨by simpa [mul_div_cancel_left₀] using hz, show 0 ≤ z 1 from le_of_lt (q.property.2 hz).2⟩))
      filter_upwards [ae_restrict_of_ae hg_lip.ae_differentiableAt, ae_restrict_mem measurableSet_ball] with u hu hub
      have hev : f i =ᶠ[𝓝 u] g_ext :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hub) fun w hw => (hg_eq w (ball_subset_closedBall hw)).symm
      exact hu.congr_of_eventuallyEq hev
    have h_ae_int : ∀ᵐ u ∂(volume.restrict (W ∩ {w : Plane | 0 < w 1})), ∀ i : Fin (2 * n), DifferentiableAt ℝ (f i) u := by
      haveI : Countable ↥Q := Subtype.countable
      have hbad : volume ((⋃ q : ↥Q, ball (FillingArea.GlobalStokesLimit.LocalGreen.mkP (q.val.1 : ℝ) (q.val.2.1 : ℝ)) (q.val.2.2 : ℝ)) ∩
          {u : Plane | ¬∀ i : Fin (2 * n), DifferentiableAt ℝ (f i) u}) = 0 := by
        rw [iUnion_inter]
        refine measure_iUnion_null fun q => ?_
        have hq := hball_ae q
        rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hq
        have hmono : ((ball (FillingArea.GlobalStokesLimit.LocalGreen.mkP (q.val.1 : ℝ) (q.val.2.1 : ℝ)) (q.val.2.2 : ℝ)) ∩
            {u : Plane | ¬∀ i : Fin (2 * n), DifferentiableAt ℝ (f i) u}) ⊆
            {u : Plane | ¬(u ∈ ball (FillingArea.GlobalStokesLimit.LocalGreen.mkP (q.val.1 : ℝ) (q.val.2.1 : ℝ)) (q.val.2.2 : ℝ) →
              ∀ i : Fin (2 * n), DifferentiableAt ℝ (f i) u)} := fun _ ⟨ha1, ha2⟩ h => ha2 (h ha1)
        exact nonpos_iff_eq_zero.mp ((measure_mono hmono).trans hq.le)
      have hU_m : MeasurableSet (⋃ q : ↥Q, ball (FillingArea.GlobalStokesLimit.LocalGreen.mkP (q.val.1 : ℝ) (q.val.2.1 : ℝ)) (q.val.2.2 : ℝ)) :=
        MeasurableSet.iUnion fun _ => measurableSet_ball
      have hU_ae : ∀ᵐ u ∂(volume.restrict (⋃ q : ↥Q, ball (FillingArea.GlobalStokesLimit.LocalGreen.mkP (q.val.1 : ℝ) (q.val.2.1 : ℝ)) (q.val.2.2 : ℝ))),
          ∀ i : Fin (2 * n), DifferentiableAt ℝ (f i) u := by
        rw [ae_restrict_iff' hU_m, ae_iff]
        exact nonpos_iff_eq_zero.mp ((measure_mono fun a ha => by
          simp only [mem_compl_iff, mem_setOf_eq, not_forall, Classical.not_imp] at ha
          exact ⟨ha.1, fun hall => by obtain ⟨i, hi⟩ := ha.2; exact hi (hall i)⟩).trans hbad.le)
      exact ae_restrict_of_ae_restrict_of_subset hcov hU_ae
    have heq_m : volume.restrict (W ∩ upperHalf) = volume.restrict (W ∩ {w : Plane | 0 < w 1}) := by
      refine Measure.restrict_congr_set ?_
      refine ae_eq_set.mpr ⟨?_, measure_mono_null (t := ∅) (fun w ⟨⟨hwW, hw1⟩, hnot⟩ => False.elim (hnot ⟨hwW, show 0 ≤ w 1 from le_of_lt hw1⟩)) measure_empty⟩
      refine measure_mono_null (t := {w : Plane | w 1 = 0}) ?_ plane_line_null
      rintro w ⟨⟨hwW, hwH⟩, hnot⟩
      exact le_antisymm (not_lt.mp fun hlt => hnot ⟨hwW, hlt⟩) hwH
    rwa [heq_m]
  filter_upwards [ae_pos_coord1' hch.1.measurableSet, h_ae_diff,
    ae_restrict_mem (hch.1.measurableSet.inter measurableSet_upperHalf')] with u hu1 hdiff huWH
  -- Factor `T = fderiv ℝ φ u = L ∘ A` with `L : Plane →ₗᵢ[ℝ] ℝ^N` and `A : Plane ≃ₗ[ℝ] Plane`.
  let T := fderiv ℝ φ u
  obtain ⟨L, A, hLA, hdetA⟩ := linearEquiv_of_injective_plane T (hch.2.2.1 u huWH)
  -- For each `i`, build the Riemannian gradient `g_i` and constant-speed minimizing curve `σ_i` lifted to `c_i`.
  have hfin_u : ∀ i : Fin (2 * n), intrinsicDist M (φ u) (p i) ≠ ⊤ := fun i => by
    obtain ⟨U, -, hU⟩ := hch.2.2.2.2.2
    exact FillingArea.MinimizerGeom.intrinsicDist_ne_top_of_connected hsurf hM_conn
      (show φ u ∈ M ∩ U by rw [← hU]; exact ⟨u, huWH, rfl⟩).1 (hp_M i)
  have hpos_u : ∀ i : Fin (2 * n), 0 < (intrinsicDist M (φ u) (p i)).toReal := fun i => by
    have hne : φ u ≠ p i := fun h => interior_not_boundary hch huWH hu1 (h ▸ hp_bd i)
    have hed : edist (φ u) (p i) ≤ intrinsicDist M (φ u) (p i) := by
      unfold intrinsicDist
      exact le_iInf fun γ => le_iInf fun _ => le_iInf fun _ => le_iInf fun h0 => le_iInf fun h1 => by
        simpa [h0, h1] using eVariationOn.edist_le γ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hd_pos : 0 < dist (φ u) (p i) := dist_pos.mpr hne
    have hle := ENNReal.toReal_mono (hfin_u i) hed
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hle
    linarith
  have hcurve_ex : ∀ i : Fin (2 * n), ∃ (gi : Plane) (σi : ℝ → EuclideanSpace ℝ (Fin N)) (ci : ℝ → Plane),
      (∀ v : Plane, inner ℝ (T gi) (T v) = fderiv ℝ (f i) u v) ∧
      ‖A gi‖ = 1 ∧
      ContinuousOn σi (Icc 0 1) ∧ MapsTo σi (Icc 0 1) M ∧ σi 0 = φ u ∧ σi 1 = p i ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, dist (σi s) (σi r) ≤ (f i u) * |r - s|) ∧
      (∀ r ∈ Icc (0 : ℝ) 1,
        (intrinsicDist M (σi r) (p i)).toReal = f i u * (1 - r) ∧
        (intrinsicDist M (φ u) (σi r)).toReal = f i u * r) ∧
      (∀ r ∈ Ioc (0 : ℝ) 1, σi r ≠ φ u) ∧
      ci 0 = u ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), ci r ∈ W ∧ 0 < (ci r) 1 ∧ φ (ci r) = σi r) ∧
      HasDerivWithinAt ci (-(f i u • gi)) (Ici 0) 0 := by
    intro i
    obtain ⟨gi, hgi_def, _⟩ := FillingArea.PointwiseBound.exists_riemannianGrad T L A hLA (fderiv ℝ (f i) u)
    obtain ⟨σi, hσc, hσm, hσ0, hσ1, hσv, hσlip⟩ :=
      FillingArea.MinimizerVel.exists_minimizing_curve hcomp (hfin_u i)
        (fun hc hv => FillingArea.Minimizers.reparam_lipschitz hc hv)
        (fun hL hm hl => FillingArea.Minimizers.arzela_ascoli_compact hcomp hL hm hl)
        (fun hl hb => FillingArea.Minimizers.eVariationOn_le_of_tendsto hl hb)
    have hdist_r : ∀ r ∈ Icc (0 : ℝ) 1,
        (intrinsicDist M (σi r) (p i)).toReal = f i u * (1 - r) ∧
        (intrinsicDist M (φ u) (σi r)).toReal = f i u * r := fun r hr =>
      FillingArea.MinimizerVel.dist_along_minimizer (hfin_u i) hσc hσm hσ0 hσ1 hσv hσlip
        FillingArea.MinimizerGeom.intrinsicDist_triangle hr
    have hne_u : ∀ r ∈ Ioc (0 : ℝ) 1, σi r ≠ φ u := fun r hr h0 => by
      have h1 := (hdist_r r ⟨hr.1.le, hr.2⟩).2
      rw [h0, FillingArea.MinimizerGeom.intrinsicDist_self (by
        obtain ⟨U, -, hU⟩ := hch.2.2.2.2.2; exact (show φ u ∈ M ∩ U by rw [← hU]; exact ⟨u, huWH, rfl⟩).1),
        ENNReal.toReal_zero] at h1
      nlinarith [hpos_u i, hr.1]
    -- Lift `σi` near `0` into `W ∩ {0 < w 1}` using `hch.2.2.2.2.1.toHomeomorph.symm`.
    let invφ := hch.2.2.2.2.1.toHomeomorph.symm
    obtain ⟨U, hUo, hUe⟩ := hch.2.2.2.2.2
    have hopen_int : {w : Plane | w ∈ W ∧ 0 < w 1} ∈ 𝓝 u :=
      (hch.1.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds ⟨huWH.1, hu1⟩
    have hnear : φ '' ((W ∩ upperHalf) ∩ {w : Plane | w ∈ W ∧ 0 < w 1}) ∈ 𝓝[M] φ u :=
      FillingArea.Surface.chartNear hch huWH hopen_int
    have hσ_t : Tendsto σi (𝓝[>] 0) (𝓝[M] φ u) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have h0c := (hσc 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
          (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun r hr => ⟨hr.1.le, hr.2.le⟩)))
        rwa [hσ0] at h0c,
        Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun r hr => hσm ⟨hr.1.le, hr.2.le⟩⟩
    classical
    let ci : ℝ → Plane := fun r =>
      if h : σi r ∈ φ '' (W ∩ upperHalf) then
        (invφ ⟨σi r, by obtain ⟨w, hw, hwe⟩ := h; exact ⟨⟨w, hw⟩, hwe⟩⟩).val
      else u
    have hci0 : ci 0 = u := by
      have hm : σi 0 ∈ φ '' (W ∩ upperHalf) := ⟨u, huWH, hσ0.symm⟩
      simp only [ci, dif_pos hm]
      have hfw : invφ.symm ⟨u, huWH⟩ = ⟨σi 0, ⟨⟨u, huWH⟩, hσ0.symm⟩⟩ := Subtype.ext hσ0.symm
      exact congrArg Subtype.val (invφ.apply_eq_iff_eq_symm_apply.mpr hfw.symm)
    have hci_eq : ∀ᶠ r in 𝓝[>] (0 : ℝ), ci r ∈ W ∧ 0 < (ci r) 1 ∧ φ (ci r) = σi r := by
      filter_upwards [hσ_t hnear] with r hr
      obtain ⟨w, ⟨hwWH, hwW, hw1⟩, hwe⟩ := hr
      have hm : σi r ∈ φ '' (W ∩ upperHalf) := ⟨w, hwWH, hwe⟩
      have hcr : ci r = w := by
        simp only [ci, dif_pos hm]
        have hfw : invφ.symm ⟨w, hwWH⟩ = ⟨σi r, ⟨⟨w, hwWH⟩, hwe⟩⟩ := Subtype.ext hwe
        exact congrArg Subtype.val (invφ.apply_eq_iff_eq_symm_apply.mpr hfw.symm)
      rw [hcr]; exact ⟨hwW, hw1, hwe⟩
    have hc_cont : Tendsto ci (𝓝[>] 0) (𝓝 u) :=
      Metric.tendsto_nhds.mpr fun ε hε => by
        have hnear_ε := FillingArea.Surface.chartNear hch huWH (ball_mem_nhds u hε)
        filter_upwards [hσ_t hnear_ε, hci_eq] with r ⟨w, ⟨hwWH, hwB⟩, hwe⟩ ⟨hcrW, hcr1, hφc⟩
        have heq_w : ci r = w := hch.2.2.2.1 ⟨hcrW, hcr1.le⟩ hwWH (hφc.trans hwe.symm)
        rw [heq_w]; exact mem_ball.mp hwB
    obtain ⟨hnorm_Tg, hci_d⟩ := FillingArea.MinimizerVel.hasDerivWithinAt_minimizer hch huWH.1 hu1
      (hfin_u i) (hpos_u i) hgi_def (hdiff i) (fun r hr => (hdist_r r hr).1) hσlip hσ0 hci0 hci_eq hc_cont
      (FillingArea.AreaFormula.exists_lower_bound_injective_clm T (hch.2.2.1 u huWH))
      (fun hseg _ hC hbd => FillingArea.MinimizerGeom.intrinsicDist_chart_segment_le hch hseg hC hbd)
      FillingArea.MinimizerGeom.intrinsicDist_triangle FillingArea.MinimizerGeom.intrinsicDist_comm
    have hnorm_Ag : ‖A gi‖ = 1 := by rw [← L.norm_map, ← hLA gi]; exact hnorm_Tg
    exact ⟨gi, σi, ci, hgi_def, hnorm_Ag, hσc, hσm, hσ0, hσ1, hσlip, hdist_r, hne_u, hci0, hci_eq, hci_d⟩
  choose gi σi ci hgi_def hnorm_Ag hσc hσm hσ0 hσ1 hσlip hdist_r hne_u hci0 hci_eq hci_d using hcurve_ex
  let v : Fin (2 * n) → ℂ := fun i => pToC (A (gi i))
  have hv_unit : ∀ i : Fin (2 * n), ‖v i‖ = 1 := fun i => by
    have : ‖pToC (A (gi i))‖ = ‖A (gi i)‖ := by
      have hsq : ‖pToC (A (gi i))‖ ^ 2 = ‖A (gi i)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]; simp [pToC, Fin.sum_univ_two, pow_two]
      nlinarith [norm_nonneg (pToC (A (gi i))), norm_nonneg (A (gi i))]
    rw [this, hnorm_Ag i]
  have hθ_t : ∀ i : Fin (2 * n), ∃ hM : p i ∈ M, FillingArea.PointwiseGlue.pToC (e' ⟨p i, hM⟩).val = Complex.exp ((θ (t i) : ℝ) * Complex.I) :=
    fun i => hθ_exp (t i) (ht_mem i)
  have h_eq_grad_of_inter : ∀ i j : Fin (2 * n),
      (∃ t1 ∈ Ioc (0 : ℝ) 1, ∃ t2 ∈ Ioc (0 : ℝ) 1, σi i t1 = σi j t2) → v i = v j := by
    intro i j ⟨t1, ht1, t2, ht2, heq⟩
    have hg_eq : gi i = gi j := FillingArea.PointwiseBound.eq_grad_of_inter hch huWH.1 hu1
      (hfin_u i) (hfin_u j) (hpos_u i) (hpos_u j) (hci0 i) (hci0 j) (hci_d i) (hci_d j)
      (hci_eq i) (hci_eq j) (hσc i) (hσc j) (hσm i) (hσm j) (hσ0 i) (hσ1 i) (hσ0 j) (hσ1 j)
      (hσlip i) (hσlip j) (hdist_r i) (hdist_r j)
      (fun τ c hτc hτm hτ0 hτ1 hτlip hτdist hc0 hceq hccont =>
        (FillingArea.MinimizerVel.hasDerivWithinAt_minimizer hch huWH.1 hu1 (hfin_u j) (hpos_u j)
          (hgi_def j) (hdiff j) hτdist hτlip hτ0 hc0 hceq hccont
          (FillingArea.AreaFormula.exists_lower_bound_injective_clm T (hch.2.2.1 u huWH))
          (fun hseg _ hC hbd => FillingArea.MinimizerGeom.intrinsicDist_chart_segment_le hch hseg hC hbd)
          FillingArea.MinimizerGeom.intrinsicDist_triangle FillingArea.MinimizerGeom.intrinsicDist_comm).2)
      FillingArea.MinimizerGeom.intrinsicDist_triangle ht1 ht2 heq
    simp [v, hg_eq]
  have h_four : ∀ {p0 p1 p2 p3 : ℂ} {θ0 θ1 θ2 θ3 : ℝ},
      θ0 < θ1 → θ1 < θ2 → θ2 < θ3 → θ3 < θ0 + 2 * π →
      p0 = Complex.exp (θ0 * Complex.I) → p1 = Complex.exp (θ1 * Complex.I) →
      p2 = Complex.exp (θ2 * Complex.I) → p3 = Complex.exp (θ3 * Complex.I) →
      ∀ {α β : ℝ → ℂ}, ContinuousOn α (Icc (-1) 1) → ContinuousOn β (Icc (-1) 1) →
      (∀ s ∈ Icc (-1) 1, ‖α s‖ ≤ 1) → (∀ r ∈ Icc (-1) 1, ‖β r‖ ≤ 1) →
      α (-1) = p0 → α 1 = p2 → β (-1) = p1 → β 1 = p3 →
      ∃ s ∈ Icc (-1) 1, ∃ r ∈ Icc (-1) 1, α s = β r :=
    fun h01 h12 h23 h30 hp0 hp1 hp2 hp3 _ _ hαc hβc hαb hβb hα0 hα1 hβ0 hβ1 =>
      FillingArea.FourPoint.four_point_crossing_complex h01 h12 h23 h30 hp0 hp1 hp2 hp3 hαc hβc hαb hβb hα0 hα1 hβ0 hβ1
  have hnon_int : ∀ a b c d : Fin (2 * n), a < b → b < c → c < d →
      ¬(v a = v c ∧ v b ≠ v a ∧ v d ≠ v a) ∧ ¬(v b = v d ∧ v a ≠ v b ∧ v c ≠ v b) := by
    intro a b c d hab hbc hcd
    have ht_ord : θ (t a) < θ (t b) ∧ θ (t b) < θ (t c) ∧ θ (t c) < θ (t d) ∧ θ (t d) < θ (t a) + 2 * π := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hp_pos : (0 : ℝ) < π / n := div_pos Real.pi_pos hn_pos
      have hab' : (a.val : ℝ) < b.val := by exact_mod_cast hab
      have hbc' : (b.val : ℝ) < c.val := by exact_mod_cast hbc
      have hcd' : (c.val : ℝ) < d.val := by exact_mod_cast hcd
      exact ⟨hθ_mono (ht_mem a) (ht_mem b) (by dsimp [t]; nlinarith),
        hθ_mono (ht_mem b) (ht_mem c) (by dsimp [t]; nlinarith),
        hθ_mono (ht_mem c) (ht_mem d) (by dsimp [t]; nlinarith),
        by linarith [(hθ_Ico (t d) (ht_mem d)).2, (hθ_Ico (t a) (ht_mem a)).1]⟩
    constructor
    · rintro ⟨hac, hba, hda⟩
      obtain ⟨a1, b1, a2, b2, _, h12', _, hwr, ha_arc, hb_arc, hd_arc⟩ :=
        FillingArea.PointwiseAssembly.exists_separating_arcs_eq (hv_unit a) (hv_unit b) (hv_unit d) hba hda
      have hc_arc : ∃ α ∈ Ioo a1 b1, -FillingArea.PointwiseAssembly.pToC (A (gi c)) = Complex.exp ((α : ℝ) * Complex.I) := by
        have hvc_eq : FillingArea.PointwiseAssembly.pToC (A (gi a)) = FillingArea.PointwiseAssembly.pToC (A (gi c)) := hac
        rw [← hvc_eq]; exact ha_arc
      have hres := FillingArea.PointwiseAssembly.exists_inter_of_separating_arcs
        hch huWH.1 hu1 e' (fun hs => FillingArea.Surface.chartNear hch huWH hs)
        (fun w hw hp => interior_not_boundary hch hw hp) A h_four
        ⟨hp_M a, hp_M b, hp_M c, hp_M d⟩ ⟨hp_bd a, hp_bd b, hp_bd c, hp_bd d⟩
        ht_ord.1 ht_ord.2.1 ht_ord.2.2.1 ht_ord.2.2.2
        (hθ_t a).2 (hθ_t b).2 (hθ_t c).2 (hθ_t d).2
        (hpos_u a) (hpos_u b) (hpos_u c) (hpos_u d)
        (hnorm_Ag a) (hnorm_Ag b) (hnorm_Ag c) (hnorm_Ag d)
        ⟨hσc a, hσm a, hσ0 a, hσ1 a, hne_u a, hci0 a, hci_eq a, hci_d a⟩
        ⟨hσc b, hσm b, hσ0 b, hσ1 b, hne_u b, hci0 b, hci_eq b, hci_d b⟩
        ⟨hσc c, hσm c, hσ0 c, hσ1 c, hne_u c, hci0 c, hci_eq c, hci_d c⟩
        ⟨hσc d, hσm d, hσ0 d, hσ1 d, hne_u d, hci0 d, hci_eq d, hci_d d⟩
        h12' hwr ha_arc hc_arc hb_arc hd_arc
      rcases hres with hi | hi | hi | hi
      · exact hba (h_eq_grad_of_inter a b hi).symm
      · exact hda (h_eq_grad_of_inter a d hi).symm
      · exact hba (hac ▸ (h_eq_grad_of_inter c b hi).symm)
      · exact hda (hac ▸ (h_eq_grad_of_inter c d hi).symm)
    · rintro ⟨hbd, hab', hcb⟩
      obtain ⟨a1, b1, a2, b2, _, h12', _, hwr, hb_arc, ha_arc, hc_arc⟩ :=
        FillingArea.PointwiseAssembly.exists_separating_arcs_eq (hv_unit b) (hv_unit a) (hv_unit c) hab' hcb
      have hd_arc : ∃ α ∈ Ioo a1 b1, -FillingArea.PointwiseAssembly.pToC (A (gi d)) = Complex.exp ((α : ℝ) * Complex.I) := by
        have hvd_eq : FillingArea.PointwiseAssembly.pToC (A (gi b)) = FillingArea.PointwiseAssembly.pToC (A (gi d)) := hbd
        rw [← hvd_eq]; exact hb_arc
      have hres := FillingArea.PointwiseAssembly.exists_inter_of_separating_arcs
        hch huWH.1 hu1 e' (fun hs => FillingArea.Surface.chartNear hch huWH hs)
        (fun w hw hp => interior_not_boundary hch hw hp) A h_four
        ⟨hp_M b, hp_M c, hp_M d, hp_M a⟩ ⟨hp_bd b, hp_bd c, hp_bd d, hp_bd a⟩
        ht_ord.2.1 ht_ord.2.2.1 ht_ord.2.2.2 (by linarith [ht_ord.1])
        (hθ_t b).2 (hθ_t c).2 (hθ_t d).2 (by
          have hadd := (hθ_t a).2
          rw [show ((θ (t a) + 2 * π : ℝ) : ℂ) * Complex.I = ((θ (t a) : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          exact hadd)
        (hpos_u b) (hpos_u c) (hpos_u d) (hpos_u a)
        (hnorm_Ag b) (hnorm_Ag c) (hnorm_Ag d) (hnorm_Ag a)
        ⟨hσc b, hσm b, hσ0 b, hσ1 b, hne_u b, hci0 b, hci_eq b, hci_d b⟩
        ⟨hσc c, hσm c, hσ0 c, hσ1 c, hne_u c, hci0 c, hci_eq c, hci_d c⟩
        ⟨hσc d, hσm d, hσ0 d, hσ1 d, hne_u d, hci0 d, hci_eq d, hci_d d⟩
        ⟨hσc a, hσm a, hσ0 a, hσ1 a, hne_u a, hci0 a, hci_eq a, hci_d a⟩
        h12' hwr hb_arc hd_arc hc_arc ha_arc
      rcases hres with hi | hi | hi | hi
      · exact hcb (h_eq_grad_of_inter b c hi).symm
      · exact hab' (h_eq_grad_of_inter b a hi).symm
      · exact hcb (hbd ▸ (h_eq_grad_of_inter d c hi).symm)
      · exact hab' (hbd ▸ (h_eq_grad_of_inter d a hi).symm)
  have hinter : ∀ a b c d : Fin (2 * n), a < b → b < c → c < d →
      v a ≠ v b → v a ≠ v c → v a ≠ v d → v b ≠ v c → v b ≠ v d → v c ≠ v d →
      ∀ θa θb θc θd : ℝ,
        θa ∈ Ico 0 (2 * π) → θb ∈ Ico 0 (2 * π) → θc ∈ Ico 0 (2 * π) → θd ∈ Ico 0 (2 * π) →
        v a = Complex.exp (θa * Complex.I) → v b = Complex.exp (θb * Complex.I) →
        v c = Complex.exp (θc * Complex.I) → v d = Complex.exp (θd * Complex.I) →
        ((θa < θb ∧ θb < θc ∧ θc < θd) ∨ (θb < θc ∧ θc < θd ∧ θd < θa) ∨
         (θc < θd ∧ θd < θa ∧ θa < θb) ∨ (θd < θa ∧ θa < θb ∧ θb < θc) ∨
         (θa < θd ∧ θd < θc ∧ θc < θb) ∨ (θd < θc ∧ θc < θb ∧ θb < θa) ∨
         (θc < θb ∧ θb < θa ∧ θa < θd) ∨ (θb < θa ∧ θa < θd ∧ θd < θc)) := by
    intro a b c d hab hbc hcd h1 h2 h3 h4 h5 h6 θa θb θc θd hma hmb hmc hmd hea heb hec hed
    by_contra hnot
    obtain ⟨a1, b1, a2, b2, _, h12', _, hwr, ha_arc, hc_arc, hb_arc, hd_arc⟩ :=
      FillingArea.PointwiseAssembly.exists_separating_arcs_distinct
        (hv_unit a) (hv_unit b) (hv_unit c) (hv_unit d)
        (fun θa' θb' θc' θd' h1' h2' h3' h4' e1' e2' e3' e4' => by
          have : θa' = θa ∧ θb' = θb ∧ θc' = θc ∧ θd' = θd := by
            have heq_ang : ∀ {x y : ℝ}, x ∈ Ico 0 (2 * π) → y ∈ Ico 0 (2 * π) →
                Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I) → x = y := by
              intro x y hx hy he
              have hsub : Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) = 1 := by
                rw [show ((x - y : ℝ) : ℂ) * Complex.I = (x : ℂ) * Complex.I - (y : ℂ) * Complex.I by push_cast; ring,
                  Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
              obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hsub
              have him := congrArg Complex.im hk
              simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
              have hxy_eq : x - y = (k : ℝ) * (2 * π) := by linarith
              have hk0 : k = 0 := by
                by_contra hne
                have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
                have habs : |x - y| < 2 * π := abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
                rw [hxy_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at habs
                nlinarith [Real.pi_pos]
              rw [hk0] at hxy_eq; push_cast at hxy_eq; linarith
            exact ⟨heq_ang h1' hma (e1'.symm.trans hea), heq_ang h2' hmb (e2'.symm.trans heb),
              heq_ang h3' hmc (e3'.symm.trans hec), heq_ang h4' hmd (e4'.symm.trans hed)⟩
          rw [this.1, this.2.1, this.2.2.1, this.2.2.2]; exact hnot)
        h1 h2 h3 h4 h5 h6
    have ht_ord : θ (t a) < θ (t b) ∧ θ (t b) < θ (t c) ∧ θ (t c) < θ (t d) ∧ θ (t d) < θ (t a) + 2 * π := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hp_pos : (0 : ℝ) < π / n := div_pos Real.pi_pos hn_pos
      have hab' : (a.val : ℝ) < b.val := by exact_mod_cast hab
      have hbc' : (b.val : ℝ) < c.val := by exact_mod_cast hbc
      have hcd' : (c.val : ℝ) < d.val := by exact_mod_cast hcd
      exact ⟨hθ_mono (ht_mem a) (ht_mem b) (by dsimp [t]; nlinarith),
        hθ_mono (ht_mem b) (ht_mem c) (by dsimp [t]; nlinarith),
        hθ_mono (ht_mem c) (ht_mem d) (by dsimp [t]; nlinarith),
        by linarith [(hθ_Ico (t d) (ht_mem d)).2, (hθ_Ico (t a) (ht_mem a)).1]⟩
    have hres := FillingArea.PointwiseAssembly.exists_inter_of_separating_arcs
      hch huWH.1 hu1 e' (fun hs => FillingArea.Surface.chartNear hch huWH hs)
      (fun w hw hp => interior_not_boundary hch hw hp) A h_four
      ⟨hp_M a, hp_M b, hp_M c, hp_M d⟩ ⟨hp_bd a, hp_bd b, hp_bd c, hp_bd d⟩
      ht_ord.1 ht_ord.2.1 ht_ord.2.2.1 ht_ord.2.2.2
      (hθ_t a).2 (hθ_t b).2 (hθ_t c).2 (hθ_t d).2
      (hpos_u a) (hpos_u b) (hpos_u c) (hpos_u d)
      (hnorm_Ag a) (hnorm_Ag b) (hnorm_Ag c) (hnorm_Ag d)
      ⟨hσc a, hσm a, hσ0 a, hσ1 a, hne_u a, hci0 a, hci_eq a, hci_d a⟩
      ⟨hσc b, hσm b, hσ0 b, hσ1 b, hne_u b, hci0 b, hci_eq b, hci_d b⟩
      ⟨hσc c, hσm c, hσ0 c, hσ1 c, hne_u c, hci0 c, hci_eq c, hci_d c⟩
      ⟨hσc d, hσm d, hσ0 d, hσ1 d, hne_u d, hci0 d, hci_eq d, hci_d d⟩
      h12' hwr ha_arc hc_arc hb_arc hd_arc
    rcases hres with hi | hi | hi | hi
    · exact h1 (h_eq_grad_of_inter a b hi)
    · exact h3 (h_eq_grad_of_inter a d hi)
    · exact h4 (h_eq_grad_of_inter c b hi).symm
    · exact h6 (h_eq_grad_of_inter c d hi)
  have hpoly := FillingArea.FourPoint.polygon_area_le_pi_of_non_interlacing h2n_pos v hv_unit hnon_int hinter
  have hsum_eq : ∑ i : Fin (2 * n), jac2 (f i) (f ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ h2n_pos⟩) u =
      LinearMap.det A.toLinearMap * FillingArea.FourPoint.cycDetSum h2n_pos v := by
    dsimp [FillingArea.FourPoint.cycDetSum, FillingArea.FourPoint.cdet, jac2]
    rw [Finset.mul_sum]; congr 1 with i
    exact FillingArea.PointwiseBound.jac2_eq_det_mul_cdet T L A hLA (hgi_def i)
      (hgi_def ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ h2n_pos⟩)
  rw [hsum_eq, show (1 / 2 : ℝ) * (LinearMap.det A.toLinearMap * FillingArea.FourPoint.cycDetSum h2n_pos v) =
      LinearMap.det A.toLinearMap * ((1 / 2 : ℝ) * FillingArea.FourPoint.cycDetSum h2n_pos v) by ring,
    abs_mul]
  have hdet_eq : |LinearMap.det A.toLinearMap| = FillingArea.Surface.areaDensity φ u := by
    rw [hdetA]; unfold FillingArea.Surface.areaDensity
    exact congr_arg Real.sqrt (congr_arg Matrix.det (Matrix.ext fun i j => by
      change inner ℝ ((fderiv ℝ (fun w => T w) 0) (EuclideanSpace.single i 1))
          ((fderiv ℝ (fun w => T w) 0) (EuclideanSpace.single j 1)) =
        inner ℝ (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1))
      rw [show fderiv ℝ (fun w => T w) 0 = T from T.fderiv]))
  rw [hdet_eq, mul_comm π]
  exact mul_le_mul_of_nonneg_left hpoly (Real.sqrt_nonneg _)

/-- Smooth partition of unity function `χ k` composed with `φ j`, extended by `0` outside
`φ j ⁻¹' (φ k '' (ball (center k) (radius k / 3) ∩ upperHalf))`. -/

theorem pointwise_bound_sol : OMA.R_wp_filling_area_conjecture_R1_H1_R1.H2 := by
  intro N M g W φ n hcomp hsurf hdisk hlip hfull hseam hsimple hdist hch hn
  obtain ⟨he⟩ := hdisk
  exact pointwise_ae_bound_chart hcomp hsurf he hlip hfull hseam hsimple hdist hch hn

end FillingArea.Main
end

theorem OMA.solution : OMA.R_wp_filling_area_conjecture_R1_H1_R1.H2 := FillingArea.Main.pointwise_bound_sol
