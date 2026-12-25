import OMAReductions.R_mo_463063_R1
import Mathlib

-- Credit: @longvvy

open OMA.S_mo_463063 Set MeasureTheory
open scoped ENNReal

private lemma normalize_univ_eq_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (h0 : 0 < μ Set.univ) (htop : μ Set.univ < ⊤) :
    normalize μ Set.univ = 1 := by
  change (μ Set.univ)⁻¹ * μ Set.univ = 1
  exact ENNReal.inv_mul_cancel h0.ne' htop.ne

private lemma normalize_isFiniteMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsFiniteMeasure (normalize μ) := by
  refine ⟨?_⟩
  change (μ Set.univ)⁻¹ * μ Set.univ < ⊤
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · simp [h0]
  · rcases eq_or_ne (μ Set.univ) ⊤ with htop | htop
    · simp [htop]
    · rw [ENNReal.inv_mul_cancel h0 htop]
      exact ENNReal.one_lt_top

private lemma euclidean_coord_abs_le_norm {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) (i : ι) : |x i| ≤ ‖x‖ := by
  have h1 : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i) |>.trans_eq' ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [← sq_abs (x i)] at h1
  exact le_of_sq_le_sq h1 (norm_nonneg x)

private lemma positions_volume_pos_and_lt_top
    (r cMin cMax : ℝ) (hr : 0 < r) (hcMin : 0 < cMin) (hc : cMin ≤ cMax) :
    ∃ N : ℕ, ∀ (n : ℕ) (ε : ℝ), N ≤ n → 0 < n →
      cMin ≤ (n : ℝ) * ε → (n : ℝ) * ε ≤ cMax →
      let R : Fin 2 → ℝ := fun d => if d = 0 then 1 else r
      let positions := {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε}
      0 < volume positions ∧ volume positions < ⊤ := by
  have hcMax : 0 < cMax := lt_of_lt_of_le hcMin hc
  let B : ℝ := max 1 (max (8 * cMax) (max (4 * cMax / r) (max ((16 * cMax) ^ 2) ((8 * cMax / r) ^ 2))))
  refine ⟨Nat.ceil B, fun n ε hNn hn hcMin_le hcMax_le => ?_⟩
  intro R positions
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε_pos : 0 < ε := by
    by_contra h
    push Not at h
    have : (n : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnR.le h
    linarith
  have hB_le_n : B ≤ (n : ℝ) := le_trans (Nat.le_ceil B) (by exact_mod_cast hNn)
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hB_le_n
  have h8c_le_n : 8 * cMax ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_le_n
  have h4cr_le_n : 4 * cMax / r ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB_le_n
  have h16c_sq : (16 * cMax) ^ 2 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hB_le_n
  have h8cr_sq : (8 * cMax / r) ^ 2 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hB_le_n
  have hε_le_div : ε ≤ cMax / (n : ℝ) := (le_div_iff₀ hnR).mpr (by linarith)
  constructor
  · -- Lower bound: place n particles on an m × m grid with an open ball around it
    let m : ℕ := Nat.ceil (Real.sqrt (n : ℝ))
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
    have hsqrt_ge_one : 1 ≤ Real.sqrt (n : ℝ) := by
      simpa using Real.sqrt_le_sqrt h1_le_n
    have hm_ge_sqrt : Real.sqrt (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hsqrt_pos hm_ge_sqrt
    have hm_nat_pos : 0 < m := by exact_mod_cast hm_pos
    have hm_le_2sqrt : (m : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hlt : (m : ℝ) < Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (le_of_lt hsqrt_pos)
      linarith
    have hn_le_msq : n ≤ m * m := by
      have h : (n : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
        calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hnR.le).symm
          _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul hm_ge_sqrt hm_ge_sqrt hsqrt_pos.le hm_pos.le
      exact_mod_cast h
    have hε_1 : ε ≤ 1 / 8 := by
      calc ε ≤ cMax / (n : ℝ) := hε_le_div
        _ ≤ 1 / 8 := by rw [div_le_div_iff₀ hnR (by norm_num)]; linarith
    have hε_2 : ε ≤ r / 4 := by
      have : 4 * cMax ≤ r * (n : ℝ) := by
        have := (div_le_iff₀ hr).mp h4cr_le_n
        linarith
      calc ε ≤ cMax / (n : ℝ) := hε_le_div
        _ ≤ r / 4 := by rw [div_le_div_iff₀ hnR (by norm_num)]; linarith
    have h16c_le_sqrt : 16 * cMax ≤ Real.sqrt (n : ℝ) := by
      exact Real.le_sqrt_of_sq_le h16c_sq
    have h8cr_le_sqrt : 8 * cMax / r ≤ Real.sqrt (n : ℝ) := by
      exact Real.le_sqrt_of_sq_le h8cr_sq
    have hε_3 : ε ≤ 1 / (8 * (m : ℝ)) := by
      have hmul : 8 * cMax * (m : ℝ) ≤ (n : ℝ) := by
        calc 8 * cMax * (m : ℝ)
            ≤ 8 * cMax * (2 * Real.sqrt (n : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hm_le_2sqrt (by linarith)
          _ = (16 * cMax) * Real.sqrt (n : ℝ) := by ring
          _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
              exact mul_le_mul_of_nonneg_right h16c_le_sqrt hsqrt_pos.le
          _ = (n : ℝ) := Real.mul_self_sqrt hnR.le
      calc ε ≤ cMax / (n : ℝ) := hε_le_div
        _ ≤ 1 / (8 * (m : ℝ)) := by
            rw [div_le_div_iff₀ hnR (by positivity)]
            linarith
    have hε_4 : ε ≤ r / (4 * (m : ℝ)) := by
      have h8c_le_r_sqrt : 8 * cMax ≤ r * Real.sqrt (n : ℝ) := by
        have := (div_le_iff₀ hr).mp h8cr_le_sqrt
        linarith
      have hmul : 4 * cMax * (m : ℝ) ≤ r * (n : ℝ) := by
        calc 4 * cMax * (m : ℝ)
            ≤ 4 * cMax * (2 * Real.sqrt (n : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hm_le_2sqrt (by linarith)
          _ = (8 * cMax) * Real.sqrt (n : ℝ) := by ring
          _ ≤ (r * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
              exact mul_le_mul_of_nonneg_right h8c_le_r_sqrt hsqrt_pos.le
          _ = r * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          _ = r * (n : ℝ) := by rw [Real.mul_self_sqrt hnR.le]
      calc ε ≤ cMax / (n : ℝ) := hε_le_div
        _ ≤ r / (4 * (m : ℝ)) := by
            rw [div_le_div_iff₀ hnR (by positivity)]
            linarith
    let s : ℝ := min (1 / (2 * (m : ℝ))) (r / (m : ℝ))
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    let δ : ℝ := min (1 / 8) (min (r / 4) (s / 4))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hε_le_δ : ε ≤ δ := by
      refine le_min hε_1 (le_min hε_2 ?_)
      change ε ≤ min (1 / (2 * (m : ℝ))) (r / (m : ℝ)) / 4
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      refine le_min ?_ ?_
      · have := hε_3; rw [le_div_iff₀ (by positivity)] at this ⊢; linarith
      · have := hε_4; rw [le_div_iff₀ (by positivity)] at this ⊢; linarith
    let x₀ : Config n := WithLp.toLp 2 (fun p : Fin n × Fin 2 =>
      if p.2 = 0 then
        -(3 / 4 : ℝ) + ((p.1.val / m : ℕ) : ℝ) / (2 * (m : ℝ))
      else
        -(r / 2) + ((p.1.val % m : ℕ) : ℝ) * r / (m : ℝ))
    have hball_sub : Metric.ball x₀ δ ⊆ positions := by
      intro x hx
      have hdist : ‖x - x₀‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hcoord : ∀ (i : Fin n) (d : Fin 2), |x (i, d) - x₀ (i, d)| < δ := fun i d =>
        lt_of_le_of_lt (euclidean_coord_abs_le_norm (x - x₀) (i, d)) hdist
      have hrow_bounds : ∀ i : Fin n, -(3 / 4 : ℝ) ≤ x₀ (i, 0) ∧ x₀ (i, 0) ≤ -(1 / 4 : ℝ) := by
        intro i
        have hdiv_lt : i.val / m < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.isLt hn_le_msq)
        have hdiv_le : ((i.val / m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdiv_lt.le
        have hdiv_nonneg : (0 : ℝ) ≤ ((i.val / m : ℕ) : ℝ) := Nat.cast_nonneg _
        change -(3 / 4 : ℝ) ≤ -(3 / 4 : ℝ) + ((i.val / m : ℕ) : ℝ) / (2 * (m : ℝ)) ∧
          -(3 / 4 : ℝ) + ((i.val / m : ℕ) : ℝ) / (2 * (m : ℝ)) ≤ -(1 / 4 : ℝ)
        constructor
        · have : 0 ≤ ((i.val / m : ℕ) : ℝ) / (2 * (m : ℝ)) := by positivity
          linarith
        · have : ((i.val / m : ℕ) : ℝ) / (2 * (m : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
      have hcol_bounds : ∀ i : Fin n, |x₀ (i, 1)| ≤ r / 2 := by
        intro i
        have hmod_lt : i.val % m < m := Nat.mod_lt _ hm_nat_pos
        have hmod_le : ((i.val % m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmod_lt.le
        have hmod_nonneg : (0 : ℝ) ≤ ((i.val % m : ℕ) : ℝ) := Nat.cast_nonneg _
        have hfrac_nonneg : 0 ≤ ((i.val % m : ℕ) : ℝ) * r / (m : ℝ) := by positivity
        have hfrac_le : ((i.val % m : ℕ) : ℝ) * r / (m : ℝ) ≤ r := by
          rw [div_le_iff₀ hm_pos]
          nlinarith
        change |-(r / 2) + ((i.val % m : ℕ) : ℝ) * r / (m : ℝ)| ≤ r / 2
        rw [abs_le]
        constructor <;> linarith
      have hδ_1 : δ ≤ 1 / 8 := min_le_left _ _
      have hδ_2 : δ ≤ r / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ_3 : δ ≤ s / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i d
        fin_cases d
        · have ⟨hl, hu⟩ := hrow_bounds i
          have hc := abs_lt.mp (hcoord i 0)
          change |x (i, 0)| ≤ 1 - ε
          rw [abs_le]
          constructor <;> linarith
        · have hb := abs_le.mp (hcol_bounds i)
          have hc := abs_lt.mp (hcoord i 1)
          change |x (i, 1)| ≤ r - ε
          rw [abs_le]
          constructor <;> linarith
      · intro i j hij
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hsep_coord : ∃ d : Fin 2, s ≤ |x₀ (i, d) - x₀ (j, d)| := by
          by_cases hdiv : i.val / m = j.val / m
          · have hmod : i.val % m ≠ j.val % m := by
              intro hmod
              apply hne
              rw [← Nat.div_add_mod i.val m, ← Nat.div_add_mod j.val m, hdiv, hmod]
            refine ⟨1, ?_⟩
            have hdiff : (1 : ℝ) ≤ |((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)| := by
              rcases lt_or_gt_of_ne hmod with hlt | hgt
              · have : ((i.val % m : ℕ) : ℝ) + 1 ≤ ((j.val % m : ℕ) : ℝ) := by exact_mod_cast hlt
                rw [abs_of_nonpos (by linarith)]; linarith
              · have : ((j.val % m : ℕ) : ℝ) + 1 ≤ ((i.val % m : ℕ) : ℝ) := by exact_mod_cast hgt
                rw [abs_of_nonneg (by linarith)]; linarith
            calc s ≤ r / (m : ℝ) := min_le_right _ _
              _ = 1 * (r / (m : ℝ)) := by ring
              _ ≤ |((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)| * (r / (m : ℝ)) :=
                  mul_le_mul_of_nonneg_right hdiff (by positivity)
              _ = |(((i.val % m : ℕ) : ℝ) - ((j.val % m : ℕ) : ℝ)) * (r / (m : ℝ))| := by
                  rw [abs_mul, abs_of_pos (show 0 < r / (m : ℝ) by positivity)]
              _ = |x₀ (i, 1) - x₀ (j, 1)| := by
                  congr 1
                  change _ = (-(r / 2) + ((i.val % m : ℕ) : ℝ) * r / (m : ℝ)) -
                    (-(r / 2) + ((j.val % m : ℕ) : ℝ) * r / (m : ℝ))
                  ring
          · refine ⟨0, ?_⟩
            have hdiff : (1 : ℝ) ≤ |((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)| := by
              rcases lt_or_gt_of_ne hdiv with hlt | hgt
              · have : ((i.val / m : ℕ) : ℝ) + 1 ≤ ((j.val / m : ℕ) : ℝ) := by exact_mod_cast hlt
                rw [abs_of_nonpos (by linarith)]; linarith
              · have : ((j.val / m : ℕ) : ℝ) + 1 ≤ ((i.val / m : ℕ) : ℝ) := by exact_mod_cast hgt
                rw [abs_of_nonneg (by linarith)]; linarith
            calc s ≤ 1 / (2 * (m : ℝ)) := min_le_left _ _
              _ = 1 * (1 / (2 * (m : ℝ))) := by ring
              _ ≤ |((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)| * (1 / (2 * (m : ℝ))) :=
                  mul_le_mul_of_nonneg_right hdiff (by positivity)
              _ = |(((i.val / m : ℕ) : ℝ) - ((j.val / m : ℕ) : ℝ)) * (1 / (2 * (m : ℝ)))| := by
                  rw [abs_mul, abs_of_pos (show 0 < 1 / (2 * (m : ℝ)) by positivity)]
              _ = |x₀ (i, 0) - x₀ (j, 0)| := by
                  congr 1
                  change _ = (-(3 / 4 : ℝ) + ((i.val / m : ℕ) : ℝ) / (2 * (m : ℝ))) -
                    (-(3 / 4 : ℝ) + ((j.val / m : ℕ) : ℝ) / (2 * (m : ℝ)))
                  ring
        obtain ⟨d, hd⟩ := hsep_coord
        have hci := hcoord i d
        have hcj := hcoord j d
        have hpair : ε ≤ |x (i, d) - x (j, d)| := by
          have htri : |x₀ (i, d) - x₀ (j, d)| ≤
              |x (i, d) - x₀ (i, d)| + |x (i, d) - x (j, d)| + |x (j, d) - x₀ (j, d)| := by
            have := abs_sub_le (x₀ (i, d)) (x (i, d)) (x₀ (j, d))
            have := abs_sub_le (x (i, d)) (x (j, d)) (x₀ (j, d))
            rw [abs_sub_comm (x₀ (i, d)) (x (i, d))] at *
            linarith
          linarith
        calc ε ^ 2 ≤ |x (i, d) - x (j, d)| ^ 2 := pow_le_pow_left₀ hε_pos.le hpair 2
          _ = (x (i, d) - x (j, d)) ^ 2 := sq_abs _
          _ ≤ ∑ d' : Fin 2, (x (i, d') - x (j, d')) ^ 2 :=
              Finset.single_le_sum (f := fun d' : Fin 2 => (x (i, d') - x (j, d')) ^ 2)
                (fun d' _ => sq_nonneg _) (Finset.mem_univ d)
      · intro i
        have ⟨_, hu⟩ := hrow_bounds i
        have hc := abs_lt.mp (hcoord i 0)
        linarith
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hδ_pos) (measure_mono hball_sub)
  · -- Upper bound: positions is contained in a closed ball
    let M : ℝ := max 1 r
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 r)
    have hsub : positions ⊆ Metric.closedBall (0 : Config n) (Real.sqrt (2 * (n : ℝ)) * M) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (2 * (n : ℝ)) * M) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ p : Fin n × Fin 2, ‖x p‖ ^ 2 ≤ ∑ _p : Fin n × Fin 2, M ^ 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          obtain ⟨pi, pd⟩ := p
          have h1 : |x (pi, pd)| ≤ R pd - ε := hx.1.1 pi pd
          have h2 : R pd ≤ M := by
            fin_cases pd
            · exact le_max_left 1 r
            · exact le_max_right 1 r
          have h3 : |x (pi, pd)| ≤ M := by linarith
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (x (pi, pd))]
        calc ∑ p : Fin n × Fin 2, ‖x p‖ ^ 2
            ≤ ∑ _p : Fin n × Fin 2, M ^ 2 := hsum
          _ = (Fintype.card (Fin n × Fin 2) : ℝ) * M ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (2 * (n : ℝ)) * M ^ 2 := by
              congr 1; simp [Fintype.card_prod]; ring
          _ = (Real.sqrt (2 * (n : ℝ)) * M) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact le_of_sq_le_sq hsq (by positivity)
    exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top

private lemma sphere_hausdorff_pos_and_lt_top (n : ℕ) (hn : 0 < n) :
    let velocities := Metric.sphere (0 : Config n) (Real.sqrt (2 * 1 * (n : ℝ)))
    let μ := Measure.hausdorffMeasure (2 * (n : ℝ) - 1)
    0 < μ velocities ∧ μ velocities < ⊤ := by
  intro velocities μ
  let ρ : ℝ := Real.sqrt (2 * 1 * (n : ℝ))
  let D : ℝ := 2 * (n : ℝ)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD_pos : 0 < D := by positivity
  have hρ_sq : ρ ^ 2 = D := by
    change (Real.sqrt (2 * 1 * (n : ℝ))) ^ 2 = 2 * (n : ℝ)
    rw [Real.sq_sqrt (by positivity)]; ring
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hd_eq : (2 * n - 1 : ℕ) = (2 * (n : ℝ) - 1) := by
    have : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub this]; push_cast; rfl
  have hd_nonneg : 0 ≤ 2 * (n : ℝ) - 1 := by
    rw [← hd_eq]; exact Nat.cast_nonneg _
  have hcard_full : Fintype.card (Fin n × Fin 2) = 2 * n := by
    simp [Fintype.card_prod]; ring
  have hcard_sub : ∀ p : Fin n × Fin 2, Fintype.card {q : Fin n × Fin 2 // q ≠ p} = 2 * n - 1 := by
    intro p
    rw [Fintype.card_subtype_compl, hcard_full]
    have hsing : Fintype.card {x : Fin n × Fin 2 // x = p} = 1 := by simp
    rw [hsing]
  -- Helper: Lipschitz graph map reconstructing a sphere point from remaining coordinates
  let liftPt (p : Fin n × Fin 2) (sgn : ℝ) (y : {q : Fin n × Fin 2 // q ≠ p} → ℝ) : Config n :=
    WithLp.toLp 2 (fun q : Fin n × Fin 2 =>
      if h : q = p then
        sgn * Real.sqrt (ρ ^ 2 - ∑ r : {q : Fin n × Fin 2 // q ≠ p}, (y r) ^ 2)
      else
        y ⟨q, h⟩)
  have hlift_norm_sq : ∀ (p : Fin n × Fin 2) (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
      (y : {q : Fin n × Fin 2 // q ≠ p} → ℝ),
      ∑ r : {q : Fin n × Fin 2 // q ≠ p}, (y r) ^ 2 ≤ ρ ^ 2 →
      ‖liftPt p sgn y‖ ^ 2 = ρ ^ 2 := by
    intro p sgn hsgn y hy
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    have hp_term : ‖liftPt p sgn y p‖ ^ 2 =
        ρ ^ 2 - ∑ r : {q : Fin n × Fin 2 // q ≠ p}, (y r) ^ 2 := by
      simp only [liftPt, ↓reduceDIte, Real.norm_eq_abs, sq_abs, mul_pow, hsgn, one_mul]
      exact Real.sq_sqrt (sub_nonneg.mpr hy)
    have hrest_term : ∑ q ∈ Finset.univ.erase p, ‖liftPt p sgn y q‖ ^ 2 =
        ∑ r : {q : Fin n × Fin 2 // q ≠ p}, (y r) ^ 2 := by
      refine Finset.sum_bij (fun q hq => ⟨q, (Finset.mem_erase.mp hq).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro r _; exact ⟨r.val, Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩, rfl⟩
      · intro q hq
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        simp [liftPt, dif_neg hqp, Real.norm_eq_abs, sq_abs]
    rw [hp_term, hrest_term]
    ring
  constructor
  · -- Lower bound: project away one coordinate onto a cube of positive Lebesgue measure
    let p₀ : Fin n × Fin 2 := (⟨0, hn⟩, 0)
    let α := {q : Fin n × Fin 2 // q ≠ p₀}
    let proj : Config n → (α → ℝ) := fun v q => v q.val
    have hproj_lip : LipschitzWith 1 proj := by
      refine LipschitzWith.of_dist_le_mul fun v w => ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg (v - w))).mpr fun q => ?_
      have := euclidean_coord_abs_le_norm (v - w) q.val
      simpa [proj, Real.norm_eq_abs] using this
    let a : ℝ := ρ / Real.sqrt D
    have ha_pos : 0 < a := by positivity
    let Q : Set (α → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-a) a)
    have hQ_sub : Q ⊆ proj '' velocities := by
      intro y hy
      have hy_sq : ∑ r : α, (y r) ^ 2 ≤ ρ ^ 2 := by
        have hbound : ∀ r : α, (y r) ^ 2 ≤ a ^ 2 := fun r => by
          have hr : |y r| ≤ a := abs_le.mpr (hy r (Set.mem_univ r))
          nlinarith [abs_nonneg (y r), sq_abs (y r)]
        calc ∑ r : α, (y r) ^ 2
            ≤ ∑ _r : α, a ^ 2 := Finset.sum_le_sum fun r _ => hbound r
          _ = (Fintype.card α : ℝ) * a ^ 2 := by simp
          _ = ((2 * n - 1 : ℕ) : ℝ) * (ρ ^ 2 / D) := by
              rw [hcard_sub p₀]
              simp only [a, div_pow, Real.sq_sqrt hD_pos.le]
          _ ≤ D * (ρ ^ 2 / D) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : (2 * n - 1 : ℕ) ≤ 2 * n := Nat.sub_le _ _
              have : ((2 * n - 1 : ℕ) : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast this
              simpa [D] using this
          _ = ρ ^ 2 := mul_div_cancel₀ _ hD_pos.ne'
      refine ⟨liftPt p₀ 1 y, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right]
        have hsq := hlift_norm_sq p₀ 1 (by norm_num) y hy_sq
        nlinarith [norm_nonneg (liftPt p₀ 1 y), hρ_pos]
      · funext r
        simp [proj, liftPt, dif_neg r.property]
    have hQ_pos : 0 < Measure.hausdorffMeasure (2 * (n : ℝ) - 1) Q := by
      have hvol : Measure.hausdorffMeasure (2 * (n : ℝ) - 1) Q = volume Q := by
        have hcard : (Fintype.card α : ℝ) = 2 * (n : ℝ) - 1 := by
          rw [hcard_sub p₀, hd_eq]
        rw [← hcard, hausdorffMeasure_pi_real]
      rw [hvol, volume_pi_pi]
      refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => ?_)
      rw [Real.volume_Icc]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    calc (0 : ℝ≥0∞) < Measure.hausdorffMeasure (2 * (n : ℝ) - 1) Q := hQ_pos
      _ ≤ Measure.hausdorffMeasure (2 * (n : ℝ) - 1) (proj '' velocities) :=
          measure_mono hQ_sub
      _ ≤ ((1 : NNReal) : ℝ≥0∞) ^ (2 * (n : ℝ) - 1) * μ velocities :=
          hproj_lip.hausdorffMeasure_image_le hd_nonneg velocities
      _ = μ velocities := by simp
  · -- Upper bound: cover sphere by 2 * (2n) spherical caps, each a Lipschitz image of a bounded set
    let cap (p : Fin n × Fin 2) (b : Bool) : Set (Config n) :=
      {v ∈ velocities | if b then ρ / Real.sqrt D ≤ v p else v p ≤ -(ρ / Real.sqrt D)}
    have hcover : velocities ⊆ ⋃ (p : Fin n × Fin 2) (b : Bool), cap p b := by
      intro v hv
      have hv_sq : ∑ p : Fin n × Fin 2, (v p) ^ 2 = ρ ^ 2 := by
        have hnorm : ‖v‖ = ρ := by
          change v ∈ Metric.sphere (0 : Config n) ρ at hv
          simpa [Metric.mem_sphere, dist_zero_right] using hv
        have := EuclideanSpace.norm_sq_eq v
        rw [hnorm] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      have hex : ∃ p : Fin n × Fin 2, ρ ^ 2 / D ≤ (v p) ^ 2 := by
        by_contra hall
        push Not at hall
        have hsum_lt : ∑ p : Fin n × Fin 2, (v p) ^ 2 < ∑ _p : Fin n × Fin 2, ρ ^ 2 / D := by
          refine Finset.sum_lt_sum_of_nonempty ?_ fun p _ => hall p
          exact ⟨(⟨0, hn⟩, 0), Finset.mem_univ _⟩
        have hsum_eq : ∑ _p : Fin n × Fin 2, ρ ^ 2 / D = ρ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_full]
          have : ((2 * n : ℕ) : ℝ) = D := by simp [D]
          rw [this, mul_div_cancel₀ _ hD_pos.ne']
        linarith
      obtain ⟨p, hp⟩ := hex
      have habs : ρ / Real.sqrt D ≤ |v p| := by
        have hsq : (ρ / Real.sqrt D) ^ 2 ≤ |v p| ^ 2 := by
          rw [div_pow, Real.sq_sqrt hD_pos.le, sq_abs]
          exact hp
        exact le_of_sq_le_sq hsq (abs_nonneg _)
      simp only [Set.mem_iUnion]
      by_cases hsign : 0 ≤ v p
      · exact ⟨p, true, hv, by simpa [abs_of_nonneg hsign] using habs⟩
      · push Not at hsign
        refine ⟨p, false, hv, ?_⟩
        rw [abs_of_neg hsign] at habs
        change v p ≤ -(ρ / Real.sqrt D)
        linarith
    have hcap_lt_top : ∀ (p : Fin n × Fin 2) (b : Bool), μ (cap p b) < ⊤ := by
      intro p b
      let α := {q : Fin n × Fin 2 // q ≠ p}
      let sgn : ℝ := if b then 1 else -1
      have hsgn_sq : sgn ^ 2 = 1 := by cases b <;> norm_num [sgn]
      let dom : Set (α → ℝ) := {y | ∑ r : α, (y r) ^ 2 ≤ ρ ^ 2 - ρ ^ 2 / D}
      have ha_pos : 0 < ρ / Real.sqrt D := by positivity
      have hcap_sub : cap p b ⊆ liftPt p sgn '' dom := by
        intro v hv
        have hv_sq : ∑ q : Fin n × Fin 2, (v q) ^ 2 = ρ ^ 2 := by
          have hnorm : ‖v‖ = ρ := by
            have hv1 : v ∈ Metric.sphere (0 : Config n) ρ := hv.1
            simpa [Metric.mem_sphere, dist_zero_right] using hv1
          have := EuclideanSpace.norm_sq_eq v
          rw [hnorm] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        let y : α → ℝ := fun r => v r.val
        have hvp_sq : ρ ^ 2 / D ≤ (v p) ^ 2 := by
          have h := hv.2
          have hbound : ρ / Real.sqrt D ≤ |v p| := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              rw [abs_of_nonpos (by linarith)]; linarith
            · simp only [↓reduceIte] at h
              rw [abs_of_nonneg (by linarith)]; exact h
          calc ρ ^ 2 / D = (ρ / Real.sqrt D) ^ 2 := by
                rw [div_pow, Real.sq_sqrt hD_pos.le]
            _ ≤ |v p| ^ 2 := by nlinarith [abs_nonneg (v p), ha_pos]
            _ = (v p) ^ 2 := sq_abs _
        have hsum_split : (v p) ^ 2 + ∑ r : α, (y r) ^ 2 = ρ ^ 2 := by
          rw [← hv_sq, ← Finset.add_sum_erase Finset.univ (fun q => (v q) ^ 2) (Finset.mem_univ p)]
          congr 1
          refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro q hq; exact ⟨⟨q, (Finset.mem_erase.mp hq).1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        have hy_dom : y ∈ dom := by change ∑ r : α, (y r) ^ 2 ≤ _; linarith
        refine ⟨y, hy_dom, ?_⟩
        ext q
        by_cases hqp : q = p
        · subst hqp
          simp only [liftPt, ↓reduceDIte]
          have hsqrt_eq : Real.sqrt (ρ ^ 2 - ∑ r : α, (y r) ^ 2) = |v q| := by
            have heq : ρ ^ 2 - ∑ r : α, (y r) ^ 2 = (v q) ^ 2 := by linarith
            rw [heq, Real.sqrt_sq_eq_abs]
          rw [hsqrt_eq]
          have h := hv.2
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            simp only [sgn, Bool.false_eq_true, ↓reduceIte]
            rw [abs_of_nonpos (by linarith)]; ring
          · simp only [↓reduceIte] at h
            simp only [sgn, ↓reduceIte]
            rw [abs_of_nonneg (by linarith)]; ring
        · simp [liftPt, dif_neg hqp, y]
      let K : NNReal := Real.toNNReal (D ^ 2)
      have hlip : LipschitzOnWith K (liftPt p sgn) dom := by
        refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
        have hK_coe : (K : ℝ) = D ^ 2 := Real.coe_toNNReal _ (sq_nonneg D)
        rw [hK_coe, dist_eq_norm, dist_eq_norm]
        set d₁ : ℝ := ρ ^ 2 - ∑ r : α, (y₁ r) ^ 2
        set d₂ : ℝ := ρ ^ 2 - ∑ r : α, (y₂ r) ^ 2
        have hd₁ : ρ ^ 2 / D ≤ d₁ := by
          have : ∑ r : α, (y₁ r) ^ 2 ≤ ρ ^ 2 - ρ ^ 2 / D := hy₁
          linarith
        have hd₂ : ρ ^ 2 / D ≤ d₂ := by
          have : ∑ r : α, (y₂ r) ^ 2 ≤ ρ ^ 2 - ρ ^ 2 / D := hy₂
          linarith
        have hsqrt_d₁ : ρ / Real.sqrt D ≤ Real.sqrt d₁ := by
          have : (ρ / Real.sqrt D) ^ 2 ≤ d₁ := by
            rwa [div_pow, Real.sq_sqrt hD_pos.le]
          exact Real.le_sqrt_of_sq_le this
        have hsqrt_d₂ : ρ / Real.sqrt D ≤ Real.sqrt d₂ := by
          have : (ρ / Real.sqrt D) ^ 2 ≤ d₂ := by
            rwa [div_pow, Real.sq_sqrt hD_pos.le]
          exact Real.le_sqrt_of_sq_le this
        have hcoord_diff : ∀ r : α, |y₁ r - y₂ r| ≤ ‖y₁ - y₂‖ := fun r => by
          have := norm_le_pi_norm (y₁ - y₂) r
          simpa [Real.norm_eq_abs] using this
        have hcoord_bound : ∀ y ∈ dom, ∀ r : α, |y r| ≤ ρ := fun y hy r => by
          have h1 : (y r) ^ 2 ≤ ρ ^ 2 := by
            have hsingle : (y r) ^ 2 ≤ ∑ r' : α, (y r') ^ 2 :=
              Finset.single_le_sum (fun r' _ => sq_nonneg _) (Finset.mem_univ r)
            have h2 : ∑ r' : α, (y r') ^ 2 ≤ ρ ^ 2 - ρ ^ 2 / D := hy
            have hpos : 0 ≤ ρ ^ 2 / D := by positivity
            linarith
          exact le_of_sq_le_sq (by simpa [sq_abs] using h1) hρ_pos.le
        have hd_diff : |d₁ - d₂| ≤ D * (2 * ρ) * ‖y₁ - y₂‖ := by
          have heq : d₁ - d₂ = ∑ r : α, ((y₂ r) ^ 2 - (y₁ r) ^ 2) := by
            rw [Finset.sum_sub_distrib]
            dsimp only [d₁, d₂]
            ring
          rw [heq]
          calc |∑ r : α, ((y₂ r) ^ 2 - (y₁ r) ^ 2)|
              ≤ ∑ r : α, |(y₂ r) ^ 2 - (y₁ r) ^ 2| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _r : α, (2 * ρ) * ‖y₁ - y₂‖ := by
                refine Finset.sum_le_sum fun r _ => ?_
                have hfac : (y₂ r) ^ 2 - (y₁ r) ^ 2 = (y₂ r - y₁ r) * (y₂ r + y₁ r) := by ring
                rw [hfac, abs_mul, abs_sub_comm]
                have hsum_le : |y₂ r + y₁ r| ≤ 2 * ρ := by
                  have := abs_add_le (y₂ r) (y₁ r)
                  have := hcoord_bound y₁ hy₁ r
                  have := hcoord_bound y₂ hy₂ r
                  linarith
                calc |y₁ r - y₂ r| * |y₂ r + y₁ r|
                    ≤ ‖y₁ - y₂‖ * (2 * ρ) := mul_le_mul (hcoord_diff r) hsum_le
                        (abs_nonneg _) (norm_nonneg _)
                  _ = (2 * ρ) * ‖y₁ - y₂‖ := by ring
            _ = (Fintype.card α : ℝ) * ((2 * ρ) * ‖y₁ - y₂‖) := by simp
            _ ≤ D * ((2 * ρ) * ‖y₁ - y₂‖) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [hcard_sub p]
                have : (2 * n - 1 : ℕ) ≤ 2 * n := Nat.sub_le _ _
                have : ((2 * n - 1 : ℕ) : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast this
                simpa [D] using this
            _ = D * (2 * ρ) * ‖y₁ - y₂‖ := by ring
        have hsqrt_diff : |Real.sqrt d₁ - Real.sqrt d₂| ≤ D * Real.sqrt D * ‖y₁ - y₂‖ := by
          have hsum_pos : 0 < Real.sqrt d₁ + Real.sqrt d₂ := by
            linarith [ha_pos, hsqrt_d₁, hsqrt_d₂]
          have hsum_ge : 2 * ρ / Real.sqrt D ≤ Real.sqrt d₁ + Real.sqrt d₂ := by
            have htwo : 2 * ρ / Real.sqrt D = ρ / Real.sqrt D + ρ / Real.sqrt D := by ring
            linarith
          have hprod : (Real.sqrt d₁ - Real.sqrt d₂) * (Real.sqrt d₁ + Real.sqrt d₂) = d₁ - d₂ := by
            have h1 := Real.sq_sqrt (le_trans (by positivity) hd₁)
            have h2 := Real.sq_sqrt (le_trans (by positivity) hd₂)
            nlinarith
          have habs_eq : |Real.sqrt d₁ - Real.sqrt d₂| * (Real.sqrt d₁ + Real.sqrt d₂) = |d₁ - d₂| := by
            rw [← abs_of_pos hsum_pos, ← abs_mul, hprod]
          calc |Real.sqrt d₁ - Real.sqrt d₂|
              = |d₁ - d₂| / (Real.sqrt d₁ + Real.sqrt d₂) :=
                  (eq_div_iff hsum_pos.ne').mpr habs_eq
            _ ≤ (D * (2 * ρ) * ‖y₁ - y₂‖) / (2 * ρ / Real.sqrt D) :=
                  div_le_div₀ (by positivity) hd_diff (by positivity) hsum_ge
            _ = D * Real.sqrt D * ‖y₁ - y₂‖ := by
                  have h2ρ : (2 * ρ : ℝ) ≠ 0 := by positivity
                  have hsqD : Real.sqrt D ≠ 0 := by positivity
                  field_simp
        have hD_ge_one : 1 ≤ D := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hsqrtD_ge_one : 1 ≤ Real.sqrt D := by
          simpa using Real.sqrt_le_sqrt hD_ge_one
        have hnorm_sq : ‖liftPt p sgn y₁ - liftPt p sgn y₂‖ ^ 2 ≤ (D ^ 2 * ‖y₁ - y₂‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hcoord_all : ∀ q : Fin n × Fin 2,
              ‖(liftPt p sgn y₁ - liftPt p sgn y₂) q‖ ≤ D * Real.sqrt D * ‖y₁ - y₂‖ := by
            intro q
            by_cases hqp : q = p
            · subst hqp
              simp only [PiLp.sub_apply, liftPt, ↓reduceDIte, Real.norm_eq_abs]
              rw [← mul_sub, abs_mul]
              have hsgn_abs : |sgn| = 1 := by cases b <;> simp [sgn]
              rw [hsgn_abs, one_mul]
              exact hsqrt_diff
            · simp only [PiLp.sub_apply, liftPt, dif_neg hqp, Real.norm_eq_abs]
              have h1 : |y₁ ⟨q, hqp⟩ - y₂ ⟨q, hqp⟩| ≤ ‖y₁ - y₂‖ := hcoord_diff ⟨q, hqp⟩
              have h2 : (1 : ℝ) ≤ D * Real.sqrt D := by nlinarith
              nlinarith [norm_nonneg (y₁ - y₂)]
          calc ∑ q : Fin n × Fin 2, ‖(liftPt p sgn y₁ - liftPt p sgn y₂) q‖ ^ 2
              ≤ ∑ _q : Fin n × Fin 2, (D * Real.sqrt D * ‖y₁ - y₂‖) ^ 2 := by
                refine Finset.sum_le_sum fun q _ => ?_
                have := hcoord_all q
                nlinarith [norm_nonneg ((liftPt p sgn y₁ - liftPt p sgn y₂) q)]
            _ = (Fintype.card (Fin n × Fin 2) : ℝ) * (D * Real.sqrt D * ‖y₁ - y₂‖) ^ 2 := by simp
            _ = D * (D * Real.sqrt D * ‖y₁ - y₂‖) ^ 2 := by
                rw [hcard_full]; congr 1; simp [D]
            _ = (D ^ 2 * ‖y₁ - y₂‖) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hD_pos.le]; ring
        exact le_of_sq_le_sq hnorm_sq (by positivity)
      have hdom_lt_top : volume dom < ⊤ := by
        let box : Set (α → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-ρ) ρ)
        have hdom_sub : dom ⊆ box := fun y hy r _ => by
          have h1 : (y r) ^ 2 ≤ ρ ^ 2 := by
            have hsingle : (y r) ^ 2 ≤ ∑ r' : α, (y r') ^ 2 :=
              Finset.single_le_sum (fun r' _ => sq_nonneg _) (Finset.mem_univ r)
            have h2 : ∑ r' : α, (y r') ^ 2 ≤ ρ ^ 2 - ρ ^ 2 / D := hy
            have hpos : 0 ≤ ρ ^ 2 / D := by positivity
            linarith
          exact abs_le.mp (le_of_sq_le_sq (by simpa [sq_abs] using h1) hρ_pos.le)
        refine lt_of_le_of_lt (measure_mono hdom_sub) ?_
        rw [volume_pi_pi]
        refine ENNReal.prod_lt_top ?_
        intro _ _
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_lt_top
      have hdom_H : Measure.hausdorffMeasure (2 * (n : ℝ) - 1) dom = volume dom := by
        have hcard : (Fintype.card α : ℝ) = 2 * (n : ℝ) - 1 := by
          rw [hcard_sub p, hd_eq]
        rw [← hcard, hausdorffMeasure_pi_real]
      calc μ (cap p b)
          ≤ μ (liftPt p sgn '' dom) := measure_mono hcap_sub
        _ ≤ (K : ℝ≥0∞) ^ (2 * (n : ℝ) - 1) * Measure.hausdorffMeasure (2 * (n : ℝ) - 1) dom :=
            hlip.hausdorffMeasure_image_le hd_nonneg
        _ = (K : ℝ≥0∞) ^ (2 * (n : ℝ) - 1) * volume dom := by rw [hdom_H]
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd_nonneg ENNReal.coe_ne_top)
            hdom_lt_top
    calc μ velocities
        ≤ μ (⋃ (p : Fin n × Fin 2) (b : Bool), cap p b) := measure_mono hcover
      _ ≤ ∑' p : Fin n × Fin 2, μ (⋃ b : Bool, cap p b) := measure_iUnion_le _
      _ = ∑ p : Fin n × Fin 2, μ (⋃ b : Bool, cap p b) := tsum_fintype _
      _ ≤ ∑ p : Fin n × Fin 2, ∑ b : Bool, μ (cap p b) := by
          refine Finset.sum_le_sum fun p _ => ?_
          simpa [tsum_fintype] using measure_iUnion_le (fun b : Bool => cap p b)
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun p _ => ENNReal.sum_lt_top.mpr fun b _ => hcap_lt_top p b

theorem OMA.solution : OMA.R_mo_463063_R1.H1 := by
  intro r cMin cMax hr hcMin hc
  obtain ⟨N, hN⟩ := positions_volume_pos_and_lt_top r cMin cMax hr hcMin hc
  refine ⟨N, fun n ε hNn hn hcMin_le hcMax_le => ?_⟩
  have ⟨hpos0, hpostop⟩ := hN n ε hNn hn hcMin_le hcMax_le
  have ⟨hvel0, hveltop⟩ := sphere_hausdorff_pos_and_lt_top n hn
  let μ₁ := normalize (volume.restrict
    {x : Config n | Admissible (fun d : Fin 2 => if d = 0 then 1 else r) ε x ∧ ∀ i, x (i, 0) ≤ -ε})
  let μ₂ := normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict
    (Metric.sphere (0 : Config n) (Real.sqrt (2 * 1 * (n : ℝ)))))
  have : IsFiniteMeasure μ₂ := normalize_isFiniteMeasure _
  change (μ₁.prod μ₂) Set.univ = 1
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  have h1 : μ₁ Set.univ = 1 :=
    normalize_univ_eq_one _ (by simpa [Measure.restrict_apply_univ] using hpos0)
      (by simpa [Measure.restrict_apply_univ] using hpostop)
  have h2 : μ₂ Set.univ = 1 :=
    normalize_univ_eq_one _ (by simpa [Measure.restrict_apply_univ] using hvel0)
      (by simpa [Measure.restrict_apply_univ] using hveltop)
  rw [h1, h2, one_mul]
