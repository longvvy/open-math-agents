import OMAReductions.R_Bugeaud09_problem_10_9_R1

-- Credit: @longvvy

/-! Proof of `Bugeaud09.problem_10_9.R1.H2`: a Z-number `x` forces `Mahler32.Ω (3 / 2) ≤ 1 / 2`. -/

theorem OMA.solution : OMA.R_Bugeaud09_problem_10_9_R1.H2 := by
  intro hΩ x hx
  rcases hx with ⟨hxpos, hfrac⟩
  have hbdd : BddBelow
      {Filter.atTop.limsup (fun n : ℕ ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n)) -
        Filter.atTop.liminf (fun n : ℕ ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n)) |
        (θ : ℝ) (_ : 0 < θ)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨θ, -, rfl⟩
    have hle : Filter.atTop.liminf (fun n : ℕ ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n)) ≤
        Filter.atTop.limsup (fun n : ℕ ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n)) := by
      refine Filter.liminf_le_limsup ?_ ?_
      · exact ⟨1, Filter.eventually_map.mpr
          (Filter.Eventually.of_forall fun n => (Int.fract_lt_one _).le)⟩
      · exact ⟨0, Filter.eventually_map.mpr
          (Filter.Eventually.of_forall fun n => Int.fract_nonneg _)⟩
    linarith
  have hsup : Filter.atTop.limsup (fun n : ℕ ↦ Int.fract (x * (3 / 2 : ℝ) ^ n)) ≤ 1 / 2 := by
    refine Filter.limsup_le_of_le ?_ ?_
    · exact ⟨0, fun a ha => by
        obtain ⟨n, hn⟩ := (Filter.eventually_map.mp ha).exists
        exact (Int.fract_nonneg _).trans hn⟩
    · exact Filter.eventually_atTop.mpr ⟨1, fun n hn => (hfrac n hn).le⟩
  have hinf : (0 : ℝ) ≤ Filter.atTop.liminf (fun n : ℕ ↦ Int.fract (x * (3 / 2 : ℝ) ^ n)) := by
    refine Filter.le_liminf_of_le ?_ ?_
    · exact ⟨1, fun a ha => by
        obtain ⟨n, hn⟩ := (Filter.eventually_map.mp ha).exists
        exact hn.trans (Int.fract_lt_one _).le⟩
    · exact Filter.Eventually.of_forall fun n => Int.fract_nonneg _
  have hle : Mahler32.Ω (3 / 2) ≤ 1 / 2 := by
    have hmem : Filter.atTop.limsup (fun n : ℕ ↦ Int.fract (x * (3 / 2 : ℝ) ^ n)) -
        Filter.atTop.liminf (fun n : ℕ ↦ Int.fract (x * (3 / 2 : ℝ) ^ n)) ∈
        {Filter.atTop.limsup (fun n : ℕ ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n)) -
          Filter.atTop.liminf (fun n : ℕ ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n)) |
          (θ : ℝ) (_ : 0 < θ)} := ⟨x, hxpos, rfl⟩
    exact (csInf_le hbdd hmem).trans (by linarith)
  linarith
