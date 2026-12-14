import OMAReductions.R_mo_460882_R1

-- Credit: @longvvy

open MeasureTheory Metric Filter Set Topology

theorem OMA.solution : OMA.R_mo_460882_R1.H1 := by
  intro X hX R t hR ht0 hthalf
  set s : ℝ := (t + 1 / 2) / 2
  have hts : t < s := by dsimp [s]; linarith
  have hshalf : s < 1 / 2 := by dsimp [s]; linarith
  have hst_pos : 0 < s - t := sub_pos.mpr hts
  have hvol_scale : ∀ ρ : ℝ, 0 < ρ →
      volume.real (ball (0 : OMA.S_mo_460882.P2) ρ) =
        ρ ^ 2 * volume.real (ball (0 : OMA.S_mo_460882.P2) 1) := by
    intro ρ hρ
    simp only [Measure.real, Measure.addHaar_ball volume (0 : OMA.S_mo_460882.P2) hρ.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ρ)]
  have hv1_pos : 0 < volume.real (ball (0 : OMA.S_mo_460882.P2) 1) :=
    ENNReal.toReal_pos
      (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one))
      measure_ball_lt_top.ne
  have hev : ∀ᶠ r : ℝ in atTop,
      s < (volume (X ∩ ball (0 : OMA.S_mo_460882.P2) r)).toReal /
        (volume (ball (0 : OMA.S_mo_460882.P2) r)).toReal :=
    hX.2.eventually (Ioi_mem_nhds hshalf)
  obtain ⟨r0, hr0⟩ := Filter.eventually_atTop.mp hev
  set r : ℝ := max r0 (max R (3 * t * R / (s - t) + 1))
  have hr_ge0 : r0 ≤ r := le_max_left _ _
  have hRr : R ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr_pos : 0 < r := lt_of_lt_of_le hR hRr
  have hrR_pos : 0 < r + R := add_pos hr_pos hR
  have hgap : 3 * t * R / (s - t) < r := by
    have : 3 * t * R / (s - t) + 1 ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hgap_mul : 3 * t * R < r * (s - t) := (div_lt_iff₀ hst_pos).mp hgap
  have hsq : t * (r + R) ^ 2 < s * r ^ 2 := by
    have hR2 : R ^ 2 ≤ R * r := by nlinarith
    have h1 : (r + R) ^ 2 ≤ r ^ 2 + 3 * R * r := by nlinarith
    have h2 : t * (r + R) ^ 2 ≤ t * (r ^ 2 + 3 * R * r) :=
      mul_le_mul_of_nonneg_left h1 ht0.le
    nlinarith
  have hvr_pos : 0 < volume.real (ball (0 : OMA.S_mo_460882.P2) r) := by
    rw [hvol_scale r hr_pos]
    positivity
  have hdens : s * volume.real (ball (0 : OMA.S_mo_460882.P2) r) <
      volume.real (X ∩ ball (0 : OMA.S_mo_460882.P2) r) := by
    have h := hr0 r hr_ge0
    change s < volume.real (X ∩ ball (0 : OMA.S_mo_460882.P2) r) /
      volume.real (ball (0 : OMA.S_mo_460882.P2) r) at h
    exact (lt_div_iff₀ hvr_pos).mp h
  have hstrict : t * volume.real (ball (0 : OMA.S_mo_460882.P2) (r + R)) <
      volume.real (X ∩ ball (0 : OMA.S_mo_460882.P2) r) := by
    have hmul : t * volume.real (ball (0 : OMA.S_mo_460882.P2) (r + R)) <
        s * volume.real (ball (0 : OMA.S_mo_460882.P2) r) := by
      rw [hvol_scale (r + R) hrR_pos, hvol_scale r hr_pos]
      nlinarith
    exact lt_trans hmul hdens
  set A : Set OMA.S_mo_460882.P2 := X ∩ ball (0 : OMA.S_mo_460882.P2) r
  have hAm : MeasurableSet A := hX.1.inter measurableSet_ball
  have hAfin : volume A ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  set δ : ℝ := (volume.real A - t * volume.real (ball (0 : OMA.S_mo_460882.P2) (r + R))) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, hCA, hCcomp, hdiff⟩ :=
    hAm.exists_isCompact_sdiff_lt hAfin (ENNReal.ofReal_pos.mpr hδ).ne'
  have hCfin : volume C ≠ ⊤ := ((measure_mono hCA).trans_lt hAfin.lt_top).ne
  have hDfin : volume (A \ C) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt hAfin.lt_top).ne
  have hsubadd : volume.real A ≤ volume.real C + volume.real (A \ C) := by
    have hunion : volume A ≤ volume C + volume (A \ C) := by
      calc
        volume A = volume (C ∪ (A \ C)) := by rw [union_sdiff_cancel hCA]
        _ ≤ volume C + volume (A \ C) := measure_union_le C (A \ C)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hCfin, hDfin⟩) hunion
    rw [ENNReal.toReal_add hCfin hDfin] at hto
    exact hto
  have hdiff_real : volume.real (A \ C) < δ := by
    have h1 := (ENNReal.toReal_lt_toReal hDfin ENNReal.ofReal_ne_top).mpr hdiff
    rwa [ENNReal.toReal_ofReal hδ.le] at h1
  refine ⟨r, C, hCcomp, hCA, ?_⟩
  dsimp [δ] at hdiff_real
  linarith
