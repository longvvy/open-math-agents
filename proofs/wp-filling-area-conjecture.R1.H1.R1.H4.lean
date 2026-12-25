import OMAReductions.R_wp_filling_area_conjecture_R1_H1_R1

-- Credit: @longvvy

/-!
Proof of `OMA.R_wp_filling_area_conjecture_R1_H1_R1.H4`:
For any finite oriented ball atlas covering a compact set `M` with a continuous nonnegative
partition of unity supported inside the charts, the partition-weighted chart area integral is at
most `(π / 4) · μH[2] M`.
-/

section
open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace FillingArea.Area

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Coordinate equivalence `Plane ≃ᵐ ℝ × ℝ`. -/
noncomputable def planeEquivProd : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

@[simp] lemma planeEquivProd_fst (p : Plane) : (planeEquivProd p).1 = p 0 := by
  simp [planeEquivProd]
@[simp] lemma planeEquivProd_snd (p : Plane) : (planeEquivProd p).2 = p 1 := by
  simp [planeEquivProd]

lemma measurePreserving_planeEquivProd :
    MeasurePreserving planeEquivProd (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Construct a `Plane` point from `(x, y)`. -/
noncomputable def mkPlane (x y : ℝ) : Plane := planeEquivProd.symm (x, y)

@[simp] lemma mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := by
  have := congrArg Prod.fst (planeEquivProd.apply_symm_apply (x, y))
  rwa [planeEquivProd_fst] at this
@[simp] lemma mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := by
  have := congrArg Prod.snd (planeEquivProd.apply_symm_apply (x, y))
  rwa [planeEquivProd_snd] at this

lemma norm_sq_plane (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, pow_two]

lemma dist_sq_plane (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]; simp

/-- Swap coordinates of `Plane`. -/
noncomputable def swapPlane : Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := mkPlane (p 1) (p 0)
  invFun p := mkPlane (p 1) (p 0)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    change ‖mkPlane (p 1) (p 0)‖ = ‖p‖
    have h1 : ‖mkPlane (p 1) (p 0)‖ ^ 2 = p 1 ^ 2 + p 0 ^ 2 := by simp [norm_sq_plane]
    have h2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := norm_sq_plane p
    nlinarith [norm_nonneg (mkPlane (p 1) (p 0)), norm_nonneg p]

@[simp] lemma swapPlane_zero (p : Plane) : swapPlane p 0 = p 1 := by
  change mkPlane (p 1) (p 0) 0 = p 1; simp
@[simp] lemma swapPlane_one (p : Plane) : swapPlane p 1 = p 0 := by
  change mkPlane (p 1) (p 0) 1 = p 0; simp

/-- Steiner symmetrization of `s ⊆ Plane` about the `0`-axis (symmetrizing coordinate `1`). -/
noncomputable def symX (s : Set Plane) : Set Plane :=
  {p | |p 1| < ((volume {y : ℝ | mkPlane (p 0) y ∈ s}).toReal) / 2}

/-- Steiner symmetrization of `s ⊆ Plane` about the `1`-axis (symmetrizing coordinate `0`). -/
noncomputable def symY (s : Set Plane) : Set Plane :=
  swapPlane '' symX (swapPlane '' s)

lemma measurableSet_symX {s : Set Plane} (hs : MeasurableSet s) : MeasurableSet (symX s) := by
  have ht : MeasurableSet (planeEquivProd.symm ⁻¹' s) := planeEquivProd.symm.measurable hs
  have hlen : Measurable (fun x : ℝ => (volume : Measure ℝ) (Prod.mk x ⁻¹' (planeEquivProd.symm ⁻¹' s))) :=
    measurable_measure_prodMk_left ht
  have hp0 : Measurable (fun p : Plane => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  have hp1 : Measurable (fun p : Plane => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable
  have hlen' : Measurable (fun p : Plane => (((volume : Measure ℝ) (Prod.mk (p 0) ⁻¹' (planeEquivProd.symm ⁻¹' s))).toReal) / 2) :=
    (ENNReal.measurable_toReal.comp (hlen.comp hp0)).div_const 2
  have heq : symX s = {p : Plane | |p 1| < (((volume : Measure ℝ) (Prod.mk (p 0) ⁻¹' (planeEquivProd.symm ⁻¹' s))).toReal) / 2} := rfl
  rw [heq]
  exact measurableSet_lt (continuous_abs.measurable.comp hp1) hlen'

lemma symX_bounded {s : Set Plane} (hb : Bornology.IsBounded s) :
    Bornology.IsBounded (symX s) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Plane)
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 2 * max R 0)).subset ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hslice_sub : {y : ℝ | mkPlane (p 0) y ∈ s} ⊆ Icc (-(max R 0)) (max R 0) := by
    intro y hy
    have hn : ‖mkPlane (p 0) y‖ ≤ max R 0 := by
      have := hR hy; rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hsq := norm_sq_plane (mkPlane (p 0) y)
    simp only [mkPlane_zero, mkPlane_one] at hsq
    have : y ^ 2 ≤ (max R 0) ^ 2 := by nlinarith [le_max_right R 0, norm_nonneg (mkPlane (p 0) y)]
    exact abs_le.mp (by nlinarith [abs_nonneg y, sq_abs y, le_max_right R 0])
  have hlen_le : (volume {y : ℝ | mkPlane (p 0) y ∈ s}).toReal ≤ 2 * max R 0 := by
    have h1 : volume {y : ℝ | mkPlane (p 0) y ∈ s} ≤ volume (Icc (-(max R 0)) (max R 0)) :=
      measure_mono hslice_sub
    have h2 : volume (Icc (-(max R 0)) (max R 0)) = ENNReal.ofReal (2 * max R 0) := by
      rw [Real.volume_Icc]; congr 1; ring
    rw [h2] at h1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hp1 : |p 1| < max R 0 := by
    have : |p 1| < (volume {y : ℝ | mkPlane (p 0) y ∈ s}).toReal / 2 := hp
    linarith
  have hpos : 0 < volume {y : ℝ | mkPlane (p 0) y ∈ s} := by
    by_contra h0
    push Not at h0
    have : volume {y : ℝ | mkPlane (p 0) y ∈ s} = 0 := nonpos_iff_eq_zero.mp h0
    have hp' : |p 1| < 0 := by simpa [symX, this] using hp
    linarith [abs_nonneg (p 1)]
  obtain ⟨y0, hy0⟩ := MeasureTheory.nonempty_of_measure_ne_zero hpos.ne'
  have hp0 : |p 0| ≤ max R 0 := by
    have hn : ‖mkPlane (p 0) y0‖ ≤ max R 0 := by
      have := hR hy0; rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hsq := norm_sq_plane (mkPlane (p 0) y0)
    simp only [mkPlane_zero, mkPlane_one] at hsq
    have : p 0 ^ 2 ≤ (max R 0) ^ 2 := by nlinarith [le_max_right R 0, norm_nonneg (mkPlane (p 0) y0)]
    nlinarith [abs_nonneg (p 0), sq_abs (p 0), le_max_right R 0]
  have hsq := norm_sq_plane p
  have h1sq : p 0 ^ 2 ≤ (max R 0) ^ 2 := by nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
  have h2sq : p 1 ^ 2 ≤ (max R 0) ^ 2 := by nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
  nlinarith [norm_nonneg p, le_max_right R 0]

lemma volume_symX {s : Set Plane} (hs : MeasurableSet s) (hb : Bornology.IsBounded s) :
    volume (symX s) = volume s := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Plane)
  have hfin : ∀ x : ℝ, volume {y : ℝ | mkPlane x y ∈ s} ≠ ⊤ := by
    intro x
    refine ne_top_of_le_ne_top (measure_Icc_lt_top (μ := (volume : Measure ℝ)) (a := -(max R 0)) (b := max R 0)).ne ?_
    refine measure_mono fun y hy => ?_
    have hn : ‖mkPlane x y‖ ≤ max R 0 := by
      have := hR hy; rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hsq := norm_sq_plane (mkPlane x y)
    simp only [mkPlane_zero, mkPlane_one] at hsq
    exact abs_le.mp (by nlinarith [abs_nonneg y, sq_abs y, le_max_right R 0, norm_nonneg (mkPlane x y)])
  have hvol_eq : ∀ t : Set Plane, MeasurableSet t →
      volume t = ∫⁻ x : ℝ, volume {y : ℝ | mkPlane x y ∈ t} ∂volume := by
    intro t ht
    have h1 : volume t = volume (planeEquivProd.symm ⁻¹' t) :=
      (measurePreserving_planeEquivProd.symm.measure_preimage ht.nullMeasurableSet).symm
    rw [h1, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_apply (planeEquivProd.symm.measurable ht)]
    rfl
  rw [hvol_eq (symX s) (measurableSet_symX hs), hvol_eq s hs]
  congr 1 with x
  set L := (volume {y : ℝ | mkPlane x y ∈ s}).toReal
  have hset : {y : ℝ | mkPlane x y ∈ symX s} = Ioo (-(L / 2)) (L / 2) := by
    ext y; simp [symX, L, abs_lt]
  rw [hset, Real.volume_Ioo]
  have : L / 2 - -(L / 2) = L := by ring
  rw [this, ENNReal.ofReal_toReal (hfin x)]

lemma ediam_symX_le {s : Set Plane} (hb : Bornology.IsBounded s) :
    ediam (symX s) ≤ ediam s := by
  have hD_fin : ediam s ≠ ⊤ := Metric.isBounded_iff_ediam_ne_top.mp hb
  set D := (ediam s).toReal
  have hD_nn : 0 ≤ D := ENNReal.toReal_nonneg
  have hD_eq : ediam s = ENNReal.ofReal D := (ENNReal.ofReal_toReal hD_fin).symm
  rw [hD_eq]
  refine Metric.ediam_le fun p₁ hp₁ p₂ hp₂ => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have hslice_ne : ∀ p ∈ symX s, {y : ℝ | mkPlane (p 0) y ∈ s}.Nonempty := by
    intro p hp
    have hpos : 0 < volume {y : ℝ | mkPlane (p 0) y ∈ s} := by
      by_contra h0; push Not at h0
      have : volume {y : ℝ | mkPlane (p 0) y ∈ s} = 0 := nonpos_iff_eq_zero.mp h0
      have : |p 1| < 0 := by simpa [symX, this] using hp
      linarith [abs_nonneg (p 1)]
    exact MeasureTheory.nonempty_of_measure_ne_zero hpos.ne'
  have hslice_bdd : ∀ x : ℝ, BddBelow {y : ℝ | mkPlane x y ∈ s} ∧ BddAbove {y : ℝ | mkPlane x y ∈ s} := by
    intro x
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Plane)
    refine ⟨⟨-(max R 0), fun y hy => ?_⟩, ⟨max R 0, fun y hy => ?_⟩⟩
    · have hn : ‖mkPlane x y‖ ≤ max R 0 := by
        have := hR hy; rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      have hsq := norm_sq_plane (mkPlane x y); simp at hsq
      nlinarith [le_max_right R 0, norm_nonneg (mkPlane x y)]
    · have hn : ‖mkPlane x y‖ ≤ max R 0 := by
        have := hR hy; rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      have hsq := norm_sq_plane (mkPlane x y); simp at hsq
      nlinarith [le_max_right R 0, norm_nonneg (mkPlane x y)]
  set S1 := {y : ℝ | mkPlane (p₁ 0) y ∈ s}
  set S2 := {y : ℝ | mkPlane (p₂ 0) y ∈ s}
  have hne1 : S1.Nonempty := hslice_ne p₁ hp₁
  have hne2 : S2.Nonempty := hslice_ne p₂ hp₂
  have hb1 := hslice_bdd (p₁ 0)
  have hb2 := hslice_bdd (p₂ 0)
  have hlen1 : (volume S1).toReal ≤ sSup S1 - sInf S1 := by
    have hsub : S1 ⊆ Icc (sInf S1) (sSup S1) := fun y hy => ⟨csInf_le hb1.1 hy, le_csSup hb1.2 hy⟩
    have hm : (volume : Measure ℝ) S1 ≤ (volume : Measure ℝ) (Icc (sInf S1) (sSup S1)) := measure_mono hsub
    rw [Real.volume_Icc] at hm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr (csInf_le_csSup hne1 hb1.1 hb1.2)))
  have hlen2 : (volume S2).toReal ≤ sSup S2 - sInf S2 := by
    have hsub : S2 ⊆ Icc (sInf S2) (sSup S2) := fun y hy => ⟨csInf_le hb2.1 hy, le_csSup hb2.2 hy⟩
    have hm : (volume : Measure ℝ) S2 ≤ (volume : Measure ℝ) (Icc (sInf S2) (sSup S2)) := measure_mono hsub
    rw [Real.volume_Icc] at hm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr (csInf_le_csSup hne2 hb2.1 hb2.2)))
  have hdist_mem : ∀ y₁ ∈ S1, ∀ y₂ ∈ S2, (p₁ 0 - p₂ 0) ^ 2 + (y₁ - y₂) ^ 2 ≤ D ^ 2 := by
    intro y₁ hy₁ y₂ hy₂
    have hd : edist (mkPlane (p₁ 0) y₁) (mkPlane (p₂ 0) y₂) ≤ ENNReal.ofReal D :=
      hD_eq ▸ Metric.edist_le_ediam_of_mem hy₁ hy₂
    rw [edist_dist] at hd
    have hreal : dist (mkPlane (p₁ 0) y₁) (mkPlane (p₂ 0) y₂) ≤ D :=
      (ENNReal.ofReal_le_ofReal_iff hD_nn).mp hd
    have hsq := dist_sq_plane (mkPlane (p₁ 0) y₁) (mkPlane (p₂ 0) y₂)
    simp only [mkPlane_zero, mkPlane_one] at hsq
    nlinarith [dist_nonneg (x := mkPlane (p₁ 0) y₁) (y := mkPlane (p₂ 0) y₂)]
  have hdx_le : (p₁ 0 - p₂ 0) ^ 2 ≤ D ^ 2 := by
    obtain ⟨y₁, hy₁⟩ := hne1; obtain ⟨y₂, hy₂⟩ := hne2
    nlinarith [hdist_mem y₁ hy₁ y₂ hy₂]
  set M := Real.sqrt (D ^ 2 - (p₁ 0 - p₂ 0) ^ 2)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM_sq : M ^ 2 = D ^ 2 - (p₁ 0 - p₂ 0) ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hdx_le)
  have h1 : sSup S2 - sInf S1 ≤ M := by
    have : ∀ ε > 0, sSup S2 - sInf S1 - 2 * ε ≤ M := by
      intro ε hε
      obtain ⟨y₁, hy₁, hy₁_lt⟩ := Real.lt_sInf_add_pos hne1 hε
      obtain ⟨y₂, hy₂, hy₂_gt⟩ := exists_lt_of_lt_csSup hne2 (show sSup S2 - ε < sSup S2 by linarith)
      have hsq := hdist_mem y₁ hy₁ y₂ hy₂
      have hy_le : y₂ - y₁ ≤ M := by nlinarith
      linarith
    by_contra hgt; push Not at hgt
    linarith [this ((sSup S2 - sInf S1 - M) / 3) (by linarith)]
  have h2 : sSup S1 - sInf S2 ≤ M := by
    have : ∀ ε > 0, sSup S1 - sInf S2 - 2 * ε ≤ M := by
      intro ε hε
      obtain ⟨y₂, hy₂, hy₂_lt⟩ := Real.lt_sInf_add_pos hne2 hε
      obtain ⟨y₁, hy₁, hy₁_gt⟩ := exists_lt_of_lt_csSup hne1 (show sSup S1 - ε < sSup S1 by linarith)
      have hsq := hdist_mem y₁ hy₁ y₂ hy₂
      have hy_le : y₁ - y₂ ≤ M := by nlinarith
      linarith
    by_contra hgt; push Not at hgt
    linarith [this ((sSup S1 - sInf S2 - M) / 3) (by linarith)]
  have hdy : |p₁ 1 - p₂ 1| ≤ M := by
    have hp1' : |p₁ 1| < (volume S1).toReal / 2 := hp₁
    have hp2' : |p₂ 1| < (volume S2).toReal / 2 := hp₂
    calc |p₁ 1 - p₂ 1| ≤ |p₁ 1| + |p₂ 1| := abs_sub _ _
      _ ≤ (volume S1).toReal / 2 + (volume S2).toReal / 2 := by linarith
      _ ≤ (sSup S1 - sInf S1) / 2 + (sSup S2 - sInf S2) / 2 := by linarith
      _ = (sSup S2 - sInf S1) / 2 + (sSup S1 - sInf S2) / 2 := by ring
      _ ≤ M := by linarith
  have hdsq := dist_sq_plane p₁ p₂
  have hdysq : (p₁ 1 - p₂ 1) ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs (p₁ 1 - p₂ 1), abs_nonneg (p₁ 1 - p₂ 1)]
  nlinarith [dist_nonneg (x := p₁) (y := p₂)]

lemma symX_neg_one {s : Set Plane} {p : Plane} (hp : p ∈ symX s) : mkPlane (p 0) (-p 1) ∈ symX s := by
  simpa [symX] using hp

/-- **2D Bieberbach isodiametric inequality**: for any set `s ⊆ ℝ²`,
`volume s ≤ (π / 4) * (ediam s) ^ 2`. -/
theorem volume_le_pi_div_four_mul_ediam_sq (s : Set Plane) :
    volume s ≤ ENNReal.ofReal (Real.pi / 4) * ediam s ^ 2 := by
  by_cases htop : ediam s = ⊤
  · rw [htop]; simp [(ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < Real.pi / 4)).ne']
  have hsub : s ⊆ closure s := subset_closure
  have hdiam_cl : ediam (closure s) = ediam s := Metric.ediam_closure s
  have hb_cl : Bornology.IsBounded (closure s) :=
    Metric.isBounded_iff_ediam_ne_top.mpr (hdiam_cl ▸ htop)
  let t := symY (symX (closure s))
  have hm1 : MeasurableSet (symX (closure s)) := measurableSet_symX isClosed_closure.measurableSet
  have hb1 : Bornology.IsBounded (symX (closure s)) := symX_bounded hb_cl
  have hv1 : volume (symX (closure s)) = volume (closure s) :=
    volume_symX isClosed_closure.measurableSet hb_cl
  have hd1 : ediam (symX (closure s)) ≤ ediam s :=
    (ediam_symX_le hb_cl).trans_eq hdiam_cl
  have hm_swap : MeasurableSet (swapPlane '' symX (closure s)) := by
    have : swapPlane '' symX (closure s) = swapPlane ⁻¹' symX (closure s) := by
      ext p; constructor
      · rintro ⟨q, hq, rfl⟩
        have : swapPlane (swapPlane q) = q := by ext i; fin_cases i <;> simp
        simpa [this] using hq
      · intro hp; exact ⟨swapPlane p, hp, by ext i; fin_cases i <;> simp⟩
    rw [this]; exact swapPlane.continuous.measurable hm1
  have hb_swap : Bornology.IsBounded (swapPlane '' symX (closure s)) := by
    obtain ⟨R, hR⟩ := hb1.subset_closedBall (0 : Plane)
    refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := R)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_closedBall, dist_zero_right, swapPlane.norm_map]
    simpa [mem_closedBall, dist_zero_right] using hR hq
  have hmp_swap : ∀ u : Set Plane, volume (swapPlane '' u) = volume u := fun u => by
    let e : Plane ≃ᵐ Plane := swapPlane.toHomeomorph.toMeasurableEquiv
    have he : MeasurePreserving e volume volume := swapPlane.measurePreserving
    have hpre : swapPlane '' u = e.symm ⁻¹' u := by
      ext p; constructor
      · rintro ⟨q, hq, rfl⟩; simpa [e] using hq
      · intro hp; exact ⟨e.symm p, hp, e.apply_symm_apply p⟩
    rw [hpre]
    exact he.symm.measure_preimage_emb e.symm.measurableEmbedding u
  have hv2 : volume t = volume (closure s) := by
    dsimp [t, symY]
    rw [hmp_swap, volume_symX hm_swap hb_swap, hmp_swap, hv1]
  have hd2 : ediam t ≤ ediam s := by
    dsimp [t, symY]
    rw [swapPlane.isometry.ediam_image]
    refine (ediam_symX_le hb_swap).trans ?_
    rw [swapPlane.isometry.ediam_image]
    exact hd1
  have hsym : ∀ p ∈ t, -p ∈ t := by
    intro p hp
    rcases hp with ⟨q, hq, rfl⟩
    refine ⟨-q, ?_, by simp [map_neg]⟩
    change |-q 1| < ((volume {x : ℝ | mkPlane (-q 0) x ∈ swapPlane '' symX (closure s)}).toReal) / 2
    have hset : {x : ℝ | mkPlane (-q 0) x ∈ swapPlane '' symX (closure s)} =
        {x : ℝ | mkPlane (q 0) x ∈ swapPlane '' symX (closure s)} := by
      ext x
      have hswap : ∀ y : ℝ, mkPlane y x ∈ swapPlane '' symX (closure s) ↔ mkPlane x y ∈ symX (closure s) := by
        intro y; constructor
        · rintro ⟨r, hr, hre⟩
          have hr' : r = mkPlane x y := by
            apply swapPlane.injective; rw [hre]; ext i; fin_cases i <;> simp
          rwa [hr'] at hr
        · intro hr; exact ⟨mkPlane x y, hr, by ext i; fin_cases i <;> simp⟩
      simp only [mem_ofPred_eq, hswap]
      exact ⟨fun h => by
        have h' := symX_neg_one h
        simpa [mkPlane_zero, mkPlane_one, neg_neg] using h',
        fun h => by
          have h' := symX_neg_one h
          simpa [mkPlane_zero, mkPlane_one] using h'⟩
    rw [hset, abs_neg]; exact hq
  set D := (ediam s).toReal
  have hD_nn : 0 ≤ D := ENNReal.toReal_nonneg
  have hD_eq : ediam s = ENNReal.ofReal D := (ENNReal.ofReal_toReal htop).symm
  have ht_sub : t ⊆ closedBall (0 : Plane) (D / 2) := by
    intro p hp
    rw [mem_closedBall, dist_zero_right]
    have hd : edist p (-p) ≤ ediam s := (Metric.edist_le_ediam_of_mem hp (hsym p hp)).trans hd2
    rw [edist_dist, hD_eq] at hd
    have hreal : dist p (-p) ≤ D := (ENNReal.ofReal_le_ofReal_iff hD_nn).mp hd
    have h2 : dist p (-p) = 2 * ‖p‖ := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hvol_ball : volume (closedBall (0 : Plane) (D / 2)) =
      ENNReal.ofReal (Real.pi / 4) * ediam s ^ 2 := by
    rw [EuclideanSpace.volume_closedBall (ι := Fin 2) (0 : Plane) (D / 2)]
    simp only [Fintype.card_fin]
    have hgamma : Real.Gamma (2 / 2 + 1) = 1 := by norm_num
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hgamma, div_one, hD_eq, Real.sq_sqrt Real.pi_pos.le]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hD_nn,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  calc volume s ≤ volume (closure s) := measure_mono hsub
    _ = volume t := hv2.symm
    _ ≤ volume (closedBall (0 : Plane) (D / 2)) := measure_mono ht_sub
    _ = ENNReal.ofReal (Real.pi / 4) * ediam s ^ 2 := hvol_ball

/-- **2D isodiametric lower bound on Hausdorff measure**:
`volume s ≤ (π / 4) * μH[2] s` for every `s ⊆ Plane`. -/
theorem volume_le_pi_div_four_mul_hausdorff (s : Set Plane) :
    volume s ≤ ENNReal.ofReal (Real.pi / 4) * μH[2] s := by
  have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.pi / 4) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hne : ENNReal.ofReal (Real.pi / 4) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv : volume s / ENNReal.ofReal (Real.pi / 4) ≤ μH[2] s := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le 1 zero_lt_one ?_
    refine le_iInf₂ fun t hcov => le_iInf fun _ => ?_
    calc volume s / ENNReal.ofReal (Real.pi / 4)
        ≤ (∑' n, volume (t n)) / ENNReal.ofReal (Real.pi / 4) :=
          ENNReal.div_le_div_right ((measure_mono hcov).trans (measure_iUnion_le t)) _
      _ ≤ (∑' n, ENNReal.ofReal (Real.pi / 4) * ediam (t n) ^ 2) / ENNReal.ofReal (Real.pi / 4) :=
          ENNReal.div_le_div_right (ENNReal.tsum_le_tsum fun n => volume_le_pi_div_four_mul_ediam_sq (t n)) _
      _ = ((∑' n, ediam (t n) ^ 2) * ENNReal.ofReal (Real.pi / 4)) / ENNReal.ofReal (Real.pi / 4) := by
          rw [ENNReal.tsum_mul_left, mul_comm]
      _ = ∑' n, ediam (t n) ^ 2 := ENNReal.mul_div_cancel_right hc.ne' hne
      _ = ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (2 : ℝ) := by
          congr 1 with n
          by_cases h : (t n).Nonempty
          · simp [h]
          · rw [Set.not_nonempty_iff_eq_empty.mp h]; simp
  calc volume s = ENNReal.ofReal (Real.pi / 4) * (volume s / ENNReal.ofReal (Real.pi / 4)) :=
        (ENNReal.mul_div_cancel hc.ne' hne).symm
    _ ≤ ENNReal.ofReal (Real.pi / 4) * μH[2] s := by gcongr

end FillingArea.Area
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

/-- Exact area lower bound for a smooth chart `φ` on any measurable subset `E ⊆ W ∩ upperHalf`:
`∫⁻ u in E, ENNReal.ofReal (areaDensity φ u) ≤ ENNReal.ofReal (π / 4) * μH[2] (φ '' E)`. -/
theorem lintegral_areaDensity_le_hausdorff
    {M : Set (EuclideanSpace ℝ (Fin N))} (hM_closed : IsClosed M)
    {W : Set Plane} {φ : Plane → EuclideanSpace ℝ (Fin N)}
    (hchart : IsChart M W φ)
    (areaDensity : (Plane → EuclideanSpace ℝ (Fin N)) → Plane → ℝ)
    (harea_cont : ContinuousOn (areaDensity φ) W)
    (harea_def : ∀ u, areaDensity φ u = Real.sqrt (Matrix.of fun i j : Fin 2 =>
      inner ℝ (fderiv ℝ φ u (EuclideanSpace.single i 1))
        (fderiv ℝ φ u (EuclideanSpace.single j 1))).det)
    (hlin : ∀ (T : Plane →L[ℝ] EuclideanSpace ℝ (Fin N)), Function.Injective T → ∀ (s : Set Plane),
      ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin 2 =>
        inner ℝ (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1))).det) * volume s ≤
      ENNReal.ofReal (Real.pi / 4) * μH[2] (T '' s))
    {E : Set Plane} (hEm : MeasurableSet E) (hEW : E ⊆ W ∩ upperHalf) :
    ∫⁻ u in E, ENNReal.ofReal (areaDensity φ u) ≤
      ENNReal.ofReal (Real.pi / 4) * μH[2] (φ '' E) := by
  suffices hδ : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∫⁻ u in E, ENNReal.ofReal (areaDensity φ u) ≤
        ENNReal.ofReal ((1 + δ) / (1 - δ) ^ 2) * (ENNReal.ofReal (Real.pi / 4) * μH[2] (φ '' E)) by
    by_cases htop : ENNReal.ofReal (Real.pi / 4) * μH[2] (φ '' E) = ⊤
    · rw [htop]; exact le_top
    · have hlim : Tendsto (fun k : ℕ =>
          ENNReal.ofReal ((1 + (1 / ((k : ℝ) + 2))) / (1 - (1 / ((k : ℝ) + 2))) ^ 2) *
            (ENNReal.ofReal (Real.pi / 4) * μH[2] (φ '' E)))
          atTop (𝓝 (ENNReal.ofReal 1 * (ENNReal.ofReal (Real.pi / 4) * μH[2] (φ '' E)))) := by
        refine ENNReal.Tendsto.mul_const ?_ (Or.inr htop)
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
          exact this.congr fun k => by simp [Nat.cast_add]
        have hnum : Tendsto (fun k : ℕ => 1 + (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
        have hden : Tendsto (fun k : ℕ => (1 - (1 : ℝ) / ((k : ℝ) + 2)) ^ 2) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow 2
        have hdiv := hnum.div hden one_ne_zero
        simp only [div_one] at hdiv
        exact hdiv
      simp only [ENNReal.ofReal_one, one_mul] at hlim
      refine ge_of_tendsto hlim (Eventually.of_forall fun k => hδ _ (by positivity) ?_)
      rw [div_lt_one (by positivity)]; linarith
  intro δ hδ0 hδ1
  have hW_open : IsOpen W := hchart.1
  have hφ_sm : ContDiffOn ℝ ∞ φ W := hchart.2.1
  have hφ_fd_cont : ContinuousOn (fderiv ℝ φ) W := hφ_sm.continuousOn_fderiv_of_isOpen hW_open (by simp)
  have hgood : ∀ u ∈ E, ∃ r : ℝ, 0 < r ∧ ball u r ⊆ W ∧
      (∀ w ∈ ball u r, areaDensity φ w ≤ (1 + δ) * areaDensity φ u) ∧
      (∀ x ∈ ball u r, ∀ y ∈ ball u r, (1 - δ) * ‖fderiv ℝ φ u (x - y)‖ ≤ ‖φ x - φ y‖) := by
    intro u hu
    have huW : u ∈ W := (hEW hu).1
    have hTu_inj : Function.Injective (fderiv ℝ φ u) := hchart.2.2.1 u (hEW hu)
    obtain ⟨c0, hc0_pos, hc0⟩ := exists_lower_bound_injective_clm (fderiv ℝ φ u) hTu_inj
    have harea_pos : 0 < areaDensity φ u := by
      rw [harea_def]
      refine Real.sqrt_pos.mpr ?_
      have := hlin (fderiv ℝ φ u) hTu_inj (closedBall 0 1)
      have hv_pos : 0 < volume (closedBall (0 : Plane) 1) := measure_closedBall_pos volume 0 zero_lt_one
      set v0 := fderiv ℝ φ u (EuclideanSpace.single 0 1)
      set v1 := fderiv ℝ φ u (EuclideanSpace.single 1 1)
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, real_inner_self_eq_norm_sq]
      rw [show inner ℝ v1 v0 = inner ℝ v0 v1 from real_inner_comm v0 v1]
      have h0_ne : v0 ≠ 0 := fun h => by
        have := congrArg (fun w : Plane => w 0) (hTu_inj (h.trans (map_zero _).symm)); simp at this
      have hcs := abs_real_inner_le_norm v0 v1
      have hle : (inner ℝ v0 v1) ^ 2 ≤ ‖v0‖ ^ 2 * ‖v1‖ ^ 2 := by
        calc (inner ℝ v0 v1) ^ 2 = |inner ℝ v0 v1| ^ 2 := (sq_abs _).symm
          _ ≤ (‖v0‖ * ‖v1‖) ^ 2 := by nlinarith [abs_nonneg (inner ℝ v0 v1), norm_nonneg v0, norm_nonneg v1]
          _ = ‖v0‖ ^ 2 * ‖v1‖ ^ 2 := by ring
      refine lt_of_le_of_ne (by nlinarith) fun h0 => ?_
      set lam := inner ℝ v0 v1 / ‖v0‖ ^ 2
      have hz : ‖v1 - lam • v0‖ ^ 2 = 0 := by
        have hn0 : ‖v0‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr h0_ne)).ne'
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, show inner ℝ v1 v0 = inner ℝ v0 v1 from real_inner_comm v0 v1]
        dsimp [lam]; field_simp [hn0]; nlinarith
      have hdep : v1 = lam • v0 := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v1 - lam • v0)]))
      have hpre : fderiv ℝ φ u (EuclideanSpace.single 1 1 - lam • EuclideanSpace.single 0 1) = 0 := by
        rw [map_sub, map_smul]; exact sub_eq_zero.mpr hdep
      have := congrArg (fun w : Plane => w 1) (hTu_inj (hpre.trans (map_zero _).symm)); simp at this
    obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds huW)
    obtain ⟨r2, hr2_pos, hr2⟩ := Metric.continuousAt_iff.mp (harea_cont.continuousAt (hW_open.mem_nhds huW))
      (δ * areaDensity φ u) (mul_pos hδ0 harea_pos)
    obtain ⟨r3, hr3_pos, hr3⟩ := Metric.continuousAt_iff.mp (hφ_fd_cont.continuousAt (hW_open.mem_nhds huW))
      (δ * c0) (mul_pos hδ0 hc0_pos)
    refine ⟨min r1 (min r2 r3), lt_min hr1_pos (lt_min hr2_pos hr3_pos),
      (ball_subset_ball (min_le_left _ _)).trans hr1, ?_, ?_⟩
    · intro w hw
      have hd : dist (areaDensity φ w) (areaDensity φ u) < δ * areaDensity φ u :=
        hr2 (lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    · intro x hx y hy
      let g : Plane → EuclideanSpace ℝ (Fin N) := fun z => φ z - fderiv ℝ φ u z
      have hbd : ∀ z ∈ ball u (min r1 (min r2 r3)), ‖fderiv ℝ g z‖ ≤ δ * c0 := fun z hz => by
        have hz1 : z ∈ ball u r1 := ball_subset_ball (min_le_left _ _) hz
        have hzW : z ∈ W := hr1 hz1
        have hfd_g : HasFDerivAt g (fderiv ℝ φ z - fderiv ℝ φ u) z :=
          ((hφ_sm.contDiffAt (hW_open.mem_nhds hzW)).differentiableAt (by simp)).hasFDerivAt.sub
            (fderiv ℝ φ u).hasFDerivAt
        rw [hfd_g.fderiv]
        have hd : ‖fderiv ℝ φ z - fderiv ℝ φ u‖ < δ * c0 := by
          simpa [dist_eq_norm] using hr3 (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
        exact hd.le
      have hmvt : ‖g x - g y‖ ≤ (δ * c0) * ‖x - y‖ :=
        (convex_ball u (min r1 (min r2 r3))).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz => ((hφ_sm.contDiffAt (hW_open.mem_nhds (hr1 (ball_subset_ball (min_le_left _ _) hz)))).differentiableAt (by simp)).sub
            (fderiv ℝ φ u).differentiableAt)
          hbd hy hx
      have hrev : ‖fderiv ℝ φ u (x - y)‖ - ‖φ x - φ y‖ ≤ ‖g x - g y‖ := by
        have : fderiv ℝ φ u (x - y) = (φ x - φ y) - (g x - g y) := by dsimp [g]; rw [map_sub]; abel
        have htr : ‖fderiv ℝ φ u (x - y)‖ ≤ ‖φ x - φ y‖ + ‖g x - g y‖ := by
          rw [this]; exact norm_sub_le _ _
        linarith
      have hlow : c0 * ‖x - y‖ ≤ ‖fderiv ℝ φ u (x - y)‖ := hc0 (x - y)
      nlinarith
  choose r hr_pos hr_sub hr_area hr_lip using fun u : ↥E => hgood u.val u.property
  have hcov : E ⊆ ⋃ u : ↥E, ball u.val (r u) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨T, hT_count, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun u : ↥E => ball u.val (r u)) (fun _ => isOpen_ball)
  by_cases hE_empty : E = ∅
  · simp [hE_empty]
  obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.mpr hE_empty
  have hT_ne : T.Nonempty := by
    by_contra hTe
    rw [not_nonempty_iff_eq_empty] at hTe
    have : x0 ∈ ⋃ u ∈ T, ball u.val (r u) := hT_cov ▸ hcov hx0
    simp [hTe] at this
  obtain ⟨seq, hseq_range⟩ := hT_count.exists_eq_range hT_ne
  let B : ℕ → Set Plane := fun n => ball (seq n).val (r (seq n))
  let En : ℕ → Set Plane := fun n => (E ∩ B n) \ ⋃ i < n, B i
  have hEn_meas : ∀ n, MeasurableSet (En n) := fun n =>
    (hEm.inter measurableSet_ball).diff (MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_ball)
  have hEn_disj : Pairwise (Function.onFun Disjoint En) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun x hxi hxj => hxj.2 (mem_biUnion hlt hxi.1.2)
    · exact Set.disjoint_left.mpr fun x hxi hxj => hxi.2 (mem_biUnion hgt hxj.1.2)
  have hEn_union : (⋃ n, En n) = E := by
    refine Subset.antisymm (iUnion_subset fun n => sdiff_subset.trans inter_subset_left) fun x hx => ?_
    have hmem : x ∈ ⋃ n, B n := by
      have : x ∈ ⋃ u ∈ T, ball u.val (r u) := hT_cov ▸ hcov hx
      obtain ⟨u, huT, hxu⟩ := mem_iUnion₂.mp this
      rw [hseq_range] at huT
      obtain ⟨n, rfl⟩ := huT
      exact mem_iUnion.mpr ⟨n, hxu⟩
    let hex : ∃ n, x ∈ B n := mem_iUnion.mp hmem
    classical
    let n0 := Nat.find hex
    exact mem_iUnion.mpr ⟨n0, ⟨hx, Nat.find_spec hex⟩, fun hm => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hm
      exact Nat.find_min hex hi hxi⟩
  have hφEn_disj : Pairwise (Function.onFun Disjoint fun n => φ '' En n) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : x = y := hchart.2.2.2.1 (hEW hx.1.1) (hEW hy.1.1) hyx.symm
    exact Set.disjoint_left.mp (hEn_disj hij) hx (hxy ▸ hy)
  have hpiece : ∀ n, ∫⁻ u in En n, ENNReal.ofReal (areaDensity φ u) ≤
      ENNReal.ofReal ((1 + δ) / (1 - δ) ^ 2) * (ENNReal.ofReal (Real.pi / 4) * μH[2] (φ '' En n)) := by
    intro n
    let u0 := (seq n).val
    let T0 := fderiv ℝ φ u0
    have hT0_inj : Function.Injective T0 := hchart.2.2.1 u0 (hEW (seq n).property)
    have h1 : ∫⁻ u in En n, ENNReal.ofReal (areaDensity φ u) ≤
        ENNReal.ofReal ((1 + δ) * areaDensity φ u0) * volume (En n) := by
      calc ∫⁻ u in En n, ENNReal.ofReal (areaDensity φ u)
          ≤ ∫⁻ _ in En n, ENNReal.ofReal ((1 + δ) * areaDensity φ u0) :=
            setLIntegral_mono_ae measurable_const.aemeasurable
              (Eventually.of_forall fun u hu => ENNReal.ofReal_le_ofReal (hr_area (seq n) u hu.1.2))
        _ = ENNReal.ofReal ((1 + δ) * areaDensity φ u0) * volume (En n) := by
            rw [setLIntegral_const]
    let K : NNReal := ⟨(1 - δ)⁻¹, inv_nonneg.mpr (sub_pos.mpr hδ1).le⟩
    have hmeas_img : μH[2] (T0 '' En n) ≤ (K : ℝ≥0∞) ^ (2 : ℝ) * μH[2] (φ '' En n) := by
      classical
      let ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun p =>
        if h : ∃ x ∈ En n, φ x = p then T0 h.choose else 0
      have himg_eq : ψ '' (φ '' En n) = T0 '' En n := by
        ext q; constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          have hex : ∃ y ∈ En n, φ y = φ x := ⟨x, hx, rfl⟩
          have hy : hex.choose = x := hchart.2.2.2.1 (hEW hex.choose_spec.1.1.1) (hEW hx.1.1) hex.choose_spec.2
          exact ⟨x, hx, by simp [ψ, dif_pos hex, hy]⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨φ x, ⟨x, hx, rfl⟩, ?_⟩
          have hex : ∃ y ∈ En n, φ y = φ x := ⟨x, hx, rfl⟩
          have hy : hex.choose = x := hchart.2.2.2.1 (hEW hex.choose_spec.1.1.1) (hEW hx.1.1) hex.choose_spec.2
          simp [ψ, dif_pos hex, hy]
      have hlip_ψ : LipschitzOnWith K ψ (φ '' En n) := by
        intro p1 hp1 p2 hp2
        obtain ⟨x, hx, rfl⟩ := hp1
        obtain ⟨y, hy, rfl⟩ := hp2
        have hex1 : ∃ z ∈ En n, φ z = φ x := ⟨x, hx, rfl⟩
        have hex2 : ∃ z ∈ En n, φ z = φ y := ⟨y, hy, rfl⟩
        have hz1 : hex1.choose = x := hchart.2.2.2.1 (hEW hex1.choose_spec.1.1.1) (hEW hx.1.1) hex1.choose_spec.2
        have hz2 : hex2.choose = y := hchart.2.2.2.1 (hEW hex2.choose_spec.1.1.1) (hEW hy.1.1) hex2.choose_spec.2
        have hp1' : ψ (φ x) = T0 x := by simp [ψ, dif_pos hex1, hz1]
        have hp2' : ψ (φ y) = T0 y := by simp [ψ, dif_pos hex2, hz2]
        rw [hp1', hp2', edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
        have hbd : ‖T0 x - T0 y‖ ≤ (1 - δ)⁻¹ * ‖φ x - φ y‖ := by
          rw [← map_sub]
          have := hr_lip (seq n) x hx.1.2 y hy.1.2
          exact (le_inv_mul_iff₀ (sub_pos.mpr hδ1)).mpr this
        calc ENNReal.ofReal ‖T0 x - T0 y‖
            ≤ ENNReal.ofReal ((1 - δ)⁻¹ * ‖φ x - φ y‖) := ENNReal.ofReal_le_ofReal hbd
          _ = ENNReal.ofReal (1 - δ)⁻¹ * ENNReal.ofReal ‖φ x - φ y‖ := ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hδ1).le)
          _ = (K : ℝ≥0∞) * ENNReal.ofReal ‖φ x - φ y‖ := by
              rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (sub_pos.mpr hδ1).le)]; rfl
      rw [← himg_eq]
      exact hlip_ψ.hausdorffMeasure_image_le (by norm_num)
    have hK_sq : (K : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal ((1 - δ) ^ 2)⁻¹ := by
      have : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [this, ENNReal.rpow_natCast, ← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal ((1 - δ)⁻¹) ^ 2 = ENNReal.ofReal ((1 - δ) ^ 2)⁻¹
      rw [← ENNReal.ofReal_pow (inv_nonneg.mpr (sub_pos.mpr hδ1).le), inv_pow]
    calc ∫⁻ u in En n, ENNReal.ofReal (areaDensity φ u)
        ≤ ENNReal.ofReal ((1 + δ) * areaDensity φ u0) * volume (En n) := h1
      _ = ENNReal.ofReal (1 + δ) * (ENNReal.ofReal (areaDensity φ u0) * volume (En n)) := by
          rw [ENNReal.ofReal_mul (by linarith), mul_assoc]
      _ ≤ ENNReal.ofReal (1 + δ) * (ENNReal.ofReal (Real.pi / 4) * μH[2] (T0 '' En n)) :=
          mul_le_mul_of_nonneg_left (by rw [harea_def]; exact hlin T0 hT0_inj (En n)) (by simp)
      _ ≤ ENNReal.ofReal (1 + δ) * (ENNReal.ofReal (Real.pi / 4) * ((K : ℝ≥0∞) ^ (2 : ℝ) * μH[2] (φ '' En n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmeas_img (by simp)) (by simp)
      _ = ENNReal.ofReal ((1 + δ) / (1 - δ) ^ 2) * (ENNReal.ofReal (Real.pi / 4) * μH[2] (φ '' En n)) := by
          rw [hK_sq, show (1 + δ) / (1 - δ) ^ 2 = (1 + δ) * ((1 - δ) ^ 2)⁻¹ from div_eq_mul_inv _ _,
            ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + δ)]
          ring
  have hmeas_φEn : ∀ n, MeasurableSet (φ '' En n) := by
    intro n
    obtain ⟨U, hU_open, hU_eq⟩ := hchart.2.2.2.2.2
    let e := hchart.2.2.2.2.1.toHomeomorph
    have hMU_meas : MeasurableSet (range ((W ∩ upperHalf).domRestrict φ)) := by
      have hrange : range ((W ∩ upperHalf).domRestrict φ) = M ∩ U := by
        rw [← hU_eq]; ext p
        exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
      rw [hrange]; exact hM_closed.measurableSet.inter hU_open.measurableSet
    have : φ '' En n = Subtype.val '' (e '' ((Subtype.val : ↥(W ∩ upperHalf) → Plane) ⁻¹' En n)) := by
      ext p; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨φ x, ⟨⟨x, hEW hx.1.1⟩, rfl⟩⟩, ⟨⟨x, hEW hx.1.1⟩, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨x, hxW⟩, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [this]
    have hpre : MeasurableSet ((Subtype.val : ↥(W ∩ upperHalf) → Plane) ⁻¹' En n) :=
      (hEn_meas n).preimage continuous_subtype_val.measurable
    have heimg : MeasurableSet (e '' ((Subtype.val : ↥(W ∩ upperHalf) → Plane) ⁻¹' En n)) :=
      e.measurableEmbedding.measurableSet_image.mpr hpre
    exact (MeasurableEmbedding.subtype_coe hMU_meas).measurableSet_image.mpr heimg
  conv_lhs => rw [← hEn_union, lintegral_iUnion hEn_meas hEn_disj]
  calc ∑' n, ∫⁻ u in En n, ENNReal.ofReal (areaDensity φ u)
      ≤ ∑' n, ENNReal.ofReal ((1 + δ) / (1 - δ) ^ 2) * (ENNReal.ofReal (Real.pi / 4) * μH[2] (φ '' En n)) :=
        ENNReal.tsum_le_tsum hpiece
    _ = ENNReal.ofReal ((1 + δ) / (1 - δ) ^ 2) * (ENNReal.ofReal (Real.pi / 4) * ∑' n, μH[2] (φ '' En n)) := by
        simp_rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal ((1 + δ) / (1 - δ) ^ 2) * (ENNReal.ofReal (Real.pi / 4) * μH[2] (⋃ n, φ '' En n)) := by
        rw [measure_iUnion hφEn_disj hmeas_φEn]
    _ = ENNReal.ofReal ((1 + δ) / (1 - δ) ^ 2) * (ENNReal.ofReal (Real.pi / 4) * μH[2] (φ '' E)) := by
        rw [← image_iUnion, hEn_union]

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

/-- **Surface Area Lower Bound**: for a finite oriented atlas covering compact `M` with a
nonnegative partition of unity `χ_k` supported in `φ_k '' (W_k ∩ H)`,
`∑_k ∫⁻ u in W_k ∩ H, ENNReal.ofReal (χ_k (φ_k u) * areaDensity (φ_k) u) ≤ ENNReal.ofReal (π / 4) * μH[2] M`! -/
theorem sum_lintegral_areaDensity_le_hausdorff
    {M : Set (EuclideanSpace ℝ (Fin N))} (hM_closed : IsClosed M)
    {m : ℕ} (W : Fin m → Set Plane) (φ : Fin m → Plane → EuclideanSpace ℝ (Fin N))
    (U : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (hU_open : ∀ k, IsOpen (U k))
    (hchart : ∀ k, IsChart M (W k) (φ k))
    (himg_eq : ∀ k, φ k '' (W k ∩ upperHalf) = M ∩ U k)
    (areaDensity : (Plane → EuclideanSpace ℝ (Fin N)) → Plane → ℝ)
    (harea_nn : ∀ k u, 0 ≤ areaDensity (φ k) u)
    (harea_cont : ∀ k, ContinuousOn (areaDensity (φ k)) (W k))
    (harea_bound : ∀ k {E : Set Plane}, MeasurableSet E → E ⊆ W k ∩ upperHalf →
      ∫⁻ u in E, ENNReal.ofReal (areaDensity (φ k) u) ≤ ENNReal.ofReal (Real.pi / 4) * μH[2] (φ k '' E))
    (χ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ)
    (hχ_meas : ∀ j k, AEMeasurable (fun v => χ k (φ j v)) (volume.restrict (W j ∩ upperHalf)))
    (hχ_nn : ∀ k p, 0 ≤ χ k p)
    (hχ_sum : ∀ p ∈ M, ∑ k : Fin m, χ k p = 1)
    (hχ_supp : ∀ k p, p ∉ φ k '' (W k ∩ upperHalf) → χ k p = 0)
    (hcv_area : ∀ j k {E : Set Plane}, MeasurableSet E → E ⊆ W j ∩ upperHalf →
      φ j '' E ⊆ φ k '' (W k ∩ upperHalf) →
      ∫⁻ v in E, ENNReal.ofReal (χ k (φ j v) * areaDensity (φ j) v) =
      ∫⁻ u in (W k ∩ upperHalf) ∩ φ k ⁻¹' (φ j '' E), ENNReal.ofReal (χ k (φ k u) * areaDensity (φ k) u)) :
    ∑ k : Fin m, ∫⁻ u in W k ∩ upperHalf, ENNReal.ofReal (χ k (φ k u) * areaDensity (φ k) u) ≤
      ENNReal.ofReal (Real.pi / 4) * μH[2] M := by
  let Ej : Fin m → Set (EuclideanSpace ℝ (Fin N)) := fun j =>
    (M ∩ U j) \ ⋃ (i : Fin m) (_ : i < j), (M ∩ U i)
  have hEj_meas : ∀ j, MeasurableSet (Ej j) := fun j =>
    (hM_closed.measurableSet.inter (hU_open j).measurableSet).diff
      (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
        hM_closed.measurableSet.inter (hU_open i).measurableSet)
  have hEj_disj : Pairwise (Function.onFun Disjoint Ej) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_left.mpr fun p hpi hpj => hpj.2 (mem_biUnion hlt hpi.1)
    · exact Set.disjoint_left.mpr fun p hpi hpj => hpi.2 (mem_biUnion hgt hpj.1)
  have hEj_sub_MU : ∀ j, Ej j ⊆ M ∩ U j := fun j => sdiff_subset
  have hMU_eq_union : ∀ k, M ∩ U k = ⋃ j : Fin m, (M ∩ U k) ∩ Ej j := by
    intro k; ext p; constructor
    · intro hp
      have hex : ∃ n : ℕ, ∃ hn : n < m, p ∈ M ∩ U ⟨n, hn⟩ := ⟨k.val, k.isLt, hp⟩
      classical
      let n0 := Nat.find hex
      have hn0 := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨⟨n0, hn0.1⟩, hp, hn0.2, fun hm => ?_⟩
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp hm
      exact Nat.find_min hex hi ⟨i.isLt, hpi⟩
    · rintro hp; obtain ⟨j, hj⟩ := mem_iUnion.mp hp; exact hj.1
  let Fkj : Fin m → Fin m → Set Plane := fun k j => (W k ∩ upperHalf) ∩ φ k ⁻¹' Ej j
  let Gjk : Fin m → Fin m → Set Plane := fun j k => (W j ∩ upperHalf) ∩ φ j ⁻¹' ((M ∩ U k) ∩ Ej j)
  have hFkj_meas : ∀ k j, MeasurableSet (Fkj k j) := fun k j => by
    have hWk_meas : MeasurableSet (W k ∩ upperHalf) := by
      have hH : MeasurableSet upperHalf :=
        measurableSet_le measurable_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
      exact (hchart k).1.measurableSet.inter hH
    have hc : Continuous ((W k ∩ upperHalf).domRestrict (φ k)) :=
      (hchart k).2.2.2.2.1.continuous
    have hpre_sub : MeasurableSet (((W k ∩ upperHalf).domRestrict (φ k)) ⁻¹' Ej j) :=
      (hEj_meas j).preimage hc.measurable
    have himg_eq : Subtype.val '' (((W k ∩ upperHalf).domRestrict (φ k)) ⁻¹' Ej j) = Fkj k j := by
      ext u; constructor
      · rintro ⟨⟨v, hv⟩, hmem, rfl⟩; exact ⟨hv, hmem⟩
      · rintro ⟨hu, hmem⟩; exact ⟨⟨u, hu⟩, hmem, rfl⟩
    rw [← himg_eq]
    exact (MeasurableEmbedding.subtype_coe hWk_meas).measurableSet_image.mpr hpre_sub
  have hGjk_meas : ∀ j k, MeasurableSet (Gjk j k) := fun j k => by
    have hWj_meas : MeasurableSet (W j ∩ upperHalf) :=
      (hchart j).1.measurableSet.inter
        (measurableSet_le measurable_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
    have htarget : MeasurableSet ((M ∩ U k) ∩ Ej j) :=
      (hM_closed.measurableSet.inter (hU_open k).measurableSet).inter (hEj_meas j)
    have hpre_sub : MeasurableSet (((W j ∩ upperHalf).domRestrict (φ j)) ⁻¹' ((M ∩ U k) ∩ Ej j)) :=
      htarget.preimage (hchart j).2.2.2.2.1.continuous.measurable
    have himg_eq : Subtype.val '' (((W j ∩ upperHalf).domRestrict (φ j)) ⁻¹' ((M ∩ U k) ∩ Ej j)) = Gjk j k := by
      ext v; constructor
      · rintro ⟨⟨a, ha⟩, hmem, rfl⟩; exact ⟨ha, hmem⟩
      · rintro ⟨hv, hmem⟩; exact ⟨⟨v, hv⟩, hmem, rfl⟩
    rw [← himg_eq]
    exact (MeasurableEmbedding.subtype_coe hWj_meas).measurableSet_image.mpr hpre_sub
  have hFkj_disj : ∀ k, Pairwise (Function.onFun Disjoint (Fkj k)) := fun k i j hij =>
    Set.disjoint_left.mpr fun u hui huj => Set.disjoint_left.mp (hEj_disj hij) hui.2 huj.2
  have hFkj_union : ∀ k, (⋃ j : Fin m, Fkj k j) = W k ∩ upperHalf := fun k => by
    ext u; constructor
    · rintro hu; obtain ⟨j, hj⟩ := mem_iUnion.mp hu; exact hj.1
    · intro hu
      have hmem : φ k u ∈ M ∩ U k := by rw [← himg_eq k]; exact ⟨u, hu, rfl⟩
      rw [hMU_eq_union k] at hmem
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      exact mem_iUnion.mpr ⟨j, hu, hj.2⟩
  have hGjk_img : ∀ j k, φ j '' Gjk j k = (M ∩ U k) ∩ Ej j := fun j k => by
    ext p; constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · rintro ⟨hMU, hEj⟩
      have hmem : p ∈ φ j '' (W j ∩ upperHalf) := by rw [himg_eq j]; exact hEj_sub_MU j hEj
      obtain ⟨v, hv, rfl⟩ := hmem
      exact ⟨v, ⟨hv, hMU, hEj⟩, rfl⟩
  have hFkj_pre : ∀ j k, (W k ∩ upperHalf) ∩ φ k ⁻¹' (φ j '' Gjk j k) = Fkj k j := fun j k => by
    rw [hGjk_img j k]; ext u; constructor
    · rintro ⟨hu, _, hEj⟩; exact ⟨hu, hEj⟩
    · rintro ⟨hu, hEj⟩; exact ⟨hu, by rw [← himg_eq k]; exact ⟨u, hu, rfl⟩, hEj⟩
  have hsum_j : ∀ j : Fin m,
      ∑ k : Fin m, ∫⁻ v in Gjk j k, ENNReal.ofReal (χ k (φ j v) * areaDensity (φ j) v) =
      ∫⁻ v in Fkj j j, ENNReal.ofReal (areaDensity (φ j) v) := by
    intro j
    have hsub : ∀ k : Fin m, Gjk j k ⊆ Fkj j j := fun k v hv => ⟨hv.1, hv.2.2⟩
    have hsupp_zero : ∀ k : Fin m,
        ∫⁻ v in Gjk j k, ENNReal.ofReal (χ k (φ j v) * areaDensity (φ j) v) =
        ∫⁻ v in Fkj j j, ENNReal.ofReal (χ k (φ j v) * areaDensity (φ j) v) := fun k => by
      rw [← lintegral_indicator (hGjk_meas j k), ← lintegral_indicator (hFkj_meas j j)]
      refine lintegral_congr fun v => ?_
      by_cases hvG : v ∈ Gjk j k
      · simp [Set.indicator_of_mem hvG, Set.indicator_of_mem (hsub k hvG)]
      · simp only [Set.indicator_of_notMem hvG]
        by_cases hvF : v ∈ Fkj j j
        · simp only [Set.indicator_of_mem hvF]
          have hnot : φ j v ∉ φ k '' (W k ∩ upperHalf) := fun hm => by
            rw [himg_eq k] at hm; exact hvG ⟨hvF.1, hm, hvF.2⟩
          simp [hχ_supp k (φ j v) hnot]
        · simp [Set.indicator_of_notMem hvF]
    simp_rw [hsupp_zero]
    rw [← lintegral_finsetSum' _ fun k _ => by
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((hχ_meas j k).mono_measure (Measure.restrict_mono (show Fkj j j ⊆ W j ∩ upperHalf from inter_subset_left) le_rfl)
          |>.mul ((harea_cont j).aemeasurable (hchart j).1.measurableSet |>.mono_measure
            (Measure.restrict_mono (show Fkj j j ⊆ W j from fun v hv => hv.1.1) le_rfl)))]
    refine setLIntegral_congr_fun (hFkj_meas j j) fun v hv => ?_
    have hnn_sum : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 ≤ χ k (φ j v) * areaDensity (φ j) v :=
      fun k _ => mul_nonneg (hχ_nn k _) (harea_nn j v)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn_sum, ← Finset.sum_mul,
      hχ_sum (φ j v) (hEj_sub_MU j hv.2).1, one_mul]
  calc ∑ k : Fin m, ∫⁻ u in W k ∩ upperHalf, ENNReal.ofReal (χ k (φ k u) * areaDensity (φ k) u)
      = ∑ k : Fin m, ∑ j : Fin m, ∫⁻ u in Fkj k j, ENNReal.ofReal (χ k (φ k u) * areaDensity (φ k) u) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← hFkj_union k, lintegral_iUnion (hFkj_meas k) (hFkj_disj k), tsum_fintype]
    _ = ∑ j : Fin m, ∑ k : Fin m, ∫⁻ u in Fkj k j, ENNReal.ofReal (χ k (φ k u) * areaDensity (φ k) u) :=
          Finset.sum_comm
    _ = ∑ j : Fin m, ∑ k : Fin m, ∫⁻ v in Gjk j k, ENNReal.ofReal (χ k (φ j v) * areaDensity (φ j) v) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          have hcv := hcv_area j k (hGjk_meas j k) (fun v hv => hv.1)
            (by rw [hGjk_img j k, himg_eq k]; exact inter_subset_left)
          rw [hFkj_pre j k] at hcv; exact hcv.symm
    _ = ∑ j : Fin m, ∫⁻ v in Fkj j j, ENNReal.ofReal (areaDensity (φ j) v) :=
          Finset.sum_congr rfl fun j _ => hsum_j j
    _ ≤ ∑ j : Fin m, ENNReal.ofReal (Real.pi / 4) * μH[2] (φ j '' Fkj j j) :=
          Finset.sum_le_sum fun j _ => harea_bound j (hFkj_meas j j) (fun v hv => hv.1)
    _ = ENNReal.ofReal (Real.pi / 4) * ∑ j : Fin m, μH[2] (Ej j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          congr 2; ext p; constructor
          · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
          · intro hp
            have hmem : p ∈ φ j '' (W j ∩ upperHalf) := by rw [himg_eq j]; exact hEj_sub_MU j hp
            obtain ⟨v, hv, rfl⟩ := hmem; exact ⟨v, ⟨hv, hp⟩, rfl⟩
    _ = ENNReal.ofReal (Real.pi / 4) * μH[2] (⋃ j : Fin m, Ej j) := by
          rw [measure_iUnion hEj_disj hEj_meas, tsum_fintype]
    _ ≤ ENNReal.ofReal (Real.pi / 4) * μH[2] M := by
          refine mul_le_mul_of_nonneg_left (measure_mono ?_) (by simp)
          exact iUnion_subset fun j => (hEj_sub_MU j).trans inter_subset_left

end FillingArea.SurfaceArea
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
  -- `∂_0 T_1 (x, 0) = 0` from differentiating `s ↦ (T (s, 0)) 1 = 0`.
  have h01 : (fderiv ℝ T u (EuclideanSpace.single 0 1)) 1 = 0 := by
    have hline : HasDerivAt (fun s : ℝ => s • (EuclideanSpace.single 0 1 : Plane)) (EuclideanSpace.single 0 1) x := by
      simpa using (hasDerivAt_id x).smul_const (EuclideanSpace.single 0 1 : Plane)
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt x
      (hT_diff.hasFDerivAt.comp_hasDerivAt x hline)
    have hzero : HasDerivAt (fun s : ℝ => (T (s • (EuclideanSpace.single 0 1 : Plane))) 1) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hbd_zero
    exact hcomp.unique hzero
  -- `∂_1 T_1 (x, 0) ≥ 0` from `((T (u + h e₁)) 1 - 0) / h ≥ 0` for small `h > 0`.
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

variable {N : ℕ}

private noncomputable def e0 : Plane := EuclideanSpace.single 0 1
private noncomputable def e1 : Plane := EuclideanSpace.single 1 1

private lemma plane_line_null_h4 : volume ({u : Plane | u 1 = 0} : Set Plane) = 0 := by
  let ep : Plane ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hmp : MeasurePreserving ep volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : {u : Plane | u 1 = 0} = ep ⁻¹' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
    ext u; simp [ep]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma measurableSet_upperHalf' : MeasurableSet upperHalf :=
  measurableSet_le measurable_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable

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

theorem surface_area_bound : OMA.R_wp_filling_area_conjecture_R1_H1_R1.H4 := by
  intro N M m center radius φ U χ hcomp hpos hUo hch himg hor_m hχ_nn hχ_sum hχ_supp hχ_cont
  have hχ_meas : ∀ j k, AEMeasurable (fun v => χ k (φ j v)) (volume.restrict (ball (center j) (radius j) ∩ upperHalf)) :=
    fun j k => (hχ_cont j k).aemeasurable (isOpen_ball.measurableSet.inter measurableSet_upperHalf')
  have hcv_area : ∀ j k {E : Set Plane}, MeasurableSet E → E ⊆ ball (center j) (radius j) ∩ upperHalf →
      φ j '' E ⊆ φ k '' (ball (center k) (radius k) ∩ upperHalf) →
      ∫⁻ v in E, ENNReal.ofReal (χ k (φ j v) * FillingArea.Surface.areaDensity (φ j) v) =
      ∫⁻ u in (ball (center k) (radius k) ∩ upperHalf) ∩ φ k ⁻¹' (φ j '' E),
        ENNReal.ofReal (χ k (φ k u) * FillingArea.Surface.areaDensity (φ k) u) := by
    intro j k E hEm hEsub hEimg
    obtain ⟨S, T, hSm, hSdisj, hSsub, hSunion, hTinj, hTprop⟩ :=
      disjoint_transition_cover (hch j) (hch k) (hor_m j k) hEm hEsub hEimg
    let E' := (ball (center k) (radius k) ∩ upperHalf) ∩ φ k ⁻¹' (φ j '' E)
    have hcut_L : E =ᵐ[volume] Set.inter E {v : Plane | 0 < v 1} :=
      ae_eq_set.mpr ⟨measure_mono_null (t := ({v : Plane | v 1 = 0} : Set Plane)) (fun v ⟨hv, hn⟩ =>
        le_antisymm (not_lt.mp fun h => hn ⟨hv, h⟩) (hEsub hv).2) plane_line_null_h4,
        measure_mono_null (t := (∅ : Set Plane)) (fun _ ⟨⟨hv, _⟩, hn⟩ => False.elim (hn hv)) measure_empty⟩
    have hcut_R : E' =ᵐ[volume] Set.inter E' {u : Plane | 0 < u 1} :=
      ae_eq_set.mpr ⟨measure_mono_null (t := ({u : Plane | u 1 = 0} : Set Plane)) (fun u ⟨hu, hn⟩ =>
        le_antisymm (not_lt.mp fun h => hn ⟨hu, h⟩) hu.1.2) plane_line_null_h4,
        measure_mono_null (t := (∅ : Set Plane)) (fun _ ⟨⟨hu, _⟩, hn⟩ => False.elim (hn hu)) measure_empty⟩
    have hTS_m : ∀ l, MeasurableSet (T l '' S l) := fun l => by
      have hW2_m : MeasurableSet (ball (center k) (radius k) ∩ upperHalf) :=
        isOpen_ball.measurableSet.inter measurableSet_upperHalf'
      have hMU1_m := hcomp.isClosed.measurableSet.inter (hUo j).measurableSet
      let he1 := (hch j).2.2.2.2.1.toHomeomorph
      have hrng : range ((ball (center j) (radius j) ∩ upperHalf).restrict (φ j)) = M ∩ U j := by
        rw [← himg j]; ext q; exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
      have hφS_m : MeasurableSet (φ j '' S l) := by
        have : he1 '' ((Subtype.val : ↥(ball (center j) (radius j) ∩ upperHalf) → Plane) ⁻¹' S l) =
            he1.symm ⁻¹' ((Subtype.val : ↥(ball (center j) (radius j) ∩ upperHalf) → Plane) ⁻¹' S l) := by
          ext x; exact ⟨fun ⟨y, hy, hye⟩ => by rw [← hye]; simpa [Set.mem_preimage] using hy,
            fun hx => ⟨he1.symm x, hx, he1.apply_symm_apply x⟩⟩
        have hsub_m : MeasurableSet (he1 '' ((Subtype.val : ↥(ball (center j) (radius j) ∩ upperHalf) → Plane) ⁻¹' S l)) := by
          rw [this]; exact ((hSm l).preimage continuous_subtype_val.measurable).preimage he1.symm.continuous.measurable
        have heq_s : Subtype.val '' (he1 '' ((Subtype.val : ↥(ball (center j) (radius j) ∩ upperHalf) → Plane) ⁻¹' S l)) = φ j '' S l := by
          ext q; exact ⟨by rintro ⟨_, ⟨⟨x, hx⟩, hxS, rfl⟩, rfl⟩; exact ⟨x, hxS, (by simp [he1]; rfl : (he1 ⟨x, hx⟩ : EuclideanSpace ℝ (Fin N)) = φ j x).symm⟩,
            by rintro ⟨x, hxS, rfl⟩; exact ⟨⟨φ j x, ⟨⟨x, hEsub (hSsub l hxS).1⟩, rfl⟩⟩, ⟨⟨x, hEsub (hSsub l hxS).1⟩, hxS, Subtype.ext (by simp [he1]; rfl)⟩, rfl⟩⟩
        rw [← heq_s]; exact (MeasurableEmbedding.subtype_coe (hrng ▸ hMU1_m)).measurableSet_image.mpr hsub_m
      have heq_img : T l '' S l = ((ball (center k) (radius k) ∩ upperHalf) ∩ φ k ⁻¹' (φ j '' S l)) ∩ {u : Plane | 0 < u 1} := by
        ext u; constructor
        · rintro ⟨v, hv, rfl⟩; have hp := hTprop l v hv; exact ⟨⟨⟨hp.2.1.1, show 0 ≤ (T l v) 1 from hp.2.1.2.le⟩, ⟨v, hv, hp.2.2.1.symm⟩⟩, hp.2.1.2⟩
        · rintro ⟨⟨huW, v, hv, hve⟩, _⟩; have hp := hTprop l v hv
          exact ⟨v, hv, (hch k).2.2.2.1 ⟨hp.2.1.1, show 0 ≤ (T l v) 1 from hp.2.1.2.le⟩ huW (hp.2.2.1.trans hve)⟩
      rw [heq_img]
      have heq_p : Subtype.val '' (((ball (center k) (radius k) ∩ upperHalf).domRestrict (φ k)) ⁻¹' (φ j '' S l)) =
          (ball (center k) (radius k) ∩ upperHalf) ∩ φ k ⁻¹' (φ j '' S l) := by
        ext u; exact ⟨by rintro ⟨⟨v, hv⟩, h, rfl⟩; exact ⟨hv, h⟩, by rintro ⟨hu, h⟩; exact ⟨⟨u, hu⟩, h, rfl⟩⟩
      rw [← heq_p]
      exact ((MeasurableEmbedding.subtype_coe hW2_m).measurableSet_image.mpr
        (hφS_m.preimage (hch k).2.2.2.2.1.continuous.measurable)).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet
    have hTS_disj : Pairwise (Function.onFun Disjoint fun l => T l '' S l) := fun l1 l2 hne =>
      Set.disjoint_left.mpr fun u ⟨v1, hv1, he1⟩ ⟨v2, hv2, he2⟩ =>
        Set.disjoint_left.mp (hSdisj hne) hv1 ((hch j).2.2.2.1 (hEsub (hSsub l1 hv1).1) (hEsub (hSsub l2 hv2).1)
          (by rw [← (hTprop l1 v1 hv1).2.2.1, he1, ← he2, (hTprop l2 v2 hv2).2.2.1]) ▸ hv2)
    have hTS_union : (⋃ l, T l '' S l) = E' ∩ {u : Plane | 0 < u 1} := by
      ext u; constructor
      · rintro hu; obtain ⟨l, v, hv, rfl⟩ := mem_iUnion.mp hu; have hp := hTprop l v hv
        exact ⟨⟨⟨hp.2.1.1, show 0 ≤ (T l v) 1 from hp.2.1.2.le⟩, v, (hSsub l hv).1, hp.2.2.1.symm⟩, hp.2.1.2⟩
      · rintro ⟨⟨huW, v, hvE, hve⟩, hu1⟩
        have hv1 : 0 < v 1 := lt_of_le_of_ne (hEsub hvE).2 fun h0 =>
          (ne_of_gt hu1) ((FillingArea.AtlasStokes.boundary_iff_of_overlap (hch j) (hch k) (hEsub hvE) huW hve).mp h0.symm)
        obtain ⟨l, hl⟩ := mem_iUnion.mp (by rw [hSunion]; exact ⟨hvE, hv1⟩)
        exact mem_iUnion.mpr ⟨l, v, hl, (hch k).2.2.2.1 ⟨(hTprop l v hl).2.1.1, show 0 ≤ (T l v) 1 from (hTprop l v hl).2.1.2.le⟩ huW
          ((hTprop l v hl).2.2.1.trans hve)⟩
    rw [setLIntegral_congr hcut_L, setLIntegral_congr hcut_R]
    change ∫⁻ v in E ∩ {v : Plane | 0 < v 1}, ENNReal.ofReal (χ k (φ j v) * FillingArea.Surface.areaDensity (φ j) v) =
      ∫⁻ u in E' ∩ {u : Plane | 0 < u 1}, ENNReal.ofReal (χ k (φ k u) * FillingArea.Surface.areaDensity (φ k) u)
    rw [← hSunion, ← hTS_union, lintegral_iUnion hSm hSdisj, lintegral_iUnion hTS_m hTS_disj]
    refine tsum_congr fun l => ?_
    rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hSm l)
      (fun v hv => ((hTprop l v hv).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) (hTinj l)]
    refine setLIntegral_congr_fun (hSm l) fun v hv => ?_
    have hp := hTprop l v hv
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos hp.2.2.2.1, hp.2.2.1,
      show (fderiv ℝ (T l) v).toLinearMap.det * (χ k (φ j v) * FillingArea.Surface.areaDensity (φ k) (T l v)) =
        χ k (φ j v) * ((fderiv ℝ (T l) v).toLinearMap.det * FillingArea.Surface.areaDensity (φ k) (T l v)) by ring,
      ← hp.2.2.2.2.1]
  exact FillingArea.SurfaceArea.sum_lintegral_areaDensity_le_hausdorff hcomp.isClosed
    (fun k => ball (center k) (radius k)) φ U hUo hch himg FillingArea.Surface.areaDensity
    (fun _ _ => Real.sqrt_nonneg _) (fun k => FillingArea.Surface.continuousOn_areaDensity (hch k).1 (hch k).2.1)
    (fun k {E} hEm hEW => FillingArea.AreaFormula.lintegral_areaDensity_le_hausdorff hcomp.isClosed (hch k)
      FillingArea.Surface.areaDensity (FillingArea.Surface.continuousOn_areaDensity (hch k).1 (hch k).2.1)
      (fun _ => rfl) (fun T hi s => FillingArea.ChartArea.linear_area_le_hausdorff T hi s
        FillingArea.Area.volume_le_pi_div_four_mul_hausdorff) hEm hEW)
    χ hχ_meas hχ_nn hχ_sum hχ_supp hcv_area

end

theorem OMA.solution : OMA.R_wp_filling_area_conjecture_R1_H1_R1.H4 := surface_area_bound
