import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R2
import Mathlib

-- Credit: @longvvy

/-!
Proof of Greg Martin's epsilon-slack compactness limit (`Mathoverflow34145.rectangles_pack_unit_square.R2.H2`):
if for every `ε > 0` the sequence of rectangles `1/(n+1) × 1/(n+2)` packs into `[0, 1 + ε]²`,
then it packs into the unit square `[0, 1]²`.

Take `ε_k = 1 / (k + 1)` to obtain packings `c k` inside `[0, 1 + 1/(k+1)]² ⊆ [0, 2]²`.
Every rectangle's corner `start` lies in `[0, 2] × [0, 2]` and its rotation lies in the compact
circle `Real.Angle`. By sequential compactness of the countable product
`ℕ → (Icc 0 2 × Icc 0 2) × Real.Angle`, extract a strictly increasing subsequence `φ` such that
the corners and rotations converge pointwise for every `n`.

* Containment in `unitSquare` follows by passing to the limit as `j → ∞` in the four closed
  inequalities defining `[0, 1 + 1/(φ j + 1)]²`.
* Disjoint interiors follow because each rectangle with positive side lengths is the image of
  `unitSquare` under an explicit homeomorphism `rectHomeo`, so membership in `interior r.toSet`
  is characterized by four strict inequalities continuous in `(start, rotation)`. Any point in
  the intersection of two limit interiors would therefore lie in the intersection of the
  corresponding interiors for sufficiently large `j`, contradicting `(c (φ j)).IsPacking`.
-/

section EpsilonSlackCompactness

open Filter Topology Set Mathoverflow34145

private noncomputable def rigidMotionInv (start : ℝ × ℝ) (θ : Real.Angle) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 - start.1) * θ.cos + (q.2 - start.2) * θ.sin,
   -(q.1 - start.1) * θ.sin + (q.2 - start.2) * θ.cos)

private lemma rigidMotionInv_rigidMotion (start : ℝ × ℝ) (θ : Real.Angle) (p : ℝ × ℝ) :
    rigidMotionInv start θ (rigidMotion start θ p) = p := by
  have hcs : θ.cos ^ 2 + θ.sin ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq θ
  ext <;> simp only [rigidMotionInv, rigidMotion]
  · linear_combination p.1 * hcs
  · linear_combination p.2 * hcs

private lemma rigidMotion_rigidMotionInv (start : ℝ × ℝ) (θ : Real.Angle) (q : ℝ × ℝ) :
    rigidMotion start θ (rigidMotionInv start θ q) = q := by
  have hcs : θ.cos ^ 2 + θ.sin ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq θ
  ext <;> simp only [rigidMotionInv, rigidMotion]
  · linear_combination q.1 * hcs - start.1 * hcs
  · linear_combination q.2 * hcs - start.2 * hcs

private noncomputable def rectHomeo (r : Rectangle) (hw : 0 < r.width) (hh : 0 < r.height) :
    ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun u := rigidMotion r.start r.rotation (scale r.width r.height u)
  invFun q := scale r.width⁻¹ r.height⁻¹ (rigidMotionInv r.start r.rotation q)
  left_inv u := by
    dsimp only
    rw [rigidMotionInv_rigidMotion]
    ext <;> simp only [scale]
    · field_simp [hw.ne']
    · field_simp [hh.ne']
  right_inv q := by
    dsimp only
    have hs : scale r.width r.height
        (scale r.width⁻¹ r.height⁻¹ (rigidMotionInv r.start r.rotation q)) =
        rigidMotionInv r.start r.rotation q := by
      ext <;> simp only [scale]
      · field_simp [hw.ne']
      · field_simp [hh.ne']
    rw [hs, rigidMotion_rigidMotionInv]
  continuous_toFun := by
    simp only [rigidMotion, scale]
    fun_prop
  continuous_invFun := by
    simp only [rigidMotionInv, scale]
    fun_prop

private lemma mem_interior_rect_toSet_iff (r : Rectangle) (hw : 0 < r.width) (hh : 0 < r.height)
    (q : ℝ × ℝ) :
    q ∈ interior r.toSet ↔
      0 < (scale r.width⁻¹ r.height⁻¹ (rigidMotionInv r.start r.rotation q)).1 ∧
      (scale r.width⁻¹ r.height⁻¹ (rigidMotionInv r.start r.rotation q)).1 < 1 ∧
      0 < (scale r.width⁻¹ r.height⁻¹ (rigidMotionInv r.start r.rotation q)).2 ∧
      (scale r.width⁻¹ r.height⁻¹ (rigidMotionInv r.start r.rotation q)).2 < 1 := by
  have hto : r.toSet = rectHomeo r hw hh '' unitSquare := by
    simp [Rectangle.toSet, rectHomeo, Set.image_image]
  have hint_unit : interior unitSquare = {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1} := by
    have hsq : unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      ext p; simp only [unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]; tauto
    rw [hsq, interior_prod_eq, interior_Icc]
    ext p; simp only [mem_prod, mem_Ioo, mem_ofPred_eq]; tauto
  rw [hto, ← (rectHomeo r hw hh).image_interior, hint_unit]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hcoe : rectHomeo r hw hh p = rigidMotion r.start r.rotation (scale r.width r.height p) := rfl
    have hli : scale r.width⁻¹ r.height⁻¹ (rigidMotionInv r.start r.rotation
        (rigidMotion r.start r.rotation (scale r.width r.height p))) = p :=
      (rectHomeo r hw hh).left_inv p
    rw [hcoe, hli]
    exact hp
  · intro hq
    refine ⟨(rectHomeo r hw hh).symm q, hq, (rectHomeo r hw hh).apply_symm_apply q⟩

private lemma start_mem_box {r : Rectangle} {ε : ℝ}
    (hsub : r.toSet ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 + ε ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 + ε}) :
    0 ≤ r.start.1 ∧ r.start.1 ≤ 1 + ε ∧ 0 ≤ r.start.2 ∧ r.start.2 ≤ 1 + ε := by
  have hmem : r.start ∈ r.toSet := by
    refine ⟨(0, 0), ⟨(0, 0), by simp [unitSquare], by simp [scale]⟩, ?_⟩
    simp [rigidMotion]
  exact hsub hmem

end EpsilonSlackCompactness

theorem OMA.solution : OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R2.H2 := by
  open Filter Topology Set Mathoverflow34145 in
  intro hε
  -- Choose packings for `ε_k = 1 / (k + 1)`.
  have hex : ∀ k : ℕ, ∃ c : Configuration,
      (∀ n : ℕ, (c.rect n).toSet ⊆
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 + 1 / ((k : ℝ) + 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 + 1 / ((k : ℝ) + 1)}) ∧
      c.IsPacking := fun k => hε (1 / ((k : ℝ) + 1)) (by positivity)
  choose c hc_sub hc_pack using hex
  -- Embed every packing into the compact metrizable product space `ℕ → K`.
  let K := (Icc (0 : ℝ) 2 × Icc (0 : ℝ) 2) × Real.Angle
  have hIcc : CompactSpace (Icc (0 : ℝ) 2) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hAng : CompactSpace Real.Angle := by
    refine ⟨?_⟩
    have heq : (univ : Set Real.Angle) = ((↑) : ℝ → Real.Angle) '' Icc (-Real.pi) Real.pi := by
      ext θ
      simp only [mem_univ, mem_image, mem_Icc, true_iff]
      exact ⟨θ.toReal, ⟨(Real.Angle.neg_pi_lt_toReal θ).le, Real.Angle.toReal_le_pi θ⟩,
        Real.Angle.coe_toReal θ⟩
    rw [heq]
    exact isCompact_Icc.image Real.Angle.continuous_coe
  have hK : CompactSpace K := by
    have : CompactSpace (Icc (0 : ℝ) 2) := hIcc
    have : CompactSpace Real.Angle := hAng
    dsimp only [K]
    infer_instance
  have : CompactSpace (ℕ → K) := by
    have : CompactSpace K := hK
    infer_instance
  have hbound : ∀ k n : ℕ,
      ((c k).rect n).start.1 ∈ Icc (0 : ℝ) 2 ∧ ((c k).rect n).start.2 ∈ Icc (0 : ℝ) 2 := by
    intro k n
    obtain ⟨h1, h2, h3, h4⟩ := start_mem_box (hc_sub k n)
    have heps : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact ⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩
  let seq : ℕ → (ℕ → K) := fun k n =>
    ((⟨((c k).rect n).start.1, (hbound k n).1⟩,
      ⟨((c k).rect n).start.2, (hbound k n).2⟩),
     ((c k).rect n).rotation)
  -- Extract a convergent subsequence along `φ : ℕ → ℕ`.
  obtain ⟨lim, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := seq) (fun _ => mem_univ _)
  let o : ℕ → ℝ × ℝ := fun n => ((lim n).1.1.1, (lim n).1.2.1)
  let θ : ℕ → Real.Angle := fun n => (lim n).2
  have ht_x : ∀ n : ℕ, Tendsto (fun j => ((c (φ j)).rect n).start.1) atTop (nhds (o n).1) := by
    intro n
    have h1 := (tendsto_pi_nhds.1 hφ_tend n)
    exact continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_fst.comp continuous_fst).continuousAt.tendsto.comp h1)
  have ht_y : ∀ n : ℕ, Tendsto (fun j => ((c (φ j)).rect n).start.2) atTop (nhds (o n).2) := by
    intro n
    have h1 := (tendsto_pi_nhds.1 hφ_tend n)
    exact continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_snd.comp continuous_fst).continuousAt.tendsto.comp h1)
  have ht_θ : ∀ n : ℕ, Tendsto (fun j => ((c (φ j)).rect n).rotation) atTop (nhds (θ n)) := by
    intro n
    have h1 := (tendsto_pi_nhds.1 hφ_tend n)
    exact continuous_snd.continuousAt.tendsto.comp h1
  have ht_cos : ∀ n : ℕ, Tendsto (fun j => ((c (φ j)).rect n).rotation.cos) atTop (nhds (θ n).cos) :=
    fun n => Real.Angle.continuous_cos.continuousAt.tendsto.comp (ht_θ n)
  have ht_sin : ∀ n : ℕ, Tendsto (fun j => ((c (φ j)).rect n).rotation.sin) atTop (nhds (θ n).sin) :=
    fun n => Real.Angle.continuous_sin.continuousAt.tendsto.comp (ht_θ n)
  -- Define the limit configuration.
  let cLim : Configuration :=
    { rect := fun n => ⟨1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 2), o n, θ n⟩
      rect_width := fun _ => rfl
      rect_height := fun _ => rfl }
  have ht_eps : Tendsto (fun j => 1 + 1 / ((φ j : ℝ) + 1)) atTop (nhds (1 : ℝ)) := by
    have h0 : Tendsto (fun j => 1 / ((φ j : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    simpa using h0.const_add (1 : ℝ)
  refine ⟨cLim, ?_, ?_⟩
  · -- Containment in `unitSquare`.
    intro n q hq
    obtain ⟨p, ⟨u, hu, rfl⟩, rfl⟩ := hq
    let px : ℝ := (1 / ((n : ℝ) + 1)) * u.1
    let py : ℝ := (1 / ((n : ℝ) + 2)) * u.2
    have hfx : Tendsto (fun j => (rigidMotion ((c (φ j)).rect n).start
        ((c (φ j)).rect n).rotation (px, py)).1) atTop
        (nhds (rigidMotion (o n) (θ n) (px, py)).1) := by
      simp only [rigidMotion]
      exact ((ht_x n).add ((ht_cos n).const_mul px)).sub ((ht_sin n).const_mul py)
    have hfy : Tendsto (fun j => (rigidMotion ((c (φ j)).rect n).start
        ((c (φ j)).rect n).rotation (px, py)).2) atTop
        (nhds (rigidMotion (o n) (θ n) (px, py)).2) := by
      simp only [rigidMotion]
      exact ((ht_y n).add ((ht_sin n).const_mul px)).add ((ht_cos n).const_mul py)
    have hmem_j : ∀ j : ℕ,
        rigidMotion ((c (φ j)).rect n).start ((c (φ j)).rect n).rotation (px, py) ∈
          ((c (φ j)).rect n).toSet := by
      intro j
      refine ⟨(px, py), ⟨u, hu, ?_⟩, rfl⟩
      simp only [scale, (c (φ j)).rect_width n, (c (φ j)).rect_height n, px, py]
    have hbounds : ∀ j : ℕ,
        0 ≤ (rigidMotion ((c (φ j)).rect n).start ((c (φ j)).rect n).rotation (px, py)).1 ∧
        (rigidMotion ((c (φ j)).rect n).start ((c (φ j)).rect n).rotation (px, py)).1 ≤
          1 + 1 / ((φ j : ℝ) + 1) ∧
        0 ≤ (rigidMotion ((c (φ j)).rect n).start ((c (φ j)).rect n).rotation (px, py)).2 ∧
        (rigidMotion ((c (φ j)).rect n).start ((c (φ j)).rect n).rotation (px, py)).2 ≤
          1 + 1 / ((φ j : ℝ) + 1) := fun j => hc_sub (φ j) n (hmem_j j)
    refine ⟨ge_of_tendsto hfx (Eventually.of_forall fun j => (hbounds j).1),
            le_of_tendsto_of_tendsto hfx ht_eps (Eventually.of_forall fun j => (hbounds j).2.1),
            ge_of_tendsto hfy (Eventually.of_forall fun j => (hbounds j).2.2.1),
            le_of_tendsto_of_tendsto hfy ht_eps (Eventually.of_forall fun j => (hbounds j).2.2.2)⟩
  · -- Disjoint interiors.
    intro m n hmn
    ext q
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hqm hqn
    have hwm : 0 < (cLim.rect m).width := by dsimp [cLim]; positivity
    have hhm : 0 < (cLim.rect m).height := by dsimp [cLim]; positivity
    have hwn : 0 < (cLim.rect n).width := by dsimp [cLim]; positivity
    have hhn : 0 < (cLim.rect n).height := by dsimp [cLim]; positivity
    have hinv_t : ∀ i : ℕ,
        Tendsto (fun j => scale ((c (φ j)).rect i).width⁻¹ ((c (φ j)).rect i).height⁻¹
            (rigidMotionInv ((c (φ j)).rect i).start ((c (φ j)).rect i).rotation q))
          atTop
          (nhds (scale (cLim.rect i).width⁻¹ (cLim.rect i).height⁻¹
            (rigidMotionInv (cLim.rect i).start (cLim.rect i).rotation q))) := by
      intro i
      have h1 : Tendsto (fun j =>
          (q.1 - ((c (φ j)).rect i).start.1) * ((c (φ j)).rect i).rotation.cos +
          (q.2 - ((c (φ j)).rect i).start.2) * ((c (φ j)).rect i).rotation.sin)
          atTop
          (nhds ((q.1 - (o i).1) * (θ i).cos + (q.2 - (o i).2) * (θ i).sin)) :=
        ((tendsto_const_nhds.sub (ht_x i)).mul (ht_cos i)).add
          ((tendsto_const_nhds.sub (ht_y i)).mul (ht_sin i))
      have h2 : Tendsto (fun j =>
          -(q.1 - ((c (φ j)).rect i).start.1) * ((c (φ j)).rect i).rotation.sin +
          (q.2 - ((c (φ j)).rect i).start.2) * ((c (φ j)).rect i).rotation.cos)
          atTop
          (nhds (-(q.1 - (o i).1) * (θ i).sin + (q.2 - (o i).2) * (θ i).cos)) :=
        ((tendsto_const_nhds.sub (ht_x i)).neg.mul (ht_sin i)).add
          ((tendsto_const_nhds.sub (ht_y i)).mul (ht_cos i))
      have hw_eq : ∀ j, ((c (φ j)).rect i).width = 1 / ((i : ℝ) + 1) := fun j => (c (φ j)).rect_width i
      have hh_eq : ∀ j, ((c (φ j)).rect i).height = 1 / ((i : ℝ) + 2) := fun j => (c (φ j)).rect_height i
      simp only [scale, rigidMotionInv, cLim]
      simp_rw [hw_eq, hh_eq]
      exact (h1.const_mul (1 / ((i : ℝ) + 1))⁻¹).prodMk_nhds (h2.const_mul (1 / ((i : ℝ) + 2))⁻¹)
    have hev : ∀ i : ℕ, 0 < (cLim.rect i).width → 0 < (cLim.rect i).height →
        q ∈ interior (cLim.rect i).toSet →
        ∀ᶠ j in atTop, q ∈ interior ((c (φ j)).rect i).toSet := by
      intro i hwi hhi hqi
      rw [mem_interior_rect_toSet_iff (cLim.rect i) hwi hhi q] at hqi
      obtain ⟨hp1, hp2, hp3, hp4⟩ := hqi
      have ht1 := (continuous_fst.continuousAt.tendsto.comp (hinv_t i))
      have ht2 := (continuous_snd.continuousAt.tendsto.comp (hinv_t i))
      filter_upwards [ht1.eventually (lt_mem_nhds hp1), ht1.eventually (gt_mem_nhds hp2),
                      ht2.eventually (lt_mem_nhds hp3), ht2.eventually (gt_mem_nhds hp4)]
        with j h1 h2 h3 h4
      have hwij : 0 < ((c (φ j)).rect i).width := by rw [(c (φ j)).rect_width i]; positivity
      have hhij : 0 < ((c (φ j)).rect i).height := by rw [(c (φ j)).rect_height i]; positivity
      rw [mem_interior_rect_toSet_iff ((c (φ j)).rect i) hwij hhij q]
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨j, hjm, hjn⟩ := ((hev m hwm hhm hqm).and (hev n hwn hhn hqn)).exists
    have hemp := hc_pack (φ j) hmn
    have hmem : q ∈ interior ((c (φ j)).rect m).toSet ∩ interior ((c (φ j)).rect n).toSet :=
      ⟨hjm, hjn⟩
    rw [hemp] at hmem
    exact hmem
