import OMAReductions.R_wp_reinhardt_s_conjecture_R2
import Mathlib

-- Credit: @longvvy

/-!
# Triangular Lattice Packing Density for Solid Ellipses

Proves `OMA.R_wp_reinhardt_s_conjecture_R2.H1`: every solid ellipse
`K = {c + A x | x ∈ closedBall 0 1}` (`A : E ≃L[ℝ] E`) has lattice packing density at least
`π / (2√3)`.

1. Volume: `volume K = volume (interior K) = ENNReal.ofReal (|det A| * π)`.
2. Explicit hexagonal lattice: `b₁ = A (2, 0)`, `b₂ = A (1, √3)` has covolume `|det A| * 2√3 ≠ 0`
   and packs `K` because every nonzero integer vector `(m, n)` satisfies
   `‖m (2, 0) + n (1, √3)‖² = 4 (m² + m n + n²) ≥ 4`.
3. Upper bound (`BddAbove` for `le_csSup`): for any packing lattice `ℤ b₁ + ℤ b₂` with nonzero
   covolume, pulling back `interior K` by the linear map `(e₀, e₁) ↦ (b₁, b₂)` gives a `ℤ²`-packing
   open set `U` whose shifted pieces `(U - k) ∩ [0, 1)²` are pairwise disjoint inside `[0, 1)²`,
   so `volume U ≤ 1` and `(volume K).toReal / covol b₁ b₂ ≤ 1`.
-/

namespace OMA.ReinhardtEllipse

open MeasureTheory OMA.S_wp_reinhardt_s_conjecture

private noncomputable def e0 : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private noncomputable def e1 : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma e0_apply : e0 0 = 1 ∧ e0 1 = 0 := by
  simp [e0]

private lemma e1_apply : e1 0 = 0 ∧ e1 1 = 1 := by
  simp [e1]

/-- Linear map on `E = EuclideanSpace ℝ (Fin 2)` sending the standard basis to `(b₁, b₂)`. -/
private noncomputable def linOfVecs (b₁ b₂ : E) : E →ₗ[ℝ] E :=
  { toFun := fun x => x 0 • b₁ + x 1 • b₂
    map_add' := fun x y => by simp [add_smul]; abel
    map_smul' := fun r x => by simp [smul_add, mul_smul] }

private lemma linOfVecs_e0 (b₁ b₂ : E) : linOfVecs b₁ b₂ e0 = b₁ := by
  simp [linOfVecs, e0_apply.1, e0_apply.2]

private lemma linOfVecs_e1 (b₁ b₂ : E) : linOfVecs b₁ b₂ e1 = b₂ := by
  simp [linOfVecs, e1_apply.1, e1_apply.2]

private lemma det_linOfVecs (b₁ b₂ : E) :
    LinearMap.det (linOfVecs b₁ b₂) = b₁ 0 * b₂ 1 - b₁ 1 * b₂ 0 := by
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix B.toBasis, Matrix.det_fin_two]
  have hB0 : B.toBasis 0 = e0 := by
    ext i; fin_cases i <;> simp [B, e0, EuclideanSpace.basisFun_apply]
  have hB1 : B.toBasis 1 = e1 := by
    ext i; fin_cases i <;> simp [B, e1, EuclideanSpace.basisFun_apply]
  simp only [LinearMap.toMatrix_apply, hB0, hB1, linOfVecs_e0, linOfVecs_e1]
  have hr : ∀ (x : E) (i : Fin 2), B.toBasis.repr x i = x i := fun x i => by
    change B.repr x i = x i
    simp [B]
  rw [hr, hr, hr, hr]
  ring

private lemma abs_det_linOfVecs (b₁ b₂ : E) :
    |LinearMap.det (linOfVecs b₁ b₂)| = covol b₁ b₂ := by
  rw [det_linOfVecs, covol]

private lemma comp_linOfVecs (A : E →ₗ[ℝ] E) (u₁ u₂ : E) :
    A.comp (linOfVecs u₁ u₂) = linOfVecs (A u₁) (A u₂) := by
  ext x i
  simp [linOfVecs, map_add, map_smul]

private lemma covol_map (A : E →ₗ[ℝ] E) (u₁ u₂ : E) :
    covol (A u₁) (A u₂) = |LinearMap.det A| * covol u₁ u₂ := by
  rw [← abs_det_linOfVecs, ← comp_linOfVecs, LinearMap.det_comp, abs_mul, abs_det_linOfVecs]

private lemma det_equiv_ne_zero (A : E ≃L[ℝ] E) : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := by
  intro h0
  have hcomp : (A : E →ₗ[ℝ] E).comp (A.symm : E →ₗ[ℝ] E) = LinearMap.id := by
    ext x; simp
  have h1 := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_id, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma volume_ball_unit : volume (Metric.ball (0 : E) 1) = ENNReal.ofReal Real.pi := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  rw [Real.sq_sqrt Real.pi_pos.le]
  have hg : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    norm_num [Real.Gamma_two]
  rw [hg, div_one]

private lemma volume_closedBall_unit :
    volume (Metric.closedBall (0 : E) 1) = ENNReal.ofReal Real.pi := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_unit]

private lemma volume_translate (c : E) (s : Set E) :
    volume ((fun x => c + x) '' s) = volume s := by
  have h : (fun x => c + x) '' s = (fun x => -c + x) ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨-c + y, hy, by abel⟩
  rw [h, measure_preimage_add]

private lemma volume_translate_right (v : E) (s : Set E) :
    volume ((fun x => x + v) '' s) = volume s := by
  have h : (fun x => x + v) = (fun x => v + x) := funext (fun x => add_comm x v)
  rw [h, volume_translate]

private lemma volume_ellipse (c : E) (A : E ≃L[ℝ] E) :
    volume ((fun x => c + A x) '' Metric.closedBall (0 : E) 1) =
      ENNReal.ofReal (|LinearMap.det (A : E →ₗ[ℝ] E)| * Real.pi) := by
  have htr : (fun x => c + A x) '' Metric.closedBall (0 : E) 1 =
      (fun x => c + x) '' ((A : E →ₗ[ℝ] E) '' Metric.closedBall (0 : E) 1) := by
    ext y
    exact ⟨fun ⟨x, hx, h⟩ => ⟨A x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, h⟩⟩
  rw [htr, volume_translate, Measure.addHaar_image_linearMap, volume_closedBall_unit,
    ← ENNReal.ofReal_mul (abs_nonneg _)]

private lemma interior_ellipse (c : E) (A : E ≃L[ℝ] E) :
    interior ((fun x => c + A x) '' Metric.closedBall (0 : E) 1) =
      (fun x => c + A x) '' Metric.ball (0 : E) 1 := by
  let h : E ≃ₜ E := A.toHomeomorph.trans (Homeomorph.addLeft c)
  change interior (h '' Metric.closedBall (0 : E) 1) = h '' Metric.ball (0 : E) 1
  rw [← h.image_interior, interior_closedBall (0 : E) one_ne_zero]

private lemma volume_interior_ellipse (c : E) (A : E ≃L[ℝ] E) :
    volume (interior ((fun x => c + A x) '' Metric.closedBall (0 : E) 1)) =
      volume ((fun x => c + A x) '' Metric.closedBall (0 : E) 1) := by
  rw [interior_ellipse]
  have htr : (fun x => c + A x) '' Metric.ball (0 : E) 1 =
      (fun x => c + x) '' ((A : E →ₗ[ℝ] E) '' Metric.ball (0 : E) 1) := by
    ext y
    exact ⟨fun ⟨x, hx, h⟩ => ⟨A x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, h⟩⟩
  rw [htr, volume_translate, Measure.addHaar_image_linearMap, volume_ball_unit,
    ← ENNReal.ofReal_mul (abs_nonneg _), volume_ellipse]

private def unitSquare : Set E := {x : E | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1 ∧ x 1 < 1}

private lemma volume_unitSquare : volume unitSquare = 1 := by
  have hpre : unitSquare = (WithLp.ofLp : E → (Fin 2 → ℝ)) ⁻¹'
      (Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)) := by
    ext x
    simp only [unitSquare, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico]
    constructor
    · intro h i; fin_cases i <;> [exact ⟨h.1, h.2.1⟩; exact ⟨h.2.2.1, h.2.2.2⟩]
    · intro h; exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩
  have hmeas : MeasurableSet (Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have heq : volume unitSquare =
      volume (Set.univ.pi (fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)) := by
    have hmp := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet
    simpa [hpre] using hmp
  rw [heq, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

private lemma density_le_one (c : E) (A : E ≃L[ℝ] E) (b₁ b₂ : E)
    (hcov : covol b₁ b₂ ≠ 0)
    (hpack : Packs ((fun x => c + A x) '' Metric.closedBall (0 : E) 1) b₁ b₂) :
    (volume ((fun x => c + A x) '' Metric.closedBall (0 : E) 1)).toReal / covol b₁ b₂ ≤ 1 := by
  set K := (fun x => c + A x) '' Metric.closedBall (0 : E) 1
  have hcov_pos : 0 < covol b₁ b₂ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcov)
  rw [div_le_one hcov_pos]
  let T : E →ₗ[ℝ] E := linOfVecs b₁ b₂
  have hdet_ne : LinearMap.det T ≠ 0 := by
    intro h0; exact hcov (by rw [← abs_det_linOfVecs, h0, abs_zero])
  let Te : E ≃L[ℝ] E := (T.equivOfDetNeZero hdet_ne).toContinuousLinearEquiv
  have hTe_apply : ∀ x, Te x = T x := fun _ => rfl
  set U : Set E := Te.symm '' interior K
  have hU_open : IsOpen U := Te.symm.isOpenMap _ isOpen_interior
  let shift : ℤ × ℤ → E := fun k => (k.1 : ℝ) • e0 + (k.2 : ℝ) • e1
  let piece : ℤ × ℤ → Set E := fun k => ((fun x => x + (-shift k)) '' U) ∩ unitSquare
  have hshift_apply : ∀ k : ℤ × ℤ, shift k 0 = (k.1 : ℝ) ∧ shift k 1 = (k.2 : ℝ) := by
    intro k
    simp [shift, e0_apply.1, e0_apply.2, e1_apply.1, e1_apply.2]
  have hTe_shift : ∀ k : ℤ × ℤ, Te (shift k) = (k.1 : ℝ) • b₁ + (k.2 : ℝ) • b₂ := by
    intro k
    rw [hTe_apply]
    simp only [shift, map_add, map_smul, T, linOfVecs_e0, linOfVecs_e1]
  have hpiece_meas : ∀ k, MeasurableSet (piece k) := by
    intro k
    have hopen : IsOpen ((fun x => x + (-shift k)) '' U) :=
      (Homeomorph.addRight (-shift k)).isOpenMap _ hU_open
    have hQ : MeasurableSet unitSquare := by
      have h1 : MeasurableSet {x : E | (0 : ℝ) ≤ x 0} :=
        measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 0).measurable
      have h2 : MeasurableSet {x : E | x 0 < (1 : ℝ)} :=
        measurableSet_lt (PiLp.continuous_apply 2 _ 0).measurable measurable_const
      have h3 : MeasurableSet {x : E | (0 : ℝ) ≤ x 1} :=
        measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 1).measurable
      have h4 : MeasurableSet {x : E | x 1 < (1 : ℝ)} :=
        measurableSet_lt (PiLp.continuous_apply 2 _ 1).measurable measurable_const
      exact h1.inter (h2.inter (h3.inter h4))
    exact hopen.measurableSet.inter hQ
  have hdisj : Pairwise (Function.onFun Disjoint piece) := by
    intro k₁ k₂ hne
    change Disjoint (piece k₁) (piece k₂)
    rw [Set.disjoint_left]
    rintro y ⟨⟨u₁, hu₁, rfl⟩, _⟩ ⟨⟨u₂, hu₂, heq⟩, _⟩
    obtain ⟨w₁, hw₁, rfl⟩ := hu₁
    obtain ⟨w₂, hw₂, rfl⟩ := hu₂
    have hdiff : Te.symm w₁ - Te.symm w₂ = shift k₁ - shift k₂ := by
      have h1 : Te.symm w₂ + -shift k₂ = Te.symm w₁ + -shift k₁ := heq
      calc Te.symm w₁ - Te.symm w₂
          = (Te.symm w₁ + -shift k₁) - (Te.symm w₂ + -shift k₂) + (shift k₁ - shift k₂) := by abel
        _ = shift k₁ - shift k₂ := by rw [h1, sub_self, zero_add]
    have hv_eq : w₁ - w₂ = Te (shift k₁ - shift k₂) := by
      calc w₁ - w₂ = Te (Te.symm w₁ - Te.symm w₂) := by simp [map_sub]
        _ = Te (shift k₁ - shift k₂) := by rw [hdiff]
    set v := Te (shift k₁ - shift k₂)
    have hv_lat : v ∈ lattice b₁ b₂ := by
      refine ⟨k₁.1 - k₂.1, k₁.2 - k₂.2, ?_⟩
      simp only [v, map_sub, hTe_shift, Int.cast_sub, sub_smul]
      abel
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hs : shift k₁ - shift k₂ = 0 := Te.injective (by simpa [v] using hv0)
      have h0 := congrArg (fun x : E => x 0) hs
      have h1 := congrArg (fun x : E => x 1) hs
      simp only [PiLp.sub_apply, PiLp.zero_apply, (hshift_apply k₁).1, (hshift_apply k₂).1,
        (hshift_apply k₁).2, (hshift_apply k₂).2, sub_eq_zero, Int.cast_inj] at h0 h1
      exact hne (Prod.ext h0 h1)
    have hw1_in : w₁ ∈ interior ((fun x => x + v) '' K) := by
      change w₁ ∈ interior (Homeomorph.addRight v '' K)
      rw [← (Homeomorph.addRight v).image_interior]
      refine ⟨w₂, hw₂, ?_⟩
      change w₂ + v = w₁
      calc w₂ + v = w₂ + (w₁ - w₂) := by rw [← hv_eq]
        _ = w₁ := by abel
    exact Set.disjoint_left.mp (hpack v hv_lat hv_ne) hw₁ hw1_in
  have hunion : U = ⋃ k : ℤ × ℤ, (fun x => x + shift k) '' piece k := by
    ext u
    constructor
    · intro hu
      let k : ℤ × ℤ := (⌊u 0⌋, ⌊u 1⌋)
      refine Set.mem_iUnion.mpr ⟨k, u + (-shift k), ⟨⟨u, hu, rfl⟩, ?_⟩, by abel⟩
      simp only [unitSquare, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.neg_apply,
        (hshift_apply k).1, (hshift_apply k).2, k]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [Int.floor_le (u 0)]
      · linarith [Int.lt_floor_add_one (u 0)]
      · linarith [Int.floor_le (u 1)]
      · linarith [Int.lt_floor_add_one (u 1)]
    · intro hu
      obtain ⟨k, x, ⟨⟨u', hu', rfl⟩, _⟩, rfl⟩ := Set.mem_iUnion.mp hu
      simpa using hu'
  have hvolU : volume U ≤ 1 := by
    calc volume U
        = volume (⋃ k : ℤ × ℤ, (fun x => x + shift k) '' piece k) := by rw [hunion]
      _ ≤ ∑' k : ℤ × ℤ, volume ((fun x => x + shift k) '' piece k) := measure_iUnion_le _
      _ = ∑' k : ℤ × ℤ, volume (piece k) := by simp_rw [volume_translate_right]
      _ = volume (⋃ k : ℤ × ℤ, piece k) := (measure_iUnion hdisj hpiece_meas).symm
      _ ≤ volume unitSquare := measure_mono (Set.iUnion_subset fun k => Set.inter_subset_right)
      _ = 1 := volume_unitSquare
  have hTU : T '' U = interior K := by
    ext w
    constructor
    · rintro ⟨_, ⟨w', hw', rfl⟩, rfl⟩
      have : T (Te.symm w') = w' := Te.apply_symm_apply w'
      rwa [this]
    · intro hw
      exact ⟨Te.symm w, ⟨w, hw, rfl⟩, Te.apply_symm_apply w⟩
  have hvolK_le : volume K ≤ ENNReal.ofReal (covol b₁ b₂) := by
    calc volume K
        = volume (interior K) := (volume_interior_ellipse c A).symm
      _ = volume (T '' U) := by rw [hTU]
      _ = ENNReal.ofReal |LinearMap.det T| * volume U := Measure.addHaar_image_linearMap volume T U
      _ = ENNReal.ofReal (covol b₁ b₂) * volume U := by rw [abs_det_linOfVecs]
      _ ≤ ENNReal.ofReal (covol b₁ b₂) * 1 := mul_le_mul_of_nonneg_left hvolU zero_le
      _ = ENNReal.ofReal (covol b₁ b₂) := mul_one _
  calc (volume K).toReal
      ≤ (ENNReal.ofReal (covol b₁ b₂)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolK_le
    _ = covol b₁ b₂ := ENNReal.toReal_ofReal hcov_pos.le

private lemma int_hex_quad (m n : ℤ) (h : (m, n) ≠ (0, 0)) :
    (4 : ℝ) ≤ (2 * (m : ℝ) + (n : ℝ)) ^ 2 + 3 * (n : ℝ) ^ 2 := by
  have hint : (1 : ℤ) ≤ m ^ 2 + m * n + n ^ 2 := by
    by_cases hn : n = 0
    · subst hn
      have hm : m ≠ 0 := fun h0 => h (Prod.ext h0 rfl)
      have h1 : (1 : ℤ) ≤ m ^ 2 := by nlinarith [Int.one_le_abs hm, sq_abs m]
      linarith
    · have hn1 : (1 : ℤ) ≤ n ^ 2 := by nlinarith [Int.one_le_abs hn, sq_abs n]
      nlinarith [sq_nonneg (2 * m + n)]
  have hreal : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 := by exact_mod_cast hint
  nlinarith

private lemma norm_sq_fin2 (w : E) : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma packs_hex (c : E) (A : E ≃L[ℝ] E) :
    let u₁ : E := (2 : ℝ) • e0
    let u₂ : E := e0 + Real.sqrt 3 • e1
    Packs ((fun x => c + A x) '' Metric.closedBall (0 : E) 1) (A u₁) (A u₂) := by
  intro u₁ u₂ v hv hv_ne
  obtain ⟨m, n, rfl⟩ := hv
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [interior_ellipse] at hy₁
  change y ∈ interior (Homeomorph.addRight ((m : ℝ) • A u₁ + (n : ℝ) • A u₂) '' _) at hy₂
  rw [← (Homeomorph.addRight ((m : ℝ) • A u₁ + (n : ℝ) • A u₂)).image_interior,
    interior_ellipse] at hy₂
  obtain ⟨x₁, hx₁, rfl⟩ := hy₁
  obtain ⟨_, ⟨x₂, hx₂, rfl⟩, heq⟩ := hy₂
  have hmn : (m, n) ≠ (0, 0) := by
    intro h0
    rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
    simp at hv_ne
  set w : E := (m : ℝ) • u₁ + (n : ℝ) • u₂
  have hAw : A x₁ = A x₂ + A w := by
    have hlin : (m : ℝ) • A u₁ + (n : ℝ) • A u₂ = A w := by
      simp [w, map_add, map_smul]
    have h1 : c + (A x₂ + A w) = c + A x₁ := by simpa [hlin, add_assoc] using heq
    exact (add_left_cancel h1).symm
  have hxdiff : x₁ - x₂ = w := A.injective (by rw [map_sub]; exact sub_eq_of_eq_add' hAw)
  have hw0 : w 0 = 2 * (m : ℝ) + (n : ℝ) := by
    simp [w, u₁, u₂, e0_apply.1, e1_apply.1]; ring
  have hw1 : w 1 = (n : ℝ) * Real.sqrt 3 := by
    simp [w, u₁, u₂, e0_apply.2, e1_apply.2]
  have hwnorm_sq : (4 : ℝ) ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_fin2, hw0, hw1, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hq := int_hex_quad m n hmn
    linarith
  have hx1_lt : ‖x₁‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₁
  have hx2_lt : ‖x₂‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₂
  have hwnorm_lt : ‖w‖ < 2 := by
    calc ‖w‖ = ‖x₁ - x₂‖ := by rw [hxdiff]
      _ ≤ ‖x₁‖ + ‖x₂‖ := norm_sub_le x₁ x₂
      _ < 1 + 1 := add_lt_add hx1_lt hx2_lt
      _ = 2 := by norm_num
  have hwnorm_nn : 0 ≤ ‖w‖ := norm_nonneg w
  nlinarith

theorem solve_H1 : OMA.R_wp_reinhardt_s_conjecture_R2.H1 := by
  intro c A
  set K := (fun x => c + A x) '' Metric.closedBall (0 : E) 1
  let u₁ : E := (2 : ℝ) • e0
  let u₂ : E := e0 + Real.sqrt 3 • e1
  let b₁ : E := A u₁
  let b₂ : E := A u₂
  have hdet_pos : 0 < |LinearMap.det (A : E →ₗ[ℝ] E)| := abs_pos.mpr (det_equiv_ne_zero A)
  have hcov_u : covol u₁ u₂ = 2 * Real.sqrt 3 := by
    unfold covol
    have hu10 : u₁ 0 = 2 := by simp [u₁, e0_apply.1]
    have hu11 : u₁ 1 = 0 := by simp [u₁, e0_apply.2]
    have hu20 : u₂ 0 = 1 := by simp [u₂, e0_apply.1, e1_apply.1]
    have hu21 : u₂ 1 = Real.sqrt 3 := by simp [u₂, e0_apply.2, e1_apply.2]
    rw [hu10, hu11, hu20, hu21]
    simp
  have hcov_b : covol b₁ b₂ = |LinearMap.det (A : E →ₗ[ℝ] E)| * (2 * Real.sqrt 3) := by
    simpa [b₁, b₂, hcov_u] using covol_map (A : E →ₗ[ℝ] E) u₁ u₂
  have hcov_ne : covol b₁ b₂ ≠ 0 := by
    rw [hcov_b]
    exact mul_ne_zero hdet_pos.ne' (by positivity)
  have hvolK : (volume K).toReal = |LinearMap.det (A : E →ₗ[ℝ] E)| * Real.pi := by
    rw [volume_ellipse, ENNReal.toReal_ofReal (by positivity)]
  have hratio : (volume K).toReal / covol b₁ b₂ = Real.pi / (2 * Real.sqrt 3) := by
    rw [hvolK, hcov_b]
    exact mul_div_mul_left _ _ hdet_pos.ne'
  have hbdd : BddAbove {δ | ∃ v₁ v₂ : E, covol v₁ v₂ ≠ 0 ∧ Packs K v₁ v₂ ∧
      δ = (volume K).toReal / covol v₁ v₂} := by
    refine ⟨1, ?_⟩
    rintro δ ⟨v₁, v₂, hcv, hpk, rfl⟩
    exact density_le_one c A v₁ v₂ hcv hpk
  have hmem : Real.pi / (2 * Real.sqrt 3) ∈
      {δ | ∃ v₁ v₂ : E, covol v₁ v₂ ≠ 0 ∧ Packs K v₁ v₂ ∧
        δ = (volume K).toReal / covol v₁ v₂} :=
    ⟨b₁, b₂, hcov_ne, packs_hex c A, hratio.symm⟩
  exact le_csSup hbdd hmem

end OMA.ReinhardtEllipse

theorem OMA.solution : OMA.R_wp_reinhardt_s_conjecture_R2.H1 :=
  OMA.ReinhardtEllipse.solve_H1
