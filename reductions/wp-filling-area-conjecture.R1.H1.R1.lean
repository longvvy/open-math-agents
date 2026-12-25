import OMAReductions.R_wp_filling_area_conjecture_R1

-- Reduction wp-filling-area-conjecture.R1.H1.R1 of Filling area conjecture
-- Credit: @longvvy

/-!
Genus-`0` / topological disk case of Gromov's filling area conjecture (M. Gromov, 1983, Section
5.5B; P. M. Pu, 1952): clean four-step decomposition into self-contained geometric and analytic
theorems:
* `H1`: Boundary circle parameterization — finite 1D Hausdorff measure of `∂M` and unit-speed
  simple periodic arc-length parameterization of `∂M` (preserving intrinsic distances).
* `H2`: Pointwise a.e. polygon area bound — on any smooth chart `φ` of a topological disk `M`,
  the Jacobian sum of distance functions to `2n` equally spaced boundary vertices is bounded a.e.
  by `2π` times the chart area density `√(det G(φ, u))`.
* `H3`: Global Stokes lower bound — existence of a finite oriented small-ball atlas and smooth
  partition of unity on `M` whose weighted boundary-vertex Jacobian sum is at least
  `2π² - 2π²/n`.
* `H4`: Surface area formula — the partition-weighted chart area integral over any finite oriented
  ball atlas is bounded above by `(π / 4) · μH[2] M`.
-/

open MeasureTheory Set Filter Topology Metric OMA.S_wp_filling_area_conjecture
open scoped Real ENNReal ContDiff

namespace OMA.R_wp_filling_area_conjecture_R1_H1_R1

private lemma eVariationOn_smul {N : ℕ} {c : ℝ} (hc : 0 < c)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (s : Set ℝ) :
    eVariationOn (fun t => c • γ t) s = ENNReal.ofReal c * eVariationOn γ s := by
  have hed : ∀ x y : EuclideanSpace ℝ (Fin N),
      edist (c • x) (c • y) = ENNReal.ofReal c * edist x y := fun x y => by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hc.le, ENNReal.ofReal_mul hc.le]
  unfold eVariationOn
  rw [ENNReal.mul_iSup]
  congr 1 with p
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hed _ _

private lemma intrinsicDist_smul {N : ℕ} {c : ℝ} (hc : 0 < c)
    (S : Set (EuclideanSpace ℝ (Fin N))) (x y : EuclideanSpace ℝ (Fin N)) :
    intrinsicDist ((fun z => c • z) '' S) (c • x) (c • y) =
      ENNReal.ofReal c * intrinsicDist S x y := by
  have hle : ∀ (c' : ℝ) (hc' : 0 < c') (T : Set (EuclideanSpace ℝ (Fin N))) (a b : EuclideanSpace ℝ (Fin N)),
      intrinsicDist ((fun z => c' • z) '' T) (c' • a) (c' • b) ≤
        ENNReal.ofReal c' * intrinsicDist T a b := fun c' hc' T a b => by
    unfold intrinsicDist
    have ha0 : ENNReal.ofReal c' ≠ 0 := (ENNReal.ofReal_pos.mpr hc').ne'
    have htop : ENNReal.ofReal c' ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.mul_iInf_of_ne ha0 htop]; refine le_iInf fun γ => ?_
    rw [ENNReal.mul_iInf_of_ne ha0 htop]; refine le_iInf fun hcont => ?_
    rw [ENNReal.mul_iInf_of_ne ha0 htop]; refine le_iInf fun hmaps => ?_
    rw [ENNReal.mul_iInf_of_ne ha0 htop]; refine le_iInf fun h0 => ?_
    rw [ENNReal.mul_iInf_of_ne ha0 htop]; refine le_iInf fun h1 => ?_
    let γ' : ℝ → EuclideanSpace ℝ (Fin N) := fun t => c' • γ t
    refine iInf_le_of_le γ' (iInf_le_of_le ((continuous_const_smul c').comp_continuousOn hcont)
      (iInf_le_of_le (fun t ht => ⟨γ t, hmaps ht, rfl⟩)
        (iInf_le_of_le (by simp [γ', h0]) (iInf_le_of_le (by simp [γ', h1])
          (eVariationOn_smul hc' γ (Icc 0 1)).le))))
  refine le_antisymm (hle c hc S x y) ?_
  have hinv := hle c⁻¹ (inv_pos.mpr hc) ((fun z => c • z) '' S) (c • x) (c • y)
  have hS : (fun z => c⁻¹ • z) '' ((fun z => c • z) '' S) = S := by
    ext z; simp [smul_smul, inv_mul_cancel₀ hc.ne']
  rw [hS, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hinv
  calc ENNReal.ofReal c * intrinsicDist S x y
      ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * intrinsicDist ((fun z => c • z) '' S) (c • x) (c • y)) :=
        mul_le_mul_of_nonneg_left hinv (by simp)
    _ = ENNReal.ofReal (c * c⁻¹) * intrinsicDist ((fun z => c • z) '' S) (c • x) (c • y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le]
    _ = intrinsicDist ((fun z => c • z) '' S) (c • x) (c • y) := by
        rw [mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

private lemma isChart_smul {N : ℕ} {c : ℝ} (hc : 0 < c)
    {M : Set (EuclideanSpace ℝ (Fin N))} {W : Set Plane}
    {φ : Plane → EuclideanSpace ℝ (Fin N)} (h : IsChart M W φ) :
    IsChart ((fun z => c • z) '' M) W (fun u => c • φ u) := by
  have hfd : ∀ u ∈ W ∩ upperHalf, fderiv ℝ (fun w => c • φ w) u = c • fderiv ℝ φ u := fun u hu =>
    (((h.2.1.contDiffAt (h.1.mem_nhds hu.1)).differentiableAt (by simp)).hasFDerivAt.const_smul c).fderiv
  refine ⟨h.1, h.2.1.const_smul c, ?_, ?_, ?_, ?_⟩
  · intro u hu v w heq
    rw [hfd u hu, smul_apply, smul_apply] at heq
    exact h.2.2.1 u hu (smul_right_injective _ hc.ne' heq)
  · intro u hu v hv heq
    exact h.2.2.2.1 hu hv (smul_right_injective _ hc.ne' heq)
  · have hcomp : ((W ∩ upperHalf).restrict (fun u => c • φ u)) =
        (Homeomorph.smulOfNeZero c hc.ne') ∘ ((W ∩ upperHalf).restrict φ) := rfl
    rw [hcomp]
    exact (Homeomorph.smulOfNeZero c hc.ne').isEmbedding.comp h.2.2.2.2.1
  · obtain ⟨U, hUo, hUe⟩ := h.2.2.2.2.2
    refine ⟨(Homeomorph.smulOfNeZero c hc.ne') '' U, (Homeomorph.smulOfNeZero c hc.ne').isOpenMap U hUo, ?_⟩
    ext p; constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem : φ u ∈ M ∩ U := hUe ▸ ⟨u, hu, rfl⟩
      exact ⟨⟨φ u, hmem.1, rfl⟩, ⟨φ u, hmem.2, rfl⟩⟩
    · rintro ⟨⟨q, hqM, rfl⟩, ⟨q', hqU, hqq'⟩⟩
      have hqeq : q' = q := smul_right_injective _ hc.ne' hqq'
      subst hqeq
      have : q' ∈ φ '' (W ∩ upperHalf) := by rw [hUe]; exact ⟨hqM, hqU⟩
      obtain ⟨u, hu, rfl⟩ := this
      exact ⟨u, hu, rfl⟩

private lemma boundary_smul {N : ℕ} {c : ℝ} (hc : 0 < c) (M : Set (EuclideanSpace ℝ (Fin N))) :
    boundary ((fun z => c • z) '' M) = (fun z => c • z) '' boundary M := by
  ext p; constructor
  · rintro ⟨W, φ, hch, u, huW, hu1, rfl⟩
    have hinv := isChart_smul (inv_pos.mpr hc) hch
    have hM : (fun z => c⁻¹ • z) '' ((fun z => c • z) '' M) = M := by
      ext z; simp [smul_smul, inv_mul_cancel₀ hc.ne']
    rw [hM] at hinv
    exact ⟨c⁻¹ • φ u, ⟨W, fun w => c⁻¹ • φ w, hinv, u, huW, hu1, rfl⟩,
      by simp [smul_smul, mul_inv_cancel₀ hc.ne']⟩
  · rintro ⟨q, ⟨W, φ, hch, u, huW, hu1, rfl⟩, rfl⟩
    exact ⟨W, fun w => c • φ w, isChart_smul hc hch, u, huW, hu1, rfl⟩

private lemma hausdorffMeasure_smul {N : ℕ} {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (S : Set (EuclideanSpace ℝ (Fin N))) :
    μH[d] ((fun z => c • z) '' S) = ENNReal.ofReal (c ^ d) * μH[d] S := by
  have hle : ∀ (a : ℝ) (ha : 0 < a) (T : Set (EuclideanSpace ℝ (Fin N))),
      μH[d] ((fun z => a • z) '' T) ≤ ENNReal.ofReal (a ^ d) * μH[d] T := fun a ha T => by
    let K : NNReal := ⟨a, ha.le⟩
    have hlip : LipschitzWith K (fun z : EuclideanSpace ℝ (Fin N) => a • z) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        simp [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le]; rfl
    have h := hlip.hausdorffMeasure_image_le hd (s := T)
    have hpow : (K : ℝ≥0∞) ^ d = ENNReal.ofReal (a ^ d) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_rpow_of_nonneg ha.le hd]; rfl
    rwa [hpow] at h
  refine le_antisymm (hle c hc S) ?_
  have hinv := hle c⁻¹ (inv_pos.mpr hc) ((fun z => c • z) '' S)
  have hS : (fun z => c⁻¹ • z) '' ((fun z => c • z) '' S) = S := by
    ext z; simp [smul_smul, inv_mul_cancel₀ hc.ne']
  rw [hS] at hinv
  calc ENNReal.ofReal (c ^ d) * μH[d] S
      ≤ ENNReal.ofReal (c ^ d) * (ENNReal.ofReal (c⁻¹ ^ d) * μH[d] ((fun z => c • z) '' S)) :=
        mul_le_mul_of_nonneg_left hinv (by simp)
    _ = ENNReal.ofReal (c ^ d * c⁻¹ ^ d) * μH[d] ((fun z => c • z) '' S) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le d)]
    _ = μH[d] ((fun z => c • z) '' S) := by
        rw [← Real.mul_rpow hc.le (inv_nonneg.mpr hc.le), mul_inv_cancel₀ hc.ne',
          Real.one_rpow, ENNReal.ofReal_one, one_mul]

private lemma continuousOn_gram_sqrt {N : ℕ} {W : Set Plane}
    {φ : Plane → EuclideanSpace ℝ (Fin N)} (hWo : IsOpen W) (hsm : ContDiffOn ℝ ∞ φ W) :
    ContinuousOn (fun u => Real.sqrt (Matrix.of fun a b : Fin 2 =>
      inner ℝ (fderiv ℝ φ u (EuclideanSpace.single a 1))
        (fderiv ℝ φ u (EuclideanSpace.single b 1))).det) W := by
  have hfd : ContinuousOn (fun u => fderiv ℝ φ u) W :=
    (hsm.continuousOn_fderiv_of_isOpen hWo (by simp))
  have he : ∀ a : Fin 2, ContinuousOn (fun u => fderiv ℝ φ u (EuclideanSpace.single a 1)) W := fun a =>
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single a 1)).continuous.comp_continuousOn hfd
  have hdet : ContinuousOn (fun u => (Matrix.of fun a b : Fin 2 =>
      inner ℝ (fderiv ℝ φ u (EuclideanSpace.single a 1))
        (fderiv ℝ φ u (EuclideanSpace.single b 1))).det) W := by
    simp only [Matrix.det_fin_two, Matrix.of_apply]
    exact (((he 0).inner (he 0)).mul ((he 1).inner (he 1))).sub (((he 0).inner (he 1)).mul ((he 1).inner (he 0)))
  exact Real.continuous_sqrt.comp_continuousOn hdet

/-- Finiteness of boundary length and unit-speed simple periodic arc-length parameterization of the
boundary curve `∂M` of a compact smooth surface with connected boundary filling it isometrically. -/
def H1 : Prop :=
  (∀ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))),
    IsCompact M → IsSurfaceWithBoundary M → μH[1] (boundary M) ≠ ⊤) ∧
  (∀ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))),
    IsCompact M → IsSurfaceWithBoundary M → IsConnected (boundary M) →
    IsIsometricFilling M → μH[1] (boundary M) = ENNReal.ofReal (2 * π) →
    ∃ g : ℝ → EuclideanSpace ℝ (Fin N),
      LipschitzOnWith 1 g (Icc 0 (2 * π)) ∧
      g '' Icc 0 (2 * π) = boundary M ∧
      g 0 = g (2 * π) ∧
      (∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π), x < y → g x = g y → x = 0 ∧ y = 2 * π) ∧
      (∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π),
        intrinsicDist M (g x) (g y) = ENNReal.ofReal (min |y - x| (2 * π - |y - x|))))

/-- Pointwise a.e. chart Jacobian upper bound for the `2n`-gon of intrinsic distances from
equally spaced boundary vertices on a compact smooth topological disk. -/
def H2 : Prop :=
  ∀ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (g : ℝ → EuclideanSpace ℝ (Fin N))
    (W : Set Plane) (φ : Plane → EuclideanSpace ℝ (Fin N)) (n : ℕ),
    IsCompact M → IsSurfaceWithBoundary M →
    Nonempty (M ≃ₜ closedBall (0 : Plane) 1) →
    LipschitzOnWith 1 g (Icc 0 (2 * π)) →
    g '' Icc 0 (2 * π) = boundary M →
    g 0 = g (2 * π) →
    (∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π), x < y → g x = g y → x = 0 ∧ y = 2 * π) →
    (∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π),
      intrinsicDist M (g x) (g y) = ENNReal.ofReal (min |y - x| (2 * π - |y - x|))) →
    IsChart M W φ → 2 ≤ n →
    let f : Fin (2 * n) → Plane → ℝ := fun i u => (intrinsicDist M (φ u) (g (i.val * (π / n)))).toReal
    let nxt : Fin (2 * n) → Fin (2 * n) := fun i => ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let e0 : Plane := EuclideanSpace.single 0 1
    let e1 : Plane := EuclideanSpace.single 1 1
    ∀ᵐ u ∂(volume.restrict (W ∩ upperHalf)),
      |(1 / 2 : ℝ) * ∑ i : Fin (2 * n),
        (fderiv ℝ (f i) u e0 * fderiv ℝ (f (nxt i)) u e1 -
         fderiv ℝ (f i) u e1 * fderiv ℝ (f (nxt i)) u e0)| ≤
        π * Real.sqrt (Matrix.of fun a b : Fin 2 =>
          inner ℝ (fderiv ℝ φ u (EuclideanSpace.single a 1))
            (fderiv ℝ φ u (EuclideanSpace.single b 1))).det

/-- Existence of a finite oriented small-ball atlas and smooth partition of unity on `M`
satisfying the global Stokes lower bound `2π² - 2π²/n` for the weighted distance-function
Jacobian sum. -/
def H3 : Prop :=
  ∀ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (g : ℝ → EuclideanSpace ℝ (Fin N)) (n : ℕ),
    IsCompact M → IsSurfaceWithBoundary M → IsOrientable M → IsConnected M →
    IsConnected (boundary M) → LipschitzOnWith 1 g (Icc 0 (2 * π)) →
    g '' Icc 0 (2 * π) = boundary M → g 0 = g (2 * π) →
    (∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π), x < y → g x = g y → x = 0 ∧ y = 2 * π) →
    (∀ x ∈ Icc 0 (2 * π), ∀ y ∈ Icc 0 (2 * π),
      intrinsicDist M (g x) (g y) = ENNReal.ofReal (min |y - x| (2 * π - |y - x|))) →
    μH[1] (boundary M) = ENNReal.ofReal (2 * π) → 2 ≤ n →
    let nxt : Fin (2 * n) → Fin (2 * n) := fun i => ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    ∃ (m : ℕ) (c : Fin m → Plane) (r : Fin m → ℝ)
      (φ : Fin m → Plane → EuclideanSpace ℝ (Fin N)) (U : Fin m → Set (EuclideanSpace ℝ (Fin N)))
      (χ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ k, 0 < r k) ∧ (∀ k, IsOpen (U k)) ∧
      (∀ k, IsChart M (ball (c k) (r k)) (φ k)) ∧
      (∀ k, φ k '' (ball (c k) (r k) ∩ upperHalf) = M ∩ U k) ∧
      (∀ j k u, u ∈ ball (c j) (r j) ∩ upperHalf → ∀ v, v ∈ ball (c k) (r k) ∩ upperHalf →
        φ j u = φ k v → 0 < (Matrix.of fun a b : Fin 2 =>
          inner ℝ (fderiv ℝ (φ j) u (EuclideanSpace.single a 1))
            (fderiv ℝ (φ k) v (EuclideanSpace.single b 1))).det) ∧
      (∀ k p, 0 ≤ χ k p) ∧ (∀ p ∈ M, ∑ k, χ k p = 1) ∧
      (∀ k p, p ∉ φ k '' (closedBall (c k) (r k / 3) ∩ upperHalf) → χ k p = 0) ∧
      (∀ j k, ContinuousOn (fun v => χ k (φ j v)) (ball (c j) (r j) ∩ upperHalf)) ∧
      2 * π ^ 2 - 2 * π ^ 2 / n ≤
        |∑ k, ∫ u in ball (c k) (r k) ∩ upperHalf, χ k (φ k u) * ((1 / 2 : ℝ) * ∑ i : Fin (2 * n),
          let d p w := (intrinsicDist M (φ k w) (g (p * (π / n)))).toReal
          fderiv ℝ (d i.val) u (EuclideanSpace.single 0 1) * fderiv ℝ (d (nxt i).val) u (EuclideanSpace.single 1 1) -
          fderiv ℝ (d i.val) u (EuclideanSpace.single 1 1) * fderiv ℝ (d (nxt i).val) u (EuclideanSpace.single 0 1))|

/-- Surface area upper bound: for any finite oriented ball atlas covering a compact set `M` with
a continuous nonnegative partition of unity supported inside the charts, the partition-weighted
chart area integral is at most `(π / 4) · μH[2] M`. -/
def H4 : Prop :=
  ∀ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (c : Fin m → Plane) (r : Fin m → ℝ)
    (φ : Fin m → Plane → EuclideanSpace ℝ (Fin N)) (U : Fin m → Set (EuclideanSpace ℝ (Fin N)))
    (χ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ),
    IsCompact M → (∀ k, 0 < r k) → (∀ k, IsOpen (U k)) →
    (∀ k, IsChart M (ball (c k) (r k)) (φ k)) →
    (∀ k, φ k '' (ball (c k) (r k) ∩ upperHalf) = M ∩ U k) →
    (∀ j k u, u ∈ ball (c j) (r j) ∩ upperHalf → ∀ v, v ∈ ball (c k) (r k) ∩ upperHalf →
      φ j u = φ k v → 0 < (Matrix.of fun a b : Fin 2 =>
        inner ℝ (fderiv ℝ (φ j) u (EuclideanSpace.single a 1))
          (fderiv ℝ (φ k) v (EuclideanSpace.single b 1))).det) →
    (∀ k p, 0 ≤ χ k p) → (∀ p ∈ M, ∑ k, χ k p = 1) →
    (∀ k p, p ∉ φ k '' (ball (c k) (r k) ∩ upperHalf) → χ k p = 0) →
    (∀ j k, ContinuousOn (fun v => χ k (φ j v)) (ball (c j) (r j) ∩ upperHalf)) →
    ∑ k, ∫⁻ u in ball (c k) (r k) ∩ upperHalf,
      ENNReal.ofReal (χ k (φ k u) * Real.sqrt (Matrix.of fun a b : Fin 2 =>
        inner ℝ (fderiv ℝ (φ k) u (EuclideanSpace.single a 1))
          (fderiv ℝ (φ k) u (EuclideanSpace.single b 1))).det) ≤
      ENNReal.ofReal (π / 4) * μH[2] M

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_filling_area_conjecture_R1.H1 := by
  intro h1 h2 h3 h4 N M hdim hne hsub hpos _ hcomp hsurf horient hconn hiso hdisk
  have hfin : μH[1] (boundary M) ≠ ⊤ := h1.1 N M hcomp hsurf
  set L := (μH[1] (boundary M)).toReal
  have hL_pos : 0 < L := ENNReal.toReal_pos hpos.ne' hfin
  set c := 2 * π / L
  have hc_pos : 0 < c := by positivity
  let M' : Set (EuclideanSpace ℝ (Fin N)) := (fun z => c • z) '' M
  have hbd_eq : boundary M' = (fun z => c • z) '' boundary M := boundary_smul hc_pos M
  have hlen' : μH[1] (boundary M') = ENNReal.ofReal (2 * π) := by
    rw [hbd_eq, hausdorffMeasure_smul hc_pos zero_le_one, Real.rpow_one,
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hc_pos.le]
    congr 1; change c * L = 2 * π; dsimp [c]; field_simp [hL_pos.ne']
  have harea' : μH[2] M' = ENNReal.ofReal (c ^ 2) * μH[2] M := by
    simpa [Real.rpow_two] using hausdorffMeasure_smul (d := 2) hc_pos (by norm_num) M
  have hlen_sq : (μH[1] (boundary M')) ^ 2 = ENNReal.ofReal (c ^ 2) * (μH[1] (boundary M)) ^ 2 := by
    rw [hbd_eq, hausdorffMeasure_smul hc_pos zero_le_one, Real.rpow_one, mul_pow,
      ← ENNReal.ofReal_pow hc_pos.le]
  have hcomp' : IsCompact M' := hcomp.image (continuous_const_smul c)
  have hsurf' : IsSurfaceWithBoundary M' := fun p hp => by
    obtain ⟨q, hqM, rfl⟩ := hp
    obtain ⟨W, φ, hch, u, hu, hqu⟩ := hsurf q hqM
    exact ⟨W, fun w => c • φ w, isChart_smul hc_pos hch, u, hu, by simp [hqu]⟩
  have hor' : IsOrientable M' := by
    obtain ⟨A, hAc, hAp, hAo⟩ := horient
    refine ⟨(fun ch : Set Plane × (Plane → EuclideanSpace ℝ (Fin N)) => (ch.1, fun w => c • ch.2 w)) '' A, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨W, φ⟩, hmem, rfl⟩; exact isChart_smul hc_pos (hAc _ hmem)
    · rintro _ ⟨q, hqM, rfl⟩
      obtain ⟨⟨W, φ⟩, hmem, u, hu, hqu⟩ := hAp q hqM
      exact ⟨(W, fun w => c • φ w), ⟨(W, φ), hmem, rfl⟩, u, hu, congrArg (c • ·) hqu⟩
    · rintro _ ⟨⟨W, φ⟩, hmem1, rfl⟩ _ ⟨⟨V, ψ⟩, hmem2, rfl⟩ u hu v hv heq
      have hq : φ u = ψ v := smul_right_injective _ hc_pos.ne' heq
      have hfd1 : fderiv ℝ (fun w => c • φ w) u = c • fderiv ℝ φ u :=
        ((((hAc _ hmem1).2.1.contDiffAt ((hAc _ hmem1).1.mem_nhds hu.1)).differentiableAt (by simp)).hasFDerivAt.const_smul c).fderiv
      have hfd2 : fderiv ℝ (fun w => c • ψ w) v = c • fderiv ℝ ψ v :=
        ((((hAc _ hmem2).2.1.contDiffAt ((hAc _ hmem2).1.mem_nhds hv.1)).differentiableAt (by simp)).hasFDerivAt.const_smul c).fderiv
      have hdet_eq : (Matrix.of fun i j : Fin 2 =>
          inner ℝ (fderiv ℝ (fun w => c • φ w) u (EuclideanSpace.single i 1))
            (fderiv ℝ (fun w => c • ψ w) v (EuclideanSpace.single j 1))).det =
          c ^ 4 * (Matrix.of fun i j : Fin 2 =>
            inner ℝ (fderiv ℝ φ u (EuclideanSpace.single i 1))
              (fderiv ℝ ψ v (EuclideanSpace.single j 1))).det := by
        simp only [hfd1, hfd2, Matrix.det_fin_two, Matrix.of_apply, smul_apply,
          real_inner_smul_left, real_inner_smul_right]; ring
      rw [hdet_eq]; exact mul_pos (pow_pos hc_pos 4) (hAo _ hmem1 _ hmem2 u hu v hv hq)
  have hconn' : IsConnected (boundary M') := by
    rw [hbd_eq]; exact hconn.image _ (continuous_const_smul c).continuousOn
  have hiso' : IsIsometricFilling M' := fun x hx y hy => by
    rw [hbd_eq] at hx hy ⊢
    obtain ⟨x0, hx0, rfl⟩ := hx; obtain ⟨y0, hy0, rfl⟩ := hy
    rw [intrinsicDist_smul hc_pos M x0 y0, intrinsicDist_smul hc_pos (boundary M) x0 y0, hiso x0 hx0 y0 hy0]
  have hdisk' : Nonempty (M' ≃ₜ closedBall (0 : Plane) 1) := by
    obtain ⟨e⟩ := hdisk
    let s : ↥M' ≃ₜ ↥M :=
      { toFun := fun p => ⟨c⁻¹ • p.val, by
          obtain ⟨q, hqM, hqp⟩ := p.property
          rw [← hqp, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]; exact hqM⟩
        invFun := fun q => ⟨c • q.val, ⟨q.val, q.property, rfl⟩⟩
        left_inv := fun p => Subtype.ext (by simp [smul_smul, mul_inv_cancel₀ hc_pos.ne'])
        right_inv := fun q => Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hc_pos.ne'])
        continuous_toFun := ((continuous_const_smul c⁻¹).comp continuous_subtype_val).subtype_mk fun p => by
          obtain ⟨q, hqM, hqp⟩ := p.property
          change c⁻¹ • p.val ∈ M
          rw [← hqp, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]; exact hqM
        continuous_invFun := ((continuous_const_smul c).comp continuous_subtype_val).subtype_mk fun q =>
          ⟨q.val, q.property, rfl⟩ }
    exact ⟨s.trans e⟩
  have hres : (μH[1] (boundary M')) ^ 2 ≤
      ENNReal.ofReal (2 * π) * (ENNReal.ofReal (π / 4) * μH[2] M') := by
    by_cases hM_top : μH[2] M' = ⊤
    · rw [hM_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
        ENNReal.mul_top (by positivity)]; exact le_top
    obtain ⟨g, hlip, hfull, hseam, hsimple, hdist⟩ := h1.2 N M' hcomp' hsurf' hconn' hiso' hlen'
    have hM_conn : IsConnected M' := by
      obtain ⟨e⟩ := hdisk'
      have hcp : IsPreconnected (univ : Set ↥(closedBall (0 : Plane) 1)) := by
        haveI : PreconnectedSpace ↥(closedBall (0 : Plane) 1) :=
          isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : Plane) 1).isPreconnected
        exact isPreconnected_univ
      have h1c : IsConnected (e.symm '' (univ : Set ↥(closedBall (0 : Plane) 1))) :=
        ⟨⟨e.symm ⟨0, mem_closedBall_self zero_le_one⟩, ⟨⟨0, mem_closedBall_self zero_le_one⟩, trivial, rfl⟩⟩,
          hcp.image e.symm e.symm.continuous.continuousOn⟩
      simpa [image_univ, Subtype.range_coe] using h1c.image Subtype.val continuous_subtype_val.continuousOn
    have hH_meas : MeasurableSet upperHalf :=
      measurableSet_le measurable_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
    have hgoal_real : 2 * π ^ 2 ≤ π * (ENNReal.ofReal (π / 4) * μH[2] M').toReal := by
      have hlim : Tendsto (fun n : ℕ => 2 * π ^ 2 - 2 * π ^ 2 / (n : ℝ)) atTop (𝓝 (2 * π ^ 2)) := by
        have h := (tendsto_const_nhds (x := 2 * π ^ 2)).sub (tendsto_const_div_atTop_nhds_zero_nat (2 * π ^ 2))
        rwa [sub_zero] at h
      refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
      obtain ⟨m, cc, r, φ, U, χ, hr_pos, hUo, hch, himg, hor_m, hχ_nn, hχ_sum, hχ_supp, hχ_cont, hstokes⟩ :=
        h3 N M' g n hcomp' hsurf' hor' hM_conn hconn' hlip hfull hseam hsimple hdist hlen' hn
      have harea_le := h4 N M' m cc r φ U χ hcomp' hr_pos hUo hch himg hor_m hχ_nn hχ_sum
        (fun k q hq => hχ_supp k q fun ⟨v, hv, hve⟩ =>
          hq ⟨v, ⟨closedBall_subset_ball (by linarith [hr_pos k]) hv.1, hv.2⟩, hve⟩)
        hχ_cont
      let nxt : Fin (2 * n) → Fin (2 * n) := fun i => ⟨(i.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
      let ρ : Fin m → Plane → ℝ := fun k u => Real.sqrt (Matrix.of fun a b : Fin 2 =>
        inner ℝ (fderiv ℝ (φ k) u (EuclideanSpace.single a 1))
          (fderiv ℝ (φ k) u (EuclideanSpace.single b 1))).det
      have harea_fin : ∀ k : Fin m, IntegrableOn (fun u => χ k (φ k u) * ρ k u)
          (ball (cc k) (r k) ∩ upperHalf) volume := fun k => by
        let Kk := closedBall (cc k) (r k / 3) ∩ upperHalf
        have hKk_comp : IsCompact Kk := (isCompact_closedBall _ _).inter_right
          (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
        have hc : ContinuousOn (fun u => χ k (φ k u) * ρ k u) Kk :=
          ((hχ_cont k k).mono fun u hu => ⟨closedBall_subset_ball (by linarith [hr_pos k]) hu.1, hu.2⟩).mul
            ((continuousOn_gram_sqrt (hch k).1 (hch k).2.1).mono
              fun u hu => closedBall_subset_ball (by linarith [hr_pos k]) hu.1)
        have hKm : MeasurableSet Kk := measurableSet_closedBall.inter hH_meas
        have hWm : MeasurableSet (ball (cc k) (r k) ∩ upperHalf) := isOpen_ball.measurableSet.inter hH_meas
        refine (integrable_indicator_iff hWm).mp (((integrable_indicator_iff hKm).mpr (hc.integrableOn_compact hKk_comp)).congr
          (Eventually.of_forall fun u => ?_))
        by_cases hW : u ∈ ball (cc k) (r k) ∩ upperHalf
        · by_cases hC : u ∈ closedBall (cc k) (r k / 3)
          · simp [Set.indicator_of_mem hW, Set.indicator_of_mem (show u ∈ Kk from ⟨hC, hW.2⟩)]
          · simp [Set.indicator_of_mem hW, Set.indicator_of_notMem (fun hm : u ∈ Kk => hC hm.1),
              hχ_supp k (φ k u) fun ⟨v, hv, hve⟩ => hC ((hch k).2.2.2.1 ⟨closedBall_subset_ball (by linarith [hr_pos k]) hv.1, hv.2⟩ hW hve ▸ hv.1)]
        · simp [Set.indicator_of_notMem hW, Set.indicator_of_notMem (fun hm : u ∈ Kk => hW ⟨closedBall_subset_ball (by linarith [hr_pos k]) hm.1, hm.2⟩)]
      have hfin_rhs : ENNReal.ofReal (π / 4) * μH[2] M' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_top
      have hsum_real_le : ∑ k : Fin m, ∫ u in ball (cc k) (r k) ∩ upperHalf, χ k (φ k u) * ρ k u ≤
          (ENNReal.ofReal (π / 4) * μH[2] M').toReal := by
        have hconv : ∀ k : Fin m, ∫ u in ball (cc k) (r k) ∩ upperHalf, χ k (φ k u) * ρ k u =
            (∫⁻ u in ball (cc k) (r k) ∩ upperHalf, ENNReal.ofReal (χ k (φ k u) * ρ k u)).toReal := fun k =>
          integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun u => mul_nonneg (hχ_nn k _) (Real.sqrt_nonneg _))
            (harea_fin k).aestronglyMeasurable
        simp_rw [hconv]
        rw [← ENNReal.toReal_sum fun k _ => ((Finset.single_le_sum (fun _ _ => by simp) (Finset.mem_univ k)).trans harea_le |>.trans_lt hfin_rhs.lt_top).ne]
        exact ENNReal.toReal_mono hfin_rhs harea_le
      calc 2 * π ^ 2 - 2 * π ^ 2 / n
          ≤ |∑ k, ∫ u in ball (cc k) (r k) ∩ upperHalf, χ k (φ k u) * ((1 / 2 : ℝ) * ∑ i : Fin (2 * n),
              let d p w := (intrinsicDist M' (φ k w) (g (p * (π / n)))).toReal
              fderiv ℝ (d i.val) u (EuclideanSpace.single 0 1) * fderiv ℝ (d (nxt i).val) u (EuclideanSpace.single 1 1) -
              fderiv ℝ (d i.val) u (EuclideanSpace.single 1 1) * fderiv ℝ (d (nxt i).val) u (EuclideanSpace.single 0 1))| := hstokes
        _ ≤ ∑ k, |∫ u in ball (cc k) (r k) ∩ upperHalf, χ k (φ k u) * ((1 / 2 : ℝ) * ∑ i : Fin (2 * n),
              let d p w := (intrinsicDist M' (φ k w) (g (p * (π / n)))).toReal
              fderiv ℝ (d i.val) u (EuclideanSpace.single 0 1) * fderiv ℝ (d (nxt i).val) u (EuclideanSpace.single 1 1) -
              fderiv ℝ (d i.val) u (EuclideanSpace.single 1 1) * fderiv ℝ (d (nxt i).val) u (EuclideanSpace.single 0 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, ∫ u in ball (cc k) (r k) ∩ upperHalf, χ k (φ k u) * (π * ρ k u) := Finset.sum_le_sum fun k _ => by
            have hpt := h2 N M' g (ball (cc k) (r k)) (φ k) n hcomp' hsurf' hdisk' hlip hfull hseam hsimple hdist (hch k) hn
            have hdom : IntegrableOn (fun u => χ k (φ k u) * (π * ρ k u)) (ball (cc k) (r k) ∩ upperHalf) volume :=
              ((harea_fin k).const_mul π).congr (Eventually.of_forall fun u => by ring)
            refine abs_integral_le_integral_abs.trans (integral_mono_ae ?_ hdom ?_)
            · refine hdom.mono' ?_ ?_
              · have hm_d : ∀ p : ℕ, AEStronglyMeasurable
                    (fderiv ℝ (fun w => (intrinsicDist M' (φ k w) (g (p * (π / n)))).toReal))
                    (volume.restrict (ball (cc k) (r k) ∩ upperHalf)) :=
                  fun p => (measurable_fderiv ℝ _).aestronglyMeasurable.restrict
                have hm_j : ∀ i : Fin (2 * n), AEStronglyMeasurable (fun u =>
                    let d p w := (intrinsicDist M' (φ k w) (g (p * (π / n)))).toReal
                    fderiv ℝ (d i.val) u (EuclideanSpace.single 0 1) * fderiv ℝ (d (nxt i).val) u (EuclideanSpace.single 1 1) -
                    fderiv ℝ (d i.val) u (EuclideanSpace.single 1 1) * fderiv ℝ (d (nxt i).val) u (EuclideanSpace.single 0 1))
                    (volume.restrict (ball (cc k) (r k) ∩ upperHalf)) := fun i =>
                  (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).continuous.comp_aestronglyMeasurable (hm_d i.val)).mul
                    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).continuous.comp_aestronglyMeasurable (hm_d (nxt i).val))).sub
                  (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)).continuous.comp_aestronglyMeasurable (hm_d i.val)).mul
                    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).continuous.comp_aestronglyMeasurable (hm_d (nxt i).val)))
                exact continuous_abs.comp_aestronglyMeasurable
                  (((hχ_cont k k).aestronglyMeasurable (isOpen_ball.measurableSet.inter hH_meas)).mul
                    (aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => hm_j i)))
              · filter_upwards [hpt] with u hu
                rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hχ_nn k _)]
                exact mul_le_mul_of_nonneg_left hu (hχ_nn k _)
            · filter_upwards [hpt] with u hu
              rw [abs_mul, abs_of_nonneg (hχ_nn k _)]
              exact mul_le_mul_of_nonneg_left hu (hχ_nn k _)
        _ = π * ∑ k, ∫ u in ball (cc k) (r k) ∩ upperHalf, χ k (φ k u) * ρ k u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [← integral_const_mul]; congr 1 with u; ring
        _ ≤ π * (ENNReal.ofReal (π / 4) * μH[2] M').toReal := mul_le_mul_of_nonneg_left hsum_real_le Real.pi_pos.le
    rw [hlen']
    have hfin_rhs : ENNReal.ofReal (π / 4) * μH[2] M' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_top
    rw [← ENNReal.ofReal_toReal hfin_rhs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
  rw [hlen_sq, harea'] at hres
  have hre : ENNReal.ofReal (c ^ 2) * (μH[1] (boundary M)) ^ 2 ≤
      ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal (π / 4) * μH[2] M)) := by
    calc ENNReal.ofReal (c ^ 2) * (μH[1] (boundary M)) ^ 2
        ≤ ENNReal.ofReal (2 * π) * (ENNReal.ofReal (π / 4) * (ENNReal.ofReal (c ^ 2) * μH[2] M)) := hres
      _ = ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal (π / 4) * μH[2] M)) := by ring
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos hc_pos 2)).ne' ENNReal.ofReal_ne_top).mp hre

end OMA.R_wp_filling_area_conjecture_R1_H1_R1
