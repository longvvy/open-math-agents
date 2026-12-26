import OMAReductions.R_Erdos1154_erdos_1154_parts_ii_R3

-- Proof of Erdos1154.erdos_1154.parts.ii.R3.H1
-- Credit: @longvvy

/-!
# Dyadic-grid Falconer set for simultaneous rational images

For any `a ∈ (0, 1)` with real value `α = a.toReal`, we take the `G_δ` set
`D = ⋂ N, ⋃ k ≥ N, ⋃ m : ℤ, B(m / 2^k, 2^(-k / α))`.

1. **Upper bound (`dimH D ≤ a`)**: On every bounded interval `[-M, M]`, only `O(2^k)`
   dyadic balls at scale `k` intersect `[-M, M]`, each of diameter at most `2 · 2^(-k / α)`.
   For every `s > α`, the `s`-dimensional covering sum over `k ≥ N` is bounded by a
   geometric tail with ratio `2^(1 - s / α) < 1`, which vanishes as `N → ∞`.

2. **Lower bound (`a ≤ dimH {x | ∀ n, p_n(x) / q_n(x) ∈ D}`)**: Fix `0 < s < α`.
   For each nonconstant rational function `f_n = p_n / q_n`, the poles and critical points
   form a finite set `B_n`. Enumerating all pairs `(n, N)`, we construct a nested Cantor
   family of uniformly spaced closed intervals with one-step lookahead derivative bounds.
   Pulling back dyadic balls via `f_n` yields a compact subset `K` mapped into `D` by every
   `f_n`, and a direct finite counting / compactness mass distribution bound shows
   `0 < μH[s] K`, whence `s ≤ dimH S`. Taking `s → α⁻` yields `a ≤ dimH S`.
-/

namespace OMA.Proof_Erdos1154_ii_R3_H1

open Set MeasureTheory TopologicalSpace Polynomial Filter
open scoped ENNReal NNReal Topology Polynomial

/- Small elementary helpers -/

private lemma tendsto_two_rpow_atBot : Tendsto (fun x : ℝ => (2 : ℝ) ^ x) atBot (𝓝 0) := by
  have h : (fun x : ℝ => (2 : ℝ) ^ x) = fun x => Real.exp (Real.log 2 * x) := by
    funext x; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atBot (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

private lemma tendsto_two_rpow_atTop : Tendsto (fun x : ℝ => (2 : ℝ) ^ x) atTop atTop := by
  have h : (fun x : ℝ => (2 : ℝ) ^ x) = fun x => Real.exp (Real.log 2 * x) := by
    funext x; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h]
  exact Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

private lemma ediam_ball_le_ofReal (x : ℝ) (r : ℝ) :
    Metric.ediam (Metric.ball x r) ≤ ENNReal.ofReal (2 * r) := by
  refine Metric.ediam_le fun y hy z hz => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  have hyx : dist y x < r := hy
  have hzx : dist z x < r := hz
  have htri : dist y z ≤ dist y x + dist x z := dist_triangle y x z
  rw [dist_comm x z] at htri
  linarith

/- Part 1: Explicit `G_δ` set and upper bound on Hausdorff dimension -/

private def dyadicBall (α : ℝ) (k : ℕ) (m : ℤ) : Set ℝ :=
  Metric.ball ((m : ℝ) / (2 : ℝ) ^ k) ((2 : ℝ) ^ (-(k : ℝ) / α))

private def falconerSet (α : ℝ) : Set ℝ :=
  ⋂ N : ℕ, ⋃ k ≥ N, ⋃ m : ℤ, dyadicBall α k m

private lemma isGδ_falconerSet (α : ℝ) : IsGδ (falconerSet α) :=
  IsGδ.iInter_of_isOpen fun _ =>
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

private lemma rpow_neg_div_le_one {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℝ) / α) ≤ 1 := by
  refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) hα.le

private lemma hausdorffMeasure_falconer_inter_Icc {α : ℝ} (hα : 0 < α)
    (M : ℕ) {s : ℝ≥0} (hs : α < (s : ℝ)) :
    μH[(s : ℝ)] (falconerSet α ∩ Icc (-(M : ℝ)) M) = 0 := by
  let B (k : ℕ) : Finset ℤ := Finset.Icc (-((M + 1 : ℤ) * 2 ^ k)) ((M + 1 : ℤ) * 2 ^ k)
  let ι (N : ℕ) : Type := Σ k : {k : ℕ // N ≤ k}, {m : ℤ // m ∈ B k.1}
  let t (N : ℕ) (p : ι N) : Set ℝ := dyadicBall α p.1.1 p.2.1
  let r (N : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2 * (2 : ℝ) ^ (-(N : ℝ) / α))
  have hr : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => -(N : ℝ) / α) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const hα
    have h2 : Tendsto (fun N : ℕ => 2 * (2 : ℝ) ^ (-(N : ℝ) / α)) atTop (𝓝 0) := by
      have := (tendsto_two_rpow_atBot.comp h1).const_mul 2
      simpa using this
    have h3 : Tendsto (fun N : ℕ => ENNReal.ofReal (2 * (2 : ℝ) ^ (-(N : ℝ) / α))) atTop
        (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
    simpa [r] using h3
  have ht : ∀ᶠ N in atTop, ∀ p : ι N, Metric.ediam (t N p) ≤ r N := by
    refine Eventually.of_forall fun N p => ?_
    have hd : Metric.ediam (t N p) ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(p.1.1 : ℝ) / α)) :=
      ediam_ball_le_ofReal _ _
    refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    · norm_num
    · exact_mod_cast p.1.2
  have hsub : ∀ᶠ N in atTop, falconerSet α ∩ Icc (-(M : ℝ)) M ⊆ ⋃ p : ι N, t N p := by
    refine Eventually.of_forall fun N x hx => ?_
    have hxN := mem_iInter.mp hx.1 N
    obtain ⟨k, hkN, m, hxm⟩ := by
      simpa [mem_iUnion] using hxN
    have hrad : (2 : ℝ) ^ (-(k : ℝ) / α) ≤ 1 := rpow_neg_div_le_one hα k
    have hdist : |x - (m : ℝ) / (2 : ℝ) ^ k| < 1 :=
      lt_of_lt_of_le (by simpa [dyadicBall, Real.dist_eq] using hxm) hrad
    have habsx : |x| ≤ (M : ℝ) := abs_le.mpr hx.2
    have hm_abs : |(m : ℝ) / (2 : ℝ) ^ k| ≤ (M : ℝ) + 1 := by
      have h1 : |(m : ℝ) / (2 : ℝ) ^ k| ≤ |x| + |(m : ℝ) / (2 : ℝ) ^ k - x| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le x ((m : ℝ) / (2 : ℝ) ^ k - x)
      rw [abs_sub_comm] at h1
      linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hm_real : |(m : ℝ)| ≤ ((M : ℝ) + 1) * (2 : ℝ) ^ k := by
      rwa [abs_div, abs_of_pos h2pos, div_le_iff₀ h2pos] at hm_abs
    have h' := abs_le.mp hm_real
    have hm_lo : -((M + 1 : ℤ) * 2 ^ k) ≤ m := by
      have : ((-((M + 1 : ℤ) * 2 ^ k) : ℤ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith [h'.1]
      exact_mod_cast this
    have hm_hi : m ≤ (M + 1 : ℤ) * 2 ^ k := by
      have : (m : ℝ) ≤ (((M + 1 : ℤ) * 2 ^ k : ℤ) : ℝ) := by push_cast; linarith [h'.2]
      exact_mod_cast this
    exact mem_iUnion.mpr ⟨⟨⟨k, hkN⟩, ⟨m, Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩⟩⟩, hxm⟩
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (s : ℝ)
    (falconerSet α ∩ Icc (-(M : ℝ)) M) r hr t ht hsub
  let q : ℝ := (2 : ℝ) ^ (1 - (s : ℝ) / α)
  let C : ℝ := ((2 * M + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (s : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
    have : 1 < (s : ℝ) / α := (one_lt_div hα).mpr hs
    linarith
  have hsum_bound : ∀ N : ℕ,
      (∑' p : ι N, Metric.ediam (t N p) ^ (s : ℝ)) ≤
        ENNReal.ofReal (C * (1 - q)⁻¹ * q ^ N) := by
    intro N
    rw [ENNReal.tsum_sigma']
    have hinner : ∀ k : {k : ℕ // N ≤ k},
        (∑' m : {m : ℤ // m ∈ B k.1}, Metric.ediam (t N ⟨k, m⟩) ^ (s : ℝ)) ≤
          ENNReal.ofReal (C * q ^ k.1) := by
      intro k
      have hterm : ∀ m : {m : ℤ // m ∈ B k.1},
          Metric.ediam (t N ⟨k, m⟩) ^ (s : ℝ) ≤
            ENNReal.ofReal ((2 * (2 : ℝ) ^ (-(k.1 : ℝ) / α)) ^ (s : ℝ)) := by
        intro m
        have h1 : Metric.ediam (t N ⟨k, m⟩) ≤
            ENNReal.ofReal (2 * (2 : ℝ) ^ (-(k.1 : ℝ) / α)) :=
          ediam_ball_le_ofReal _ _
        calc Metric.ediam (t N ⟨k, m⟩) ^ (s : ℝ)
            ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(k.1 : ℝ) / α)) ^ (s : ℝ) :=
              ENNReal.rpow_le_rpow h1 (NNReal.coe_nonneg s)
          _ = ENNReal.ofReal ((2 * (2 : ℝ) ^ (-(k.1 : ℝ) / α)) ^ (s : ℝ)) :=
              (ENNReal.ofReal_rpow_of_nonneg (by positivity) (NNReal.coe_nonneg s))
      calc (∑' m : {m : ℤ // m ∈ B k.1}, Metric.ediam (t N ⟨k, m⟩) ^ (s : ℝ))
          ≤ ∑' _m : {m : ℤ // m ∈ B k.1},
              ENNReal.ofReal ((2 * (2 : ℝ) ^ (-(k.1 : ℝ) / α)) ^ (s : ℝ)) :=
            ENNReal.tsum_le_tsum hterm
        _ = ((B k.1).card : ℝ≥0∞) *
              ENNReal.ofReal ((2 * (2 : ℝ) ^ (-(k.1 : ℝ) / α)) ^ (s : ℝ)) := by
            rw [ENNReal.tsum_const, ENat.card_eq_coe_fintype_card, Fintype.card_coe,
              ENat.toENNReal_coe]
        _ = ENNReal.ofReal (((B k.1).card : ℝ) *
              (2 * (2 : ℝ) ^ (-(k.1 : ℝ) / α)) ^ (s : ℝ)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (C * q ^ k.1) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hcard : ((B k.1).card : ℝ) ≤ ((2 * M + 3 : ℕ) : ℝ) * (2 : ℝ) ^ k.1 := by
              have hci : (B k.1).card = 2 * (M + 1) * 2 ^ k.1 + 1 := by
                simp only [B, Int.card_Icc]
                have heq : (M + 1 : ℤ) * 2 ^ k.1 + 1 - -((M + 1 : ℤ) * 2 ^ k.1) =
                    ((2 * (M + 1) * 2 ^ k.1 + 1 : ℕ) : ℤ) := by
                  push_cast; ring
                rw [heq, Int.toNat_natCast]
              rw [hci]
              have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ k.1 := one_le_pow₀ (by norm_num)
              push_cast
              nlinarith
            have hrpow : (2 * (2 : ℝ) ^ (-(k.1 : ℝ) / α)) ^ (s : ℝ) =
                (2 : ℝ) ^ (s : ℝ) * ((2 : ℝ) ^ (-(s : ℝ) / α)) ^ k.1 := by
              rw [Real.mul_rpow (by norm_num) (by positivity),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ _),
                ← Real.rpow_mul (by norm_num)]
              congr 2; ring
            have hqpow : (2 : ℝ) ^ k.1 * ((2 : ℝ) ^ (-(s : ℝ) / α)) ^ k.1 = q ^ k.1 := by
              rw [← mul_pow]
              congr 1
              calc (2 : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / α)
                  = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(s : ℝ) / α) := by norm_num
                _ = (2 : ℝ) ^ (1 + -(s : ℝ) / α) :=
                    (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
                _ = q := by simp only [q]; congr 1; ring
            calc ((B k.1).card : ℝ) * (2 * (2 : ℝ) ^ (-(k.1 : ℝ) / α)) ^ (s : ℝ)
                ≤ ((2 * M + 3 : ℕ) : ℝ) * (2 : ℝ) ^ k.1 *
                    ((2 : ℝ) ^ (s : ℝ) * ((2 : ℝ) ^ (-(s : ℝ) / α)) ^ k.1) := by
                  rw [← hrpow]
                  gcongr
              _ = C * ((2 : ℝ) ^ k.1 * ((2 : ℝ) ^ (-(s : ℝ) / α)) ^ k.1) := by
                  simp [C]; ring
              _ = C * q ^ k.1 := by rw [hqpow]
    calc (∑' k : {k : ℕ // N ≤ k},
            ∑' m : {m : ℤ // m ∈ B k.1}, Metric.ediam (t N ⟨k, m⟩) ^ (s : ℝ))
        ≤ ∑' k : {k : ℕ // N ≤ k}, ENNReal.ofReal (C * q ^ k.1) :=
          ENNReal.tsum_le_tsum hinner
      _ = ∑' j : ℕ, ENNReal.ofReal (C * q ^ (N + j)) := by
          let e : ℕ ≃ {k : ℕ // N ≤ k} :=
            { toFun := fun j => ⟨N + j, Nat.le_add_right N j⟩
              invFun := fun k => k.1 - N
              left_inv := fun j => Nat.add_sub_cancel_left N j
              right_inv := fun k => Subtype.ext (Nat.add_sub_of_le k.2) }
          exact (e.tsum_eq (fun k => ENNReal.ofReal (C * q ^ k.1))).symm
      _ = ENNReal.ofReal (∑' j : ℕ, C * q ^ (N + j)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)]
          exact ((summable_geometric_of_lt_one hq0 hq1).mul_left (C * q ^ N)).congr fun j => by
            rw [pow_add]; ring
      _ = ENNReal.ofReal (C * (1 - q)⁻¹ * q ^ N) := by
          congr 1
          have : (fun j : ℕ => C * q ^ (N + j)) = fun j : ℕ => (C * q ^ N) * q ^ j := by
            funext j; rw [pow_add]; ring
          rw [this, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; ring
  have hlim_zero : Tendsto (fun N : ℕ => ENNReal.ofReal (C * (1 - q)⁻¹ * q ^ N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => C * (1 - q)⁻¹ * q ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (C * (1 - q)⁻¹)
    have h2 : Tendsto (fun N : ℕ => ENNReal.ofReal (C * (1 - q)⁻¹ * q ^ N)) atTop
        (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    simpa using h2
  have hliminf_le : liminf (fun N : ℕ => ∑' p : ι N, Metric.ediam (t N p) ^ (s : ℝ)) atTop ≤ 0 := by
    calc liminf (fun N : ℕ => ∑' p : ι N, Metric.ediam (t N p) ^ (s : ℝ)) atTop
        ≤ liminf (fun N : ℕ => ENNReal.ofReal (C * (1 - q)⁻¹ * q ^ N)) atTop :=
          liminf_le_liminf (Eventually.of_forall hsum_bound)
      _ = 0 := hlim_zero.liminf_eq
  exact le_antisymm (hle.trans hliminf_le) bot_le

private lemma dimH_falconerSet_le {a : ℝ≥0∞} (ha : a ∈ Ioo (0 : ℝ≥0∞) 1) :
    dimH (falconerSet a.toReal) ≤ a := by
  have hα_pos : 0 < a.toReal := ENNReal.toReal_pos ha.1.ne' (ha.2.trans_le le_top).ne
  have ha_eq : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal (ha.2.trans_le le_top).ne
  have hcov : falconerSet a.toReal ⊆ ⋃ M : ℕ, falconerSet a.toReal ∩ Icc (-(M : ℝ)) M := by
    intro x hx
    obtain ⟨M, hM⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨M, hx, abs_le.mp hM⟩
  refine (dimH_mono hcov).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun M => ?_
  rw [dimH_eq_iInf]
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hab, hbinf⟩ := exists_between hlt
  have hb_ne_top : b ≠ ⊤ := hbinf.ne_top
  lift b to ℝ≥0 using hb_ne_top
  have hαb : a.toReal < (b : ℝ) := by
    rw [← ha_eq] at hab
    exact (ENNReal.ofReal_lt_coe_iff hα_pos.le).mp hab
  have hzero : μH[(b : ℝ)] (falconerSet a.toReal ∩ Icc (-(M : ℝ)) M) = 0 :=
    hausdorffMeasure_falconer_inter_Icc hα_pos M hαb
  have hle : ⨅ (d : ℝ≥0) (_ : μH[(d : ℝ)] (falconerSet a.toReal ∩ Icc (-(M : ℝ)) M) = 0),
      (d : ℝ≥0∞) ≤ (b : ℝ≥0∞) :=
    iInf₂_le b hzero
  exact not_lt_of_ge hle hbinf

/- Part 2: Rational function derivative & finite bad set -/

private noncomputable def wronskian (p q : ℝ[X]) : ℝ[X] :=
  p.derivative * q - p * q.derivative

private lemma hasDerivAt_rat {p q : ℝ[X]} {x : ℝ} (hqx : q.eval x ≠ 0) :
    HasDerivAt (fun t => p.eval t / q.eval t) ((wronskian p q).eval x / (q.eval x) ^ 2) x := by
  have hd := (p.hasDerivAt x).div (q.hasDerivAt x) hqx
  have hw : (wronskian p q).eval x =
      p.derivative.eval x * q.eval x - p.eval x * q.derivative.eval x := by
    simp [wronskian, Polynomial.eval_sub, Polynomial.eval_mul]
  rw [hw]
  exact hd

private lemma deriv_rat {p q : ℝ[X]} {x : ℝ} (hqx : q.eval x ≠ 0) :
    deriv (fun t => p.eval t / q.eval t) x = (wronskian p q).eval x / (q.eval x) ^ 2 :=
  (hasDerivAt_rat hqx).deriv

private lemma wronskian_ne_zero {p q : ℝ[X]} (hq : q ≠ 0) (hnc : ∀ c : ℝ, p ≠ Polynomial.C c * q) :
    wronskian p q ≠ 0 := by
  classical
  intro hw
  have hbd : ∃ R : ℝ, ∀ x : ℝ, R < x → q.eval x ≠ 0 := by
    by_cases hne : q.roots.toFinset.Nonempty
    · refine ⟨q.roots.toFinset.max' hne, fun x hx hqx => ?_⟩
      have hmem : x ∈ q.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
        exact hqx
      exact not_lt_of_ge (Finset.le_max' _ _ hmem) hx
    · refine ⟨0, fun x _ hqx => ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hmem : x ∈ q.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
        exact hqx
      rw [hne] at hmem
      exact (Finset.notMem_empty x hmem)
  obtain ⟨R, hR⟩ := hbd
  let f : ℝ → ℝ := fun x => p.eval x / q.eval x
  have hderiv : ∀ x ∈ Ioi R, HasDerivAt f 0 x := by
    intro x hx
    have hqx : q.eval x ≠ 0 := hR x hx
    have hd := hasDerivAt_rat (p := p) (q := q) hqx
    have hnum : (wronskian p q).eval x = 0 := by rw [hw]; simp
    simpa [f, hnum] using hd
  let c : ℝ := f (R + 1)
  have hconst : ∀ x ∈ Ioi R, (p - Polynomial.C c * q).eval x = 0 := by
    intro x hx
    have hfx : f x = c := by
      by_cases heq : x = R + 1
      · simp [c, heq]
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hcont : ContinuousOn f (Icc x (R + 1)) := fun z hz =>
          (hderiv z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ f (Ioo x (R + 1)) := fun z hz =>
          (hderiv z (hx.trans hz.1)).differentiableAt.differentiableWithinAt
        obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
        rw [(hderiv z (hx.trans hz.1)).deriv] at hslope
        have hne : (R + 1) - x ≠ 0 := by linarith
        have := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
        linarith
      · have hcont : ContinuousOn f (Icc (R + 1) x) := fun z hz =>
          (hderiv z (lt_of_lt_of_le (show R < R + 1 by linarith) hz.1)).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ f (Ioo (R + 1) x) := fun z hz =>
          (hderiv z (lt_trans (show R < R + 1 by linarith) hz.1)).differentiableAt.differentiableWithinAt
        obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope f hgt hcont hdiff
        rw [(hderiv z (lt_trans (show R < R + 1 by linarith) hz.1)).deriv] at hslope
        have hne : x - (R + 1) ≠ 0 := by linarith
        have := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
        linarith
    have hqx : q.eval x ≠ 0 := hR x hx
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    have := (div_eq_iff hqx).mp hfx
    linarith
  have hpoly : p - Polynomial.C c * q = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioi_infinite R).mono fun x hx => hconst x hx)
  exact hnc c (sub_eq_zero.mp hpoly)

private noncomputable def badSet (p q : ℝ[X]) : Finset ℝ := by
  classical exact q.roots.toFinset ∪ (wronskian p q).roots.toFinset

private lemma notMem_badSet {p q : ℝ[X]} (hq : q ≠ 0) (hnc : ∀ c : ℝ, p ≠ Polynomial.C c * q)
    {x : ℝ} (hx : x ∉ badSet p q) :
    q.eval x ≠ 0 ∧ (wronskian p q).eval x ≠ 0 := by
  classical
  simp only [badSet, Finset.mem_union, Multiset.mem_toFinset, not_or] at hx
  exact ⟨fun h => hx.1 ((Polynomial.mem_roots hq).mpr h),
    fun h => hx.2 ((Polynomial.mem_roots (wronskian_ne_zero hq hnc)).mpr h)⟩

/- Part 3: Shrinking an interval to avoid a finite set -/

private lemma exists_subinterval_avoid_finset_aux :
    ∀ n : ℕ, ∀ (S : Finset ℝ), S.card ≤ n → ∀ {u v : ℝ}, u < v →
      ∃ u' v' : ℝ, u < u' ∧ u' < v' ∧ v' < v ∧
        (∀ x ∈ Icc u' v', x ∉ S) ∧
        (v - u) / (2 * ((n : ℝ) + 1)) ≤ v' - u'
  | 0, S, hcard, u, v, huv => by
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      refine ⟨u + (v - u) / 4, v - (v - u) / 4, by linarith, by linarith, by linarith,
        fun _ _ => by simp [hS], by push_cast; linarith⟩
  | n + 1, S, hcard, u, v, huv => by
      classical
      let T : Finset ℝ := S.filter (fun x => u < x ∧ x < v)
      by_cases hT : T.Nonempty
      · let x₀ : ℝ := T.min' hT
        have hx₀T : x₀ ∈ T := Finset.min'_mem T hT
        have hx₀S : x₀ ∈ S := (Finset.mem_filter.mp hx₀T).1
        have hux₀ : u < x₀ := (Finset.mem_filter.mp hx₀T).2.1
        have hx₀v : x₀ < v := (Finset.mem_filter.mp hx₀T).2.2
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        by_cases hleft : (v - u) / ((n : ℝ) + 2) ≤ x₀ - u
        · refine ⟨u + (x₀ - u) / 4, x₀ - (x₀ - u) / 4,
            by linarith, by linarith, by linarith, ?_, ?_⟩
          · intro x hx hxS
            have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, by linarith [hx.1], by linarith [hx.2]⟩
            exact not_lt_of_ge (Finset.min'_le T x hxT) (by linarith [hx.2])
          · have hden : (v - u) / (2 * (((n + 1 : ℕ) : ℝ) + 1)) =
                ((v - u) / ((n : ℝ) + 2)) / 2 := by
              push_cast; field_simp; ring
            rw [hden]; linarith
        · push Not at hleft
          have hright : ((n : ℝ) + 1) * (v - u) / ((n : ℝ) + 2) ≤ v - x₀ := by
            have : (v - u) - (v - u) / ((n : ℝ) + 2) =
                ((n : ℝ) + 1) * (v - u) / ((n : ℝ) + 2) := by
              field_simp; ring
            linarith
          have hcard' : (S.erase x₀).card ≤ n := by
            rw [Finset.card_erase_of_mem hx₀S]; omega
          obtain ⟨u', v', hu', huv', hv', hdisj, hlen⟩ :=
            exists_subinterval_avoid_finset_aux n (S.erase x₀) hcard' hx₀v
          refine ⟨u', v', by linarith, huv', hv', ?_, ?_⟩
          · intro x hx hxS
            have hne : x ≠ x₀ := by linarith [hx.1]
            exact hdisj x hx (Finset.mem_erase.mpr ⟨hne, hxS⟩)
          · have : (v - u) / (2 * (((n + 1 : ℕ) : ℝ) + 1)) ≤ (v - x₀) / (2 * ((n : ℝ) + 1)) := by
              have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
              push_cast
              calc (v - u) / (2 * ((n : ℝ) + 1 + 1))
                  = (((n : ℝ) + 1) * (v - u) / ((n : ℝ) + 2)) / (2 * ((n : ℝ) + 1)) := by
                    field_simp; ring
                _ ≤ (v - x₀) / (2 * ((n : ℝ) + 1)) := by gcongr
            exact this.trans hlen
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        refine ⟨u + (v - u) / 4, v - (v - u) / 4, by linarith, by linarith, by linarith, ?_, ?_⟩
        · intro x hx hxS
          have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, by linarith [hx.1], by linarith [hx.2]⟩
          rw [hT] at hxT
          exact Finset.notMem_empty x hxT
        · push_cast
          have hden : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1 + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have : (v - u) / (2 * ((n : ℝ) + 1 + 1)) ≤ (v - u) / 2 := by gcongr
          linarith

private lemma exists_subinterval_avoid_finset (S : Finset ℝ) {u v : ℝ} (huv : u < v) :
    ∃ u' v' : ℝ, u < u' ∧ u' < v' ∧ v' < v ∧
      (∀ x ∈ Icc u' v', x ∉ S) ∧
      (v - u) / (2 * ((S.card : ℝ) + 1)) ≤ v' - u' :=
  exists_subinterval_avoid_finset_aux S.card S le_rfl huv

/- Part 4: Classical Finset filter helpers & derivative bounds -/

private noncomputable def filterHit (I : Finset ℝ) (ε : ℝ) (U : Set ℝ) : Finset ℝ := by
  classical exact I.filter fun u => (Icc u (u + ε) ∩ U).Nonempty

private lemma mem_filterHit {I : Finset ℝ} {ε : ℝ} {U : Set ℝ} {u : ℝ} :
    u ∈ filterHit I ε U ↔ u ∈ I ∧ (Icc u (u + ε) ∩ U).Nonempty := by
  classical simp [filterHit]

private lemma filterHit_subset (I : Finset ℝ) (ε : ℝ) (U : Set ℝ) :
    filterHit I ε U ⊆ I :=
  fun _ h => (mem_filterHit.mp h).1

private noncomputable def filterSub (I : Finset ℝ) (ε u ε₀ : ℝ) : Finset ℝ := by
  classical exact I.filter fun v => Icc v (v + ε) ⊆ Icc u (u + ε₀)

private lemma mem_filterSub {I : Finset ℝ} {ε u ε₀ v : ℝ} :
    v ∈ filterSub I ε u ε₀ ↔ v ∈ I ∧ Icc v (v + ε) ⊆ Icc u (u + ε₀) := by
  classical simp [filterSub]

private noncomputable def filterIn (I : Finset ℝ) (ε u ε₀ : ℝ) (U : Set ℝ) : Finset ℝ := by
  classical exact I.filter fun v => Icc v (v + ε) ⊆ Icc u (u + ε₀) ∧ (Icc v (v + ε) ∩ U).Nonempty

private lemma mem_filterIn {I : Finset ℝ} {ε u ε₀ : ℝ} {U : Set ℝ} {v : ℝ} :
    v ∈ filterIn I ε u ε₀ U ↔
      v ∈ I ∧ Icc v (v + ε) ⊆ Icc u (u + ε₀) ∧ (Icc v (v + ε) ∩ U).Nonempty := by
  classical simp [filterIn]

private noncomputable def absDerivOn (p q : ℝ[X]) (x : ℝ) : ℝ :=
  |(wronskian p q).eval x / (q.eval x) ^ 2|

private lemma continuousOn_absDerivOn {p q : ℝ[X]} (hq : q ≠ 0)
    (hnc : ∀ c : ℝ, p ≠ Polynomial.C c * q) {K : Set ℝ} (hK : ∀ x ∈ K, x ∉ badSet p q) :
    ContinuousOn (absDerivOn p q) K := by
  have hcont : ContinuousOn (fun x => (wronskian p q).eval x / (q.eval x) ^ 2) K :=
    (wronskian p q).continuous.continuousOn.div
      ((q.continuous.pow 2).continuousOn)
      (fun x hx => pow_ne_zero 2 (notMem_badSet hq hnc (hK x hx)).1)
  exact hcont.abs

private lemma exists_deriv_bounds {p q : ℝ[X]} (hq : q ≠ 0)
    (hnc : ∀ c : ℝ, p ≠ Polynomial.C c * q)
    {K : Set ℝ} (hKc : IsCompact K) (hKne : K.Nonempty) (hK : ∀ x ∈ K, x ∉ badSet p q) :
    ∃ m L : ℝ, 0 < m ∧ m ≤ L ∧
      ∀ x ∈ K, m ≤ absDerivOn p q x ∧ absDerivOn p q x ≤ L := by
  have hcont := continuousOn_absDerivOn hq hnc hK
  obtain ⟨xmin, hxminK, hxmin⟩ := hKc.exists_isMinOn hKne hcont
  obtain ⟨xmax, hxmaxK, hxmax⟩ := hKc.exists_isMaxOn hKne hcont
  have hm_pos : 0 < absDerivOn p q xmin := by
    have ⟨hqx, hwx⟩ := notMem_badSet hq hnc (hK xmin hxminK)
    exact abs_pos.mpr (div_ne_zero hwx (pow_ne_zero 2 hqx))
  exact ⟨absDerivOn p q xmin, absDerivOn p q xmax, hm_pos, hxmin hxmaxK,
    fun x hx => ⟨hxmin hx, hxmax hx⟩⟩

private lemma mvt_bilipschitz {p q : ℝ[X]} (hq : q ≠ 0)
    (hnc : ∀ c : ℝ, p ≠ Polynomial.C c * q)
    {l r m L : ℝ} (havoid : ∀ x ∈ Icc l r, x ∉ badSet p q)
    (hbd : ∀ x ∈ Icc l r, m ≤ absDerivOn p q x ∧ absDerivOn p q x ≤ L) :
    ∀ x ∈ Icc l r, ∀ y ∈ Icc l r,
      m * |x - y| ≤ |p.eval x / q.eval x - p.eval y / q.eval y| ∧
      |p.eval x / q.eval x - p.eval y / q.eval y| ≤ L * |x - y| := by
  let f : ℝ → ℝ := fun t => p.eval t / q.eval t
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy; simp
  have haux : ∀ a b : ℝ, a ∈ Icc l r → b ∈ Icc l r → a < b →
      m * (b - a) ≤ |f b - f a| ∧ |f b - f a| ≤ L * (b - a) := by
    intro a b ha hb hab
    have hcont : ContinuousOn f (Icc a b) := fun z hz =>
      (hasDerivAt_rat (notMem_badSet hq hnc (havoid z ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩)).1).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Ioo a b) := fun z hz =>
      (hasDerivAt_rat (notMem_badSet hq hnc (havoid z ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩)).1).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hab hcont hdiff
    have hcI : c ∈ Icc l r := ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
    have hdc : |deriv f c| = absDerivOn p q c := by
      rw [deriv_rat (notMem_badSet hq hnc (havoid c hcI)).1]; rfl
    have hab_pos : 0 < b - a := sub_pos.mpr hab
    have hfeq : |f b - f a| = absDerivOn p q c * (b - a) := by
      rw [← hdc, hslope, abs_div, abs_of_pos hab_pos, div_mul_cancel₀ _ hab_pos.ne']
    rw [hfeq]
    exact ⟨mul_le_mul_of_nonneg_right (hbd c hcI).1 hab_pos.le,
      mul_le_mul_of_nonneg_right (hbd c hcI).2 hab_pos.le⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have := haux x y hx hy hlt
    rw [show |x - y| = y - x by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)],
      show |p.eval x / q.eval x - p.eval y / q.eval y| = |f y - f x| by exact abs_sub_comm _ _]
    exact this
  · have := haux y x hy hx hgt
    rw [show |x - y| = x - y by rw [abs_of_pos (sub_pos.mpr hgt)]]
    exact this

/- Part 5: One-step lookahead Cantor construction -/

private lemma choose_scale {α s η L Δ C_mass : ℝ} (Nj : ℕ)
    (hα0 : 0 < α) (hα1 : α < 1) (hsα : s < α)
    (hη : 0 < η) (hΔ : 0 < Δ) :
    ∃ K : ℕ,
      Nj ≤ K ∧
      (2 : ℝ) ^ (-(K : ℝ) / α) ≤ (2 : ℝ) ^ (-(K : ℝ)) / 8 ∧
      8 ≤ η * (2 : ℝ) ^ K ∧
      (2 : ℝ) ^ (-(K : ℝ)) / (2 * L) ≤ Δ / 2 ∧
      C_mass * (2 : ℝ) ^ (-(K : ℝ) * (1 - s / α)) ≤ 1 := by
  have h1 : ∀ᶠ K : ℕ in atTop, Nj ≤ K := eventually_ge_atTop Nj
  have h2 : ∀ᶠ K : ℕ in atTop, (2 : ℝ) ^ (-(K : ℝ) / α) ≤ (2 : ℝ) ^ (-(K : ℝ)) / 8 := by
    have hexp : 0 < 1 / α - 1 := sub_pos.mpr ((one_lt_div hα0).mpr hα1)
    have ht : Tendsto (fun K : ℕ => (2 : ℝ) ^ ((K : ℝ) * (1 / α - 1))) atTop atTop :=
      tendsto_two_rpow_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hexp)
    refine (ht.eventually_ge_atTop 8).mono fun K hK => ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℝ) / α) := by positivity
    have heq : (2 : ℝ) ^ (-(K : ℝ)) / (2 : ℝ) ^ (-(K : ℝ) / α) =
        (2 : ℝ) ^ ((K : ℝ) * (1 / α - 1)) := by
      rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; field_simp; ring
    rw [← heq] at hK
    have := (le_div_iff₀ hpos).mp hK
    linarith
  have h3 : ∀ᶠ K : ℕ in atTop, 8 ≤ η * (2 : ℝ) ^ K :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hη).eventually_ge_atTop 8
  have h4 : ∀ᶠ K : ℕ in atTop, (2 : ℝ) ^ (-(K : ℝ)) / (2 * L) ≤ Δ / 2 := by
    have ht : Tendsto (fun K : ℕ => (2 : ℝ) ^ (-(K : ℝ))) atTop (𝓝 0) :=
      tendsto_two_rpow_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have ht' : Tendsto (fun K : ℕ => (2 : ℝ) ^ (-(K : ℝ)) / (2 * L)) atTop (𝓝 0) := by
      simpa using ht.div_const (2 * L)
    exact ht'.eventually_le_const (by linarith)
  have h5 : ∀ᶠ K : ℕ in atTop, C_mass * (2 : ℝ) ^ (-(K : ℝ) * (1 - s / α)) ≤ 1 := by
    have hexp : 0 < 1 - s / α := sub_pos.mpr ((div_lt_one hα0).mpr hsα)
    have hbot : Tendsto (fun K : ℕ => -(K : ℝ) * (1 - s / α)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_mul_const hexp
    have ht : Tendsto (fun K : ℕ => C_mass * (2 : ℝ) ^ (-(K : ℝ) * (1 - s / α))) atTop (𝓝 0) := by
      simpa using (tendsto_two_rpow_atBot.comp hbot).const_mul C_mass
    exact ht.eventually_le_const zero_lt_one
  exact (h1.and (h2.and (h3.and (h4.and h5)))).exists

private structure CState (p q : ℕ → ℝ[X]) (j : ℕ) where
  I : Finset ℝ
  hI_ne : I.Nonempty
  ε : ℝ
  hε : 0 < ε
  Δ : ℝ
  hΔ : 0 < Δ
  hεΔ : ε ≤ Δ
  hsep : ∀ u ∈ I, ∀ v ∈ I, u ≠ v →
    ∀ x ∈ Icc u (u + ε), ∀ y ∈ Icc v (v + ε), Δ ≤ |x - y|
  m : ℝ
  L : ℝ
  hm : 0 < m
  hmL : m ≤ L
  havoid : ∀ u ∈ I, ∀ x ∈ Icc u (u + ε), x ∉ badSet (p (Nat.unpair j).1) (q (Nat.unpair j).1)
  hbd : ∀ u ∈ I, ∀ x ∈ Icc u (u + ε),
    m ≤ absDerivOn (p (Nat.unpair j).1) (q (Nat.unpair j).1) x ∧
    absDerivOn (p (Nat.unpair j).1) (q (Nat.unpair j).1) x ≤ L

private structure CStep (p q : ℕ → ℝ[X]) (α s : ℝ) (j : ℕ)
    (st : CState p q j) (st' : CState p q (j + 1)) where
  b : ℕ
  hb : 2 ≤ b
  hcard : st'.I.card = st.I.card * b
  hΔ_half : st'.Δ ≤ st.Δ / 2
  hparent : ∀ v ∈ st'.I, ∃ u ∈ st.I, Icc v (v + st'.ε) ⊆ Icc u (u + st.ε)
  hfiber : ∀ u ∈ st.I, (filterSub st'.I st'.ε u st.ε).card = b
  hcover : ∀ v ∈ st'.I, ∀ x ∈ Icc v (v + st'.ε),
    (p (Nat.unpair j).1).eval x / (q (Nat.unpair j).1).eval x ∈
      ⋃ k ≥ (Nat.unpair j).2, ⋃ m : ℤ, dyadicBall α k m
  hbranch : ∀ u ∈ st.I, ∀ U : Set ℝ, Bornology.IsBounded U → st'.Δ ≤ Metric.diam U →
    ((filterIn st'.I st'.ε u st.ε U).card : ℝ) / (b : ℝ) ≤
      (64 * st.L * (((badSet (p (Nat.unpair (j + 1)).1) (q (Nat.unpair (j + 1)).1)).card : ℝ) + 1) /
        (st.m * st.ε)) * Metric.diam U
  hmass : ((st'.I.card : ℝ)⁻¹) *
    (64 * st'.L * (((badSet (p (Nat.unpair (j + 2)).1) (q (Nat.unpair (j + 2)).1)).card : ℝ) + 1) /
      (st'.m * st'.ε)) ^ s ≤ 1

private lemma exists_base_state (p q : ℕ → ℝ[X])
    (h : ∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ Polynomial.C c * q n) :
    Nonempty (CState p q 0) := by
  let n₀ := (Nat.unpair 0).1
  let B₀ := badSet (p n₀) (q n₀)
  let u₀ : ℝ := if hne : B₀.Nonempty then B₀.max' hne + 1 else 0
  have havoid : ∀ x ∈ Icc u₀ (u₀ + 1), x ∉ B₀ := by
    intro x hx hxB
    have hne : B₀.Nonempty := ⟨x, hxB⟩
    have hle : x ≤ B₀.max' hne := Finset.le_max' B₀ x hxB
    have : u₀ = B₀.max' hne + 1 := dif_pos hne
    linarith [hx.1]
  obtain ⟨m, L, hm, hmL, hbd⟩ := exists_deriv_bounds (h n₀).1 (h n₀).2
    isCompact_Icc ⟨u₀, le_rfl, by linarith⟩ havoid
  exact ⟨{
    I := {u₀}
    hI_ne := Finset.singleton_nonempty u₀
    ε := 1
    hε := by norm_num
    Δ := 1
    hΔ := by norm_num
    hεΔ := le_rfl
    hsep := fun u hu v hv hne => by
      simp only [Finset.mem_singleton] at hu hv
      exact (hne (hu.trans hv.symm)).elim
    m := m
    L := L
    hm := hm
    hmL := hmL
    havoid := fun u hu x hx => by
      simp only [Finset.mem_singleton] at hu; subst hu; exact havoid x hx
    hbd := fun u hu x hx => by
      simp only [Finset.mem_singleton] at hu; subst hu; exact hbd x hx
  }⟩

private lemma hmass_alg {cI η L α s L' m' cB cI' ε' : ℝ} {K : ℕ}
    (hcI : 0 < cI) (hη : 0 < η) (hL : 0 < L) (hL' : 0 < L') (hm' : 0 < m') (hcB : 0 ≤ cB)
    (hcI'_lb : cI * η * (2 : ℝ) ^ K / 8 ≤ cI')
    (hε'_eq : ε' = (2 : ℝ) ^ (-(K : ℝ) / α) / (2 * L))
    (hC_le : (8 / (cI * η)) * (64 * L' * (cB + 1) / m') ^ s * (2 * L) ^ s *
      (2 : ℝ) ^ (-(K : ℝ) * (1 - s / α)) ≤ 1) :
    cI'⁻¹ * (64 * L' * (cB + 1) / (m' * ε')) ^ s ≤ 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hinv : cI'⁻¹ ≤ (8 / (cI * η)) * (2 : ℝ) ^ (-(K : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    calc cI'⁻¹
        ≤ (cI * η * (2 : ℝ) ^ K / 8)⁻¹ := inv_anti₀ (by positivity) hcI'_lb
      _ = (8 / (cI * η)) * ((2 : ℝ) ^ K)⁻¹ := by field_simp
  have hε'_inv : ε'⁻¹ = (2 * L) * (2 : ℝ) ^ ((K : ℝ) / α) := by
    rw [hε'_eq, inv_div, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2; ring
  have hfactor : (64 * L' * (cB + 1) / (m' * ε')) ^ s =
      (64 * L' * (cB + 1) / m') ^ s * (2 * L) ^ s * (2 : ℝ) ^ ((K : ℝ) * (s / α)) := by
    rw [show 64 * L' * (cB + 1) / (m' * ε') =
        ((64 * L' * (cB + 1) / m') * (2 * L)) * (2 : ℝ) ^ ((K : ℝ) / α) by
      rw [show 64 * L' * (cB + 1) / (m' * ε') = (64 * L' * (cB + 1) / m') * ε'⁻¹ by ring,
        hε'_inv]; ring]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2; ring
  have h2eq : (2 : ℝ) ^ (-(K : ℝ)) * (2 : ℝ) ^ ((K : ℝ) * (s / α)) =
      (2 : ℝ) ^ (-(K : ℝ) * (1 - s / α)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  calc cI'⁻¹ * (64 * L' * (cB + 1) / (m' * ε')) ^ s
      ≤ ((8 / (cI * η)) * (2 : ℝ) ^ (-(K : ℝ))) *
          ((64 * L' * (cB + 1) / m') ^ s * (2 * L) ^ s * (2 : ℝ) ^ ((K : ℝ) * (s / α))) := by
        rw [hfactor]
        exact mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = ((8 / (cI * η)) * (64 * L' * (cB + 1) / m') ^ s * (2 * L) ^ s) *
          ((2 : ℝ) ^ (-(K : ℝ)) * (2 : ℝ) ^ ((K : ℝ) * (s / α))) := by ring
    _ = (8 / (cI * η)) * (64 * L' * (cB + 1) / m') ^ s * (2 * L) ^ s *
          (2 : ℝ) ^ (-(K : ℝ) * (1 - s / α)) := by rw [h2eq]
    _ ≤ 1 := hC_le

private lemma exists_step_state (p q : ℕ → ℝ[X])
    (h : ∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ Polynomial.C c * q n)
    {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsα : s < α)
    (j : ℕ) (st : CState p q j) :
    ∃ st' : CState p q (j + 1), Nonempty (CStep p q α s j st st') := by
  classical
  let nj := (Nat.unpair j).1
  let Nj := (Nat.unpair j).2
  let nj1 := (Nat.unpair (j + 1)).1
  let nj2 := (Nat.unpair (j + 2)).1
  let fj : ℝ → ℝ := fun x => (p nj).eval x / (q nj).eval x
  let B1 := badSet (p nj1) (q nj1)
  let B2 := badSet (p nj2) (q nj2)
  have hsub_exists : ∀ u : ℝ,
      ∃ l r : ℝ, u < l ∧ l < r ∧ r < u + st.ε ∧
        (∀ x ∈ Icc l r, x ∉ B1) ∧
        st.ε / (2 * ((B1.card : ℝ) + 1)) ≤ r - l := by
    intro u
    obtain ⟨l, r, hl, hlr, hr, hdisj, hlen⟩ :=
      exists_subinterval_avoid_finset B1 (show u < u + st.ε by linarith [st.hε])
    exact ⟨l, r, hl, hlr, hr, hdisj, by simpa using hlen⟩
  choose l r hl hlr hr hdisj1 hlen1 using hsub_exists
  let K' : Set ℝ := ⋃ u ∈ st.I, Icc (l u) (r u)
  have hK'c : IsCompact K' := st.I.isCompact_biUnion fun u _ => isCompact_Icc
  have hK'ne : K'.Nonempty := by
    obtain ⟨u, hu⟩ := st.hI_ne
    exact ⟨l u, mem_biUnion hu ⟨le_rfl, (hlr u).le⟩⟩
  have hK'disj : ∀ x ∈ K', x ∉ B1 := by
    intro x hx
    obtain ⟨u, _, hxu⟩ := mem_iUnion₂.mp hx
    exact hdisj1 u x hxu
  obtain ⟨m', L', hm', hm'L', hbd'⟩ := exists_deriv_bounds (h nj1).1 (h nj1).2 hK'c hK'ne hK'disj
  let η : ℝ := st.m * st.ε / (2 * ((B1.card : ℝ) + 1))
  have hη_pos : 0 < η := by positivity [st.hm, st.hε]
  let C_mass : ℝ := (8 / ((st.I.card : ℝ) * η)) *
    (64 * L' * ((B2.card : ℝ) + 1) / m') ^ s * (2 * st.L) ^ s
  have hL_pos : 0 < st.L := st.hm.trans_le st.hmL
  obtain ⟨K, hKN, hρδ, hηK, hΔ_le, hC_le⟩ :=
    choose_scale (L := st.L) (C_mass := C_mass) Nj hα0 hα1 hsα hη_pos st.hΔ
  let ρ : ℝ := (2 : ℝ) ^ (-(K : ℝ) / α)
  let δ : ℝ := (2 : ℝ) ^ (-(K : ℝ))
  have hρ_pos : 0 < ρ := by positivity
  have hδ_pos : 0 < δ := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hδ_eq : δ = 1 / (2 : ℝ) ^ K := by
    simp [δ, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  have hδ_mul : δ * (2 : ℝ) ^ K = 1 := by
    rw [hδ_eq, one_div_mul_cancel h2pos.ne']
  have hρ_le_δ : ρ ≤ δ := by linarith
  let b : ℕ := Nat.floor (η * (2 : ℝ) ^ K / 4)
  have hb2 : 2 ≤ b := Nat.le_floor (by norm_num; linarith)
  have hb_lower : η * (2 : ℝ) ^ K / 8 ≤ (b : ℝ) := by
    have hfl : η * (2 : ℝ) ^ K / 4 - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hb_upper : (b : ℝ) ≤ η * (2 : ℝ) ^ K / 4 := Nat.floor_le (by positivity)
  let ε' : ℝ := ρ / (2 * st.L)
  let Δ' : ℝ := δ / (2 * st.L)
  have hε'_pos : 0 < ε' := by positivity
  have hΔ'_pos : 0 < Δ' := by positivity
  have hε'Δ' : ε' ≤ Δ' := div_le_div_of_nonneg_right hρ_le_δ (by positivity)
  let m0 (u : ℝ) : ℤ := ⌈min (fj (l u)) (fj (r u)) * (2 : ℝ) ^ K⌉ + 1
  let mid (u : ℝ) (t : ℕ) : ℝ := ((m0 u + (t : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ K
  have hchild_exists : ∀ (u : ℝ), u ∈ st.I → ∀ (t : ℕ), t < b →
      ∃ w : ℝ, Icc w (w + ε') ⊆ Icc (l u) (r u) ∧ fj w = mid u t := by
    intro u hu t ht
    have hsub_u : Icc (l u) (r u) ⊆ Icc u (u + st.ε) :=
      fun x hx => ⟨(hl u).le.trans hx.1, hx.2.trans (hr u).le⟩
    have hmvt := mvt_bilipschitz (h nj).1 (h nj).2
      (fun x hx => st.havoid u hu x (hsub_u hx))
      (fun x hx => st.hbd u hu x (hsub_u hx))
    have hlen_img : η ≤ |fj (r u) - fj (l u)| := by
      have h1 := (hmvt (r u) ⟨(hlr u).le, le_rfl⟩ (l u) ⟨le_rfl, (hlr u).le⟩).1
      rw [abs_of_pos (sub_pos.mpr (hlr u))] at h1
      calc η = st.m * (st.ε / (2 * ((B1.card : ℝ) + 1))) := by simp [η]; ring
        _ ≤ st.m * (r u - l u) := mul_le_mul_of_nonneg_left (hlen1 u) st.hm.le
        _ ≤ |fj (r u) - fj (l u)| := h1
    set A := min (fj (l u)) (fj (r u))
    set B := max (fj (l u)) (fj (r u))
    have hBA : η ≤ B - A := by
      have : B - A = |fj (r u) - fj (l u)| := by
        rcases le_total (fj (l u)) (fj (r u)) with hle | hle
        · simp [A, B, min_eq_left hle, max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        · simp [A, B, min_eq_right hle, max_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    have hmid_lo : A + 7 * ρ ≤ mid u t := by
      have hceil : A * (2 : ℝ) ^ K ≤ (⌈A * (2 : ℝ) ^ K⌉ : ℝ) := Int.le_ceil _
      have h1 : A + δ ≤ mid u t := by
        simp only [mid, m0, Int.cast_add, Int.cast_one, Int.cast_natCast]
        rw [le_div_iff₀ h2pos]
        have : (A + δ) * (2 : ℝ) ^ K = A * (2 : ℝ) ^ K + 1 := by rw [add_mul, hδ_mul]
        linarith [Nat.cast_nonneg (α := ℝ) t]
      linarith
    have hmid_hi : mid u t + 7 * ρ ≤ B := by
      have hceil : (⌈A * (2 : ℝ) ^ K⌉ : ℝ) < A * (2 : ℝ) ^ K + 1 := Int.ceil_lt_add_one _
      have ht_le : (t : ℝ) ≤ η * (2 : ℝ) ^ K / 4 :=
        (show (t : ℝ) ≤ (b : ℝ) by exact_mod_cast ht.le).trans hb_upper
      have hδ_le_η : δ ≤ η / 8 := by
        have : δ * (2 : ℝ) ^ K ≤ (η / 8) * (2 : ℝ) ^ K := by rw [hδ_mul]; linarith
        exact le_of_mul_le_mul_right this h2pos
      have h1 : mid u t ≤ A + η / 4 + 2 * δ := by
        simp only [mid, m0, Int.cast_add, Int.cast_one, Int.cast_natCast]
        rw [div_le_iff₀ h2pos]
        have : (A + η / 4 + 2 * δ) * (2 : ℝ) ^ K = A * (2 : ℝ) ^ K + η * (2 : ℝ) ^ K / 4 + 2 := by
          have : 2 * δ * (2 : ℝ) ^ K = 2 := by rw [mul_assoc, hδ_mul, mul_one]
          linarith
        linarith
      linarith
    have hcont : ContinuousOn fj (Icc (l u) (r u)) := fun x hx =>
      (hasDerivAt_rat (notMem_badSet (h nj).1 (h nj).2 (st.havoid u hu x (hsub_u hx))).1).continuousAt.continuousWithinAt
    have hmid_mem : mid u t ∈ fj '' Icc (l u) (r u) := by
      rcases le_total (fj (l u)) (fj (r u)) with hle | hle
      · have hA : A = fj (l u) := min_eq_left hle
        have hB : B = fj (r u) := max_eq_right hle
        exact intermediate_value_Icc (hlr u).le hcont ⟨by linarith, by linarith⟩
      · have hA : A = fj (r u) := min_eq_right hle
        have hB : B = fj (l u) := max_eq_left hle
        exact intermediate_value_Icc' (hlr u).le hcont ⟨by linarith, by linarith⟩
    obtain ⟨w, hwI, hfw⟩ := hmid_mem
    have hdist_r : 7 * ρ ≤ |fj (r u) - fj w| := by
      rw [hfw]
      rcases le_total (fj (l u)) (fj (r u)) with hle | hle
      · have hB : B = fj (r u) := max_eq_right hle
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hA : A = fj (r u) := min_eq_right hle
        rw [abs_of_nonpos (by linarith)]; linarith
    have hr_gap : 7 * ρ / st.L ≤ r u - w := by
      have h1 : |fj (r u) - fj w| ≤ st.L * |r u - w| := (hmvt (r u) ⟨(hlr u).le, le_rfl⟩ w hwI).2
      rw [abs_of_nonneg (sub_nonneg.mpr hwI.2)] at h1
      exact (div_le_iff₀ hL_pos).mpr (by linarith)
    have hw_sub : Icc w (w + ε') ⊆ Icc (l u) (r u) := by
      intro x hx
      refine ⟨hwI.1.trans hx.1, ?_⟩
      have : ε' ≤ 7 * ρ / st.L := by
        simp only [ε']
        calc ρ / (2 * st.L) = (ρ / 2) / st.L := by ring
          _ ≤ 7 * ρ / st.L := div_le_div_of_nonneg_right (by linarith) hL_pos.le
      linarith [hx.2]
    exact ⟨w, hw_sub, hfw⟩
  let child (u : ℝ) (t : ℕ) : ℝ :=
    if h : u ∈ st.I ∧ t < b then Classical.choose (hchild_exists u h.1 t h.2) else 0
  have hchild_spec : ∀ u ∈ st.I, ∀ t < b,
      Icc (child u t) (child u t + ε') ⊆ Icc (l u) (r u) ∧ fj (child u t) = mid u t := by
    intro u hu t ht
    rw [show child u t = Classical.choose (hchild_exists u hu t ht) from dif_pos ⟨hu, ht⟩]
    exact Classical.choose_spec (hchild_exists u hu t ht)
  have hchild_I : ∀ u ∈ st.I, ∀ t < b, Icc (child u t) (child u t + ε') ⊆ Icc u (u + st.ε) :=
    fun u hu t ht x hx =>
      ⟨(hl u).le.trans ((hchild_spec u hu t ht).1 hx).1,
        ((hchild_spec u hu t ht).1 hx).2.trans (hr u).le⟩
  have hchild_ball : ∀ u ∈ st.I, ∀ t < b, ∀ x ∈ Icc (child u t) (child u t + ε'),
      |fj x - mid u t| ≤ ρ / 2 := by
    intro u hu t ht x hx
    have hspec := hchild_spec u hu t ht
    have hsub_u : Icc (l u) (r u) ⊆ Icc u (u + st.ε) :=
      fun z hz => ⟨(hl u).le.trans hz.1, hz.2.trans (hr u).le⟩
    have hmvt := mvt_bilipschitz (h nj).1 (h nj).2
      (fun z hz => st.havoid u hu z (hsub_u hz))
      (fun z hz => st.hbd u hu z (hsub_u hz))
    have h1 : |fj x - fj (child u t)| ≤ st.L * |x - child u t| :=
      (hmvt x (hspec.1 hx) (child u t) (hspec.1 ⟨le_rfl, by linarith⟩)).2
    rw [hspec.2, abs_of_nonneg (sub_nonneg.mpr hx.1)] at h1
    have h2 : st.L * (x - child u t) ≤ st.L * ε' :=
      mul_le_mul_of_nonneg_left (by linarith [hx.2]) hL_pos.le
    have h3 : st.L * ε' = ρ / 2 := by simp [ε']; field_simp
    linarith
  have hchild_sep_same : ∀ u ∈ st.I, ∀ t₁ < b, ∀ t₂ < b, t₁ ≠ t₂ →
      ∀ x ∈ Icc (child u t₁) (child u t₁ + ε'),
      ∀ y ∈ Icc (child u t₂) (child u t₂ + ε'),
      |(t₁ : ℝ) - (t₂ : ℝ)| * δ - ρ ≤ st.L * |x - y| := by
    intro u hu t₁ ht₁ t₂ ht₂ hne x hx y hy
    have hsub_u : Icc (l u) (r u) ⊆ Icc u (u + st.ε) :=
      fun z hz => ⟨(hl u).le.trans hz.1, hz.2.trans (hr u).le⟩
    have hmvt := mvt_bilipschitz (h nj).1 (h nj).2
      (fun z hz => st.havoid u hu z (hsub_u hz))
      (fun z hz => st.hbd u hu z (hsub_u hz))
    have hxy : |fj x - fj y| ≤ st.L * |x - y| :=
      (hmvt x ((hchild_spec u hu t₁ ht₁).1 hx) y ((hchild_spec u hu t₂ ht₂).1 hy)).2
    have hfx := hchild_ball u hu t₁ ht₁ x hx
    have hfy := hchild_ball u hu t₂ ht₂ y hy
    have hmid_diff : |mid u t₁ - mid u t₂| = |(t₁ : ℝ) - (t₂ : ℝ)| * δ := by
      simp only [mid, ← sub_div, Int.cast_add, Int.cast_natCast]
      rw [show (m0 u : ℝ) + (t₁ : ℝ) - ((m0 u : ℝ) + (t₂ : ℝ)) = (t₁ : ℝ) - (t₂ : ℝ) by ring,
        abs_div, abs_of_pos h2pos, hδ_eq, div_eq_mul_one_div]
    have htri : |mid u t₁ - mid u t₂| ≤
        |mid u t₁ - fj x| + |fj x - fj y| + |fj y - mid u t₂| := by
      calc |mid u t₁ - mid u t₂|
          = |(mid u t₁ - fj x) + (fj x - fj y) + (fj y - mid u t₂)| := by ring_nf
        _ ≤ |(mid u t₁ - fj x) + (fj x - fj y)| + |fj y - mid u t₂| := abs_add_le _ _
        _ ≤ |mid u t₁ - fj x| + |fj x - fj y| + |fj y - mid u t₂| := by
            linarith [abs_add_le (mid u t₁ - fj x) (fj x - fj y)]
    rw [abs_sub_comm (mid u t₁) (fj x)] at htri
    linarith
  let P : Finset (ℝ × ℕ) := st.I ×ˢ Finset.range b
  let mk : ℝ × ℕ → ℝ := fun z => child z.1 z.2
  have hmk_inj : Set.InjOn mk (P : Set (ℝ × ℕ)) := by
    rintro ⟨u₁, t₁⟩ hz₁ ⟨u₂, t₂⟩ hz₂ heq
    simp only [Finset.mem_coe, P, Finset.mem_product, Finset.mem_range] at hz₁ hz₂
    have hu_eq : u₁ = u₂ := by
      by_contra hne
      have hx : child u₁ t₁ ∈ Icc u₁ (u₁ + st.ε) :=
        hchild_I u₁ hz₁.1 t₁ hz₁.2 ⟨le_rfl, by linarith⟩
      have hy : child u₂ t₂ ∈ Icc u₂ (u₂ + st.ε) :=
        hchild_I u₂ hz₂.1 t₂ hz₂.2 ⟨le_rfl, by linarith⟩
      have hsep := st.hsep u₁ hz₁.1 u₂ hz₂.1 hne _ hx _ hy
      change child u₁ t₁ = child u₂ t₂ at heq
      rw [heq, sub_self, abs_zero] at hsep
      linarith [st.hΔ]
    subst hu_eq
    have ht_eq : t₁ = t₂ := by
      by_contra hne
      have hsep := hchild_sep_same u₁ hz₁.1 t₁ hz₁.2 t₂ hz₂.2 hne
        (child u₁ t₁) ⟨le_rfl, by linarith⟩ (child u₁ t₂) ⟨le_rfl, by linarith⟩
      change child u₁ t₁ = child u₁ t₂ at heq
      rw [heq, sub_self, abs_zero, mul_zero] at hsep
      have h1 : (1 : ℝ) ≤ |(t₁ : ℝ) - (t₂ : ℝ)| := by
        have : (1 : ℤ) ≤ |(t₁ : ℤ) - (t₂ : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
        exact_mod_cast this
      nlinarith
    subst ht_eq; rfl
  let I' : Finset ℝ := P.image mk
  have hI'_card : I'.card = st.I.card * b := by
    rw [Finset.card_image_of_injOn hmk_inj, Finset.card_product, Finset.card_range]
  have hI'_ne : I'.Nonempty := by
    obtain ⟨u, hu⟩ := st.hI_ne
    exact ⟨mk (u, 0), Finset.mem_image.mpr ⟨(u, 0),
      Finset.mem_product.mpr ⟨hu, Finset.mem_range.mpr (by omega)⟩, rfl⟩⟩
  have hparent_unique : ∀ u₁ ∈ st.I, ∀ u₂ ∈ st.I, ∀ t < b,
      Icc (child u₁ t) (child u₁ t + ε') ⊆ Icc u₂ (u₂ + st.ε) → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ t ht hsub
    by_contra hne
    have hx : child u₁ t ∈ Icc u₁ (u₁ + st.ε) := hchild_I u₁ hu₁ t ht ⟨le_rfl, by linarith⟩
    have hy : child u₁ t ∈ Icc u₂ (u₂ + st.ε) := hsub ⟨le_rfl, by linarith⟩
    have hsep := st.hsep u₁ hu₁ u₂ hu₂ hne _ hx _ hy
    rw [sub_self, abs_zero] at hsep
    linarith [st.hΔ]
  have hchild_inj : ∀ u ∈ st.I, Set.InjOn (child u) ((Finset.range b : Finset ℕ) : Set ℕ) := by
    intro u hu t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have h := hmk_inj
      (show (u, t₁) ∈ (P : Set (ℝ × ℕ)) from Finset.mem_product.mpr ⟨hu, Finset.mem_range.mpr ht₁⟩)
      (show (u, t₂) ∈ (P : Set (ℝ × ℕ)) from Finset.mem_product.mpr ⟨hu, Finset.mem_range.mpr ht₂⟩)
      heq
    exact (Prod.mk.inj h).2
  have hI'_sep : ∀ v₁ ∈ I', ∀ v₂ ∈ I', v₁ ≠ v₂ →
      ∀ x ∈ Icc v₁ (v₁ + ε'), ∀ y ∈ Icc v₂ (v₂ + ε'), Δ' ≤ |x - y| := by
    intro v₁ hv₁ v₂ hv₂ hne x hx y hy
    obtain ⟨⟨u₁, t₁⟩, hz₁, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨⟨u₂, t₂⟩, hz₂, rfl⟩ := Finset.mem_image.mp hv₂
    simp only [P, Finset.mem_product, Finset.mem_range] at hz₁ hz₂
    by_cases hu : u₁ = u₂
    · subst hu
      have htne : t₁ ≠ t₂ := fun h => hne (by simp [mk, h])
      have hsep := hchild_sep_same u₁ hz₁.1 t₁ hz₁.2 t₂ hz₂.2 htne x hx y hy
      have h1 : (1 : ℝ) ≤ |(t₁ : ℝ) - (t₂ : ℝ)| := by
        have : (1 : ℤ) ≤ |(t₁ : ℤ) - (t₂ : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast htne))
        exact_mod_cast this
      have h2 : δ / 2 ≤ st.L * |x - y| := by nlinarith
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * st.L)).mpr (by linarith)
    · have hsep := st.hsep u₁ hz₁.1 u₂ hz₂.1 hu
        x (hchild_I u₁ hz₁.1 t₁ hz₁.2 hx) y (hchild_I u₂ hz₂.1 t₂ hz₂.2 hy)
      linarith [st.hΔ]
  have hI'_in_K' : ∀ v ∈ I', ∀ x ∈ Icc v (v + ε'), x ∈ K' := by
    intro v hv x hx
    obtain ⟨⟨u, t⟩, hz, rfl⟩ := Finset.mem_image.mp hv
    simp only [P, Finset.mem_product, Finset.mem_range] at hz
    exact mem_biUnion hz.1 ((hchild_spec u hz.1 t hz.2).1 hx)
  let st' : CState p q (j + 1) := {
    I := I'
    hI_ne := hI'_ne
    ε := ε'
    hε := hε'_pos
    Δ := Δ'
    hΔ := hΔ'_pos
    hεΔ := hε'Δ'
    hsep := hI'_sep
    m := m'
    L := L'
    hm := hm'
    hmL := hm'L'
    havoid := fun v hv x hx => hK'disj x (hI'_in_K' v hv x hx)
    hbd := fun v hv x hx => hbd' x (hI'_in_K' v hv x hx)
  }
  refine ⟨st', ⟨{
    b := b
    hb := hb2
    hcard := hI'_card
    hΔ_half := hΔ_le
    hparent := fun v hv => by
      obtain ⟨⟨u, t⟩, hz, rfl⟩ := Finset.mem_image.mp hv
      simp only [P, Finset.mem_product, Finset.mem_range] at hz
      exact ⟨u, hz.1, hchild_I u hz.1 t hz.2⟩
    hfiber := fun u hu => by
      have heq : filterSub I' ε' u st.ε = (Finset.range b).image (child u) := by
        ext v
        rw [mem_filterSub]
        constructor
        · rintro ⟨hv, hsub⟩
          obtain ⟨⟨u', t⟩, hz, rfl⟩ := Finset.mem_image.mp hv
          simp only [P, Finset.mem_product, Finset.mem_range] at hz
          have := hparent_unique u' hz.1 u hu t hz.2 hsub
          subst this
          exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr hz.2, rfl⟩
        · intro hv
          obtain ⟨t, ht, heq_v⟩ := Finset.mem_image.mp hv
          have htlt : t < b := Finset.mem_range.mp ht
          refine ⟨?_, ?_⟩
          · rw [← heq_v]
            exact Finset.mem_image.mpr ⟨(u, t), Finset.mem_product.mpr ⟨hu, ht⟩, rfl⟩
          · rw [← heq_v]; exact hchild_I u hu t htlt
      change (filterSub I' ε' u st.ε).card = b
      rw [heq, Finset.card_image_of_injOn (hchild_inj u hu), Finset.card_range]
    hcover := fun v hv x hx => by
      obtain ⟨⟨u, t⟩, hz, rfl⟩ := Finset.mem_image.mp hv
      simp only [P, Finset.mem_product, Finset.mem_range] at hz
      have hball := hchild_ball u hz.1 t hz.2 x hx
      refine mem_iUnion₂.mpr ⟨K, hKN, mem_iUnion.mpr ⟨m0 u + (t : ℤ), ?_⟩⟩
      change dist (fj x) (mid u t) < ρ
      rw [Real.dist_eq]
      linarith
    hbranch := fun u hu U hUb hUd => by
      let T : Finset ℕ := (Finset.range b).filter
        fun t => (Icc (child u t) (child u t + ε') ∩ U).Nonempty
      have hcard_eq : (filterIn I' ε' u st.ε U).card = T.card := by
        have heq : filterIn I' ε' u st.ε U = T.image (child u) := by
          ext v
          rw [mem_filterIn]
          constructor
          · rintro ⟨hv, hsub, hhit⟩
            obtain ⟨⟨u', t⟩, hz, rfl⟩ := Finset.mem_image.mp hv
            simp only [P, Finset.mem_product, Finset.mem_range] at hz
            have := hparent_unique u' hz.1 u hu t hz.2 hsub
            subst this
            exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz.2, hhit⟩, rfl⟩
          · intro hv
            obtain ⟨t, ht, heq_v⟩ := Finset.mem_image.mp hv
            have ht' := Finset.mem_filter.mp ht
            have htlt : t < b := Finset.mem_range.mp ht'.1
            refine ⟨?_, ?_, ?_⟩
            · rw [← heq_v]
              exact Finset.mem_image.mpr ⟨(u, t), Finset.mem_product.mpr ⟨hu, ht'.1⟩, rfl⟩
            · rw [← heq_v]; exact hchild_I u hu t htlt
            · rw [← heq_v]; exact ht'.2
        rw [heq, Finset.card_image_of_injOn ((hchild_inj u hu).mono (by
          intro t ht; exact Finset.mem_coe.mpr (Finset.mem_filter.mp ht).1))]
      change ((filterIn I' ε' u st.ε U).card : ℝ) / (b : ℝ) ≤ _
      rw [hcard_eq]
      have hk_le : (T.card : ℝ) ≤ 4 * st.L * (2 : ℝ) ^ K * Metric.diam U := by
        by_cases hk0 : T.card = 0
        · rw [hk0, Nat.cast_zero]
          exact mul_nonneg (by positivity) Metric.diam_nonneg
        by_cases hk1 : T.card = 1
        · rw [hk1, Nat.cast_one]
          have h1 : 1 ≤ 2 * st.L * (2 : ℝ) ^ K * Δ' := by
            have : 2 * st.L * (2 : ℝ) ^ K * (δ / (2 * st.L)) = δ * (2 : ℝ) ^ K := by field_simp
            change 1 ≤ 2 * st.L * (2 : ℝ) ^ K * (δ / (2 * st.L))
            rw [this, hδ_mul]
          have hUd' : Δ' ≤ Metric.diam U := hUd
          have h2 : 2 * st.L * (2 : ℝ) ^ K * Δ' ≤ 4 * st.L * (2 : ℝ) ^ K * Metric.diam U := by
            calc 2 * st.L * (2 : ℝ) ^ K * Δ'
                ≤ 2 * st.L * (2 : ℝ) ^ K * Metric.diam U :=
                  mul_le_mul_of_nonneg_left hUd' (by positivity)
              _ ≤ 4 * st.L * (2 : ℝ) ^ K * Metric.diam U :=
                  mul_le_mul_of_nonneg_right (by linarith [mul_pos hL_pos h2pos]) Metric.diam_nonneg
          exact h1.trans h2
        · have hk2 : 2 ≤ T.card := by omega
          have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
          let t₁ := T.min' hTne
          let t₂ := T.max' hTne
          have ht₁ : t₁ ∈ T := Finset.min'_mem T hTne
          have ht₂ : t₂ ∈ T := Finset.max'_mem T hTne
          have hspan : T.card - 1 ≤ t₂ - t₁ := by
            have hsubT : T ⊆ Finset.Icc t₁ t₂ :=
              fun t ht => Finset.mem_Icc.mpr ⟨Finset.min'_le T t ht, Finset.le_max' T t ht⟩
            have hc := Finset.card_le_card hsubT
            rw [Nat.card_Icc] at hc
            omega
          have ht₁f : t₁ < b ∧ (Icc (child u t₁) (child u t₁ + ε') ∩ U).Nonempty := by
            have := Finset.mem_filter.mp ht₁
            exact ⟨Finset.mem_range.mp this.1, this.2⟩
          have ht₂f : t₂ < b ∧ (Icc (child u t₂) (child u t₂ + ε') ∩ U).Nonempty := by
            have := Finset.mem_filter.mp ht₂
            exact ⟨Finset.mem_range.mp this.1, this.2⟩
          have hne : t₁ ≠ t₂ := by omega
          obtain ⟨x, hxI, hxU⟩ := ht₁f.2
          obtain ⟨y, hyI, hyU⟩ := ht₂f.2
          have hsep := hchild_sep_same u hu t₁ ht₁f.1 t₂ ht₂f.1 hne x hxI y hyI
          have hdiam : |x - y| ≤ Metric.diam U := by
            rw [← Real.dist_eq]
            exact Metric.dist_le_diam_of_mem hUb hxU hyU
          have hspan_r : (T.card : ℝ) - 1 ≤ |(t₁ : ℝ) - (t₂ : ℝ)| := by
            have hle : t₁ ≤ t₂ := Finset.min'_le T t₂ ht₂
            have hle_r : (t₁ : ℝ) ≤ (t₂ : ℝ) := Nat.cast_le.mpr hle
            rw [abs_of_nonpos (sub_nonpos.mpr hle_r)]
            have hspan_nat : T.card ≤ t₂ - t₁ + 1 := by omega
            have hspan_cast : (T.card : ℝ) ≤ ((t₂ - t₁ : ℕ) : ℝ) + 1 := by
              exact_mod_cast hspan_nat
            rw [Nat.cast_sub hle] at hspan_cast
            linarith
          have hLdiam : ((T.card : ℝ) / 4) * δ ≤ st.L * Metric.diam U := by
            have hkr : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hk2
            have h1 : (T.card : ℝ) / 4 ≤ (T.card : ℝ) - 1 - 1 / 8 := by linarith
            calc ((T.card : ℝ) / 4) * δ
                ≤ ((T.card : ℝ) - 1 - 1 / 8) * δ := mul_le_mul_of_nonneg_right h1 hδ_pos.le
              _ = ((T.card : ℝ) - 1) * δ - δ / 8 := by ring
              _ ≤ ((T.card : ℝ) - 1) * δ - ρ := by linarith [hρδ]
              _ ≤ |(t₁ : ℝ) - (t₂ : ℝ)| * δ - ρ :=
                  sub_le_sub_right (mul_le_mul_of_nonneg_right hspan_r hδ_pos.le) ρ
              _ ≤ st.L * |x - y| := hsep
              _ ≤ st.L * Metric.diam U := mul_le_mul_of_nonneg_left hdiam hL_pos.le
          calc (T.card : ℝ) = (T.card : ℝ) * (δ * (2 : ℝ) ^ K) := by rw [hδ_mul, mul_one]
            _ = 4 * (((T.card : ℝ) / 4) * δ) * (2 : ℝ) ^ K := by ring
            _ ≤ 4 * (st.L * Metric.diam U) * (2 : ℝ) ^ K :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLdiam (by norm_num)) h2pos.le
            _ = 4 * st.L * (2 : ℝ) ^ K * Metric.diam U := by ring
      calc (T.card : ℝ) / (b : ℝ)
          ≤ (4 * st.L * (2 : ℝ) ^ K * Metric.diam U) / (η * (2 : ℝ) ^ K / 8) :=
            div_le_div₀ (mul_nonneg (by positivity) Metric.diam_nonneg) hk_le (by positivity) hb_lower
        _ = (32 * st.L / η) * Metric.diam U := by
            have h2ne : (2 : ℝ) ^ K ≠ 0 := h2pos.ne'
            have hηne : η ≠ 0 := hη_pos.ne'
            rw [show (4 * st.L * (2 : ℝ) ^ K * Metric.diam U) / (η * (2 : ℝ) ^ K / 8) =
              (32 * st.L * Metric.diam U) / η by field_simp; ring]
            ring
        _ = (64 * st.L * ((B1.card : ℝ) + 1) / (st.m * st.ε)) * Metric.diam U := by
            congr 1
            have h_alg : ∀ (x y z : ℝ), y ≠ 0 → z ≠ 0 →
                32 * x / (y / (2 * z)) = 64 * x * z / y :=
              fun x y z hy hz => by field_simp; ring
            exact h_alg st.L (st.m * st.ε) ((B1.card : ℝ) + 1)
              (mul_pos st.hm st.hε).ne' (Nat.cast_add_one_pos _).ne'
    hmass := by
      have hcard_pos : (0 : ℝ) < (st.I.card : ℝ) := Nat.cast_pos.mpr st.hI_ne.card_pos
      have hcard_lb : (st.I.card : ℝ) * η * (2 : ℝ) ^ K / 8 ≤ (I'.card : ℝ) := by
        rw [hI'_card, Nat.cast_mul]
        calc (st.I.card : ℝ) * η * (2 : ℝ) ^ K / 8
            = (st.I.card : ℝ) * (η * (2 : ℝ) ^ K / 8) := by ring
          _ ≤ (st.I.card : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_left hb_lower hcard_pos.le
      exact hmass_alg hcard_pos hη_pos hL_pos (hm'.trans_le hm'L') hm' (Nat.cast_nonneg _)
        hcard_lb rfl hC_le
  }⟩⟩

/- Part 6: Direct mass distribution bound & lower bound on Hausdorff dimension -/

private lemma min_le_rpow_mul_rpow {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) :
    min A B ≤ A ^ (1 - s) * B ^ s := by
  by_cases hA0 : A = 0
  · subst hA0; simp [min_eq_left hB, Real.zero_rpow (by linarith : 1 - s ≠ 0)]
  by_cases hB0 : B = 0
  · subst hB0; simp [min_eq_right hA, Real.zero_rpow hs0.ne']
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  rcases le_total A B with hle | hle
  · rw [min_eq_left hle]
    calc A = A ^ (1 - s) * A ^ s := by
          rw [← Real.rpow_add hAp, show (1 - s) + s = 1 by ring, Real.rpow_one]
      _ ≤ A ^ (1 - s) * B ^ s :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA hle hs0.le) (by positivity)
  · rw [min_eq_right hle]
    calc B = B ^ (1 - s) * B ^ s := by
          rw [← Real.rpow_add hBp, show (1 - s) + s = 1 by ring, Real.rpow_one]
      _ ≤ A ^ (1 - s) * B ^ s :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB hle (by linarith)) (by positivity)

private lemma dimH_lower_bound_aux {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs0 : 0 < s) (hsα : s < α)
    (p q : ℕ → ℝ[X]) (h : ∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ Polynomial.C c * q n) :
    ENNReal.ofReal s ≤ dimH {x : ℝ | ∀ n, (p n).eval x / (q n).eval x ∈ falconerSet α} := by
  have hs1 : s < 1 := hsα.trans hα1
  let seq : ∀ j : ℕ, CState p q j :=
    Nat.rec (Classical.choice (exists_base_state p q h))
      (fun j st => Classical.choose (exists_step_state p q h hα0 hα1 hsα j st))
  have hstep : ∀ j : ℕ, Nonempty (CStep p q α s j (seq j) (seq (j + 1))) :=
    fun j => Classical.choose_spec (exists_step_state p q h hα0 hα1 hsα j (seq j))
  let stp : ∀ j : ℕ, CStep p q α s j (seq j) (seq (j + 1)) :=
    fun j => Classical.choice (hstep j)
  let Klev (j : ℕ) : Set ℝ := ⋃ u ∈ (seq j).I, Icc u (u + (seq j).ε)
  let K : Set ℝ := ⋂ j : ℕ, Klev j
  have hKlev_anti : ∀ j : ℕ, Klev (j + 1) ⊆ Klev j := by
    intro j x hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    obtain ⟨u, hu, huv⟩ := (stp j).hparent v hv
    exact mem_biUnion hu (huv hxv)
  have hKlev_le : ∀ {j J : ℕ}, j ≤ J → Klev J ⊆ Klev j := by
    intro j J hj
    induction hj with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (hKlev_anti k).trans ih
  have hparent_le : ∀ {j J : ℕ}, j ≤ J → ∀ v ∈ (seq J).I,
      ∃ u ∈ (seq j).I, Icc v (v + (seq J).ε) ⊆ Icc u (u + (seq j).ε) := by
    intro j J hj
    induction hj with
    | refl => intro v hv; exact ⟨v, hv, Subset.rfl⟩
    | @step k _ ih =>
        intro w hw
        obtain ⟨v, hv, hwv⟩ := (stp k).hparent w hw
        obtain ⟨u, hu, hvu⟩ := ih v hv
        exact ⟨u, hu, hwv.trans hvu⟩
  have hKlev_compact : ∀ j : ℕ, IsCompact (Klev j) :=
    fun j => (seq j).I.isCompact_biUnion fun _ _ => isCompact_Icc
  have hK_compact : IsCompact K :=
    (hKlev_compact 0).of_isClosed_subset
      (isClosed_iInter fun j => (hKlev_compact j).isClosed)
      (iInter_subset Klev 0)
  have hK_sub : K ⊆ {x : ℝ | ∀ n, (p n).eval x / (q n).eval x ∈ falconerSet α} := by
    intro x hx n
    refine mem_iInter.mpr fun N => ?_
    let j := Nat.pair n N
    have hpair : Nat.unpair j = (n, N) := Nat.unpair_pair n N
    have hxj : x ∈ Klev (j + 1) := mem_iInter.mp hx (j + 1)
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxj
    have hcov := (stp j).hcover v hv x hxv
    simpa [hpair] using hcov
  have hΔ_mono : ∀ {a b : ℕ}, a ≤ b → (seq b).Δ ≤ (seq a).Δ := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => linarith [(stp m).hΔ_half, (seq m).hΔ]
  have hΔ_decay : ∀ j : ℕ, (seq j).Δ ≤ (seq 0).Δ * ((1 / 2 : ℝ) ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        calc (seq (j + 1)).Δ ≤ (seq j).Δ / 2 := (stp j).hΔ_half
          _ ≤ ((seq 0).Δ * (1 / 2 : ℝ) ^ j) / 2 := by linarith
          _ = (seq 0).Δ * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  have hΔ_tendsto : Tendsto (fun j => (seq j).Δ) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (seq j).hΔ.le) hΔ_decay ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (seq 0).Δ
  have hsubcount : ∀ (j k : ℕ) (u : ℝ), u ∈ (seq j).I →
      (filterSub (seq (j + k)).I (seq (j + k)).ε u (seq j).ε).card *
        (seq j).I.card = (seq (j + k)).I.card := by
    intro j k u hu
    induction k with
    | zero =>
        have heq : filterSub (seq j).I (seq j).ε u (seq j).ε = {u} := by
          ext v
          rw [mem_filterSub, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, hsub⟩
            by_contra hne
            have hx : v ∈ Icc v (v + (seq j).ε) := ⟨le_rfl, by linarith [(seq j).hε]⟩
            have := (seq j).hsep v hv u hu hne v hx v (hsub hx)
            rw [sub_self, abs_zero] at this
            linarith [(seq j).hΔ]
          · rintro rfl; exact ⟨hu, Subset.rfl⟩
        simp [heq]
    | succ k ih =>
        let Fk := filterSub (seq (j + k)).I (seq (j + k)).ε u (seq j).ε
        let Fk1 := filterSub (seq (j + k + 1)).I (seq (j + k + 1)).ε u (seq j).ε
        let ch (v : ℝ) : Finset ℝ := filterSub (seq (j + k + 1)).I (seq (j + k + 1)).ε v (seq (j + k)).ε
        have hFk1_eq : Fk1 = Fk.biUnion ch := by
          ext w
          simp only [Fk1, Fk, ch, Finset.mem_biUnion, mem_filterSub]
          constructor
          · rintro ⟨hw, hwu⟩
            obtain ⟨v, hv, hwv⟩ := (stp (j + k)).hparent w hw
            refine ⟨v, ⟨hv, ?_⟩, hw, hwv⟩
            obtain ⟨u', hu', hvu'⟩ := hparent_le (Nat.le_add_right j k) v hv
            have hu_eq : u' = u := by
              by_contra hne
              have hx : w ∈ Icc w (w + (seq (j + k + 1)).ε) :=
                ⟨le_rfl, by linarith [(seq (j + k + 1)).hε]⟩
              have := (seq j).hsep u' hu' u hu hne w (hvu' (hwv hx)) w (hwu hx)
              rw [sub_self, abs_zero] at this
              linarith [(seq j).hΔ]
            rwa [← hu_eq]
          · rintro ⟨v, ⟨_, hvu⟩, hw, hwv⟩
            exact ⟨hw, hwv.trans hvu⟩
        have hdisj : (Fk : Set ℝ).PairwiseDisjoint ch := by
          intro v₁ hv₁ v₂ hv₂ hne
          change Disjoint (ch v₁) (ch v₂)
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          have hv₁m := mem_filterSub.mp hv₁
          have hv₂m := mem_filterSub.mp hv₂
          have hw₁m := mem_filterSub.mp hw₁
          have hw₂m := mem_filterSub.mp hw₂
          have hx : w ∈ Icc w (w + (seq (j + k + 1)).ε) :=
            ⟨le_rfl, by linarith [(seq (j + k + 1)).hε]⟩
          have := (seq (j + k)).hsep v₁ hv₁m.1 v₂ hv₂m.1 hne w (hw₁m.2 hx) w (hw₂m.2 hx)
          rw [sub_self, abs_zero] at this
          linarith [(seq (j + k)).hΔ]
        have hcard_eq : Fk1.card = Fk.card * (stp (j + k)).b := by
          rw [hFk1_eq, Finset.card_biUnion hdisj]
          have : ∀ v ∈ Fk, (ch v).card = (stp (j + k)).b :=
            fun v hv => (stp (j + k)).hfiber v (mem_filterSub.mp hv).1
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
        calc Fk1.card * (seq j).I.card
            = Fk.card * (seq j).I.card * (stp (j + k)).b := by rw [hcard_eq]; ring
          _ = (seq (j + k)).I.card * (stp (j + k)).b := by rw [ih]
          _ = (seq (j + k + 1)).I.card := (stp (j + k)).hcard.symm
  have hmass_le : ∀ {j J : ℕ}, j ≤ J → ∀ U : Set ℝ,
      ((filterHit (seq J).I (seq J).ε U).card : ℝ) / ((seq J).I.card : ℝ) ≤
      ((filterHit (seq j).I (seq j).ε U).card : ℝ) / ((seq j).I.card : ℝ) := by
    intro j J hj U
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    let H := filterHit (seq j).I (seq j).ε U
    let sub (u : ℝ) : Finset ℝ := filterSub (seq (j + k)).I (seq (j + k)).ε u (seq j).ε
    have hinc : filterHit (seq (j + k)).I (seq (j + k)).ε U ⊆ H.biUnion sub := by
      intro v hv
      have hvm := mem_filterHit.mp hv
      obtain ⟨u, hu, hvu⟩ := hparent_le (Nat.le_add_right j k) v hvm.1
      exact Finset.mem_biUnion.mpr ⟨u,
        mem_filterHit.mpr ⟨hu, hvm.2.mono (inter_subset_inter_left U hvu)⟩,
        mem_filterSub.mpr ⟨hvm.1, hvu⟩⟩
    have hmul_le : (filterHit (seq (j + k)).I (seq (j + k)).ε U).card * (seq j).I.card ≤
        H.card * (seq (j + k)).I.card := by
      calc (filterHit (seq (j + k)).I (seq (j + k)).ε U).card * (seq j).I.card
          ≤ (H.biUnion sub).card * (seq j).I.card :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hinc)
        _ ≤ (∑ u ∈ H, (sub u).card) * (seq j).I.card :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ u ∈ H, (sub u).card * (seq j).I.card := Finset.sum_mul _ _ _
        _ = ∑ _u ∈ H, (seq (j + k)).I.card :=
            Finset.sum_congr rfl fun u hu => hsubcount j k u (mem_filterHit.mp hu).1
        _ = H.card * (seq (j + k)).I.card := by rw [Finset.sum_const, smul_eq_mul]
    have h1 : (0 : ℝ) < ((seq j).I.card : ℝ) := Nat.cast_pos.mpr (seq j).hI_ne.card_pos
    have h2 : (0 : ℝ) < ((seq (j + k)).I.card : ℝ) := Nat.cast_pos.mpr (seq (j + k)).hI_ne.card_pos
    rw [div_le_div_iff₀ h2 h1]
    exact_mod_cast hmul_le
  have hmass_in_le : ∀ {j J : ℕ}, j + 1 ≤ J → ∀ u ∈ (seq j).I, ∀ U : Set ℝ,
      (∀ x ∈ Klev j ∩ U, x ∈ Icc u (u + (seq j).ε)) →
      ((filterHit (seq J).I (seq J).ε U).card : ℝ) / ((seq J).I.card : ℝ) ≤
        (((filterIn (seq (j + 1)).I (seq (j + 1)).ε u (seq j).ε U).card : ℝ) / ((stp j).b : ℝ)) *
        ((seq j).I.card : ℝ)⁻¹ := by
    intro j J hj u hu U honly
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    let H := filterIn (seq (j + 1)).I (seq (j + 1)).ε u (seq j).ε U
    let sub (v : ℝ) : Finset ℝ := filterSub (seq (j + 1 + k)).I (seq (j + 1 + k)).ε v (seq (j + 1)).ε
    have hinc : filterHit (seq (j + 1 + k)).I (seq (j + 1 + k)).ε U ⊆ H.biUnion sub := by
      intro w hw
      have hwm := mem_filterHit.mp hw
      obtain ⟨v, hv, hwv⟩ := hparent_le (Nat.le_add_right (j + 1) k) w hwm.1
      obtain ⟨x, hxI, hxU⟩ := hwm.2
      have hxv : x ∈ Icc v (v + (seq (j + 1)).ε) := hwv hxI
      obtain ⟨u', hu', hvu'⟩ := (stp j).hparent v hv
      have hxu' : x ∈ Icc u' (u' + (seq j).ε) := hvu' hxv
      have hxu : x ∈ Icc u (u + (seq j).ε) := honly x ⟨mem_biUnion hu' hxu', hxU⟩
      have hu_eq : u' = u := by
        by_contra hne
        have := (seq j).hsep u' hu' u hu hne x hxu' x hxu
        rw [sub_self, abs_zero] at this
        linarith [(seq j).hΔ]
      subst hu_eq
      exact Finset.mem_biUnion.mpr ⟨v, mem_filterIn.mpr ⟨hv, hvu', ⟨x, hxv, hxU⟩⟩,
        mem_filterSub.mpr ⟨hwm.1, hwv⟩⟩
    have hmul_le : (filterHit (seq (j + 1 + k)).I (seq (j + 1 + k)).ε U).card * (seq (j + 1)).I.card ≤
        H.card * (seq (j + 1 + k)).I.card := by
      calc (filterHit (seq (j + 1 + k)).I (seq (j + 1 + k)).ε U).card * (seq (j + 1)).I.card
          ≤ (H.biUnion sub).card * (seq (j + 1)).I.card :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hinc)
        _ ≤ (∑ v ∈ H, (sub v).card) * (seq (j + 1)).I.card :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ v ∈ H, (sub v).card * (seq (j + 1)).I.card := Finset.sum_mul _ _ _
        _ = ∑ _v ∈ H, (seq (j + 1 + k)).I.card :=
            Finset.sum_congr rfl fun v hv => hsubcount (j + 1) k v (mem_filterIn.mp hv).1
        _ = H.card * (seq (j + 1 + k)).I.card := by rw [Finset.sum_const, smul_eq_mul]
    have h1 : (0 : ℝ) < ((seq (j + 1)).I.card : ℝ) := Nat.cast_pos.mpr (seq (j + 1)).hI_ne.card_pos
    have h2 : (0 : ℝ) < ((seq (j + 1 + k)).I.card : ℝ) := Nat.cast_pos.mpr (seq (j + 1 + k)).hI_ne.card_pos
    have hdiv : ((filterHit (seq (j + 1 + k)).I (seq (j + 1 + k)).ε U).card : ℝ) / ((seq (j + 1 + k)).I.card : ℝ) ≤
        (H.card : ℝ) / ((seq (j + 1)).I.card : ℝ) := by
      rw [div_le_div_iff₀ h2 h1]
      exact_mod_cast hmul_le
    have hcard_eq : ((seq (j + 1)).I.card : ℝ) = ((seq j).I.card : ℝ) * ((stp j).b : ℝ) := by
      exact_mod_cast (stp j).hcard
    calc ((filterHit (seq (j + 1 + k)).I (seq (j + 1 + k)).ε U).card : ℝ) / ((seq (j + 1 + k)).I.card : ℝ)
        ≤ (H.card : ℝ) / ((seq (j + 1)).I.card : ℝ) := hdiv
      _ = ((H.card : ℝ) / ((stp j).b : ℝ)) * ((seq j).I.card : ℝ)⁻¹ := by rw [hcard_eq]; ring
  let C : ℝ := max 1 (((seq 1).Δ) ^ (-s))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmass_set : ∀ (U : Set ℝ), Bornology.IsBounded U → 0 < Metric.diam U →
      ∀ J : ℕ, (seq J).Δ ≤ Metric.diam U →
      ((filterHit (seq J).I (seq J).ε U).card : ℝ) / ((seq J).I.card : ℝ) ≤
        C * (Metric.diam U) ^ s := by
    intro U hUb hUd J hΔJ
    by_cases hbig : (seq 1).Δ ≤ Metric.diam U
    · have hle1 : ((filterHit (seq J).I (seq J).ε U).card : ℝ) / ((seq J).I.card : ℝ) ≤ 1 := by
        have hpos : (0 : ℝ) < ((seq J).I.card : ℝ) := Nat.cast_pos.mpr (seq J).hI_ne.card_pos
        rw [div_le_one hpos]
        exact_mod_cast Finset.card_le_card (filterHit_subset _ _ _)
      have h1 : 1 ≤ C * (Metric.diam U) ^ s := by
        have hΔ1_pos : 0 < (seq 1).Δ := (seq 1).hΔ
        have h2 : 1 ≤ ((seq 1).Δ) ^ (-s) * (Metric.diam U) ^ s := by
          calc (1 : ℝ) = ((seq 1).Δ) ^ (-s) * ((seq 1).Δ) ^ s := by
                rw [← Real.rpow_add hΔ1_pos, neg_add_cancel, Real.rpow_zero]
            _ ≤ ((seq 1).Δ) ^ (-s) * (Metric.diam U) ^ s :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΔ1_pos.le hbig hs0.le) (by positivity)
        have h3 : ((seq 1).Δ) ^ (-s) * (Metric.diam U) ^ s ≤ C * (Metric.diam U) ^ s :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        exact h2.trans h3
      exact hle1.trans h1
    · push Not at hbig
      have hex : ∃ k : ℕ, (seq (k + 1)).Δ ≤ Metric.diam U := by
        refine ⟨J - 1, ?_⟩
        by_cases hJ0 : J = 0
        · subst hJ0
          exact (hΔ_mono (show 0 ≤ 1 by omega)).trans hΔJ
        · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hJ0)]
      classical
      let j : ℕ := Nat.find hex
      have hj_spec : (seq (j + 1)).Δ ≤ Metric.diam U := Nat.find_spec hex
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        have : (seq 1).Δ ≤ Metric.diam U := by rw [hj0] at hj_spec; exact hj_spec
        linarith
      have hj_lt : Metric.diam U < (seq j).Δ := by
        have hmin := Nat.find_min hex (show j - 1 < j by omega)
        push Not at hmin
        rwa [Nat.sub_add_cancel hj_pos] at hmin
      have hj1_le_J : j + 1 ≤ J := by
        by_contra hlt
        push Not at hlt
        have hle : (seq j).Δ ≤ (seq J).Δ := hΔ_mono (by omega : J ≤ j)
        linarith
      by_cases hhit : ∃ u ∈ (seq j).I, (Icc u (u + (seq j).ε) ∩ U).Nonempty
      · obtain ⟨u, hu, hxu⟩ := hhit
        have honly : ∀ x ∈ Klev j ∩ U, x ∈ Icc u (u + (seq j).ε) := by
          intro x hx
          obtain ⟨u', hu', hxu'⟩ := mem_iUnion₂.mp hx.1
          obtain ⟨y, hyu, hyU⟩ := hxu
          have hu_eq : u' = u := by
            by_contra hne
            have hsep := (seq j).hsep u' hu' u hu hne x hxu' y hyu
            have hdiam : |x - y| ≤ Metric.diam U := by
              rw [← Real.dist_eq]
              exact Metric.dist_le_diam_of_mem hUb hx.2 hyU
            linarith
          rwa [← hu_eq]
        have hcount1 : (filterHit (seq j).I (seq j).ε U).card ≤ 1 := by
          have hsub : filterHit (seq j).I (seq j).ε U ⊆ {u} := by
            intro u' hu'
            have hu'm := mem_filterHit.mp hu'
            rw [Finset.mem_singleton]
            obtain ⟨x, hxu', hxU⟩ := hu'm.2
            have hxu_mem : x ∈ Icc u (u + (seq j).ε) := honly x ⟨mem_biUnion hu'm.1 hxu', hxU⟩
            by_contra hne
            have := (seq j).hsep u' hu'm.1 u hu hne x hxu' x hxu_mem
            rw [sub_self, abs_zero] at this
            linarith [(seq j).hΔ]
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton u)
        set A : ℝ := ((seq j).I.card : ℝ)⁻¹
        set F : ℝ := 64 * (seq j).L *
          (((badSet (p (Nat.unpair (j + 1)).1) (q (Nat.unpair (j + 1)).1)).card : ℝ) + 1) /
          ((seq j).m * (seq j).ε)
        have hbound1 : ((filterHit (seq J).I (seq J).ε U).card : ℝ) / ((seq J).I.card : ℝ) ≤ A := by
          calc ((filterHit (seq J).I (seq J).ε U).card : ℝ) / ((seq J).I.card : ℝ)
              ≤ ((filterHit (seq j).I (seq j).ε U).card : ℝ) / ((seq j).I.card : ℝ) :=
                hmass_le (by omega) U
            _ ≤ 1 / ((seq j).I.card : ℝ) := by gcongr; exact_mod_cast hcount1
            _ = A := one_div _
        have hbound2 : ((filterHit (seq J).I (seq J).ε U).card : ℝ) / ((seq J).I.card : ℝ) ≤
            A * F * Metric.diam U := by
          have h1 := hmass_in_le hj1_le_J u hu U honly
          have h2 := (stp j).hbranch u hu U hUb hj_spec
          calc ((filterHit (seq J).I (seq J).ε U).card : ℝ) / ((seq J).I.card : ℝ)
              ≤ (((filterIn (seq (j + 1)).I (seq (j + 1)).ε u (seq j).ε U).card : ℝ) /
                  ((stp j).b : ℝ)) * A := h1
            _ ≤ (F * Metric.diam U) * A := mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = A * F * Metric.diam U := by ring
        have hA_nonneg : 0 ≤ A := by positivity
        have hF_nonneg : 0 ≤ F := by
          have hLp : 0 < (seq j).L := (seq j).hm.trans_le (seq j).hmL
          have hmp : 0 < (seq j).m := (seq j).hm
          have hεp : 0 < (seq j).ε := (seq j).hε
          positivity
        have hmin : ((filterHit (seq J).I (seq J).ε U).card : ℝ) / ((seq J).I.card : ℝ) ≤
            A ^ (1 - s) * (A * F * Metric.diam U) ^ s :=
          (le_min hbound1 hbound2).trans
            (min_le_rpow_mul_rpow hA_nonneg (by positivity [Metric.diam_nonneg (s := U)]) hs0 hs1)
        have hprod : A ^ (1 - s) * (A * F * Metric.diam U) ^ s =
            (A * F ^ s) * (Metric.diam U) ^ s := by
          have hAp : 0 < A := inv_pos.mpr (Nat.cast_pos.mpr (seq j).hI_ne.card_pos)
          rw [Real.mul_rpow (by positivity) Metric.diam_nonneg,
            Real.mul_rpow hA_nonneg hF_nonneg]
          calc A ^ (1 - s) * (A ^ s * F ^ s * (Metric.diam U) ^ s)
              = (A ^ (1 - s) * A ^ s) * F ^ s * (Metric.diam U) ^ s := by ring
            _ = (A * F ^ s) * (Metric.diam U) ^ s := by
                rw [← Real.rpow_add hAp, show (1 - s) + s = 1 by ring, Real.rpow_one]
        have hAF_le : A * F ^ s ≤ 1 := by
          have hm0 := (stp (j - 1)).hmass
          have hjj : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
          have hjj2 : j - 1 + 2 = j + 1 := by omega
          rw [hjj, hjj2] at hm0
          exact hm0
        calc ((filterHit (seq J).I (seq J).ε U).card : ℝ) / ((seq J).I.card : ℝ)
            ≤ (A * F ^ s) * (Metric.diam U) ^ s := by rwa [← hprod]
          _ ≤ 1 * (Metric.diam U) ^ s := mul_le_mul_of_nonneg_right hAF_le (by positivity)
          _ ≤ C * (Metric.diam U) ^ s :=
              mul_le_mul_of_nonneg_right (le_max_left 1 (((seq 1).Δ) ^ (-s)))
                (Real.rpow_nonneg Metric.diam_nonneg s)
      · push Not at hhit
        have hzero : filterHit (seq j).I (seq j).ε U = ∅ := by
          ext u
          simp only [mem_filterHit, Finset.notMem_empty, iff_false, not_and]
          intro hu hne
          exact hne.ne_empty (hhit u hu)
        have hle := hmass_le (by omega : j ≤ J) U
        rw [hzero, Finset.card_empty, Nat.cast_zero, zero_div] at hle
        exact hle.trans (mul_nonneg hC_pos.le (Real.rpow_nonneg Metric.diam_nonneg s))
  have hμ_pos : 0 < μH[s] K := by
    let ε_gap : ℝ := 1 / (4 * (3 : ℝ) ^ s * C)
    have hε_pos : 0 < ε_gap := by positivity
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε_pos) ?_
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le (1 : ℝ≥0∞) zero_lt_one ?_
    refine le_iInf fun t => le_iInf fun ht_cov => le_iInf fun ht_diam => ?_
    by_contra hlt
    push Not at hlt
    have hU_exists : ∀ n : ℕ, ∃ U : Set ℝ, IsOpen U ∧ Bornology.IsBounded U ∧
        t n ⊆ U ∧ (U.Nonempty → 0 < Metric.diam U) ∧
        (Metric.diam U) ^ s ≤ (3 : ℝ) ^ s * (Metric.ediam (t n)).toReal ^ s +
          ε_gap / (2 : ℝ) ^ (n + 2) := by
      intro n
      by_cases hne : (t n).Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hfin : Metric.ediam (t n) ≠ ⊤ := ((ht_diam n).trans_lt ENNReal.one_lt_top).ne
        have hbd : Bornology.IsBounded (t n) := Metric.isBounded_iff_ediam_ne_top.mpr hfin
        set d : ℝ := Metric.diam (t n)
        have hd_eq : (Metric.ediam (t n)).toReal = d := rfl
        by_cases hd0 : d = 0
        · set δ : ℝ := (ε_gap / (2 : ℝ) ^ (n + 2)) ^ (1 / s) / 2
          have hδ_pos : 0 < δ := by positivity
          refine ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.isBounded_ball, ?_, ?_, ?_⟩
          · intro y hy
            have hdy : dist y x ≤ d := Metric.dist_le_diam_of_mem hbd hy hx
            rw [hd0] at hdy
            exact lt_of_le_of_lt hdy hδ_pos
          · intro _
            have h1 : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ_pos
            have h2 : x + δ / 2 ∈ Metric.ball x δ := by
              rw [Metric.mem_ball, Real.dist_eq]
              rw [show x + δ / 2 - x = δ / 2 by ring, abs_of_pos (by linarith)]
              linarith
            have hdx : dist (x + δ / 2) x = δ / 2 := by
              rw [Real.dist_eq]; ring_nf; rw [abs_of_pos (by linarith)]
            linarith [Metric.dist_le_diam_of_mem Metric.isBounded_ball h2 h1]
          · have hdu : Metric.diam (Metric.ball x δ) ≤ 2 * δ := Metric.diam_ball hδ_pos.le
            have h2δ : 2 * δ = (ε_gap / (2 : ℝ) ^ (n + 2)) ^ (1 / s) := by
              dsimp only [δ]; ring
            calc (Metric.diam (Metric.ball x δ)) ^ s
                ≤ (2 * δ) ^ s := Real.rpow_le_rpow Metric.diam_nonneg hdu hs0.le
              _ = ε_gap / (2 : ℝ) ^ (n + 2) := by
                  rw [h2δ, ← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
              _ ≤ (3 : ℝ) ^ s * (Metric.ediam (t n)).toReal ^ s + ε_gap / (2 : ℝ) ^ (n + 2) := by
                  simp [hd_eq, hd0, Real.zero_rpow hs0.ne']
        · have hdp : 0 < d := lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hd0)
          refine ⟨Metric.ball x (3 * d / 2), Metric.isOpen_ball, Metric.isBounded_ball, ?_, ?_, ?_⟩
          · intro y hy
            have hdy : dist y x ≤ d := Metric.dist_le_diam_of_mem hbd hy hx
            change dist y x < 3 * d / 2
            linarith
          · intro _
            have h1 : x ∈ Metric.ball x (3 * d / 2) := Metric.mem_ball_self (by linarith)
            have h2 : x + d ∈ Metric.ball x (3 * d / 2) := by
              rw [Metric.mem_ball, Real.dist_eq]
              rw [show x + d - x = d by ring, abs_of_pos hdp]
              linarith
            have hdx : dist (x + d) x = d := by rw [Real.dist_eq]; simp [abs_of_pos hdp]
            linarith [Metric.dist_le_diam_of_mem Metric.isBounded_ball h2 h1]
          · have hdu : Metric.diam (Metric.ball x (3 * d / 2)) ≤ 3 * d := by
              have := Metric.diam_ball (x := x) (by linarith : 0 ≤ 3 * d / 2)
              linarith
            calc (Metric.diam (Metric.ball x (3 * d / 2))) ^ s
                ≤ (3 * d) ^ s := Real.rpow_le_rpow Metric.diam_nonneg hdu hs0.le
              _ = (3 : ℝ) ^ s * (Metric.ediam (t n)).toReal ^ s := by
                  rw [hd_eq, Real.mul_rpow (by norm_num) hdp.le]
              _ ≤ (3 : ℝ) ^ s * (Metric.ediam (t n)).toReal ^ s + ε_gap / (2 : ℝ) ^ (n + 2) := by
                  linarith [show 0 < ε_gap / (2 : ℝ) ^ (n + 2) by positivity]
      · refine ⟨∅, isOpen_empty, Bornology.isBounded_empty, by
          rw [Set.not_nonempty_iff_eq_empty.mp hne], by simp, ?_⟩
        simp [Real.zero_rpow hs0.ne']
        positivity
    choose U hU_open hU_bd hU_sub hU_diam_pos hU_pow using hU_exists
    have hK_open_cov : K ⊆ ⋃ n : ℕ, U n := ht_cov.trans (iUnion_mono hU_sub)
    obtain ⟨F, hF⟩ := hK_compact.elim_finite_subcover U hU_open hK_open_cov
    let V : Set ℝ := ⋃ n ∈ F, U n
    have hV_open : IsOpen V := isOpen_biUnion fun n _ => hU_open n
    have hK0_cov : Klev 0 ⊆ V ∪ ⋃ j : ℕ, (Klev j)ᶜ := by
      intro x _
      by_cases hxK : x ∈ K
      · exact Or.inl (hF hxK)
      · right
        simp only [K, mem_iInter, not_forall] at hxK
        exact mem_iUnion.mpr hxK
    obtain ⟨G, hG⟩ := (hKlev_compact 0).elim_finite_subcover
      (fun o : Option ℕ => o.elim V (fun j => (Klev j)ᶜ))
      (fun o => match o with
        | none => hV_open
        | some j => (hKlev_compact j).isClosed.isOpen_compl)
      (by
        intro x hx
        rcases hK0_cov hx with hxv | hxnot
        · exact mem_iUnion.mpr ⟨none, hxv⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hxnot
          exact mem_iUnion.mpr ⟨some j, hj⟩)
    let J₀ : ℕ := G.sup fun o => o.elim 0 id
    have hKJ0 : Klev J₀ ⊆ V := by
      intro x hx
      have hx0 : x ∈ Klev 0 := hKlev_le (Nat.zero_le J₀) hx
      obtain ⟨o, hoG, hxo⟩ := mem_iUnion₂.mp (hG hx0)
      cases o with
      | none => exact hxo
      | some j =>
          have hj_le : j ≤ J₀ := Finset.le_sup (f := fun o : Option ℕ => o.elim 0 id) hoG
          exact (hxo (hKlev_le hj_le hx)).elim
    have hJ_exists : ∀ n : ℕ, ∃ j : ℕ, (U n).Nonempty ∧ (seq j).Δ ≤ Metric.diam (U n) ∨
        ¬ (U n).Nonempty := by
      intro n
      by_cases hne : (U n).Nonempty
      · obtain ⟨j, hj⟩ := (hΔ_tendsto.eventually_le_const (hU_diam_pos n hne)).exists
        exact ⟨j, Or.inl ⟨hne, hj⟩⟩
      · exact ⟨0, Or.inr hne⟩
    choose jOf hjOf_or using hJ_exists
    have hjOf : ∀ n : ℕ, (U n).Nonempty → (seq (jOf n)).Δ ≤ Metric.diam (U n) :=
      fun n hne => (hjOf_or n).elim And.right (fun h => (h hne).elim)
    let J : ℕ := max J₀ (F.sup jOf)
    have hKJ : Klev J ⊆ V := (hKlev_le (le_max_left _ _)).trans hKJ0
    have hcov_card : (seq J).I.card ≤ ∑ n ∈ F, (filterHit (seq J).I (seq J).ε (U n)).card := by
      have hsub : (seq J).I ⊆ F.biUnion fun n => filterHit (seq J).I (seq J).ε (U n) := by
        intro u hu
        have hxu : u ∈ Klev J := mem_biUnion hu ⟨le_rfl, by linarith [(seq J).hε]⟩
        obtain ⟨n, hnF, hnU⟩ := mem_iUnion₂.mp (hKJ hxu)
        exact Finset.mem_biUnion.mpr ⟨n, hnF,
          mem_filterHit.mpr ⟨hu, ⟨u, ⟨le_rfl, by linarith [(seq J).hε]⟩, hnU⟩⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h1_le : (1 : ℝ) ≤ ∑ n ∈ F,
        ((filterHit (seq J).I (seq J).ε (U n)).card : ℝ) / ((seq J).I.card : ℝ) := by
      have hpos : (0 : ℝ) < ((seq J).I.card : ℝ) := Nat.cast_pos.mpr (seq J).hI_ne.card_pos
      rw [← Finset.sum_div, one_le_div hpos]
      exact_mod_cast hcov_card
    have hsum_le_pow : ∑ n ∈ F, ((filterHit (seq J).I (seq J).ε (U n)).card : ℝ) / ((seq J).I.card : ℝ) ≤
        C * ∑ n ∈ F, (Metric.diam (U n)) ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hnF => ?_
      by_cases hne : (U n).Nonempty
      · have hj_le : jOf n ≤ J := (Finset.le_sup hnF).trans (le_max_right _ _)
        exact hmass_set (U n) (hU_bd n) (hU_diam_pos n hne) J ((hΔ_mono hj_le).trans (hjOf n hne))
      · have hzero : filterHit (seq J).I (seq J).ε (U n) = ∅ := by
          ext u
          simp [mem_filterHit, Set.not_nonempty_iff_eq_empty.mp hne]
        rw [hzero, Finset.card_empty, Nat.cast_zero, zero_div]
        positivity [Metric.diam_nonneg (s := U n)]
    have hsum_t_lt : ∑ n ∈ F, (Metric.ediam (t n)).toReal ^ s < ε_gap := by
      have h1 : (∑ n ∈ F, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s) ≤
          ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s := ENNReal.sum_le_tsum F
      have h2 : ∑ n ∈ F, ENNReal.ofReal ((Metric.ediam (t n)).toReal ^ s) ≤
          ∑ n ∈ F, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hne : (t n).Nonempty
        · have hfin : Metric.ediam (t n) ≠ ⊤ := ((ht_diam n).trans_lt ENNReal.one_lt_top).ne
          rw [ciSup_pos hne, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs0.le,
            ENNReal.ofReal_toReal hfin]
        · simp [Set.not_nonempty_iff_eq_empty.mp hne, Real.zero_rpow hs0.ne']
      have h3 : ENNReal.ofReal (∑ n ∈ F, (Metric.ediam (t n)).toReal ^ s) <
          ENNReal.ofReal ε_gap := by
        calc ENNReal.ofReal (∑ n ∈ F, (Metric.ediam (t n)).toReal ^ s)
            = ∑ n ∈ F, ENNReal.ofReal ((Metric.ediam (t n)).toReal ^ s) :=
              ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
          _ ≤ ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s := h2.trans h1
          _ < ENNReal.ofReal ε_gap := hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp h3
    have hgeom : ∑ n ∈ F, ε_gap / (2 : ℝ) ^ (n + 2) ≤ ε_gap / 2 := by
      have hsum_r : (∑ n ∈ F, (1 / 2 : ℝ) ^ (n + 2)) ≤ 1 / 2 := by
        have h1 := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp_injective
          (show Function.Injective (fun n : ℕ => n + 2) from fun _ _ h => Nat.add_right_cancel h)
        calc ∑ n ∈ F, (1 / 2 : ℝ) ^ (n + 2)
            ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) := h1.sum_le_tsum F (fun _ _ => by positivity)
          _ = (1 / 4 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
              have : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) = fun n => (1 / 4) * (1 / 2) ^ n := by
                funext n; rw [pow_add]; ring
              rw [this, tsum_mul_left]
          _ = 1 / 2 := by
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      calc ∑ n ∈ F, ε_gap / (2 : ℝ) ^ (n + 2)
          = ε_gap * ∑ n ∈ F, (1 / 2 : ℝ) ^ (n + 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
            rw [one_div_pow]; ring
        _ ≤ ε_gap * (1 / 2) := mul_le_mul_of_nonneg_left hsum_r hε_pos.le
        _ = ε_gap / 2 := by ring
    have hfinal : (1 : ℝ) < 1 := by
      calc (1 : ℝ)
          ≤ C * ∑ n ∈ F, (Metric.diam (U n)) ^ s := h1_le.trans hsum_le_pow
        _ ≤ C * ∑ n ∈ F, ((3 : ℝ) ^ s * (Metric.ediam (t n)).toReal ^ s +
              ε_gap / (2 : ℝ) ^ (n + 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hU_pow n) hC_pos.le
        _ = C * (3 : ℝ) ^ s * (∑ n ∈ F, (Metric.ediam (t n)).toReal ^ s) +
              C * (∑ n ∈ F, ε_gap / (2 : ℝ) ^ (n + 2)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        _ < C * (3 : ℝ) ^ s * ε_gap + C * (ε_gap / 2) := by
            have h1 : C * (3 : ℝ) ^ s * (∑ n ∈ F, (Metric.ediam (t n)).toReal ^ s) <
                C * (3 : ℝ) ^ s * ε_gap :=
              mul_lt_mul_of_pos_left hsum_t_lt (by positivity)
            have h2 : C * (∑ n ∈ F, ε_gap / (2 : ℝ) ^ (n + 2)) ≤ C * (ε_gap / 2) :=
              mul_le_mul_of_nonneg_left hgeom hC_pos.le
            linarith
        _ ≤ C * (3 : ℝ) ^ s * ε_gap + C * (3 : ℝ) ^ s * ε_gap := by
            have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs0.le
            nlinarith [mul_pos hC_pos hε_pos]
        _ = 1 / 2 := by simp only [ε_gap]; field_simp; norm_num
        _ < 1 := by norm_num
    exact lt_irrefl _ hfinal
  have hs_dim : ENNReal.ofReal s ≤ dimH K := by
    let snn : ℝ≥0 := ⟨s, hs0.le⟩
    have hne : μH[(snn : ℝ)] K ≠ 0 := hμ_pos.ne'
    have h1 : (snn : ℝ≥0∞) ≤ dimH K := le_dimH_of_hausdorffMeasure_ne_zero hne
    rw [ENNReal.ofReal_eq_coe_nnreal hs0.le]
    exact h1
  exact hs_dim.trans (dimH_mono hK_sub)

private lemma dimH_lower_bound {a : ℝ≥0∞} (ha : a ∈ Ioo (0 : ℝ≥0∞) 1)
    (p q : ℕ → ℝ[X]) (h : ∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ Polynomial.C c * q n) :
    a ≤ dimH {x : ℝ | ∀ n, (p n).eval x / (q n).eval x ∈ falconerSet a.toReal} := by
  have hα0 : 0 < a.toReal := ENNReal.toReal_pos ha.1.ne' (ha.2.trans_le le_top).ne
  have hα1 : a.toReal < 1 := by
    have := ENNReal.toReal_strict_mono (by simp) ha.2
    simpa using this
  have ha_eq : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal (ha.2.trans_le le_top).ne
  refine le_of_forall_lt fun r hr => ?_
  by_cases hr0 : r = 0
  · subst hr0
    have hα_half : (0 : ℝ) < a.toReal / 2 := by linarith
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hα_half) ?_
    exact dimH_lower_bound_aux hα0 hα1 hα_half (by linarith) p q h
  have hr_ne_top : r ≠ ⊤ := (hr.trans_le le_top).ne
  have hr_lt_α : r.toReal < a.toReal :=
    ENNReal.toReal_strict_mono (ha.2.trans_le le_top).ne hr
  let s : ℝ := (r.toReal + a.toReal) / 2
  have hs0 : 0 < s := by
    have : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_ne_top
    linarith [show s = (r.toReal + a.toReal) / 2 from rfl]
  have hsα : s < a.toReal := by linarith [show s = (r.toReal + a.toReal) / 2 from rfl]
  have hrs : r < ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_toReal hr_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hs0).mpr (by linarith [show s = (r.toReal + a.toReal) / 2 from rfl])
  exact lt_of_lt_of_le hrs (dimH_lower_bound_aux hα0 hα1 hs0 hsα p q h)

end OMA.Proof_Erdos1154_ii_R3_H1

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_ii_R3.H1 := by
  intro a ha
  exact ⟨OMA.Proof_Erdos1154_ii_R3_H1.falconerSet a.toReal,
    OMA.Proof_Erdos1154_ii_R3_H1.isGδ_falconerSet a.toReal,
    OMA.Proof_Erdos1154_ii_R3_H1.dimH_falconerSet_le ha,
    OMA.Proof_Erdos1154_ii_R3_H1.dimH_lower_bound ha⟩
