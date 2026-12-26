import OMAReductions.R_mo_433042_R1
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

-- Credit: @longvvy

open MeasureTheory Filter Set OMA.S_mo_433042
open scoped ContDiff ENNReal

noncomputable section
namespace Tail433042

/- Along a fixed direction v we use the backward difference and the average
over the segment from x to x-v. Testing against translated smooth functions
gives D_v^(k-1) (diff v u) = avg v g whenever D_v^k u = g weakly.
Only the two functions in this identity need local integrability. -/

variable {d : ℕ}

abbrev seg : Measure ℝ := volume.restrict (Ioc 0 1)

local instance segProb : IsProbabilityMeasure seg := by
  constructor
  simp [seg]

lemma inSeg : ∀ᵐ t ∂seg, t ∈ Icc (0 : ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ⟨ht.1.le, ht.2⟩

def avg (v : Space d) (f : Space d → ℝ) (x : Space d) :=
  ∫ t, f (x - t • v) ∂seg

def diff (v : Space d) (f : Space d → ℝ) (x : Space d) :=
  f x - f (x - v)

def dir (k : ℕ) (v : Space d) (φ : Space d → ℝ) (x : Space d) :=
  iteratedFDeriv ℝ k φ x (fun _ => v)

def weak (k : ℕ) (v : Space d) (u g : Space d → ℝ) :=
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, u x * dir k v φ x) = (-1 : ℝ)^k * (∫ x, g x * φ x)

variable {φ f u g : Space d → ℝ} {v : Space d} {k : ℕ}

lemma dir_cont (hφ : ContDiff ℝ ∞ φ) (k : ℕ) (v : Space d) :
    Continuous (dir k v φ) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space d) ℝ
    (fun _ => v)).continuous.comp (hφ.continuous_iteratedFDeriv (m := k) (mod_cast (ENat.natCast_lt_top k).le))

lemma dir_cpt (hc : HasCompactSupport φ) (k : ℕ) (v : Space d) :
    HasCompactSupport (dir k v φ) :=
  (hc.iteratedFDeriv (𝕜 := ℝ) k).comp_left
    (g := fun A : (Space d [×k]→L[ℝ] ℝ) => A (fun _ => v)) rfl

lemma dir_ftc (hφ : ContDiff ℝ ∞ φ) (k : ℕ) (v x : Space d) :
    (∫ t, dir (k+1) v φ (x + t • v) ∂seg) = dir k v φ (x+v) - dir k v φ x := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => dir k v φ (x + s • v))
      (dir (k+1) v φ (x + t • v)) t := by
    have ha : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Space d) ℝ (fun _ => v)
    have he := (hφ.differentiable_iteratedFDeriv (m := k) (mod_cast ENat.natCast_lt_top k) (x + t • v)).hasFDerivAt
    unfold dir
    rw [iteratedFDeriv_succ_apply_left]
    exact L.hasFDerivAt.comp_hasDerivAt t (he.comp_hasDerivAt t ha)
  have hct : Continuous (fun s : ℝ => dir (k+1) v φ (x + s • v)) :=
    (dir_cont hφ _ _).comp (continuous_const.add (continuous_id.smul continuous_const))
  unfold seg
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hct.intervalIntegrable _ _)]
  simp

lemma shifted_local (hf : LocallyIntegrable f volume) (v : Space d) :
    LocallyIntegrable (fun x => f (x - v)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hc : Continuous (fun x : Space d => x - v) := continuous_id.sub continuous_const
  have he : MeasurableEmbedding (fun x : Space d => x - v) :=
    (Homeomorph.subRight v).measurableEmbedding
  exact (((measurePreserving_sub_right volume v).integrableOn_comp_preimage he).2
    (hf.integrableOn_isCompact (hK.image hc))).mono_set (fun x hx => mem_image_of_mem _ hx)

lemma shifted_int (hf : Integrable f volume) (hm : Measurable f) (v : Space d) :
    Integrable (fun z : Space d × ℝ => f (z.1 - z.2 • v)) (volume.prod seg) := by
  have h : Measurable (fun z : Space d × ℝ => f (z.1 - z.2 • v)) :=
    hm.comp (measurable_fst.sub (measurable_snd.smul measurable_const))
  refine (integrable_prod_iff' h.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact Eventually.of_forall fun t =>
      (measurePreserving_sub_right volume (t • v)).integrable_comp_of_integrable hf
  · apply (integrable_const (μ := seg) (∫ x, ‖f x‖)).congr
    exact Eventually.of_forall fun t => (integral_sub_right_eq_self (fun x => ‖f x‖) (t • v)).symm

lemma int_pair (hf : LocallyIntegrable f volume) (hm : Measurable f)
    (hφ : Measurable φ) (hc : HasCompactSupport φ)
    {C : ℝ} (hb : ∀ x, ‖φ x‖ ≤ C) (a b : Space d) :
    Integrable (fun z : Space d × ℝ => f (z.1 - z.2 • a) * φ (z.1 + z.2 • b))
      (volume.prod seg) := by
  let L := (fun z : Space d × ℝ => z.1 - z.2 • b - z.2 • a) ''
    (tsupport φ ×ˢ Icc (0 : ℝ) 1)
  have hL : IsCompact L := (hc.prod isCompact_Icc).image (by fun_prop)
  have hi := (hf.integrableOn_isCompact hL).integrable_indicator hL.measurableSet
  have hmφ : Measurable (fun z : Space d × ℝ => φ (z.1 + z.2 • b)) :=
    hφ.comp (by fun_prop : Measurable (fun z : Space d × ℝ => z.1 + z.2 • b))
  apply ((shifted_int hi (hm.indicator hL.measurableSet) a).mul_bdd
    hmφ.aestronglyMeasurable (Eventually.of_forall fun z => hb _)).congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae inSeg] with z hz
  by_cases h : φ (z.1 + z.2 • b) = 0
  · simp [h]
  have hmem : z.1 - z.2 • a ∈ L :=
    ⟨(z.1 + z.2 • b, z.2), ⟨subset_tsupport φ h, hz⟩, by simp⟩
  simp [hmem]

lemma int_avg (hf : LocallyIntegrable f volume) (hm : Measurable f)
    (hφ : Measurable φ) (hc : HasCompactSupport φ)
    {C : ℝ} (hb : ∀ x, ‖φ x‖ ≤ C) (v : Space d) :
    Integrable (fun z : Space d × ℝ => f (z.1 - z.2 • v) * φ z.1)
      (volume.prod seg) := by
  simpa only [smul_zero, add_zero] using int_pair hf hm hφ hc hb v 0

lemma avg_local (hf : LocallyIntegrable f volume) (hm : Measurable f) (v : Space d) :
    LocallyIntegrable (avg v f) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  let ψ := K.indicator (fun _ : Space d => (1 : ℝ))
  have hp : Measurable ψ := measurable_const.indicator hK.measurableSet
  have hc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact hK
    support_indicator_subset
  have hb (x) : ‖ψ x‖ ≤ 1 := by
    by_cases h : x ∈ K <;> simp [ψ, h]
  rw [← integrable_indicator_iff hK.measurableSet]
  apply (int_avg hf hm hp hc hb v).integral_prod_left.congr
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ K <;> simp [ψ, hx, avg]

lemma avg_meas (hm : Measurable f) (v : Space d) : Measurable (avg v f) := by
  have h : Measurable (fun z : Space d × ℝ => f (z.1 - z.2 • v)) :=
    hm.comp (measurable_fst.sub (measurable_snd.smul measurable_const))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := seg)).measurable

lemma shift_pair (f φ : Space d → ℝ) (v : Space d) :
    (∫ x, f (x - v) * φ x) = ∫ x, f x * φ (x + v) := by
  simpa only [sub_add_cancel] using
    integral_sub_right_eq_self (fun x => f x * φ (x + v)) v

lemma avg_pair (hf : LocallyIntegrable f volume) (hm : Measurable f)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (v : Space d) :
    (∫ x, avg v f x * φ x) = ∫ t, ∫ x, f x * φ (x + t • v) ∂volume ∂seg := by
  obtain ⟨C, hb⟩ := hc.exists_bound_of_continuous hφ
  simp only [avg, ← integral_mul_const]
  rw [integral_integral_swap (int_avg hf hm hφ.measurable hc hb v)]
  exact integral_congr_ae (Eventually.of_forall fun t => shift_pair f φ (t • v))

lemma diff_pair (hf : LocallyIntegrable f volume) (hm : Measurable f)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (k : ℕ) (v : Space d) :
    (∫ x, diff v f x * dir k v φ x) =
      -(∫ t, ∫ x, f x * dir (k+1) v φ (x + t • v) ∂volume ∂seg) := by
  have ht := dir_cont hφ (k+1) v
  have hs := dir_cpt hc (k+1) v
  obtain ⟨C, hb⟩ := hs.exists_bound_of_continuous ht
  have hi : Integrable (fun z : Space d × ℝ =>
      f z.1 * dir (k+1) v φ (z.1 + z.2 • v)) (volume.prod seg) := by
    simpa only [smul_zero, sub_zero] using int_pair hf hm ht.measurable hs hb 0 v
  have hA : Integrable (fun x => f x * dir k v φ x) :=
    hf.integrable_smul_right_of_hasCompactSupport (dir_cont hφ k v) (dir_cpt hc k v)
  have hB : Integrable (fun x => f (x-v) * dir k v φ x) :=
    (shifted_local hf v).integrable_smul_right_of_hasCompactSupport (dir_cont hφ k v)
      (dir_cpt hc k v)
  have hD : Integrable (fun x => f x * dir k v φ (x+v)) :=
    hf.integrable_smul_right_of_hasCompactSupport
      ((dir_cont hφ k v).comp (Homeomorph.addRight v).continuous)
      ((dir_cpt hc k v).comp_homeomorph (Homeomorph.addRight v))
  rw [← integral_integral_swap hi]
  simp only [diff, sub_mul, integral_const_mul, dir_ftc hφ, mul_sub]
  rw [integral_sub hA hB, shift_pair, integral_sub hD hA, neg_sub]

-- One difference lowers the weak derivative order by one.
lemma weak_step (hu : LocallyIntegrable u volume) (hmu : Measurable u)
    (hg : LocallyIntegrable g volume) (hmg : Measurable g) (hw : weak (k+1) v u g) :
    weak k v (diff v u) (avg v g) := by
  intro φ hφ hc
  rw [diff_pair hu hmu hφ hc, avg_pair hg hmg hφ.continuous hc]
  have he (t : ℝ) : (∫ x, u x * dir (k+1) v φ (x + t • v)) =
      (-1 : ℝ)^(k+1) * ∫ x, g x * φ (x + t • v) := by
    simpa only [dir, iteratedFDeriv_comp_add_right] using
      hw (fun x => φ (x + t • v)) (hφ.comp (contDiff_id.add contDiff_const))
        (hc.comp_homeomorph (Homeomorph.addRight (t • v)))
  simp only [he, integral_const_mul, pow_succ]
  ring

variable {q D : ℝ≥0∞} {ν : Measure (Space d)}

lemma norm_pow {α : Type} [MeasurableSpace α] {μ : Measure α}
    (hq : 1 ≤ q) (ht : q ≠ ⊤) (f : α → ℝ) :
    eLpNorm f q μ ^ q.toReal = ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂μ := by
  have hz := ne_of_gt (zero_lt_one.trans_le hq)
  rw [eLpNorm_eq_eLpNorm' hz ht, lintegral_rpow_enorm_eq_rpow_eLpNorm'
    (ENNReal.toReal_pos hz ht)]

lemma avg_bound [SFinite ν] (hq : 1 ≤ q) (ht : q ≠ ⊤)
    {F : Space d → ℝ → ℝ} (hm : Measurable (Function.uncurry F))
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, eLpNorm (fun x => F x t) q ν ≤ D) :
    eLpNorm (fun x => ∫ t, F x t ∂seg) q ν ≤ D := by
  have hpos := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hq)) ht
  rw [← ENNReal.rpow_le_rpow_iff hpos, norm_pow hq ht]
  calc
    _ ≤ ∫⁻ x, ∫⁻ t, ‖F x t‖ₑ ^ q.toReal ∂seg ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← norm_pow hq ht (F x)]
      apply ENNReal.rpow_le_rpow _ hpos.le
      have hm' : Measurable (F x) := hm.comp (measurable_const.prodMk measurable_id)
      apply le_trans _ (eLpNorm_le_eLpNorm_of_exponent_le hq hm'.aestronglyMeasurable)
      rw [eLpNorm_one_eq_lintegral_enorm]
      exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ t, ∫⁻ x, ‖F x t‖ₑ ^ q.toReal ∂ν ∂seg :=
      lintegral_lintegral_swap (hm.enorm.pow_const _).aemeasurable
    _ ≤ ∫⁻ _t, D ^ q.toReal ∂seg := by
      apply lintegral_mono_ae
      filter_upwards [inSeg] with t ht'
      rw [← norm_pow hq ht (fun x => F x t)]
      exact ENNReal.rpow_le_rpow (hF t ht') hpos.le
    _ = _ := by simp

lemma shift_meas (h : Measurable f) (a : Space d) : Measurable (fun x => f (x-a)) :=
  h.comp (measurable_id.sub measurable_const)

-- Control the zeroth translate from all translates one to k steps back
-- and from the derivative on the full segment. The induction uses the
-- triangle inequality twice and costs at most a factor of three per step.
lemma weak_bound [SFinite ν] (hν : ν ≪ volume) (hq : 1 ≤ q) (ht : q ≠ ⊤)
    (hu : LocallyIntegrable u volume) (hmu : Measurable u)
    (hg : LocallyIntegrable g volume) (hmg : Measurable g) (hw : weak k v u g)
    (bu : ∀ r : ℝ, 1 ≤ r → r ≤ k → eLpNorm (fun x => u (x-r • v)) q ν ≤ D)
    (bg : ∀ r : ℝ, 0 ≤ r → r ≤ k → eLpNorm (fun x => g (x-r • v)) q ν ≤ D) :
    eLpNorm u q ν ≤ 3^k * D := by
  induction k generalizing u g D with
  | zero =>
    have he : u =ᵐ[volume] g := by
      apply ae_eq_of_integral_contDiff_smul_eq hu hg
      intro φ hφ hc
      simpa only [dir, iteratedFDeriv_zero_apply, pow_zero, one_mul, smul_eq_mul,
        mul_comm] using hw φ hφ hc
    rw [eLpNorm_congr_ae (hν.ae_le he)]
    simpa using bg 0 le_rfl (by simp)
  | succ k ih =>
    have hdm : Measurable (diff v u) := hmu.sub (shift_meas hmu v)
    have bd (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ k) :
        eLpNorm (fun x => diff v u (x-r • v)) q ν ≤ D+D := by
      have he : (fun x => diff v u (x-r • v)) =
          (fun x => u (x-r • v)) - (fun x => u (x-(r+1) • v)) := by
        ext x
        simp only [diff, Pi.sub_apply, add_smul, one_smul, sub_sub]
      rw [he]
      exact (eLpNorm_sub_le (shift_meas hmu _).aestronglyMeasurable
        (shift_meas hmu _).aestronglyMeasurable hq).trans
          (add_le_add (bu _ hr (by push_cast; linarith))
            (bu _ (by linarith) (by push_cast; linarith)))
    have ba (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ k) :
        eLpNorm (fun x => avg v g (x-r • v)) q ν ≤ D+D := by
      refine avg_bound (F := fun x t => g (x-r • v-t • v)) hq ht ?_ ?_
      · exact hmg.comp (by unfold Function.uncurry; fun_prop :
          Measurable (Function.uncurry (fun (x : Space d) (t : ℝ) => x-r • v-t • v)))
      intro t ht'
      simp only [sub_sub, ← add_smul]
      exact (bg (r+t) (add_nonneg hr ht'.1) (by push_cast; linarith [ht'.2])).trans
        le_self_add
    have b := ih (hu.sub (shifted_local hu v)) hdm (avg_local hg hmg v)
      (avg_meas hmg v) (weak_step hu hmu hg hmg hw) bd ba
    have b' : eLpNorm (fun x => u (x-v)) q ν ≤ D := by
      simpa using bu 1 le_rfl (by push_cast; simp)
    have he : diff v u + (fun x => u (x-v)) = u := by ext; simp [diff]
    calc
      _ = eLpNorm (diff v u + (fun x => u (x-v))) q ν := by rw [he]
      _ ≤ _ := eLpNorm_add_le hdm.aestronglyMeasurable
        (shift_meas hmu v).aestronglyMeasurable hq
      _ ≤ 3^k * (D+D) + 3^k * D :=
        add_le_add b (b'.trans (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))))
      _ = 3^(k+1) * D := by ring

def weight (w : Space d → ℝ) : Measure (Space d) :=
  volume.withDensity (fun x => ENNReal.ofReal (w x))

lemma weight_shift {w : Space d → ℝ} {S : Set (Space d)} (hS : MeasurableSet S)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ S, w x ≤ a * w (x-v)) :
    ((weight w).restrict S).map (fun x => x-v) ≤ ENNReal.ofReal a • weight w := by
  let W := fun x => ENNReal.ofReal (w x)
  have hm : Measurable (fun x : Space d => x-v) := measurable_id.sub measurable_const
  refine Measure.le_iff.2 fun A hA => ?_
  let B := (fun x : Space d => x-v) ⁻¹' A
  have hB : MeasurableSet B := hm hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply hB, Measure.smul_apply,
    smul_eq_mul, weight, withDensity_apply _ (hB.inter hS), withDensity_apply _ hA]
  calc
    _ ≤ ∫⁻ x in B ∩ S, ENNReal.ofReal a * W (x-v) := by
      apply setLIntegral_mono' (hB.inter hS)
      intro x hx
      rw [show W (x-v) = ENNReal.ofReal (w (x-v)) from rfl, ← ENNReal.ofReal_mul ha]
      exact ENNReal.ofReal_le_ofReal (h x hx.2)
    _ ≤ ∫⁻ x in B, ENNReal.ofReal a * W (x-v) := lintegral_mono_set inter_subset_left
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hB,
        ← lintegral_indicator hA]
      congr 1
      exact lintegral_sub_right_eq_self (A.indicator W) v

lemma weight_local {w : Space d → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (hq : 1 ≤ q) (hf : MemLp f q (weight w)) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hw.inv₀ (fun x => (hp x).ne')).continuousOn
  have hl : volume.restrict K ≤ ENNReal.ofReal C • weight w := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul, weight,
      withDensity_apply _ hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← setLIntegral_one]
    refine le_trans ?_ (lintegral_mono_set (inter_subset_left (s := A) (t := K)))
    apply setLIntegral_mono' (hA.inter hK.measurableSet)
    intro x hx
    have hb := hC x hx.2
    change ‖(w x)⁻¹‖ ≤ C at hb
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp x))] at hb
    have hc := (inv_pos.mpr (hp x)).le.trans hb
    rw [← ENNReal.ofReal_mul hc, ENNReal.one_le_ofReal]
    exact (inv_le_iff_one_le_mul₀ (hp x)).mp hb
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  exact (hf.of_measure_le_smul ENNReal.ofReal_ne_top hl).integrable hq

lemma weak_scale (hw : weak k v u g) (a : ℝ) : weak k (a • v) u (a^k • g) := by
  intro φ hφ hc
  have he (x : Space d) : dir k (a • v) φ x = a^k * dir k v φ x := by
    simpa [dir, smul_eq_mul] using
      (iteratedFDeriv ℝ k φ x).map_smul_univ (fun _ => a) (fun _ => v)
  simp only [he, Pi.smul_apply, smul_eq_mul, mul_left_comm (u _ ) (a^k),
    mul_assoc (a^k), integral_const_mul, hw φ hφ hc]
  ring

lemma weak_congr {f' g' : Space d → ℝ} (hw : weak k v f g)
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') : weak k v f' g' := by
  intro φ hφ hc
  refine Eq.trans ?_ ((hw φ hφ hc).trans ?_)
  · exact integral_congr_ae (hf.symm.mul (EventuallyEq.refl _ (dir k v φ)))
  · exact congrArg (fun z => (-1 : ℝ)^k * z)
      (integral_congr_ae (hg.mul (EventuallyEq.refl _ φ)))

variable {w : Space d → ℝ} {S : Set (Space d)} {h : ℝ}

lemma shift_gain (hq : 1 ≤ q) (ht : q ≠ ⊤) (hS : MeasurableSet S) (hh : 0 ≤ h)
    (hd : ∀ x ∈ S, w x ≤ h^q.toReal * w (x-v)) (hm : Measurable f) :
    eLpNorm (fun x => f (x-v)) q ((weight w).restrict S) ≤
      ENNReal.ofReal h * eLpNorm f q (weight w) := by
  have hp := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hq)) ht
  have hb := weight_shift hS (Real.rpow_nonneg hh _) hd
  have ha : Measurable (fun x : Space d => x-v) := measurable_id.sub measurable_const
  change eLpNorm (f ∘ (fun x => x-v)) _ _ ≤ _
  rw [← eLpNorm_map_measure hm.aestronglyMeasurable ha.aemeasurable]
  apply le_trans (eLpNorm_le_of_measure_le_smul hb)
  rw [smul_eq_mul, one_div, ENNReal.toReal_inv,
    ← ENNReal.ofReal_rpow_of_nonneg hh hp.le, ENNReal.rpow_rpow_inv hp.ne']

lemma rep (hw : Continuous w) (hp : ∀ x, 0 < w x) (hq : 1 ≤ q)
    (hf : MemLp f q (weight w)) {C : ℝ} (hb : lpNorm f q (weight w) ≤ C) :
    ∃ F : Space d → ℝ, Measurable F ∧ LocallyIntegrable F volume ∧
      f =ᵐ[volume] F ∧ eLpNorm F q (weight w) ≤ ENNReal.ofReal C := by
  have ha : volume ≪ weight w :=
    withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  have he := hf.aestronglyMeasurable.ae_eq_mk
  refine ⟨_, hf.aestronglyMeasurable.measurable_mk,
    (weight_local hw hp hq hf).congr (ha.ae_le he), ha.ae_le he, ?_⟩
  rw [← eLpNorm_congr_ae he, ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
    toReal_eLpNorm hf.aestronglyMeasurable]
  exact ENNReal.ofReal_le_ofReal hb

-- A weighted estimate on any region where the indicated translations
-- improve the density by a factor h^p after the first full step.
lemma region_bound (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (hq : 1 ≤ q) (ht : q ≠ ⊤) (hk : 1 ≤ k)
    (hS : MeasurableSet S) (hh : 0 < h) (hh' : h ≤ 1)
    {a : ℝ} (ha : |a| = h)
    (hv : ∀ r : ℝ, 0 ≤ r → r ≤ k → ∀ x ∈ S, w x ≤ w (x-r • a • v))
    (hv' : ∀ r : ℝ, 1 ≤ r → r ≤ k → ∀ x ∈ S,
      w x ≤ h^q.toReal * w (x-r • a • v))
    (hu : MemLp u q (weight w)) (hg : MemLp g q (weight w)) (hd : weak k v u g)
    {C : ℝ} (bu : lpNorm u q (weight w) ≤ C) (bg : lpNorm g q (weight w) ≤ C) :
    eLpNorm u q ((weight w).restrict S) ≤ 3^k * (ENNReal.ofReal h * ENNReal.ofReal C) := by
  obtain ⟨U, mU, lU, eU, bU⟩ := rep hw hp hq hu bu
  obtain ⟨G, mG, lG, eG, bG⟩ := rep hw hp hq hg bg
  have hν : (weight w).restrict S ≪ volume :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
      (withDensity_absolutelyContinuous _ _)
  rw [eLpNorm_congr_ae (hν.ae_le eU)]
  have m : Measurable (a^k • G) := measurable_const.smul mG
  let : SFinite (weight w) := by unfold weight; infer_instance
  apply weak_bound hν hq ht lU mU (lG.smul (a^k)) m (weak_scale (weak_congr hd eU eG) a)
  · intro r hr hr'
    exact (shift_gain hq ht hS hh.le (hv' r hr hr') mU).trans (mul_le_mul' le_rfl bU)
  · intro r hr hr'
    have hb : ∀ x ∈ S, w x ≤ (1 : ℝ)^q.toReal * w (x-r • a • v) := by
      simpa using hv r hr hr'
    have H := shift_gain hq ht hS zero_le_one hb mG
    rw [ENNReal.ofReal_one, one_mul] at H
    change eLpNorm (a^k • (fun x => G (x-r • a • v))) _ _ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_pow, ha]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_of_le_one hh.le hh' (Nat.ne_of_gt hk))) (H.trans bG)

-- Apply monotonicity to log ρ(t) + M t, choosing M for a prescribed
-- density ratio b over distance h.
lemma decay {ρ : ℝ → ℝ} (hc : ContDiff ℝ ∞ ρ) (hp : ∀ t, 0 < ρ t)
    (ht : Tendsto (fun t => -deriv (Real.log ∘ ρ) t) atTop atTop)
    (hh : 0 < h) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ T : ℝ, ∀ s t : ℝ, T ≤ s → s ≤ t →
      ρ t ≤ ρ s ∧ (s + h ≤ t → ρ t ≤ b * ρ s) := by
  let M := -Real.log b / h
  have hM : 0 ≤ M := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hb.le hb')) hh.le
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop M))
  let L := Real.log ∘ ρ
  have hL : Differentiable ℝ L :=
    (hc.differentiable (by simp)).log (fun t => (hp t).ne')
  have hF : Differentiable ℝ (fun t => L t + M*t) :=
    hL.add (differentiable_id.const_mul M)
  have ha : AntitoneOn (fun t => L t + M*t) (Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T) hF.continuous.continuousOn
      hF.differentiableOn
    intro x hx
    have he := ((hL x).hasDerivAt.add ((hasDerivAt_id' x).const_mul M)).deriv
    change deriv (L + fun y => M * y) x ≤ 0
    rw [he, mul_one]
    have h : M ≤ -deriv L x := hT x (interior_subset hx)
    linarith
  refine ⟨T, ?_⟩
  intro s t hs hst
  have hlt : Real.log (ρ t) + M*t ≤ Real.log (ρ s) + M*s :=
    ha hs (hs.trans hst) hst
  constructor
  · rw [← Real.log_le_log_iff (hp t) (hp s)]
    linarith [mul_le_mul_of_nonneg_left hst hM]
  · intro hhst
    rw [← Real.log_le_log_iff (hp t) (mul_pos hb (hp s)), Real.log_mul hb.ne' (hp s).ne']
    have he : M*h = -Real.log b := div_mul_cancel₀ _ hh.ne'
    linarith [mul_le_mul_of_nonneg_left hhst hM]

def pol (b : Bool) : ℝ := if b then 1 else -1

def face (T : Fin d → ℝ) (a : Fin d × Bool) :=
  {x : Space d | T a.1 ≤ pol a.2 * x a.1}

lemma meas_face (T : Fin d → ℝ) (a : Fin d × Bool) : MeasurableSet (face T a) :=
  measurableSet_le measurable_const
    (measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) a.1).measurable)

def dens (ρ : Fin d → ℝ → ℝ) (x : Space d) := ∏ i, ρ i (x i)

variable {ρ : Fin d → ℝ → ℝ}

lemma dens_pos (hp : ∀ i t, 0 < ρ i t) (x : Space d) : 0 < dens ρ x :=
  Finset.prod_pos fun i _ => hp i (x i)

lemma dens_cont (hc : ∀ i, ContDiff ℝ ∞ (ρ i)) : Continuous (dens ρ) := by
  unfold dens
  exact continuous_finsetProd _ fun i _ =>
    (hc i).continuous.comp (PiLp.continuous_apply 2 _ i)

def step (i : Fin d) : Space d := PiLp.single 2 i (1 : ℝ)

lemma prod_shift (hp : ∀ i t, 0 < ρ i t) (i : Fin d) (x : Space d) (r a c : ℝ)
    (h : ρ i (x i) ≤ c * ρ i (x i - r*a)) :
    dens ρ x ≤ c * dens ρ (x-r • a • step i) := by
  let y := x-r • a • step i
  have he (j : Fin d) : y j = x j - r * (a * (if j = i then 1 else 0)) := by
    simp only [y, step, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
  have he' : (∏ j ∈ Finset.univ.erase i, ρ j (y j)) =
      ∏ j ∈ Finset.univ.erase i, ρ j (x j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [he, (Finset.mem_erase.mp hj).1]
  change dens ρ x ≤ c * dens ρ y
  unfold dens
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => ρ j (y j)) (Finset.mem_univ i),
    he', he i, if_pos rfl, mul_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Finset.prod_nonneg fun j _ => (hp j _).le)

lemma face_decay (hp : ∀ i t, 0 < ρ i t) (he : ∀ i, Function.Even (ρ i))
    {T : Fin d → ℝ} {c : ℝ} (hh : 0 < h)
    (hd : ∀ i s t, T i ≤ s → s ≤ t →
      ρ i t ≤ ρ i s ∧ (s+h ≤ t → ρ i t ≤ c * ρ i s))
    (i : Fin d) (b : Bool) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ k)
    (x : Space d) (hx : x ∈ face (fun j => T j + k*h) (i,b)) :
    dens ρ x ≤ dens ρ (x-r • (pol b*h) • step i) ∧
      (1 ≤ r → dens ρ x ≤ c * dens ρ (x-r • (pol b*h) • step i)) := by
  change T i + k*h ≤ pol b * x i at hx
  have hs := hd i (pol b * x i - r*h) (pol b * x i)
    (by linarith [mul_le_mul_of_nonneg_right hr' hh.le])
    (sub_le_self _ (mul_nonneg hr hh.le))
  have h₁ : ρ i (pol b * x i) = ρ i (x i) := by
    cases b
    · simpa [pol] using he i (x i)
    · simp [pol]
  have h₂ : ρ i (pol b * x i - r*h) = ρ i (x i - r*(pol b*h)) := by
    rw [show pol b * x i - r*h = pol b * (x i - r*(pol b*h)) by
      cases b <;> simp [pol]
      ring]
    cases b
    · simp only [pol, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      exact he i _
    · simp [pol]
  rw [h₁, h₂] at hs
  constructor
  · simpa only [one_mul] using prod_shift hp i x r (pol b*h) 1 (by simpa using hs.1)
  · intro h1
    exact prod_shift hp i x r (pol b*h) c (hs.2 (by
      linarith [mul_le_mul_of_nonneg_right h1 hh.le]))

def radius (T : Fin d → ℝ) := Real.sqrt (∑ i, (T i)^2)

lemma cover (T : Fin d → ℝ) (x : Space d)
    (hx : x ∉ Metric.closedBall (0 : Space d) (radius T)) :
    ∃ a, x ∈ face T a := by
  by_contra! h
  apply hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have h₁ : x i < T i := by simpa [face, pol] using h (i, true)
  have h₂ : -x i < T i := by simpa [face, pol] using h (i, false)
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr ⟨by linarith, h₁⟩).le 2

lemma ball_bound (hq : 1 ≤ q) (hu : MemLp u q ν) (T : Fin d → ℝ)
    (hb : ∀ a, eLpNorm u q (ν.restrict (face T a)) ≤ D) :
    eLpNorm ((Metric.closedBall (0 : Space d) (radius T))ᶜ.indicator u) q ν ≤
      (Fintype.card (Fin d × Bool) : ℝ≥0∞) * D := by
  let F := fun a => (face T a).indicator (fun x => ‖u x‖)
  have hm (a) : AEStronglyMeasurable (F a) ν :=
    hu.aestronglyMeasurable.norm.indicator (meas_face T a)
  have hF (x) (a) : 0 ≤ F a x := indicator_nonneg (fun _ _ => norm_nonneg _) _
  calc
    _ ≤ eLpNorm (∑ a, F a) q ν := by
      apply eLpNorm_mono_real
      intro x
      rw [Finset.sum_apply]
      by_cases hx : x ∈ (Metric.closedBall (0 : Space d) (radius T))ᶜ
      · obtain ⟨a, ha⟩ := cover T x hx
        rw [indicator_of_mem hx]
        have he : F a x = ‖u x‖ := indicator_of_mem ha _
        rw [← he]
        exact Finset.single_le_sum (f := fun j => F j x) (fun j _ => hF x j) (Finset.mem_univ a)
      · rw [indicator_of_notMem hx, norm_zero]
        exact Finset.sum_nonneg fun j _ => hF x j
    _ ≤ ∑ a, eLpNorm (F a) q ν := eLpNorm_sum_le (fun a _ => hm a) hq
    _ ≤ ∑ _a : Fin d × Bool, D := by
      refine Finset.sum_le_sum fun a _ => ?_
      unfold F
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (meas_face T a), eLpNorm_norm]
      exact hb a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma small_step (N k : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ (N : ℝ) * (3^k * (h * C)) < ε := by
  let A : ℝ := N * 3^k * C
  have hA : 0 ≤ A := by unfold A; positivity
  have hAp : 0 < A+1 := by positivity
  let h := min 1 (ε/(A+1))
  have hh : 0 < h := lt_min zero_lt_one (div_pos hε hAp)
  refine ⟨h, hh, min_le_left _ _, ?_⟩
  have hle : h * (A+1) ≤ ε := (le_div_iff₀ hAp).mp (min_le_right _ _)
  calc
    _ = h * A := by unfold A; ring
    _ < ε := by linarith

lemma real_bound {N k : ℕ} {C ε : ℝ} (hC : 0 ≤ C) (hh : 0 < h)
    (hs : (N : ℝ) * (3^k * (h * C)) < ε) (hf : MemLp f q ν)
    (hb : eLpNorm f q ν ≤ (N : ℝ≥0∞) * (3^k * (ENNReal.ofReal h * ENNReal.ofReal C))) :
    lpNorm f q ν < ε := by
  rw [← toReal_eLpNorm hf.aestronglyMeasurable]
  have ht := ENNReal.toReal_mono (by finiteness) hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hh.le, ENNReal.toReal_ofReal hC] at ht
  exact ht.trans_lt hs

end Tail433042

open Tail433042

theorem OMA.solution : OMA.R_mo_433042_R1.H1 := by
  intro d k p _hd hk hp ρ hρ u g hS hC ε hε
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  have ht : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => (hρ i).1
  have hpρ : ∀ i t, 0 < ρ i t := fun i => (hρ i).2.1
  have he : ∀ i, Function.Even (ρ i) := fun i => (hρ i).2.2.1
  obtain ⟨C, hC⟩ := hC
  have hC₀ : 0 ≤ C := lpNorm_nonneg.trans (hC 0).1
  obtain ⟨h, hh, hh', hs⟩ := small_step (Fintype.card (Fin d × Bool)) k hC₀ hε
  have hb := Real.rpow_pos_of_pos hh q.toReal
  have hb' : h ^ q.toReal ≤ 1 := Real.rpow_le_one hh.le hh' ENNReal.toReal_nonneg
  choose T hT using fun i => decay (hc i) (hpρ i) (hρ i).2.2.2.2.2 hh hb hb'
  let A := fun i => T i + k*h
  refine ⟨radius A, fun j => ?_⟩
  apply real_bound hC₀ hh hs ((hS j).1.indicator Metric.isClosed_closedBall.measurableSet.compl)
  apply ball_bound hq (hS j).1 A
  rintro ⟨i, b⟩
  let α := fun _ : Fin k => i
  have hw : weak k (Tail433042.step i) (u j) (g j α) := ((hS j).2 α).2
  have ha : |pol b * h| = h := by cases b <;> simp [pol, abs_of_pos hh]
  refine region_bound (dens_cont hc) (dens_pos hpρ) hq ht hk (meas_face A (i,b))
    hh hh' ha ?_ ?_ (hS j).1 ((hS j).2 α).1 hw (hC j).1 ((hC j).2 α)
  · exact fun r hr hr' x hx => (face_decay hpρ he hh hT i b r hr hr' x hx).1
  · exact fun r hr hr' x hx =>
      (face_decay hpρ he hh hT i b r (zero_le_one.trans hr) hr' x hx).2 hr
