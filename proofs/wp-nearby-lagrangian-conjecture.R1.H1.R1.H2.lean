-- Credit: @longvvy
import OMAReductions.R_wp_nearby_lagrangian_conjecture_R1_H1_R1

section MoserFluxSec
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal

namespace HeliumNearbyLag1D.Moser

def symp2 (a b : ℝ × ℝ) : ℝ := a.2 * b.1 - b.2 * a.1

noncomputable def smoothStep (t : ℝ) : ℝ := Real.smoothTransition t

lemma smoothStep_contDiff : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff
lemma smoothStep_zero_of_le {t : ℝ} (ht : t ≤ 0) : smoothStep t = 0 := Real.smoothTransition.zero_of_nonpos ht
lemma smoothStep_one_of_ge {t : ℝ} (ht : 1 ≤ t) : smoothStep t = 1 := Real.smoothTransition.one_of_one_le ht
lemma smoothStep_mem_Icc (t : ℝ) : smoothStep t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

noncomputable def rawBump (a b t : ℝ) : ℝ :=
  let m := (b - a) / 2
  smoothStep ((t - a) / m) * (1 - smoothStep ((t - (a + b) / 2) / m))

lemma rawBump_contDiff (a b : ℝ) : ContDiff ℝ ∞ (rawBump a b) :=
  (smoothStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (contDiff_const.sub (smoothStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma rawBump_nonneg (a b t : ℝ) : 0 ≤ rawBump a b t :=
  mul_nonneg (smoothStep_mem_Icc _).1 (sub_nonneg.mpr (smoothStep_mem_Icc _).2)

lemma rawBump_zero_left {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : rawBump a b t = 0 := by
  have hm : 0 < (b - a) / 2 := by linarith
  have h1 : (t - a) / ((b - a) / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le
  simp only [rawBump, smoothStep_zero_of_le h1, zero_mul]

lemma rawBump_zero_right {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : rawBump a b t = 0 := by
  have hm : 0 < (b - a) / 2 := by linarith
  have h1 : 1 ≤ (t - (a + b) / 2) / ((b - a) / 2) := (one_le_div hm).mpr (by linarith)
  simp only [rawBump, smoothStep_one_of_ge h1, sub_self, mul_zero]

lemma rawBump_integral_pos {a b : ℝ} (hab : a < b) : 0 < ∫ u in a..b, rawBump a b u := by
  have hmid : rawBump a b ((a + b) / 2) = 1 := by
    have hm : 0 < (b - a) / 2 := by linarith
    have he1 : ((a + b) / 2 - a) / ((b - a) / 2) = 1 := by field_simp [ne_of_gt (sub_pos.mpr hab)]; ring
    simp only [rawBump, he1, smoothStep_one_of_ge le_rfl, sub_self, zero_div, smoothStep_zero_of_le le_rfl]; ring
  exact intervalIntegral.integral_pos hab (rawBump_contDiff a b).continuous.continuousOn
    (fun x _ => rawBump_nonneg a b x)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by linarith⟩

noncomputable def unitBump (a b t : ℝ) : ℝ :=
  rawBump a b t / ∫ u in a..b, rawBump a b u

lemma unitBump_contDiff (a b : ℝ) : ContDiff ℝ ∞ (unitBump a b) :=
  (rawBump_contDiff a b).div_const _

lemma unitBump_zero_left {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : unitBump a b t = 0 := by
  simp [unitBump, rawBump_zero_left hab ht]

lemma unitBump_zero_right {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : unitBump a b t = 0 := by
  simp [unitBump, rawBump_zero_right hab ht]

lemma unitBump_integral_eq_one {a b : ℝ} (hab : a < b) : ∫ u in a..b, unitBump a b u = 1 := by
  simp only [unitBump, intervalIntegral.integral_div]
  exact div_self (ne_of_gt (rawBump_integral_pos hab))

noncomputable def smoothPlateau (a b δ t : ℝ) : ℝ :=
  smoothStep ((t - (a - δ)) / δ) * (1 - smoothStep ((t - b) / δ))

lemma smoothPlateau_contDiff (a b δ : ℝ) : ContDiff ℝ ∞ (smoothPlateau a b δ) :=
  (smoothStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (contDiff_const.sub (smoothStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))

lemma smoothPlateau_one {a b δ t : ℝ} (hδ : 0 < δ) (h1 : a ≤ t) (h2 : t ≤ b) :
    smoothPlateau a b δ t = 1 := by
  unfold smoothPlateau
  rw [smoothStep_one_of_ge ((one_le_div hδ).mpr (by linarith)),
      smoothStep_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
  ring

lemma smoothPlateau_zero_left {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ) :
    smoothPlateau a b δ t = 0 := by
  unfold smoothPlateau
  rw [smoothStep_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), zero_mul]

lemma smoothPlateau_zero_right {a b δ t : ℝ} (hδ : 0 < δ) (ht : b + δ ≤ t) :
    smoothPlateau a b δ t = 0 := by
  unfold smoothPlateau
  have h2 : 1 ≤ (t - b) / δ := (one_le_div hδ).mpr (by linarith)
  rw [smoothStep_one_of_ge h2, sub_self, mul_zero]

/-- Smooth compactly supported `1`-periodic isotopy of `ℝ × ℝ` carrying `range γ` to `ℝ × {0}`. -/
structure PeriodicIsotopy (γ : ℝ → ℝ × ℝ) where
  R : ℝ
  hR : 0 < R
  Φ : ℝ × (ℝ × ℝ) → ℝ × ℝ
  Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ
  hΦ_sm : ContDiff ℝ ∞ Φ
  hΦinv_sm : ContDiff ℝ ∞ Φinv
  hΦ_0 : ∀ x, Φ (0, x) = x
  hleft : ∀ t x, Φinv (t, Φ (t, x)) = x
  hright : ∀ t x, Φ (t, Φinv (t, x)) = x
  hper : ∀ t q p, Φ (t, (q + 1, p)) = Φ (t, (q, p)) + (1, 0)
  hsupp : ∀ t q p, R ≤ |p| → Φ (t, (q, p)) = (q, p)
  hend : (fun x => Φ (1, x)) '' range γ = {x : ℝ × ℝ | x.2 = 0}

lemma PeriodicIsotopy.hper_inv {γ : ℝ → ℝ × ℝ} (I : PeriodicIsotopy γ) (t q p : ℝ) :
    I.Φinv (t, (q + 1, p)) = I.Φinv (t, (q, p)) + (1, 0) := by
  have h1 : I.Φ (t, I.Φinv (t, (q, p)) + (1, 0)) = (q + 1, p) := by
    have he := I.hper t (I.Φinv (t, (q, p))).1 (I.Φinv (t, (q, p))).2
    have hsp : ((I.Φinv (t, (q, p))).1 + 1, (I.Φinv (t, (q, p))).2) = I.Φinv (t, (q, p)) + (1, 0) := by
      ext <;> simp
    rw [hsp] at he
    rw [he, Prod.mk.eta, I.hright]; ext <;> simp
  have h2 := congrArg (fun y => I.Φinv (t, y)) h1
  rw [I.hleft] at h2
  exact h2.symm

lemma PeriodicIsotopy.hsupp_inv {γ : ℝ → ℝ × ℝ} (I : PeriodicIsotopy γ) (t q p : ℝ) (hp : I.R ≤ |p|) :
    I.Φinv (t, (q, p)) = (q, p) := by
  have h := congrArg (fun y => I.Φinv (t, y)) (I.hsupp t q p hp)
  rw [I.hleft] at h; exact h.symm

/-- Composition of two `PeriodicIsotopy`s (first `I1`, then `I2` applied to `Φ1(1, ·) '' range γ`). -/
noncomputable def PeriodicIsotopy.trans {γ₁ γ₂ : ℝ → ℝ × ℝ} (I₁ : PeriodicIsotopy γ₁) (I₂ : PeriodicIsotopy γ₂)
    (hmatch : (fun x => I₁.Φ (1, x)) '' range γ₁ = range γ₂) :
    PeriodicIsotopy γ₁ where
  R := max I₁.R I₂.R
  hR := lt_of_lt_of_le I₁.hR (le_max_left _ _)
  Φ := fun p => I₂.Φ (smoothStep p.1, I₁.Φ (smoothStep p.1, p.2))
  Φinv := fun p => I₁.Φinv (smoothStep p.1, I₂.Φinv (smoothStep p.1, p.2))
  hΦ_sm := I₂.hΦ_sm.comp ((smoothStep_contDiff.comp contDiff_fst).prodMk
    (I₁.hΦ_sm.comp ((smoothStep_contDiff.comp contDiff_fst).prodMk contDiff_snd)))
  hΦinv_sm := I₁.hΦinv_sm.comp ((smoothStep_contDiff.comp contDiff_fst).prodMk
    (I₂.hΦinv_sm.comp ((smoothStep_contDiff.comp contDiff_fst).prodMk contDiff_snd)))
  hΦ_0 := fun x => by simp [smoothStep_zero_of_le le_rfl, I₁.hΦ_0, I₂.hΦ_0]
  hleft := fun t x => by simp [I₂.hleft, I₁.hleft]
  hright := fun t x => by simp [I₁.hright, I₂.hright]
  hper := fun t q p => by
    have h1 := I₁.hper (smoothStep t) q p
    rw [h1]
    have h2 := I₂.hper (smoothStep t) (I₁.Φ (smoothStep t, (q, p))).1 (I₁.Φ (smoothStep t, (q, p))).2
    simpa [Prod.add_def] using h2
  hsupp := fun t q p hp => by
    rw [I₁.hsupp _ q p (le_trans (le_max_left _ _) hp), I₂.hsupp _ q p (le_trans (le_max_right _ _) hp)]
  hend := by
    change (fun x => I₂.Φ (smoothStep 1, I₁.Φ (smoothStep 1, x))) '' range γ₁ = _
    rw [smoothStep_one_of_ge le_rfl]
    change ((fun x => I₂.Φ (1, x)) ∘ (fun x => I₁.Φ (1, x))) '' range γ₁ = _
    rw [Set.image_comp, hmatch, I₂.hend]

/-- Wait: actually a cleaner `PeriodicIsotopy.trans` that doesn't move `γ₁` before `I₂` starts,
wait — `I₂.Φ (t, I₁.Φ (t, x))` only works if `I₂` carries `range γ₂` to `{y=0}`:
above we needed `I₂ (1, I₁ (1, γ₁)) = {y=0}`, which holds verbatim! -/
def det2 (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : ℝ :=
  (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2

lemma det2_id : det2 (ContinuousLinearMap.id ℝ (ℝ × ℝ)) = 1 := by simp [det2]

lemma det2_comp (A B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : det2 (A.comp B) = det2 A * det2 B := by
  have hA : ∀ (v : ℝ × ℝ), A v = v.1 • A (1, 0) + v.2 • A (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  simp only [det2, ContinuousLinearMap.comp_apply]
  have f1 : (A (B (1, 0))).1 = (B (1, 0)).1 * (A (1, 0)).1 + (B (1, 0)).2 * (A (0, 1)).1 := by
    simpa using congrArg Prod.fst (hA (B (1, 0)))
  have f2 : (A (B (1, 0))).2 = (B (1, 0)).1 * (A (1, 0)).2 + (B (1, 0)).2 * (A (0, 1)).2 := by
    simpa using congrArg Prod.snd (hA (B (1, 0)))
  have f3 : (A (B (0, 1))).1 = (B (0, 1)).1 * (A (1, 0)).1 + (B (0, 1)).2 * (A (0, 1)).1 := by
    simpa using congrArg Prod.fst (hA (B (0, 1)))
  have f4 : (A (B (0, 1))).2 = (B (0, 1)).1 * (A (1, 0)).2 + (B (0, 1)).2 * (A (0, 1)).2 := by
    simpa using congrArg Prod.snd (hA (B (0, 1)))
  rw [f1, f2, f3, f4]; ring

/-- Joint `C^∞` smoothness of a family of global inverses `Φinv (t, ·)` of `Φ (t, ·)`. -/
lemma joint_inv_contDiff {Φ Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    (hΦ : ContDiff ℝ ∞ Φ)
    (hleft : ∀ t x, Φinv (t, Φ (t, x)) = x)
    (hright : ∀ t x, Φ (t, Φinv (t, x)) = x)
    (hinv_d : ∀ t, Differentiable ℝ (fun y => Φinv (t, y))) :
    ContDiff ℝ ∞ Φinv := by
  let F : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => (p.1, Φ p)
  have hF_sm : ContDiff ℝ ∞ F := contDiff_fst.prodMk hΦ
  rw [contDiff_iff_contDiffAt]
  intro ⟨t₀, y₀⟩
  set x₀ := Φinv (t₀, y₀)
  have hFx₀ : F (t₀, x₀) = (t₀, y₀) := by simp [F, x₀, hright]
  -- Build explicit inverse ContinuousLinearEquiv of fderiv ℝ F (t₀, x₀)
  have hΦ_d : DifferentiableAt ℝ Φ (t₀, x₀) := hΦ.differentiable (by simp) |>.differentiableAt
  let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ (fun x => Φ (t₀, x)) x₀
  let B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ (fun y => Φinv (t₀, y)) y₀
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have h2 : fderiv ℝ (fun y => Φ (t₀, Φinv (t₀, y))) y₀ = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [show (fun y => Φ (t₀, Φinv (t₀, y))) = id from funext (hright t₀), fderiv_id]
    have hdx : HasFDerivAt (fun x => Φ (t₀, x)) A (Φinv (t₀, y₀)) :=
      (hΦ.differentiable (by simp) |>.comp (differentiable_const t₀ |>.prodMk differentiable_id) (Φinv (t₀, y₀))).hasFDerivAt
    have hdy : HasFDerivAt (fun y => Φinv (t₀, y)) B y₀ := (hinv_d t₀ y₀).hasFDerivAt
    have hcomp : fderiv ℝ (fun y => Φ (t₀, Φinv (t₀, y))) y₀ = A.comp B :=
      (HasFDerivAt.comp (f := fun y => Φinv (t₀, y)) (g := fun x => Φ (t₀, x)) y₀ hdx hdy).fderiv
    exact hcomp.symm.trans h2
  have hBA : B.comp A = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have hdx : HasFDerivAt (fun x => Φ (t₀, x)) A x₀ :=
      (hΦ.differentiable (by simp) |>.comp (differentiable_const t₀ |>.prodMk differentiable_id) x₀).hasFDerivAt
    have hdy : HasFDerivAt (fun y => Φinv (t₀, y)) B (Φ (t₀, x₀)) := by
      have hx : Φ (t₀, x₀) = y₀ := hright t₀ y₀
      rw [hx]; exact (hinv_d t₀ y₀).hasFDerivAt
    have hcomp := (hdy.comp x₀ hdx).fderiv
    change fderiv ℝ (fun x => Φinv (t₀, Φ (t₀, x))) x₀ = B.comp A at hcomp
    rw [show (fun x => Φinv (t₀, Φ (t₀, x))) = id from funext (hleft t₀), fderiv_id] at hcomp
    exact hcomp.symm
  let c : ℝ × ℝ := fderiv ℝ Φ (t₀, x₀) (1, 0)
  let L_fwd : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) := fderiv ℝ F (t₀, x₀)
  have hLfwd : ∀ v : ℝ × (ℝ × ℝ), L_fwd v = (v.1, v.1 • c + A v.2) := fun v => by
    have hFd : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (fderiv ℝ Φ (t₀, x₀))) (t₀, x₀) :=
      hasFDerivAt_fst.prodMk hΦ_d.hasFDerivAt
    rw [show L_fwd = _ from hFd.fderiv]
    have hsplit : v = v.1 • ((1 : ℝ), (0 : ℝ × ℝ)) + ((0 : ℝ), v.2) := by ext <;> simp
    have hAv : fderiv ℝ Φ (t₀, x₀) (0, v.2) = A v.2 := by
      have hd := (hΦ_d.hasFDerivAt.comp x₀ ((hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀))).fderiv
      have happ := congrArg (fun L => L v.2) hd
      simpa [A, Function.comp_def] using happ.symm
    refine Prod.ext rfl ?_
    change fderiv ℝ Φ (t₀, x₀) v = v.1 • c + A v.2
    conv_lhs => rw [hsplit, map_add, map_smul, hAv]
  let e : (ℝ × (ℝ × ℝ)) ≃L[ℝ] (ℝ × (ℝ × ℝ)) :=
    { toLinearMap := L_fwd.toLinearMap
      invFun := fun w => (w.1, B (w.2 - w.1 • c))
      left_inv := fun v => by
        show ((L_fwd v).1, B ((L_fwd v).2 - (L_fwd v).1 • c)) = v
        rw [hLfwd v]
        exact Prod.ext rfl (by simp only [add_sub_cancel_left, ← ContinuousLinearMap.comp_apply, hBA, ContinuousLinearMap.id_apply])
      right_inv := fun w => by
        change L_fwd (w.1, B (w.2 - w.1 • c)) = w
        rw [hLfwd]
        simp only [← ContinuousLinearMap.comp_apply, hAB, ContinuousLinearMap.id_apply, add_sub_cancel]
      continuous_toFun := L_fwd.continuous
      continuous_invFun := continuous_fst.prodMk (B.continuous.comp (continuous_snd.sub (continuous_fst.smul continuous_const))) }
  have hstrict : HasStrictFDerivAt F (e : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ))) (t₀, x₀) :=
    (hF_sm.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  let G := hstrict.localInverse F e (t₀, x₀)
  have hG_sm : ContDiffAt ℝ ∞ G (t₀, y₀) := by
    rw [← hFx₀]
    exact hF_sm.contDiffAt.to_localInverse hstrict.hasFDerivAt (by simp)
  have hG_eq : G =ᶠ[𝓝 (t₀, y₀)] fun p => (p.1, Φinv p) := by
    rw [← hFx₀]
    filter_upwards [hstrict.eventually_right_inverse] with ⟨t, y⟩ h
    have h1 : F (G (t, y)) = (t, y) := h
    have ht : (G (t, y)).1 = t := congrArg Prod.fst h1
    have hΦg : Φ (t, (G (t, y)).2) = y := by
      have hs : Φ (G (t, y)) = y := congrArg Prod.snd h1
      have heq : G (t, y) = (t, (G (t, y)).2) := Prod.ext ht rfl
      change Φ (G (t, y)) = y at hs
      rwa [heq] at hs
    exact Prod.ext ht (by have h := congrArg (fun z => Φinv (t, z)) hΦg; rwa [hleft] at h)
  exact contDiff_snd.contDiffAt.comp (t₀, y₀) (hG_sm.congr_of_eventuallyEq hG_eq.symm)

/-- Partial derivatives helper for `f : ℝ × ℝ → ℝ`. -/
noncomputable def px (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (1, 0)
noncomputable def py (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (0, 1)

lemma px_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (px f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma py_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (py f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hasDerivAt_px {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q p : ℝ) :
    HasDerivAt (fun u => f (u, p)) (px f (q, p)) q :=
  (hf.differentiable (by simp) (q, p)).hasFDerivAt.comp_hasDerivAt q
    ((hasDerivAt_id q).prodMk (hasDerivAt_const q p))

lemma hasDerivAt_py {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q p : ℝ) :
    HasDerivAt (fun u => f (q, u)) (py f (q, p)) p :=
  (hf.differentiable (by simp) (q, p)).hasFDerivAt.comp_hasDerivAt p
    ((hasDerivAt_const p q).prodMk (hasDerivAt_id p))

lemma symm_px_py {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℝ × ℝ) :
    py (px f) z = px (py f) z := by
  have hsymm : IsSymmSndFDerivAt ℝ f z := hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have h1 : fderiv ℝ (px f) z (0, 1) = fderiv ℝ (fderiv ℝ f) z (0, 1) (1, 0) := by
    have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z |>.hasFDerivAt
    have hclm := hd.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) z)
    rw [show px f = fun w => fderiv ℝ f w (1, 0) from rfl, hclm.fderiv]; simp
  have h2 : fderiv ℝ (py f) z (1, 0) = fderiv ℝ (fderiv ℝ f) z (1, 0) (0, 1) := by
    have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z |>.hasFDerivAt
    have hclm := hd.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) z)
    rw [show py f = fun w => fderiv ℝ f w (0, 1) from rfl, hclm.fderiv]; simp
  rw [py, px, h1, h2]
  exact hsymm.eq (0, 1) (1, 0)

lemma fderiv_pair_apply {f : ℝ × ℝ → ℝ} (z : ℝ × ℝ) (w : ℝ × ℝ) :
    fderiv ℝ f z w = px f z * w.1 + py f z * w.2 := by
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hw, map_add, map_smul, map_smul]
  simp only [px, py, smul_eq_mul]; ring

/-- Differentiating under a fixed-endpoint interval integral for `C^∞` integrands. -/
lemma hasDerivAt_intervalIntegral_param {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a b x : ℝ) :
    HasDerivAt (fun t => ∫ u in a..b, f (t, u)) (∫ u in a..b, px f (x, u)) x := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1 |>.prod (isCompact_uIcc (a := a) (b := b)))
    |>.exists_bound_of_continuousOn (px_contDiff hf).continuous.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t u => f (t, u)) (F' := fun t u => px f (t, u))
    (bound := fun _ => max M 0)
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    (Eventually.of_forall fun t =>
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    ((px_contDiff hf).continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun u hu t ht => by
      have hm : ‖px f (t, u)‖ ≤ M := hM (t, u) ⟨ball_subset_closedBall ht, uIoc_subset_uIcc hu⟩
      exact le_trans hm (le_max_left M 0))
    intervalIntegrable_const
    (ae_of_all _ fun u _ t _ => hasDerivAt_px hf t u)).2

/-- Smoothness of `t ↦ ∫ u in a..b, f (t, u)` when `f : ℝ × ℝ → ℝ` is `C^∞`. -/
lemma contDiff_intervalIntegral_param {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ ∞ (fun t => ∫ u in a..b, f (t, u)) := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_intervalIntegral_param hf a b x).continuousAt)
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast]
    refine (contDiff_succ_iff_deriv (n := m)).mpr ⟨fun x => (hasDerivAt_intervalIntegral_param hf a b x).differentiableAt,
      by intro h; exfalso; exact absurd h (WithTop.coe_ne_top), ?_⟩
    rw [show deriv (fun t => ∫ u in a..b, f (t, u)) = fun x => ∫ u in a..b, px f (x, u) from
      funext fun x => (hasDerivAt_intervalIntegral_param hf a b x).deriv]
    exact ih (px_contDiff hf)

/-- `2D` Liouville formula + density transport:
if `∂_s ρ = X (s, ρ)` and `∂_s K + ∂_q (K * X₁) + ∂_p (K * X₂) = 0`, then
`K (s, ρ (s, x)) * det2 (D_x ρ (s, x)) = K (0, x)` for all `s`! -/
lemma liouville_2d_const {X : ℝ × (ℝ × ℝ) → ℝ × ℝ} {ρ : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {K : ℝ × (ℝ × ℝ) → ℝ}
    (hX : ContDiff ℝ ∞ X) (hρ : ContDiff ℝ ∞ ρ) (hK : ContDiff ℝ ∞ K)
    (hρ0 : ∀ x, ρ (0, x) = x)
    (hode : ∀ s x, HasDerivAt (fun u => ρ (u, x)) (X (s, ρ (s, x))) s)
    (hdiv : ∀ s q p,
      deriv (fun u => K (u, (q, p))) s +
      px (fun z => K (s, z) * (X (s, z)).1) (q, p) +
      py (fun z => K (s, z) * (X (s, z)).2) (q, p) = 0)
    (s : ℝ) (x : ℝ × ℝ) :
    K (s, ρ (s, x)) * det2 (fderiv ℝ (fun y => ρ (s, y)) x) = K (0, x) := by
  -- Clairaut helper for mixed second derivatives ∂_s (∂_v f) = ∂_v (∂_s f)
  have hmix : ∀ (f : ℝ × (ℝ × ℝ) → ℝ) (v : ℝ × ℝ) (u : ℝ),
      ContDiff ℝ ∞ f →
      HasDerivAt (fun r => fderiv ℝ (fun y => f (r, y)) x v)
        (fderiv ℝ (fun y => deriv (fun r => f (r, y)) u) x v) u := fun f v u hf => by
    let F : ℝ × (ℝ × ℝ) → ℝ := f
    have hsymm : IsSymmSndFDerivAt ℝ F (u, x) := hf.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    have hD : ContDiff ℝ ∞ (fderiv ℝ F) := hf.fderiv_right (m := ∞) (by simp)
    have h1 : HasDerivAt (fun r => fderiv ℝ F (r, x) ((0 : ℝ), v))
        (fderiv ℝ (fderiv ℝ F) (u, x) ((1 : ℝ), (0 : ℝ × ℝ)) ((0 : ℝ), v)) u := by
      have hd := (hD.differentiable (by simp) (u, x)).hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), v) (u, x))
      have hc := hd.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u x))
      have heq : (fderiv ℝ F (u, x) ∘SL (0 : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ))) + (fderiv ℝ (fderiv ℝ F) (u, x)).flip (0, v)) (1, 0) =
          fderiv ℝ (fderiv ℝ F) (u, x) (1, 0) (0, v) := by
        simp [ContinuousLinearMap.flip_apply]
      rwa [heq] at hc
    have h2 : fderiv ℝ (fun y => deriv (fun r => F (r, y)) u) x v =
        fderiv ℝ (fderiv ℝ F) (u, x) ((0 : ℝ), v) ((1 : ℝ), (0 : ℝ × ℝ)) := by
      have hdeq : (fun y => deriv (fun r => F (r, y)) u) = fun y => fderiv ℝ F (u, y) ((1 : ℝ), (0 : ℝ × ℝ)) :=
        funext fun y => by
          have := (hf.differentiable (by simp) (u, y)).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))
          exact this.deriv
      rw [hdeq]
      have hd := (hD.differentiable (by simp) (u, x)).hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ × ℝ)) (u, x))
      have hc := (hd.comp x ((hasFDerivAt_const u x).prodMk (hasFDerivAt_id x))).fderiv
      have happ := congrArg (fun L => L v) hc
      simpa [Function.comp_def] using happ
    have heq_fn : (fun r => fderiv ℝ (fun y => f (r, y)) x v) = fun r => fderiv ℝ F (r, x) ((0 : ℝ), v) :=
      funext fun r => by
        have hc := ((hf.differentiable (by simp) (r, x)).hasFDerivAt.comp x ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))).fderiv
        have happ := congrArg (fun L => L v) hc
        simpa [F, Function.comp_def] using happ
    rw [heq_fn, h2, hsymm.eq ((1 : ℝ), (0 : ℝ × ℝ)) ((0 : ℝ), v)] at *
    exact h1
  let a : ℝ → ℝ := fun r => (fderiv ℝ (fun y => ρ (r, y)) x (1, 0)).1
  let b : ℝ → ℝ := fun r => (fderiv ℝ (fun y => ρ (r, y)) x (0, 1)).1
  let c : ℝ → ℝ := fun r => (fderiv ℝ (fun y => ρ (r, y)) x (1, 0)).2
  let d : ℝ → ℝ := fun r => (fderiv ℝ (fun y => ρ (r, y)) x (0, 1)).2
  have hcomp_d : ∀ (r : ℝ) (v : ℝ × ℝ),
      (fderiv ℝ (fun y => ρ (r, y)) x v).1 = fderiv ℝ (fun y => (ρ (r, y)).1) x v ∧
      (fderiv ℝ (fun y => ρ (r, y)) x v).2 = fderiv ℝ (fun y => (ρ (r, y)).2) x v := fun r v => by
    have hd : DifferentiableAt ℝ (fun y => ρ (r, y)) x := (hρ.differentiable (by simp) |>.comp (differentiable_const r |>.prodMk differentiable_id)) x
    exact ⟨by rw [show (fun y => (ρ (r, y)).1) = Prod.fst ∘ (fun y => ρ (r, y)) from rfl, (hasFDerivAt_fst.comp x hd.hasFDerivAt).fderiv]; rfl,
           by rw [show (fun y => (ρ (r, y)).2) = Prod.snd ∘ (fun y => ρ (r, y)) from rfl, (hasFDerivAt_snd.comp x hd.hasFDerivAt).fderiv]; rfl⟩
  have hvar : ∀ (f : ℝ × (ℝ × ℝ) → ℝ) (g : ℝ × (ℝ × ℝ) → ℝ) (r : ℝ) (v : ℝ × ℝ),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ u y, deriv (fun t => f (t, y)) u = g (u, ρ (u, y))) →
      HasDerivAt (fun t => fderiv ℝ (fun y => f (t, y)) x v)
        (px (fun z => g (r, z)) (ρ (r, x)) * a r * v.1 + px (fun z => g (r, z)) (ρ (r, x)) * b r * v.2 +
         py (fun z => g (r, z)) (ρ (r, x)) * c r * v.1 + py (fun z => g (r, z)) (ρ (r, x)) * d r * v.2) r := fun f g r v hf hg hfg => by
    have h1 := hmix f v r hf
    have heq_g : (fun y => deriv (fun t => f (t, y)) r) = fun y => g (r, ρ (r, y)) := funext (hfg r)
    rw [heq_g] at h1
    have hgd : HasFDerivAt (fun z => g (r, z)) (fderiv ℝ (fun z => g (r, z)) (ρ (r, x))) (ρ (r, x)) :=
      (hg.differentiable (by simp) |>.comp (differentiable_const r |>.prodMk differentiable_id) (ρ (r, x))).hasFDerivAt
    have hρd : HasFDerivAt (fun y => ρ (r, y)) (fderiv ℝ (fun y => ρ (r, y)) x) x :=
      (hρ.differentiable (by simp) |>.comp (differentiable_const r |>.prodMk differentiable_id) x).hasFDerivAt
    have hcomp := (hgd.comp x hρd).fderiv
    have hval := congrArg (fun L => L v) hcomp
    change fderiv ℝ (fun y => g (r, ρ (r, y))) x v = (fderiv ℝ (fun z => g (r, z)) (ρ (r, x))).comp (fderiv ℝ (fun y => ρ (r, y)) x) v at hval
    rw [hval, ContinuousLinearMap.comp_apply] at h1
    have hpair := fderiv_pair_apply (f := fun z => g (r, z)) (ρ (r, x)) (fderiv ℝ (fun y => ρ (r, y)) x v)
    rw [hpair] at h1
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hJ : fderiv ℝ (fun y => ρ (r, y)) x v =
        (a r * v.1 + b r * v.2, c r * v.1 + d r * v.2) := by
      conv_lhs => rw [hv, map_add, map_smul, map_smul]
      ext <;> simp [a, b, c, d, mul_comm]
    rw [hJ] at h1; convert h1 using 1; ring
  have hderiv_phi : ∀ r : ℝ, HasDerivAt (fun t => K (t, ρ (t, x)) * (a t * d t - b t * c t)) 0 r := fun r => by
    have hX1_d : ∀ u y, deriv (fun t => (ρ (t, y)).1) u = (X (u, ρ (u, y))).1 := fun u y =>
      (show HasDerivAt (fun t => (ρ (t, y)).1) (X (u, ρ (u, y))).1 u from
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt u (hode u y)).deriv
    have hX2_d : ∀ u y, deriv (fun t => (ρ (t, y)).2) u = (X (u, ρ (u, y))).2 := fun u y =>
      (show HasDerivAt (fun t => (ρ (t, y)).2) (X (u, ρ (u, y))).2 u from
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt u (hode u y)).deriv
    have ha' : HasDerivAt a (px (fun z => (X (r, z)).1) (ρ (r, x)) * a r + py (fun z => (X (r, z)).1) (ρ (r, x)) * c r) r := by
      have h := hvar (fun p => (ρ p).1) (fun p => (X p).1) r (1, 0) hρ.fst hX.fst hX1_d
      simpa [show a = fun t => fderiv ℝ (fun y => (ρ (t, y)).1) x (1, 0) from funext fun t => (hcomp_d t (1, 0)).1] using h
    have hb' : HasDerivAt b (px (fun z => (X (r, z)).1) (ρ (r, x)) * b r + py (fun z => (X (r, z)).1) (ρ (r, x)) * d r) r := by
      have h := hvar (fun p => (ρ p).1) (fun p => (X p).1) r (0, 1) hρ.fst hX.fst hX1_d
      simpa [show b = fun t => fderiv ℝ (fun y => (ρ (t, y)).1) x (0, 1) from funext fun t => (hcomp_d t (0, 1)).1] using h
    have hc' : HasDerivAt c (px (fun z => (X (r, z)).2) (ρ (r, x)) * a r + py (fun z => (X (r, z)).2) (ρ (r, x)) * c r) r := by
      have h := hvar (fun p => (ρ p).2) (fun p => (X p).2) r (1, 0) hρ.snd hX.snd hX2_d
      simpa [show c = fun t => fderiv ℝ (fun y => (ρ (t, y)).2) x (1, 0) from funext fun t => (hcomp_d t (1, 0)).2] using h
    have hd' : HasDerivAt d (px (fun z => (X (r, z)).2) (ρ (r, x)) * b r + py (fun z => (X (r, z)).2) (ρ (r, x)) * d r) r := by
      have h := hvar (fun p => (ρ p).2) (fun p => (X p).2) r (0, 1) hρ.snd hX.snd hX2_d
      simpa [show d = fun t => fderiv ℝ (fun y => (ρ (t, y)).2) x (0, 1) from funext fun t => (hcomp_d t (0, 1)).2] using h
    have hdet' : HasDerivAt (fun t => a t * d t - b t * c t)
        ((px (fun z => (X (r, z)).1) (ρ (r, x)) + py (fun z => (X (r, z)).2) (ρ (r, x))) * (a r * d r - b r * c r)) r := by
      have hm := (ha'.mul hd').sub (hb'.mul hc')
      have heq : (px (fun z => (X (r, z)).1) (ρ (r, x)) * a r + py (fun z => (X (r, z)).1) (ρ (r, x)) * c r) * d r +
          a r * (px (fun z => (X (r, z)).2) (ρ (r, x)) * b r + py (fun z => (X (r, z)).2) (ρ (r, x)) * d r) -
          ((px (fun z => (X (r, z)).1) (ρ (r, x)) * b r + py (fun z => (X (r, z)).1) (ρ (r, x)) * d r) * c r +
          b r * (px (fun z => (X (r, z)).2) (ρ (r, x)) * a r + py (fun z => (X (r, z)).2) (ρ (r, x)) * c r)) =
          (px (fun z => (X (r, z)).1) (ρ (r, x)) + py (fun z => (X (r, z)).2) (ρ (r, x))) * (a r * d r - b r * c r) := by ring
      rwa [heq] at hm
    have hK' : HasDerivAt (fun t => K (t, ρ (t, x)))
        (deriv (fun u => K (u, ρ (r, x))) r +
          px (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).1 +
          py (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).2) r := by
      have hKd := (hK.differentiable (by simp) (r, ρ (r, x))).hasFDerivAt
      have hc := hKd.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hode r x))
      have hsp : ((1 : ℝ), X (r, ρ (r, x))) = ((1 : ℝ), (0 : ℝ × ℝ)) + ((0 : ℝ), X (r, ρ (r, x))) := by ext <;> simp
      have ht : fderiv ℝ K (r, ρ (r, x)) (1, 0) = deriv (fun u => K (u, ρ (r, x))) r := by
        have hd := hKd.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r (ρ (r, x))))
        exact hd.deriv.symm
      have hx_p : fderiv ℝ K (r, ρ (r, x)) (0, X (r, ρ (r, x))) =
          px (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).1 +
          py (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).2 := by
        have hf := (hKd.comp (ρ (r, x)) ((hasFDerivAt_const r (ρ (r, x))).prodMk (hasFDerivAt_id (ρ (r, x))))).fderiv
        have hp := fderiv_pair_apply (f := fun z => K (r, z)) (ρ (r, x)) (X (r, ρ (r, x)))
        have happ := congrArg (fun L => L (X (r, ρ (r, x)))) hf
        exact (show fderiv ℝ K (r, ρ (r, x)) (0, X (r, ρ (r, x))) = fderiv ℝ (fun z => K (r, z)) (ρ (r, x)) (X (r, ρ (r, x))) by
          simpa [Function.comp_def] using happ.symm).trans hp
      have heq_k : fderiv ℝ K (r, ρ (r, x)) (1, X (r, ρ (r, x))) =
          deriv (fun u => K (u, ρ (r, x))) r +
          px (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).1 +
          py (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).2 := by
        rw [hsp, map_add, ht, hx_p]; ring
      rwa [heq_k] at hc
    have hprod_rule : ∀ (z : ℝ × ℝ),
        px (fun w => K (r, w) * (X (r, w)).1) z = px (fun w => K (r, w)) z * (X (r, z)).1 + K (r, z) * px (fun w => (X (r, w)).1) z ∧
        py (fun w => K (r, w) * (X (r, w)).2) z = py (fun w => K (r, w)) z * (X (r, z)).2 + K (r, z) * py (fun w => (X (r, w)).2) z := fun z => by
      have hK_r : ContDiff ℝ ∞ (fun w : ℝ × ℝ => K (r, w)) := hK.comp (contDiff_const.prodMk contDiff_id)
      have hX1_r : ContDiff ℝ ∞ (fun w : ℝ × ℝ => (X (r, w)).1) := hX.fst.comp (contDiff_const.prodMk contDiff_id)
      have hX2_r : ContDiff ℝ ∞ (fun w : ℝ × ℝ => (X (r, w)).2) := hX.snd.comp (contDiff_const.prodMk contDiff_id)
      have h1 := (hasDerivAt_px hK_r z.1 z.2).mul (hasDerivAt_px hX1_r z.1 z.2)
      have h2 := (hasDerivAt_py hK_r z.1 z.2).mul (hasDerivAt_py hX2_r z.1 z.2)
      exact ⟨(hasDerivAt_px (hK_r.mul hX1_r) z.1 z.2).unique h1,
             (hasDerivAt_py (hK_r.mul hX2_r) z.1 z.2).unique h2⟩
    have hdiv_r := hdiv r (ρ (r, x)).1 (ρ (r, x)).2
    have hr_eta : ((ρ (r, x)).1, (ρ (r, x)).2) = ρ (r, x) := Prod.mk.eta
    rw [hr_eta] at hdiv_r
    rw [(hprod_rule (ρ (r, x))).1, (hprod_rule (ρ (r, x))).2] at hdiv_r
    have hm := hK'.mul hdet'
    have hcalc : (deriv (fun u => K (u, ρ (r, x))) r + px (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).1 +
        py (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).2) * (a r * d r - b r * c r) +
        K (r, ρ (r, x)) * ((px (fun z => (X (r, z)).1) (ρ (r, x)) + py (fun z => (X (r, z)).2) (ρ (r, x))) * (a r * d r - b r * c r)) = 0 := by
      have : (deriv (fun u => K (u, ρ (r, x))) r + px (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).1 +
        py (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).2) * (a r * d r - b r * c r) +
        K (r, ρ (r, x)) * ((px (fun z => (X (r, z)).1) (ρ (r, x)) + py (fun z => (X (r, z)).2) (ρ (r, x))) * (a r * d r - b r * c r)) =
        (deriv (fun u => K (u, ρ (r, x))) r + (px (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).1 + K (r, ρ (r, x)) * px (fun z => (X (r, z)).1) (ρ (r, x))) +
         (py (fun z => K (r, z)) (ρ (r, x)) * (X (r, ρ (r, x))).2 + K (r, ρ (r, x)) * py (fun z => (X (r, z)).2) (ρ (r, x)))) * (a r * d r - b r * c r) := by ring
      rw [this, hdiv_r, zero_mul]
    rw [hcalc] at hm; exact hm
  have hconst := is_const_of_deriv_eq_zero (fun r => (hderiv_phi r).differentiableAt) (fun r => (hderiv_phi r).deriv) s 0
  have h0 : K (0, ρ (0, x)) * (a 0 * d 0 - b 0 * c 0) = K (0, x) := by
    have hid : fderiv ℝ (fun y => ρ (0, y)) x = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [show (fun y => ρ (0, y)) = id from funext hρ0, fderiv_id]
    have ha0 : a 0 = 1 := by change (fderiv ℝ (fun y => ρ (0, y)) x (1, 0)).1 = 1; rw [hid]; rfl
    have hb0 : b 0 = 0 := by change (fderiv ℝ (fun y => ρ (0, y)) x (0, 1)).1 = 0; rw [hid]; rfl
    have hc0 : c 0 = 0 := by change (fderiv ℝ (fun y => ρ (0, y)) x (1, 0)).2 = 0; rw [hid]; rfl
    have hd0 : d 0 = 1 := by change (fderiv ℝ (fun y => ρ (0, y)) x (0, 1)).2 = 1; rw [hid]; rfl
    rw [hρ0, ha0, hb0, hc0, hd0]; ring
  exact hconst.trans h0

end HeliumNearbyLag1D.Moser
end MoserFluxSec

section CompactODESec
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal

namespace HeliumNearbyLag1D.ODE

section LocalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-sided Gronwall approximate trajectory bound on `[a, b]` around `t₀ ∈ [a, b]`. -/
lemma dist_le_of_approx_Icc {v : ℝ → E → E} {s : Set E} {K : ℝ≥0} {εf εg δ a b t₀ : ℝ}
    {f f' g g' : ℝ → E}
    (ht₀ : t₀ ∈ Icc a b)
    (hv : ∀ t ∈ Icc a b, LipschitzOnWith K (v t) s)
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (f_bound : ∀ t ∈ Icc a b, dist (f' t) (v t (f t)) ≤ εf)
    (hfs : ∀ t ∈ Icc a b, f t ∈ s)
    (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (g_bound : ∀ t ∈ Icc a b, dist (g' t) (v t (g t)) ≤ εg)
    (hgs : ∀ t ∈ Icc a b, g t ∈ s)
    (h0 : dist (f t₀) (g t₀) ≤ δ) :
    ∀ t ∈ Icc a b, dist (f t) (g t) ≤ gronwallBound δ K (εf + εg) |t - t₀| := by
  intro t ht
  rcases le_total t₀ t with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hsub : Icc t₀ t ⊆ Icc a b := Icc_subset_Icc ht₀.1 ht.2
    refine dist_le_of_approx_trajectories_ODE_of_mem
      (fun u hu => hv u (hsub (Ico_subset_Icc_self hu)))
      (hf.mono hsub)
      (fun u hu => (hf' u (hsub (Ico_subset_Icc_self hu))).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio, hu.2, fun w hw => ⟨le_trans ht₀.1 (le_trans hu.1 hw.2), le_trans (le_of_lt hw.1) ht.2⟩⟩))
      (fun u hu => f_bound u (hsub (Ico_subset_Icc_self hu)))
      (fun u hu => hfs u (hsub (Ico_subset_Icc_self hu)))
      (hg.mono hsub)
      (fun u hu => (hg' u (hsub (Ico_subset_Icc_self hu))).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio, hu.2, fun w hw => ⟨le_trans ht₀.1 (le_trans hu.1 hw.2), le_trans (le_of_lt hw.1) ht.2⟩⟩))
      (fun u hu => g_bound u (hsub (Ico_subset_Icc_self hu)))
      (fun u hu => hgs u (hsub (Ico_subset_Icc_self hu)))
      h0 t ⟨hle, le_rfl⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hsub : Icc t t₀ ⊆ Icc a b := Icc_subset_Icc ht.1 ht₀.2
    let fR : ℝ → E := fun u => f (t₀ - u)
    let fR' : ℝ → E := fun u => -f' (t₀ - u)
    let gR : ℝ → E := fun u => g (t₀ - u)
    let gR' : ℝ → E := fun u => -g' (t₀ - u)
    let vR : ℝ → E → E := fun u x => -v (t₀ - u) x
    have hmap : ∀ u ∈ Icc 0 (t₀ - t), t₀ - u ∈ Icc t t₀ := fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hres := dist_le_of_approx_trajectories_ODE_of_mem (v := vR) (s := fun _ => s) (K := K)
      (a := 0) (b := t₀ - t) (f := fR) (f' := fR') (g := gR) (g' := gR')
      (fun u hu => by
        have hv' := hv (t₀ - u) (hsub (hmap u (Ico_subset_Icc_self hu)))
        exact fun x hx y hy => by simpa [vR, edist_neg_neg] using hv' hx hy)
      (hf.comp (continuous_const.sub continuous_id).continuousOn (fun u hu => hsub (hmap u hu)))
      (fun u hu => by
        have h1 := hf' (t₀ - u) (hsub (hmap u (Ico_subset_Icc_self hu)))
        have h2 : HasDerivWithinAt (fun w : ℝ => t₀ - w) (-1) (Ici u ∩ Iio (t₀ - t)) u :=
          (((hasDerivAt_id u).const_sub t₀).hasDerivWithinAt).mono inter_subset_left
        have hmaps : MapsTo (fun w => t₀ - w) (Ici u ∩ Iio (t₀ - t)) (Icc a b) := fun w hw =>
          ⟨le_trans ht.1 (by show t ≤ t₀ - w; linarith [mem_Iio.mp hw.2]),
           le_trans (by show t₀ - w ≤ t₀; linarith [mem_Ici.mp hw.1, hu.1]) ht₀.2⟩
        have hc := (HasDerivWithinAt.scomp u h1 h2 hmaps).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
          ⟨Iio (t₀ - t), isOpen_Iio, hu.2, fun w hw => ⟨hw.2, hw.1⟩⟩)
        simpa [fR, fR', Function.comp_def] using hc)
      (fun u hu => by
        simpa [fR, fR', vR, dist_neg_neg] using f_bound (t₀ - u) (hsub (hmap u (Ico_subset_Icc_self hu))))
      (fun u hu => hfs (t₀ - u) (hsub (hmap u (Ico_subset_Icc_self hu))))
      (hg.comp (continuous_const.sub continuous_id).continuousOn (fun u hu => hsub (hmap u hu)))
      (fun u hu => by
        have h1 := hg' (t₀ - u) (hsub (hmap u (Ico_subset_Icc_self hu)))
        have h2 : HasDerivWithinAt (fun w : ℝ => t₀ - w) (-1) (Ici u ∩ Iio (t₀ - t)) u :=
          (((hasDerivAt_id u).const_sub t₀).hasDerivWithinAt).mono inter_subset_left
        have hmaps : MapsTo (fun w => t₀ - w) (Ici u ∩ Iio (t₀ - t)) (Icc a b) := fun w hw =>
          ⟨le_trans ht.1 (by show t ≤ t₀ - w; linarith [mem_Iio.mp hw.2]),
           le_trans (by show t₀ - w ≤ t₀; linarith [mem_Ici.mp hw.1, hu.1]) ht₀.2⟩
        have hc := (HasDerivWithinAt.scomp u h1 h2 hmaps).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
          ⟨Iio (t₀ - t), isOpen_Iio, hu.2, fun w hw => ⟨hw.2, hw.1⟩⟩)
        simpa [gR, gR', Function.comp_def] using hc)
      (fun u hu => by
        simpa [gR, gR', vR, dist_neg_neg] using g_bound (t₀ - u) (hsub (hmap u (Ico_subset_Icc_self hu))))
      (fun u hu => hgs (t₀ - u) (hsub (hmap u (Ico_subset_Icc_self hu))))
      (by simpa [fR, gR] using h0) (t₀ - t) ⟨by linarith, le_rfl⟩
    simpa [fR, gR] using hres

/-- Global existence of a solution to a globally Lipschitz continuous ODE `x' = v t x` on `ℝ`,
with `x t₀ = x₀`, with uniform Lipschitz constant `K` (e.g., bounded vector fields or linear ODEs). -/
theorem exists_global_ode_linear_growth [CompleteSpace E] {v : ℝ → E → E} {K : ℝ≥0} {M : ℝ} (hM : 0 < M)
    (hcont : Continuous (Function.uncurry v))
    (hlip : ∀ t : ℝ, LipschitzWith K (v t))
    (hbound : ∀ t : ℝ, ∀ x : E, ‖v t x‖ ≤ M * (1 + ‖x‖))
    (t₀ : ℝ) (x₀ : E) :
    ∃ φ : ℝ → E, φ t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt φ (v t (φ t)) t := by
  -- Use IsPicardLindelof to extend step-by-step on [t₀ - N, t₀ + N]
  have hlocal : ∀ (t₁ : ℝ) (x₁ : E) (R : ℝ), ‖x₁‖ ≤ R → 0 ≤ R →
      ∃ α : ℝ → E, α t₁ = x₁ ∧
        ∀ t ∈ Icc (t₁ - 1 / (2 * (M * (2 + R)))) (t₁ + 1 / (2 * (M * (2 + R)))),
          HasDerivWithinAt α (v t (α t)) (Icc (t₁ - 1 / (2 * (M * (2 + R)))) (t₁ + 1 / (2 * (M * (2 + R))))) t := by
    intro t₁ x₁ R hx₁ hR
    set B : ℝ := M * (2 + R)
    have hB : 0 < B := mul_pos hM (by linarith)
    set δ : ℝ := 1 / (2 * B)
    have hδ : 0 < δ := by positivity
    let L : ℝ≥0 := ⟨B, le_of_lt hB⟩
    let t₁' : Icc (t₁ - δ) (t₁ + δ) := ⟨t₁, by linarith, by linarith⟩
    have hpl : IsPicardLindelof v t₁' x₁ 1 0 L K :=
      { lipschitzOnWith := fun t _ => (hlip t).lipschitzOnWith
        continuousOn := fun x _ => (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn
        norm_le := fun t _ x hx => by
          have hnx : ‖x‖ ≤ R + 1 := by
            have : ‖x - x₁‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hx
            calc ‖x‖ = ‖(x - x₁) + x₁‖ := by simp
              _ ≤ ‖x - x₁‖ + ‖x₁‖ := norm_add_le _ _
              _ ≤ 1 + R := add_le_add this hx₁
              _ = R + 1 := by ring
          exact le_trans (hbound t x) (by change M * (1 + ‖x‖) ≤ M * (2 + R); nlinarith)
        mul_max_le := by
          have h1 : B * δ = 1 / 2 := by dsimp [δ]; field_simp
          have hm : max ((t₁ + δ) - (t₁' : ℝ)) ((t₁' : ℝ) - (t₁ - δ)) = δ := by simp [t₁']
          change (L : ℝ) * max ((t₁ + δ) - (t₁' : ℝ)) ((t₁' : ℝ) - (t₁ - δ)) ≤ ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)
          rw [hm, NNReal.coe_one, NNReal.coe_zero, sub_zero]; change B * δ ≤ 1; linarith }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_self le_rfl)
  -- Chain steps on [t₀, t₀ + T] and [t₀ - T, t₀] using a uniform radius bound R_T = (1 + ‖x₀‖) * exp(M * T)
  have hinterval : ∀ T : ℝ, 0 < T →
      ∃ φ : ℝ → E, φ t₀ = x₀ ∧
        ∀ t ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt φ (v t (φ t)) (Icc (t₀ - T) (t₀ + T)) t := by
    intro T hT
    set R : ℝ := (1 + ‖x₀‖) * Real.exp (M * T)
    have hR_pos : 0 < R := mul_pos (by positivity) (Real.exp_pos _)
    set B : ℝ := M * (2 + R)
    have hB_pos : 0 < B := mul_pos hM (by linarith)
    set δ : ℝ := 1 / (2 * B)
    have hδ_pos : 0 < δ := by positivity
    -- Bound any solution on [t₀ - T, t₀ + T] by R using Gronwall against constant 0? Better: direct norm bound!
    have hnorm_bound : ∀ {a b : ℝ} {α : ℝ → E},
        t₀ ∈ Icc a b → Icc a b ⊆ Icc (t₀ - T) (t₀ + T) → α t₀ = x₀ →
        (∀ t ∈ Icc a b, HasDerivWithinAt α (v t (α t)) (Icc a b) t) →
        ∀ t ∈ Icc a b, ‖α t‖ ≤ R := by
      intro a b α ht₀ hsub h0 hderiv t ht
      have hα_cont : ContinuousOn α (Icc a b) := HasDerivWithinAt.continuousOn hderiv
      have hgb : ∀ u ∈ Icc a b, dist (α u) 0 ≤ gronwallBound ‖x₀‖ M M |u - t₀| := by
        -- Compare α with g = 0 using dist_le_of_approx_Icc? Wait: ‖v u x - v u 0‖ ≤ K ‖x‖,
        -- better directly use norm_le_gronwallBound_of_norm_deriv_right_le!
        intro u hu
        rcases le_total t₀ u with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          have hsub' : Icc t₀ u ⊆ Icc a b := Icc_subset_Icc ht₀.1 hu.2
          have := norm_le_gronwallBound_of_norm_deriv_right_le
            (f := α) (f' := fun s => v s (α s)) (δ := ‖x₀‖) (K := M) (ε := M) (a := t₀) (b := u)
            (hα_cont.mono hsub')
            (fun s hs => (hderiv s (hsub' (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
              (mem_nhdsWithin.mpr ⟨Iio u, isOpen_Iio, hs.2, fun w hw =>
                ⟨le_trans ht₀.1 (le_trans hs.1 (mem_Ici.mp hw.2)), le_trans (le_of_lt (mem_Iio.mp hw.1)) hu.2⟩⟩))
            (by rw [h0])
            (fun s _ => by linarith [hbound s (α s)]) u ⟨hle, le_rfl⟩
          simpa [dist_eq_norm] using this
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          have hsub' : Icc u t₀ ⊆ Icc a b := Icc_subset_Icc hu.1 ht₀.2
          have := norm_le_gronwallBound_of_norm_deriv_right_le
            (f := fun s => α (t₀ - s)) (f' := fun s => -v (t₀ - s) (α (t₀ - s)))
            (δ := ‖x₀‖) (K := M) (ε := M) (a := 0) (b := t₀ - u)
            (hα_cont.comp (continuous_const.sub continuous_id).continuousOn
              (fun s hs => hsub' ⟨by linarith [hs.2], by linarith [hs.1]⟩))
            (fun s hs => by
              have h1 := hderiv (t₀ - s) (hsub' ⟨by linarith [hs.2], by linarith [hs.1]⟩)
              have h2 : HasDerivWithinAt (fun w : ℝ => t₀ - w) (-1) (Ici s ∩ Iio (t₀ - u)) s :=
                (((hasDerivAt_id s).const_sub t₀).hasDerivWithinAt).mono inter_subset_left
              have hmaps : MapsTo (fun w => t₀ - w) (Ici s ∩ Iio (t₀ - u)) (Icc a b) := fun w hw =>
                ⟨le_trans hu.1 (by show u ≤ t₀ - w; linarith [mem_Iio.mp hw.2]),
                 le_trans (by show t₀ - w ≤ t₀; linarith [mem_Ici.mp hw.1, hs.1]) ht₀.2⟩
              simpa [Function.comp_def] using (HasDerivWithinAt.scomp s h1 h2 hmaps).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
                ⟨Iio (t₀ - u), isOpen_Iio, hs.2, fun w hw => ⟨hw.2, hw.1⟩⟩))
            (by simp [h0])
            (fun s _ => by rw [norm_neg]; linarith [hbound (t₀ - s) (α (t₀ - s))])
            (t₀ - u) ⟨by linarith, le_rfl⟩
          simpa [dist_eq_norm] using this
      have h1 := hgb t ht
      rw [dist_zero_right] at h1
      have htabs : |t - t₀| ≤ T := abs_le.mpr ⟨by linarith [(hsub ht).1], by linarith [(hsub ht).2]⟩
      have hgb_val : gronwallBound ‖x₀‖ M M |t - t₀| ≤ R := by
        rw [gronwallBound_of_K_ne_0 (ne_of_gt hM)]
        dsimp only
        rw [div_self (ne_of_gt hM), one_mul]
        have hexp : Real.exp (M * |t - t₀|) ≤ Real.exp (M * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htabs (le_of_lt hM))
        have : ‖x₀‖ * Real.exp (M * |t - t₀|) + (Real.exp (M * |t - t₀|) - 1) =
            (1 + ‖x₀‖) * Real.exp (M * |t - t₀|) - 1 := by ring
        rw [this]
        have hpos : 0 ≤ 1 + ‖x₀‖ := by positivity
        linarith [mul_le_mul_of_nonneg_left hexp hpos]
      exact le_trans h1 hgb_val
    -- Induction on n : ℕ extends solution to Icc (t₀ - min T (n * (δ / 2))) (t₀ + min T (n * (δ / 2)))
    have hnat : ∀ n : ℕ, ∃ α : ℝ → E, α t₀ = x₀ ∧
        ∀ t ∈ Icc (t₀ - min T (n * (δ / 2))) (t₀ + min T (n * (δ / 2))),
          HasDerivWithinAt α (v t (α t))
            (Icc (t₀ - min T (n * (δ / 2))) (t₀ + min T (n * (δ / 2)))) t := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun _ => x₀, rfl, fun t ht => ?_⟩
        have h0m : min T ((0 : ℕ) * (δ / 2)) = 0 := by simp [le_of_lt hT]
        have hteq : t = t₀ := le_antisymm (by rw [h0m, add_zero] at ht; exact ht.2)
          (by rw [h0m, sub_zero] at ht; exact ht.1)
        subst hteq
        have hI : Icc (t - min T ((0 : ℕ) * (δ / 2))) (t + min T ((0 : ℕ) * (δ / 2))) = {t} := by
          rw [h0m, sub_zero, add_zero, Icc_self]
        rw [hI]
        rw [hasDerivWithinAt_iff_tendsto_slope]
        simp
      | succ n ih =>
        obtain ⟨α, hα0, hαd⟩ := ih
        set s := min T (n * (δ / 2))
        set s' := min T ((n + 1 : ℕ) * (δ / 2))
        have hs_nn : 0 ≤ s := le_min (le_of_lt hT) (by positivity)
        have hs_le : s ≤ T := min_le_left _ _
        have hs'_le : s' ≤ T := min_le_left _ _
        have hss' : s ≤ s' := min_le_min_left T (by push_cast; linarith)
        have hgap : s' - s ≤ δ / 2 := by
          by_cases h1 : (n : ℝ) * (δ / 2) ≤ T
          · have : s = n * (δ / 2) := min_eq_right h1
            have : s' ≤ (n + 1 : ℕ) * (δ / 2) := min_le_right _ _
            push_cast at this; linarith
          · push Not at h1
            have : s = T := min_eq_left (le_of_lt h1)
            have : s' = T := min_eq_left (by push_cast; linarith)
            linarith
        -- Right extension from t₀ + s
        have hR_le : ‖α (t₀ + s)‖ ≤ R := hnorm_bound ⟨by linarith, by linarith⟩
          (Icc_subset_Icc (by linarith) (by linarith)) hα0 hαd (t₀ + s) ⟨by linarith, le_rfl⟩
        obtain ⟨βR, hβR0, hβRd⟩ := hlocal (t₀ + s) (α (t₀ + s)) R hR_le (le_of_lt hR_pos)
        -- Left extension from t₀ - s
        have hL_le : ‖α (t₀ - s)‖ ≤ R := hnorm_bound ⟨by linarith, by linarith⟩
          (Icc_subset_Icc (by linarith) (by linarith)) hα0 hαd (t₀ - s) ⟨le_rfl, by linarith⟩
        obtain ⟨βL, hβL0, hβLd⟩ := hlocal (t₀ - s) (α (t₀ - s)) R hL_le (le_of_lt hR_pos)
        -- Glue βL on (-∞, t₀ - s], α on [t₀ - s, t₀ + s], βR on [t₀ + s, ∞)
        let γ : ℝ → E := fun t =>
          if t < t₀ - s then βL t else if t ≤ t₀ + s then α t else βR t
        refine ⟨γ, by simp [γ, show ¬ t₀ < t₀ - s by linarith, show t₀ ≤ t₀ + s by linarith, hα0],
          fun t ht => ?_⟩
        by_cases hlt : t < t₀ - s
        · have hmemL : t ∈ Icc (t₀ - s - δ) (t₀ - s + δ) := ⟨by linarith [ht.1], by linarith⟩
          have hdL : HasDerivWithinAt βL (v t (βL t)) (Icc (t₀ - s') (t₀ + s')) t :=
            (hβLd t hmemL).mono_of_mem_nhdsWithin
              (mem_nhdsWithin.mpr ⟨Iio (t₀ - s), isOpen_Iio, hlt, fun w hw =>
                ⟨by linarith [hw.2.1], by linarith [mem_Iio.mp hw.1]⟩⟩)
          have hdL' : HasDerivWithinAt βL (v t (βL t)) (Icc (t₀ - s') (t₀ + s') ∩ Iio (t₀ - s)) t :=
            hdL.mono inter_subset_left
          have hγ' : HasDerivWithinAt γ (v t (βL t)) (Icc (t₀ - s') (t₀ + s') ∩ Iio (t₀ - s)) t :=
            hdL'.congr (fun w hw => if_pos hw.2) (if_pos hlt)
          rw [show γ t = βL t from if_pos hlt]
          exact hγ'.mono_of_mem_nhdsWithin
            (mem_nhdsWithin.mpr ⟨Iio (t₀ - s), isOpen_Iio, hlt, fun w hw => ⟨hw.2, hw.1⟩⟩)
        · push Not at hlt
          by_cases hgt : t₀ + s < t
          · have hmemR : t ∈ Icc (t₀ + s - δ) (t₀ + s + δ) := ⟨by linarith, by linarith [ht.2]⟩
            have hdR : HasDerivWithinAt βR (v t (βR t)) (Icc (t₀ - s') (t₀ + s')) t :=
              (hβRd t hmemR).mono_of_mem_nhdsWithin
                (mem_nhdsWithin.mpr ⟨Ioi (t₀ + s), isOpen_Ioi, hgt, fun w hw =>
                  ⟨by linarith [mem_Ioi.mp hw.1], by linarith [hw.2.2]⟩⟩)
            have hγt : γ t = βR t := by simp [γ, show ¬ t < t₀ - s by linarith, show ¬ t ≤ t₀ + s by linarith]
            have hγ' := (hdR.mono inter_subset_left).congr
              (fun w hw => by
                have hgtw : t₀ + s < w := mem_Ioi.mp hw.2
                simp [γ, show ¬ w < t₀ - s by linarith, show ¬ w ≤ t₀ + s by linarith]) hγt
            rw [hγt]
            exact hγ'.mono_of_mem_nhdsWithin
              (mem_nhdsWithin.mpr ⟨Ioi (t₀ + s), isOpen_Ioi, hgt, fun w hw => ⟨hw.2, hw.1⟩⟩)
          · push Not at hgt
            have hγt : γ t = α t := by simp [γ, not_lt.mpr hlt, hgt]
            rw [hγt]
            by_cases h_eqL : t = t₀ - s
            · rw [h_eqL] at hγt ⊢
              have hleft : HasDerivWithinAt γ (v (t₀ - s) (α (t₀ - s))) (Iic (t₀ - s) ∩ Icc (t₀ - s') (t₀ + s')) (t₀ - s) := by
                have hd := (hβLd (t₀ - s) ⟨by linarith, by linarith⟩).mono (s := Iic (t₀ - s) ∩ Icc (t₀ - s') (t₀ + s'))
                  (fun w hw => ⟨by linarith [hw.2.1], by linarith [mem_Iic.mp hw.1]⟩)
                rw [hβL0] at hd
                exact hd.congr (fun w hw => by
                  rcases lt_or_eq_of_le (mem_Iic.mp hw.1) with hlt' | heq'
                  · exact if_pos hlt'
                  · rw [heq']; simp [γ, show t₀ - s ≤ t₀ + s by linarith, hβL0])
                  (by simp [γ, show t₀ - s ≤ t₀ + s by linarith, hβL0])
              have hright : HasDerivWithinAt γ (v (t₀ - s) (α (t₀ - s))) (Ici (t₀ - s) ∩ Icc (t₀ - s') (t₀ + s')) (t₀ - s) := by
                by_cases hs0 : s = 0
                · rw [hs0] at hβRd hβR0 ⊢
                  have hd := (hβRd (t₀ + 0) ⟨by linarith, by linarith⟩).mono (s := Ici (t₀ - 0) ∩ Icc (t₀ - s') (t₀ + s'))
                    (fun w hw => ⟨by linarith [mem_Ici.mp hw.1], by linarith [hw.2.2]⟩)
                  rw [hβR0] at hd
                  simp only [sub_zero, add_zero] at hd hβR0 ⊢
                  exact hd.congr (fun w hw => by
                    rcases lt_or_eq_of_le (mem_Ici.mp hw.1) with hlt' | heq'
                    · simp [γ, hs0, show ¬ w < t₀ by linarith, show ¬ w ≤ t₀ by linarith]
                    · rw [← heq']; simp [γ, hs0, hβR0])
                    (by simp [γ, hs0, hβR0])
                · have hd := hαd (t₀ - s) ⟨le_rfl, by linarith⟩
                  have hd' : HasDerivWithinAt γ (v (t₀ - s) (α (t₀ - s))) (Icc (t₀ - s) (t₀ + s)) (t₀ - s) :=
                    hd.congr (fun w hw => by simp [γ, not_lt.mpr hw.1, hw.2]) (by simp [γ, show t₀ - s ≤ t₀ + s by linarith])
                  exact hd'.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
                    ⟨Iio (t₀ + s), isOpen_Iio, show t₀ - s < t₀ + s by linarith [lt_of_le_of_ne hs_nn (Ne.symm hs0)],
                      fun w hw => ⟨mem_Ici.mp hw.2.1, le_of_lt (mem_Iio.mp hw.1)⟩⟩)
              have hu := hleft.union hright
              have heq_set : (Iic (t₀ - s) ∩ Icc (t₀ - s') (t₀ + s')) ∪ (Ici (t₀ - s) ∩ Icc (t₀ - s') (t₀ + s')) =
                  Icc (t₀ - s') (t₀ + s') := by
                rw [← union_inter_distrib_right, Iic_union_Ici, univ_inter]
              rwa [heq_set] at hu
            · by_cases h_eqR : t = t₀ + s
              · rw [h_eqR] at hγt ⊢
                have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (fun h0 => h_eqL (by rw [h_eqR, ← h0]; ring))
                have hleft : HasDerivWithinAt γ (v (t₀ + s) (α (t₀ + s))) (Iic (t₀ + s) ∩ Icc (t₀ - s') (t₀ + s')) (t₀ + s) := by
                  have hd := hαd (t₀ + s) ⟨by linarith, le_rfl⟩
                  have hd' : HasDerivWithinAt γ (v (t₀ + s) (α (t₀ + s))) (Icc (t₀ - s) (t₀ + s)) (t₀ + s) :=
                    hd.congr (fun w hw => by simp [γ, not_lt.mpr hw.1, hw.2]) (by simp [γ, show ¬ t₀ + s < t₀ - s by linarith])
                  exact hd'.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
                    ⟨Ioi (t₀ - s), isOpen_Ioi, show t₀ - s < t₀ + s by linarith,
                      fun w hw => ⟨le_of_lt (mem_Ioi.mp hw.1), mem_Iic.mp hw.2.1⟩⟩)
                have hright : HasDerivWithinAt γ (v (t₀ + s) (α (t₀ + s))) (Ici (t₀ + s) ∩ Icc (t₀ - s') (t₀ + s')) (t₀ + s) := by
                  have hd := (hβRd (t₀ + s) ⟨by linarith, by linarith⟩).mono (s := Ici (t₀ + s) ∩ Icc (t₀ - s') (t₀ + s'))
                    (fun w hw => ⟨by linarith [mem_Ici.mp hw.1], by linarith [hw.2.2]⟩)
                  rw [hβR0] at hd
                  exact hd.congr (fun w hw => by
                    rcases lt_or_eq_of_le (mem_Ici.mp hw.1) with hlt' | heq'
                    · simp [γ, show ¬ w < t₀ - s by linarith, show ¬ w ≤ t₀ + s by linarith]
                    · rw [← heq']; simp [γ, show ¬ t₀ + s < t₀ - s by linarith, hβR0])
                    (by simp [γ, show ¬ t₀ + s < t₀ - s by linarith, hβR0])
                have hu := hleft.union hright
                have heq_set : (Iic (t₀ + s) ∩ Icc (t₀ - s') (t₀ + s')) ∪ (Ici (t₀ + s) ∩ Icc (t₀ - s') (t₀ + s')) =
                    Icc (t₀ - s') (t₀ + s') := by
                  rw [← union_inter_distrib_right, Iic_union_Ici, univ_inter]
                rwa [heq_set] at hu
              · -- Strictly inside (t₀ - s, t₀ + s)
                have hlt1 : t₀ - s < t := lt_of_le_of_ne hlt (Ne.symm h_eqL)
                have hgt1 : t < t₀ + s := lt_of_le_of_ne hgt h_eqR
                have hd := (hαd t ⟨le_of_lt hlt1, le_of_lt hgt1⟩).congr
                  (fun w hw => by simp [γ, not_lt.mpr hw.1, hw.2]) hγt
                exact hd.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
                  ⟨Ioo (t₀ - s) (t₀ + s), isOpen_Ioo, ⟨hlt1, hgt1⟩, fun w hw => ⟨le_of_lt hw.1.1, le_of_lt hw.1.2⟩⟩)
    obtain ⟨N, hN⟩ := exists_nat_ge (T / (δ / 2))
    have hmin : min T (N * (δ / 2)) = T := min_eq_left (by
      have := (div_le_iff₀ (by positivity : 0 < δ / 2)).mp hN; linarith)
    obtain ⟨α, hα0, hαd⟩ := hnat N
    rw [hmin] at hαd
    exact ⟨α, hα0, hαd⟩
  -- Glue across all N : ℕ using global uniqueness ODE_solution_unique_univ!
  choose φN hφN0 hφNd using fun N : ℕ => hinterval (N + 1 : ℝ) (by positivity)
  have hagree : ∀ (N M : ℕ), N ≤ M → ∀ t ∈ Icc (t₀ - (N + 1 : ℝ)) (t₀ + (N + 1 : ℝ)), φN N t = φN M t := by
    intro N M hNM t ht
    have hNM_r : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM
    have hsub : Icc (t₀ - (N + 1 : ℝ)) (t₀ + (N + 1 : ℝ)) ⊆ Icc (t₀ - (M + 1 : ℝ)) (t₀ + (M + 1 : ℝ)) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hd_val := dist_le_of_approx_Icc (v := v) (s := univ) (K := K) (εf := 0) (εg := 0) (δ := 0)
      (a := t₀ - (N + 1 : ℝ)) (b := t₀ + (N + 1 : ℝ)) (t₀ := t₀)
      (f := φN N) (f' := fun u => v u (φN N u)) (g := φN M) (g' := fun u => v u (φN M u))
      ⟨by linarith, by linarith⟩
      (fun u _ => (hlip u).lipschitzOnWith)
      (HasDerivWithinAt.continuousOn (hφNd N))
      (fun u hu => hφNd N u hu)
      (fun _ _ => by simp)
      (fun _ _ => trivial)
      ((HasDerivWithinAt.continuousOn (hφNd M)).mono hsub)
      (fun u hu => (hφNd M u (hsub hu)).mono hsub)
      (fun _ _ => by simp)
      (fun _ _ => trivial)
      (by simp [hφN0]) t ht
    exact dist_le_zero.mp (by simpa [gronwallBound_ε0_δ0] using hd_val)
  let φ : ℝ → E := fun t => φN (Nat.ceil |t - t₀|) t
  have hφ_eq : ∀ (N : ℕ) (t : ℝ), |t - t₀| < N + 1 → φ t = φN N t := by
    intro N t ht
    set M := Nat.ceil |t - t₀|
    have htM : t ∈ Icc (t₀ - (M + 1 : ℝ)) (t₀ + (M + 1 : ℝ)) := by
      have := Nat.le_ceil |t - t₀|
      have := abs_le.mp (le_trans this (by linarith : (M : ℝ) ≤ M + 1))
      exact ⟨by linarith, by linarith⟩
    have htN : t ∈ Icc (t₀ - (N + 1 : ℝ)) (t₀ + (N + 1 : ℝ)) := by
      have := abs_lt.mp ht; exact ⟨by linarith, by linarith⟩
    rcases le_total M N with hMN | hNM
    · exact hagree M N hMN t htM
    · exact (hagree N M hNM t htN).symm
  refine ⟨φ, by simp [φ, hφN0], fun t => ?_⟩
  set N := Nat.ceil |t - t₀|
  have ht_in : t ∈ Ioo (t₀ - (N + 1 : ℝ)) (t₀ + (N + 1 : ℝ)) := by
    have := abs_le.mp (Nat.le_ceil |t - t₀|)
    exact ⟨by linarith, by linarith⟩
  have hev : φ =ᶠ[𝓝 t] φN N := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_in] with s hs
    exact hφ_eq N s (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hd : HasDerivAt (φN N) (v t (φN N t)) t :=
    (hφNd N t (Ioo_subset_Icc_self ht_in)).hasDerivAt (Icc_mem_nhds ht_in.1 ht_in.2)
  rw [← hφ_eq N t (abs_lt.mpr ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩)] at hd
  exact hd.congr_of_eventuallyEq hev

end LocalFlow

section SmoothFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Variational formula: if `φ` solves `∂_t φ = X t (φ (t, x))` with `φ (t₀, x) = x` and
`L` solves the linearized ODE `L' = D₂ X(s, φ(s, x)) ∘ L` with `L t₀ = id`, then
`HasFDerivAt (fun y => φ (t, y)) (L t) x`. -/
lemma hasFDerivAt_flow_from_linear_ode {X : ℝ → E → E} {K : ℝ≥0} {t₀ t : ℝ} {x : E}
    {φ : ℝ → E → E} {L : ℝ → E →L[ℝ] E}
    (hX : ContDiff ℝ ∞ (Function.uncurry X))
    (hlip : ∀ s : ℝ, LipschitzWith K (X s))
    (hφ_init : ∀ y : E, φ t₀ y = y)
    (hφ_deriv : ∀ (y : E) (s : ℝ), HasDerivAt (fun u => φ u y) (X s (φ s y)) s)
    (hL0 : L t₀ = ContinuousLinearMap.id ℝ E)
    (hL' : ∀ s : ℝ, HasDerivAt L ((fderiv ℝ (X s) (φ s x)).comp (L s)) s) :
    HasFDerivAt (fun y => φ t y) (L t) x := by
  set c := min t₀ t
  set d := max t₀ t
  have ht₀_cd : t₀ ∈ Icc c d := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_cd : t ∈ Icc c d := ⟨min_le_right _ _, le_max_right _ _⟩
  have hcd_le : c ≤ d := le_trans ht₀_cd.1 ht₀_cd.2
  -- Derivative map DX (s, z) = fderiv ℝ (X s) z
  let DX : ℝ × E → (E →L[ℝ] E) := fun p => fderiv ℝ (X p.1) p.2
  have hDX_eq : ∀ p : ℝ × E,
      DX p = (fderiv ℝ (Function.uncurry X) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun p => by
    have hdX := (hX.differentiable (by simp)).differentiableAt (x := p)
    have hcomp := hdX.hasFDerivAt.comp (𝕜 := ℝ) p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
    simpa [DX, Function.comp_def, ContinuousLinearMap.inr] using hcomp.fderiv
  have hDX_cont : Continuous DX := by
    have hcont_f : Continuous (fun p : ℝ × E => fderiv ℝ (Function.uncurry X) p) :=
      hX.continuous_fderiv (by simp)
    have hcomp_c : Continuous (fun L : ℝ × E →L[ℝ] E => L.comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)).continuous
    exact (hcomp_c.comp hcont_f).congr (fun p => (hDX_eq p).symm)
  -- Bound ‖φ s x‖ on [c, d]
  have hγ_cont : Continuous (fun s => φ s x) :=
    continuous_iff_continuousAt.mpr fun s => (hφ_deriv x s).continuousAt
  obtain ⟨Rγ, hRγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont.continuousOn
  set R : ℝ := max Rγ 0 + 1
  -- Compact box Icc c d ×ˢ closedBall 0 R (uses FiniteDimensional -> ProperSpace!)
  have hK_comp : IsCompact (Icc c d ×ˢ closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hDX_cont.continuousOn
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_bd : ∀ s ∈ Icc c d, ‖DX (s, φ s x)‖ ≤ M := fun s hs => by
    have hmem : (s, φ s x) ∈ Icc c d ×ˢ closedBall (0 : E) R :=
      ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [hRγ s hs, le_max_left Rγ 0])⟩
    linarith [hM₀ _ hmem, le_max_left M₀ 0]
  -- Lipschitz bound on φ s y - φ s x
  have hφ_lip : ∀ y : E, ∀ s ∈ Icc c d, ‖φ s y - φ s x‖ ≤ Real.exp ((K : ℝ) * (d - c)) * ‖y - x‖ := by
    intro y s hs
    have hd := dist_le_of_approx_Icc (v := X) (s := univ) (K := K) (εf := 0) (εg := 0) (δ := ‖y - x‖)
      (a := c) (b := d) (t₀ := t₀)
      (f := fun u => φ u y) (f' := fun u => X u (φ u y))
      (g := fun u => φ u x) (g' := fun u => X u (φ u x))
      ht₀_cd (fun u _ => (hlip u).lipschitzOnWith)
      (continuous_iff_continuousAt.mpr fun u => (hφ_deriv y u).continuousAt).continuousOn
      (fun u _ => (hφ_deriv y u).hasDerivWithinAt) (fun _ _ => by simp) (fun _ _ => trivial)
      hγ_cont.continuousOn (fun u _ => (hφ_deriv x u).hasDerivWithinAt) (fun _ _ => by simp) (fun _ _ => trivial)
      (by simp [dist_eq_norm, hφ_init]) s hs
    rw [dist_eq_norm, add_zero, gronwallBound_ε0] at hd
    have hexp : Real.exp ((K : ℝ) * |s - t₀|) ≤ Real.exp ((K : ℝ) * (d - c)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hs.1, ht₀_cd.2], by linarith [hs.2, ht₀_cd.1]⟩) (NNReal.coe_nonneg K))
    calc ‖φ s y - φ s x‖ ≤ ‖y - x‖ * Real.exp ((K : ℝ) * |s - t₀|) := hd
      _ ≤ ‖y - x‖ * Real.exp ((K : ℝ) * (d - c)) := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = Real.exp ((K : ℝ) * (d - c)) * ‖y - x‖ := mul_comm _ _
  -- Check HasFDerivAt by ε-δ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set EK : ℝ := Real.exp ((K : ℝ) * (d - c))
  set C : ℝ := EK * ((Real.exp (M * (d - c)) - 1) / M) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ (Real.exp (M * (d - c)) - 1) / M := div_nonneg (by
      linarith [Real.one_le_exp (mul_nonneg (le_of_lt hM_pos) (sub_nonneg.mpr hcd_le))]) (le_of_lt hM_pos)
    positivity
  set η : ℝ := ε / C
  have hη_pos : 0 < η := div_pos hε hC_pos
  have huc := hK_comp.uniformContinuousOn_of_continuous hDX_cont.continuousOn
  obtain ⟨δu, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  set δv : ℝ := min 1 (δu / 2) / EK
  have hδv_pos : 0 < δv := div_pos (lt_min zero_lt_one (by linarith)) (Real.exp_pos _)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδv_pos] with v hv
  have hv_lt : ‖v‖ < δv := by simpa [mem_ball_zero_iff] using hv
  have hdiff_bd : ∀ s ∈ Icc c d, ‖φ s (x + v) - φ s x‖ ≤ min 1 (δu / 2) := fun s hs => by
    calc ‖φ s (x + v) - φ s x‖
        ≤ EK * ‖(x + v) - x‖ := hφ_lip (x + v) s hs
      _ = EK * ‖v‖ := by simp
      _ ≤ EK * δv := mul_le_mul_of_nonneg_left (le_of_lt hv_lt) (le_of_lt (Real.exp_pos _))
      _ = min 1 (δu / 2) := mul_div_cancel₀ _ (ne_of_gt (Real.exp_pos _))
  -- Linear remainder bound on [c, d] via MVT
  let linV : ℝ → E → E := fun s w => DX (s, φ s x) w
  let Mnn : ℝ≥0 := ⟨M, le_of_lt hM_pos⟩
  have hlin_lip : ∀ s ∈ Icc c d, LipschitzOnWith Mnn (linV s) univ := fun s hs =>
    ((DX (s, φ s x)).lipschitz.weaken (by exact_mod_cast hM_bd s hs)).lipschitzOnWith
  have hrem_bd : ∀ s ∈ Icc c d,
      dist (X s (φ s (x + v)) - X s (φ s x)) (linV s (φ s (x + v) - φ s x)) ≤ η * (EK * ‖v‖) := by
    intro s hs
    have hball_sub : ∀ z ∈ closedBall (φ s x) (min 1 (δu / 2)),
        ‖fderiv ℝ (fun w => X s w - DX (s, φ s x) w) z‖ ≤ η := by
      intro z hz
      have hz_mem : (s, z) ∈ Icc c d ×ˢ closedBall (0 : E) R := by
        refine ⟨hs, mem_closedBall_zero_iff.mpr ?_⟩
        have hz1 : ‖z - φ s x‖ ≤ 1 := le_trans (by simpa [mem_closedBall, dist_eq_norm] using hz) (min_le_left _ _)
        calc ‖z‖ = ‖(z - φ s x) + φ s x‖ := by simp
          _ ≤ ‖z - φ s x‖ + ‖φ s x‖ := norm_add_le _ _
          _ ≤ 1 + max Rγ 0 := add_le_add hz1 (le_trans (hRγ s hs) (le_max_left _ _))
          _ = R := by ring
      have hx_mem : (s, φ s x) ∈ Icc c d ×ˢ closedBall (0 : E) R :=
        ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [hRγ s hs, le_max_left Rγ 0])⟩
      have hd_eq : fderiv ℝ (fun w => X s w - DX (s, φ s x) w) z = DX (s, z) - DX (s, φ s x) := by
        have h1 : HasFDerivAt (X s) (DX (s, z)) z :=
          ((hX.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt.hasFDerivAt
        exact (h1.sub (DX (s, φ s x)).hasFDerivAt).fderiv
      rw [hd_eq]
      have hdist : dist (s, z) (s, φ s x) < δu := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa using hδu_pos, lt_of_le_of_lt (le_trans (mem_closedBall.mp hz) (min_le_right _ _)) (by linarith)⟩
      exact le_of_lt (by simpa [dist_eq_norm] using hδu (s, z) hz_mem (s, φ s x) hx_mem hdist)
    have hmvt := (convex_closedBall (φ s x) (min 1 (δu / 2))).norm_image_sub_le_of_norm_fderiv_le
      (f := fun w => X s w - DX (s, φ s x) w)
      (fun z _ => (((hX.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt.sub
        (DX (s, φ s x)).differentiableAt))
      hball_sub (mem_closedBall_self (le_min zero_le_one (by linarith)))
      (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hdiff_bd s hs))
    rw [dist_eq_norm]
    calc ‖(X s (φ s (x + v)) - X s (φ s x)) - DX (s, φ s x) (φ s (x + v) - φ s x)‖
        = ‖(X s (φ s (x + v)) - DX (s, φ s x) (φ s (x + v))) -
            (X s (φ s x) - DX (s, φ s x) (φ s x))‖ := by
          congr 1; simp [map_sub]; abel
      _ ≤ η * ‖φ s (x + v) - φ s x‖ := hmvt
      _ ≤ η * (EK * ‖v‖) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hη_pos)
          simpa using hφ_lip (x + v) s hs
  -- Apply two-sided Gronwall to f(s) = φ s (x + v) - φ s x and g(s) = L s v
  have hgron := dist_le_of_approx_Icc (v := linV) (s := univ) (K := Mnn)
    (εf := η * (EK * ‖v‖)) (εg := 0) (δ := 0) (a := c) (b := d) (t₀ := t₀)
    (f := fun s => φ s (x + v) - φ s x) (f' := fun s => X s (φ s (x + v)) - X s (φ s x))
    (g := fun s => L s v) (g' := fun s => (DX (s, φ s x)) (L s v))
    ht₀_cd hlin_lip
    ((continuous_iff_continuousAt.mpr fun s => (hφ_deriv (x + v) s).continuousAt).sub hγ_cont).continuousOn
    (fun s _ => ((hφ_deriv (x + v) s).sub (hφ_deriv x s)).hasDerivWithinAt)
    hrem_bd (fun _ _ => trivial)
    (continuous_iff_continuousAt.mpr fun s => ((hL' s).clm_apply (hasDerivAt_const s v)).continuousAt).continuousOn
    (fun s _ => by
      have := (hL' s).clm_apply (hasDerivAt_const s v)
      simpa using this.hasDerivWithinAt)
    (fun _ _ => by simp [linV]) (fun _ _ => trivial)
    (by simp [hφ_init, hL0]) t ht_cd
  have hMnn_eq : (Mnn : ℝ) = M := rfl
  rw [dist_eq_norm, add_zero, hMnn_eq, gronwallBound_of_K_ne_0 (ne_of_gt hM_pos)] at hgron
  dsimp only at hgron
  have htabs : |t - t₀| ≤ d - c := abs_le.mpr ⟨by linarith [ht_cd.1, ht₀_cd.2], by linarith [ht_cd.2, ht₀_cd.1]⟩
  have hexp : Real.exp (M * |t - t₀|) ≤ Real.exp (M * (d - c)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htabs (le_of_lt hM_pos))
  calc ‖φ t (x + v) - φ t x - L t v‖
      ≤ 0 * Real.exp (M * |t - t₀|) + (η * (EK * ‖v‖)) / M * (Real.exp (M * |t - t₀|) - 1) := hgron
    _ = η * (EK * ((Real.exp (M * |t - t₀|) - 1) / M)) * ‖v‖ := by ring
    _ ≤ η * (EK * ((Real.exp (M * (d - c)) - 1) / M)) * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hη_pos)
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos)
    _ ≤ η * C * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hη_pos)
        dsimp [C]; linarith
    _ = ε * ‖v‖ := by dsimp [η]; field_simp

end SmoothFlow

section CompactFlowSmoothness

/-- Smooth `1`-dimensional bump equal to `1` on `[-B, B]` and `0` outside `(-B - 1, B + 1)`. -/
noncomputable def bump1D (B t : ℝ) : ℝ :=
  Real.smoothTransition (B + 1 - t) * Real.smoothTransition (t + B + 1)

lemma bump1D_contDiff (B : ℝ) : ContDiff ℝ ∞ (bump1D B) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const))

lemma bump1D_eq_one {B t : ℝ} (ht : |t| ≤ B) : bump1D B t = 1 := by
  have ⟨h1, h2⟩ := abs_le.mp ht
  unfold bump1D
  rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma bump1D_eq_zero {B t : ℝ} (ht : B + 1 ≤ |t|) : bump1D B t = 0 := by
  unfold bump1D
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [abs_of_neg h] at ht
    rw [show Real.smoothTransition (t + B + 1) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- Smooth cutoff on linear maps `(Fin d → ℝ) →L[ℝ] (Fin d → ℝ)`, equal to `1` on `‖L‖ ≤ B`
and `0` whenever `‖L‖ ≥ d * (B + 1)`. -/
noncomputable def bumpMat (d : ℕ) (B : ℝ) (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : ℝ :=
  ∏ i : Fin d, ∏ j : Fin d, bump1D B (L (Pi.single j 1) i)

lemma bumpMat_contDiff (d : ℕ) (B : ℝ) : ContDiff ℝ ∞ (bumpMat d B) := by
  unfold bumpMat
  have hprod : ∀ (s : Finset (Fin d)) (f : Fin d → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) → ℝ),
      (∀ i ∈ s, ContDiff ℝ ∞ (f i)) → ContDiff ℝ ∞ (fun L => ∏ i ∈ s, f i L) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  refine hprod _ _ fun i _ => hprod _ _ fun j _ => (bump1D_contDiff B).comp ?_
  let evalIJ : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin d → ℝ) (Pi.single j (1 : ℝ) : Fin d → ℝ))
  exact evalIJ.contDiff

lemma bumpMat_eq_one {d : ℕ} {B : ℝ} {L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hL : ‖L‖ ≤ B) : bumpMat d B L = 1 := by
  unfold bumpMat
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => bump1D_eq_one ?_
  have h1 : |L (Pi.single j 1) i| ≤ ‖L (Pi.single j 1)‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (L (Pi.single j 1)) i
  have h2 : ‖L (Pi.single j 1)‖ ≤ ‖L‖ * ‖(Pi.single j 1 : Fin d → ℝ)‖ := L.le_opNorm _
  have h3 : ‖(Pi.single j 1 : Fin d → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  linarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg L)]

lemma bumpMat_eq_zero {d : ℕ} {B : ℝ} (hB : 0 ≤ B) {L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hL : (d : ℝ) * (B + 1) < ‖L‖) : bumpMat d B L = 0 := by
  by_contra hne
  have hentry : ∀ i j : Fin d, |L (Pi.single j 1) i| ≤ B + 1 := by
    intro i j
    by_contra hgt
    push Not at hgt
    have hz := bump1D_eq_zero (le_of_lt hgt)
    have hprod0 : bumpMat d B L = 0 := by
      unfold bumpMat
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) hz)
    exact hne hprod0
  have hle : ‖L‖ ≤ (d : ℝ) * (B + 1) := by
    refine L.opNorm_le_bound (by positivity) fun x => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hx_eq : x = ∑ j : Fin d, x j • (Pi.single j 1 : Fin d → ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hLx : L x i = ∑ j : Fin d, x j * L (Pi.single j 1) i := by
      conv_lhs => rw [hx_eq]
      simp [map_sum, map_smul, Finset.sum_apply]
    rw [Real.norm_eq_abs, hLx]
    calc |∑ j : Fin d, x j * L (Pi.single j 1) i|
        ≤ ∑ j : Fin d, |x j * L (Pi.single j 1) i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |x j| * |L (Pi.single j 1) i| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ _j : Fin d, ‖x‖ * (B + 1) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul ?_ (hentry i j) (abs_nonneg _) (norm_nonneg x)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      _ = (d : ℝ) * (B + 1) * ‖x‖ := by simp [Finset.sum_const]; ring
  linarith

/-- Joint `HasFDerivAt` from continuous partial derivatives on an open set. -/
lemma hasFDerivAt_joint_of_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → E} {ft : ℝ × E → E} {fx : ℝ × E → (E →L[ℝ] E)}
    {p : ℝ × E} {U : Set (ℝ × E)} (hU : IsOpen U) (hp : p ∈ U)
    (hft : ∀ q ∈ U, HasDerivAt (fun s => f (s, q.2)) (ft q) q.1)
    (hfx : ∀ q ∈ U, HasFDerivAt (fun y => f (q.1, y)) (fx q) q.2)
    (hft_cont : ContinuousAt ft p) :
    HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ft p)).comp (ContinuousLinearMap.fst ℝ ℝ E) +
      (fx p).comp (ContinuousLinearMap.snd ℝ ℝ E)) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  -- Open neighborhood of p inside U
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨δt, hδt, hδt_ft⟩ := Metric.continuousAt_iff.mp hft_cont (ε / 2) hε2
  -- FDeriv in x at p gives δ2 > 0
  have hfx_ev := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hfx p hp)) hε2
  obtain ⟨δx, hδx, hδx_bd⟩ := Metric.eventually_nhds_iff.mp hfx_ev
  set δ := min (min r δt) δx
  have hδ_pos : 0 < δ := lt_min (lt_min hr hδt) hδx
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × E) hδ_pos] with h hh
  have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have h1_lt : |h.1| < δ := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le h) hh_lt
  have h2_lt : ‖h.2‖ < δ := lt_of_le_of_lt (norm_snd_le h) hh_lt
  have hr_bd : ‖h‖ < r := lt_of_lt_of_le hh_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hdt_bd : ‖h‖ < δt := lt_of_lt_of_le hh_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hdx_bd : ‖h.2‖ < δx := lt_of_lt_of_le h2_lt (min_le_right _ _)
  -- Step 1: MVT in t on segment from (p.1, p.2 + h.2) to (p.1 + h.1, p.2 + h.2)
  have hseg : ∀ s ∈ Icc (min p.1 (p.1 + h.1)) (max p.1 (p.1 + h.1)), (s, p.2 + h.2) ∈ U := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by simpa [dist_eq_norm] using lt_of_le_of_lt (norm_snd_le h) hr_bd⟩
    rw [Real.dist_eq]
    have h1' : |s - p.1| ≤ |h.1| := by
      rcases le_total 0 h.1 with hp' | hn'
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hs
        rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg hp']; linarith [hs.2]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hs
        rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos hn']; linarith [hs.1]
    exact lt_of_le_of_lt h1' (lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le h) hr_bd)
  have hseg_bd : ∀ s ∈ Icc (min p.1 (p.1 + h.1)) (max p.1 (p.1 + h.1)),
      ‖ft (s, p.2 + h.2) - ft p‖ ≤ ε / 2 := by
    intro s hs
    apply le_of_lt
    rw [← dist_eq_norm]
    apply hδt_ft
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by simpa [dist_eq_norm] using lt_of_le_of_lt (norm_snd_le h) hdt_bd⟩
    rw [Real.dist_eq]
    have h1' : |s - p.1| ≤ |h.1| := by
      rcases le_total 0 h.1 with hp' | hn'
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hs
        rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg hp']; linarith [hs.2]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hs
        rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos hn']; linarith [hs.1]
    exact lt_of_le_of_lt h1' (lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le h) hdt_bd)
  have hmvt := (convex_Icc (min p.1 (p.1 + h.1)) (max p.1 (p.1 + h.1))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => f (s, p.2 + h.2) - s • ft p)
    (f' := fun s => ft (s, p.2 + h.2) - ft p)
    (fun s hs => ((hft (s, p.2 + h.2) (hseg s hs)).sub (by simpa using (hasDerivAt_id s).smul_const (ft p))).hasDerivWithinAt)
    hseg_bd (⟨min_le_left _ _, le_max_left _ _⟩) (⟨min_le_right _ _, le_max_right _ _⟩)
  have hpart1 : ‖f (p.1 + h.1, p.2 + h.2) - f (p.1, p.2 + h.2) - h.1 • ft p‖ ≤ ε / 2 * |h.1| := by
    have heq : (f (p.1 + h.1, p.2 + h.2) - (p.1 + h.1) • ft p) - (f (p.1, p.2 + h.2) - p.1 • ft p) =
        f (p.1 + h.1, p.2 + h.2) - f (p.1, p.2 + h.2) - h.1 • ft p := by
      rw [add_smul]; abel
    rw [← heq]
    simpa [Real.norm_eq_abs] using hmvt
  -- Step 2: x-fderiv bound
  have hpart2 : ‖f (p.1, p.2 + h.2) - f p - fx p h.2‖ ≤ ε / 2 * ‖h.2‖ :=
    hδx_bd (by simpa [dist_zero_right] using hdx_bd)
  -- Combine
  have htot_eq : f (p + h) - f p - (h.1 • ft p + fx p h.2) =
      (f (p.1 + h.1, p.2 + h.2) - f (p.1, p.2 + h.2) - h.1 • ft p) +
      (f (p.1, p.2 + h.2) - f p - fx p h.2) := by
    change f (p.1 + h.1, p.2 + h.2) - f (p.1, p.2) - (h.1 • ft p + fx p h.2) = _
    abel
  change ‖f (p + h) - f p - (h.1 • ft p + fx p h.2)‖ ≤ ε * ‖h‖
  rw [htot_eq]
  calc ‖(f (p.1 + h.1, p.2 + h.2) - f (p.1, p.2 + h.2) - h.1 • ft p) +
          (f (p.1, p.2 + h.2) - f p - fx p h.2)‖
      ≤ ‖f (p.1 + h.1, p.2 + h.2) - f (p.1, p.2 + h.2) - h.1 • ft p‖ +
        ‖f (p.1, p.2 + h.2) - f p - fx p h.2‖ := norm_add_le _ _
    _ ≤ ε / 2 * |h.1| + ε / 2 * ‖h.2‖ := add_le_add hpart1 hpart2
    _ ≤ ε / 2 * ‖h‖ + ε / 2 * ‖h‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_fst_le h) (le_of_lt hε2))
                   (mul_le_mul_of_nonneg_left (norm_snd_le h) (le_of_lt hε2))
    _ = ε * ‖h‖ := by ring

/-- For a `C^∞` vector field `X : ℝ × (Fin d → ℝ) → (Fin d → ℝ)` compactly supported in BOTH `t`
and `x`, both `‖X‖` and `‖fderiv ℝ (X (t, ·)) x‖` are globally bounded, giving a global
Lipschitz constant in `x`. -/
private lemma exists_global_bound_compact {d : ℕ} {X : ℝ × (Fin d → ℝ) → (Fin d → ℝ)}
    (hX : ContDiff ℝ ∞ X)
    (hsuppT : ∃ T : ℝ, ∀ t x, T ≤ |t| → X (t, x) = 0)
    (hsuppX : ∃ S : ℝ, ∀ t x, S ≤ ‖x‖ → X (t, x) = 0) :
    ∃ M : ℝ, 0 < M ∧
      (∀ t x, ‖X (t, x)‖ ≤ M) ∧
      (∀ t x, ‖fderiv ℝ (fun y => X (t, y)) x‖ ≤ M) ∧
      (∀ t, LipschitzWith M.toNNReal (fun y => X (t, y))) := by
  obtain ⟨T, hT⟩ := hsuppT
  obtain ⟨S, hS⟩ := hsuppX
  set T' := max T 0 + 1
  set S' := max S 0 + 1
  let K : Set (ℝ × (Fin d → ℝ)) := Icc (-T') T' ×ˢ closedBall (0 : Fin d → ℝ) S'
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hX_cont : Continuous (fun p => ‖X p‖) := hX.continuous.norm
  let DX : ℝ × (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
    fun p => fderiv ℝ (fun y => X (p.1, y)) p.2
  have hDX_eq : ∀ p, DX p = (fderiv ℝ X p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) := fun p => by
    have hd := (hX.differentiable (by simp)).differentiableAt (x := p)
    have hc := hd.hasFDerivAt.comp (𝕜 := ℝ) p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
    simpa [DX, Function.comp_def, ContinuousLinearMap.inr] using hc.fderiv
  have hDX_cont : Continuous (fun p => ‖DX p‖) := by
    have hf : Continuous (fderiv ℝ X) := hX.continuous_fderiv (by simp)
    have hc : Continuous (fun L : ℝ × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) =>
        L.comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) :=
      ((ContinuousLinearMap.compL ℝ (Fin d → ℝ) (ℝ × (Fin d → ℝ)) (Fin d → ℝ)).flip
        (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))).continuous
    exact ((hc.comp hf).congr (fun p => (hDX_eq p).symm)).norm
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hX_cont.continuousOn
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hDX_cont.continuousOn
  set M := max (max M1 M2) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hX_bd : ∀ t x, ‖X (t, x)‖ ≤ M := by
    intro t x
    by_cases hm : (t, x) ∈ K
    · have h := hM1 (t, x) hm
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h
      exact le_trans h (le_trans (le_max_left _ _) (le_max_left _ _))
    · have h0 : X (t, x) = 0 := by
        by_cases ht : T' ≤ |t|
        · exact hT t x (by linarith [le_max_left T 0])
        · push Not at ht
          have hx : S' ≤ ‖x‖ := by
            by_contra hlt; push Not at hlt
            exact hm ⟨abs_le.mp (le_of_lt ht), mem_closedBall_zero_iff.mpr (le_of_lt hlt)⟩
          exact hS t x (by linarith [le_max_left S 0])
      rw [h0, norm_zero]; exact le_of_lt hM_pos
  have hDX_bd : ∀ t x, ‖fderiv ℝ (fun y => X (t, y)) x‖ ≤ M := by
    intro t x
    by_cases hm : (t, x) ∈ K
    · have h := hM2 (t, x) hm
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h
      exact le_trans h (le_trans (le_max_right _ _) (le_max_left _ _))
    · have h0 : fderiv ℝ (fun y => X (t, y)) x = 0 := by
        by_cases ht : T' ≤ |t|
        · have heq : (fun y => X (t, y)) = 0 := funext fun y => hT t y (by linarith [le_max_left T 0])
          rw [heq]; simp
        · push Not at ht
          have hx : S < ‖x‖ := by
            by_contra hle; push Not at hle
            exact hm ⟨abs_le.mp (le_of_lt ht), mem_closedBall_zero_iff.mpr (by linarith [le_max_left S 0])⟩
          have hev : (fun y => X (t, y)) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
            exact hS t y (le_of_lt hy)
          rw [hev.fderiv_eq]; simp
      rw [h0, norm_zero]; exact le_of_lt hM_pos
  have hlip : ∀ t, LipschitzWith M.toNNReal (fun y => X (t, y)) := by
    intro t
    have hdiff : Differentiable ℝ (fun y => X (t, y)) :=
      (hX.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    exact lipschitzWith_of_nnnorm_fderiv_le hdiff fun y => by
      change (‖fderiv ℝ (fun z => X (t, z)) y‖₊ : ℝ) ≤ (M.toNNReal : ℝ)
      simpa [Real.coe_toNNReal _ (le_of_lt hM_pos)] using hDX_bd t y
  exact ⟨M, hM_pos, hX_bd, hDX_bd, hlip⟩

/-- Linear equivalence packing `(Fin d → ℝ) × ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))` into `Fin (d + d * d) → ℝ`. -/
noncomputable def packCLE (d : ℕ) :
    ((Fin d → ℝ) × ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) ≃L[ℝ] (Fin (d + d * d) → ℝ) :=
  let eMat : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) ≃ₗ[ℝ] (Fin d × Fin d → ℝ) :=
    { toFun := fun L p => L (Pi.single p.2 1) p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        { toLinearMap :=
            { toFun := fun x i => ∑ j : Fin d, f (i, j) * x j
              map_add' := fun x y => by ext i; simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun c x => by
                ext i; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by simp only [RingHom.id_apply]; ring }
          cont := continuous_pi fun i => continuous_finsetSum _ fun j _ =>
            continuous_const.mul (continuous_apply j) }
      left_inv := fun L => by
        ext x i
        have hx : x = ∑ j : Fin d, x j • (Pi.single j 1 : Fin d → ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        change ∑ j : Fin d, L (Pi.single j 1) i * x j = L x i
        conv_rhs => rw [hx]
        simp [map_sum, map_smul, Finset.sum_apply, mul_comm]
      right_inv := fun f => by
        ext ⟨i, j⟩
        simp [Pi.single_apply] }
  let eIdx : Fin d ⊕ (Fin d × Fin d) ≃ Fin (d + d * d) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  let eSum : ((Fin d → ℝ) × (Fin d × Fin d → ℝ)) ≃ₗ[ℝ] (Fin d ⊕ (Fin d × Fin d) → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin d × Fin d) ℝ ℝ).symm
  let eTot := ((LinearEquiv.refl ℝ (Fin d → ℝ)).prodCongr eMat).trans
    (eSum.trans (LinearEquiv.funCongrLeft ℝ ℝ eIdx.symm))
  eTot.toContinuousLinearEquiv

/-- Global `C^n` smoothness of the flow of ANY `C^∞` compactly-supported-in-space vector field
on `Fin d → ℝ` (uniform `d`-quantified induction on `n : ℕ`)! -/
theorem contDiff_flow_compact_pi (n : ℕ) :
    ∀ (d : ℕ) (t₀ : ℝ) (X : ℝ × (Fin d → ℝ) → (Fin d → ℝ))
      (φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)),
      ContDiff ℝ ∞ X →
      (∃ S : ℝ, ∀ t x, S ≤ ‖x‖ → X (t, x) = 0) →
      (∀ x, φ t₀ x = x) →
      (∀ x t, HasDerivAt (fun s => φ s x) (X (t, φ t x)) t) →
      ContDiff ℝ n (fun p : ℝ × (Fin d → ℝ) => φ p.1 p.2) := by
  induction n with
  | zero =>
    intro d t₀ X φ hX ⟨S, hS⟩ hφ0 hφd
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero, continuous_iff_continuousAt]
    intro ⟨t₁, x₁⟩
    set T := |t₁ - t₀| + 1
    let XT : ℝ × (Fin d → ℝ) → (Fin d → ℝ) := fun p => bump1D T (p.1 - t₀) • X p
    have hXT : ContDiff ℝ ∞ XT :=
      ((bump1D_contDiff T).comp (contDiff_fst.sub contDiff_const)).smul hX
    have hsuppT : ∃ T0 : ℝ, ∀ t x, T0 ≤ |t| → XT (t, x) = 0 :=
      ⟨|t₀| + T + 1, fun t x ht => by
        have h1 : T + 1 ≤ |t - t₀| := by linarith [abs_sub_abs_le_abs_sub t t₀]
        simp [XT, bump1D_eq_zero h1]⟩
    have hsuppX : ∃ S0 : ℝ, ∀ t x, S0 ≤ ‖x‖ → XT (t, x) = 0 :=
      ⟨S, fun t x hx => by simp [XT, hS t x hx]⟩
    obtain ⟨M, hM_pos, hXT_bd, _, hXT_lip⟩ := exists_global_bound_compact hXT hsuppT hsuppX
    have hXT_eq : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ∀ x, XT (t, x) = X (t, x) := fun t ht x => by
      have habs : |t - t₀| ≤ T := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [XT, bump1D_eq_one habs]
    have hφ_lip : ∀ (x y : Fin d → ℝ) (t : ℝ), t ∈ Icc (t₀ - T) (t₀ + T) →
        ‖φ t x - φ t y‖ ≤ ‖x - y‖ * Real.exp (M * T) := by
      intro x y t ht
      have hg := dist_le_of_approx_Icc (v := fun s z => XT (s, z)) (s := univ) (K := M.toNNReal)
        (εf := 0) (εg := 0) (δ := ‖x - y‖) (a := t₀ - T) (b := t₀ + T) (t₀ := t₀)
        (f := fun s => φ s x) (f' := fun s => X (s, φ s x))
        (g := fun s => φ s y) (g' := fun s => X (s, φ s y))
        ⟨by linarith [show 0 < T by positivity], by linarith [show 0 < T by positivity]⟩
        (fun s _ => (hXT_lip s).lipschitzOnWith)
        (continuous_iff_continuousAt.mpr fun s => (hφd x s).continuousAt).continuousOn
        (fun s _ => (hφd x s).hasDerivWithinAt)
        (fun s hs => by simp [hXT_eq s hs]) (fun _ _ => trivial)
        (continuous_iff_continuousAt.mpr fun s => (hφd y s).continuousAt).continuousOn
        (fun s _ => (hφd y s).hasDerivWithinAt)
        (fun s hs => by simp [hXT_eq s hs]) (fun _ _ => trivial)
        (by simp [hφ0, dist_eq_norm]) t ht
      rw [dist_eq_norm, add_zero, gronwallBound_ε0, Real.coe_toNNReal _ (le_of_lt hM_pos)] at hg
      have htabs : |t - t₀| ≤ T := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact le_trans hg (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htabs (le_of_lt hM_pos))) (norm_nonneg _))
    rw [Metric.continuousAt_iff]
    intro ε hε
    set E := Real.exp (M * T)
    have hE_pos : 0 < E := Real.exp_pos _
    refine ⟨min (1 / 2) (min (ε / (2 * M)) (ε / (2 * E))),
      lt_min (by norm_num) (lt_min (by positivity) (by positivity)), fun ⟨t, x⟩ hd => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have ht_lt : |t - t₁| < min (1 / 2) (min (ε / (2 * M)) (ε / (2 * E))) := by
      simpa [Real.dist_eq] using hd.1
    have hx_lt : ‖x - x₁‖ < min (1 / 2) (min (ε / (2 * M)) (ε / (2 * E))) := by
      simpa [dist_eq_norm] using hd.2
    have ht_in : t ∈ Icc (t₀ - T) (t₀ + T) := by
      have h1 : |t - t₁| < 1 / 2 := lt_of_lt_of_le ht_lt (min_le_left _ _)
      have h2 := abs_le.mp (show |t - t₀| ≤ |t - t₁| + |t₁ - t₀| by
        simpa [sub_add_sub_cancel] using abs_add_le (t - t₁) (t₁ - t₀))
      exact ⟨by linarith, by linarith⟩
    have ht1_in : t₁ ∈ Icc (t₀ - T) (t₀ + T) := by
      have := abs_le.mp (le_refl |t₁ - t₀|)
      exact ⟨by linarith, by linarith⟩
    have hpart1 : ‖φ t x - φ t₁ x‖ ≤ M * |t - t₁| := by
      have hmvt := (convex_Icc (min t t₁) (max t t₁)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => φ s x) (f' := fun s => X (s, φ s x))
        (fun s _ => (hφd x s).hasDerivWithinAt)
        (fun s hs => by
          have hs_in : s ∈ Icc (t₀ - T) (t₀ + T) :=
            ⟨le_trans (le_min ht_in.1 ht1_in.1) hs.1, le_trans hs.2 (max_le ht_in.2 ht1_in.2)⟩
          rw [← hXT_eq s hs_in]; exact hXT_bd s (φ s x))
        ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      simpa [Real.norm_eq_abs] using hmvt
    have hpart2 : ‖φ t₁ x - φ t₁ x₁‖ ≤ ‖x - x₁‖ * E := hφ_lip x x₁ t₁ ht1_in
    rw [dist_eq_norm]
    calc ‖φ t x - φ t₁ x₁‖
        ≤ ‖φ t x - φ t₁ x‖ + ‖φ t₁ x - φ t₁ x₁‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ M * |t - t₁| + ‖x - x₁‖ * E := add_le_add hpart1 hpart2
      _ < M * (ε / (2 * M)) + (ε / (2 * E)) * E := by
          have h1 : |t - t₁| < ε / (2 * M) := lt_of_lt_of_le ht_lt (le_trans (min_le_right _ _) (min_le_left _ _))
          have h2 : ‖x - x₁‖ < ε / (2 * E) := lt_of_lt_of_le hx_lt (le_trans (min_le_right _ _) (min_le_right _ _))
          exact add_lt_add (mul_lt_mul_of_pos_left h1 hM_pos) (mul_lt_mul_of_pos_right h2 hE_pos)
      _ = ε := by field_simp; ring
  | succ n ih =>
    intro d t₀ X φ hX ⟨S, hS⟩ hφ0 hφd
    rw [contDiff_iff_contDiffAt]
    intro ⟨t₁, x₁⟩
    set T := |t₁ - t₀| + 1
    have hT_pos : 0 < T := by positivity
    let XT : ℝ × (Fin d → ℝ) → (Fin d → ℝ) := fun p => bump1D T (p.1 - t₀) • X p
    have hXT : ContDiff ℝ ∞ XT :=
      ((bump1D_contDiff T).comp (contDiff_fst.sub contDiff_const)).smul hX
    have hsuppT : ∃ T0 : ℝ, ∀ t x, T0 ≤ |t| → XT (t, x) = 0 :=
      ⟨|t₀| + T + 1, fun t x ht => by
        have h1 : T + 1 ≤ |t - t₀| := by linarith [abs_sub_abs_le_abs_sub t t₀]
        simp [XT, bump1D_eq_zero h1]⟩
    have hsuppX : ∃ S0 : ℝ, ∀ t x, S0 ≤ ‖x‖ → XT (t, x) = 0 :=
      ⟨S, fun t x hx => by simp [XT, hS t x hx]⟩
    obtain ⟨M, hM_pos, hXT_bd, hDXT_bd, hXT_lip⟩ := exists_global_bound_compact hXT hsuppT hsuppX
    have hXT_eq : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ∀ x, XT (t, x) = X (t, x) := fun t ht x => by
      have habs : |t - t₀| ≤ T := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [XT, bump1D_eq_one habs]
    -- Global flow φT of XT
    have hφT_ex : ∀ x, ∃ α : ℝ → (Fin d → ℝ), α t₀ = x ∧
        ∀ t, HasDerivAt α (XT (t, α t)) t := fun x =>
      exists_global_ode_linear_growth (v := fun s z => XT (s, z)) (K := M.toNNReal) (M := M) hM_pos
        hXT.continuous hXT_lip (fun s z => le_trans (hXT_bd s z) (by nlinarith [norm_nonneg z])) t₀ x
    let φT : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun t x => (hφT_ex x).choose t
    have hφT0 : ∀ x, φT t₀ x = x := fun x => (hφT_ex x).choose_spec.1
    have hφTd : ∀ x t, HasDerivAt (fun s => φT s x) (XT (t, φT t x)) t := fun x t => (hφT_ex x).choose_spec.2 t
    -- Uniqueness: φ = φT on Icc (t₀ - T) (t₀ + T)
    have hφ_eq_φT : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ∀ x, φ t x = φT t x := by
      intro t ht x
      have hg := dist_le_of_approx_Icc (v := fun s z => XT (s, z)) (s := univ) (K := M.toNNReal)
        (εf := 0) (εg := 0) (δ := 0) (a := t₀ - T) (b := t₀ + T) (t₀ := t₀)
        (f := fun s => φ s x) (f' := fun s => X (s, φ s x))
        (g := fun s => φT s x) (g' := fun s => XT (s, φT s x))
        ⟨by linarith, by linarith⟩
        (fun s _ => (hXT_lip s).lipschitzOnWith)
        (continuous_iff_continuousAt.mpr fun s => (hφd x s).continuousAt).continuousOn
        (fun s _ => (hφd x s).hasDerivWithinAt)
        (fun s hs => by simp [hXT_eq s hs]) (fun _ _ => trivial)
        (continuous_iff_continuousAt.mpr fun s => (hφTd x s).continuousAt).continuousOn
        (fun s _ => (hφTd x s).hasDerivWithinAt)
        (fun _ _ => by simp) (fun _ _ => trivial)
        (by simp [hφ0, hφT0]) t ht
      rw [add_zero, gronwallBound_ε0_δ0] at hg
      exact dist_le_zero.mp hg
    -- Variational cutoff vector field Y on E × (E →L[ℝ] E)
    set B := Real.exp (M * T) + 2
    have hB_nn : 0 ≤ B := by positivity
    let DXT : ℝ × (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
      fun p => (fderiv ℝ XT p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))
    have hDXT_eq : ∀ s z, DXT (s, z) = fderiv ℝ (fun y => XT (s, y)) z := fun s z => by
      have hd := (hXT.differentiable (by simp)).differentiableAt (x := (s, z))
      have hc := hd.hasFDerivAt.comp (𝕜 := ℝ) z
        ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
      simpa [DXT, Function.comp_def, ContinuousLinearMap.inr] using hc.fderiv.symm
    have hDXT_smooth : ContDiff ℝ ∞ DXT := by
      have hf : ContDiff ℝ ∞ (fderiv ℝ XT) := hXT.fderiv_right (by simp)
      have hc : ContDiff ℝ ∞ (fun L : ℝ × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) =>
          L.comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) :=
        ((ContinuousLinearMap.compL ℝ (Fin d → ℝ) (ℝ × (Fin d → ℝ)) (Fin d → ℝ)).flip
          (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))).contDiff
      exact hc.comp hf
    let Y : ℝ × ((Fin d → ℝ) × ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) →
        ((Fin d → ℝ) × ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :=
      fun q => (bumpMat d B q.2.2 • XT (q.1, q.2.1),
                bumpMat d B q.2.2 • ((DXT (q.1, q.2.1)).comp q.2.2))
    have hY_smooth : ContDiff ℝ ∞ Y := by
      have hb : ContDiff ℝ ∞ (fun q : ℝ × ((Fin d → ℝ) × ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) =>
          bumpMat d B q.2.2) := (bumpMat_contDiff d B).comp (contDiff_snd.comp contDiff_snd)
      have hxt : ContDiff ℝ ∞ (fun q : ℝ × ((Fin d → ℝ) × ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) =>
          XT (q.1, q.2.1)) := hXT.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
      have hdx : ContDiff ℝ ∞ (fun q : ℝ × ((Fin d → ℝ) × ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) =>
          DXT (q.1, q.2.1)) := hDXT_smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
      have hcomp : ContDiff ℝ ∞ (fun q : ℝ × ((Fin d → ℝ) × ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) =>
          (DXT (q.1, q.2.1)).comp q.2.2) :=
        hdx.clm_comp (contDiff_snd.comp contDiff_snd)
      exact (hb.smul hxt).prodMk (hb.smul hcomp)
    -- Pack Y into Fin (d + d * d) → ℝ
    let e := packCLE d
    let Ypi : ℝ × (Fin (d + d * d) → ℝ) → (Fin (d + d * d) → ℝ) :=
      fun q => e (Y (q.1, e.symm q.2))
    have hYpi_smooth : ContDiff ℝ ∞ Ypi :=
      e.contDiff.comp (hY_smooth.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)))
    have hYpi_suppT : ∃ T0 : ℝ, ∀ t z, T0 ≤ |t| → Ypi (t, z) = 0 := by
      refine ⟨|t₀| + T + 1, fun t z ht => ?_⟩
      have h1 : T + 1 ≤ |t - t₀| := by linarith [abs_sub_abs_le_abs_sub t t₀]
      have h0 : ∀ y, XT (t, y) = 0 := fun y => by simp [XT, bump1D_eq_zero h1]
      have hd0 : ∀ y, DXT (t, y) = 0 := fun y => by
        rw [hDXT_eq, show (fun w => XT (t, w)) = 0 from funext h0]; simp
      simp [Ypi, Y, h0, hd0]
    have hYpi_suppX : ∃ S0 : ℝ, ∀ t z, S0 ≤ ‖z‖ → Ypi (t, z) = 0 := by
      set S1 := max (max S 0 + 1) ((d : ℝ) * (B + 1) + 1)
      refine ⟨‖e.toContinuousLinearMap‖ * S1 + 1, fun t z hz => ?_⟩
      have hge : S1 < ‖e.symm z‖ := by
        by_contra hle; push Not at hle
        have h1 : ‖z‖ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm z‖ := by
          simpa using e.toContinuousLinearMap.le_opNorm (e.symm z)
        have h2 : ‖e.toContinuousLinearMap‖ * ‖e.symm z‖ ≤ ‖e.toContinuousLinearMap‖ * S1 :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg e.toContinuousLinearMap)
        linarith
      rw [Prod.norm_def] at hge
      rcases lt_max_iff.mp hge with hx | hL
      · have hxS : S < ‖(e.symm z).1‖ := by linarith [le_max_left (max S 0 + 1) ((d : ℝ) * (B + 1) + 1), le_max_left S 0]
        have hx0 : XT (t, (e.symm z).1) = 0 := by simp [XT, hS t _ (le_of_lt hxS)]
        have hdx0 : DXT (t, (e.symm z).1) = 0 := by
          rw [hDXT_eq]
          have hev : (fun y => XT (t, y)) =ᶠ[𝓝 (e.symm z).1] 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxS] with y hy
            simp [XT, hS t y (le_of_lt hy)]
          rw [hev.fderiv_eq]; simp
        simp [Ypi, Y, hx0, hdx0]
      · have hLB : (d : ℝ) * (B + 1) < ‖(e.symm z).2‖ := by
          linarith [le_max_right (max S 0 + 1) ((d : ℝ) * (B + 1) + 1)]
        have hb0 : bumpMat d B (e.symm z).2 = 0 := bumpMat_eq_zero hB_nn hLB
        simp [Ypi, Y, hb0]
    -- Global flow Ψ of Ypi
    obtain ⟨MY, hMY_pos, hYpi_bd, _, hYpi_lip⟩ := exists_global_bound_compact hYpi_smooth hYpi_suppT hYpi_suppX
    have hΨ_ex : ∀ z, ∃ α : ℝ → (Fin (d + d * d) → ℝ), α t₀ = z ∧
        ∀ t, HasDerivAt α (Ypi (t, α t)) t := fun z =>
      exists_global_ode_linear_growth (v := fun s w => Ypi (s, w)) (K := MY.toNNReal) (M := MY) hMY_pos
        hYpi_smooth.continuous hYpi_lip (fun s w => le_trans (hYpi_bd s w) (by nlinarith [norm_nonneg w])) t₀ z
    let Ψ : ℝ → (Fin (d + d * d) → ℝ) → (Fin (d + d * d) → ℝ) := fun t z => (hΨ_ex z).choose t
    have hΨ0 : ∀ z, Ψ t₀ z = z := fun z => (hΨ_ex z).choose_spec.1
    have hΨd : ∀ z t, HasDerivAt (fun s => Ψ s z) (Ypi (t, Ψ t z)) t := fun z t => (hΨ_ex z).choose_spec.2 t
    -- Apply IH to Ψ!
    have hΨ_smooth : ContDiff ℝ n (fun p : ℝ × (Fin (d + d * d) → ℝ) => Ψ p.1 p.2) :=
      ih (d + d * d) t₀ Ypi Ψ hYpi_smooth hYpi_suppX hΨ0 hΨd
    -- Define L(t, x) := (e.symm (Ψ t (e (x, id)))).2 and check it equals the true variational ODE on [t₀-T, t₀+T]
    let Lmap : ℝ × (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
      fun p => (e.symm (Ψ p.1 (e (p.2, ContinuousLinearMap.id ℝ (Fin d → ℝ))))).2
    have hLmap_smooth : ContDiff ℝ n Lmap := by
      have harg : ContDiff ℝ n (fun p : ℝ × (Fin d → ℝ) =>
          (p.1, e (p.2, ContinuousLinearMap.id ℝ (Fin d → ℝ)))) :=
        (contDiff_fst.prodMk (e.contDiff.comp (contDiff_snd.prodMk contDiff_const))).of_le le_top
      exact contDiff_snd.comp (e.symm.contDiff.comp (hΨ_smooth.comp harg))
    have hL_eq : ∀ x, ∀ t ∈ Icc (t₀ - T) (t₀ + T),
        Lmap (t, x) = Lmap (t, x) ∧
        (t ∈ Ioo (t₀ - T) (t₀ + T) →
          HasFDerivAt (fun y => φT t y) (Lmap (t, x)) x) := by
      intro x
      -- Solve true linear ODE L_x' = DXT(s, φT s x) ∘ L_x, L_x t₀ = id
      have hlin_lip : ∀ s : ℝ, LipschitzWith M.toNNReal
          (fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) => (DXT (s, φT s x)).comp L) := fun s =>
        LipschitzWith.of_dist_le_mul fun L1 L2 => by
          rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub, Real.coe_toNNReal _ (le_of_lt hM_pos)]
          exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
            (mul_le_mul_of_nonneg_right (by rw [hDXT_eq]; exact hDXT_bd s (φT s x)) (norm_nonneg _))
      have hlin_gr : ∀ s (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)),
          ‖(DXT (s, φT s x)).comp L‖ ≤ M * (1 + ‖L‖) := fun s L => by
        calc ‖(DXT (s, φT s x)).comp L‖
            ≤ ‖DXT (s, φT s x)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ M * ‖L‖ := mul_le_mul_of_nonneg_right (by rw [hDXT_eq]; exact hDXT_bd s (φT s x)) (norm_nonneg L)
          _ ≤ M * (1 + ‖L‖) := by linarith
      have hlin_cont : Continuous (fun q : ℝ × ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) =>
          (DXT (q.1, φT q.1 x)).comp q.2) :=
        (hDXT_smooth.continuous.comp (continuous_fst.prodMk
          ((continuous_iff_continuousAt.mpr fun s => (hφTd x s).continuousAt).comp continuous_fst))).clm_comp continuous_snd
      obtain ⟨Lx, hLx0, hLxd⟩ := exists_global_ode_linear_growth hM_pos hlin_cont hlin_lip hlin_gr t₀
        (ContinuousLinearMap.id ℝ (Fin d → ℝ))
      -- Bound ‖Lx s‖ ≤ exp (M * T) < B on [t₀ - T, t₀ + T]
      have hLx_bd : ∀ s ∈ Icc (t₀ - T) (t₀ + T), ‖Lx s‖ ≤ B := by
        intro s hs
        have hg := dist_le_of_approx_Icc (v := fun u L => (DXT (u, φT u x)).comp L) (s := univ) (K := M.toNNReal)
          (εf := 0) (εg := 0) (δ := ‖ContinuousLinearMap.id ℝ (Fin d → ℝ)‖)
          (a := t₀ - T) (b := t₀ + T) (t₀ := t₀)
          (f := Lx) (f' := fun u => (DXT (u, φT u x)).comp (Lx u))
          (g := fun _ => 0) (g' := fun _ => 0)
          ⟨by linarith, by linarith⟩
          (fun u _ => (hlin_lip u).lipschitzOnWith)
          (continuous_iff_continuousAt.mpr fun u => (hLxd u).continuousAt).continuousOn
          (fun u _ => (hLxd u).hasDerivWithinAt)
          (fun _ _ => by simp) (fun _ _ => trivial)
          continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
          (fun _ _ => by simp) (fun _ _ => trivial)
          (by simp [hLx0]) s hs
        rw [dist_zero_right, add_zero, gronwallBound_ε0, Real.coe_toNNReal _ (le_of_lt hM_pos)] at hg
        have hid : ‖ContinuousLinearMap.id ℝ (Fin d → ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        have htabs : |s - t₀| ≤ T := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        calc ‖Lx s‖ ≤ ‖ContinuousLinearMap.id ℝ (Fin d → ℝ)‖ * Real.exp (M * |s - t₀|) := hg
          _ ≤ 1 * Real.exp (M * T) := mul_le_mul hid
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htabs (le_of_lt hM_pos)))
              (le_of_lt (Real.exp_pos _)) zero_le_one
          _ ≤ B := by dsimp [B]; linarith
      -- So s ↦ e (φT s x, Lx s) solves Ypi on [t₀ - T, t₀ + T], hence equals Ψ s (e (x, id))!
      have heq_Ψ : ∀ s ∈ Icc (t₀ - T) (t₀ + T),
          Ψ s (e (x, ContinuousLinearMap.id ℝ (Fin d → ℝ))) = e (φT s x, Lx s) := by
        intro s hs
        let γ : ℝ → (Fin (d + d * d) → ℝ) := fun u => e (φT u x, Lx u)
        have hγd : ∀ u ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt γ (Ypi (u, γ u)) (Icc (t₀ - T) (t₀ + T)) u := by
          intro u hu
          have hb1 : bumpMat d B (Lx u) = 1 := bumpMat_eq_one (hLx_bd u hu)
          have hpair : HasDerivAt (fun w => (φT w x, Lx w))
              (XT (u, φT u x), (DXT (u, φT u x)).comp (Lx u)) u :=
            (hφTd x u).prodMk (hLxd u)
          have hcomp := (e.hasFDerivAt.comp_hasDerivAt u hpair).hasDerivWithinAt (s := Icc (t₀ - T) (t₀ + T))
          have hYeq : e.toContinuousLinearMap (XT (u, φT u x), (DXT (u, φT u x)).comp (Lx u)) = Ypi (u, γ u) := by
            simp [γ, Ypi, Y, hb1]
          rw [hYeq] at hcomp
          exact hcomp
        have hg := dist_le_of_approx_Icc (v := fun u w => Ypi (u, w)) (s := univ) (K := MY.toNNReal)
          (εf := 0) (εg := 0) (δ := 0) (a := t₀ - T) (b := t₀ + T) (t₀ := t₀)
          (f := fun u => Ψ u (e (x, ContinuousLinearMap.id ℝ (Fin d → ℝ))))
          (f' := fun u => Ypi (u, Ψ u (e (x, ContinuousLinearMap.id ℝ (Fin d → ℝ)))))
          (g := γ) (g' := fun u => Ypi (u, γ u))
          ⟨by linarith, by linarith⟩
          (fun u _ => (hYpi_lip u).lipschitzOnWith)
          (continuous_iff_continuousAt.mpr fun u => (hΨd _ u).continuousAt).continuousOn
          (fun u _ => (hΨd _ u).hasDerivWithinAt)
          (fun _ _ => by simp) (fun _ _ => trivial)
          (e.continuous.comp ((continuous_iff_continuousAt.mpr fun u => (hφTd x u).continuousAt).prodMk
            (continuous_iff_continuousAt.mpr fun u => (hLxd u).continuousAt))).continuousOn
          hγd (fun _ _ => by simp) (fun _ _ => trivial)
          (by simp [hΨ0, γ, hφT0, hLx0]) s hs
        rw [add_zero, gronwallBound_ε0_δ0] at hg
        exact dist_le_zero.mp hg
      intro t ht
      refine ⟨rfl, fun _ => ?_⟩
      have heq_t : Lmap (t, x) = Lx t := by simp [Lmap, heq_Ψ t ht]
      rw [heq_t]
      exact hasFDerivAt_flow_from_linear_ode (X := fun s y => XT (s, y)) (K := M.toNNReal)
        hXT hXT_lip hφT0 hφTd hLx0 (fun s => by simpa [hDXT_eq] using hLxd s)
    -- Joint HasFDerivAt on U = Ioo (t₀ - T) (t₀ + T) × univ, hence ContDiffAt (n + 1) at (t₁, x₁)!
    let U : Set (ℝ × (Fin d → ℝ)) := Ioo (t₀ - T) (t₀ + T) ×ˢ univ
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
    have hp1_in : (t₁, x₁) ∈ U := ⟨by
      have := abs_le.mp (le_refl |t₁ - t₀|)
      exact ⟨by linarith, by linarith⟩, trivial⟩
    let DφT : ℝ × (Fin d → ℝ) → (ℝ × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := fun q =>
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (XT (q.1, φT q.1 q.2))).comp
        (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)) +
      (Lmap q).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))
    have hφT_smooth : ContDiff ℝ n (fun q : ℝ × (Fin d → ℝ) => φT q.1 q.2) :=
      ih d t₀ XT φT hXT hsuppX hφT0 hφTd
    have hft_cont : Continuous (fun q : ℝ × (Fin d → ℝ) => XT (q.1, φT q.1 q.2)) :=
      hXT.continuous.comp (continuous_fst.prodMk hφT_smooth.continuous)
    have hDφT_ev : ∀ᶠ q in 𝓝 (t₁, x₁), HasFDerivAt (fun p : ℝ × (Fin d → ℝ) => φT p.1 p.2) (DφT q) q := by
      filter_upwards [hU.mem_nhds hp1_in] with q hq
      exact hasFDerivAt_joint_of_partial (f := fun p : ℝ × (Fin d → ℝ) => φT p.1 p.2)
        (ft := fun r => XT (r.1, φT r.1 r.2)) (fx := Lmap) hU hq
        (fun r _ => hφTd r.2 r.1)
        (fun r hr => (hL_eq r.2 r.1 (Ioo_subset_Icc_self hr.1)).2 hr.1)
        hft_cont.continuousAt
    have hDφT_smooth : ContDiff ℝ n DφT := by
      have hxt_s : ContDiff ℝ n (fun q : ℝ × (Fin d → ℝ) => XT (q.1, φT q.1 q.2)) :=
        (hXT.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_fst.prodMk hφT_smooth)
      let mk1 : (Fin d → ℝ) →L[ℝ] (ℝ × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
        ((ContinuousLinearMap.compL ℝ (ℝ × (Fin d → ℝ)) ℝ (Fin d → ℝ)).flip
          (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ))).comp
          (ContinuousLinearMap.smulRightL ℝ ℝ (Fin d → ℝ) (1 : ℝ →L[ℝ] ℝ))
      let mk2 : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) →L[ℝ] (ℝ × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
        (ContinuousLinearMap.compL ℝ (ℝ × (Fin d → ℝ)) (Fin d → ℝ) (Fin d → ℝ)).flip
          (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))
      have h1 : ContDiff ℝ n (fun q : ℝ × (Fin d → ℝ) => mk1 (XT (q.1, φT q.1 q.2))) := mk1.contDiff.comp hxt_s
      have h2 : ContDiff ℝ n (fun q : ℝ × (Fin d → ℝ) => mk2 (Lmap q)) := mk2.contDiff.comp hLmap_smooth
      exact h1.add h2
    have hφT_at : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞) (fun p : ℝ × (Fin d → ℝ) => φT p.1 p.2) (t₁, x₁) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨DφT, ⟨U, hU.mem_nhds hp1_in, fun q hq =>
        hasFDerivAt_joint_of_partial (f := fun p : ℝ × (Fin d → ℝ) => φT p.1 p.2)
          (ft := fun r => XT (r.1, φT r.1 r.2)) (fx := Lmap) hU hq
          (fun r _ => hφTd r.2 r.1)
          (fun r hr => (hL_eq r.2 r.1 (Ioo_subset_Icc_self hr.1)).2 hr.1)
          hft_cont.continuousAt⟩, hDφT_smooth.contDiffAt⟩
    have hev_φ : (fun p : ℝ × (Fin d → ℝ) => φ p.1 p.2) =ᶠ[𝓝 (t₁, x₁)] (fun p => φT p.1 p.2) := by
      filter_upwards [hU.mem_nhds hp1_in] with q hq
      exact hφ_eq_φT q.1 (Ioo_subset_Icc_self hq.1) q.2
    exact hφT_at.congr_of_eventuallyEq hev_φ

/-- **Existence & Smoothness of Global Flow for `1`-periodic Compactly Supported `X` on `ℝ × ℝ`**. -/
lemma global_flow_periodic_compact_aux {X : ℝ × (ℝ × ℝ) → ℝ × ℝ} {R : ℝ}
    (hX : ContDiff ℝ ∞ X)
    (hper : ∀ t q p, X (t, (q + 1, p)) = X (t, (q, p)))
    (hsupp : ∀ t q p, R ≤ |p| → X (t, (q, p)) = 0) :
    ∃ φ : ℝ × (ℝ × ℝ) → ℝ × ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ x, φ (0, x) = x) ∧
      (∀ t x, HasDerivAt (fun s => φ (s, x)) (X (t, φ (t, x))) t) ∧
      (∀ t q p, φ (t, (q + 1, p)) = φ (t, (q, p)) + (1, 0)) ∧
      (∀ t q p, R ≤ |p| → φ (t, (q, p)) = (q, p)) ∧
      (∀ (T : ℝ) (α : ℝ → ℝ × ℝ) (x : ℝ × ℝ), 0 < T →
        α 0 = x → (∀ t ∈ Icc (-T) T, HasDerivAt α (X (t, α t)) t) →
        ∀ t ∈ Icc (-T) T, φ (t, x) = α t) := by
  -- 1. Global bounds on [-T, T] × ℝ × ℝ via 1-periodicity + compact support in p!
  have hbound_T : ∀ T : ℝ, 0 < T →
      ∃ M : ℝ, 0 < M ∧
        (∀ t ∈ Icc (-T) T, ∀ x : ℝ × ℝ, ‖X (t, x)‖ ≤ M) ∧
        (∀ t ∈ Icc (-T) T, LipschitzWith M.toNNReal (fun x => X (t, x))) := by
    intro T hT
    set R' := max R 0 + 1
    let K : Set (ℝ × (ℝ × ℝ)) := Icc (-T) T ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-R') R')
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    let DX : ℝ × (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
      fun p => (fderiv ℝ X p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
    have hDX_eq : ∀ p, DX p = fderiv ℝ (fun y => X (p.1, y)) p.2 := fun p => by
      have hd := (hX.differentiable (by simp)).differentiableAt (x := p)
      have hc := hd.hasFDerivAt.comp (𝕜 := ℝ) p.2
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
      simpa [DX, Function.comp_def, ContinuousLinearMap.inr] using hc.fderiv.symm
    have hDX_cont : Continuous (fun p => ‖DX p‖) :=
      (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).continuous.comp (hX.continuous_fderiv (by simp))).norm
    obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hX.continuous.norm.continuousOn
    obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hDX_cont.continuousOn
    set M := max (max M1 M2) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hper_int : ∀ t q p (k : ℤ), X (t, (q + k, p)) = X (t, (q, p)) := fun t q p k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show q + ↑(m + 1 : ℤ) = (q + ↑(m : ℤ)) + 1 by push_cast; ring, hper, ih]
      | pred m ih =>
        have hp := hper t (q + ↑(-(m : ℤ) - 1)) p
        rw [show q + ↑(-(m : ℤ) - 1) + 1 = q + ↑(-(m : ℤ)) by push_cast; ring] at hp
        exact hp.symm.trans ih
    have hX_bd : ∀ t ∈ Icc (-T) T, ∀ x : ℝ × ℝ, ‖X (t, x)‖ ≤ M := by
      intro t ht ⟨q, p⟩
      by_cases hp : R' ≤ |p|
      · rw [hsupp t q p (by linarith [le_max_left R 0]), norm_zero]; exact le_of_lt hM_pos
      · push Not at hp
        set k := Int.floor q
        have hq' : q - k ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le q), by linarith [Int.lt_floor_add_one q]⟩
        have heq : X (t, (q, p)) = X (t, (q - k, p)) := by
          have := hper_int t q p (-k); simpa [sub_eq_add_neg] using this.symm
        rw [heq]
        have hm : (t, (q - k, p)) ∈ K := ⟨ht, hq', abs_le.mp (le_of_lt hp)⟩
        have h := hM1 _ hm; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
        exact le_trans h (le_trans (le_max_left _ _) (le_max_left _ _))
    have hDX_bd : ∀ t ∈ Icc (-T) T, ∀ x : ℝ × ℝ, ‖fderiv ℝ (fun y => X (t, y)) x‖ ≤ M := by
      intro t ht ⟨q, p⟩
      by_cases hp : R < |p|
      · have hev : (fun y : ℝ × ℝ => X (t, y)) =ᶠ[𝓝 (q, p)] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
            (by simpa [Real.norm_eq_abs] using hp)] with ⟨q', p'⟩ hp'
          exact hsupp t q' p' (le_of_lt (by simpa [Real.norm_eq_abs] using hp'))
        rw [hev.fderiv_eq]; simp [le_of_lt hM_pos]
      · push Not at hp
        set k := Int.floor q
        have hq' : q - k ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le q), by linarith [Int.lt_floor_add_one q]⟩
        have hshift : (fun y : ℝ × ℝ => X (t, y)) = fun y => X (t, y + (-(k : ℝ), 0)) := by
          funext ⟨u, v⟩; change X (t, (u, v)) = X (t, (u + -(k : ℝ), v + 0))
          rw [add_zero]; simpa using (hper_int t u v (-k)).symm
        have hdf_eq : fderiv ℝ (fun y => X (t, y)) (q, p) = fderiv ℝ (fun y => X (t, y)) (q - k, p) := by
          have hpt : (q, p) + (-(k : ℝ), (0 : ℝ)) = (q - k, p) := Prod.ext (by dsimp; ring) (by dsimp; ring)
          have hd := (hX.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by simp)
            |>.differentiableAt (x := (q, p) + (-(k : ℝ), (0 : ℝ))) |>.hasFDerivAt
          have hc := hd.comp (q, p) ((hasFDerivAt_id (q, p)).add_const (-(k : ℝ), (0 : ℝ)))
          conv_lhs => rw [hshift]
          simpa [Function.comp_def, hpt] using hc.fderiv
        rw [hdf_eq]
        have hdx : fderiv ℝ (fun y => X (t, y)) (q - k, p) = DX (t, (q - k, p)) := (hDX_eq (t, (q - k, p))).symm
        rw [hdx]
        have hm : (t, (q - k, p)) ∈ K := ⟨ht, hq', abs_le.mp (by linarith [le_max_left R 0])⟩
        have h := hM2 _ hm; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
        exact le_trans h (le_trans (le_max_right _ _) (le_max_left _ _))
    refine ⟨M, hM_pos, hX_bd, fun t ht => ?_⟩
    have hdiff : Differentiable ℝ (fun y => X (t, y)) :=
      (hX.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    exact lipschitzWith_of_nnnorm_fderiv_le hdiff fun y => by
      change (‖fderiv ℝ (fun z => X (t, z)) y‖₊ : ℝ) ≤ (M.toNNReal : ℝ)
      simpa [Real.coe_toNNReal _ (le_of_lt hM_pos)] using hDX_bd t ht y
  -- 2. For any T > 0, XT = bump1D T t • X has a unique global flow via exists_global_ode_linear_growth!
  have hflow_T : ∀ (T : ℝ) (t₀ : ℝ), 0 < T → |t₀| ≤ T →
      ∀ x : ℝ × ℝ, ∃ α : ℝ → ℝ × ℝ, α t₀ = x ∧
        ∀ t ∈ Icc (-T) T, HasDerivAt α (X (t, α t)) t := by
    intro T t₀ hT ht₀ x
    set T1 := T + 1
    obtain ⟨M, hM_pos, hX_bd, hX_lip⟩ := hbound_T T1 (by linarith)
    let XT : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => bump1D T p.1 • X p
    have hXT_cont : Continuous XT :=
      ((bump1D_contDiff T).continuous.comp continuous_fst).smul hX.continuous
    have hXT_bd : ∀ t y, ‖XT (t, y)‖ ≤ M := by
      intro t y
      by_cases ht : T + 1 ≤ |t|
      · simp [XT, bump1D_eq_zero ht, le_of_lt hM_pos]
      · push Not at ht
        have hb0 : 0 ≤ bump1D T t := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
        have hb1 : bump1D T t ≤ 1 := by
          have h1 := Real.smoothTransition.le_one (T + 1 - t)
          have h2 := Real.smoothTransition.le_one (t + T + 1)
          have h3 := Real.smoothTransition.nonneg (T + 1 - t)
          have h4 := Real.smoothTransition.nonneg (t + T + 1)
          dsimp [bump1D]; nlinarith
        calc ‖bump1D T t • X (t, y)‖ = |bump1D T t| * ‖X (t, y)‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * M := mul_le_mul (by rwa [abs_of_nonneg hb0]) (hX_bd t (abs_le.mp (le_of_lt ht)) y)
              (norm_nonneg _) zero_le_one
          _ = M := one_mul M
    have hXT_lip : ∀ t, LipschitzWith M.toNNReal (fun y => XT (t, y)) := by
      intro t
      by_cases ht : T + 1 ≤ |t|
      · rw [show (fun y => XT (t, y)) = fun _ => 0 from funext fun y => by simp [XT, bump1D_eq_zero ht]]
        exact (LipschitzWith.const 0).weaken (by simp)
      · push Not at ht
        have hb0 : 0 ≤ bump1D T t := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
        have hb1 : bump1D T t ≤ 1 := by
          have h1 := Real.smoothTransition.le_one (T + 1 - t)
          have h2 := Real.smoothTransition.le_one (t + T + 1)
          have h3 := Real.smoothTransition.nonneg (T + 1 - t)
          have h4 := Real.smoothTransition.nonneg (t + T + 1)
          dsimp [bump1D]; nlinarith
        refine LipschitzWith.of_dist_le_mul fun y1 y2 => ?_
        calc dist (bump1D T t • X (t, y1)) (bump1D T t • X (t, y2))
            = |bump1D T t| * dist (X (t, y1)) (X (t, y2)) := by
                rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * (M * dist y1 y2) := mul_le_mul (by rwa [abs_of_nonneg hb0])
              (by simpa [Real.coe_toNNReal _ (le_of_lt hM_pos)] using (hX_lip t (abs_le.mp (le_of_lt ht))).dist_le_mul y1 y2)
              dist_nonneg zero_le_one
          _ = M.toNNReal * dist y1 y2 := by rw [one_mul, Real.coe_toNNReal _ (le_of_lt hM_pos)]
    obtain ⟨α, hα0, hαd⟩ := exists_global_ode_linear_growth hM_pos hXT_cont hXT_lip
      (fun t y => le_trans (hXT_bd t y) (by nlinarith [norm_nonneg y])) t₀ x
    refine ⟨α, hα0, fun t ht => ?_⟩
    have heq : XT (t, α t) = X (t, α t) := by
      simp [XT, bump1D_eq_one (abs_le.mpr ht)]
    simpa [heq] using hαd t
  -- 3. Uniqueness on [-T, T] gives a single global flow φ(t, x) (starting at t₀ = 0)
  have huniq : ∀ (T : ℝ) (t₀ : ℝ) (α β : ℝ → ℝ × ℝ), 0 < T → |t₀| ≤ T →
      α t₀ = β t₀ →
      (∀ t ∈ Icc (-T) T, HasDerivAt α (X (t, α t)) t) →
      (∀ t ∈ Icc (-T) T, HasDerivAt β (X (t, β t)) t) →
      ∀ t ∈ Icc (-T) T, α t = β t := by
    intro T t₀ α β hT ht₀ h0 hαd hβd t ht
    obtain ⟨M, hM_pos, _, hX_lip⟩ := hbound_T T hT
    have hg := dist_le_of_approx_Icc (v := fun s y => X (s, y)) (s := univ) (K := M.toNNReal)
      (εf := 0) (εg := 0) (δ := 0) (a := -T) (b := T) (t₀ := t₀)
      (f := α) (f' := fun s => X (s, α s)) (g := β) (g' := fun s => X (s, β s))
      (abs_le.mp ht₀) (fun s hs => (hX_lip s hs).lipschitzOnWith)
      (fun s hs => (hαd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hαd s hs).hasDerivWithinAt)
      (fun _ _ => by simp) (fun _ _ => trivial)
      (fun s hs => (hβd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hβd s hs).hasDerivWithinAt)
      (fun _ _ => by simp) (fun _ _ => trivial)
      (by simp [h0]) t ht
    rw [add_zero, gronwallBound_ε0_δ0] at hg
    exact dist_le_zero.mp hg
  -- Define φ(t, x) using T = |t| + 1
  let φ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p =>
    (hflow_T (|p.1| + 1) 0 (by positivity) (by simp; positivity) p.2).choose p.1
  have hφ_eq : ∀ (T : ℝ), 0 < T → ∀ (α : ℝ → ℝ × ℝ) (x : ℝ × ℝ),
      α 0 = x → (∀ t ∈ Icc (-T) T, HasDerivAt α (X (t, α t)) t) →
      ∀ t ∈ Icc (-T) T, φ (t, x) = α t := by
    intro T hT α x hα0 hαd t ht
    let β := (hflow_T (|t| + 1) 0 (by positivity) (by simp; positivity) x).choose
    have hβ := (hflow_T (|t| + 1) 0 (by positivity) (by simp; positivity) x).choose_spec
    exact huniq (min T (|t| + 1)) 0 β α (lt_min hT (by positivity))
      (by simp; exact ⟨le_of_lt hT, by positivity⟩)
      (hβ.1.trans hα0.symm)
      (fun s hs => hβ.2 s ⟨le_trans (neg_le_neg (min_le_right _ _)) hs.1, le_trans hs.2 (min_le_right _ _)⟩)
      (fun s hs => hαd s ⟨le_trans (neg_le_neg (min_le_left _ _)) hs.1, le_trans hs.2 (min_le_left _ _)⟩)
      t (abs_le.mp (le_min (abs_le.mpr ht) (by linarith)))
  have hφ0 : ∀ x, φ (0, x) = x := fun x =>
    (hflow_T (|(0 : ℝ)| + 1) 0 (by positivity) (by simp) x).choose_spec.1
  have hφd : ∀ t x, HasDerivAt (fun s => φ (s, x)) (X (t, φ (t, x))) t := by
    intro t x
    set T := |t| + 2
    obtain ⟨α, hα0, hαd⟩ := hflow_T T 0 (by positivity) (by simp; positivity) x
    have hev : (fun s => φ (s, x)) =ᶠ[𝓝 t] α := by
      filter_upwards [isOpen_Ioo.mem_nhds (by
        have := abs_le.mp (le_refl |t|); exact ⟨by linarith, by linarith⟩ : t ∈ Ioo (-T) T)] with s hs
      exact hφ_eq T (by positivity) α x hα0 hαd s (Ioo_subset_Icc_self hs)
    have hval : φ (t, x) = α t := hφ_eq T (by positivity) α x hα0 hαd t (abs_le.mp (by linarith))
    rw [hval]
    exact (hαd t (abs_le.mp (by linarith))).congr_of_eventuallyEq hev
  -- 1-periodicity
  have hφ_per : ∀ t q p, φ (t, (q + 1, p)) = φ (t, (q, p)) + (1, 0) := by
    intro t q p
    set T := |t| + 1
    let α : ℝ → ℝ × ℝ := fun s => φ (s, (q, p)) + (1, 0)
    have hα0 : α 0 = (q + 1, p) := by simp [α, hφ0]
    have hαd : ∀ s ∈ Icc (-T) T, HasDerivAt α (X (s, α s)) s := fun s _ => by
      have h1 := (hφd s (q, p)).add_const ((1 : ℝ), (0 : ℝ))
      have h2 : X (s, φ (s, (q, p))) = X (s, α s) := by
        simpa [α, Prod.add_def] using (hper s (φ (s, (q, p))).1 (φ (s, (q, p))).2).symm
      rw [h2] at h1; exact h1
    exact hφ_eq T (by positivity) α (q + 1, p) hα0 hαd t (abs_le.mp (by linarith))
  -- Support |p| ≥ R ⇒ φ(t, q, p) = (q, p)
  have hφ_supp : ∀ t q p, R ≤ |p| → φ (t, (q, p)) = (q, p) := by
    intro t q p hp
    set T := |t| + 1
    exact hφ_eq T (by positivity) (fun _ => (q, p)) (q, p) rfl
      (fun s _ => by simpa [hsupp s q p hp] using hasDerivAt_const s ((q, p) : ℝ × ℝ))
      t (abs_le.mp (by linarith))
  -- Smoothness C^∞ by restricting to bounded box around any (t₁, (q₁, p₁)) and calling contDiff_flow_compact_pi!
  have hφ_sm : ContDiff ℝ ∞ φ := by
    refine contDiff_infty.mpr fun n => contDiff_iff_contDiffAt.mpr fun ⟨t₁, ⟨q₁, p₁⟩⟩ => ?_
    set T := |t₁| + 1
    obtain ⟨M, hM_pos, hX_bd, _⟩ := hbound_T T (by positivity)
    set S := max (|q₁| + 2 + M * T) (max |p₁| |R| + 2)
    let e2L : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x i => if i = 0 then x.1 else x.2
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl
        map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
    let e2 : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) := e2L.toContinuousLinearEquiv
    let Xc : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q =>
      (bump1D T q.1 * bump1D S (q.2 0) * bump1D S (q.2 1)) • e2 (X (q.1, e2.symm q.2))
    have hXc_sm : ContDiff ℝ ∞ Xc := by
      let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
      let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
      have hb : ContDiff ℝ ∞ (fun q : ℝ × (Fin 2 → ℝ) => bump1D T q.1 * bump1D S (q.2 0) * bump1D S (q.2 1)) :=
        (((bump1D_contDiff T).comp contDiff_fst).mul
          ((bump1D_contDiff S).comp (p0.contDiff.comp contDiff_snd))).mul
          ((bump1D_contDiff S).comp (p1.contDiff.comp contDiff_snd))
      exact hb.smul (e2.contDiff.comp (hX.comp (contDiff_fst.prodMk (e2.symm.contDiff.comp contDiff_snd))))
    have hXc_suppT : ∃ T0, ∀ t y, T0 ≤ |t| → Xc (t, y) = 0 :=
      ⟨T + 1, fun t y ht => by simp [Xc, bump1D_eq_zero ht]⟩
    have hXc_suppX : ∃ S0, ∀ t y, S0 ≤ ‖y‖ → Xc (t, y) = 0 := by
      refine ⟨S + 1, fun t y hy => ?_⟩
      by_cases h0 : S + 1 ≤ |y 0|
      · simp [Xc, bump1D_eq_zero h0]
      · have h1 : S + 1 ≤ |y 1| := by
          by_contra hlt; push Not at h0 hlt
          have : ‖y‖ < S + 1 := (pi_norm_lt_iff (by positivity)).mpr fun i => by
            fin_cases i <;> simpa [Real.norm_eq_abs]
          linarith
        simp [Xc, bump1D_eq_zero h1]
    obtain ⟨Mc, hMc_pos, hXc_bd, _, hXc_lip⟩ := exists_global_bound_compact hXc_sm hXc_suppT hXc_suppX
    have hψ_ex : ∀ y : Fin 2 → ℝ, ∃ α : ℝ → Fin 2 → ℝ, α 0 = y ∧ ∀ t, HasDerivAt α (Xc (t, α t)) t := fun y =>
      exists_global_ode_linear_growth hMc_pos hXc_sm.continuous hXc_lip
        (fun t z => le_trans (hXc_bd t z) (by nlinarith [norm_nonneg z])) 0 y
    let ψ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t y => (hψ_ex y).choose t
    have hψ_sm : ContDiff ℝ n (fun p : ℝ × (Fin 2 → ℝ) => ψ p.1 p.2) :=
      contDiff_flow_compact_pi n 2 0 Xc ψ hXc_sm hXc_suppX
        (fun y => (hψ_ex y).choose_spec.1) (fun y t => (hψ_ex y).choose_spec.2 t)
    -- On open nbhd Ioo (-T) T × ball (q₁, p₁) 1, φ stays inside [-S, S]² so agrees with e2.symm ∘ ψ ∘ (id, e2)!
    let U : Set (ℝ × (ℝ × ℝ)) := Ioo (-T) T ×ˢ ball (q₁, p₁) 1
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
    have hp1_in : (t₁, (q₁, p₁)) ∈ U := ⟨abs_lt.mp (by linarith), mem_ball_self zero_lt_one⟩
    have hev : φ =ᶠ[𝓝 (t₁, (q₁, p₁))] (fun p => e2.symm (ψ p.1 (e2 p.2))) := by
      filter_upwards [hU.mem_nhds hp1_in] with ⟨t, x⟩ ⟨ht, hx⟩
      have hT_pos : 0 < T := by positivity
      -- Show s ↦ e2 (φ (s, x)) solves Xc on [-T, T]
      have hstays : ∀ s ∈ Icc (-T) T, |(φ (s, x)).1| ≤ S ∧ |(φ (s, x)).2| ≤ S := by
        intro s hs
        have hx1 : |x.1 - q₁| < 1 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le (x - (q₁, p₁)))
          (by simpa [mem_ball, dist_eq_norm] using hx)
        have hx2 : |x.2 - p₁| < 1 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le (x - (q₁, p₁)))
          (by simpa [mem_ball, dist_eq_norm] using hx)
        have hdist : ‖φ (s, x) - x‖ ≤ M * T := by
          have hmvt := (convex_Icc (min 0 s) (max 0 s)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun u => φ (u, x)) (f' := fun u => X (u, φ (u, x)))
            (fun u _ => (hφd u x).hasDerivWithinAt)
            (fun u hu => hX_bd u ⟨le_trans (le_min (by linarith) hs.1) hu.1,
              le_trans hu.2 (max_le (by linarith) hs.2)⟩ _)
            ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
          rw [hφ0] at hmvt
          have hsabs : |s| ≤ T := abs_le.mpr hs
          exact le_trans (by simpa [Real.norm_eq_abs] using hmvt) (mul_le_mul_of_nonneg_left hsabs (le_of_lt hM_pos))
        have hq_bd : |(φ (s, x)).1| ≤ S := by
          have h1 : |(φ (s, x)).1 - x.1| ≤ M * T :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (φ (s, x) - x)) hdist
          have h2 : |x.1| ≤ |q₁| + 1 := by linarith [abs_sub_abs_le_abs_sub x.1 q₁]
          have h3 : |(φ (s, x)).1| ≤ |x.1| + M * T := by linarith [abs_sub_abs_le_abs_sub (φ (s, x)).1 x.1]
          linarith [le_max_left (|q₁| + 2 + M * T) (max |p₁| |R| + 2)]
        have hp_bd : |(φ (s, x)).2| ≤ S := by
          by_cases hR : R ≤ |x.2|
          · rw [hφ_supp s x.1 x.2 hR]
            have : |x.2| ≤ |p₁| + 1 := by linarith [abs_sub_abs_le_abs_sub x.2 p₁]
            linarith [le_max_right (|q₁| + 2 + M * T) (max |p₁| |R| + 2), le_max_left |p₁| |R|]
          · -- Since |p| = R is invariant, if |x.2| < R then |(φ(s, x)).2| ≤ max R 0 ≤ S!
            by_cases hstay : |(φ (s, x)).2| ≤ max R 0
            · linarith [le_max_right (|q₁| + 2 + M * T) (max |p₁| |R| + 2), le_max_right |p₁| |R|, le_abs_self R, abs_nonneg R, max_le (le_abs_self R) (abs_nonneg R)]
            · push Not at hstay
              have hfx := hφ_supp (-s) (φ (s, x)).1 (φ (s, x)).2 (le_trans (le_max_left _ _) (le_of_lt hstay))
              -- Use uniqueness on shifted trajectory: u ↦ φ (s + u, x) starts at φ (s, x) where X = 0!
              have hconst : φ (0, x) = φ (s, x) := by
                let γ1 : ℝ → ℝ × ℝ := fun u => φ (u, x)
                let γ2 : ℝ → ℝ × ℝ := fun _ => φ (s, x)
                have h := huniq T s γ1 γ2 (by positivity) (abs_le.mpr hs) rfl
                  (fun u _ => hφd u x)
                  (fun u _ => by simpa [γ2, hsupp u _ _ (le_trans (le_max_left _ _) (le_of_lt hstay))] using hasDerivAt_const u (φ (s, x)))
                  0 ⟨by linarith, by linarith⟩
                exact h
              rw [hφ0] at hconst
              rw [← hconst] at hstay
              linarith [le_max_left R 0]
        exact ⟨hq_bd, hp_bd⟩
      have hsol_eq : ψ t (e2 x) = e2 (φ (t, x)) := by
        have hg := dist_le_of_approx_Icc (v := fun s y => Xc (s, y)) (s := univ) (K := Mc.toNNReal)
          (εf := 0) (εg := 0) (δ := 0) (a := -T) (b := T) (t₀ := 0)
          (f := fun s => ψ s (e2 x)) (f' := fun s => Xc (s, ψ s (e2 x)))
          (g := fun s => e2 (φ (s, x))) (g' := fun s => Xc (s, e2 (φ (s, x))))
          ⟨by linarith, by linarith⟩ (fun s _ => (hXc_lip s).lipschitzOnWith)
          (continuous_iff_continuousAt.mpr fun s => ((hψ_ex (e2 x)).choose_spec.2 s).continuousAt).continuousOn
          (fun s _ => ((hψ_ex (e2 x)).choose_spec.2 s).hasDerivWithinAt)
          (fun _ _ => by simp) (fun _ _ => trivial)
          (e2.continuous.comp (continuous_iff_continuousAt.mpr fun s => (hφd s x).continuousAt)).continuousOn
          (fun s hs => by
            have ⟨h1, h2⟩ := hstays s hs
            have hbc : bump1D T s * bump1D S (e2 (φ (s, x)) 0) * bump1D S (e2 (φ (s, x)) 1) = 1 := by
              rw [bump1D_eq_one (abs_le.mpr hs),
                  bump1D_eq_one (show |e2 (φ (s, x)) 0| ≤ S from h1),
                  bump1D_eq_one (show |e2 (φ (s, x)) 1| ≤ S from h2)]; ring
            have hXeq : e2.toContinuousLinearMap (X (s, φ (s, x))) = Xc (s, e2 (φ (s, x))) := by
              simp [Xc, hbc]
            have hc := (e2.hasFDerivAt.comp_hasDerivAt s (hφd s x)).hasDerivWithinAt (s := Icc (-T) T)
            rw [hXeq] at hc; exact hc)
          (fun _ _ => by simp) (fun _ _ => trivial)
          (by change dist ((hψ_ex (e2 x)).choose 0) (e2 (φ (0, x))) ≤ 0
              rw [hφ0, (hψ_ex (e2 x)).choose_spec.1, dist_self]) t (Ioo_subset_Icc_self ht)
        rw [add_zero, gronwallBound_ε0_δ0] at hg
        exact dist_le_zero.mp hg
      rw [hsol_eq, e2.symm_apply_apply]
    have hsm_loc : ContDiff ℝ n (fun p : ℝ × (ℝ × ℝ) => e2.symm (ψ p.1 (e2 p.2))) :=
      e2.symm.contDiff.comp (hψ_sm.comp ((contDiff_fst.prodMk (e2.contDiff.comp contDiff_snd)).of_le (WithTop.coe_le_coe.mpr le_top)))
    exact hsm_loc.contDiffAt.congr_of_eventuallyEq hev
  exact ⟨φ, hφ_sm, hφ0, hφd, hφ_per, hφ_supp, fun T α x hT h0 hd t ht => hφ_eq T hT α x h0 hd t ht⟩

/-- **Main ODE Theorem for `ℝ × ℝ`**:
Every smooth `1`-periodic vector field `X : ℝ × (ℝ × ℝ) → ℝ × ℝ` vanishing for `|p| ≥ R`
generates a unique global `C^∞` flow `φ : ℝ × (ℝ × ℝ) → ℝ × ℝ` with:
- `φ (0, x) = x`, `∂_t φ (t, x) = X (t, φ (t, x))`,
- `φ (t, (q + 1, p)) = φ (t, (q, p)) + (1, 0)`,
- `φ (t, (q, p)) = (q, p)` for `|p| ≥ R`,
- `φ (t, ·)` has a global `C^∞` inverse `inv_t` for every `t : ℝ`! -/
theorem global_flow_periodic_compact {X : ℝ × (ℝ × ℝ) → ℝ × ℝ} {R : ℝ}
    (hX : ContDiff ℝ ∞ X)
    (hper : ∀ t q p, X (t, (q + 1, p)) = X (t, (q, p)))
    (hsupp : ∀ t q p, R ≤ |p| → X (t, (q, p)) = 0) :
    ∃ φ : ℝ × (ℝ × ℝ) → ℝ × ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ x, φ (0, x) = x) ∧
      (∀ t x, HasDerivAt (fun s => φ (s, x)) (X (t, φ (t, x))) t) ∧
      (∀ t q p, φ (t, (q + 1, p)) = φ (t, (q, p)) + (1, 0)) ∧
      (∀ t q p, R ≤ |p| → φ (t, (q, p)) = (q, p)) ∧
      (∀ t, ∃ inv : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ inv ∧
        (∀ x, inv (φ (t, x)) = x) ∧ (∀ x, φ (t, inv x) = x)) ∧
      (∀ (T : ℝ) (α : ℝ → ℝ × ℝ) (x : ℝ × ℝ), 0 < T →
        α 0 = x → (∀ t ∈ Icc (-T) T, HasDerivAt α (X (t, α t)) t) →
        ∀ t ∈ Icc (-T) T, φ (t, x) = α t) := by
  obtain ⟨φ, hφ_sm, hφ0, hφd, hφ_per, hφ_supp, hφ_uniq⟩ :=
    global_flow_periodic_compact_aux hX hper hsupp
  refine ⟨φ, hφ_sm, hφ0, hφd, hφ_per, hφ_supp, fun t₀ => ?_, hφ_uniq⟩
  let Y : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => -X (t₀ - q.1, q.2)
  have hY_sm : ContDiff ℝ ∞ Y :=
    (hX.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).neg
  have hY_per : ∀ s q p, Y (s, (q + 1, p)) = Y (s, (q, p)) := fun s q p => by simp [Y, hper]
  have hY_supp : ∀ s q p, R ≤ |p| → Y (s, (q, p)) = 0 := fun s q p hp => by simp [Y, hsupp _ q p hp]
  obtain ⟨ψ, hψ_sm, hψ0, hψd, _, _, hψ_uniq⟩ :=
    global_flow_periodic_compact_aux hY_sm hY_per hY_supp
  refine ⟨fun y => ψ (t₀, y), hψ_sm.comp (contDiff_const.prodMk contDiff_id), ?_, ?_⟩
  · intro x
    set T := |t₀| + 1
    have hαd : ∀ s ∈ Icc (-T) T, HasDerivAt (fun u => φ (t₀ - u, x)) (Y (s, φ (t₀ - s, x))) s :=
      fun s _ => by
        have h1 : HasDerivAt (fun u : ℝ => t₀ - u) (-1) s := (hasDerivAt_id s).const_sub t₀
        have hc := HasDerivAt.scomp s (hφd (t₀ - s) x) h1
        simpa [Y, Function.comp_def] using hc
    have h := hψ_uniq T (fun u => φ (t₀ - u, x)) (φ (t₀, x)) (by positivity) (by simp) hαd
      t₀ (abs_le.mp (by linarith))
    simpa [hφ0] using h
  · intro y
    set T := |t₀| + 1
    have hαd : ∀ s ∈ Icc (-T) T, HasDerivAt (fun u => ψ (t₀ - u, y)) (X (s, ψ (t₀ - s, y))) s :=
      fun s _ => by
        have h1 : HasDerivAt (fun u : ℝ => t₀ - u) (-1) s := (hasDerivAt_id s).const_sub t₀
        have hc := HasDerivAt.scomp s (hψd (t₀ - s) y) h1
        simpa [Y, Function.comp_def] using hc
    have h := hφ_uniq T (fun u => ψ (t₀ - u, y)) (ψ (t₀, y)) (by positivity) (by simp) hαd
      t₀ (abs_le.mp (by linarith))
    simpa [hψ0] using h

end CompactFlowSmoothness

end HeliumNearbyLag1D.ODE
end CompactODESec

section PipelineH2Sec
-- Pipeline.lean: Ehresmann, Polyomino straightening, Smooth→Polyomino, Moser 3D & Flux upgrade
-- Note: designed to be concatenated after CompactODE, GridPolyomino, GridSchoenflies, MoserFlux, WindingNumber

namespace HeliumNearbyLag1D.Pipeline

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal

/-- Parametric smoothness of an interval integral `x ↦ ∫ u in a..b, f (x, u)` over any proper normed space `E`. -/
private lemma hasFDerivAt_intervalIntegral_paramG {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (a b : ℝ) (x₀ : E) :
    HasFDerivAt (fun x : E => ∫ u in a..b, f (x, u))
      (∫ u in a..b, (fderiv ℝ f (x₀, u)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x₀ := by
  let F' : E → ℝ → (E →L[ℝ] F) := fun x u => (fderiv ℝ f (x, u)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hF'_c : Continuous (fun p : E × ℝ => F' p.1 p.2) :=
    ((hf.fderiv_right (m := ∞) (by simp)).continuous).clm_comp continuous_const
  let K : Set (E × ℝ) := closedBall x₀ 1 ×ˢ uIcc a b
  have hK : IsCompact K := (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_c.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := closedBall x₀ 1) (F' := F') (bound := fun _ => max M 0)
    (closedBall_mem_nhds x₀ zero_lt_one)
    (Filter.Eventually.of_forall fun x => (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hF'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u hu x hx =>
      le_trans (hM (x, u) ⟨hx, uIoc_subset_uIcc hu⟩) (le_max_left M 0))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u _ x _ =>
      (hf.differentiable (by simp) (x, u)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)))

private lemma contDiff_intervalIntegral_paramG {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) (a b : ℝ) :
    ContDiff ℝ ∞ (fun x : E => ∫ u in a..b, f (x, u)) := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing F f with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_intervalIntegral_paramG hf a b x).continuousAt)
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast]
    refine (contDiff_succ_iff_fderiv (n := m)).mpr
      ⟨fun x => (hasFDerivAt_intervalIntegral_paramG hf a b x).differentiableAt,
       by intro h; exact absurd h WithTop.coe_ne_top, ?_⟩
    have hfd : fderiv ℝ (fun x : E => ∫ u in a..b, f (x, u)) =
        fun x => ∫ u in a..b, (fderiv ℝ f (x, u)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
      funext fun x => (hasFDerivAt_intervalIntegral_paramG hf a b x).fderiv
    rw [hfd]
    have hg : ContDiff ℝ ∞ (fun p : E × ℝ => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
    exact ih hg

/-! ### 1. Periodic Compactly Supported Ehresmann Isotopy -/

/-- If `G : ℝ × (ℝ × ℝ) → ℝ` is `C^∞`, `1`-periodic in `q`, time-independent for `|p| ≥ R₀`,
and `c` is a regular value of `G (t, ·)` for all `t ∈ [0, 1]`, then there exists a `C^∞`
`1`-periodic isotopy `Φ, Φinv` supported in `|p| ≤ R₀ + 1` carrying `{G 0 = c}` to `{G 1 = c}`. -/
theorem ehresmann_isotopy {G : ℝ × (ℝ × ℝ) → ℝ} {c R₀ : ℝ}
    (hR₀ : 0 < R₀) (hG : ContDiff ℝ ∞ G)
    (hper : ∀ t q p, G (t, (q + 1, p)) = G (t, (q, p)))
    (hdt0 : ∀ t q p, R₀ ≤ |p| → deriv (fun s => G (s, (q, p))) t = 0)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℝ, G (t, x) = c → fderiv ℝ (fun y => G (t, y)) x ≠ 0) :
    ∃ (Φ Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ),
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φinv ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t x, Φinv (t, Φ (t, x)) = x) ∧
      (∀ t x, Φ (t, Φinv (t, x)) = x) ∧
      (∀ t q p, Φ (t, (q + 1, p)) = Φ (t, (q, p)) + (1, 0)) ∧
      (∀ t q p, R₀ + 1 ≤ |p| → Φ (t, (q, p)) = (q, p)) ∧
      (fun x => Φ (1, x)) '' {x : ℝ × ℝ | G (0, x) = c} = {x : ℝ × ℝ | G (1, x) = c} := by
  let Gt : ℝ × (ℝ × ℝ) → ℝ := fun tx => G (Moser.smoothStep tx.1, tx.2)
  have hGt_sm : ContDiff ℝ ∞ Gt :=
    hG.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk contDiff_snd)
  let gt : ℝ × (ℝ × ℝ) → ℝ := fun tx => fderiv ℝ Gt tx ((1 : ℝ), (0 : ℝ × ℝ))
  let gx : ℝ × (ℝ × ℝ) → ℝ := fun tx => fderiv ℝ Gt tx ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))
  let gy : ℝ × (ℝ × ℝ) → ℝ := fun tx => fderiv ℝ Gt tx ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))
  have hgt_sm : ContDiff ℝ ∞ gt := (hGt_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hgx_sm : ContDiff ℝ ∞ gx := (hGt_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hgy_sm : ContDiff ℝ ∞ gy := (hGt_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let ρ : ℝ → ℝ := Moser.smoothPlateau (-R₀) R₀ 1
  have hρ_sm : ContDiff ℝ ∞ ρ := Moser.smoothPlateau_contDiff (-R₀) R₀ 1
  have hρ_one : ∀ p, |p| ≤ R₀ → ρ p = 1 := fun p hp =>
    Moser.smoothPlateau_one zero_lt_one (abs_le.mp hp).1 (abs_le.mp hp).2
  have hρ_zero : ∀ p, R₀ + 1 ≤ |p| → ρ p = 0 := fun p hp => by
    rcases le_abs.mp hp with h | h
    · exact Moser.smoothPlateau_zero_right zero_lt_one h
    · exact Moser.smoothPlateau_zero_left zero_lt_one (by linarith)
  let denom : ℝ × (ℝ × ℝ) → ℝ := fun tx =>
    gx tx ^ 2 + gy tx ^ 2 + (Gt tx - c) ^ 2 + (1 - ρ tx.2.2) ^ 2
  have hdenom_sm : ContDiff ℝ ∞ denom :=
    (((hgx_sm.pow 2).add (hgy_sm.pow 2)).add ((hGt_sm.sub contDiff_const).pow 2)).add
      ((contDiff_const.sub (hρ_sm.comp (contDiff_snd.comp contDiff_snd))).pow 2)
  have hgx_eq : ∀ t x, gx (t, x) = Moser.px (fun y => G (Moser.smoothStep t, y)) x := fun t x => by
    have hd := (hGt_sm.differentiable (by simp) (t, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    exact congrArg (fun L => L (1, 0)) hd.fderiv.symm
  have hgy_eq : ∀ t x, gy (t, x) = Moser.py (fun y => G (Moser.smoothStep t, y)) x := fun t x => by
    have hd := (hGt_sm.differentiable (by simp) (t, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    exact congrArg (fun L => L (0, 1)) hd.fderiv.symm
  have hgt_eq : ∀ t x, gt (t, x) = deriv (fun s => Gt (s, x)) t := fun t x =>
    ((hGt_sm.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv.symm
  have hgt_zero : ∀ t q p, R₀ ≤ |p| → gt (t, (q, p)) = 0 := fun t q p hp => by
    rw [hgt_eq]
    have hd1 : HasDerivAt (fun s => G (s, (q, p))) (deriv (fun s => G (s, (q, p))) (Moser.smoothStep t)) (Moser.smoothStep t) :=
      ((hG.differentiable (by simp) |>.comp (differentiable_id.prodMk (differentiable_const (q, p)))) (Moser.smoothStep t)).hasDerivAt
    have hd2 : HasDerivAt Moser.smoothStep (deriv Moser.smoothStep t) t :=
      (Moser.smoothStep_contDiff.differentiable (by simp) t).hasDerivAt
    have hc := hd1.comp t hd2
    rw [hdt0 (Moser.smoothStep t) q p hp, zero_mul] at hc
    exact hc.deriv
  have hdenom_pos : ∀ tx : ℝ × (ℝ × ℝ), 0 < denom tx := fun ⟨t, x⟩ => by
    dsimp [denom]
    by_cases hρ1 : ρ x.2 = 1
    · by_cases hgc : Gt (t, x) = c
      · have hne := hreg (Moser.smoothStep t) (Moser.smoothStep_mem_Icc t) x hgc
        have hxy : gx (t, x) ≠ 0 ∨ gy (t, x) ≠ 0 := by
          by_contra h0; push Not at h0
          apply hne; apply ContinuousLinearMap.ext; intro w
          rw [Moser.fderiv_pair_apply x w, ← hgx_eq, ← hgy_eq, h0.1, h0.2]; simp
        rcases hxy with h | h <;> positivity
      · have : (Gt (t, x) - c) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hgc)
        positivity
    · have : (1 - ρ x.2) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hρ1))
      positivity
  let X : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tx =>
    (-(ρ tx.2.2 * gt tx / denom tx)) • (gx tx, gy tx)
  have hX_sm : ContDiff ℝ ∞ X :=
    ((((hρ_sm.comp (contDiff_snd.comp contDiff_snd)).mul hgt_sm).div hdenom_sm
      (fun tx => ne_of_gt (hdenom_pos tx))).neg).smul (hgx_sm.prodMk hgy_sm)
  have hGt_per : ∀ t q p, Gt (t, (q + 1, p)) = Gt (t, (q, p)) := fun t q p => hper _ q p
  have hX_per : ∀ t q p, X (t, (q + 1, p)) = X (t, (q, p)) := fun t q p => by
    have hshift : ∀ v : ℝ × (ℝ × ℝ), fderiv ℝ Gt (t, (q + 1, p)) v = fderiv ℝ Gt (t, (q, p)) v := fun v => by
      have heq : (fun tx : ℝ × (ℝ × ℝ) => Gt (tx.1, (tx.2.1 + 1, tx.2.2))) = Gt := funext fun ⟨s, u, r⟩ => hGt_per s u r
      let Lshift : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
           ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      have hsh_d : HasFDerivAt (fun tx : ℝ × (ℝ × ℝ) => tx + ((0 : ℝ), ((1 : ℝ), (0 : ℝ))))
          (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ))) (t, (q, p)) :=
        (hasFDerivAt_id (t, (q, p))).add_const ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))
      have hd := (hGt_sm.differentiable (by simp) ((t, (q, p)) + ((0 : ℝ), ((1 : ℝ), (0 : ℝ))))).hasFDerivAt.comp (t, (q, p)) hsh_d
      have hf := congrArg (fun L => L v) hd.fderiv
      change fderiv ℝ (fun tx : ℝ × (ℝ × ℝ) => Gt (tx + (0, (1, 0)))) (t, (q, p)) v = _ at hf
      have heq' : (fun tx : ℝ × (ℝ × ℝ) => Gt (tx + (0, (1, 0)))) = Gt := funext fun ⟨s, u, r⟩ => by
        simpa [Prod.add_def] using hGt_per s u r
      rw [heq'] at hf
      exact (hf.trans (by simp)).symm
    have hgt' : gt (t, (q + 1, p)) = gt (t, (q, p)) := hshift _
    have hgx' : gx (t, (q + 1, p)) = gx (t, (q, p)) := hshift _
    have hgy' : gy (t, (q + 1, p)) = gy (t, (q, p)) := hshift _
    simp only [X, denom, hgt', hgx', hgy', hGt_per]
  have hX_supp : ∀ t q p, R₀ ≤ |p| → X (t, (q, p)) = 0 := fun t q p hp => by
    simp [X, hgt_zero t q p hp]
  have hX_supp1 : ∀ t q p, R₀ + 1 ≤ |p| → X (t, (q, p)) = 0 := fun t q p hp =>
    hX_supp t q p (by linarith)
  obtain ⟨Φ, hΦ_sm, hΦ_0, hΦ_d, hΦ_per, hΦ_supp, hΦ_inv, _⟩ :=
    ODE.global_flow_periodic_compact hX_sm hX_per hX_supp1
  -- Build smooth global inverse family via ODE backward flow + joint_inv_contDiff
  choose inv hinv_sm hinv_l hinv_r using hΦ_inv
  let Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tx => inv tx.1 tx.2
  have hΦinv_sm : ContDiff ℝ ∞ Φinv :=
    Moser.joint_inv_contDiff hΦ_sm hinv_l hinv_r (fun t => (hinv_sm t).differentiable (by simp))
  -- Show G̃ (t, Φ (t, x)) = c is preserved along trajectories (both forward and backward!)
  have hpres : ∀ (t₀ : ℝ) (x : ℝ × ℝ), t₀ ∈ Icc (0 : ℝ) 1 → Gt (t₀, x) = c →
      ∀ t ∈ Icc (0 : ℝ) 1,
        Gt (t, Φ (t, Φinv (t₀, x))) = c := by
    intro t₀ x ht₀ hx0
    -- Actually prove directly for any curve α with α' = X(t, α) and Gt(t₀, α(t₀)) = c!
    intro t ht
    let α : ℝ → ℝ × ℝ := fun s => Φ (s, Φinv (t₀, x))
    let u : ℝ → ℝ := fun s => Gt (s, α s) - c
    have hu_sm : ContDiff ℝ ∞ u :=
      (hGt_sm.comp (contDiff_id.prodMk (hΦ_sm.comp (contDiff_id.prodMk contDiff_const)))).sub contDiff_const
    have hα_d : ∀ s, HasDerivAt α (X (s, α s)) s := fun s => hΦ_d s (Φinv (t₀, x))
    have hu_d : ∀ s, HasDerivAt u (gt (s, α s) + gx (s, α s) * (X (s, α s)).1 + gy (s, α s) * (X (s, α s)).2) s := fun s => by
      have hd := (hGt_sm.differentiable (by simp) (s, α s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hα_d s))
      have hsp : ((1 : ℝ), X (s, α s)) =
          ((1 : ℝ), (0 : ℝ × ℝ)) + (X (s, α s)).1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
          (X (s, α s)).2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
      have heq : fderiv ℝ Gt (s, α s) ((1 : ℝ), X (s, α s)) =
          gt (s, α s) + gx (s, α s) * (X (s, α s)).1 + gy (s, α s) * (X (s, α s)).2 := by
        rw [hsp, map_add, map_add, map_smul, map_smul]
        simp only [gt, gx, gy, smul_eq_mul]; ring
      exact (hd.sub_const c).congr_deriv heq
    have hu_ode : ∀ s, ∃ a : ℝ, a = (if |(α s).2| ≤ R₀ then gt (s, α s) * u s / denom (s, α s) else 0) ∧
        HasDerivAt u (a * u s) s := fun s => by
      refine ⟨_, rfl, ?_⟩
      by_cases hp : |(α s).2| ≤ R₀
      · rw [if_pos hp]
        have hρ1 : ρ (α s).2 = 1 := hρ_one _ hp
        have hD : denom (s, α s) = gx (s, α s) ^ 2 + gy (s, α s) ^ 2 + u s ^ 2 := by
          simp [denom, hρ1, u]
        have hDn : denom (s, α s) ≠ 0 := ne_of_gt (hdenom_pos (s, α s))
        refine (hu_d s).congr_deriv ?_
        dsimp [X]; rw [hρ1]
        have hcalc : gt (s, α s) + gx (s, α s) * (-(1 * gt (s, α s) / denom (s, α s)) * gx (s, α s)) +
            gy (s, α s) * (-(1 * gt (s, α s) / denom (s, α s)) * gy (s, α s)) =
            gt (s, α s) * (denom (s, α s) - gx (s, α s) ^ 2 - gy (s, α s) ^ 2) / denom (s, α s) := by
          field_simp [hDn]; ring
        rw [hcalc, hD]; ring
      · rw [if_neg hp, zero_mul]
        have hp' : R₀ ≤ |(α s).2| := le_of_not_ge hp
        refine (hu_d s).congr_deriv ?_
        rw [hgt_zero s (α s).1 (α s).2 hp', hX_supp s (α s).1 (α s).2 hp']; simp
    have hq_cont : Continuous (fun s : ℝ => gt (s, α s) * u s / denom (s, α s)) :=
      (((hgt_sm.mul (hGt_sm.sub contDiff_const)).div hdenom_sm
        (fun tx => ne_of_gt (hdenom_pos tx))).continuous).comp
        (continuous_id.prodMk (hΦ_sm.continuous.comp (continuous_id.prodMk continuous_const)))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hq_cont.continuousOn
    set K := max M 0
    have hK_bd : ∀ s ∈ Icc (0 : ℝ) 1,
        |if |(α s).2| ≤ R₀ then gt (s, α s) * u s / denom (s, α s) else 0| ≤ K := fun s hs => by
      split_ifs
      · exact le_trans (by have := hM s hs; rw [Real.norm_eq_abs] at this; exact this) (le_max_left _ _)
      · simp [K]
    have hu0 : u t₀ = 0 := by dsimp [u, α]; rw [hinv_r, hx0, sub_self]
    have hsq_t : u t ^ 2 = 0 := by
      rcases le_or_gt t₀ t with hle | hlt
      · let h : ℝ → ℝ := fun s => u s ^ 2 * Real.exp (-2 * K * s)
        have hanti : AntitoneOn h (Icc t₀ 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ 1)
            (((hu_sm.pow 2).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).continuous.continuousOn)
            (fun s _ => ((hu_sm.pow 2).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).differentiable (by simp) s |>.differentiableWithinAt)
            (fun s hs => ?_)
          obtain ⟨a, ha_eq, had⟩ := hu_ode s
          have hhd : HasDerivAt h (2 * (a - K) * u s ^ 2 * Real.exp (-2 * K * s)) s := by
            have h1 := had.pow 2
            have h2 := ((hasDerivAt_id s).const_mul (-2 * K)).exp
            exact (h1.mul h2).congr_deriv (by simp only [Pi.pow_apply, Nat.reduceSub, pow_one, id_eq]; ring)
          rw [hhd.deriv]
          have haK : a ≤ K := (abs_le.mp (ha_eq ▸ hK_bd s ⟨le_trans ht₀.1 (interior_subset hs).1, (interior_subset hs).2⟩)).2
          have : 2 * (a - K) * u s ^ 2 ≤ 0 := by nlinarith [sq_nonneg (u s)]
          exact mul_nonpos_of_nonpos_of_nonneg this (Real.exp_pos _).le
        have hle' := hanti ⟨le_rfl, ht₀.2⟩ ⟨hle, ht.2⟩ hle
        have h0 : h t₀ = 0 := by simp [h, hu0]
        rw [h0] at hle'
        nlinarith [Real.exp_pos (-2 * K * t), sq_nonneg (u t)]
      · let h : ℝ → ℝ := fun s => u s ^ 2 * Real.exp (2 * K * s)
        have hmono : MonotoneOn h (Icc 0 t₀) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
            (((hu_sm.pow 2).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).continuous.continuousOn)
            (fun s _ => ((hu_sm.pow 2).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).differentiable (by simp) s |>.differentiableWithinAt)
            (fun s hs => ?_)
          obtain ⟨a, ha_eq, had⟩ := hu_ode s
          have hhd : HasDerivAt h (2 * (a + K) * u s ^ 2 * Real.exp (2 * K * s)) s := by
            have h1 := had.pow 2
            have h2 := ((hasDerivAt_id s).const_mul (2 * K)).exp
            exact (h1.mul h2).congr_deriv (by simp only [Pi.pow_apply, Nat.reduceSub, pow_one, id_eq]; ring)
          rw [hhd.deriv]
          have haK : -K ≤ a := (abs_le.mp (ha_eq ▸ hK_bd s ⟨(interior_subset hs).1, le_trans (interior_subset hs).2 ht₀.2⟩)).1
          have : 0 ≤ 2 * (a + K) * u s ^ 2 := by nlinarith [sq_nonneg (u s)]
          exact mul_nonneg this (Real.exp_pos _).le
        have hle' := hmono ⟨ht.1, hlt.le⟩ ⟨ht₀.1, le_rfl⟩ hlt.le
        have h0 : h t₀ = 0 := by simp [h, hu0]
        rw [h0] at hle'
        nlinarith [Real.exp_pos (2 * K * t), sq_nonneg (u t)]
    exact eq_of_sub_eq_zero (sq_eq_zero_iff.mp hsq_t)
  refine ⟨Φ, Φinv, hΦ_sm, hΦinv_sm, hΦ_0, hinv_l, hinv_r, hΦ_per, hΦ_supp, ?_⟩
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : Gt (0, x) = c := by simpa [Gt, Moser.smoothStep_zero_of_le le_rfl] using hx
    have h1 := hpres 0 x ⟨le_rfl, zero_le_one⟩ hx' 1 ⟨zero_le_one, le_rfl⟩
    have heq : Φinv (0, x) = x := by have := hinv_l 0 x; rwa [hΦ_0] at this
    simpa [Gt, Moser.smoothStep_one_of_ge le_rfl, heq] using h1
  · intro hy
    refine ⟨Φinv (1, y), ?_, hinv_r 1 y⟩
    have hy' : Gt (1, y) = c := by simpa [Gt, Moser.smoothStep_one_of_ge le_rfl] using hy
    have h0 := hpres 1 y ⟨zero_le_one, le_rfl⟩ hy' 0 ⟨le_rfl, zero_le_one⟩
    simpa [Gt, Moser.smoothStep_zero_of_le le_rfl, hΦ_0] using h0

/-! ### 2. 3D Parametric ODE Flow (for Moser's Trick with parameter `t`) -/

/-- Smooth `C^∞` flow `ρ (s, t, x)` solving `∂_s ρ = X (s, t, ρ)` for a vector field `X`
that is `1`-periodic in `q` and vanishes for `|p| ≥ R` (using `ODE.contDiff_flow_compact_pi` on `ℝ³`). -/
theorem moser_flow_3d {X : ℝ × (ℝ × (ℝ × ℝ)) → ℝ × ℝ} {R : ℝ}
    (hX : ContDiff ℝ ∞ X)
    (hper : ∀ s t q p, X (s, t, (q + 1, p)) = X (s, t, (q, p)))
    (hsupp : ∀ s t q p, R ≤ |p| → X (s, t, (q, p)) = 0) :
    ∃ (ρ : ℝ × (ℝ × (ℝ × ℝ)) → ℝ × ℝ),
      ContDiff ℝ ∞ ρ ∧
      (∀ t x, ρ (0, t, x) = x) ∧
      (∀ s t x, HasDerivAt (fun u => ρ (u, t, x)) (X (s, t, ρ (s, t, x))) s) ∧
      (∀ s t q p, ρ (s, t, (q + 1, p)) = ρ (s, t, (q, p)) + (1, 0)) ∧
      (∀ s t q p, R ≤ |p| → ρ (s, t, (q, p)) = (q, p)) ∧
      (∀ s t, ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧ (∀ x, g (ρ (s, t, x)) = x) ∧ (∀ y, ρ (s, t, g y) = y)) ∧
      (∀ t x, (∀ s, X (s, t, x) = 0) → ∀ s, ρ (s, t, x) = x) := by
  -- For each fixed t, run ODE.global_flow_periodic_compact on X_t(s, x) := X(s, t, x)!
  have hflow_t : ∀ t : ℝ, ∃ φ : ℝ × (ℝ × ℝ) → ℝ × ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ x, φ (0, x) = x) ∧
      (∀ s x, HasDerivAt (fun u => φ (u, x)) (X (s, t, φ (s, x))) s) ∧
      (∀ s q p, φ (s, (q + 1, p)) = φ (s, (q, p)) + (1, 0)) ∧
      (∀ s q p, R ≤ |p| → φ (s, (q, p)) = (q, p)) ∧
      (∀ s, ∃ g : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧ (∀ x, g (φ (s, x)) = x) ∧ (∀ y, φ (s, g y) = y)) ∧
      (∀ (T : ℝ) (α : ℝ → ℝ × ℝ) (x : ℝ × ℝ), 0 < T →
        α 0 = x → (∀ s ∈ Icc (-T) T, HasDerivAt α (X (s, t, α s)) s) →
        ∀ s ∈ Icc (-T) T, φ (s, x) = α s) := fun t => by
    obtain ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩ :=
      ODE.global_flow_periodic_compact
        (hX.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
        (fun s q p => hper s t q p) (fun s q p hp => hsupp s t q p hp)
    exact ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩
  choose φt hφt_sm hφt_0 hφt_d hφt_per hφt_supp hφt_inv hφt_uniq using hflow_t
  let ρ : ℝ × (ℝ × (ℝ × ℝ)) → ℝ × ℝ := fun ⟨s, t, x⟩ => φt t (s, x)
  have hρ_sm : ContDiff ℝ ∞ ρ := by
    rw [contDiff_infty]
    intro n
    rw [contDiff_iff_contDiffAt]
    rintro ⟨s₁, t₁, q₁, p₁⟩
    set T := |s₁| + 1
    set K := |t₁| + 1
    have hX_bd_ex : ∃ M > 0, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-K) K, ∀ x : ℝ × ℝ, ‖X (s, t, x)‖ ≤ M := by
      have hcomp : IsCompact (Icc (-T) T ×ˢ (Icc (-K) K ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-|R| - 1) (|R| + 1)))) :=
        isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hX.continuous.continuousOn
      refine ⟨max M₀ 0 + 1, by positivity, fun s hs t ht ⟨q, p⟩ => ?_⟩
      by_cases hp : R ≤ |p|
      · rw [hsupp s t q p hp, norm_zero]; positivity
      · have hpi : ∀ u (m : ℤ), X (s, t, (u + m, p)) = X (s, t, (u, p)) := fun u m => by
          induction m using Int.induction_on with
          | zero => simp
          | succ r ih =>
            have ih' : X (s, t, (u + (r : ℝ), p)) = X (s, t, (u, p)) := by simpa using ih
            rw [show u + (((r : ℤ) + 1 : ℤ) : ℝ) = (u + (r : ℝ)) + 1 by push_cast; ring, hper, ih']
          | pred r ih =>
            have ih' : X (s, t, (u - (r : ℝ), p)) = X (s, t, (u, p)) := by simpa [sub_eq_add_neg] using ih
            have h := hper s t (u + ((-(r : ℤ) - 1 : ℤ) : ℝ)) p
            rw [show u + ((-(r : ℤ) - 1 : ℤ) : ℝ) + 1 = u - (r : ℝ) by push_cast; ring] at h
            exact h.symm.trans ih'
        have hqeq : X (s, t, (q, p)) = X (s, t, (q - Int.floor q, p)) := by
          have := hpi q (-Int.floor q)
          rw [show q + ((-Int.floor q : ℤ) : ℝ) = q - Int.floor q by push_cast; ring] at this
          exact this.symm
        rw [hqeq]
        have hf : q - Int.floor q ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le q), by linarith [Int.lt_floor_add_one q]⟩
        have hpb : p ∈ Icc (-|R| - 1) (|R| + 1) := by
          have := abs_le.mp (le_of_not_ge hp)
          exact ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩
        exact le_trans (hM₀ (s, t, (q - Int.floor q, p)) ⟨hs, ht, hf, hpb⟩) (by linarith [le_max_left M₀ 0])
    obtain ⟨M, hM_pos, hX_bd⟩ := hX_bd_ex
    set S := max |q₁| |p₁| + 2 + M * T
    let e3 : (ℝ × (ℝ × ℝ)) ≃L[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun v => ![v.1, v.2.1, v.2.2]
        invFun := fun y => (y 0, (y 1, y 2))
        map_add' := fun a b => by ext i; fin_cases i <;> rfl
        map_smul' := fun c a => by ext i; fin_cases i <;> rfl
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun y => by ext i; fin_cases i <;> rfl
        continuous_toFun := continuous_pi fun i => by fin_cases i <;> fun_prop
        continuous_invFun := by fun_prop }
    let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
    let Xc : ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun ⟨s, y⟩ =>
      let b := ODE.bump1D T s * ODE.bump1D K (y 0) * ODE.bump1D S (y 1) * ODE.bump1D S (y 2)
      let v := X (s, e3.symm y)
      b • ![0, v.1, v.2]
    have hXc_sm : ContDiff ℝ ∞ Xc := by
      have hb : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) =>
          ODE.bump1D T p.1 * ODE.bump1D K (p.2 0) * ODE.bump1D S (p.2 1) * ODE.bump1D S (p.2 2)) :=
        ((((ODE.bump1D_contDiff T).comp contDiff_fst).mul
          ((ODE.bump1D_contDiff K).comp (p0.contDiff.comp contDiff_snd))).mul
          ((ODE.bump1D_contDiff S).comp (p1.contDiff.comp contDiff_snd))).mul
          ((ODE.bump1D_contDiff S).comp (p2.contDiff.comp contDiff_snd))
      have hXv : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) => X (p.1, e3.symm p.2)) :=
        hX.comp (contDiff_fst.prodMk (e3.symm.contDiff.comp contDiff_snd))
      have hvec : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) => (![(0 : ℝ), (X (p.1, e3.symm p.2)).1, (X (p.1, e3.symm p.2)).2] : Fin 3 → ℝ)) :=
        contDiff_pi.mpr fun i => by
          fin_cases i
          · exact contDiff_const
          · exact hXv.fst
          · exact hXv.snd
      exact hb.smul hvec
    have hXc_suppT : ∃ T0, ∀ s y, T0 ≤ |s| → Xc (s, y) = 0 :=
      ⟨T + 1, fun s y hs => by simp [Xc, ODE.bump1D_eq_zero hs]⟩
    have hXc_suppX : ∃ S0, ∀ s y, S0 ≤ ‖y‖ → Xc (s, y) = 0 := by
      refine ⟨max K S + 1, fun s y hy => ?_⟩
      by_cases h0 : K + 1 ≤ |y 0|
      · simp [Xc, ODE.bump1D_eq_zero h0]
      · by_cases h1 : S + 1 ≤ |y 1|
        · simp [Xc, ODE.bump1D_eq_zero h1]
        · have h2 : S + 1 ≤ |y 2| := by
            by_contra hlt; push Not at h0 h1 hlt
            have : ‖y‖ < max K S + 1 := (pi_norm_lt_iff (by positivity)).mpr fun i => by
              fin_cases i <;> simp only [Real.norm_eq_abs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
                linarith [le_max_left K S, le_max_right K S]
            linarith
          simp [Xc, ODE.bump1D_eq_zero h2]
    have hXc_bd_ex : ∃ (Mc : ℝ) (Kc : ℝ≥0), 0 < Mc ∧ (∀ s y, ‖Xc (s, y)‖ ≤ Mc) ∧
        (∀ s, LipschitzWith Kc (fun y => Xc (s, y))) := by
      let B : Set (ℝ × (Fin 3 → ℝ)) := Icc (-(T + 1)) (T + 1) ×ˢ closedBall (0 : Fin 3 → ℝ) (max K S + 1)
      have hB : IsCompact B := isCompact_Icc.prod (isCompact_closedBall 0 _)
      obtain ⟨M0, hM0⟩ := hB.exists_bound_of_continuousOn hXc_sm.continuous.continuousOn
      obtain ⟨L0, hL0⟩ := hB.exists_bound_of_continuousOn
        (((hXc_sm.fderiv_right (m := ∞) (by simp)).continuous).continuousOn)
      set Mc : ℝ := max M0 0 + 1
      set Kc : ℝ≥0 := ⟨max L0 0, le_max_right _ _⟩
      refine ⟨Mc, Kc, by positivity, fun s y => ?_, fun s => ?_⟩
      · by_cases hs : T + 1 ≤ |s|
        · obtain ⟨T0, hT0⟩ := hXc_suppT
          by_cases hmem : (s, y) ∈ B
          · exact le_trans (hM0 (s, y) hmem) (by linarith [le_max_left M0 0])
          · have hzero : Xc (s, y) = 0 := by simp [Xc, ODE.bump1D_eq_zero hs]
            rw [hzero, norm_zero]; positivity
        · by_cases hy : max K S + 1 ≤ ‖y‖
          · obtain ⟨S0, hS0⟩ := hXc_suppX
            have hzero : Xc (s, y) = 0 := by
              by_cases h0 : K + 1 ≤ |y 0|
              · simp [Xc, ODE.bump1D_eq_zero h0]
              · by_cases h1 : S + 1 ≤ |y 1|
                · simp [Xc, ODE.bump1D_eq_zero h1]
                · have h2 : S + 1 ≤ |y 2| := by
                    by_contra hlt; push Not at h0 h1 hlt
                    have : ‖y‖ < max K S + 1 := (pi_norm_lt_iff (by positivity)).mpr fun i => by
                      fin_cases i <;> simp only [Real.norm_eq_abs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
                        linarith [le_max_left K S, le_max_right K S]
                    linarith
                  simp [Xc, ODE.bump1D_eq_zero h2]
            rw [hzero, norm_zero]; positivity
          · exact le_trans (hM0 (s, y) ⟨abs_le.mp (by linarith), by simpa [mem_closedBall_zero_iff] using le_of_not_ge hy⟩)
              (by linarith [le_max_left M0 0])
      · refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (f := fun y => Xc (s, y))
          (fun y => (hXc_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y) fun y => ?_
        have hcomp_d : ‖fderiv ℝ (fun z => Xc (s, z)) y‖ ≤ ‖fderiv ℝ Xc (s, y)‖ := by
          have hd := (hXc_sm.differentiable (by simp) (s, y)).hasFDerivAt.comp y
            ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
          rw [show (fun z => Xc (s, z)) = Xc ∘ Prod.mk s from rfl, hd.fderiv]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
          have hn : ‖((0 : ℝ), v)‖ = ‖v‖ := by simp [Prod.norm_def]
          calc ‖fderiv ℝ Xc (s, y) (0, v)‖ ≤ ‖fderiv ℝ Xc (s, y)‖ * ‖((0 : ℝ), v)‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ Xc (s, y)‖ * ‖v‖ := by rw [hn]
        change ‖fderiv ℝ (fun z => Xc (s, z)) y‖ ≤ max L0 0
        by_cases hmem : (s, y) ∈ B
        · exact le_trans hcomp_d (le_trans (hL0 (s, y) hmem) (le_max_left L0 0))
        · have hzero : fderiv ℝ (fun z => Xc (s, z)) y = 0 := by
            have hopen : IsOpen (Bᶜ) := hB.isClosed.isOpen_compl
            have hev : (fun z => Xc (s, z)) =ᶠ[𝓝 y] fun _ => 0 := by
              filter_upwards [((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem))] with z hz
              by_cases hs' : T + 1 ≤ |s|
              · simp [Xc, ODE.bump1D_eq_zero hs']
              · have hy' : max K S + 1 < ‖z‖ := by
                  by_contra hle; push Not at hle
                  exact hz ⟨abs_le.mp (by linarith), by simpa [mem_closedBall_zero_iff] using hle⟩
                by_cases h0 : K + 1 ≤ |z 0|
                · simp [Xc, ODE.bump1D_eq_zero h0]
                · by_cases h1 : S + 1 ≤ |z 1|
                  · simp [Xc, ODE.bump1D_eq_zero h1]
                  · have h2 : S + 1 ≤ |z 2| := by
                      by_contra hlt; push Not at h0 h1 hlt
                      have : ‖z‖ < max K S + 1 := (pi_norm_lt_iff (by positivity)).mpr fun i => by
                        fin_cases i <;> simp only [Real.norm_eq_abs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
                          linarith [le_max_left K S, le_max_right K S]
                      linarith
                    simp [Xc, ODE.bump1D_eq_zero h2]
            rw [hev.fderiv_eq, fderiv_const_apply]
          rw [hzero, norm_zero]; exact le_max_right L0 0
    obtain ⟨Mc, Kc, hMc_pos, hXc_bd, hXc_lip⟩ := hXc_bd_ex
    have hψ_ex : ∀ y : Fin 3 → ℝ, ∃ α : ℝ → Fin 3 → ℝ, α 0 = y ∧ ∀ s, HasDerivAt α (Xc (s, α s)) s := fun y =>
      ODE.exists_global_ode_linear_growth hMc_pos hXc_sm.continuous hXc_lip
        (fun s z => le_trans (hXc_bd s z) (by nlinarith [norm_nonneg z])) 0 y
    let ψ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun s y => (hψ_ex y).choose s
    have hψ_sm : ContDiff ℝ n (fun p : ℝ × (Fin 3 → ℝ) => ψ p.1 p.2) :=
      ODE.contDiff_flow_compact_pi n 3 0 Xc ψ hXc_sm hXc_suppX
        (fun y => (hψ_ex y).choose_spec.1) (fun y s => (hψ_ex y).choose_spec.2 s)
    let U : Set (ℝ × (ℝ × (ℝ × ℝ))) := Ioo (-T) T ×ˢ (Ioo (-K) K ×ˢ ball (q₁, p₁) 1)
    have hU : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_ball)
    have hmem0 : (s₁, (t₁, (q₁, p₁))) ∈ U := ⟨abs_lt.mp (by linarith), abs_lt.mp (by linarith), mem_ball_self zero_lt_one⟩
    have hev : ρ =ᶠ[𝓝 (s₁, (t₁, (q₁, p₁)))] (fun p => (e3.symm (ψ p.1 (e3 p.2))).2) := by
      filter_upwards [hU.mem_nhds hmem0] with ⟨s, t, x⟩ ⟨hs, ht, hx⟩
      have hstays : ∀ u ∈ Icc (-T) T, |(φt t (u, x)).1| ≤ S ∧ |(φt t (u, x)).2| ≤ S := fun u hu => by
        have hx1 : |x.1 - q₁| < 1 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le (x - (q₁, p₁)))
          (by simpa [mem_ball, dist_eq_norm] using hx)
        have hx2 : |x.2 - p₁| < 1 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le (x - (q₁, p₁)))
          (by simpa [mem_ball, dist_eq_norm] using hx)
        have hdist : ‖φt t (u, x) - x‖ ≤ M * T := by
          have hmvt := (convex_Icc (min 0 u) (max 0 u)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun r => φt t (r, x)) (f' := fun r => X (r, t, φt t (r, x)))
            (fun r _ => (hφt_d t r x).hasDerivWithinAt)
            (fun r hr => hX_bd r ⟨le_trans (le_min (by dsimp [T]; linarith [abs_nonneg s₁]) hu.1) hr.1,
              le_trans hr.2 (max_le (by dsimp [T]; linarith [abs_nonneg s₁]) hu.2)⟩
              t (Ioo_subset_Icc_self ht) _)
            ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
          rw [hφt_0] at hmvt
          exact le_trans (by simpa [Real.norm_eq_abs] using hmvt) (mul_le_mul_of_nonneg_left (abs_le.mpr hu) hM_pos.le)
        have hq_bd : |(φt t (u, x)).1| ≤ S := by
          have h1 := le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (φt t (u, x) - x)) hdist
          have h2 : |x.1| ≤ |q₁| + 1 := by linarith [abs_sub_abs_le_abs_sub x.1 q₁]
          have h3 : |(φt t (u, x)).1| ≤ |x.1| + M * T := by linarith [abs_sub_abs_le_abs_sub (φt t (u, x)).1 x.1]
          dsimp [S]; linarith [le_max_left |q₁| |p₁|]
        have hp_bd : |(φt t (u, x)).2| ≤ S := by
          have h1 := le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le (φt t (u, x) - x)) hdist
          have h2 : |x.2| ≤ |p₁| + 1 := by linarith [abs_sub_abs_le_abs_sub x.2 p₁]
          have h3 : |(φt t (u, x)).2| ≤ |x.2| + M * T := by linarith [abs_sub_abs_le_abs_sub (φt t (u, x)).2 x.2]
          dsimp [S]; linarith [le_max_right |q₁| |p₁|]
        exact ⟨hq_bd, hp_bd⟩
      have hsol_eq : ψ s (e3 (t, x)) = e3 (t, φt t (s, x)) := by
        have hg := ODE.dist_le_of_approx_Icc (v := fun r y => Xc (r, y)) (s := univ) (K := Kc)
          (εf := 0) (εg := 0) (δ := 0) (a := -T) (b := T) (t₀ := 0)
          (f := fun r => ψ r (e3 (t, x))) (f' := fun r => Xc (r, ψ r (e3 (t, x))))
          (g := fun r => e3 (t, φt t (r, x))) (g' := fun r => Xc (r, e3 (t, φt t (r, x))))
          ⟨by dsimp [T]; linarith [abs_nonneg s₁], by dsimp [T]; linarith [abs_nonneg s₁]⟩ (fun r _ => (hXc_lip r).lipschitzOnWith)
          (continuous_iff_continuousAt.mpr fun r => ((hψ_ex (e3 (t, x))).choose_spec.2 r).continuousAt).continuousOn
          (fun r _ => ((hψ_ex (e3 (t, x))).choose_spec.2 r).hasDerivWithinAt)
          (fun _ _ => by simp) (fun _ _ => trivial)
          (e3.continuous.comp (continuous_const.prodMk (continuous_iff_continuousAt.mpr fun r => (hφt_d t r x).continuousAt))).continuousOn
          (fun r hr => by
            have ⟨h1, h2⟩ := hstays r hr
            have hbc : ODE.bump1D T r * ODE.bump1D K t * ODE.bump1D S (φt t (r, x)).1 * ODE.bump1D S (φt t (r, x)).2 = 1 := by
              rw [ODE.bump1D_eq_one (abs_le.mpr hr), ODE.bump1D_eq_one (abs_le.mpr (Ioo_subset_Icc_self ht)),
                  ODE.bump1D_eq_one h1, ODE.bump1D_eq_one h2]; ring
            have hhd : HasDerivAt (fun r => e3 (t, φt t (r, x))) (e3 (0, X (r, t, φt t (r, x)))) r :=
              e3.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk (hφt_d t r x))
            have heq : e3 (0, X (r, t, φt t (r, x))) = Xc (r, e3 (t, φt t (r, x))) := by
              have hs_inv : e3.symm (e3 (t, φt t (r, x))) = (t, φt t (r, x)) := e3.symm_apply_apply _
              ext i; fin_cases i
              · change (0 : ℝ) = _; simp [Xc, hbc]
              · change (X (r, t, φt t (r, x))).1 =
                  (ODE.bump1D T r * ODE.bump1D K t * ODE.bump1D S (φt t (r, x)).1 * ODE.bump1D S (φt t (r, x)).2) *
                  (X (r, e3.symm (e3 (t, φt t (r, x))))).1
                rw [hbc, one_mul, hs_inv]
              · change (X (r, t, φt t (r, x))).2 =
                  (ODE.bump1D T r * ODE.bump1D K t * ODE.bump1D S (φt t (r, x)).1 * ODE.bump1D S (φt t (r, x)).2) *
                  (X (r, e3.symm (e3 (t, φt t (r, x))))).2
                rw [hbc, one_mul, hs_inv]
            exact (heq ▸ hhd).hasDerivWithinAt)
          (fun _ _ => by simp) (fun _ _ => trivial)
          (by change dist ((hψ_ex (e3 (t, x))).choose 0) (e3 (t, φt t (0, x))) ≤ 0
              rw [hφt_0, (hψ_ex (e3 (t, x))).choose_spec.1, dist_self]) s (Ioo_subset_Icc_self hs)
        rw [add_zero, gronwallBound_ε0_δ0] at hg; exact dist_le_zero.mp hg
      change φt t (s, x) = (e3.symm (ψ s (e3 (t, x)))).2
      rw [hsol_eq, e3.symm_apply_apply]
    have hsm_loc : ContDiff ℝ n (fun p : ℝ × (ℝ × (ℝ × ℝ)) => (e3.symm (ψ p.1 (e3 p.2))).2) :=
      contDiff_snd.comp (e3.symm.contDiff.comp (hψ_sm.comp ((contDiff_fst.prodMk (e3.contDiff.comp contDiff_snd)).of_le (WithTop.coe_le_coe.mpr le_top))))
    exact hsm_loc.contDiffAt.congr_of_eventuallyEq hev
  exact ⟨ρ, hρ_sm, fun t x => hφt_0 t x, fun s t x => hφt_d t s x, fun s t q p => hφt_per t s q p,
    fun s t q p hp => hφt_supp t s q p hp,
    fun s t => hφt_inv t s,
    fun t x hx s => hφt_uniq t (|s| + 1) (fun _ => x) x (by positivity) rfl
      (fun u _ => by simpa [hx u] using hasDerivAt_const u x) s ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩⟩

/-! ### 3. Periodic Polyomino Straightening Isotopy -/


private lemma exists_deriv_smoothStep_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |deriv Moser.smoothStep t| ≤ C := by
  have hcont : Continuous (deriv Moser.smoothStep) := Moser.smoothStep_contDiff.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun t => ?_⟩
  by_cases h0 : t < 0
  · have hev : Moser.smoothStep =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h0] with s hs
      exact Moser.smoothStep_zero_of_le (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const]; simp; positivity
  · by_cases h1 : 1 < t
    · have hev : Moser.smoothStep =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds h1] with s hs
        exact Moser.smoothStep_one_of_ge (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]; simp; positivity
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM t ⟨le_of_not_gt h0, le_of_not_gt h1⟩)
        (by linarith [le_max_left M 0])


private lemma symm_mixed_deriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q p : ℝ) :
    Moser.py (fun x => Moser.px f x) (q, p) = Moser.px (fun x => Moser.py f x) (q, p) :=
  Moser.symm_px_py hf (q, p)

private lemma det2_eq_div {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (q p : ℝ) :
    Moser.det2 (fderiv ℝ f (q, p)) =
      Moser.py (fun x => (f x).2 * Moser.px (fun y => (f y).1) x) (q, p) -
      Moser.px (fun x => (f x).2 * Moser.py (fun y => (f y).1) x) (q, p) := by
  have h1 : ContDiff ℝ ∞ (fun x => (f x).1) := hf.fst
  have h2 : ContDiff ℝ ∞ (fun x => (f x).2) := hf.snd
  have hp1 := (Moser.hasDerivAt_py h2 q p).mul (Moser.hasDerivAt_py (Moser.px_contDiff h1) q p)
  have hp2 := (Moser.hasDerivAt_px h2 q p).mul (Moser.hasDerivAt_px (Moser.py_contDiff h1) q p)
  have hpy := (Moser.hasDerivAt_py (h2.mul (Moser.px_contDiff h1)) q p).unique hp1
  have hpx := (Moser.hasDerivAt_px (h2.mul (Moser.py_contDiff h1)) q p).unique hp2
  rw [hpy, hpx, symm_mixed_deriv h1 q p]
  have hdet : Moser.det2 (fderiv ℝ f (q, p)) =
      Moser.px (fun x => (f x).1) (q, p) * Moser.py (fun x => (f x).2) (q, p) -
      Moser.py (fun x => (f x).1) (q, p) * Moser.px (fun x => (f x).2) (q, p) := by
    have hc1 : (fderiv ℝ f (q, p) (1, 0)).1 = Moser.px (fun x => (f x).1) (q, p) := by
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (q, p) (hf.differentiable (by simp) (q, p)).hasFDerivAt
      have heq := congrArg (fun L => L (1, 0)) hd.fderiv
      have hf1 := Moser.fderiv_pair_apply (f := fun y => (f y).1) (q, p) (1, 0)
      exact heq.symm.trans (hf1.trans (by simp [Moser.px]))
    have hc2 : (fderiv ℝ f (q, p) (1, 0)).2 = Moser.px (fun x => (f x).2) (q, p) := by
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (q, p) (hf.differentiable (by simp) (q, p)).hasFDerivAt
      have heq := congrArg (fun L => L (1, 0)) hd.fderiv
      have hf2 := Moser.fderiv_pair_apply (f := fun y => (f y).2) (q, p) (1, 0)
      exact heq.symm.trans (hf2.trans (by simp [Moser.px]))
    have hc3 : (fderiv ℝ f (q, p) (0, 1)).1 = Moser.py (fun x => (f x).1) (q, p) := by
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (q, p) (hf.differentiable (by simp) (q, p)).hasFDerivAt
      have heq := congrArg (fun L => L (0, 1)) hd.fderiv
      have hf1 := Moser.fderiv_pair_apply (f := fun y => (f y).1) (q, p) (0, 1)
      exact heq.symm.trans (hf1.trans (by simp [Moser.py]))
    have hc4 : (fderiv ℝ f (q, p) (0, 1)).2 = Moser.py (fun x => (f x).2) (q, p) := by
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (q, p) (hf.differentiable (by simp) (q, p)).hasFDerivAt
      have heq := congrArg (fun L => L (0, 1)) hd.fderiv
      have hf2 := Moser.fderiv_pair_apply (f := fun y => (f y).2) (q, p) (0, 1)
      exact heq.symm.trans (hf2.trans (by simp [Moser.py]))
    simp only [Moser.det2, hc1, hc2, hc3, hc4]
  rw [hdet]; ring

private lemma integral_det2_strip {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ q p, f (q + 1, p) = f (q, p) + (1, 0)) (a b : ℝ) :
    ∫ q in (0 : ℝ)..1, ∫ p in a..b, Moser.det2 (fderiv ℝ f (q, p)) =
      (∫ q in (0 : ℝ)..1, (f (q, b)).2 * Moser.px (fun y => (f y).1) (q, b)) -
      (∫ q in (0 : ℝ)..1, (f (q, a)).2 * Moser.px (fun y => (f y).1) (q, a)) := by
  let P : ℝ × ℝ → ℝ := fun x => (f x).2 * Moser.px (fun y => (f y).1) x
  let Q : ℝ × ℝ → ℝ := fun x => (f x).2 * Moser.py (fun y => (f y).1) x
  have hP_sm : ContDiff ℝ ∞ P := hf.snd.mul (Moser.px_contDiff hf.fst)
  have hQ_sm : ContDiff ℝ ∞ Q := hf.snd.mul (Moser.py_contDiff hf.fst)
  have hshift_d : ∀ (u v : ℝ) (w : ℝ × ℝ), fderiv ℝ (fun y => (f y).1) (u + 1, v) w = fderiv ℝ (fun y => (f y).1) (u, v) w := by
    intro u v w
    have heq : (fun y : ℝ × ℝ => (f (y.1 + 1, y.2)).1) = fun y => (f y).1 + 1 := funext fun y => by
      have := congrArg Prod.fst (hper y.1 y.2); simpa using this
    have hd := (hf.fst.differentiable (by simp) ((u, v) + ((1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp (u, v)
      ((hasFDerivAt_id (u, v)).add_const ((1 : ℝ), (0 : ℝ)))
    have hf1 := congrArg (fun L => L w) hd.fderiv
    change fderiv ℝ (fun y : ℝ × ℝ => (f (y + (1, 0))).1) (u, v) w = _ at hf1
    have heq' : (fun y : ℝ × ℝ => (f (y + (1, 0))).1) = fun y => (f y).1 + 1 := funext fun ⟨y1, y2⟩ => by
      have := congrArg Prod.fst (hper y1 y2); simpa [Prod.add_def] using this
    rw [heq', fderiv_add_const] at hf1
    exact (hf1.trans (by simp)).symm
  have hQ_per : ∀ p, Q (1, p) = Q (0, p) := fun p => by
    have h2 : (f (1, p)).2 = (f (0, p)).2 := by simpa using congrArg Prod.snd (hper 0 p)
    have hpy : Moser.py (fun y => (f y).1) (1, p) = Moser.py (fun y => (f y).1) (0, p) := by
      simpa [Moser.py] using hshift_d 0 p (0, 1)
    simp [Q, h2, hpy]
  have hdet_int : ∀ q, ∫ p in a..b, Moser.det2 (fderiv ℝ f (q, p)) =
      (P (q, b) - P (q, a)) - ∫ p in a..b, Moser.px Q (q, p) := fun q => by
    have heq : (fun p => Moser.det2 (fderiv ℝ f (q, p))) = fun p => Moser.py P (q, p) - Moser.px Q (q, p) :=
      funext fun p => det2_eq_div hf q p
    rw [heq, intervalIntegral.integral_sub
      (f := fun p => Moser.py P (q, p)) (g := fun p => Moser.px Q (q, p))
      (((Moser.py_contDiff hP_sm).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
      (((Moser.px_contDiff hQ_sm).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => Moser.hasDerivAt_py hP_sm q p)
        (((Moser.py_contDiff hP_sm).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)]
  simp_rw [hdet_int]
  rw [intervalIntegral.integral_sub
    (f := fun q => P (q, b) - P (q, a)) (g := fun q => ∫ p in a..b, Moser.px Q (q, p))
    ((((hP_sm.continuous.comp (continuous_id.prodMk continuous_const)).sub
       (hP_sm.continuous.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable 0 1)
    ((Moser.contDiff_intervalIntegral_param (Moser.px_contDiff hQ_sm) a b).continuous.intervalIntegrable 0 1),
    intervalIntegral.integral_sub
      (f := fun q => P (q, b)) (g := fun q => P (q, a))
      ((hP_sm.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
      ((hP_sm.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)]
  have hQ0 : ∫ q in (0 : ℝ)..1, ∫ p in a..b, Moser.px Q (q, p) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun q => ∫ p in a..b, Q (q, p))
      (f' := fun q => ∫ p in a..b, Moser.px Q (q, p))
      (fun q _ => Moser.hasDerivAt_intervalIntegral_param hQ_sm a b q)
      ((Moser.contDiff_intervalIntegral_param (Moser.px_contDiff hQ_sm) a b).continuous.intervalIntegrable 0 1)
    rw [hftc]
    have heq : ∫ p in a..b, Q (1, p) = ∫ p in a..b, Q (0, p) := by simp_rw [hQ_per]
    rw [heq, sub_self]
  rw [hQ0, sub_zero]

private lemma periodic_deriv_det2_inv {Φ Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦinv : ContDiff ℝ ∞ Φinv)
    (hleft : ∀ t x, Φinv (t, Φ (t, x)) = x) (hright : ∀ t x, Φ (t, Φinv (t, x)) = x)
    (hdet1 : ∀ t x, Moser.det2 (fderiv ℝ (fun y => Φ (t, y)) x) = 1) :
    ∀ t q p,
      let V : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun ty => deriv (fun s => Φ (s, Φinv (ty.1, ty.2))) ty.1
      Moser.px (fun y => (V (t, y)).1) (q, p) + Moser.py (fun y => (V (t, y)).2) (q, p) = 0 := by
  intro t q p V
  set x := Φinv (t, (q, p))
  have hFx : Φ (t, x) = (q, p) := hright t (q, p)
  have hV_comp : ∀ s z, V (s, Φ (s, z)) = deriv (fun u => Φ (u, z)) s := fun s z => by
    dsimp [V]; rw [hleft]
  -- Differentiate det2 (D_z Φ (s, z)) = 1 in s at s = t, z = x using chain rule!
  let a : ℝ → ℝ := fun s => Moser.px (fun y => (Φ (s, y)).1) x
  let b : ℝ → ℝ := fun s => Moser.py (fun y => (Φ (s, y)).1) x
  let c : ℝ → ℝ := fun s => Moser.px (fun y => (Φ (s, y)).2) x
  let d : ℝ → ℝ := fun s => Moser.py (fun y => (Φ (s, y)).2) x
  have hV_sm : ContDiff ℝ ∞ V := by
    have hdt : ContDiff ℝ ∞ (fun tx : ℝ × (ℝ × ℝ) => fderiv ℝ Φ tx (1, (0, 0))) :=
      (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hV_eq : V = fun ty => fderiv ℝ Φ (ty.1, Φinv ty) (1, (0, 0)) := funext fun ⟨s, y⟩ => by
      have hd := (hΦ.differentiable (by simp) (s, Φinv (s, y))).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (Φinv (s, y))))
      exact hd.deriv
    rw [hV_eq]
    exact hdt.comp (contDiff_fst.prodMk hΦinv)
  have hdet_eq : ∀ s, a s * d s - b s * c s = 1 := fun s => by
    have h1 := hdet1 s x
    have hf : ContDiff ℝ ∞ (fun y => Φ (s, y)) := hΦ.comp (contDiff_const.prodMk contDiff_id)
    have hc1 : (fderiv ℝ (fun y => Φ (s, y)) x (1, 0)).1 = a s := by
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp x (hf.differentiable (by simp) x).hasFDerivAt
      have heq := congrArg (fun L => L (1, 0)) hd.fderiv
      have hf1 := Moser.fderiv_pair_apply (f := fun y => (Φ (s, y)).1) x (1, 0)
      exact heq.symm.trans (hf1.trans (by simp [a]))
    have hc2 : (fderiv ℝ (fun y => Φ (s, y)) x (1, 0)).2 = c s := by
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp x (hf.differentiable (by simp) x).hasFDerivAt
      have heq := congrArg (fun L => L (1, 0)) hd.fderiv
      have hf2 := Moser.fderiv_pair_apply (f := fun y => (Φ (s, y)).2) x (1, 0)
      exact heq.symm.trans (hf2.trans (by simp [c]))
    have hc3 : (fderiv ℝ (fun y => Φ (s, y)) x (0, 1)).1 = b s := by
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp x (hf.differentiable (by simp) x).hasFDerivAt
      have heq := congrArg (fun L => L (0, 1)) hd.fderiv
      have hf1 := Moser.fderiv_pair_apply (f := fun y => (Φ (s, y)).1) x (0, 1)
      exact heq.symm.trans (hf1.trans (by simp [b]))
    have hc4 : (fderiv ℝ (fun y => Φ (s, y)) x (0, 1)).2 = d s := by
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp x (hf.differentiable (by simp) x).hasFDerivAt
      have heq := congrArg (fun L => L (0, 1)) hd.fderiv
      have hf2 := Moser.fderiv_pair_apply (f := fun y => (Φ (s, y)).2) x (0, 1)
      exact heq.symm.trans (hf2.trans (by simp [d]))
    simp only [Moser.det2, hc1, hc2, hc3, hc4] at h1; linarith
  have hvar : ∀ (φ : ℝ × (ℝ × ℝ) → ℝ) (W : ℝ × (ℝ × ℝ) → ℝ) (v : ℝ × ℝ),
      ContDiff ℝ ∞ φ → ContDiff ℝ ∞ W → (∀ s z, deriv (fun u => φ (u, z)) s = W (s, Φ (s, z))) →
      HasDerivAt (fun s => fderiv ℝ (fun z => φ (s, z)) x v)
        (Moser.px (fun y => W (t, y)) (q, p) * (fderiv ℝ (fun z => (Φ (t, z)).1) x v) +
         Moser.py (fun y => W (t, y)) (q, p) * (fderiv ℝ (fun z => (Φ (t, z)).2) x v)) t := by
    intro φ W v hφ hW hφW
    let g : ℝ × (ℝ × ℝ) → ℝ := fun sz => fderiv ℝ (fun u => φ (u, sz.2)) sz.1 1
    have hD_φ : ∀ s z, HasDerivAt (fun r => fderiv ℝ (fun y => φ (r, y)) z v)
        (fderiv ℝ (fun y => deriv (fun u => φ (u, y)) s) z v) s := fun s z => by
      let ψ : ℝ × ℝ → ℝ := fun ru => φ (s + ru.1, z + ru.2 • v)
      have hψ : ContDiff ℝ ∞ ψ := hφ.comp ((contDiff_const.add contDiff_fst).prodMk (contDiff_const.add (contDiff_snd.smul contDiff_const)))
      have hsym := Moser.symm_px_py hψ (0, 0)
      have hpx_eq : ∀ u, Moser.px ψ (0, u) = deriv (fun r => φ (r, z + u • v)) s := fun u => by
        have h1 : HasDerivAt (fun r : ℝ => ψ (r, u)) (deriv (fun r => φ (r, z + u • v)) s) 0 := by
          have hd0 : HasDerivAt (fun r : ℝ => φ (r, z + u • v)) (fderiv ℝ φ (s, z + u • v) (1, 0)) (s + id 0) := by
            rw [id_eq, add_zero]
            exact (hφ.differentiable (by simp) (s, z + u • v)).hasFDerivAt.comp_hasDerivAt s
              ((hasDerivAt_id s).prodMk (hasDerivAt_const s (z + u • v)))
          have hc := hd0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add s)
          have hfeq : ((fun r => φ (r, z + u • v)) ∘ fun r : ℝ => s + r) = fun r => ψ (r, u) := rfl
          rw [hfeq] at hc
          exact hc.congr_deriv (by rw [mul_one, ← hd0.deriv, id_eq, add_zero])
        exact (Moser.hasDerivAt_px hψ 0 u).unique h1
      have hpy_eq : ∀ r, Moser.py ψ (r, 0) = fderiv ℝ (fun y => φ (s + r, y)) z v := fun r => by
        have hφr : ContDiff ℝ ∞ (fun y : ℝ × ℝ => φ (s + r, y)) := hφ.comp (contDiff_const.prodMk contDiff_id)
        have hlin : HasDerivAt (fun u : ℝ => z + u • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
        have hfd : HasFDerivAt (fun y : ℝ × ℝ => φ (s + r, y))
            (fderiv ℝ (fun y : ℝ × ℝ => φ (s + r, y)) (z + (0 : ℝ) • v)) (z + (0 : ℝ) • v) :=
          (hφr.differentiable (by simp) (z + (0 : ℝ) • v)).hasFDerivAt
        have hd : HasDerivAt ((fun y : ℝ × ℝ => φ (s + r, y)) ∘ fun u : ℝ => z + u • v)
            (fderiv ℝ (fun y : ℝ × ℝ => φ (s + r, y)) (z + (0 : ℝ) • v) v) 0 :=
          HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd hlin
        change HasDerivAt (fun u : ℝ => φ (s + r, z + u • v)) _ 0 at hd
        rw [zero_smul, add_zero] at hd
        exact (Moser.hasDerivAt_py hψ r 0).unique hd
      have hpy_d := Moser.hasDerivAt_px (Moser.py_contDiff hψ) 0 0
      have hpx_rhs : Moser.py (Moser.px ψ) (0, 0) = fderiv ℝ (fun y => deriv (fun u => φ (u, y)) s) z v := by
        have h1 : (fun u => Moser.px ψ (0, u)) = fun u => deriv (fun r => φ (r, z + u • v)) s := funext hpx_eq
        have hW_d : ContDiff ℝ ∞ (fun y => deriv (fun u => φ (u, y)) s) := by
          have : (fun y => deriv (fun u => φ (u, y)) s) = fun y => W (s, Φ (s, y)) := funext fun y => hφW s y
          rw [this]; exact hW.comp (contDiff_const.prodMk (hΦ.comp (contDiff_const.prodMk contDiff_id)))
        have hlin : HasDerivAt (fun u : ℝ => z + u • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
        have hfd : HasFDerivAt (fun y : ℝ × ℝ => deriv (fun r => φ (r, y)) s)
            (fderiv ℝ (fun y : ℝ × ℝ => deriv (fun r => φ (r, y)) s) (z + (0 : ℝ) • v)) (z + (0 : ℝ) • v) :=
          (hW_d.differentiable (by simp) (z + (0 : ℝ) • v)).hasFDerivAt
        have hd : HasDerivAt ((fun y : ℝ × ℝ => deriv (fun r => φ (r, y)) s) ∘ fun u : ℝ => z + u • v)
            (fderiv ℝ (fun y : ℝ × ℝ => deriv (fun r => φ (r, y)) s) (z + (0 : ℝ) • v) v) 0 :=
          HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd hlin
        change HasDerivAt (fun u : ℝ => deriv (fun r => φ (r, z + u • v)) s) _ 0 at hd
        rw [zero_smul, add_zero] at hd
        have hpy_val : HasDerivAt (fun u => Moser.px ψ (0, u)) (Moser.py (Moser.px ψ) (0, 0)) 0 :=
          Moser.hasDerivAt_py (Moser.px_contDiff hψ) 0 0
        rw [h1] at hpy_val
        exact hpy_val.unique hd
      have hpy_lhs : HasDerivAt (fun r => fderiv ℝ (fun y => φ (r, y)) z v) (Moser.px (Moser.py ψ) (0, 0)) s := by
        have hsub : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
        have hpy_d' : HasDerivAt (fun u => Moser.py ψ (u, 0)) (Moser.px (Moser.py ψ) (0, 0)) (s - s) := by
          rwa [sub_self]
        have h0 := HasDerivAt.comp (h₂ := fun u : ℝ => Moser.py ψ (u, 0)) (h := fun r : ℝ => r - s) s hpy_d' hsub
        have heq_f : ((fun u => Moser.py ψ (u, 0)) ∘ fun r => r - s) = fun r => fderiv ℝ (fun y => φ (r, y)) z v :=
          funext fun r => by dsimp only [Function.comp_apply]; rw [hpy_eq, add_sub_cancel]
        rw [heq_f, mul_one] at h0; exact h0
      rw [← hsym, hpx_rhs] at hpy_lhs; exact hpy_lhs
    have h1 := hD_φ t x
    have hfun : (fun y => deriv (fun u => φ (u, y)) t) = fun y => W (t, Φ (t, y)) := funext fun y => hφW t y
    rw [hfun] at h1
    have hWt_sm : ContDiff ℝ ∞ (fun y => W (t, y)) := hW.comp (contDiff_const.prodMk contDiff_id)
    have hΦt_sm : ContDiff ℝ ∞ (fun y => Φ (t, y)) := hΦ.comp (contDiff_const.prodMk contDiff_id)
    have hc := (hWt_sm.differentiable (by simp) (Φ (t, x))).hasFDerivAt.comp x (hΦt_sm.differentiable (by simp) x).hasFDerivAt
    have h2 := congrArg (fun L => L v) hc.fderiv
    rw [hFx] at h2
    have hpair := Moser.fderiv_pair_apply (f := fun y => W (t, y)) (q, p) (fderiv ℝ (fun y => Φ (t, y)) x v)
    have hc1 : (fderiv ℝ (fun y => Φ (t, y)) x v).1 = fderiv ℝ (fun z => (Φ (t, z)).1) x v :=
      (congrArg (fun L => L v) ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp x (hΦt_sm.differentiable (by simp) x).hasFDerivAt).fderiv).symm
    have hc2 : (fderiv ℝ (fun y => Φ (t, y)) x v).2 = fderiv ℝ (fun z => (Φ (t, z)).2) x v :=
      (congrArg (fun L => L v) ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp x (hΦt_sm.differentiable (by simp) x).hasFDerivAt).fderiv).symm
    change fderiv ℝ (fun y => W (t, Φ (t, y))) x v = _ at h2
    rw [h2, ContinuousLinearMap.comp_apply, hpair, hc1, hc2] at h1
    exact h1
  have ha' := hvar (fun p => (Φ p).1) (fun p => (V p).1) (1, 0) hΦ.fst hV_sm.fst (fun s z => by
    have := congrArg Prod.fst (hV_comp s z)
    have hd : HasDerivAt (fun u => (Φ (u, z)).1) (deriv (fun u => Φ (u, z)) s).1 s :=
      (show HasDerivAt (fun u => (Φ (u, z)).1) (deriv (fun u => Φ (u, z)) s).1 s from
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s ((hΦ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt)
    rw [hd.deriv]; exact this.symm)
  have hb' := hvar (fun p => (Φ p).1) (fun p => (V p).1) (0, 1) hΦ.fst hV_sm.fst (fun s z => by
    have := congrArg Prod.fst (hV_comp s z)
    have hd : HasDerivAt (fun u => (Φ (u, z)).1) (deriv (fun u => Φ (u, z)) s).1 s :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s ((hΦ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt
    rw [hd.deriv]; exact this.symm)
  have hc' := hvar (fun p => (Φ p).2) (fun p => (V p).2) (1, 0) hΦ.snd hV_sm.snd (fun s z => by
    have := congrArg Prod.snd (hV_comp s z)
    have hd : HasDerivAt (fun u => (Φ (u, z)).2) (deriv (fun u => Φ (u, z)) s).2 s :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s ((hΦ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt
    rw [hd.deriv]; exact this.symm)
  have hd' := hvar (fun p => (Φ p).2) (fun p => (V p).2) (0, 1) hΦ.snd hV_sm.snd (fun s z => by
    have := congrArg Prod.snd (hV_comp s z)
    have hd : HasDerivAt (fun u => (Φ (u, z)).2) (deriv (fun u => Φ (u, z)) s).2 s :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s ((hΦ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt
    rw [hd.deriv]; exact this.symm)
  have hdet' := (ha'.mul hd').sub (hb'.mul hc')
  have hzero : HasDerivAt (fun s => a s * d s - b s * c s) 0 t := by
    rw [show (fun s => a s * d s - b s * c s) = fun _ => (1 : ℝ) from funext hdet_eq]
    exact hasDerivAt_const t 1
  have heq := hdet'.unique hzero
  have hcalc : (Moser.px (fun y => (V (t, y)).1) (q, p) + Moser.py (fun y => (V (t, y)).2) (q, p)) *
      (a t * d t - b t * c t) = 0 := by
    have hlhs :
        (Moser.px (fun y => (V (t, y)).1) (q, p) * fderiv ℝ (fun z => (Φ (t, z)).1) x (1, 0) +
          Moser.py (fun y => (V (t, y)).1) (q, p) * fderiv ℝ (fun z => (Φ (t, z)).2) x (1, 0)) *
          fderiv ℝ (fun z => (Φ (t, z)).2) x (0, 1) +
        fderiv ℝ (fun z => (Φ (t, z)).1) x (1, 0) *
          (Moser.px (fun y => (V (t, y)).2) (q, p) * fderiv ℝ (fun z => (Φ (t, z)).1) x (0, 1) +
          Moser.py (fun y => (V (t, y)).2) (q, p) * fderiv ℝ (fun z => (Φ (t, z)).2) x (0, 1)) -
        ((Moser.px (fun y => (V (t, y)).1) (q, p) * fderiv ℝ (fun z => (Φ (t, z)).1) x (0, 1) +
          Moser.py (fun y => (V (t, y)).1) (q, p) * fderiv ℝ (fun z => (Φ (t, z)).2) x (0, 1)) *
          fderiv ℝ (fun z => (Φ (t, z)).2) x (1, 0) +
        fderiv ℝ (fun z => (Φ (t, z)).1) x (0, 1) *
          (Moser.px (fun y => (V (t, y)).2) (q, p) * fderiv ℝ (fun z => (Φ (t, z)).1) x (1, 0) +
          Moser.py (fun y => (V (t, y)).2) (q, p) * fderiv ℝ (fun z => (Φ (t, z)).2) x (1, 0))) =
        (Moser.px (fun y => (V (t, y)).1) (q, p) + Moser.py (fun y => (V (t, y)).2) (q, p)) *
          (a t * d t - b t * c t) := by
      change (Moser.px (fun y => (V (t, y)).1) (q, p) * a t + Moser.py (fun y => (V (t, y)).1) (q, p) * c t) * d t +
        a t * (Moser.px (fun y => (V (t, y)).2) (q, p) * b t + Moser.py (fun y => (V (t, y)).2) (q, p) * d t) -
        ((Moser.px (fun y => (V (t, y)).1) (q, p) * b t + Moser.py (fun y => (V (t, y)).1) (q, p) * d t) * c t +
        b t * (Moser.px (fun y => (V (t, y)).2) (q, p) * a t + Moser.py (fun y => (V (t, y)).2) (q, p) * c t)) = _
      ring
    exact hlhs.symm.trans heq
  rw [hdet_eq t, mul_one] at hcalc
  exact hcalc

private lemma contDiff_integral_from_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun x : E × ℝ => ∫ v in a..x.2, f (x.1, v)) := by
  have heq : (fun x : E × ℝ => ∫ v in a..x.2, f (x.1, v)) =
      fun x => (x.2 - a) * ∫ θ in (0 : ℝ)..1, f (x.1, a + θ * (x.2 - a)) := funext fun ⟨e, p⟩ => by
    by_cases hp : p - a = 0
    · have : p = a := sub_eq_zero.mp hp; simp [this]
    · have h1 := intervalIntegral.integral_comp_mul_right (f := fun u => f (e, a + u)) (a := 0) (b := 1) hp
      have h2 := intervalIntegral.integral_comp_add_left (fun u => f (e, u)) (a := 0) (b := p - a) a
      rw [zero_mul, one_mul, smul_eq_mul] at h1
      rw [add_zero, show a + (p - a) = p by ring] at h2
      rw [← h2, show ∫ u in (0 : ℝ)..p - a, f (e, a + u) =
          (p - a) * ((p - a)⁻¹ * ∫ u in (0 : ℝ)..p - a, f (e, a + u)) by field_simp [hp], ← h1]
  rw [heq]
  exact (contDiff_snd.sub contDiff_const).mul
    (contDiff_intervalIntegral_paramG (f := fun z : (E × ℝ) × ℝ => f (z.1.1, a + z.2 * (z.1.2 - a)))
      (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_const.add (contDiff_snd.mul ((contDiff_snd.comp contDiff_fst).sub contDiff_const))))) 0 1)

private lemma periodic_integral_of_zero {g : ℝ → ℝ} (hgc : Continuous g)
    (hgp : Function.Periodic g 1) (hz : ∫ u in (0 : ℝ)..1, g u = 0) (q : ℝ) :
    ∫ u in (0 : ℝ)..q + 1, g u = ∫ u in (0 : ℝ)..q, g u := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable (μ := MeasureTheory.volume) 0 q)
    (hgc.intervalIntegrable (μ := MeasureTheory.volume) q (q + 1))
  have h2 : ∫ u in q..q + 1, g u = 0 := (hgp.intervalIntegral_add_eq q 0).trans (by rwa [zero_add])
  rw [← h1, h2, add_zero]

private lemma det2_eq_one_bijective (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hLd : Moser.det2 L = 1) :
    Function.Bijective L := by
  have hA : ∀ w : ℝ × ℝ, L w = w.1 • L (1, 0) + w.2 • L (0, 1) := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  set aL : ℝ := (L (1, 0)).1
  set bL : ℝ := (L (0, 1)).1
  set cL : ℝ := (L (1, 0)).2
  set dL : ℝ := (L (0, 1)).2
  have hdet : aL * dL - bL * cL = 1 := hLd
  refine ⟨fun a b h => ?_, fun v => ⟨(v.1 * dL - v.2 * bL, v.2 * aL - v.1 * cL), ?_⟩⟩
  · have hw := sub_eq_zero.mpr h; rw [← map_sub, hA] at hw
    have h1 : (a - b).1 * aL + (a - b).2 * bL = 0 := by
      have := congrArg Prod.fst hw; simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul, aL, bL] using this
    have h2 : (a - b).1 * cL + (a - b).2 * dL = 0 := by
      have := congrArg Prod.snd hw; simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul, cL, dL] using this
    refine sub_eq_zero.mp (Prod.ext ?_ ?_)
    · calc (a - b).1 = (a - b).1 * (aL * dL - bL * cL) := by rw [hdet, mul_one]
        _ = dL * ((a - b).1 * aL + (a - b).2 * bL) - bL * ((a - b).1 * cL + (a - b).2 * dL) := by ring
        _ = 0 := by rw [h1, h2]; ring
    · calc (a - b).2 = (a - b).2 * (aL * dL - bL * cL) := by rw [hdet, mul_one]
        _ = aL * ((a - b).1 * cL + (a - b).2 * dL) - cL * ((a - b).1 * aL + (a - b).2 * bL) := by ring
        _ = 0 := by rw [h1, h2]; ring
  · rw [hA]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc (v.1 * dL - v.2 * bL) * aL + (v.2 * aL - v.1 * cL) * bL
          = v.1 * (aL * dL - bL * cL) := by ring
        _ = v.1 := by rw [hdet, mul_one]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc (v.1 * dL - v.2 * bL) * cL + (v.2 * aL - v.1 * cL) * dL
          = v.2 * (aL * dL - bL * cL) := by ring
        _ = v.2 := by rw [hdet, mul_one]

/-- Step 1 of the 2D Moser + Flux upgrade: kill the action integral for all `t ∈ ℝ`
by composing with a compactly supported vertical shear. -/
private lemma action_killing_isotopy {γ : ℝ → ℝ × ℝ}
    (hγ_sm : ContDiff ℝ ∞ γ)
    (hγ_per : ∀ t, γ (t + 1) = γ t + (1, 0))
    (hint : ∫ t in (0 : ℝ)..1, (γ t).2 * deriv (fun s => (γ s).1) t = 0)
    (I : Moser.PeriodicIsotopy γ) :
    ∃ (φt : ℝ × (ℝ × ℝ) → ℝ × ℝ) (R₁ : ℝ),
      0 < R₁ ∧ ContDiff ℝ ∞ φt ∧
      (∀ x, φt (0, x) = x) ∧
      (∀ t q p, φt (t, (q + 1, p)) = φt (t, (q, p)) + (1, 0)) ∧
      (∀ t q p, R₁ - 1 ≤ |p| → φt (t, (q, p)) = (q, p)) ∧
      (fun x => φt (1, x)) '' {x : ℝ × ℝ | x.2 = 0} = range γ ∧
      (∀ t, ∫ q in (0 : ℝ)..1, (φt (t, (q, 0))).2 * Moser.px (fun y => (φt (t, y)).1) (q, 0) = 0) ∧
      (∀ t, Function.Bijective (fun x => φt (t, x))) ∧
      (∀ t x, Moser.det2 (fderiv ℝ (fun y => φt (t, y)) x) ≠ 0) := by
  -- Step 1: Time-reparametrize I.Φinv and apply vertical shear to kill the action for ALL t ∈ ℝ!
  let φ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tx => I.Φinv (Moser.smoothStep tx.1, tx.2)
  let φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tx => I.Φ (Moser.smoothStep tx.1, tx.2)
  have hφ_sm : ContDiff ℝ ∞ φ := I.hΦinv_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hφinv_sm : ContDiff ℝ ∞ φinv := I.hΦ_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hφ_0 : ∀ x, φ (0, x) = x := fun x => by
    dsimp [φ]; rw [Moser.smoothStep_zero_of_le le_rfl]
    have := I.hleft 0 x; rwa [I.hΦ_0] at this
  have hφ_per : ∀ t q p, φ (t, (q + 1, p)) = φ (t, (q, p)) + (1, 0) := fun t q p => I.hper_inv _ q p
  have hφ_supp : ∀ t q p, I.R ≤ |p| → φ (t, (q, p)) = (q, p) := fun t q p hp => I.hsupp_inv _ q p hp
  let a : ℝ → ℝ := fun t => ∫ q in (0 : ℝ)..1, (φ (t, (q, 0))).2 * Moser.px (fun y => (φ (t, y)).1) (q, 0)
  have ha_sm : ContDiff ℝ ∞ a := by
    have hg : ContDiff ℝ ∞ (fun tq : ℝ × ℝ => (φ (tq.1, (tq.2, 0))).2 * fderiv ℝ (fun tx : ℝ × (ℝ × ℝ) => (φ tx).1) (tq.1, (tq.2, 0)) (0, (1, 0))) := by
      have h1 : ContDiff ℝ ∞ (fun tq : ℝ × ℝ => (φ (tq.1, (tq.2, 0))).2) :=
        hφ_sm.snd.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
      have h2 : ContDiff ℝ ∞ (fun tq : ℝ × ℝ => fderiv ℝ (fun tx : ℝ × (ℝ × ℝ) => (φ tx).1) (tq.1, (tq.2, 0)) (0, (1, 0))) :=
        ((hφ_sm.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
          (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
      exact h1.mul h2
    have heq : a = fun t => ∫ q in (0 : ℝ)..1, (φ (t, (q, 0))).2 * fderiv ℝ (fun tx : ℝ × (ℝ × ℝ) => (φ tx).1) (t, (q, 0)) (0, (1, 0)) :=
      funext fun t => intervalIntegral.integral_congr fun q _ => by
        congr 1
        have hd := (hφ_sm.fst.differentiable (by simp) (t, (q, 0))).hasFDerivAt.comp (q, 0)
          ((hasFDerivAt_const t (q, 0)).prodMk (hasFDerivAt_id (q, 0)))
        exact congrArg (fun L => L (1, 0)) hd.fderiv
    rw [heq]; exact Moser.contDiff_intervalIntegral_param hg 0 1
  have ha_0 : a 0 = 0 := by
    dsimp [a]; simp_rw [hφ_0]; simp
  have ha_1 : a 1 = 0 := by
    let s : ℝ → ℝ := fun u => (I.Φ (1, γ u)).1
    have hs_eq : ∀ u, φ (1, (s u, 0)) = γ u := fun u => by
      have h2 : (I.Φ (1, γ u)).2 = 0 := by
        have hm : I.Φ (1, γ u) ∈ (fun x => I.Φ (1, x)) '' range γ := ⟨γ u, ⟨u, rfl⟩, rfl⟩
        rw [I.hend] at hm; exact hm
      dsimp [φ, s]; rw [Moser.smoothStep_one_of_ge le_rfl]
      have he : ((I.Φ (1, γ u)).1, (0 : ℝ)) = I.Φ (1, γ u) := Prod.ext rfl h2.symm
      rw [he, I.hleft]
    have hs_sm : ContDiff ℝ ∞ s := (I.hΦ_sm.comp (contDiff_const.prodMk hγ_sm)).fst
    have hs_per : ∀ u, s (u + 1) = s u + 1 := fun u => by
      dsimp [s]; rw [hγ_per]
      have := I.hper 1 (γ u).1 (γ u).2
      have hsp : ((γ u).1 + 1, (γ u).2) = γ u + (1, 0) := Prod.ext rfl (add_zero _).symm
      rw [hsp] at this; exact congrArg Prod.fst this
    let g : ℝ → ℝ := fun q => (φ (1, (q, 0))).2 * Moser.px (fun y => (φ (1, y)).1) (q, 0)
    have hg_cont : Continuous g := by
      have hf1 : ContDiff ℝ ∞ (fun y => φ (1, y)) := hφ_sm.comp (contDiff_const.prodMk contDiff_id)
      exact (hf1.snd.mul (Moser.px_contDiff hf1.fst)).continuous.comp (continuous_id.prodMk continuous_const)
    have hg_per : Function.Periodic g 1 := fun q => by
      dsimp [g]
      have h2 : (φ (1, (q + 1, 0))).2 = (φ (1, (q, 0))).2 := by simpa using congrArg Prod.snd (hφ_per 1 q 0)
      have hpx : Moser.px (fun y => (φ (1, y)).1) (q + 1, 0) = Moser.px (fun y => (φ (1, y)).1) (q, 0) := by
        have hf1 : ContDiff ℝ ∞ (fun y => (φ (1, y)).1) := (hφ_sm.comp (contDiff_const.prodMk contDiff_id)).fst
        have heq : (fun u => (φ (1, (u + 1, 0))).1) = fun u => (φ (1, (u, 0))).1 + 1 := funext fun u => by
          simpa using congrArg Prod.fst (hφ_per 1 u 0)
        have h1 := (Moser.hasDerivAt_px hf1 (q + 1) 0).comp q ((hasDerivAt_id q).add_const 1)
        have h2' := (Moser.hasDerivAt_px hf1 q 0).add_const 1
        rw [show (fun u => (φ (1, (u, 0))).1 + 1) = (fun u => (φ (1, (u + 1, 0))).1) from heq.symm] at h2'
        simpa [Function.comp_def] using h1.unique h2'
      rw [h2, hpx]
    have hcomp_eq : ∀ u, g (s u) * deriv s u = (γ u).2 * deriv (fun r => (γ r).1) u := fun u => by
      dsimp [g]; rw [hs_eq u]
      have hf1 : ContDiff ℝ ∞ (fun y => (φ (1, y)).1) := (hφ_sm.comp (contDiff_const.prodMk contDiff_id)).fst
      have hd1 := (Moser.hasDerivAt_px hf1 (s u) 0).comp u ((hs_sm.differentiable (by simp) u).hasDerivAt)
      have heq : ((fun r => (φ (1, (r, 0))).1) ∘ s) = fun r => (γ r).1 := funext fun r => congrArg Prod.fst (hs_eq r)
      rw [heq] at hd1; rw [hd1.deriv]; ring
    have hshift_int : ∫ q in s 0..s 0 + 1, g q = ∫ q in (0 : ℝ)..1, g q := by
      have := hg_per.intervalIntegral_add_eq (s 0) 0; simpa using this
    have hchg := intervalIntegral.integral_comp_mul_deriv
      (f := s) (f' := deriv s) (g := g) (a := 0) (b := 1)
      (fun u _ => (hs_sm.differentiable (by simp) u).hasDerivAt)
      (hs_sm.continuous_deriv (by norm_num)).continuousOn hg_cont
    rw [show (1 : ℝ) = 0 + 1 by ring, hs_per 0, hshift_int] at hchg
    change ∫ q in (0 : ℝ)..1, g q = 0
    rw [← hchg, zero_add]
    have hcongr : ∫ u in (0 : ℝ)..1, (g ∘ s) u * deriv s u = ∫ u in (0 : ℝ)..1, (γ u).2 * deriv (fun r => (γ r).1) u :=
      intervalIntegral.integral_congr fun u _ => by simpa only [Function.comp_apply] using hcomp_eq u
    rw [hcongr]; exact hint
  have ha_const_0 : ∀ t, t ≤ 0 → a t = 0 := fun t ht => by
    have : ∀ q p, φ (t, (q, p)) = (q, p) := fun q p => by
      dsimp [φ]; rw [Moser.smoothStep_zero_of_le ht]; have := I.hleft 0 (q, p); rwa [I.hΦ_0] at this
    dsimp [a]; simp_rw [this]; simp
  have ha_const_1 : ∀ t, 1 ≤ t → a t = 0 := fun t ht => by
    have hfeq : (fun y => φ (t, y)) = fun y => φ (1, y) := funext fun y => by
      dsimp [φ]; rw [Moser.smoothStep_one_of_ge ht, Moser.smoothStep_one_of_ge le_rfl]
    change ∫ q in (0 : ℝ)..1, (φ (t, (q, 0))).2 * Moser.px (fun y => (φ (t, y)).1) (q, 0) = 0
    have hpt : ∀ q, (φ (t, (q, 0))).2 * Moser.px (fun y => (φ (t, y)).1) (q, 0) =
        (φ (1, (q, 0))).2 * Moser.px (fun y => (φ (1, y)).1) (q, 0) := fun q => by
      have h1 : φ (t, (q, 0)) = φ (1, (q, 0)) := congrFun hfeq (q, 0)
      have h2 : (fun y => (φ (t, y)).1) = fun y => (φ (1, y)).1 := funext fun y => congrArg Prod.fst (congrFun hfeq y)
      rw [h1, h2]
    simp_rw [hpt]; exact ha_1
  obtain ⟨Ma0, hMa0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) ha_sm.continuous.continuousOn
  set Ma : ℝ := max Ma0 0 + 1
  have hMa_pos : 0 < Ma := by positivity
  have hMa_bd : ∀ t, |a t| ≤ Ma := fun t => by
    by_cases h0 : t ≤ 0
    · rw [ha_const_0 t h0, abs_zero]; linarith
    · by_cases h1 : 1 ≤ t
      · rw [ha_const_1 t h1, abs_zero]; linarith
      · exact le_trans (by simpa [Real.norm_eq_abs] using hMa0 t ⟨by linarith, by linarith⟩) (by linarith [le_max_left Ma0 0])
  obtain ⟨Cs, hCs_pos, hCs_bd⟩ := exists_deriv_smoothStep_bound
  set Rp : ℝ := I.R + Ma + 2
  set δp : ℝ := 2 * Cs * (Ma + 1)
  have hδp_pos : 0 < δp := by positivity
  let χ : ℝ → ℝ := Moser.smoothPlateau (-Rp) Rp δp
  have hχ_sm : ContDiff ℝ ∞ χ := Moser.smoothPlateau_contDiff (-Rp) Rp δp
  have hχ_one : ∀ p, |p| ≤ Rp → χ p = 1 := fun p hp => Moser.smoothPlateau_one hδp_pos (abs_le.mp hp).1 (abs_le.mp hp).2
  have hχ_zero : ∀ p, Rp + δp ≤ |p| → χ p = 0 := fun p hp => by
    rcases le_abs.mp hp with h | h
    · exact Moser.smoothPlateau_zero_right hδp_pos h
    · exact Moser.smoothPlateau_zero_left hδp_pos (by linarith)
  have hχ_Icc : ∀ p, χ p ∈ Icc (0 : ℝ) 1 := fun p => by
    have h1 := Moser.smoothStep_mem_Icc ((p - (-Rp - δp)) / δp)
    have h2 := Moser.smoothStep_mem_Icc ((p - Rp) / δp)
    exact ⟨mul_nonneg h1.1 (sub_nonneg.mpr h2.2),
      mul_le_one₀ h1.2 (sub_nonneg.mpr h2.2) (by linarith [h2.1])⟩
  have hχ'_bd : ∀ p, |deriv χ p| ≤ 2 * Cs / δp := fun p => by
    have hd1 : HasDerivAt (fun u => Moser.smoothStep ((u - (-Rp - δp)) / δp))
        (deriv Moser.smoothStep ((p - (-Rp - δp)) / δp) * (1 / δp)) p :=
      (Moser.smoothStep_contDiff.differentiable (by simp) ((p - (-Rp - δp)) / δp)).hasDerivAt.comp p (((hasDerivAt_id p).sub_const _).div_const _)
    have hd2 : HasDerivAt (fun u => 1 - Moser.smoothStep ((u - Rp) / δp))
        (-(deriv Moser.smoothStep ((p - Rp) / δp) * (1 / δp))) p :=
      ((hasDerivAt_const p 1).sub ((Moser.smoothStep_contDiff.differentiable (by simp) ((p - Rp) / δp)).hasDerivAt.comp p (((hasDerivAt_id p).sub_const _).div_const _))).congr_deriv (by ring)
    have hprod := (hd1.mul hd2).deriv
    change deriv χ p = _ at hprod; rw [hprod]
    have hm1 := Moser.smoothStep_mem_Icc ((p - (-Rp - δp)) / δp)
    have hm2 := Moser.smoothStep_mem_Icc ((p - Rp) / δp)
    have hb1 := hCs_bd ((p - (-Rp - δp)) / δp)
    have hb2 := hCs_bd ((p - Rp) / δp)
    have h1m : |1 - Moser.smoothStep ((p - Rp) / δp)| ≤ 1 := abs_le.mpr ⟨by linarith [hm2.2], by linarith [hm2.1]⟩
    have hm1' : |Moser.smoothStep ((p - (-Rp - δp)) / δp)| ≤ 1 := abs_le.mpr ⟨by linarith [hm1.1], hm1.2⟩
    calc |deriv Moser.smoothStep ((p - (-Rp - δp)) / δp) * (1 / δp) * (1 - Moser.smoothStep ((p - Rp) / δp)) +
          Moser.smoothStep ((p - (-Rp - δp)) / δp) * -(deriv Moser.smoothStep ((p - Rp) / δp) * (1 / δp))|
        ≤ |deriv Moser.smoothStep ((p - (-Rp - δp)) / δp) * (1 / δp) * (1 - Moser.smoothStep ((p - Rp) / δp))| +
          |Moser.smoothStep ((p - (-Rp - δp)) / δp) * -(deriv Moser.smoothStep ((p - Rp) / δp) * (1 / δp))| := abs_add_le _ _
      _ = |deriv Moser.smoothStep ((p - (-Rp - δp)) / δp)| * (1 / δp) * |1 - Moser.smoothStep ((p - Rp) / δp)| +
          |Moser.smoothStep ((p - (-Rp - δp)) / δp)| * (|deriv Moser.smoothStep ((p - Rp) / δp)| * (1 / δp)) := by
            simp only [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hδp_pos)]
      _ ≤ Cs * (1 / δp) * 1 + 1 * (Cs * (1 / δp)) := by gcongr
      _ = 2 * Cs / δp := by ring
  let ψs : ℝ × ℝ → ℝ := fun tp => tp.2 - a tp.1 * χ tp.2
  have hψs_sm : ContDiff ℝ ∞ ψs := contDiff_snd.sub ((ha_sm.comp contDiff_fst).mul (hχ_sm.comp contDiff_snd))
  have hψs_dp : ∀ t p, 0 < deriv (fun y => ψs (t, y)) p := fun t p => by
    have hd : HasDerivAt (fun y => ψs (t, y)) (1 - a t * deriv χ p) p :=
      (hasDerivAt_id p).sub ((hχ_sm.differentiable (by simp) p).hasDerivAt.const_mul (a t))
    rw [hd.deriv]
    have hbd : |a t * deriv χ p| < 1 := by
      rw [abs_mul]
      calc |a t| * |deriv χ p| ≤ Ma * (2 * Cs / δp) := by gcongr; exact hMa_bd t; exact hχ'_bd p
        _ = Ma / (Ma + 1) := by dsimp [δp]; field_simp [ne_of_gt hCs_pos, ne_of_gt (show 0 < Ma + 1 by positivity)]
        _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith [(abs_lt.mp hbd).2]
  have hψs_strict : ∀ t, StrictMono (fun y => ψs (t, y)) := fun t => strictMono_of_deriv_pos (hψs_dp t)
  have hψs_id : ∀ t p, Rp + δp ≤ |p| → ψs (t, p) = p := fun t p hp => by simp [ψs, hχ_zero p hp]
  have hψs_surj : ∀ t, Function.Surjective (fun y => ψs (t, y)) := fun t y => by
    set L := -(max |y| (Rp + δp) + 1)
    set U := max |y| (Rp + δp) + 1
    have hL : ψs (t, L) ≤ y := by
      rw [hψs_id t L (by dsimp [L]; rw [abs_neg, abs_of_pos (by positivity)]; linarith [le_max_right |y| (Rp + δp)])]
      dsimp [L]; linarith [le_max_left |y| (Rp + δp), neg_abs_le y]
    have hU : y ≤ ψs (t, U) := by
      rw [hψs_id t U (by dsimp [U]; rw [abs_of_pos (by positivity)]; linarith [le_max_right |y| (Rp + δp)])]
      dsimp [U]; linarith [le_max_left |y| (Rp + δp), le_abs_self y]
    obtain ⟨p, _, hp⟩ := intermediate_value_Icc (show L ≤ U by dsimp [L, U]; linarith [le_max_right |y| (Rp + δp), show 0 ≤ Rp + δp by dsimp [Rp]; linarith [I.hR, hMa_pos, hδp_pos]])
      (hψs_sm.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn ⟨hL, hU⟩
    exact ⟨p, hp⟩
  let φt : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tx => ((φ tx).1, (φ tx).2 - a tx.1 * χ tx.2.2)
  have hφt_sm : ContDiff ℝ ∞ φt := hφ_sm.fst.prodMk (hφ_sm.snd.sub ((ha_sm.comp contDiff_fst).mul (hχ_sm.comp (contDiff_snd.comp contDiff_snd))))
  have hφt_0 : ∀ x, φt (0, x) = x := fun x => by simp [φt, hφ_0, ha_0]
  have hφt_per : ∀ t q p, φt (t, (q + 1, p)) = φt (t, (q, p)) + (1, 0) := fun t q p => by
    have h := hφ_per t q p
    refine Prod.ext ?_ ?_
    · change (φ (t, (q + 1, p))).1 = (φ (t, (q, p))).1 + 1; exact congrArg Prod.fst h
    · change (φ (t, (q + 1, p))).2 - a t * χ p = (φ (t, (q, p))).2 - a t * χ p + 0
      have hs := congrArg Prod.snd h; dsimp only [Prod.snd_add] at hs; linarith
  set R₁ : ℝ := Rp + δp + 1
  have hR₁_pos : 0 < R₁ := by dsimp [R₁, Rp]; linarith [I.hR, hMa_pos, hδp_pos]
  have hφt_supp : ∀ t q p, R₁ - 1 ≤ |p| → φt (t, (q, p)) = (q, p) := fun t q p hp => by
    have hR : I.R ≤ |p| := by dsimp [R₁, Rp] at *; linarith [hMa_pos, hδp_pos]
    have hχ0 : χ p = 0 := hχ_zero p (by dsimp [R₁] at hp; linarith)
    dsimp [φt]; rw [hφ_supp t q p hR, hχ0]; simp
  have hφt_end : (fun x => φt (1, x)) '' {x : ℝ × ℝ | x.2 = 0} = range γ := by
    have h0 : ∀ q, φt (1, (q, 0)) = φ (1, (q, 0)) := fun q => by simp [φt, ha_1]
    ext y; constructor
    · rintro ⟨⟨q, p⟩, hp, rfl⟩
      subst hp
      change φt (1, (q, 0)) ∈ range γ; rw [h0]
      have hm : I.Φinv (1, (q, 0)) ∈ range γ := by
        have h1 : (q, (0 : ℝ)) ∈ (fun x => I.Φ (1, x)) '' range γ := by rw [I.hend]; rfl
        rcases h1 with ⟨z, hz, hze⟩; have := congrArg (fun w => I.Φinv (1, w)) hze; rw [I.hleft] at this; exact this ▸ hz
      simpa [φ, Moser.smoothStep_one_of_ge le_rfl] using hm
    · intro hy
      refine ⟨I.Φ (1, y), ?_, ?_⟩
      · have hm : I.Φ (1, y) ∈ (fun x => I.Φ (1, x)) '' range γ := ⟨y, hy, rfl⟩
        rw [I.hend] at hm; exact hm
      · have h2 : (I.Φ (1, y)).2 = 0 := by
          have hm : I.Φ (1, y) ∈ (fun x => I.Φ (1, x)) '' range γ := ⟨y, hy, rfl⟩
          rw [I.hend] at hm; exact hm
        have he : I.Φ (1, y) = ((I.Φ (1, y)).1, (0 : ℝ)) := Prod.ext rfl h2
        change φt (1, I.Φ (1, y)) = y
        rw [he, h0, ← he]; dsimp [φ]; rw [Moser.smoothStep_one_of_ge le_rfl, I.hleft]
  -- Exactness of φt (t, ·) on y = 0 for ALL t!
  have hφt_exact : ∀ t, ∫ q in (0 : ℝ)..1, (φt (t, (q, 0))).2 * Moser.px (fun y => (φt (t, y)).1) (q, 0) = 0 := fun t => by
    have hχ0 : χ 0 = 1 := hχ_one 0 (by rw [abs_zero]; dsimp [Rp]; linarith [I.hR, hMa_pos])
    have hf1 : ContDiff ℝ ∞ (fun y => (φ (t, y)).1) := (hφ_sm.comp (contDiff_const.prodMk contDiff_id)).fst
    have heq : (fun q => (φt (t, (q, 0))).2 * Moser.px (fun y => (φt (t, y)).1) (q, 0)) =
        fun q => (φ (t, (q, 0))).2 * Moser.px (fun y => (φ (t, y)).1) (q, 0) - a t * Moser.px (fun y => (φ (t, y)).1) (q, 0) :=
      funext fun q => by dsimp [φt]; rw [hχ0, mul_one]; ring
    rw [heq, intervalIntegral.integral_sub
      (f := fun q => (φ (t, (q, 0))).2 * Moser.px (fun y => (φ (t, y)).1) (q, 0))
      (g := fun q => a t * Moser.px (fun y => (φ (t, y)).1) (q, 0))
      (((hφ_sm.comp (contDiff_const.prodMk contDiff_id)).snd.mul (Moser.px_contDiff hf1)).continuous.comp (continuous_id.prodMk continuous_const) |>.intervalIntegrable 0 1)
      (((Moser.px_contDiff hf1).continuous.comp (continuous_id.prodMk continuous_const)).const_mul (a t) |>.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => Moser.hasDerivAt_px hf1 q 0)
        (((Moser.px_contDiff hf1).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)]
    have hdiff1 : (φ (t, (1, 0))).1 - (φ (t, (0, 0))).1 = 1 := by
      have := congrArg Prod.fst (hφ_per t 0 0); simp at this; linarith
    rw [hdiff1, mul_one]; exact sub_self _
  -- Step 1b: Exact 3-region partition bijection + smooth global inverse φtinv + det2 D φt > 0!
  have hφ_in : ∀ t q p, |p| ≤ Rp → |(φ (t, (q, p))).2| ≤ Rp := fun t q p hp => by
    by_contra hgt; push Not at hgt
    have hR : I.R ≤ |(φ (t, (q, p))).2| := by dsimp [Rp] at hgt; linarith
    have hfix := I.hsupp (Moser.smoothStep t) (φ (t, (q, p))).1 (φ (t, (q, p))).2 hR
    dsimp [φ] at hfix; rw [Prod.mk.eta, I.hright] at hfix
    have : |(φ (t, (q, p))).2| = |p| := congrArg (fun w : ℝ × ℝ => |w.2|) hfix.symm
    linarith
  have hφ_out : ∀ t q p, Rp < |p| → φ (t, (q, p)) = (q, p) := fun t q p hp =>
    hφ_supp t q p (by dsimp [Rp] at hp; linarith)
  have hψs_gt : ∀ t p, Rp < p → Rp - a t < ψs (t, p) := fun t p hp => by
    have hRp_pos : 0 < Rp := by dsimp [Rp]; linarith [I.hR, hMa_pos]
    have h0 : ψs (t, Rp) = Rp - a t := by dsimp [ψs]; rw [hχ_one Rp (by rw [abs_of_pos hRp_pos])]; ring
    rw [← h0]; exact hψs_strict t hp
  have hψs_lt : ∀ t p, p < -Rp → ψs (t, p) < -Rp - a t := fun t p hp => by
    have hRp_pos : 0 < Rp := by dsimp [Rp]; linarith [I.hR, hMa_pos]
    have h0 : ψs (t, -Rp) = -Rp - a t := by dsimp [ψs]; rw [hχ_one (-Rp) (by rw [abs_neg, abs_of_pos hRp_pos])]; ring
    rw [← h0]; exact hψs_strict t hp
  have hφt_region : ∀ t q p,
      (|p| ≤ Rp → φt (t, (q, p)) = ((φ (t, (q, p))).1, (φ (t, (q, p))).2 - a t)) ∧
      (Rp < |p| → φt (t, (q, p)) = (q, ψs (t, p))) := fun t q p =>
    ⟨fun hp => by dsimp [φt]; rw [hχ_one p hp, mul_one],
     fun hp => by dsimp [φt, ψs]; rw [hφ_out t q p hp]⟩
  have hφt_bij : ∀ t, Function.Bijective (fun x => φt (t, x)) := fun t => by
    have hRp_pos : 0 < Rp := by dsimp [Rp]; linarith [I.hR, hMa_pos]
    have hreg_y : ∀ q p,
        (|p| ≤ Rp → |(φt (t, (q, p))).2 + a t| ≤ Rp) ∧
        (Rp < p → Rp < (φt (t, (q, p))).2 + a t) ∧
        (p < -Rp → (φt (t, (q, p))).2 + a t < -Rp) := fun q p =>
      ⟨fun hp => by rw [(hφt_region t q p).1 hp]; simp; exact hφ_in t q p hp,
       fun hp => by rw [(hφt_region t q p).2 (lt_of_lt_of_le hp (le_abs_self p))]; dsimp; linarith [hψs_gt t p hp],
       fun hp => by rw [(hφt_region t q p).2 (by rw [abs_of_neg (by linarith [hRp_pos])]; linarith)]; dsimp; linarith [hψs_lt t p hp]⟩
    constructor
    · rintro ⟨q₁, p₁⟩ ⟨q₂, p₂⟩ heq
      by_cases h1 : |p₁| ≤ Rp
      · by_cases h2 : |p₂| ≤ Rp
        · have e1 := (hφt_region t q₁ p₁).1 h1; have e2 := (hφt_region t q₂ p₂).1 h2
          dsimp only at heq; rw [e1, e2] at heq
          have heq' : φ (t, (q₁, p₁)) = φ (t, (q₂, p₂)) := by
            rcases Prod.mk.inj heq with ⟨hf, hs⟩
            exact Prod.ext hf (sub_left_inj.mp hs)
          have := congrArg (fun w => φinv (t, w)) heq'
          simpa [φ, φinv, I.hright] using this
        · exfalso; push Not at h2
          have hy1 := (hreg_y q₁ p₁).1 h1
          have hy2 := congrArg (fun w : ℝ × ℝ => w.2 + a t) heq
          rcases lt_abs.mp h2 with hp | hp
          · linarith [(hreg_y q₂ p₂).2.1 hp, (abs_le.mp hy1).2]
          · linarith [(hreg_y q₂ p₂).2.2 (by linarith), (abs_le.mp hy1).1]
      · push Not at h1
        by_cases h2 : |p₂| ≤ Rp
        · exfalso; have hy2 := (hreg_y q₂ p₂).1 h2
          have hy1 := congrArg (fun w : ℝ × ℝ => w.2 + a t) heq
          rcases lt_abs.mp h1 with hp | hp
          · linarith [(hreg_y q₁ p₁).2.1 hp, (abs_le.mp hy2).2]
          · linarith [(hreg_y q₁ p₁).2.2 (by linarith), (abs_le.mp hy2).1]
        · push Not at h2
          dsimp only at heq; rw [(hφt_region t q₁ p₁).2 h1, (hφt_region t q₂ p₂).2 h2] at heq
          rcases Prod.mk.inj heq with ⟨hf, hs⟩
          exact Prod.ext hf ((hψs_strict t).injective hs)
    · rintro ⟨u, v⟩
      by_cases hv : |v + a t| ≤ Rp
      · set z := φinv (t, (u, v + a t))
        have hz_in : |z.2| ≤ Rp := by
          by_contra hgt; push Not at hgt
          have hfix := hφ_out t z.1 z.2 hgt
          rw [show φ (t, z) = (u, v + a t) by dsimp [z, φ, φinv]; exact I.hleft _ _] at hfix
          have := congrArg (fun w : ℝ × ℝ => |w.2|) hfix; simp at this; linarith
        refine ⟨z, ?_⟩
        change φt (t, (z.1, z.2)) = (u, v)
        rw [(hφt_region t z.1 z.2).1 hz_in]
        have : φ (t, z) = (u, v + a t) := by dsimp [z, φ, φinv]; exact I.hleft _ _
        rw [this]; exact Prod.ext rfl (by ring)
      · push Not at hv
        obtain ⟨p, hp⟩ := hψs_surj t v
        have hp_val : ψs (t, p) = v := hp
        have hp_out : Rp < |p| := by
          by_contra hle; push Not at hle
          rcases lt_abs.mp hv with h | h
          · have : ψs (t, p) ≤ ψs (t, Rp) := (hψs_strict t).monotone (abs_le.mp hle).2
            rw [hp_val] at this
            have hr : ψs (t, Rp) = Rp - a t := by dsimp [ψs]; rw [hχ_one Rp (by rw [abs_of_pos hRp_pos])]; ring
            linarith
          · have : ψs (t, -Rp) ≤ ψs (t, p) := (hψs_strict t).monotone (abs_le.mp hle).1
            rw [hp_val] at this
            have hr : ψs (t, -Rp) = -Rp - a t := by dsimp [ψs]; rw [hχ_one (-Rp) (by rw [abs_neg, abs_of_pos hRp_pos])]; ring
            linarith
        exact ⟨(u, p), by change φt (t, (u, p)) = (u, v); rw [(hφt_region t u p).2 hp_out, hp_val]⟩
  have hdet_φt_ne : ∀ t x, Moser.det2 (fderiv ℝ (fun y => φt (t, y)) x) ≠ 0 := fun t ⟨q, p⟩ => by
    by_cases hp : |p| < Rp
    · have hev : (fun y => φt (t, y)) =ᶠ[𝓝 (q, p)] fun y => φ (t, y) - (0, a t) := by
        filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hp)] with y hy
        have h1 := (hφt_region t y.1 y.2).1 (le_of_lt hy)
        change φt (t, y) = _ at h1
        rw [h1]; exact Prod.ext (sub_zero _).symm rfl
      rw [hev.fderiv_eq, fderiv_sub_const]
      have hcomp : (fderiv ℝ (fun y => φinv (t, y)) (φ (t, (q, p)))).comp (fderiv ℝ (fun y => φ (t, y)) (q, p)) =
          ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        have hφinv_t : ContDiff ℝ ∞ (fun y : ℝ × ℝ => φinv (t, y)) := hφinv_sm.comp (contDiff_const.prodMk contDiff_id)
        have hφ_t : ContDiff ℝ ∞ (fun y : ℝ × ℝ => φ (t, y)) := hφ_sm.comp (contDiff_const.prodMk contDiff_id)
        have h1 := (hφinv_t.differentiable (by simp) (φ (t, (q, p)))).hasFDerivAt
        have h2 := (hφ_t.differentiable (by simp) (q, p)).hasFDerivAt
        have hc := (h1.comp (q, p) h2).fderiv
        change fderiv ℝ (fun y => φinv (t, φ (t, y))) (q, p) = _ at hc
        rw [show (fun y => φinv (t, φ (t, y))) = id from funext fun y => I.hright _ _, fderiv_id] at hc
        exact hc.symm
      have hd := congrArg Moser.det2 hcomp
      rw [Moser.det2_comp, Moser.det2_id] at hd
      intro h0; rw [h0, mul_zero] at hd; norm_num at hd
    · push Not at hp
      have hI : I.R < |p| := by dsimp [Rp] at hp; linarith
      have hev : (fun y => φt (t, y)) =ᶠ[𝓝 (q, p)] fun y => (y.1, ψs (t, y.2)) := by
        filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hI)] with y hy
        dsimp [φt, ψs]; rw [hφ_supp t y.1 y.2 (le_of_lt hy)]
      rw [hev.fderiv_eq]
      have hd2 : HasFDerivAt (fun y : ℝ × ℝ => ψs (t, y.2))
          (deriv (fun u => ψs (t, u)) p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) := by
        have h1 : HasDerivAt (fun u : ℝ => ψs (t, u)) (deriv (fun u => ψs (t, u)) p) p :=
          ((hψs_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p).hasDerivAt
        exact h1.comp_hasFDerivAt (q, p) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hd : HasFDerivAt (fun y : ℝ × ℝ => (y.1, ψs (t, y.2)))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv (fun u => ψs (t, u)) p • ContinuousLinearMap.snd ℝ ℝ ℝ)) (q, p) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk hd2
      rw [hd.fderiv]; simpa [Moser.det2] using ne_of_gt (hψs_dp t p)
  exact ⟨φt, R₁, hR₁_pos, hφt_sm, hφt_0, hφt_per, hφt_supp, hφt_end, hφt_exact, hφt_bij, hdet_φt_ne⟩

/-- **Exact 2D Moser + Flux Upgrade**: given any exact smooth `1`-periodic curve `γ` and
a compactly supported `1`-periodic smooth isotopy `I : Moser.PeriodicIsotopy γ`, produce a
compactly supported `1`-periodic **Hamiltonian isotopy** `(H, Ψ, Ψinv)` carrying `range γ` to `ℝ × {0}`! -/
theorem hamiltonian_isotopy_of_smooth_isotopy {γ : ℝ → ℝ × ℝ}
    (hγ_sm : ContDiff ℝ ∞ γ)
    (hγ_per : ∀ t, γ (t + 1) = γ t + (1, 0))
    (hint : ∫ t in (0 : ℝ)..1, (γ t).2 * deriv (fun s => (γ s).1) t = 0)
    (I : Moser.PeriodicIsotopy γ) :
    ∃ (H : ℝ × (ℝ × ℝ) → ℝ) (Ψ Ψinv : ℝ × (ℝ × ℝ) → ℝ × ℝ) (R : ℝ),
      0 < R ∧ ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψinv ∧
      (∀ t q p, H (t, (q + 1, p)) = H (t, (q, p))) ∧
      (∀ t q p, R ≤ |p| → H (t, (q, p)) = 0) ∧
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t x, Ψinv (t, Ψ (t, x)) = x) ∧
      (∀ t x, Ψ (t, Ψinv (t, x)) = x) ∧
      (∀ t q p, Ψ (t, (q + 1, p)) = Ψ (t, (q, p)) + (1, 0)) ∧
      (∀ t q p, R ≤ |p| → Ψ (t, (q, p)) = (q, p)) ∧
      (∀ t x w,
        Moser.symp2 (deriv (fun s => Ψ (s, x)) t) w =
          -(fderiv ℝ (fun y => H (t, y)) (Ψ (t, x)) w)) ∧
      (fun x => Ψ (1, x)) '' range γ = {x : ℝ × ℝ | x.2 = 0} := by
  obtain ⟨φt, R₁, hR₁_pos, hφt_sm, hφt_0, hφt_per, hφt_supp, hφt_end, hφt_exact, hφt_bij, hdet_φt_ne⟩ :=
    action_killing_isotopy hγ_sm hγ_per hint I
  let J : ℝ × (ℝ × ℝ) → ℝ := fun tx => Moser.det2 (fderiv ℝ (fun y => φt (tx.1, y)) tx.2)
  have hJ_sm : ContDiff ℝ ∞ J := by
    have hL : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ (fun tx : ℝ × (ℝ × ℝ) => fderiv ℝ (fun y => φt (tx.1, y)) tx.2 v) := fun v => by
      have heq : (fun tx : ℝ × (ℝ × ℝ) => fderiv ℝ (fun y => φt (tx.1, y)) tx.2 v) =
          fun tx => fderiv ℝ φt tx (0, v) := funext fun ⟨t, x⟩ => by
        have hd := (hφt_sm.differentiable (by simp) (t, x)).hasFDerivAt.comp x
          ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
        exact congrArg (fun L => L v) hd.fderiv
      rw [heq]; exact (hφt_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ((hL (1, 0)).fst.mul (hL (0, 1)).snd).sub ((hL (0, 1)).fst.mul (hL (1, 0)).snd)
  have hJ_pos : ∀ tx, 0 < J tx := fun tx => by
    have h0 : J (0, tx.2) = 1 := by
      dsimp [J]; rw [show (fun y => φt (0, y)) = id from funext hφt_0, fderiv_id, Moser.det2_id]
    by_contra hle; push Not at hle
    have hlt : J tx < 0 := lt_of_le_of_ne hle (hdet_φt_ne tx.1 tx.2)
    have hc : Continuous (fun s : ℝ => J (s, tx.2)) := hJ_sm.continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨s, _, hs⟩ : ∃ s ∈ Icc (min 0 tx.1) (max 0 tx.1), J (s, tx.2) = 0 := by
      rcases le_or_gt 0 tx.1 with ht | ht
      · obtain ⟨s, hs, h0s⟩ := intermediate_value_Icc' ht hc.continuousOn ⟨hlt.le, by linarith⟩
        exact ⟨s, by rwa [min_eq_left ht, max_eq_right ht], h0s⟩
      · obtain ⟨s, hs, h0s⟩ := intermediate_value_Icc ht.le hc.continuousOn ⟨hlt.le, by linarith⟩
        exact ⟨s, by rwa [min_eq_right ht.le, max_eq_left ht.le], h0s⟩
    exact hdet_φt_ne s tx.2 hs
  -- Step 2: Explicit 3-line divergence solver (G, Hn, A, B, X) with ∂_q A + ∂_p B = -(J - 1)!
  let f : ℝ × (ℝ × ℝ) → ℝ := fun tx => J tx - 1
  have hf_sm : ContDiff ℝ ∞ f := hJ_sm.sub contDiff_const
  have hf_0 : ∀ x, f (0, x) = 0 := fun x => by
    dsimp [f, J]; rw [show (fun y => φt (0, y)) = id from funext hφt_0, fderiv_id, Moser.det2_id, sub_self]
  have hf_per : ∀ t q p, f (t, (q + 1, p)) = f (t, (q, p)) := fun t q p => by
    have hsh : fderiv ℝ (fun y => φt (t, y)) (q + 1, p) = fderiv ℝ (fun y => φt (t, y)) (q, p) := by
      have heq : (fun y : ℝ × ℝ => φt (t, (y.1 + 1, y.2))) = fun y => φt (t, y) + (1, 0) :=
        funext fun y => hφt_per t y.1 y.2
      have hφt_t : ContDiff ℝ ∞ (fun y : ℝ × ℝ => φt (t, y)) := hφt_sm.comp (contDiff_const.prodMk contDiff_id)
      have hd := (hφt_t.differentiable (by simp) ((q, p) + ((1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp (q, p)
        ((hasFDerivAt_id (q, p)).add_const ((1 : ℝ), (0 : ℝ)))
      have hf1 := hd.fderiv
      change fderiv ℝ (fun y : ℝ × ℝ => φt (t, y + (1, 0))) (q, p) = _ at hf1
      have heq' : (fun y : ℝ × ℝ => φt (t, y + (1, 0))) = fun y => φt (t, y) + (1, 0) :=
        funext fun ⟨y1, y2⟩ => by simpa [Prod.add_def] using hφt_per t y1 y2
      rw [heq', fderiv_add_const, ContinuousLinearMap.comp_id] at hf1
      have hpt : (q, p) + ((1 : ℝ), (0 : ℝ)) = (q + 1, p) := Prod.ext rfl (add_zero p)
      rw [hpt] at hf1
      exact hf1.symm
    dsimp [f, J]; rw [hsh]
  have hf_supp : ∀ t q p, R₁ ≤ |p| → f (t, (q, p)) = 0 := fun t q p hp => by
    have hR : R₁ - 1 < |p| := by linarith
    have hev : (fun y => φt (t, y)) =ᶠ[𝓝 (q, p)] id := by
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hR)] with y hy
      exact hφt_supp t y.1 y.2 (le_of_lt hy)
    dsimp [f, J]; rw [hev.fderiv_eq, fderiv_id, Moser.det2_id, sub_self]
  have hf_int_pos : ∀ t, ∫ q in (0 : ℝ)..1, ∫ p in (0 : ℝ)..R₁, f (t, (q, p)) = 0 := fun t => by
    have hst := integral_det2_strip (hφt_sm.comp (contDiff_const.prodMk contDiff_id)) (hφt_per t) 0 R₁
    have htop : ∫ q in (0 : ℝ)..1, (φt (t, (q, R₁))).2 * Moser.px (fun y => (φt (t, y)).1) (q, R₁) = R₁ := by
      have heq : ∀ q, (φt (t, (q, R₁))).2 * Moser.px (fun y => (φt (t, y)).1) (q, R₁) = R₁ := fun q => by
        have h1 : (φt (t, (q, R₁))).2 = R₁ := by rw [hφt_supp t q R₁ (by rw [abs_of_pos hR₁_pos]; linarith)]
        have h2 : Moser.px (fun y => (φt (t, y)).1) (q, R₁) = 1 := by
          have hid : (fun u => (φt (t, (u, R₁))).1) = id := funext fun u => by
            rw [hφt_supp t u R₁ (by rw [abs_of_pos hR₁_pos]; linarith)]; rfl
          have hd : HasDerivAt (fun u => (φt (t, (u, R₁))).1) 1 q := by rw [hid]; exact hasDerivAt_id q
          exact (Moser.hasDerivAt_px (hφt_sm.fst.comp (contDiff_const.prodMk contDiff_id)) q R₁).unique hd
        rw [h1, h2, mul_one]
      simp_rw [heq]; simp
    have hst' : ∫ q in (0 : ℝ)..1, ∫ p in (0 : ℝ)..R₁, J (t, (q, p)) = R₁ := by
      simpa only [Function.comp_def, id_eq, htop, hφt_exact t, sub_zero] using hst
    have hsplit : ∀ q, ∫ p in (0 : ℝ)..R₁, f (t, (q, p)) = (∫ p in (0 : ℝ)..R₁, J (t, (q, p))) - R₁ := fun q => by
      dsimp only [f]
      rw [intervalIntegral.integral_sub (f := fun p => J (t, (q, p))) (g := fun _ => (1 : ℝ))
        ((hJ_sm.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable 0 R₁)
        intervalIntegrable_const]; simp
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub (f := fun q => ∫ p in (0 : ℝ)..R₁, J (t, (q, p))) (g := fun _ => R₁)
      ((Moser.contDiff_intervalIntegral_param (f := fun x : ℝ × ℝ => J (t, x))
        (hJ_sm.comp (contDiff_const.prodMk contDiff_id)) 0 R₁).continuous.intervalIntegrable 0 1)
      intervalIntegrable_const, hst']; simp
  have hf_int_neg : ∀ t, ∫ q in (0 : ℝ)..1, ∫ p in (-R₁)..0, f (t, (q, p)) = 0 := fun t => by
    have hst := integral_det2_strip (hφt_sm.comp (contDiff_const.prodMk contDiff_id)) (hφt_per t) (-R₁) 0
    have hbot : ∫ q in (0 : ℝ)..1, (φt (t, (q, -R₁))).2 * Moser.px (fun y => (φt (t, y)).1) (q, -R₁) = -R₁ := by
      have heq : ∀ q, (φt (t, (q, -R₁))).2 * Moser.px (fun y => (φt (t, y)).1) (q, -R₁) = -R₁ := fun q => by
        have h1 : (φt (t, (q, -R₁))).2 = -R₁ := by rw [hφt_supp t q (-R₁) (by rw [abs_neg, abs_of_pos hR₁_pos]; linarith)]
        have h2 : Moser.px (fun y => (φt (t, y)).1) (q, -R₁) = 1 := by
          have hid : (fun u => (φt (t, (u, -R₁))).1) = id := funext fun u => by
            rw [hφt_supp t u (-R₁) (by rw [abs_neg, abs_of_pos hR₁_pos]; linarith)]; rfl
          have hd : HasDerivAt (fun u => (φt (t, (u, -R₁))).1) 1 q := by rw [hid]; exact hasDerivAt_id q
          exact (Moser.hasDerivAt_px (hφt_sm.fst.comp (contDiff_const.prodMk contDiff_id)) q (-R₁)).unique hd
        rw [h1, h2, mul_one]
      simp_rw [heq]; simp
    have hst' : ∫ q in (0 : ℝ)..1, ∫ p in (-R₁)..0, J (t, (q, p)) = R₁ := by
      simpa only [Function.comp_def, id_eq, hφt_exact t, hbot, zero_sub, neg_neg] using hst
    have hsplit : ∀ q, ∫ p in (-R₁)..0, f (t, (q, p)) = (∫ p in (-R₁)..0, J (t, (q, p))) - R₁ := fun q => by
      dsimp only [f]
      rw [intervalIntegral.integral_sub (f := fun p => J (t, (q, p))) (g := fun _ => (1 : ℝ))
        ((hJ_sm.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable (-R₁) 0)
        intervalIntegrable_const]; simp
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub (f := fun q => ∫ p in (-R₁)..0, J (t, (q, p))) (g := fun _ => R₁)
      ((Moser.contDiff_intervalIntegral_param (f := fun x : ℝ × ℝ => J (t, x))
        (hJ_sm.comp (contDiff_const.prodMk contDiff_id)) (-R₁) 0).continuous.intervalIntegrable 0 1)
      intervalIntegrable_const, hst']; simp
  let gp : ℝ × ℝ → ℝ := fun tq => ∫ p in (0 : ℝ)..R₁, f (tq.1, (tq.2, p))
  let gn : ℝ × ℝ → ℝ := fun tq => ∫ p in (-R₁)..0, f (tq.1, (tq.2, p))
  let G : ℝ × ℝ → ℝ := fun tq => ∫ u in (0 : ℝ)..tq.2, gp (tq.1, u)
  let Hn : ℝ × ℝ → ℝ := fun tq => ∫ u in (0 : ℝ)..tq.2, gn (tq.1, u)
  have hgp_sm : ContDiff ℝ ∞ gp :=
    contDiff_intervalIntegral_paramG (f := fun x : (ℝ × ℝ) × ℝ => f (x.1.1, (x.1.2, x.2)))
      (hf_sm.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))) 0 R₁
  have hgn_sm : ContDiff ℝ ∞ gn :=
    contDiff_intervalIntegral_paramG (f := fun x : (ℝ × ℝ) × ℝ => f (x.1.1, (x.1.2, x.2)))
      (hf_sm.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))) (-R₁) 0
  have hG_sm : ContDiff ℝ ∞ G := by
    simpa only [sub_zero] using contDiff_integral_from_const hgp_sm 0
  have hHn_sm : ContDiff ℝ ∞ Hn := by
    simpa only [sub_zero] using contDiff_integral_from_const hgn_sm 0
  have hG_per : ∀ t q, G (t, q + 1) = G (t, q) := fun t q =>
    periodic_integral_of_zero (hgp_sm.continuous.comp (continuous_const.prodMk continuous_id))
      (fun u => by dsimp [gp]; simp_rw [hf_per]) (hf_int_pos t) q
  have hHn_per : ∀ t q, Hn (t, q + 1) = Hn (t, q) := fun t q =>
    periodic_integral_of_zero (hgn_sm.continuous.comp (continuous_const.prodMk continuous_id))
      (fun u => by dsimp [gn]; simp_rw [hf_per]) (hf_int_neg t) q
  let bp : ℝ → ℝ := Moser.unitBump R₁ (R₁ + 1)
  let bn : ℝ → ℝ := Moser.unitBump (-(R₁ + 1)) (-R₁)
  let A : ℝ × (ℝ × ℝ) → ℝ := fun tx => -G (tx.1, tx.2.1) * bp tx.2.2 - Hn (tx.1, tx.2.1) * bn tx.2.2
  have hA_sm : ContDiff ℝ ∞ A :=
    ((hG_sm.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).neg.mul
      ((Moser.unitBump_contDiff _ _).comp (contDiff_snd.comp contDiff_snd))).sub
    ((hHn_sm.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
      ((Moser.unitBump_contDiff _ _).comp (contDiff_snd.comp contDiff_snd)))
  have hAx : ∀ t q p, Moser.px (fun x => A (t, x)) (q, p) = -gp (t, q) * bp p - gn (t, q) * bn p := fun t q p => by
    have hd1 : HasDerivAt (fun u => G (t, u)) (gp (t, q)) q :=
      intervalIntegral.integral_hasDerivAt_right
        ((hgp_sm.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 q)
        ((hgp_sm.continuous.comp (continuous_const.prodMk continuous_id)).stronglyMeasurableAtFilter _ _)
        (hgp_sm.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    have hd2 : HasDerivAt (fun u => Hn (t, u)) (gn (t, q)) q :=
      intervalIntegral.integral_hasDerivAt_right
        ((hgn_sm.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 q)
        ((hgn_sm.continuous.comp (continuous_const.prodMk continuous_id)).stronglyMeasurableAtFilter _ _)
        (hgn_sm.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    exact (Moser.hasDerivAt_px (hA_sm.comp (contDiff_const.prodMk contDiff_id)) q p).unique
      ((hd1.neg.mul_const (bp p)).sub (hd2.mul_const (bn p)))
  let B : ℝ × (ℝ × ℝ) → ℝ := fun tx => -∫ v in (0 : ℝ)..tx.2.2, (f (tx.1, (tx.2.1, v)) - gp (tx.1, tx.2.1) * bp v - gn (tx.1, tx.2.1) * bn v)
  have hdiv_g_sm : ContDiff ℝ ∞ (fun tp : (ℝ × (ℝ × ℝ)) => f (tp.1, (tp.2.1, tp.2.2)) - gp (tp.1, tp.2.1) * bp tp.2.2 - gn (tp.1, tp.2.1) * bn tp.2.2) :=
    (hf_sm.sub ((hgp_sm.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul ((Moser.unitBump_contDiff _ _).comp (contDiff_snd.comp contDiff_snd)))).sub
      ((hgn_sm.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul ((Moser.unitBump_contDiff _ _).comp (contDiff_snd.comp contDiff_snd)))
  have hB_sm : ContDiff ℝ ∞ B := by
    have heq : B = fun tx => -(tx.2.2 * ∫ θ in (0 : ℝ)..1,
        (f (tx.1, (tx.2.1, θ * tx.2.2)) - gp (tx.1, tx.2.1) * bp (θ * tx.2.2) - gn (tx.1, tx.2.1) * bn (θ * tx.2.2))) :=
      funext fun ⟨t, q, p⟩ => by
        dsimp [B]
        by_cases hp : p = 0
        · simp [hp]
        · have h := intervalIntegral.integral_comp_mul_right
            (f := fun v => f (t, (q, v)) - gp (t, q) * bp v - gn (t, q) * bn v) (a := 0) (b := 1) hp
          rw [zero_mul, one_mul, smul_eq_mul] at h
          rw [show ∫ v in (0 : ℝ)..p, (f (t, (q, v)) - gp (t, q) * bp v - gn (t, q) * bn v) =
              p * (p⁻¹ * ∫ v in (0 : ℝ)..p, (f (t, (q, v)) - gp (t, q) * bp v - gn (t, q) * bn v)) by field_simp [hp], ← h]
    rw [heq]
    let gB : (ℝ × (ℝ × ℝ)) × ℝ → ℝ := fun x =>
      f (x.1.1, (x.1.2.1, x.2 * x.1.2.2)) - gp (x.1.1, x.1.2.1) * bp (x.2 * x.1.2.2) - gn (x.1.1, x.1.2.1) * bn (x.2 * x.1.2.2)
    have hgB : ContDiff ℝ ∞ gB :=
      (hf_sm.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk (contDiff_snd.mul contDiff_fst.snd.snd)))).sub
        ((hgp_sm.comp (contDiff_fst.fst.prodMk contDiff_fst.snd.fst)).mul ((Moser.unitBump_contDiff _ _).comp (contDiff_snd.mul contDiff_fst.snd.snd))) |>.sub
        ((hgn_sm.comp (contDiff_fst.fst.prodMk contDiff_fst.snd.fst)).mul ((Moser.unitBump_contDiff _ _).comp (contDiff_snd.mul contDiff_fst.snd.snd)))
    exact ((contDiff_snd.comp contDiff_snd).mul (contDiff_intervalIntegral_paramG hgB 0 1)).neg
  have hB_supp : ∀ t q p, R₁ + 1 ≤ |p| → B (t, (q, p)) = 0 := fun t q p hp => by
    let h : ℝ → ℝ := fun v => f (t, (q, v)) - gp (t, q) * bp v - gn (t, q) * bn v
    have hh_c : Continuous h :=
      ((hf_sm.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).sub
        (continuous_const.mul (Moser.unitBump_contDiff _ _).continuous)).sub
        (continuous_const.mul (Moser.unitBump_contDiff _ _).continuous)
    have hbn0 : ∀ v, 0 ≤ v → bn v = 0 := fun v hv => Moser.unitBump_zero_right (by linarith) (by linarith)
    have hbp0 : ∀ v, v ≤ R₁ → bp v = 0 := fun v hv => Moser.unitBump_zero_left (by linarith) hv
    have hbp0' : ∀ v, R₁ + 1 ≤ v → bp v = 0 := fun v hv => Moser.unitBump_zero_right (by linarith) hv
    have hbn0' : ∀ v, v ≤ -(R₁ + 1) → bn v = 0 := fun v hv => Moser.unitBump_zero_left (by linarith) hv
    rcases le_abs.mp hp with hpos | hneg
    · have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hh_c.intervalIntegrable (μ := MeasureTheory.volume) 0 R₁)
        (hh_c.intervalIntegrable (μ := MeasureTheory.volume) R₁ (R₁ + 1))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hh_c.intervalIntegrable (μ := MeasureTheory.volume) 0 (R₁ + 1))
        (hh_c.intervalIntegrable (μ := MeasureTheory.volume) (R₁ + 1) p)
      have i1 : ∫ v in (0 : ℝ)..R₁, h v = gp (t, q) :=
        intervalIntegral.integral_congr fun v hv => by
          rw [uIcc_of_le hR₁_pos.le] at hv; rcases hv with ⟨hv1, hv2⟩; dsimp [h]; rw [hbp0 v hv2, hbn0 v hv1]; ring
      have i2 : ∫ v in R₁..R₁ + 1, h v = -gp (t, q) := by
        have heq : EqOn h (fun v => -gp (t, q) * bp v) (uIcc R₁ (R₁ + 1)) := fun v hv => by
          rw [uIcc_of_le (by linarith)] at hv; rcases hv with ⟨hv1, hv2⟩; dsimp [h]
          rw [hf_supp t q v (by rw [abs_of_nonneg (by linarith)]; linarith), hbn0 v (by linarith)]; ring
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, Moser.unitBump_integral_eq_one (by linarith), mul_one]
      have i3 : ∫ v in R₁ + 1..p, h v = 0 := by
        have heq : EqOn h (fun _ => 0) (uIcc (R₁ + 1) p) := fun v hv => by
          rw [uIcc_of_le hpos] at hv; rcases hv with ⟨hv1, hv2⟩; dsimp [h]
          rw [hf_supp t q v (by rw [abs_of_nonneg (by linarith)]; linarith), hbp0' v hv1, hbn0 v (by linarith)]; ring
        rw [intervalIntegral.integral_congr heq]; simp
      change -(∫ v in (0 : ℝ)..p, h v) = 0; linarith
    · have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hh_c.intervalIntegrable (μ := MeasureTheory.volume) p (-(R₁ + 1)))
        (hh_c.intervalIntegrable (μ := MeasureTheory.volume) (-(R₁ + 1)) (-R₁))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hh_c.intervalIntegrable (μ := MeasureTheory.volume) p (-R₁))
        (hh_c.intervalIntegrable (μ := MeasureTheory.volume) (-R₁) 0)
      have i1 : ∫ v in (-R₁)..0, h v = gn (t, q) :=
        intervalIntegral.integral_congr fun v hv => by
          rw [uIcc_of_le (by linarith)] at hv; rcases hv with ⟨hv1, hv2⟩; dsimp [h, bn]
          rw [hbp0 v (by linarith), Moser.unitBump_zero_right (by linarith) hv1]; ring
      have i2 : ∫ v in -(R₁ + 1)..-R₁, h v = -gn (t, q) := by
        have heq : EqOn h (fun v => -gn (t, q) * bn v) (uIcc (-(R₁ + 1)) (-R₁)) := fun v hv => by
          rw [uIcc_of_le (by linarith)] at hv; rcases hv with ⟨hv1, hv2⟩; dsimp [h]
          rw [hf_supp t q v (by rw [abs_of_nonpos (by linarith)]; linarith), hbp0 v (by linarith)]; ring
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, Moser.unitBump_integral_eq_one (by linarith), mul_one]
      have i3 : ∫ v in p..-(R₁ + 1), h v = 0 := by
        have heq : EqOn h (fun _ => 0) (uIcc p (-(R₁ + 1))) := fun v hv => by
          rw [uIcc_of_le (by linarith)] at hv; rcases hv with ⟨hv1, hv2⟩; dsimp [h]
          rw [hf_supp t q v (by rw [abs_of_nonpos (by linarith)]; linarith), hbp0 v (by linarith), hbn0' v hv2]; ring
        rw [intervalIntegral.integral_congr heq]; simp
      have hneg_int := intervalIntegral.integral_symm (μ := MeasureTheory.volume) (f := h) p 0
      change -(∫ v in (0 : ℝ)..p, h v) = 0; linarith
  have hAB_div : ∀ t q p, Moser.px (fun x => A (t, x)) (q, p) + Moser.py (fun x => B (t, x)) (q, p) = -f (t, (q, p)) := fun t q p => by
    have hBy : Moser.py (fun x => B (t, x)) (q, p) = -(f (t, (q, p)) - gp (t, q) * bp p - gn (t, q) * bn p) := by
      have hc : Continuous (fun v => f (t, (q, v)) - gp (t, q) * bp v - gn (t, q) * bn v) :=
        ((hf_sm.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).sub
          ((Moser.unitBump_contDiff _ _).continuous.const_mul _)).sub
          ((Moser.unitBump_contDiff _ _).continuous.const_mul _)
      have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 p) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg
      exact (Moser.hasDerivAt_py (hB_sm.comp (contDiff_const.prodMk contDiff_id)) q p).unique hd
    rw [hAx, hBy]; ring
  -- Step 3: Run moser_flow_3d on X = (smoothStep' s / K) • (A, B) to get area-preserving F!
  let K : ℝ × (ℝ × (ℝ × ℝ)) → ℝ := fun stx => 1 + Moser.smoothStep stx.1 * f stx.2
  have hK_sm : ContDiff ℝ ∞ K := contDiff_const.add ((Moser.smoothStep_contDiff.comp contDiff_fst).mul (hf_sm.comp contDiff_snd))
  have hK_pos : ∀ stx, 0 < K stx := fun ⟨s, t, x⟩ => by
    have hs := Moser.smoothStep_mem_Icc s; have hJ := hJ_pos (t, x)
    change 0 < 1 + Moser.smoothStep s * (J (t, x) - 1)
    by_cases hs0 : Moser.smoothStep s = 0
    · rw [hs0]; norm_num
    · have hsp : 0 < Moser.smoothStep s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hrew : 1 + Moser.smoothStep s * (J (t, x) - 1) = (1 - Moser.smoothStep s) + Moser.smoothStep s * J (t, x) := by ring
      rw [hrew]; linarith [mul_pos hsp hJ, hs.2]
  let X : ℝ × (ℝ × (ℝ × ℝ)) → ℝ × ℝ := fun stx =>
    (deriv Moser.smoothStep stx.1 / K stx) • (A stx.2, B stx.2)
  have hX_sm : ContDiff ℝ ∞ X :=
    ((((Moser.smoothStep_contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp contDiff_fst).div
      hK_sm (fun stx => ne_of_gt (hK_pos stx))).smul ((hA_sm.comp contDiff_snd).prodMk (hB_sm.comp contDiff_snd))
  have hX_per : ∀ s t q p, X (s, t, (q + 1, p)) = X (s, t, (q, p)) := fun s t q p => by
    simp [X, K, A, B, G, Hn, gp, gn, hG_per, hHn_per, hf_per]
  have hX_supp : ∀ s t q p, R₁ + 1 ≤ |p| → X (s, t, (q, p)) = 0 := fun s t q p hp => by
    have hbp0 : bp p = 0 := by rcases le_abs.mp hp with h | h <;> [exact Moser.unitBump_zero_right (by linarith) h; exact Moser.unitBump_zero_left (by linarith) (by linarith)]
    have hbn0 : bn p = 0 := by rcases le_abs.mp hp with h | h <;> [exact Moser.unitBump_zero_right (by linarith) (by linarith); exact Moser.unitBump_zero_left (by linarith) (by linarith)]
    simp [X, A, hbp0, hbn0, hB_supp t q p hp]
  obtain ⟨ρ, hρ_sm, hρ_0, hρ_d, hρ_per, hρ_supp, hρ_inv, hρ_const⟩ := moser_flow_3d hX_sm hX_per hX_supp
  have hliouv : ∀ t x, J (t, ρ (1, t, x)) * Moser.det2 (fderiv ℝ (fun y => ρ (1, t, y)) x) = 1 := fun t x => by
    have h := Moser.liouville_2d_const
      (X := fun sx => X (sx.1, t, sx.2)) (ρ := fun sx => ρ (sx.1, t, sx.2)) (K := fun sx => K (sx.1, t, sx.2))
      (hX_sm.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (hρ_sm.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (hK_sm.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun y => hρ_0 t y) (fun s y => hρ_d s t y)
      (fun s q p => by
        have h1 : (fun w : ℝ × ℝ => K (s, t, w) * (X (s, t, w)).1) = fun w => deriv Moser.smoothStep s * A (t, w) :=
          funext fun w => by dsimp [X]; field_simp [ne_of_gt (hK_pos (s, t, w))]
        have h2 : (fun w : ℝ × ℝ => K (s, t, w) * (X (s, t, w)).2) = fun w => deriv Moser.smoothStep s * B (t, w) :=
          funext fun w => by dsimp [X]; field_simp [ne_of_gt (hK_pos (s, t, w))]
        have hdt : deriv (fun u => K (u, t, (q, p))) s = deriv Moser.smoothStep s * f (t, (q, p)) :=
          (((Moser.smoothStep_contDiff.differentiable (by simp) s).hasDerivAt.mul_const (f (t, (q, p)))).const_add 1).deriv
        have hx : Moser.px (fun w => deriv Moser.smoothStep s * A (t, w)) (q, p) = deriv Moser.smoothStep s * Moser.px (fun w => A (t, w)) (q, p) :=
          (Moser.hasDerivAt_px (contDiff_const.mul (hA_sm.comp (contDiff_const.prodMk contDiff_id))) q p).unique
            ((Moser.hasDerivAt_px (hA_sm.comp (contDiff_const.prodMk contDiff_id)) q p).const_mul _)
        have hy : Moser.py (fun w => deriv Moser.smoothStep s * B (t, w)) (q, p) = deriv Moser.smoothStep s * Moser.py (fun w => B (t, w)) (q, p) :=
          (Moser.hasDerivAt_py (contDiff_const.mul (hB_sm.comp (contDiff_const.prodMk contDiff_id))) q p).unique
            ((Moser.hasDerivAt_py (hB_sm.comp (contDiff_const.prodMk contDiff_id)) q p).const_mul _)
        rw [h1, h2, hdt, hx, hy]
        linear_combination deriv Moser.smoothStep s * hAB_div t q p) 1 x
    simpa [K, f, Moser.smoothStep_zero_of_le le_rfl, Moser.smoothStep_one_of_ge le_rfl, Moser.det2] using h
  -- Step 4: Set F(t, x) = φt(t, ρ(1, t, x)) and its area-preserving inverse Ψ!
  let F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tx => φt (tx.1, ρ (1, tx.1, tx.2))
  have hF_sm : ContDiff ℝ ∞ F := hφt_sm.comp (contDiff_fst.prodMk (hρ_sm.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))))
  have hF_0 : ∀ x, F (0, x) = x := fun x => by
    have hρ0 : ρ (1, 0, x) = x := hρ_const 0 x (fun s => by simp [X, A, B, G, Hn, gp, gn, hf_0]) 1
    dsimp [F]; rw [hρ0, hφt_0]
  have hF_per : ∀ t q p, F (t, (q + 1, p)) = F (t, (q, p)) + (1, 0) := fun t q p => by
    dsimp [F]; rw [hρ_per]
    have hsp : ρ (1, t, (q, p)) + (1, 0) = ((ρ (1, t, (q, p))).1 + 1, (ρ (1, t, (q, p))).2) := Prod.ext rfl (add_zero _)
    rw [hsp, hφt_per, Prod.mk.eta]
  set R₂ : ℝ := R₁ + 2
  have hF_supp : ∀ t q p, R₂ ≤ |p| → F (t, (q, p)) = (q, p) := fun t q p hp => by
    dsimp [F]; rw [hρ_supp 1 t q p (by linarith), hφt_supp t q p (by linarith)]
  have hF_end : (fun x => F (1, x)) '' {x : ℝ × ℝ | x.2 = 0} = range γ := by
    have hfix0 : ∀ q, ρ (1, 1, (q, 0)) = (q, 0) := fun q =>
      hρ_const 1 (q, 0) (fun s => by
        have hbp0 : bp 0 = 0 := Moser.unitBump_zero_left (by linarith) hR₁_pos.le
        have hbn0 : bn 0 = 0 := Moser.unitBump_zero_right (by linarith) (by linarith)
        simp [X, A, B, hbp0, hbn0]) 1
    have heq : EqOn (fun x => F (1, x)) (fun x => φt (1, x)) {x : ℝ × ℝ | x.2 = 0} := by
      rintro ⟨q, p⟩ hp; dsimp at hp; subst hp; dsimp [F]; rw [hfix0]
    rw [Set.image_congr heq, hφt_end]
  have hF_det1 : ∀ t x, Moser.det2 (fderiv ℝ (fun y => F (t, y)) x) = 1 := fun t x => by
    have hφt_t : ContDiff ℝ ∞ (fun y : ℝ × ℝ => φt (t, y)) := hφt_sm.comp (contDiff_const.prodMk contDiff_id)
    have hρ_t : ContDiff ℝ ∞ (fun y : ℝ × ℝ => ρ (1, t, y)) :=
      hρ_sm.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hc := ((hφt_t.differentiable (by simp) (ρ (1, t, x))).hasFDerivAt.comp x
      (hρ_t.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => F (t, y)) x = _ at hc
    rw [hc, Moser.det2_comp]
    exact hliouv t x
  choose φt_inv hφt_inv_l hφt_inv_r using fun t => Function.bijective_iff_has_inverse.mp (hφt_bij t)
  choose ρ_inv hρ_inv_sm hρ_inv_l hρ_inv_r using fun t => hρ_inv 1 t
  let Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun ty => ρ_inv ty.1 (φt_inv ty.1 ty.2)
  have hΨ_l : ∀ t x, Ψ (t, F (t, x)) = x := fun t x => by dsimp [Ψ, F]; rw [hφt_inv_l, hρ_inv_l]
  have hΨ_r : ∀ t y, F (t, Ψ (t, y)) = y := fun t y => by dsimp [Ψ, F]; rw [hρ_inv_r]; exact hφt_inv_r t y
  have hΨ_sm : ContDiff ℝ ∞ Ψ := Moser.joint_inv_contDiff hF_sm hΨ_l hΨ_r fun t y => by
    have hFx := hΨ_r t y
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ (fun x => F (t, x)) (Ψ (t, y))
    have hLd : Moser.det2 L = 1 := hF_det1 t (Ψ (t, y))
    have hL_bij : Function.Bijective L := det2_eq_one_bijective L hLd
    let Le : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
    have hsf : HasStrictFDerivAt (fun x => F (t, x)) (Le : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (Ψ (t, y)) :=
      ((hF_sm.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.hasStrictFDerivAt (by simp))
    have hsub := hsf.eventually_right_inverse; rw [hFx] at hsub
    have hev : (fun z => Ψ (t, z)) =ᶠ[𝓝 y] hsf.localInverse (fun x => F (t, x)) Le (Ψ (t, y)) := by
      filter_upwards [hsub] with z hz
      have h := congrArg (fun w => Ψ (t, w)) hz
      rw [hΨ_l] at h; exact h.symm
    have hd_li : DifferentiableAt ℝ (hsf.localInverse (fun x => F (t, x)) Le (Ψ (t, y))) y := by
      have := hsf.to_localInverse.differentiableAt; rwa [hFx] at this
    exact hd_li.congr_of_eventuallyEq hev
  have hΨ_0 : ∀ y, Ψ (0, y) = y := fun y => by have := hΨ_l 0 y; rwa [hF_0] at this
  have hΨ_per : ∀ t q p, Ψ (t, (q + 1, p)) = Ψ (t, (q, p)) + (1, 0) := fun t q p => by
    have h1 : F (t, Ψ (t, (q, p)) + (1, 0)) = (q + 1, p) := by
      have he := hF_per t (Ψ (t, (q, p))).1 (Ψ (t, (q, p))).2
      have hsp : ((Ψ (t, (q, p))).1 + 1, (Ψ (t, (q, p))).2) = Ψ (t, (q, p)) + (1, 0) := Prod.ext rfl (add_zero _).symm
      rw [hsp] at he; rw [he, Prod.mk.eta, hΨ_r]; exact Prod.ext rfl (add_zero _)
    have h2 := congrArg (fun w => Ψ (t, w)) h1
    rw [hΨ_l] at h2; exact h2.symm
  have hΨ_supp : ∀ t q p, R₂ ≤ |p| → Ψ (t, (q, p)) = (q, p) := fun t q p hp => by
    have h2 := congrArg (fun w => Ψ (t, w)) (hF_supp t q p hp)
    rw [hΨ_l] at h2; exact h2.symm
  have hΨ_det1 : ∀ t y, Moser.det2 (fderiv ℝ (fun z => Ψ (t, z)) y) = 1 := fun t y => by
    have hF_t : ContDiff ℝ ∞ (fun z : ℝ × ℝ => F (t, z)) := hF_sm.comp (contDiff_const.prodMk contDiff_id)
    have hΨ_t : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Ψ (t, z)) := hΨ_sm.comp (contDiff_const.prodMk contDiff_id)
    have hc := ((hF_t.differentiable (by simp) (Ψ (t, y))).hasFDerivAt.comp y
      (hΨ_t.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ (fun z => F (t, Ψ (t, z))) y = _ at hc
    rw [show (fun z => F (t, Ψ (t, z))) = id from funext (hΨ_r t), fderiv_id] at hc
    have hd := congrArg Moser.det2 hc.symm
    rw [Moser.det2_comp, hF_det1, one_mul, Moser.det2_id] at hd; exact hd
  -- Step 5: Velocity V, flux-corrected divergence-free Ṽ, and explicit H = ∫_{-(R₂+1)}^p Ṽ₁!
  let V : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun ty => deriv (fun s => Ψ (s, F (ty.1, ty.2))) ty.1
  have hV_sm : ContDiff ℝ ∞ V := by
    have heq : V = fun ty => fderiv ℝ Ψ (ty.1, F ty) (1, (0, 0)) := funext fun ⟨s, y⟩ => by
      have hd : HasDerivAt (fun r : ℝ => Ψ (r, F (s, y))) (fderiv ℝ Ψ (s, F (s, y)) (1, (0, 0))) s := by
        have hraw := (hΨ_sm.differentiable (by simp) (s, F (s, y))).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s (F (s, y))))
        exact hraw
      exact hd.deriv
    rw [heq]; exact ((hΨ_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp (contDiff_fst.prodMk hF_sm)
  have hV_div : ∀ t q p, Moser.px (fun y => (V (t, y)).1) (q, p) + Moser.py (fun y => (V (t, y)).2) (q, p) = 0 :=
    periodic_deriv_det2_inv hΨ_sm hF_sm hΨ_r hΨ_l hΨ_det1
  have hV_per : ∀ t q p, V (t, (q + 1, p)) = V (t, (q, p)) := fun t q p => by
    dsimp [V]; rw [hF_per]
    have heq : (fun s => Ψ (s, F (t, (q, p)) + (1, 0))) = fun s => Ψ (s, F (t, (q, p))) + (1, 0) :=
      funext fun s => by
        have hsp : F (t, (q, p)) + (1, 0) = ((F (t, (q, p))).1 + 1, (F (t, (q, p))).2) := by ext <;> simp
        rw [hsp, hΨ_per, Prod.mk.eta]
    rw [heq, deriv_add_const]
  have hV_supp : ∀ t q p, R₂ ≤ |p| → V (t, (q, p)) = 0 := fun t q p hp => by
    dsimp [V]; rw [hF_supp t q p hp]
    rw [show (fun s => Ψ (s, (q, p))) = fun _ => (q, p) from funext fun s => hΨ_supp s q p hp, deriv_const]
  let c : ℝ → ℝ := fun t => ∫ v in (-R₂)..R₂, (V (t, (0, v))).1
  have hc_sm : ContDiff ℝ ∞ c := Moser.contDiff_intervalIntegral_param (hV_sm.fst.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))) (-R₂) R₂
  have hc_indep : ∀ t q, ∫ v in (-R₂)..R₂, (V (t, (q, v))).1 = c t := fun t q => by
    have hderiv0 : ∀ u, HasDerivAt (fun r => ∫ v in (-R₂)..R₂, (V (t, (r, v))).1) 0 u := fun u => by
      have hV1 : ContDiff ℝ ∞ (fun y : ℝ × ℝ => (V (t, y)).1) := hV_sm.fst.comp (contDiff_const.prodMk contDiff_id)
      have hV2 : ContDiff ℝ ∞ (fun y : ℝ × ℝ => (V (t, y)).2) := hV_sm.snd.comp (contDiff_const.prodMk contDiff_id)
      have hd := Moser.hasDerivAt_intervalIntegral_param hV1 (-R₂) R₂ u
      have hdiv_eq : (fun v => Moser.px (fun y => (V (t, y)).1) (u, v)) = fun v => -Moser.py (fun y => (V (t, y)).2) (u, v) :=
        funext fun v => by linarith [hV_div t u v]
      have h0 : ∫ v in (-R₂)..R₂, Moser.px (fun y => (V (t, y)).1) (u, v) = 0 := by
        rw [hdiv_eq, intervalIntegral.integral_neg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => Moser.hasDerivAt_py hV2 u v)
            (((Moser.py_contDiff hV2).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-R₂) R₂)]
        have h1 : (V (t, (u, R₂))).2 = 0 := by rw [hV_supp t u R₂ (by rw [abs_of_pos (by positivity)])]; rfl
        have h2 : (V (t, (u, -R₂))).2 = 0 := by rw [hV_supp t u (-R₂) (by rw [abs_neg, abs_of_pos (by positivity)])]; rfl
        rw [h1, h2]; ring
      rwa [h0] at hd
    exact is_const_of_deriv_eq_zero (fun u => (hderiv0 u).differentiableAt) (fun u => (hderiv0 u).deriv) q 0
  let Vt : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun ty => ((V ty).1 - c ty.1 * Moser.unitBump R₂ (R₂ + 1) ty.2.2, (V ty).2)
  have hVt_sm : ContDiff ℝ ∞ Vt :=
    (hV_sm.fst.sub ((hc_sm.comp contDiff_fst).mul ((Moser.unitBump_contDiff _ _).comp (contDiff_snd.comp contDiff_snd)))).prodMk hV_sm.snd
  have hVt_per : ∀ t q p, Vt (t, (q + 1, p)) = Vt (t, (q, p)) := fun t q p => by simp [Vt, hV_per]
  have hVt_supp : ∀ t q p, R₂ + 1 ≤ |p| → Vt (t, (q, p)) = 0 := fun t q p hp => by
    have hV0 : V (t, (q, p)) = 0 := hV_supp t q p (by linarith)
    have hb0 : Moser.unitBump R₂ (R₂ + 1) p = 0 := by
      rcases le_abs.mp hp with h | h
      · exact Moser.unitBump_zero_right (by linarith) h
      · exact Moser.unitBump_zero_left (by linarith) (by linarith)
    simp [Vt, hV0, hb0]
  have hVt_div : ∀ t q p, Moser.px (fun y => (Vt (t, y)).1) (q, p) + Moser.py (fun y => (Vt (t, y)).2) (q, p) = 0 := fun t q p => by
    have hpx : Moser.px (fun y => (Vt (t, y)).1) (q, p) = Moser.px (fun y => (V (t, y)).1) (q, p) :=
      (Moser.hasDerivAt_px (hVt_sm.fst.comp (contDiff_const.prodMk contDiff_id)) q p).unique
        ((Moser.hasDerivAt_px (hV_sm.fst.comp (contDiff_const.prodMk contDiff_id)) q p).sub_const (c t * Moser.unitBump R₂ (R₂ + 1) p))
    rw [hpx]; exact hV_div t q p
  obtain ⟨Ψt, hΨt_sm, hΨt_0, hΨt_d, hΨt_per, hΨt_supp, hΨt_inv, hΨt_uniq⟩ :=
    ODE.global_flow_periodic_compact hVt_sm hVt_per hVt_supp
  choose Ψt_inv_f hΨt_inv_sm hΨt_inv_l hΨt_inv_r using hΨt_inv
  let Ψtinv : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun ty => Ψt_inv_f ty.1 ty.2
  have hΨtinv_sm : ContDiff ℝ ∞ Ψtinv := by
    have hd_inv : ∀ t, Differentiable ℝ (fun y => Ψtinv (t, y)) :=
      fun t => (hΨt_inv_sm t).differentiable (by decide)
    exact Moser.joint_inv_contDiff hΨt_sm hΨt_inv_l hΨt_inv_r hd_inv
  have hΨt_eq_Ψ : ∀ x, |x.2| ≤ R₂ → Ψt (1, x) = Ψ (1, x) := fun x hx => by
    have hstay : ∀ s, |(Ψ (s, x)).2| ≤ R₂ := fun s => by
      by_contra hgt; push Not at hgt
      have hfix : Ψ (s, Ψ (s, x)) = Ψ (s, x) := by
        simpa only [Prod.mk.eta] using hΨ_supp s (Ψ (s, x)).1 (Ψ (s, x)).2 hgt.le
      have hF : F (s, Ψ (s, Ψ (s, x))) = F (s, Ψ (s, x)) := congrArg (fun w => F (s, w)) hfix
      rw [hΨ_r s (Ψ (s, x)), hΨ_r s x] at hF
      rw [hF] at hgt
      exact not_lt_of_ge hx hgt
    refine hΨt_uniq 2 (fun s => Ψ (s, x)) x (by norm_num) (hΨ_0 x) (fun s _ => ?_) 1 ⟨by norm_num, by norm_num⟩
    have hΨ_x : ContDiff ℝ ∞ (fun u : ℝ => Ψ (u, x)) := hΨ_sm.comp (contDiff_id.prodMk contDiff_const)
    have hd : HasDerivAt (fun u => Ψ (u, x)) (V (s, Ψ (s, x))) s := by
      have h1 := (hΨ_x.differentiable (by simp) s).hasDerivAt
      have heq : V (s, Ψ (s, x)) = deriv (fun u => Ψ (u, x)) s := by dsimp [V]; rw [hΨ_r]
      rwa [heq]
    have hVeq : Vt (s, Ψ (s, x)) = V (s, Ψ (s, x)) := by
      have hb0 : Moser.unitBump R₂ (R₂ + 1) (Ψ (s, x)).2 = 0 :=
        Moser.unitBump_zero_left (by linarith) (abs_le.mp (hstay s)).2
      simp [Vt, hb0]
    rwa [← hVeq] at hd
  have hΨt_end : (fun x => Ψt (1, x)) '' range γ = {x : ℝ × ℝ | x.2 = 0} := by
    have hgam_bd : ∀ y ∈ range γ, |y.2| ≤ R₂ := fun y hy => by
      by_contra hgt; push Not at hgt
      have h1 : y ∈ (fun x => F (1, x)) '' {x : ℝ × ℝ | x.2 = 0} := hF_end.symm ▸ hy
      rcases h1 with ⟨⟨q, p⟩, hp, hpe⟩; dsimp at hp; subst hp
      have h2 := congrArg (fun w => Ψ (1, w)) hpe; rw [hΨ_l] at h2
      have h3 := hΨ_supp 1 y.1 y.2 hgt.le; rw [Prod.mk.eta] at h3; rw [h3] at h2
      have := congrArg Prod.snd h2; dsimp at this; rw [← this, abs_zero] at hgt; linarith
    have heq : EqOn (fun x => Ψt (1, x)) (fun x => Ψ (1, x)) (range γ) := fun y hy => hΨt_eq_Ψ y (hgam_bd y hy)
    rw [Set.image_congr heq]
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hF_end] at hy; rcases hy with ⟨x, hx, rfl⟩
      change Ψ (1, F (1, x)) ∈ _; rwa [hΨ_l]
    · intro hz
      have hmem : F (1, z) ∈ range γ := by
        rw [← hF_end]; exact ⟨z, hz, rfl⟩
      exact ⟨F (1, z), hmem, hΨ_l 1 z⟩
  let H : ℝ × (ℝ × ℝ) → ℝ := fun ty => ∫ v in (-(R₂ + 1))..ty.2.2, (Vt (ty.1, (ty.2.1, v))).1
  have hH_sm : ContDiff ℝ ∞ H :=
    (contDiff_integral_from_const (f := fun x : (ℝ × ℝ) × ℝ => (Vt (x.1.1, (x.1.2, x.2))).1)
      (hVt_sm.fst.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))) (-(R₂ + 1))).comp
      ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))
  have hH_per : ∀ t q p, H (t, (q + 1, p)) = H (t, (q, p)) := fun t q p => by
    dsimp [H]; simp_rw [hVt_per]
  have hH_supp : ∀ t q p, R₂ + 1 ≤ |p| → H (t, (q, p)) = 0 := fun t q p hp => by
    let g : ℝ → ℝ := fun v => (Vt (t, (q, v))).1
    have hR₂_pos : 0 < R₂ := by dsimp [R₂]; linarith [hR₁_pos]
    have hg_c : Continuous g := hVt_sm.fst.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    rcases le_abs.mp hp with hpos | hneg
    · have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_c.intervalIntegrable (μ := MeasureTheory.volume) (-(R₂ + 1)) (-R₂))
        (hg_c.intervalIntegrable (μ := MeasureTheory.volume) (-R₂) R₂)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_c.intervalIntegrable (μ := MeasureTheory.volume) (-(R₂ + 1)) R₂)
        (hg_c.intervalIntegrable (μ := MeasureTheory.volume) R₂ (R₂ + 1))
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        (hg_c.intervalIntegrable (μ := MeasureTheory.volume) (-(R₂ + 1)) (R₂ + 1))
        (hg_c.intervalIntegrable (μ := MeasureTheory.volume) (R₂ + 1) p)
      have i1 : ∫ v in -(R₂ + 1)..-R₂, g v = 0 := by
        have heq : EqOn g (fun _ => 0) (uIcc (-(R₂ + 1)) (-R₂)) := fun v hv => by
          rw [uIcc_of_le (by linarith)] at hv; rcases hv with ⟨hv1, hv2⟩; dsimp [g, Vt]
          rw [hV_supp t q v (by rw [abs_of_nonpos (by linarith)]; linarith), Moser.unitBump_zero_left (by linarith) (by linarith)]
          change (0 : ℝ) - c t * 0 = 0; ring
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
      have i2 : ∫ v in (-R₂)..R₂, g v = c t := by
        have heq : EqOn g (fun v => (V (t, (q, v))).1) (uIcc (-R₂) R₂) := fun v hv => by
          rw [uIcc_of_le (by linarith)] at hv; rcases hv with ⟨hv1, hv2⟩; dsimp [g, Vt]
          rw [Moser.unitBump_zero_left (by linarith) hv2]; ring
        rw [intervalIntegral.integral_congr heq]; exact hc_indep t q
      have i3 : ∫ v in R₂..R₂ + 1, g v = -c t := by
        have heq : EqOn g (fun v => -c t * Moser.unitBump R₂ (R₂ + 1) v) (uIcc R₂ (R₂ + 1)) := fun v hv => by
          rw [uIcc_of_le (by linarith)] at hv; rcases hv with ⟨hv1, hv2⟩; dsimp [g, Vt]
          rw [hV_supp t q v (by rw [abs_of_nonneg (by linarith)]; linarith)]
          change (0 : ℝ) - c t * Moser.unitBump R₂ (R₂ + 1) v = -c t * Moser.unitBump R₂ (R₂ + 1) v; ring
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul, Moser.unitBump_integral_eq_one (by linarith), mul_one]
      have i4 : ∫ v in R₂ + 1..p, g v = 0 := by
        have heq : EqOn g (fun _ => 0) (uIcc (R₂ + 1) p) := fun v hv => by
          rw [uIcc_of_le hpos] at hv; rcases hv with ⟨hv1, hv2⟩; dsimp [g]
          rw [hVt_supp t q v (by rw [abs_of_nonneg (by linarith)]; linarith)]; rfl
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
      change ∫ v in (-(R₂ + 1))..p, g v = 0; linarith
    · have heq : EqOn g (fun _ => 0) (uIcc (-(R₂ + 1)) p) := fun v hv => by
        rw [uIcc_of_ge (by linarith)] at hv; rcases hv with ⟨hv1, hv2⟩; dsimp [g]
        rw [hVt_supp t q v (by rw [abs_of_nonpos (by linarith)]; linarith)]; rfl
      change ∫ v in (-(R₂ + 1))..p, g v = 0
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  have hHam : ∀ t x w, Moser.symp2 (deriv (fun s => Ψt (s, x)) t) w =
      -(fderiv ℝ (fun y => H (t, y)) (Ψt (t, x)) w) := fun t x w => by
    set y := Ψt (t, x)
    have hdt : deriv (fun s => Ψt (s, x)) t = Vt (t, y) := (hΨt_d t x).deriv
    have hHt_sm : ContDiff ℝ ∞ (fun z => H (t, z)) := hH_sm.comp (contDiff_const.prodMk contDiff_id)
    have hHy : Moser.py (fun z => H (t, z)) y = (Vt (t, y)).1 := by
      have hc : Continuous (fun v => (Vt (t, (y.1, v))).1) :=
        hVt_sm.fst.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      exact (Moser.hasDerivAt_py hHt_sm y.1 y.2).unique
        (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)
    have hHx : Moser.px (fun z => H (t, z)) y = -(Vt (t, y)).2 := by
      have hVt1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (Vt (t, z)).1) := hVt_sm.fst.comp (contDiff_const.prodMk contDiff_id)
      have hVt2 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (Vt (t, z)).2) := hVt_sm.snd.comp (contDiff_const.prodMk contDiff_id)
      have hd := Moser.hasDerivAt_intervalIntegral_param hVt1 (-(R₂ + 1)) y.2 y.1
      have hdiv_eq : (fun v => Moser.px (fun z => (Vt (t, z)).1) (y.1, v)) = fun v => -Moser.py (fun z => (Vt (t, z)).2) (y.1, v) :=
        funext fun v => by linarith [hVt_div t y.1 v]
      rw [hdiv_eq, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => Moser.hasDerivAt_py hVt2 y.1 v)
          (((Moser.py_contDiff hVt2).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)] at hd
      have hbot : (Vt (t, (y.1, -(R₂ + 1)))).2 = 0 := by
        rw [hVt_supp t y.1 (-(R₂ + 1)) (by rw [abs_neg, abs_of_pos (by positivity)])]; rfl
      rw [hbot, sub_zero] at hd
      exact (Moser.hasDerivAt_px hHt_sm y.1 y.2).unique hd
    rw [hdt, Moser.fderiv_pair_apply y w, hHx, hHy]
    dsimp [Moser.symp2]; ring
  exact ⟨H, Ψt, Ψtinv, R₂ + 1, by positivity, hH_sm, hΨt_sm, hΨtinv_sm, hH_per, hH_supp,
    hΨt_0, hΨt_inv_l, hΨt_inv_r, hΨt_per, hΨt_supp, hHam, hΨt_end⟩

end HeliumNearbyLag1D.Pipeline
end PipelineH2Sec

theorem OMA.solution : OMA.R_wp_nearby_lagrangian_conjecture_R1_H1_R1.H2 := by
  intro γ hγ_sm hγ_per hint ⟨Φ, Φinv, R₀, hR₀, hΦ_sm, hΦinv_sm, hΦ_0, hleft₀, hright₀, hper₀, hsupp₀, hend₀⟩
  let I : HeliumNearbyLag1D.Moser.PeriodicIsotopy γ :=
    ⟨R₀, hR₀, Φ, Φinv, hΦ_sm, hΦinv_sm, hΦ_0, hleft₀, hright₀, hper₀, hsupp₀, hend₀⟩
  exact HeliumNearbyLag1D.Pipeline.hamiltonian_isotopy_of_smooth_isotopy hγ_sm hγ_per hint I
