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
end HeliumNearbyLag1D.Moser
end MoserFluxSec
section CompactODESec
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal
namespace HeliumNearbyLag1D.ODE
section LocalFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
theorem exists_global_ode_linear_growth [CompleteSpace E] {v : ℝ → E → E} {K : ℝ≥0} {M : ℝ} (hM : 0 < M)
    (hcont : Continuous (Function.uncurry v))
    (hlip : ∀ t : ℝ, LipschitzWith K (v t))
    (hbound : ∀ t : ℝ, ∀ x : E, ‖v t x‖ ≤ M * (1 + ‖x‖))
    (t₀ : ℝ) (x₀ : E) :
    ∃ φ : ℝ → E, φ t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt φ (v t (φ t)) t := by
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
    have hnorm_bound : ∀ {a b : ℝ} {α : ℝ → E},
        t₀ ∈ Icc a b → Icc a b ⊆ Icc (t₀ - T) (t₀ + T) → α t₀ = x₀ →
        (∀ t ∈ Icc a b, HasDerivWithinAt α (v t (α t)) (Icc a b) t) →
        ∀ t ∈ Icc a b, ‖α t‖ ≤ R := by
      intro a b α ht₀ hsub h0 hderiv t ht
      have hα_cont : ContinuousOn α (Icc a b) := HasDerivWithinAt.continuousOn hderiv
      have hgb : ∀ u ∈ Icc a b, dist (α u) 0 ≤ gronwallBound ‖x₀‖ M M |u - t₀| := by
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
        have hR_le : ‖α (t₀ + s)‖ ≤ R := hnorm_bound ⟨by linarith, by linarith⟩
          (Icc_subset_Icc (by linarith) (by linarith)) hα0 hαd (t₀ + s) ⟨by linarith, le_rfl⟩
        obtain ⟨βR, hβR0, hβRd⟩ := hlocal (t₀ + s) (α (t₀ + s)) R hR_le (le_of_lt hR_pos)
        have hL_le : ‖α (t₀ - s)‖ ≤ R := hnorm_bound ⟨by linarith, by linarith⟩
          (Icc_subset_Icc (by linarith) (by linarith)) hα0 hαd (t₀ - s) ⟨le_rfl, by linarith⟩
        obtain ⟨βL, hβL0, hβLd⟩ := hlocal (t₀ - s) (α (t₀ - s)) R hL_le (le_of_lt hR_pos)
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
              ·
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
  have hγ_cont : Continuous (fun s => φ s x) :=
    continuous_iff_continuousAt.mpr fun s => (hφ_deriv x s).continuousAt
  obtain ⟨Rγ, hRγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont.continuousOn
  set R : ℝ := max Rγ 0 + 1
  have hK_comp : IsCompact (Icc c d ×ˢ closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hDX_cont.continuousOn
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_bd : ∀ s ∈ Icc c d, ‖DX (s, φ s x)‖ ≤ M := fun s hs => by
    have hmem : (s, φ s x) ∈ Icc c d ×ˢ closedBall (0 : E) R :=
      ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [hRγ s hs, le_max_left Rγ 0])⟩
    linarith [hM₀ _ hmem, le_max_left M₀ 0]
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
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨δt, hδt, hδt_ft⟩ := Metric.continuousAt_iff.mp hft_cont (ε / 2) hε2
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
  have hpart2 : ‖f (p.1, p.2 + h.2) - f p - fx p h.2‖ ≤ ε / 2 * ‖h.2‖ :=
    hδx_bd (by simpa [dist_zero_right] using hdx_bd)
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
    have hφT_ex : ∀ x, ∃ α : ℝ → (Fin d → ℝ), α t₀ = x ∧
        ∀ t, HasDerivAt α (XT (t, α t)) t := fun x =>
      exists_global_ode_linear_growth (v := fun s z => XT (s, z)) (K := M.toNNReal) (M := M) hM_pos
        hXT.continuous hXT_lip (fun s z => le_trans (hXT_bd s z) (by nlinarith [norm_nonneg z])) t₀ x
    let φT : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun t x => (hφT_ex x).choose t
    have hφT0 : ∀ x, φT t₀ x = x := fun x => (hφT_ex x).choose_spec.1
    have hφTd : ∀ x t, HasDerivAt (fun s => φT s x) (XT (t, φT t x)) t := fun x t => (hφT_ex x).choose_spec.2 t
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
    obtain ⟨MY, hMY_pos, hYpi_bd, _, hYpi_lip⟩ := exists_global_bound_compact hYpi_smooth hYpi_suppT hYpi_suppX
    have hΨ_ex : ∀ z, ∃ α : ℝ → (Fin (d + d * d) → ℝ), α t₀ = z ∧
        ∀ t, HasDerivAt α (Ypi (t, α t)) t := fun z =>
      exists_global_ode_linear_growth (v := fun s w => Ypi (s, w)) (K := MY.toNNReal) (M := MY) hMY_pos
        hYpi_smooth.continuous hYpi_lip (fun s w => le_trans (hYpi_bd s w) (by nlinarith [norm_nonneg w])) t₀ z
    let Ψ : ℝ → (Fin (d + d * d) → ℝ) → (Fin (d + d * d) → ℝ) := fun t z => (hΨ_ex z).choose t
    have hΨ0 : ∀ z, Ψ t₀ z = z := fun z => (hΨ_ex z).choose_spec.1
    have hΨd : ∀ z t, HasDerivAt (fun s => Ψ s z) (Ypi (t, Ψ t z)) t := fun z t => (hΨ_ex z).choose_spec.2 t
    have hΨ_smooth : ContDiff ℝ n (fun p : ℝ × (Fin (d + d * d) → ℝ) => Ψ p.1 p.2) :=
      ih (d + d * d) t₀ Ypi Ψ hYpi_smooth hYpi_suppX hΨ0 hΨd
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
  have hφ_supp : ∀ t q p, R ≤ |p| → φ (t, (q, p)) = (q, p) := by
    intro t q p hp
    set T := |t| + 1
    exact hφ_eq T (by positivity) (fun _ => (q, p)) (q, p) rfl
      (fun s _ => by simpa [hsupp s q p hp] using hasDerivAt_const s ((q, p) : ℝ × ℝ))
      t (abs_le.mp (by linarith))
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
    let U : Set (ℝ × (ℝ × ℝ)) := Ioo (-T) T ×ˢ ball (q₁, p₁) 1
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
    have hp1_in : (t₁, (q₁, p₁)) ∈ U := ⟨abs_lt.mp (by linarith), mem_ball_self zero_lt_one⟩
    have hev : φ =ᶠ[𝓝 (t₁, (q₁, p₁))] (fun p => e2.symm (ψ p.1 (e2 p.2))) := by
      filter_upwards [hU.mem_nhds hp1_in] with ⟨t, x⟩ ⟨ht, hx⟩
      have hT_pos : 0 < T := by positivity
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
          ·
            by_cases hstay : |(φ (s, x)).2| ≤ max R 0
            · linarith [le_max_right (|q₁| + 2 + M * T) (max |p₁| |R| + 2), le_max_right |p₁| |R|, le_abs_self R, abs_nonneg R, max_le (le_abs_self R) (abs_nonneg R)]
            · push Not at hstay
              have hfx := hφ_supp (-s) (φ (s, x)).1 (φ (s, x)).2 (le_trans (le_max_left _ _) (le_of_lt hstay))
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
section WindingTubSec
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff
namespace HeliumNearbyLag1D.Winding
noncomputable def normVec (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (-(deriv (fun s => (γ s).2) t), deriv (fun s => (γ s).1) t)
noncomputable def tubMap (γ : ℝ → ℝ × ℝ) (ts : ℝ × ℝ) : ℝ × ℝ :=
  γ ts.1 + ts.2 • normVec γ ts.1
lemma tubMap_contDiff {γ : ℝ → ℝ × ℝ} (hsm : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (tubMap γ) := by
  have hd1 : ContDiff ℝ ∞ (deriv (fun s => (γ s).1)) :=
    (hsm.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd2 : ContDiff ℝ ∞ (deriv (fun s => (γ s).2)) :=
    (hsm.snd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hn : ContDiff ℝ ∞ (normVec γ) := hd2.neg.prodMk hd1
  exact (hsm.comp contDiff_fst).add (contDiff_snd.smul (hn.comp contDiff_fst))
lemma tubMap_periodic_int {γ : ℝ → ℝ × ℝ} {w : ℝ}
    (hper : ∀ t : ℝ, γ (t + 1) = γ t + (w, 0)) (t s : ℝ) (k : ℤ) :
    tubMap γ (t + k, s) = tubMap γ (t, s) + (k * w, 0) := by
  have hpi : ∀ u : ℝ, ∀ m : ℤ, γ (u + m) = γ u + (m * w, 0) := fun u m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ r ih =>
      rw [show u + ↑(r + 1 : ℤ) = (u + ↑(r : ℤ)) + 1 by push_cast; ring, hper, ih]
      exact Prod.ext (by dsimp; push_cast; ring) (by simp)
    | pred r ih =>
      have hp := hper (u + ↑(-(r : ℤ) - 1))
      rw [show u + ↑(-(r : ℤ) - 1) + 1 = u + ↑(-(r : ℤ)) by push_cast; ring] at hp
      have heq := hp.symm.trans ih
      exact Prod.ext (by have := congrArg Prod.fst heq; dsimp at this ⊢; push_cast at this ⊢; linarith)
        (by have := congrArg Prod.snd heq; simpa using this)
  have hsh1 : (fun u => (γ (u + k)).1) = fun u => (γ u).1 + k * w := funext fun u => by rw [hpi]; rfl
  have hsh2 : (fun u => (γ (u + k)).2) = fun u => (γ u).2 := funext fun u => by rw [hpi]; simp
  have hd1 : deriv (fun u => (γ u).1) (t + k) = deriv (fun u => (γ u).1) t := by
    have := congrArg (fun f => deriv f t) hsh1
    rw [show deriv (fun u => (γ (u + (k : ℝ))).1) t = deriv (fun u => (γ u).1) (t + k) from
      deriv_comp_add_const (f := fun u => (γ u).1) (k : ℝ) t, deriv_add_const] at this
    exact this
  have hd2 : deriv (fun u => (γ u).2) (t + k) = deriv (fun u => (γ u).2) t := by
    have := congrArg (fun f => deriv f t) hsh2
    rw [show deriv (fun u => (γ (u + (k : ℝ))).2) t = deriv (fun u => (γ u).2) (t + k) from
      deriv_comp_add_const (f := fun u => (γ u).2) (k : ℝ) t] at this
    exact this
  unfold tubMap normVec
  rw [hpi, hd1, hd2]
  exact Prod.ext (by ring) (by ring)
end HeliumNearbyLag1D.Winding
end WindingTubSec
section GridPolyominoSec
open Set
open scoped Classical
namespace HeliumNearbyLag1D.Grid
abbrev Cell := ℤ × ℤ
def adj4 (a b : Cell) : Prop :=
  (|a.1 - b.1| = 1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ |a.2 - b.2| = 1)
lemma adj4_symm {a b : Cell} (h : adj4 a b) : adj4 b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by rw [abs_sub_comm]; exact h1, h2.symm⟩
  · right; exact ⟨h1.symm, by rw [abs_sub_comm]; exact h2⟩
lemma adj4_add_right {a b d : Cell} (h : adj4 a b) : adj4 (a + d) (b + d) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; simp [h2]; simpa [add_sub_add_right_eq_sub] using h1
  · right; simp [h1]; simpa [add_sub_add_right_eq_sub] using h2
def Connected4 (S : Set Cell) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ adj4 x y) a b
def NoCheckerboard (S : Set Cell) : Prop :=
  ∀ i j : ℤ,
    ¬ ((i, j) ∈ S ∧ (i + 1, j + 1) ∈ S ∧ (i + 1, j) ∉ S ∧ (i, j + 1) ∉ S) ∧
    ¬ ((i, j) ∉ S ∧ (i + 1, j + 1) ∉ S ∧ (i + 1, j) ∈ S ∧ (i, j + 1) ∈ S)
def PeriodicX (N : ℤ) (S : Set Cell) : Prop :=
  ∀ i j : ℤ, (i + N, j) ∈ S ↔ (i, j) ∈ S
lemma PeriodicX.add_mul {N : ℤ} {S : Set Cell} (h : PeriodicX N S) (i j k : ℤ) :
    (i + k * N, j) ∈ S ↔ (i, j) ∈ S := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have : i + ↑(m + 1 : ℤ) * N = (i + ↑(m : ℤ) * N) + N := by ring
    rw [this, h, ih]
  | pred m ih =>
    have hp := h (i + ↑(-(m : ℤ) - 1) * N) j
    rw [show (i + ↑(-(m : ℤ) - 1) * N) + N = i + ↑(-(m : ℤ)) * N by ring] at hp
    exact hp.symm.trans ih
def IsSimpleCell (S : Set Cell) (q : Cell) : Prop :=
  q ∈ S ∧
    let r := (q.1 + 1, q.2) ∈ S
    let l := (q.1 - 1, q.2) ∈ S
    let u := (q.1, q.2 + 1) ∈ S
    let d := (q.1, q.2 - 1) ∈ S
    let ur := (q.1 + 1, q.2 + 1) ∈ S
    let ul := (q.1 - 1, q.2 + 1) ∈ S
    let dr := (q.1 + 1, q.2 - 1) ∈ S
    let dl := (q.1 - 1, q.2 - 1) ∈ S
    (d ∧ ¬l ∧ ¬r ∧ ¬u) ∨ (u ∧ ¬l ∧ ¬r ∧ ¬d) ∨ (l ∧ ¬u ∧ ¬d ∧ ¬r) ∨ (r ∧ ¬u ∧ ¬d ∧ ¬l) ∨
    (l ∧ d ∧ dl ∧ ¬r ∧ ¬u) ∨ (r ∧ d ∧ dr ∧ ¬l ∧ ¬u) ∨
    (l ∧ u ∧ ul ∧ ¬r ∧ ¬d) ∨ (r ∧ u ∧ ur ∧ ¬l ∧ ¬d) ∨
    (l ∧ d ∧ r ∧ dl ∧ dr ∧ ¬u) ∨ (l ∧ u ∧ r ∧ ul ∧ ur ∧ ¬d) ∨
    (d ∧ l ∧ u ∧ dl ∧ ul ∧ ¬r) ∨ (d ∧ r ∧ u ∧ dr ∧ ur ∧ ¬l)
lemma noCheckerboard_diff_simple {S : Set Cell} {q : Cell}
    (hnc : NoCheckerboard S) (hsim : IsSimpleCell S q) :
    NoCheckerboard (S \ {q}) := by
  intro i j
  have hmem_iff : ∀ p : Cell, p ∈ S \ {q} ↔ p ∈ S ∧ p ≠ q := fun p => by simp
  by_cases hq_near : q ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Set Cell)
  · simp only [hmem_iff]
    rcases hq_near with hq | hq | hq | hq
    ·
      have hi : i = q.1 := congrArg Prod.fst hq.symm
      have hj : j = q.2 := congrArg Prod.snd hq.symm
      subst hi hj
      rcases hsim with ⟨hqS, ht⟩
      have h00 : (q.1, q.2) = q := rfl
      have h10 : (q.1 + 1, q.2) ≠ q := by intro h; have := congrArg Prod.fst h; omega
      have h01 : (q.1, q.2 + 1) ≠ q := by intro h; have := congrArg Prod.snd h; omega
      have h11 : (q.1 + 1, q.2 + 1) ≠ q := by intro h; have := congrArg Prod.fst h; omega
      simp only [h00, h10, h01, h11, ne_eq, not_true_eq_false, and_false, not_false_eq_true,
        and_true, false_and, true_and, not_and]
      intro hne10 h11S h01S
      have hnc' := (hnc q.1 q.2).1
      rcases ht with ⟨d, l, r, u⟩ | ⟨u, l, r, d⟩ | ⟨l, u, d, r⟩ | ⟨r, u, d, l⟩ |
        ⟨l, d, dl, r, u⟩ | ⟨r, d, dr, l, u⟩ | ⟨l, u, ul, r, d⟩ | ⟨r, u, ur, l, d⟩ |
        ⟨l, d, r, dl, dr, u⟩ | ⟨l, u, r, ul, ur, d⟩ | ⟨d, l, u, dl, ul, r⟩ | ⟨d, r, u, dr, ur, l⟩ <;>
        tauto
    ·
      have hi : i = q.1 - 1 := by have := congrArg Prod.fst hq.symm; omega
      have hj : j = q.2 := congrArg Prod.snd hq.symm
      subst hi hj
      have h0 : q.1 - 1 + 1 = q.1 := by omega
      simp only [h0]
      rcases hsim with ⟨hqS, ht⟩
      have h10 : (q.1, q.2) = q := rfl
      have h00 : (q.1 - 1, q.2) ≠ q := by intro h; have := congrArg Prod.fst h; omega
      have h01 : (q.1 - 1, q.2 + 1) ≠ q := by intro h; have := congrArg Prod.fst h; omega
      have h11 : (q.1, q.2 + 1) ≠ q := by intro h; have := congrArg Prod.snd h; omega
      simp only [h10, h00, h01, h11, ne_eq, not_true_eq_false, and_false, not_false_eq_true,
        and_true, false_and, true_and, not_not, not_and]
      intro h00S h11S
      rcases ht with ⟨d, l, r, u⟩ | ⟨u, l, r, d⟩ | ⟨l, u, d, r⟩ | ⟨r, u, d, l⟩ |
        ⟨l, d, dl, r, u⟩ | ⟨r, d, dr, l, u⟩ | ⟨l, u, ul, r, d⟩ | ⟨r, u, ur, l, d⟩ |
        ⟨l, d, r, dl, dr, u⟩ | ⟨l, u, r, ul, ur, d⟩ | ⟨d, l, u, dl, ul, r⟩ | ⟨d, r, u, dr, ur, l⟩ <;>
        tauto
    ·
      have hi : i = q.1 := congrArg Prod.fst hq.symm
      have hj : j = q.2 - 1 := by have := congrArg Prod.snd hq.symm; omega
      subst hi hj
      have h0 : q.2 - 1 + 1 = q.2 := by omega
      simp only [h0]
      rcases hsim with ⟨hqS, ht⟩
      have h01 : (q.1, q.2) = q := rfl
      have h00 : (q.1, q.2 - 1) ≠ q := by intro h; have := congrArg Prod.snd h; omega
      have h10 : (q.1 + 1, q.2 - 1) ≠ q := by intro h; have := congrArg Prod.fst h; omega
      have h11 : (q.1 + 1, q.2) ≠ q := by intro h; have := congrArg Prod.fst h; omega
      simp only [h01, h00, h10, h11, ne_eq, not_true_eq_false, and_false, not_false_eq_true,
        and_true, not_not, not_and]
      intro h00S h11S
      rcases ht with ⟨d, l, r, u⟩ | ⟨u, l, r, d⟩ | ⟨l, u, d, r⟩ | ⟨r, u, d, l⟩ |
        ⟨l, d, dl, r, u⟩ | ⟨r, d, dr, l, u⟩ | ⟨l, u, ul, r, d⟩ | ⟨r, u, ur, l, d⟩ |
        ⟨l, d, r, dl, dr, u⟩ | ⟨l, u, r, ul, ur, d⟩ | ⟨d, l, u, dl, ul, r⟩ | ⟨d, r, u, dr, ur, l⟩ <;>
        tauto
    ·
      have hi : i = q.1 - 1 := by have := congrArg Prod.fst hq.symm; omega
      have hj : j = q.2 - 1 := by have := congrArg Prod.snd hq.symm; omega
      subst hi hj
      have h0 : q.1 - 1 + 1 = q.1 := by omega
      have h1 : q.2 - 1 + 1 = q.2 := by omega
      simp only [h0, h1]
      rcases hsim with ⟨hqS, ht⟩
      have h11 : (q.1, q.2) = q := rfl
      have h00 : (q.1 - 1, q.2 - 1) ≠ q := by intro h; have := congrArg Prod.fst h; omega
      have h10 : (q.1, q.2 - 1) ≠ q := by intro h; have := congrArg Prod.snd h; omega
      have h01 : (q.1 - 1, q.2) ≠ q := by intro h; have := congrArg Prod.fst h; omega
      simp only [h11, h00, h10, h01, ne_eq, not_true_eq_false, and_false, not_false_eq_true,
        and_true, false_and, true_and, not_and]
      intro h00n h10S h01S
      rcases ht with ⟨d, l, r, u⟩ | ⟨u, l, r, d⟩ | ⟨l, u, d, r⟩ | ⟨r, u, d, l⟩ |
        ⟨l, d, dl, r, u⟩ | ⟨r, d, dr, l, u⟩ | ⟨l, u, ul, r, d⟩ | ⟨r, u, ur, l, d⟩ |
        ⟨l, d, r, dl, dr, u⟩ | ⟨l, u, r, ul, ur, d⟩ | ⟨d, l, u, dl, ul, r⟩ | ⟨d, r, u, dr, ur, l⟩ <;>
        tauto
  ·
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hq_near
    have h00 : (i, j) ≠ q := Ne.symm hq_near.1
    have h10 : (i + 1, j) ≠ q := Ne.symm hq_near.2.1
    have h01 : (i, j + 1) ≠ q := Ne.symm hq_near.2.2.1
    have h11 : (i + 1, j + 1) ≠ q := Ne.symm hq_near.2.2.2
    simpa [hmem_iff, h00, h10, h01, h11] using hnc i j
lemma simple_neighbors_connected {S : Set Cell} {q a b : Cell}
    (hsim : IsSimpleCell S q) (haS : a ∈ S) (hbS : b ∈ S) (ha : adj4 q a) (hb : adj4 q b) :
    Relation.ReflTransGen (fun x y => x ∈ S \ {q} ∧ y ∈ S \ {q} ∧ adj4 x y) a b := by
  let R := fun x y => x ∈ S \ {q} ∧ y ∈ S \ {q} ∧ adj4 x y
  have hne : ∀ x : Cell, adj4 q x → x ≠ q := by
    intro x hx heq; subst heq; rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp at h1
    · simp at h2
  have hstep : ∀ x y : Cell, x ∈ S → x ≠ q → y ∈ S → y ≠ q → adj4 x y → Relation.ReflTransGen R x y :=
    fun x y hx1 hx2 hy1 hy2 hadj => Relation.ReflTransGen.single ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hadj⟩
  have hpair : ∀ (x : Cell), adj4 q x →
      x = (q.1 + 1, q.2) ∨ x = (q.1 - 1, q.2) ∨ x = (q.1, q.2 + 1) ∨ x = (q.1, q.2 - 1) := by
    intro x hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases eq_or_eq_neg_of_abs_eq h1 with h | h
      · right; left; exact Prod.ext (by omega) h2.symm
      · left; exact Prod.ext (by omega) h2.symm
    · rcases eq_or_eq_neg_of_abs_eq h2 with h | h
      · right; right; right; exact Prod.ext h1.symm (by omega)
      · right; right; left; exact Prod.ext h1.symm (by omega)
  have hl_ne : (q.1 - 1, q.2) ≠ q := by intro h; have := congrArg Prod.fst h; omega
  have hr_ne : (q.1 + 1, q.2) ≠ q := by intro h; have := congrArg Prod.fst h; omega
  have hu_ne : (q.1, q.2 + 1) ≠ q := by intro h; have := congrArg Prod.snd h; omega
  have hd_ne : (q.1, q.2 - 1) ≠ q := by intro h; have := congrArg Prod.snd h; omega
  have hdl_ne : (q.1 - 1, q.2 - 1) ≠ q := by intro h; have := congrArg Prod.fst h; omega
  have hdr_ne : (q.1 + 1, q.2 - 1) ≠ q := by intro h; have := congrArg Prod.fst h; omega
  have hul_ne : (q.1 - 1, q.2 + 1) ≠ q := by intro h; have := congrArg Prod.fst h; omega
  have hur_ne : (q.1 + 1, q.2 + 1) ≠ q := by intro h; have := congrArg Prod.fst h; omega
  have ha_eq := hpair a ha
  have hb_eq := hpair b hb
  rcases hsim with ⟨_, ht⟩
  rcases ht with ⟨d, l, r, u⟩ | ⟨u, l, r, d⟩ | ⟨l, u, d, r⟩ | ⟨r, u, d, l⟩ |
    ⟨l, d, dl, r, u⟩ | ⟨r, d, dr, l, u⟩ | ⟨l, u, ul, r, d⟩ | ⟨r, u, ur, l, d⟩ |
    ⟨l, d, r, dl, dr, u⟩ | ⟨l, u, r, ul, ur, d⟩ | ⟨d, l, u, dl, ul, r⟩ | ⟨d, r, u, dr, ur, l⟩
  all_goals
    rcases ha_eq with rfl | rfl | rfl | rfl <;> rcases hb_eq with rfl | rfl | rfl | rfl
    all_goals first
      | exact Relation.ReflTransGen.refl
      | (exfalso; tauto)
      | (exact (hstep _ _ haS hl_ne dl hdl_ne (Or.inr ⟨rfl, by simp⟩)).trans
               (hstep _ _ dl hdl_ne hbS hd_ne (Or.inl ⟨by simp, rfl⟩)))
      | (exact (hstep _ _ haS hd_ne dl hdl_ne (Or.inl ⟨by simp, rfl⟩)).trans
               (hstep _ _ dl hdl_ne hbS hl_ne (Or.inr ⟨rfl, by simp⟩)))
      | (exact (hstep _ _ haS hr_ne dr hdr_ne (Or.inr ⟨rfl, by simp⟩)).trans
               (hstep _ _ dr hdr_ne hbS hd_ne (Or.inl ⟨by simp, rfl⟩)))
      | (exact (hstep _ _ haS hd_ne dr hdr_ne (Or.inl ⟨by simp, rfl⟩)).trans
               (hstep _ _ dr hdr_ne hbS hr_ne (Or.inr ⟨rfl, by simp⟩)))
      | (exact (hstep _ _ haS hl_ne ul hul_ne (Or.inr ⟨rfl, by simp⟩)).trans
               (hstep _ _ ul hul_ne hbS hu_ne (Or.inl ⟨by simp, rfl⟩)))
      | (exact (hstep _ _ haS hu_ne ul hul_ne (Or.inl ⟨by simp, rfl⟩)).trans
               (hstep _ _ ul hul_ne hbS hl_ne (Or.inr ⟨rfl, by simp⟩)))
      | (exact (hstep _ _ haS hr_ne ur hur_ne (Or.inr ⟨rfl, by simp⟩)).trans
               (hstep _ _ ur hur_ne hbS hu_ne (Or.inl ⟨by simp, rfl⟩)))
      | (exact (hstep _ _ haS hu_ne ur hur_ne (Or.inl ⟨by simp, rfl⟩)).trans
               (hstep _ _ ur hur_ne hbS hr_ne (Or.inr ⟨rfl, by simp⟩)))
      | (exact (hstep _ _ haS hl_ne dl hdl_ne (Or.inr ⟨rfl, by simp⟩)).trans
               ((hstep _ _ dl hdl_ne d hd_ne (Or.inl ⟨by simp, rfl⟩)).trans
               ((hstep _ _ d hd_ne dr hdr_ne (Or.inl ⟨by simp, rfl⟩)).trans
               (hstep _ _ dr hdr_ne hbS hr_ne (Or.inr ⟨rfl, by simp⟩)))))
      | (exact (hstep _ _ haS hr_ne dr hdr_ne (Or.inr ⟨rfl, by simp⟩)).trans
               ((hstep _ _ dr hdr_ne d hd_ne (Or.inl ⟨by simp, rfl⟩)).trans
               ((hstep _ _ d hd_ne dl hdl_ne (Or.inl ⟨by simp, rfl⟩)).trans
               (hstep _ _ dl hdl_ne hbS hl_ne (Or.inr ⟨rfl, by simp⟩)))))
      | (exact (hstep _ _ haS hl_ne ul hul_ne (Or.inr ⟨rfl, by simp⟩)).trans
               ((hstep _ _ ul hul_ne u hu_ne (Or.inl ⟨by simp, rfl⟩)).trans
               ((hstep _ _ u hu_ne ur hur_ne (Or.inl ⟨by simp, rfl⟩)).trans
               (hstep _ _ ur hur_ne hbS hr_ne (Or.inr ⟨rfl, by simp⟩)))))
      | (exact (hstep _ _ haS hr_ne ur hur_ne (Or.inr ⟨rfl, by simp⟩)).trans
               ((hstep _ _ ur hur_ne u hu_ne (Or.inl ⟨by simp, rfl⟩)).trans
               ((hstep _ _ u hu_ne ul hul_ne (Or.inl ⟨by simp, rfl⟩)).trans
               (hstep _ _ ul hul_ne hbS hl_ne (Or.inr ⟨rfl, by simp⟩)))))
      | (exact (hstep _ _ haS hd_ne dl hdl_ne (Or.inl ⟨by simp, rfl⟩)).trans
               ((hstep _ _ dl hdl_ne l hl_ne (Or.inr ⟨rfl, by simp⟩)).trans
               ((hstep _ _ l hl_ne ul hul_ne (Or.inr ⟨rfl, by simp⟩)).trans
               (hstep _ _ ul hul_ne hbS hu_ne (Or.inl ⟨by simp, rfl⟩)))))
      | (exact (hstep _ _ haS hu_ne ul hul_ne (Or.inl ⟨by simp, rfl⟩)).trans
               ((hstep _ _ ul hul_ne l hl_ne (Or.inr ⟨rfl, by simp⟩)).trans
               ((hstep _ _ l hl_ne dl hdl_ne (Or.inr ⟨rfl, by simp⟩)).trans
               (hstep _ _ dl hdl_ne hbS hd_ne (Or.inl ⟨by simp, rfl⟩)))))
      | (exact (hstep _ _ haS hd_ne dr hdr_ne (Or.inl ⟨by simp, rfl⟩)).trans
               ((hstep _ _ dr hdr_ne r hr_ne (Or.inr ⟨rfl, by simp⟩)).trans
               ((hstep _ _ r hr_ne ur hur_ne (Or.inr ⟨rfl, by simp⟩)).trans
               (hstep _ _ ur hur_ne hbS hu_ne (Or.inl ⟨by simp, rfl⟩)))))
      | (exact (hstep _ _ haS hu_ne ur hur_ne (Or.inl ⟨by simp, rfl⟩)).trans
               ((hstep _ _ ur hur_ne r hr_ne (Or.inr ⟨rfl, by simp⟩)).trans
               ((hstep _ _ r hr_ne dr hdr_ne (Or.inr ⟨rfl, by simp⟩)).trans
               (hstep _ _ dr hdr_ne hbS hd_ne (Or.inl ⟨by simp, rfl⟩)))))
lemma connected4_diff_simple {S : Set Cell} {q : Cell}
    (hconn : Connected4 S) (hsim : IsSimpleCell S q) :
    Connected4 (S \ {q}) := by
  let R := fun x y => x ∈ S ∧ y ∈ S ∧ adj4 x y
  let R' := fun x y => x ∈ S \ {q} ∧ y ∈ S \ {q} ∧ adj4 x y
  have hreroute : ∀ {x y : Cell}, Relation.ReflTransGen R x y →
      (x ∈ S \ {q} → y ∈ S \ {q} → Relation.ReflTransGen R' x y) ∧
      (∀ p : Cell, p ∈ S \ {q} → adj4 p x → y ∈ S \ {q} → Relation.ReflTransGen R' p y) := by
    intro x y hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨fun _ _ => Relation.ReflTransGen.refl, fun p hp hpx hy => ?_⟩
      exact Relation.ReflTransGen.single ⟨hp, hy, hpx⟩
    | @head u w huw hwy ih =>
      constructor
      · intro hu hy
        by_cases hw : w = q
        · subst hw
          exact ih.2 u hu huw.2.2 hy
        · exact (Relation.ReflTransGen.single ⟨hu, ⟨huw.2.1, hw⟩, huw.2.2⟩).trans (ih.1 ⟨huw.2.1, hw⟩ hy)
      · intro p hp hpu hy
        by_cases hu : u = q
        · subst hu
          by_cases hw : w = u
          · rw [hw] at hwy ih
            exact ih.2 p hp hpu hy
          · have hpw := simple_neighbors_connected hsim hp.1 huw.2.1 (adj4_symm hpu) huw.2.2
            exact hpw.trans (ih.1 ⟨huw.2.1, hw⟩ hy)
        · by_cases hw : w = q
          · rw [hw] at ih
            exact (Relation.ReflTransGen.single ⟨hp, ⟨huw.1, hu⟩, hpu⟩).trans (ih.2 u ⟨huw.1, hu⟩ (hw ▸ huw.2.2) hy)
          · exact (Relation.ReflTransGen.single ⟨hp, ⟨huw.1, hu⟩, hpu⟩).trans
              ((Relation.ReflTransGen.single ⟨⟨huw.1, hu⟩, ⟨huw.2.1, hw⟩, huw.2.2⟩).trans (ih.1 ⟨huw.2.1, hw⟩ hy))
  intro a ha b hb
  exact (hreroute (hconn a ha.1 b hb.1)).1 ha hb
lemma connected4_compl_diff_simple {S : Set Cell} {q : Cell}
    (hcconn : Connected4 Sᶜ) (hsim : IsSimpleCell S q) :
    Connected4 (S \ {q})ᶜ := by
  have hex_out : ∃ w : Cell, w ∈ Sᶜ ∧ adj4 q w := by
    rcases hsim with ⟨_, ht⟩
    rcases ht with ⟨d, l, r, u⟩ | ⟨u, l, r, d⟩ | ⟨l, u, d, r⟩ | ⟨r, u, d, l⟩ |
      ⟨l, d, dl, r, u⟩ | ⟨r, d, dr, l, u⟩ | ⟨l, u, ul, r, d⟩ | ⟨r, u, ur, l, d⟩ |
      ⟨l, d, r, dl, dr, u⟩ | ⟨l, u, r, ul, ur, d⟩ | ⟨d, l, u, dl, ul, r⟩ | ⟨d, r, u, dr, ur, l⟩
    all_goals first
      | exact ⟨(q.1, q.2 + 1), by assumption, Or.inr ⟨rfl, by simp⟩⟩
      | exact ⟨(q.1, q.2 - 1), by assumption, Or.inr ⟨rfl, by simp⟩⟩
      | exact ⟨(q.1 + 1, q.2), by assumption, Or.inl ⟨by simp, rfl⟩⟩
      | exact ⟨(q.1 - 1, q.2), by assumption, Or.inl ⟨by simp, rfl⟩⟩
  obtain ⟨w, hw, hqw⟩ := hex_out
  let R := fun x y => x ∈ Sᶜ ∧ y ∈ Sᶜ ∧ adj4 x y
  let R' := fun x y => x ∈ (S \ {q})ᶜ ∧ y ∈ (S \ {q})ᶜ ∧ adj4 x y
  have hsub : Sᶜ ⊆ (S \ {q})ᶜ := fun _ hx h => hx h.1
  have hq_mem : q ∈ (S \ {q})ᶜ := fun h => h.2 rfl
  have hstep : ∀ {x y : Cell}, Relation.ReflTransGen R x y → Relation.ReflTransGen R' x y :=
    fun h => Relation.ReflTransGen.mono (fun _ _ hr => ⟨hsub hr.1, hsub hr.2.1, hr.2.2⟩) _ _ h
  intro a ha b hb
  have ha' : a ∈ Sᶜ ∨ a = q := by
    by_cases h : a = q
    · exact Or.inr h
    · left; intro hS; exact ha ⟨hS, h⟩
  have hb' : b ∈ Sᶜ ∨ b = q := by
    by_cases h : b = q
    · exact Or.inr h
    · left; intro hS; exact hb ⟨hS, h⟩
  rcases ha' with haS | rfl <;> rcases hb' with hbS | rfl
  · exact hstep (hcconn a haS b hbS)
  · exact (hstep (hcconn a haS w hw)).trans (Relation.ReflTransGen.single ⟨hsub hw, hq_mem, adj4_symm hqw⟩)
  · exact (Relation.ReflTransGen.single ⟨hq_mem, hsub hw, hqw⟩).trans (hstep (hcconn w hw b hbS))
  · exact Relation.ReflTransGen.refl
def crossStep (p a b : Cell) : ℤ :=
  if a.2 > p.2 ∧ b.2 > p.2 then
    if a.1 = p.1 ∧ b.1 = p.1 + 1 then 1
    else if a.1 = p.1 + 1 ∧ b.1 = p.1 then -1
    else 0
  else 0
private def vertIndZ (p v : Cell) : ℤ :=
  if v.1 = p.1 + 1 ∧ v.2 > p.2 then 1 else 0
def edgeV (p a b : Cell) : ℤ :=
  if a = (p.1 + 1, p.2) ∧ b = (p.1 + 1, p.2 + 1) then 1
  else if a = (p.1 + 1, p.2 + 1) ∧ b = (p.1 + 1, p.2) then -1
  else 0
def edgeH (p a b : Cell) : ℤ :=
  if a = (p.1 + 1, p.2 + 1) ∧ b = (p.1, p.2 + 1) then 1
  else if a = (p.1, p.2 + 1) ∧ b = (p.1 + 1, p.2 + 1) then -1
  else 0
lemma crossStep_horiz_diff {p a b : Cell} (hadj : adj4 a b) :
    crossStep (p.1 + 1, p.2) a b - crossStep p a b =
      vertIndZ p a - vertIndZ p b + edgeV p a b := by
  unfold crossStep vertIndZ edgeV
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hEV : ¬ (a = (p.1 + 1, p.2) ∧ b = (p.1 + 1, p.2 + 1)) ∧
               ¬ (a = (p.1 + 1, p.2 + 1) ∧ b = (p.1 + 1, p.2)) :=
      ⟨fun ⟨h1, h2⟩ => by have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; omega,
       fun ⟨h1, h2⟩ => by have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; omega⟩
    simp only [hEV.1, hEV.2, ↓reduceIte, add_zero]
    have hxy : b.1 = a.1 + 1 ∨ b.1 = a.1 - 1 := by
      rcases eq_or_eq_neg_of_abs_eq hx with h | h <;> [right; left] <;> omega
    rcases hxy with h | h <;> by_cases hgt : b.2 > p.2 <;>
      split_ifs <;> try omega
  · have hvv : b.2 = a.2 + 1 ∨ b.2 = a.2 - 1 := by
      rcases eq_or_eq_neg_of_abs_eq hy with h | h <;> [right; left] <;> omega
    have hne_c : ¬ (a.1 = p.1 ∧ b.1 = p.1 + 1) ∧ ¬ (a.1 = p.1 + 1 ∧ b.1 = p.1) ∧
                 ¬ (a.1 = p.1 + 1 ∧ b.1 = p.1 + 1 + 1) ∧ ¬ (a.1 = p.1 + 1 + 1 ∧ b.1 = p.1 + 1) :=
      ⟨fun ⟨h1, h2⟩ => by omega, fun ⟨h1, h2⟩ => by omega,
       fun ⟨h1, h2⟩ => by omega, fun ⟨h1, h2⟩ => by omega⟩
    simp only [hne_c.1, hne_c.2.1, hne_c.2.2.1, hne_c.2.2.2, ↓reduceIte, ite_self, sub_self]
    rcases hvv with h | h
    · by_cases hca : a.1 = p.1 + 1
      · have hcb : b.1 = p.1 + 1 := hx.symm.trans hca
        by_cases h1 : a.2 = p.2
        · have hae : a = (p.1 + 1, p.2) := Prod.ext hca h1
          have hbe : b = (p.1 + 1, p.2 + 1) := Prod.ext hcb (by omega)
          rw [hae, hbe]; simp
        · have hne1 : ¬ (a = (p.1 + 1, p.2) ∧ b = (p.1 + 1, p.2 + 1)) := fun ⟨ha', _⟩ => h1 (by have := congrArg Prod.snd ha'; simpa using this)
          have hne2 : ¬ (a = (p.1 + 1, p.2 + 1) ∧ b = (p.1 + 1, p.2)) := fun ⟨ha', hb'⟩ => by
            have := congrArg Prod.snd ha'; have := congrArg Prod.snd hb'; omega
          simp only [hne1, hne2, ↓reduceIte, add_zero, hca, hcb, true_and]
          by_cases hgt : a.2 > p.2
          · simp [hgt, show b.2 > p.2 by omega]
          · simp [hgt, show ¬ b.2 > p.2 by omega]
      · simp [hca, show b.1 ≠ p.1 + 1 from fun hb => hca (hx.trans hb),
          show ¬ (a = (p.1 + 1, p.2) ∧ b = (p.1 + 1, p.2 + 1)) from fun ⟨ha', _⟩ => hca (by simpa using congrArg Prod.fst ha'),
          show ¬ (a = (p.1 + 1, p.2 + 1) ∧ b = (p.1 + 1, p.2)) from fun ⟨ha', _⟩ => hca (by simpa using congrArg Prod.fst ha')]
    · by_cases hca : a.1 = p.1 + 1
      · have hcb : b.1 = p.1 + 1 := hx.symm.trans hca
        by_cases h1 : b.2 = p.2
        · have hbe : b = (p.1 + 1, p.2) := Prod.ext hcb h1
          have hae : a = (p.1 + 1, p.2 + 1) := Prod.ext hca (by omega)
          rw [hae, hbe]; simp
        · have hne1 : ¬ (a = (p.1 + 1, p.2) ∧ b = (p.1 + 1, p.2 + 1)) := fun ⟨ha', hb'⟩ => by
            have := congrArg Prod.snd ha'; have := congrArg Prod.snd hb'; omega
          have hne2 : ¬ (a = (p.1 + 1, p.2 + 1) ∧ b = (p.1 + 1, p.2)) := fun ⟨_, hb'⟩ => h1 (by have := congrArg Prod.snd hb'; simpa using this)
          simp only [hne1, hne2, ↓reduceIte, add_zero, hca, hcb, true_and]
          by_cases hgt : b.2 > p.2
          · simp [hgt, show a.2 > p.2 by omega]
          · simp [hgt, show ¬ a.2 > p.2 by omega]
      · simp [hca, show b.1 ≠ p.1 + 1 from fun hb => hca (hx.trans hb),
          show ¬ (a = (p.1 + 1, p.2) ∧ b = (p.1 + 1, p.2 + 1)) from fun ⟨ha', _⟩ => hca (by simpa using congrArg Prod.fst ha'),
          show ¬ (a = (p.1 + 1, p.2 + 1) ∧ b = (p.1 + 1, p.2)) from fun ⟨ha', _⟩ => hca (by simpa using congrArg Prod.fst ha')]
lemma crossStep_vert_diff {p a b : Cell} (hadj : adj4 a b) :
    crossStep (p.1, p.2 + 1) a b - crossStep p a b = edgeH p a b := by
  unfold crossStep edgeH
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hxy : b.1 = a.1 + 1 ∨ b.1 = a.1 - 1 := by
      rcases eq_or_eq_neg_of_abs_eq hx with h | h <;> [right; left] <;> omega
    rcases hxy with h | h
    · by_cases ha1 : a.1 = p.1
      · have hb1 : b.1 = p.1 + 1 := by omega
        by_cases hya : a.2 = p.2 + 1
        · have hae : a = (p.1, p.2 + 1) := Prod.ext ha1 hya
          have hbe : b = (p.1 + 1, p.2 + 1) := Prod.ext hb1 (hy.symm.trans hya)
          rw [hae, hbe]; simp [show ¬ (p.1 = p.1 + 1) by omega]
        · have hne1 : ¬ (a = (p.1 + 1, p.2 + 1) ∧ b = (p.1, p.2 + 1)) := fun ⟨ha', _⟩ => by
            have := congrArg Prod.fst ha'; dsimp at this; omega
          have hne2 : ¬ (a = (p.1, p.2 + 1) ∧ b = (p.1 + 1, p.2 + 1)) := fun ⟨ha', _⟩ => hya (by simpa using congrArg Prod.snd ha')
          simp only [hne1, hne2, ↓reduceIte, ha1, hb1, ← hy, and_self]
          by_cases hgt : a.2 > p.2
          · simp [hgt, show a.2 > p.2 + 1 by omega]
          · simp [hgt, show ¬ a.2 > p.2 + 1 by omega]
      · have hne_r : ¬ (a.1 = p.1 + 1 ∧ b.1 = p.1) := fun ⟨h1, h2⟩ => by omega
        have hne1 : ¬ (a = (p.1 + 1, p.2 + 1) ∧ b = (p.1, p.2 + 1)) := fun ⟨ha', hb'⟩ => by
          have := congrArg Prod.fst ha'; have := congrArg Prod.fst hb'; dsimp at *; omega
        have hne2 : ¬ (a = (p.1, p.2 + 1) ∧ b = (p.1 + 1, p.2 + 1)) := fun ⟨ha', _⟩ => ha1 (by simpa using congrArg Prod.fst ha')
        simp [ha1, hne_r, hne1, hne2]
    · by_cases ha1 : a.1 = p.1 + 1
      · have hb1 : b.1 = p.1 := by omega
        by_cases hya : a.2 = p.2 + 1
        · have hae : a = (p.1 + 1, p.2 + 1) := Prod.ext ha1 hya
          have hbe : b = (p.1, p.2 + 1) := Prod.ext hb1 (hy.symm.trans hya)
          rw [hae, hbe]; simp [show ¬ (p.1 + 1 = p.1) by omega]
        · have hne1 : ¬ (a = (p.1 + 1, p.2 + 1) ∧ b = (p.1, p.2 + 1)) := fun ⟨ha', _⟩ => hya (by simpa using congrArg Prod.snd ha')
          have hne2 : ¬ (a = (p.1, p.2 + 1) ∧ b = (p.1 + 1, p.2 + 1)) := fun ⟨ha', hb'⟩ => by
            have := congrArg Prod.fst ha'; have := congrArg Prod.fst hb'; dsimp at *; omega
          simp only [hne1, hne2, ↓reduceIte, ha1, hb1, ← hy, and_self]
          by_cases hgt : a.2 > p.2
          · simp [hgt, show a.2 > p.2 + 1 by omega]
          · simp [hgt, show ¬ a.2 > p.2 + 1 by omega]
      · have hne_l : ¬ (a.1 = p.1 ∧ b.1 = p.1 + 1) := fun ⟨h1, h2⟩ => by omega
        have hne1 : ¬ (a = (p.1 + 1, p.2 + 1) ∧ b = (p.1, p.2 + 1)) := fun ⟨ha', _⟩ => ha1 (by simpa using congrArg Prod.fst ha')
        have hne2 : ¬ (a = (p.1, p.2 + 1) ∧ b = (p.1 + 1, p.2 + 1)) := fun ⟨ha', hb'⟩ => by
          have := congrArg Prod.fst ha'; have := congrArg Prod.fst hb'; dsimp at *; omega
        simp [ha1, hne_l, hne1, hne2]
  · have hEH : ¬ (a = (p.1 + 1, p.2 + 1) ∧ b = (p.1, p.2 + 1)) ∧
               ¬ (a = (p.1, p.2 + 1) ∧ b = (p.1 + 1, p.2 + 1)) :=
      ⟨fun ⟨h1, h2⟩ => by have := congrArg Prod.fst h1; have := congrArg Prod.fst h2; omega,
       fun ⟨h1, h2⟩ => by have := congrArg Prod.fst h1; have := congrArg Prod.fst h2; omega⟩
    simp [hEH.1, hEH.2, show ¬ (a.1 = p.1 ∧ b.1 = p.1 + 1) from fun ⟨h1, h2⟩ => by omega,
      show ¬ (a.1 = p.1 + 1 ∧ b.1 = p.1) from fun ⟨h1, h2⟩ => by omega]
def walkSum (f : Cell → Cell → ℤ) : Cell → List Cell → ℤ
  | _, [] => 0
  | a, b :: rest => f a b + walkSum f b rest
def IsWalk4 : Cell → List Cell → Cell → Prop
  | a, [], t => a = t
  | a, b :: rest, t => adj4 a b ∧ IsWalk4 b rest t
lemma walkSum_sub (f g : Cell → Cell → ℤ) (a : Cell) (l : List Cell) :
    walkSum f a l - walkSum g a l = walkSum (fun x y => f x y - g x y) a l := by
  induction l generalizing a with
  | nil => simp [walkSum]
  | cons b rest ih =>
    simp only [walkSum, ← ih]; ring
lemma walkSum_add (f g : Cell → Cell → ℤ) (a : Cell) (l : List Cell) :
    walkSum (fun x y => f x y + g x y) a l = walkSum f a l + walkSum g a l := by
  induction l generalizing a with
  | nil => simp [walkSum]
  | cons b rest ih =>
    simp only [walkSum, ih]; ring
lemma walkSum_telescope (h : Cell → ℤ) {a t : Cell} {l : List Cell} (hw : IsWalk4 a l t) :
    walkSum (fun x y => h x - h y) a l = h a - h t := by
  induction l generalizing a with
  | nil => dsimp [IsWalk4] at hw; subst hw; simp [walkSum]
  | cons b rest ih =>
    simp only [walkSum, ih hw.2]; ring
lemma walkSum_congr_of_walk {f g : Cell → Cell → ℤ} {a t : Cell} {l : List Cell}
    (hw : IsWalk4 a l t) (hfg : ∀ x y, adj4 x y → f x y = g x y) :
    walkSum f a l = walkSum g a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih => simp [walkSum, hfg a b hw.1, ih hw.2]
lemma walkSum_horiz_diff {p a : Cell} {l : List Cell} (hw : IsWalk4 a l a) :
    walkSum (crossStep (p.1 + 1, p.2)) a l - walkSum (crossStep p) a l =
      walkSum (edgeV p) a l := by
  rw [walkSum_sub]
  have heq := walkSum_congr_of_walk hw fun x y hxy => crossStep_horiz_diff (p := p) hxy
  rw [heq, walkSum_add, walkSum_telescope (vertIndZ p) hw, sub_self, zero_add]
lemma walkSum_vert_diff {p a : Cell} {l : List Cell} (hw : IsWalk4 a l a) :
    walkSum (crossStep (p.1, p.2 + 1)) a l - walkSum (crossStep p) a l =
      walkSum (edgeH p) a l := by
  rw [walkSum_sub]
  exact walkSum_congr_of_walk hw fun x y hxy => crossStep_vert_diff (p := p) hxy
lemma walkSum_eq_zero_of_not_mem (f : Cell → Cell → ℤ) {a : Cell} {l : List Cell}
    (hz : ∀ x ∈ a :: l, ∀ y ∈ a :: l, f x y = 0) :
    walkSum f a l = 0 := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [walkSum, hz a (by simp) b (by simp), zero_add]
    exact ih fun x hx y hy => hz x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
lemma walkSum_crossStep_dual_cell {S : Set Cell} {a w : Cell} {l : List Cell}
    (hw : IsWalk4 a l a) (hinS : ∀ v ∈ a :: l, v ∈ S) (hwC : w ∈ Sᶜ) :
    walkSum (crossStep (w.1 - 1, w.2)) a l = walkSum (crossStep w) a l ∧
    walkSum (crossStep (w.1 - 1, w.2 - 1)) a l = walkSum (crossStep w) a l ∧
    walkSum (crossStep (w.1, w.2 - 1)) a l = walkSum (crossStep w) a l := by
  have hV : ∀ p : Cell, (p.1 + 1, p.2) = w ∨ (p.1 + 1, p.2 + 1) = w →
      walkSum (crossStep (p.1 + 1, p.2)) a l = walkSum (crossStep p) a l := by
    intro p hp
    have hd := walkSum_horiz_diff (p := p) hw
    have h0 : walkSum (edgeV p) a l = 0 := walkSum_eq_zero_of_not_mem _ fun x hx y hy => by
      unfold edgeV
      split_ifs with h1 h2
      · exfalso; rcases hp with hp | hp
        · exact hwC (hp ▸ h1.1 ▸ hinS x hx)
        · exact hwC (hp ▸ h1.2 ▸ hinS y hy)
      · exfalso; rcases hp with hp | hp
        · exact hwC (hp ▸ h2.2 ▸ hinS y hy)
        · exact hwC (hp ▸ h2.1 ▸ hinS x hx)
      · rfl
    linarith
  have hH : ∀ p : Cell, (p.1 + 1, p.2 + 1) = w ∨ (p.1, p.2 + 1) = w →
      walkSum (crossStep (p.1, p.2 + 1)) a l = walkSum (crossStep p) a l := by
    intro p hp
    have hd := walkSum_vert_diff (p := p) hw
    have h0 : walkSum (edgeH p) a l = 0 := walkSum_eq_zero_of_not_mem _ fun x hx y hy => by
      unfold edgeH
      split_ifs with h1 h2
      · exfalso; rcases hp with hp | hp
        · exact hwC (hp ▸ h1.1 ▸ hinS x hx)
        · exact hwC (hp ▸ h1.2 ▸ hinS y hy)
      · exfalso; rcases hp with hp | hp
        · exact hwC (hp ▸ h2.2 ▸ hinS y hy)
        · exact hwC (hp ▸ h2.1 ▸ hinS x hx)
      · rfl
    linarith
  have e1 : walkSum (crossStep w) a l = walkSum (crossStep (w.1 - 1, w.2)) a l := by
    simpa [sub_add_cancel] using hV (w.1 - 1, w.2) (Or.inl (Prod.ext (by ring) rfl))
  have e2 : walkSum (crossStep w) a l = walkSum (crossStep (w.1, w.2 - 1)) a l := by
    simpa [sub_add_cancel] using hH (w.1, w.2 - 1) (Or.inr (Prod.ext rfl (by ring)))
  have e3 : walkSum (crossStep (w.1 - 1, w.2)) a l = walkSum (crossStep (w.1 - 1, w.2 - 1)) a l := by
    simpa [sub_add_cancel] using hH (w.1 - 1, w.2 - 1) (Or.inl (Prod.ext (by ring) (by ring)))
  exact ⟨e1.symm, e3.symm.trans e1.symm, e2.symm⟩
lemma walkSum_crossStep_eq_of_connected4_compl {S : Set Cell} {a c d : Cell} {l : List Cell}
    (hw : IsWalk4 a l a) (hinS : ∀ v ∈ a :: l, v ∈ S)
    (hconn : Relation.ReflTransGen (fun x y => x ∈ Sᶜ ∧ y ∈ Sᶜ ∧ adj4 x y) c d) :
    walkSum (crossStep c) a l = walkSum (crossStep d) a l := by
  induction hconn with
  | refl => rfl
  | @tail u v _ huv ih =>
    rw [ih]
    have hu := walkSum_crossStep_dual_cell hw hinS huv.1
    have hv := walkSum_crossStep_dual_cell hw hinS huv.2.1
    rcases huv.2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases eq_or_eq_neg_of_abs_eq hx with h | h
      · have hve : v = (u.1 - 1, u.2) := Prod.ext (by omega) hy.symm
        rw [hve]; exact hu.1.symm
      · have hue : u = (v.1 - 1, v.2) := Prod.ext (by omega) hy
        rw [hue]; exact hv.1
    · rcases eq_or_eq_neg_of_abs_eq hy with h | h
      · have hve : v = (u.1, u.2 - 1) := Prod.ext hx.symm (by omega)
        rw [hve]; exact hu.2.2.symm
      · have hue : u = (v.1, v.2 - 1) := Prod.ext hx (by omega)
        rw [hue]; exact hv.2.2
lemma exists_nodup_walk4 {R : Cell → Cell → Prop} {a b : Cell}
    (hR : ∀ x y, R x y → adj4 x y)
    (h : Relation.ReflTransGen R a b) :
    ∃ l : List Cell, IsWalk4 a l b ∧ (a :: l).Nodup ∧ (∀ x ∈ a :: l, x = a ∨ ∃ y, R y x) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl, by simp, by simp⟩
  | @head u v huv _ ih =>
    obtain ⟨l, hwl, hnd, hmem⟩ := ih
    by_cases hu : u ∈ v :: l
    ·
      have hcut : ∀ (x : Cell) (xs : List Cell), IsWalk4 x xs b → (x :: xs).Nodup → u ∈ x :: xs →
          ∃ l' : List Cell, IsWalk4 u l' b ∧ (u :: l').Nodup ∧ ∀ z ∈ u :: l', z ∈ x :: xs := by
        intro x xs
        induction xs generalizing x with
        | nil =>
          intro h1 _ hm
          simp at hm; subst hm
          exact ⟨[], h1, by simp, by simp⟩
        | cons y ys ihs =>
          intro h1 h2 hm
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hmy
          · exact ⟨y :: ys, h1, h2, fun _ hz => hz⟩
          · obtain ⟨l', hwl', hnd', hsub⟩ := ihs y h1.2 (List.nodup_cons.mp h2).2 (List.mem_cons.mpr hmy)
            exact ⟨l', hwl', hnd', fun z hz => List.mem_cons_of_mem x (hsub z hz)⟩
      obtain ⟨l', hwl', hnd', hsub⟩ := hcut v l hwl hnd hu
      refine ⟨l', hwl', hnd', fun z hz => ?_⟩
      rcases hmem z (hsub z hz) with rfl | ⟨y, hy⟩
      · exact Or.inr ⟨u, huv⟩
      · exact Or.inr ⟨y, hy⟩
    · refine ⟨v :: l, ⟨hR u v huv, hwl⟩, List.nodup_cons.mpr ⟨hu, hnd⟩, fun z hz => ?_⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hzl
      · exact Or.inl rfl
      · exact Or.inr ⟨u, huv⟩
      · rcases hmem z (List.mem_cons_of_mem v hzl) with rfl | ⟨y, hy⟩
        · exact Or.inr ⟨u, huv⟩
        · exact Or.inr ⟨y, hy⟩
private lemma not_conn_of_sep_edge {S D : Set Cell} {q a b c d : Cell}
    (hcconn : Connected4 Sᶜ)
    (hq : q ∈ S) (hqD : q ∈ D) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ Sᶜ) (hd : d ∈ Sᶜ)
    (hqa : adj4 q a) (hqb : adj4 q b) (hab_ne : a ≠ b)
    (hsep : ∃ (p1 p2 : Cell),
      (p1 = c ∨ p1 = (c.1 - 1, c.2) ∨ p1 = (c.1 - 1, c.2 - 1) ∨ p1 = (c.1, c.2 - 1)) ∧
      (p2 = d ∨ p2 = (d.1 - 1, d.2) ∨ p2 = (d.1 - 1, d.2 - 1) ∨ p2 = (d.1, d.2 - 1)) ∧
      ((p1 = (p2.1, p2.2 + 1) ∧ edgeH p2 q a ≠ 0) ∨
       (p2 = (p1.1, p1.2 + 1) ∧ edgeH p1 q a ≠ 0) ∨
       (p1 = (p2.1 + 1, p2.2) ∧ edgeV p2 q a ≠ 0) ∨
       (p2 = (p1.1 + 1, p1.2) ∧ edgeV p1 q a ≠ 0))) :
    ¬ Relation.ReflTransGen (fun x y => x ∈ S \ D ∧ y ∈ S \ D ∧ adj4 x y) a b := by
  intro hab
  obtain ⟨p1, p2, hp1c, hp2d, hstep⟩ := hsep
  obtain ⟨l, hwl, _, hmem⟩ := exists_nodup_walk4 (fun _ _ h => h.2.2) hab
  have ha_ne_q : a ≠ q := fun h => by
    subst h; rcases hqa with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp at h1
    · simp at h2
  have hb_ne_q : b ≠ q := fun h => by
    subst h; rcases hqb with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp at h1
    · simp at h2
  let Γ := l ++ [q, a]
  have hwΓ : IsWalk4 a Γ a := by
    have happ : ∀ (x : Cell) (xs : List Cell), IsWalk4 x xs b → IsWalk4 x (xs ++ [q, a]) a := by
      intro x xs
      induction xs generalizing x with
      | nil => intro hx; subst hx; exact ⟨adj4_symm hqb, hqa, rfl⟩
      | cons y ys ih => intro hx; exact ⟨hx.1, ih y hx.2⟩
    exact happ a l hwl
  have hinS : ∀ v ∈ a :: Γ, v ∈ S := by
    intro v hv
    simp only [Γ, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hvl | hqv | hav | hf
    · exact ha
    · rcases hmem v (List.mem_cons_of_mem a hvl) with rfl | ⟨_, hy⟩
      · exact ha
      · exact hy.2.1.1
    · rw [hqv]; exact hq
    · rw [hav]; exact ha
    · cases hf
  have hnoq : q ∉ a :: l := by
    intro hm
    rcases hmem q hm with h | ⟨_, hy⟩
    · exact ha_ne_q h.symm
    · exact hy.2.1.2 hqD
  have hsum_single : ∀ f : Cell → Cell → ℤ,
      (∀ x y, (x = q ∧ y = a) ∨ (x = a ∧ y = q) ∨ f x y = 0) →
      walkSum f a Γ = f q a := by
    intro f hf
    have hsplit : ∀ (x : Cell) (xs : List Cell), (∀ v ∈ x :: xs, v ≠ q) →
        IsWalk4 x xs b → walkSum f x (xs ++ [q, a]) = f b q + f q a := by
      intro x xs
      induction xs generalizing x with
      | nil => intro _ hx; subst hx; simp [walkSum]
      | cons y ys ih =>
        intro hne hx
        have hfx : f x y = 0 := by
          rcases hf x y with ⟨h1, _⟩ | ⟨_, h2⟩ | h0
          · exact absurd h1 (hne x (by simp))
          · exact absurd h2 (hne y (by simp))
          · exact h0
        simp only [List.cons_append, walkSum, hfx, zero_add]
        exact ih y (fun v hv => hne v (List.mem_cons_of_mem x hv)) hx.2
    have hbq0 : f b q = 0 := by
      rcases hf b q with ⟨h1, _⟩ | ⟨h2, _⟩ | h0
      · exact absurd h1 hb_ne_q
      · exact absurd h2.symm hab_ne
      · exact h0
    rw [hsplit a l (fun v hv h => hnoq (h ▸ hv)) hwl, hbq0, zero_add]
  have hH_van : ∀ p x y, edgeH p q a ≠ 0 → (x = q ∧ y = a) ∨ (x = a ∧ y = q) ∨ edgeH p x y = 0 := by
    intro p x y hne
    unfold edgeH at hne ⊢
    by_cases h1 : x = (p.1 + 1, p.2 + 1) ∧ y = (p.1, p.2 + 1)
    · split_ifs at hne with ha1 ha2
      · left; exact ⟨h1.1.trans ha1.1.symm, h1.2.trans ha1.2.symm⟩
      · right; left; exact ⟨h1.1.trans ha2.2.symm, h1.2.trans ha2.1.symm⟩
      · exact absurd rfl hne
    · by_cases h2 : x = (p.1, p.2 + 1) ∧ y = (p.1 + 1, p.2 + 1)
      · split_ifs at hne with ha1 ha2
        · right; left; exact ⟨h2.1.trans ha1.2.symm, h2.2.trans ha1.1.symm⟩
        · left; exact ⟨h2.1.trans ha2.1.symm, h2.2.trans ha2.2.symm⟩
        · exact absurd rfl hne
      · right; right; simp [h1, h2]
  have hV_van : ∀ p x y, edgeV p q a ≠ 0 → (x = q ∧ y = a) ∨ (x = a ∧ y = q) ∨ edgeV p x y = 0 := by
    intro p x y hne
    unfold edgeV at hne ⊢
    by_cases h1 : x = (p.1 + 1, p.2) ∧ y = (p.1 + 1, p.2 + 1)
    · split_ifs at hne with ha1 ha2
      · left; exact ⟨h1.1.trans ha1.1.symm, h1.2.trans ha1.2.symm⟩
      · right; left; exact ⟨h1.1.trans ha2.2.symm, h1.2.trans ha2.1.symm⟩
      · exact absurd rfl hne
    · by_cases h2 : x = (p.1 + 1, p.2 + 1) ∧ y = (p.1 + 1, p.2)
      · split_ifs at hne with ha1 ha2
        · right; left; exact ⟨h2.1.trans ha1.2.symm, h2.2.trans ha1.1.symm⟩
        · left; exact ⟨h2.1.trans ha2.1.symm, h2.2.trans ha2.2.symm⟩
        · exact absurd rfl hne
      · right; right; simp [h1, h2]
  have hdual_eq : walkSum (crossStep p1) a Γ = walkSum (crossStep p2) a Γ := by
    have h1 := walkSum_crossStep_dual_cell hwΓ hinS hc
    have h2 := walkSum_crossStep_dual_cell hwΓ hinS hd
    have hp1 : walkSum (crossStep p1) a Γ = walkSum (crossStep c) a Γ := by
      rcases hp1c with rfl | rfl | rfl | rfl
      · rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2
    have hp2 : walkSum (crossStep p2) a Γ = walkSum (crossStep d) a Γ := by
      rcases hp2d with rfl | rfl | rfl | rfl
      · rfl
      · exact h2.1
      · exact h2.2.1
      · exact h2.2.2
    rw [hp1, hp2]
    exact walkSum_crossStep_eq_of_connected4_compl hwΓ hinS (hcconn c hc d hd)
  rcases hstep with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, hne⟩
  · have := walkSum_vert_diff (p := p2) hwΓ
    have := hsum_single (edgeH p2) (fun x y => hH_van p2 x y hne); omega
  · have := walkSum_vert_diff (p := p1) hwΓ
    have := hsum_single (edgeH p1) (fun x y => hH_van p1 x y hne); omega
  · have := walkSum_horiz_diff (p := p2) hwΓ
    have := hsum_single (edgeV p2) (fun x y => hV_van p2 x y hne); omega
  · have := walkSum_horiz_diff (p := p1) hwΓ
    have := hsum_single (edgeV p1) (fun x y => hV_van p1 x y hne); omega
def orbitX (N : ℤ) (q : Cell) : Set Cell :=
  {x : Cell | ∃ k : ℤ, x = (q.1 + k * N, q.2)}
lemma mem_orbitX_self (N : ℤ) (q : Cell) : q ∈ orbitX N q := ⟨0, by simp⟩
lemma orbitX_periodic (N : ℤ) (q : Cell) : PeriodicX N (orbitX N q) := by
  intro i j; constructor
  · rintro ⟨k, hk⟩; rcases Prod.ext_iff.mp hk with ⟨h1, h2⟩
    exact ⟨k - 1, Prod.ext (by linarith) h2⟩
  · rintro ⟨k, hk⟩; rcases Prod.ext_iff.mp hk with ⟨h1, h2⟩
    exact ⟨k + 1, Prod.ext (by linarith) h2⟩
lemma adj4_not_mem_orbitX {N : ℤ} (hN : 2 ≤ N) {q a : Cell} (hqa : adj4 q a) :
    a ∉ orbitX N q := by
  rintro ⟨k, hk⟩
  have hx := congrArg Prod.fst hk; have hy := congrArg Prod.snd hk; dsimp at hx hy
  rcases hqa with ⟨h1, _⟩ | ⟨_, h2⟩
  · rcases eq_or_eq_neg_of_abs_eq h1 with h | h
    · have hd : N ∣ 1 := ⟨-k, by linarith⟩
      have := Int.le_of_dvd zero_lt_one hd; omega
    · have hd : N ∣ 1 := ⟨k, by linarith⟩
      have := Int.le_of_dvd zero_lt_one hd; omega
  · rw [hy, sub_self, abs_zero] at h2; norm_num at h2
lemma not_connected4_diff_orbit_of_not_simple {S : Set Cell} {N M : ℤ} {q : Cell}
    (hN : 2 ≤ N) (hconn : Connected4 S) (hcconn : Connected4 Sᶜ)
    (hbot : ∀ x : Cell, x.2 ≤ -M → x ∈ S)
    (hq : q ∈ S) (hqy : -M < q.2)
    (hbdry : (q.1 + 1, q.2) ∉ S ∨ (q.1 - 1, q.2) ∉ S ∨ (q.1, q.2 + 1) ∉ S ∨ (q.1, q.2 - 1) ∉ S)
    (hnsim : ¬ IsSimpleCell S q) :
    ¬ Connected4 (S \ orbitX N q) := by
  intro hconn'
  have hkill : ∀ (a b c d : Cell), a ∈ S → b ∈ S → c ∈ Sᶜ → d ∈ Sᶜ →
      adj4 q a → adj4 q b → a ≠ b →
      (∃ p1 p2 : Cell,
        (p1 = c ∨ p1 = (c.1 - 1, c.2) ∨ p1 = (c.1 - 1, c.2 - 1) ∨ p1 = (c.1, c.2 - 1)) ∧
        (p2 = d ∨ p2 = (d.1 - 1, d.2) ∨ p2 = (d.1 - 1, d.2 - 1) ∨ p2 = (d.1, d.2 - 1)) ∧
        ((p1 = (p2.1, p2.2 + 1) ∧ edgeH p2 q a ≠ 0) ∨
         (p2 = (p1.1, p1.2 + 1) ∧ edgeH p1 q a ≠ 0) ∨
         (p1 = (p2.1 + 1, p2.2) ∧ edgeV p2 q a ≠ 0) ∨
         (p2 = (p1.1 + 1, p1.2) ∧ edgeV p1 q a ≠ 0))) → False := by
    intro a b c d ha hb hc hd hqa hqb hab hsep
    exact not_conn_of_sep_edge hcconn hq (mem_orbitX_self N q) ha hb hc hd hqa hqb hab hsep
      (hconn' a ⟨ha, adj4_not_mem_orbitX hN hqa⟩ b ⟨hb, adj4_not_mem_orbitX hN hqb⟩)
  have hkill_R : ∀ (b c d : Cell), (q.1 + 1, q.2) ∈ S → b ∈ S → c ∈ Sᶜ → d ∈ Sᶜ →
      adj4 q b → (q.1 + 1, q.2) ≠ b →
      (c = (q.1, q.2 + 1) ∨ c = (q.1 + 1, q.2 + 1)) →
      (d = (q.1, q.2 - 1) ∨ d = (q.1 + 1, q.2 - 1)) → False := by
    intro b c d ha hb hc hd hqb hab hc' hd'
    refine hkill (q.1 + 1, q.2) b c d ha hb hc hd (Or.inl ⟨by simp, rfl⟩) hqb hab
      ⟨q, (q.1, q.2 - 1), ?_, ?_, Or.inl ⟨Prod.ext rfl (by ring), by
        unfold edgeH
        have hne : ¬ (q = (q.1 + 1, q.2) ∧ (q.1 + 1, q.2) = q) := fun ⟨h, _⟩ => by
          have := congrArg Prod.fst h; omega
        simp [hne]⟩⟩
    · rcases hc' with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl (by ring))))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext (by ring) (by ring))))
    · rcases hd' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Prod.ext (by ring) rfl))
  have hkill_L : ∀ (b c d : Cell), (q.1 - 1, q.2) ∈ S → b ∈ S → c ∈ Sᶜ → d ∈ Sᶜ →
      adj4 q b → (q.1 - 1, q.2) ≠ b →
      (c = (q.1, q.2 + 1) ∨ c = (q.1 - 1, q.2 + 1)) →
      (d = (q.1, q.2 - 1) ∨ d = (q.1 - 1, q.2 - 1)) → False := by
    intro b c d ha hb hc hd hqb hab hc' hd'
    refine hkill (q.1 - 1, q.2) b c d ha hb hc hd (Or.inl ⟨by simp, rfl⟩) hqb hab
      ⟨(q.1 - 1, q.2), (q.1 - 1, q.2 - 1), ?_, ?_,
        Or.inl ⟨Prod.ext rfl (by ring), by unfold edgeH; simp [sub_add_cancel]⟩⟩
    · rcases hc' with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (Prod.ext (by ring) (by ring))))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl (by ring))))
    · rcases hd' with rfl | rfl
      · exact Or.inr (Or.inl (Prod.ext (by ring) rfl))
      · exact Or.inl rfl
  have hkill_U : ∀ (b c d : Cell), (q.1, q.2 + 1) ∈ S → b ∈ S → c ∈ Sᶜ → d ∈ Sᶜ →
      adj4 q b → (q.1, q.2 + 1) ≠ b →
      (c = (q.1 + 1, q.2) ∨ c = (q.1 + 1, q.2 + 1)) →
      (d = (q.1 - 1, q.2) ∨ d = (q.1 - 1, q.2 + 1)) → False := by
    intro b c d ha hb hc hd hqb hab hc' hd'
    refine hkill (q.1, q.2 + 1) b c d ha hb hc hd (Or.inr ⟨rfl, by simp⟩) hqb hab
      ⟨q, (q.1 - 1, q.2), ?_, ?_,
        Or.inr (Or.inr (Or.inl ⟨Prod.ext (by ring) rfl, by unfold edgeV; simp [sub_add_cancel]⟩))⟩
    · rcases hc' with rfl | rfl
      · exact Or.inr (Or.inl (Prod.ext (by ring) rfl))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext (by ring) (by ring))))
    · rcases hd' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl (by ring))))
  have hkill_D : ∀ (b c d : Cell), (q.1, q.2 - 1) ∈ S → b ∈ S → c ∈ Sᶜ → d ∈ Sᶜ →
      adj4 q b → (q.1, q.2 - 1) ≠ b →
      (c = (q.1 + 1, q.2) ∨ c = (q.1 + 1, q.2 - 1)) →
      (d = (q.1 - 1, q.2) ∨ d = (q.1 - 1, q.2 - 1)) → False := by
    intro b c d ha hb hc hd hqb hab hc' hd'
    refine hkill (q.1, q.2 - 1) b c d ha hb hc hd (Or.inr ⟨rfl, by simp⟩) hqb hab
      ⟨(q.1, q.2 - 1), (q.1 - 1, q.2 - 1), ?_, ?_,
        Or.inr (Or.inr (Or.inl ⟨Prod.ext (by ring) rfl, by
          unfold edgeV
          have hne : ¬ (q = (q.1, q.2 - 1) ∧ (q.1, q.2 - 1) = q) := fun ⟨h, _⟩ => by
            have := congrArg Prod.snd h; omega
          simp [hne, sub_add_cancel]⟩))⟩
    · rcases hc' with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (Prod.ext (by ring) (by ring))))
      · exact Or.inr (Or.inl (Prod.ext (by ring) rfl))
    · rcases hd' with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl (by ring))))
      · exact Or.inl rfl
  by_cases hr : (q.1 + 1, q.2) ∈ S <;> by_cases hl : (q.1 - 1, q.2) ∈ S <;>
    by_cases hu : (q.1, q.2 + 1) ∈ S <;> by_cases hd : (q.1, q.2 - 1) ∈ S
  · rcases hbdry with h | h | h | h <;> exact h (by assumption)
  ·
    by_cases hul : (q.1 - 1, q.2 + 1) ∈ S
    · by_cases hur : (q.1 + 1, q.2 + 1) ∈ S
      · exact hnsim ⟨hq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hu, hr, hul, hur, hd⟩)))))))))⟩
      · exact hkill_R (q.1, q.2 + 1) (q.1 + 1, q.2 + 1) (q.1, q.2 - 1) hr hu hur hd
          (Or.inr ⟨rfl, by simp⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inr rfl) (Or.inl rfl)
    · exact hkill_L (q.1, q.2 + 1) (q.1 - 1, q.2 + 1) (q.1, q.2 - 1) hl hu hul hd
        (Or.inr ⟨rfl, by simp⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inr rfl) (Or.inl rfl)
  ·
    by_cases hdl : (q.1 - 1, q.2 - 1) ∈ S
    · by_cases hdr : (q.1 + 1, q.2 - 1) ∈ S
      · exact hnsim ⟨hq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hd, hr, hdl, hdr, hu⟩))))))))⟩
      · exact hkill_R (q.1, q.2 - 1) (q.1, q.2 + 1) (q.1 + 1, q.2 - 1) hr hd hu hdr
          (Or.inr ⟨rfl, by simp⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inl rfl) (Or.inr rfl)
    · exact hkill_L (q.1, q.2 - 1) (q.1, q.2 + 1) (q.1 - 1, q.2 - 1) hl hd hu hdl
        (Or.inr ⟨rfl, by simp⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inl rfl) (Or.inr rfl)
  ·
    exact hkill_R (q.1 - 1, q.2) (q.1, q.2 + 1) (q.1, q.2 - 1) hr hl hu hd
      (Or.inl ⟨by simp, rfl⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inl rfl) (Or.inl rfl)
  ·
    by_cases hdr : (q.1 + 1, q.2 - 1) ∈ S
    · by_cases hur : (q.1 + 1, q.2 + 1) ∈ S
      · exact hnsim ⟨hq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, hr, hu, hdr, hur, hl⟩))))))))))⟩
      · exact hkill_U (q.1 + 1, q.2) (q.1 + 1, q.2 + 1) (q.1 - 1, q.2) hu hr hur hl
          (Or.inl ⟨by simp, rfl⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inr rfl) (Or.inl rfl)
    · exact hkill_D (q.1 + 1, q.2) (q.1 + 1, q.2 - 1) (q.1 - 1, q.2) hd hr hdr hl
        (Or.inl ⟨by simp, rfl⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inr rfl) (Or.inl rfl)
  ·
    by_cases hur : (q.1 + 1, q.2 + 1) ∈ S
    · exact hnsim ⟨hq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hu, hur, hl, hd⟩)))))))⟩
    · exact hkill_U (q.1 + 1, q.2) (q.1 + 1, q.2 + 1) (q.1 - 1, q.2) hu hr hur hl
        (Or.inl ⟨by simp, rfl⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inr rfl) (Or.inl rfl)
  ·
    by_cases hdr : (q.1 + 1, q.2 - 1) ∈ S
    · exact hnsim ⟨hq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hd, hdr, hl, hu⟩)))))⟩
    · exact hkill_R (q.1, q.2 - 1) (q.1, q.2 + 1) (q.1 + 1, q.2 - 1) hr hd hu hdr
        (Or.inr ⟨rfl, by simp⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inl rfl) (Or.inr rfl)
  · exact hnsim ⟨hq, Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hu, hd, hl⟩)))⟩
  ·
    by_cases hdl : (q.1 - 1, q.2 - 1) ∈ S
    · by_cases hul : (q.1 - 1, q.2 + 1) ∈ S
      · exact hnsim ⟨hq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, hl, hu, hdl, hul, hr⟩))))))))))⟩
      · exact hkill_U (q.1 - 1, q.2) (q.1 + 1, q.2) (q.1 - 1, q.2 + 1) hu hl hr hul
          (Or.inl ⟨by simp, rfl⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inl rfl) (Or.inr rfl)
    · exact hkill_D (q.1 - 1, q.2) (q.1 + 1, q.2) (q.1 - 1, q.2 - 1) hd hl hr hdl
        (Or.inl ⟨by simp, rfl⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inl rfl) (Or.inr rfl)
  ·
    by_cases hul : (q.1 - 1, q.2 + 1) ∈ S
    · exact hnsim ⟨hq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hu, hul, hr, hd⟩))))))⟩
    · exact hkill_U (q.1 - 1, q.2) (q.1 + 1, q.2) (q.1 - 1, q.2 + 1) hu hl hr hul
        (Or.inl ⟨by simp, rfl⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inl rfl) (Or.inr rfl)
  ·
    by_cases hdl : (q.1 - 1, q.2 - 1) ∈ S
    · exact hnsim ⟨hq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hd, hdl, hr, hu⟩))))⟩
    · exact hkill_L (q.1, q.2 - 1) (q.1, q.2 + 1) (q.1 - 1, q.2 - 1) hl hd hu hdl
        (Or.inr ⟨rfl, by simp⟩) (fun h => by have := congrArg Prod.fst h; omega) (Or.inl rfl) (Or.inr rfl)
  · exact hnsim ⟨hq, Or.inr (Or.inr (Or.inl ⟨hl, hu, hd, hr⟩))⟩
  ·
    exact hkill_U (q.1, q.2 - 1) (q.1 + 1, q.2) (q.1 - 1, q.2) hu hd hr hl
      (Or.inr ⟨rfl, by simp⟩) (fun h => by have := congrArg Prod.snd h; omega) (Or.inl rfl) (Or.inl rfl)
  · exact hnsim ⟨hq, Or.inr (Or.inl ⟨hu, hl, hr, hd⟩)⟩
  · exact hnsim ⟨hq, Or.inl ⟨hd, hl, hr, hu⟩⟩
  ·
    have hpath := hconn q hq (0, -M) (hbot (0, -M) le_rfl)
    obtain ⟨v, hv⟩ : ∃ v, v ∈ S ∧ adj4 q v := by
      cases hpath using Relation.ReflTransGen.head_induction_on with
      | refl => omega
      | @head u w huw _ => exact ⟨w, huw.2.1, huw.2.2⟩
    rcases hv.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases eq_or_eq_neg_of_abs_eq hx with h | h
      · exact hl (by convert hv.1 using 1; exact Prod.ext (by omega) hy)
      · exact hr (by convert hv.1 using 1; exact Prod.ext (by omega) hy)
    · rcases eq_or_eq_neg_of_abs_eq hy with h | h
      · exact hd (by convert hv.1 using 1; exact Prod.ext hx (by omega))
      · exact hu (by convert hv.1 using 1; exact Prod.ext hx (by omega))
theorem exists_simple_cell_cylinder {S : Set Cell} {N M : ℤ}
    (hN : 4 ≤ N) (hper : PeriodicX N S)
    (hbot : ∀ q : Cell, q.2 ≤ -M → q ∈ S)
    (htop : ∀ q : Cell, M ≤ q.2 → q ∉ S)
    (hconn : Connected4 S) (hcconn : Connected4 Sᶜ)
    (hnonempty : ∃ q ∈ S, -M < q.2) :
    ∃ q ∈ S, -M < q.2 ∧ IsSimpleCell S q := by
  by_contra hnone
  push Not at hnone
  let compBot : Cell → Set Cell := fun q =>
    {x : Cell | Relation.ReflTransGen (fun u v => u ∈ S \ orbitX N q ∧ v ∈ S \ orbitX N q ∧ adj4 u v) (0, -M) x}
  let sepComp : Cell → Set Cell := fun q => (S \ orbitX N q) \ compBot q
  have hbot_conn : ∀ (q x y : Cell), -M < q.2 → x.2 ≤ -M → y.2 ≤ -M →
      Relation.ReflTransGen (fun u v => u ∈ S \ orbitX N q ∧ v ∈ S \ orbitX N q ∧ adj4 u v) x y := by
    intro q x y hqy hx hy
    have hmemB : ∀ z : Cell, z.2 ≤ -M → z ∈ S \ orbitX N q := fun z hz =>
      ⟨hbot z hz, fun ⟨_, hk⟩ => by have := congrArg Prod.snd hk; omega⟩
    have hhoriz : ∀ (n : ℕ) (a b : ℤ), b ≤ -M →
        Relation.ReflTransGen (fun u v => u ∈ S \ orbitX N q ∧ v ∈ S \ orbitX N q ∧ adj4 u v)
          (a, b) (a + n, b) := by
      intro n a b hb; induction n with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ m ih =>
        refine ih.tail ⟨hmemB _ hb, hmemB _ hb, Or.inl ⟨by push_cast; simp, rfl⟩⟩
    have hvert : ∀ (n : ℕ) (a b : ℤ), b ≤ -M →
        Relation.ReflTransGen (fun u v => u ∈ S \ orbitX N q ∧ v ∈ S \ orbitX N q ∧ adj4 u v)
          (a, b) (a, b - n) := by
      intro n a b hb; induction n with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ m ih =>
        refine ih.tail ⟨hmemB _ (by omega), hmemB _ (by omega), Or.inr ⟨rfl, by push_cast; simp⟩⟩
    have hsym : ∀ {u v : Cell},
        Relation.ReflTransGen (fun a b => a ∈ S \ orbitX N q ∧ b ∈ S \ orbitX N q ∧ adj4 a b) u v →
        Relation.ReflTransGen (fun a b => a ∈ S \ orbitX N q ∧ b ∈ S \ orbitX N q ∧ adj4 a b) v u := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih => exact (Relation.ReflTransGen.single ⟨hab.2.1, hab.1, adj4_symm hab.2.2⟩).trans ih
    have h1 : Relation.ReflTransGen (fun u v => u ∈ S \ orbitX N q ∧ v ∈ S \ orbitX N q ∧ adj4 u v)
        x (y.1, x.2) := by
      rcases le_total x.1 y.1 with hle | hle
      · simpa [Int.toNat_of_nonneg (sub_nonneg.mpr hle)] using hhoriz (y.1 - x.1).toNat x.1 x.2 hx
      · exact hsym (by simpa [Int.toNat_of_nonneg (sub_nonneg.mpr hle)] using hhoriz (x.1 - y.1).toNat y.1 x.2 hx)
    have h2 : Relation.ReflTransGen (fun u v => u ∈ S \ orbitX N q ∧ v ∈ S \ orbitX N q ∧ adj4 u v)
        (y.1, x.2) y := by
      rcases le_total x.2 y.2 with hle | hle
      · exact hsym (by simpa [Int.toNat_of_nonneg (sub_nonneg.mpr hle)] using hvert (y.2 - x.2).toNat y.1 y.2 hy)
      · simpa [Int.toNat_of_nonneg (sub_nonneg.mpr hle)] using hvert (x.2 - y.2).toNat y.1 x.2 hx
    exact h1.trans h2
  have hshift_path : ∀ (q : Cell) (d : ℤ) (a b : Cell),
      Relation.ReflTransGen (fun u v => u ∈ S \ orbitX N q ∧ v ∈ S \ orbitX N q ∧ adj4 u v) a b →
      Relation.ReflTransGen (fun u v => u ∈ S \ orbitX N q ∧ v ∈ S \ orbitX N q ∧ adj4 u v)
        (a.1 + d * N, a.2) (b.1 + d * N, b.2) := by
    intro q d a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      refine ih.tail ⟨⟨(hper.add_mul u.1 u.2 d).mpr huv.1.1,
          fun hm => huv.1.2 (by simpa [mul_comm] using ((orbitX_periodic N q).add_mul u.1 u.2 d).mp hm)⟩,
        ⟨(hper.add_mul v.1 v.2 d).mpr huv.2.1.1,
          fun hm => huv.2.1.2 (by simpa [mul_comm] using ((orbitX_periodic N q).add_mul v.1 v.2 d).mp hm)⟩,
        (by simpa [Prod.add_def] using adj4_add_right (d := (d * N, 0)) huv.2.2)⟩
  have hcomp_per : ∀ q, -M < q.2 → PeriodicX N (compBot q) := by
    intro q hqy i j; constructor
    · intro h
      have h1 := hshift_path q (-1) (0, -M) (i + N, j) h
      have hb := hbot_conn q (0, -M) (0 + (-1) * N, -M) hqy le_rfl le_rfl
      show Relation.ReflTransGen _ (0, -M) (i, j)
      simpa [show i + N + (-1) * N = i by ring] using hb.trans h1
    · intro h
      have h1 := hshift_path q 1 (0, -M) (i, j) h
      have hb := hbot_conn q (0, -M) (0 + 1 * N, -M) hqy le_rfl le_rfl
      show Relation.ReflTransGen _ (0, -M) (i + N, j)
      simpa [show i + 1 * N = i + N by ring] using hb.trans h1
  have hcomp_per_int : ∀ q, -M < q.2 → ∀ i j k, (i + k * N, j) ∈ compBot q ↔ (i, j) ∈ compBot q :=
    fun q hqy => (hcomp_per q hqy).add_mul
  let fundBox : Finset Cell :=
    (Finset.Ico (0 : ℤ) N) ×ˢ (Finset.Ioo (-M) M)
  let cardMod : Set Cell → ℕ := fun T => (fundBox.filter (fun x => x ∈ T)).card
  have hsep_sub_box : ∀ q, -M < q.2 → ∀ x ∈ sepComp q,
      (x.1 % N, x.2) ∈ fundBox.filter (fun z => z ∈ sepComp q) := by
    intro q hqy x hx
    have hx_lo : -M < x.2 := by
      by_contra hle; push Not at hle
      exact hx.2 (hbot_conn q (0, -M) x hqy le_rfl hle)
    have hx_hi : x.2 < M := by
      by_contra hge; push Not at hge
      exact htop x hge hx.1.1
    have hrem : x.1 % N ∈ Finset.Ico (0 : ℤ) N :=
      Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hdiv : x.1 % N = x.1 + (-(x.1 / N)) * N := by
      have := Int.emod_add_mul_ediv x.1 N; linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrem, Finset.mem_Ioo.mpr ⟨hx_lo, hx_hi⟩⟩, ?_⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hdiv]; exact (hper.add_mul x.1 x.2 _).mpr hx.1.1
    · intro hm; rw [hdiv] at hm
      exact hx.1.2 (((orbitX_periodic N q).add_mul x.1 x.2 _).mp hm)
    · intro hm; rw [hdiv] at hm
      exact hx.2 ((hcomp_per_int q hqy x.1 x.2 _).mp hm)
  have hsep_ne : ∀ q ∈ S, -M < q.2 →
      ((q.1 + 1, q.2) ∉ S ∨ (q.1 - 1, q.2) ∉ S ∨ (q.1, q.2 + 1) ∉ S ∨ (q.1, q.2 - 1) ∉ S) →
      (sepComp q).Nonempty := by
    intro q hq hqy hbdry
    have hnc := not_connected4_diff_orbit_of_not_simple (by omega : 2 ≤ N) hconn hcconn hbot hq hqy hbdry (hnone q hq hqy)
    by_contra hempty
    apply hnc
    have hmem0 : (0, -M) ∈ S \ orbitX N q :=
      ⟨hbot (0, -M) le_rfl, fun ⟨_, hk⟩ => by have := congrArg Prod.snd hk; omega⟩
    have hsym : ∀ {u v : Cell},
        Relation.ReflTransGen (fun a b => a ∈ S \ orbitX N q ∧ b ∈ S \ orbitX N q ∧ adj4 a b) u v →
        Relation.ReflTransGen (fun a b => a ∈ S \ orbitX N q ∧ b ∈ S \ orbitX N q ∧ adj4 a b) v u := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih => exact (Relation.ReflTransGen.single ⟨hab.2.1, hab.1, adj4_symm hab.2.2⟩).trans ih
    intro a ha b hb
    have haC : a ∈ compBot q := by by_contra hna; exact hempty ⟨a, ha, hna⟩
    have hbC : b ∈ compBot q := by by_contra hnb; exact hempty ⟨b, hb, hnb⟩
    exact (hsym haC).trans hbC
  have hex_q : ∃ q ∈ S, -M < q.2 ∧ (sepComp q).Nonempty := by
    let topRows : Finset Cell := fundBox.filter (fun z => z ∈ S)
    have hne : topRows.Nonempty := by
      obtain ⟨q0, hq0S, hq0y⟩ := hnonempty
      have hq0_hi : q0.2 < M := by by_contra hge; push Not at hge; exact htop q0 hge hq0S
      have hdiv : q0.1 % N = q0.1 + (-(q0.1 / N)) * N := by
        have := Int.emod_add_mul_ediv q0.1 N; linarith
      refine ⟨(q0.1 % N, q0.2), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
          Finset.mem_Ioo.mpr ⟨hq0y, hq0_hi⟩⟩, by rw [hdiv]; exact (hper.add_mul q0.1 q0.2 _).mpr hq0S⟩⟩
    obtain ⟨q0, hq0_mem, hq0_max⟩ := topRows.exists_max_image (fun z => z.2) hne
    have hq0_box := Finset.mem_filter.mp hq0_mem
    have hq0y : -M < q0.2 := (Finset.mem_Ioo.mp (Finset.mem_product.mp hq0_box.1).2).1
    have htop0 : (q0.1, q0.2 + 1) ∉ S := by
      intro hin
      have hhi : q0.2 + 1 < M := by by_contra hge; push Not at hge; exact htop _ hge hin
      have hmem' : (q0.1, q0.2 + 1) ∈ topRows := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hq0_box.1).1, Finset.mem_Ioo.mpr ⟨by omega, hhi⟩⟩, hin⟩
      have := hq0_max _ hmem'; omega
    exact ⟨q0, hq0_box.2, hq0y, hsep_ne q0 hq0_box.2 hq0y (Or.inr (Or.inr (Or.inl htop0)))⟩
  let validQ : Finset ℕ := (fundBox.filter (fun q => q ∈ S ∧ (sepComp q).Nonempty)).image (fun q => cardMod (sepComp q))
  have hvalid_ne : validQ.Nonempty := by
    obtain ⟨q0, hq0S, hq0y, hq0ne⟩ := hex_q
    have hq0_hi : q0.2 < M := by by_contra hge; push Not at hge; exact htop q0 hge hq0S
    have hdiv : q0.1 % N = q0.1 + (-(q0.1 / N)) * N := by
      have := Int.emod_add_mul_ediv q0.1 N; linarith
    have horb_eq : orbitX N (q0.1 % N, q0.2) = orbitX N q0 := by
      ext z; constructor
      · rintro ⟨k, hk⟩; exact ⟨k - q0.1 / N, hk.trans (Prod.ext (by linarith) rfl)⟩
      · rintro ⟨k, hk⟩; exact ⟨k + q0.1 / N, hk.trans (Prod.ext (by linarith) rfl)⟩
    refine ⟨cardMod (sepComp (q0.1 % N, q0.2)), Finset.mem_image.mpr
      ⟨(q0.1 % N, q0.2), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
          Finset.mem_Ioo.mpr ⟨hq0y, hq0_hi⟩⟩,
         by rw [hdiv]; exact (hper.add_mul q0.1 q0.2 _).mpr hq0S,
         by simpa [sepComp, compBot, horb_eq] using hq0ne⟩, rfl⟩⟩
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_inf' hvalid_ne (fun x => x)
  obtain ⟨q, hq_f, hq_card⟩ := Finset.mem_image.mp hm_mem
  have hq_box := (Finset.mem_filter.mp hq_f).1
  have hqS := (Finset.mem_filter.mp hq_f).2.1
  have hq_ne := (Finset.mem_filter.mp hq_f).2.2
  have hqy : -M < q.2 := (Finset.mem_Ioo.mp (Finset.mem_product.mp hq_box).2).1
  have hB_fin_ne : (fundBox.filter (fun z => z ∈ sepComp q)).Nonempty := by
    obtain ⟨x, hx⟩ := hq_ne
    exact ⟨(x.1 % N, x.2), hsep_sub_box q hqy x hx⟩
  obtain ⟨w, hw_f, hw_max⟩ := (fundBox.filter (fun z => z ∈ sepComp q)).exists_max_image (fun z => z.2) hB_fin_ne
  have hwB : w ∈ sepComp q := (Finset.mem_filter.mp hw_f).2
  have hwy : -M < w.2 := (Finset.mem_Ioo.mp (Finset.mem_product.mp (Finset.mem_filter.mp hw_f).1).2).1
  have hex_bdry_u : ∃ u ∈ sepComp q, -M < u.2 ∧
      ((u.1 + 1, u.2) ∉ S ∨ (u.1 - 1, u.2) ∉ S ∨ (u.1, u.2 + 1) ∉ S ∨ (u.1, u.2 - 1) ∉ S) := by
    by_cases hw_top : (w.1, w.2 + 1) ∉ S
    · exact ⟨w, hwB, hwy, Or.inr (Or.inr (Or.inl hw_top))⟩
    · push Not at hw_top
      have hw_top_orb : (w.1, w.2 + 1) ∈ orbitX N q := by
        by_contra hno
        have hnotC : (w.1, w.2 + 1) ∉ compBot q := fun hc =>
          hwB.2 (hc.tail ⟨⟨hw_top, hno⟩, hwB.1, Or.inr ⟨rfl, by simp⟩⟩)
        have hm' := hsep_sub_box q hqy (w.1, w.2 + 1) ⟨⟨hw_top, hno⟩, hnotC⟩
        have := hw_max _ hm'; dsimp at this; omega
      by_cases huS : (w.1 + 1, w.2) ∈ S
      · have hu_no : (w.1 + 1, w.2) ∉ orbitX N q := fun ⟨k, hk⟩ => by
          have := congrArg Prod.snd hk; dsimp at this
          obtain ⟨k0, hk0⟩ := hw_top_orb; have := congrArg Prod.snd hk0; dsimp at this; omega
        have hu_notC : (w.1 + 1, w.2) ∉ compBot q := fun hc =>
          hwB.2 (hc.tail ⟨⟨huS, hu_no⟩, hwB.1, Or.inl ⟨by simp, rfl⟩⟩)
        have hut_no_orb : (w.1 + 1, w.2 + 1) ∉ orbitX N q := by
          rintro ⟨k, hk⟩
          obtain ⟨k0, hk0⟩ := hw_top_orb
          have h1 := congrArg Prod.fst hk; have h2 := congrArg Prod.fst hk0; dsimp at h1 h2
          have hd : N ∣ 1 := ⟨k - k0, by linarith⟩
          have := Int.le_of_dvd zero_lt_one hd; omega
        have hut_not_S : (w.1 + 1, w.2 + 1) ∉ S := by
          intro hin
          have hnotC : (w.1 + 1, w.2 + 1) ∉ compBot q := fun hc => by
            have huC : (w.1 + 1, w.2) ∈ compBot q :=
              hc.tail ⟨⟨hin, hut_no_orb⟩, ⟨huS, hu_no⟩, Or.inr ⟨rfl, by simp⟩⟩
            exact hu_notC huC
          have hm' := hsep_sub_box q hqy (w.1 + 1, w.2 + 1) ⟨⟨hin, hut_no_orb⟩, hnotC⟩
          have := hw_max _ hm'; dsimp at this; omega
        exact ⟨(w.1 + 1, w.2), ⟨⟨huS, hu_no⟩, hu_notC⟩, hwy, Or.inr (Or.inr (Or.inl hut_not_S))⟩
      · exact ⟨w, hwB, hwy, Or.inl huS⟩
  obtain ⟨u, huB, huy, hu_bdry⟩ := hex_bdry_u
  have hu_ne : (sepComp u).Nonempty := hsep_ne u huB.1.1 huy hu_bdry
  have hcomp_disj_u : ∀ z ∈ compBot q, z ∉ orbitX N u := by
    intro z hz ⟨k, hk⟩
    have hzu : (z.1 + (-k) * N, z.2) = u := by rw [hk]; exact Prod.ext (by ring) rfl
    exact huB.2 (hzu ▸ (hcomp_per_int q hqy z.1 z.2 (-k)).mpr hz)
  have hsub_A : compBot q ⊆ compBot u := by
    intro x hx
    induction hx with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b ha hab ih =>
      have hb : b ∈ compBot q := ha.tail hab
      exact ih.tail ⟨⟨hab.1.1, hcomp_disj_u a ha⟩, ⟨hab.2.1.1, hcomp_disj_u b hb⟩, hab.2.2⟩
  have horb_sub_A : ∀ q' ∈ orbitX N q, q' ∈ compBot u := by
    obtain ⟨l, hwl, _, hmem⟩ := exists_nodup_walk4 (fun _ _ h => h.2.2) (hconn q hqS (0, -M) (hbot _ le_rfl))
    have hstep_A : ∃ q0 ∈ orbitX N q, ∃ v ∈ compBot q, adj4 q0 v := by
      have htail : ∀ (a : Cell) (as : List Cell), IsWalk4 a as (0, -M) →
          (∀ z ∈ a :: as, z ∈ S) → (∃ z ∈ a :: as, z ∈ orbitX N q) →
          ∃ q0 ∈ orbitX N q, ∃ v ∈ compBot q, adj4 q0 v := by
        intro a as
        induction as generalizing a with
        | nil =>
          intro h1' _ ⟨z, hz, hzO⟩; simp at hz; subst hz; dsimp [IsWalk4] at h1'; subst h1'
          obtain ⟨k, hk⟩ := hzO; have := congrArg Prod.snd hk; omega
        | cons b bs iha =>
          intro h1' h2' ⟨z, hz, hzO⟩
          by_cases hrest' : ∃ w ∈ b :: bs, w ∈ orbitX N q
          · exact iha b h1'.2 (fun w hw => h2' w (List.mem_cons_of_mem a hw)) hrest'
          · have haO : a ∈ orbitX N q := by
              rcases List.mem_cons.mp hz with rfl | hzb
              · exact hzO
              · exact absurd ⟨z, hzb, hzO⟩ hrest'
            have hbc : b ∈ compBot q := by
              have hwalk : ∀ (p : Cell) (ps : List Cell), IsWalk4 p ps (0, -M) →
                  (∀ w ∈ p :: ps, w ∈ S \ orbitX N q) → p ∈ compBot q := by
                intro p ps
                induction ps generalizing p with
                | nil => intro hp _; dsimp [IsWalk4] at hp; subst hp; exact Relation.ReflTransGen.refl
                | cons c cs ihp =>
                  intro hp hmp
                  have hcp := ihp c hp.2 (fun w hw => hmp w (List.mem_cons_of_mem p hw))
                  exact hcp.tail ⟨hmp c (by simp), hmp p (by simp), adj4_symm hp.1⟩
              exact hwalk b bs h1'.2 fun w hw =>
                ⟨h2' w (List.mem_cons_of_mem a hw), fun hwo => hrest' ⟨w, hw, hwo⟩⟩
            exact ⟨a, haO, b, hbc, h1'.1⟩
      exact htail q l hwl (fun z hz => by
        rcases hmem z hz with rfl | ⟨_, hy⟩
        · exact hqS
        · exact hy.2.1) ⟨q, by simp, mem_orbitX_self N q⟩
    obtain ⟨q0, ⟨k0, hk0⟩, v, hvC, hq0v⟩ := hstep_A
    rintro q' ⟨k', hk'⟩
    have hv' : (v.1 + (k' - k0) * N, v.2) ∈ compBot q := (hcomp_per_int q hqy v.1 v.2 _).mpr hvC
    have hq'_eq : q' = (q0.1 + (k' - k0) * N, q0.2) := by
      rw [hk', hk0]; exact Prod.ext (by ring) rfl
    have hadj' : adj4 (v.1 + (k' - k0) * N, v.2) q' := by
      rw [hq'_eq]; simpa [Prod.add_def] using adj4_add_right (d := ((k' - k0) * N, 0)) (adj4_symm hq0v)
    have hq'_no_u : q' ∉ orbitX N u := fun ⟨ku, hku⟩ => by
      have h1 : u ∈ orbitX N q := ⟨k' - ku, by
        have hx := congrArg Prod.fst hku; have hy := congrArg Prod.snd hku
        have hx' := congrArg Prod.fst hk'; have hy' := congrArg Prod.snd hk'
        dsimp at hx hy hx' hy'
        exact Prod.ext (by linarith) (by linarith)⟩
      exact huB.1.2 h1
    have hvS : v ∈ S := by
      cases hvC with
      | refl => exact hbot _ le_rfl
      | tail _ hab => exact hab.2.1.1
    exact (hsub_A hv').tail ⟨⟨(hper.add_mul v.1 v.2 _).mpr hvS, hcomp_disj_u _ hv'⟩,
      ⟨hk' ▸ (hper.add_mul q.1 q.2 k').mpr hqS, hq'_no_u⟩, hadj'⟩
  have hlt : cardMod (sepComp u) < cardMod (sepComp q) := by
    have hss : fundBox.filter (fun z => decide (z ∈ sepComp u)) ⊂
        fundBox.filter (fun z => decide (z ∈ sepComp q)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
      · have hz_b := (Finset.mem_filter.mp hz).1
        have hz_u : z ∈ sepComp u := of_decide_eq_true (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨hz_b, decide_eq_true ⟨⟨hz_u.1.1, fun hm => hz_u.2 (horb_sub_A z hm)⟩,
          fun hc => hz_u.2 (hsub_A hc)⟩⟩
      · have hu_rep : (u.1 % N, u.2) ∈ fundBox.filter (fun z => decide (z ∈ sepComp q)) := by
          have := hsep_sub_box q hqy u huB
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp this).1, decide_eq_true (Finset.mem_filter.mp this).2⟩
        rw [← heq] at hu_rep
        have hdiv : u.1 % N = u.1 + (-(u.1 / N)) * N := by
          have := Int.emod_add_mul_ediv u.1 N; linarith
        exact (of_decide_eq_true (Finset.mem_filter.mp hu_rep).2).1.2 ⟨-(u.1 / N), Prod.ext hdiv rfl⟩
    have hc1 : cardMod (sepComp u) = (fundBox.filter (fun z => decide (z ∈ sepComp u))).card := by
      dsimp [cardMod]; congr 1; ext z; simp
    have hc2 : cardMod (sepComp q) = (fundBox.filter (fun z => decide (z ∈ sepComp q))).card := by
      dsimp [cardMod]; congr 1; ext z; simp
    rw [hc1, hc2]; exact Finset.card_lt_card hss
  have hu_hi : u.2 < M := by by_contra hge; push Not at hge; exact htop u hge huB.1.1
  have hdiv : u.1 % N = u.1 + (-(u.1 / N)) * N := by
    have := Int.emod_add_mul_ediv u.1 N; linarith
  have horb_eq : orbitX N (u.1 % N, u.2) = orbitX N u := by
    ext z; constructor
    · rintro ⟨k, hk⟩; exact ⟨k - u.1 / N, hk.trans (Prod.ext (by linarith) rfl)⟩
    · rintro ⟨k, hk⟩; exact ⟨k + u.1 / N, hk.trans (Prod.ext (by linarith) rfl)⟩
  have hmem_v : cardMod (sepComp (u.1 % N, u.2)) ∈ validQ :=
    Finset.mem_image.mpr ⟨(u.1 % N, u.2), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
        Finset.mem_Ioo.mpr ⟨huy, hu_hi⟩⟩,
       by rw [hdiv]; exact (hper.add_mul u.1 u.2 _).mpr huB.1.1,
       by simpa [sepComp, compBot, horb_eq] using hu_ne⟩, rfl⟩
  have hmin_le : m ≤ cardMod (sepComp (u.1 % N, u.2)) := by
    rw [← hm_eq]; exact Finset.inf'_le _ hmem_v
  have heq_card : cardMod (sepComp (u.1 % N, u.2)) = cardMod (sepComp u) := by
    simp [cardMod, sepComp, compBot, horb_eq]
  omega
end HeliumNearbyLag1D.Grid
end GridPolyominoSec
section GridSchoenfliesSec
open Set Filter Topology
open scoped ContDiff Classical
namespace HeliumNearbyLag1D.GridSmooth
noncomputable def σ0 (t : ℝ) : ℝ :=
  Real.smoothTransition ((t + 1 / 5) / (2 / 5))
lemma σ0_contDiff : ContDiff ℝ ∞ σ0 :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
lemma σ0_zero {t : ℝ} (ht : t ≤ -1 / 5) : σ0 t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma σ0_one {t : ℝ} (ht : 1 / 5 ≤ t) : σ0 t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma σ0_nonneg (t : ℝ) : 0 ≤ σ0 t := Real.smoothTransition.nonneg _
lemma σ0_le_one (t : ℝ) : σ0 t ≤ 1 := Real.smoothTransition.le_one _
lemma σ0_strictMono_Ioo {a b : ℝ} (ha : -1 / 5 ≤ a) (hb : b ≤ 1 / 5) (hab : a < b) :
    σ0 a < σ0 b := by
  unfold σ0 Real.smoothTransition
  set u := (a + 1 / 5) / (2 / 5)
  set v := (b + 1 / 5) / (2 / 5)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : v ≤ 1 := by dsimp [v]; linarith
  have huv : u < v := by dsimp [u, v]; linarith
  have h1 : expNegInvGlue u < expNegInvGlue v := by
    by_cases hu0 : u = 0
    · rw [hu0, expNegInvGlue.zero_of_nonpos le_rfl]
      exact expNegInvGlue.pos_of_pos (by linarith)
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      rw [expNegInvGlue, if_neg (not_le.mpr hu_pos), expNegInvGlue, if_neg (not_le.mpr (by linarith))]
      exact Real.exp_lt_exp.mpr (by rw [neg_lt_neg_iff]; exact inv_strictAnti₀ hu_pos huv)
  have h2 : expNegInvGlue (1 - v) < expNegInvGlue (1 - u) := by
    by_cases hv1 : v = 1
    · rw [hv1, sub_self, expNegInvGlue.zero_of_nonpos le_rfl]
      exact expNegInvGlue.pos_of_pos (by linarith)
    · have h1v_pos : 0 < 1 - v := lt_of_le_of_ne (by linarith) (fun h => hv1 (by linarith))
      rw [expNegInvGlue, if_neg (not_le.mpr h1v_pos), expNegInvGlue, if_neg (not_le.mpr (by linarith))]
      exact Real.exp_lt_exp.mpr (by rw [neg_lt_neg_iff]; exact inv_strictAnti₀ h1v_pos (by linarith))
  have hd_u : 0 < expNegInvGlue u + expNegInvGlue (1 - u) :=
    Real.smoothTransition.pos_denom u
  have hd_v : 0 < expNegInvGlue v + expNegInvGlue (1 - v) :=
    Real.smoothTransition.pos_denom v
  rw [div_lt_div_iff₀ hd_u hd_v]
  have hau : 0 ≤ expNegInvGlue u := expNegInvGlue.nonneg u
  have hbv : 0 ≤ expNegInvGlue (1 - v) := expNegInvGlue.nonneg (1 - v)
  nlinarith
lemma σ0_val_zero : σ0 0 = 1 / 2 := by
  unfold σ0 Real.smoothTransition
  have h1 : (0 + 1 / 5) / (2 / 5 : ℝ) = 1 / 2 := by norm_num
  rw [h1, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hp : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  field_simp; ring
lemma σ0_deriv_pos {t : ℝ} (h1 : -1 / 5 < t) (h2 : t < 1 / 5) : 0 < deriv σ0 t := by
  set u := (t + 1 / 5) / (2 / 5)
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have h1u : 0 < 1 - u := by linarith
  have hf_d : ∀ x : ℝ, 0 < x → HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := by
    intro x hx
    have hev : expNegInvGlue =ᶠ[𝓝 x] fun y => Real.exp (-y⁻¹) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      rw [expNegInvGlue, if_neg (not_le.mpr hy)]
    have hd : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := by
      have hinv := (hasDerivAt_inv (ne_of_gt hx)).neg
      simpa [mul_comm, pow_two] using hinv.exp
    exact hd.congr_of_eventuallyEq hev
  have hf1 := hf_d u hu0
  have hf2 : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (-(Real.exp (-(1 - u)⁻¹) * (1 - u)⁻¹ ^ 2)) u := by
    have hcomp := (hf_d (1 - u) h1u).comp u ((hasDerivAt_id u).const_sub 1)
    simpa [Function.comp_def] using hcomp
  have hden_pos : 0 < expNegInvGlue u + expNegInvGlue (1 - u) :=
    Real.smoothTransition.pos_denom u
  have hst_d := hf1.div (hf1.add hf2) (ne_of_gt hden_pos)
  have hlin : HasDerivAt (fun s : ℝ => (s + 1 / 5) / (2 / 5)) (5 / 2) t := by
    have h := ((hasDerivAt_id t).add_const (1 / 5 : ℝ)).div_const (2 / 5 : ℝ)
    exact h.congr_deriv (by norm_num)
  have htot := hst_d.comp t hlin
  change 0 < deriv ((expNegInvGlue / (expNegInvGlue + fun y => expNegInvGlue (1 - y))) ∘ fun s => (s + 1 / 5) / (2 / 5)) t
  rw [htot.deriv]
  apply mul_pos _ (by norm_num)
  apply div_pos _ (sq_pos_of_pos hden_pos)
  have hfu : 0 < expNegInvGlue u := expNegInvGlue.pos_of_pos hu0
  have hf1u : 0 < expNegInvGlue (1 - u) := expNegInvGlue.pos_of_pos h1u
  have hp1 : 0 < Real.exp (-u⁻¹) * u⁻¹ ^ 2 := mul_pos (Real.exp_pos _) (sq_pos_of_pos (inv_pos.mpr hu0))
  have hp2 : 0 < Real.exp (-(1 - u)⁻¹) * (1 - u)⁻¹ ^ 2 := mul_pos (Real.exp_pos _) (sq_pos_of_pos (inv_pos.mpr h1u))
  calc Real.exp (-u⁻¹) * u⁻¹ ^ 2 * (expNegInvGlue u + expNegInvGlue (1 - u)) -
        expNegInvGlue u * (Real.exp (-u⁻¹) * u⁻¹ ^ 2 + -(Real.exp (-(1 - u)⁻¹) * (1 - u)⁻¹ ^ 2))
      = Real.exp (-u⁻¹) * u⁻¹ ^ 2 * expNegInvGlue (1 - u) +
        expNegInvGlue u * (Real.exp (-(1 - u)⁻¹) * (1 - u)⁻¹ ^ 2) := by ring
    _ > 0 := by positivity
lemma σ0_deriv_nonneg (t : ℝ) : 0 ≤ deriv σ0 t := by
  by_cases h1 : -1 / 5 < t
  · by_cases h2 : t < 1 / 5
    · exact le_of_lt (σ0_deriv_pos h1 h2)
    · have ht : 1 / 5 ≤ t := by linarith
      have hmin : IsLocalMin (fun x => -σ0 x) t := by
        refine Filter.Eventually.of_forall fun x => ?_
        show -σ0 t ≤ -σ0 x
        rw [σ0_one ht]; linarith [σ0_le_one x]
      have h0_neg : deriv (-σ0) t = 0 :=
        hmin.hasDerivAt_eq_zero (σ0_contDiff.differentiable (by simp) |>.differentiableAt.neg.hasDerivAt)
      have h0 : deriv σ0 t = 0 := by
        rw [deriv.neg] at h0_neg
        linarith
      linarith
  · have ht : t ≤ -1 / 5 := by linarith
    have hmin : IsLocalMin σ0 t := by
      refine Filter.Eventually.of_forall fun x => ?_
      rw [σ0_zero ht]; exact σ0_nonneg x
    have h0 : deriv σ0 t = 0 := hmin.deriv_eq_zero
    linarith
noncomputable def b0 (t : ℝ) : ℝ :=
  σ0 t * (1 - σ0 (t - 1))
lemma b0_contDiff : ContDiff ℝ ∞ b0 :=
  σ0_contDiff.mul (contDiff_const.sub (σ0_contDiff.comp (contDiff_id.sub contDiff_const)))
lemma b0_zero_left {t : ℝ} (ht : t ≤ -1 / 5) : b0 t = 0 := by
  simp [b0, σ0_zero ht]
lemma b0_zero_right {t : ℝ} (ht : 6 / 5 ≤ t) : b0 t = 0 := by
  simp [b0, σ0_one (by linarith : 1 / 5 ≤ t - 1)]
lemma b0_one {t : ℝ} (h1 : 1 / 5 ≤ t) (h2 : t ≤ 4 / 5) : b0 t = 1 := by
  simp [b0, σ0_one h1, σ0_zero (by linarith : t - 1 ≤ -1 / 5)]
lemma b0_nonneg (t : ℝ) : 0 ≤ b0 t :=
  mul_nonneg (σ0_nonneg t) (sub_nonneg.mpr (σ0_le_one (t - 1)))
lemma b0_le_one (t : ℝ) : b0 t ≤ 1 := by
  have h1 := σ0_nonneg t; have h2 := σ0_le_one t
  have h3 := σ0_nonneg (t - 1); have h4 := σ0_le_one (t - 1)
  dsimp [b0]; nlinarith
lemma b0_partition {t : ℝ} (h1 : 4 / 5 ≤ t) (h2 : t ≤ 6 / 5) : b0 t + b0 (t - 1) = 1 := by
  have hs1 : σ0 t = 1 := σ0_one (by linarith)
  have hs2 : σ0 (t - 2) = 0 := σ0_zero (by linarith)
  simp [b0, hs1, show t - 1 - 1 = t - 2 by ring, hs2]
lemma b0_sum_two {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 3 / 2) : b0 t + b0 (t - 1) = 1 := by
  by_cases ha : t ≤ 4 / 5
  · rw [b0_one (by linarith) ha, b0_zero_left (by linarith)]; ring
  · by_cases hb : t ≤ 6 / 5
    · exact b0_partition (by linarith) hb
    · rw [b0_zero_right (by linarith), b0_one (by linarith) (by linarith)]; ring
noncomputable def phiFour (S : Set (ℤ × ℤ)) (i j : ℤ) (p : ℝ × ℝ) : ℝ :=
  (if (i, j) ∈ S then b0 (p.1 - i) * b0 (p.2 - j) else 0) +
  (if (i + 1, j) ∈ S then b0 (p.1 - (i + 1)) * b0 (p.2 - j) else 0) +
  (if (i, j + 1) ∈ S then b0 (p.1 - i) * b0 (p.2 - (j + 1)) else 0) +
  (if (i + 1, j + 1) ∈ S then b0 (p.1 - (i + 1)) * b0 (p.2 - (j + 1)) else 0)
lemma phiFour_contDiff (S : Set (ℤ × ℤ)) (i j : ℤ) : ContDiff ℝ ∞ (phiFour S i j) := by
  unfold phiFour
  have hterm : ∀ (a b : ℤ), ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      if (a, b) ∈ S then b0 (p.1 - a) * b0 (p.2 - b) else 0) := by
    intro a b
    by_cases h : (a, b) ∈ S
    · simp only [if_pos h]
      exact (b0_contDiff.comp (contDiff_fst.sub contDiff_const)).mul
        (b0_contDiff.comp (contDiff_snd.sub contDiff_const))
    · simp only [if_neg h]; exact contDiff_const
  simpa only [Int.cast_add, Int.cast_one] using
    (((hterm i j).add (hterm (i + 1) j)).add (hterm i (j + 1))).add (hterm (i + 1) (j + 1))
lemma phiFour_shift_x (S : Set (ℤ × ℤ)) (i j : ℤ) {p : ℝ × ℝ}
    (hx1 : (i : ℝ) + 6 / 5 ≤ p.1) (hx2 : p.1 ≤ (i : ℝ) + 9 / 5) :
    phiFour S i j p = phiFour S (i + 1) j p := by
  have h0 : b0 (p.1 - i) = 0 := b0_zero_right (by linarith)
  have h2 : b0 (p.1 - ((i : ℝ) + (1 + 1))) = 0 := b0_zero_left (by linarith)
  simp [phiFour, h0, h2, add_assoc]
lemma phiFour_shift_y (S : Set (ℤ × ℤ)) (i j : ℤ) {p : ℝ × ℝ}
    (hy1 : (j : ℝ) + 6 / 5 ≤ p.2) (hy2 : p.2 ≤ (j : ℝ) + 9 / 5) :
    phiFour S i j p = phiFour S i (j + 1) p := by
  have h0 : b0 (p.2 - j) = 0 := b0_zero_right (by linarith)
  have h2 : b0 (p.2 - ((j : ℝ) + (1 + 1))) = 0 := b0_zero_left (by linarith)
  simp [phiFour, h0, h2, add_assoc]
noncomputable def phiS (S : Set (ℤ × ℤ)) (p : ℝ × ℝ) : ℝ :=
  phiFour S (Int.floor (p.1 - 1 / 2)) (Int.floor (p.2 - 1 / 2)) p
lemma phiS_eq_phiFour (S : Set (ℤ × ℤ)) (i j : ℤ) {p : ℝ × ℝ}
    (hx1 : (i : ℝ) + 1 / 5 ≤ p.1) (hx2 : p.1 ≤ (i : ℝ) + 9 / 5)
    (hy1 : (j : ℝ) + 1 / 5 ≤ p.2) (hy2 : p.2 ≤ (j : ℝ) + 9 / 5) :
    phiS S p = phiFour S i j p := by
  have hfx : Int.floor (p.1 - 1 / 2) = i - 1 ∨ Int.floor (p.1 - 1 / 2) = i ∨
      Int.floor (p.1 - 1 / 2) = i + 1 := by
    have hlo : (i - 1 : ℤ) ≤ Int.floor (p.1 - 1 / 2) := Int.le_floor.mpr (by push_cast; linarith)
    have hhi : Int.floor (p.1 - 1 / 2) < i + 2 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  have hfy : Int.floor (p.2 - 1 / 2) = j - 1 ∨ Int.floor (p.2 - 1 / 2) = j ∨
      Int.floor (p.2 - 1 / 2) = j + 1 := by
    have hlo : (j - 1 : ℤ) ≤ Int.floor (p.2 - 1 / 2) := Int.le_floor.mpr (by push_cast; linarith)
    have hhi : Int.floor (p.2 - 1 / 2) < j + 2 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  have hx_eq : ∀ k : ℤ, phiFour S (Int.floor (p.1 - 1 / 2)) k p = phiFour S i k p := by
    intro k
    rcases hfx with h | h | h
    · rw [h]
      have hlt : p.1 - 1 / 2 < (i : ℝ) := by
        have := Int.lt_floor_add_one (p.1 - 1 / 2); rw [h] at this; push_cast at this; linarith
      have := phiFour_shift_x S (i - 1) k (p := p) (by push_cast; linarith) (by push_cast; linarith)
      simpa [sub_add_cancel] using this
    · rw [h]
    · rw [h]
      have hge : (i + 1 : ℝ) ≤ p.1 - 1 / 2 := by
        have := Int.floor_le (p.1 - 1 / 2); rw [h] at this; push_cast at this; linarith
      exact (phiFour_shift_x S i k (p := p) (by linarith) (by linarith)).symm
  have hy_eq : phiFour S i (Int.floor (p.2 - 1 / 2)) p = phiFour S i j p := by
    rcases hfy with h | h | h
    · rw [h]
      have hlt : p.2 - 1 / 2 < (j : ℝ) := by
        have := Int.lt_floor_add_one (p.2 - 1 / 2); rw [h] at this; push_cast at this; linarith
      have := phiFour_shift_y S i (j - 1) (p := p) (by push_cast; linarith) (by push_cast; linarith)
      simpa [sub_add_cancel] using this
    · rw [h]
    · rw [h]
      have hge : (j + 1 : ℝ) ≤ p.2 - 1 / 2 := by
        have := Int.floor_le (p.2 - 1 / 2); rw [h] at this; push_cast at this; linarith
      exact (phiFour_shift_y S i j (p := p) (by linarith) (by linarith)).symm
  unfold phiS
  rw [hx_eq, hy_eq]
theorem phiS_contDiff (S : Set (ℤ × ℤ)) : ContDiff ℝ ∞ (phiS S) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  set i := Int.floor (p.1 - 1 / 2)
  set j := Int.floor (p.2 - 1 / 2)
  have hx1 : (i : ℝ) + 1 / 5 < p.1 := by linarith [Int.floor_le (p.1 - 1 / 2)]
  have hx2 : p.1 < (i : ℝ) + 9 / 5 := by linarith [Int.lt_floor_add_one (p.1 - 1 / 2)]
  have hy1 : (j : ℝ) + 1 / 5 < p.2 := by linarith [Int.floor_le (p.2 - 1 / 2)]
  have hy2 : p.2 < (j : ℝ) + 9 / 5 := by linarith [Int.lt_floor_add_one (p.2 - 1 / 2)]
  have hev : phiS S =ᶠ[𝓝 p] phiFour S i j := by
    have hmem : (Ioo ((i : ℝ) + 1 / 5) ((i : ℝ) + 9 / 5) ×ˢ Ioo ((j : ℝ) + 1 / 5) ((j : ℝ) + 9 / 5)) ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    filter_upwards [hmem] with q hq
    exact phiS_eq_phiFour S i j (le_of_lt hq.1.1) (le_of_lt hq.1.2) (le_of_lt hq.2.1) (le_of_lt hq.2.2)
  exact (phiFour_contDiff S i j).contDiffAt.congr_of_eventuallyEq hev
lemma phiS_mem_Icc (S : Set (ℤ × ℤ)) (p : ℝ × ℝ) : phiS S p ∈ Icc (0 : ℝ) 1 := by
  have hx : p.1 - Int.floor (p.1 - 1 / 2) ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by linarith [Int.floor_le (p.1 - 1 / 2)], by linarith [Int.lt_floor_add_one (p.1 - 1 / 2)]⟩
  have hy : p.2 - Int.floor (p.2 - 1 / 2) ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by linarith [Int.floor_le (p.2 - 1 / 2)], by linarith [Int.lt_floor_add_one (p.2 - 1 / 2)]⟩
  have hsum_x : b0 (p.1 - Int.floor (p.1 - 1 / 2)) + b0 (p.1 - (Int.floor (p.1 - 1 / 2) + 1)) = 1 := by
    rw [show p.1 - ((Int.floor (p.1 - 1 / 2) : ℝ) + 1) = (p.1 - Int.floor (p.1 - 1 / 2)) - 1 by ring]
    exact b0_sum_two hx.1 hx.2
  have hsum_y : b0 (p.2 - Int.floor (p.2 - 1 / 2)) + b0 (p.2 - (Int.floor (p.2 - 1 / 2) + 1)) = 1 := by
    rw [show p.2 - ((Int.floor (p.2 - 1 / 2) : ℝ) + 1) = (p.2 - Int.floor (p.2 - 1 / 2)) - 1 by ring]
    exact b0_sum_two hy.1 hy.2
  have hite_nn : ∀ (P : Prop) (a b : ℝ), 0 ≤ (if P then b0 a * b0 b else 0) :=
    fun _ _ _ => by split_ifs; exact mul_nonneg (b0_nonneg _) (b0_nonneg _); exact le_rfl
  have hite_le : ∀ (P : Prop) (a b : ℝ), (if P then b0 a * b0 b else 0) ≤ b0 a * b0 b :=
    fun _ _ _ => by split_ifs; exact le_rfl; exact mul_nonneg (b0_nonneg _) (b0_nonneg _)
  refine ⟨?_, ?_⟩
  · unfold phiS phiFour
    exact add_nonneg (add_nonneg (add_nonneg (hite_nn _ _ _) (hite_nn _ _ _)) (hite_nn _ _ _)) (hite_nn _ _ _)
  · unfold phiS phiFour
    calc _ ≤ b0 (p.1 - Int.floor (p.1 - 1 / 2)) * b0 (p.2 - Int.floor (p.2 - 1 / 2)) +
             b0 (p.1 - (Int.floor (p.1 - 1 / 2) + 1)) * b0 (p.2 - Int.floor (p.2 - 1 / 2)) +
             b0 (p.1 - Int.floor (p.1 - 1 / 2)) * b0 (p.2 - (Int.floor (p.2 - 1 / 2) + 1)) +
             b0 (p.1 - (Int.floor (p.1 - 1 / 2) + 1)) * b0 (p.2 - (Int.floor (p.2 - 1 / 2) + 1)) :=
          add_le_add (add_le_add (add_le_add (hite_le _ _ _) (hite_le _ _ _)) (hite_le _ _ _)) (hite_le _ _ _)
      _ = (b0 (p.1 - Int.floor (p.1 - 1 / 2)) + b0 (p.1 - (Int.floor (p.1 - 1 / 2) + 1))) *
          (b0 (p.2 - Int.floor (p.2 - 1 / 2)) + b0 (p.2 - (Int.floor (p.2 - 1 / 2) + 1))) := by ring
      _ = 1 := by rw [hsum_x, hsum_y, mul_one]
lemma phiS_periodic {N : ℤ} {S : Set (ℤ × ℤ)} (hper : ∀ i j, (i + N, j) ∈ S ↔ (i, j) ∈ S)
    (p : ℝ × ℝ) : phiS S (p.1 + N, p.2) = phiS S p := by
  unfold phiS phiFour
  have hfl : Int.floor (p.1 + ↑N - 1 / 2) = Int.floor (p.1 - 1 / 2) + N := by
    rw [show p.1 + ↑N - 1 / 2 = (p.1 - 1 / 2) + ↑N by ring, Int.floor_add_intCast]
  rw [hfl]
  simp only [show ∀ (k : ℤ), (Int.floor (p.1 - 1 / 2) + N + k, Int.floor (p.2 - 1 / 2)) ∈ S ↔
      (Int.floor (p.1 - 1 / 2) + k, Int.floor (p.2 - 1 / 2)) ∈ S by
      intro k; rw [show Int.floor (p.1 - 1 / 2) + N + k = Int.floor (p.1 - 1 / 2) + k + N by ring]; exact hper _ _,
    show ∀ (k : ℤ), (Int.floor (p.1 - 1 / 2) + N + k, Int.floor (p.2 - 1 / 2) + 1) ∈ S ↔
      (Int.floor (p.1 - 1 / 2) + k, Int.floor (p.2 - 1 / 2) + 1) ∈ S by
      intro k; rw [show Int.floor (p.1 - 1 / 2) + N + k = Int.floor (p.1 - 1 / 2) + k + N by ring]; exact hper _ _,
    hper]
  push_cast
  simp only [show p.1 + ↑N - (↑(Int.floor (p.1 - 1 / 2)) + ↑N) = p.1 - ↑(Int.floor (p.1 - 1 / 2)) by ring,
    show p.1 + ↑N - (↑(Int.floor (p.1 - 1 / 2)) + ↑N + 1) = p.1 - (↑(Int.floor (p.1 - 1 / 2)) + 1) by ring]
lemma phiS_halfPlane_level {M : ℤ} {p : ℝ × ℝ} :
    phiS {q : ℤ × ℤ | q.2 ≤ M} p = 1 / 2 ↔ p.2 = (M : ℝ) + 1 := by
  have hx : p.1 - Int.floor (p.1 - 1 / 2) ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by linarith [Int.floor_le (p.1 - 1 / 2)], by linarith [Int.lt_floor_add_one (p.1 - 1 / 2)]⟩
  have hsum_x : b0 (p.1 - Int.floor (p.1 - 1 / 2)) + b0 (p.1 - (Int.floor (p.1 - 1 / 2) + 1)) = 1 := by
    rw [show p.1 - ((Int.floor (p.1 - 1 / 2) : ℝ) + 1) = (p.1 - Int.floor (p.1 - 1 / 2)) - 1 by ring]
    exact b0_sum_two hx.1 hx.2
  have hval : phiS {q : ℤ × ℤ | q.2 ≤ M} p =
      (if Int.floor (p.2 - 1 / 2) ≤ M then b0 (p.2 - Int.floor (p.2 - 1 / 2)) else 0) +
      (if Int.floor (p.2 - 1 / 2) + 1 ≤ M then b0 (p.2 - (Int.floor (p.2 - 1 / 2) + 1)) else 0) := by
    change phiFour {q : ℤ × ℤ | q.2 ≤ M} (Int.floor (p.1 - 1 / 2)) (Int.floor (p.2 - 1 / 2)) p = _
    unfold phiFour
    set i := Int.floor (p.1 - 1 / 2)
    set j := Int.floor (p.2 - 1 / 2)
    simp only [Set.mem_ofPred_eq]
    by_cases h1 : j ≤ M <;> by_cases h2 : j + 1 ≤ M
    · simp only [if_pos h1, if_pos h2]
      calc _ = (b0 (p.1 - i) + b0 (p.1 - (i + 1))) * (b0 (p.2 - j) + b0 (p.2 - (j + 1))) := by ring
        _ = b0 (p.2 - j) + b0 (p.2 - (j + 1)) := by rw [hsum_x, one_mul]
    · simp only [if_pos h1, if_neg h2, add_zero]
      calc _ = (b0 (p.1 - i) + b0 (p.1 - (i + 1))) * b0 (p.2 - j) := by ring
        _ = b0 (p.2 - j) := by rw [hsum_x, one_mul]
    · exfalso; omega
    · simp only [if_neg h1, if_neg h2]; ring
  rw [hval]
  have hy : p.2 - Int.floor (p.2 - 1 / 2) ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by linarith [Int.floor_le (p.2 - 1 / 2)], by linarith [Int.lt_floor_add_one (p.2 - 1 / 2)]⟩
  by_cases h1 : Int.floor (p.2 - 1 / 2) ≤ M
  · by_cases h2 : Int.floor (p.2 - 1 / 2) + 1 ≤ M
    · simp only [if_pos h1, if_pos h2]
      have hsum_y : b0 (p.2 - Int.floor (p.2 - 1 / 2)) + b0 (p.2 - (Int.floor (p.2 - 1 / 2) + 1)) = 1 := by
        rw [show p.2 - ((Int.floor (p.2 - 1 / 2) : ℝ) + 1) = (p.2 - Int.floor (p.2 - 1 / 2)) - 1 by ring]
        exact b0_sum_two hy.1 hy.2
      rw [hsum_y]
      have hne : p.2 ≠ (M : ℝ) + 1 := by
        have : (Int.floor (p.2 - 1 / 2) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2
        linarith [hy.2]
      constructor
      · intro h; norm_num at h
      · intro h; exact absurd h hne
    · have hjM : Int.floor (p.2 - 1 / 2) = M := by omega
      rw [hjM] at hy ⊢
      simp only [if_pos le_rfl, if_neg (by omega : ¬ M + 1 ≤ M), add_zero]
      have hb0_eq : b0 (p.2 - (M : ℝ)) = 1 - σ0 (p.2 - (M : ℝ) - 1) := by
        unfold b0; rw [σ0_one (by linarith [hy.1]), one_mul]
      rw [hb0_eq]
      constructor
      · intro heq
        have hs : σ0 (p.2 - (M : ℝ) - 1) = 1 / 2 := by linarith
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · by_cases hl : p.2 - (M : ℝ) - 1 ≤ -1 / 5
          · rw [σ0_zero hl] at hs; norm_num at hs
          · have := σ0_strictMono_Ioo (by linarith) (by norm_num) (by linarith : p.2 - (M : ℝ) - 1 < 0)
            rw [σ0_val_zero] at this; linarith
        · by_cases hg : 1 / 5 ≤ p.2 - (M : ℝ) - 1
          · rw [σ0_one hg] at hs; norm_num at hs
          · have := σ0_strictMono_Ioo (by norm_num) (by linarith) (by linarith : 0 < p.2 - (M : ℝ) - 1)
            rw [σ0_val_zero] at this; linarith
      · intro heq
        rw [heq, show (M : ℝ) + 1 - (M : ℝ) - 1 = 0 by ring, σ0_val_zero]; norm_num
  · have h2 : ¬ Int.floor (p.2 - 1 / 2) + 1 ≤ M := by omega
    simp only [if_neg h1, if_neg h2, add_zero]
    have hne : p.2 ≠ (M : ℝ) + 1 := by
      have : (M : ℝ) + 1 ≤ (Int.floor (p.2 - 1 / 2) : ℝ) := by exact_mod_cast (show M + 1 ≤ Int.floor (p.2 - 1 / 2) by omega)
      linarith [hy.1]
    constructor
    · intro h; norm_num at h
    · intro h; exact absurd h hne
noncomputable def leafHomotopy (S : Set (ℤ × ℤ)) (q : ℤ × ℤ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  let x := p.1 - q.1
  let y := p.2 - q.2
  let h := 1 - (7 / 5 : ℝ) * t
  phiS (S \ {q}) p + b0 x * σ0 y * (1 - σ0 (y - h))
lemma leafHomotopy_contDiff (S : Set (ℤ × ℤ)) (q : ℤ × ℤ) :
    ContDiff ℝ ∞ (Function.uncurry (leafHomotopy S q)) := by
  unfold leafHomotopy Function.uncurry
  refine ((phiS_contDiff (S \ {q})).comp contDiff_snd).add ?_
  have h1 : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => b0 (tp.2.1 - q.1)) :=
    b0_contDiff.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => σ0 (tp.2.2 - q.2)) :=
    σ0_contDiff.comp ((contDiff_snd.comp contDiff_snd).sub contDiff_const)
  have h3 : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => 1 - σ0 (tp.2.2 - q.2 - (1 - (7 / 5 : ℝ) * tp.1))) :=
    contDiff_const.sub (σ0_contDiff.comp (((contDiff_snd.comp contDiff_snd).sub contDiff_const).sub
      (contDiff_const.sub (contDiff_const.mul contDiff_fst))))
  exact (h1.mul h2).mul h3
lemma leafHomotopy_zero (S : Set (ℤ × ℤ)) (q : ℤ × ℤ) (p : ℝ × ℝ) (hq : q ∈ S) :
    leafHomotopy S q 0 p = phiS S p := by
  unfold leafHomotopy
  simp only [mul_zero, sub_zero]
  have hdiff : phiS S p - phiS (S \ {q}) p = b0 (p.1 - q.1) * b0 (p.2 - q.2) := by
    by_cases hnear : (q.1 : ℝ) - 1 / 5 ≤ p.1 ∧ p.1 ≤ (q.1 : ℝ) + 6 / 5 ∧
                     (q.2 : ℝ) - 1 / 5 ≤ p.2 ∧ p.2 ≤ (q.2 : ℝ) + 6 / 5
    ·
      set i := Int.floor (p.1 - 1 / 2)
      set j := Int.floor (p.2 - 1 / 2)
      unfold phiS phiFour
      have hterm : ∀ a b : ℤ,
          (if (a, b) ∈ S then b0 (p.1 - a) * b0 (p.2 - b) else 0) -
          (if (a, b) ∈ S \ {q} then b0 (p.1 - a) * b0 (p.2 - b) else 0) =
          if (a, b) = q then b0 (p.1 - q.1) * b0 (p.2 - q.2) else 0 := by
        intro a b
        by_cases hab : (a, b) = q
        · subst hab; simp [hq]
        · simp [hab]
      have hcalc : (if (i, j) ∈ S then b0 (p.1 - i) * b0 (p.2 - j) else 0) +
          (if (i + 1, j) ∈ S then b0 (p.1 - (i + 1)) * b0 (p.2 - j) else 0) +
          (if (i, j + 1) ∈ S then b0 (p.1 - i) * b0 (p.2 - (j + 1)) else 0) +
          (if (i + 1, j + 1) ∈ S then b0 (p.1 - (i + 1)) * b0 (p.2 - (j + 1)) else 0) -
          ((if (i, j) ∈ S \ {q} then b0 (p.1 - i) * b0 (p.2 - j) else 0) +
          (if (i + 1, j) ∈ S \ {q} then b0 (p.1 - (i + 1)) * b0 (p.2 - j) else 0) +
          (if (i, j + 1) ∈ S \ {q} then b0 (p.1 - i) * b0 (p.2 - (j + 1)) else 0) +
          (if (i + 1, j + 1) ∈ S \ {q} then b0 (p.1 - (i + 1)) * b0 (p.2 - (j + 1)) else 0)) =
          (if (i, j) = q then b0 (p.1 - q.1) * b0 (p.2 - q.2) else 0) +
          (if (i + 1, j) = q then b0 (p.1 - q.1) * b0 (p.2 - q.2) else 0) +
          (if (i, j + 1) = q then b0 (p.1 - q.1) * b0 (p.2 - q.2) else 0) +
          (if (i + 1, j + 1) = q then b0 (p.1 - q.1) * b0 (p.2 - q.2) else 0) := by
        have h1 := hterm i j
        have h2 := hterm (i + 1) j
        have h3 := hterm i (j + 1)
        have h4 := hterm (i + 1) (j + 1)
        push_cast at h2 h3 h4
        linarith
      have hsub_eq : phiS S p - phiS (S \ {q}) p =
          (if (i, j) = q then b0 (p.1 - q.1) * b0 (p.2 - q.2) else 0) +
          (if (i + 1, j) = q then b0 (p.1 - q.1) * b0 (p.2 - q.2) else 0) +
          (if (i, j + 1) = q then b0 (p.1 - q.1) * b0 (p.2 - q.2) else 0) +
          (if (i + 1, j + 1) = q then b0 (p.1 - q.1) * b0 (p.2 - q.2) else 0) := by
        show phiFour S i j p - phiFour (S \ {q}) i j p = _
        unfold phiFour
        exact (by convert hcalc)
      change phiS S p - phiS (S \ {q}) p = _
      have hx_mem : q.1 = i ∨ q.1 = i + 1 ∨ b0 (p.1 - q.1) = 0 := by
        by_cases h1 : q.1 = i
        · exact Or.inl h1
        · by_cases h2 : q.1 = i + 1
          · exact Or.inr (Or.inl h2)
          · right; right
            have hx_fl := Int.floor_le (p.1 - 1 / 2)
            have hx_lt := Int.lt_floor_add_one (p.1 - 1 / 2)
            have hle_or : q.1 ≤ i - 1 ∨ i + 2 ≤ q.1 := by omega
            rcases hle_or with hl | hg
            · have : (q.1 : ℝ) ≤ (i : ℝ) - 1 := by exact_mod_cast hl
              exact b0_zero_right (by linarith)
            · have : (i : ℝ) + 2 ≤ (q.1 : ℝ) := by exact_mod_cast hg
              exact b0_zero_left (by linarith)
      have hy_mem : q.2 = j ∨ q.2 = j + 1 ∨ b0 (p.2 - q.2) = 0 := by
        by_cases h1 : q.2 = j
        · exact Or.inl h1
        · by_cases h2 : q.2 = j + 1
          · exact Or.inr (Or.inl h2)
          · right; right
            have hy_fl := Int.floor_le (p.2 - 1 / 2)
            have hy_lt := Int.lt_floor_add_one (p.2 - 1 / 2)
            have hle_or : q.2 ≤ j - 1 ∨ j + 2 ≤ q.2 := by omega
            rcases hle_or with hl | hg
            · have : (q.2 : ℝ) ≤ (j : ℝ) - 1 := by exact_mod_cast hl
              exact b0_zero_right (by linarith)
            · have : (j : ℝ) + 2 ≤ (q.2 : ℝ) := by exact_mod_cast hg
              exact b0_zero_left (by linarith)
      rw [hsub_eq]
      rcases hx_mem with hx | hx | hx0
      · rcases hy_mem with hy | hy | hy0
        · have : (i, j) = q := Prod.ext hx.symm hy.symm
          have h1 : (i + 1, j) ≠ q := fun h => by have := congrArg Prod.fst h; omega
          have h2 : (i, j + 1) ≠ q := fun h => by have := congrArg Prod.snd h; omega
          have h3 : (i + 1, j + 1) ≠ q := fun h => by have := congrArg Prod.fst h; omega
          simp [this, h1, h2, h3]
        · have : (i, j + 1) = q := Prod.ext hx.symm hy.symm
          have h1 : (i, j) ≠ q := fun h => by have := congrArg Prod.snd h; omega
          have h2 : (i + 1, j) ≠ q := fun h => by have := congrArg Prod.fst h; omega
          have h3 : (i + 1, j + 1) ≠ q := fun h => by have := congrArg Prod.fst h; omega
          simp [this, h1, h2, h3]
        · simp [hy0]
      · rcases hy_mem with hy | hy | hy0
        · have : (i + 1, j) = q := Prod.ext hx.symm hy.symm
          have h1 : (i, j) ≠ q := fun h => by have := congrArg Prod.fst h; omega
          have h2 : (i, j + 1) ≠ q := fun h => by have := congrArg Prod.fst h; omega
          have h3 : (i + 1, j + 1) ≠ q := fun h => by have := congrArg Prod.snd h; omega
          simp [this, h1, h2, h3]
        · have : (i + 1, j + 1) = q := Prod.ext hx.symm hy.symm
          have h1 : (i, j) ≠ q := fun h => by have := congrArg Prod.fst h; omega
          have h2 : (i + 1, j) ≠ q := fun h => by have := congrArg Prod.snd h; omega
          have h3 : (i, j + 1) ≠ q := fun h => by have := congrArg Prod.fst h; omega
          simp [this, h1, h2, h3]
        · simp [hy0]
      · simp [hx0]
    ·
      have hzero : b0 (p.1 - q.1) * b0 (p.2 - q.2) = 0 := by
        by_contra hne
        by_cases h1 : p.1 < (q.1 : ℝ) - 1 / 5
        · exact hne (by rw [b0_zero_left (by linarith), zero_mul])
        · by_cases h2 : (q.1 : ℝ) + 6 / 5 < p.1
          · exact hne (by rw [b0_zero_right (by linarith), zero_mul])
          · by_cases h3 : p.2 < (q.2 : ℝ) - 1 / 5
            · exact hne (by rw [show b0 (p.2 - q.2) = 0 from b0_zero_left (by linarith), mul_zero])
            · have h4 : (q.2 : ℝ) + 6 / 5 < p.2 := by
                by_contra hle; exact hnear ⟨by linarith, by linarith, by linarith, by linarith⟩
              exact hne (by rw [show b0 (p.2 - q.2) = 0 from b0_zero_right (by linarith), mul_zero])
      rw [hzero]
      unfold phiS phiFour
      have hterm_eq : ∀ (a b : ℤ),
          (if (a, b) ∈ S then b0 (p.1 - a) * b0 (p.2 - b) else 0) =
          (if (a, b) ∈ S \ {q} then b0 (p.1 - a) * b0 (p.2 - b) else 0) := by
        intro a b
        by_cases hab : (a, b) = q
        · subst hab; simp [hzero]
        · simp [hab]
      set i := Int.floor (p.1 - 1 / 2)
      set j := Int.floor (p.2 - 1 / 2)
      have h1 := hterm_eq i j
      have h2 := hterm_eq (i + 1) j
      have h3 := hterm_eq i (j + 1)
      have h4 := hterm_eq (i + 1) (j + 1)
      push_cast at h2 h3 h4
      have hsub : ((((if (i, j) ∈ S then b0 (p.1 - i) * b0 (p.2 - j) else 0) +
            if (i + 1, j) ∈ S then b0 (p.1 - (i + 1)) * b0 (p.2 - j) else 0) +
          if (i, j + 1) ∈ S then b0 (p.1 - i) * b0 (p.2 - (j + 1)) else 0) +
        if (i + 1, j + 1) ∈ S then b0 (p.1 - (i + 1)) * b0 (p.2 - (j + 1)) else 0) -
        ((((if (i, j) ∈ S \ {q} then b0 (p.1 - i) * b0 (p.2 - j) else 0) +
            if (i + 1, j) ∈ S \ {q} then b0 (p.1 - (i + 1)) * b0 (p.2 - j) else 0) +
          if (i, j + 1) ∈ S \ {q} then b0 (p.1 - i) * b0 (p.2 - (j + 1)) else 0) +
        if (i + 1, j + 1) ∈ S \ {q} then b0 (p.1 - (i + 1)) * b0 (p.2 - (j + 1)) else 0) = 0 := by
        linarith
      convert hsub
  unfold b0 at hdiff ⊢
  linarith
lemma leafHomotopy_one (S : Set (ℤ × ℤ)) (q : ℤ × ℤ) (p : ℝ × ℝ) :
    leafHomotopy S q 1 p = phiS (S \ {q}) p := by
  dsimp only [leafHomotopy]
  have hzero : σ0 (p.2 - q.2) * (1 - σ0 (p.2 - q.2 - (1 - (7 / 5 : ℝ) * 1))) = 0 := by
    by_cases hy : p.2 - q.2 ≤ -1 / 5
    · rw [σ0_zero hy, zero_mul]
    · rw [σ0_one (by linarith : 1 / 5 ≤ p.2 - q.2 - (1 - (7 / 5 : ℝ) * 1))]; ring
  rw [mul_assoc, hzero, mul_zero, add_zero]
lemma b0_eq_one_sub_σ0 {t : ℝ} (h1 : 1 / 5 ≤ t) : b0 t = 1 - σ0 (t - 1) := by
  unfold b0; rw [σ0_one h1, one_mul]
lemma b0_eq_σ0 {t : ℝ} (h2 : t ≤ 4 / 5) : b0 t = σ0 t := by
  unfold b0; rw [σ0_zero (by linarith : t - 1 ≤ -1 / 5)]; ring
lemma σ0_mem_Ioo_iff {t : ℝ} : 0 < σ0 t ∧ σ0 t < 1 ↔ -1 / 5 < t ∧ t < 1 / 5 := by
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · by_contra hle; push Not at hle; linarith [σ0_zero hle]
    · by_contra hle; push Not at hle; linarith [σ0_one hle]
  · rintro ⟨h1, h2⟩
    exact ⟨by have := σ0_strictMono_Ioo (by norm_num) (le_of_lt h2) h1; rwa [σ0_zero (by norm_num : (-1 / 5 : ℝ) ≤ -1 / 5)] at this,
           by have := σ0_strictMono_Ioo (le_of_lt h1) (by norm_num) h2; rwa [σ0_one (le_rfl : (1 / 5 : ℝ) ≤ 1 / 5)] at this⟩
lemma σ0_deriv_pos_of_Ioo {t : ℝ} (h0 : 0 < σ0 t) (h1 : σ0 t < 1) : 0 < deriv σ0 t :=
  let ⟨a, b⟩ := σ0_mem_Ioo_iff.mp ⟨h0, h1⟩
  σ0_deriv_pos a b
lemma fderiv_ne_zero_of_partial_x {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hx : deriv (fun x => f (x, p.2)) p.1 ≠ 0) :
    fderiv ℝ f p ≠ 0 := by
  intro h0
  have hd : HasDerivAt (fun x => f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
    have := hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    simpa [Function.comp_def] using this
  rw [h0, zero_apply] at hd
  exact hx hd.deriv
lemma fderiv_ne_zero_of_partial_y {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hy : deriv (fun y => f (p.1, y)) p.2 ≠ 0) :
    fderiv ℝ f p ≠ 0 := by
  intro h0
  have hd : HasDerivAt (fun y => f (p.1, y)) (fderiv ℝ f p (0, 1)) p.2 := by
    have := hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    simpa [Function.comp_def] using this
  rw [h0, zero_apply] at hd
  exact hy hd.deriv
private lemma bilinear_grad_ne_zero (a b c d : Bool) (u v du dv : ℝ)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hdu : 0 < u → u < 1 → 0 < du)
    (hdv : 0 < v → v < 1 → 0 < dv)
    (hnocb : ¬ ((a = true ∧ d = true ∧ b = false ∧ c = false) ∨
                (a = false ∧ d = false ∧ b = true ∧ c = true)))
    (hval : (if a then u * v else 0) + (if b then (1 - u) * v else 0) +
            (if c then u * (1 - v) else 0) + (if d then (1 - u) * (1 - v) else 0) = 1 / 2) :
    du * (((if a then (1 : ℝ) else 0) - (if b then 1 else 0)) * v +
          ((if c then (1 : ℝ) else 0) - (if d then 1 else 0)) * (1 - v)) ≠ 0 ∨
    dv * (((if a then (1 : ℝ) else 0) - (if c then 1 else 0)) * u +
          ((if b then (1 : ℝ) else 0) - (if d then 1 else 0)) * (1 - u)) ≠ 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hval hnocb ⊢
  · norm_num at hval
  · have hu1 : u < 1 := by nlinarith [hv.1, hv.2]
    have hv1 : v < 1 := by nlinarith [hu.1, hu.2]
    by_cases hu0 : 0 < u
    · left; nlinarith [hdu hu0 hu1]
    · right
      have hv0 : 0 < v := by nlinarith [hu.1, hv.1, hv.2]
      nlinarith [hdv hv0 hv1]
  · have hu0 : 0 < u := by nlinarith [hv.1, hv.2]
    have hv1 : v < 1 := by nlinarith [hu.1, hu.2]
    by_cases hu1 : u < 1
    · left; nlinarith [hdu hu0 hu1]
    · right
      have hv0 : 0 < v := by nlinarith [hu.2, hv.1]
      nlinarith [hdv hv0 hv1]
  · right; have hv_eq : v = 1 / 2 := by linarith
    nlinarith [hdv (by linarith) (by linarith)]
  · have hu1 : u < 1 := by nlinarith [hv.1, hv.2]
    have hv0 : 0 < v := by nlinarith [hu.1, hu.2]
    by_cases hu0 : 0 < u
    · left; nlinarith [hdu hu0 hu1]
    · right
      have hv1 : v < 1 := by nlinarith [hu.1, hv.2]
      nlinarith [hdv hv0 hv1]
  · left; have hu_eq : u = 1 / 2 := by linarith
    nlinarith [hdu (by linarith) (by linarith)]
  · simp at hnocb
  · have hu0 : 0 < u := by nlinarith [hv.1, hv.2]
    have hv0 : 0 < v := by nlinarith [hu.1, hu.2]
    by_cases hu1 : u < 1
    · left; nlinarith [hdu hu0 hu1]
    · right
      have hv1 : v < 1 := by nlinarith [hu.2, hv.1]
      nlinarith [hdv hv0 hv1]
  · have hu0 : 0 < u := by nlinarith [hv.1, hv.2]
    have hv0 : 0 < v := by nlinarith [hu.1, hu.2]
    by_cases hu1 : u < 1
    · left; nlinarith [hdu hu0 hu1]
    · right
      have hv1 : v < 1 := by nlinarith [hu.2, hv.1]
      nlinarith [hdv hv0 hv1]
  · simp at hnocb
  · left; have hu_eq : u = 1 / 2 := by linarith
    nlinarith [hdu (by linarith) (by linarith)]
  · have hu1 : u < 1 := by nlinarith [hv.1, hv.2]
    have hv0 : 0 < v := by nlinarith [hu.1, hu.2]
    by_cases hu0 : 0 < u
    · left; nlinarith [hdu hu0 hu1]
    · right
      have hv1 : v < 1 := by nlinarith [hu.1, hv.2]
      nlinarith [hdv hv0 hv1]
  · right; have hv_eq : v = 1 / 2 := by linarith
    nlinarith [hdv (by linarith) (by linarith)]
  · have hu0 : 0 < u := by nlinarith [hv.1, hv.2]
    have hv1 : v < 1 := by nlinarith [hu.1, hu.2]
    by_cases hu1 : u < 1
    · left; nlinarith [hdu hu0 hu1]
    · right
      have hv0 : 0 < v := by nlinarith [hu.2, hv.1]
      nlinarith [hdv hv0 hv1]
  · have hu1 : u < 1 := by nlinarith [hv.1, hv.2]
    have hv1 : v < 1 := by nlinarith [hu.1, hu.2]
    by_cases hu0 : 0 < u
    · left; nlinarith [hdu hu0 hu1]
    · right
      have hv0 : 0 < v := by nlinarith [hu.1, hv.1, hv.2]
      nlinarith [hdv hv0 hv1]
  · linarith
theorem phiS_grad_ne_zero_of_noCheckerboard {S : Set (ℤ × ℤ)}
    (hnocb : ∀ i j : ℤ, ¬ (((i, j) ∈ S ∧ (i + 1, j + 1) ∈ S ∧ (i + 1, j) ∉ S ∧ (i, j + 1) ∉ S) ∨
                            ((i, j) ∉ S ∧ (i + 1, j + 1) ∉ S ∧ (i + 1, j) ∈ S ∧ (i, j + 1) ∈ S)))
    {p : ℝ × ℝ} (hlev : phiS S p = 1 / 2) :
    fderiv ℝ (phiS S) p ≠ 0 := by
  set i := Int.floor (p.1 - 1 / 2)
  set j := Int.floor (p.2 - 1 / 2)
  have hx : p.1 - i ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by linarith [Int.floor_le (p.1 - 1 / 2)], by linarith [Int.lt_floor_add_one (p.1 - 1 / 2)]⟩
  have hy : p.2 - j ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by linarith [Int.floor_le (p.2 - 1 / 2)], by linarith [Int.lt_floor_add_one (p.2 - 1 / 2)]⟩
  let a : Bool := decide ((i, j) ∈ S)
  let b : Bool := decide ((i + 1, j) ∈ S)
  let c : Bool := decide ((i, j + 1) ∈ S)
  let d : Bool := decide ((i + 1, j + 1) ∈ S)
  let r : Bool → ℝ := fun t => if t then 1 else 0
  let F : ℝ × ℝ → ℝ := fun q =>
    let u := 1 - σ0 (q.1 - i - 1)
    let v := 1 - σ0 (q.2 - j - 1)
    r a * (u * v) + r b * ((1 - u) * v) + r c * (u * (1 - v)) + r d * ((1 - u) * (1 - v))
  have hev : phiS S =ᶠ[𝓝 p] F := by
    have hx1 : (i : ℝ) + 1 / 5 < p.1 := by linarith [hx.1]
    have hx2 : p.1 < (i : ℝ) + 9 / 5 := by linarith [hx.2]
    have hy1 : (j : ℝ) + 1 / 5 < p.2 := by linarith [hy.1]
    have hy2 : p.2 < (j : ℝ) + 9 / 5 := by linarith [hy.2]
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩] with q hq
    rw [phiS_eq_phiFour S i j (le_of_lt hq.1.1) (le_of_lt hq.1.2) (le_of_lt hq.2.1) (le_of_lt hq.2.2)]
    have hbu1 : b0 (q.1 - i) = 1 - σ0 (q.1 - i - 1) := b0_eq_one_sub_σ0 (by linarith [hq.1.1])
    have hbu2 : b0 (q.1 - (i + 1)) = σ0 (q.1 - i - 1) := by
      rw [show q.1 - ((i : ℝ) + 1) = q.1 - i - 1 by ring]
      exact b0_eq_σ0 (by linarith [hq.1.2])
    have hbv1 : b0 (q.2 - j) = 1 - σ0 (q.2 - j - 1) := b0_eq_one_sub_σ0 (by linarith [hq.2.1])
    have hbv2 : b0 (q.2 - (j + 1)) = σ0 (q.2 - j - 1) := by
      rw [show q.2 - ((j : ℝ) + 1) = q.2 - j - 1 by ring]
      exact b0_eq_σ0 (by linarith [hq.2.2])
    unfold phiFour F
    simp only [hbu1, hbu2, hbv1, hbv2, sub_sub_cancel, r, a, b, c, d, decide_eq_true_eq, ite_mul, one_mul, zero_mul]
  rw [hev.fderiv_eq]
  set u := 1 - σ0 (p.1 - i - 1)
  set v := 1 - σ0 (p.2 - j - 1)
  have hu_d : HasDerivAt (fun x : ℝ => 1 - σ0 (x - i - 1)) (-deriv σ0 (p.1 - i - 1)) p.1 := by
    have hs := (σ0_contDiff.differentiable (by simp)).differentiableAt (x := p.1 - i - 1) |>.hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ => x - i - 1) 1 p.1 := ((hasDerivAt_id p.1).sub_const _).sub_const _
    simpa [Function.comp_def] using (hs.comp p.1 hlin).const_sub 1
  have hv_d : HasDerivAt (fun y : ℝ => 1 - σ0 (y - j - 1)) (-deriv σ0 (p.2 - j - 1)) p.2 := by
    have hs := (σ0_contDiff.differentiable (by simp)).differentiableAt (x := p.2 - j - 1) |>.hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ => y - j - 1) 1 p.2 := ((hasDerivAt_id p.2).sub_const _).sub_const _
    simpa [Function.comp_def] using (hs.comp p.2 hlin).const_sub 1
  have hdiff_F : DifferentiableAt ℝ F p := by
    have hsu : ContDiff ℝ ∞ (fun q : ℝ × ℝ => 1 - σ0 (q.1 - i - 1)) :=
      contDiff_const.sub (σ0_contDiff.comp ((contDiff_fst.sub contDiff_const).sub contDiff_const))
    have hsv : ContDiff ℝ ∞ (fun q : ℝ × ℝ => 1 - σ0 (q.2 - j - 1)) :=
      contDiff_const.sub (σ0_contDiff.comp ((contDiff_snd.sub contDiff_const).sub contDiff_const))
    have hsm : ContDiff ℝ ∞ F :=
      ((((contDiff_const.mul (hsu.mul hsv)).add (contDiff_const.mul ((contDiff_const.sub hsu).mul hsv))).add
        (contDiff_const.mul (hsu.mul (contDiff_const.sub hsv)))).add
        (contDiff_const.mul ((contDiff_const.sub hsu).mul (contDiff_const.sub hsv))))
    exact (hsm.differentiable (by simp)).differentiableAt
  have hval : (if a then u * v else 0) + (if b then (1 - u) * v else 0) +
      (if c then u * (1 - v) else 0) + (if d then (1 - u) * (1 - v) else 0) = 1 / 2 := by
    have := hev.eq_of_nhds.symm.trans hlev
    simpa [F, r, u, v, ite_mul, one_mul, zero_mul] using this
  have hor := bilinear_grad_ne_zero a b c d u v (deriv σ0 (p.1 - i - 1)) (deriv σ0 (p.2 - j - 1))
    ⟨sub_nonneg.mpr (σ0_le_one _), sub_le_self _ (σ0_nonneg _)⟩
    ⟨sub_nonneg.mpr (σ0_le_one _), sub_le_self _ (σ0_nonneg _)⟩
    (fun h0 h1 => σ0_deriv_pos_of_Ioo (by linarith) (by linarith))
    (fun h0 h1 => σ0_deriv_pos_of_Ioo (by linarith) (by linarith))
    (by simpa [a, b, c, d, decide_eq_true_eq, decide_eq_false_iff_not] using hnocb i j) hval
  rcases hor with hx_ne | hy_ne
  · refine fderiv_ne_zero_of_partial_x hdiff_F ?_
    have hd := ((((hu_d.mul_const v).const_mul (r a)).add
      (((hu_d.const_sub 1).mul_const v).const_mul (r b))).add
      ((hu_d.mul_const (1 - v)).const_mul (r c))).add
      (((hu_d.const_sub 1).mul_const (1 - v)).const_mul (r d))
    have heq : deriv (fun x => F (x, p.2)) p.1 =
        -(deriv σ0 (p.1 - i - 1) * ((r a - r b) * v + (r c - r d) * (1 - v))) :=
      hd.deriv.trans (by ring)
    rw [heq]; exact neg_ne_zero.mpr hx_ne
  · refine fderiv_ne_zero_of_partial_y hdiff_F ?_
    have hd := ((((hv_d.const_mul u).const_mul (r a)).add
      ((hv_d.const_mul (1 - u)).const_mul (r b))).add
      (((hv_d.const_sub 1).const_mul u).const_mul (r c))).add
      (((hv_d.const_sub 1).const_mul (1 - u)).const_mul (r d))
    have heq : deriv (fun y => F (p.1, y)) p.2 =
        -(deriv σ0 (p.2 - j - 1) * ((r a - r c) * u + (r b - r d) * (1 - u))) :=
      hd.deriv.trans (by ring)
    rw [heq]; exact neg_ne_zero.mpr hy_ne
lemma leafGrad_top (L UL : Bool) (hLUL : L = false → UL = false)
    {u w0 w : ℝ → ℝ} {x y : ℝ}
    (hu_d : DifferentiableAt ℝ u x) (hw0_d : DifferentiableAt ℝ w0 y) (hw_d : DifferentiableAt ℝ w y)
    (hu_mem : 0 ≤ u x ∧ u x ≤ 1) (hw0_mem : 0 ≤ w0 y ∧ w0 y ≤ 1) (hw_mem : 0 ≤ w y ∧ w y ≤ 1)
    (hle : w0 y ≤ w y)
    (hu_nz : 0 < u x → u x < 1 → deriv u x ≠ 0)
    (hw0_nn : 0 ≤ deriv w0 y) (hw0_pos : 0 < w0 y → w0 y < 1 → 0 < deriv w0 y)
    (hw_nn : 0 ≤ deriv w y) (hw_pos : 0 < w y → w y < 1 → 0 < deriv w y)
    (hlev : (if L then (1 - u x) * (1 - w0 y) else 0) +
            (if UL then (1 - u x) * w0 y else 0) + u x * (1 - w y) = 1 / 2) :
    let F : ℝ × ℝ → ℝ := fun p =>
      (if L then (1 - u p.1) * (1 - w0 p.2) else 0) +
      (if UL then (1 - u p.1) * w0 p.2 else 0) + u p.1 * (1 - w p.2)
    fderiv ℝ F (x, y) ≠ 0 := by
  intro F
  have hdiff_F : DifferentiableAt ℝ F (x, y) := by
    have hdu : DifferentiableAt ℝ (fun p : ℝ × ℝ => u p.1) (x, y) := hu_d.comp (x, y) differentiableAt_fst
    have hdw0 : DifferentiableAt ℝ (fun p : ℝ × ℝ => w0 p.2) (x, y) := hw0_d.comp (x, y) differentiableAt_snd
    have hdw : DifferentiableAt ℝ (fun p : ℝ × ℝ => w p.2) (x, y) := hw_d.comp (x, y) differentiableAt_snd
    cases L <;> cases UL <;> dsimp [F] <;> fun_prop
  cases L <;> cases UL
  ·
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hlev
    have hux_pos : 0 < u x := by nlinarith
    have h1w_pos : 0 < 1 - w y := by nlinarith
    by_cases hux_lt : u x < 1
    · refine fderiv_ne_zero_of_partial_x hdiff_F ?_
      have hd : HasDerivAt (fun x' => F (x', y)) (deriv u x * (1 - w y)) x := by
        simpa [F] using hu_d.hasDerivAt.mul_const (1 - w y)
      rw [hd.deriv]; exact mul_ne_zero (hu_nz hux_pos hux_lt) (ne_of_gt h1w_pos)
    · have hux1 : u x = 1 := le_antisymm hu_mem.2 (le_of_not_gt hux_lt)
      have hw_eq : w y = 1 / 2 := by nlinarith
      refine fderiv_ne_zero_of_partial_y hdiff_F ?_
      have hd : HasDerivAt (fun y' => F (x, y')) (-(u x * deriv w y)) y := by
        have := (hw_d.hasDerivAt.const_sub 1).const_mul (u x)
        simpa [F, mul_neg] using this
      rw [hd.deriv, hux1, one_mul]
      linarith [hw_pos (by linarith) (by linarith)]
  · exfalso; exact absurd (hLUL rfl) (by decide)
  ·
    simp only [↓reduceIte, Bool.false_eq_true, add_zero] at hlev
    have hdy : deriv (fun y' => F (x, y')) y = -((1 - u x) * deriv w0 y + u x * deriv w y) := by
      have h1 := ((hw0_d.hasDerivAt.const_sub 1).const_mul (1 - u x))
      have h2 := ((hw_d.hasDerivAt.const_sub 1).const_mul (u x))
      have h3 := h1.add h2
      have : (fun y' => F (x, y')) = fun y' => (1 - u x) * (1 - w0 y') + u x * (1 - w y') := by
        funext y'; simp [F]
      rw [this]
      exact (h1.add h2).deriv.trans (by ring)
    by_cases hu0 : u x = 0
    · have hw0_eq : w0 y = 1 / 2 := by rw [hu0] at hlev; linarith
      refine fderiv_ne_zero_of_partial_y hdiff_F ?_
      rw [hdy, hu0]; linarith [hw0_pos (by linarith) (by linarith)]
    · by_cases hu1 : u x = 1
      · have hw_eq : w y = 1 / 2 := by rw [hu1] at hlev; linarith
        refine fderiv_ne_zero_of_partial_y hdiff_F ?_
        rw [hdy, hu1]; linarith [hw_pos (by linarith) (by linarith)]
      · have hu_pos : 0 < u x := lt_of_le_of_ne hu_mem.1 (Ne.symm hu0)
        have hu_lt : u x < 1 := lt_of_le_of_ne hu_mem.2 hu1
        by_cases hw0_mid : 0 < w0 y ∧ w0 y < 1
        · refine fderiv_ne_zero_of_partial_y hdiff_F ?_
          rw [hdy]; nlinarith [hw0_pos hw0_mid.1 hw0_mid.2, hw_nn]
        · by_cases hw_mid : 0 < w y ∧ w y < 1
          · refine fderiv_ne_zero_of_partial_y hdiff_F ?_
            rw [hdy]; nlinarith [hw_pos hw_mid.1 hw_mid.2, hw0_nn]
          · have hw0_end : w0 y = 0 ∨ w0 y = 1 := by
              by_contra h; push Not at h
              exact hw0_mid ⟨lt_of_le_of_ne hw0_mem.1 (Ne.symm h.1), lt_of_le_of_ne hw0_mem.2 h.2⟩
            have hw_end : w y = 0 ∨ w y = 1 := by
              by_contra h; push Not at h
              exact hw_mid ⟨lt_of_le_of_ne hw_mem.1 (Ne.symm h.1), lt_of_le_of_ne hw_mem.2 h.2⟩
            have ⟨hw0_z, hw_o⟩ : w0 y = 0 ∧ w y = 1 := by
              rcases hw0_end with h0 | h0 <;> rcases hw_end with h1 | h1 <;> (try exact ⟨h0, h1⟩) <;>
                (rw [h0, h1] at hlev hle; linarith)
            refine fderiv_ne_zero_of_partial_x hdiff_F ?_
            have h1 := ((hu_d.hasDerivAt.const_sub 1).mul_const (1 - w0 y))
            have h2 := (hu_d.hasDerivAt.mul_const (1 - w y))
            have hdx : deriv (fun x' => F (x', y)) x = deriv u x * ((1 - w y) - (1 - w0 y)) := by
              have : (fun x' => F (x', y)) = fun x' => (1 - u x') * (1 - w0 y) + u x' * (1 - w y) := by
                funext x'; simp [F]
              rw [this]
              exact (h1.add h2).deriv.trans (by ring)
            rw [hdx, hw0_z, hw_o]
            simpa using neg_ne_zero.mpr (hu_nz hu_pos hu_lt)
  ·
    simp only [↓reduceIte] at hlev
    have huw : u x * w y = 1 / 2 := by linarith
    have hu_pos : 0 < u x := by nlinarith
    have hw_pos' : 0 < w y := by nlinarith
    by_cases hw_lt : w y < 1
    · refine fderiv_ne_zero_of_partial_y hdiff_F ?_
      have heq : (fun y' => F (x, y')) = fun y' => 1 - u x * w y' := by funext y'; simp [F]; ring
      rw [heq]
      have hd : HasDerivAt (fun y' => 1 - u x * w y') (-(u x * deriv w y)) y :=
        (hw_d.hasDerivAt.const_mul (u x)).const_sub 1
      rw [hd.deriv]; nlinarith [hw_pos hw_pos' hw_lt]
    · have hw1 : w y = 1 := le_antisymm hw_mem.2 (le_of_not_gt hw_lt)
      have hu_eq : u x = 1 / 2 := by nlinarith
      refine fderiv_ne_zero_of_partial_x hdiff_F ?_
      have heq : (fun x' => F (x', y)) = fun x' => 1 - u x' * w y := by funext x'; simp [F]; ring
      rw [heq]
      have hd : HasDerivAt (fun x' => 1 - u x' * w y) (-(deriv u x * w y)) x :=
        (hu_d.hasDerivAt.mul_const (w y)).const_sub 1
      rw [hd.deriv, hw1, mul_one]
      exact neg_ne_zero.mpr (hu_nz (by linarith) (by linarith))
lemma leafGrad_bot (DL L : Bool) (hLDL : L = true → DL = true)
    {u s w : ℝ → ℝ} {x y : ℝ}
    (hu_d : DifferentiableAt ℝ u x) (hs_d : DifferentiableAt ℝ s y) (hw_d : DifferentiableAt ℝ w y)
    (hu_mem : 0 ≤ u x ∧ u x ≤ 1) (hs_mem : 0 ≤ s y ∧ s y ≤ 1) (hw_mem : 0 ≤ w y ∧ w y ≤ 1)
    (hu_nz : 0 < u x → u x < 1 → deriv u x ≠ 0)
    (hs_nn : 0 ≤ deriv s y) (hs_pos : 0 < s y → s y < 1 → 0 < deriv s y)
    (hw_nn : 0 ≤ deriv w y) (hw_pos : 0 < w y → w y < 1 → 0 < deriv w y)
    (hlev : (if DL then (1 - u x) * (1 - s y) else 0) +
            (if L then (1 - u x) * s y else 0) + u x * (1 - s y * w y) = 1 / 2) :
    let F : ℝ × ℝ → ℝ := fun p =>
      (if DL then (1 - u p.1) * (1 - s p.2) else 0) +
      (if L then (1 - u p.1) * s p.2 else 0) + u p.1 * (1 - s p.2 * w p.2)
    fderiv ℝ F (x, y) ≠ 0 := by
  intro F
  have hdiff_F : DifferentiableAt ℝ F (x, y) := by
    have hdu : DifferentiableAt ℝ (fun p : ℝ × ℝ => u p.1) (x, y) := hu_d.comp (x, y) differentiableAt_fst
    have hds : DifferentiableAt ℝ (fun p : ℝ × ℝ => s p.2) (x, y) := hs_d.comp (x, y) differentiableAt_snd
    have hdw : DifferentiableAt ℝ (fun p : ℝ × ℝ => w p.2) (x, y) := hw_d.comp (x, y) differentiableAt_snd
    cases DL <;> cases L <;> dsimp [F] <;> fun_prop
  cases DL <;> cases L
  ·
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hlev
    have hsw_le : s y * w y ≤ 1 := by nlinarith [hs_mem.1, hs_mem.2, hw_mem.1, hw_mem.2]
    have hu_pos : 0 < u x := by nlinarith [hu_mem.1, hsw_le]
    have hsw_lt : 0 < 1 - s y * w y := by nlinarith [hu_mem.1, hsw_le]
    by_cases hu_lt : u x < 1
    · refine fderiv_ne_zero_of_partial_x hdiff_F ?_
      have hd : HasDerivAt (fun x' => F (x', y)) (deriv u x * (1 - s y * w y)) x := by
        simpa [F] using hu_d.hasDerivAt.mul_const (1 - s y * w y)
      rw [hd.deriv]; exact mul_ne_zero (hu_nz hu_pos hu_lt) (ne_of_gt hsw_lt)
    · have hu1 : u x = 1 := le_antisymm hu_mem.2 (le_of_not_gt hu_lt)
      have hsw : s y * w y = 1 / 2 := by nlinarith
      have hs_pos' : 0 < s y := by nlinarith
      have hw_pos' : 0 < w y := by nlinarith
      refine fderiv_ne_zero_of_partial_y hdiff_F ?_
      have hd : HasDerivAt (fun y' => F (x, y')) (-(u x * (deriv s y * w y + s y * deriv w y))) y := by
        have hFeq : (fun y' => F (x, y')) = fun y' => u x * (1 - s y' * w y') := funext fun y' => by simp [F]
        rw [hFeq]
        exact (((hs_d.hasDerivAt.mul hw_d.hasDerivAt).const_sub 1).const_mul (u x)).congr_deriv (by ring)
      rw [hd.deriv, hu1, one_mul]
      by_cases hs_lt : s y < 1
      · nlinarith [hs_pos hs_pos' hs_lt, hw_nn]
      · have hs1 : s y = 1 := le_antisymm hs_mem.2 (le_of_not_gt hs_lt)
        have hw_lt : w y < 1 := by nlinarith
        nlinarith [hw_pos hw_pos' hw_lt, hs_nn]
  · exfalso; exact absurd (hLDL rfl) (by decide)
  ·
    simp only [↓reduceIte, Bool.false_eq_true, add_zero] at hlev
    have hs_pos' : 0 < s y := by
      by_contra h; push Not at h
      have hs0 : s y = 0 := le_antisymm h hs_mem.1
      rw [hs0] at hlev; linarith
    have hdy : deriv (fun y' => F (x, y')) y =
        -(deriv s y * ((1 - u x) + u x * w y) + s y * u x * deriv w y) := by
      have h1 := (hs_d.hasDerivAt.const_sub 1).const_mul (1 - u x)
      have h2 := ((hs_d.hasDerivAt.mul hw_d.hasDerivAt).const_sub 1).const_mul (u x)
      have : (fun y' => F (x, y')) = fun y' => (1 - u x) * (1 - s y') + u x * (1 - s y' * w y') := by
        funext y'; simp [F]
      rw [this]
      exact (h1.add h2).deriv.trans (by ring)
    by_cases hs_lt : s y < 1
    · refine fderiv_ne_zero_of_partial_y hdiff_F ?_
      rw [hdy]
      have hcoef : 0 < (1 - u x) + u x * w y := by
        by_contra h; push Not at h
        have h1 : 1 - u x = 0 := by nlinarith [hu_mem.1, hu_mem.2, hw_mem.1]
        have h2 : u x * w y = 0 := by nlinarith [hu_mem.1, hu_mem.2, hw_mem.1]
        have hu1 : u x = 1 := by linarith
        rw [hu1, one_mul] at h2
        rw [hu1, h2] at hlev; linarith
      have ht1 : 0 < deriv s y * ((1 - u x) + u x * w y) := mul_pos (hs_pos hs_pos' hs_lt) hcoef
      have ht2 : 0 ≤ s y * u x * deriv w y := mul_nonneg (mul_nonneg hs_mem.1 hu_mem.1) hw_nn
      linarith
    · have hs1 : s y = 1 := le_antisymm hs_mem.2 (le_of_not_gt hs_lt)
      have huw : u x * (1 - w y) = 1 / 2 := by rw [hs1] at hlev; linarith
      have hu_pos : 0 < u x := by nlinarith
      have hw_lt : w y < 1 := by nlinarith
      by_cases hw_pos' : 0 < w y
      · refine fderiv_ne_zero_of_partial_y hdiff_F ?_
        rw [hdy, hs1]
        nlinarith [hw_pos hw_pos' hw_lt, hs_nn, hu_mem.1, hu_mem.2]
      · have hw0 : w y = 0 := le_antisymm (le_of_not_gt hw_pos') hw_mem.1
        have hu_eq : u x = 1 / 2 := by rw [hw0] at huw; linarith
        refine fderiv_ne_zero_of_partial_x hdiff_F ?_
        have h1 := (hu_d.hasDerivAt.const_sub 1).mul_const (1 - s y)
        have h2 := hu_d.hasDerivAt.mul_const (1 - s y * w y)
        have : (fun x' => F (x', y)) = fun x' => (1 - u x') * (1 - s y) + u x' * (1 - s y * w y) := by
          funext x'; simp [F]
        change deriv (fun x' => F (x', y)) x ≠ 0
        rw [this, show deriv (fun x' => (1 - u x') * (1 - s y) + u x' * (1 - s y * w y)) x =
            -deriv u x * (1 - s y) + deriv u x * (1 - s y * w y) from (h1.add h2).deriv, hs1, hw0]
        simpa using hu_nz (by linarith) (by linarith)
  ·
    simp only [↓reduceIte] at hlev
    have husw : u x * s y * w y = 1 / 2 := by linarith
    have hsw_le : s y * w y ≤ 1 := by nlinarith [hs_mem.1, hs_mem.2, hw_mem.1, hw_mem.2]
    have hsw_nn : 0 ≤ s y * w y := mul_nonneg hs_mem.1 hw_mem.1
    have hu_pos : 0 < u x := by nlinarith [hu_mem.1, hu_mem.2, hsw_le, hsw_nn]
    have hs_pos' : 0 < s y := by nlinarith [hu_mem.1, hu_mem.2, hs_mem.1, hw_mem.1, hw_mem.2]
    have hw_pos' : 0 < w y := by nlinarith [hu_mem.1, hu_mem.2, hs_mem.1, hs_mem.2, hw_mem.1]
    have heq_y : (fun y' => F (x, y')) = fun y' => 1 - u x * (s y' * w y') := by
      funext y'; simp [F]; ring
    by_cases hs_lt : s y < 1
    · refine fderiv_ne_zero_of_partial_y hdiff_F ?_
      rw [heq_y]
      have hd : HasDerivAt (fun y' => 1 - u x * (s y' * w y'))
          (-(u x * (deriv s y * w y + s y * deriv w y))) y :=
        ((hs_d.hasDerivAt.mul hw_d.hasDerivAt).const_mul (u x)).const_sub 1
      have hpos : 0 < u x * (deriv s y * w y + s y * deriv w y) :=
        mul_pos hu_pos (add_pos_of_pos_of_nonneg (mul_pos (hs_pos hs_pos' hs_lt) hw_pos') (mul_nonneg hs_mem.1 hw_nn))
      rw [hd.deriv]; linarith
    · have hs1 : s y = 1 := le_antisymm hs_mem.2 (le_of_not_gt hs_lt)
      by_cases hw_lt : w y < 1
      · refine fderiv_ne_zero_of_partial_y hdiff_F ?_
        rw [heq_y]
        have hd : HasDerivAt (fun y' => 1 - u x * (s y' * w y'))
            (-(u x * (deriv s y * w y + s y * deriv w y))) y :=
          ((hs_d.hasDerivAt.mul hw_d.hasDerivAt).const_mul (u x)).const_sub 1
        have hpos : 0 < u x * (deriv s y * w y + s y * deriv w y) :=
          mul_pos hu_pos (add_pos_of_nonneg_of_pos (mul_nonneg hs_nn hw_mem.1) (mul_pos hs_pos' (hw_pos hw_pos' hw_lt)))
        rw [hd.deriv]; linarith
      · have hw1 : w y = 1 := le_antisymm hw_mem.2 (le_of_not_gt hw_lt)
        have hu_eq : u x = 1 / 2 := by rw [hs1, hw1] at husw; linarith
        refine fderiv_ne_zero_of_partial_x hdiff_F ?_
        have heq_x : (fun x' => F (x', y)) = fun x' => 1 - u x' * (s y * w y) := by
          funext x'; simp [F]; ring
        rw [heq_x]
        have hd : HasDerivAt (fun x' => 1 - u x' * (s y * w y)) (-(deriv u x * (s y * w y))) x :=
          (hu_d.hasDerivAt.mul_const (s y * w y)).const_sub 1
        rw [hd.deriv, hs1, hw1, mul_one, mul_one]
        exact neg_ne_zero.mpr (hu_nz (by linarith) (by linarith))
lemma phiS_eq_phiFour_open (T : Set (ℤ × ℤ)) (i j : ℤ) {p : ℝ × ℝ}
    (hx1 : (i : ℝ) + 1 / 5 ≤ p.1) (hx2 : p.1 ≤ (i : ℝ) + 9 / 5)
    (hy1 : (j : ℝ) + 1 / 5 ≤ p.2) (hy2 : p.2 ≤ (j : ℝ) + 9 / 5) :
    phiS T p = phiFour T i j p := by
  have hx_fl := Int.floor_le (p.1 - 1 / 2)
  have hx_lt := Int.lt_floor_add_one (p.1 - 1 / 2)
  have hy_fl := Int.floor_le (p.2 - 1 / 2)
  have hy_lt := Int.lt_floor_add_one (p.2 - 1 / 2)
  set i' := Int.floor (p.1 - 1 / 2)
  set j' := Int.floor (p.2 - 1 / 2)
  have hi_cases : i' = i - 1 ∨ i' = i ∨ i' = i + 1 := by
    have h1 : (i : ℝ) - 3 / 2 < (i' : ℝ) := by linarith
    have h2 : (i' : ℝ) < (i : ℝ) + 3 / 2 := by linarith
    have : i - 1 ≤ i' := by
      have : (i - 2 : ℤ) < i' := by exact_mod_cast (by push_cast; linarith : ((i - 2 : ℤ) : ℝ) < i')
      omega
    have : i' ≤ i + 1 := by
      have : i' < (i + 2 : ℤ) := by exact_mod_cast (by push_cast; linarith : (i' : ℝ) < ((i + 2 : ℤ) : ℝ))
      omega
    omega
  have hj_cases : j' = j - 1 ∨ j' = j ∨ j' = j + 1 := by
    have h1 : (j : ℝ) - 3 / 2 < (j' : ℝ) := by linarith
    have h2 : (j' : ℝ) < (j : ℝ) + 3 / 2 := by linarith
    have : j - 1 ≤ j' := by
      have : (j - 2 : ℤ) < j' := by exact_mod_cast (by push_cast; linarith : ((j - 2 : ℤ) : ℝ) < j')
      omega
    have : j' ≤ j + 1 := by
      have : j' < (j + 2 : ℤ) := by exact_mod_cast (by push_cast; linarith : (j' : ℝ) < ((j + 2 : ℤ) : ℝ))
      omega
    omega
  have hrow_eq : ∀ b : ℤ,
      (if (i', b) ∈ T then b0 (p.1 - i') else 0) +
      (if (i' + 1, b) ∈ T then b0 (p.1 - (i' + 1)) else 0) =
      (if (i, b) ∈ T then b0 (p.1 - i) else 0) +
      (if (i + 1, b) ∈ T then b0 (p.1 - (i + 1)) else 0) := by
    intro b
    rcases hi_cases with hi | hi | hi
    · rw [hi] at hx_lt ⊢
      have h0 : b0 (p.1 - ((i - 1 : ℤ) : ℝ)) = 0 := b0_zero_right (by push_cast; linarith)
      have h1 : b0 (p.1 - ((i : ℝ) + 1)) = 0 := b0_zero_left (by push_cast at hx_lt; linarith)
      rw [show (i - 1 : ℤ) + 1 = i by omega, h0, h1]; simp
    · rw [hi]
    · rw [hi] at hx_fl ⊢
      have h0 : b0 (p.1 - ((i : ℝ) + 1 + 1)) = 0 := b0_zero_left (by linarith)
      have h1 : b0 (p.1 - (i : ℝ)) = 0 := b0_zero_right (by push_cast at hx_fl; linarith)
      rw [Int.cast_add, Int.cast_one, h0, h1]; simp
  have hcol_eq : ∀ a : ℤ,
      (if (a, j') ∈ T then b0 (p.2 - j') else 0) +
      (if (a, j' + 1) ∈ T then b0 (p.2 - (j' + 1)) else 0) =
      (if (a, j) ∈ T then b0 (p.2 - j) else 0) +
      (if (a, j + 1) ∈ T then b0 (p.2 - (j + 1)) else 0) := by
    intro a
    rcases hj_cases with hj | hj | hj
    · rw [hj] at hy_lt ⊢
      have h0 : b0 (p.2 - ((j - 1 : ℤ) : ℝ)) = 0 := b0_zero_right (by push_cast; linarith)
      have h1 : b0 (p.2 - ((j : ℝ) + 1)) = 0 := b0_zero_left (by push_cast at hy_lt; linarith)
      rw [show (j - 1 : ℤ) + 1 = j by omega, h0, h1]; simp
    · rw [hj]
    · rw [hj] at hy_fl ⊢
      have h0 : b0 (p.2 - ((j : ℝ) + 1 + 1)) = 0 := b0_zero_left (by linarith)
      have h1 : b0 (p.2 - (j : ℝ)) = 0 := b0_zero_right (by push_cast at hy_fl; linarith)
      rw [Int.cast_add, Int.cast_one, h0, h1]; simp
  show phiFour T i' j' p = phiFour T i j p
  unfold phiFour
  have hfinL : ∀ (u v : ℝ) (c : Prop) [Decidable c],
      (if c then u * v else 0) = (if c then u else 0) * v := fun u v c _ => by split_ifs <;> ring
  have hfinR : ∀ (u v : ℝ) (c : Prop) [Decidable c],
      u * (if c then v else 0) = if c then u * v else 0 := fun u v c _ => by split_ifs <;> ring
  have hstep1 :
      (if (i', j') ∈ T then b0 (p.1 - i') * b0 (p.2 - j') else 0) +
      (if (i' + 1, j') ∈ T then b0 (p.1 - (i' + 1)) * b0 (p.2 - j') else 0) +
      (if (i', j' + 1) ∈ T then b0 (p.1 - i') * b0 (p.2 - (j' + 1)) else 0) +
      (if (i' + 1, j' + 1) ∈ T then b0 (p.1 - (i' + 1)) * b0 (p.2 - (j' + 1)) else 0) =
      ((if (i', j') ∈ T then b0 (p.1 - i') else 0) + (if (i' + 1, j') ∈ T then b0 (p.1 - (i' + 1)) else 0)) * b0 (p.2 - j') +
      ((if (i', j' + 1) ∈ T then b0 (p.1 - i') else 0) + (if (i' + 1, j' + 1) ∈ T then b0 (p.1 - (i' + 1)) else 0)) * b0 (p.2 - (j' + 1)) := by
    rw [hfinL, hfinL, hfinL, hfinL]; ring
  rw [hstep1, hrow_eq j', hrow_eq (j' + 1)]
  have hstep2 :
      ((if (i, j') ∈ T then b0 (p.1 - i) else 0) + (if (i + 1, j') ∈ T then b0 (p.1 - (i + 1)) else 0)) * b0 (p.2 - j') +
      ((if (i, j' + 1) ∈ T then b0 (p.1 - i) else 0) + (if (i + 1, j' + 1) ∈ T then b0 (p.1 - (i + 1)) else 0)) * b0 (p.2 - (j' + 1)) =
      b0 (p.1 - i) * ((if (i, j') ∈ T then b0 (p.2 - j') else 0) + (if (i, j' + 1) ∈ T then b0 (p.2 - (j' + 1)) else 0)) +
      b0 (p.1 - (i + 1)) * ((if (i + 1, j') ∈ T then b0 (p.2 - j') else 0) + (if (i + 1, j' + 1) ∈ T then b0 (p.2 - (j' + 1)) else 0)) := by
    rw [add_mul, add_mul, mul_add, mul_add, ← hfinL, ← hfinL, ← hfinL, ← hfinL, hfinR, hfinR, hfinR, hfinR]; ring
  rw [hstep2, hcol_eq i, hcol_eq (i + 1)]
  rw [mul_add, mul_add, hfinR, hfinR, hfinR, hfinR]; ring
theorem leafHomotopy_grad_ne_zero_up {S : Set (ℤ × ℤ)} {q : ℤ × ℤ}
    (hnc : ∀ i j : ℤ,
      ¬((i, j) ∈ S ∧ (i + 1, j + 1) ∈ S ∧ (i + 1, j) ∉ S ∧ (i, j + 1) ∉ S) ∧
      ¬((i + 1, j) ∈ S ∧ (i, j + 1) ∈ S ∧ (i, j) ∉ S ∧ (i + 1, j + 1) ∉ S))
    (hq : q ∈ S) (hB : (q.1, q.2 - 1) ∈ S) (hT : (q.1, q.2 + 1) ∉ S)
    (hDL : (q.1 - 1, q.2) ∈ S → (q.1 - 1, q.2 - 1) ∈ S)
    (hDR : (q.1 + 1, q.2) ∈ S → (q.1 + 1, q.2 - 1) ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hlev : leafHomotopy S q t p = 1 / 2) :
    fderiv ℝ (leafHomotopy S q t) p ≠ 0 := by
  classical
  have hnc_diff : ∀ i j : ℤ,
      ¬((i, j) ∈ S \ {q} ∧ (i + 1, j + 1) ∈ S \ {q} ∧ (i + 1, j) ∉ S \ {q} ∧ (i, j + 1) ∉ S \ {q}) ∧
      ¬((i + 1, j) ∈ S \ {q} ∧ (i, j + 1) ∈ S \ {q} ∧ (i, j) ∉ S \ {q} ∧ (i + 1, j + 1) ∉ S \ {q}) := by
    intro i j
    constructor
    · rintro ⟨h00, h11, h10, h01⟩
      by_cases h1 : (i + 1, j) = q
      · have hi : i = q.1 - 1 := by have := congrArg Prod.fst h1; omega
        have hj : j = q.2 := congrArg Prod.snd h1
        subst hi hj
        exact hT (by simpa [sub_add_cancel] using h11.1)
      · by_cases h2 : (i, j + 1) = q
        · have hi : i = q.1 := congrArg Prod.fst h2
          have hj : j = q.2 - 1 := by have := congrArg Prod.snd h2; omega
          subst hi hj
          exact h10 ⟨by simpa [sub_add_cancel] using hDR (by simpa [sub_add_cancel] using h11.1),
            by intro h; have := congrArg Prod.fst h; omega⟩
        · exact (hnc i j).1 ⟨h00.1, h11.1, fun h => h10 ⟨h, h1⟩, fun h => h01 ⟨h, h2⟩⟩
    · rintro ⟨h10, h01, h00, h11⟩
      by_cases h1 : (i, j) = q
      · subst h1; exact hT h01.1
      · by_cases h2 : (i + 1, j + 1) = q
        · have hi : i = q.1 - 1 := by have := congrArg Prod.fst h2; omega
          have hj : j = q.2 - 1 := by have := congrArg Prod.snd h2; omega
          subst hi hj
          exact h00 ⟨by simpa using hDL (by simpa [sub_add_cancel] using h01.1),
            by intro h; have := congrArg Prod.fst h; omega⟩
        · exact (hnc i j).2 ⟨h10.1, h01.1, fun h => h00 ⟨h, h1⟩, fun h => h11 ⟨h, h2⟩⟩
  set x := p.1 - q.1
  set y := p.2 - q.2
  set h := 1 - (7 / 5 : ℝ) * t
  have hh_le : h ≤ 1 := by dsimp [h]; linarith [ht.1]
  by_cases hout : x < -1 / 5 ∨ 6 / 5 < x ∨ y < -1 / 5 ∨ 6 / 5 < y
  · have hev : leafHomotopy S q t =ᶠ[𝓝 p] phiS (S \ {q}) := by
      rcases hout with hx1 | hx2 | hy1 | hy2
      · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
          (by linarith : p.1 < (q.1 : ℝ) - 1 / 5)] with p' hp'
        simp [leafHomotopy, b0_zero_left (by linarith : p'.1 - q.1 ≤ -1 / 5)]
      · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
          (by linarith : (q.1 : ℝ) + 6 / 5 < p.1)] with p' hp'
        simp [leafHomotopy, b0_zero_right (by linarith : 6 / 5 ≤ p'.1 - q.1)]
      · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
          (by linarith : p.2 < (q.2 : ℝ) - 1 / 5)] with p' hp'
        simp [leafHomotopy, σ0_zero (by linarith : p'.2 - q.2 ≤ -1 / 5)]
      · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
          (by linarith : (q.2 : ℝ) + 6 / 5 < p.2)] with p' hp'
        have : 1 / 5 ≤ p'.2 - q.2 - (1 - (7 / 5 : ℝ) * t) := by dsimp [h] at hh_le ⊢; linarith
        simp [leafHomotopy, σ0_one this]
    rw [hev.fderiv_eq]
    refine phiS_grad_ne_zero_of_noCheckerboard (fun i j => ?_) (hev.eq_of_nhds.symm.trans hlev)
    rintro (h1 | h2)
    · exact (hnc_diff i j).1 h1
    · exact (hnc_diff i j).2 ⟨h2.2.2.1, h2.2.2.2, h2.1, h2.2.1⟩
  push Not at hout
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩ := hout
  have hUL_imp : (q.1 - 1, q.2) ∉ S → (q.1 - 1, q.2 + 1) ∉ S := fun hL hUL =>
    (hnc (q.1 - 1) q.2).2 ⟨by simpa [sub_add_cancel] using hq, hUL, hL, by simpa [sub_add_cancel] using hT⟩
  have hUR_imp : (q.1 + 1, q.2) ∉ S → (q.1 + 1, q.2 + 1) ∉ S := fun hR hUR =>
    (hnc q.1 q.2).1 ⟨hq, hUR, hR, hT⟩
  have hσ_diff : ∀ a : ℝ, DifferentiableAt ℝ σ0 a := fun a => (σ0_contDiff.differentiable (by simp)).differentiableAt
  have hσ_mono : ∀ {a b : ℝ}, a ≤ b → σ0 a ≤ σ0 b := fun {a b} hab => by
    by_contra hlt; push Not at hlt
    have hab' : a < b := lt_of_le_of_ne hab (by rintro rfl; exact lt_irrefl _ hlt)
    by_cases ha : a ≤ -1 / 5
    · linarith [σ0_zero ha, σ0_nonneg b]
    · by_cases hb : 1 / 5 ≤ b
      · linarith [σ0_one hb, σ0_le_one a]
      · exact not_lt.mpr (le_of_lt (σ0_strictMono_Ioo (by linarith) (by linarith) hab')) hlt
  have hσ_nn : ∀ a : ℝ, 0 ≤ deriv σ0 a := σ0_deriv_nonneg
  have hσ_pos : ∀ a : ℝ, 0 < σ0 a → σ0 a < 1 → 0 < deriv σ0 a := fun _ => σ0_deriv_pos_of_Ioo
  have hshifted_d : ∀ c a : ℝ, DifferentiableAt ℝ (fun z : ℝ => σ0 (z - c)) a := fun c a =>
    DifferentiableAt.comp (g := σ0) (f := fun z : ℝ => z - c) a (hσ_diff (a - c)) (differentiableAt_id.sub_const c)
  have hshifted_deriv : ∀ c a : ℝ, deriv (fun z : ℝ => σ0 (z - c)) a = deriv σ0 (a - c) := fun c a => by
    have hd := (hσ_diff (a - c)).hasDerivAt.comp a ((hasDerivAt_id a).sub_const c)
    simpa [Function.comp_def] using hd.deriv
  have h1m_d : ∀ c a : ℝ, DifferentiableAt ℝ (fun z : ℝ => 1 - σ0 (z - c)) a := fun c a =>
    (differentiableAt_const 1).sub (hshifted_d c a)
  have h1m_deriv : ∀ c a : ℝ, deriv (fun z : ℝ => 1 - σ0 (z - c)) a = -deriv σ0 (a - c) := fun c a => by
    have hd := (hshifted_d c a).hasDerivAt.const_sub 1
    rw [hshifted_deriv] at hd; exact hd.deriv
  by_cases hxp : x < 4 / 5
  ·
    let u : ℝ → ℝ := fun x' => σ0 (x' - q.1)
    have hx_open : (q.1 : ℝ) - 4 / 5 < p.1 ∧ p.1 < (q.1 : ℝ) + 4 / 5 := ⟨by linarith, by linarith⟩
    have hx_nhds : {p' : ℝ × ℝ | (q.1 : ℝ) - 4 / 5 < p'.1 ∧ p'.1 < (q.1 : ℝ) + 4 / 5} ∈ 𝓝 p :=
      ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).mem_nhds hx_open
    by_cases hyp : y < 4 / 5
    ·
      have hy_open : (q.2 : ℝ) - 4 / 5 < p.2 ∧ p.2 < (q.2 : ℝ) + 4 / 5 := ⟨by linarith, by linarith⟩
      have hy_nhds : {p' : ℝ × ℝ | (q.2 : ℝ) - 4 / 5 < p'.2 ∧ p'.2 < (q.2 : ℝ) + 4 / 5} ∈ 𝓝 p :=
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds hy_open
      let s : ℝ → ℝ := fun y' => σ0 (y' - q.2)
      let w : ℝ → ℝ := fun y' => σ0 (y' - q.2 - h)
      set DL : Bool := decide ((q.1 - 1, q.2 - 1) ∈ S)
      set L : Bool := decide ((q.1 - 1, q.2) ∈ S)
      let F : ℝ × ℝ → ℝ := fun p' =>
        (if DL then (1 - u p'.1) * (1 - s p'.2) else 0) +
        (if L then (1 - u p'.1) * s p'.2 else 0) + u p'.1 * (1 - s p'.2 * w p'.2)
      have hev : leafHomotopy S q t =ᶠ[𝓝 p] F := by
        filter_upwards [hx_nhds, hy_nhds] with p' ⟨h1, h2⟩ ⟨h3, h4⟩
        unfold leafHomotopy
        rw [phiS_eq_phiFour_open (S \ {q}) (q.1 - 1) (q.2 - 1)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
        unfold phiFour
        have hx0 : b0 (p'.1 - (q.1 - 1 : ℤ)) = 1 - u p'.1 := by
          rw [show p'.1 - (q.1 - 1 : ℤ) = (p'.1 - q.1) + 1 by push_cast; ring, b0_eq_one_sub_σ0 (by linarith)]
          simp [u]
        have hx1 : b0 (p'.1 - (((q.1 - 1 : ℤ) : ℝ) + 1)) = u p'.1 := by
          rw [show p'.1 - (((q.1 - 1 : ℤ) : ℝ) + 1) = p'.1 - q.1 by push_cast; ring, b0_eq_σ0 (by linarith)]
        have hy0 : b0 (p'.2 - (q.2 - 1 : ℤ)) = 1 - s p'.2 := by
          rw [show p'.2 - (q.2 - 1 : ℤ) = (p'.2 - q.2) + 1 by push_cast; ring, b0_eq_one_sub_σ0 (by linarith)]
          simp [s]
        have hy1 : b0 (p'.2 - (((q.2 - 1 : ℤ) : ℝ) + 1)) = s p'.2 := by
          rw [show p'.2 - (((q.2 - 1 : ℤ) : ℝ) + 1) = p'.2 - q.2 by push_cast; ring, b0_eq_σ0 (by linarith)]
        have hB' : (q.1, q.2 - 1) ∈ S \ {q} := ⟨hB, fun he => by have := congrArg Prod.snd he; omega⟩
        have hDL' : (q.1 - 1, q.2 - 1) ∈ S \ {q} ↔ DL = true := by
          simp [DL, Set.mem_diff, Set.mem_singleton_iff, show (q.1 - 1, q.2 - 1) ≠ q from fun he => by have := congrArg Prod.fst he; omega]
        have hL' : (q.1 - 1, q.2) ∈ S \ {q} ↔ L = true := by
          simp [L, Set.mem_diff, Set.mem_singleton_iff, show (q.1 - 1, q.2) ≠ q from fun he => by have := congrArg Prod.fst he; omega]
        have hbx : b0 (p'.1 - q.1) = u p'.1 := b0_eq_σ0 (by linarith)
        simp only [sub_add_cancel, hx0, hx1, hy0, hy1, hbx, hB', hDL', hL', show q ∉ S \ {q} by simp,
          ↓reduceIte, add_zero, F, u, s, w, h]
        split_ifs <;> ring
      rw [hev.fderiv_eq]
      exact leafGrad_bot DL L
        (by intro hL; simp only [L, DL, decide_eq_true_eq] at hL ⊢; exact hDL hL)
        (hshifted_d q.1 p.1) (hshifted_d q.2 p.2) (hshifted_d (q.2 + h) p.2 |> fun h' => by
          simpa [w, sub_sub] using h')
        ⟨σ0_nonneg _, σ0_le_one _⟩ ⟨σ0_nonneg _, σ0_le_one _⟩ ⟨σ0_nonneg _, σ0_le_one _⟩
        (fun h0 h1 => by rw [show deriv u p.1 = deriv σ0 (p.1 - q.1) from hshifted_deriv q.1 p.1]; exact ne_of_gt (hσ_pos _ h0 h1))
        (by rw [show deriv s p.2 = deriv σ0 (p.2 - q.2) from hshifted_deriv q.2 p.2]; exact hσ_nn _)
        (fun h0 h1 => by rw [show deriv s p.2 = deriv σ0 (p.2 - q.2) from hshifted_deriv q.2 p.2]; exact hσ_pos _ h0 h1)
        (by rw [show deriv w p.2 = deriv σ0 (p.2 - q.2 - h) by simpa [w, sub_sub] using hshifted_deriv (q.2 + h) p.2]; exact hσ_nn _)
        (fun h0 h1 => by rw [show deriv w p.2 = deriv σ0 (p.2 - q.2 - h) by simpa [w, sub_sub] using hshifted_deriv (q.2 + h) p.2]; exact hσ_pos _ h0 h1)
        (by simpa [F] using hev.eq_of_nhds.symm.trans hlev)
    ·
      push Not at hyp
      have hy_open : (q.2 : ℝ) + 1 / 5 < p.2 ∧ p.2 < (q.2 : ℝ) + 9 / 5 := ⟨by linarith, by linarith⟩
      have hy_nhds : {p' : ℝ × ℝ | (q.2 : ℝ) + 1 / 5 < p'.2 ∧ p'.2 < (q.2 : ℝ) + 9 / 5} ∈ 𝓝 p :=
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds hy_open
      let w0 : ℝ → ℝ := fun y' => σ0 (y' - q.2 - 1)
      let w : ℝ → ℝ := fun y' => σ0 (y' - q.2 - h)
      set L : Bool := decide ((q.1 - 1, q.2) ∈ S)
      set UL : Bool := decide ((q.1 - 1, q.2 + 1) ∈ S)
      let F : ℝ × ℝ → ℝ := fun p' =>
        (if L then (1 - u p'.1) * (1 - w0 p'.2) else 0) +
        (if UL then (1 - u p'.1) * w0 p'.2 else 0) + u p'.1 * (1 - w p'.2)
      have hev : leafHomotopy S q t =ᶠ[𝓝 p] F := by
        filter_upwards [hx_nhds, hy_nhds] with p' ⟨h1, h2⟩ ⟨h3, h4⟩
        unfold leafHomotopy
        rw [phiS_eq_phiFour_open (S \ {q}) (q.1 - 1) q.2
          (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith)]
        unfold phiFour
        have hx0 : b0 (p'.1 - (q.1 - 1 : ℤ)) = 1 - u p'.1 := by
          rw [show p'.1 - (q.1 - 1 : ℤ) = (p'.1 - q.1) + 1 by push_cast; ring, b0_eq_one_sub_σ0 (by linarith)]
          simp [u]
        have hx1 : b0 (p'.1 - (((q.1 - 1 : ℤ) : ℝ) + 1)) = u p'.1 := by
          rw [show p'.1 - (((q.1 - 1 : ℤ) : ℝ) + 1) = p'.1 - q.1 by push_cast; ring, b0_eq_σ0 (by linarith)]
        have hy0 : b0 (p'.2 - q.2) = 1 - w0 p'.2 := b0_eq_one_sub_σ0 (by linarith)
        have hy1 : b0 (p'.2 - ((q.2 : ℝ) + 1)) = w0 p'.2 := by
          rw [show p'.2 - ((q.2 : ℝ) + 1) = p'.2 - q.2 - 1 by ring, b0_eq_σ0 (by linarith)]
        have hsy : σ0 (p'.2 - q.2) = 1 := σ0_one (by linarith)
        have hT' : (q.1, q.2 + 1) ∉ S \ {q} := fun hm => hT hm.1
        have hL' : (q.1 - 1, q.2) ∈ S \ {q} ↔ L = true := by
          simp [L, Set.mem_diff, Set.mem_singleton_iff, show (q.1 - 1, q.2) ≠ q from fun he => by have := congrArg Prod.fst he; omega]
        have hUL' : (q.1 - 1, q.2 + 1) ∈ S \ {q} ↔ UL = true := by
          simp [UL, Set.mem_diff, Set.mem_singleton_iff, show (q.1 - 1, q.2 + 1) ≠ q from fun he => by have := congrArg Prod.fst he; omega]
        have hbx : b0 (p'.1 - q.1) = u p'.1 := b0_eq_σ0 (by linarith)
        simp only [sub_add_cancel, hx0, hx1, hy0, hy1, hbx, hsy, hT', hL', hUL', show q ∉ S \ {q} by simp,
          ↓reduceIte, add_zero, mul_one, F, u, w0, w, h]
      rw [hev.fderiv_eq]
      exact leafGrad_top L UL
        (by intro hL; simp only [L, UL, decide_eq_false_iff_not] at hL ⊢; exact hUL_imp hL)
        (hshifted_d q.1 p.1)
        (by simpa [w0, sub_sub] using hshifted_d (q.2 + 1) p.2)
        (by simpa [w, sub_sub] using hshifted_d (q.2 + h) p.2)
        ⟨σ0_nonneg _, σ0_le_one _⟩ ⟨σ0_nonneg _, σ0_le_one _⟩ ⟨σ0_nonneg _, σ0_le_one _⟩
        (hσ_mono (by linarith))
        (fun h0 h1 => by rw [show deriv u p.1 = deriv σ0 (p.1 - q.1) from hshifted_deriv q.1 p.1]; exact ne_of_gt (hσ_pos _ h0 h1))
        (by rw [show deriv w0 p.2 = deriv σ0 (p.2 - q.2 - 1) by simpa [w0, sub_sub] using hshifted_deriv (q.2 + 1) p.2]; exact hσ_nn _)
        (fun h0 h1 => by rw [show deriv w0 p.2 = deriv σ0 (p.2 - q.2 - 1) by simpa [w0, sub_sub] using hshifted_deriv (q.2 + 1) p.2]; exact hσ_pos _ h0 h1)
        (by rw [show deriv w p.2 = deriv σ0 (p.2 - q.2 - h) by simpa [w, sub_sub] using hshifted_deriv (q.2 + h) p.2]; exact hσ_nn _)
        (fun h0 h1 => by rw [show deriv w p.2 = deriv σ0 (p.2 - q.2 - h) by simpa [w, sub_sub] using hshifted_deriv (q.2 + h) p.2]; exact hσ_pos _ h0 h1)
        (by simpa [F] using hev.eq_of_nhds.symm.trans hlev)
  ·
    push Not at hxp
    let u : ℝ → ℝ := fun x' => 1 - σ0 (x' - q.1 - 1)
    have hx_open : (q.1 : ℝ) + 1 / 5 < p.1 ∧ p.1 < (q.1 : ℝ) + 9 / 5 := ⟨by linarith, by linarith⟩
    have hx_nhds : {p' : ℝ × ℝ | (q.1 : ℝ) + 1 / 5 < p'.1 ∧ p'.1 < (q.1 : ℝ) + 9 / 5} ∈ 𝓝 p :=
      ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).mem_nhds hx_open
    by_cases hyp : y < 4 / 5
    ·
      have hy_open : (q.2 : ℝ) - 4 / 5 < p.2 ∧ p.2 < (q.2 : ℝ) + 4 / 5 := ⟨by linarith, by linarith⟩
      have hy_nhds : {p' : ℝ × ℝ | (q.2 : ℝ) - 4 / 5 < p'.2 ∧ p'.2 < (q.2 : ℝ) + 4 / 5} ∈ 𝓝 p :=
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds hy_open
      let s : ℝ → ℝ := fun y' => σ0 (y' - q.2)
      let w : ℝ → ℝ := fun y' => σ0 (y' - q.2 - h)
      set DR : Bool := decide ((q.1 + 1, q.2 - 1) ∈ S)
      set R : Bool := decide ((q.1 + 1, q.2) ∈ S)
      let F : ℝ × ℝ → ℝ := fun p' =>
        (if DR then (1 - u p'.1) * (1 - s p'.2) else 0) +
        (if R then (1 - u p'.1) * s p'.2 else 0) + u p'.1 * (1 - s p'.2 * w p'.2)
      have hev : leafHomotopy S q t =ᶠ[𝓝 p] F := by
        filter_upwards [hx_nhds, hy_nhds] with p' ⟨h1, h2⟩ ⟨h3, h4⟩
        unfold leafHomotopy
        rw [phiS_eq_phiFour_open (S \ {q}) q.1 (q.2 - 1)
          (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)]
        unfold phiFour
        have hx0 : b0 (p'.1 - q.1) = u p'.1 := b0_eq_one_sub_σ0 (by linarith)
        have hx1 : b0 (p'.1 - ((q.1 : ℝ) + 1)) = 1 - u p'.1 := by
          rw [show p'.1 - ((q.1 : ℝ) + 1) = p'.1 - q.1 - 1 by ring, b0_eq_σ0 (by linarith)]
          dsimp [u]; ring
        have hy0 : b0 (p'.2 - (q.2 - 1 : ℤ)) = 1 - s p'.2 := by
          rw [show p'.2 - (q.2 - 1 : ℤ) = (p'.2 - q.2) + 1 by push_cast; ring, b0_eq_one_sub_σ0 (by linarith)]
          simp [s]
        have hy1 : b0 (p'.2 - (((q.2 - 1 : ℤ) : ℝ) + 1)) = s p'.2 := by
          rw [show p'.2 - (((q.2 - 1 : ℤ) : ℝ) + 1) = p'.2 - q.2 by push_cast; ring, b0_eq_σ0 (by linarith)]
        have hB' : (q.1, q.2 - 1) ∈ S \ {q} := ⟨hB, fun he => by have := congrArg Prod.snd he; omega⟩
        have hDR' : (q.1 + 1, q.2 - 1) ∈ S \ {q} ↔ DR = true := by
          simp [DR, Set.mem_diff, Set.mem_singleton_iff, show (q.1 + 1, q.2 - 1) ≠ q from fun he => by have := congrArg Prod.fst he; omega]
        have hR' : (q.1 + 1, q.2) ∈ S \ {q} ↔ R = true := by
          simp [R, Set.mem_diff, Set.mem_singleton_iff, show (q.1 + 1, q.2) ≠ q from fun he => by have := congrArg Prod.fst he; omega]
        have hbx : b0 (p'.1 - q.1) = u p'.1 := b0_eq_one_sub_σ0 (by linarith)
        simp only [sub_add_cancel, hx0, hx1, hy0, hy1, hbx, hB', hDR', hR', show q ∉ S \ {q} by simp,
          ↓reduceIte, add_zero, F, u, s, w, h]
        split_ifs <;> ring
      rw [hev.fderiv_eq]
      exact leafGrad_bot DR R
        (by intro hR; simp only [R, DR, decide_eq_true_eq] at hR ⊢; exact hDR hR)
        (by simpa [u, sub_sub] using h1m_d (q.1 + 1) p.1)
        (hshifted_d q.2 p.2)
        (by simpa [w, sub_sub] using hshifted_d (q.2 + h) p.2)
        ⟨sub_nonneg.mpr (σ0_le_one _), sub_le_self _ (σ0_nonneg _)⟩
        ⟨σ0_nonneg _, σ0_le_one _⟩ ⟨σ0_nonneg _, σ0_le_one _⟩
        (fun h0 h1 => by
          rw [show deriv u p.1 = -deriv σ0 (p.1 - q.1 - 1) by simpa [u, sub_sub] using h1m_deriv (q.1 + 1) p.1]
          exact neg_ne_zero.mpr (ne_of_gt (hσ_pos _ (by linarith) (by linarith))))
        (by rw [show deriv s p.2 = deriv σ0 (p.2 - q.2) from hshifted_deriv q.2 p.2]; exact hσ_nn _)
        (fun h0 h1 => by rw [show deriv s p.2 = deriv σ0 (p.2 - q.2) from hshifted_deriv q.2 p.2]; exact hσ_pos _ h0 h1)
        (by rw [show deriv w p.2 = deriv σ0 (p.2 - q.2 - h) by simpa [w, sub_sub] using hshifted_deriv (q.2 + h) p.2]; exact hσ_nn _)
        (fun h0 h1 => by rw [show deriv w p.2 = deriv σ0 (p.2 - q.2 - h) by simpa [w, sub_sub] using hshifted_deriv (q.2 + h) p.2]; exact hσ_pos _ h0 h1)
        (by simpa [F] using hev.eq_of_nhds.symm.trans hlev)
    ·
      push Not at hyp
      have hy_open : (q.2 : ℝ) + 1 / 5 < p.2 ∧ p.2 < (q.2 : ℝ) + 9 / 5 := ⟨by linarith, by linarith⟩
      have hy_nhds : {p' : ℝ × ℝ | (q.2 : ℝ) + 1 / 5 < p'.2 ∧ p'.2 < (q.2 : ℝ) + 9 / 5} ∈ 𝓝 p :=
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds hy_open
      let w0 : ℝ → ℝ := fun y' => σ0 (y' - q.2 - 1)
      let w : ℝ → ℝ := fun y' => σ0 (y' - q.2 - h)
      set R : Bool := decide ((q.1 + 1, q.2) ∈ S)
      set UR : Bool := decide ((q.1 + 1, q.2 + 1) ∈ S)
      let F : ℝ × ℝ → ℝ := fun p' =>
        (if R then (1 - u p'.1) * (1 - w0 p'.2) else 0) +
        (if UR then (1 - u p'.1) * w0 p'.2 else 0) + u p'.1 * (1 - w p'.2)
      have hev : leafHomotopy S q t =ᶠ[𝓝 p] F := by
        filter_upwards [hx_nhds, hy_nhds] with p' ⟨h1, h2⟩ ⟨h3, h4⟩
        unfold leafHomotopy
        rw [phiS_eq_phiFour_open (S \ {q}) q.1 q.2 (by linarith) (by linarith) (by linarith) (by linarith)]
        unfold phiFour
        have hx0 : b0 (p'.1 - q.1) = u p'.1 := b0_eq_one_sub_σ0 (by linarith)
        have hx1 : b0 (p'.1 - ((q.1 : ℝ) + 1)) = 1 - u p'.1 := by
          rw [show p'.1 - ((q.1 : ℝ) + 1) = p'.1 - q.1 - 1 by ring, b0_eq_σ0 (by linarith)]
          dsimp [u]; ring
        have hy0 : b0 (p'.2 - q.2) = 1 - w0 p'.2 := b0_eq_one_sub_σ0 (by linarith)
        have hy1 : b0 (p'.2 - ((q.2 : ℝ) + 1)) = w0 p'.2 := by
          rw [show p'.2 - ((q.2 : ℝ) + 1) = p'.2 - q.2 - 1 by ring, b0_eq_σ0 (by linarith)]
        have hsy : σ0 (p'.2 - q.2) = 1 := σ0_one (by linarith)
        have hT' : (q.1, q.2 + 1) ∉ S \ {q} := fun hm => hT hm.1
        have hR' : (q.1 + 1, q.2) ∈ S \ {q} ↔ R = true := by
          simp [R, Set.mem_diff, Set.mem_singleton_iff, show (q.1 + 1, q.2) ≠ q from fun he => by have := congrArg Prod.fst he; omega]
        have hUR' : (q.1 + 1, q.2 + 1) ∈ S \ {q} ↔ UR = true := by
          simp [UR, Set.mem_diff, Set.mem_singleton_iff, show (q.1 + 1, q.2 + 1) ≠ q from fun he => by have := congrArg Prod.fst he; omega]
        have hbx : b0 (p'.1 - q.1) = u p'.1 := b0_eq_one_sub_σ0 (by linarith)
        simp only [hx0, hx1, hy0, hy1, hbx, hsy, hT', hR', hUR', show q ∉ S \ {q} by simp,
          ↓reduceIte, add_zero, mul_one, F, u, w0, w, h]
        split_ifs <;> ring
      rw [hev.fderiv_eq]
      exact leafGrad_top R UR
        (by intro hR; simp only [R, UR, decide_eq_false_iff_not] at hR ⊢; exact hUR_imp hR)
        (by simpa [u, sub_sub] using h1m_d (q.1 + 1) p.1)
        (by simpa [w0, sub_sub] using hshifted_d (q.2 + 1) p.2)
        (by simpa [w, sub_sub] using hshifted_d (q.2 + h) p.2)
        ⟨sub_nonneg.mpr (σ0_le_one _), sub_le_self _ (σ0_nonneg _)⟩
        ⟨σ0_nonneg _, σ0_le_one _⟩ ⟨σ0_nonneg _, σ0_le_one _⟩
        (hσ_mono (by linarith))
        (fun h0 h1 => by
          rw [show deriv u p.1 = -deriv σ0 (p.1 - q.1 - 1) by simpa [u, sub_sub] using h1m_deriv (q.1 + 1) p.1]
          exact neg_ne_zero.mpr (ne_of_gt (hσ_pos _ (by linarith) (by linarith))))
        (by rw [show deriv w0 p.2 = deriv σ0 (p.2 - q.2 - 1) by simpa [w0, sub_sub] using hshifted_deriv (q.2 + 1) p.2]; exact hσ_nn _)
        (fun h0 h1 => by rw [show deriv w0 p.2 = deriv σ0 (p.2 - q.2 - 1) by simpa [w0, sub_sub] using hshifted_deriv (q.2 + 1) p.2]; exact hσ_pos _ h0 h1)
        (by rw [show deriv w p.2 = deriv σ0 (p.2 - q.2 - h) by simpa [w, sub_sub] using hshifted_deriv (q.2 + h) p.2]; exact hσ_nn _)
        (fun h0 h1 => by rw [show deriv w p.2 = deriv σ0 (p.2 - q.2 - h) by simpa [w, sub_sub] using hshifted_deriv (q.2 + h) p.2]; exact hσ_pos _ h0 h1)
        (by simpa [F] using hev.eq_of_nhds.symm.trans hlev)
lemma σ0_neg (t : ℝ) : σ0 (-t) = 1 - σ0 t := by
  unfold σ0 Real.smoothTransition
  set u := (t + 1 / 5) / (2 / 5 : ℝ)
  have h1 : (-t + 1 / 5) / (2 / 5 : ℝ) = 1 - u := by dsimp [u]; ring
  rw [h1, show 1 - (1 - u) = u by ring]
  have hp := Real.smoothTransition.pos_denom u
  have hne : expNegInvGlue (1 - u) + expNegInvGlue u ≠ 0 := by linarith
  field_simp [hne]; ring
lemma b0_one_sub (t : ℝ) : b0 (1 - t) = b0 t := by
  unfold b0
  rw [show (1 - t) - 1 = -t by ring, σ0_neg, show 1 - t = -(t - 1) by ring, σ0_neg]
  ring
lemma phiS_swap (S : Set (ℤ × ℤ)) (p : ℝ × ℝ) :
    phiS ((fun q : ℤ × ℤ => (q.2, q.1)) '' S) (p.2, p.1) = phiS S p := by
  have hmem : ∀ a b : ℤ, (a, b) ∈ (fun q : ℤ × ℤ => (q.2, q.1)) '' S ↔ (b, a) ∈ S := fun a b => by
    constructor
    · rintro ⟨⟨x, y⟩, hxy, he⟩
      cases he; exact hxy
    · intro h; exact ⟨(b, a), h, rfl⟩
  unfold phiS phiFour
  simp only [hmem]
  ring_nf
lemma phiS_flipY (S : Set (ℤ × ℤ)) (p : ℝ × ℝ) :
    phiS ((fun q : ℤ × ℤ => (q.1, -q.2)) '' S) (p.1, 1 - p.2) = phiS S p := by
  have hmem : ∀ a b : ℤ, (a, b) ∈ (fun q : ℤ × ℤ => (q.1, -q.2)) '' S ↔ (a, -b) ∈ S := fun a b => by
    constructor
    · rintro ⟨⟨x, y⟩, hxy, he⟩
      cases he; simpa using hxy
    · intro h; exact ⟨(a, -b), h, by simp⟩
  set i := Int.floor (p.1 - 1 / 2)
  set j := Int.floor (p.2 - 1 / 2)
  have hfl1 : (i : ℝ) ≤ p.1 - 1 / 2 := Int.floor_le (p.1 - 1 / 2)
  have hlt1 : p.1 - 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one (p.1 - 1 / 2)
  have hj1 : (( -j - 1 : ℤ) : ℝ) + 1 / 5 ≤ 1 - p.2 → 1 - p.2 ≤ (( -j - 1 : ℤ) : ℝ) + 9 / 5 →
      phiS ((fun q : ℤ × ℤ => (q.1, -q.2)) '' S) (p.1, 1 - p.2) = phiS S p := by
    intro h1 h2
    rw [phiS_eq_phiFour_open _ i (-j - 1)
      (by dsimp only; linarith) (by dsimp only; linarith) h1 h2]
    show phiFour _ i (-j - 1) (p.1, 1 - p.2) = phiFour S i j p
    unfold phiFour
    simp only [hmem, show -(-j - 1) = j + 1 by omega, show -(-j - 1 + 1) = j by omega]
    have hb1 : b0 (1 - p.2 - ((-j - 1 : ℤ) : ℝ)) = b0 (p.2 - ((j : ℝ) + 1)) := by
      rw [show 1 - p.2 - ((-j - 1 : ℤ) : ℝ) = 1 - (p.2 - ((j : ℝ) + 1)) by push_cast; ring, b0_one_sub]
    have hb2 : b0 (1 - p.2 - (((-j - 1 : ℤ) : ℝ) + 1)) = b0 (p.2 - (j : ℝ)) := by
      rw [show 1 - p.2 - (((-j - 1 : ℤ) : ℝ) + 1) = 1 - (p.2 - (j : ℝ)) by push_cast; ring, b0_one_sub]
    rw [hb1, hb2]; ring
  have hfl := Int.floor_le (p.2 - 1 / 2)
  have hlt := Int.lt_floor_add_one (p.2 - 1 / 2)
  exact hj1 (by push_cast; linarith) (by push_cast; linarith)
noncomputable def leafBumpUp (q : ℤ × ℤ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  b0 (p.1 - q.1) * σ0 (p.2 - q.2) * (1 - σ0 (p.2 - q.2 - (1 - (7 / 5 : ℝ) * t)))
lemma leafBumpUp_contDiff (q : ℤ × ℤ) : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => leafBumpUp q tp.1 tp.2) := by
  unfold leafBumpUp
  have h1 : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => b0 (tp.2.1 - q.1)) :=
    b0_contDiff.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => σ0 (tp.2.2 - q.2)) :=
    σ0_contDiff.comp ((contDiff_snd.comp contDiff_snd).sub contDiff_const)
  have h3 : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => 1 - σ0 (tp.2.2 - q.2 - (1 - (7 / 5 : ℝ) * tp.1))) :=
    contDiff_const.sub (σ0_contDiff.comp (((contDiff_snd.comp contDiff_snd).sub contDiff_const).sub
      (contDiff_const.sub (contDiff_const.mul contDiff_fst))))
  exact (h1.mul h2).mul h3
lemma leafBumpUp_eq_zero {q : ℤ × ℤ} {t : ℝ} {p : ℝ × ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : p.1 ≤ (q.1 : ℝ) - 1 / 5 ∨ (q.1 : ℝ) + 6 / 5 ≤ p.1 ∨
         p.2 ≤ (q.2 : ℝ) - 1 / 5 ∨ (q.2 : ℝ) + 6 / 5 ≤ p.2) :
    leafBumpUp q t p = 0 := by
  unfold leafBumpUp
  rcases h with h1 | h2 | h3 | h4
  · simp [b0_zero_left (by linarith : p.1 - q.1 ≤ -1 / 5)]
  · simp [b0_zero_right (by linarith : 6 / 5 ≤ p.1 - q.1)]
  · simp [σ0_zero (by linarith : p.2 - q.2 ≤ -1 / 5)]
  · simp [σ0_one (by linarith [ht.1] : 1 / 5 ≤ p.2 - q.2 - (1 - (7 / 5 : ℝ) * t))]
noncomputable def leafBumpDir (dir : Fin 4) (q : ℤ × ℤ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  match dir with
  | 0 => leafBumpUp q t p
  | 1 => leafBumpUp (q.1, -q.2) t (p.1, 1 - p.2)
  | 2 => leafBumpUp (q.2, q.1) t (p.2, p.1)
  | 3 => leafBumpUp (q.2, -q.1) t (p.2, 1 - p.1)
private lemma leafBumpUp_comp {g : ℝ × (ℝ × ℝ) → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) (q : ℤ × ℤ) :
    ContDiff ℝ ∞ (fun tp => leafBumpUp q tp.1 (g tp)) := by
  unfold leafBumpUp
  have h1 : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => b0 ((g tp).1 - q.1)) :=
    b0_contDiff.comp (hg.fst.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => σ0 ((g tp).2 - q.2)) :=
    σ0_contDiff.comp (hg.snd.sub contDiff_const)
  have h3 : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => 1 - σ0 ((g tp).2 - q.2 - (1 - (7 / 5 : ℝ) * tp.1))) :=
    contDiff_const.sub (σ0_contDiff.comp ((hg.snd.sub contDiff_const).sub
      (contDiff_const.sub (contDiff_const.mul contDiff_fst))))
  exact (h1.mul h2).mul h3
lemma leafBumpDir_contDiff (dir : Fin 4) (q : ℤ × ℤ) :
    ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => leafBumpDir dir q tp.1 tp.2) := by
  have h1 : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => tp.2.1) := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => tp.2.2) := contDiff_snd.comp contDiff_snd
  match dir with
  | 0 => exact leafBumpUp_contDiff q
  | 1 => exact leafBumpUp_comp (h1.prodMk (contDiff_const.sub h2)) (q.1, -q.2)
  | 2 => exact leafBumpUp_comp (h2.prodMk h1) (q.2, q.1)
  | 3 => exact leafBumpUp_comp (h2.prodMk (contDiff_const.sub h1)) (q.2, -q.1)
lemma leafBumpDir_eq_zero {dir : Fin 4} {q : ℤ × ℤ} {t : ℝ} {p : ℝ × ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h : p.1 ≤ (q.1 : ℝ) - 1 / 5 ∨ (q.1 : ℝ) + 6 / 5 ≤ p.1 ∨
         p.2 ≤ (q.2 : ℝ) - 1 / 5 ∨ (q.2 : ℝ) + 6 / 5 ≤ p.2) :
    leafBumpDir dir q t p = 0 := by
  fin_cases dir <;> simp only [leafBumpDir] <;> apply leafBumpUp_eq_zero ht <;>
    rcases h with h1 | h2 | h3 | h4 <;> push_cast
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h2))
  · exact Or.inl h3
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inl h3
  · exact Or.inr (Or.inl h4)
lemma leafBumpDir_add_x (dir : Fin 4) (q : ℤ × ℤ) (k : ℤ) (t : ℝ) (p : ℝ × ℝ) :
    leafBumpDir dir (q.1 + k, q.2) t (p.1 + k, p.2) = leafBumpDir dir q t p := by
  fin_cases dir <;> simp only [leafBumpDir, leafBumpUp] <;> push_cast <;> ring_nf
def IsSimpleDir (S : Set (ℤ × ℤ)) (q : ℤ × ℤ) (dir : Fin 4) : Prop :=
  q ∈ S ∧ match dir with
  | 0 => (q.1, q.2 - 1) ∈ S ∧ (q.1, q.2 + 1) ∉ S ∧
         ((q.1 - 1, q.2) ∈ S → (q.1 - 1, q.2 - 1) ∈ S) ∧
         ((q.1 + 1, q.2) ∈ S → (q.1 + 1, q.2 - 1) ∈ S)
  | 1 => (q.1, q.2 + 1) ∈ S ∧ (q.1, q.2 - 1) ∉ S ∧
         ((q.1 - 1, q.2) ∈ S → (q.1 - 1, q.2 + 1) ∈ S) ∧
         ((q.1 + 1, q.2) ∈ S → (q.1 + 1, q.2 + 1) ∈ S)
  | 2 => (q.1 - 1, q.2) ∈ S ∧ (q.1 + 1, q.2) ∉ S ∧
         ((q.1, q.2 - 1) ∈ S → (q.1 - 1, q.2 - 1) ∈ S) ∧
         ((q.1, q.2 + 1) ∈ S → (q.1 - 1, q.2 + 1) ∈ S)
  | 3 => (q.1 + 1, q.2) ∈ S ∧ (q.1 - 1, q.2) ∉ S ∧
         ((q.1, q.2 - 1) ∈ S → (q.1 + 1, q.2 - 1) ∈ S) ∧
         ((q.1, q.2 + 1) ∈ S → (q.1 + 1, q.2 + 1) ∈ S)
lemma exists_dir_of_isSimple {S : Set (ℤ × ℤ)} {q : ℤ × ℤ}
    (hq : q ∈ S)
    (h12 :
      let r := (q.1 + 1, q.2) ∈ S; let l := (q.1 - 1, q.2) ∈ S
      let u := (q.1, q.2 + 1) ∈ S; let d := (q.1, q.2 - 1) ∈ S
      let ur := (q.1 + 1, q.2 + 1) ∈ S; let ul := (q.1 - 1, q.2 + 1) ∈ S
      let dr := (q.1 + 1, q.2 - 1) ∈ S; let dl := (q.1 - 1, q.2 - 1) ∈ S
      (d ∧ ¬l ∧ ¬r ∧ ¬u) ∨ (u ∧ ¬l ∧ ¬r ∧ ¬d) ∨ (l ∧ ¬u ∧ ¬d ∧ ¬r) ∨ (r ∧ ¬u ∧ ¬d ∧ ¬l) ∨
      (l ∧ d ∧ dl ∧ ¬r ∧ ¬u) ∨ (r ∧ d ∧ dr ∧ ¬l ∧ ¬u) ∨
      (l ∧ u ∧ ul ∧ ¬r ∧ ¬d) ∨ (r ∧ u ∧ ur ∧ ¬l ∧ ¬d) ∨
      (l ∧ d ∧ r ∧ dl ∧ dr ∧ ¬u) ∨ (l ∧ u ∧ r ∧ ul ∧ ur ∧ ¬d) ∨
      (d ∧ l ∧ u ∧ dl ∧ ul ∧ ¬r) ∨ (d ∧ r ∧ u ∧ dr ∧ ur ∧ ¬l)) :
    ∃ dir : Fin 4, IsSimpleDir S q dir := by
  rcases h12 with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, hq, h.1, h.2.2.2, fun hl => absurd hl h.2.1, fun hr => absurd hr h.2.2.1⟩
  · exact ⟨1, hq, h.1, h.2.2.2, fun hl => absurd hl h.2.1, fun hr => absurd hr h.2.2.1⟩
  · exact ⟨2, hq, h.1, h.2.2.2, fun hd => absurd hd h.2.2.1, fun hu => absurd hu h.2.1⟩
  · exact ⟨3, hq, h.1, h.2.2.2, fun hd => absurd hd h.2.2.1, fun hu => absurd hu h.2.1⟩
  · exact ⟨0, hq, h.2.1, h.2.2.2.2, fun _ => h.2.2.1, fun hr => absurd hr h.2.2.2.1⟩
  · exact ⟨0, hq, h.2.1, h.2.2.2.2, fun hl => absurd hl h.2.2.2.1, fun _ => h.2.2.1⟩
  · exact ⟨1, hq, h.2.1, h.2.2.2.2, fun _ => h.2.2.1, fun hr => absurd hr h.2.2.2.1⟩
  · exact ⟨1, hq, h.2.1, h.2.2.2.2, fun hl => absurd hl h.2.2.2.1, fun _ => h.2.2.1⟩
  · exact ⟨0, hq, h.2.1, h.2.2.2.2.2, fun _ => h.2.2.2.1, fun _ => h.2.2.2.2.1⟩
  · exact ⟨1, hq, h.2.1, h.2.2.2.2.2, fun _ => h.2.2.2.1, fun _ => h.2.2.2.2.1⟩
  · exact ⟨2, hq, h.2.1, h.2.2.2.2.2, fun _ => h.2.2.2.1, fun _ => h.2.2.2.2.1⟩
  · exact ⟨3, hq, h.2.1, h.2.2.2.2.2, fun _ => h.2.2.2.1, fun _ => h.2.2.2.2.1⟩
theorem leafHomotopyDir_grad_ne_zero {S : Set (ℤ × ℤ)} {q : ℤ × ℤ} {dir : Fin 4}
    (hnc : ∀ i j : ℤ,
      ¬((i, j) ∈ S ∧ (i + 1, j + 1) ∈ S ∧ (i + 1, j) ∉ S ∧ (i, j + 1) ∉ S) ∧
      ¬((i + 1, j) ∈ S ∧ (i, j + 1) ∈ S ∧ (i, j) ∉ S ∧ (i + 1, j + 1) ∉ S))
    (hs : IsSimpleDir S q dir)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hlev : phiS (S \ {q}) p + leafBumpDir dir q t p = 1 / 2) :
    fderiv ℝ (fun p' => phiS (S \ {q}) p' + leafBumpDir dir q t p') p ≠ 0 := by
  have hgrad_comp : ∀ (f : ℝ × ℝ → ℝ) (A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (b : ℝ × ℝ),
      DifferentiableAt ℝ f (A p + b) →
      fderiv ℝ f (A p + b) ≠ 0 →
      fderiv ℝ (fun p' => f (A p' + b)) p ≠ 0 := fun f A b hdf hne h0 => by
    have hd : HasFDerivAt (fun p' => f (A p' + b)) ((fderiv ℝ f (A p + b)).comp A.toContinuousLinearMap) p :=
      hdf.hasFDerivAt.comp p (A.toContinuousLinearMap.hasFDerivAt.add_const b)
    rw [hd.fderiv] at h0
    apply hne; apply ContinuousLinearMap.ext; intro v
    have := congrArg (fun L => L (A.symm v)) h0
    simpa [ContinuousLinearMap.comp_apply] using this
  fin_cases dir
  · exact leafHomotopy_grad_ne_zero_up hnc hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 ht hlev
  · let T : Set (ℤ × ℤ) := (fun c : ℤ × ℤ => (c.1, -c.2)) '' S
    have hTmem : ∀ a b : ℤ, (a, b) ∈ T ↔ (a, -b) ∈ S := fun a b =>
      ⟨fun ⟨⟨x, y⟩, hxy, he⟩ => by cases he; simpa using hxy, fun h => ⟨(a, -b), h, by simp⟩⟩
    have hTdiff : T \ {(q.1, -q.2)} = (fun c : ℤ × ℤ => (c.1, -c.2)) '' (S \ {q}) := by
      ext ⟨a, b⟩; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq, hTmem, mem_image, Prod.exists]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨a, -b, ⟨h1, fun hq => h2 ⟨congrArg Prod.fst hq, by have := congrArg Prod.snd hq; omega⟩⟩, by simp⟩
      · rintro ⟨x, y, ⟨h1, h2⟩, he1, he2⟩; subst he1 he2; exact ⟨by simpa using h1, fun ⟨ha, hb⟩ => h2 (Prod.ext ha (by omega))⟩
    have hncT : ∀ i j : ℤ,
        ¬((i, j) ∈ T ∧ (i + 1, j + 1) ∈ T ∧ (i + 1, j) ∉ T ∧ (i, j + 1) ∉ T) ∧
        ¬((i + 1, j) ∈ T ∧ (i, j + 1) ∈ T ∧ (i, j) ∉ T ∧ (i + 1, j + 1) ∉ T) := fun i j => by
      simp only [hTmem]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ => (hnc i (-j - 1)).2 ⟨by
          have : -(j + 1) = -j - 1 := by omega
          simpa [this] using h2, by
          have : -j - 1 + 1 = -j := by omega
          simpa [this] using h1, by
          have : -(j + 1) = -j - 1 := by omega
          simpa [this] using h4, by
          have : -j - 1 + 1 = -j := by omega
          simpa [this] using h3⟩,
        fun ⟨h1, h2, h3, h4⟩ => (hnc i (-j - 1)).1 ⟨by
          have : -(j + 1) = -j - 1 := by omega
          simpa [this] using h2, by
          have : -j - 1 + 1 = -j := by omega
          simpa [this] using h1, by
          have : -(j + 1) = -j - 1 := by omega
          simpa [this] using h4, by
          have : -j - 1 + 1 = -j := by omega
          simpa [this] using h3⟩⟩
    have heq_f : (fun p' : ℝ × ℝ => phiS (S \ {q}) p' + leafBumpDir 1 q t p') =
        fun p' => leafHomotopy T (q.1, -q.2) t (p'.1, 1 - p'.2) := funext fun p' => by
      have hp_eq := phiS_flipY (S \ {q}) p'
      unfold leafHomotopy leafBumpDir leafBumpUp
      dsimp only
      rw [hTdiff, hp_eq]
    change phiS (S \ {q}) p + leafBumpDir 1 q t p = 1 / 2 at hlev
    change fderiv ℝ (fun p' => phiS (S \ {q}) p' + leafBumpDir 1 q t p') p ≠ 0
    rw [congrFun heq_f p] at hlev; rw [heq_f]
    let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.neg ℝ)).toContinuousLinearEquiv
    have hne := leafHomotopy_grad_ne_zero_up hncT ((hTmem _ _).mpr (by simpa using hs.1))
      ((hTmem _ _).mpr (by simpa [show -(-q.2 - 1) = q.2 + 1 by omega] using hs.2.1))
      ((hTmem _ _).not.mpr (by simpa [show -(-q.2 + 1) = q.2 - 1 by omega] using hs.2.2.1))
      (fun h => (hTmem _ _).mpr (by simpa [show -(-q.2 - 1) = q.2 + 1 by omega] using hs.2.2.2.1 (by simpa using (hTmem _ _).mp h)))
      (fun h => (hTmem _ _).mpr (by simpa [show -(-q.2 - 1) = q.2 + 1 by omega] using hs.2.2.2.2 (by simpa using (hTmem _ _).mp h)))
      ht hlev
    have hsm := (leafHomotopy_contDiff T (q.1, -q.2)).comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hg := hgrad_comp (leafHomotopy T (q.1, -q.2) t) A (0, 1)
      (hsm.differentiable (by simp) _) (by simpa [A, sub_eq_add_neg, add_comm] using hne)
    rwa [show (fun p' : ℝ × ℝ => leafHomotopy T (q.1, -q.2) t (A p' + (0, 1))) =
      fun p' => leafHomotopy T (q.1, -q.2) t (p'.1, 1 - p'.2) from
        funext fun p' => by simp [A, sub_eq_add_neg, add_comm]] at hg
  · let T : Set (ℤ × ℤ) := (fun c : ℤ × ℤ => (c.2, c.1)) '' S
    have hTmem : ∀ a b : ℤ, (a, b) ∈ T ↔ (b, a) ∈ S := fun a b =>
      ⟨fun ⟨⟨x, y⟩, hxy, he⟩ => by cases he; exact hxy, fun h => ⟨(b, a), h, rfl⟩⟩
    have hTdiff : T \ {(q.2, q.1)} = (fun c : ℤ × ℤ => (c.2, c.1)) '' (S \ {q}) := by
      ext ⟨a, b⟩; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq, hTmem, mem_image, Prod.exists]
      exact ⟨fun ⟨h1, h2⟩ => ⟨b, a, ⟨h1, fun hq => h2 ⟨congrArg Prod.snd hq, congrArg Prod.fst hq⟩⟩, rfl, rfl⟩,
             fun ⟨x, y, ⟨h1, h2⟩, he1, he2⟩ => by subst he1 he2; exact ⟨h1, fun ⟨ha, hb⟩ => h2 (Prod.ext hb ha)⟩⟩
    have hncT : ∀ i j : ℤ,
        ¬((i, j) ∈ T ∧ (i + 1, j + 1) ∈ T ∧ (i + 1, j) ∉ T ∧ (i, j + 1) ∉ T) ∧
        ¬((i + 1, j) ∈ T ∧ (i, j + 1) ∈ T ∧ (i, j) ∉ T ∧ (i + 1, j + 1) ∉ T) := fun i j => by
      simp only [hTmem]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => (hnc j i).1 ⟨h1, h2, h4, h3⟩,
             fun ⟨h1, h2, h3, h4⟩ => (hnc j i).2 ⟨h2, h1, h3, h4⟩⟩
    have heq_f : (fun p' : ℝ × ℝ => phiS (S \ {q}) p' + leafBumpDir 2 q t p') =
        fun p' => leafHomotopy T (q.2, q.1) t (p'.2, p'.1) := funext fun p' => by
      have hp_eq := phiS_swap (S \ {q}) p'
      unfold leafHomotopy leafBumpDir leafBumpUp
      dsimp only
      rw [hTdiff, hp_eq]
    change phiS (S \ {q}) p + leafBumpDir 2 q t p = 1 / 2 at hlev
    change fderiv ℝ (fun p' => phiS (S \ {q}) p' + leafBumpDir 2 q t p') p ≠ 0
    rw [congrFun heq_f p] at hlev; rw [heq_f]
    let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (LinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearEquiv
    have hne := leafHomotopy_grad_ne_zero_up hncT ((hTmem _ _).mpr hs.1)
      ((hTmem _ _).mpr hs.2.1) ((hTmem _ _).not.mpr hs.2.2.1)
      (fun h => (hTmem _ _).mpr (hs.2.2.2.1 ((hTmem _ _).mp h)))
      (fun h => (hTmem _ _).mpr (hs.2.2.2.2 ((hTmem _ _).mp h))) ht hlev
    have hsm := (leafHomotopy_contDiff T (q.2, q.1)).comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hg := hgrad_comp (leafHomotopy T (q.2, q.1) t) A (0, 0) (hsm.differentiable (by simp) _) (by simpa [A, Prod.swap] using hne)
    rwa [show (fun p' : ℝ × ℝ => leafHomotopy T (q.2, q.1) t (A p' + (0, 0))) =
      fun p' => leafHomotopy T (q.2, q.1) t (p'.2, p'.1) from
        funext fun p' => by simp [A, Prod.swap]] at hg
  · let T : Set (ℤ × ℤ) := (fun c : ℤ × ℤ => (c.2, -c.1)) '' S
    have hTmem : ∀ a b : ℤ, (a, b) ∈ T ↔ (-b, a) ∈ S := fun a b =>
      ⟨fun ⟨⟨x, y⟩, hxy, he⟩ => by cases he; simpa using hxy, fun h => ⟨(-b, a), h, by simp⟩⟩
    have hTdiff : T \ {(q.2, -q.1)} = (fun c : ℤ × ℤ => (c.2, -c.1)) '' (S \ {q}) := by
      ext ⟨a, b⟩; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq, hTmem, mem_image, Prod.exists]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨-b, a, ⟨h1, fun hq => h2 ⟨congrArg Prod.snd hq, by have := congrArg Prod.fst hq; omega⟩⟩, by simp⟩
      · rintro ⟨x, y, ⟨h1, h2⟩, he1, he2⟩; subst he1 he2; exact ⟨by simpa using h1, fun ⟨ha, hb⟩ => h2 (Prod.ext (by omega) ha)⟩
    have hTd_eq : T \ {(q.2, -q.1)} = (fun c : ℤ × ℤ => (c.1, -c.2)) '' ((fun c : ℤ × ℤ => (c.2, c.1)) '' (S \ {q})) := by
      ext ⟨a, b⟩; rw [hTdiff]; simp
    have hncT : ∀ i j : ℤ,
        ¬((i, j) ∈ T ∧ (i + 1, j + 1) ∈ T ∧ (i + 1, j) ∉ T ∧ (i, j + 1) ∉ T) ∧
        ¬((i + 1, j) ∈ T ∧ (i, j + 1) ∈ T ∧ (i, j) ∉ T ∧ (i + 1, j + 1) ∉ T) := fun i j => by
      simp only [hTmem]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ => (hnc (-j - 1) i).2 ⟨by
          simpa [show -j - 1 + 1 = -j by omega] using h1, by
          simpa [show -(j + 1) = -j - 1 by omega, add_comm] using h2, by
          simpa [show -(j + 1) = -j - 1 by omega, add_comm] using h4, by
          simpa [show -j - 1 + 1 = -j by omega] using h3⟩,
        fun ⟨h1, h2, h3, h4⟩ => (hnc (-j - 1) i).1 ⟨by
          simpa [show -(j + 1) = -j - 1 by omega, add_comm] using h2, by
          simpa [show -j - 1 + 1 = -j by omega] using h1, by
          simpa [show -j - 1 + 1 = -j by omega] using h3, by
          simpa [show -(j + 1) = -j - 1 by omega, add_comm] using h4⟩⟩
    have heq_f : (fun p' : ℝ × ℝ => phiS (S \ {q}) p' + leafBumpDir 3 q t p') =
        fun p' => leafHomotopy T (q.2, -q.1) t (p'.2, 1 - p'.1) := funext fun p' => by
      have hp1 := phiS_flipY ((fun c : ℤ × ℤ => (c.2, c.1)) '' (S \ {q})) (p'.2, p'.1)
      have hp2 := phiS_swap (S \ {q}) p'
      unfold leafHomotopy leafBumpDir leafBumpUp
      dsimp only
      rw [hTd_eq, hp1, hp2]
    change phiS (S \ {q}) p + leafBumpDir 3 q t p = 1 / 2 at hlev
    change fderiv ℝ (fun p' => phiS (S \ {q}) p' + leafBumpDir 3 q t p') p ≠ 0
    rw [congrFun heq_f p] at hlev; rw [heq_f]
    let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      ((LinearEquiv.prodComm ℝ ℝ ℝ).trans (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.neg ℝ))).toContinuousLinearEquiv
    have hne := leafHomotopy_grad_ne_zero_up hncT ((hTmem _ _).mpr (by simpa using hs.1))
      ((hTmem _ _).mpr (by simpa [show -(-q.1 - 1) = q.1 + 1 by omega] using hs.2.1))
      ((hTmem _ _).not.mpr (by simpa [show -(-q.1 + 1) = q.1 - 1 by omega] using hs.2.2.1))
      (fun h => (hTmem _ _).mpr (by simpa [show -(-q.1 - 1) = q.1 + 1 by omega] using hs.2.2.2.1 (by simpa using (hTmem _ _).mp h)))
      (fun h => (hTmem _ _).mpr (by simpa [show -(-q.1 - 1) = q.1 + 1 by omega] using hs.2.2.2.2 (by simpa using (hTmem _ _).mp h)))
      ht hlev
    have hsm := (leafHomotopy_contDiff T (q.2, -q.1)).comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hg := hgrad_comp (leafHomotopy T (q.2, -q.1) t) A (0, 1)
      (hsm.differentiable (by simp) _) (by simpa [A, sub_eq_add_neg, add_comm] using hne)
    rwa [show (fun p' : ℝ × ℝ => leafHomotopy T (q.2, -q.1) t (A p' + (0, 1))) =
      fun p' => leafHomotopy T (q.2, -q.1) t (p'.2, 1 - p'.1) from
        funext fun p' => by simp [A, sub_eq_add_neg, add_comm]] at hg
noncomputable def leafHomotopyOrbit (S : Set (ℤ × ℤ)) (N : ℤ) (dir : Fin 4) (q : ℤ × ℤ)
    (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  let O : Set (ℤ × ℤ) := {c | ∃ m : ℤ, c = (q.1 + m * N, q.2)}
  let k := Int.floor ((p.1 - q.1 + 1) / (N : ℝ))
  phiS (S \ O) p + leafBumpDir dir (q.1 + k * N, q.2) (Real.smoothTransition t) p
private lemma leafHomotopyOrbit_locally_eq {S : Set (ℤ × ℤ)} {N : ℤ} {dir : Fin 4} {q : ℤ × ℤ}
    (hN : 4 ≤ N) (p : ℝ × ℝ) :
    ∃ (f : ℝ × (ℝ × ℝ) → ℝ),
      ContDiff ℝ ∞ f ∧
      (∀ᶠ p' in 𝓝 p, ∀ t : ℝ, leafHomotopyOrbit S N dir q t p' = f (t, p')) ∧
      ((f = fun tp => phiS (S \ {c | ∃ m : ℤ, c = (q.1 + m * N, q.2)}) tp.2) ∨
        ∃ k₀ : ℤ, f = fun tp =>
          phiS (S \ {c | ∃ m : ℤ, c = (q.1 + m * N, q.2)}) tp.2 + leafBumpDir dir (q.1 + k₀ * N, q.2) (Real.smoothTransition tp.1) tp.2) := by
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hτ : ∀ t : ℝ, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set k₀ := Int.floor ((p.1 - q.1 + 1) / (N : ℝ))
  have hfl : (k₀ : ℝ) * N ≤ p.1 - q.1 + 1 := (le_div_iff₀ hNp).mp (Int.floor_le _)
  have hlt : p.1 - q.1 + 1 < ((k₀ : ℝ) + 1) * N := (div_lt_iff₀ hNp).mp (Int.lt_floor_add_one _)
  set x := p.1 - (q.1 + k₀ * N)
  by_cases hmid : x < 7 / 5
  · refine ⟨fun tp => phiS (S \ {c | ∃ m : ℤ, c = (q.1 + m * N, q.2)}) tp.2 + leafBumpDir dir (q.1 + k₀ * N, q.2) (Real.smoothTransition tp.1) tp.2,
      ((phiS_contDiff _).comp contDiff_snd).add ((leafBumpDir_contDiff dir _).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)),
      ?_, Or.inr ⟨k₀, rfl⟩⟩
    by_cases hlo : -1 / 2 < x
    · filter_upwards [((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).mem_nhds
        (show (q.1 : ℝ) + k₀ * N - 1 / 2 < p.1 ∧ p.1 < (q.1 : ℝ) + k₀ * N + 7 / 5 by constructor <;> linarith)] with p' ⟨h1, h2⟩ t
      have h1' : (q.1 : ℝ) + k₀ * N - 1 / 2 < p'.1 := h1
      have h2' : p'.1 < (q.1 : ℝ) + k₀ * N + 7 / 5 := h2
      have hk_eq : Int.floor ((p'.1 - q.1 + 1) / (N : ℝ)) = k₀ :=
        Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hNp).mpr (by linarith), (div_lt_iff₀ hNp).mpr (by push_cast; rw [add_mul, one_mul]; linarith)⟩
      unfold leafHomotopyOrbit; dsimp only; rw [hk_eq]
    · push Not at hlo
      filter_upwards [((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).mem_nhds
        (show (q.1 : ℝ) + k₀ * N - 3 / 2 < p.1 ∧ p.1 < (q.1 : ℝ) + k₀ * N - 1 / 4 by constructor <;> linarith)] with p' ⟨h0, h1⟩ t
      have h0' : (q.1 : ℝ) + k₀ * N - 3 / 2 < p'.1 := h0
      have h1' : p'.1 < (q.1 : ℝ) + k₀ * N - 1 / 4 := h1
      have hk_eq : Int.floor ((p'.1 - q.1 + 1) / (N : ℝ)) = k₀ ∨ Int.floor ((p'.1 - q.1 + 1) / (N : ℝ)) = k₀ - 1 := by
        have hlo' : ((k₀ - 1 : ℤ) : ℝ) ≤ (p'.1 - q.1 + 1) / (N : ℝ) := (le_div_iff₀ hNp).mpr (by push_cast; rw [sub_mul, one_mul]; linarith)
        have hhi' : (p'.1 - q.1 + 1) / (N : ℝ) < ((k₀ : ℝ) + 1) := (div_lt_iff₀ hNp).mpr (by rw [add_mul, one_mul]; linarith)
        have hle1 := Int.le_floor.mpr hlo'
        have hlt1 : Int.floor ((p'.1 - q.1 + 1) / (N : ℝ)) < k₀ + 1 := Int.floor_lt.mpr (by push_cast; exact hhi')
        omega
      unfold leafHomotopyOrbit; dsimp only
      rcases hk_eq with hk | hk
      · rw [hk]
      · rw [hk, leafBumpDir_eq_zero (hτ t) (Or.inr (Or.inl (by push_cast; rw [sub_mul, one_mul]; linarith))),
            leafBumpDir_eq_zero (hτ t) (Or.inl (by push_cast; linarith))]
  · push Not at hmid
    refine ⟨fun tp => phiS (S \ {c | ∃ m : ℤ, c = (q.1 + m * N, q.2)}) tp.2,
      (phiS_contDiff _).comp contDiff_snd, ?_, Or.inl rfl⟩
    filter_upwards [((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).mem_nhds
      (show (q.1 : ℝ) + k₀ * N + 6 / 5 < p.1 ∧ p.1 < (q.1 : ℝ) + (k₀ + 1) * N - 1 by constructor <;> linarith)] with p' ⟨h1, h2⟩ t
    have h1' : (q.1 : ℝ) + k₀ * N + 6 / 5 < p'.1 := h1
    have h2' : p'.1 < (q.1 : ℝ) + (k₀ + 1) * N - 1 := h2
    have hk_eq : Int.floor ((p'.1 - q.1 + 1) / (N : ℝ)) = k₀ :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hNp).mpr (by linarith), (div_lt_iff₀ hNp).mpr (by push_cast; rw [add_mul, one_mul] at h2' ⊢; linarith)⟩
    unfold leafHomotopyOrbit; dsimp only; rw [hk_eq]
    rw [leafBumpDir_eq_zero (hτ t) (Or.inr (Or.inl (by push_cast; linarith))), add_zero]
lemma leafHomotopyOrbit_contDiff {S : Set (ℤ × ℤ)} {N : ℤ} {dir : Fin 4} {q : ℤ × ℤ} (hN : 4 ≤ N) :
    ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => leafHomotopyOrbit S N dir q tp.1 tp.2) := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨t, p⟩
  obtain ⟨f, hf_sm, hev, _⟩ := leafHomotopyOrbit_locally_eq (S := S) (dir := dir) (q := q) hN p
  exact hf_sm.contDiffAt.congr_of_eventuallyEq (by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hev] with ⟨t', p'⟩ hp
    exact hp t')
lemma leafHomotopyOrbit_periodic {S : Set (ℤ × ℤ)} {N : ℤ} {dir : Fin 4} {q : ℤ × ℤ}
    (hN : 4 ≤ N) (hper : ∀ i j, (i + N, j) ∈ S ↔ (i, j) ∈ S) (t : ℝ) (p : ℝ × ℝ) :
    leafHomotopyOrbit S N dir q t (p.1 + N, p.2) = leafHomotopyOrbit S N dir q t p := by
  have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hO_per : ∀ i j, (i + N, j) ∈ S \ {c | ∃ m : ℤ, c = (q.1 + m * N, q.2)} ↔
      (i, j) ∈ S \ {c | ∃ m : ℤ, c = (q.1 + m * N, q.2)} := fun i j => by
    simp only [Set.mem_diff, Set.mem_setOf_eq, Prod.mk.injEq, hper]
    refine and_congr_right fun _ => not_congr ?_
    exact ⟨fun ⟨m, h1, h2⟩ => ⟨m - 1, by linarith, h2⟩, fun ⟨m, h1, h2⟩ => ⟨m + 1, by linarith, h2⟩⟩
  have hfl : Int.floor (((p.1 + N) - q.1 + 1) / (N : ℝ)) = Int.floor ((p.1 - q.1 + 1) / (N : ℝ)) + 1 := by
    rw [show ((p.1 + N) - q.1 + 1) / (N : ℝ) = (p.1 - q.1 + 1) / (N : ℝ) + 1 by field_simp [hNp]; ring,
        Int.floor_add_one]
  unfold leafHomotopyOrbit; dsimp only
  apply congrArg₂ (· + ·) (phiS_periodic hO_per p)
  rw [hfl]
  have hb := leafBumpDir_add_x dir (q.1 + Int.floor ((p.1 - q.1 + 1) / (N : ℝ)) * N, q.2) N (Real.smoothTransition t) p
  have heq_q : q.1 + (Int.floor ((p.1 - q.1 + 1) / (N : ℝ)) + 1) * N =
      q.1 + Int.floor ((p.1 - q.1 + 1) / (N : ℝ)) * N + N := by ring
  rw [heq_q]; exact hb
private lemma per_mul {S : Set (ℤ × ℤ)} {N : ℤ} (hper : ∀ i j, (i + N, j) ∈ S ↔ (i, j) ∈ S)
    (u v k : ℤ) : (u + k * N, v) ∈ S ↔ (u, v) ∈ S := by
  induction k using Int.induction_on with
  | zero => simp
  | succ r ih => rw [show u + (r + 1 : ℤ) * N = (u + r * N) + N by ring, hper, ih]
  | pred r ih =>
    have hp := hper (u + (-(r : ℤ) - 1) * N) v
    rw [show u + (-(r : ℤ) - 1) * N + N = u + (-(r : ℤ)) * N by ring] at hp
    exact hp.symm.trans ih
lemma leafHomotopyOrbit_zero {S : Set (ℤ × ℤ)} {N : ℤ} {dir : Fin 4} {q : ℤ × ℤ}
    (hN : 4 ≤ N) (hper : ∀ i j, (i + N, j) ∈ S ↔ (i, j) ∈ S) (hq : q ∈ S) (p : ℝ × ℝ) :
    leafHomotopyOrbit S N dir q 0 p = phiS S p := by
  let O : Set (ℤ × ℤ) := {c | ∃ m : ℤ, c = (q.1 + m * N, q.2)}
  have hO_sub : O ⊆ S := by rintro ⟨i, j⟩ ⟨m, hm⟩; cases hm; exact (per_mul hper q.1 q.2 m).mpr hq
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  set k := Int.floor ((p.1 - q.1 + 1) / (N : ℝ))
  set r : ℤ × ℤ := (q.1 + k * N, q.2)
  have hfl : (k : ℝ) * N ≤ p.1 - q.1 + 1 := (le_div_iff₀ hNp).mp (Int.floor_le _)
  have hlt : p.1 - q.1 + 1 < ((k : ℝ) + 1) * N := (div_lt_iff₀ hNp).mp (Int.lt_floor_add_one _)
  have hphi_eq : phiS S p = phiS (insert r (S \ O)) p := by
    unfold phiS phiFour
    have hiff : ∀ i j : ℤ, p.1 - 1 / 2 - 1 ≤ i → (i : ℝ) ≤ p.1 - 1 / 2 + 1 →
        ((i, j) ∈ S ↔ (i, j) ∈ insert r (S \ O)) := fun i j h1 h2 => by
      simp only [Set.mem_insert_iff, Set.mem_sdiff, O, Set.mem_setOf_eq]
      constructor
      · intro hiS
        by_cases hm : ∃ m : ℤ, (i, j) = (q.1 + m * N, q.2)
        · rcases hm with ⟨m, hm⟩
          have hi : i = q.1 + m * N := congrArg Prod.fst hm
          have hj : j = q.2 := congrArg Prod.snd hm
          left
          have hkm : m = k := by
            have hir : (i : ℝ) = (q.1 : ℝ) + (m : ℝ) * (N : ℝ) := by exact_mod_cast hi
            have : (m : ℝ) * N ≤ p.1 - q.1 + 1 / 2 := by linarith
            have : p.1 - q.1 - 3 / 2 ≤ (m : ℝ) * N := by linarith
            have : ((m : ℝ) - k) * N < N := by rw [sub_mul]; rw [add_mul, one_mul] at hlt; linarith
            have : ((k : ℝ) - m) * N < 3 := by rw [sub_mul]; linarith
            have : (m : ℝ) - k < 1 := by nlinarith
            have : (k : ℝ) - m < 1 := by nlinarith
            have : m - k < 1 := by exact_mod_cast ‹(m : ℝ) - k < 1›
            have : k - m < 1 := by exact_mod_cast ‹(k : ℝ) - m < 1›
            omega
          exact Prod.ext (by dsimp [r]; rw [hi, hkm]) hj
        · exact Or.inr ⟨hiS, hm⟩
      · rintro (he | ⟨hiS, _⟩)
        · rw [he]; exact hO_sub ⟨k, rfl⟩
        · exact hiS
    set i₀ := Int.floor (p.1 - 1 / 2)
    have hfl0 := Int.floor_le (p.1 - 1 / 2)
    have hlt0 := Int.lt_floor_add_one (p.1 - 1 / 2)
    have e0 := hiff i₀ (Int.floor (p.2 - 1 / 2)) (by linarith) (by linarith)
    have e1 := hiff (i₀ + 1) (Int.floor (p.2 - 1 / 2)) (by push_cast; linarith) (by push_cast; linarith)
    have e2 := hiff i₀ (Int.floor (p.2 - 1 / 2) + 1) (by linarith) (by linarith)
    have e3 := hiff (i₀ + 1) (Int.floor (p.2 - 1 / 2) + 1) (by push_cast; linarith) (by push_cast; linarith)
    simp only [e0, e1, e2, e3]; congr
  unfold leafHomotopyOrbit; dsimp only
  rw [Real.smoothTransition.zero_of_nonpos le_rfl, hphi_eq]
  have hdiff_ins : (insert r (S \ O)) \ {r} = S \ O := by
    ext c; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hc, hne⟩; exact absurd rfl hne; exact hc
    · intro hc; exact ⟨Or.inr hc, fun he => hc.2 (by rw [he]; exact ⟨k, rfl⟩)⟩
  have hr_mem : r ∈ insert r (S \ O) := Set.mem_insert r _
  have hup_zero : ∀ (T : Set (ℤ × ℤ)) (c : ℤ × ℤ) (x : ℝ × ℝ),
      c ∈ T → phiS (T \ {c}) x + leafBumpUp c 0 x = phiS T x := fun T c x hc => by
    have := leafHomotopy_zero T c x hc; unfold leafHomotopy at this
    simpa [leafBumpUp] using this
  fin_cases dir
  · change phiS (S \ O) p + leafBumpUp r 0 p = phiS (insert r (S \ O)) p
    have := hup_zero (insert r (S \ O)) r p hr_mem; rwa [hdiff_ins] at this
  · change phiS (S \ O) p + leafBumpUp (r.1, -r.2) 0 (p.1, 1 - p.2) = phiS (insert r (S \ O)) p
    let T := (fun c : ℤ × ℤ => (c.1, -c.2)) '' (insert r (S \ O))
    have hTdiff : T \ {(r.1, -r.2)} = (fun c : ℤ × ℤ => (c.1, -c.2)) '' (S \ O) := by
      ext ⟨a, b⟩; simp only [T, Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq, mem_image, Prod.exists, Set.mem_insert_iff]
      constructor
      · rintro ⟨⟨x, y, hx, he1, he2⟩, hne⟩
        refine ⟨x, y, ?_, he1, he2⟩
        rcases hx with he | hx
        · exfalso; apply hne
          exact ⟨he1 ▸ congrArg Prod.fst he, he2 ▸ congrArg Neg.neg (congrArg Prod.snd he)⟩
        · exact hx
      · rintro ⟨x, y, hx, he1, he2⟩
        refine ⟨⟨x, y, Or.inr hx, he1, he2⟩, fun ⟨h1, h2⟩ => hx.2 ?_⟩
        exact ⟨k, Prod.ext (by dsimp [r] at h1 ⊢; linarith) (by dsimp [r] at h2 ⊢; omega)⟩
    have := hup_zero T (r.1, -r.2) (p.1, 1 - p.2) ⟨r, hr_mem, rfl⟩
    rw [hTdiff, phiS_flipY, phiS_flipY] at this; exact this
  · change phiS (S \ O) p + leafBumpUp (r.2, r.1) 0 (p.2, p.1) = phiS (insert r (S \ O)) p
    let T := (fun c : ℤ × ℤ => (c.2, c.1)) '' (insert r (S \ O))
    have hTdiff : T \ {(r.2, r.1)} = (fun c : ℤ × ℤ => (c.2, c.1)) '' (S \ O) := by
      ext ⟨a, b⟩; simp only [T, Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq, mem_image, Prod.exists, Set.mem_insert_iff]
      constructor
      · rintro ⟨⟨x, y, hx, he1, he2⟩, hne⟩
        refine ⟨x, y, ?_, he1, he2⟩
        rcases hx with he | hx
        · exfalso; apply hne
          exact ⟨he1 ▸ congrArg Prod.snd he, he2 ▸ congrArg Prod.fst he⟩
        · exact hx
      · rintro ⟨x, y, hx, he1, he2⟩
        refine ⟨⟨x, y, Or.inr hx, he1, he2⟩, fun ⟨h1, h2⟩ => hx.2 ⟨k, Prod.ext (by dsimp [r] at h2 ⊢; omega) (by dsimp [r] at h1 ⊢; omega)⟩⟩
    have := hup_zero T (r.2, r.1) (p.2, p.1) ⟨r, hr_mem, rfl⟩
    rw [hTdiff, phiS_swap, phiS_swap] at this; exact this
  · change phiS (S \ O) p + leafBumpUp (r.2, -r.1) 0 (p.2, 1 - p.1) = phiS (insert r (S \ O)) p
    let T := (fun c : ℤ × ℤ => (c.1, -c.2)) '' ((fun c : ℤ × ℤ => (c.2, c.1)) '' (insert r (S \ O)))
    have hTdiff : T \ {(r.2, -r.1)} = (fun c : ℤ × ℤ => (c.1, -c.2)) '' ((fun c : ℤ × ℤ => (c.2, c.1)) '' (S \ O)) := by
      ext ⟨a, b⟩; simp only [T, Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq, mem_image, Prod.exists, Set.mem_insert_iff]
      constructor
      · rintro ⟨⟨u, v, ⟨x, y, hx, hux, huy⟩, h1, h2⟩, hne⟩
        refine ⟨y, x, ⟨x, y, ?_, rfl, rfl⟩, h1 ▸ hux, h2 ▸ congrArg Neg.neg huy⟩
        rcases hx with he | hx
        · exfalso; apply hne
          have hxr := congrArg Prod.fst he; have hyr := congrArg Prod.snd he
          exact ⟨by omega, by omega⟩
        · exact hx
      · rintro ⟨u, v, ⟨x, y, hx, hux, huy⟩, h1, h2⟩
        exact ⟨⟨y, x, ⟨x, y, Or.inr hx, rfl, rfl⟩, h1 ▸ hux, h2 ▸ congrArg Neg.neg huy⟩,
          fun ⟨ha, hb⟩ => hx.2 ⟨k, Prod.ext (by dsimp [r] at hb ⊢; omega) (by dsimp [r] at ha ⊢; omega)⟩⟩
    have hp1 := phiS_flipY ((fun c : ℤ × ℤ => (c.2, c.1)) '' (S \ O)) (p.2, p.1)
    have hp2 := phiS_swap (S \ O) p
    have hp3 := phiS_flipY ((fun c : ℤ × ℤ => (c.2, c.1)) '' insert r (S \ O)) (p.2, p.1)
    have hp4 := phiS_swap (insert r (S \ O)) p
    have := hup_zero T (r.2, -r.1) (p.2, 1 - p.1) ⟨(r.2, r.1), ⟨r, hr_mem, rfl⟩, rfl⟩
    rw [hTdiff, hp1, hp2, show T = (fun c : ℤ × ℤ => (c.1, -c.2)) '' ((fun c : ℤ × ℤ => (c.2, c.1)) '' insert r (S \ O)) from rfl, hp3, hp4] at this
    exact this
lemma leafHomotopyOrbit_one {S : Set (ℤ × ℤ)} {N : ℤ} {dir : Fin 4} {q : ℤ × ℤ} (p : ℝ × ℝ) :
    leafHomotopyOrbit S N dir q 1 p = phiS (S \ {c | ∃ m : ℤ, c = (q.1 + m * N, q.2)}) p := by
  unfold leafHomotopyOrbit; dsimp only
  rw [Real.smoothTransition.one_of_one_le le_rfl]
  have hz : ∀ a : ℝ, σ0 a * (1 - σ0 (a - (1 - 7 / 5 * 1))) = 0 := fun a => by
    by_cases ha : a ≤ -1 / 5
    · simp [σ0_zero ha]
    · have h1 : 1 / 5 ≤ a - (1 - 7 / 5 * 1) := by linarith
      rw [σ0_one h1, sub_self, mul_zero]
  fin_cases dir <;> simp only [leafBumpDir, leafBumpUp, mul_assoc, hz, mul_zero, add_zero]
theorem leafHomotopyOrbit_grad_ne_zero {S : Set (ℤ × ℤ)} {N : ℤ} {dir : Fin 4} {q : ℤ × ℤ}
    (hN : 4 ≤ N) (hper : ∀ i j, (i + N, j) ∈ S ↔ (i, j) ∈ S)
    (hnc : ∀ i j : ℤ,
      ¬((i, j) ∈ S ∧ (i + 1, j + 1) ∈ S ∧ (i + 1, j) ∉ S ∧ (i, j + 1) ∉ S) ∧
      ¬((i + 1, j) ∈ S ∧ (i, j + 1) ∈ S ∧ (i, j) ∉ S ∧ (i + 1, j + 1) ∉ S))
    (hs : IsSimpleDir S q dir)
    (t : ℝ) {p : ℝ × ℝ} (hlev : leafHomotopyOrbit S N dir q t p = 1 / 2) :
    fderiv ℝ (leafHomotopyOrbit S N dir q t) p ≠ 0 := by
  let O : Set (ℤ × ℤ) := {c | ∃ m : ℤ, c = (q.1 + m * N, q.2)}
  have hpm := per_mul hper
  have hτ : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  obtain ⟨f, _, hev, hcases⟩ := leafHomotopyOrbit_locally_eq (S := S) (dir := dir) (q := q) hN p
  have hevp : leafHomotopyOrbit S N dir q t =ᶠ[𝓝 p] fun p' => f (t, p') := hev.mono fun p' hp' => hp' t
  rw [hevp.fderiv_eq]
  rw [hevp.eq_of_nhds] at hlev
  have hnc_SO : ∀ i j : ℤ,
      ¬((i, j) ∈ S \ O ∧ (i + 1, j + 1) ∈ S \ O ∧ (i + 1, j) ∉ S \ O ∧ (i, j + 1) ∉ S \ O) ∧
      ¬((i + 1, j) ∈ S \ O ∧ (i, j + 1) ∈ S \ O ∧ (i, j) ∉ S \ O ∧ (i + 1, j + 1) ∉ S \ O) := fun i j => by
    constructor
    · rintro ⟨h00, h11, h10, h01⟩
      by_cases c1 : (i + 1, j) ∈ O
      · rcases c1 with ⟨m, hm⟩
        have hi : i + 1 = q.1 + m * N := congrArg Prod.fst hm
        have hj : j = q.2 := congrArg Prod.snd hm
        have h11' : (q.1 + m * N, q.2 + 1) ∈ S := by
          have := h11.1; rwa [show i + 1 = q.1 + m * N by omega, show j + 1 = q.2 + 1 by omega] at this
        have h00' : (q.1 - 1 + m * N, q.2) ∈ S := by convert h00.1 using 2 <;> omega
        have h01' : (q.1 - 1 + m * N, q.2 + 1) ∉ S := fun h => h01 ⟨by convert h using 2 <;> omega, fun ⟨m', hm'⟩ => by have := congrArg Prod.snd hm'; omega⟩
        fin_cases dir
        · exact hs.2.2.1 ((hpm q.1 (q.2 + 1) m).mp h11')
        · exact h01' ((hpm (q.1 - 1) (q.2 + 1) m).mpr (hs.2.2.2.1 ((hpm (q.1 - 1) q.2 m).mp h00')))
        · exact h01' ((hpm (q.1 - 1) (q.2 + 1) m).mpr (hs.2.2.2.2 ((hpm q.1 (q.2 + 1) m).mp h11')))
        · exact hs.2.2.1 ((hpm (q.1 - 1) q.2 m).mp h00')
      · by_cases c2 : (i, j + 1) ∈ O
        · rcases c2 with ⟨m, hm⟩
          have hi : i = q.1 + m * N := congrArg Prod.fst hm
          have hj : j + 1 = q.2 := congrArg Prod.snd hm
          have h11' : (q.1 + 1 + m * N, q.2) ∈ S := by convert h11.1 using 2 <;> omega
          have h00' : (q.1 + m * N, q.2 - 1) ∈ S := by convert h00.1 using 2 <;> omega
          have h10' : (q.1 + 1 + m * N, q.2 - 1) ∉ S := fun h => h10 ⟨by convert h using 2 <;> omega, fun ⟨m', hm'⟩ => by have := congrArg Prod.snd hm'; omega⟩
          fin_cases dir
          · exact h10' ((hpm (q.1 + 1) (q.2 - 1) m).mpr (hs.2.2.2.2 ((hpm (q.1 + 1) q.2 m).mp h11')))
          · exact hs.2.2.1 ((hpm q.1 (q.2 - 1) m).mp h00')
          · exact hs.2.2.1 ((hpm (q.1 + 1) q.2 m).mp h11')
          · exact h10' ((hpm (q.1 + 1) (q.2 - 1) m).mpr (hs.2.2.2.1 ((hpm q.1 (q.2 - 1) m).mp h00')))
        · exact (hnc i j).1 ⟨h00.1, h11.1, fun h => h10 ⟨h, c1⟩, fun h => h01 ⟨h, c2⟩⟩
    · rintro ⟨h10, h01, h00, h11⟩
      by_cases c1 : (i, j) ∈ O
      · rcases c1 with ⟨m, hm⟩
        have hi : i = q.1 + m * N := congrArg Prod.fst hm
        have hj : j = q.2 := congrArg Prod.snd hm
        have h01' : (q.1 + m * N, q.2 + 1) ∈ S := by
          have := h01.1; rwa [show i = q.1 + m * N by omega, show j + 1 = q.2 + 1 by omega] at this
        have h10' : (q.1 + 1 + m * N, q.2) ∈ S := by convert h10.1 using 2 <;> omega
        have h11' : (q.1 + 1 + m * N, q.2 + 1) ∉ S := fun h => h11 ⟨by convert h using 2 <;> omega, fun ⟨m', hm'⟩ => by have := congrArg Prod.snd hm'; omega⟩
        fin_cases dir
        · exact hs.2.2.1 ((hpm q.1 (q.2 + 1) m).mp h01')
        · exact h11' ((hpm (q.1 + 1) (q.2 + 1) m).mpr (hs.2.2.2.2 ((hpm (q.1 + 1) q.2 m).mp h10')))
        · exact hs.2.2.1 ((hpm (q.1 + 1) q.2 m).mp h10')
        · exact h11' ((hpm (q.1 + 1) (q.2 + 1) m).mpr (hs.2.2.2.2 ((hpm q.1 (q.2 + 1) m).mp h01')))
      · by_cases c2 : (i + 1, j + 1) ∈ O
        · rcases c2 with ⟨m, hm⟩
          have hi : i + 1 = q.1 + m * N := congrArg Prod.fst hm
          have hj : j + 1 = q.2 := congrArg Prod.snd hm
          have h01' : (q.1 - 1 + m * N, q.2) ∈ S := by convert h01.1 using 2 <;> omega
          have h10' : (q.1 + m * N, q.2 - 1) ∈ S := by convert h10.1 using 2 <;> omega
          have h00' : (q.1 - 1 + m * N, q.2 - 1) ∉ S := fun h => h00 ⟨by convert h using 2 <;> omega, fun ⟨m', hm'⟩ => by have := congrArg Prod.snd hm'; omega⟩
          fin_cases dir
          · exact h00' ((hpm (q.1 - 1) (q.2 - 1) m).mpr (hs.2.2.2.1 ((hpm (q.1 - 1) q.2 m).mp h01')))
          · exact hs.2.2.1 ((hpm q.1 (q.2 - 1) m).mp h10')
          · exact h00' ((hpm (q.1 - 1) (q.2 - 1) m).mpr (hs.2.2.2.1 ((hpm q.1 (q.2 - 1) m).mp h10')))
          · exact hs.2.2.1 ((hpm (q.1 - 1) q.2 m).mp h01')
        · exact (hnc i j).2 ⟨h10.1, h01.1, fun h => h00 ⟨h, c1⟩, fun h => h11 ⟨h, c2⟩⟩
  rcases hcases with rfl | ⟨k₀, rfl⟩
  · exact phiS_grad_ne_zero_of_noCheckerboard (fun i j => fun h => h.elim (hnc_SO i j).1 fun ⟨a, b, c, d⟩ => (hnc_SO i j).2 ⟨c, d, a, b⟩) hlev
  · set r : ℤ × ℤ := (q.1 + k₀ * N, q.2)
    let S_loc : Set (ℤ × ℤ) := insert r (S \ O)
    have hS_loc_eq : ∀ a b : ℤ, |a - r.1| ≤ 2 → ((a, b) ∈ S_loc ↔ (a, b) ∈ S) := fun a b hdist => by
      simp only [S_loc, Set.mem_insert_iff, Set.mem_sdiff, O, Set.mem_setOf_eq]
      constructor
      · rintro (he | ⟨ha, _⟩)
        · rw [he]; exact (hpm q.1 q.2 k₀).mpr hs.1
        · exact ha
      · intro ha
        by_cases hm : ∃ m : ℤ, (a, b) = (q.1 + m * N, q.2)
        · rcases hm with ⟨m, hm⟩
          have ha' : a = q.1 + m * N := congrArg Prod.fst hm
          have hb' : b = q.2 := congrArg Prod.snd hm
          left
          have hmk : m = k₀ := by
            have hd : |(m - k₀) * N| ≤ 2 := by
              have heq : a - r.1 = (m - k₀) * N := by dsimp [r]; rw [ha']; ring
              rwa [heq] at hdist
            rw [abs_mul, abs_of_pos (by omega : 0 < N)] at hd
            by_contra hne
            have h1 : 1 ≤ |m - k₀| := Int.one_le_abs (sub_ne_zero.mpr hne)
            nlinarith
          exact Prod.ext (by dsimp [r]; rw [ha', hmk]) hb'
        · exact Or.inr ⟨ha, hm⟩
    have hdiff_eq : S_loc \ {r} = S \ O := by
      ext c; simp only [S_loc, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun h => ⟨Or.inr h, fun he => h.2 ⟨k₀, he⟩⟩⟩
    have hnc_loc : ∀ i j : ℤ,
        ¬((i, j) ∈ S_loc ∧ (i + 1, j + 1) ∈ S_loc ∧ (i + 1, j) ∉ S_loc ∧ (i, j + 1) ∉ S_loc) ∧
        ¬((i + 1, j) ∈ S_loc ∧ (i, j + 1) ∈ S_loc ∧ (i, j) ∉ S_loc ∧ (i + 1, j + 1) ∉ S_loc) := fun i j => by
      by_cases hclose : |i - r.1| ≤ 1
      · have h2 : |i + 1 - r.1| ≤ 2 := abs_le.mpr ⟨by linarith [(abs_le.mp hclose).1], by linarith [(abs_le.mp hclose).2]⟩
        have h1 : |i - r.1| ≤ 2 := le_trans hclose (by norm_num)
        simp only [hS_loc_eq i j h1, hS_loc_eq (i + 1) j h2, hS_loc_eq i (j + 1) h1, hS_loc_eq (i + 1) (j + 1) h2]
        exact hnc i j
      · have hnot_r : ∀ a b, (a = i ∨ a = i + 1) → (a, b) ≠ r := fun a b ha he => by
          have ha' : a = r.1 := congrArg Prod.fst he
          rcases ha with rfl | rfl
          · exact hclose (by simp [ha'])
          · exfalso; rcases lt_abs.mp (lt_of_not_ge hclose) with h | h <;> omega
        have heq_m : ∀ a b, (a = i ∨ a = i + 1) → ((a, b) ∈ S_loc ↔ (a, b) ∈ S \ O) := fun a b ha => by
          simp [S_loc, hnot_r a b ha]
        simp only [heq_m i j (Or.inl rfl), heq_m (i + 1) j (Or.inr rfl),
                   heq_m i (j + 1) (Or.inl rfl), heq_m (i + 1) (j + 1) (Or.inr rfl)]
        exact hnc_SO i j
    have hmem_sh : ∀ dx dy : ℤ, |dx| ≤ 2 → ((r.1 + dx, r.2 + dy) ∈ S_loc ↔ (q.1 + dx, q.2 + dy) ∈ S) := fun dx dy hdx => by
      rw [hS_loc_eq (r.1 + dx) (r.2 + dy) (by simpa using hdx)]
      convert hpm (q.1 + dx) (q.2 + dy) k₀ using 2 <;> dsimp [r] <;> ring
    have hs_loc : IsSimpleDir S_loc r dir := by
      refine ⟨Set.mem_insert r _, ?_⟩
      fin_cases dir
      · exact ⟨by simpa [sub_eq_add_neg] using (hmem_sh 0 (-1) (by norm_num)).mpr (by simpa [sub_eq_add_neg] using hs.2.1),
               by simpa using (hmem_sh 0 1 (by norm_num)).not.mpr (by simpa using hs.2.2.1),
               fun h => by simpa [sub_eq_add_neg] using (hmem_sh (-1) (-1) (by norm_num)).mpr (by simpa [sub_eq_add_neg] using hs.2.2.2.1 (by simpa [sub_eq_add_neg] using (hmem_sh (-1) 0 (by norm_num)).mp (by simpa [sub_eq_add_neg] using h))),
               fun h => by simpa [sub_eq_add_neg] using (hmem_sh 1 (-1) (by norm_num)).mpr (by simpa [sub_eq_add_neg] using hs.2.2.2.2 (by simpa using (hmem_sh 1 0 (by norm_num)).mp (by simpa using h)))⟩
      · exact ⟨by simpa using (hmem_sh 0 1 (by norm_num)).mpr (by simpa using hs.2.1),
               by simpa [sub_eq_add_neg] using (hmem_sh 0 (-1) (by norm_num)).not.mpr (by simpa [sub_eq_add_neg] using hs.2.2.1),
               fun h => by simpa [sub_eq_add_neg] using (hmem_sh (-1) 1 (by norm_num)).mpr (by simpa [sub_eq_add_neg] using hs.2.2.2.1 (by simpa [sub_eq_add_neg] using (hmem_sh (-1) 0 (by norm_num)).mp (by simpa [sub_eq_add_neg] using h))),
               fun h => by simpa using (hmem_sh 1 1 (by norm_num)).mpr (by simpa using hs.2.2.2.2 (by simpa using (hmem_sh 1 0 (by norm_num)).mp (by simpa using h)))⟩
      · exact ⟨by simpa [sub_eq_add_neg] using (hmem_sh (-1) 0 (by norm_num)).mpr (by simpa [sub_eq_add_neg] using hs.2.1),
               by simpa using (hmem_sh 1 0 (by norm_num)).not.mpr (by simpa using hs.2.2.1),
               fun h => by simpa [sub_eq_add_neg] using (hmem_sh (-1) (-1) (by norm_num)).mpr (by simpa [sub_eq_add_neg] using hs.2.2.2.1 (by simpa [sub_eq_add_neg] using (hmem_sh 0 (-1) (by norm_num)).mp (by simpa [sub_eq_add_neg] using h))),
               fun h => by simpa [sub_eq_add_neg] using (hmem_sh (-1) 1 (by norm_num)).mpr (by simpa [sub_eq_add_neg] using hs.2.2.2.2 (by simpa using (hmem_sh 0 1 (by norm_num)).mp (by simpa using h)))⟩
      · exact ⟨by simpa using (hmem_sh 1 0 (by norm_num)).mpr (by simpa using hs.2.1),
               by simpa [sub_eq_add_neg] using (hmem_sh (-1) 0 (by norm_num)).not.mpr (by simpa [sub_eq_add_neg] using hs.2.2.1),
               fun h => by simpa [sub_eq_add_neg] using (hmem_sh 1 (-1) (by norm_num)).mpr (by simpa [sub_eq_add_neg] using hs.2.2.2.1 (by simpa [sub_eq_add_neg] using (hmem_sh 0 (-1) (by norm_num)).mp (by simpa [sub_eq_add_neg] using h))),
               fun h => by simpa using (hmem_sh 1 1 (by norm_num)).mpr (by simpa using hs.2.2.2.2 (by simpa using (hmem_sh 0 1 (by norm_num)).mp (by simpa using h)))⟩
    rw [← hdiff_eq] at hlev ⊢
    exact leafHomotopyDir_grad_ne_zero hnc_loc hs_loc hτ hlev
end HeliumNearbyLag1D.GridSmooth
end GridSchoenfliesSec
section PipelineH3Sec
namespace HeliumNearbyLag1D.Pipeline
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal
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
  choose inv hinv_sm hinv_l hinv_r using hΦ_inv
  let Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tx => inv tx.1 tx.2
  have hΦinv_sm : ContDiff ℝ ∞ Φinv :=
    Moser.joint_inv_contDiff hΦ_sm hinv_l hinv_r (fun t => (hinv_sm t).differentiable (by simp))
  have hpres : ∀ (t₀ : ℝ) (x : ℝ × ℝ), t₀ ∈ Icc (0 : ℝ) 1 → Gt (t₀, x) = c →
      ∀ t ∈ Icc (0 : ℝ) 1,
        Gt (t, Φ (t, Φinv (t₀, x))) = c := by
    intro t₀ x ht₀ hx0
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
lemma vertical_shift_isotopy (s₀ : ℝ) :
    ∃ (Φ Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ) (R : ℝ),
      0 < R ∧ ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φinv ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t x, Φinv (t, Φ (t, x)) = x) ∧
      (∀ t x, Φ (t, Φinv (t, x)) = x) ∧
      (∀ t q p, Φ (t, (q + 1, p)) = Φ (t, (q, p)) + (1, 0)) ∧
      (∀ t q p, R ≤ |p| → Φ (t, (q, p)) = (q, p)) ∧
      (fun x => Φ (1, x)) '' {x : ℝ × ℝ | x.2 = s₀} = {x : ℝ × ℝ | x.2 = 0} := by
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_deriv_smoothStep_bound
  set a : ℝ := |s₀| + 1
  set δ : ℝ := 2 * C * (|s₀| + 1)
  have hδ_pos : 0 < δ := by positivity
  let χ : ℝ → ℝ := Moser.smoothPlateau (-a) a δ
  have hχ_sm : ContDiff ℝ ∞ χ := Moser.smoothPlateau_contDiff (-a) a δ
  have hχ_one : ∀ p, |p| ≤ a → χ p = 1 := fun p hp =>
    Moser.smoothPlateau_one hδ_pos (abs_le.mp hp).1 (abs_le.mp hp).2
  have hχ_zero : ∀ p, a + δ ≤ |p| → χ p = 0 := fun p hp => by
    rcases le_abs.mp hp with h | h
    · exact Moser.smoothPlateau_zero_right hδ_pos h
    · exact Moser.smoothPlateau_zero_left hδ_pos (by linarith)
  have hχ'_bd : ∀ p, |deriv χ p| ≤ 2 * C / δ := fun p => by
    have hd1 : HasDerivAt (fun u => Moser.smoothStep ((u - (-a - δ)) / δ))
        (deriv Moser.smoothStep ((p - (-a - δ)) / δ) * (1 / δ)) p := by
      have h1 := (Moser.smoothStep_contDiff.differentiable (by simp) ((p - (-a - δ)) / δ)).hasDerivAt
      have h2 := ((hasDerivAt_id p).sub_const (-a - δ)).div_const δ
      exact h1.comp p h2
    have hd2 : HasDerivAt (fun u => 1 - Moser.smoothStep ((u - a) / δ))
        (-(deriv Moser.smoothStep ((p - a) / δ) * (1 / δ))) p := by
      have h1 := (Moser.smoothStep_contDiff.differentiable (by simp) ((p - a) / δ)).hasDerivAt
      have h2 := ((hasDerivAt_id p).sub_const a).div_const δ
      exact ((hasDerivAt_const p 1).sub (h1.comp p h2)).congr_deriv (by ring)
    have hprod := (hd1.mul hd2).deriv
    change deriv χ p = _ at hprod
    rw [hprod]
    have hm1 := Moser.smoothStep_mem_Icc ((p - (-a - δ)) / δ)
    have hm2 := Moser.smoothStep_mem_Icc ((p - a) / δ)
    have hb1 := hC_bd ((p - (-a - δ)) / δ)
    have hb2 := hC_bd ((p - a) / δ)
    have h1m : |1 - Moser.smoothStep ((p - a) / δ)| ≤ 1 := abs_le.mpr ⟨by linarith [hm2.2], by linarith [hm2.1]⟩
    have hm1' : |Moser.smoothStep ((p - (-a - δ)) / δ)| ≤ 1 := abs_le.mpr ⟨by linarith [hm1.1], hm1.2⟩
    calc |deriv Moser.smoothStep ((p - (-a - δ)) / δ) * (1 / δ) * (1 - Moser.smoothStep ((p - a) / δ)) +
          Moser.smoothStep ((p - (-a - δ)) / δ) * -(deriv Moser.smoothStep ((p - a) / δ) * (1 / δ))|
        ≤ |deriv Moser.smoothStep ((p - (-a - δ)) / δ) * (1 / δ) * (1 - Moser.smoothStep ((p - a) / δ))| +
          |Moser.smoothStep ((p - (-a - δ)) / δ) * -(deriv Moser.smoothStep ((p - a) / δ) * (1 / δ))| := abs_add_le _ _
      _ = |deriv Moser.smoothStep ((p - (-a - δ)) / δ)| * (1 / δ) * |1 - Moser.smoothStep ((p - a) / δ)| +
          |Moser.smoothStep ((p - (-a - δ)) / δ)| * (|deriv Moser.smoothStep ((p - a) / δ)| * (1 / δ)) := by
            simp only [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hδ_pos)]
      _ ≤ C * (1 / δ) * 1 + 1 * (C * (1 / δ)) := by gcongr
      _ = 2 * C / δ := by ring
  let G : ℝ × (ℝ × ℝ) → ℝ := fun tx => tx.2.2 - Moser.smoothStep tx.1 * χ tx.2.2 * s₀
  let G' : ℝ × (ℝ × ℝ) → ℝ := fun tx => tx.2.2 - (1 - Moser.smoothStep tx.1) * χ tx.2.2 * s₀
  have hG'_sm : ContDiff ℝ ∞ G' :=
    (contDiff_snd.comp contDiff_snd).sub
      (((contDiff_const.sub (Moser.smoothStep_contDiff.comp contDiff_fst)).mul
        (hχ_sm.comp (contDiff_snd.comp contDiff_snd))).mul contDiff_const)
  have hdp_pos : ∀ t p : ℝ, 0 < deriv (fun y => G' (t, (0, y))) p := fun t p => by
    have hd : HasDerivAt (fun y => G' (t, (0, y))) (1 - (1 - Moser.smoothStep t) * deriv χ p * s₀) p :=
      (hasDerivAt_id p).sub (((hχ_sm.differentiable (by simp) p).hasDerivAt.const_mul (1 - Moser.smoothStep t)).mul_const s₀)
    rw [hd.deriv]
    have hsm := Moser.smoothStep_mem_Icc t
    have hbd : |(1 - Moser.smoothStep t) * deriv χ p * s₀| < 1 := by
      rw [abs_mul, abs_mul]
      have h1 : |1 - Moser.smoothStep t| ≤ 1 := abs_le.mpr ⟨by linarith [hsm.2], by linarith [hsm.1]⟩
      calc |1 - Moser.smoothStep t| * |deriv χ p| * |s₀|
          ≤ 1 * (2 * C / δ) * |s₀| := by gcongr; exact hχ'_bd p
        _ = |s₀| / (|s₀| + 1) := by dsimp [δ]; field_simp [ne_of_gt hC_pos, ne_of_gt (show 0 < |s₀| + 1 by positivity)]
        _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith [(abs_lt.mp hbd).2]
  have hdp_strict : ∀ t : ℝ, StrictMono (fun y => G' (t, (0, y))) := fun t => by
    refine strictMono_of_deriv_pos fun p => ?_
    exact hdp_pos t p
  have hG'0 : ∀ x : ℝ × ℝ, G' (0, x) = 0 ↔ x.2 = s₀ := fun ⟨q, p⟩ => by
    have hs : G' (0, (0, s₀)) = 0 := by
      dsimp [G']
      rw [Moser.smoothStep_zero_of_le le_rfl, sub_zero, one_mul, hχ_one s₀ (by dsimp [a]; linarith), one_mul, sub_self]
    change G' (0, (0, p)) = 0 ↔ p = s₀
    exact ⟨fun h => (hdp_strict 0).injective (h.trans hs.symm), fun h => by rw [h, hs]⟩
  have hG'1 : ∀ x : ℝ × ℝ, G' (1, x) = 0 ↔ x.2 = 0 := fun ⟨q, p⟩ => by
    dsimp [G']; rw [Moser.smoothStep_one_of_ge le_rfl]; simp
  obtain ⟨Φ, Φinv, hΦ_sm, hΦinv_sm, hΦ_0, hleft, hright, hperΦ, hsuppΦ, hend⟩ :=
    ehresmann_isotopy (G := G') (c := 0) (R₀ := a + δ) (by positivity) hG'_sm
      (fun _ _ _ => rfl)
      (fun t q p hp => by
        have h0 : χ p = 0 := hχ_zero p hp
        change deriv (fun s => p - (1 - Moser.smoothStep s) * χ p * s₀) t = 0
        simp [h0])
      (fun t _ ⟨q, p⟩ _ h0 => by
        have h1 : fderiv ℝ (fun y : ℝ × ℝ => G' (t, y)) (q, p) (0, 1) = deriv (fun y => G' (t, (0, y))) p := by
          have hGt' : ContDiff ℝ ∞ (fun y : ℝ × ℝ => G' (t, y)) := hG'_sm.comp ((contDiff_const (c := t)).prodMk contDiff_id)
          have hd := (hGt'.differentiable (by simp) (q, p)).hasFDerivAt.comp_hasDerivAt p
            ((hasDerivAt_const p q).prodMk (hasDerivAt_id p))
          exact hd.deriv.symm
        rw [h0] at h1
        exact ne_of_gt (hdp_pos t p) (by simpa using h1.symm))
  refine ⟨Φ, Φinv, a + δ + 1, by positivity, hΦ_sm, hΦinv_sm, hΦ_0, hleft, hright, hperΦ, hsuppΦ, ?_⟩
  convert hend using 2
  · ext x; exact (hG'0 x).symm
  · ext x; exact (hG'1 x).symm
private lemma simple_neighbors_conn_orbit {N : ℤ} {S : Set (ℤ × ℤ)} {q : ℤ × ℤ} {m : ℤ}
    (hN : 4 ≤ N) (hsim : Grid.IsSimpleCell S (q.1 + m * N, q.2))
    {a b : ℤ × ℤ} (haS : a ∈ S) (hbS : b ∈ S)
    (ha : Grid.adj4 (q.1 + m * N, q.2) a) (hb : Grid.adj4 (q.1 + m * N, q.2) b) :
    Relation.ReflTransGen (fun x y => x ∈ S \ Grid.orbitX N q ∧ y ∈ S \ Grid.orbitX N q ∧ Grid.adj4 x y) a b := by
  set r : ℤ × ℤ := (q.1 + m * N, q.2)
  have hnotO : ∀ dx dy : ℤ, |dx| ≤ 1 → (dx ≠ 0 ∨ dy ≠ 0) → (r.1 + dx, r.2 + dy) ∉ Grid.orbitX N q := by
    intro dx dy hdx hne ⟨m', hm'⟩
    have hx := congrArg Prod.fst hm'; have hy := congrArg Prod.snd hm'
    dsimp [r] at hx hy
    have hdx_eq : dx = (m' - m) * N := by linarith
    have hm_eq : m' = m := by
      by_contra hnm
      have h1 : 1 ≤ |m' - m| := Int.one_le_abs (sub_ne_zero.mpr hnm)
      have h2 : |(m' - m) * N| ≤ 1 := by rwa [← hdx_eq]
      rw [abs_mul, abs_of_pos (by omega : 0 < N)] at h2
      nlinarith
    have hdx0 : dx = 0 := by rw [hdx_eq, hm_eq]; ring
    have hdy0 : dy = 0 := by omega
    exact hne.elim (fun h => h hdx0) (fun h => h hdy0)
  have hstep : ∀ (x y : ℤ × ℤ), x ∈ S \ Grid.orbitX N q → y ∈ S \ Grid.orbitX N q → Grid.adj4 x y →
      Relation.ReflTransGen (fun u v => u ∈ S \ Grid.orbitX N q ∧ v ∈ S \ Grid.orbitX N q ∧ Grid.adj4 u v) x y :=
    fun x y hx hy hadj => Relation.ReflTransGen.single ⟨hx, hy, hadj⟩
  have hmem_off : ∀ dx dy : ℤ, |dx| ≤ 1 → (dx ≠ 0 ∨ dy ≠ 0) →
      (r.1 + dx, r.2 + dy) ∈ S → (r.1 + dx, r.2 + dy) ∈ S \ Grid.orbitX N q :=
    fun dx dy hdx hne hS => ⟨hS, hnotO dx dy hdx hne⟩
  have hpair : ∀ x : ℤ × ℤ, Grid.adj4 r x →
      x = (r.1 + 1, r.2) ∨ x = (r.1 - 1, r.2) ∨ x = (r.1, r.2 + 1) ∨ x = (r.1, r.2 - 1) := fun x hx => by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases eq_or_eq_neg_of_abs_eq h1 with h | h
      · exact Or.inr (Or.inl (Prod.ext (by omega) h2.symm))
      · exact Or.inl (Prod.ext (by omega) h2.symm)
    · rcases eq_or_eq_neg_of_abs_eq h2 with h | h
      · exact Or.inr (Or.inr (Or.inr (Prod.ext h1.symm (by omega))))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext h1.symm (by omega))))
  have hR_notO : (r.1 + 1, r.2) ∈ S → (r.1 + 1, r.2) ∈ S \ Grid.orbitX N q := fun h => by
    simpa only [add_zero] using hmem_off 1 0 (by norm_num) (Or.inl (by norm_num)) (by simpa only [add_zero] using h)
  have hL_notO : (r.1 - 1, r.2) ∈ S → (r.1 - 1, r.2) ∈ S \ Grid.orbitX N q := fun h => by
    simpa only [add_zero, sub_eq_add_neg] using hmem_off (-1) 0 (by norm_num) (Or.inl (by norm_num)) (by simpa only [add_zero, sub_eq_add_neg] using h)
  have hU_notO : (r.1, r.2 + 1) ∈ S → (r.1, r.2 + 1) ∈ S \ Grid.orbitX N q := fun h => by
    simpa only [add_zero] using hmem_off 0 1 (by norm_num) (Or.inr (by norm_num)) (by simpa only [add_zero] using h)
  have hD_notO : (r.1, r.2 - 1) ∈ S → (r.1, r.2 - 1) ∈ S \ Grid.orbitX N q := fun h => by
    simpa only [add_zero, sub_eq_add_neg] using hmem_off 0 (-1) (by norm_num) (Or.inr (by norm_num)) (by simpa only [add_zero, sub_eq_add_neg] using h)
  have hUL_notO : (r.1 - 1, r.2 + 1) ∈ S → (r.1 - 1, r.2 + 1) ∈ S \ Grid.orbitX N q := fun h => by
    simpa only [sub_eq_add_neg] using hmem_off (-1) 1 (by norm_num) (Or.inl (by norm_num)) (by simpa only [sub_eq_add_neg] using h)
  have hUR_notO : (r.1 + 1, r.2 + 1) ∈ S → (r.1 + 1, r.2 + 1) ∈ S \ Grid.orbitX N q := fun h =>
    hmem_off 1 1 (by norm_num) (Or.inl (by norm_num)) h
  have hDL_notO : (r.1 - 1, r.2 - 1) ∈ S → (r.1 - 1, r.2 - 1) ∈ S \ Grid.orbitX N q := fun h => by
    simpa only [sub_eq_add_neg] using hmem_off (-1) (-1) (by norm_num) (Or.inl (by norm_num)) (by simpa only [sub_eq_add_neg] using h)
  have hDR_notO : (r.1 + 1, r.2 - 1) ∈ S → (r.1 + 1, r.2 - 1) ∈ S \ Grid.orbitX N q := fun h => by
    simpa only [sub_eq_add_neg] using hmem_off 1 (-1) (by norm_num) (Or.inl (by norm_num)) (by simpa only [sub_eq_add_neg] using h)
  have hLU : ∀ (hl : (r.1 - 1, r.2) ∈ S) (hu : (r.1, r.2 + 1) ∈ S) (hul : (r.1 - 1, r.2 + 1) ∈ S),
      Relation.ReflTransGen (fun x y => x ∈ S \ Grid.orbitX N q ∧ y ∈ S \ Grid.orbitX N q ∧ Grid.adj4 x y) (r.1 - 1, r.2) (r.1, r.2 + 1) :=
    fun hl hu hul => (hstep _ _ (hL_notO hl) (hUL_notO hul) (Or.inr ⟨rfl, by simp⟩)).trans
      (hstep _ _ (hUL_notO hul) (hU_notO hu) (Or.inl ⟨by simp, rfl⟩))
  have hRU : ∀ (hr : (r.1 + 1, r.2) ∈ S) (hu : (r.1, r.2 + 1) ∈ S) (hur : (r.1 + 1, r.2 + 1) ∈ S),
      Relation.ReflTransGen (fun x y => x ∈ S \ Grid.orbitX N q ∧ y ∈ S \ Grid.orbitX N q ∧ Grid.adj4 x y) (r.1 + 1, r.2) (r.1, r.2 + 1) :=
    fun hr hu hur => (hstep _ _ (hR_notO hr) (hUR_notO hur) (Or.inr ⟨rfl, by simp⟩)).trans
      (hstep _ _ (hUR_notO hur) (hU_notO hu) (Or.inl ⟨by simp, rfl⟩))
  have hLD : ∀ (hl : (r.1 - 1, r.2) ∈ S) (hd : (r.1, r.2 - 1) ∈ S) (hdl : (r.1 - 1, r.2 - 1) ∈ S),
      Relation.ReflTransGen (fun x y => x ∈ S \ Grid.orbitX N q ∧ y ∈ S \ Grid.orbitX N q ∧ Grid.adj4 x y) (r.1 - 1, r.2) (r.1, r.2 - 1) :=
    fun hl hd hdl => (hstep _ _ (hL_notO hl) (hDL_notO hdl) (Or.inr ⟨rfl, by simp⟩)).trans
      (hstep _ _ (hDL_notO hdl) (hD_notO hd) (Or.inl ⟨by simp, rfl⟩))
  have hRD : ∀ (hr : (r.1 + 1, r.2) ∈ S) (hd : (r.1, r.2 - 1) ∈ S) (hdr : (r.1 + 1, r.2 - 1) ∈ S),
      Relation.ReflTransGen (fun x y => x ∈ S \ Grid.orbitX N q ∧ y ∈ S \ Grid.orbitX N q ∧ Grid.adj4 x y) (r.1 + 1, r.2) (r.1, r.2 - 1) :=
    fun hr hd hdr => (hstep _ _ (hR_notO hr) (hDR_notO hdr) (Or.inr ⟨rfl, by simp⟩)).trans
      (hstep _ _ (hDR_notO hdr) (hD_notO hd) (Or.inl ⟨by simp, rfl⟩))
  have hsymm : ∀ {x y}, Relation.ReflTransGen (fun u v => u ∈ S \ Grid.orbitX N q ∧ v ∈ S \ Grid.orbitX N q ∧ Grid.adj4 u v) x y →
      Relation.ReflTransGen (fun u v => u ∈ S \ Grid.orbitX N q ∧ v ∈ S \ Grid.orbitX N q ∧ Grid.adj4 u v) y x := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hst ih => exact (Relation.ReflTransGen.single ⟨hst.2.1, hst.1, Grid.adj4_symm hst.2.2⟩).trans ih
  have hR_eq : ∀ {x y : ℤ × ℤ}, x = y →
      Relation.ReflTransGen (fun u v => u ∈ S \ Grid.orbitX N q ∧ v ∈ S \ Grid.orbitX N q ∧ Grid.adj4 u v) x y := by
    rintro x _ rfl; exact .refl
  rcases hsim.2 with h | h | h | h | h | h | h | h | h | h | h | h
  ·
    have ha' : a = (r.1, r.2 - 1) := by rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd haS h.2.1 | exact absurd haS h.2.2.1 | exact absurd haS h.2.2.2
    have hb' : b = (r.1, r.2 - 1) := by rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hbS h.2.1 | exact absurd hbS h.2.2.1 | exact absurd hbS h.2.2.2
    exact hR_eq (ha'.trans hb'.symm)
  ·
    have ha' : a = (r.1, r.2 + 1) := by rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd haS h.2.1 | exact absurd haS h.2.2.1 | exact absurd haS h.2.2.2
    have hb' : b = (r.1, r.2 + 1) := by rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hbS h.2.1 | exact absurd hbS h.2.2.1 | exact absurd hbS h.2.2.2
    exact hR_eq (ha'.trans hb'.symm)
  ·
    have ha' : a = (r.1 - 1, r.2) := by rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd haS h.2.1 | exact absurd haS h.2.2.1 | exact absurd haS h.2.2.2
    have hb' : b = (r.1 - 1, r.2) := by rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hbS h.2.1 | exact absurd hbS h.2.2.1 | exact absurd hbS h.2.2.2
    exact hR_eq (ha'.trans hb'.symm)
  ·
    have ha' : a = (r.1 + 1, r.2) := by rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd haS h.2.1 | exact absurd haS h.2.2.1 | exact absurd haS h.2.2.2
    have hb' : b = (r.1 + 1, r.2) := by rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hbS h.2.1 | exact absurd hbS h.2.2.1 | exact absurd hbS h.2.2.2
    exact hR_eq (ha'.trans hb'.symm)
  ·
    have ha' : a = (r.1 - 1, r.2) ∨ a = (r.1, r.2 - 1) := by rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd haS h.2.2.2.1 | exact absurd haS h.2.2.2.2
    have hb' : b = (r.1 - 1, r.2) ∨ b = (r.1, r.2 - 1) := by rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hbS h.2.2.2.1 | exact absurd hbS h.2.2.2.2
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact .refl
    · exact hLD h.1 h.2.1 h.2.2.1
    · exact hsymm (hLD h.1 h.2.1 h.2.2.1)
    · exact .refl
  ·
    have ha' : a = (r.1 + 1, r.2) ∨ a = (r.1, r.2 - 1) := by rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd haS h.2.2.2.1 | exact absurd haS h.2.2.2.2
    have hb' : b = (r.1 + 1, r.2) ∨ b = (r.1, r.2 - 1) := by rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hbS h.2.2.2.1 | exact absurd hbS h.2.2.2.2
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact .refl
    · exact hRD h.1 h.2.1 h.2.2.1
    · exact hsymm (hRD h.1 h.2.1 h.2.2.1)
    · exact .refl
  ·
    have ha' : a = (r.1 - 1, r.2) ∨ a = (r.1, r.2 + 1) := by rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd haS h.2.2.2.1 | exact absurd haS h.2.2.2.2
    have hb' : b = (r.1 - 1, r.2) ∨ b = (r.1, r.2 + 1) := by rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hbS h.2.2.2.1 | exact absurd hbS h.2.2.2.2
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact .refl
    · exact hLU h.1 h.2.1 h.2.2.1
    · exact hsymm (hLU h.1 h.2.1 h.2.2.1)
    · exact .refl
  ·
    have ha' : a = (r.1 + 1, r.2) ∨ a = (r.1, r.2 + 1) := by rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd haS h.2.2.2.1 | exact absurd haS h.2.2.2.2
    have hb' : b = (r.1 + 1, r.2) ∨ b = (r.1, r.2 + 1) := by rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hbS h.2.2.2.1 | exact absurd hbS h.2.2.2.2
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact .refl
    · exact hRU h.1 h.2.1 h.2.2.1
    · exact hsymm (hRU h.1 h.2.1 h.2.2.1)
    · exact .refl
  ·
    have ha' : a = (r.1 - 1, r.2) ∨ a = (r.1, r.2 - 1) ∨ a = (r.1 + 1, r.2) := by
      rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd haS h.2.2.2.2.2
    have hb' : b = (r.1 - 1, r.2) ∨ b = (r.1, r.2 - 1) ∨ b = (r.1 + 1, r.2) := by
      rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hbS h.2.2.2.2.2
    have p1 := hLD h.1 h.2.1 h.2.2.2.1
    have p2 := hRD h.2.2.1 h.2.1 h.2.2.2.2.1
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact .refl
    · exact p1
    · exact p1.trans (hsymm p2)
    · exact hsymm p1
    · exact .refl
    · exact hsymm p2
    · exact p2.trans (hsymm p1)
    · exact p2
    · exact .refl
  ·
    have ha' : a = (r.1 - 1, r.2) ∨ a = (r.1, r.2 + 1) ∨ a = (r.1 + 1, r.2) := by
      rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd haS h.2.2.2.2.2
    have hb' : b = (r.1 - 1, r.2) ∨ b = (r.1, r.2 + 1) ∨ b = (r.1 + 1, r.2) := by
      rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hbS h.2.2.2.2.2
    have p1 := hLU h.1 h.2.1 h.2.2.2.1
    have p2 := hRU h.2.2.1 h.2.1 h.2.2.2.2.1
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact .refl
    · exact p1
    · exact p1.trans (hsymm p2)
    · exact hsymm p1
    · exact .refl
    · exact hsymm p2
    · exact p2.trans (hsymm p1)
    · exact p2
    · exact .refl
  ·
    have ha' : a = (r.1, r.2 - 1) ∨ a = (r.1 - 1, r.2) ∨ a = (r.1, r.2 + 1) := by
      rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd haS h.2.2.2.2.2
    have hb' : b = (r.1, r.2 - 1) ∨ b = (r.1 - 1, r.2) ∨ b = (r.1, r.2 + 1) := by
      rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hbS h.2.2.2.2.2
    have p1 := hsymm (hLD h.2.1 h.1 h.2.2.2.1)
    have p2 := hLU h.2.1 h.2.2.1 h.2.2.2.2.1
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact .refl
    · exact p1
    · exact p1.trans p2
    · exact hsymm p1
    · exact .refl
    · exact p2
    · exact hsymm (p1.trans p2)
    · exact hsymm p2
    · exact .refl
  ·
    have ha' : a = (r.1, r.2 - 1) ∨ a = (r.1 + 1, r.2) ∨ a = (r.1, r.2 + 1) := by
      rcases hpair a ha with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd haS h.2.2.2.2.2
    have hb' : b = (r.1, r.2 - 1) ∨ b = (r.1 + 1, r.2) ∨ b = (r.1, r.2 + 1) := by
      rcases hpair b hb with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hbS h.2.2.2.2.2
    have p1 := hsymm (hRD h.2.1 h.1 h.2.2.2.1)
    have p2 := hRU h.2.1 h.2.2.1 h.2.2.2.2.1
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact .refl
    · exact p1
    · exact p1.trans p2
    · exact hsymm p1
    · exact .refl
    · exact p2
    · exact hsymm (p1.trans p2)
    · exact hsymm p2
    · exact .refl
      try exact (hsymm (hRD h.2.1 h.1 h.2.2.2.1)).trans (hRU h.2.1 h.2.2.1 h.2.2.2.2.1)
      try exact (hsymm (hRU h.2.1 h.2.2.1 h.2.2.2.2.1)).trans (hRD h.2.1 h.1 h.2.2.2.1)
theorem polyomino_straighten_isotopy {N M : ℤ} {S : Set (ℤ × ℤ)}
    (hN : 4 ≤ N) (hM : 0 < M)
    (hper : Grid.PeriodicX N S) (hnc : Grid.NoCheckerboard S)
    (hconn : Grid.Connected4 S) (hconnC : Grid.Connected4 Sᶜ)
    (hbot : ∀ q, q.2 ≤ -M → q ∈ S) (htop : ∀ q, M ≤ q.2 → q ∉ S) :
    ∃ (Φ Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ) (R : ℝ),
      0 < R ∧ ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φinv ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t x, Φinv (t, Φ (t, x)) = x) ∧
      (∀ t x, Φ (t, Φinv (t, x)) = x) ∧
      (∀ t q p, Φ (t, (q + 1, p)) = Φ (t, (q, p)) + (1, 0)) ∧
      (∀ t q p, R ≤ |p| → Φ (t, (q, p)) = (q, p)) ∧
      (fun x => Φ (1, x)) '' {x : ℝ × ℝ | GridSmooth.phiS S (x.1 * N, x.2) = 1 / 2} = {x : ℝ × ℝ | x.2 = 0} := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  classical
  let box : Finset (ℤ × ℤ) := Finset.Ico 0 N ×ˢ Finset.Ioo (-M) M
  let cardS : Set (ℤ × ℤ) → ℕ := fun T => (box.filter (fun c => decide (c ∈ T))).card
  suffices hmain : ∀ k : ℕ, ∀ T : Set (ℤ × ℤ),
      cardS T = k →
      Grid.PeriodicX N T → Grid.NoCheckerboard T →
      Grid.Connected4 T → Grid.Connected4 Tᶜ →
      (∀ q, q.2 ≤ -M → q ∈ T) → (∀ q, M ≤ q.2 → q ∉ T) →
      ∃ (Φ Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ) (R : ℝ),
        0 < R ∧ ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φinv ∧
        (∀ x, Φ (0, x) = x) ∧
        (∀ t x, Φinv (t, Φ (t, x)) = x) ∧
        (∀ t x, Φ (t, Φinv (t, x)) = x) ∧
        (∀ t q p, Φ (t, (q + 1, p)) = Φ (t, (q, p)) + (1, 0)) ∧
        (∀ t q p, R ≤ |p| → Φ (t, (q, p)) = (q, p)) ∧
        (fun x => Φ (1, x)) '' {x : ℝ × ℝ | GridSmooth.phiS T (x.1 * N, x.2) = 1 / 2} = {x : ℝ × ℝ | x.2 = 0} from
    hmain (cardS S) S rfl hper hnc hconn hconnC hbot htop
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T hk hperT hncT hconnT hconnCT hbotT htopT
    by_cases hk0 : k = 0
    · have hTeq : T = {c : ℤ × ℤ | c.2 ≤ -M} := by
        ext ⟨i, j⟩; constructor
        · intro hT
          by_contra hgt
          have hgt' : -M < j := lt_of_not_ge hgt
          have hj_lt : j < M := by by_contra hge; exact htopT (i, j) (by omega) hT
          have hrep : (i % N, j) ∈ T := by
            have hd : i % N = i + (-(i / N)) * N := by have := Int.emod_add_mul_ediv i N; linarith
            rw [hd]; exact (hperT.add_mul i j (-(i / N))).mpr hT
          have hmem : (i % N, j) ∈ box.filter (fun c => decide (c ∈ T)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
               Finset.mem_Ioo.mpr ⟨hgt', hj_lt⟩⟩, decide_eq_true hrep⟩
          have hcpos : 0 < cardS T := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        · exact hbotT (i, j)
      have hlev : {x : ℝ × ℝ | GridSmooth.phiS T (x.1 * N, x.2) = 1 / 2} = {x : ℝ × ℝ | x.2 = ((-M : ℤ) : ℝ) + 1} := by
        ext ⟨u, v⟩; rw [hTeq]; exact GridSmooth.phiS_halfPlane_level
      obtain ⟨Φ, Φinv, R, hR, hΦ_sm, hΦinv_sm, hΦ_0, hleft, hright, hperΦ, hsuppΦ, hend⟩ :=
        vertical_shift_isotopy (((-M : ℤ) : ℝ) + 1)
      exact ⟨Φ, Φinv, R, hR, hΦ_sm, hΦinv_sm, hΦ_0, hleft, hright, hperΦ, hsuppΦ, by rwa [hlev]⟩
    · have hne_box : (box.filter (fun c => decide (c ∈ T))).Nonempty :=
        Finset.card_pos.mp (by omega : 0 < cardS T)
      obtain ⟨c₀, hc₀⟩ := hne_box
      have hc₀_b := Finset.mem_product.mp (Finset.mem_filter.mp hc₀).1
      have hc₀_T : c₀ ∈ T := of_decide_eq_true (Finset.mem_filter.mp hc₀).2
      have hstrip : ∃ q ∈ T, -M < q.2 ∧ q.2 < M :=
        ⟨c₀, hc₀_T, (Finset.mem_Ioo.mp hc₀_b.2).1, (Finset.mem_Ioo.mp hc₀_b.2).2⟩
      obtain ⟨q, hq_T, hq_lo, hq_sim⟩ :=
        Grid.exists_simple_cell_cylinder hN hperT hbotT htopT hconnT hconnCT ⟨c₀, hc₀_T, (Finset.mem_Ioo.mp hc₀_b.2).1⟩
      have hq_hi : q.2 < M := by by_contra hge; exact htopT q (by omega) hq_T
      obtain ⟨dir, hs_dir⟩ := GridSmooth.exists_dir_of_isSimple hq_sim.1 hq_sim.2
      let O : Set (ℤ × ℤ) := Grid.orbitX N q
      let T' : Set (ℤ × ℤ) := T \ O
      have hperT' : Grid.PeriodicX N T' := fun i j => by
        simp only [T', O, Set.mem_sdiff, Grid.orbitX, hperT i j]
        refine and_congr_right fun _ => not_congr ?_
        constructor
        · rintro ⟨m, hm⟩
          have h1 := congrArg Prod.fst hm; have h2 := congrArg Prod.snd hm
          exact ⟨m - 1, Prod.ext (by dsimp at h1 ⊢; linarith) h2⟩
        · rintro ⟨m, hm⟩
          have h1 := congrArg Prod.fst hm; have h2 := congrArg Prod.snd hm
          exact ⟨m + 1, Prod.ext (by dsimp at h1 ⊢; linarith) h2⟩
      have hbotT' : ∀ c, c.2 ≤ -M → c ∈ T' := fun c hc =>
        ⟨hbotT c hc, fun ⟨m, hm⟩ => by have := congrArg Prod.snd hm; omega⟩
      have htopT' : ∀ c, M ≤ c.2 → c ∉ T' := fun c hc h => htopT c hc h.1
      have hsim_orb : ∀ m : ℤ, Grid.IsSimpleCell T (q.1 + m * N, q.2) := fun m => by
        have hp : ∀ dx dy : ℤ, (q.1 + m * N + dx, q.2 + dy) ∈ T ↔ (q.1 + dx, q.2 + dy) ∈ T := fun dx dy => by
          rw [show q.1 + m * N + dx = (q.1 + dx) + m * N by ring]; exact hperT.add_mul (q.1 + dx) (q.2 + dy) m
        have h1_s : ∀ dx : ℤ, q.1 + m * N + dx = (q.1 + dx) + m * N := fun dx => by ring
        have h1_r : (q.1 + m * N, q.2) ∈ T ↔ q ∈ T := by simpa only [add_zero] using hp 0 0
        have h1_L : (q.1 + (m * N + -1), q.2) ∈ T ↔ (q.1 + -1, q.2) ∈ T := by
          rw [← add_assoc]; simpa only [add_zero] using hp (-1) 0
        have h1_R : (q.1 + (m * N + 1), q.2) ∈ T ↔ (q.1 + 1, q.2) ∈ T := by
          rw [← add_assoc]; simpa only [add_zero] using hp 1 0
        have h1_U : (q.1 + m * N, q.2 + 1) ∈ T ↔ (q.1, q.2 + 1) ∈ T := by
          simpa only [add_zero] using hp 0 1
        have h1_D : (q.1 + m * N, q.2 + -1) ∈ T ↔ (q.1, q.2 + -1) ∈ T := by
          simpa only [add_zero] using hp 0 (-1)
        have h1_UL : (q.1 + (m * N + -1), q.2 + 1) ∈ T ↔ (q.1 + -1, q.2 + 1) ∈ T := by
          rw [← add_assoc]; exact hp (-1) 1
        have h1_UR : (q.1 + (m * N + 1), q.2 + 1) ∈ T ↔ (q.1 + 1, q.2 + 1) ∈ T := by
          rw [← add_assoc]; exact hp 1 1
        have h1_DL : (q.1 + (m * N + -1), q.2 + -1) ∈ T ↔ (q.1 + -1, q.2 + -1) ∈ T := by
          rw [← add_assoc]; exact hp (-1) (-1)
        have h1_DR : (q.1 + (m * N + 1), q.2 + -1) ∈ T ↔ (q.1 + 1, q.2 + -1) ∈ T := by
          rw [← add_assoc]; exact hp 1 (-1)
        simp only [Grid.IsSimpleCell, sub_eq_add_neg, add_assoc, h1_r, h1_L, h1_R, h1_U, h1_D, h1_UL, h1_UR, h1_DL, h1_DR]
        exact hq_sim
      have hncT' : Grid.NoCheckerboard T' := fun i j => by
        by_cases hex : ∃ m : ℤ, (q.1 + m * N, q.2) ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Set (ℤ × ℤ))
        · obtain ⟨m, hm⟩ := hex
          set r : ℤ × ℤ := (q.1 + m * N, q.2)
          have hmem_sq : ∀ a b : ℤ, (a, b) ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Set (ℤ × ℤ)) →
              ((a, b) ∈ T' ↔ (a, b) ∈ T \ {r}) := fun a b hab => by
            simp only [T', Set.mem_sdiff, Set.mem_singleton_iff]
            refine and_congr_right fun _ => not_congr ⟨fun ⟨m', hm'⟩ => ?_, fun he => ⟨m, he⟩⟩
            have h1 : |a - r.1| ≤ 1 := by
              rcases hab with h | h | h | h <;> rcases hm with h' | h' | h' | h' <;>
                have := congrArg Prod.fst h <;> have := congrArg Prod.fst h' <;>
                rw [abs_le] <;> constructor <;> omega
            have ha := congrArg Prod.fst hm'
            have h1' : a - r.1 = (m' - m) * N := by dsimp [r] at ha ⊢; rw [ha]; ring
            have hd : |(m' - m) * N| ≤ 1 := by rw [← h1']; exact h1
            rw [abs_mul, abs_of_pos (by omega : 0 < N)] at hd
            have hmm : m' = m := by by_contra hne; have := Int.one_le_abs (sub_ne_zero.mpr hne); nlinarith
            exact hm'.trans (Prod.ext (by dsimp [r]; rw [hmm]) rfl)
          have hnc_r := Grid.noCheckerboard_diff_simple hncT (hsim_orb m) i j
          simpa only [hmem_sq i j (by simp), hmem_sq (i + 1) j (by simp),
            hmem_sq i (j + 1) (by simp), hmem_sq (i + 1) (j + 1) (by simp)] using hnc_r
        · have hmem_sq : ∀ a b : ℤ, (a, b) ∈ ({(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} : Set (ℤ × ℤ)) →
              ((a, b) ∈ T' ↔ (a, b) ∈ T) := fun a b hab => by
            simp only [T', Set.mem_sdiff, and_iff_left_iff_imp]
            intro _ ⟨m, hm⟩; exact hex ⟨m, hm ▸ hab⟩
          simpa only [hmem_sq i j (by simp), hmem_sq (i + 1) j (by simp),
            hmem_sq i (j + 1) (by simp), hmem_sq (i + 1) (j + 1) (by simp)] using hncT i j
      have hconnT' : Grid.Connected4 T' := by
        intro a ha b hb
        let R' := fun x y => x ∈ T' ∧ y ∈ T' ∧ Grid.adj4 x y
        have hstep_adj : ∀ {u v : ℤ × ℤ}, Grid.adj4 u v → u ∈ O → v ∉ O := fun {u v} hadj ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ => by
          have hx1 := congrArg Prod.fst hm₁; have hx2 := congrArg Prod.fst hm₂
          have hdiff : |u.1 - v.1| ≤ 1 := by rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [omega; simp [h1]]
          have hd : |(m₁ - m₂) * N| ≤ 1 := by rwa [show u.1 - v.1 = (m₁ - m₂) * N by rw [hx1, hx2]; ring] at hdiff
          rw [abs_mul, abs_of_pos (by omega : 0 < N)] at hd
          have hm : m₁ = m₂ := by by_contra hne; have := Int.one_le_abs (sub_ne_zero.mpr hne); nlinarith
          have heq : u = v := hm₁.trans (hm₂ ▸ by rw [hm])
          subst heq; rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp at h1
          · simp at h2
        have hwalk : ∀ z, Relation.ReflTransGen (fun x y => x ∈ T ∧ y ∈ T ∧ Grid.adj4 x y) a z →
            (z ∈ T' → Relation.ReflTransGen R' a z) ∧
            (z ∈ O → ∀ w ∈ T', Grid.adj4 z w → Relation.ReflTransGen R' a w) := by
          intro z hz
          induction hz with
          | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun hO => absurd hO ha.2⟩
          | @tail u v _ huv ih =>
            refine ⟨fun hv' => ?_, fun hvO w hw hvw => ?_⟩
            · by_cases huO : u ∈ O
              · exact ih.2 huO v hv' huv.2.2
              · exact (ih.1 ⟨huv.1, huO⟩).tail ⟨⟨huv.1, huO⟩, hv', huv.2.2⟩
            · have huO : u ∉ O := fun h => hstep_adj huv.2.2 h hvO
              rcases hvO with ⟨m, rfl⟩
              exact (ih.1 ⟨huv.1, huO⟩).trans
                (simple_neighbors_conn_orbit hN (hsim_orb m) huv.1 hw.1 (Grid.adj4_symm huv.2.2) hvw)
        exact (hwalk b (hconnT a ha.1 b hb.1)).1 hb
      have hconnCT' : Grid.Connected4 T'ᶜ := by
        intro a ha b hb
        let RC := fun x y => x ∈ T'ᶜ ∧ y ∈ T'ᶜ ∧ Grid.adj4 x y
        have hsub : Tᶜ ⊆ T'ᶜ := fun x hx h => hx h.1
        have hstep_compl : ∀ x ∈ T'ᶜ, ∃ x₀ ∈ Tᶜ, Relation.ReflTransGen RC x x₀ := fun x hx => by
          by_cases hxT : x ∈ T
          · have hxO : x ∈ O := by by_contra hn; exact hx ⟨hxT, hn⟩
            rcases hxO with ⟨m, rfl⟩
            have hnbr : ∃ w ∈ Tᶜ, Grid.adj4 (q.1 + m * N, q.2) w := by
              have hs := hsim_orb m
              rcases hs.2 with h | h | h | h | h | h | h | h | h | h | h | h
              · exact ⟨(_, _), h.2.2.2, Or.inr ⟨rfl, by simp⟩⟩
              · exact ⟨(_, _), h.2.2.2, Or.inr ⟨rfl, by simp⟩⟩
              · exact ⟨(_, _), h.2.2.2, Or.inl ⟨by simp, rfl⟩⟩
              · exact ⟨(_, _), h.2.2.2, Or.inl ⟨by simp, rfl⟩⟩
              · exact ⟨(_, _), h.2.2.2.2, Or.inr ⟨rfl, by simp⟩⟩
              · exact ⟨(_, _), h.2.2.2.2, Or.inr ⟨rfl, by simp⟩⟩
              · exact ⟨(_, _), h.2.2.2.2, Or.inr ⟨rfl, by simp⟩⟩
              · exact ⟨(_, _), h.2.2.2.2, Or.inr ⟨rfl, by simp⟩⟩
              · exact ⟨(_, _), h.2.2.2.2.2, Or.inr ⟨rfl, by simp⟩⟩
              · exact ⟨(_, _), h.2.2.2.2.2, Or.inr ⟨rfl, by simp⟩⟩
              · exact ⟨(_, _), h.2.2.2.2.2, Or.inl ⟨by simp, rfl⟩⟩
              · exact ⟨(_, _), h.2.2.2.2.2, Or.inl ⟨by simp, rfl⟩⟩
            obtain ⟨w, hwC, hadj⟩ := hnbr
            exact ⟨w, hwC, Relation.ReflTransGen.single ⟨hx, hsub hwC, hadj⟩⟩
          · exact ⟨x, hxT, Relation.ReflTransGen.refl⟩
        obtain ⟨a₀, ha₀, hpa⟩ := hstep_compl a ha
        obtain ⟨b₀, hb₀, hpb⟩ := hstep_compl b hb
        have hmid : Relation.ReflTransGen RC a₀ b₀ := by
          have hw := hconnCT a₀ ha₀ b₀ hb₀
          have hgen : ∀ x y, Relation.ReflTransGen (fun u v => u ∈ Tᶜ ∧ v ∈ Tᶜ ∧ Grid.adj4 u v) x y →
              Relation.ReflTransGen RC x y := fun x y h => by
            induction h with
            | refl => exact .refl
            | tail _ hst ih => exact Relation.ReflTransGen.tail ih ⟨hsub hst.1, hsub hst.2.1, hst.2.2⟩
          exact hgen a₀ b₀ hw
        have hsym : ∀ {x y}, Relation.ReflTransGen RC x y → Relation.ReflTransGen RC y x := by
          intro x y h; induction h with
          | refl => exact .refl
          | tail _ hst ih => exact (Relation.ReflTransGen.single ⟨hst.2.1, hst.1, Grid.adj4_symm hst.2.2⟩).trans ih
        exact hpa.trans (hmid.trans (hsym hpb))
      have hcard_lt : cardS T' < k := by
        rw [← hk]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro c hc; simp only [Finset.mem_filter, decide_eq_true_eq, T', Set.mem_sdiff] at hc ⊢; exact ⟨hc.1, hc.2.1⟩
        · intro heq
          have hd : q.1 % N = q.1 + (-(q.1 / N)) * N := by have := Int.emod_add_mul_ediv q.1 N; linarith
          have hrep_T : (q.1 % N, q.2) ∈ T := by rw [hd]; exact (hperT.add_mul q.1 q.2 _).mpr hq_sim.1
          have hrep_mem : (q.1 % N, q.2) ∈ box.filter (fun c => decide (c ∈ T)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
               Finset.mem_Ioo.mpr ⟨hq_lo, hq_hi⟩⟩, decide_eq_true hrep_T⟩
          rw [← heq] at hrep_mem
          have hmemT' : (q.1 % N, q.2) ∈ T' := by
            have hraw := (Finset.mem_filter.mp hrep_mem).2
            simp only [decide_eq_true_eq] at hraw
            exact hraw
          exact hmemT'.2 ⟨-(q.1 / N), Prod.ext hd rfl⟩
      let G : ℝ × (ℝ × ℝ) → ℝ := fun tx => GridSmooth.leafHomotopyOrbit T N dir q tx.1 (tx.2.1 * N, tx.2.2)
      have hG_sm : ContDiff ℝ ∞ G := by
        let arg : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun tx => (tx.1, (tx.2.1 * (N : ℝ), tx.2.2))
        have h1 : ContDiff ℝ ∞ (fun tx : ℝ × (ℝ × ℝ) => tx.1) := contDiff_fst
        have h2 : ContDiff ℝ ∞ (fun tx : ℝ × (ℝ × ℝ) => tx.2.1 * (N : ℝ)) :=
          (contDiff_fst.comp contDiff_snd).mul contDiff_const
        have h3 : ContDiff ℝ ∞ (fun tx : ℝ × (ℝ × ℝ) => tx.2.2) := contDiff_snd.comp contDiff_snd
        have harg : ContDiff ℝ ∞ arg := h1.prodMk (h2.prodMk h3)
        have hbase : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => GridSmooth.leafHomotopyOrbit T N dir q tp.1 tp.2) :=
          GridSmooth.leafHomotopyOrbit_contDiff hN
        have heq : G = (fun tp : ℝ × (ℝ × ℝ) => GridSmooth.leafHomotopyOrbit T N dir q tp.1 tp.2) ∘ arg := rfl
        rw [heq]
        exact hbase.comp harg
      have hG_per : ∀ t u p, G (t, (u + 1, p)) = G (t, (u, p)) := fun t u p => by
        dsimp [G]; rw [show (u + 1) * (N : ℝ) = u * N + N by ring]
        exact GridSmooth.leafHomotopyOrbit_periodic hN hperT t (u * N, p)
      let R₀ : ℝ := (M : ℝ) + 2
      have hG_dt0 : ∀ t u p, R₀ ≤ |p| → deriv (fun s => G (s, (u, p))) t = 0 := fun t u p hp => by
        have hconst : (fun s => G (s, (u, p))) = fun _ => GridSmooth.phiS T' (u * N, p) := funext fun s => by
          dsimp [G, GridSmooth.leafHomotopyOrbit]
          have hτ : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
          have hp_out : p ≤ (q.2 : ℝ) - 1 / 5 ∨ (q.2 : ℝ) + 6 / 5 ≤ p := by
            have hq1 : (-M : ℝ) < q.2 := by exact_mod_cast hq_lo
            have hq2 : (q.2 : ℝ) < M := by exact_mod_cast hq_hi
            rcases le_abs.mp hp with h | h
            · exact Or.inr (by linarith)
            · exact Or.inl (by linarith)
          rw [GridSmooth.leafBumpDir_eq_zero hτ (Or.inr (Or.inr hp_out)), add_zero]
          rfl
        rw [hconst, deriv_const]
      have hG_reg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℝ, G (t, x) = 1 / 2 →
          fderiv ℝ (fun y => G (t, y)) x ≠ 0 := by
        intro t _ ⟨u, p⟩ hlev h0
        have hlev' : GridSmooth.leafHomotopyOrbit T N dir q t (u * N, p) = 1 / 2 := hlev
        have hne : fderiv ℝ (GridSmooth.leafHomotopyOrbit T N dir q t) (u * N, p) ≠ 0 :=
          GridSmooth.leafHomotopyOrbit_grad_ne_zero hN hperT
            (fun i j => ⟨(hncT i j).1, fun ⟨a, b, c, d⟩ => (hncT i j).2 ⟨c, d, a, b⟩⟩) hs_dir t hlev'
        let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
          { toFun := fun v => (v.1 * N, v.2)
            invFun := fun v => (v.1 / N, v.2)
            map_add' := fun a b => by ext <;> simp [add_mul]
            map_smul' := fun c a => by ext <;> simp [mul_assoc]
            left_inv := fun ⟨a, b⟩ => by ext <;> simp [mul_div_cancel_right₀ _ (ne_of_gt hNp)]
            right_inv := fun ⟨a, b⟩ => by ext <;> simp [div_mul_cancel₀ _ (ne_of_gt hNp)]
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
        have hL_t : ContDiff ℝ ∞ (fun y : ℝ × ℝ => GridSmooth.leafHomotopyOrbit T N dir q t y) := by
          have hpair : ContDiff ℝ ∞ (fun y : ℝ × ℝ => (t, y)) := contDiff_const.prodMk contDiff_id
          have hbase : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => GridSmooth.leafHomotopyOrbit T N dir q tp.1 tp.2) :=
            GridSmooth.leafHomotopyOrbit_contDiff hN
          have heq : (fun y : ℝ × ℝ => GridSmooth.leafHomotopyOrbit T N dir q t y) =
              (fun tp : ℝ × (ℝ × ℝ) => GridSmooth.leafHomotopyOrbit T N dir q tp.1 tp.2) ∘ (fun y => (t, y)) := rfl
          rw [heq]; exact hbase.comp hpair
        have hfd : HasFDerivAt (fun y : ℝ × ℝ => GridSmooth.leafHomotopyOrbit T N dir q t (A y))
            ((fderiv ℝ (GridSmooth.leafHomotopyOrbit T N dir q t) (A (u, p))).comp A.toContinuousLinearMap) (u, p) :=
          (hL_t.differentiable (by simp) (A (u, p))).hasFDerivAt.comp (u, p) A.toContinuousLinearMap.hasFDerivAt
        have hcomp : fderiv ℝ (fun y => G (t, y)) (u, p) =
            (fderiv ℝ (GridSmooth.leafHomotopyOrbit T N dir q t) (u * N, p)).comp A.toContinuousLinearMap := hfd.fderiv
        rw [hcomp] at h0
        apply hne; apply ContinuousLinearMap.ext; intro v
        have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (A.symm v)) h0
        change fderiv ℝ (GridSmooth.leafHomotopyOrbit T N dir q t) (u * N, p) (A (A.symm v)) = 0 at hv
        rw [A.apply_symm_apply] at hv
        exact hv
      obtain ⟨Φ₁, Φ₁inv, hΦ₁_sm, hΦ₁inv_sm, hΦ₁_0, hleft₁, hright₁, hper₁, hsupp₁, hend₁⟩ :=
        ehresmann_isotopy (G := G) (c := 1 / 2) (R₀ := R₀) (by positivity) hG_sm hG_per hG_dt0 hG_reg
      have hend₁' : (fun x => Φ₁ (1, x)) '' {x : ℝ × ℝ | GridSmooth.phiS T (x.1 * N, x.2) = 1 / 2} =
          {x : ℝ × ℝ | GridSmooth.phiS T' (x.1 * N, x.2) = 1 / 2} := by
        convert hend₁ using 2
        · ext ⟨u, p⟩; dsimp [G]; rw [GridSmooth.leafHomotopyOrbit_zero hN hperT hq_sim.1]
        · ext ⟨u, p⟩; dsimp [G]; rw [GridSmooth.leafHomotopyOrbit_one]; rfl
      obtain ⟨Φ₂, Φ₂inv, R₂, hR₂, hΦ₂_sm, hΦ₂inv_sm, hΦ₂_0, hleft₂, hright₂, hper₂, hsupp₂, hend₂⟩ :=
        ih (cardS T') hcard_lt T' rfl hperT' hncT' hconnT' hconnCT' hbotT' htopT'
      refine ⟨fun tx => Φ₂ (Moser.smoothStep tx.1, Φ₁ (Moser.smoothStep tx.1, tx.2)),
        fun tx => Φ₁inv (Moser.smoothStep tx.1, Φ₂inv (Moser.smoothStep tx.1, tx.2)),
        max (R₀ + 1) R₂, lt_of_lt_of_le (by positivity) (le_max_left _ _),
        hΦ₂_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk
          (hΦ₁_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk contDiff_snd))),
        hΦ₁inv_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk
          (hΦ₂inv_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk contDiff_snd))),
        fun x => by simp [Moser.smoothStep_zero_of_le le_rfl, hΦ₁_0, hΦ₂_0],
        fun t x => by simp [hleft₂, hleft₁],
        fun t x => by simp [hright₁, hright₂],
        fun t u p => by
          dsimp only
          rw [hper₁ (Moser.smoothStep t) u p]
          simpa [Prod.add_def] using hper₂ (Moser.smoothStep t) (Φ₁ (Moser.smoothStep t, (u, p))).1 (Φ₁ (Moser.smoothStep t, (u, p))).2,
        fun t u p hp => by
          dsimp only
          rw [hsupp₁ _ u p (le_trans (le_max_left _ _) hp), hsupp₂ _ u p (le_trans (le_max_right _ _) hp)],
        by
          change (fun x => Φ₂ (Moser.smoothStep 1, Φ₁ (Moser.smoothStep 1, x))) '' _ = _
          rw [Moser.smoothStep_one_of_ge le_rfl]
          change ((fun x => Φ₂ (1, x)) ∘ (fun x => Φ₁ (1, x))) '' _ = _
          rw [Set.image_comp, hend₁', hend₂]⟩
end HeliumNearbyLag1D.Pipeline
end PipelineH3Sec
namespace HeliumNearbyLag1D.Pipeline
section SmoothToPolySec
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal Classical
private lemma phiS_K_eq_bilinear (S : Set (ℤ × ℤ)) {K : ℕ} (hK : 0 < K) (i j : ℤ)
    {x : ℝ × ℝ}
    (hx1 : (i : ℝ) / K ≤ x.1) (hx2 : x.1 ≤ ((i : ℝ) + 1) / K)
    (hy1 : (j : ℝ) / K ≤ x.2) (hy2 : x.2 ≤ ((j : ℝ) + 1) / K) :
    ∀ᶠ y in 𝓝 x,
      GridSmooth.phiS S ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2) =
        let u := 1 - GridSmooth.σ0 ((K : ℝ) * y.1 - i - 1 / 2)
        let v := 1 - GridSmooth.σ0 ((K : ℝ) * y.2 - j - 1 / 2)
        (if (i, j) ∈ S then 1 else 0) * (u * v) +
        (if (i + 1, j) ∈ S then 1 else 0) * ((1 - u) * v) +
        (if (i, j + 1) ∈ S then 1 else 0) * (u * (1 - v)) +
        (if (i + 1, j + 1) ∈ S then 1 else 0) * ((1 - u) * (1 - v)) := by
  have hKp : (0 : ℝ) < K := by exact_mod_cast hK
  have hopen : IsOpen {y : ℝ × ℝ |
      (i : ℝ) - 3 / 10 < (K : ℝ) * y.1 ∧ (K : ℝ) * y.1 < (i : ℝ) + 13 / 10 ∧
      (j : ℝ) - 3 / 10 < (K : ℝ) * y.2 ∧ (K : ℝ) * y.2 < (j : ℝ) + 13 / 10} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter <|
    (isOpen_lt (continuous_const.mul continuous_fst) continuous_const).inter <|
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter <|
    isOpen_lt (continuous_const.mul continuous_snd) continuous_const
  have hmem : x ∈ {y : ℝ × ℝ |
      (i : ℝ) - 3 / 10 < (K : ℝ) * y.1 ∧ (K : ℝ) * y.1 < (i : ℝ) + 13 / 10 ∧
      (j : ℝ) - 3 / 10 < (K : ℝ) * y.2 ∧ (K : ℝ) * y.2 < (j : ℝ) + 13 / 10} := by
    have h1 := (div_le_iff₀ hKp).mp hx1
    have h2 := (le_div_iff₀ hKp).mp hx2
    have h3 := (div_le_iff₀ hKp).mp hy1
    have h4 := (le_div_iff₀ hKp).mp hy2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  filter_upwards [hopen.mem_nhds hmem] with y ⟨ha, hb, hc, hd⟩
  have hphi := GridSmooth.phiS_eq_phiFour S i j (p := ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2))
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hphi]
  unfold GridSmooth.phiFour
  have hbu1 : GridSmooth.b0 ((K : ℝ) * y.1 + 1 / 2 - i) = 1 - GridSmooth.σ0 ((K : ℝ) * y.1 - i - 1 / 2) := by
    rw [GridSmooth.b0_eq_one_sub_σ0 (by linarith)]; congr 2; ring
  have hbu2 : GridSmooth.b0 ((K : ℝ) * y.1 + 1 / 2 - ((i : ℝ) + 1)) = GridSmooth.σ0 ((K : ℝ) * y.1 - i - 1 / 2) := by
    rw [GridSmooth.b0_eq_σ0 (by linarith)]; congr 1; ring
  have hbv1 : GridSmooth.b0 ((K : ℝ) * y.2 + 1 / 2 - j) = 1 - GridSmooth.σ0 ((K : ℝ) * y.2 - j - 1 / 2) := by
    rw [GridSmooth.b0_eq_one_sub_σ0 (by linarith)]; congr 2; ring
  have hbv2 : GridSmooth.b0 ((K : ℝ) * y.2 + 1 / 2 - ((j : ℝ) + 1)) = GridSmooth.σ0 ((K : ℝ) * y.2 - j - 1 / 2) := by
    rw [GridSmooth.b0_eq_σ0 (by linarith)]; congr 1; ring
  dsimp only
  push_cast
  rw [hbu1, hbu2, hbv1, hbv2]
  by_cases h00 : (i, j) ∈ S <;> by_cases h10 : (i + 1, j) ∈ S <;>
    by_cases h01 : (i, j + 1) ∈ S <;> by_cases h11 : (i + 1, j + 1) ∈ S <;>
    simp only [if_pos, if_neg, h00, h10, h01, h11, ite_true, ite_false] <;> ring
private lemma phiS_K_const_on_sq (S : Set (ℤ × ℤ)) {K : ℕ} (hK : 0 < K) (i j : ℤ)
    {x : ℝ × ℝ}
    (hx1 : (i : ℝ) / K ≤ x.1) (hx2 : x.1 ≤ ((i : ℝ) + 1) / K)
    (hy1 : (j : ℝ) / K ≤ x.2) (hy2 : x.2 ≤ ((j : ℝ) + 1) / K)
    (b : Bool)
    (h00 : ((i, j) ∈ S) ↔ b = true) (h10 : ((i + 1, j) ∈ S) ↔ b = true)
    (h01 : ((i, j + 1) ∈ S) ↔ b = true) (h11 : ((i + 1, j + 1) ∈ S) ↔ b = true) :
    GridSmooth.phiS S ((K : ℝ) * x.1 + 1 / 2, (K : ℝ) * x.2 + 1 / 2) = if b then 1 else 0 := by
  have hev := (phiS_K_eq_bilinear S hK i j hx1 hx2 hy1 hy2).self_of_nhds
  rw [hev]
  cases b <;> simp only [h00, h10, h01, h11, Bool.false_eq_true, iff_false, iff_true,
    ite_false, ite_true, ↓reduceIte] <;> ring
private lemma phiS_K_px_sign (S : Set (ℤ × ℤ)) {K : ℕ} (hK : 0 < K) (i j : ℤ)
    {x : ℝ × ℝ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hx1 : (i : ℝ) / K ≤ x.1) (hx2 : x.1 ≤ ((i : ℝ) + 1) / K)
    (hy1 : (j : ℝ) / K ≤ x.2) (hy2 : x.2 ≤ ((j : ℝ) + 1) / K)
    (h0 : s * ((if (i + 1, j) ∈ S then (1 : ℝ) else 0) - (if (i, j) ∈ S then 1 else 0)) ≤ 0)
    (h1 : s * ((if (i + 1, j + 1) ∈ S then (1 : ℝ) else 0) - (if (i, j + 1) ∈ S then 1 else 0)) ≤ 0) :
    s * Moser.px (fun y => GridSmooth.phiS S ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2)) x ≤ 0 := by
  let σ : ℝ → ℝ := fun t => GridSmooth.σ0 ((K : ℝ) * t - i - 1 / 2)
  set v : ℝ := 1 - GridSmooth.σ0 ((K : ℝ) * x.2 - j - 1 / 2)
  have hv0 : 0 ≤ v := sub_nonneg.mpr (GridSmooth.σ0_le_one _)
  have hv1 : 0 ≤ 1 - v := by dsimp [v]; linarith [GridSmooth.σ0_nonneg ((K : ℝ) * x.2 - j - 1 / 2)]
  have hev := phiS_K_eq_bilinear S hK i j hx1 hx2 hy1 hy2
  have hev_x : (fun t => GridSmooth.phiS S ((K : ℝ) * t + 1 / 2, (K : ℝ) * x.2 + 1 / 2)) =ᶠ[𝓝 x.1]
      fun t =>
        (if (i, j) ∈ S then (1 : ℝ) else 0) * ((1 - σ t) * v) +
        (if (i + 1, j) ∈ S then 1 else 0) * (σ t * v) +
        (if (i, j + 1) ∈ S then 1 else 0) * ((1 - σ t) * (1 - v)) +
        (if (i + 1, j + 1) ∈ S then 1 else 0) * (σ t * (1 - v)) := by
    have hc : ContinuousAt (fun t : ℝ => (t, x.2)) x.1 := continuous_id.continuousAt.prodMk continuousAt_const
    filter_upwards [hc.preimage_mem_nhds hev] with t ht
    simpa [σ, v] using ht
  have hσ_d : HasDerivAt σ ((K : ℝ) * deriv GridSmooth.σ0 ((K : ℝ) * x.1 - i - 1 / 2)) x.1 := by
    have h1 := (GridSmooth.σ0_contDiff.differentiable (by simp) ((K : ℝ) * x.1 - i - 1 / 2)).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (K : ℝ) * t - i - 1 / 2) (K : ℝ) x.1 := by
      simpa using (((hasDerivAt_id x.1).const_mul (K : ℝ)).sub_const (i : ℝ)).sub_const (1 / 2 : ℝ)
    exact (h1.comp x.1 h2).congr_deriv (mul_comm _ _)
  have hF_d : HasDerivAt (fun t =>
      (if (i, j) ∈ S then (1 : ℝ) else 0) * ((1 - σ t) * v) +
      (if (i + 1, j) ∈ S then 1 else 0) * (σ t * v) +
      (if (i, j + 1) ∈ S then 1 else 0) * ((1 - σ t) * (1 - v)) +
      (if (i + 1, j + 1) ∈ S then 1 else 0) * (σ t * (1 - v)))
      (((K : ℝ) * deriv GridSmooth.σ0 ((K : ℝ) * x.1 - i - 1 / 2)) *
        (v * ((if (i + 1, j) ∈ S then (1 : ℝ) else 0) - (if (i, j) ∈ S then 1 else 0)) +
         (1 - v) * ((if (i + 1, j + 1) ∈ S then (1 : ℝ) else 0) - (if (i, j + 1) ∈ S then 1 else 0)))) x.1 := by
    have ht1 := ((hσ_d.const_sub 1).mul_const v).const_mul (if (i, j) ∈ S then (1 : ℝ) else 0)
    have ht2 := (hσ_d.mul_const v).const_mul (if (i + 1, j) ∈ S then (1 : ℝ) else 0)
    have ht3 := ((hσ_d.const_sub 1).mul_const (1 - v)).const_mul (if (i, j + 1) ∈ S then (1 : ℝ) else 0)
    have ht4 := (hσ_d.mul_const (1 - v)).const_mul (if (i + 1, j + 1) ∈ S then (1 : ℝ) else 0)
    exact (((ht1.add ht2).add ht3).add ht4).congr_deriv (by ring)
  have hphi_sm : ContDiff ℝ ∞ (fun y : ℝ × ℝ => GridSmooth.phiS S ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2)) :=
    (GridSmooth.phiS_contDiff S).comp (((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk
      ((contDiff_const.mul contDiff_snd).add contDiff_const))
  have hpx_eq := (Moser.hasDerivAt_px hphi_sm x.1 x.2).unique (hF_d.congr_of_eventuallyEq hev_x)
  rw [hpx_eq]
  have hfac : 0 ≤ (K : ℝ) * deriv GridSmooth.σ0 ((K : ℝ) * x.1 - i - 1 / 2) :=
    mul_nonneg (Nat.cast_nonneg K) (GridSmooth.σ0_deriv_nonneg _)
  have hlin : s * (v * ((if (i + 1, j) ∈ S then (1 : ℝ) else 0) - (if (i, j) ∈ S then 1 else 0)) +
      (1 - v) * ((if (i + 1, j + 1) ∈ S then (1 : ℝ) else 0) - (if (i, j + 1) ∈ S then 1 else 0))) ≤ 0 := by
    calc _ = v * (s * ((if (i + 1, j) ∈ S then (1 : ℝ) else 0) - (if (i, j) ∈ S then 1 else 0))) +
             (1 - v) * (s * ((if (i + 1, j + 1) ∈ S then (1 : ℝ) else 0) - (if (i, j + 1) ∈ S then 1 else 0))) := by ring
      _ ≤ v * 0 + (1 - v) * 0 := add_le_add (mul_le_mul_of_nonneg_left h0 hv0) (mul_le_mul_of_nonneg_left h1 hv1)
      _ = 0 := by ring
  calc s * (((K : ℝ) * deriv GridSmooth.σ0 ((K : ℝ) * x.1 - i - 1 / 2)) * _)
      = ((K : ℝ) * deriv GridSmooth.σ0 ((K : ℝ) * x.1 - i - 1 / 2)) * (s * _) := by ring
    _ ≤ ((K : ℝ) * deriv GridSmooth.σ0 ((K : ℝ) * x.1 - i - 1 / 2)) * 0 := mul_le_mul_of_nonneg_left hlin hfac
    _ = 0 := mul_zero _
private lemma phiS_K_py_sign (S : Set (ℤ × ℤ)) {K : ℕ} (hK : 0 < K) (i j : ℤ)
    {x : ℝ × ℝ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hx1 : (i : ℝ) / K ≤ x.1) (hx2 : x.1 ≤ ((i : ℝ) + 1) / K)
    (hy1 : (j : ℝ) / K ≤ x.2) (hy2 : x.2 ≤ ((j : ℝ) + 1) / K)
    (h0 : s * ((if (i, j + 1) ∈ S then (1 : ℝ) else 0) - (if (i, j) ∈ S then 1 else 0)) ≤ 0)
    (h1 : s * ((if (i + 1, j + 1) ∈ S then (1 : ℝ) else 0) - (if (i + 1, j) ∈ S then 1 else 0)) ≤ 0) :
    s * Moser.py (fun y => GridSmooth.phiS S ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2)) x ≤ 0 := by
  let Ssw : Set (ℤ × ℤ) := (fun c : ℤ × ℤ => (c.2, c.1)) '' S
  have hsw : ∀ y : ℝ × ℝ, GridSmooth.phiS S ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2) =
      GridSmooth.phiS Ssw ((K : ℝ) * y.2 + 1 / 2, (K : ℝ) * y.1 + 1 / 2) := fun y =>
    (GridSmooth.phiS_swap S ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2)).symm
  have hmem : ∀ a b : ℤ, ((b, a) ∈ Ssw ↔ (a, b) ∈ S) := fun a b => by
    constructor
    · rintro ⟨⟨u, v⟩, huv, he⟩; cases Prod.mk.inj he with | intro h1 h2 => subst h1 h2; exact huv
    · intro h; exact ⟨(a, b), h, rfl⟩
  have hpx := phiS_K_px_sign Ssw hK j i (x := (x.2, x.1)) s hs hy1 hy2 hx1 hx2
    (by simpa only [hmem i j, hmem i (j + 1)] using h0)
    (by simpa only [hmem (i + 1) j, hmem (i + 1) (j + 1)] using h1)
  have hpy_eq : Moser.py (fun y => GridSmooth.phiS S ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2)) x =
      Moser.px (fun y => GridSmooth.phiS Ssw ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2)) (x.2, x.1) := by
    have h1s : ContDiff ℝ ∞ (fun y : ℝ × ℝ => GridSmooth.phiS S ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2)) :=
      (GridSmooth.phiS_contDiff S).comp (((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk
        ((contDiff_const.mul contDiff_snd).add contDiff_const))
    have h2s : ContDiff ℝ ∞ (fun y : ℝ × ℝ => GridSmooth.phiS Ssw ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2)) :=
      (GridSmooth.phiS_contDiff Ssw).comp (((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk
        ((contDiff_const.mul contDiff_snd).add contDiff_const))
    have h1 := Moser.hasDerivAt_py h1s x.1 x.2
    have h2 := Moser.hasDerivAt_px h2s x.2 x.1
    have heq : (fun t => GridSmooth.phiS S ((K : ℝ) * x.1 + 1 / 2, (K : ℝ) * t + 1 / 2)) =
        fun t => GridSmooth.phiS Ssw ((K : ℝ) * t + 1 / 2, (K : ℝ) * x.1 + 1 / 2) := funext fun t => hsw (x.1, t)
    rw [heq] at h1
    exact h1.unique h2
  rwa [hpy_eq]
private structure SignedDistData (γ : ℝ → ℝ × ℝ) where
  δ : ℝ
  M : ℝ
  R₀ : ℝ
  c₀ : ℝ
  C₁ : ℝ
  η : ℝ
  sgn : ℝ
  Upos : Set (ℝ × ℝ)
  Uneg : Set (ℝ × ℝ)
  T_tube : Set (ℝ × ℝ)
  T_cl : Set (ℝ × ℝ)
  d : ℝ × ℝ → ℝ
  hδ_pos : 0 < δ
  hM_pos : 0 < M
  hR₀_pos : 0 < R₀
  hc₀_pos : 0 < c₀
  hC₁_pos : 0 < C₁
  hη_pos : 0 < η
  hUp_open : IsOpen Upos
  hUn_open : IsOpen Uneg
  hdisj : Disjoint Upos Uneg
  hUp_conn : IsConnected Upos
  hUn_conn : IsConnected Uneg
  hcover : Upos ∪ Uneg = (range γ)ᶜ
  htub_sm : ContDiff ℝ ∞ (Winding.tubMap γ)
  htinj : ∀ t₁ t₂ s₁ s₂, |s₁| < δ → |s₂| < δ →
    Winding.tubMap γ (t₁, s₁) = Winding.tubMap γ (t₂, s₂) → t₁ = t₂ ∧ s₁ = s₂
  hCp_sub : Winding.tubMap γ '' (univ ×ˢ Ioo 0 δ) ⊆ Upos
  hCm_sub : Winding.tubMap γ '' (univ ×ˢ Ioo (-δ) 0) ⊆ Uneg
  htub_inv : ∀ t₀ s₀ : ℝ, |s₀| < δ →
    ∃ (V : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ × ℝ),
      IsOpen V ∧ Winding.tubMap γ (t₀, s₀) ∈ V ∧
      V ⊆ Winding.tubMap γ '' (univ ×ˢ Ioo (-δ) δ) ∧
      (∀ y ∈ V, ContDiffAt ℝ ∞ ψ y ∧ Winding.tubMap γ (ψ y) = y ∧ |(ψ y).2| < δ)
  hT_def : T_tube = Winding.tubMap γ '' (univ ×ˢ Ioo (-δ) δ)
  hTcl_def : T_cl = Winding.tubMap γ '' (univ ×ˢ Icc (-(9 * δ / 10)) (9 * δ / 10))
  hTcl_closed : IsClosed T_cl
  hsgn_cases : sgn = 1 ∨ sgn = -1
  hd_tub : ∀ t s : ℝ, |s| < δ → d (Winding.tubMap γ (t, s)) = sgn * (GridSmooth.σ0 (s / (4 * δ)) - 1 / 2)
  hd_per : ∀ q p, d (q + 1, p) = d (q, p)
  hd_sm : ContDiff ℝ ∞ d
  hd_zero_iff : ∀ x : ℝ × ℝ, d x = 0 ↔ x ∈ range γ
  hd_top : ∀ x : ℝ × ℝ, R₀ ≤ x.2 → d x = 1 / 2
  hd_bot : ∀ x : ℝ × ℝ, x.2 ≤ -R₀ → d x = -(1 / 2)
  hd_far : ∀ x : ℝ × ℝ, x ∉ T_tube → (x ∈ Upos → d x = sgn * (1 / 2)) ∧ (x ∈ Uneg → d x = sgn * (-(1 / 2)))
  hc₀_all : ∀ x : ℝ × ℝ, |d x| ≤ 1 / 4 → c₀ ≤ max |Moser.px d x| |Moser.py d x|
  hgrad_uc : ∀ x y : ℝ × ℝ, ‖x - y‖ < η → |Moser.px d x - Moser.px d y| ≤ c₀ / 2 ∧ |Moser.py d x - Moser.py d y| ≤ c₀ / 2
  hd_lip : ∀ x y : ℝ × ℝ, |d x - d y| ≤ 2 * C₁ * ‖x - y‖
private lemma exists_signed_dist {γ : ℝ → ℝ × ℝ}
    (hsm : ContDiff ℝ ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t + (1, 0))
    (hinj_cyl : ∀ t₁ t₂ (k : ℤ), γ t₁ = γ t₂ + ((k : ℝ), 0) → ∃ m : ℤ, t₁ = t₂ + m)
    (himm : ∀ t, deriv (fun s => (γ s).1) t ≠ 0 ∨ deriv (fun s => (γ s).2) t ≠ 0)
    (hsep :
      ∃ (δ M : ℝ) (Upos Uneg : Set (ℝ × ℝ)),
        0 < δ ∧ 0 < M ∧
        IsOpen Upos ∧ IsOpen Uneg ∧ Disjoint Upos Uneg ∧
        IsConnected Upos ∧ IsConnected Uneg ∧
        Upos ∪ Uneg = (range γ)ᶜ ∧
        (∀ t₁ t₂ s₁ s₂, |s₁| < δ → |s₂| < δ →
          Winding.tubMap γ (t₁, s₁) = Winding.tubMap γ (t₂, s₂) → (∃ k : ℤ, t₁ = t₂ + k) ∧ s₁ = s₂) ∧
        Winding.tubMap γ '' (univ ×ˢ Ioo 0 δ) ⊆ Upos ∧
        Winding.tubMap γ '' (univ ×ˢ Ioo (-δ) 0) ⊆ Uneg ∧
        (∀ t : ℝ, |(γ t).2| ≤ M) ∧
        ((∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Upos) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Uneg) ∨
         (∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Uneg) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Upos))) :
    Nonempty (SignedDistData γ) := by
  obtain ⟨δ₀, M, Upos, Uneg, hδ₀, hM_pos, hUp_open, hUn_open, hdisj, hUp_conn, hUn_conn, hcover,
    htinj₀, hCp_sub₀, hCm_sub₀, hp_bd, htop_bot⟩ := hsep
  have htub_sm : ContDiff ℝ ∞ (Winding.tubMap γ) := Winding.tubMap_contDiff hsm
  have htub_pi : ∀ t s (k : ℤ), Winding.tubMap γ (t + k, s) = Winding.tubMap γ (t, s) + ((k : ℝ), 0) :=
    fun t s k => by simpa using Winding.tubMap_periodic_int hper t s k
  have hdet_pos0 : ∀ t : ℝ, 0 < Moser.det2 (fderiv ℝ (Winding.tubMap γ) (t, 0)) := fun t => by
    have hq' := (hsm.fst.differentiable (by simp) t).hasDerivAt
    have hp' := (hsm.snd.differentiable (by simp) t).hasDerivAt
    have hnv : ContDiff ℝ ∞ (Winding.normVec γ) :=
      ((hsm.snd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).neg.prodMk
        ((hsm.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    have hn_d := (hnv.differentiable (by simp) t).hasDerivAt
    have hd1 : fderiv ℝ (Winding.tubMap γ) (t, 0) (1, 0) = (deriv (fun s => (γ s).1) t, deriv (fun s => (γ s).2) t) := by
      have hc := (htub_sm.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
      change HasDerivAt (fun u => Winding.tubMap γ (u, 0)) _ t at hc
      have heq : (fun u => Winding.tubMap γ (u, 0)) = γ := funext fun u => by simp [Winding.tubMap]
      rw [heq] at hc
      have hγd : HasDerivAt γ (deriv (fun s => (γ s).1) t, deriv (fun s => (γ s).2) t) t :=
        hq'.prodMk hp'
      exact hc.unique hγd
    have hd2 : fderiv ℝ (Winding.tubMap γ) (t, 0) (0, 1) = (-deriv (fun s => (γ s).2) t, deriv (fun s => (γ s).1) t) := by
      have hc := (htub_sm.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
      change HasDerivAt (fun s => Winding.tubMap γ (t, s)) _ 0 at hc
      have hlin : HasDerivAt (fun s : ℝ => γ t + s • Winding.normVec γ t) (Winding.normVec γ t) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Winding.normVec γ t) |>.const_add (γ t)
      have heq : (fun s => Winding.tubMap γ (t, s)) = fun s => γ t + s • Winding.normVec γ t := rfl
      rw [heq] at hc
      exact hc.unique hlin
    dsimp [Moser.det2]; rw [hd1, hd2]
    rcases himm t with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (deriv (fun s => (γ s).2) t)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (deriv (fun s => (γ s).1) t)]
  have hdet_cont : Continuous (fun ts : ℝ × ℝ => Moser.det2 (fderiv ℝ (Winding.tubMap γ) ts)) := by
    have hf : Continuous (fun ts : ℝ × ℝ => fderiv ℝ (Winding.tubMap γ) ts) := htub_sm.continuous_fderiv (by simp)
    exact ((hf.clm_apply continuous_const).fst.mul (hf.clm_apply continuous_const).snd).sub
      ((hf.clm_apply continuous_const).fst.mul (hf.clm_apply continuous_const).snd)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ t s : ℝ, |s| ≤ δ → 0 < Moser.det2 (fderiv ℝ (Winding.tubMap γ) (t, s)) := by
    have hopen_pos : IsOpen {ts : ℝ × ℝ | 0 < Moser.det2 (fderiv ℝ (Winding.tubMap γ) ts)} :=
      isOpen_lt continuous_const hdet_cont
    have hsub : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ {ts : ℝ × ℝ | 0 < Moser.det2 (fderiv ℝ (Winding.tubMap γ) ts)} := by
      rintro ⟨t, s⟩ ⟨_, hs⟩; rw [Set.mem_singleton_iff] at hs; subst hs; exact hdet_pos0 t
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hopen_pos hsub
    set δ := min δ₀ (r / 2)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, min_le_left _ _, fun t s hs => ?_⟩
    set t' := t - Int.floor t
    have hshift_det : Moser.det2 (fderiv ℝ (Winding.tubMap γ) (t, s)) = Moser.det2 (fderiv ℝ (Winding.tubMap γ) (t', s)) := by
      have heq : (fun p : ℝ × ℝ => Winding.tubMap γ (p.1 + Int.floor t, p.2)) =
          fun p => Winding.tubMap γ p + ((Int.floor t : ℝ), 0) :=
        funext fun p => htub_pi p.1 p.2 (Int.floor t)
      have h1 := (htub_sm.differentiable (by simp) (t' + (Int.floor t : ℝ), s)).hasFDerivAt
      have hd := h1.comp (t', s)
        (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add_const (Int.floor t : ℝ)).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
      have hf1 := hd.fderiv
      change fderiv ℝ (fun p : ℝ × ℝ => Winding.tubMap γ (p.1 + Int.floor t, p.2)) (t', s) = _ at hf1
      rw [heq, fderiv_add_const] at hf1
      have hf2 : fderiv ℝ (Winding.tubMap γ) (t, s) = fderiv ℝ (Winding.tubMap γ) (t', s) := by
        apply ContinuousLinearMap.ext; intro v
        have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) hf1.symm
        rw [show t' + (Int.floor t : ℝ) = t from sub_add_cancel t _] at h1
        simpa [ContinuousLinearMap.comp_apply] using h1
      rw [hf2]
    rw [hshift_det]
    apply hr_sub
    exact Metric.mem_cthickening_of_dist_le (t', s) (t', 0) r
      (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ))
      ⟨⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩, rfl⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg s)]
          linarith [min_le_right δ₀ (r / 2)])
  obtain ⟨δ, hδ_pos, hδ_le, hdet_pos⟩ := hδ_ex
  have htinj : ∀ t₁ t₂ s₁ s₂, |s₁| < δ → |s₂| < δ →
      Winding.tubMap γ (t₁, s₁) = Winding.tubMap γ (t₂, s₂) → t₁ = t₂ ∧ s₁ = s₂ := by
    intro t₁ t₂ s₁ s₂ h1 h2 he
    obtain ⟨⟨k, hk⟩, hse⟩ := htinj₀ t₁ t₂ s₁ s₂ (lt_of_lt_of_le h1 hδ_le) (lt_of_lt_of_le h2 hδ_le) he
    have he' := he; rw [hk, hse, htub_pi] at he'
    have hk0 : k = 0 := by exact_mod_cast (show (k : ℝ) = 0 by have := congrArg Prod.fst he'; dsimp at this; linarith)
    subst hk0; simp at hk; exact ⟨hk, hse⟩
  have hCp_sub : Winding.tubMap γ '' (univ ×ˢ Ioo 0 δ) ⊆ Upos :=
    (image_mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right hδ_le))).trans hCp_sub₀
  have hCm_sub : Winding.tubMap γ '' (univ ×ˢ Ioo (-δ) 0) ⊆ Uneg :=
    (image_mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith)))).trans hCm_sub₀
  have htub_inv : ∀ t₀ s₀ : ℝ, |s₀| < δ →
      ∃ (V : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ × ℝ),
        IsOpen V ∧ Winding.tubMap γ (t₀, s₀) ∈ V ∧
        V ⊆ Winding.tubMap γ '' (univ ×ˢ Ioo (-δ) δ) ∧
        (∀ y ∈ V, ContDiffAt ℝ ∞ ψ y ∧ Winding.tubMap γ (ψ y) = y ∧ |(ψ y).2| < δ) := by
    have hcle : ∀ t s : ℝ, |s| ≤ δ → ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ (Winding.tubMap γ) (t, s) := by
      intro t s hs
      set L := fderiv ℝ (Winding.tubMap γ) (t, s)
      have hdet : Moser.det2 L ≠ 0 := ne_of_gt (hdet_pos t s hs)
      let a := (L (1, 0)).1; let b := (L (0, 1)).1
      let c := (L (1, 0)).2; let d := (L (0, 1)).2
      have hdet' : a * d - b * c ≠ 0 := hdet
      have hL_eq : ∀ v : ℝ × ℝ, L v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := fun ⟨u, w⟩ => by
        have : (u, w) = u • (1, 0) + w • (0, 1) := by ext <;> simp
        rw [this, map_add, map_smul, map_smul]; ext <;> simp [a, b, c, d] <;> ring
      refine ⟨{ toFun := L
                invFun := fun y => ((d * y.1 - b * y.2) / (a * d - b * c), (-c * y.1 + a * y.2) / (a * d - b * c))
                map_add' := L.map_add
                map_smul' := L.map_smul
                left_inv := fun ⟨u, w⟩ => by
                  rw [hL_eq]; dsimp only
                  refine Prod.ext ?_ ?_
                  · show (d * (a * u + b * w) - b * (c * u + d * w)) / (a * d - b * c) = u
                    rw [div_eq_iff hdet']; ring
                  · show (-c * (a * u + b * w) + a * (c * u + d * w)) / (a * d - b * c) = w
                    rw [div_eq_iff hdet']; ring
                right_inv := fun ⟨u, w⟩ => by
                  rw [hL_eq]; dsimp only
                  refine Prod.ext ?_ ?_
                  · show a * ((d * u - b * w) / (a * d - b * c)) + b * ((-c * u + a * w) / (a * d - b * c)) = u
                    calc a * ((d * u - b * w) / (a * d - b * c)) + b * ((-c * u + a * w) / (a * d - b * c))
                        = (a * (d * u - b * w) + b * (-c * u + a * w)) / (a * d - b * c) := by ring
                      _ = u * (a * d - b * c) / (a * d - b * c) := by ring
                      _ = u := mul_div_cancel_right₀ u hdet'
                  · show c * ((d * u - b * w) / (a * d - b * c)) + d * ((-c * u + a * w) / (a * d - b * c)) = w
                    calc c * ((d * u - b * w) / (a * d - b * c)) + d * ((-c * u + a * w) / (a * d - b * c))
                        = (c * (d * u - b * w) + d * (-c * u + a * w)) / (a * d - b * c) := by ring
                      _ = w * (a * d - b * c) / (a * d - b * c) := by ring
                      _ = w := mul_div_cancel_right₀ w hdet'
                continuous_toFun := L.continuous
                continuous_invFun := by fun_prop }, rfl⟩
    intro t₀ s₀ hs₀
    obtain ⟨e, he⟩ := hcle t₀ s₀ hs₀.le
    have hstr : HasStrictFDerivAt (Winding.tubMap γ) (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t₀, s₀) := by
      rw [he]; exact htub_sm.contDiffAt.hasStrictFDerivAt (by simp)
    let ψ := hstr.localInverse (Winding.tubMap γ) e (t₀, s₀)
    have hgood : ∀ᶠ y in 𝓝 (Winding.tubMap γ (t₀, s₀)),
        Winding.tubMap γ (ψ y) = y ∧ |(ψ y).2| < δ := by
      have himg : ψ (Winding.tubMap γ (t₀, s₀)) = (t₀, s₀) := hstr.localInverse_apply_image
      have hmem0 : |(ψ (Winding.tubMap γ (t₀, s₀))).2| < δ := by rw [himg]; exact hs₀
      have hcont : ContinuousAt ψ (Winding.tubMap γ (t₀, s₀)) := hstr.to_localInverse.differentiableAt.continuousAt
      filter_upwards [hstr.eventually_right_inverse,
        hcont.snd.abs.eventually (isOpen_Iio.mem_nhds hmem0)]
        with y h2 h3
      exact ⟨h2, h3⟩
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := _root_.mem_nhds_iff.mp hgood
    refine ⟨V, ψ, hV_open, hV_mem, fun y hy => ⟨ψ y, ⟨trivial, abs_lt.mp (hV_sub hy).2⟩, (hV_sub hy).1⟩, fun y hy => ?_⟩
    obtain ⟨hrinv, hsb⟩ := hV_sub hy
    refine ⟨?_, hrinv, hsb⟩
    obtain ⟨ey, hey⟩ := hcle (ψ y).1 (ψ y).2 hsb.le
    have hstry : HasStrictFDerivAt (Winding.tubMap γ) (ey : ℝ × ℝ →L[ℝ] ℝ × ℝ) (ψ y) := by
      rw [hey]; exact htub_sm.contDiffAt.hasStrictFDerivAt (by simp)
    have hsm_y : ContDiffAt ℝ ∞ (hstry.localInverse (Winding.tubMap γ) ey (ψ y)) y := by
      have := htub_sm.contDiffAt.to_localInverse hstry.hasFDerivAt (by simp)
      rwa [hrinv] at this
    have hev_eq : ψ =ᶠ[𝓝 y] hstry.localInverse (Winding.tubMap γ) ey (ψ y) := by
      have h1 : ∀ᶠ z in 𝓝 y, Winding.tubMap γ (ψ z) = z := by
        filter_upwards [hV_open.mem_nhds hy] with z hz; exact (hV_sub hz).1
      have h2 : ∀ᶠ z in 𝓝 y, |(ψ z).2| < δ := by
        filter_upwards [hV_open.mem_nhds hy] with z hz; exact (hV_sub hz).2
      have h3 : ∀ᶠ z in 𝓝 y, Winding.tubMap γ (hstry.localInverse (Winding.tubMap γ) ey (ψ y) z) = z := by
        have := hstry.eventually_right_inverse; rwa [hrinv] at this
      have h4 : ∀ᶠ z in 𝓝 y, |(hstry.localInverse (Winding.tubMap γ) ey (ψ y) z).2| < δ := by
        have hcy : ContinuousAt (hstry.localInverse (Winding.tubMap γ) ey (ψ y)) y := by
          have := hstry.to_localInverse.differentiableAt.continuousAt; rwa [hrinv] at this
        have h0 : |(hstry.localInverse (Winding.tubMap γ) ey (ψ y) y).2| < δ := by
          have hi : hstry.localInverse (Winding.tubMap γ) ey (ψ y) (Winding.tubMap γ (ψ y)) = ψ y :=
            hstry.localInverse_apply_image
          rw [hrinv] at hi; rw [hi]; exact hsb
        exact hcy.snd.abs.eventually (isOpen_Iio.mem_nhds h0)
      filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
      have := htinj _ _ _ _ hz2 hz4 (hz1.trans hz3.symm)
      exact Prod.ext this.1 this.2
    exact hsm_y.congr_of_eventuallyEq hev_eq
  let T_tube : Set (ℝ × ℝ) := Winding.tubMap γ '' (univ ×ˢ Ioo (-δ) δ)
  let T_cl : Set (ℝ × ℝ) := Winding.tubMap γ '' (univ ×ˢ Icc (-(9 * δ / 10)) (9 * δ / 10))
  have hTcl_closed : IsClosed T_cl := by
    refine isClosed_iff_clusterPt.mpr fun z hz => ?_
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn htub_sm.continuous.continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (-(9 * δ / 10)) (9 * δ / 10))
    set B : ℝ := |z.1| + max M₀ 0 + 3
    have hsub : T_cl ∩ ball z 1 ⊆ Winding.tubMap γ '' (Icc (-B) B ×ˢ Icc (-(9 * δ / 10)) (9 * δ / 10)) := by
      rintro _ ⟨⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩, hzb⟩
      refine ⟨(t, s), ⟨?_, hs⟩, rfl⟩
      set t' := t - Int.floor t
      have hf : (t', s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(9 * δ / 10)) (9 * δ / 10) :=
        ⟨⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩, hs⟩
      have h1 : (Winding.tubMap γ (t, s)).1 = (Winding.tubMap γ (t', s)).1 + (Int.floor t : ℝ) := by
        have := congrArg Prod.fst (htub_pi t' s (Int.floor t))
        simpa [t', sub_add_cancel] using this
      have h2 : |(Winding.tubMap γ (t, s)).1 - z.1| < 1 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le (Winding.tubMap γ (t, s) - z)) (mem_ball_iff_norm.mp hzb)
      have h3 : |(Winding.tubMap γ (t', s)).1| ≤ max M₀ 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le (Winding.tubMap γ (t', s))) (le_trans (hM₀ _ hf) (le_max_left _ _))
      have hfl : |(Int.floor t : ℝ)| ≤ |z.1| + max M₀ 0 + 1 := by
        rw [show (Int.floor t : ℝ) = ((Winding.tubMap γ (t, s)).1 - z.1) + z.1 - (Winding.tubMap γ (t', s)).1 by linarith]
        have := abs_sub (((Winding.tubMap γ (t, s)).1 - z.1) + z.1) (Winding.tubMap γ (t', s)).1
        have := abs_add_le ((Winding.tubMap γ (t, s)).1 - z.1) z.1
        linarith
      have hfb := abs_le.mp hfl
      exact ⟨by linarith [hf.1.1, hfb.1], by linarith [hf.1.2, hfb.2]⟩
    have hcl_im : IsClosed (Winding.tubMap γ '' (Icc (-B) B ×ˢ Icc (-(9 * δ / 10)) (9 * δ / 10))) :=
      ((isCompact_Icc.prod isCompact_Icc).image htub_sm.continuous).isClosed
    have hmem : z ∈ closure (Winding.tubMap γ '' (Icc (-B) B ×ˢ Icc (-(9 * δ / 10)) (9 * δ / 10))) :=
      closure_mono hsub (by
        rw [Metric.mem_closure_iff]; intro ε hε
        have : (𝓝 z ⊓ Filter.principal T_cl).NeBot := hz
        obtain ⟨y, hyb, hyT⟩ := Filter.nonempty_of_mem (Filter.inter_mem_inf
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := z) (lt_min hε zero_lt_one))) (Filter.mem_principal_self T_cl))
        have hyz : dist y z < min ε 1 := mem_ball.mp hyb
        exact ⟨y, ⟨hyT, mem_ball.mpr (lt_of_lt_of_le hyz (min_le_right _ _))⟩, lt_of_lt_of_le (dist_comm y z ▸ hyz) (min_le_left _ _)⟩)
    rw [hcl_im.closure_eq] at hmem
    rcases hmem with ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
    exact ⟨(t, s), ⟨trivial, hs⟩, rfl⟩
  let sgn : ℝ := if M + 1 ≤ (0, M + 1).2 ∧ (0, M + 1) ∈ Upos then 1 else -1
  have hsgn_cases : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> [left; right] <;> rfl
  let d : ℝ × ℝ → ℝ := fun x =>
    if h : x ∈ T_tube then
      sgn * (GridSmooth.σ0 ((h.choose.2) / (4 * δ)) - 1 / 2)
    else if x ∈ Upos then sgn * (1 / 2) else sgn * (-(1 / 2))
  have hd_tub : ∀ t s : ℝ, |s| < δ → d (Winding.tubMap γ (t, s)) = sgn * (GridSmooth.σ0 (s / (4 * δ)) - 1 / 2) := by
    intro t s hs
    have hmem : Winding.tubMap γ (t, s) ∈ T_tube := ⟨(t, s), ⟨trivial, abs_lt.mp hs⟩, rfl⟩
    simp only [d, dif_pos hmem]
    have hspec := hmem.choose_spec
    have hs_eq := (htinj hmem.choose.1 t hmem.choose.2 s (abs_lt.mpr hspec.1.2) hs hspec.2).2
    rw [hs_eq]
  have hd_per : ∀ q p, d (q + 1, p) = d (q, p) := fun q p => by
    by_cases ht : (q, p) ∈ T_tube
    · rcases ht with ⟨⟨t, s⟩, ⟨_, hs⟩, heq⟩
      have heq' : (q + 1, p) = Winding.tubMap γ (t + 1, s) := by
        have := htub_pi t s 1; push_cast at this; rw [this, heq]; ext <;> simp
      rw [heq', ← heq, hd_tub _ _ (abs_lt.mpr hs), hd_tub _ _ (abs_lt.mpr hs)]
    · have ht' : (q + 1, p) ∉ T_tube := fun ⟨⟨t, s⟩, ⟨_, hs⟩, heq⟩ => ht <| by
        refine ⟨(t - 1, s), ⟨trivial, hs⟩, ?_⟩
        have := htub_pi (t - 1) s 1; push_cast at this; rw [sub_add_cancel] at this
        have h1 : (q + 1, p) = Winding.tubMap γ (t - 1, s) + (1, 0) := by rw [← heq, this]
        exact Prod.ext (by have := congrArg Prod.fst h1; dsimp at this; linarith)
          (by have := congrArg Prod.snd h1; simpa using this.symm)
      have hshift_U : ∀ (U : Set (ℝ × ℝ)), IsOpen U → (U = Upos ∨ U = Uneg) →
          (q, p) ∈ U → (q + 1, p) ∈ U := fun U hUo hU hmem => by
        let hT : Homeomorph (ℝ × ℝ) (ℝ × ℝ) := Homeomorph.addRight (1, 0)
        have hT_r : hT '' range γ = range γ := by
          ext z; constructor
          · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t + 1, by simpa [hT] using hper t⟩
          · rintro ⟨t, rfl⟩; exact ⟨γ (t - 1), ⟨t - 1, rfl⟩, by have := hper (t - 1); rw [sub_add_cancel] at this; exact this.symm⟩
        have hfix : ∀ z : ℝ × ℝ, M + 1 ≤ z.2 → (z ∈ U ↔ z + (1, 0) ∈ U) := fun z hz => by
          have hconn : IsPreconnected ((fun u : ℝ => (z.1 + u, z.2)) '' Icc 0 1) :=
            (convex_Icc 0 1).isPreconnected.image _ ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
          have hsub : (fun u : ℝ => (z.1 + u, z.2)) '' Icc 0 1 ⊆ (range γ)ᶜ := by
            rintro _ ⟨u, _, rfl⟩ ⟨t, ht⟩; linarith [(abs_le.mp (hp_bd t)).2, congrArg Prod.snd ht]
          rcases htop_bot with ⟨hP, _⟩ | ⟨hN, _⟩
          · rcases hU with rfl | rfl
            · exact ⟨fun _ => hP _ (by dsimp; linarith), fun _ => hP _ hz⟩
            · exact ⟨fun h => absurd (hP _ hz) (Set.disjoint_left.mp hdisj.symm h), fun h => absurd (hP _ (by dsimp; linarith)) (Set.disjoint_left.mp hdisj.symm h)⟩
          · rcases hU with rfl | rfl
            · exact ⟨fun h => absurd (hN _ hz) (Set.disjoint_left.mp hdisj h), fun h => absurd (hN _ (by dsimp; linarith)) (Set.disjoint_left.mp hdisj h)⟩
            · exact ⟨fun _ => hN _ (by dsimp; linarith), fun _ => hN _ hz⟩
        have hz0 : (0, M + 1) ∉ range γ := fun ⟨t, ht⟩ => by linarith [(abs_le.mp (hp_bd t)).2, congrArg Prod.snd ht]
        have hT_U : hT '' U = U := by
          have hU_eq : ∃ u, U = connectedComponentIn (range γ)ᶜ u ∧ u ∉ range γ ∧ u + (1, 0) ∈ U := by
            have hcomp : ∀ u ∈ U, U = connectedComponentIn (range γ)ᶜ u := fun u hu => by
              have hUconn : IsPreconnected U := by rcases hU with rfl | rfl; exact hUp_conn.isPreconnected; exact hUn_conn.isPreconnected
              have hUsub : U ⊆ (range γ)ᶜ := by rw [← hcover]; rcases hU with rfl | rfl; exact subset_union_left; exact subset_union_right
              refine Subset.antisymm (hUconn.subset_connectedComponentIn hu hUsub) fun y hy => ?_
              have hys : y ∈ (range γ)ᶜ := connectedComponentIn_subset _ _ hy
              rw [← hcover] at hys
              rcases hU with rfl | rfl
              · rcases hys with hyP | hyN
                · exact hyP
                · exfalso
                  let Ssub : Set ((range γ)ᶜ : Set (ℝ × ℝ)) := {w | w.1 ∈ U}
                  have hcl : IsClopen Ssub :=
                    ⟨isOpen_compl_iff.mp (by
                        have heq : Ssubᶜ = {w | w.1 ∈ Uneg} := by
                          ext ⟨w, hw⟩; rw [← hcover] at hw; constructor
                          · intro h; rcases hw with hP | hN; exact absurd hP h; exact hN
                          · intro h; exact Set.disjoint_left.mp hdisj.symm h
                        rw [heq]; exact hUn_open.preimage continuous_subtype_val),
                     hUp_open.preimage continuous_subtype_val⟩
                  have hsubC : connectedComponentIn (range γ)ᶜ u ⊆ U := fun w hw => by
                    have h1 : (⟨w, connectedComponentIn_subset _ _ hw⟩ : ((range γ)ᶜ : Set (ℝ × ℝ))) ∈
                        connectedComponent (⟨u, hUsub hu⟩ : ((range γ)ᶜ : Set (ℝ × ℝ))) := by
                      rw [connectedComponentIn_eq_image] at hw; rcases hw with ⟨z, hz, rfl⟩; exact hz
                    exact (isPreconnected_connectedComponent.subset_isClopen hcl ⟨⟨u, hUsub hu⟩, mem_connectedComponent, hu⟩) h1
                  exact Set.disjoint_left.mp hdisj (hsubC hy) hyN
              · rcases hys with hyP | hyN
                · exfalso
                  let Ssub : Set ((range γ)ᶜ : Set (ℝ × ℝ)) := {w | w.1 ∈ U}
                  have hcl : IsClopen Ssub :=
                    ⟨isOpen_compl_iff.mp (by
                        have heq : Ssubᶜ = {w | w.1 ∈ Upos} := by
                          ext ⟨w, hw⟩; rw [← hcover] at hw; constructor
                          · intro h; rcases hw with hP | hN; exact hP; exact absurd hN h
                          · intro h; exact Set.disjoint_left.mp hdisj h
                        rw [heq]; exact hUp_open.preimage continuous_subtype_val),
                     hUn_open.preimage continuous_subtype_val⟩
                  have hsubC : connectedComponentIn (range γ)ᶜ u ⊆ U := fun w hw => by
                    have h1 : (⟨w, connectedComponentIn_subset _ _ hw⟩ : ((range γ)ᶜ : Set (ℝ × ℝ))) ∈
                        connectedComponent (⟨u, hUsub hu⟩ : ((range γ)ᶜ : Set (ℝ × ℝ))) := by
                      rw [connectedComponentIn_eq_image] at hw; rcases hw with ⟨z, hz, rfl⟩; exact hz
                    exact (isPreconnected_connectedComponent.subset_isClopen hcl ⟨⟨u, hUsub hu⟩, mem_connectedComponent, hu⟩) h1
                  exact Set.disjoint_left.mp hdisj.symm (hsubC hy) hyP
                · exact hyN
            rcases htop_bot with ⟨hP, hN⟩ | ⟨hN, hP⟩
            · rcases hU with rfl | rfl
              · exact ⟨(0, M + 1), hcomp _ (hP (0, M + 1) le_rfl), hz0, by simpa using hP (1, M + 1) le_rfl⟩
              · exact ⟨(0, -(M + 1)), hcomp _ (hN (0, -(M + 1)) le_rfl),
                  fun ⟨t, ht⟩ => by linarith [(abs_le.mp (hp_bd t)).1, congrArg Prod.snd ht], by simpa using hN (1, -(M + 1)) le_rfl⟩
            · rcases hU with rfl | rfl
              · exact ⟨(0, -(M + 1)), hcomp _ (hP (0, -(M + 1)) le_rfl),
                  fun ⟨t, ht⟩ => by linarith [(abs_le.mp (hp_bd t)).1, congrArg Prod.snd ht], by simpa using hP (1, -(M + 1)) le_rfl⟩
              · exact ⟨(0, M + 1), hcomp _ (hN (0, M + 1) le_rfl), hz0, by simpa using hN (1, M + 1) le_rfl⟩
          obtain ⟨u, hUu, huc, hTu_in⟩ := hU_eq
          have h1 := hT.image_connectedComponentIn (s := (range γ)ᶜ) (x := u) huc
          rw [Set.image_compl_eq hT.bijective, hT_r, ← hUu] at h1
          rw [h1, hUu]; exact (connectedComponentIn_eq (show hT u ∈ connectedComponentIn (range γ)ᶜ u from hUu ▸ hTu_in)).symm
        rw [← hT_U]; exact ⟨(q, p), hmem, Prod.ext rfl (add_zero p)⟩
      simp only [d, dif_neg ht, dif_neg ht']
      have hqp_c : (q, p) ∈ (range γ)ᶜ := fun ⟨t, h⟩ => ht ⟨(t, 0), ⟨trivial, by linarith, hδ_pos⟩, by simpa [Winding.tubMap] using h⟩
      rw [← hcover] at hqp_c
      rcases hqp_c with hP | hN
      · rw [if_pos hP, if_pos (hshift_U Upos hUp_open (Or.inl rfl) hP)]
      · have hnotP : (q, p) ∉ Upos := Set.disjoint_left.mp hdisj.symm hN
        have hN' := hshift_U Uneg hUn_open (Or.inr rfl) hN
        have hnotP' : (q + 1, p) ∉ Upos := Set.disjoint_left.mp hdisj.symm hN'
        rw [if_neg hnotP, if_neg hnotP']
  have hd_sm : ContDiff ℝ ∞ d := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ T_cl
    · rcases hx with ⟨⟨t₀, s₀⟩, ⟨_, hs₀⟩, rfl⟩
      have hs₀_lt : |s₀| < δ := abs_lt.mpr ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
      obtain ⟨V, ψ, hVo, hVm, hV_sub, hV_ok⟩ := htub_inv t₀ s₀ hs₀_lt
      have hev : d =ᶠ[𝓝 (Winding.tubMap γ (t₀, s₀))] fun y => sgn * (GridSmooth.σ0 ((ψ y).2 / (4 * δ)) - 1 / 2) := by
        filter_upwards [hVo.mem_nhds hVm] with y hy
        have ⟨_, hinv, hsb⟩ := hV_ok y hy
        have hd_y := hd_tub (ψ y).1 (ψ y).2 hsb
        rwa [hinv] at hd_y
      exact (contDiffAt_const.mul ((GridSmooth.σ0_contDiff.contDiffAt.comp _ ((hV_ok _ hVm).1.snd.div_const (4 * δ))).sub contDiffAt_const)).congr_of_eventuallyEq hev
    · have hxc : x ∈ (range γ)ᶜ := fun ⟨t, h⟩ => hx ⟨(t, 0), ⟨trivial, by linarith, by linarith⟩, by simpa [Winding.tubMap] using h⟩
      rw [← hcover] at hxc
      have hd_const_U : ∀ y, y ∉ T_cl → (y ∈ Upos → d y = sgn * (1 / 2)) ∧ (y ∈ Uneg → d y = sgn * (-(1 / 2))) := by
        intro y hy
        by_cases hyt : y ∈ T_tube
        · rcases hyt with ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
          have hout : s < -(9 * δ / 10) ∨ 9 * δ / 10 < s := by
            by_contra hn; push Not at hn; exact hy ⟨(t, s), ⟨trivial, hn⟩, rfl⟩
          rw [hd_tub t s (abs_lt.mpr hs)]
          constructor
          · intro hP
            rcases hout with hlo | hhi
            · exfalso; exact Set.disjoint_left.mp hdisj hP (hCm_sub ⟨(t, s), ⟨trivial, hs.1, by linarith⟩, rfl⟩)
            · rw [GridSmooth.σ0_one (by rw [le_div_iff₀ (by linarith)]; linarith)]; ring
          · intro hN
            rcases hout with hlo | hhi
            · rw [GridSmooth.σ0_zero (by rw [div_le_iff₀ (by linarith)]; linarith)]; ring
            · exfalso; exact Set.disjoint_left.mp hdisj (hCp_sub ⟨(t, s), ⟨trivial, by linarith, hs.2⟩, rfl⟩) hN
        · refine ⟨fun hP => by simp [d, dif_neg hyt, if_pos hP],
            fun hN => by simp [d, dif_neg hyt, if_neg (Set.disjoint_left.mp hdisj.symm hN)]⟩
      rcases hxc with hP | hN
      · refine contDiffAt_const (c := sgn * (1 / 2)) |>.congr_of_eventuallyEq ?_
        filter_upwards [(hUp_open.sdiff hTcl_closed).mem_nhds ⟨hP, hx⟩] with y hy
        exact (hd_const_U y hy.2).1 hy.1
      · refine contDiffAt_const (c := sgn * (-(1 / 2))) |>.congr_of_eventuallyEq ?_
        filter_upwards [(hUn_open.sdiff hTcl_closed).mem_nhds ⟨hN, hx⟩] with y hy
        exact (hd_const_U y hy.2).2 hy.1
  have hd_zero_iff : ∀ x : ℝ × ℝ, d x = 0 ↔ x ∈ range γ := by
    intro x; constructor
    · intro hd0
      by_cases hx : x ∈ T_tube
      · rcases hx with ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
        rw [hd_tub t s (abs_lt.mpr hs)] at hd0
        have hσ : GridSmooth.σ0 (s / (4 * δ)) = 1 / 2 := by
          rcases hsgn_cases with h | h <;> rw [h] at hd0 <;> linarith
        have hs0 : s = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := GridSmooth.σ0_strictMono_Ioo (a := max (s / (4 * δ)) (-1 / 5)) (b := 0)
              (le_max_right _ _) (by norm_num) (max_lt (div_neg_of_neg_of_pos hlt (by linarith)) (by norm_num))
            rw [GridSmooth.σ0_val_zero] at h1
            have : GridSmooth.σ0 (s / (4 * δ)) ≤ GridSmooth.σ0 (max (s / (4 * δ)) (-1 / 5)) := by
              by_cases hc : s / (4 * δ) ≤ -1 / 5
              · rw [GridSmooth.σ0_zero hc]; exact GridSmooth.σ0_nonneg _
              · rw [max_eq_left (le_of_not_ge hc)]
            linarith
          · have h1 := GridSmooth.σ0_strictMono_Ioo (a := 0) (b := min (s / (4 * δ)) (1 / 5))
              (by norm_num) (min_le_right _ _) (lt_min (div_pos hgt (by linarith)) (by norm_num))
            rw [GridSmooth.σ0_val_zero] at h1
            have : GridSmooth.σ0 (min (s / (4 * δ)) (1 / 5)) ≤ GridSmooth.σ0 (s / (4 * δ)) := by
              by_cases hc : 1 / 5 ≤ s / (4 * δ)
              · rw [GridSmooth.σ0_one hc]; exact GridSmooth.σ0_le_one _
              · rw [min_eq_left (le_of_not_ge hc)]
            linarith
        exact ⟨t, by simp [Winding.tubMap, hs0]⟩
      · simp only [d, dif_neg hx] at hd0
        exfalso; rcases hsgn_cases with h | h <;> split_ifs at hd0 <;> rw [h] at hd0 <;> norm_num at hd0
    · rintro ⟨t, rfl⟩
      have h0 := hd_tub t 0 (by simpa using hδ_pos)
      simpa [Winding.tubMap, GridSmooth.σ0_val_zero] using h0
  have hnorm_bd : True := trivial
  have hnv_c : Continuous (Winding.normVec γ) :=
    (((hsm.snd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.neg).prodMk
      (((hsm.fst.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)
  obtain ⟨Mv0, hMv0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hnv_c.continuousOn
  set Mv : ℝ := max Mv0 0 + 1
  set R₀ : ℝ := M + Mv * δ + 2
  have hR₀_pos : 0 < R₀ := by positivity
  have hT_bd : ∀ x ∈ T_tube, |x.2| < R₀ := by
    rintro _ ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
    set t' := t - Int.floor t
    have hf : t' ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    have hn_eq : (Winding.normVec γ t).2 = (Winding.normVec γ t').2 := by
      have h1 := congrArg Prod.snd (htub_pi t' 1 (Int.floor t))
      have h0 := congrArg Prod.snd (htub_pi t' 0 (Int.floor t))
      rw [show t' + (Int.floor t : ℝ) = t from sub_add_cancel t _] at h1 h0
      simp only [Winding.tubMap, Prod.snd_add, Prod.smul_snd, smul_eq_mul, one_mul, zero_mul, add_zero] at h1 h0
      have : (γ t).2 + (Winding.normVec γ t).2 - (γ t).2 = (γ t').2 + (Winding.normVec γ t').2 - (γ t').2 := by
        rw [h1, h0]
      simpa only [add_sub_cancel_left] using this
    have hn_bd : |(Winding.normVec γ t).2| ≤ Mv := by
      rw [hn_eq]
      exact le_trans (by simpa [Real.norm_eq_abs, Winding.normVec] using norm_snd_le (Winding.normVec γ t'))
        (le_trans (hMv0 t' hf) (by linarith [le_max_left Mv0 0]))
    have hs_abs : |s| < δ := abs_lt.mpr hs
    have hmul : |s * (Winding.normVec γ t).2| ≤ Mv * δ := by
      rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (Winding.normVec γ t).2]
    dsimp [Winding.tubMap]
    have := abs_add_le (γ t).2 (s * (Winding.normVec γ t).2)
    linarith [hp_bd t]
  have hd_top : ∀ x : ℝ × ℝ, R₀ ≤ x.2 → d x = 1 / 2 := fun x hx => by
    have hMv_pos : 0 < Mv := by positivity
    have hnt : x ∉ T_tube := fun h => by linarith [(abs_lt.mp (hT_bd x h)).2]
    simp only [d, dif_neg hnt, sgn]
    rcases htop_bot with ⟨hP, _⟩ | ⟨hN, _⟩
    · have h0P : (0, M + 1) ∈ Upos := hP (0, M + 1) le_rfl
      have hxP : x ∈ Upos := hP x (by dsimp [R₀] at hx; nlinarith [hMv_pos, hδ_pos])
      simp [h0P, hxP]
    · have h0N : (0, M + 1) ∈ Uneg := hN (0, M + 1) le_rfl
      have h0nP : (0, M + 1) ∉ Upos := Set.disjoint_left.mp hdisj.symm h0N
      have hxN : x ∈ Uneg := hN x (by dsimp [R₀] at hx; nlinarith [hMv_pos, hδ_pos])
      have hxnP : x ∉ Upos := Set.disjoint_left.mp hdisj.symm hxN
      simp [h0nP, hxnP]
  have hd_bot : ∀ x : ℝ × ℝ, x.2 ≤ -R₀ → d x = -(1 / 2) := fun x hx => by
    have hMv_pos : 0 < Mv := by positivity
    have hnt : x ∉ T_tube := fun h => by linarith [(abs_lt.mp (hT_bd x h)).1]
    simp only [d, dif_neg hnt, sgn]
    rcases htop_bot with ⟨hP, hN⟩ | ⟨hN, hP⟩
    · have h0P : (0, M + 1) ∈ Upos := hP (0, M + 1) le_rfl
      have hxN : x ∈ Uneg := hN x (by dsimp [R₀] at hx; nlinarith [hMv_pos, hδ_pos])
      have hxnP : x ∉ Upos := Set.disjoint_left.mp hdisj.symm hxN
      simp [h0P, hxnP]
    · have h0N : (0, M + 1) ∈ Uneg := hN (0, M + 1) le_rfl
      have h0nP : (0, M + 1) ∉ Upos := Set.disjoint_left.mp hdisj.symm h0N
      have hxP : x ∈ Upos := hP x (by dsimp [R₀] at hx; nlinarith [hMv_pos, hδ_pos])
      simp [h0nP, hxP]
  have hd_bd : ∀ x : ℝ × ℝ, -1 / 2 ≤ d x ∧ d x ≤ 1 / 2 := fun x => by
    by_cases hx : x ∈ T_tube
    · rcases hx with ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
      rw [hd_tub t s (abs_lt.mpr hs)]
      rcases hsgn_cases with h | h <;> rw [h] <;> constructor <;>
        linarith [GridSmooth.σ0_nonneg (s / (4 * δ)), GridSmooth.σ0_le_one (s / (4 * δ))]
    · simp only [d, dif_neg hx]
      rcases hsgn_cases with h | h <;> split_ifs <;> rw [h] <;> constructor <;> norm_num
  have hd_grad_ne : ∀ x : ℝ × ℝ, |d x| ≤ 1 / 4 → Moser.px d x ≠ 0 ∨ Moser.py d x ≠ 0 := by
    intro x hdx
    have hxT : x ∈ T_tube := by
      by_contra hnt; simp only [d, dif_neg hnt] at hdx
      rcases hsgn_cases with h | h <;> split_ifs at hdx <;> rw [h] at hdx <;> norm_num at hdx
    rcases hxT with ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
    rw [hd_tub t s (abs_lt.mpr hs)] at hdx
    have hσ_b : 1 / 4 ≤ GridSmooth.σ0 (s / (4 * δ)) ∧ GridSmooth.σ0 (s / (4 * δ)) ≤ 3 / 4 := by
      rcases hsgn_cases with h | h <;> rw [h] at hdx <;> exact ⟨by linarith [(abs_le.mp hdx).1, (abs_le.mp hdx).2], by linarith [(abs_le.mp hdx).1, (abs_le.mp hdx).2]⟩
    have hs_in : -1 / 5 < s / (4 * δ) ∧ s / (4 * δ) < 1 / 5 := by
      constructor
      · by_contra hle; push Not at hle; linarith [GridSmooth.σ0_zero hle]
      · by_contra hle; push Not at hle; linarith [GridSmooth.σ0_one hle]
    have hd_s : HasDerivAt (fun u => d (Winding.tubMap γ (t, u)))
        (sgn * (deriv GridSmooth.σ0 (s / (4 * δ)) / (4 * δ))) s := by
      have hev : (fun u => d (Winding.tubMap γ (t, u))) =ᶠ[𝓝 s] fun u => sgn * (GridSmooth.σ0 (u / (4 * δ)) - 1 / 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu; exact hd_tub t u (abs_lt.mpr hu)
      have h1 := ((GridSmooth.σ0_contDiff.differentiable (by simp) (s / (4 * δ))).hasDerivAt.comp s ((hasDerivAt_id s).div_const (4 * δ))).sub_const (1 / 2) |>.const_mul sgn
      change HasDerivAt (fun u => sgn * (GridSmooth.σ0 (u / (4 * δ)) - 1 / 2)) _ s at h1
      exact (h1.congr_of_eventuallyEq hev).congr_deriv (by ring)
    have hne : sgn * (deriv GridSmooth.σ0 (s / (4 * δ)) / (4 * δ)) ≠ 0 := by
      have hdp := GridSmooth.σ0_deriv_pos hs_in.1 hs_in.2
      have hsg : sgn ≠ 0 := by rcases hsgn_cases with h | h <;> rw [h] <;> norm_num
      exact mul_ne_zero hsg (ne_of_gt (div_pos hdp (by linarith)))
    have hcomp : HasDerivAt (fun u => d (Winding.tubMap γ (t, u)))
        (fderiv ℝ d (Winding.tubMap γ (t, s)) (Winding.normVec γ t)) s := by
      have h1 := (hd_sm.differentiable (by simp) (Winding.tubMap γ (t, s))).hasFDerivAt
      have h2 : HasDerivAt (fun u : ℝ => γ t + u • Winding.normVec γ t) (Winding.normVec γ t) s := by
        simpa using (hasDerivAt_id s).smul_const (Winding.normVec γ t) |>.const_add (γ t)
      exact h1.comp_hasDerivAt s h2
    have hfd_ne : fderiv ℝ d (Winding.tubMap γ (t, s)) ≠ 0 := fun h0 => by
      have he := hd_s.unique hcomp; rw [h0, ContinuousLinearMap.zero_apply] at he; exact hne he
    by_contra hboth; push Not at hboth
    apply hfd_ne; apply ContinuousLinearMap.ext; intro w; rw [Moser.fderiv_pair_apply _ w, hboth.1, hboth.2]; simp
  have hd_grad_per : ∀ q p, Moser.px d (q + 1, p) = Moser.px d (q, p) ∧ Moser.py d (q + 1, p) = Moser.py d (q, p) := fun q p => by
    have heq : (fun x : ℝ × ℝ => d (x.1 + 1, x.2)) = d := funext fun ⟨u, v⟩ => hd_per u v
    have hd := (hd_sm.differentiable (by simp) (q + 1, p)).hasFDerivAt.comp (q, p)
      (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add_const (1 : ℝ)).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
    have hf := hd.fderiv
    change fderiv ℝ (fun x : ℝ × ℝ => d (x.1 + 1, x.2)) (q, p) = _ at hf
    rw [heq] at hf
    exact ⟨by simpa [Moser.px, ContinuousLinearMap.comp_apply] using congrArg (fun L => L (1, 0)) hf.symm,
           by simpa [Moser.py, ContinuousLinearMap.comp_apply] using congrArg (fun L => L (0, 1)) hf.symm⟩
  have hd_grad_zero : ∀ q p, R₀ ≤ |p| → Moser.px d (q, p) = 0 ∧ Moser.py d (q, p) = 0 := fun q p hp => by
    have hpx0 : Moser.px d (q, p) = 0 := by
      rcases le_abs.mp hp with hpos | hneg
      · have heq : (fun u => d (u, p)) = fun _ => 1 / 2 := funext fun u => hd_top (u, p) hpos
        exact (Moser.hasDerivAt_px hd_sm q p).unique (by rw [heq]; exact hasDerivAt_const q _)
      · have heq : (fun u => d (u, p)) = fun _ => -(1 / 2) := funext fun u => hd_bot (u, p) (by linarith)
        exact (Moser.hasDerivAt_px hd_sm q p).unique (by rw [heq]; exact hasDerivAt_const q _)
    have hpy0 : Moser.py d (q, p) = 0 := by
      rcases le_abs.mp hp with hpos | hneg
      · exact (IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun s => by
          rw [hd_top (q, p) hpos]; exact (hd_bd (q, s)).2) (Moser.hasDerivAt_py hd_sm q p))
      · exact (IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun s => by
          rw [hd_bot (q, p) (by linarith)]; linarith [(hd_bd (q, s)).1]) (Moser.hasDerivAt_py hd_sm q p))
    exact ⟨hpx0, hpy0⟩
  let box : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-R₀) R₀
  have hbox_c : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let S_mid : Set (ℝ × ℝ) := box ∩ {x | |d x| ≤ 1 / 4}
  have hSmid_c : IsCompact S_mid := hbox_c.inter_right (isClosed_le hd_sm.continuous.abs continuous_const)
  have hSmid_ne : S_mid.Nonempty := by
    refine ⟨((γ 0).1 - Int.floor (γ 0).1, (γ 0).2), ⟨⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (γ 0).1]⟩,
      abs_le.mp (le_trans (hp_bd 0) (by linarith [show 0 ≤ Mv * δ by positivity]))⟩, ?_⟩
    have hd1 : d ((γ 0).1 - Int.floor (γ 0).1, (γ 0).2) = d (γ 0) := by
      have hpi_d : ∀ q p (k : ℤ), d (q + k, p) = d (q, p) := fun q p k => by
        induction k using Int.induction_on with
        | zero => simp
        | succ m ih => rw [show q + ↑(m + 1 : ℤ) = (q + ↑(m : ℤ)) + 1 by push_cast; ring, hd_per, ih]
        | pred m ih =>
          have hp := hd_per (q + ↑(-(m : ℤ) - 1)) p
          rw [show q + ↑(-(m : ℤ) - 1) + 1 = q + ↑(-(m : ℤ)) by push_cast; ring] at hp
          exact hp.symm.trans ih
      simpa [sub_add_cancel] using (hpi_d ((γ 0).1 - Int.floor (γ 0).1) (γ 0).2 (Int.floor (γ 0).1)).symm
    change |d ((γ 0).1 - Int.floor (γ 0).1, (γ 0).2)| ≤ 1 / 4
    rw [show |d ((γ 0).1 - Int.floor (γ 0).1, (γ 0).2)| = |d (γ 0)| by rw [hd1],
        (hd_zero_iff (γ 0)).mpr ⟨0, rfl⟩]; norm_num
  have hpx_c : Continuous (Moser.px d) := (Moser.px_contDiff hd_sm).continuous
  have hpy_c : Continuous (Moser.py d) := (Moser.py_contDiff hd_sm).continuous
  have hgrad_max_c : Continuous (fun x => max |Moser.px d x| |Moser.py d x|) := hpx_c.abs.max hpy_c.abs
  obtain ⟨x_min, hx_min_m, hx_min⟩ := hSmid_c.exists_isMinOn hSmid_ne hgrad_max_c.continuousOn
  set c₀ : ℝ := max |Moser.px d x_min| |Moser.py d x_min|
  have hc₀_pos : 0 < c₀ := by
    rcases hd_grad_ne x_min hx_min_m.2 with h | h
    · exact lt_of_lt_of_le (abs_pos.mpr h) (le_max_left _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr h) (le_max_right _ _)
  have hc₀_all : ∀ x : ℝ × ℝ, |d x| ≤ 1 / 4 → c₀ ≤ max |Moser.px d x| |Moser.py d x| := fun x hdx => by
    have hp_in : |x.2| ≤ R₀ := by
      by_contra hgt; push Not at hgt
      rcases le_abs.mp hgt.le with hpos | hneg
      · rw [hd_top x hpos] at hdx; norm_num at hdx
      · rw [hd_bot x (by linarith)] at hdx; norm_num at hdx
    have hpi_d : ∀ q p (k : ℤ), d (q + k, p) = d (q, p) := fun q p k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih => rw [show q + ↑(m + 1 : ℤ) = (q + ↑(m : ℤ)) + 1 by push_cast; ring, hd_per, ih]
      | pred m ih =>
        have hp := hd_per (q + ↑(-(m : ℤ) - 1)) p
        rw [show q + ↑(-(m : ℤ) - 1) + 1 = q + ↑(-(m : ℤ)) by push_cast; ring] at hp
        exact hp.symm.trans ih
    have hpi_g : ∀ q p (k : ℤ), Moser.px d (q + k, p) = Moser.px d (q, p) ∧ Moser.py d (q + k, p) = Moser.py d (q, p) := fun q p k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show q + ↑(m + 1 : ℤ) = (q + ↑(m : ℤ)) + 1 by push_cast; ring]
        exact ⟨(hd_grad_per _ _).1.trans ih.1, (hd_grad_per _ _).2.trans ih.2⟩
      | pred m ih =>
        have hp := hd_grad_per (q + ↑(-(m : ℤ) - 1)) p
        rw [show q + ↑(-(m : ℤ) - 1) + 1 = q + ↑(-(m : ℤ)) by push_cast; ring] at hp
        exact ⟨hp.1.symm.trans ih.1, hp.2.symm.trans ih.2⟩
    set x' : ℝ × ℝ := (x.1 - Int.floor x.1, x.2)
    have hx'_eq_d : d x' = d x := by simpa [x', sub_add_cancel] using (hpi_d (x.1 - Int.floor x.1) x.2 (Int.floor x.1)).symm
    have hx'_eq_g := hpi_g (x.1 - Int.floor x.1) x.2 (Int.floor x.1)
    rw [sub_add_cancel] at hx'_eq_g
    have hxm : x' ∈ S_mid := ⟨⟨⟨sub_nonneg.mpr (Int.floor_le x.1), by linarith [Int.lt_floor_add_one x.1]⟩, abs_le.mp hp_in⟩,
      by change |d x'| ≤ 1 / 4; rwa [hx'_eq_d]⟩
    have := hx_min hxm
    change c₀ ≤ max |Moser.px d x| |Moser.py d x|
    have hgx : Moser.px d x = Moser.px d x' := hx'_eq_g.1
    have hgy : Moser.py d x = Moser.py d x' := hx'_eq_g.2
    rwa [hgx, hgy]
  obtain ⟨C₁0, hC₁0⟩ := hbox_c.exists_bound_of_continuousOn hgrad_max_c.continuousOn
  set C₁ : ℝ := max C₁0 0 + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₁_all : ∀ x : ℝ × ℝ, |Moser.px d x| ≤ C₁ ∧ |Moser.py d x| ≤ C₁ := fun x => by
    by_cases hp : R₀ ≤ |x.2|
    · have hz := hd_grad_zero x.1 x.2 hp; rw [hz.1, hz.2]; exact ⟨by simp [hC₁_pos.le], by simp [hC₁_pos.le]⟩
    · have hpi_g : ∀ q p (k : ℤ), Moser.px d (q + k, p) = Moser.px d (q, p) ∧ Moser.py d (q + k, p) = Moser.py d (q, p) := fun q p k => by
        induction k using Int.induction_on with
        | zero => simp
        | succ m ih =>
          rw [show q + ↑(m + 1 : ℤ) = (q + ↑(m : ℤ)) + 1 by push_cast; ring]
          exact ⟨(hd_grad_per _ _).1.trans ih.1, (hd_grad_per _ _).2.trans ih.2⟩
        | pred m ih =>
          have hp := hd_grad_per (q + ↑(-(m : ℤ) - 1)) p
          rw [show q + ↑(-(m : ℤ) - 1) + 1 = q + ↑(-(m : ℤ)) by push_cast; ring] at hp
          exact ⟨hp.1.symm.trans ih.1, hp.2.symm.trans ih.2⟩
      set x' : ℝ × ℝ := (x.1 - Int.floor x.1, x.2)
      have hx'_g := hpi_g (x.1 - Int.floor x.1) x.2 (Int.floor x.1); rw [sub_add_cancel] at hx'_g
      have hb := hC₁0 x' ⟨⟨sub_nonneg.mpr (Int.floor_le x.1), by linarith [Int.lt_floor_add_one x.1]⟩, abs_le.mp (le_of_not_ge hp)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))] at hb
      have hgx : Moser.px d x = Moser.px d x' := hx'_g.1
      have hgy : Moser.py d x = Moser.py d x' := hx'_g.2
      rw [hgx, hgy]
      exact ⟨le_trans (le_max_left _ _) (le_trans hb (by linarith [le_max_left C₁0 0])),
             le_trans (le_max_right _ _) (le_trans hb (by linarith [le_max_left C₁0 0]))⟩
  have hbox2_uc : UniformContinuousOn (fun x => (Moser.px d x, Moser.py d x)) (Icc (-1 : ℝ) 2 ×ˢ Icc (-(R₀ + 1)) (R₀ + 1)) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hpx_c.prodMk hpy_c).continuousOn
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.uniformContinuousOn_iff.mp hbox2_uc (c₀ / 2) (by positivity)
  set η : ℝ := min η₀ (1 / 2)
  have hη_pos : 0 < η := by positivity
  have hgrad_uc : ∀ x y : ℝ × ℝ, ‖x - y‖ < η → |Moser.px d x - Moser.px d y| ≤ c₀ / 2 ∧ |Moser.py d x - Moser.py d y| ≤ c₀ / 2 := by
    intro x y hxy
    have hx_d : |x.1 - y.1| < 1 / 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le (x - y)) (lt_of_lt_of_le hxy (min_le_right _ _))
    have hy_d : |x.2 - y.2| < 1 / 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le (x - y)) (lt_of_lt_of_le hxy (min_le_right _ _))
    by_cases hp : R₀ + 1 ≤ |x.2|
    · have hp_y : R₀ ≤ |y.2| := by have := abs_sub_abs_le_abs_sub x.2 y.2; linarith
      have hx0 := hd_grad_zero x.1 x.2 (by linarith)
      have hy0 := hd_grad_zero y.1 y.2 hp_y
      rw [hx0.1, hx0.2, hy0.1, hy0.2]; exact ⟨by simp; positivity, by simp; positivity⟩
    · by_cases hp' : R₀ + 1 ≤ |y.2|
      · have hp_x : R₀ ≤ |x.2| := by have := abs_sub_abs_le_abs_sub y.2 x.2; rw [abs_sub_comm] at this; linarith
        have hx0 := hd_grad_zero x.1 x.2 hp_x
        have hy0 := hd_grad_zero y.1 y.2 (by linarith)
        rw [hx0.1, hx0.2, hy0.1, hy0.2]; exact ⟨by simp; positivity, by simp; positivity⟩
      · have hpi_g : ∀ q p (k : ℤ), Moser.px d (q + k, p) = Moser.px d (q, p) ∧ Moser.py d (q + k, p) = Moser.py d (q, p) := fun q p k => by
          induction k using Int.induction_on with
          | zero => simp
          | succ m ih =>
            rw [show q + ↑(m + 1 : ℤ) = (q + ↑(m : ℤ)) + 1 by push_cast; ring]
            exact ⟨(hd_grad_per _ _).1.trans ih.1, (hd_grad_per _ _).2.trans ih.2⟩
          | pred m ih =>
            have hp := hd_grad_per (q + ↑(-(m : ℤ) - 1)) p
            rw [show q + ↑(-(m : ℤ) - 1) + 1 = q + ↑(-(m : ℤ)) by push_cast; ring] at hp
            exact ⟨hp.1.symm.trans ih.1, hp.2.symm.trans ih.2⟩
        set k := Int.floor x.1
        set x' : ℝ × ℝ := (x.1 - k, x.2)
        set y' : ℝ × ℝ := (y.1 - k, y.2)
        have hxm : x' ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (-(R₀ + 1)) (R₀ + 1) :=
          ⟨⟨by linarith [Int.floor_le x.1], by linarith [Int.lt_floor_add_one x.1]⟩, abs_le.mp (le_of_not_ge hp)⟩
        have hym : y' ∈ Icc (-1 : ℝ) 2 ×ˢ Icc (-(R₀ + 1)) (R₀ + 1) :=
          ⟨⟨by linarith [Int.floor_le x.1, (abs_lt.mp hx_d).2], by linarith [Int.lt_floor_add_one x.1, (abs_lt.mp hx_d).1]⟩, abs_le.mp (le_of_not_ge hp')⟩
        have hdist : dist x' y' < η₀ := by
          rw [dist_eq_norm, show x' - y' = x - y by ext <;> simp [x', y']]
          exact lt_of_lt_of_le hxy (min_le_left _ _)
        have hres := hη₀ x' hxm y' hym hdist
        rw [dist_eq_norm] at hres
        have hgx := hpi_g x'.1 x'.2 k; simp only [x', sub_add_cancel] at hgx
        have hgy := hpi_g y'.1 y'.2 k; simp only [y', sub_add_cancel] at hgy
        change |Moser.px d x - Moser.px d y| ≤ c₀ / 2 ∧ |Moser.py d x - Moser.py d y| ≤ c₀ / 2
        have gx1 : Moser.px d x = Moser.px d x' := hgx.1
        have gx2 : Moser.py d x = Moser.py d x' := hgx.2
        have gy1 : Moser.px d y = Moser.px d y' := hgy.1
        have gy2 : Moser.py d y = Moser.py d y' := hgy.2
        rw [gx1, gx2, gy1, gy2]
        exact ⟨le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le _) hres.le,
               le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le _) hres.le⟩
  have hd_lip : ∀ x y : ℝ × ℝ, |d x - d y| ≤ 2 * C₁ * ‖x - y‖ := fun x y => by
    have h1 : |d x - d (y.1, x.2)| ≤ C₁ * |x.1 - y.1| := by
      have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun u => d (u, x.2)) (s := Set.uIcc y.1 x.1)
        (fun u _ => (Moser.hasDerivAt_px hd_sm u x.2).differentiableAt)
        (fun u _ => by rw [(Moser.hasDerivAt_px hd_sm u x.2).deriv, Real.norm_eq_abs]; exact (hC₁_all (u, x.2)).1)
        (convex_uIcc y.1 x.1) Set.left_mem_uIcc Set.right_mem_uIcc
      simpa [Real.norm_eq_abs] using this
    have h2 : |d (y.1, x.2) - d y| ≤ C₁ * |x.2 - y.2| := by
      have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun v => d (y.1, v)) (s := Set.uIcc y.2 x.2)
        (fun v _ => (Moser.hasDerivAt_py hd_sm y.1 v).differentiableAt)
        (fun v _ => by rw [(Moser.hasDerivAt_py hd_sm y.1 v).deriv, Real.norm_eq_abs]; exact (hC₁_all (y.1, v)).2)
        (convex_uIcc y.2 x.2) Set.left_mem_uIcc Set.right_mem_uIcc
      simpa [Real.norm_eq_abs] using this
    have hn1 : |x.1 - y.1| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (x - y)
    have hn2 : |x.2 - y.2| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (x - y)
    have := abs_sub_le (d x) (d (y.1, x.2)) (d y)
    nlinarith
  have hd_far : ∀ x : ℝ × ℝ, x ∉ T_tube → (x ∈ Upos → d x = sgn * (1 / 2)) ∧ (x ∈ Uneg → d x = sgn * (-(1 / 2))) :=
    fun x hx => ⟨fun hP => by simp [d, hx, hP], fun hN => by simp [d, hx, Set.disjoint_left.mp hdisj.symm hN]⟩
  exact ⟨⟨δ, M, R₀, c₀, C₁, η, sgn, Upos, Uneg, T_tube, T_cl, d,
    hδ_pos, hM_pos, hR₀_pos, hc₀_pos, hC₁_pos, hη_pos,
    hUp_open, hUn_open, hdisj, hUp_conn, hUn_conn, hcover,
    htub_sm, htinj, hCp_sub, hCm_sub, htub_inv, rfl, rfl, hTcl_closed,
    hsgn_cases, hd_tub, hd_per, hd_sm, hd_zero_iff, hd_top, hd_bot, hd_far,
    hc₀_all, hgrad_uc, hd_lip⟩⟩
private lemma superlevel_isConnected {γ : ℝ → ℝ × ℝ} (sd : SignedDistData γ)
    (U : Set (ℝ × ℝ)) (sgnU : ℝ) (hsgnU : sgnU = 1 ∨ sgnU = -1)
    (hpair : (U = sd.Upos ∧ sgnU = sd.sgn) ∨ (U = sd.Uneg ∧ sgnU = -sd.sgn)) :
    IsConnected {x : ℝ × ℝ | 1 / 4 < sgnU * sd.d x} := by
  rcases sd with ⟨δ, M, R₀, c₀, C₁, η, sgn, Upos, Uneg, T_tube, T_cl, d,
    hδ_pos, hM_pos, hR₀_pos, hc₀_pos, hC₁_pos, hη_pos,
    hUp_open, hUn_open, hdisj, hUp_conn, hUn_conn, hcover,
    htub_sm, htinj, hCp_sub, hCm_sub, htub_inv, hT_def, hTcl_def, hTcl_closed,
    hsgn_cases, hd_tub, hd_per, hd_sm, hd_zero_iff, hd_top, hd_bot, hd_far,
    hc₀_all, hgrad_uc, hd_lip⟩
  let V : Set (ℝ × ℝ) := {x | 1 / 4 < sgnU * d x}
  let Wfar : Set (ℝ × ℝ) := {x | sgnU * d x = 1 / 2}
  have hV_sub_U : V ⊆ U := fun x hx => by
    by_cases ht : x ∈ T_tube
    · rw [hT_def] at ht; rcases ht with ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
      change 1 / 4 < sgnU * d (Winding.tubMap γ (t, s)) at hx
      rw [hd_tub t s (abs_lt.mpr hs)] at hx
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hs_pos : 0 < s := by
          by_contra hle; push Not at hle
          have : GridSmooth.σ0 (s / (4 * δ)) ≤ 1 / 2 := by
            rw [← GridSmooth.σ0_val_zero]
            by_cases hc : s / (4 * δ) ≤ -1 / 5
            · rw [GridSmooth.σ0_zero hc]; exact GridSmooth.σ0_nonneg _
            · rcases eq_or_lt_of_le hle with rfl | hlt
              · simp
              · exact (GridSmooth.σ0_strictMono_Ioo (le_of_not_ge hc) (by norm_num) (div_neg_of_neg_of_pos hlt (by linarith))).le
          have : sgnU * sgnU = 1 := by rcases hsgnU with h | h <;> rw [h] <;> norm_num
          nlinarith
        exact hCp_sub ⟨(t, s), ⟨trivial, hs_pos, hs.2⟩, rfl⟩
      · have hs_neg : s < 0 := by
          by_contra hle; push Not at hle
          have : 1 / 2 ≤ GridSmooth.σ0 (s / (4 * δ)) := by
            rw [← GridSmooth.σ0_val_zero]
            by_cases hc : 1 / 5 ≤ s / (4 * δ)
            · rw [GridSmooth.σ0_one hc]; exact GridSmooth.σ0_le_one _
            · rcases eq_or_lt_of_le hle with rfl | hlt
              · simp
              · exact (GridSmooth.σ0_strictMono_Ioo (by norm_num) (le_of_not_ge hc) (div_pos hlt (by linarith))).le
          have : sgn * sgn = 1 := by rcases hsgn_cases with h | h <;> rw [h] <;> norm_num
          nlinarith
        exact hCm_sub ⟨(t, s), ⟨trivial, hs.1, hs_neg⟩, rfl⟩
    · have hsq : sgn * sgn = 1 := by rcases hsgn_cases with h | h <;> rw [h] <;> norm_num
      have hx_c : x ∈ (range γ)ᶜ := fun ⟨t, h⟩ => ht (hT_def ▸ ⟨(t, 0), ⟨trivial, by linarith, hδ_pos⟩, by simpa [Winding.tubMap] using h⟩)
      rw [← hcover] at hx_c
      have hfar := hd_far x ht
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hx_c with hP | hN; · exact hP
        exfalso; have := hfar.2 hN; dsimp [V] at hx; rw [this] at hx; nlinarith
      · rcases hx_c with hP | hN; · exfalso; have := hfar.1 hP; dsimp [V] at hx; rw [this] at hx; nlinarith
        exact hN
  let sgnS : ℝ := if sgnU = sgn then 1 else -1
  have hsgnS_eq : sgnS = 1 ∧ U = Upos ∧ sgnU = sgn ∨ sgnS = -1 ∧ U = Uneg ∧ sgnU = -sgn := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by simp [sgnS, h2], h1, h2⟩
    · right; have hne : -sgn ≠ sgn := by rcases hsgn_cases with h | h <;> rw [h] <;> norm_num
      exact ⟨by simp [sgnS, h2, hne], h1, h2⟩
  let r : ℝ × ℝ → ℝ × ℝ := fun x =>
    if h : x ∈ T_tube then
      let h' : x ∈ Winding.tubMap γ '' (univ ×ˢ Ioo (-δ) δ) := hT_def ▸ h
      if sgnS = 1 then Winding.tubMap γ (h'.choose.1, max h'.choose.2 (4 * δ / 5))
      else Winding.tubMap γ (h'.choose.1, min h'.choose.2 (-(4 * δ / 5)))
    else x
  have hr_tub : ∀ t s : ℝ, |s| < δ →
      r (Winding.tubMap γ (t, s)) =
        if sgnS = 1 then Winding.tubMap γ (t, max s (4 * δ / 5))
        else Winding.tubMap γ (t, min s (-(4 * δ / 5))) := fun t s hs => by
    have hm' : Winding.tubMap γ (t, s) ∈ Winding.tubMap γ '' (univ ×ˢ Ioo (-δ) δ) := ⟨(t, s), ⟨trivial, abs_lt.mp hs⟩, rfl⟩
    have hm : Winding.tubMap γ (t, s) ∈ T_tube := hT_def ▸ hm'
    simp only [r, dif_pos hm]
    obtain ⟨hte, hse⟩ := htinj hm'.choose.1 t hm'.choose.2 s (abs_lt.mpr hm'.choose_spec.1.2) hs hm'.choose_spec.2
    rw [hte, hse]
  have hr_cont : ContinuousOn r U := fun x hx => by
    by_cases hxc : x ∈ T_cl
    · rw [hTcl_def] at hxc; rcases hxc with ⟨⟨t₀, s₀⟩, ⟨_, hs₀⟩, rfl⟩
      have hs₀_lt : |s₀| < δ := abs_lt.mpr ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
      obtain ⟨V, ψ, hVo, hVm, _, hV_ok⟩ := htub_inv t₀ s₀ hs₀_lt
      have hev : r =ᶠ[𝓝 (Winding.tubMap γ (t₀, s₀))]
          fun y => if sgnS = 1 then Winding.tubMap γ ((ψ y).1, max (ψ y).2 (4 * δ / 5))
            else Winding.tubMap γ ((ψ y).1, min (ψ y).2 (-(4 * δ / 5))) := by
        filter_upwards [hVo.mem_nhds hVm] with y hy
        have ⟨_, hinv, hsb⟩ := hV_ok y hy
        have hr_y := hr_tub (ψ y).1 (ψ y).2 hsb
        rwa [hinv] at hr_y
      have hψc : ContinuousAt ψ (Winding.tubMap γ (t₀, s₀)) := (hV_ok _ hVm).1.continuousAt
      have hcc : ContinuousAt (fun y => if sgnS = 1 then Winding.tubMap γ ((ψ y).1, max (ψ y).2 (4 * δ / 5))
          else Winding.tubMap γ ((ψ y).1, min (ψ y).2 (-(4 * δ / 5)))) (Winding.tubMap γ (t₀, s₀)) := by
        split_ifs
        · exact htub_sm.continuous.continuousAt.comp (hψc.fst.prodMk (hψc.snd.max continuousAt_const))
        · exact htub_sm.continuous.continuousAt.comp (hψc.fst.prodMk (hψc.snd.min continuousAt_const))
      exact (hcc.congr hev.symm).continuousWithinAt
    · have hUo : IsOpen U := by rcases hsgnS_eq with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩; exact hUp_open; exact hUn_open
      have hopen_out : IsOpen (U \ T_cl) := hUo.sdiff hTcl_closed
      have hev : r =ᶠ[𝓝 x] id := by
        filter_upwards [hopen_out.mem_nhds ⟨hx, hxc⟩] with y ⟨hyU, hyT⟩
        by_cases hyt : y ∈ T_tube
        · rw [hT_def] at hyt; rcases hyt with ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
          rw [hr_tub t s (abs_lt.mpr hs)]
          have hout : s < -(9 * δ / 10) ∨ 9 * δ / 10 < s := by
            by_contra hn; push Not at hn; exact hyT (hTcl_def ▸ ⟨(t, s), ⟨trivial, hn⟩, rfl⟩)
          rcases hsgnS_eq with ⟨h1, rfl, _⟩ | ⟨hm1, rfl, _⟩
          · rw [if_pos h1]
            rcases hout with hlo | hhi
            · exfalso; exact Set.disjoint_left.mp hdisj hyU (hCm_sub ⟨(t, s), ⟨trivial, hs.1, by linarith⟩, rfl⟩)
            · rw [max_eq_left (by linarith)]
              simp
          · rw [if_neg (by rw [hm1]; norm_num)]
            rcases hout with hlo | hhi
            · rw [min_eq_left (by linarith)]
              simp
            · exfalso; exact Set.disjoint_left.mp hdisj (hCp_sub ⟨(t, s), ⟨trivial, by linarith, hs.2⟩, rfl⟩) hyU
        · simp [r, dif_neg hyt]
      exact (continuousAt_id.congr hev.symm).continuousWithinAt
  have hr_mem_V : ∀ x ∈ U, r x ∈ V := fun x hx => by
    by_cases hyt : x ∈ T_tube
    · rw [hT_def] at hyt; rcases hyt with ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
      rw [hr_tub t s (abs_lt.mpr hs)]
      have hsq : sgn * sgn = 1 := by rcases hsgn_cases with h | h <;> rw [h] <;> norm_num
      rcases hsgnS_eq with ⟨h1, rfl, hsu⟩ | ⟨hm1, rfl, hsu⟩
      · rw [if_pos h1]
        have hsb : |max s (4 * δ / 5)| < δ := abs_lt.mpr ⟨by linarith [le_max_right s (4 * δ / 5)], max_lt hs.2 (by linarith)⟩
        change 1 / 4 < sgnU * d _
        rw [hd_tub t _ hsb, GridSmooth.σ0_one (by rw [le_div_iff₀ (by linarith)]; linarith [le_max_right s (4 * δ / 5)]), hsu]; nlinarith
      · rw [if_neg (by rw [hm1]; norm_num)]
        have hsb : |min s (-(4 * δ / 5))| < δ := abs_lt.mpr ⟨lt_min hs.1 (by linarith), by linarith [min_le_right s (-(4 * δ / 5))]⟩
        change 1 / 4 < sgnU * d _
        rw [hd_tub t _ hsb, GridSmooth.σ0_zero (by rw [div_le_iff₀ (by linarith)]; linarith [min_le_right s (-(4 * δ / 5))]), hsu]; nlinarith
    · simp only [r, dif_neg hyt]
      have hsq : sgn * sgn = 1 := by rcases hsgn_cases with h | h <;> rw [h] <;> norm_num
      have hfar := hd_far x hyt
      rcases hsgnS_eq with ⟨_, rfl, hsu⟩ | ⟨_, rfl, hsu⟩
      · change 1 / 4 < sgnU * d x; rw [hfar.1 hx, hsu]; nlinarith
      · change 1 / 4 < sgnU * d x; rw [hfar.2 hx, hsu]; nlinarith
  have hUc : IsConnected U := by rcases hsgnS_eq with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩; exact hUp_conn; exact hUn_conn
  have hr_U_conn : IsConnected (r '' U) := hUc.image r hr_cont
  have hr_sub_V : r '' U ⊆ V := by rintro _ ⟨x, hx, rfl⟩; exact hr_mem_V x hx
  have hV_ne : V.Nonempty := by rcases hr_U_conn.1 with ⟨y, hy⟩; exact ⟨y, hr_sub_V hy⟩
  refine ⟨hV_ne, ?_⟩
  have hray : ∀ x ∈ V, ∃ C : Set (ℝ × ℝ), IsPreconnected C ∧ x ∈ C ∧ r x ∈ C ∧ C ⊆ V := fun x hx => by
    by_cases hyt : x ∈ T_tube
    · rw [hT_def] at hyt; rcases hyt with ⟨⟨t, s⟩, ⟨_, hs⟩, rfl⟩
      have hsq : sgn * sgn = 1 := by rcases hsgn_cases with h | h <;> rw [h] <;> norm_num
      set s' : ℝ := if sgnS = 1 then max s (4 * δ / 5) else min s (-(4 * δ / 5))
      refine ⟨(fun u : ℝ => Winding.tubMap γ (t, (1 - u) * s + u * s')) '' Icc 0 1,
        (convex_Icc 0 1).isPreconnected.image _ (htub_sm.continuous.comp (continuous_const.prodMk
          (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)))).continuousOn,
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩,
        ⟨1, ⟨zero_le_one, le_rfl⟩, by
          have := hr_tub t s (abs_lt.mpr hs)
          simp only [sub_self, zero_mul, zero_add, one_mul]
          dsimp [s']; split_ifs at this ⊢ <;> exact this.symm⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      set su := (1 - u) * s + u * s'
      have hsu_bd : |su| < δ := by
        rcases hsgnS_eq with ⟨h1, _, _⟩ | ⟨hm1, _, _⟩
        · have hs'_lo : -δ < s' := by dsimp [s']; rw [if_pos h1]; linarith [le_max_right s (4 * δ / 5)]
          have hs'_hi : s' < δ := by dsimp [s']; rw [if_pos h1]; exact max_lt hs.2 (by linarith)
          exact abs_lt.mpr ⟨by
            have h1 : min s s' ≤ su := by
              have := min_le_left s s'; have := min_le_right s s'
              nlinarith [hu.1, hu.2]
            linarith [lt_min hs.1 hs'_lo], by
            have h2 : su ≤ max s s' := by
              have := le_max_left s s'; have := le_max_right s s'
              nlinarith [hu.1, hu.2]
            linarith [max_lt hs.2 hs'_hi]⟩
        · have hs'_lo : -δ < s' := by dsimp [s']; rw [if_neg (by rw [hm1]; norm_num)]; exact lt_min hs.1 (by linarith)
          have hs'_hi : s' < δ := by dsimp [s']; rw [if_neg (by rw [hm1]; norm_num)]; linarith [min_le_right s (-(4 * δ / 5))]
          exact abs_lt.mpr ⟨by
            have h1 : min s s' ≤ su := by
              have := min_le_left s s'; have := min_le_right s s'
              nlinarith [hu.1, hu.2]
            linarith [lt_min hs.1 hs'_lo], by
            have h2 : su ≤ max s s' := by
              have := le_max_left s s'; have := le_max_right s s'
              nlinarith [hu.1, hu.2]
            linarith [max_lt hs.2 hs'_hi]⟩
      change 1 / 4 < sgnU * d (Winding.tubMap γ (t, su))
      rw [hd_tub t su hsu_bd]
      change 1 / 4 < sgnU * d (Winding.tubMap γ (t, s)) at hx
      rw [hd_tub t s (abs_lt.mpr hs)] at hx
      have hmono : ∀ a b : ℝ, a ≤ b → GridSmooth.σ0 a ≤ GridSmooth.σ0 b := fun a b hab => by
        by_cases h1 : b ≤ -1 / 5
        · rw [GridSmooth.σ0_zero h1, GridSmooth.σ0_zero (by linarith)]
        · by_cases h2 : 1 / 5 ≤ a
          · rw [GridSmooth.σ0_one h2, GridSmooth.σ0_one (by linarith)]
          · by_cases h3 : a ≤ -1 / 5
            · rw [GridSmooth.σ0_zero h3]; exact GridSmooth.σ0_nonneg _
            · by_cases h4 : 1 / 5 ≤ b
              · rw [GridSmooth.σ0_one h4]; exact GridSmooth.σ0_le_one _
              · rcases eq_or_lt_of_le hab with rfl | hlt
                · exact le_rfl
                · exact (GridSmooth.σ0_strictMono_Ioo (le_of_not_ge h3) (le_of_not_ge h4) hlt).le
      rcases hsgnS_eq with ⟨h1, _, hsu⟩ | ⟨hm1, _, hsu⟩
      · have hle : s ≤ su := by dsimp [su, s']; rw [if_pos h1]; nlinarith [hu.1, hu.2, le_max_left s (4 * δ / 5)]
        have hm' := hmono (s / (4 * δ)) (su / (4 * δ)) (div_le_div_of_nonneg_right hle (by linarith))
        rw [hsu] at hx ⊢; nlinarith
      · have hle : su ≤ s := by dsimp [su, s']; rw [if_neg (by rw [hm1]; norm_num)]; nlinarith [hu.1, hu.2, min_le_left s (-(4 * δ / 5))]
        have hm' := hmono (su / (4 * δ)) (s / (4 * δ)) (div_le_div_of_nonneg_right hle (by linarith))
        rw [hsu] at hx ⊢; nlinarith
    · exact ⟨{x}, isPreconnected_singleton, rfl, by simp [r, dif_neg hyt], Set.singleton_subset_iff.mpr hx⟩
  have hV_eq : V = ⋃ x ∈ V, (r '' U ∪ (hray x ‹_›).choose) := by
    ext z; constructor
    · intro hz; exact Set.mem_iUnion₂.mpr ⟨z, hz, Or.inr (hray z hz).choose_spec.2.1⟩
    · intro hz; rcases Set.mem_iUnion₂.mp hz with ⟨x, hx, h1 | h2⟩
      · exact hr_sub_V h1
      · exact (hray x hx).choose_spec.2.2.2 h2
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hAc hBc hsub hAB
  have hsub_r : r '' U ⊆ A ∨ r '' U ⊆ B := by
    have := hr_U_conn.isPreconnected
    rw [isPreconnected_iff_subset_of_disjoint_closed] at this
    exact this A B hAc hBc (hr_sub_V.trans hsub) (by
      rw [Set.eq_empty_iff_forall_notMem] at hAB ⊢
      intro y ⟨hy, h1, h2⟩; exact hAB y ⟨hr_sub_V hy, h1, h2⟩)
  rcases hsub_r with hA | hB
  · left; intro x hx
    obtain ⟨C, hCc, hxC, hrxC, hCV⟩ := hray x hx
    have hC_sub := (isPreconnected_iff_subset_of_disjoint_closed.mp hCc) A B hAc hBc (hCV.trans hsub)
      (by rw [Set.eq_empty_iff_forall_notMem] at hAB ⊢; intro y ⟨hy, h1, h2⟩; exact hAB y ⟨hCV hy, h1, h2⟩)
    rcases hC_sub with hCA | hCB
    · exact hCA hxC
    · exfalso; rw [Set.eq_empty_iff_forall_notMem] at hAB
      exact hAB (r x) ⟨hr_sub_V ⟨x, hV_sub_U hx, rfl⟩, hA ⟨x, hV_sub_U hx, rfl⟩, hCB hrxC⟩
  · right; intro x hx
    obtain ⟨C, hCc, hxC, hrxC, hCV⟩ := hray x hx
    have hC_sub := (isPreconnected_iff_subset_of_disjoint_closed.mp hCc) A B hAc hBc (hCV.trans hsub)
      (by rw [Set.eq_empty_iff_forall_notMem] at hAB ⊢; intro y ⟨hy, h1, h2⟩; exact hAB y ⟨hCV hy, h1, h2⟩)
    rcases hC_sub with hCA | hCB
    · exfalso; rw [Set.eq_empty_iff_forall_notMem] at hAB
      exact hAB (r x) ⟨hr_sub_V ⟨x, hV_sub_U hx, rfl⟩, hCA hrxC, hB ⟨x, hV_sub_U hx, rfl⟩⟩
    · exact hCB hxC
private lemma exists_polyomino_approx {γ : ℝ → ℝ × ℝ} (sd : SignedDistData γ) :
    ∃ (K : ℕ) (α : ℝ) (M_int : ℤ) (S₀ : Set (ℤ × ℤ)),
      4 ≤ K ∧ 0 < K ∧ 0 < (K : ℝ) ∧ 0 < α ∧ α = 10 * sd.C₁ + 10 ∧
      1 / (K : ℝ) < sd.η ∧ α / (5 * (K : ℝ)) < 1 / 4 ∧ 4 * sd.C₁ / (K : ℝ) < 1 / 4 ∧
      0 < M_int ∧ (∀ c : ℤ × ℤ, c ∈ S₀ ↔ sd.d ((c.1 : ℝ) / K, (c.2 : ℝ) / K) ≤ 0) ∧
      Grid.PeriodicX (K : ℤ) S₀ ∧ Grid.NoCheckerboard S₀ ∧
      Grid.Connected4 S₀ ∧ Grid.Connected4 S₀ᶜ ∧
      (∀ c : ℤ × ℤ, c.2 ≤ -M_int → c ∈ S₀) ∧
      (∀ c : ℤ × ℤ, M_int ≤ c.2 → c ∉ S₀) ∧
      (∀ (i j : ℤ) (x : ℝ × ℝ),
        (i : ℝ) / K ≤ x.1 → x.1 ≤ ((i : ℝ) + 1) / K →
        (j : ℝ) / K ≤ x.2 → x.2 ≤ ((j : ℝ) + 1) / K →
        |sd.d x| ≤ 1 / 4 →
        (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y : ℝ × ℝ,
          (i : ℝ) / K ≤ y.1 → y.1 ≤ ((i : ℝ) + 1) / K →
          (j : ℝ) / K ≤ y.2 → y.2 ≤ ((j : ℝ) + 1) / K →
          sd.c₀ / 2 ≤ s * Moser.px sd.d y) ∨
        (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y : ℝ × ℝ,
          (i : ℝ) / K ≤ y.1 → y.1 ≤ ((i : ℝ) + 1) / K →
          (j : ℝ) / K ≤ y.2 → y.2 ≤ ((j : ℝ) + 1) / K →
          sd.c₀ / 2 ≤ s * Moser.py sd.d y)) ∧
      (∀ (s a b y : ℝ), a < b → (∀ u ∈ Icc a b, 0 < s * Moser.px sd.d (u, y)) → s * sd.d (a, y) < s * sd.d (b, y)) ∧
      (∀ (s a b x : ℝ), a < b → (∀ v ∈ Icc a b, 0 < s * Moser.py sd.d (x, v)) → s * sd.d (x, a) < s * sd.d (x, b)) := by
  rcases sd with ⟨δ, M, R₀, c₀, C₁, η, sgn, Upos, Uneg, T_tube, T_cl, d,
    hδ_pos, hM_pos, hR₀_pos, hc₀_pos, hC₁_pos, hη_pos,
    hUp_open, hUn_open, hdisj, hUp_conn, hUn_conn, hcover,
    htub_sm, htinj, hCp_sub, hCm_sub, htub_inv, hT_def, hTcl_def, hTcl_closed,
    hsgn_cases, hd_tub, hd_per, hd_sm, hd_zero_iff, hd_top, hd_bot, hd_far,
    hc₀_all, hgrad_uc, hd_lip⟩
  set α : ℝ := 10 * C₁ + 10
  have hα_pos : 0 < α := by positivity
  obtain ⟨K, hK_ge⟩ := exists_nat_gt (max (max (4 : ℝ) (2 / η)) (20 * α))
  have hK4 : 4 ≤ K := by exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK_ge.le)
  have hK_pos : 0 < K := by omega
  have hKp : (0 : ℝ) < K := by exact_mod_cast hK_pos
  have hK_η : 1 / (K : ℝ) < η := by
    have : 2 / η < (K : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hK_ge
    have h1 : 2 / (K : ℝ) < η := (div_lt_iff₀ hKp).mpr (by have := (div_lt_iff₀ hη_pos).mp this; linarith)
    exact lt_trans (by gcongr; norm_num) h1
  have hK_α : α / (5 * (K : ℝ)) < 1 / 4 := by
    have : 20 * α < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK_ge
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hK_lip : 4 * C₁ / (K : ℝ) < 1 / 4 := by
    have : 20 * α < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK_ge
    rw [div_lt_iff₀ hKp]; dsimp [α] at this; linarith
  let S₀ : Set (ℤ × ℤ) := {c : ℤ × ℤ | d ((c.1 : ℝ) / K, (c.2 : ℝ) / K) ≤ 0}
  have hperS₀ : Grid.PeriodicX (K : ℤ) S₀ := fun i j => by
    simp only [S₀, Set.mem_setOf_eq, Int.cast_add, Int.cast_natCast, add_div, div_self (ne_of_gt hKp), hd_per]
  set M_int : ℤ := ⌈R₀ * K⌉ + 2
  have hM_int_pos : 0 < M_int := by
    have : 0 ≤ ⌈R₀ * K⌉ := Int.ceil_nonneg (by positivity)
    omega
  have hbotS₀ : ∀ c : ℤ × ℤ, c.2 ≤ -M_int → c ∈ S₀ := fun c hc => by
    have h1 : (c.2 : ℝ) / K ≤ -R₀ := (div_le_iff₀ hKp).mpr (by
      have : (c.2 : ℝ) ≤ -(⌈R₀ * K⌉ : ℝ) - 2 := by exact_mod_cast (by omega : c.2 ≤ -⌈R₀ * K⌉ - 2)
      linarith [Int.le_ceil (R₀ * K)])
    change d _ ≤ 0; rw [hd_bot _ h1]; norm_num
  have htopS₀ : ∀ c : ℤ × ℤ, M_int ≤ c.2 → c ∉ S₀ := fun c hc => by
    have h1 : R₀ ≤ (c.2 : ℝ) / K := (le_div_iff₀ hKp).mpr (by
      have : (⌈R₀ * K⌉ : ℝ) + 2 ≤ (c.2 : ℝ) := by exact_mod_cast (by omega : ⌈R₀ * K⌉ + 2 ≤ c.2)
      linarith [Int.le_ceil (R₀ * K)])
    change ¬ d _ ≤ 0; rw [hd_top _ h1]; norm_num
  have hsq_mono : ∀ (i j : ℤ) (x : ℝ × ℝ),
      (i : ℝ) / K ≤ x.1 → x.1 ≤ ((i : ℝ) + 1) / K →
      (j : ℝ) / K ≤ x.2 → x.2 ≤ ((j : ℝ) + 1) / K →
      |d x| ≤ 1 / 4 →
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y : ℝ × ℝ,
        (i : ℝ) / K ≤ y.1 → y.1 ≤ ((i : ℝ) + 1) / K →
        (j : ℝ) / K ≤ y.2 → y.2 ≤ ((j : ℝ) + 1) / K → c₀ / 2 ≤ s * Moser.px d y) ∨
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y : ℝ × ℝ,
        (i : ℝ) / K ≤ y.1 → y.1 ≤ ((i : ℝ) + 1) / K →
        (j : ℝ) / K ≤ y.2 → y.2 ≤ ((j : ℝ) + 1) / K → c₀ / 2 ≤ s * Moser.py d y) := by
    intro i j x hx1 hx2 hy1 hy2 hdx
    have hdist : ∀ y : ℝ × ℝ,
        (i : ℝ) / K ≤ y.1 → y.1 ≤ ((i : ℝ) + 1) / K →
        (j : ℝ) / K ≤ y.2 → y.2 ≤ ((j : ℝ) + 1) / K → ‖y - x‖ < η := fun y a b c e => by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]
      have hwx : ((i : ℝ) + 1) / K - (i : ℝ) / K = 1 / K := by ring
      have hwy : ((j : ℝ) + 1) / K - (j : ℝ) / K = 1 / K := by ring
      refine max_lt ?_ ?_
      · exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) hK_η
      · exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) hK_η
    rcases le_max_iff.mp (hc₀_all x hdx) with hgx | hgy
    · left
      rcases le_or_gt 0 (Moser.px d x) with hp | hn
      · refine ⟨1, Or.inl rfl, fun y a b c e => ?_⟩
        have huc := (hgrad_uc y x (hdist y a b c e)).1
        rw [abs_of_nonneg hp] at hgx; linarith [(abs_le.mp huc).1]
      · refine ⟨-1, Or.inr rfl, fun y a b c e => ?_⟩
        have huc := (hgrad_uc y x (hdist y a b c e)).1
        rw [abs_of_neg hn] at hgx; linarith [(abs_le.mp huc).2]
    · right
      rcases le_or_gt 0 (Moser.py d x) with hp | hn
      · refine ⟨1, Or.inl rfl, fun y a b c e => ?_⟩
        have huc := (hgrad_uc y x (hdist y a b c e)).2
        rw [abs_of_nonneg hp] at hgy; linarith [(abs_le.mp huc).1]
      · refine ⟨-1, Or.inr rfl, fun y a b c e => ?_⟩
        have huc := (hgrad_uc y x (hdist y a b c e)).2
        rw [abs_of_neg hn] at hgy; linarith [(abs_le.mp huc).2]
  have hseg_x : ∀ (s a b y : ℝ), a < b → (∀ u ∈ Icc a b, 0 < s * Moser.px d (u, y)) →
      s * d (a, y) < s * d (b, y) := fun s a b y hab hpos => by
    have hsm' := strictMonoOn_of_deriv_pos (convex_Icc a b)
      (continuous_const.mul (hd_sm.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
      (fun u hu => by
        rw [interior_Icc] at hu
        have hdu : HasDerivAt (fun t => s * d (t, y)) (s * Moser.px d (u, y)) u :=
          (Moser.hasDerivAt_px hd_sm u y).const_mul s
        exact hdu.deriv.symm ▸ hpos u ⟨hu.1.le, hu.2.le⟩)
    exact hsm' ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hseg_y : ∀ (s a b x : ℝ), a < b → (∀ v ∈ Icc a b, 0 < s * Moser.py d (x, v)) →
      s * d (x, a) < s * d (x, b) := fun s a b x hab hpos => by
    have hsm' := strictMonoOn_of_deriv_pos (convex_Icc a b)
      (continuous_const.mul (hd_sm.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
      (fun v hv => by
        rw [interior_Icc] at hv
        have hdv : HasDerivAt (fun t => s * d (x, t)) (s * Moser.py d (x, v)) v :=
          (Moser.hasDerivAt_py hd_sm x v).const_mul s
        exact hdv.deriv.symm ▸ hpos v ⟨hv.1.le, hv.2.le⟩)
    exact hsm' ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hncS₀ : Grid.NoCheckerboard S₀ := fun i j => by
    have hstep : (i : ℝ) / K < ((i : ℝ) + 1) / K := by gcongr; linarith
    have hstepy : (j : ℝ) / K < ((j : ℝ) + 1) / K := by gcongr; linarith
    have hnot : ∀ (h1 : (i, j) ∈ S₀) (h2 : (i + 1, j + 1) ∈ S₀) (h3 : (i + 1, j) ∉ S₀) (h4 : (i, j + 1) ∉ S₀), False := by
      intro h1 h2 h3 h4
      change d ((i : ℝ) / K, (j : ℝ) / K) ≤ 0 at h1
      change d ((((i + 1 : ℤ) : ℝ) / K), (((j + 1 : ℤ) : ℝ) / K)) ≤ 0 at h2
      change ¬ d ((((i + 1 : ℤ) : ℝ) / K), (j : ℝ) / K) ≤ 0 at h3
      change ¬ d ((i : ℝ) / K, (((j + 1 : ℤ) : ℝ) / K)) ≤ 0 at h4
      push_cast at h2 h3 h4; push Not at h3 h4
      obtain ⟨u₀, hu₀, hdu₀⟩ := intermediate_value_Icc hstep.le
        (hd_sm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn ⟨h1, h3.le⟩
      have hdu₀' : d (u₀, (j : ℝ) / K) = 0 := hdu₀
      rcases hsq_mono i j (u₀, (j : ℝ) / K) hu₀.1 hu₀.2 le_rfl hstepy.le (by rw [hdu₀']; norm_num) with ⟨s, hs, hpx⟩ | ⟨s, hs, hpy⟩
      · have hb := hseg_x s ((i : ℝ) / K) (((i : ℝ) + 1) / K) ((j : ℝ) / K) hstep fun u hu => lt_of_lt_of_le (by positivity) (hpx (u, _) hu.1 hu.2 le_rfl hstepy.le)
        have ht := hseg_x s ((i : ℝ) / K) (((i : ℝ) + 1) / K) (((j : ℝ) + 1) / K) hstep fun u hu => lt_of_lt_of_le (by positivity) (hpx (u, _) hu.1 hu.2 hstepy.le le_rfl)
        rcases hs with rfl | rfl <;> linarith
      · have hl := hseg_y s ((j : ℝ) / K) (((j : ℝ) + 1) / K) ((i : ℝ) / K) hstepy fun v hv => lt_of_lt_of_le (by positivity) (hpy (_, v) le_rfl hstep.le hv.1 hv.2)
        have hr := hseg_y s ((j : ℝ) / K) (((j : ℝ) + 1) / K) (((i : ℝ) + 1) / K) hstepy fun v hv => lt_of_lt_of_le (by positivity) (hpy (_, v) hstep.le le_rfl hv.1 hv.2)
        rcases hs with rfl | rfl <;> linarith
    refine ⟨fun ⟨h1, h2, h3, h4⟩ => hnot h1 h2 h3 h4, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
    change ¬ d ((i : ℝ) / K, (j : ℝ) / K) ≤ 0 at h1
    change ¬ d ((((i + 1 : ℤ) : ℝ) / K), (((j + 1 : ℤ) : ℝ) / K)) ≤ 0 at h2
    change d ((((i + 1 : ℤ) : ℝ) / K), (j : ℝ) / K) ≤ 0 at h3
    change d ((i : ℝ) / K, (((j + 1 : ℤ) : ℝ) / K)) ≤ 0 at h4
    push_cast at h2 h3 h4; push Not at h1 h2
    obtain ⟨u₀, hu₀, hdu₀⟩ := intermediate_value_Icc' hstep.le
      (hd_sm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn ⟨h3, h1.le⟩
    have hdu₀' : d (u₀, (j : ℝ) / K) = 0 := hdu₀
    rcases hsq_mono i j (u₀, (j : ℝ) / K) hu₀.1 hu₀.2 le_rfl hstepy.le (by rw [hdu₀']; norm_num) with ⟨s, hs, hpx⟩ | ⟨s, hs, hpy⟩
    · have hb := hseg_x s ((i : ℝ) / K) (((i : ℝ) + 1) / K) ((j : ℝ) / K) hstep fun u hu => lt_of_lt_of_le (by positivity) (hpx (u, _) hu.1 hu.2 le_rfl hstepy.le)
      have ht := hseg_x s ((i : ℝ) / K) (((i : ℝ) + 1) / K) (((j : ℝ) + 1) / K) hstep fun u hu => lt_of_lt_of_le (by positivity) (hpx (u, _) hu.1 hu.2 hstepy.le le_rfl)
      rcases hs with rfl | rfl <;> linarith
    · have hl := hseg_y s ((j : ℝ) / K) (((j : ℝ) + 1) / K) ((i : ℝ) / K) hstepy fun v hv => lt_of_lt_of_le (by positivity) (hpy (_, v) le_rfl hstep.le hv.1 hv.2)
      have hr := hseg_y s ((j : ℝ) / K) (((j : ℝ) + 1) / K) (((i : ℝ) + 1) / K) hstepy fun v hv => lt_of_lt_of_le (by positivity) (hpy (_, v) hstep.le le_rfl hv.1 hv.2)
      rcases hs with rfl | rfl <;> linarith
  have hV_conn : ∀ (U : Set (ℝ × ℝ)) (sgnU : ℝ), (sgnU = 1 ∨ sgnU = -1) →
      (U = Upos ∧ sgnU = sgn) ∨ (U = Uneg ∧ sgnU = -sgn) →
      IsConnected {x : ℝ × ℝ | 1 / 4 < sgnU * d x} :=
    fun U sgnU hsgnU hpair => superlevel_isConnected
      ⟨δ, M, R₀, c₀, C₁, η, sgn, Upos, Uneg, T_tube, T_cl, d,
        hδ_pos, hM_pos, hR₀_pos, hc₀_pos, hC₁_pos, hη_pos,
        hUp_open, hUn_open, hdisj, hUp_conn, hUn_conn, hcover,
        htub_sm, htinj, hCp_sub, hCm_sub, htub_inv, hT_def, hTcl_def, hTcl_closed,
        hsgn_cases, hd_tub, hd_per, hd_sm, hd_zero_iff, hd_top, hd_bot, hd_far,
        hc₀_all, hgrad_uc, hd_lip⟩ U sgnU hsgnU hpair
  have hconn_side : ∀ (T : Set (ℤ × ℤ)) (sgnD : ℝ), (sgnD = 1 ∨ sgnD = -1) →
      (∀ c : ℤ × ℤ, c ∈ T ↔ (if sgnD = -1 then d ((c.1 : ℝ) / K, (c.2 : ℝ) / K) ≤ 0 else 0 < d ((c.1 : ℝ) / K, (c.2 : ℝ) / K))) →
      IsConnected {x : ℝ × ℝ | 1 / 4 < sgnD * d x} →
      Grid.Connected4 T := by
    intro T sgnD hsgnD hT_iff hV_c
    let V : Set (ℝ × ℝ) := {x | 1 / 4 < sgnD * d x}
    let RT := fun a b => a ∈ T ∧ b ∈ T ∧ Grid.adj4 a b
    have hmem_of_lt : ∀ c : ℤ × ℤ, 0 < sgnD * d ((c.1 : ℝ) / K, (c.2 : ℝ) / K) → c ∈ T := fun c hc => by
      rw [hT_iff]; rcases hsgnD with rfl | rfl <;> norm_num at hc ⊢ <;> linarith
    have hmem_of_le : ∀ c : ℤ × ℤ, c ∈ T → 0 ≤ sgnD * d ((c.1 : ℝ) / K, (c.2 : ℝ) / K) := fun c hc => by
      rw [hT_iff] at hc; rcases hsgnD with rfl | rfl <;> norm_num at hc ⊢ <;> linarith
    have hinc_of_deriv : ∀ (f : ℝ → ℝ) (a b : ℝ), a < b →
        (∀ u, DifferentiableAt ℝ f u) →
        (∀ u ∈ Icc a b, c₀ / 2 ≤ deriv f u) → c₀ / 2 * (b - a) ≤ f b - f a := by
      intro f a b hab hfd hge
      obtain ⟨u, hu, hdu⟩ := exists_deriv_eq_slope f hab
        (fun x _ => (hfd x).continuousAt.continuousWithinAt)
        (fun x _ => (hfd x).differentiableWithinAt)
      have hle := hge u ⟨hu.1.le, hu.2.le⟩
      rw [hdu, le_div_iff₀ (sub_pos.mpr hab)] at hle
      exact hle
    have hto_V : ∀ c ∈ T, ∃ c' ∈ T, 1 / 4 < sgnD * d ((c'.1 : ℝ) / K, (c'.2 : ℝ) / K) ∧
        Relation.ReflTransGen RT c c' := by
      have hstep : ∀ c ∈ T, sgnD * d ((c.1 : ℝ) / K, (c.2 : ℝ) / K) ≤ 1 / 4 →
          ∃ c₁ ∈ T, Grid.adj4 c c₁ ∧
            sgnD * d ((c.1 : ℝ) / K, (c.2 : ℝ) / K) + c₀ / (2 * K) ≤
              sgnD * d ((c₁.1 : ℝ) / K, (c₁.2 : ℝ) / K) := fun c hc hle => by
        set xc : ℝ × ℝ := ((c.1 : ℝ) / K, (c.2 : ℝ) / K)
        have hxc_bd : |d xc| ≤ 1 / 4 := by
          have h0 := hmem_of_le c hc
          rcases hsgnD with rfl | rfl <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
        rcases le_max_iff.mp (hc₀_all xc hxc_bd) with hgx | hgy
        · let s : ℤ := if 0 ≤ sgnD * Moser.px d xc then 1 else -1
          let c₁ : ℤ × ℤ := (c.1 + s, c.2)
          have hadj : Grid.adj4 c c₁ := Or.inl ⟨by dsimp [c₁, s]; split_ifs <;> norm_num, rfl⟩
          have hinc : sgnD * d xc + c₀ / (2 * K) ≤ sgnD * d ((c₁.1 : ℝ) / K, (c₁.2 : ℝ) / K) := by
            have hdir : ∀ u ∈ Set.uIcc xc.1 ((c₁.1 : ℝ) / K),
                c₀ / 2 ≤ (s : ℝ) * (sgnD * Moser.px d (u, xc.2)) := fun u hu => by
              have hdu : |(u - xc.1)| ≤ 1 / (K : ℝ) := by
                have hpos : 0 < 1 / (K : ℝ) := by positivity
                by_cases hs1 : s = 1
                · have hdif : (c₁.1 : ℝ) / K = xc.1 + 1 / (K : ℝ) := by dsimp [c₁, xc]; rw [hs1]; push_cast; ring
                  rw [Set.uIcc_of_le (by linarith)] at hu
                  exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
                · have hsm1 : s = -1 := by dsimp [s] at hs1 ⊢; split_ifs at hs1 ⊢ <;> [exact absurd rfl hs1; rfl]
                  have hdif : (c₁.1 : ℝ) / K = xc.1 - 1 / (K : ℝ) := by dsimp [c₁, xc]; rw [hsm1]; push_cast; ring
                  rw [Set.uIcc_of_ge (by linarith)] at hu
                  exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
              have huc := (hgrad_uc (u, xc.2) xc (by
                rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub, sub_self, abs_zero, max_eq_left (abs_nonneg _)]
                exact lt_of_le_of_lt hdu hK_η)).1
              have hs_abs : |sgnD * Moser.px d xc| ≥ c₀ := by rw [abs_mul]; rcases hsgnD with rfl | rfl <;> simpa using hgx
              dsimp [s]; split_ifs with hp
              · rw [abs_of_nonneg hp] at hs_abs; push_cast
                rcases hsgnD with rfl | rfl <;> linarith [(abs_le.mp huc).1, (abs_le.mp huc).2]
              · push Not at hp; rw [abs_of_neg hp] at hs_abs; push_cast
                rcases hsgnD with rfl | rfl <;> linarith [(abs_le.mp huc).1, (abs_le.mp huc).2]
            have hstep_pos : sgnD * d ((c₁.1 : ℝ) / K, (c₁.2 : ℝ) / K) - sgnD * d xc ≥ c₀ / (2 * K) := by
              by_cases hs1 : s = 1
              · have hab : xc.1 < (c₁.1 : ℝ) / K := by dsimp [c₁, xc]; rw [hs1]; push_cast; linarith [div_pos zero_lt_one hKp, show ((c.1 : ℝ) + 1) / K = (c.1 : ℝ) / K + 1 / K by ring]
                have h1 := hinc_of_deriv (fun u => sgnD * d (u, xc.2)) xc.1 ((c₁.1 : ℝ) / K) hab
                  (fun u => ((Moser.hasDerivAt_px hd_sm u xc.2).const_mul sgnD).differentiableAt)
                  (fun u hu => by
                    have hdu : HasDerivAt (fun t => sgnD * d (t, xc.2)) (sgnD * Moser.px d (u, xc.2)) u :=
                      (Moser.hasDerivAt_px hd_sm u xc.2).const_mul sgnD
                    have := hdir u (by rw [Set.uIcc_of_le hab.le]; exact hu); rw [hs1] at this; rw [hdu.deriv]; simpa using this)
                have hdif : (c₁.1 : ℝ) / K - xc.1 = 1 / (K : ℝ) := by dsimp [c₁, xc]; rw [hs1]; push_cast; ring
                rw [hdif, show c₀ / 2 * (1 / (K : ℝ)) = c₀ / (2 * K) by ring] at h1; dsimp [xc] at h1 ⊢; linarith
              · have hs_m1 : s = -1 := by dsimp [s] at hs1 ⊢; split_ifs at hs1 ⊢ <;> [exact absurd rfl hs1; rfl]
                have hab : (c₁.1 : ℝ) / K < xc.1 := by dsimp [c₁, xc]; rw [hs_m1]; push_cast; linarith [div_pos zero_lt_one hKp, show ((c.1 : ℝ) + -1) / K = (c.1 : ℝ) / K - 1 / K by ring]
                have h1 := hinc_of_deriv (fun u => -(sgnD * d (u, xc.2))) ((c₁.1 : ℝ) / K) xc.1 hab
                  (fun u => (((Moser.hasDerivAt_px hd_sm u xc.2).const_mul sgnD).neg).differentiableAt)
                  (fun u hu => by
                    have hdu : HasDerivAt (fun t => -(sgnD * d (t, xc.2))) (-(sgnD * Moser.px d (u, xc.2))) u :=
                      ((Moser.hasDerivAt_px hd_sm u xc.2).const_mul sgnD).neg
                    have := hdir u (by rw [Set.uIcc_of_ge hab.le]; exact hu); rw [hs_m1] at this; rw [hdu.deriv]; simpa using this)
                have hdif : xc.1 - (c₁.1 : ℝ) / K = 1 / (K : ℝ) := by dsimp [c₁, xc]; rw [hs_m1]; push_cast; ring
                rw [hdif, show c₀ / 2 * (1 / (K : ℝ)) = c₀ / (2 * K) by ring] at h1; dsimp [xc] at h1 ⊢; linarith
            linarith
          have hc₁_T : c₁ ∈ T := hmem_of_lt c₁ (by linarith [hmem_of_le c hc, div_pos hc₀_pos (by positivity : 0 < 2 * (K : ℝ))])
          exact ⟨c₁, hc₁_T, hadj, hinc⟩
        · let s : ℤ := if 0 ≤ sgnD * Moser.py d xc then 1 else -1
          let c₁ : ℤ × ℤ := (c.1, c.2 + s)
          have hadj : Grid.adj4 c c₁ := Or.inr ⟨rfl, by dsimp [c₁, s]; split_ifs <;> norm_num⟩
          have hinc : sgnD * d xc + c₀ / (2 * K) ≤ sgnD * d ((c₁.1 : ℝ) / K, (c₁.2 : ℝ) / K) := by
            have hdir : ∀ v ∈ Set.uIcc xc.2 ((c₁.2 : ℝ) / K),
                c₀ / 2 ≤ (s : ℝ) * (sgnD * Moser.py d (xc.1, v)) := fun v hv => by
              have hdv : |v - xc.2| ≤ 1 / (K : ℝ) := by
                have hpos : 0 < 1 / (K : ℝ) := by positivity
                by_cases hs1 : s = 1
                · have hdif : (c₁.2 : ℝ) / K = xc.2 + 1 / (K : ℝ) := by dsimp [c₁, xc]; rw [hs1]; push_cast; ring
                  rw [Set.uIcc_of_le (by linarith)] at hv
                  exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
                · have hsm1 : s = -1 := by dsimp [s] at hs1 ⊢; split_ifs at hs1 ⊢ <;> [exact absurd rfl hs1; rfl]
                  have hdif : (c₁.2 : ℝ) / K = xc.2 - 1 / (K : ℝ) := by dsimp [c₁, xc]; rw [hsm1]; push_cast; ring
                  rw [Set.uIcc_of_ge (by linarith)] at hv
                  exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
              have huc := (hgrad_uc (xc.1, v) xc (by
                rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub, sub_self, abs_zero, max_eq_right (abs_nonneg _)]
                exact lt_of_le_of_lt hdv hK_η)).2
              have hs_abs : |sgnD * Moser.py d xc| ≥ c₀ := by rw [abs_mul]; rcases hsgnD with rfl | rfl <;> simpa using hgy
              dsimp [s]; split_ifs with hp
              · rw [abs_of_nonneg hp] at hs_abs; push_cast
                rcases hsgnD with rfl | rfl <;> linarith [(abs_le.mp huc).1, (abs_le.mp huc).2]
              · push Not at hp; rw [abs_of_neg hp] at hs_abs; push_cast
                rcases hsgnD with rfl | rfl <;> linarith [(abs_le.mp huc).1, (abs_le.mp huc).2]
            have hstep_pos : sgnD * d ((c₁.1 : ℝ) / K, (c₁.2 : ℝ) / K) - sgnD * d xc ≥ c₀ / (2 * K) := by
              by_cases hs1 : s = 1
              · have hab : xc.2 < (c₁.2 : ℝ) / K := by dsimp [c₁, xc]; rw [hs1]; push_cast; linarith [div_pos zero_lt_one hKp, show ((c.2 : ℝ) + 1) / K = (c.2 : ℝ) / K + 1 / K by ring]
                have h1 := hinc_of_deriv (fun v => sgnD * d (xc.1, v)) xc.2 ((c₁.2 : ℝ) / K) hab
                  (fun v => ((Moser.hasDerivAt_py hd_sm xc.1 v).const_mul sgnD).differentiableAt)
                  (fun v hv => by
                    have hdv : HasDerivAt (fun t => sgnD * d (xc.1, t)) (sgnD * Moser.py d (xc.1, v)) v :=
                      (Moser.hasDerivAt_py hd_sm xc.1 v).const_mul sgnD
                    have := hdir v (by rw [Set.uIcc_of_le hab.le]; exact hv); rw [hs1] at this; rw [hdv.deriv]; simpa using this)
                have hdif : (c₁.2 : ℝ) / K - xc.2 = 1 / (K : ℝ) := by dsimp [c₁, xc]; rw [hs1]; push_cast; ring
                rw [hdif, show c₀ / 2 * (1 / (K : ℝ)) = c₀ / (2 * K) by ring] at h1; dsimp [xc] at h1 ⊢; linarith
              · have hs_m1 : s = -1 := by dsimp [s] at hs1 ⊢; split_ifs at hs1 ⊢ <;> [exact absurd rfl hs1; rfl]
                have hab : (c₁.2 : ℝ) / K < xc.2 := by dsimp [c₁, xc]; rw [hs_m1]; push_cast; linarith [div_pos zero_lt_one hKp, show ((c.2 : ℝ) + -1) / K = (c.2 : ℝ) / K - 1 / K by ring]
                have h1 := hinc_of_deriv (fun v => -(sgnD * d (xc.1, v))) ((c₁.2 : ℝ) / K) xc.2 hab
                  (fun v => (((Moser.hasDerivAt_py hd_sm xc.1 v).const_mul sgnD).neg).differentiableAt)
                  (fun v hv => by
                    have hdv : HasDerivAt (fun t => -(sgnD * d (xc.1, t))) (-(sgnD * Moser.py d (xc.1, v))) v :=
                      ((Moser.hasDerivAt_py hd_sm xc.1 v).const_mul sgnD).neg
                    have := hdir v (by rw [Set.uIcc_of_ge hab.le]; exact hv); rw [hs_m1] at this; rw [hdv.deriv]; simpa using this)
                have hdif : xc.2 - (c₁.2 : ℝ) / K = 1 / (K : ℝ) := by dsimp [c₁, xc]; rw [hs_m1]; push_cast; ring
                rw [hdif, show c₀ / 2 * (1 / (K : ℝ)) = c₀ / (2 * K) by ring] at h1; dsimp [xc] at h1 ⊢; linarith
            linarith
          have hc₁_T : c₁ ∈ T := hmem_of_lt c₁ (by linarith [hmem_of_le c hc, div_pos hc₀_pos (by positivity : 0 < 2 * (K : ℝ))])
          exact ⟨c₁, hc₁_T, hadj, hinc⟩
      let fuel : ℤ × ℤ → ℕ := fun c => Nat.ceil ((1 / 2 - sgnD * d ((c.1 : ℝ) / K, (c.2 : ℝ) / K)) / (c₀ / (2 * K)))
      suffices hind : ∀ n : ℕ, ∀ c ∈ T, fuel c ≤ n →
          ∃ c' ∈ T, 1 / 4 < sgnD * d ((c'.1 : ℝ) / K, (c'.2 : ℝ) / K) ∧ Relation.ReflTransGen RT c c' from
        fun c hc => hind (fuel c) c hc le_rfl
      intro n; induction n with
      | zero =>
        intro c hc hf
        have h0 : (1 / 2 - sgnD * d ((c.1 : ℝ) / K, (c.2 : ℝ) / K)) / (c₀ / (2 * K)) ≤ 0 := by
          have := Nat.le_ceil _ |>.trans (by exact_mod_cast hf : (fuel c : ℝ) ≤ 0); linarith
        have hge : 1 / 2 ≤ sgnD * d ((c.1 : ℝ) / K, (c.2 : ℝ) / K) := by
          have hpos : 0 < c₀ / (2 * K) := by positivity
          linarith [(div_le_iff₀ hpos).mp h0]
        exact ⟨c, hc, by linarith, Relation.ReflTransGen.refl⟩
      | succ n ih =>
        intro c hc hf
        by_cases hv : 1 / 4 < sgnD * d ((c.1 : ℝ) / K, (c.2 : ℝ) / K)
        · exact ⟨c, hc, hv, Relation.ReflTransGen.refl⟩
        · obtain ⟨c₁, hc₁, hadj, hinc⟩ := hstep c hc (le_of_not_gt hv)
          have hfl : fuel c₁ ≤ n := by
            have hdec : (1 / 2 - sgnD * d ((c₁.1 : ℝ) / K, (c₁.2 : ℝ) / K)) / (c₀ / (2 * K)) ≤
                (1 / 2 - sgnD * d ((c.1 : ℝ) / K, (c.2 : ℝ) / K)) / (c₀ / (2 * K)) - 1 := by
              have hpos : 0 < c₀ / (2 * K) := by positivity
              rw [le_sub_iff_add_le]
              have h1 : (1 / 2 - sgnD * d ((c₁.1 : ℝ) / K, (c₁.2 : ℝ) / K)) / (c₀ / (2 * K)) + 1 =
                  (1 / 2 - sgnD * d ((c₁.1 : ℝ) / K, (c₁.2 : ℝ) / K) + c₀ / (2 * K)) / (c₀ / (2 * K)) := by
                field_simp [ne_of_gt hpos]
              rw [h1]
              exact div_le_div_of_nonneg_right (by linarith) hpos.le
            have hle_n : (1 / 2 - sgnD * d ((c₁.1 : ℝ) / K, (c₁.2 : ℝ) / K)) / (c₀ / (2 * K)) ≤ (n : ℝ) := by
              have hceil : (1 / 2 - sgnD * d ((c.1 : ℝ) / K, (c.2 : ℝ) / K)) / (c₀ / (2 * K)) ≤ (fuel c : ℝ) := Nat.le_ceil _
              have hfc : (fuel c : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hf
              linarith
            exact Nat.ceil_le.mpr hle_n
          obtain ⟨c', hc', hv', hpath⟩ := ih c₁ hc₁ hfl
          exact ⟨c', hc', hv', Relation.ReflTransGen.head ⟨hc, hc₁, hadj⟩ hpath⟩
    have hV_chain : ∀ c₁ c₂ : ℤ × ℤ,
        1 / 4 < sgnD * d ((c₁.1 : ℝ) / K, (c₁.2 : ℝ) / K) →
        1 / 4 < sgnD * d ((c₂.1 : ℝ) / K, (c₂.2 : ℝ) / K) →
        Relation.ReflTransGen RT c₁ c₂ := by
      intro c₁ c₂ hc₁ hc₂
      let snap : ℝ × ℝ → ℤ × ℤ := fun x => (Int.floor ((K : ℝ) * x.1), Int.floor ((K : ℝ) * x.2))
      have hsnap_mem : ∀ x ∈ V, ∀ i j : ℤ, |i - (snap x).1| ≤ 1 → |j - (snap x).2| ≤ 1 → (i, j) ∈ T := by
        intro x hx i j hi hj
        have hdx : |(i : ℝ) / K - x.1| ≤ 2 / (K : ℝ) := by
          have hf := Int.floor_le ((K : ℝ) * x.1); have hl := Int.lt_floor_add_one ((K : ℝ) * x.1)
          have hdi : |(i : ℝ) - (snap x).1| ≤ 1 := by exact_mod_cast hi
          have hdx_eq : (i : ℝ) / K - x.1 = ((i : ℝ) - (K : ℝ) * x.1) / K := by field_simp [ne_of_gt hKp]
          have h2K : 2 / (K : ℝ) * K = 2 := div_mul_cancel₀ 2 (ne_of_gt hKp)
          rw [abs_le] at hdi ⊢; constructor <;> rw [hdx_eq]
          · exact (le_div_iff₀ hKp).mpr (by linarith)
          · exact (div_le_iff₀ hKp).mpr (by linarith)
        have hdy : |(j : ℝ) / K - x.2| ≤ 2 / (K : ℝ) := by
          have hf := Int.floor_le ((K : ℝ) * x.2); have hl := Int.lt_floor_add_one ((K : ℝ) * x.2)
          have hdj : |(j : ℝ) - (snap x).2| ≤ 1 := by exact_mod_cast hj
          have hdy_eq : (j : ℝ) / K - x.2 = ((j : ℝ) - (K : ℝ) * x.2) / K := by field_simp [ne_of_gt hKp]
          have h2K : 2 / (K : ℝ) * K = 2 := div_mul_cancel₀ 2 (ne_of_gt hKp)
          rw [abs_le] at hdj ⊢; constructor <;> rw [hdy_eq]
          · exact (le_div_iff₀ hKp).mpr (by linarith)
          · exact (div_le_iff₀ hKp).mpr (by linarith)
        have hnorm : ‖((i : ℝ) / K, (j : ℝ) / K) - x‖ ≤ 2 / (K : ℝ) := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]; exact max_le hdx hdy
        have hlip := hd_lip ((i : ℝ) / K, (j : ℝ) / K) x
        have hdif : |d ((i : ℝ) / K, (j : ℝ) / K) - d x| < 1 / 4 := by
          calc _ ≤ 2 * C₁ * ‖((i : ℝ) / K, (j : ℝ) / K) - x‖ := hlip
            _ ≤ 2 * C₁ * (2 / (K : ℝ)) := mul_le_mul_of_nonneg_left hnorm (by positivity)
            _ = 4 * C₁ / (K : ℝ) := by ring
            _ < 1 / 4 := hK_lip
        refine hmem_of_lt (i, j) ?_
        have hsd : |sgnD * d ((i : ℝ) / K, (j : ℝ) / K) - sgnD * d x| < 1 / 4 := by
          rw [← mul_sub, abs_mul]; rcases hsgnD with rfl | rfl <;> simpa using hdif
        dsimp [V] at hx; linarith [(abs_lt.mp hsd).1]
      have hnear_conn : ∀ x ∈ V, ∀ y ∈ V, ‖y - x‖ < 1 / (2 * (K : ℝ)) →
          Relation.ReflTransGen RT (snap x) (snap y) := fun x hx y _ hyx => by
        have hx1 : |(K : ℝ) * y.1 - (K : ℝ) * x.1| < 1 / 2 := by
          have := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le (y - x)) hyx
          rw [show (K : ℝ) * y.1 - (K : ℝ) * x.1 = (K : ℝ) * (y.1 - x.1) by ring, abs_mul, abs_of_pos hKp]
          have := mul_lt_mul_of_pos_left this hKp; field_simp [ne_of_gt hKp] at this; linarith
        have hy1 : |(K : ℝ) * y.2 - (K : ℝ) * x.2| < 1 / 2 := by
          have := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le (y - x)) hyx
          rw [show (K : ℝ) * y.2 - (K : ℝ) * x.2 = (K : ℝ) * (y.2 - x.2) by ring, abs_mul, abs_of_pos hKp]
          have := mul_lt_mul_of_pos_left this hKp; field_simp [ne_of_gt hKp] at this; linarith
        have hfi : |(snap y).1 - (snap x).1| ≤ 1 := by
          have : ((snap y).1 : ℝ) - (snap x).1 < 2 := by linarith [Int.floor_le ((K : ℝ) * y.1), Int.lt_floor_add_one ((K : ℝ) * x.1), (abs_lt.mp hx1).2]
          have : -2 < ((snap y).1 : ℝ) - (snap x).1 := by linarith [Int.floor_le ((K : ℝ) * x.1), Int.lt_floor_add_one ((K : ℝ) * y.1), (abs_lt.mp hx1).1]
          have : (snap y).1 - (snap x).1 < 2 := by exact_mod_cast ‹((snap y).1 : ℝ) - (snap x).1 < 2›
          have : -2 < (snap y).1 - (snap x).1 := by exact_mod_cast ‹-2 < ((snap y).1 : ℝ) - (snap x).1›
          rw [abs_le]; omega
        have hfj : |(snap y).2 - (snap x).2| ≤ 1 := by
          have : ((snap y).2 : ℝ) - (snap x).2 < 2 := by linarith [Int.floor_le ((K : ℝ) * y.2), Int.lt_floor_add_one ((K : ℝ) * x.2), (abs_lt.mp hy1).2]
          have : -2 < ((snap y).2 : ℝ) - (snap x).2 := by linarith [Int.floor_le ((K : ℝ) * x.2), Int.lt_floor_add_one ((K : ℝ) * y.2), (abs_lt.mp hy1).1]
          have : (snap y).2 - (snap x).2 < 2 := by exact_mod_cast ‹((snap y).2 : ℝ) - (snap x).2 < 2›
          have : -2 < (snap y).2 - (snap x).2 := by exact_mod_cast ‹-2 < ((snap y).2 : ℝ) - (snap x).2›
          rw [abs_le]; omega
        let mid : ℤ × ℤ := ((snap y).1, (snap x).2)
        have h0i : |(snap x).1 - (snap x).1| ≤ 1 := by simp [sub_self]
        have h0j : |(snap x).2 - (snap x).2| ≤ 1 := by simp [sub_self]
        have hm0 : snap x ∈ T := hsnap_mem x hx _ _ h0i h0j
        have hmm : mid ∈ T := hsnap_mem x hx _ _ hfi h0j
        have hm1 : snap y ∈ T := hsnap_mem x hx _ _ hfi hfj
        have hs1 : Relation.ReflTransGen RT (snap x) mid := by
          by_cases he : (snap x).1 = (snap y).1
          · have : snap x = mid := Prod.ext he rfl; rw [this]
          · exact Relation.ReflTransGen.single ⟨hm0, hmm, Or.inl ⟨by dsimp [mid]; rw [abs_le] at hfi; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega, rfl⟩⟩
        have hs2 : Relation.ReflTransGen RT mid (snap y) := by
          by_cases he : (snap x).2 = (snap y).2
          · have : mid = snap y := Prod.ext rfl he; rw [this]
          · exact Relation.ReflTransGen.single ⟨hmm, hm1, Or.inr ⟨rfl, by dsimp [mid]; rw [abs_le] at hfj; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega⟩⟩
        exact hs1.trans hs2
      haveI : ConnectedSpace V := isConnected_iff_connectedSpace.mp hV_c
      let A : Set V := {x | Relation.ReflTransGen RT c₁ (snap x.1)}
      have hsym : ∀ {x y : ℤ × ℤ}, Relation.ReflTransGen RT x y → Relation.ReflTransGen RT y x := by
        intro x y h; induction h with
        | refl => exact .refl
        | tail _ hst ih => exact (Relation.ReflTransGen.single ⟨hst.2.1, hst.1, Grid.adj4_symm hst.2.2⟩).trans ih
      have hA_op : IsOpen A := isOpen_iff_mem_nhds.mpr fun x hx => by
        filter_upwards [(continuous_subtype_val.continuousAt (x := x)).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < 1 / (2 * (K : ℝ)))))] with y hy
        exact hx.trans (hnear_conn x.1 x.2 y.1 y.2 (mem_ball_iff_norm.mp hy))
      have hA_cl : IsClosed A := isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun x hx => by
        filter_upwards [(continuous_subtype_val.continuousAt (x := x)).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < 1 / (2 * (K : ℝ)))))] with y hy
        intro hAy; exact hx (hAy.trans (hsym (hnear_conn x.1 x.2 y.1 y.2 (mem_ball_iff_norm.mp hy))))
      have hsnap_c : ∀ c : ℤ × ℤ, snap ((c.1 : ℝ) / K, (c.2 : ℝ) / K) = c := fun ⟨i, j⟩ => by
        dsimp [snap]; rw [mul_div_cancel₀ _ (ne_of_gt hKp), mul_div_cancel₀ _ (ne_of_gt hKp), Int.floor_intCast, Int.floor_intCast]
      rcases isClopen_iff.mp ⟨hA_cl, hA_op⟩ with hemp | huniv
      · exfalso
        have : (⟨((c₁.1 : ℝ) / K, (c₁.2 : ℝ) / K), hc₁⟩ : V) ∈ A := by show Relation.ReflTransGen RT c₁ _; rw [hsnap_c]
        rw [hemp] at this; exact this
      · have : (⟨((c₂.1 : ℝ) / K, (c₂.2 : ℝ) / K), hc₂⟩ : V) ∈ A := by rw [huniv]; trivial
        show Relation.ReflTransGen RT c₁ c₂
        rwa [← hsnap_c c₂]
    intro a ha b hb
    obtain ⟨a', _, hva, hpa⟩ := hto_V a ha
    obtain ⟨b', _, hvb, hpb⟩ := hto_V b hb
    have hmid := hV_chain a' b' hva hvb
    have hsym : ∀ {x y : ℤ × ℤ}, Relation.ReflTransGen RT x y → Relation.ReflTransGen RT y x := by
      intro x y h; induction h with
      | refl => exact .refl
      | tail _ hst ih => exact (Relation.ReflTransGen.single ⟨hst.2.1, hst.1, Grid.adj4_symm hst.2.2⟩).trans ih
    exact hpa.trans (hmid.trans (hsym hpb))
  have hconnS₀ : Grid.Connected4 S₀ :=
    hconn_side S₀ (-1) (Or.inr rfl) (fun c => by norm_num [S₀])
      (by rcases hsgn_cases with hs1 | hsm1
          · exact hV_conn Uneg (-1) (Or.inr rfl) (Or.inr ⟨rfl, by rw [hs1]⟩)
          · exact hV_conn Upos (-1) (Or.inr rfl) (Or.inl ⟨rfl, by rw [hsm1]⟩))
  have hconnCS₀ : Grid.Connected4 S₀ᶜ :=
    hconn_side S₀ᶜ 1 (Or.inl rfl) (fun c => by norm_num [S₀])
      (by rcases hsgn_cases with hs1 | hsm1
          · exact hV_conn Upos 1 (Or.inl rfl) (Or.inl ⟨rfl, by rw [hs1]⟩)
          · exact hV_conn Uneg 1 (Or.inl rfl) (Or.inr ⟨rfl, by rw [hsm1]; norm_num⟩))
  exact ⟨K, α, M_int, S₀, hK4, hK_pos, hKp, hα_pos, rfl, hK_η, hK_α, hK_lip,
    hM_int_pos, fun _ => Iff.rfl, hperS₀, hncS₀, hconnS₀, hconnCS₀, hbotS₀, htopS₀,
    hsq_mono, hseg_x, hseg_y⟩
private lemma homotopy_regular {γ : ℝ → ℝ × ℝ} (sd : SignedDistData γ)
    {K : ℕ} {α : ℝ} {S₀ : Set (ℤ × ℤ)}
    (hK_pos : 0 < K) (hKp : 0 < (K : ℝ)) (hα_pos : 0 < α) (hα_def : α = 10 * sd.C₁ + 10)
    (hK_α : α / (5 * (K : ℝ)) < 1 / 4)
    (hS₀_iff : ∀ c : ℤ × ℤ, c ∈ S₀ ↔ sd.d ((c.1 : ℝ) / K, (c.2 : ℝ) / K) ≤ 0)
    (hncS₀ : Grid.NoCheckerboard S₀)
    (hsq_mono : ∀ (i j : ℤ) (x : ℝ × ℝ),
      (i : ℝ) / K ≤ x.1 → x.1 ≤ ((i : ℝ) + 1) / K →
      (j : ℝ) / K ≤ x.2 → x.2 ≤ ((j : ℝ) + 1) / K →
      |sd.d x| ≤ 1 / 4 →
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y : ℝ × ℝ,
        (i : ℝ) / K ≤ y.1 → y.1 ≤ ((i : ℝ) + 1) / K →
        (j : ℝ) / K ≤ y.2 → y.2 ≤ ((j : ℝ) + 1) / K →
        sd.c₀ / 2 ≤ s * Moser.px sd.d y) ∨
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y : ℝ × ℝ,
        (i : ℝ) / K ≤ y.1 → y.1 ≤ ((i : ℝ) + 1) / K →
        (j : ℝ) / K ≤ y.2 → y.2 ≤ ((j : ℝ) + 1) / K →
        sd.c₀ / 2 ≤ s * Moser.py sd.d y))
    (hseg_x : ∀ (s a b y : ℝ), a < b → (∀ u ∈ Icc a b, 0 < s * Moser.px sd.d (u, y)) → s * sd.d (a, y) < s * sd.d (b, y))
    (hseg_y : ∀ (s a b x : ℝ), a < b → (∀ v ∈ Icc a b, 0 < s * Moser.py sd.d (x, v)) → s * sd.d (x, a) < s * sd.d (x, b))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : ℝ × ℝ}
    (hlev : (1 - t) * GridSmooth.σ0 (-sd.d x / (α / K)) +
      t * GridSmooth.phiS S₀ ((K : ℝ) * x.1 + 1 / 2, (K : ℝ) * x.2 + 1 / 2) = 1 / 2) :
    fderiv ℝ (fun y => (1 - t) * GridSmooth.σ0 (-sd.d y / (α / K)) +
      t * GridSmooth.phiS S₀ ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2)) x ≠ 0 := by
  let C₁ := sd.C₁; let d := sd.d
  have hC₁_pos := sd.hC₁_pos; have hc₀_pos := sd.hc₀_pos
  have hd_sm := sd.hd_sm; have hd_lip := sd.hd_lip
  let gK : ℝ × ℝ → ℝ := fun y => GridSmooth.σ0 (-d y / (α / K))
  let pK : ℝ × ℝ → ℝ := fun y => GridSmooth.phiS S₀ ((K : ℝ) * y.1 + 1 / 2, (K : ℝ) * y.2 + 1 / 2)
  let G : ℝ × (ℝ × ℝ) → ℝ := fun tx => (1 - tx.1) * gK tx.2 + tx.1 * pK tx.2
  have hgK_sm : ContDiff ℝ ∞ gK := GridSmooth.σ0_contDiff.comp (hd_sm.neg.div_const (α / K))
  have hpK_sm : ContDiff ℝ ∞ pK := (GridSmooth.phiS_contDiff S₀).comp
    (((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const))
  have hG_sm : ContDiff ℝ ∞ G :=
    ((contDiff_const.sub contDiff_fst).mul (hgK_sm.comp contDiff_snd)).add
      (contDiff_fst.mul (hpK_sm.comp contDiff_snd))
  change fderiv ℝ (fun y => G (t, y)) x ≠ 0
  change G (t, x) = 1 / 2 at hlev
  by_cases ht1 : t = 1
  · subst ht1
    have hlev1 : GridSmooth.phiS S₀ ((K : ℝ) * x.1 + 1 / 2, (K : ℝ) * x.2 + 1 / 2) = 1 / 2 := by
      simpa [G, pK] using hlev
    have hne := GridSmooth.phiS_grad_ne_zero_of_noCheckerboard (fun i j h => h.elim (hncS₀ i j).1 (hncS₀ i j).2) hlev1
    let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun v => ((K : ℝ) * v.1, (K : ℝ) * v.2)
        invFun := fun v => (v.1 / K, v.2 / K)
        map_add' := fun a b => by ext <;> simp [mul_add]
        map_smul' := fun c a => by ext <;> simp [mul_left_comm]
        left_inv := fun ⟨a, b⟩ => by ext <;> simp [mul_div_cancel_left₀ _ (ne_of_gt hKp)]
        right_inv := fun ⟨a, b⟩ => by ext <;> simp [mul_div_cancel₀ _ (ne_of_gt hKp)]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hfd : fderiv ℝ (fun y => G (1, y)) x =
        (fderiv ℝ (GridSmooth.phiS S₀) ((K : ℝ) * x.1 + 1 / 2, (K : ℝ) * x.2 + 1 / 2)).comp A.toContinuousLinearMap := by
      have heq : (fun y : ℝ × ℝ => G (1, y)) = fun y => GridSmooth.phiS S₀ (A y + (1 / 2, 1 / 2)) :=
        funext fun y => by simp [G, pK, A]
      rw [heq]
      exact ((GridSmooth.phiS_contDiff S₀).differentiable (by simp) _ |>.hasFDerivAt.comp x
        (A.toContinuousLinearMap.hasFDerivAt.add_const (1 / 2, 1 / 2))).fderiv
    intro h0; rw [hfd] at h0; apply hne; apply ContinuousLinearMap.ext; intro v
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L (A.symm v)) h0
  · have h1mt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
    set i := Int.floor ((K : ℝ) * x.1); set j := Int.floor ((K : ℝ) * x.2)
    have hx1 : (i : ℝ) / K ≤ x.1 := (div_le_iff₀ hKp).mpr (by linarith [Int.floor_le ((K : ℝ) * x.1)])
    have hx2 : x.1 ≤ ((i : ℝ) + 1) / K := (le_div_iff₀ hKp).mpr (by linarith [Int.lt_floor_add_one ((K : ℝ) * x.1)])
    have hy1 : (j : ℝ) / K ≤ x.2 := (div_le_iff₀ hKp).mpr (by linarith [Int.floor_le ((K : ℝ) * x.2)])
    have hy2 : x.2 ≤ ((j : ℝ) + 1) / K := (le_div_iff₀ hKp).mpr (by linarith [Int.lt_floor_add_one ((K : ℝ) * x.2)])
    have hcorner_lip : ∀ a b : ℤ, (a = i ∨ a = i + 1) → (b = j ∨ b = j + 1) →
        |d ((a : ℝ) / K, (b : ℝ) / K) - d x| ≤ 2 * C₁ / K := fun a b ha hb => by
      have hstepK : ((i : ℝ) + 1) / K - (i : ℝ) / K = 1 / K := by ring
      have hstepKy : ((j : ℝ) + 1) / K - (j : ℝ) / K = 1 / K := by ring
      have hda : |(a : ℝ) / K - x.1| ≤ 1 / K := by rcases ha with rfl | rfl <;> push_cast <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdb : |(b : ℝ) / K - x.2| ≤ 1 / K := by rcases hb with rfl | rfl <;> push_cast <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hn : ‖((a : ℝ) / K, (b : ℝ) / K) - x‖ ≤ 1 / K := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]; exact max_le hda hdb
      calc _ ≤ 2 * C₁ * ‖((a : ℝ) / K, (b : ℝ) / K) - x‖ := hd_lip _ _
        _ ≤ 2 * C₁ * (1 / K) := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 2 * C₁ / K := by ring
    by_cases hg0 : gK x = 0
    · exfalso
      have hlo : α / (5 * K) ≤ d x := by
        by_contra hlt; push Not at hlt
        have harg : -1 / 5 < -d x / (α / K) := by rw [lt_div_iff₀ (by positivity)]; linarith [show α / (5 * K) = (α / K) / 5 by ring]
        have : 0 < GridSmooth.σ0 (-d x / (α / K)) := by
          by_cases hc : 1 / 5 ≤ -d x / (α / K)
          · rw [GridSmooth.σ0_one hc]; norm_num
          · have := GridSmooth.σ0_strictMono_Ioo (a := -1 / 5) (b := -d x / (α / K)) le_rfl (le_of_not_ge hc) harg
            rw [GridSmooth.σ0_zero le_rfl] at this; exact this
        exact (ne_of_gt this) hg0
      have hnotS : ∀ a b : ℤ, (a = i ∨ a = i + 1) → (b = j ∨ b = j + 1) → (a, b) ∉ S₀ := fun a b ha hb => by
        have hl := hcorner_lip a b ha hb
        have : 0 < d ((a : ℝ) / K, (b : ℝ) / K) := by
          have hαK : α / (5 * (K : ℝ)) = (2 * C₁ + 2) / (K : ℝ) := by rw [hα_def]; field_simp [ne_of_gt hKp]; ring
          have hdx_ge : (2 * C₁ + 2) / (K : ℝ) ≤ d x := by linarith
          have hdifK : (2 * C₁ + 2) / (K : ℝ) - 2 * C₁ / (K : ℝ) = 2 / (K : ℝ) := by ring
          linarith [(abs_le.mp hl).1, div_pos (by norm_num : (0 : ℝ) < 2) hKp]
        rw [hS₀_iff]; linarith
      have hp0 : pK x = 0 := by
        simpa [pK] using phiS_K_const_on_sq S₀ hK_pos i j hx1 hx2 hy1 hy2 false
          (by simp [hnotS i j (Or.inl rfl) (Or.inl rfl)]) (by simp [hnotS (i + 1) j (Or.inr rfl) (Or.inl rfl)])
          (by simp [hnotS i (j + 1) (Or.inl rfl) (Or.inr rfl)]) (by simp [hnotS (i + 1) (j + 1) (Or.inr rfl) (Or.inr rfl)])
      dsimp [G] at hlev; rw [hg0, hp0] at hlev; linarith
    · by_cases hg1 : gK x = 1
      · exfalso
        have hhi : d x ≤ -(α / (5 * K)) := by
          by_contra hgt; push Not at hgt
          have harg : -d x / (α / K) < 1 / 5 := by rw [div_lt_iff₀ (by positivity)]; linarith [show α / (5 * K) = (α / K) / 5 by ring]
          have : GridSmooth.σ0 (-d x / (α / K)) < 1 := by
            by_cases hc : -d x / (α / K) ≤ -1 / 5
            · rw [GridSmooth.σ0_zero hc]; norm_num
            · have := GridSmooth.σ0_strictMono_Ioo (a := -d x / (α / K)) (b := 1 / 5) (le_of_not_ge hc) le_rfl harg
              rw [GridSmooth.σ0_one le_rfl] at this; exact this
          exact (ne_of_lt this) hg1
        have hinS : ∀ a b : ℤ, (a = i ∨ a = i + 1) → (b = j ∨ b = j + 1) → (a, b) ∈ S₀ := fun a b ha hb => by
          have hl := hcorner_lip a b ha hb
          have : d ((a : ℝ) / K, (b : ℝ) / K) ≤ 0 := by
            have hαK : α / (5 * (K : ℝ)) = (2 * C₁ + 2) / (K : ℝ) := by rw [hα_def]; field_simp [ne_of_gt hKp]; ring
            have hdx_le : d x ≤ -((2 * C₁ + 2) / (K : ℝ)) := by linarith
            have hdifK : (2 * C₁ + 2) / (K : ℝ) - 2 * C₁ / (K : ℝ) = 2 / (K : ℝ) := by ring
            linarith [(abs_le.mp hl).2, div_pos (by norm_num : (0 : ℝ) < 2) hKp]
          exact (hS₀_iff _).mpr this
        have hp1 : pK x = 1 := by
          simpa [pK] using phiS_K_const_on_sq S₀ hK_pos i j hx1 hx2 hy1 hy2 true
            (by simp [hinS i j (Or.inl rfl) (Or.inl rfl)]) (by simp [hinS (i + 1) j (Or.inr rfl) (Or.inl rfl)])
            (by simp [hinS i (j + 1) (Or.inl rfl) (Or.inr rfl)]) (by simp [hinS (i + 1) (j + 1) (Or.inr rfl) (Or.inr rfl)])
        dsimp [G] at hlev; rw [hg1, hp1] at hlev; linarith
      ·
        have hσ_in : -1 / 5 < -d x / (α / K) ∧ -d x / (α / K) < 1 / 5 :=
          GridSmooth.σ0_mem_Ioo_iff.mp ⟨lt_of_le_of_ne (GridSmooth.σ0_nonneg _) (Ne.symm hg0),
            lt_of_le_of_ne (GridSmooth.σ0_le_one _) hg1⟩
        have hdx_bd : |d x| ≤ 1 / 4 := by
          have h1 := (lt_div_iff₀ (by positivity : 0 < α / K)).mp hσ_in.1
          have h2 := (div_lt_iff₀ (by positivity : 0 < α / K)).mp hσ_in.2
          exact abs_le.mpr ⟨by linarith [show (α / K) / 5 = α / (5 * K) by ring],
            by linarith [show (α / K) / 5 = α / (5 * K) by ring]⟩
        have hσ'_pos : 0 < deriv GridSmooth.σ0 (-d x / (α / K)) := GridSmooth.σ0_deriv_pos hσ_in.1 hσ_in.2
        have hstep_x : (i : ℝ) / K < ((i : ℝ) + 1) / K := by gcongr; linarith
        have hstep_y : (j : ℝ) / K < ((j : ℝ) + 1) / K := by gcongr; linarith
        rcases hsq_mono i j x hx1 hx2 hy1 hy2 hdx_bd with ⟨s, hs, hpx⟩ | ⟨s, hs, hpy⟩
        · have hpx_g : s * Moser.px gK x < 0 := by
            have hd1 := (GridSmooth.σ0_contDiff.differentiable (by simp) (-d x / (α / K))).hasDerivAt.comp x.1
              (((Moser.hasDerivAt_px hd_sm x.1 x.2).neg).div_const (α / K))
            have hval := (Moser.hasDerivAt_px hgK_sm x.1 x.2).unique hd1
            rw [hval]
            have hpos_d : 0 < s * Moser.px d x := lt_of_lt_of_le (by positivity) (hpx x hx1 hx2 hy1 hy2)
            have hfac : 0 < deriv GridSmooth.σ0 (-d x / (α / K)) / (α / K) := div_pos hσ'_pos (by positivity)
            calc s * (deriv GridSmooth.σ0 (-d x / (α / K)) * (-Moser.px d x / (α / K)))
                = -(deriv GridSmooth.σ0 (-d x / (α / K)) / (α / K)) * (s * Moser.px d x) := by ring
              _ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hfac) hpos_d
          have hmono_edge : ∀ b : ℤ, b = j ∨ b = j + 1 →
              s * ((if (i + 1, b) ∈ S₀ then (1 : ℝ) else 0) - (if (i, b) ∈ S₀ then 1 else 0)) ≤ 0 := fun b hb => by
            have hord := hseg_x s ((i : ℝ) / K) (((i : ℝ) + 1) / K) ((b : ℝ) / K) hstep_x fun u hu =>
              lt_of_lt_of_le (by positivity) (hpx (u, _) hu.1 hu.2 (by rcases hb with rfl | rfl <;> push_cast <;> linarith)
                (by rcases hb with rfl | rfl <;> push_cast <;> linarith))
            by_cases ha0 : (i, b) ∈ S₀ <;> by_cases ha1 : (i + 1, b) ∈ S₀
            · simp [ha0, ha1]
            · rcases hs with rfl | rfl <;> simp [ha0, ha1]
              exfalso; rw [hS₀_iff] at ha0 ha1; push_cast at ha1; linarith
            · rcases hs with rfl | rfl <;> simp [ha0, ha1]
              exfalso; rw [hS₀_iff] at ha0 ha1; push_cast at ha1; linarith
            · simp [ha0, ha1]
          have hpx_p : s * Moser.px pK x ≤ 0 := phiS_K_px_sign S₀ hK_pos i j s hs hx1 hx2 hy1 hy2
            (hmono_edge j (Or.inl rfl)) (hmono_edge (j + 1) (Or.inr rfl))
          have hpx_G : s * Moser.px (fun y => G (t, y)) x < 0 := by
            have hGt_sm : ContDiff ℝ ∞ (fun y => G (t, y)) := hG_sm.comp (contDiff_const.prodMk contDiff_id)
            have hd := ((Moser.hasDerivAt_px hgK_sm x.1 x.2).const_mul (1 - t)).add
              ((Moser.hasDerivAt_px hpK_sm x.1 x.2).const_mul t)
            rw [(Moser.hasDerivAt_px hGt_sm x.1 x.2).unique hd]
            nlinarith [ht.1]
          intro h0; have : Moser.px (fun y => G (t, y)) x = 0 := by dsimp [Moser.px]; rw [h0]; simp
          rw [this, mul_zero] at hpx_G; exact lt_irrefl 0 hpx_G
        · have hpy_g : s * Moser.py gK x < 0 := by
            have hd1 := (GridSmooth.σ0_contDiff.differentiable (by simp) (-d x / (α / K))).hasDerivAt.comp x.2
              (((Moser.hasDerivAt_py hd_sm x.1 x.2).neg).div_const (α / K))
            have hval := (Moser.hasDerivAt_py hgK_sm x.1 x.2).unique hd1
            rw [hval]
            have hpos_d : 0 < s * Moser.py d x := lt_of_lt_of_le (by positivity) (hpy x hx1 hx2 hy1 hy2)
            have hfac : 0 < deriv GridSmooth.σ0 (-d x / (α / K)) / (α / K) := div_pos hσ'_pos (by positivity)
            calc s * (deriv GridSmooth.σ0 (-d x / (α / K)) * (-Moser.py d x / (α / K)))
                = -(deriv GridSmooth.σ0 (-d x / (α / K)) / (α / K)) * (s * Moser.py d x) := by ring
              _ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hfac) hpos_d
          have hmono_edge : ∀ a : ℤ, a = i ∨ a = i + 1 →
              s * ((if (a, j + 1) ∈ S₀ then (1 : ℝ) else 0) - (if (a, j) ∈ S₀ then 1 else 0)) ≤ 0 := fun a ha => by
            have hord := hseg_y s ((j : ℝ) / K) (((j : ℝ) + 1) / K) ((a : ℝ) / K) hstep_y fun v hv =>
              lt_of_lt_of_le (by positivity) (hpy (_, v) (by rcases ha with rfl | rfl <;> push_cast <;> linarith)
                (by rcases ha with rfl | rfl <;> push_cast <;> linarith) hv.1 hv.2)
            by_cases hb0 : (a, j) ∈ S₀ <;> by_cases hb1 : (a, j + 1) ∈ S₀
            · simp [hb0, hb1]
            · rcases hs with rfl | rfl <;> simp [hb0, hb1]
              exfalso; rw [hS₀_iff] at hb0 hb1; push_cast at hb1; linarith
            · rcases hs with rfl | rfl <;> simp [hb0, hb1]
              exfalso; rw [hS₀_iff] at hb0 hb1; push_cast at hb1; linarith
            · simp [hb0, hb1]
          have hpy_p : s * Moser.py pK x ≤ 0 := phiS_K_py_sign S₀ hK_pos i j s hs hx1 hx2 hy1 hy2
            (hmono_edge i (Or.inl rfl)) (hmono_edge (i + 1) (Or.inr rfl))
          have hpy_G : s * Moser.py (fun y => G (t, y)) x < 0 := by
            have hGt_sm : ContDiff ℝ ∞ (fun y => G (t, y)) := hG_sm.comp (contDiff_const.prodMk contDiff_id)
            have hd := ((Moser.hasDerivAt_py hgK_sm x.1 x.2).const_mul (1 - t)).add
              ((Moser.hasDerivAt_py hpK_sm x.1 x.2).const_mul t)
            rw [(Moser.hasDerivAt_py hGt_sm x.1 x.2).unique hd]
            nlinarith [ht.1]
          intro h0; have : Moser.py (fun y => G (t, y)) x = 0 := by dsimp [Moser.py]; rw [h0]; simp
          rw [this, mul_zero] at hpy_G; exact lt_irrefl 0 hpy_G
theorem smooth_curve_to_polyomino {γ : ℝ → ℝ × ℝ}
    (hsm : ContDiff ℝ ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t + (1, 0))
    (hinj_cyl : ∀ t₁ t₂ (k : ℤ), γ t₁ = γ t₂ + ((k : ℝ), 0) → ∃ m : ℤ, t₁ = t₂ + m)
    (himm : ∀ t, deriv (fun s => (γ s).1) t ≠ 0 ∨ deriv (fun s => (γ s).2) t ≠ 0)
    (hsep :
      ∃ (δ M : ℝ) (Upos Uneg : Set (ℝ × ℝ)),
        0 < δ ∧ 0 < M ∧
        IsOpen Upos ∧ IsOpen Uneg ∧ Disjoint Upos Uneg ∧
        IsConnected Upos ∧ IsConnected Uneg ∧
        Upos ∪ Uneg = (range γ)ᶜ ∧
        (∀ t₁ t₂ s₁ s₂, |s₁| < δ → |s₂| < δ →
          Winding.tubMap γ (t₁, s₁) = Winding.tubMap γ (t₂, s₂) → (∃ k : ℤ, t₁ = t₂ + k) ∧ s₁ = s₂) ∧
        Winding.tubMap γ '' (univ ×ˢ Ioo 0 δ) ⊆ Upos ∧
        Winding.tubMap γ '' (univ ×ˢ Ioo (-δ) 0) ⊆ Uneg ∧
        (∀ t : ℝ, |(γ t).2| ≤ M) ∧
        ((∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Upos) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Uneg) ∨
         (∀ z : ℝ × ℝ, M + 1 ≤ z.2 → z ∈ Uneg) ∧ (∀ z : ℝ × ℝ, z.2 ≤ -(M + 1) → z ∈ Upos))) :
    ∃ (Φ Φinv : ℝ × (ℝ × ℝ) → ℝ × ℝ) (R : ℝ),
      0 < R ∧ ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φinv ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ t x, Φinv (t, Φ (t, x)) = x) ∧
      (∀ t x, Φ (t, Φinv (t, x)) = x) ∧
      (∀ t q p, Φ (t, (q + 1, p)) = Φ (t, (q, p)) + (1, 0)) ∧
      (∀ t q p, R ≤ |p| → Φ (t, (q, p)) = (q, p)) ∧
      (fun x => Φ (1, x)) '' range γ = {x : ℝ × ℝ | x.2 = 0} := by
  obtain ⟨sd⟩ := exists_signed_dist hsm hper hinj_cyl himm hsep
  let R₀ := sd.R₀; let C₁ := sd.C₁; let d := sd.d
  have hR₀_pos := sd.hR₀_pos; have hC₁_pos := sd.hC₁_pos; have hc₀_pos := sd.hc₀_pos
  have hd_per := sd.hd_per; have hd_sm := sd.hd_sm; have hd_zero_iff := sd.hd_zero_iff
  have hd_top := sd.hd_top; have hd_bot := sd.hd_bot; have hd_lip := sd.hd_lip
  obtain ⟨K, α, M_int, S₀, hK4, hK_pos, hKp, hα_pos, hα_def, hK_η, hK_α, hK_lip,
    hM_int_pos, hS₀_iff, hperS₀, hncS₀, hconnS₀, hconnCS₀, hbotS₀, htopS₀,
    hsq_mono, hseg_x, hseg_y⟩ := exists_polyomino_approx sd
  let gK : ℝ × ℝ → ℝ := fun x => GridSmooth.σ0 (-d x / (α / K))
  let pK : ℝ × ℝ → ℝ := fun x => GridSmooth.phiS S₀ ((K : ℝ) * x.1 + 1 / 2, (K : ℝ) * x.2 + 1 / 2)
  let G : ℝ × (ℝ × ℝ) → ℝ := fun tx => (1 - tx.1) * gK tx.2 + tx.1 * pK tx.2
  have hgK_sm : ContDiff ℝ ∞ gK := GridSmooth.σ0_contDiff.comp (hd_sm.neg.div_const (α / K))
  have hpK_sm : ContDiff ℝ ∞ pK := (GridSmooth.phiS_contDiff S₀).comp
    (((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const))
  have hG_sm : ContDiff ℝ ∞ G :=
    ((contDiff_const.sub contDiff_fst).mul (hgK_sm.comp contDiff_snd)).add
      (contDiff_fst.mul (hpK_sm.comp contDiff_snd))
  have hG_per : ∀ t q p, G (t, (q + 1, p)) = G (t, (q, p)) := fun t q p => by
    dsimp [G, gK, pK, d]
    rw [hd_per q p, show (K : ℝ) * (q + 1) + 1 / 2 = ((K : ℝ) * q + 1 / 2) + (K : ℤ) by push_cast; ring]
    rw [GridSmooth.phiS_periodic hperS₀ (((K : ℝ) * q + 1 / 2), ((K : ℝ) * p + 1 / 2))]
  have hR1 : 0 < R₀ + 1 := by positivity
  have hG_dt0 : ∀ t q p, R₀ + 1 ≤ |p| → deriv (fun s => G (s, (q, p))) t = 0 := fun t q p hp => by
    have heq_gp : gK (q, p) = pK (q, p) := by
      set i := Int.floor ((K : ℝ) * q); set j := Int.floor ((K : ℝ) * p)
      have hx1 : (i : ℝ) / K ≤ q := (div_le_iff₀ hKp).mpr (by linarith [Int.floor_le ((K : ℝ) * q)])
      have hx2 : q ≤ ((i : ℝ) + 1) / K := (le_div_iff₀ hKp).mpr (by linarith [Int.lt_floor_add_one ((K : ℝ) * q)])
      have hy1 : (j : ℝ) / K ≤ p := (div_le_iff₀ hKp).mpr (by linarith [Int.floor_le ((K : ℝ) * p)])
      have hy2 : p ≤ ((j : ℝ) + 1) / K := (le_div_iff₀ hKp).mpr (by linarith [Int.lt_floor_add_one ((K : ℝ) * p)])
      rcases le_abs.mp hp with hpos | hneg
      · have hα_lt : α / (5 * (K : ℝ)) < 1 / 2 := by linarith
        have hg0 : gK (q, p) = 0 := by
          dsimp [gK, d]; rw [hd_top (q, p) (by linarith)]
          exact GridSmooth.σ0_zero (by
            have : -(1 / 2 : ℝ) / (α / K) ≤ -1 / 5 := by rw [div_le_iff₀ (by positivity)]; linarith [show α / (5 * K) = (α / K) / 5 by ring]
            exact this)
        have hcorner : ∀ a b : ℤ, b = j ∨ b = j + 1 → (a, b) ∉ S₀ := fun a b hb => by
          have hb_ge : R₀ ≤ (b : ℝ) / K := by
            have h1K : 1 / (K : ℝ) < 1 := (div_lt_one hKp).mpr (by exact_mod_cast (by omega : 1 < K))
            have hjp : p - 1 / (K : ℝ) ≤ (j : ℝ) / K := by
              have : ((j : ℝ) + 1) / K = (j : ℝ) / K + 1 / K := by ring
              linarith
            rcases hb with rfl | rfl
            · linarith
            · push_cast
              have : ((j : ℝ) + 1) / K = (j : ℝ) / K + 1 / K := by ring
              linarith [div_pos zero_lt_one hKp]
          rw [hS₀_iff]; rw [hd_top _ hb_ge]; norm_num
        have hp0 := phiS_K_const_on_sq S₀ hK_pos i j (x := (q, p)) hx1 hx2 hy1 hy2 false
          (by simp [hcorner i j (Or.inl rfl)]) (by simp [hcorner (i + 1) j (Or.inl rfl)])
          (by simp [hcorner i (j + 1) (Or.inr rfl)]) (by simp [hcorner (i + 1) (j + 1) (Or.inr rfl)])
        rw [hg0]; simpa [pK] using hp0.symm
      · have hα_lt : α / (5 * (K : ℝ)) < 1 / 2 := by linarith
        have hg1 : gK (q, p) = 1 := by
          dsimp [gK, d]; rw [hd_bot (q, p) (by linarith)]
          exact GridSmooth.σ0_one (by
            rw [le_div_iff₀ (by positivity)]; linarith [show α / (5 * K) = (α / K) / 5 by ring])
        have hcorner : ∀ a b : ℤ, b = j ∨ b = j + 1 → (a, b) ∈ S₀ := fun a b hb => by
          have hb_le : (b : ℝ) / K ≤ -R₀ := by
            have h1K : 1 / (K : ℝ) < 1 := (div_lt_one hKp).mpr (by exact_mod_cast (by omega : 1 < K))
            have hjp : ((j : ℝ) + 1) / K ≤ p + 1 / (K : ℝ) := by
              have : ((j : ℝ) + 1) / K = (j : ℝ) / K + 1 / K := by ring
              linarith
            rcases hb with rfl | rfl
            · have : ((j : ℝ) + 1) / K = (j : ℝ) / K + 1 / K := by ring
              linarith [div_pos zero_lt_one hKp]
            · push_cast; linarith
          rw [hS₀_iff]; rw [hd_bot _ hb_le]; norm_num
        have hp1 := phiS_K_const_on_sq S₀ hK_pos i j (x := (q, p)) hx1 hx2 hy1 hy2 true
          (by simp [hcorner i j (Or.inl rfl)]) (by simp [hcorner (i + 1) j (Or.inl rfl)])
          (by simp [hcorner i (j + 1) (Or.inr rfl)]) (by simp [hcorner (i + 1) (j + 1) (Or.inr rfl)])
        rw [hg1]; simpa [pK] using hp1.symm
    have hconst : (fun s => G (s, (q, p))) = fun _ => gK (q, p) := funext fun s => by dsimp [G]; rw [heq_gp]; ring
    rw [hconst, deriv_const]
  have hG_reg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℝ, G (t, x) = 1 / 2 →
      fderiv ℝ (fun y => G (t, y)) x ≠ 0 := fun _ ht _ hlev =>
    homotopy_regular sd hK_pos hKp hα_pos hα_def hK_α hS₀_iff hncS₀ hsq_mono hseg_x hseg_y ht hlev
  obtain ⟨Φ₁, Φ₁inv, hΦ₁_sm, hΦ₁inv_sm, hΦ₁_0, hleft₁, hright₁, hper₁, hsupp₁, hend₁⟩ :=
    ehresmann_isotopy (G := G) (c := 1 / 2) (R₀ := R₀ + 1) hR1 hG_sm hG_per hG_dt0 hG_reg
  have hlev0 : {x : ℝ × ℝ | G (0, x) = 1 / 2} = range γ := by
    ext x; simp only [G, sub_zero, one_mul, zero_mul, add_zero, gK, Set.mem_setOf_eq, ← hd_zero_iff]
    constructor
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : 0 < -d x / (α / K) := div_pos (neg_pos.mpr hlt) (by positivity)
        have h1 := GridSmooth.σ0_strictMono_Ioo (a := 0) (b := min (-d x / (α / K)) (1 / 5)) (by norm_num) (min_le_right _ _) (lt_min hpos (by norm_num))
        rw [GridSmooth.σ0_val_zero] at h1
        have h2 : GridSmooth.σ0 (min (-d x / (α / K)) (1 / 5)) ≤ GridSmooth.σ0 (-d x / (α / K)) := by
          by_cases hc : 1 / 5 ≤ -d x / (α / K); rw [GridSmooth.σ0_one hc]; exact GridSmooth.σ0_le_one _; rw [min_eq_left (le_of_not_ge hc)]
        linarith
      · have hneg : -d x / (α / K) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hgt) (by positivity)
        have h1 := GridSmooth.σ0_strictMono_Ioo (a := max (-d x / (α / K)) (-1 / 5)) (b := 0) (le_max_right _ _) (by norm_num) (max_lt hneg (by norm_num))
        rw [GridSmooth.σ0_val_zero] at h1
        have h2 : GridSmooth.σ0 (-d x / (α / K)) ≤ GridSmooth.σ0 (max (-d x / (α / K)) (-1 / 5)) := by
          by_cases hc : -d x / (α / K) ≤ -1 / 5; rw [GridSmooth.σ0_zero hc]; exact GridSmooth.σ0_nonneg _; rw [max_eq_left (le_of_not_ge hc)]
        linarith
    · intro h; dsimp only [d]; rw [h]; simp [GridSmooth.σ0_val_zero]
  rw [hlev0] at hend₁
  obtain ⟨Φ₂, Φ₂inv, R₂, hR₂, hΦ₂_sm, hΦ₂inv_sm, hΦ₂_0, hleft₂, hright₂, hper₂, hsupp₂, hend₂⟩ :=
    polyomino_straighten_isotopy (N := (K : ℤ)) (M := M_int) (S := S₀) (by exact_mod_cast hK4) hM_int_pos hperS₀ hncS₀ hconnS₀ hconnCS₀ hbotS₀ htopS₀
  let A : ℝ × ℝ → ℝ × ℝ := fun x => (x.1 + 1 / (2 * (K : ℝ)), (K : ℝ) * x.2 + 1 / 2)
  let Ainv : ℝ × ℝ → ℝ × ℝ := fun x => (x.1 - 1 / (2 * (K : ℝ)), (x.2 - 1 / 2) / K)
  let Ψ₂ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tx => Ainv (Φ₂ (tx.1, A tx.2))
  let Ψ₂inv : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tx => Ainv (Φ₂inv (tx.1, A tx.2))
  have hAA : ∀ x, A (Ainv x) = x := fun ⟨u, v⟩ => Prod.ext (by dsimp [A, Ainv]; ring) (by dsimp [A, Ainv]; field_simp [ne_of_gt hKp]; ring)
  have hAA' : ∀ x, Ainv (A x) = x := fun ⟨u, v⟩ => Prod.ext (by dsimp [A, Ainv]; ring) (by dsimp [A, Ainv]; field_simp [ne_of_gt hKp]; ring)
  have hA_sm : ContDiff ℝ ∞ A := (contDiff_fst.add contDiff_const).prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
  have hAinv_sm : ContDiff ℝ ∞ Ainv := (contDiff_fst.sub contDiff_const).prodMk ((contDiff_snd.sub contDiff_const).div_const (K : ℝ))
  have hlev1_eq : A '' {x : ℝ × ℝ | G (1, x) = 1 / 2} = {y : ℝ × ℝ | GridSmooth.phiS S₀ (y.1 * K, y.2) = 1 / 2} := by
    ext ⟨u, v⟩; constructor
    · rintro ⟨⟨q, p⟩, hqp, heq⟩
      cases Prod.mk.inj heq with | intro h1 h2 =>
      dsimp [G, pK] at hqp
      change GridSmooth.phiS S₀ (u * (K : ℝ), v) = 1 / 2
      have harg : (u * (K : ℝ), v) = ((K : ℝ) * q + 1 / 2, (K : ℝ) * p + 1 / 2) :=
        Prod.ext (by dsimp at h1; rw [← h1]; field_simp [ne_of_gt hKp]) (by dsimp at h2; exact h2.symm)
      rw [harg]
      linarith
    · intro h
      refine ⟨Ainv (u, v), ?_, hAA (u, v)⟩
      dsimp [G, pK, Ainv]
      have hx_eq : (K : ℝ) * (u - 1 / (2 * (K : ℝ))) + 1 / 2 = u * (K : ℝ) := by field_simp [ne_of_gt hKp]; ring
      have hy_eq : (K : ℝ) * ((v - 1 / 2) / (K : ℝ)) + 1 / 2 = v := by field_simp [ne_of_gt hKp]; ring
      rw [hx_eq, hy_eq]; dsimp at h; linarith
  have hΨ₂_end : (fun x => Ψ₂ (1, x)) '' {x : ℝ × ℝ | G (1, x) = 1 / 2} = {x : ℝ × ℝ | x.2 = -1 / (2 * (K : ℝ))} := by
    have hcomp : (fun x => Ψ₂ (1, x)) = Ainv ∘ (fun y => Φ₂ (1, y)) ∘ A := rfl
    simp only [Int.cast_natCast] at hend₂
    rw [hcomp, Set.image_comp, Set.image_comp, hlev1_eq, hend₂]
    ext ⟨q, p⟩; constructor
    · rintro ⟨⟨u, v⟩, hv, heq⟩; dsimp at hv; subst hv
      cases Prod.mk.inj heq with | intro _ h2 => change p = _; dsimp [Ainv] at h2; rw [← h2]; ring
    · intro hp; dsimp at hp; refine ⟨A (q, p), by dsimp [A]; rw [hp]; field_simp [ne_of_gt hKp]; ring, hAA' (q, p)⟩
  obtain ⟨Φ₃, Φ₃inv, R₃, hR₃, hΦ₃_sm, hΦ₃inv_sm, hΦ₃_0, hleft₃, hright₃, hper₃, hsupp₃, hend₃⟩ :=
    vertical_shift_isotopy (-1 / (2 * (K : ℝ)))
  let Φ₁₂ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tx => Ψ₂ (Moser.smoothStep tx.1, Φ₁ (Moser.smoothStep tx.1, tx.2))
  let Φ₁₂inv : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun tx => Φ₁inv (Moser.smoothStep tx.1, Ψ₂inv (Moser.smoothStep tx.1, tx.2))
  set R_tot : ℝ := max (max (R₀ + 2) ((R₂ + 1) / K)) R₃
  have hR_tot : 0 < R_tot := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hΨ₂_supp : ∀ t q p, (R₂ + 1) / K ≤ |p| → Ψ₂ (t, (q, p)) = (q, p) := fun t q p hp => by
    have hbig : R₂ ≤ |(K : ℝ) * p + 1 / 2| := by
      have h1 : R₂ + 1 ≤ (K : ℝ) * |p| := (div_le_iff₀ hKp).mp hp |> fun h => by linarith
      have := abs_sub_abs_le_abs_sub ((K : ℝ) * p) (-(1 / 2 : ℝ))
      rw [sub_neg_eq_add, abs_mul, abs_of_pos hKp, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      linarith
    dsimp [Ψ₂, A]; rw [hsupp₂ t _ _ hbig]; exact hAA' (q, p)
  refine ⟨fun tx => Φ₃ (Moser.smoothStep tx.1, Φ₁₂ tx),
    fun tx => Φ₁₂inv (tx.1, Φ₃inv (Moser.smoothStep tx.1, tx.2)),
    R_tot, hR_tot,
    hΦ₃_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk
      (hAinv_sm.comp (hΦ₂_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk
        (hA_sm.comp (hΦ₁_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk contDiff_snd))))))),
    hΦ₁inv_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk
      (hAinv_sm.comp (hΦ₂inv_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk
        (hA_sm.comp (hΦ₃inv_sm.comp ((Moser.smoothStep_contDiff.comp contDiff_fst).prodMk contDiff_snd))))))),
    fun x => by simp [Φ₁₂, Ψ₂, Moser.smoothStep_zero_of_le le_rfl, hΦ₁_0, hΦ₂_0, hΦ₃_0, hAA'],
    fun t x => by simp [Φ₁₂, Φ₁₂inv, Ψ₂, Ψ₂inv, hleft₃, hAA, hleft₂, hAA', hleft₁],
    fun t x => by simp [Φ₁₂, Φ₁₂inv, Ψ₂, Ψ₂inv, hright₁, hAA, hright₂, hAA', hright₃],
    fun t q p => by
      have h1 := hper₁ (Moser.smoothStep t) q p
      have h2 : Ψ₂ (Moser.smoothStep t, Φ₁ (Moser.smoothStep t, (q, p)) + (1, 0)) =
          Ψ₂ (Moser.smoothStep t, Φ₁ (Moser.smoothStep t, (q, p))) + (1, 0) := by
        dsimp [Ψ₂, A, Ainv]
        rw [show (Φ₁ (Moser.smoothStep t, (q, p))).1 + 1 + 1 / (2 * (K : ℝ)) =
            ((Φ₁ (Moser.smoothStep t, (q, p))).1 + 1 / (2 * (K : ℝ))) + 1 by ring,
            show (Φ₁ (Moser.smoothStep t, (q, p))).2 + 0 = (Φ₁ (Moser.smoothStep t, (q, p))).2 by ring,
            hper₂]
        exact Prod.ext (by dsimp; ring) (by dsimp; ring)
      change Φ₃ (Moser.smoothStep t, Ψ₂ (Moser.smoothStep t, Φ₁ (Moser.smoothStep t, (q + 1, p)))) = _
      rw [h1, h2]
      have hp3 := hper₃ (Moser.smoothStep t)
        (Ψ₂ (Moser.smoothStep t, Φ₁ (Moser.smoothStep t, (q, p)))).1
        (Ψ₂ (Moser.smoothStep t, Φ₁ (Moser.smoothStep t, (q, p)))).2
      simpa [Prod.add_def] using hp3,
    fun t q p hp => by
      have h1 := hsupp₁ (Moser.smoothStep t) q p (by have : R₀ + 2 ≤ |p| := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp; linarith)
      have h2 := hΨ₂_supp (Moser.smoothStep t) q p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp)
      have h3 := hsupp₃ (Moser.smoothStep t) q p (le_trans (le_max_right _ _) hp)
      change Φ₃ (Moser.smoothStep t, Ψ₂ (Moser.smoothStep t, Φ₁ (Moser.smoothStep t, (q, p)))) = (q, p)
      rw [h1, h2, h3],
    by
      change (fun x => Φ₃ (Moser.smoothStep 1, Ψ₂ (Moser.smoothStep 1, Φ₁ (Moser.smoothStep 1, x)))) '' range γ = _
      rw [Moser.smoothStep_one_of_ge le_rfl]
      change ((fun x => Φ₃ (1, x)) ∘ (fun x => Ψ₂ (1, x)) ∘ (fun x => Φ₁ (1, x))) '' range γ = _
      rw [Set.image_comp, Set.image_comp, hend₁, hΨ₂_end, hend₃]⟩
end SmoothToPolySec
end HeliumNearbyLag1D.Pipeline
theorem OMA.solution : OMA.R_wp_nearby_lagrangian_conjecture_R1_H1_R1.H3 := by
  intro γ hsm hper hinj_cyl himm hsep
  exact HeliumNearbyLag1D.Pipeline.smooth_curve_to_polyomino hsm hper hinj_cyl himm hsep
