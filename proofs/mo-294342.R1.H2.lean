import OMAReductions.R_mo_294342_R1

-- Credit: @longvvy

open OMA.S_mo_294342 OMA.R_mo_294342_R1
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section
namespace BallPerturbation

abbrev S := Metric.sphere (0 : Space) 1

lemma unit (u : S) : ‖(u : Space)‖ = 1 := by
  simp

def body (f : Space → ℝ) (e : ℝ) : Set Space :=
  {x | ∀ u : Space, ‖u‖ = 1 → ⟪x, u⟫ ≤ 1 + e * f u}

variable {f : Space → ℝ} {e : ℝ}

lemma body_closed : IsClosed (body f e) := by
  unfold body
  simp only [ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma body_convex : Convex ℝ (body f e) := by
  intro x hx y hy a b ha hb hab u hu
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx u hu) ha)
    (mul_le_mul_of_nonneg_left (hy u hu) hb)).trans_eq (by rw [← add_mul, hab, one_mul])

structure Bounds (f : Space → ℝ) (L : ℝ) : Prop where
  one : 1 ≤ L
  val : ∀ u, ‖u‖ = 1 → |f u| ≤ L
  rad : ∀ u, ‖u‖ = 1 → |fderiv ℝ f u u| ≤ L
  lip : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → |f v - f u| ≤ L * ‖v - u‖
  rem : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 →
    |f v - f u - fderiv ℝ f u (v - u)| ≤ L * ‖v - u‖ ^ 2

lemma bounds (hf : ContDiff ℝ 2 f) : ∃ L, Bounds f L := by
  let B := Metric.closedBall (0 : Space) 1
  have hb : IsCompact B := isCompact_closedBall _ _
  have hcv : Convex ℝ B := convex_closedBall _ _
  have mem : ∀ u : Space, ‖u‖ = 1 → u ∈ B := fun u hu => by
    simpa [B, Metric.mem_closedBall] using hu.le
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨a, ha⟩ := hb.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨b, hb'⟩ := hb.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨c, hc⟩ := hb.exists_bound_of_continuousOn
    (hd.continuous_fderiv (by norm_num)).continuousOn
  let L := max (max 1 a) (max b c)
  have h1 : 1 ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : a ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : b ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : c ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  have hl : 0 ≤ L := zero_le_one.trans h1
  have df := hf.differentiable (by norm_num)
  refine ⟨L, h1, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [← Real.norm_eq_abs]
    exact (ha u (mem _ hu)).trans h2
  · intro u hu
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f u).le_opNorm u).trans (by rw [hu, mul_one]; exact (hb' u (mem _ hu)).trans h3)
  · intro u v hu hv
    rw [← Real.norm_eq_abs]
    exact hcv.norm_image_sub_le_of_norm_fderiv_le (fun x _ => df x)
      (fun x hx => (hb' x hx).trans h3) (mem _ hu) (mem _ hv)
  · intro u v hu hv
    let D := B ∩ Metric.closedBall u ‖v - u‖
    have cv : Convex ℝ D := hcv.inter (convex_closedBall _ _)
    have um : u ∈ D := ⟨mem _ hu, Metric.mem_closedBall_self (norm_nonneg _)⟩
    have vm : v ∈ D := ⟨mem _ hv, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    apply cv.norm_image_sub_le_of_norm_fderiv_le' (fun x _ => df x) _ um vm
    intro x hx
    have dx := hx.2
    rw [Metric.mem_closedBall, dist_eq_norm] at dx
    exact (hcv.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd.differentiable (by norm_num) y)
      (fun y hy => (hc y hy).trans h4) um.1 hx.1).trans (mul_le_mul_of_nonneg_left dx hl)

variable {L : ℝ} {u v : Space}

lemma chord (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖v - u‖ ^ 2 = 2 - 2 * ⟪u, v⟫ := by
  rw [norm_sub_sq_real, hu, hv, real_inner_comm]
  ring

lemma small (b : Bounds f L) (he : 0 < e) (hs : e * L ≤ 1 / 16)
    (hu : ‖u‖ = 1) : |e * f u| ≤ 1 / 16 := by
  rw [abs_mul, abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left (b.val _ hu) he.le).trans hs

lemma inner_ball (b : Bounds f L) (he : 0 < e) (hs : e * L ≤ 1 / 16) :
    Metric.ball (0 : Space) (1/2) ⊆ body f e := by
  intro x hx u hu
  rw [Metric.mem_ball, dist_zero_right] at hx
  apply (real_inner_le_norm x u).trans
  rw [hu, mul_one]
  linarith [(abs_le.mp (small b he hs hu)).1]

lemma compact (b : Bounds f L) (he : 0 < e) (hs : e * L ≤ 1 / 16) :
    IsCompact (body f e) := by
  apply (isCompact_closedBall (0 : Space) 2).of_isClosed_subset body_closed
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hz : x = 0
  · simp [hz]
  have h : 0 < ‖x‖ := norm_pos_iff.mpr hz
  have hx' : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  have hr := hx _ hx'
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ h.ne', one_mul] at hr
  linarith [(abs_le.mp (small b he hs hx')).2]

def grad (f : Space → ℝ) (u : Space) : Space :=
  (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ f u)

lemma grad_eq (f : Space → ℝ) (u v : Space) : ⟪grad f u, v⟫ = fderiv ℝ f u v := by
  rw [← InnerProductSpace.toDual_apply_apply, grad, LinearIsometryEquiv.apply_symm_apply]

def touched (f : Space → ℝ) (e : ℝ) (u : Space) : Space :=
  (1 + e * f u - e * fderiv ℝ f u u) • u + e • grad f u

lemma touch_eq (hu : ‖u‖ = 1) : ⟪touched f e u, u⟫ = 1 + e * f u := by
  rw [touched, inner_add_left, real_inner_smul_left, real_inner_smul_left, grad_eq,
    real_inner_self_eq_norm_sq, hu]
  ring

lemma touch_mem (b : Bounds f L) (he : 0 < e) (hs : e * L ≤ 1 / 16) (hu : ‖u‖ = 1) :
    touched f e u ∈ body f e := by
  intro v hv
  rw [touched, inner_add_left, real_inner_smul_left, real_inner_smul_left, grad_eq]
  have h1 := (abs_le.mp (small b he hs hu)).1
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (b.rad u hu)).2 he.le
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp (b.rem u v hu hv)).1 he.le
  rw [map_sub] at h3
  have h4 := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v - u‖)
  have h5 := mul_nonneg
    (show 0 ≤ 1 + e * f u - e * fderiv ℝ f u u - 1/2 by linarith only [h1, h2, hs])
    (show 0 ≤ 1 - ⟪u, v⟫ by linarith [chord hu hv, sq_nonneg ‖v - u‖])
  rw [chord hu hv] at h3 h4
  linarith only [h3, h4, h5, show ⟪u, v⟫ ≤ 1 by simpa [hu, hv] using real_inner_le_norm u v]

lemma width_two (b : Bounds f L) (he : 0 < e) (hs : e * L ≤ 1 / 16)
    (ho : ∀ u, f (-u) = -f u) (u : Space) (hu : ‖u‖ = 1) : width (body f e) u = 2 := by
  have hn : ‖-u‖ = 1 := (norm_neg _).trans hu
  have ma : IsGreatest ((fun x => ⟪x, u⟫) '' body f e) (1 + e * f u) := by
    refine ⟨⟨_, touch_mem b he hs hu, touch_eq hu⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx u hu
  have mi : IsLeast ((fun x => ⟪x, u⟫) '' body f e) (-(1 + e * f (-u))) := by
    refine ⟨⟨_, touch_mem b he hs hn, ?_⟩, ?_⟩
    · rw [← touch_eq (f := f) (e := e) hn, inner_neg_right, neg_neg]
    · rintro _ ⟨x, hx, rfl⟩
      have h := hx _ hn
      rw [inner_neg_right] at h
      exact neg_le.mp h
  rw [width, ma.csSup_eq, mi.csInf_eq, ho]
  ring

lemma radial_lower (b : Bounds f L) (he : 0 < e) (hs : e * L ≤ 1 / 16)
    (hu : ‖u‖ = 1) :
    (1 + e * f u - 2 * (e * L)^2) • u ∈ body f e := by
  intro v hv
  rw [real_inner_smul_left]
  have hp := mul_nonneg he.le (zero_le_one.trans b.one)
  have h1 : 1/2 ≤ 1 + e * f u - 2 * (e * L)^2 := by
    nlinarith only [hp, hs, (abs_le.mp (small b he hs hu)).1]
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v - u‖)
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp (b.lip u v hu hv)).1 he.le
  have h4 := sq_nonneg (‖v - u‖ - 2 * (e * L))
  rw [chord hu hv] at h2
  have h5 : ‖v - u‖ ^ 2 = 2 - 2 * ⟪u, v⟫ := chord hu hv
  linarith only [h2, h3, h4, h5, sq_nonneg (e * L)]

lemma power_error {r a t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/16)
    (ha : |a| ≤ t) (lo : 1 + a - 2 * t^2 ≤ r) (hi : r ≤ 1 + a) :
    |r^4 / 4 - (1/4 + a)| ≤ 16 * t^2 := by
  obtain ⟨hl, hr⟩ := abs_le.mp ha
  have h0 : 0 ≤ r := by nlinarith
  have h2 : r ≤ 2 := by linarith
  have h3 : (r - 1)^2 ≤ 4 * t^2 := by
    have hl' : -2*t ≤ r - 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hl') (show 0 ≤ 2*t - (r-1) by linarith)]
  have h4 : r^2 + 2*r + 3 ≤ 11 := by nlinarith
  have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
  have h6 : 0 ≤ (r - 1)^2 * (r^2 + 2*r + 3) := by positivity
  rw [abs_le]
  constructor <;> linarith only [lo, hi, h5, h6, sq_nonneg t]

abbrev Ray := Ioi (0 : ℝ)

lemma ray_integral (K : Set Space) (u : S) (r : ℝ) (hr : 0 ≤ r)
    (hk : ∀ x : ℝ, 0 < x → (x • (u : Space) ∈ K ↔ x ≤ r)) :
    (∫ x : Ray, K.indicator id (x.val • (u : Space)) ∂Measure.volumeIoiPow 2) =
      (r^4 / 4) • (u : Space) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun t : ℝ => (t^2).toNNReal • K.indicator id (t • (u : Space)))]
  calc
    _ = ∫ t in Ioi (0 : ℝ), (Iic r).indicator (fun y => y^3 • (u : Space)) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _)]
      by_cases h : t ≤ r
      · rw [indicator_of_mem ((hk t ht).mpr h), indicator_of_mem (mem_Iic.mpr h),
          id_eq, smul_smul, ← pow_succ]
      · rw [indicator_of_notMem (mt (hk t ht).mp h), indicator_of_notMem
          (show t ∉ Iic r from h), smul_zero]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
        integral_smul_const, ← intervalIntegral.integral_of_le hr, integral_pow]
      norm_num

lemma polar (K : Set Space) (hK : IsCompact K) (r : S → ℝ) (hr : ∀ u, 0 ≤ r u)
    (hk : ∀ (u : S) (x : ℝ), 0 < x → (x • (u : Space) ∈ K ↔ x ≤ r u)) :
    Integrable (fun u : S => (r u ^ 4 / 4) • (u : Space)) volume.toSphere ∧
    (∫ x in K, x ∂volume) = ∫ u : S, (r u ^ 4 / 4) • (u : Space) ∂volume.toSphere := by
  let H := homeomorphUnitSphereProd Space
  let P : S × Ray → Space := fun z => K.indicator id (H.symm z).val
  have mp : MeasurePreserving H ((volume : Measure Space).comap Subtype.val)
      (volume.toSphere.prod (Measure.volumeIoiPow 2)) := by
    simpa [H] using (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have hcomp : P ∘ H = K.indicator id ∘ Subtype.val := by
    ext1 x
    simp [P]
  have hi : Integrable (K.indicator id) volume :=
    (continuous_id.continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet
  have hP : Integrable P (volume.toSphere.prod (Measure.volumeIoiPow 2)) := by
    rw [← mp.integrable_comp_emb H.measurableEmbedding, hcomp,
      ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hi.integrableOn
  have heq : (fun u : S => ∫ x : Ray, P (u,x) ∂Measure.volumeIoiPow 2) =
      fun u : S => (r u ^ 4 / 4) • (u : Space) := by
    funext u
    exact ray_integral K u _ (hr u) (hk u)
  rw [← heq]
  refine ⟨hP.integral_prod_left, ?_⟩
  rw [← integral_prod P hP, ← mp.integral_comp H.measurableEmbedding]
  change _ = ∫ x, (P ∘ H) x ∂(volume.comap Subtype.val)
  rw [hcomp]
  simp only [Function.comp_apply]
  rw [integral_subtype_comap (measurableSet_singleton _).compl (K.indicator id),
    restrict_compl_singleton, integral_indicator hK.measurableSet]
  rfl

lemma sphere_zero :
    Integrable (fun u : S => (1/4 : ℝ) • (u : Space)) volume.toSphere ∧
    (∫ u : S, (1/4 : ℝ) • (u : Space) ∂volume.toSphere) = 0 := by
  let B := Metric.closedBall (0 : Space) 1
  obtain ⟨hi, he⟩ := polar B (isCompact_closedBall _ _) (fun _ => 1) (fun _ => zero_le_one)
    (by
      intro u x hx
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hx, unit, mul_one])
  simp only [one_pow] at hi he
  refine ⟨hi, he.symm.trans ?_⟩
  have ho : (fun x : Space => B.indicator id (-x)) = fun x => -B.indicator id x := by
    funext x
    simp [B, indicator, Metric.mem_closedBall]
    split <;> simp
  have h := integral_neg_eq_self (B.indicator id) volume
  rw [ho, integral_neg, integral_indicator (show MeasurableSet B from Metric.isClosed_closedBall.measurableSet)] at h
  have h2 : (2 : ℝ) • (∫ x in B, id x ∂volume) = 0 := by
    rw [two_smul]
    exact (congrArg (fun z => z + ∫ x in B, id x ∂volume) h.symm).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma radial_exists (b : Bounds f L) (he : 0 < e) (hs : e * L ≤ 1 / 16) :
    ∃ r : S → ℝ, (∀ u, 0 ≤ r u) ∧
      (∀ (u : S) (x : ℝ), 0 < x → (x • (u : Space) ∈ body f e ↔ x ≤ r u)) ∧
      (∀ u : S, |r u ^ 4 / 4 - (1/4 + e * f u)| ≤ 16 * (e * L)^2) := by
  have hc : (0 : Space) ∈ interior (body f e) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num))
      (inner_ball b he hs))
  obtain ⟨_, hpos, hmem, _, hsm⟩ := gauge_facts (compact b he hs) body_convex hc
  let g := gauge ((fun d : Space => (0 : Space) + d) ⁻¹' body f e)
  have hg (u : S) : 0 < g u := hpos _ (norm_ne_zero_iff.mp (by rw [unit]; norm_num))
  let r := fun u : S => (g u)⁻¹
  have hr (u : S) : 0 < r u := inv_pos.mpr (hg u)
  have hk (u : S) (x : ℝ) (hx : 0 < x) :
      x • (u : Space) ∈ body f e ↔ x ≤ r u := by
    rw [← zero_add (x • (u : Space)), hmem, hsm _ x hx.le, show r u = 1 / g u by
      rw [one_div], le_div_iff₀ (hg u)]
  refine ⟨r, fun u => (hr u).le, hk, ?_⟩
  intro u
  have ht := mul_nonneg he.le (zero_le_one.trans b.one)
  have ha : |e * f u| ≤ e * L := by
    rw [abs_mul, abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (b.val _ (unit u)) he.le
  apply power_error ht hs ha
  · have h0 : 0 < 1 + e * f u - 2 * (e * L)^2 := by
      nlinarith only [ht, hs, (abs_le.mp ha).1]
    exact (hk u _ h0).mp (radial_lower b he hs (unit u))
  · have h := (hk u _ (hr u)).mpr le_rfl _ (unit u)
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, unit, one_pow, mul_one] at h

def area : ℝ := (volume : Measure Space).toSphere.real univ

lemma moment_bound (hf : ContDiff ℝ 2 f)
    (hm : (∫ u : S, f u • (u : Space) ∂volume.toSphere) = 0)
    (b : Bounds f L) (he : 0 < e) (hs : e * L ≤ 1 / 16) :
    ‖∫ x in body f e, x ∂volume‖ ≤ 16 * (e * L)^2 * area := by
  obtain ⟨r, hr, hk, he'⟩ := radial_exists b he hs
  obtain ⟨hi, hv⟩ := polar _ (compact b he hs) r hr hk
  have hj : Integrable (fun u : S => f u • (u : Space)) volume.toSphere := by
    have h : Continuous (fun u : S => f u • (u : Space)) :=
      (hf.continuous.comp continuous_subtype_val).smul continuous_subtype_val
    exact integrableOn_univ.mp (h.continuousOn.integrableOn_compact isCompact_univ)
  have hz := sphere_zero
  let F : S → Space := fun u => (1/4 : ℝ) • (u : Space) + e • f u • (u : Space)
  have hj' : Integrable (fun u : S => e • f u • (u : Space)) volume.toSphere := hj.smul e
  have hF : Integrable F volume.toSphere := hz.1.add hj'
  have h0 : (∫ u, F u ∂volume.toSphere) = 0 := by
    unfold F
    rw [integral_add hz.1 hj', integral_smul e, hm, hz.2, smul_zero, add_zero]
  have hdiff := integral_sub hi hF
  rw [h0, sub_zero] at hdiff
  rw [hv, ← hdiff]
  apply norm_integral_le_of_norm_le_const
  exact Eventually.of_forall fun u => by
    unfold F
    rw [smul_smul, ← add_smul, ← sub_smul, norm_smul, Real.norm_eq_abs, unit, mul_one]
    exact he' u

lemma centroid_bound (hf : ContDiff ℝ 2 f)
    (hm : (∫ u : S, f u • (u : Space) ∂volume.toSphere) = 0) (b : Bounds f L) :
    ∃ C : ℝ, ∀ e : ℝ, 0 < e → e * L ≤ 1 / 16 → ‖centroid (body f e)‖ ≤ C * e^2 := by
  let B := Metric.ball (0 : Space) (1/2)
  have hb : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  refine ⟨(volume.real B)⁻¹ * 16 * L^2 * area, ?_⟩
  intro t ht hs
  have hv : volume.real B ≤ volume.real (body f t) :=
    measureReal_mono (inner_ball b ht hs) (compact b ht hs).measure_lt_top.ne
  rw [centroid, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (volume.real B)⁻¹ * (16 * (t * L)^2 * area) :=
      mul_le_mul (by
        have h := one_div_le_one_div_of_le hb hv
        rw [one_div, one_div] at h
        exact h)
        (moment_bound hf hm b ht hs) (norm_nonneg _) (inv_nonneg.mpr hb.le)
    _ = _ := by ring

lemma choose_scale (C L δ : ℝ) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e * L ≤ 1 / 16 ∧ C * e^2 < 1 / 2 ∧ C * e < δ := by
  have h : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t * L < 1/16 ∧ C * t^2 < 1/2 ∧ C * t < δ := by
    apply Filter.Eventually.and
    · exact (show Continuous (fun t : ℝ => t * L) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by norm_num))
    apply Filter.Eventually.and
    · exact (show Continuous (fun t : ℝ => C * t^2) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by norm_num))
    · exact (show Continuous (fun t : ℝ => C * t) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using hδ))
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, h1, h2, h3⟩ := (he.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t, ht, h1.le, h2, h3⟩

def arc (u v : Space) (t : ℝ) := Real.cos t • u + Real.sin t • v
def vel (u v : Space) (t : ℝ) := -Real.sin t • u + Real.cos t • v

lemma arc_deriv (u v : Space) (t : ℝ) : HasDerivAt (arc u v) (vel u v t) t :=
  ((Real.hasDerivAt_cos t).smul_const u).add ((Real.hasDerivAt_sin t).smul_const v)

lemma arc_zero (u v : Space) : arc u v 0 = u := by simp [arc]
lemma vel_zero (u v : Space) : vel u v 0 = v := by simp [vel]

lemma arc_unit (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪v, u⟫ = 0) (t : ℝ) :
    ‖arc u v t‖ = 1 := by
  have hs : ‖arc u v t‖^2 = 1 := by
    rw [arc, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, ho, norm_smul, norm_smul, hu, hv, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (arc u v t)]

lemma grad_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (grad f) := by
  exact (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (hf.fderiv_right (by norm_num))

lemma along (hf : ContDiff ℝ 2 f) (u v : Space) (t : ℝ) :
    HasDerivAt (fun s => f (arc u v s)) ⟪grad f (arc u v t), vel u v t⟫ t := by
  rw [grad_eq]
  exact ((hf.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t (arc_deriv u v t)

lemma second (hf : ContDiff ℝ 2 f) (p v : Space) :
    iteratedDeriv 2 (fun t : ℝ => f (Real.cos t • p + Real.sin t • v)) 0 =
      ⟪fderiv ℝ (grad f) p v, v⟫ - ⟪grad f p, p⟫ := by
  change iteratedDeriv (1 + 1) (fun t => f (arc p v t)) 0 = _
  have hvel : HasDerivAt (vel p v) (-p) 0 := by
    have h := ((Real.hasDerivAt_sin 0).fun_neg.smul_const p).add
      ((Real.hasDerivAt_cos 0).smul_const v)
    rw [Real.cos_zero, Real.sin_zero, neg_one_smul, neg_zero, zero_smul, add_zero] at h
    exact h
  have hd := (((grad_smooth hf).differentiable (by norm_num)
    (arc p v 0)).hasFDerivAt.comp_hasDerivAt 0 (arc_deriv p v 0)).inner ℝ hvel
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (fun t => (along hf p v t).deriv)]
  simpa [Function.comp_def, arc_zero, vel_zero, inner_neg_right, sub_eq_add_neg, add_comm] using hd.deriv

def lag (f : Space → ℝ) (z : Space × ℝ) : Space × ℝ :=
  (grad f z.1 - z.2 • z.1, ⟪z.1, z.1⟫)

lemma lag_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (lag f) :=
  (((grad_smooth hf).comp contDiff_fst).sub (contDiff_snd.smul contDiff_fst)).prodMk
    (contDiff_fst.inner ℝ contDiff_fst)

lemma lag_diff (hf : ContDiff ℝ 2 f) (p : Space) (a : ℝ) (v : Space) (s : ℝ) :
    fderiv ℝ (lag f) (p, a) (v, s) =
    (fderiv ℝ (grad f) p v - (a • v + s • p), ⟪p, v⟫ + ⟪v, p⟫) := by
  have h : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)
  have k : HasDerivAt (fun t : ℝ => a + t * s) s 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const s).const_add a)
  have h1 := ((lag_smooth hf).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0
    (h.prodMk k)
  have h2 := (((grad_smooth hf).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 h)
  have h3 := (h2.sub (k.smul h)).prodMk (h.inner ℝ h)
  simpa using h1.unique h3

def atPoint (f : Space → ℝ) (w u : Space) := (u, ⟪grad f u - w, u⟫)

lemma local_inj (hf : ContDiff ℝ 2 f) (p : Space) (hp : ‖p‖ = 1)
    (hn : ∀ v : Space, ‖v‖ = 1 → ⟪v, p⟫ = 0 →
      iteratedDeriv 2 (fun t : ℝ => f (Real.cos t • p + Real.sin t • v)) 0 < 0) :
    ∃ U, IsOpen U ∧ atPoint f 0 p ∈ U ∧ InjOn (lag f) U := by
  let a := ⟪grad f p, p⟫
  let D := fderiv ℝ (lag f) (p, a)
  have no : ∀ v : Space, ‖v‖ = 1 → ∀ s : ℝ, D (v,s) ≠ 0 := by
    intro v hv s hz
    unfold D at hz
    rw [lag_diff hf, Prod.mk_eq_zero] at hz
    have ho : ⟪v, p⟫ = 0 := by linarith [hz.2, real_inner_comm v p]
    have hi := hn v hv ho
    rw [second hf, sub_eq_zero.mp hz.1, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv, real_inner_comm v p, ho] at hi
    unfold a at hi
    linarith
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨v,s⟩ h
    by_cases hv : v = 0
    · subst v
      unfold D at h
      rw [lag_diff hf, Prod.mk_eq_zero] at h
      have h0 : s • p = 0 := by simpa using h.1
      have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
      simp [(smul_eq_zero.mp h0).resolve_right hp0]
    · exfalso
      have hv' : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ (by positivity)]
      apply no _ hv' (‖v‖⁻¹ • s)
      change D (‖v‖⁻¹ • (v,s)) = 0
      rw [map_smul, h, smul_zero]
  let E : (Space × ℝ) ≃L[ℝ] (Space × ℝ) :=
    ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hi))
  have dh : HasStrictFDerivAt (lag f) (E : _ →L[ℝ] _) (p,a) :=
    (lag_smooth hf).contDiffAt.hasStrictFDerivAt (by norm_num)
  obtain ⟨U, hU, hO, hin⟩ := mem_nhds_iff.mp dh.eventually_left_inverse
  refine ⟨U, hO, by simpa [atPoint, a] using hin, ?_⟩
  intro x hx y hy hxy
  exact (hU hx).symm.trans ((congrArg _ hxy).trans (hU hy))

lemma grad_neg (hf : ContDiff ℝ 2 f) (ho : ∀ x, f (-x) = -f x) (x : Space) :
    grad f (-x) = grad f x := by
  apply ext_inner_right ℝ
  intro v
  rw [grad_eq, grad_eq]
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have df := hf.differentiable (by norm_num)
  have h1 := (df _).hasFDerivAt.comp_hasDerivAt 0 h.fun_neg
  have h2 := ((df _).hasFDerivAt.comp_hasDerivAt 0 h).fun_neg
  simp only [Function.comp_def, ho, zero_smul, add_zero, map_neg] at h1 h2
  exact neg_injective (h1.unique h2)

def critical (f : Space → ℝ) (w u : Space) : Prop :=
  grad f u - ⟪grad f u - w, u⟫ • u = w

lemma critical_neg (hf : ContDiff ℝ 2 f) (ho : ∀ x, f (-x) = -f x)
    {w : Space} (hc : critical f w u) : critical f w (-u) := by
  simpa [critical, grad_neg hf ho] using hc

lemma critical_eq {w : Space} (hu : ‖u‖ = 1) (hc : critical f w u) :
    lag f (atPoint f w u) = (w, 1) := by
  exact Prod.ext hc (by simp [lag, atPoint, hu])

lemma all_near (hf : ContDiff ℝ 2 f) (p : Space)
    (hu : ∀ u : Space, ‖u‖ = 1 → (∀ v : Space, ⟪v, u⟫ = 0 → fderiv ℝ f u v = 0) →
      u = p ∨ u = -p)
    {U : Set (Space × ℝ)} (hU : IsOpen U) (hp : atPoint f 0 p ∈ U) :
    ∀ᶠ w in 𝓝 (0 : Space), ∀ x : Space, ‖x‖ = 1 → critical f w x →
      atPoint f w x ∈ U ∨ atPoint f w (-x) ∈ U := by
  let A : Space × Space → Space × ℝ := fun z => atPoint f z.1 z.2
  let B : Space × Space → Space × ℝ := fun z => atPoint f z.1 (-z.2)
  have hg := (grad_smooth hf).continuous
  have ca : Continuous A := by unfold A atPoint; fun_prop
  have cb : Continuous B := by unfold B atPoint; fun_prop
  have co : IsOpen {z : Space × Space | ¬ critical f z.1 z.2} := by
    have hcl : IsClosed {z : Space × Space | critical f z.1 z.2} := by
      unfold critical
      exact isClosed_eq (by fun_prop) continuous_fst
    exact hcl.isOpen_compl
  have inc : {(0 : Space)} ×ˢ S ⊆
      ((A ⁻¹' U ∪ B ⁻¹' U) ∪ {z : Space × Space | ¬ critical f z.1 z.2}) := by
    rintro ⟨w,x⟩ ⟨hw, hx⟩
    change w = 0 at hw
    subst w
    change (atPoint f 0 x ∈ U ∨ atPoint f 0 (-x) ∈ U) ∨ ¬ critical f 0 x
    by_cases hc : critical f 0 x
    · left
      have he := sub_eq_zero.mp hc
      have hcrit : ∀ v : Space, ⟪v, x⟫ = 0 → fderiv ℝ f x v = 0 := by
        intro v hv
        rw [← grad_eq, he, real_inner_smul_left, real_inner_comm v x, hv, mul_zero]
      rcases hu x (by simpa [S, Metric.mem_sphere] using hx) hcrit with rfl | h
      · exact Or.inl hp
      · exact Or.inr (by rw [h, neg_neg]; exact hp)
    · exact Or.inr hc
  obtain ⟨V,W,hV,_,hv,hw,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (((hU.preimage ca).union (hU.preimage cb)).union co) inc
  filter_upwards [hV.mem_nhds (hv (mem_singleton _))] with w h
  intro x hx hc
  exact (hsub (show (w,x) ∈ V ×ˢ W from
    ⟨h, hw (by simpa [Metric.mem_sphere] using hx)⟩)).resolve_right (not_not.mpr hc)

lemma support_deriv (hf : ContDiff ℝ 2 f) {x : Space} (hx : x ∈ body f e)
    (heq : ⟪x,u⟫ = 1 + e * f u) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (ho : ⟪v,u⟫ = 0) : e * ⟪grad f u,v⟫ = ⟪x,v⟫ := by
  let F := fun t : ℝ => 1 + e * f (arc u v t) - ⟪x, arc u v t⟫
  have hm : IsLocalMin F 0 := by
    apply Eventually.of_forall
    intro t
    change F 0 ≤ F t
    unfold F
    rw [arc_zero, heq, sub_self]
    exact sub_nonneg.mpr (hx _ (arc_unit hu hv ho t))
  have hd := (((along hf u v 0).const_mul e).const_add 1).sub
    ((hasDerivAt_const (0 : ℝ) x).inner ℝ (arc_deriv u v 0))
  simpa [arc_zero, vel_zero, sub_eq_zero] using hm.hasDerivAt_eq_zero hd

def direction (c x : Space) := ‖x - c‖⁻¹ • (x - c)

lemma equilibrium (hf : ContDiff ℝ 2 f) (b : Bounds f L) (he : 0 < e)
    (hs : e * L ≤ 1 / 16) {c x : Space} (hc : c ∈ interior (body f e))
    (hx : x ∈ equilibria (body f e) c) :
    let u := direction c x
    ‖u‖ = 1 ∧ critical f (e⁻¹ • c) u ∧
      x = c + (1 + e * f u - ⟪c,u⟫) • u := by
  intro u
  have hn : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hx.1.2 (h.symm ▸ hc)))
  have hu : ‖u‖ = 1 := by
    unfold u direction
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hn.ne']
  have hmem : x ∈ body f e := body_closed.closure_subset hx.1.1
  have heq : ⟪x,u⟫ = 1 + e * f u := by
    apply le_antisymm (hmem _ hu)
    have h : ⟪touched f e u - x, u⟫ ≤ 0 := by
      rw [show u = ‖x-c‖⁻¹ • (x-c) from rfl, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hx.2 _ (touch_mem b he hs hu))
    rw [inner_sub_left, touch_eq hu] at h
    exact sub_nonpos.mp h
  have hx' : x = c + ‖x-c‖ • u := by
    unfold u direction
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul, add_sub_cancel]
  have hr : 1 + e * f u - ⟪c,u⟫ = ‖x-c‖ := by
    have h := congrArg (fun z => ⟪z,u⟫) hx'
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, heq] at h
    linarith
  refine ⟨hu, ?_, by rw [hr]; exact hx'⟩
  let z := grad f u - e⁻¹ • c
  have hz : ∀ v : Space, ‖v‖ = 1 → ⟪v,u⟫ = 0 → ⟪z,v⟫ = 0 := by
    intro v hv ho
    have h := support_deriv hf hmem heq hu hv ho
    conv_rhs at h => rw [hx', inner_add_left, real_inner_smul_left, real_inner_comm v u, ho,
      mul_zero, add_zero]
    unfold z
    rw [inner_sub_left, real_inner_smul_left, ← h, inv_mul_cancel_left₀ he.ne',
      sub_self]
  have hall : ∀ v : Space, ⟪v,u⟫ = 0 → ⟪z,v⟫ = 0 := by
    intro v ho
    by_cases h : v = 0
    · simp [h]
    have hn' := norm_pos_iff.mpr h
    have h' := hz (‖v‖⁻¹ • v) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hn'.ne'])
      (by rw [real_inner_smul_left, ho, mul_zero])
    rw [real_inner_smul_right] at h'
    exact (mul_eq_zero.mp h').resolve_left (by positivity)
  have hpar : z = ⟪z,u⟫ • u := by
    apply ext_inner_right ℝ
    intro v
    have h := hall (v - ⟪v,u⟫ • u) (by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      ring)
    rw [inner_sub_right, real_inner_smul_right] at h
    rw [real_inner_smul_left, real_inner_comm v u, mul_comm]
    exact sub_eq_zero.mp h
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hpar).trans (add_comm _ _))

lemma count_aux {X Y Z : Set Space} (h : Z ⊆ X ∪ Y)
    (hx : X.Subsingleton) (hy : Y.Subsingleton) : Z.Finite ∧ Z.ncard ≤ 2 := by
  have hfin := hx.finite.union hy.finite
  exact ⟨hfin.subset h, (ncard_le_ncard h hfin).trans ((ncard_union_le X Y).trans
    (add_le_add ((ncard_le_one hx.finite).mpr (fun _ ha _ hb => hx ha hb))
      ((ncard_le_one hy.finite).mpr (fun _ ha _ hb => hy ha hb))))⟩

lemma count_eq (hf : ContDiff ℝ 2 f) (ho : ∀ x, f (-x) = -f x)
    (b : Bounds f L) (he : 0 < e) (hs : e * L ≤ 1 / 16)
    {c : Space} (hc : c ∈ interior (body f e)) {U : Set (Space × ℝ)}
    (hi : InjOn (lag f) U)
    (hnear : ∀ x : Space, ‖x‖ = 1 → critical f (e⁻¹ • c) x →
      atPoint f (e⁻¹ • c) x ∈ U ∨ atPoint f (e⁻¹ • c) (-x) ∈ U) :
    (equilibria (body f e) c).Finite ∧ (equilibria (body f e) c).ncard ≤ 2 := by
  let w := e⁻¹ • c
  let Z := equilibria (body f e) c
  let d := direction c
  have hd : InjOn d Z := by
    intro x hx y hy h
    have xeq := (equilibrium hf b he hs hc hx).2.2
    have yeq := (equilibrium hf b he hs hc hy).2.2
    exact xeq.trans ((congrArg (fun u => c + (1 + e * f u - ⟪c,u⟫) • u) h).trans yeq.symm)
  have pos (x : Space) (hx : x ∈ Z) : lag f (atPoint f w (d x)) = (w,1) := by
    obtain ⟨hu, hcr, _⟩ := equilibrium hf b he hs hc hx
    exact critical_eq hu hcr
  have neg (x : Space) (hx : x ∈ Z) : lag f (atPoint f w (-d x)) = (w,1) := by
    obtain ⟨hu, hcr, _⟩ := equilibrium hf b he hs hc hx
    exact critical_eq ((norm_neg _).trans hu) (critical_neg hf ho hcr)
  apply count_aux (X := {x | x ∈ Z ∧ atPoint f w (d x) ∈ U})
    (Y := {x | x ∈ Z ∧ atPoint f w (-d x) ∈ U})
  · intro x hx
    obtain ⟨hu, hcr, _⟩ := equilibrium hf b he hs hc hx
    exact (hnear _ hu hcr).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
  · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    exact hd hx hy (congrArg Prod.fst (hi hx' hy' ((pos x hx).trans (pos y hy).symm)))
  · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    exact hd hx hy (neg_injective (congrArg Prod.fst
      (hi hx' hy' ((neg x hx).trans (neg y hy).symm))))

end BallPerturbation

open BallPerturbation

theorem OMA.solution : OMA.R_mo_294342_R1.H2 := by
  rintro f ⟨hf, ho, hm, p, hp, _, hn, hu⟩
  obtain ⟨L, b⟩ := bounds hf
  obtain ⟨C, hC⟩ := centroid_bound hf hm b
  obtain ⟨U, hU, hpU, hi⟩ := local_inj hf p hp hn
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (all_near hf p hu hU hpU)
  obtain ⟨e, he, hs, h1, h2⟩ := choose_scale C L δ hδ
  let c := centroid (body f e)
  have hb : ‖c‖ ≤ C * e^2 := hC e he hs
  have hc : c ∈ interior (body f e) := by
    apply interior_mono (inner_ball b he hs)
    rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right]
    exact hb.trans_lt h1
  have hw : dist (e⁻¹ • c) 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he),
      inv_mul_lt_iff₀ he]
    exact hb.trans_lt (by nlinarith only [mul_lt_mul_of_pos_left h2 he])
  exact ⟨body f e, 2, compact b he hs, body_convex, ⟨_, hc⟩, by norm_num,
    width_two b he hs ho, hc, count_eq hf ho b he hs hc hi (hnear hw)⟩
