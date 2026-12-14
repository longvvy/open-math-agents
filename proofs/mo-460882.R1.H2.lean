import OMAReductions.R_mo_460882_R1

-- Credit: @longvvy

open Metric Filter Set Topology
open scoped RealInnerProductSpace

namespace OMA.P_mo_460882_R1_H2

private abbrev P2 := OMA.S_mo_460882.P2

private def e0 : P2 := WithLp.toLp 2 ![1, 0]
private def e1 : P2 := WithLp.toLp 2 ![0, 1]

private lemma e0_zero : e0 0 = 1 := rfl
private lemma e0_one : e0 1 = 0 := rfl
private lemma e1_zero : e1 0 = 0 := rfl
private lemma e1_one : e1 1 = 1 := rfl

private lemma inner_eq (x y : P2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_eq (x : P2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

private lemma norm_e0 : ‖e0‖ = 1 := by
  have h : ‖e0‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq]; simp [e0_zero, e0_one]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h

private lemma norm_e1 : ‖e1‖ = 1 := by
  have h : ‖e1‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_eq]; simp [e1_zero, e1_one]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h

private lemma inner_e0_e1 : ⟪e0, e1⟫ = 0 := by
  rw [inner_eq]; simp [e0_zero, e0_one, e1_zero, e1_one]

private lemma isometry_inner (g : P2 ≃ᵢ P2) (x y : P2) :
    ⟪g x - g 0, g y - g 0⟫ = ⟪x, y⟫ := by
  have hnx : ‖g x - g 0‖ = ‖x‖ := by
    rw [← dist_eq_norm, g.dist_eq, dist_zero_right]
  have hny : ‖g y - g 0‖ = ‖y‖ := by
    rw [← dist_eq_norm, g.dist_eq, dist_zero_right]
  have hnxy : ‖(g x - g 0) - (g y - g 0)‖ = ‖x - y‖ := by
    have : (g x - g 0) - (g y - g 0) = g x - g y := by abel
    rw [this, ← dist_eq_norm, g.dist_eq, dist_eq_norm]
  have h1 := norm_sub_sq_real (g x - g 0) (g y - g 0)
  have h2 := norm_sub_sq_real x y
  rw [hnx, hny, hnxy] at h1
  linarith

private lemma isometry_affine (g : P2 ≃ᵢ P2) (x : P2) :
    g x = g 0 + x 0 • (g e0 - g 0) + x 1 • (g e1 - g 0) := by
  set h0 := g e0 - g 0
  set h1 := g e1 - g 0
  set hx := g x - g 0
  have hh0 : ‖h0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, isometry_inner, real_inner_self_eq_norm_sq, norm_e0]; norm_num
  have hh1 : ‖h1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, isometry_inner, real_inner_self_eq_norm_sq, norm_e1]; norm_num
  have hh01 : ⟪h0, h1⟫ = 0 := by rw [isometry_inner, inner_e0_e1]
  have hhx0 : ⟪hx, h0⟫ = x 0 := by
    rw [isometry_inner, inner_eq]; simp [e0_zero, e0_one]
  have hhx1 : ⟪hx, h1⟫ = x 1 := by
    rw [isometry_inner, inner_eq]; simp [e1_zero, e1_one]
  have hhx2 : ‖hx‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, isometry_inner, real_inner_self_eq_norm_sq, norm_sq_eq]
  have hcomb : ‖x 0 • h0 + x 1 • h1‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hh0, hh1, inner_smul_left, inner_smul_right, hh01]
    ring
  have hzero : ‖hx - (x 0 • h0 + x 1 • h1)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hhx2, hcomb, inner_add_right, inner_smul_right, inner_smul_right,
      hhx0, hhx1]
    ring
  have heq : hx = x 0 • h0 + x 1 • h1 :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  calc
    g x = g 0 + hx := by simp only [hx]; abel
    _ = g 0 + (x 0 • h0 + x 1 • h1) := by rw [heq]
    _ = g 0 + x 0 • h0 + x 1 • h1 := by abel

private noncomputable def mkIsom (v u0 u1 : P2) (hu0 : ‖u0‖ = 1) (hu1 : ‖u1‖ = 1)
    (horth : ⟪u0, u1⟫ = 0) : P2 ≃ᵢ P2 := by
  let F : P2 → P2 := fun x => v + x 0 • u0 + x 1 • u1
  let G : P2 → P2 := fun y => WithLp.toLp 2 ![⟪y - v, u0⟫, ⟪y - v, u1⟫]
  have hu0_sq : u0 0 ^ 2 + u0 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu0]; norm_num
  have hu1_sq : u1 0 ^ 2 + u1 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu1]; norm_num
  have hu01 : u0 0 * u1 0 + u0 1 * u1 1 = 0 := by rwa [← inner_eq]
  have hdet2 : (u0 0 * u1 1 - u0 1 * u1 0) ^ 2 = 1 := by
    have : (u0 0 * u1 1 - u0 1 * u1 0) ^ 2 =
        (u0 0 ^ 2 + u0 1 ^ 2) * (u1 0 ^ 2 + u1 1 ^ 2) - (u0 0 * u1 0 + u0 1 * u1 1) ^ 2 := by ring
    rw [this, hu0_sq, hu1_sq, hu01]
    norm_num
  have hGF : Function.LeftInverse G F := by
    intro x
    have hsub : F x - v = x 0 • u0 + x 1 • u1 := by dsimp only [F]; abel
    ext i
    fin_cases i
    · change ⟪F x - v, u0⟫ = x 0
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_comm, horth, hu0]
      simp
    · change ⟪F x - v, u1⟫ = x 1
      rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
        horth, hu1]
      simp
  have hFG : Function.RightInverse G F := by
    intro y
    rcases sq_eq_one_iff.mp hdet2 with hpos | hneg
    · have hs : (u1 0 + u0 1) ^ 2 + (u1 1 - u0 0) ^ 2 = 0 := by nlinarith
      have h10 : u1 0 = -u0 1 := by nlinarith [sq_nonneg (u1 0 + u0 1), sq_nonneg (u1 1 - u0 0)]
      have h11 : u1 1 = u0 0 := by nlinarith [sq_nonneg (u1 0 + u0 1), sq_nonneg (u1 1 - u0 0)]
      ext i
      fin_cases i
      · change v 0 + ⟪y - v, u0⟫ * u0 0 + ⟪y - v, u1⟫ * u1 0 = y 0
        rw [inner_eq, inner_eq]
        simp only [PiLp.sub_apply, h10, h11]
        linear_combination (y 0 - v 0) * hu0_sq
      · change v 1 + ⟪y - v, u0⟫ * u0 1 + ⟪y - v, u1⟫ * u1 1 = y 1
        rw [inner_eq, inner_eq]
        simp only [PiLp.sub_apply, h10, h11]
        linear_combination (y 1 - v 1) * hu0_sq
    · have hs : (u1 0 - u0 1) ^ 2 + (u1 1 + u0 0) ^ 2 = 0 := by nlinarith
      have h10 : u1 0 = u0 1 := by nlinarith [sq_nonneg (u1 0 - u0 1), sq_nonneg (u1 1 + u0 0)]
      have h11 : u1 1 = -u0 0 := by nlinarith [sq_nonneg (u1 0 - u0 1), sq_nonneg (u1 1 + u0 0)]
      ext i
      fin_cases i
      · change v 0 + ⟪y - v, u0⟫ * u0 0 + ⟪y - v, u1⟫ * u1 0 = y 0
        rw [inner_eq, inner_eq]
        simp only [PiLp.sub_apply, h10, h11]
        linear_combination (y 0 - v 0) * hu0_sq
      · change v 1 + ⟪y - v, u0⟫ * u0 1 + ⟪y - v, u1⟫ * u1 1 = y 1
        rw [inner_eq, inner_eq]
        simp only [PiLp.sub_apply, h10, h11]
        linear_combination (y 1 - v 1) * hu0_sq
  have hdist : ∀ x y : P2, dist (F x) (F y) = dist x y := by
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : F x - F y = (x 0 - y 0) • u0 + (x 1 - y 1) • u1 := by
      dsimp only [F]
      rw [sub_smul, sub_smul]
      abel
    rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hu0, hu1, inner_smul_left, inner_smul_right, horth,
      norm_sq_eq]
    simp only [PiLp.sub_apply]
    ring
  exact IsometryEquiv.mk ⟨F, G, hGF, hFG⟩ (isometry_iff_dist_eq.mpr hdist)

private lemma mkIsom_apply (v u0 u1 : P2) (hu0 : ‖u0‖ = 1) (hu1 : ‖u1‖ = 1)
    (horth : ⟪u0, u1⟫ = 0) (x : P2) :
    mkIsom v u0 u1 hu0 hu1 horth x = v + x 0 • u0 + x 1 • u1 := rfl

end OMA.P_mo_460882_R1_H2

theorem OMA.solution : OMA.R_mo_460882_R1.H2 := by
  open OMA.P_mo_460882_R1_H2 in
  intro P hP C hC happrox
  obtain ⟨p0, hp0⟩ := hP
  have hchoose : ∀ n : ℕ, ∃ f : P2 ≃ᵢ P2,
      ∀ p ∈ P, ∃ c ∈ C, dist (f p) c ≤ 1 / ((n : ℝ) + 1) :=
    fun n => happrox (1 / ((n : ℝ) + 1)) (by positivity)
  choose f hf using hchoose
  obtain ⟨M, hM⟩ := hC.isBounded.subset_closedBall (0 : P2)
  set R : ℝ := ‖p0‖ + 1 + max M 0
  have hv_mem : ∀ n : ℕ, f n 0 ∈ closedBall (0 : P2) R := by
    intro n
    obtain ⟨c0, hc0C, hc0d⟩ := hf n p0 hp0
    have hc0n : ‖c0‖ ≤ M := by simpa [mem_closedBall, dist_zero_right] using hM hc0C
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith
    have htri1 : dist (f n 0) 0 ≤ dist (f n 0) (f n p0) + dist (f n p0) 0 :=
      dist_triangle (f n 0) (f n p0) 0
    have htri2 : dist (f n p0) 0 ≤ dist (f n p0) c0 + dist c0 0 :=
      dist_triangle (f n p0) c0 0
    have hfp0 : dist (f n 0) (f n p0) = ‖p0‖ := by
      rw [(f n).dist_eq, dist_zero_left]
    have hc0_dist : dist c0 0 = ‖c0‖ := dist_zero_right c0
    rw [mem_closedBall]
    dsimp only [R]
    linarith [le_max_left M 0]
  have hu0_mem : ∀ n : ℕ, f n e0 - f n 0 ∈ closedBall (0 : P2) 1 := by
    intro n
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, (f n).dist_eq, dist_zero_right, norm_e0]
  have hu1_mem : ∀ n : ℕ, f n e1 - f n 0 ∈ closedBall (0 : P2) 1 := by
    intro n
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, (f n).dist_eq, dist_zero_right, norm_e1]
  set K : Set (P2 × P2 × P2) :=
    closedBall (0 : P2) R ×ˢ (closedBall (0 : P2) 1 ×ˢ closedBall (0 : P2) 1)
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : P2) R).prod
      ((isCompact_closedBall (0 : P2) 1).prod (isCompact_closedBall (0 : P2) 1))
  let seq : ℕ → P2 × P2 × P2 := fun n => (f n 0, f n e0 - f n 0, f n e1 - f n 0)
  have hseq : ∀ n, seq n ∈ K := fun n => ⟨hv_mem n, hu0_mem n, hu1_mem n⟩
  obtain ⟨⟨v, u0, u1⟩, _, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hseq
  have hv_tend : Tendsto (fun k => f (φ k) 0) atTop (𝓝 v) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hu0_tend : Tendsto (fun k => f (φ k) e0 - f (φ k) 0) atTop (𝓝 u0) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hφ_tend
  have hu1_tend : Tendsto (fun k => f (φ k) e1 - f (φ k) 0) atTop (𝓝 u1) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hφ_tend
  have hu0_norm : ‖u0‖ = 1 := by
    have ht1 : Tendsto (fun k => ‖f (φ k) e0 - f (φ k) 0‖) atTop (𝓝 ‖u0‖) := hu0_tend.norm
    have ht2 : Tendsto (fun k => ‖f (φ k) e0 - f (φ k) 0‖) atTop (𝓝 (1 : ℝ)) := by
      have heq : (fun k => ‖f (φ k) e0 - f (φ k) 0‖) = fun _ => (1 : ℝ) := by
        funext k
        rw [← dist_eq_norm, (f (φ k)).dist_eq, dist_zero_right, norm_e0]
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  have hu1_norm : ‖u1‖ = 1 := by
    have ht1 : Tendsto (fun k => ‖f (φ k) e1 - f (φ k) 0‖) atTop (𝓝 ‖u1‖) := hu1_tend.norm
    have ht2 : Tendsto (fun k => ‖f (φ k) e1 - f (φ k) 0‖) atTop (𝓝 (1 : ℝ)) := by
      have heq : (fun k => ‖f (φ k) e1 - f (φ k) 0‖) = fun _ => (1 : ℝ) := by
        funext k
        rw [← dist_eq_norm, (f (φ k)).dist_eq, dist_zero_right, norm_e1]
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  have hu01_orth : ⟪u0, u1⟫ = 0 := by
    have ht1 : Tendsto (fun k => ⟪f (φ k) e0 - f (φ k) 0, f (φ k) e1 - f (φ k) 0⟫)
        atTop (𝓝 ⟪u0, u1⟫) := hu0_tend.inner hu1_tend
    have ht2 : Tendsto (fun k => ⟪f (φ k) e0 - f (φ k) 0, f (φ k) e1 - f (φ k) 0⟫)
        atTop (𝓝 (0 : ℝ)) := by
      have heq : (fun k => ⟪f (φ k) e0 - f (φ k) 0, f (φ k) e1 - f (φ k) 0⟫) = fun _ => (0 : ℝ) := by
        funext k
        rw [isometry_inner, inner_e0_e1]
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨mkIsom v u0 u1 hu0_norm hu1_norm hu01_orth, ?_⟩
  intro p hp
  have hfp_tend : Tendsto (fun k => f (φ k) p) atTop
      (𝓝 (mkIsom v u0 u1 hu0_norm hu1_norm hu01_orth p)) := by
    have hfun : (fun k => f (φ k) p) =
        fun k => f (φ k) 0 + p 0 • (f (φ k) e0 - f (φ k) 0) + p 1 • (f (φ k) e1 - f (φ k) 0) :=
      funext fun k => isometry_affine (f (φ k)) p
    rw [hfun, mkIsom_apply]
    exact (hv_tend.add (hu0_tend.const_smul (p 0))).add (hu1_tend.const_smul (p 1))
  choose c hcC hcd using fun k => hf (φ k) p hp
  have hc_tend : Tendsto c atTop (𝓝 (mkIsom v u0 u1 hu0_norm hu1_norm hu01_orth p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.mp hfp_tend) (ε / 2) (half_pos hε)
    have h2 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / ((φ k : ℝ) + 1) < ε / 2 := by
      have ht0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact (ht0.comp hφ_mono.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [h1, h2] with k hk1 hk2
    calc
      dist (c k) (mkIsom v u0 u1 hu0_norm hu1_norm hu01_orth p)
          ≤ dist (c k) (f (φ k) p) + dist (f (φ k) p) (mkIsom v u0 u1 hu0_norm hu1_norm hu01_orth p) :=
        dist_triangle _ _ _
      _ = dist (f (φ k) p) (c k) + dist (f (φ k) p) (mkIsom v u0 u1 hu0_norm hu1_norm hu01_orth p) := by
        rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt (hcd k) hk2) hk1
      _ = ε := add_halves ε
  exact hC.isClosed.mem_of_tendsto hc_tend (Eventually.of_forall hcC)
