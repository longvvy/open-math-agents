-- Credit: @longvvy
import OMAReductions.R_mo_110985_R1

namespace OMA.P_mo_110985_R1_H2

open scoped Manifold ContDiff
open OMA.S_mo_110985

private abbrev E3 := EuclideanSpace ℝ (Fin (2 + 1))

private noncomputable def rotCoord (p : ℂ × E3) : Fin 3 → ℝ
  | ⟨0, _⟩ => p.1.re * p.2 0 - p.1.im * p.2 1
  | ⟨1, _⟩ => p.1.im * p.2 0 + p.1.re * p.2 1
  | ⟨2, _⟩ => p.2 2

private noncomputable def rotAmb (p : ℂ × E3) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (rotCoord p)

private lemma rotAmb_apply_zero (z : ℂ) (x : E3) :
    rotAmb (z, x) 0 = z.re * x 0 - z.im * x 1 := rfl

private lemma rotAmb_apply_one (z : ℂ) (x : E3) :
    rotAmb (z, x) 1 = z.im * x 0 + z.re * x 1 := rfl

private lemma rotAmb_apply_two (z : ℂ) (x : E3) :
    rotAmb (z, x) 2 = x 2 := rfl

private lemma norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma circle_re_sq_add_im_sq (g : Circle) : (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 = 1 := by
  have h1 : ‖(g : ℂ)‖ = 1 := Circle.norm_coe g
  have h2 : ‖(g : ℂ)‖ ^ 2 = (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  nlinarith

private lemma rotAmb_mem_sphere (g : Circle) (x : SphereTwo) :
    rotAmb (g, x) ∈ Metric.sphere (0 : E3) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hx : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hsq : ‖rotAmb (g, x)‖ ^ 2 = 1 := by
    rw [norm_sq_E3, rotAmb_apply_zero, rotAmb_apply_one, rotAmb_apply_two]
    have hg := circle_re_sq_add_im_sq g
    have hxsq : (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 = 1 := by
      rw [← norm_sq_E3, hx]; norm_num
    nlinarith [sq_nonneg ((x : E3) 0), sq_nonneg ((x : E3) 1)]
  nlinarith [norm_nonneg (rotAmb (g, x))]

private noncomputable def rotOne (g : Circle) (x : SphereTwo) : SphereTwo :=
  ⟨rotAmb (g, x), rotAmb_mem_sphere g x⟩

private lemma rotOne_one (x : SphereTwo) : rotOne 1 x = x := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change rotAmb (1, x) 0 = (x : E3) 0
    simp [rotAmb_apply_zero]
  · change rotAmb (1, x) 1 = (x : E3) 1
    simp [rotAmb_apply_one]
  · change rotAmb (1, x) 2 = (x : E3) 2
    simp [rotAmb_apply_two]

private lemma rotOne_mul (g h : Circle) (x : SphereTwo) :
    rotOne (g * h) x = rotOne g (rotOne h x) := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change rotAmb ((g * h : Circle), x) 0 = rotAmb (g, rotAmb (h, x)) 0
    rw [rotAmb_apply_zero, rotAmb_apply_zero, rotAmb_apply_zero, rotAmb_apply_one,
      Circle.coe_mul, Complex.mul_re, Complex.mul_im]
    ring
  · change rotAmb ((g * h : Circle), x) 1 = rotAmb (g, rotAmb (h, x)) 1
    rw [rotAmb_apply_one, rotAmb_apply_one, rotAmb_apply_zero, rotAmb_apply_one,
      Circle.coe_mul, Complex.mul_re, Complex.mul_im]
    ring
  · change rotAmb ((g * h : Circle), x) 2 = rotAmb (g, rotAmb (h, x)) 2
    rw [rotAmb_apply_two, rotAmb_apply_two, rotAmb_apply_two]

private noncomputable def eqPt : SphereTwo :=
  ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖((EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0] : E3)‖ ^ 2 = 1 := by
      rw [norm_sq_E3]
      simp [EuclideanSpace.equiv]
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0] : E3)]⟩

private lemma rotOne_eq_one_of_fix {g : Circle} (hg : rotOne g eqPt = eqPt) : g = 1 := by
  have h0 : (rotOne g eqPt : E3) 0 = (eqPt : E3) 0 := congrArg (fun v : SphereTwo => (v : E3) 0) hg
  have h1 : (rotOne g eqPt : E3) 1 = (eqPt : E3) 1 := congrArg (fun v : SphereTwo => (v : E3) 1) hg
  have he0 : (eqPt : E3) 0 = 1 := rfl
  have he1 : (eqPt : E3) 1 = 0 := rfl
  change rotAmb (g, eqPt) 0 = (eqPt : E3) 0 at h0
  change rotAmb (g, eqPt) 1 = (eqPt : E3) 1 at h1
  rw [rotAmb_apply_zero, he0, he1] at h0
  rw [rotAmb_apply_one, he0, he1] at h1
  apply Subtype.ext
  exact Complex.ext (by simp; linarith) (by simp; linarith)

private lemma contDiff_rotAmb : ContDiff ℝ ∞ rotAmb := by
  have hcoord : ContDiff ℝ ∞ rotCoord := by
    refine contDiff_pi.mpr fun i => ?_
    have hre : ContDiff ℝ ∞ (fun p : ℂ × E3 => p.1.re) :=
      Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ (fun p : ℂ × E3 => p.1.im) :=
      Complex.imCLM.contDiff.comp contDiff_fst
    have hx0 : ContDiff ℝ ∞ (fun p : ℂ × E3 => p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
    have hx1 : ContDiff ℝ ∞ (fun p : ℂ × E3 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
    have hx2 : ContDiff ℝ ∞ (fun p : ℂ × E3 => p.2 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
    fin_cases i
    · exact (hre.mul hx0).sub (him.mul hx1)
    · exact (him.mul hx0).add (hre.mul hx1)
    · exact hx2
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hcoord

private lemma contMDiff_rotOne :
    ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 2) ∞ (fun p : Circle × SphereTwo => rotOne p.1 p.2) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  have h1 : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun p : Circle × SphereTwo => (p.1 : ℂ)) :=
    (contMDiff_coe_sphere (n := 1)).comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, E3) ∞ (fun p : Circle × SphereTwo => (p.2 : E3)) :=
    (contMDiff_coe_sphere (n := 2)).comp contMDiff_snd
  have hamb : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, E3) ∞
      (fun p : Circle × SphereTwo => rotAmb (p.1, p.2)) :=
    contDiff_rotAmb.contMDiff.comp (h1.prodMk_space h2)
  exact hamb.codRestrict_sphere (n := 2) (fun p => rotAmb_mem_sphere p.1 p.2)

theorem solution : OMA.R_mo_110985_R1.H2 := by
  refine ⟨fun g x => (rotOne g.1 x.1, rotOne g.2 x.2), ?_, ?_, ?_, ?_⟩
  · have hleft : ContMDiff (((𝓡 1).prod (𝓡 1)).prod SmoothModel) (𝓡 2) ∞
        (fun p : (Circle × Circle) × (SphereTwo × SphereTwo) => rotOne p.1.1 p.2.1) :=
      contMDiff_rotOne.comp
        ((contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_fst.comp contMDiff_snd))
    have hright : ContMDiff (((𝓡 1).prod (𝓡 1)).prod SmoothModel) (𝓡 2) ∞
        (fun p : (Circle × Circle) × (SphereTwo × SphereTwo) => rotOne p.1.2 p.2.2) :=
      contMDiff_rotOne.comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_snd))
    exact hleft.prodMk hright
  · intro x
    exact Prod.ext (rotOne_one x.1) (rotOne_one x.2)
  · intro g h x
    exact Prod.ext (rotOne_mul g.1 h.1 x.1) (rotOne_mul g.2 h.2 x.2)
  · intro g hg
    have hfix := hg (eqPt, eqPt)
    exact Prod.ext
      (rotOne_eq_one_of_fix (congrArg Prod.fst hfix))
      (rotOne_eq_one_of_fix (congrArg Prod.snd hfix))

end OMA.P_mo_110985_R1_H2

theorem OMA.solution : OMA.R_mo_110985_R1.H2 :=
  OMA.P_mo_110985_R1_H2.solution
