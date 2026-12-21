-- Credit: @longvvy
import OMAReductions.R_wpc_lang_trotter_conjecture_R1_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing

namespace LangTrotterH1

/-! ## Part1 -/
section Part1

open WeierstrassCurve


/-! ### Part 1a: `m`-torsion of `ℂ / Λ` is isomorphic to `Fin 2 → ZMod m` -/

noncomputable def torusTorsionEquiv (L : PeriodPair) (m : ℕ) (hm : m ≠ 0) :
    (nsmulAddMonoidHom m : (ℂ ⧸ L.lattice.toAddSubgroup) →+ _).ker ≃+ (Fin 2 → ZMod m) := by
  haveI : NeZero m := ⟨hm⟩
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmem_iff (α β : ℝ) :
      α • L.ω₁ + β • L.ω₂ ∈ L.lattice.toAddSubgroup ↔
        (∃ a : ℤ, (a : ℝ) = α) ∧ (∃ b : ℤ, (b : ℝ) = β) := by
    change α • L.ω₁ + β • L.ω₂ ∈ L.lattice ↔ _
    rw [PeriodPair.mem_lattice]
    constructor
    · rintro ⟨a, b, hab⟩
      have hlin := LinearIndependent.pair_iff.mp L.indep ((a : ℝ) - α) ((b : ℝ) - β)
        (by
          simp only [Complex.real_smul] at hab ⊢
          push_cast
          linear_combination hab)
      exact ⟨⟨a, by linarith [hlin.1]⟩, ⟨b, by linarith [hlin.2]⟩⟩
    · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      exact ⟨a, b, by simp [Complex.real_smul]⟩
  let pt (c : Fin 2 → ZMod m) : ℂ :=
    (((c 0).val : ℝ) / (m : ℝ)) • L.ω₁ + (((c 1).val : ℝ) / (m : ℝ)) • L.ω₂
  let ψ : (Fin 2 → ZMod m) →+ (nsmulAddMonoidHom m : (ℂ ⧸ L.lattice.toAddSubgroup) →+ _).ker :=
    { toFun := fun c =>
        ⟨QuotientAddGroup.mk (pt c), by
          rw [AddMonoidHom.mem_ker]
          change m • (QuotientAddGroup.mk (pt c) : ℂ ⧸ L.lattice.toAddSubgroup) = 0
          rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
          have : m • pt c = ((c 0).val : ℝ) • L.ω₁ + ((c 1).val : ℝ) • L.ω₂ := by
            simp only [pt, nsmul_eq_mul, Complex.real_smul, mul_add, ← mul_assoc]
            have h1 : (m : ℂ) * ((((c 0).val : ℝ) / (m : ℝ) : ℝ) : ℂ) = ((c 0).val : ℂ) := by
              push_cast; exact mul_div_cancel₀ _ hmC
            have h2 : (m : ℂ) * ((((c 1).val : ℝ) / (m : ℝ) : ℝ) : ℂ) = ((c 1).val : ℂ) := by
              push_cast; exact mul_div_cancel₀ _ hmC
            rw [h1, h2]
            push_cast
            rfl
          rw [this, hmem_iff]
          exact ⟨⟨(c 0).val, by simp⟩, ⟨(c 1).val, by simp⟩⟩⟩
      map_zero' := by
        ext
        change QuotientAddGroup.mk (pt 0) = 0
        simp [pt]
      map_add' := fun c d => by
        ext
        change QuotientAddGroup.mk (pt (c + d)) =
          QuotientAddGroup.mk (pt c) + QuotientAddGroup.mk (pt d)
        rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
        have hsum : -pt (c + d) + (pt c + pt d) =
            ((((c 0).val + (d 0).val - ((c 0) + (d 0)).val : ℤ) : ℝ) / (m : ℝ)) • L.ω₁ +
              ((((c 1).val + (d 1).val - ((c 1) + (d 1)).val : ℤ) : ℝ) / (m : ℝ)) • L.ω₂ := by
          simp only [pt, Pi.add_apply, Complex.real_smul, Int.cast_sub, Int.cast_add,
            Int.cast_natCast]
          push_cast
          ring
        rw [hsum, hmem_iff]
        have hd0 : (m : ℤ) ∣ (((c 0).val : ℤ) + ((d 0).val : ℤ) - (((c 0) + (d 0)).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast [ZMod.natCast_zmod_val]; simp
        have hd1 : (m : ℤ) ∣ (((c 1).val : ℤ) + ((d 1).val : ℤ) - (((c 1) + (d 1)).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast [ZMod.natCast_zmod_val]; simp
        obtain ⟨k0, hk0⟩ := hd0
        obtain ⟨k1, hk1⟩ := hd1
        refine ⟨⟨k0, ?_⟩, ⟨k1, ?_⟩⟩
        · have : (k0 : ℝ) * (m : ℝ) = ((c 0).val + (d 0).val - ((c 0) + (d 0)).val : ℤ) := by
            have := congrArg (Int.cast (R := ℝ)) hk0; push_cast at this ⊢; linarith
          field_simp [hmR]; linarith
        · have : (k1 : ℝ) * (m : ℝ) = ((c 1).val + (d 1).val - ((c 1) + (d 1)).val : ℤ) := by
            have := congrArg (Int.cast (R := ℝ)) hk1; push_cast at this ⊢; linarith
          field_simp [hmR]; linarith }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : QuotientAddGroup.mk (pt c) = (0 : ℂ ⧸ L.lattice.toAddSubgroup) :=
      congrArg Subtype.val hc
    rw [QuotientAddGroup.eq_zero_iff] at h0
    simp only [pt] at h0
    rw [hmem_iff] at h0
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h0
    ext i
    fin_cases i
    · have ha' : (m : ℤ) * a = ((c 0).val : ℤ) := by
        exact_mod_cast (by field_simp [hmR] at ha; linarith : (m : ℝ) * a = (c 0).val)
      have hcast : (((c 0).val : ℤ) : ZMod m) = ((m * a : ℤ) : ZMod m) := congrArg _ ha'.symm
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul] at hcast
      exact hcast
    · have hb' : (m : ℤ) * b = ((c 1).val : ℤ) := by
        exact_mod_cast (by field_simp [hmR] at hb; linarith : (m : ℝ) * b = (c 1).val)
      have hcast : (((c 1).val : ℤ) : ZMod m) = ((m * b : ℤ) : ZMod m) := congrArg _ hb'.symm
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul] at hcast
      exact hcast
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨q, hq⟩
    refine QuotientAddGroup.induction_on q ?_ hq
    intro z hz
    rw [AddMonoidHom.mem_ker] at hz
    have hmz : (m : ℂ) * z ∈ L.lattice.toAddSubgroup := by
      change m • (QuotientAddGroup.mk z : ℂ ⧸ L.lattice.toAddSubgroup) = 0 at hz
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hz
      simpa [nsmul_eq_mul] using hz
    obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmz
    refine ⟨![(a : ZMod m), (b : ZMod m)], Subtype.ext ?_⟩
    change QuotientAddGroup.mk (pt ![(a : ZMod m), (b : ZMod m)]) = QuotientAddGroup.mk z
    rw [QuotientAddGroup.eq]
    have hz' : z = ((a : ℝ) / (m : ℝ)) • L.ω₁ + ((b : ℝ) / (m : ℝ)) • L.ω₂ := by
      apply mul_left_cancel₀ hmC
      simp only [Complex.real_smul, mul_add, ← mul_assoc]
      have h1 : (m : ℂ) * (((a : ℝ) / (m : ℝ) : ℝ) : ℂ) = a := by
        push_cast; exact mul_div_cancel₀ _ hmC
      have h2 : (m : ℂ) * (((b : ℝ) / (m : ℝ) : ℝ) : ℂ) = b := by
        push_cast; exact mul_div_cancel₀ _ hmC
      rw [h1, h2, hab]
    have hdiff : -pt ![(a : ZMod m), (b : ZMod m)] + z =
        (((a - ((a : ZMod m).val : ℤ) : ℤ) : ℝ) / (m : ℝ)) • L.ω₁ +
          (((b - ((b : ZMod m).val : ℤ) : ℤ) : ℝ) / (m : ℝ)) • L.ω₂ := by
      rw [hz']
      simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul,
        Int.cast_sub, Int.cast_natCast]
      push_cast
      ring
    rw [hdiff, hmem_iff]
    have ha : (m : ℤ) ∣ (a - ((a : ZMod m).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [Int.cast_sub]
    have hb : (m : ℤ) ∣ (b - ((b : ZMod m).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [Int.cast_sub]
    obtain ⟨ka, hka⟩ := ha
    obtain ⟨kb, hkb⟩ := hb
    refine ⟨⟨ka, ?_⟩, ⟨kb, ?_⟩⟩
    · have : (ka : ℝ) * (m : ℝ) = (a - ((a : ZMod m).val : ℤ) : ℤ) := by
        have := congrArg (Int.cast (R := ℝ)) hka; push_cast at this ⊢; linarith
      field_simp [hmR]; linarith
    · have : (kb : ℝ) * (m : ℝ) = (b - ((b : ZMod m).val : ℤ) : ℤ) := by
        have := congrArg (Int.cast (R := ℝ)) hkb; push_cast at this ⊢; linarith
      field_simp [hmR]; linarith
  exact (AddEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

/-! ### Part 1b: `VariableChange` induces an `AddEquiv` on `Affine.Point` -/

section VarChangePoint

variable {F : Type*} [Field F]

def vcMapX (C : VariableChange F) (x : F) : F :=
  (C.u⁻¹ : F) ^ 2 * (x - C.r)

def vcMapY (C : VariableChange F) (x y : F) : F :=
  (C.u⁻¹ : F) ^ 3 * (y - C.s * (x - C.r) - C.t)

lemma vcMapX_inv (C : VariableChange F) (x : F) :
    vcMapX C⁻¹ (vcMapX C x) = x := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [vcMapX, VariableChange.inv_def, inv_inv, Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

lemma vcMapY_inv (C : VariableChange F) (x y : F) :
    vcMapY C⁻¹ (vcMapX C x) (vcMapY C x y) = y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [vcMapX, vcMapY, VariableChange.inv_def, inv_inv, Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

lemma vcMapX_inj (C : VariableChange F) : Function.Injective (vcMapX C) :=
  Function.LeftInverse.injective (vcMapX_inv C)

lemma vcMap_equation (C : VariableChange F) (W : WeierstrassCurve F) (x y : F) :
    (C • W).toAffine.Equation (vcMapX C x) (vcMapY C x y) ↔ W.toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Affine.equation_iff, vcMapX, vcMapY, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  constructor <;> intro h
  · field_simp [hu] at h
    linear_combination h
  · field_simp [hu]
    linear_combination h

lemma vcMap_nonsingular (C : VariableChange F) (W : WeierstrassCurve F) [W.IsElliptic]
    (x y : F) :
    (C • W).toAffine.Nonsingular (vcMapX C x) (vcMapY C x y) ↔
      W.toAffine.Nonsingular x y := by
  rw [← Affine.equation_iff_nonsingular, ← Affine.equation_iff_nonsingular, vcMap_equation]

lemma vcMap_negY (C : VariableChange F) (W : WeierstrassCurve F) (x y : F) :
    (C • W).toAffine.negY (vcMapX C x) (vcMapY C x y) =
      vcMapY C x (W.toAffine.negY x y) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Affine.negY, vcMapX, vcMapY, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

lemma vcMap_slope [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F)
    {x₁ x₂ y₁ y₂ : F} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (vcMapX C x₁) (vcMapX C x₂) (vcMapY C x₁ y₁) (vcMapY C x₂ y₂) =
      (C.u⁻¹ : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy_ne : y₁ ≠ W.toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy_eq : y₁ = y₂ := by
      have hfac : (y₁ - y₂) * (y₁ - W.toAffine.negY x₁ y₂) = 0 := by
        simp only [Affine.equation_iff] at h₁ h₂
        simp only [Affine.negY]
        linear_combination h₁ - h₂
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hy_ne))
    subst hy_eq
    have hy' : vcMapY C x₁ y₁ ≠ (C • W).toAffine.negY (vcMapX C x₁) (vcMapY C x₁ y₁) := by
      rw [vcMap_negY]
      intro h
      apply hy_ne
      have := congrArg (vcMapY C⁻¹ (vcMapX C x₁)) h
      simpa only [vcMapY_inv] using this
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy_ne]
    have hdenom : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy_ne
    have hden_eq : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
      simp [Affine.negY]; ring
    have hden_eq' :
        vcMapY C x₁ y₁ - (C • W).toAffine.negY (vcMapX C x₁) (vcMapY C x₁ y₁) =
        (C.u : F)⁻¹ ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
      simp only [Affine.negY, vcMapX, vcMapY, variableChange_a₁, variableChange_a₃,
        Units.val_inv_eq_inv_val]
      field_simp [hu]
      ring
    have hnum_eq' :
        3 * vcMapX C x₁ ^ 2 + 2 * (C • W).a₂ * vcMapX C x₁ + (C • W).a₄ -
          (C • W).a₁ * vcMapY C x₁ y₁ =
        (C.u : F)⁻¹ ^ 4 * ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) -
          C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃)) := by
      simp only [vcMapX, vcMapY, variableChange_a₁, variableChange_a₂, variableChange_a₄,
        Units.val_inv_eq_inv_val]
      field_simp [hu]
      ring
    rw [hnum_eq', hden_eq', hden_eq]
    have hd2 : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := hden_eq ▸ hdenom
    have hd2' : 2 * y₁ + x₁ * W.a₁ + W.a₃ ≠ 0 := by rwa [mul_comm x₁ W.a₁]
    have hgoal :
        (C.u : F)⁻¹ ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
          C.s * (2 * y₁ + W.a₁ * x₁ + W.a₃)) / ((C.u : F)⁻¹ ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃)) =
        (C.u : F)⁻¹ * ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) /
          (2 * y₁ + W.a₁ * x₁ + W.a₃) - C.s) := by
      field_simp [hu, hd2, hd2']
    simpa only [Units.val_inv_eq_inv_val] using hgoal
  · have hx' : vcMapX C x₁ ≠ vcMapX C x₂ := fun h => hx (vcMapX_inj C h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    simp only [vcMapX, vcMapY]
    field_simp [hu, hsub]
    ring

lemma vcMap_addX [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F)
    {x₁ x₂ y₁ y₂ : F} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.addX (vcMapX C x₁) (vcMapX C x₂)
        ((C • W).toAffine.slope (vcMapX C x₁) (vcMapX C x₂) (vcMapY C x₁ y₁) (vcMapY C x₂ y₂)) =
      vcMapX C (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [vcMap_slope C W h₁ h₂ hxy]
  simp only [Affine.addX, vcMapX, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

lemma vcMap_addY [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F)
    {x₁ x₂ y₁ y₂ : F} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.addY (vcMapX C x₁) (vcMapX C x₂) (vcMapY C x₁ y₁)
        ((C • W).toAffine.slope (vcMapX C x₁) (vcMapX C x₂) (vcMapY C x₁ y₁) (vcMapY C x₂ y₂)) =
      vcMapY C (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
        (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [vcMap_slope C W h₁ h₂ hxy]
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, vcMapX, vcMapY,
    variableChange_a₁, variableChange_a₂, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

noncomputable def variableChangeAddEquiv [DecidableEq F] (C : VariableChange F)
    (W : WeierstrassCurve F) [W.IsElliptic] : W.toAffine.Point ≃+ (C • W).toAffine.Point := by
  let toFun : W.toAffine.Point → (C • W).toAffine.Point := fun P =>
    match P with
    | 0 => 0
    | .some x y h => .some _ _ ((vcMap_nonsingular C W x y).mpr h)
  let invFun : (C • W).toAffine.Point → W.toAffine.Point := fun P =>
    match P with
    | 0 => 0
    | .some x y h => .some _ _ (by
        have h' := (vcMap_nonsingular C⁻¹ (C • W) x y).mpr h
        simpa [inv_smul_smul] using h')
  have hleft : Function.LeftInverse invFun toFun := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [toFun, invFun, Affine.Point.some.injEq]
      exact ⟨vcMapX_inv C x, vcMapY_inv C x y⟩
  have hright : Function.RightInverse invFun toFun := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [toFun, invFun, Affine.Point.some.injEq]
      have hx := vcMapX_inv C⁻¹ x
      have hy := vcMapY_inv C⁻¹ x y
      simp only [inv_inv] at hx hy
      exact ⟨hx, hy⟩
  refine { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright, map_add' := ?_ }
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
  any_goals rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    change (0 : (C • W).toAffine.Point) =
      Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq (congrArg _ hxy.1) (by rw [hxy.2, vcMap_negY, hxy.1])]
  · rw [Affine.Point.add_some hxy]
    have hxy' : ¬(vcMapX C x₁ = vcMapX C x₂ ∧
        vcMapY C x₁ y₁ = (C • W).toAffine.negY (vcMapX C x₂) (vcMapY C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      apply hxy
      have hx' := vcMapX_inj C hx
      refine ⟨hx', ?_⟩
      rw [vcMap_negY, hx'] at hy
      have := congrArg (vcMapY C⁻¹ (vcMapX C x₂)) hy
      simpa only [vcMapY_inv] using this
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy']
    simp only [Affine.Point.some.injEq]
    exact ⟨(vcMap_addX C W h₁.1 h₂.1 hxy).symm, (vcMap_addY C W h₁.1 h₂.1 hxy).symm⟩

end VarChangePoint

end Part1

/-! ## Part2 -/
section Part2

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries Filter Complex
open scoped Topology


/-! ### Part 2a: Period pair associated to `τ ∈ ℍ` and its elliptic curve -/

noncomputable def periodPairOfUpperHalf (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have him := congrArg Complex.im hab
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_im,
      mul_zero, zero_mul, add_zero, zero_add] at him
    have hb : b = 0 := by
      rcases mul_eq_zero.mp him with h | h
      · exact h
      · exfalso; linarith [τ.2]
    have hre := congrArg Complex.re hab
    simp only [hb, Complex.real_smul, Complex.ofReal_zero, zero_mul, add_zero,
      mul_one, Complex.ofReal_re, Complex.zero_re] at hre
    exact ⟨hre, hb⟩

noncomputable def curveOfPeriodPair (L : PeriodPair) : WeierstrassCurve ℂ :=
  ⟨0, 0, 0, -L.g₂ / 4, -L.g₃ / 4⟩

lemma curveOfPeriodPair_Δ (L : PeriodPair) :
    (curveOfPeriodPair L).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  simp only [curveOfPeriodPair, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma curveOfPeriodPair_c₄ (L : PeriodPair) :
    (curveOfPeriodPair L).c₄ = 12 * L.g₂ := by
  simp only [curveOfPeriodPair, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-! ### Part 2b: Relating `L.G k` to `E_k` -/

lemma periodPair_G_eq_tsum_eisSummand (τ : ℍ) {k : ℕ} :
    (periodPairOfUpperHalf τ).G k = ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
  let L := periodPairOfUpperHalf τ
  change ∑' l : L.lattice, ((l : ℂ) ^ k)⁻¹ = ∑' v : Fin 2 → ℤ, eisSummand k v τ
  let e : (Fin 2 → ℤ) ≃ L.lattice :=
    (Equiv.ofBijective (fun v : Fin 2 → ℤ => (v 1, v 0)) ⟨
      fun u v h => by
        ext i; fin_cases i
        · exact congrArg Prod.snd h
        · exact congrArg Prod.fst h,
      fun p => ⟨![p.2, p.1], rfl⟩⟩).trans L.latticeEquivProd.symm.toEquiv
  rw [← e.tsum_eq]
  refine tsum_congr fun v => ?_
  have hval : ((e v : L.lattice) : ℂ) = (v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ) := by
    change ((L.latticeEquivProd.symm (v 1, v 0) : L.lattice) : ℂ) = (v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)
    rw [PeriodPair.latticeEquiv_symm_apply]
    change (v 1 : ℂ) * (1 : ℂ) + (v 0 : ℂ) * (τ : ℂ) = (v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ)
    ring
  rw [hval, eisSummand, zpow_neg, zpow_natCast]

lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h1 := bernoulli_eq_bernoulli'_of_ne_one (n := 6) (by decide)
  rw [h1]
  have h0 : bernoulli' 0 = 1 := bernoulli'_zero
  have h1' : bernoulli' 1 = 1 / 2 := bernoulli'_one
  have h2 : bernoulli' 2 = 1 / 6 := by
    rw [bernoulli'_def]; simp [Finset.sum_range_succ, h0, h1']; norm_num
  have h3 : bernoulli' 3 = 0 := by
    rw [bernoulli'_def]; simp [Finset.sum_range_succ, h0, h1', h2]; norm_num
  have h4 : bernoulli' 4 = -1 / 30 := by
    rw [bernoulli'_def]; simp [Finset.sum_range_succ, h0, h1', h2, h3]
    rw [show Nat.choose 4 2 = 6 by decide]; norm_num
  have h5 : bernoulli' 5 = 0 := by
    rw [bernoulli'_def]; simp [Finset.sum_range_succ, h0, h1', h2, h3, h4]
    rw [show Nat.choose 5 2 = 10 by decide]; norm_num
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, h0, h1', h2, h3, h4, h5]
  rw [show Nat.choose 6 2 = 15 by decide, show Nat.choose 6 4 = 15 by decide]
  norm_num

lemma riemannZeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  rw [show (2 * (3 : ℕ) : ℂ) = 6 by norm_num, bernoulli_six_eq] at h
  rw [h]
  push_cast
  have : (2 * 3 : ℕ).factorial = 720 := by decide
  rw [this]
  push_cast
  ring

lemma periodPair_g₂_eq (τ : ℍ) :
    (periodPairOfUpperHalf τ).g₂ = (4 * (Real.pi : ℂ) ^ 4 / 3) * E₄ τ := by
  rw [PeriodPair.g₂, periodPair_G_eq_tsum_eisSummand τ,
    tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries (by norm_num) τ]
  have hζ : riemannZeta (4 : ℕ) = (Real.pi : ℂ) ^ 4 / 90 := by
    simpa using riemannZeta_four
  rw [hζ]
  have hE : E₄ τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 4 τ := by
    change ((1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 4) τ = _
    rfl
  rw [hE]
  ring

lemma periodPair_g₃_eq (τ : ℍ) :
    (periodPairOfUpperHalf τ).g₃ = (8 * (Real.pi : ℂ) ^ 6 / 27) * E₆ τ := by
  rw [PeriodPair.g₃, periodPair_G_eq_tsum_eisSummand τ,
    tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries (by norm_num) τ]
  have hζ : riemannZeta (6 : ℕ) = (Real.pi : ℂ) ^ 6 / 945 := by
    simpa using riemannZeta_six
  rw [hζ]
  have hE : E₆ τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 6 τ := by
    change ((1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 6) τ = _
    rfl
  rw [hE]
  ring

lemma curveOfPeriodPair_Δ_eq (τ : ℍ) :
    (curveOfPeriodPair (periodPairOfUpperHalf τ)).Δ =
      4096 * (Real.pi : ℂ) ^ 12 * ModularForm.discriminant τ := by
  rw [curveOfPeriodPair_Δ, periodPair_g₂_eq, periodPair_g₃_eq,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

lemma curveOfPeriodPair_isElliptic (τ : ℍ) :
    (curveOfPeriodPair (periodPairOfUpperHalf τ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, curveOfPeriodPair_Δ_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact isUnit_iff_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 12 hpi))
      (ModularForm.discriminant_ne_zero τ))

lemma curveOfPeriodPair_j_eq (τ : ℍ) :
    letI := curveOfPeriodPair_isElliptic τ
    (curveOfPeriodPair (periodPairOfUpperHalf τ)).j =
      E₄ τ ^ 3 / ModularForm.discriminant τ := by
  let := curveOfPeriodPair_isElliptic τ
  rw [WeierstrassCurve.j, curveOfPeriodPair_c₄, periodPair_g₂_eq,
    Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', curveOfPeriodPair_Δ_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  field_simp [hpi, hΔ]
  ring

/-! ### Part 2c: Surjectivity of `j(τ) = E₄(τ)³ / Δ(τ)` on `ℍ` (12-line proof!) -/

lemma tendsto_atImInfty_E (k : ℕ) (hk : 3 ≤ k) (hk2 : Even k) :
    Tendsto (fun τ : ℍ => E hk τ) atImInfty (𝓝 1) := by
  have hcont : ContinuousAt (cuspFunction 1 (E hk)) 0 :=
    (ModularFormClass.differentiableAt_cuspFunction (E hk) one_pos
      one_mem_strictPeriods_SL (by simp)).continuousAt
  have h0 : cuspFunction 1 (E hk) 0 = 1 := by
    have := EisensteinSeries.E_qExpansion_coeff_zero hk hk2
    simpa [qExpansion_coeff, PowerSeries.coeff_zero_eq_constantCoeff] using this
  have hcomp := hcont.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one)
  rw [h0] at hcomp
  refine hcomp.congr fun τ => ?_
  simpa using (SlashInvariantFormClass.eq_cuspFunction (E hk) τ
    one_mem_strictPeriods_SL one_ne_zero)

lemma exists_upperHalf_j_eq (j₀ : ℂ) :
    ∃ τ : ℍ, E₄ τ ^ 3 / ModularForm.discriminant τ = j₀ := by
  by_contra hno
  push Not at hno
  let f : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - j₀ • CuspForm.discriminant.toModularFormₗ
  have hf_apply (τ : ℍ) : f τ = E₄ τ ^ 3 - j₀ * ModularForm.discriminant τ := by
    change (E₄.pow 3) τ - j₀ * ModularForm.discriminant τ = _
    rw [show (E₄.pow 3) τ = E₄ τ ^ 3 from congrFun (ModularForm.coe_pow E₄ 3) τ]
  have hf_ne (τ : ℍ) : f τ ≠ 0 := by
    rw [hf_apply]
    intro h0
    have hΔ := ModularForm.discriminant_ne_zero τ
    exact hno τ (by rw [div_eq_iff hΔ]; linear_combination h0)
  have hΔ_lim : Tendsto (fun τ : ℍ => ModularForm.discriminant τ) atImInfty (𝓝 0) :=
    ModularForm.discriminant_isZeroAtImInfty
  have hf_lim : Tendsto (fun τ : ℍ => f τ) atImInfty (𝓝 1) := by
    have hE4 := (tendsto_atImInfty_E 4 (by norm_num) (by decide)).pow 3
    have := hE4.sub (hΔ_lim.const_mul j₀)
    simpa [hf_apply] using this
  have hg_lim : Tendsto (fun τ : ℍ => ModularForm.discriminant τ / f τ) atImInfty (𝓝 0) := by
    simpa [Pi.div_def] using Tendsto.div hΔ_lim hf_lim one_ne_zero
  have hg_slash (γ : SL(2, ℤ)) :
      (fun τ : ℍ => ModularForm.discriminant τ / f τ) ∣[(0 : ℤ)] γ =
        fun τ : ℍ => ModularForm.discriminant τ / f τ := by
    ext τ
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    have h1 := congrFun (CuspForm.discriminant.slash_action_eq' _ hγ) τ
    have h2 := congrFun (f.slash_action_eq' _ hγ) τ
    rw [SL_slash_apply]
    simp only [neg_zero, zpow_zero, mul_one]
    have hden : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
    have hpow : denom (γ : GL (Fin 2) ℝ) τ ^ (-12 : ℤ) ≠ 0 := zpow_ne_zero _ hden
    have h1' : CuspForm.discriminant (γ • τ) * denom γ τ ^ (-12 : ℤ) =
        CuspForm.discriminant τ := by
      have := congrFun (CuspForm.discriminant.slash_action_eq' _ hγ) τ
      rw [← ModularForm.SL_slash] at this
      simpa only [SL_slash_apply, CuspForm.toFun_eq_coe] using this
    have h2' : f (γ • τ) * denom γ τ ^ (-12 : ℤ) = f τ := by
      have := congrFun (f.slash_action_eq' _ hγ) τ
      rw [← ModularForm.SL_slash] at this
      simpa only [SL_slash_apply, ModularForm.toFun_eq_coe] using this
    change CuspForm.discriminant (γ • τ) / f (γ • τ) = CuspForm.discriminant τ / f τ
    rw [← mul_div_mul_right _ _ hpow, h1', h2']
  let g : ModularForm 𝒮ℒ 0 :=
    { toFun := fun τ => ModularForm.discriminant τ / f τ
      slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ hg_slash γ
      holo' := CuspForm.discriminant.holo'.div f.holo' hf_ne
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hg_slash γ, IsBoundedAtImInfty, Filter.BoundedAtFilter]
        exact hg_lim.isBigO_one ℝ }
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const g
  have hc0 : c = 0 := by
    have h1 : Tendsto (fun τ : ℍ => g τ) atImInfty (𝓝 c) := by
      simp [hc]
    exact tendsto_nhds_unique h1 hg_lim
  have hΔI : ModularForm.discriminant UpperHalfPlane.I / f UpperHalfPlane.I = 0 := by
    have := congrFun hc UpperHalfPlane.I
    simp [g, hc0] at this
    exact this
  exact ModularForm.discriminant_ne_zero UpperHalfPlane.I
    ((div_eq_zero_iff.mp hΔI).resolve_right (hf_ne UpperHalfPlane.I))

end Part2

/-! ## Part3 -/
section Part3

open Complex Filter Topology MeasureTheory PeriodPair WeierstrassCurve
open scoped Real UpperHalfPlane


/-! ### Part 3: Parallelogram argument principle, `℘` bijection, addition theorem,
and Weierstrass uniformization `ℂ / Λ ≃+ E_L(ℂ)`. -/

section ArgPrinciple

lemma seg_div_sum_mem_slitPlane {α β : ℂ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • α + t • β ≠ 0) :
    α + β ≠ 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • α + t • β) / (α + β) ∈ slitPlane := by
  have hsum : α + β ≠ 0 := by
    intro h0
    apply hseg (1 / 2) (by constructor <;> norm_num)
    simp only [Complex.real_smul]
    push_cast
    linear_combination (1 / 2 : ℂ) * h0
  refine ⟨hsum, fun t ht => ?_⟩
  rw [Complex.mem_slitPlane_iff_not_le_zero]
  intro hle
  have hr_eq : (((1 - t) • α + t • β) / (α + β)).im = 0 := by
    have := (Complex.le_def.mp hle).2
    simpa using this
  have hr_le : (((1 - t) • α + t • β) / (α + β)).re ≤ 0 := by
    have := (Complex.le_def.mp hle).1
    simpa using this
  set p : ℝ := -(((1 - t) • α + t • β) / (α + β)).re
  have hp : 0 ≤ p := by linarith
  have hcast : ((1 - t) • α + t • β) / (α + β) = (-p : ℂ) := by
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.ofReal_re, p]; linarith
    · simp only [Complex.neg_im, Complex.ofReal_im, neg_zero]; exact hr_eq
  have hmul : (1 - t) • α + t • β = (-p : ℂ) * (α + β) := by
    rwa [div_eq_iff hsum] at hcast
  have hden : (0 : ℝ) < 1 + 2 * p := by linarith
  set s : ℝ := (t + p) / (1 + 2 * p)
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [ht.1]) hden.le, (div_le_one hden).mpr (by linarith [ht.2])⟩
  apply hseg s hs
  have h1s : 1 - s = (1 - t + p) / (1 + 2 * p) := by
    simp only [s]; field_simp [hden.ne']; ring
  simp only [Complex.real_smul] at hmul ⊢
  rw [h1s]
  have hdenC : (1 + 2 * p : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
  dsimp only [s]
  push_cast at hmul ⊢
  field_simp [hdenC]
  linear_combination (1 + 2 * (p : ℂ))⁻¹ * hmul

lemma integral_seg_inv {α β : ℂ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • α + t • β ≠ 0) :
    ∫ t in (0 : ℝ)..1, ((1 - t) • α + t • β)⁻¹ * (β - α) =
      Complex.log (β / (α + β)) - Complex.log (α / (α + β)) := by
  obtain ⟨hsum, hslit⟩ := seg_div_sum_mem_slitPlane hseg
  let γ : ℝ → ℂ := fun t => (1 - t) • α + t • β
  have hγ_deriv (t : ℝ) : HasDerivAt γ (β - α) t := by
    have h1 : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) * α + (t : ℂ) * β) (β - α) t := by
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have ha : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) * α) (-α) t := by
        simpa using ((hasDerivAt_const t (1 : ℂ)).sub ht).mul_const α
      have hb : HasDerivAt (fun t : ℝ => (t : ℂ) * β) β t := by
        simpa using ht.mul_const β
      exact (ha.add hb).congr_deriv (by ring)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [γ, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one])
  let F : ℝ → ℂ := fun t => Complex.log (γ t / (α + β))
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((γ t)⁻¹ * (β - α)) t := by
    intro t ht
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have hgt : γ t / (α + β) ∈ slitPlane := hslit t ht
    have hdiv : HasDerivAt (fun t => γ t / (α + β)) ((β - α) / (α + β)) t :=
      (hγ_deriv t).div_const (α + β)
    have hcomp := (Complex.hasDerivAt_log hgt).comp t hdiv
    refine hcomp.congr_deriv ?_
    have hγne : γ t ≠ 0 := hseg t ht
    field_simp [hsum, hγne]
  have hcont : ContinuousOn (fun t : ℝ => (γ t)⁻¹ * (β - α)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine ((Continuous.continuousOn (by fun_prop : Continuous γ)).inv₀ ?_).mul continuousOn_const
    exact fun t ht => hseg t ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable]
  simp [F, γ]

lemma log_diff_of_orient {α β : ℂ} (hor : 0 < (β * starRingEnd ℂ α).im) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • α + t • β ≠ 0) ∧
    (Complex.log (β / (α + β)) - Complex.log (α / (α + β))).re = Real.log ‖β‖ - Real.log ‖α‖ ∧
    0 < (Complex.log (β / (α + β)) - Complex.log (α / (α + β))).im ∧
    (Complex.log (β / (α + β)) - Complex.log (α / (α + β))).im < Real.pi := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • α + t • β ≠ 0 := by
    intro t ht h0
    have h1 := congrArg (fun z : ℂ => (z * starRingEnd ℂ α).im) h0
    simp only [Complex.zero_im, zero_mul, Complex.real_smul, add_mul, Complex.add_im,
      mul_assoc, Complex.mul_conj] at h1
    have hα_im : (((1 - t : ℝ) : ℂ) * (Complex.normSq α : ℂ)).im = 0 := by simp
    rw [hα_im, zero_add] at h1
    have hβ_im : (((t : ℝ) : ℂ) * (β * starRingEnd ℂ α)).im = t * (β * starRingEnd ℂ α).im := by
      simp
    rw [hβ_im] at h1
    have ht0 : t = 0 := (mul_eq_zero.mp h1).resolve_right hor.ne'
    rw [ht0] at h0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
    rw [h0, map_zero, mul_zero, Complex.zero_im] at hor
    exact lt_irrefl 0 hor
  obtain ⟨hsum, _⟩ := seg_div_sum_mem_slitPlane hseg
  have hα0 : α ≠ 0 := by simpa using hseg 0 (by constructor <;> norm_num)
  have hβ0 : β ≠ 0 := by simpa using hseg 1 (by constructor <;> norm_num)
  set p : ℂ := α / (α + β)
  set q : ℂ := β / (α + β)
  have hre : (Complex.log q - Complex.log p).re = Real.log ‖β‖ - Real.log ‖α‖ := by
    simp only [Complex.sub_re, Complex.log_re, p, q, norm_div]
    rw [Real.log_div (norm_pos_iff.mpr hβ0).ne' (norm_pos_iff.mpr hsum).ne',
        Real.log_div (norm_pos_iff.mpr hα0).ne' (norm_pos_iff.mpr hsum).ne']
    ring
  have hq_im : 0 < q.im := by
    have hq_eq : q = β * starRingEnd ℂ (α + β) / (Complex.normSq (α + β) : ℂ) := by
      simp only [q, div_eq_iff hsum, div_mul_eq_mul_div]
      rw [eq_div_iff (by exact_mod_cast (Complex.normSq_pos.mpr hsum).ne')]
      have hconj : starRingEnd ℂ (α + β) * (α + β) = (Complex.normSq (α + β) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      rw [mul_assoc, hconj]
    have him : q.im = (β * starRingEnd ℂ α).im / Complex.normSq (α + β) := by
      rw [hq_eq, Complex.div_ofReal_im, map_add, mul_add, Complex.add_im,
        Complex.mul_conj, Complex.ofReal_im, add_zero]
    rw [him]
    exact div_pos hor (Complex.normSq_pos.mpr hsum)
  have hp_im : p.im < 0 := by
    have hpq : p + q = 1 := by simp [p, q, ← add_div, div_self hsum]
    have := congrArg Complex.im hpq
    simp only [Complex.add_im, Complex.one_im] at this
    linarith
  have hp_ne : p ≠ 0 := div_ne_zero hα0 hsum
  have hq_ne : q ≠ 0 := div_ne_zero hβ0 hsum
  have harg_q_pos : 0 < q.arg := by
    have hsin : 0 < Real.sin q.arg := by
      rw [Complex.sin_arg]; exact div_pos hq_im (norm_pos_iff.mpr hq_ne)
    by_contra h; push Not at h
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Complex.neg_pi_lt_arg q).le
    linarith
  have harg_q_lt : q.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi q) fun heq => by
      have : Real.sin q.arg = 0 := by rw [heq, Real.sin_pi]
      rw [Complex.sin_arg] at this
      exact (div_pos hq_im (norm_pos_iff.mpr hq_ne)).ne' this
  have harg_p_neg : p.arg < 0 := by
    have hsin : Real.sin p.arg < 0 := by
      rw [Complex.sin_arg]; exact div_neg_of_neg_of_pos hp_im (norm_pos_iff.mpr hp_ne)
    by_contra h; push Not at h
    have := Real.sin_nonneg_of_nonneg_of_le_pi h (Complex.arg_le_pi p)
    linarith
  have harg_p_gt : -Real.pi < p.arg := Complex.neg_pi_lt_arg p
  have him_eq : (Complex.log q - Complex.log p).im = q.arg - p.arg := by
    simp only [Complex.sub_im, Complex.log_im]
  refine ⟨hseg, hre, by rw [him_eq]; linarith, ?_⟩
  rw [him_eq]
  have hneg_p : -p = q - 1 := by
    have hpq : p + q = 1 := by simp [p, q, ← add_div, div_self hsum]
    calc -p = (p + q) - p - 1 := by rw [hpq]; ring
      _ = q - 1 := by ring
  have hneg_p_arg : (-p).arg = p.arg + Real.pi :=
    Complex.arg_neg_eq_arg_add_pi_of_im_neg hp_im
  have hcot : (q - 1).re / (q - 1).im < q.re / q.im := by
    have hi : (q - 1).im = q.im := by simp
    have hr : (q - 1).re = q.re - 1 := by simp
    rw [hi, hr]
    exact div_lt_div_of_pos_right (by linarith) hq_im
  have hlt : q.arg < (q - 1).arg := by
    have hq1_im : 0 < (q - 1).im := by simpa using hq_im
    have hq1_ne : q - 1 ≠ 0 := fun h => by rw [h, Complex.zero_im] at hq1_im; exact lt_irrefl 0 hq1_im
    have hq1_pos : 0 < (q - 1).arg := by
      have hsin : 0 < Real.sin (q - 1).arg := by
        rw [Complex.sin_arg]; exact div_pos hq1_im (norm_pos_iff.mpr hq1_ne)
      by_contra h; push Not at h
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Complex.neg_pi_lt_arg (q - 1)).le
      linarith
    have hq1_lt : (q - 1).arg < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi (q - 1)) fun heq => by
        have : Real.sin (q - 1).arg = 0 := by rw [heq, Real.sin_pi]
        rw [Complex.sin_arg] at this
        exact (div_pos hq1_im (norm_pos_iff.mpr hq1_ne)).ne' this
    have h1 : (q - 1).re / (q - 1).im = Real.cos (q - 1).arg / Real.sin (q - 1).arg := by
      rw [Complex.cos_arg hq1_ne, Complex.sin_arg]; field_simp [(norm_pos_iff.mpr hq1_ne).ne']
    have h2 : q.re / q.im = Real.cos q.arg / Real.sin q.arg := by
      rw [Complex.cos_arg hq_ne, Complex.sin_arg]; field_simp [(norm_pos_iff.mpr hq_ne).ne']
    rw [h1, h2] at hcot
    have hs1 : 0 < Real.sin (q - 1).arg := Real.sin_pos_of_pos_of_lt_pi hq1_pos hq1_lt
    have hs2 : 0 < Real.sin q.arg := Real.sin_pos_of_pos_of_lt_pi harg_q_pos harg_q_lt
    have hsin_diff : 0 < Real.sin ((q - 1).arg - q.arg) := by
      rw [Real.sin_sub]
      have : Real.cos (q - 1).arg * Real.sin q.arg < Real.cos q.arg * Real.sin (q - 1).arg := by
        rwa [div_lt_div_iff₀ hs1 hs2] at hcot
      linarith
    by_contra hcon; push Not at hcon
    have hneg_ge : -Real.pi ≤ (q - 1).arg - q.arg := by linarith
    have hle0 : (q - 1).arg - q.arg ≤ 0 := by linarith
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 hneg_ge
    linarith
  rw [← hneg_p, hneg_p_arg] at hlt
  linarith

def openParallelogram (τ : ℍ) (z₀ : ℂ) : Set ℂ :=
  {z | ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ z = z₀ + s + t * τ}

def closedParallelogram (τ : ℍ) (z₀ : ℂ) : Set ℂ :=
  {z | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ z = z₀ + s + t * τ}

noncomputable def rectIntegral (τ : ℍ) (z₀ : ℂ) (f : ℂ → ℂ) : ℂ :=
  (∫ x in (0 : ℝ)..1, f (z₀ + x)) +
  (∫ y in (0 : ℝ)..1, f (z₀ + 1 + y * τ) * τ) -
  (∫ x in (0 : ℝ)..1, f (z₀ + x + τ)) -
  (∫ y in (0 : ℝ)..1, f (z₀ + y * τ) * τ)

lemma rectIntegral_eq_zero_of_periodic (τ : ℍ) (z₀ : ℂ) {f : ℂ → ℂ}
    (h1 : ∀ z, f (z + 1) = f z) (h2 : ∀ z, f (z + τ) = f z) :
    rectIntegral τ z₀ f = 0 := by
  have he1 : ∀ x : ℝ, f (z₀ + x + τ) = f (z₀ + x) := fun x => h2 _
  have he2 : ∀ y : ℝ, f (z₀ + 1 + y * τ) = f (z₀ + y * τ) := fun y => by
    rw [show z₀ + 1 + y * τ = z₀ + y * τ + 1 by ring, h1]
  simp only [rectIntegral, he1, he2]
  ring

lemma rectIntegral_eq_zero_of_differentiableOn (τ : ℍ) (z₀ : ℂ)
    {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hsub : closedParallelogram τ z₀ ⊆ U)
    (hh : DifferentiableOn ℂ h U) :
    rectIntegral τ z₀ h = 0 := by
  let P := closedParallelogram τ z₀
  have hP_compact : IsCompact P := by
    have hcont : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) + (p.2 : ℂ) * τ) := by fun_prop
    have heq : P = (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) + (p.2 : ℂ) * τ) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      ext z; simp only [P, closedParallelogram, Set.mem_ofPred_eq, Set.mem_image,
        Set.mem_prod, Set.mem_Icc, Prod.exists]
      constructor
      · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩; exact ⟨s, t, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩
      · rintro ⟨s, t, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩; exact ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hP_compact.exists_cthickening_subset_open hU hsub
  have hthick_compact : IsCompact (Metric.cthickening δ P) := hP_compact.cthickening
  have hderiv_cont : ContinuousOn (deriv h) (Metric.cthickening δ P) :=
    ((hh.analyticOnNhd hU).deriv.continuousOn).mono hδ_sub
  obtain ⟨M, hM⟩ := hthick_compact.exists_bound_of_continuousOn hderiv_cont
  let φ : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..1, h (z₀ + s + t * τ)
  let r : ℝ := δ / (2 * (‖(τ : ℂ)‖ + 1))
  have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
  have hmem_thick (s t t0 : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht0 : t0 ∈ Set.Icc (0 : ℝ) 1)
      (ht : t ∈ Metric.ball t0 r) : z₀ + (s : ℂ) + (t : ℂ) * τ ∈ Metric.cthickening δ P := by
    refine Metric.mem_cthickening_iff.mpr ?_
    calc Metric.infEDist (z₀ + (s : ℂ) + (t : ℂ) * τ) P
        ≤ edist (z₀ + (s : ℂ) + (t : ℂ) * τ) (z₀ + (s : ℂ) + (t0 : ℂ) * τ) :=
          Metric.infEDist_le_edist_of_mem ⟨s, t0, hs.1, hs.2, ht0.1, ht0.2, rfl⟩
      _ = ENNReal.ofReal ‖(t - t0 : ℂ) * τ‖ := by
          rw [edist_dist, dist_eq_norm]; congr 2; ring
      _ ≤ ENNReal.ofReal δ := by
          apply ENNReal.ofReal_le_ofReal
          rw [norm_mul, show ‖(t - t0 : ℂ)‖ = |t - t0| by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]]
          have hball : |t - t0| < r := by simpa [Metric.mem_ball, Real.dist_eq] using ht
          have h1 : |t - t0| * ‖(τ : ℂ)‖ ≤ r * (‖(τ : ℂ)‖ + 1) :=
            mul_le_mul hball.le (by linarith) (norm_nonneg _) hr_pos.le
          have h2 : r * (‖(τ : ℂ)‖ + 1) = δ / 2 := by simp only [r]; field_simp
          linarith
  have hφ_deriv : ∀ t0 ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt φ ((h (z₀ + 1 + t0 * τ) - h (z₀ + t0 * τ)) * τ) t0 := by
    intro t0 ht0
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht0
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := fun t s : ℝ => h (z₀ + s + t * τ))
      (F' := fun t s : ℝ => deriv h (z₀ + s + t * τ) * τ)
      (x₀ := t0) (a := 0) (b := 1)
      (s := Metric.ball t0 r) (bound := fun _ => M * ‖(τ : ℂ)‖)
      (Metric.ball_mem_nhds t0 hr_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
    · have hftc : ∫ s in (0 : ℝ)..1, deriv h (z₀ + s + t0 * τ) * τ =
          (h (z₀ + 1 + t0 * τ) - h (z₀ + t0 * τ)) * τ := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => h (z₀ + s + t0 * τ) * τ)
              (deriv h (z₀ + s + t0 * τ) * τ) s := by
          intro s hs
          rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
          have hmem : z₀ + (s : ℂ) + (t0 : ℂ) * τ ∈ U :=
            hδ_sub (Metric.self_subset_cthickening _ ⟨s, t0, hs.1, hs.2, ht0.1, ht0.2, rfl⟩)
          have hlin : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) + (t0 : ℂ) * τ) 1 s := by
            have hs_d : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
            exact (((hasDerivAt_const s z₀).add hs_d).add_const ((t0 : ℂ) * τ)).congr_deriv (by ring)
          exact (((hh.differentiableAt (hU.mem_nhds hmem)).hasDerivAt.comp s hlin).mul_const
            (τ : ℂ)).congr_deriv (by ring)
        have hci : IntervalIntegrable (fun s : ℝ => deriv h (z₀ + s + t0 * τ) * τ) volume 0 1 := by
          refine ((hderiv_cont.comp (by fun_prop) fun s hs => ?_).mul continuousOn_const).intervalIntegrable
          rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
          exact Metric.self_subset_cthickening _ ⟨s, t0, hs.1, hs.2, ht0.1, ht0.2, rfl⟩
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
        simp [sub_mul]
      rw [hftc] at hmain
      exact hmain.2
    · filter_upwards [Metric.ball_mem_nhds t0 hr_pos] with t ht
      refine (hh.continuousOn.comp (by fun_prop) fun s hs => ?_).aestronglyMeasurable
        measurableSet_uIoc
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      exact hδ_sub (hmem_thick s t t0 ⟨hs.1.le, hs.2⟩ ht0 ht)
    · refine (hh.continuousOn.comp (by fun_prop) fun s hs => ?_).intervalIntegrable
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      exact hδ_sub (Metric.self_subset_cthickening _ ⟨s, t0, hs.1, hs.2, ht0.1, ht0.2, rfl⟩)
    · refine ((hderiv_cont.comp (by fun_prop) fun s hs => ?_).mul
        continuousOn_const).aestronglyMeasurable measurableSet_uIoc
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      exact Metric.self_subset_cthickening _ ⟨s, t0, hs.1.le, hs.2, ht0.1, ht0.2, rfl⟩
    · refine Eventually.of_forall fun s hs t ht => ?_
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _ (hmem_thick s t t0 ⟨hs.1.le, hs.2⟩ ht0 ht))
        (norm_nonneg _)
    · refine Eventually.of_forall fun s hs t ht => ?_
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      have hmem : z₀ + (s : ℂ) + (t : ℂ) * τ ∈ U :=
        hδ_sub (hmem_thick s t t0 ⟨hs.1.le, hs.2⟩ ht0 ht)
      have hlin : HasDerivAt (fun t : ℝ => z₀ + (s : ℂ) + (t : ℂ) * τ) τ t := by
        have ht_d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        exact ((hasDerivAt_const t (z₀ + (s : ℂ))).add (ht_d.mul_const (τ : ℂ))).congr_deriv (by ring)
      exact ((hh.differentiableAt (hU.mem_nhds hmem)).hasDerivAt.comp t hlin).congr_deriv (by ring)
  have hφ_ci : IntervalIntegrable
      (fun t0 : ℝ => (h (z₀ + 1 + t0 * τ) - h (z₀ + t0 * τ)) * τ) volume 0 1 := by
    refine (((hh.continuousOn.comp (by fun_prop) fun t ht => ?_).sub
      (hh.continuousOn.comp (by fun_prop) fun t ht => ?_)).mul
      continuousOn_const).intervalIntegrable
    · rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact hsub ⟨1, t, zero_le_one, le_rfl, ht.1, ht.2, by simp⟩
    · rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact hsub ⟨0, t, le_rfl, zero_le_one, ht.1, ht.2, by simp⟩
  have hftc_outer := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ_ci
  have hsub_int :
      ∫ t in (0 : ℝ)..1, (h (z₀ + 1 + t * τ) - h (z₀ + t * τ)) * τ =
      (∫ t in (0 : ℝ)..1, h (z₀ + 1 + t * τ) * τ) -
      (∫ t in (0 : ℝ)..1, h (z₀ + t * τ) * τ) := by
    have c1 : IntervalIntegrable (fun t : ℝ => h (z₀ + 1 + t * τ) * τ) volume 0 1 := by
      refine ((hh.continuousOn.comp (by fun_prop) fun t ht => ?_).mul
        continuousOn_const).intervalIntegrable
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact hsub ⟨1, t, zero_le_one, le_rfl, ht.1, ht.2, by simp⟩
    have c2 : IntervalIntegrable (fun t : ℝ => h (z₀ + t * τ) * τ) volume 0 1 := by
      refine ((hh.continuousOn.comp (by fun_prop) fun t ht => ?_).mul
        continuousOn_const).intervalIntegrable
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact hsub ⟨0, t, le_rfl, zero_le_one, ht.1, ht.2, by simp⟩
    rw [← intervalIntegral.integral_sub c1 c2]
    refine intervalIntegral.integral_congr fun t _ => sub_mul _ _ _
  rw [hsub_int] at hftc_outer
  have hφ1 : φ 1 = ∫ s in (0 : ℝ)..1, h (z₀ + s + τ) := by simp [φ]
  have hφ0 : φ 0 = ∫ s in (0 : ℝ)..1, h (z₀ + s) := by simp [φ]
  rw [hφ1, hφ0] at hftc_outer
  simp only [rectIntegral]
  linear_combination hftc_outer

lemma rectIntegral_inv_sub (τ : ℍ) (z₀ u : ℂ) (hu : u ∈ openParallelogram τ z₀) :
    rectIntegral τ z₀ (fun z => (z - u)⁻¹) = 2 * (Real.pi : ℂ) * Complex.I := by
  obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := hu
  set w0 : ℂ := -(s : ℂ) - (t : ℂ) * τ
  set w1 : ℂ := (1 - (s : ℂ)) - (t : ℂ) * τ
  set w2 : ℂ := (1 - (s : ℂ)) + (1 - (t : ℂ)) * τ
  set w3 : ℂ := -(s : ℂ) + (1 - (t : ℂ)) * τ
  have him_pair (a1 b1 a2 b2 : ℝ) :
      (((a2 : ℂ) + (b2 : ℂ) * τ) * starRingEnd ℂ ((a1 : ℂ) + (b1 : ℂ) * τ)).im =
        (a1 * b2 - a2 * b1) * τ.im := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
      Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, UpperHalfPlane.coe_im]
    ring
  have ho0 : 0 < (w1 * starRingEnd ℂ w0).im := by
    have := him_pair (-s) (-t) (1 - s) (-t)
    simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one] at this
    rw [show w1 = (1 - (s : ℂ)) + (-(t : ℂ)) * τ by ring,
        show w0 = -(s : ℂ) + (-(t : ℂ)) * τ by ring, this]
    rw [show (-s * -t - (1 - s) * -t) * τ.im = t * τ.im by ring]
    exact mul_pos ht0 τ.2
  have ho1 : 0 < (w2 * starRingEnd ℂ w1).im := by
    have := him_pair (1 - s) (-t) (1 - s) (1 - t)
    simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one] at this
    rw [show w2 = (1 - (s : ℂ)) + (1 - (t : ℂ)) * τ by ring,
        show w1 = (1 - (s : ℂ)) + (-(t : ℂ)) * τ by ring, this]
    rw [show ((1 - s) * (1 - t) - (1 - s) * -t) * τ.im = (1 - s) * τ.im by ring]
    exact mul_pos (by linarith) τ.2
  have ho2 : 0 < (w3 * starRingEnd ℂ w2).im := by
    have := him_pair (1 - s) (1 - t) (-s) (1 - t)
    simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one] at this
    rw [show w3 = -(s : ℂ) + (1 - (t : ℂ)) * τ by ring,
        show w2 = (1 - (s : ℂ)) + (1 - (t : ℂ)) * τ by ring, this]
    rw [show ((1 - s) * (1 - t) - -s * (1 - t)) * τ.im = (1 - t) * τ.im by ring]
    exact mul_pos (by linarith) τ.2
  have ho3 : 0 < (w0 * starRingEnd ℂ w3).im := by
    have := him_pair (-s) (1 - t) (-s) (-t)
    simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one] at this
    rw [show w0 = -(s : ℂ) + (-(t : ℂ)) * τ by ring,
        show w3 = -(s : ℂ) + (1 - (t : ℂ)) * τ by ring, this]
    rw [show (-s * -t - -s * (1 - t)) * τ.im = s * τ.im by ring]
    exact mul_pos hs0 τ.2
  obtain ⟨hseg0, hre0, hpos0, hlt0⟩ := log_diff_of_orient ho0
  obtain ⟨hseg1, hre1, hpos1, hlt1⟩ := log_diff_of_orient ho1
  obtain ⟨hseg2, hre2, hpos2, hlt2⟩ := log_diff_of_orient ho2
  obtain ⟨hseg3, hre3, hpos3, hlt3⟩ := log_diff_of_orient ho3
  set c0 := Complex.log (w1 / (w0 + w1)) - Complex.log (w0 / (w0 + w1))
  set c1 := Complex.log (w2 / (w1 + w2)) - Complex.log (w1 / (w1 + w2))
  set c2 := Complex.log (w3 / (w2 + w3)) - Complex.log (w2 / (w2 + w3))
  set c3 := Complex.log (w0 / (w3 + w0)) - Complex.log (w3 / (w3 + w0))
  have hi0 : ∫ x in (0 : ℝ)..1, (z₀ + x - (z₀ + s + t * τ))⁻¹ = c0 := by
    change _ = Complex.log (w1 / (w0 + w1)) - Complex.log (w0 / (w0 + w1))
    rw [← integral_seg_inv hseg0]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Complex.real_smul, w0, w1]; push_cast; ring
  have hi1 : ∫ y in (0 : ℝ)..1, (z₀ + 1 + y * τ - (z₀ + s + t * τ))⁻¹ * τ = c1 := by
    change _ = Complex.log (w2 / (w1 + w2)) - Complex.log (w1 / (w1 + w2))
    rw [← integral_seg_inv hseg1]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Complex.real_smul, w1, w2]; push_cast; ring
  have hi2 : -(∫ x in (0 : ℝ)..1, (z₀ + x + τ - (z₀ + s + t * τ))⁻¹) = c2 := by
    change _ = Complex.log (w3 / (w2 + w3)) - Complex.log (w2 / (w2 + w3))
    rw [← integral_seg_inv hseg2]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => (z₀ + x + τ - (z₀ + s + t * τ))⁻¹) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Complex.real_smul, w2, w3]; push_cast; ring
  have hi3 : -(∫ y in (0 : ℝ)..1, (z₀ + y * τ - (z₀ + s + t * τ))⁻¹ * τ) = c3 := by
    change _ = Complex.log (w0 / (w3 + w0)) - Complex.log (w3 / (w3 + w0))
    rw [← integral_seg_inv hseg3]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ => (z₀ + y * τ - (z₀ + s + t * τ))⁻¹ * τ) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Complex.real_smul, w3, w0]; push_cast; ring
  have hsum_eq : rectIntegral τ z₀ (fun z => (z - (z₀ + s + t * τ))⁻¹) = c0 + c1 + c2 + c3 := by
    simp only [rectIntegral]; rw [hi0, hi1, ← hi2, ← hi3]; ring
  rw [hsum_eq]
  have hw0 : w0 ≠ 0 := by simpa using hseg0 0 (by constructor <;> norm_num)
  have hw1 : w1 ≠ 0 := by simpa using hseg1 0 (by constructor <;> norm_num)
  have hw2 : w2 ≠ 0 := by simpa using hseg2 0 (by constructor <;> norm_num)
  have hw3 : w3 ≠ 0 := by simpa using hseg3 0 (by constructor <;> norm_num)
  have hexp_c {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (hsum : α + β ≠ 0) :
      Complex.exp (Complex.log (β / (α + β)) - Complex.log (α / (α + β))) = β / α := by
    rw [Complex.exp_sub, Complex.exp_log (div_ne_zero hβ hsum),
      Complex.exp_log (div_ne_zero hα hsum), div_div_div_cancel_right₀ hsum]
  have hexp : Complex.exp (c0 + c1 + c2 + c3) = 1 := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add,
      hexp_c hw0 hw1 (seg_div_sum_mem_slitPlane hseg0).1,
      hexp_c hw1 hw2 (seg_div_sum_mem_slitPlane hseg1).1,
      hexp_c hw2 hw3 (seg_div_sum_mem_slitPlane hseg2).1,
      hexp_c hw3 hw0 (seg_div_sum_mem_slitPlane hseg3).1]
    field_simp [hw0, hw1, hw2, hw3]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have him_k : (c0 + c1 + c2 + c3).im = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.mul_re] using this
  have him_pos : 0 < (c0 + c1 + c2 + c3).im := by simp only [Complex.add_im]; linarith
  have him_lt : (c0 + c1 + c2 + c3).im < 4 * Real.pi := by simp only [Complex.add_im]; linarith
  have hk1 : k = 1 := by
    have h1 : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have h2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
    have h1' : (0 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (2 : ℤ) := by exact_mod_cast h2
    omega
  rw [hk, hk1]; simp

def bdryParallelogram (τ : ℍ) (z₀ : ℂ) : Set ℂ :=
  closedParallelogram τ z₀ \ openParallelogram τ z₀

lemma edge_mem_bdry (τ : ℍ) (z₀ : ℂ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, z₀ + x ∈ bdryParallelogram τ z₀) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, z₀ + 1 + y * τ ∈ bdryParallelogram τ z₀) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, z₀ + x + τ ∈ bdryParallelogram τ z₀) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, z₀ + y * τ ∈ bdryParallelogram τ z₀) := by
  have huniq (s1 t1 s2 t2 : ℝ) (h : z₀ + s1 + t1 * τ = z₀ + s2 + t2 * τ) :
      s1 = s2 ∧ t1 = t2 := by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_im, zero_mul, add_zero] at him
    have ht : t1 = t2 := mul_right_cancel₀ (show (τ.im : ℝ) ≠ 0 from τ.2.ne') (by linarith)
    have hre := congrArg Complex.re h
    simp only [ht, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hre
    exact ⟨by linarith, ht⟩
  refine ⟨fun x hx => ⟨⟨x, 0, hx.1, hx.2, le_rfl, zero_le_one, by simp⟩, ?_⟩,
    fun y hy => ⟨⟨1, y, zero_le_one, le_rfl, hy.1, hy.2, by simp⟩, ?_⟩,
    fun x hx => ⟨⟨x, 1, hx.1, hx.2, zero_le_one, le_rfl, by simp⟩, ?_⟩,
    fun y hy => ⟨⟨0, y, le_rfl, zero_le_one, hy.1, hy.2, by simp⟩, ?_⟩⟩
  · rintro ⟨s, t, _, _, ht0, _, heq⟩
    have := (huniq x 0 s t (by simpa using heq)).2; linarith
  · rintro ⟨s, t, _, hs1, _, _, heq⟩
    have := (huniq 1 y s t (by simpa using heq)).1; linarith
  · rintro ⟨s, t, _, _, _, ht1, heq⟩
    have := (huniq x 1 s t (by simpa using heq)).2; linarith
  · rintro ⟨s, t, hs0, _, _, _, heq⟩
    have := (huniq 0 y s t (by simpa using heq)).1; linarith

lemma rectIntegral_congr (τ : ℍ) (z₀ : ℂ) {f g : ℂ → ℂ}
    (h : ∀ z ∈ bdryParallelogram τ z₀, f z = g z) :
    rectIntegral τ z₀ f = rectIntegral τ z₀ g := by
  obtain ⟨h0, h1, h2, h3⟩ := edge_mem_bdry τ z₀
  simp only [rectIntegral]
  congr 1
  · congr 1
    · congr 1
      · refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
        exact h _ (h0 x hx)
      · refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hy
        exact congrArg (· * (τ : ℂ)) (h _ (h1 y hy))
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
      exact h _ (h2 x hx)
  · refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hy
    exact congrArg (· * (τ : ℂ)) (h _ (h3 y hy))

lemma rectIntegral_add (τ : ℍ) (z₀ : ℂ) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (bdryParallelogram τ z₀))
    (hg : ContinuousOn g (bdryParallelogram τ z₀)) :
    rectIntegral τ z₀ (fun z => f z + g z) = rectIntegral τ z₀ f + rectIntegral τ z₀ g := by
  obtain ⟨h0, h1, h2, h3⟩ := edge_mem_bdry τ z₀
  have ci (k : ℂ → ℂ) (hk : ContinuousOn k (bdryParallelogram τ z₀)) :
      IntervalIntegrable (fun x : ℝ => k (z₀ + x)) volume 0 1 ∧
      IntervalIntegrable (fun y : ℝ => k (z₀ + 1 + y * τ) * τ) volume 0 1 ∧
      IntervalIntegrable (fun x : ℝ => k (z₀ + x + τ)) volume 0 1 ∧
      IntervalIntegrable (fun y : ℝ => k (z₀ + y * τ) * τ) volume 0 1 := by
    refine ⟨(hk.comp (by fun_prop) fun x hx => ?_).intervalIntegrable,
      ((hk.comp (by fun_prop) fun y hy => ?_).mul continuousOn_const).intervalIntegrable,
      (hk.comp (by fun_prop) fun x hx => ?_).intervalIntegrable,
      ((hk.comp (by fun_prop) fun y hy => ?_).mul continuousOn_const).intervalIntegrable⟩
    · rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx; exact h0 x hx
    · rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hy; exact h1 y hy
    · rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx; exact h2 x hx
    · rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hy; exact h3 y hy
  obtain ⟨hf0, hf1, hf2, hf3⟩ := ci f hf
  obtain ⟨hg0, hg1, hg2, hg3⟩ := ci g hg
  simp only [rectIntegral, add_mul,
    intervalIntegral.integral_add hf0 hg0,
    intervalIntegral.integral_add hf1 hg1,
    intervalIntegral.integral_add hf2 hg2,
    intervalIntegral.integral_add hf3 hg3]
  ring

lemma rectIntegral_const_mul (τ : ℍ) (z₀ c : ℂ) (f : ℂ → ℂ) :
    rectIntegral τ z₀ (fun z => c * f z) = c * rectIntegral τ z₀ f := by
  simp only [rectIntegral, mul_assoc, intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_sum {ι : Type*} (τ : ℍ) (z₀ : ℂ) (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, ContinuousOn (f i) (bdryParallelogram τ z₀)) :
    rectIntegral τ z₀ (fun z => ∑ i ∈ S, f i z) = ∑ i ∈ S, rectIntegral τ z₀ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rectIntegral]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ContinuousOn (fun z => ∑ i ∈ s, f i z) (bdryParallelogram τ z₀) :=
      continuousOn_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [rectIntegral_add τ z₀ h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end ArgPrinciple

/-! ### Argument principle for elliptic functions on a parallelogram -/

lemma elliptic_sum_order_eq_zero (τ : ℍ) (z₀ : ℂ) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnt : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤)
    (h1 : ∀ z, f (z + 1) = f z) (h2 : ∀ z, f (z + τ) = f z)
    (hbdry : ∀ u ∈ bdryParallelogram τ z₀, AnalyticAt ℂ f u ∧ f u ≠ 0) :
    ∃ S : Finset ℂ,
      (∀ u ∈ S, u ∈ openParallelogram τ z₀) ∧
      (∀ u ∈ openParallelogram τ z₀, MeromorphicOn.divisor f Set.univ u ≠ 0 → u ∈ S) ∧
      ∑ u ∈ S, MeromorphicOn.divisor f Set.univ u = 0 := by
  classical
  let D := MeromorphicOn.divisor f Set.univ
  have hbdry_div : ∀ u ∈ closedParallelogram τ z₀ \ openParallelogram τ z₀, D u = 0 := by
    intro u hu
    obtain ⟨han, hne⟩ := hbdry u hu
    simp only [D, MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ u)]
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]
    simp
  let box (ε : ℝ) : Set ℂ :=
    {z | ∃ s t : ℝ, -ε < s ∧ s < 1 + ε ∧ -ε < t ∧ t < 1 + ε ∧ z = z₀ + s + t * τ}
  let cbox : Set ℂ :=
    {z | ∃ s t : ℝ, -(1 / 2 : ℝ) ≤ s ∧ s ≤ 3 / 2 ∧ -(1 / 2 : ℝ) ≤ t ∧ t ≤ 3 / 2 ∧
      z = z₀ + s + t * τ}
  have hcbox_compact : IsCompact cbox := by
    have hcont : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) + (p.2 : ℂ) * τ) := by fun_prop
    have heq : cbox = (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) + (p.2 : ℂ) * τ) ''
        (Set.Icc (-(1 / 2 : ℝ)) (3 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (3 / 2)) := by
      ext z; simp only [cbox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists]
      constructor
      · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩; exact ⟨s, t, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩
      · rintro ⟨s, t, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩; exact ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  have hfin_cbox : (D.support ∩ cbox).Finite := by
    have h := MeromorphicOn.divisor_support_finite_of_subset hf.meromorphicOn hcbox_compact
      (Set.Subset.refl cbox)
    refine h.subset fun u ⟨huD, huB⟩ => ?_
    change MeromorphicOn.divisor f cbox u ≠ 0
    rw [MeromorphicOn.divisor_apply hf.meromorphicOn huB]
    have hD : D u ≠ 0 := huD
    rwa [show D u = (meromorphicOrderAt f u).untop₀ from
      MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ u)] at hD
  let T : Finset ℂ := hfin_cbox.toFinset
  let T_in : Finset ℂ := T.filter fun u => u ∈ openParallelogram τ z₀
  let T_out : Finset ℂ := T.filter fun u => u ∉ openParallelogram τ z₀
  let coordT (z : ℂ) : ℝ := (z - z₀).im / τ.im
  let coordS (z : ℂ) : ℝ := (z - z₀).re - coordT z * (τ : ℂ).re
  have hcoord_eq (z : ℂ) : z = z₀ + coordS z + coordT z * τ := by
    apply Complex.ext
    · simp only [coordS, coordT, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re]; ring
    · simp only [coordS, coordT, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, UpperHalfPlane.coe_im, Complex.sub_im]
      field_simp [τ.2.ne']; ring
  have hcoord_uniq (s t : ℝ) :
      coordS (z₀ + s + t * τ) = s ∧ coordT (z₀ + s + t * τ) = t := by
    have ht : coordT (z₀ + s + t * τ) = t := by
      simp only [coordT, Complex.sub_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im]
      field_simp [τ.2.ne']; ring
    refine ⟨?_, ht⟩
    simp only [coordS, ht, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hdist_pos : ∀ u ∈ T_out,
      0 < max (max (-coordS u) (coordS u - 1)) (max (-coordT u) (coordT u - 1)) := by
    intro u hu
    simp only [T_out, Finset.mem_filter, T, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      Function.mem_support] at hu
    by_contra hle; push Not at hle
    have hs0 : 0 ≤ coordS u := by linarith [le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hle)]
    have hs1 : coordS u ≤ 1 := by linarith [le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hle)]
    have ht0 : 0 ≤ coordT u := by linarith [le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hle)]
    have ht1 : coordT u ≤ 1 := by linarith [le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hle)]
    have hcl : u ∈ closedParallelogram τ z₀ := ⟨coordS u, coordT u, hs0, hs1, ht0, ht1, hcoord_eq u⟩
    exact hu.1.1 (hbdry_div u ⟨hcl, hu.2⟩)
  obtain ⟨ε, hε_pos, hε_lt, hε_out⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      ∀ u ∈ T_out, ε < max (max (-coordS u) (coordS u - 1)) (max (-coordT u) (coordT u - 1)) := by
    by_cases hne : T_out.Nonempty
    · let m := T_out.inf' hne fun u =>
        max (max (-coordS u) (coordS u - 1)) (max (-coordT u) (coordT u - 1))
      have hm_pos : 0 < m := by
        obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' hne fun u =>
          max (max (-coordS u) (coordS u - 1)) (max (-coordT u) (coordT u - 1))
        dsimp only [m]
        rw [heq]
        exact hdist_pos u hu
      refine ⟨min (m / 2) (1 / 4), lt_min (by linarith) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun u hu => ?_⟩
      calc min (m / 2) (1 / 4) ≤ m / 2 := min_le_left _ _
        _ < m := by linarith
        _ ≤ _ := Finset.inf'_le _ hu
    · exact ⟨1 / 4, by norm_num, by norm_num, fun u hu => (hne ⟨u, hu⟩).elim⟩
  let U := box ε
  have hU_open : IsOpen U := by
    have heq : U = (fun z : ℂ => (coordS z, coordT z)) ⁻¹'
        (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε)) := by
      ext z; simp only [U, box, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo]
      constructor
      · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
        obtain ⟨hcs, hct⟩ := hcoord_uniq s t
        exact ⟨⟨by rwa [hcs], by rwa [hcs]⟩, ⟨by rwa [hct], by rwa [hct]⟩⟩
      · rintro ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩
        exact ⟨coordS z, coordT z, hs0, hs1, ht0, ht1, hcoord_eq z⟩
    rw [heq]
    exact (isOpen_Ioo.prod isOpen_Ioo).preimage (by fun_prop)
  have hsub_U : closedParallelogram τ z₀ ⊆ U := by
    rintro z ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
    exact ⟨s, t, by linarith, by linarith, by linarith, by linarith, rfl⟩
  have hU_sub_cbox : U ⊆ cbox := by
    rintro z ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
    exact ⟨s, t, by linarith, by linarith, by linarith, by linarith, rfl⟩
  have hdiv_U_supp : ∀ u : ℂ, MeromorphicOn.divisor f U u ≠ 0 ↔ u ∈ T_in := by
    intro u
    constructor
    · intro hu
      have huU : u ∈ U := by
        by_contra hnot
        exact hu (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot)
      have hDu : D u ≠ 0 := by
        rw [MeromorphicOn.divisor_apply hf.meromorphicOn huU] at hu
        simpa [D, MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ u)] using hu
      have huT : u ∈ T := hfin_cbox.mem_toFinset.mpr ⟨hDu, hU_sub_cbox huU⟩
      refine Finset.mem_filter.mpr ⟨huT, ?_⟩
      by_contra hnot_in
      have hu_out : u ∈ T_out := Finset.mem_filter.mpr ⟨huT, hnot_in⟩
      obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := huU
      obtain ⟨hcs, hct⟩ := hcoord_uniq s t
      have := hε_out _ hu_out
      rw [hcs, hct] at this
      have hmax : max (max (-s) (s - 1)) (max (-t) (t - 1)) < ε :=
        max_lt (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by linarith))
      linarith
    · intro hu
      simp only [T_in, Finset.mem_filter, T, Set.Finite.mem_toFinset, Set.mem_inter_iff,
        Function.mem_support] at hu
      have huU : u ∈ U := hsub_U (by
        obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := hu.2
        exact ⟨s, t, hs0.le, hs1.le, ht0.le, ht1.le, rfl⟩)
      rw [MeromorphicOn.divisor_apply hf.meromorphicOn huU]
      have hDne : D u ≠ 0 := hu.1.1
      rw [show D u = (meromorphicOrderAt f u).untop₀ from
        MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ u)] at hDne
      exact hDne
  have hfin_U : (MeromorphicOn.divisor f U).support.Finite :=
    T_in.finite_toSet.subset fun u hu => (hdiv_U_supp u).mp hu
  obtain ⟨g, hg_an, hg_ne, hfac⟩ :=
    MeromorphicOn.extract_zeros_poles hf.meromorphicOn (fun u => hnt u.1) hfin_U
  let prodF : ℂ → ℂ := fun z => ∏ u ∈ T_in, (z - u) ^ D u
  have hprod_eq (z : ℂ) :
      (∏ᶠ u, (z - u) ^ MeromorphicOn.divisor f U u) = prodF z := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := T_in)]
    · refine Finset.prod_congr rfl fun u hu => ?_
      have huU : u ∈ U := hsub_U (by
        obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := (Finset.mem_filter.mp hu).2
        exact ⟨s, t, hs0.le, hs1.le, ht0.le, ht1.le, rfl⟩)
      congr 1
      rw [MeromorphicOn.divisor_apply hf.meromorphicOn huU,
        show D u = (meromorphicOrderAt f u).untop₀ from
          MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ u)]
    · intro u hu
      by_contra hnot
      have h0 : MeromorphicOn.divisor f U u = 0 := by
        by_contra hne; exact hnot ((hdiv_U_supp u).mp hne)
      exact hu (by simp [h0])
  have hf_eq_nhds (z : ℂ) (hz : z ∈ bdryParallelogram τ z₀) :
      f =ᶠ[𝓝 z] fun w => prodF w * g w := by
    obtain ⟨hfan, _⟩ := hbdry z hz
    have hzU : z ∈ U := hsub_U hz.1
    have hU_open' : IsOpen (U \ (T_in : Set ℂ)) := hU_open.sdiff T_in.finite_toSet.isClosed
    have hzU' : z ∈ U \ (T_in : Set ℂ) := ⟨hzU, fun hmem => hz.2 (Finset.mem_filter.mp hmem).2⟩
    have heq_ev : ∀ᶠ w in 𝓝 z, f w = prodF w * g w := by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open' z hzU'
      have hf_cont_on : ∀ᶠ w in 𝓝 z, ContinuousAt f w :=
        hfan.eventually_analyticAt.mono fun w hw => hw.continuousAt
      obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.eventually_nhds_iff_ball.mp hf_cont_on
      set ρ := min r r'
      have hρ_pos : 0 < ρ := lt_min hr_pos hr'_pos
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds z hρ_pos) fun w hw => ?_
      have hw_r : w ∈ Metric.ball z r := Metric.ball_subset_ball (min_le_left _ _) hw
      have hw_r' : w ∈ Metric.ball z r' := Metric.ball_subset_ball (min_le_right _ _) hw
      have hw_U' : w ∈ U \ (T_in : Set ℂ) := hr_sub hw_r
      have hcw_f : ContinuousAt f w := hr'_sub w hw_r'
      have hcw_p : ContinuousAt (fun x => prodF x * g x) w := by
        have hpd : ContinuousAt prodF w :=
          tendsto_finsetProd T_in fun u hu =>
            (continuousAt_id.sub continuousAt_const).zpow₀ _
              (Or.inl (sub_ne_zero.mpr fun heq => hw_U'.2 (by simpa [show w = u from heq] using hu)))
        exact hpd.mul (hg_an w hw_U'.1).continuousAt
      have hdense : ∀ᶠ x in 𝓝[≠] w,
          f x = (∏ᶠ u, (x - u) ^ MeromorphicOn.divisor f U u) * g x := by
        have hmem := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hfac) w hw_U'.1
        filter_upwards [hmem, mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hw_U'.1)] with x hx hxU
        have h1 := hx.resolve_right (not_not.mpr hxU)
        have hfun : (∏ᶠ u : ℂ, (fun y : ℂ => y - u) ^ MeromorphicOn.divisor f U u) x =
            ∏ᶠ u : ℂ, (x - u) ^ MeromorphicOn.divisor f U u := by
          rw [finprod_eq_prod_of_mulSupport_subset _ (s := T_in) fun u hu => by
                by_contra hnot
                have h0 : MeromorphicOn.divisor f U u = 0 := by
                  by_contra hne; exact hnot ((hdiv_U_supp u).mp hne)
                exact hu (by simp [h0]),
              finprod_eq_prod_of_mulSupport_subset _ (s := T_in) fun u hu => by
                by_contra hnot
                have h0 : MeromorphicOn.divisor f U u = 0 := by
                  by_contra hne; exact hnot ((hdiv_U_supp u).mp hne)
                exact hu (by simp [h0])]
          simp [Finset.prod_apply]
        exact h1.trans (by simp [Pi.smul_apply', smul_eq_mul, hfun])
      have hlim_f : Tendsto f (𝓝[≠] w) (𝓝 (f w)) := hcw_f.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_p : Tendsto (fun x => prodF x * g x) (𝓝[≠] w) (𝓝 (prodF w * g w)) :=
        hcw_p.tendsto.mono_left nhdsWithin_le_nhds
      have hev_eq : f =ᶠ[𝓝[≠] w] fun x => prodF x * g x := by
        filter_upwards [hdense] with x hx
        rw [← hprod_eq x]
        exact hx
      exact tendsto_nhds_unique hlim_f (hlim_p.congr' hev_eq.symm)
    exact heq_ev
  refine ⟨T_in, fun u hu => (Finset.mem_filter.mp hu).2, ?_, ?_⟩
  · intro u hu hDu
    exact Finset.mem_filter.mpr ⟨hfin_cbox.mem_toFinset.mpr ⟨hDu, hU_sub_cbox (hsub_U (by
      obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := hu
      exact ⟨s, t, hs0.le, hs1.le, ht0.le, ht1.le, rfl⟩))⟩, hu⟩
  · have hlog_eq (z : ℂ) (hz : z ∈ bdryParallelogram τ z₀) :
        logDeriv f z = (∑ u ∈ T_in, (D u : ℂ) * (z - u)⁻¹) + logDeriv g z := by
      have hzU : z ∈ U \ (T_in : Set ℂ) := ⟨hsub_U hz.1, fun hmem =>
        hz.2 (Finset.mem_filter.mp hmem).2⟩
      have hcongr_log : logDeriv f z = logDeriv (fun w => prodF w * g w) z := by
        rw [logDeriv_apply, logDeriv_apply, (hf_eq_nhds z hz).deriv_eq,
          (hf_eq_nhds z hz).self_of_nhds]
      rw [hcongr_log]
      have hprod_ne : prodF z ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun u hu =>
          zpow_ne_zero _ (sub_ne_zero.mpr fun heq => hzU.2 (by
            have hzu : z = u := heq; rw [hzu]; exact hu))
      have hprod_diff : DifferentiableAt ℂ prodF z :=
        DifferentiableAt.fun_finsetProd fun u hu => by
          have hne : z - u ≠ 0 := sub_ne_zero.mpr fun heq => hzU.2 (by
            have hzu : z = u := heq; rw [hzu]; exact hu)
          exact (differentiableAt_id.sub (differentiableAt_const u)).zpow (Or.inl hne)
      rw [logDeriv_mul z hprod_ne (hg_ne ⟨z, hzU.1⟩) hprod_diff
        (hg_an z hzU.1).differentiableAt]
      congr 1
      have hlp : logDeriv prodF z = ∑ u ∈ T_in, logDeriv (fun w => (w - u) ^ D u) z :=
        logDeriv_prod
          (fun u hu => zpow_ne_zero _ (sub_ne_zero.mpr fun heq => hzU.2 (by
            have hzu : z = u := heq; rw [hzu]; exact hu)))
          (fun u hu => by
            have hne : z - u ≠ 0 := sub_ne_zero.mpr fun heq => hzU.2 (by
              have hzu : z = u := heq; rw [hzu]; exact hu)
            exact (differentiableAt_id.sub (differentiableAt_const u)).zpow (Or.inl hne))
      rw [hlp]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hne : z - u ≠ 0 := sub_ne_zero.mpr fun heq => hzU.2 (by
        have hzu : z = u := heq; rw [hzu]; exact hu)
      have hderiv : deriv (fun w : ℂ => (w - u) ^ D u) z =
          (D u : ℂ) * (z - u) ^ (D u - 1) := by
        rw [deriv_comp_sub_const (f := fun x : ℂ => x ^ D u) u z]
        exact (hasDerivAt_zpow (D u) (z - u) (Or.inl hne)).deriv
      rw [logDeriv_apply, hderiv, zpow_sub_one₀ hne]
      field_simp [hne, zpow_ne_zero (D u) hne]
    have hlog_per (c : ℂ) (hc : ∀ z, f (z + c) = f z) (z : ℂ) :
        logDeriv f (z + c) = logDeriv f z := by
      have hder : deriv f (z + c) = deriv f z := by
        rw [← deriv_comp_add_const f c z, show (fun x => f (x + c)) = f from funext hc]
      rw [logDeriv_apply, logDeriv_apply, hder, hc z]
    have hrect_zero : rectIntegral τ z₀ (logDeriv f) = 0 :=
      rectIntegral_eq_zero_of_periodic τ z₀ (hlog_per 1 h1) (hlog_per τ h2)
    have hrect_g : rectIntegral τ z₀ (logDeriv g) = 0 :=
      rectIntegral_eq_zero_of_differentiableOn τ z₀ hU_open hsub_U fun z hz =>
        ((hg_an z hz).deriv.div (hg_an z hz) (hg_ne ⟨z, hz⟩)).differentiableAt.differentiableWithinAt
    have hcont_term (u : ℂ) (hu : u ∈ T_in) :
        ContinuousOn (fun z : ℂ => (D u : ℂ) * (z - u)⁻¹) (bdryParallelogram τ z₀) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
        fun z hz heq => hz.2 (sub_eq_zero.mp heq ▸ (Finset.mem_filter.mp hu).2))
    have hcont_sum : ContinuousOn (fun z : ℂ => ∑ u ∈ T_in, (D u : ℂ) * (z - u)⁻¹)
        (bdryParallelogram τ z₀) :=
      continuousOn_finsetSum T_in hcont_term
    have hcont_g : ContinuousOn (logDeriv g) (bdryParallelogram τ z₀) :=
      (fun z hz => ((hg_an z (hsub_U hz.1)).deriv.div (hg_an z (hsub_U hz.1))
        (hg_ne ⟨z, hsub_U hz.1⟩)).continuousAt.continuousWithinAt)
    have hrect_sum : rectIntegral τ z₀ (fun z => ∑ u ∈ T_in, (D u : ℂ) * (z - u)⁻¹) =
        (∑ u ∈ T_in, (D u : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [rectIntegral_sum τ z₀ T_in _ hcont_term]
      calc ∑ u ∈ T_in, rectIntegral τ z₀ (fun z => (D u : ℂ) * (z - u)⁻¹)
          = ∑ u ∈ T_in, (D u : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [rectIntegral_const_mul, rectIntegral_inv_sub τ z₀ u (Finset.mem_filter.mp hu).2]
        _ = (∑ u ∈ T_in, (D u : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) :=
            (Finset.sum_mul _ _ _).symm
    have htot : (∑ u ∈ T_in, (D u : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
      calc (∑ u ∈ T_in, (D u : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
          = rectIntegral τ z₀ (fun z => ∑ u ∈ T_in, (D u : ℂ) * (z - u)⁻¹) +
              rectIntegral τ z₀ (logDeriv g) := by rw [hrect_sum, hrect_g, add_zero]
        _ = rectIntegral τ z₀ (fun z => (∑ u ∈ T_in, (D u : ℂ) * (z - u)⁻¹) + logDeriv g z) :=
            (rectIntegral_add τ z₀ hcont_sum hcont_g).symm
        _ = rectIntegral τ z₀ (logDeriv f) := (rectIntegral_congr τ z₀ hlog_eq).symm
        _ = 0 := hrect_zero
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hcast : ((∑ u ∈ T_in, D u : ℤ) : ℂ) = 0 := by
      simpa using (mul_eq_zero.mp htot).resolve_right h2piI
    exact_mod_cast hcast

end Part3

/-! ## Part3d -/
section Part3d

open Complex Filter Topology PeriodPair WeierstrassCurve
open scoped Real UpperHalfPlane


/-! ### Part 3d: Laurent expansion, addition theorem for `℘` and `℘'`, and `weierstrassEquiv` -/

/-- Local Laurent expansion of `℘[L]` and `℘'[L]` at `0`. -/
lemma weierstrassP_laurent_zero (L : PeriodPair) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      (∀ᶠ z in 𝓝[≠] 0, ℘[L] z = z ^ (-2 : ℤ) + g z) ∧
      (∀ᶠ z in 𝓝[≠] 0, ℘'[L] z = -2 * z ^ (-3 : ℤ) + deriv g z) := by
  refine ⟨℘[L - (0 : ℂ)], L.analyticAt_weierstrassPExcept 0, ?_, ?_, ?_, ?_⟩
  · simp only [PeriodPair.weierstrassPExcept, zero_sub, neg_sq, sub_self, ite_self, tsum_zero]
  · have := L.iteratedDeriv_weierstrassPExcept_self 0 (n := 1)
    simp only [iteratedDeriv_one, one_ne_zero, ↓reduceIte, PeriodPair.sumInvPow_zero] at this
    rw [this, L.G_eq_zero_of_odd 3 (by decide), mul_zero]
  · filter_upwards [self_mem_nhdsWithin] with z _
    have := L.weierstrassPExcept_def ⟨0, zero_mem _⟩ z
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      zero_sub] at this
    rw [zpow_neg, zpow_ofNat, ← one_div]
    linear_combination -this
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz
    have hder : deriv ℘[L - (0 : ℂ)] z = ℘'[L - (0 : ℂ)] z :=
      L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz
    rw [hder]
    have := L.derivWeierstrassPExcept_def ⟨0, zero_mem _⟩ z
    simp only [sub_zero] at this
    rw [zpow_neg, zpow_ofNat]
    linear_combination -this

/-- Helper: `℘[L](z) = ℘[L](z + l)` for `l ∈ L.lattice`. -/
private lemma weierstrassP_add_mem (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    ℘[L] (z + l) = ℘[L] z := L.weierstrassP_add_coe z ⟨l, hl⟩

private lemma derivWeierstrassP_add_mem (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    ℘'[L] (z + l) = ℘'[L] z := L.derivWeierstrassP_add_coe z ⟨l, hl⟩

/-- Punctured neighborhood of `0` avoids `L.lattice`. -/
private lemma eventually_notMem_lattice_nhdsNE_zero (L : PeriodPair) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
    self_mem_nhdsWithin] with z hz hz0 hmem
  exact hz ⟨hmem, hz0⟩

/-- Local analyticity of `℘[L] (· + w)` at `z`. -/
private lemma analyticAt_weierstrassP_add (L : PeriodPair) (z w : ℂ) (h : z + w ∉ L.lattice) :
    AnalyticAt ℂ (fun x => ℘[L] (x + w)) z :=
  AnalyticAt.comp_of_eq (f := fun x : ℂ => x + w) (g := ℘[L])
    (L.analyticOnNhd_weierstrassP (z + w) h) (analyticAt_id.add analyticAt_const) rfl

private lemma analyticAt_derivWeierstrassP_add (L : PeriodPair) (z w : ℂ) (h : z + w ∉ L.lattice) :
    AnalyticAt ℂ (fun x => ℘'[L] (x + w)) z :=
  AnalyticAt.comp_of_eq (f := fun x : ℂ => x + w) (g := ℘'[L])
    (L.analyticOnNhd_derivWeierstrassP (z + w) h) (analyticAt_id.add analyticAt_const) rfl

/-- Limit of `D(z)` at `z = 0` is `0`. -/
private lemma addDiff_lim_zero (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice)
    {s D : ℂ → ℂ} (hs : ∀ z, s z = (℘'[L] z - ℘'[L] w) / (2 * (℘[L] z - ℘[L] w)))
    (hD : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D z = ℘[L] (z + w) + ℘[L] z + ℘[L] w - s z ^ 2) :
    Tendsto D (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨g, hg_an, hg0, hg'0, hPg, hP'g⟩ := weierstrassP_laurent_zero L
  have hPzw_lim : Tendsto (fun z => ℘[L] (z + w)) (𝓝[≠] 0) (𝓝 (℘[L] w)) := by
    have h := (analyticAt_weierstrassP_add L 0 w (by simpa using hw)).continuousAt.tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  let rem : ℂ → ℂ := fun z =>
    (2 * (g z - ℘[L] w) + z ^ 2 * (g z - ℘[L] w) ^ 2 +
      z * (deriv g z - ℘'[L] w) - (z ^ 4 / 4) * (deriv g z - ℘'[L] w) ^ 2) /
    (1 + z ^ 2 * (g z - ℘[L] w)) ^ 2
  have hrem_lim : Tendsto rem (𝓝 0) (𝓝 (-2 * ℘[L] w)) := by
    have hg := hg_an.continuousAt
    have hdg := hg_an.deriv.continuousAt
    have htop : ContinuousAt (fun z : ℂ =>
        2 * (g z - ℘[L] w) + z ^ 2 * (g z - ℘[L] w) ^ 2 +
          z * (deriv g z - ℘'[L] w) - (z ^ 4 / 4) * (deriv g z - ℘'[L] w) ^ 2) 0 := by fun_prop
    have hbot : ContinuousAt (fun z : ℂ => (1 + z ^ 2 * (g z - ℘[L] w)) ^ 2) 0 := by fun_prop
    have h1 := Tendsto.div htop.tendsto hbot.tendsto (by simp)
    simpa [rem, Pi.div_def, hg0, hg'0] using h1
  have hbot_ne : ∀ᶠ z in 𝓝[≠] 0, 1 + z ^ 2 * (g z - ℘[L] w) ≠ 0 := by
    have hg := hg_an.continuousAt
    have hc : ContinuousAt (fun z : ℂ => 1 + z ^ 2 * (g z - ℘[L] w)) 0 := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (hc.eventually_ne (by simp))
  have hD_ev : D =ᶠ[𝓝[≠] 0] fun z => ℘[L] (z + w) + g z + ℘[L] w + rem z := by
    filter_upwards [hD, hPg, hP'g, self_mem_nhdsWithin, hbot_ne] with z hd hpg hp'g hz0 hbne
    rw [hd, hs z, hpg, hp'g]
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
    have hden_eq : z ^ (-2 : ℤ) + g z - ℘[L] w = (1 + z ^ 2 * (g z - ℘[L] w)) / z ^ 2 := by
      rw [zpow_neg, zpow_ofNat, eq_div_iff hz2]
      have h1 : z ^ 2 * (z ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hz2
      linear_combination h1
    have hnum_eq : -2 * z ^ (-3 : ℤ) + deriv g z - ℘'[L] w =
        (-2 + z ^ 3 * (deriv g z - ℘'[L] w)) / z ^ 3 := by
      rw [zpow_neg, zpow_ofNat, eq_div_iff hz3]
      have h1 : z ^ 3 * (z ^ 3)⁻¹ = 1 := mul_inv_cancel₀ hz3
      linear_combination -2 * h1
    rw [hden_eq, hnum_eq, zpow_neg, zpow_ofNat]
    dsimp only [rem]
    set u : ℂ := g z - ℘[L] w
    set v : ℂ := deriv g z - ℘'[L] w
    have hfrac : ((-2 + z ^ 3 * v) / z ^ 3) / (2 * ((1 + z ^ 2 * u) / z ^ 2)) =
        (-2 + z ^ 3 * v) / (2 * z * (1 + z ^ 2 * u)) := by
      have hden_ne : 2 * z * (1 + z ^ 2 * u) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hz0) hbne
      have hden2 : 2 * ((1 + z ^ 2 * u) / z ^ 2) ≠ 0 :=
        mul_ne_zero two_ne_zero (div_ne_zero hbne hz2)
      rw [div_eq_div_iff hden2 hden_ne]
      rw [show (-2 + z ^ 3 * v) / z ^ 3 * (2 * z * (1 + z ^ 2 * u)) =
            (-2 + z ^ 3 * v) * (2 * (1 + z ^ 2 * u)) / z ^ 2 by
          rw [div_mul_eq_mul_div, div_eq_div_iff hz3 hz2]; ring]
      rw [show (-2 + z ^ 3 * v) * (2 * ((1 + z ^ 2 * u) / z ^ 2)) =
            (-2 + z ^ 3 * v) * (2 * (1 + z ^ 2 * u)) / z ^ 2 by ring]
    rw [hfrac]
    have hden_sq_ne : (2 * z * (1 + z ^ 2 * u)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero hz0) hbne)
    have hbot2_ne : (1 + z ^ 2 * u) ^ 2 ≠ 0 := pow_ne_zero 2 hbne
    have hkey : (z ^ 2)⁻¹ - ((-2 + z ^ 3 * v) / (2 * z * (1 + z ^ 2 * u))) ^ 2 =
        (2 * u + z ^ 2 * u ^ 2 + z * v - z ^ 4 / 4 * v ^ 2) / (1 + z ^ 2 * u) ^ 2 := by
      rw [div_pow, inv_eq_one_div, div_sub_div _ _ hz2 hden_sq_ne, div_eq_div_iff (mul_ne_zero hz2 hden_sq_ne) hbot2_ne]
      ring
    linear_combination hkey
  have hsum := ((hPzw_lim.add (hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).add
    (tendsto_const_nhds (x := ℘[L] w))).add (hrem_lim.mono_left nhdsWithin_le_nhds)
  have hval : ℘[L] w + g 0 + ℘[L] w + -2 * ℘[L] w = 0 := by rw [hg0]; ring
  rw [hval] at hsum
  exact hsum.congr' hD_ev.symm

/-- Limit of `D(z)` at `z = w` (when `2w ∉ L`, `℘'[L] w ≠ 0`). -/
private lemma addDiff_lim_w (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) (h2w : 2 * w ∉ L.lattice)
    (hPw'_ne : ℘'[L] w ≠ 0)
    {s D : ℂ → ℂ} (hs : ∀ z, s z = (℘'[L] z - ℘'[L] w) / (2 * (℘[L] z - ℘[L] w)))
    (hD : ∀ᶠ z in 𝓝[≠] w, D z = ℘[L] (z + w) + ℘[L] z + ℘[L] w - s z ^ 2) :
    ∃ cw : ℂ, Tendsto D (𝓝[≠] w) (𝓝 cw) := by
  have hPzw_lim : Tendsto (fun z => ℘[L] (z + w)) (𝓝[≠] w) (𝓝 (℘[L] (2 * w))) := by
    have h2 : w + w = 2 * w := by ring
    have h := (analyticAt_weierstrassP_add L w w (by rwa [h2])).continuousAt.tendsto
    simpa [h2] using h.mono_left nhdsWithin_le_nhds
  have hPz_lim : Tendsto ℘[L] (𝓝[≠] w) (𝓝 (℘[L] w)) :=
    (L.analyticOnNhd_weierstrassP w hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hds_num : Tendsto (fun z => (℘'[L] z - ℘'[L] w) / (z - w)) (𝓝[≠] w) (𝓝 (deriv ℘'[L] w)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp
      (L.analyticOnNhd_derivWeierstrassP w hw).differentiableAt.hasDerivAt)
    exact h.congr fun z => by simp [slope_def_field]
  have hds_den : Tendsto (fun z => (℘[L] z - ℘[L] w) / (z - w)) (𝓝[≠] w) (𝓝 (℘'[L] w)) := by
    have hderiv : deriv ℘[L] w = ℘'[L] w := congrFun L.deriv_weierstrassP w
    have h := (hasDerivAt_iff_tendsto_slope.mp
      (L.analyticOnNhd_weierstrassP w hw).differentiableAt.hasDerivAt)
    rw [hderiv] at h
    exact h.congr fun z => by simp [slope_def_field]
  have hs_lim : Tendsto s (𝓝[≠] w) (𝓝 (deriv ℘'[L] w / (2 * ℘'[L] w))) := by
    have hdiv := Tendsto.div hds_num (hds_den.const_mul 2) (mul_ne_zero two_ne_zero hPw'_ne)
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr hz
    change ((℘'[L] z - ℘'[L] w) / (z - w)) / (2 * ((℘[L] z - ℘[L] w) / (z - w))) = s z
    rw [hs z]
    field_simp [hzw]
  refine ⟨℘[L] (2 * w) + ℘[L] w + ℘[L] w - (deriv ℘'[L] w / (2 * ℘'[L] w)) ^ 2, ?_⟩
  have htot := ((hPzw_lim.add hPz_lim).add (tendsto_const_nhds (x := ℘[L] w))).sub (hs_lim.pow 2)
  refine htot.congr' ?_
  filter_upwards [hD] with z hd; exact hd.symm

/-- Limit of `D(z)` at `z = -w` via `dslope` expansion. -/
private lemma addDiff_lim_nw (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice)
    (hPw'_ne : ℘'[L] w ≠ 0)
    {s D : ℂ → ℂ} (hs : ∀ z, s z = (℘'[L] z - ℘'[L] w) / (2 * (℘[L] z - ℘[L] w)))
    (hD : ∀ᶠ z in 𝓝[≠] (-w), D z = ℘[L] (z + w) + ℘[L] z + ℘[L] w - s z ^ 2) :
    ∃ cnw : ℂ, Tendsto D (𝓝[≠] (-w)) (𝓝 cnw) := by
  have hnw : -w ∉ L.lattice := by rwa [neg_mem_iff]
  set a : ℂ := ℘'[L] (-w)
  set b : ℂ := deriv ℘'[L] (-w)
  have ha_ne : a ≠ 0 := by rw [show a = ℘'[L] (-w) from rfl, L.derivWeierstrassP_neg]; exact neg_ne_zero.mpr hPw'_ne
  let p : ℂ → ℂ := fun t => ℘[L] (-w + t)
  let q : ℂ → ℂ := fun t => ℘'[L] (-w + t)
  have hp_an : AnalyticAt ℂ p 0 :=
    AnalyticAt.comp_of_eq (f := fun t : ℂ => -w + t) (g := ℘[L])
      (L.analyticOnNhd_weierstrassP (-w + 0) (by simpa using hnw))
      (analyticAt_const.add analyticAt_id) rfl
  have hq_an : AnalyticAt ℂ q 0 :=
    AnalyticAt.comp_of_eq (f := fun t : ℂ => -w + t) (g := ℘'[L])
      (L.analyticOnNhd_derivWeierstrassP (-w + 0) (by simpa using hnw))
      (analyticAt_const.add analyticAt_id) rfl
  have hp_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℂ), deriv p t = q t := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), -w + t ∉ L.lattice :=
      ((L.isClosed_lattice.isOpen_compl.preimage (continuous_const.add continuous_id)).mem_nhds
        (by simpa using hnw))
    filter_upwards [hmem] with t ht
    have hP : HasDerivAt ℘[L] (℘'[L] (-w + t)) (-w + t) := by
      rw [← congrFun L.deriv_weierstrassP (-w + t)]
      exact (L.analyticOnNhd_weierstrassP _ ht).differentiableAt.hasDerivAt
    have hd := hP.comp t ((hasDerivAt_const t (-w)).add (hasDerivAt_id t))
    simpa [p, q, Function.comp_def] using hd.deriv
  have analyticAt_dslope {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) :
      AnalyticAt ℂ (dslope f z₀) z₀ :=
    let ⟨_, hp⟩ := hf
    ⟨_, HasFPowerSeriesAt.has_fpower_series_dslope_fslope hp⟩
  let p1 := dslope p 0; let p2 := dslope p1 0; let r1 := dslope p2 0
  let q1 := dslope q 0; let r2 := dslope q1 0
  have hp1_an : AnalyticAt ℂ p1 0 := analyticAt_dslope hp_an
  have hp2_an : AnalyticAt ℂ p2 0 := analyticAt_dslope hp1_an
  have hr1_an : AnalyticAt ℂ r1 0 := analyticAt_dslope hp2_an
  have hq1_an : AnalyticAt ℂ q1 0 := analyticAt_dslope hq_an
  have hr2_an : AnalyticAt ℂ r2 0 := analyticAt_dslope hq1_an
  have hp1_0 : p1 0 = a := by
    change dslope p 0 0 = a
    rw [dslope_same, hp_deriv_ev.self_of_nhds]; simp [q, a]
  have hq1_0 : q1 0 = b := by
    change dslope q 0 0 = b
    rw [dslope_same]
    have h1 : HasDerivAt ℘'[L] (deriv ℘'[L] (-w)) (-w + 0) := by
      simpa using (L.analyticOnNhd_derivWeierstrassP _ hnw).differentiableAt.hasDerivAt
    simpa [q, b, Function.comp_def] using
      (h1.comp 0 ((hasDerivAt_const 0 (-w)).add (hasDerivAt_id 0))).deriv
  have hp2_0 : p2 0 = b / 2 := by
    have hpeq : ∀ t : ℂ, p t = p 0 + t * (a + t * p2 t) := fun t => by
      have h1 : p t - p 0 = t * p1 t := by
        simpa [p1, sub_zero, smul_eq_mul] using (sub_smul_dslope p 0 t).symm
      have h2 : p1 t - a = t * p2 t := by
        rw [← hp1_0]; simpa [p2, sub_zero, smul_eq_mul] using (sub_smul_dslope p1 0 t).symm
      linear_combination h1 + t * h2
    have hdp_ev : ∀ᶠ t in 𝓝 (0 : ℂ), deriv p t = a + 2 * t * p2 t + t ^ 2 * deriv p2 t := by
      filter_upwards [hp2_an.eventually_analyticAt] with t ht2
      have hd : HasDerivAt (fun x : ℂ => p 0 + x * (a + x * p2 x))
          (1 * (a + t * p2 t) + t * (1 * p2 t + t * deriv p2 t)) t := by
        have h := (hasDerivAt_const t (p 0)).add
          ((hasDerivAt_id t).mul ((hasDerivAt_const t a).add
            ((hasDerivAt_id t).mul ht2.differentiableAt.hasDerivAt)))
        refine h.congr_deriv ?_
        simp only [Pi.add_apply, Pi.mul_apply, id_eq]
        ring
      rw [show p = fun x => p 0 + x * (a + x * p2 x) from funext hpeq, hd.deriv]
      ring
    have hq_ev : ∀ᶠ t in 𝓝 (0 : ℂ), q t = a + 2 * t * p2 t + t ^ 2 * deriv p2 t := by
      filter_upwards [hp_deriv_ev, hdp_ev] with t h1 h2; rw [← h1, h2]
    have hdq : HasDerivAt (fun t : ℂ => a + 2 * t * p2 t + t ^ 2 * deriv p2 t) (2 * p2 0) 0 :=
      (((hasDerivAt_const 0 a).add
        (((hasDerivAt_id 0).const_mul 2).mul hp2_an.differentiableAt.hasDerivAt)).add
        (((hasDerivAt_id 0).pow 2).mul hp2_an.deriv.differentiableAt.hasDerivAt)).congr_deriv
        (by simp)
    have hbq : deriv q 0 = b := by rwa [← dslope_same q 0]
    linear_combination ((by rw [Filter.EventuallyEq.deriv_eq hq_ev, hdq.deriv] : deriv q 0 = 2 * p2 0).symm.trans hbq) / 2
  have hp_eq (t : ℂ) : p t - p 0 = t * (a + (b / 2) * t + t ^ 2 * r1 t) := by
    have h1 : p t - p 0 = t * p1 t := by
      simpa [p1, sub_zero, smul_eq_mul] using (sub_smul_dslope p 0 t).symm
    have h2 : p1 t - a = t * p2 t := by
      rw [← hp1_0]; simpa [p2, sub_zero, smul_eq_mul] using (sub_smul_dslope p1 0 t).symm
    have h3 : p2 t - b / 2 = t * r1 t := by
      rw [← hp2_0]; simpa [r1, sub_zero, smul_eq_mul] using (sub_smul_dslope p2 0 t).symm
    linear_combination h1 + t * h2 + t ^ 2 * h3
  have hq_eq (t : ℂ) : q t - ℘'[L] w = 2 * a + b * t + t ^ 2 * r2 t := by
    have h0 : q 0 - ℘'[L] w = 2 * a := by
      simp only [q, add_zero, a, L.derivWeierstrassP_neg]; ring
    have h1 : q t - q 0 = t * q1 t := by
      simpa [q1, sub_zero, smul_eq_mul] using (sub_smul_dslope q 0 t).symm
    have h2 : q1 t - b = t * r2 t := by
      rw [← hq1_0]; simpa [r2, sub_zero, smul_eq_mul] using (sub_smul_dslope q1 0 t).symm
    linear_combination h0 + h1 + t * h2
  obtain ⟨g, hg_an, hg0, _, hPg, _⟩ := weierstrassP_laurent_zero L
  let den : ℂ → ℂ := fun t => a + (b / 2) * t + t ^ 2 * r1 t
  have hden_cont : ContinuousAt den 0 := by
    have := hr1_an.continuousAt; fun_prop
  have hden_lim : Tendsto den (𝓝 0) (𝓝 a) := by simpa [den] using hden_cont.tendsto
  have hdiff_lim : Tendsto (fun t : ℂ =>
      g t - (r2 t - 2 * r1 t) * (4 * a + 2 * b * t + t ^ 2 * (2 * r1 t + r2 t)) /
        (4 * den t ^ 2)) (𝓝 0) (𝓝 (-(r2 0 - 2 * r1 0) / a)) := by
    have hr1 := hr1_an.continuousAt; have hr2 := hr2_an.continuousAt
    have htop : ContinuousAt (fun t : ℂ =>
        (r2 t - 2 * r1 t) * (4 * a + 2 * b * t + t ^ 2 * (2 * r1 t + r2 t))) 0 := by fun_prop
    have hbot : ContinuousAt (fun t : ℂ => 4 * den t ^ 2) 0 := by fun_prop
    have hdiv := Tendsto.div htop.tendsto hbot.tendsto
      (by simpa [den] using mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 ha_ne))
    have hsub := hg_an.continuousAt.tendsto.sub hdiv
    have hval : g 0 - (r2 0 - 2 * r1 0) * (4 * a + 2 * b * 0 + 0 ^ 2 * (2 * r1 0 + r2 0)) /
        (4 * den 0 ^ 2) = -(r2 0 - 2 * r1 0) / a := by
      simp only [hg0, den]; field_simp [ha_ne]; ring
    have hsub' := hsub
    change Tendsto _ (𝓝 0) (𝓝 (g 0 - (r2 0 - 2 * r1 0) * (4 * a + 2 * b * 0 + 0 ^ 2 * (2 * r1 0 + r2 0)) /
      (4 * den 0 ^ 2))) at hsub'
    rw [hval] at hsub'
    exact hsub'
  have hden_ne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), den t ≠ 0 :=
    mem_nhdsWithin_of_mem_nhds (hden_cont.eventually_ne (by simpa [den] using ha_ne))
  have hshift : Tendsto (fun z : ℂ => z + w) (𝓝[≠] (-w)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have h : ContinuousAt (fun z : ℂ => z + w) (-w) := by fun_prop
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with z hz h0; exact hz (eq_neg_of_add_eq_zero_left h0))
  refine ⟨℘[L] (-w) + ℘[L] w - (r2 0 - 2 * r1 0) / a, ?_⟩
  have hlim_tot : Tendsto (fun z : ℂ => ℘[L] z + ℘[L] w +
      (g (z + w) - (r2 (z + w) - 2 * r1 (z + w)) *
        (4 * a + 2 * b * (z + w) + (z + w) ^ 2 * (2 * r1 (z + w) + r2 (z + w))) /
        (4 * den (z + w) ^ 2))) (𝓝[≠] (-w))
      (𝓝 (℘[L] (-w) + ℘[L] w - (r2 0 - 2 * r1 0) / a)) := by
    have h1 : Tendsto ℘[L] (𝓝[≠] (-w)) (𝓝 (℘[L] (-w))) :=
      (L.analyticOnNhd_weierstrassP (-w) hnw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 := hdiff_lim.comp (hshift.mono_right nhdsWithin_le_nhds)
    have hsum := (h1.add (tendsto_const_nhds (x := ℘[L] w))).add h2
    have hval : ℘[L] (-w) + ℘[L] w + -(r2 0 - 2 * r1 0) / a =
        ℘[L] (-w) + ℘[L] w - (r2 0 - 2 * r1 0) / a := by ring
    rwa [hval] at hsum
  refine hlim_tot.congr' ?_
  filter_upwards [hD, hshift.eventually hPg, hshift.eventually hden_ne,
    hshift.eventually self_mem_nhdsWithin] with z hd hpg hdne ht0
  set t : ℂ := z + w
  have hz_eq : z = -w + t := by simp [t]
  have hpt : ℘[L] z - ℘[L] w = t * den t := by
    rw [hz_eq, ← L.weierstrassP_neg w]
    simpa only [p, add_zero, den] using hp_eq t
  have hqt : ℘'[L] z - ℘'[L] w = 2 * a + b * t + t ^ 2 * r2 t := by
    rw [hz_eq]; exact hq_eq t
  have hrew : D z = ℘[L] t + ℘[L] z + ℘[L] w - s z ^ 2 := hd
  rw [hrew, hs z, hpg, hpt, hqt, zpow_neg, zpow_ofNat]
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hd_sq_ne : (2 * (t * den t)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero (mul_ne_zero ht0 hdne))
  have h4den_ne : 4 * den t ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hdne)
  have hkey : (t ^ 2)⁻¹ - ((2 * a + b * t + t ^ 2 * r2 t) / (2 * (t * den t))) ^ 2 =
      -((r2 t - 2 * r1 t) * (4 * a + 2 * b * t + t ^ 2 * (2 * r1 t + r2 t)) / (4 * den t ^ 2)) := by
    rw [div_pow, inv_eq_one_div, div_sub_div _ _ ht2 hd_sq_ne, ← neg_div,
      div_eq_div_iff (mul_ne_zero ht2 hd_sq_ne) h4den_ne]
    simp only [den]
    ring
  have hfinal : (t ^ 2)⁻¹ + g t + ℘[L] z + ℘[L] w -
      ((2 * a + b * t + t ^ 2 * r2 t) / (2 * (t * den t))) ^ 2 =
      ℘[L] z + ℘[L] w + (g t - (r2 t - 2 * r1 t) *
        (4 * a + 2 * b * t + t ^ 2 * (2 * r1 t + r2 t)) / (4 * den t ^ 2)) := by
    linear_combination hkey
  exact hfinal.symm

/-- Addition theorem for the Weierstrass `℘` and `℘'` functions:
for `w ∉ L.lattice` with `2 * w ∉ L.lattice` and `℘'[L] w ≠ 0`, and any `z` such that
`z ∉ L.lattice`, `z + w ∉ L.lattice`, and `℘[L] z ≠ ℘[L] w`, both
`℘[L] (z + w) = s ^ 2 - ℘[L] z - ℘[L] w` and
`℘'[L] (z + w) = -(2 * s * (℘[L] (z + w) - ℘[L] z) + ℘'[L] z)`. -/
theorem weierstrassP_add_formula_gen (L : PeriodPair)
    (hS_eq : ∀ u v : ℂ, u ∉ L.lattice → v ∉ L.lattice →
      ℘[L] u = ℘[L] v → u - v ∈ L.lattice ∨ u + v ∈ L.lattice)
    {w : ℂ} (hw : w ∉ L.lattice) (h2w : 2 * w ∉ L.lattice) (hPw'_ne : ℘'[L] w ≠ 0)
    {z : ℂ} (hz : z ∉ L.lattice) (hzw : z + w ∉ L.lattice) (hPne : ℘[L] z ≠ ℘[L] w) :
    let s := (℘'[L] z - ℘'[L] w) / (2 * (℘[L] z - ℘[L] w))
    ℘[L] (z + w) = s ^ 2 - ℘[L] z - ℘[L] w ∧
    ℘'[L] (z + w) = -(2 * s * (℘[L] (z + w) - ℘[L] z) + ℘'[L] z) := by
  classical
  let s : ℂ → ℂ := fun u => (℘'[L] u - ℘'[L] w) / (2 * (℘[L] u - ℘[L] w))
  let D : ℂ → ℂ := fun u => ℘[L] (u + w) + ℘[L] u + ℘[L] w - s u ^ 2
  have hD_per : ∀ (u : ℂ) (l : ℂ), l ∈ L.lattice → D (u + l) = D u := by
    intro u l hl
    have h1 : ℘[L] (u + l + w) = ℘[L] (u + w) := by
      rw [show u + l + w = (u + w) + l by ring]; exact weierstrassP_add_mem L _ hl
    simp only [D, s, h1, weierstrassP_add_mem L u hl, derivWeierstrassP_add_mem L u hl]
  have hbad_eq : ∀ u : ℂ, (u ∈ L.lattice ∨ u + w ∈ L.lattice ∨ ℘[L] u = ℘[L] w) ↔
      u ∈ L.lattice ∨ u - w ∈ L.lattice ∨ u + w ∈ L.lattice := by
    intro u
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · by_cases hu : u ∈ L.lattice
        · exact Or.inl hu
        · exact Or.inr (hS_eq u w hu hw h)
    · rintro (h | h | h)
      · exact Or.inl h
      · refine Or.inr (Or.inr ?_)
        have := weierstrassP_add_mem L w h
        simpa [show w + (u - w) = u by ring] using this
      · exact Or.inr (Or.inl h)
  let bad : Set ℂ := (L.lattice : Set ℂ) ∪ {u | u - w ∈ L.lattice} ∪ {u | u + w ∈ L.lattice}
  have hbad_closed : IsClosed bad :=
    ((L.isClosed_lattice.union (L.isClosed_lattice.preimage (continuous_id.sub continuous_const))).union
      (L.isClosed_lattice.preimage (continuous_id.add continuous_const)))
  have hD_an : ∀ u ∉ bad, AnalyticAt ℂ D u := by
    intro u hu
    have huL : u ∉ L.lattice := fun h => hu (Or.inl (Or.inl h))
    have hu_sub : u - w ∉ L.lattice := fun h => hu (Or.inl (Or.inr h))
    have hu_add : u + w ∉ L.lattice := fun h => hu (Or.inr h)
    have hPne_u : ℘[L] u ≠ ℘[L] w := fun heq => by
      rcases (hbad_eq u).mp (Or.inr (Or.inr heq)) with h | h | h
      · exact huL h
      · exact hu_sub h
      · exact hu_add h
    have hden_ne : 2 * (℘[L] u - ℘[L] w) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hPne_u)
    have h1 := analyticAt_weierstrassP_add L u w hu_add
    have h2 := L.analyticOnNhd_weierstrassP u huL
    have h3 := L.analyticOnNhd_derivWeierstrassP u huL
    have hs_an : AnalyticAt ℂ s u :=
      (h3.sub analyticAt_const).div ((analyticAt_const.mul (h2.sub analyticAt_const))) hden_ne
    exact ((h1.add h2).add analyticAt_const).sub (hs_an.pow 2)
  have hD_lim_0 : Tendsto D (𝓝[≠] 0) (𝓝 0) :=
    addDiff_lim_zero L hw (fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)
  obtain ⟨cw, hD_lim_w⟩ := addDiff_lim_w L hw h2w hPw'_ne (fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => rfl)
  obtain ⟨cnw, hD_lim_nw⟩ := addDiff_lim_nw L hw hPw'_ne (fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => rfl)
  let D_ext : ℂ → ℂ := fun u =>
    if u ∈ L.lattice then 0
    else if u - w ∈ L.lattice then cw
    else if u + w ∈ L.lattice then cnw
    else D u
  have hD_ext_per : ∀ (u : ℂ) (l : ℂ), l ∈ L.lattice → D_ext (u + l) = D_ext u := by
    intro u l hl
    have h1 : (u + l ∈ L.lattice) ↔ (u ∈ L.lattice) :=
      ⟨fun h => by simpa using sub_mem h hl, fun h => add_mem h hl⟩
    have h2 : (u + l - w ∈ L.lattice) ↔ (u - w ∈ L.lattice) := by
      rw [show u + l - w = (u - w) + l by ring]
      exact ⟨fun h => by simpa using sub_mem h hl, fun h => add_mem h hl⟩
    have h3 : (u + l + w ∈ L.lattice) ↔ (u + w ∈ L.lattice) := by
      rw [show u + l + w = (u + w) + l by ring]
      exact ⟨fun h => by simpa using sub_mem h hl, fun h => add_mem h hl⟩
    simp only [D_ext, h1, h2, h3, hD_per u l hl]
  have hD_ext_diff_pt : ∀ u : ℂ, DifferentiableAt ℂ D_ext u := by
    intro u
    by_cases h1 : u ∈ L.lattice
    · have hshift : Tendsto (fun x : ℂ => x - u) (𝓝[≠] u) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hc : ContinuousAt (fun x : ℂ => x - u) u := by fun_prop
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with x hx h0; exact hx (sub_eq_zero.mp h0))
      have hne_ev : ∀ᶠ x in 𝓝[≠] u, x ∉ bad := by
        have h0 : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∉ bad := by
          have hb1 : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∉ L.lattice := eventually_notMem_lattice_nhdsNE_zero L
          have hb2 : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y - w ∉ L.lattice :=
            mem_nhdsWithin_of_mem_nhds ((L.isClosed_lattice.isOpen_compl.preimage
              (continuous_id.sub continuous_const)).mem_nhds (by simpa [neg_mem_iff] using hw))
          have hb3 : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y + w ∉ L.lattice :=
            mem_nhdsWithin_of_mem_nhds ((L.isClosed_lattice.isOpen_compl.preimage
              (continuous_id.add continuous_const)).mem_nhds (by simpa using hw))
          filter_upwards [hb1, hb2, hb3] with y hy1 hy2 hy3 hbad
          rcases hbad with (h | h) | h
          · exact hy1 h
          · exact hy2 h
          · exact hy3 h
        filter_upwards [hshift.eventually h0] with x hx hbad
        apply hx
        rcases hbad with (h | h) | h
        · exact Or.inl (Or.inl (sub_mem h h1))
        · refine Or.inl (Or.inr ?_)
          change (x - u) - w ∈ L.lattice
          rw [show (x - u) - w = (x - w) - u by ring]; exact sub_mem h h1
        · refine Or.inr ?_
          change (x - u) + w ∈ L.lattice
          rw [show (x - u) + w = (x + w) - u by ring]; exact sub_mem h h1
      have hev_eq : D_ext =ᶠ[𝓝[≠] u] fun x => D (x - u) := by
        filter_upwards [hne_ev] with x hx
        have hx1 : x ∉ L.lattice := fun h => hx (Or.inl (Or.inl h))
        have hx2 : x - w ∉ L.lattice := fun h => hx (Or.inl (Or.inr h))
        have hx3 : x + w ∉ L.lattice := fun h => hx (Or.inr h)
        simp only [D_ext, if_neg hx1, if_neg hx2, if_neg hx3]
        have := hD_per (x - u) u h1
        simpa using this
      have hcont : ContinuousAt D_ext u := by
        rw [continuousAt_iff_punctured_nhds]
        have hval : D_ext u = 0 := by simp [D_ext, h1]
        rw [hval]
        exact (hD_lim_0.comp hshift).congr' hev_eq.symm
      have hdiff_p : ∀ᶠ x in 𝓝[≠] u, DifferentiableAt ℂ D_ext x := by
        filter_upwards [hne_ev] with x hx
        have heq_x : D_ext =ᶠ[𝓝 x] D := by
          filter_upwards [hbad_closed.isOpen_compl.mem_nhds hx] with y hy
          simp [D_ext, show y ∉ L.lattice from fun h => hy (Or.inl (Or.inl h)),
            show y - w ∉ L.lattice from fun h => hy (Or.inl (Or.inr h)),
            show y + w ∉ L.lattice from fun h => hy (Or.inr h)]
        exact ((hD_an x hx).differentiableAt).congr_of_eventuallyEq heq_x
      exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        hdiff_p hcont).differentiableAt
    · by_cases h2 : u - w ∈ L.lattice
      · set l := u - w
        have hshift : Tendsto (fun x : ℂ => x - l) (𝓝[≠] u) (𝓝[≠] w) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by
              have hc : ContinuousAt (fun x : ℂ => x - l) u := by fun_prop
              simpa [l] using hc.tendsto.mono_left nhdsWithin_le_nhds)
            (by
              filter_upwards [self_mem_nhdsWithin] with x hx h0
              exact hx (Set.mem_singleton_iff.mpr (by
                have h0' : x - l = w := Set.mem_singleton_iff.mp h0
                dsimp only [l] at h0'
                linear_combination h0')))
        have hne_ev : ∀ᶠ x in 𝓝[≠] u, x ∉ bad := by
          have hb1 : ∀ᶠ y in 𝓝[≠] w, y ∉ L.lattice :=
            mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hw)
          have hb2 : ∀ᶠ y in 𝓝[≠] w, y - w ∉ L.lattice := by
            have hs : Tendsto (fun y : ℂ => y - w) (𝓝[≠] w) (𝓝[≠] 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (by
                  have hc : ContinuousAt (fun y : ℂ => y - w) w := by fun_prop
                  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
                (by filter_upwards [self_mem_nhdsWithin] with y hy h0; exact hy (sub_eq_zero.mp h0))
            exact hs.eventually (eventually_notMem_lattice_nhdsNE_zero L)
          have hb3 : ∀ᶠ y in 𝓝[≠] w, y + w ∉ L.lattice :=
            mem_nhdsWithin_of_mem_nhds ((L.isClosed_lattice.isOpen_compl.preimage
              (continuous_id.add continuous_const)).mem_nhds (by simpa [two_mul] using h2w))
          filter_upwards [hshift.eventually hb1, hshift.eventually hb2, hshift.eventually hb3]
            with x hx1 hx2 hx3 hbad
          rcases hbad with (h | h) | h
          · exact hx1 (sub_mem h h2)
          · exact hx2 (by rw [show x - l - w = (x - w) - l by ring]; exact sub_mem h h2)
          · exact hx3 (by rw [show x - l + w = (x + w) - l by ring]; exact sub_mem h h2)
        have hev_eq : D_ext =ᶠ[𝓝[≠] u] fun x => D (x - l) := by
          filter_upwards [hne_ev] with x hx
          simp only [D_ext, if_neg (show x ∉ L.lattice from fun h => hx (Or.inl (Or.inl h))),
            if_neg (show x - w ∉ L.lattice from fun h => hx (Or.inl (Or.inr h))),
            if_neg (show x + w ∉ L.lattice from fun h => hx (Or.inr h))]
          simpa using hD_per (x - l) l h2
        have hcont : ContinuousAt D_ext u := by
          rw [continuousAt_iff_punctured_nhds]
          have hval : D_ext u = cw := by
            have h2' : u - w ∈ L.lattice := h2
            simp [D_ext, h1, h2']
          rw [hval]
          exact (hD_lim_w.comp hshift).congr' hev_eq.symm
        have hdiff_p : ∀ᶠ x in 𝓝[≠] u, DifferentiableAt ℂ D_ext x := by
          filter_upwards [hne_ev] with x hx
          have heq_x : D_ext =ᶠ[𝓝 x] D := by
            filter_upwards [hbad_closed.isOpen_compl.mem_nhds hx] with y hy
            simp [D_ext, show y ∉ L.lattice from fun h => hy (Or.inl (Or.inl h)),
              show y - w ∉ L.lattice from fun h => hy (Or.inl (Or.inr h)),
              show y + w ∉ L.lattice from fun h => hy (Or.inr h)]
          exact ((hD_an x hx).differentiableAt).congr_of_eventuallyEq heq_x
        exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
          hdiff_p hcont).differentiableAt
      · by_cases h3 : u + w ∈ L.lattice
        · set l := u + w
          have hshift : Tendsto (fun x : ℂ => x - l) (𝓝[≠] u) (𝓝[≠] (-w)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by
                have hc : ContinuousAt (fun x : ℂ => x - l) u := by fun_prop
                simpa [l] using hc.tendsto.mono_left nhdsWithin_le_nhds)
              (by
                filter_upwards [self_mem_nhdsWithin] with x hx h0
                exact hx (Set.mem_singleton_iff.mpr (by
                  have h0' : x - l = -w := Set.mem_singleton_iff.mp h0
                  dsimp only [l] at h0'
                  linear_combination h0')))
          have hne_ev : ∀ᶠ x in 𝓝[≠] u, x ∉ bad := by
            have hb1 : ∀ᶠ y in 𝓝[≠] (-w), y ∉ L.lattice :=
              mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds
                (show -w ∉ L.lattice by rwa [neg_mem_iff]))
            have hb2 : ∀ᶠ y in 𝓝[≠] (-w), y - w ∉ L.lattice :=
              mem_nhdsWithin_of_mem_nhds ((L.isClosed_lattice.isOpen_compl.preimage
                (continuous_id.sub continuous_const)).mem_nhds
                (show (-w) - w ∉ L.lattice by
                  rw [show -w - w = -(2 * w) by ring, neg_mem_iff]; exact h2w))
            have hb3 : ∀ᶠ y in 𝓝[≠] (-w), y + w ∉ L.lattice := by
              have hs : Tendsto (fun y : ℂ => y + w) (𝓝[≠] (-w)) (𝓝[≠] 0) :=
                tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                  (by
                    have hc : ContinuousAt (fun y : ℂ => y + w) (-w) := by fun_prop
                    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
                  (by filter_upwards [self_mem_nhdsWithin] with y hy h0; exact hy (eq_neg_of_add_eq_zero_left h0))
              exact hs.eventually (eventually_notMem_lattice_nhdsNE_zero L)
            filter_upwards [hshift.eventually hb1, hshift.eventually hb2, hshift.eventually hb3]
              with x hx1 hx2 hx3 hbad
            rcases hbad with (h | h) | h
            · exact hx1 (sub_mem h h3)
            · exact hx2 (by rw [show x - l - w = (x - w) - l by ring]; exact sub_mem h h3)
            · exact hx3 (by rw [show x - l + w = (x + w) - l by ring]; exact sub_mem h h3)
          have hev_eq : D_ext =ᶠ[𝓝[≠] u] fun x => D (x - l) := by
            filter_upwards [hne_ev] with x hx
            simp only [D_ext, if_neg (show x ∉ L.lattice from fun h => hx (Or.inl (Or.inl h))),
              if_neg (show x - w ∉ L.lattice from fun h => hx (Or.inl (Or.inr h))),
              if_neg (show x + w ∉ L.lattice from fun h => hx (Or.inr h))]
            simpa using hD_per (x - l) l h3
          have hcont : ContinuousAt D_ext u := by
            rw [continuousAt_iff_punctured_nhds]
            have hval : D_ext u = cnw := by
              have h3' : u + w ∈ L.lattice := h3
              simp [D_ext, h1, h2, h3']
            rw [hval]
            exact (hD_lim_nw.comp hshift).congr' hev_eq.symm
          have hdiff_p : ∀ᶠ x in 𝓝[≠] u, DifferentiableAt ℂ D_ext x := by
            filter_upwards [hne_ev] with x hx
            have heq_x : D_ext =ᶠ[𝓝 x] D := by
              filter_upwards [hbad_closed.isOpen_compl.mem_nhds hx] with y hy
              simp [D_ext, show y ∉ L.lattice from fun h => hy (Or.inl (Or.inl h)),
                show y - w ∉ L.lattice from fun h => hy (Or.inl (Or.inr h)),
                show y + w ∉ L.lattice from fun h => hy (Or.inr h)]
            exact ((hD_an x hx).differentiableAt).congr_of_eventuallyEq heq_x
          exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
            hdiff_p hcont).differentiableAt
        · have hu_not_bad : u ∉ bad := fun h => by
            rcases h with (h | h) | h
            · exact h1 h
            · exact h2 h
            · exact h3 h
          have heq_u : D_ext =ᶠ[𝓝 u] D := by
            filter_upwards [hbad_closed.isOpen_compl.mem_nhds hu_not_bad] with y hy
            simp [D_ext, show y ∉ L.lattice from fun h => hy (Or.inl (Or.inl h)),
              show y - w ∉ L.lattice from fun h => hy (Or.inl (Or.inr h)),
              show y + w ∉ L.lattice from fun h => hy (Or.inr h)]
          exact ((hD_an u hu_not_bad).differentiableAt).congr_of_eventuallyEq heq_u
  have hD_ext_diff : Differentiable ℂ D_ext := fun u => hD_ext_diff_pt u
  have hD_ext_zero : ∀ u : ℂ, D_ext u = 0 := by
    have hbdd : Bornology.IsBounded (Set.range D_ext) := by
      let _ : IsZLattice ℝ L.lattice := inferInstance
      exact (IsZLattice.isCompact_range_of_periodic L.lattice D_ext hD_ext_diff.continuous
        (fun u l hl => hD_ext_per u l hl)).isBounded
    have hconst := hD_ext_diff.apply_eq_apply_of_bounded hbdd
    intro u
    rw [hconst u 0]
    simp [D_ext, zero_mem]
  have hP_add_bad : ∀ u ∉ bad, ℘[L] (u + w) = s u ^ 2 - ℘[L] u - ℘[L] w := by
    intro u hu
    have hu1 : u ∉ L.lattice := fun h => hu (Or.inl (Or.inl h))
    have hu2 : u - w ∉ L.lattice := fun h => hu (Or.inl (Or.inr h))
    have hu3 : u + w ∉ L.lattice := fun h => hu (Or.inr h)
    have hDu : D u = 0 := by simpa [D_ext, hu1, hu2, hu3] using hD_ext_zero u
    dsimp only [D] at hDu
    linear_combination hDu
  have hz_not_bad : z ∉ bad := by
    intro h
    have h' : z ∈ L.lattice ∨ z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases (hbad_eq z).mpr h' with h1 | h2 | h3
    · exact hz h1
    · exact hzw h2
    · exact hPne h3
  refine ⟨hP_add_bad z hz_not_bad, ?_⟩
  let h1 : ℂ → ℂ := fun u => ℘'[L] (u + w) + (2 * s u * (℘[L] (u + w) - ℘[L] u) + ℘'[L] u)
  let h2 : ℂ → ℂ := fun u => ℘'[L] (u + w) - (2 * s u * (℘[L] (u + w) - ℘[L] u) + ℘'[L] u)
  have hprod_zero : ∀ u ∉ bad, h1 u * h2 u = 0 := by
    intro u hu
    have hu1 : u ∉ L.lattice := fun h => hu (Or.inl (Or.inl h))
    have hu2 : u - w ∉ L.lattice := fun h => hu (Or.inl (Or.inr h))
    have hu3 : u + w ∉ L.lattice := fun h => hu (Or.inr h)
    have hPne_u : ℘[L] u ≠ ℘[L] w := fun heq => by
      rcases (hbad_eq u).mp (Or.inr (Or.inr heq)) with h | h | h
      · exact hu1 h
      · exact hu2 h
      · exact hu3 h
    have hden_ne : ℘[L] u - ℘[L] w ≠ 0 := sub_ne_zero.mpr hPne_u
    have hsu : 2 * s u * (℘[L] u - ℘[L] w) = ℘'[L] u - ℘'[L] w := by
      dsimp only [s]; field_simp [hden_ne]
    have hx3 : ℘[L] (u + w) = s u ^ 2 - ℘[L] u - ℘[L] w := hP_add_bad u hu
    have hsq1 := L.derivWeierstrassP_sq u hu1
    have hsq2 := L.derivWeierstrassP_sq w hw
    have hsq3 := L.derivWeierstrassP_sq (u + w) hu3
    set x1 := ℘[L] u; set y1 := ℘'[L] u
    set x2 := ℘[L] w; set y2 := ℘'[L] w
    set x3 := ℘[L] (u + w); set y3 := ℘'[L] (u + w)
    set m := 2 * s u
    set b := y1 - m * x1
    have hlin2 : y2 = m * x2 + b := by
      have hm_eq : m * (x1 - x2) = y1 - y2 := hsu
      have hb_eq : b = y1 - m * x1 := rfl
      linear_combination hm_eq - hb_eq
    have he1 : 4 * x1 ^ 3 - L.g₂ * x1 - L.g₃ - (m * x1 + b) ^ 2 = 0 := by
      have hb_eq : m * x1 + b = y1 := by simp only [b]; ring
      rw [hb_eq]; linear_combination -hsq1
    have he2 : 4 * x2 ^ 3 - L.g₂ * x2 - L.g₃ - (m * x2 + b) ^ 2 = 0 := by
      rw [← hlin2]; linear_combination -hsq2
    have hA : 4 * (x1 ^ 2 + x1 * x2 + x2 ^ 2) - L.g₂ - m ^ 2 * (x1 + x2) - 2 * m * b = 0 := by
      have hdiff : (x1 - x2) * (4 * (x1 ^ 2 + x1 * x2 + x2 ^ 2) - L.g₂ - m ^ 2 * (x1 + x2) - 2 * m * b) = 0 := by
        linear_combination he1 - he2
      exact (mul_eq_zero.mp hdiff).resolve_left hden_ne
    have hsum_coeff : 4 * (x1 + x2 + x3) - m ^ 2 = 0 := by
      rw [hx3]; dsimp only [m]; ring
    have hzero : 4 * x3 ^ 3 - L.g₂ * x3 - L.g₃ - (m * x3 + b) ^ 2 = 0 := by
      linear_combination he1 + (x3 - x1) * hA + (x3 - x1) * (x3 - x2) * hsum_coeff
    have heq_line : m * x3 + b = 2 * s u * (x3 - x1) + y1 := by simp only [m, b]; ring
    have hy3_sq : y3 ^ 2 = (2 * s u * (x3 - x1) + y1) ^ 2 := by
      rw [← heq_line]; linear_combination hsq3 + hzero
    dsimp only [h1, h2]
    linear_combination hy3_sq
  have hnot_bad_0 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∉ bad := by
    have hb1 := eventually_notMem_lattice_nhdsNE_zero L
    have hb2 : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y - w ∉ L.lattice :=
      mem_nhdsWithin_of_mem_nhds ((L.isClosed_lattice.isOpen_compl.preimage
        (continuous_id.sub continuous_const)).mem_nhds (show (0 : ℂ) - w ∉ L.lattice by simpa [neg_mem_iff] using hw))
    have hb3 : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y + w ∉ L.lattice :=
      mem_nhdsWithin_of_mem_nhds ((L.isClosed_lattice.isOpen_compl.preimage
        (continuous_id.add continuous_const)).mem_nhds (show (0 : ℂ) + w ∉ L.lattice by simpa using hw))
    filter_upwards [hb1, hb2, hb3] with y hy1 hy2 hy3 hb
    rcases hb with (h | h) | h
    · exact hy1 h
    · exact hy2 h
    · exact hy3 h
  have hh2_lim : Tendsto h2 (𝓝[≠] 0) (𝓝 (2 * ℘'[L] w)) := by
    obtain ⟨g, hg_an, hg0, _, hPg, hP'g⟩ := weierstrassP_laurent_zero L
    have hzs_lim : Tendsto (fun u => u * s u) (𝓝[≠] 0) (𝓝 (-1)) := by
      have htop : ContinuousAt (fun u : ℂ => -2 + u ^ 3 * (deriv g u - ℘'[L] w)) 0 := by
        have := hg_an.deriv.continuousAt; fun_prop
      have hbot : ContinuousAt (fun u : ℂ => 2 * (1 + u ^ 2 * (g u - ℘[L] w))) 0 := by
        have := hg_an.continuousAt; fun_prop
      have hdiv := Tendsto.div htop.tendsto hbot.tendsto (by simp)
      have hdiv' : Tendsto (fun u : ℂ => (-2 + u ^ 3 * (deriv g u - ℘'[L] w)) /
          (2 * (1 + u ^ 2 * (g u - ℘[L] w)))) (𝓝[≠] 0) (𝓝 (-1)) := by
        have : (-2 + (0 : ℂ) ^ 3 * (deriv g 0 - ℘'[L] w)) /
            (2 * (1 + (0 : ℂ) ^ 2 * (g 0 - ℘[L] w))) = -1 := by norm_num
        simpa [Pi.div_def, this] using hdiv.mono_left nhdsWithin_le_nhds
      refine hdiv'.congr' ?_
      have hbot_ne : ∀ᶠ u in 𝓝[≠] 0, 1 + u ^ 2 * (g u - ℘[L] w) ≠ 0 := by
        have := hg_an.continuousAt
        have hc : ContinuousAt (fun u : ℂ => 1 + u ^ 2 * (g u - ℘[L] w)) 0 := by fun_prop
        exact mem_nhdsWithin_of_mem_nhds (hc.eventually_ne (by simp))
      filter_upwards [hPg, hP'g, self_mem_nhdsWithin, hbot_ne] with u hpg hp'g hu0 hbne
      dsimp only [s]
      rw [hpg, hp'g, zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
      have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu0
      have hden_eq : (u ^ 2)⁻¹ + g u - ℘[L] w = (1 + u ^ 2 * (g u - ℘[L] w)) / u ^ 2 := by
        rw [eq_div_iff hu2]; linear_combination inv_mul_cancel₀ hu2
      have hnum_eq : -2 * (u ^ 3)⁻¹ + deriv g u - ℘'[L] w =
          (-2 + u ^ 3 * (deriv g u - ℘'[L] w)) / u ^ 3 := by
        rw [eq_div_iff hu3]; linear_combination -2 * inv_mul_cancel₀ hu3
      rw [hden_eq, hnum_eq]
      symm
      have h1ne : 2 * ((1 + u ^ 2 * (g u - ℘[L] w)) / u ^ 2) ≠ 0 :=
        mul_ne_zero two_ne_zero (div_ne_zero hbne hu2)
      have h2ne : 2 * (1 + u ^ 2 * (g u - ℘[L] w)) ≠ 0 := mul_ne_zero two_ne_zero hbne
      rw [mul_div_assoc', div_eq_div_iff h1ne h2ne, ← mul_div_assoc]
      rw [show u * (-2 + u ^ 3 * (deriv g u - ℘'[L] w)) / u ^ 3 *
            (2 * (1 + u ^ 2 * (g u - ℘[L] w))) =
          (-2 + u ^ 3 * (deriv g u - ℘'[L] w)) *
            (2 * (1 + u ^ 2 * (g u - ℘[L] w))) / u ^ 2 by
        rw [div_mul_eq_mul_div, div_eq_div_iff hu3 hu2]; ring]
      rw [show (-2 + u ^ 3 * (deriv g u - ℘'[L] w)) *
            (2 * ((1 + u ^ 2 * (g u - ℘[L] w)) / u ^ 2)) =
          (-2 + u ^ 3 * (deriv g u - ℘'[L] w)) *
            (2 * (1 + u ^ 2 * (g u - ℘[L] w))) / u ^ 2 by ring]
    have hslope_lim : Tendsto (fun u => (℘[L] (u + w) - ℘[L] w) / u) (𝓝[≠] 0) (𝓝 (℘'[L] w)) := by
      have hP : HasDerivAt ℘[L] (℘'[L] w) w := by
        rw [← congrFun L.deriv_weierstrassP w]
        exact (L.analyticOnNhd_weierstrassP w hw).differentiableAt.hasDerivAt
      have hadd_d : HasDerivAt (fun u : ℂ => u + w) 1 (0 : ℂ) :=
        (hasDerivAt_id (0 : ℂ)).add_const w
      have hc : HasDerivAt (fun u : ℂ => ℘[L] (u + w)) (℘'[L] w) (0 : ℂ) := by
        have h := HasDerivAt.comp (0 : ℂ) (by simpa using hP) hadd_d
        simpa [Function.comp_def] using h
      exact (hasDerivAt_iff_tendsto_slope.mp hc).congr fun u => by
        simp [slope_def_field, sub_zero, zero_add]
    have hP'uw_lim : Tendsto (fun u => ℘'[L] (u + w)) (𝓝[≠] 0) (𝓝 (℘'[L] w)) := by
      have h := (analyticAt_derivWeierstrassP_add L 0 w (by simpa using hw)).continuousAt.tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    have hcomb := hP'uw_lim.sub (((hzs_lim.const_mul 2).mul hslope_lim).add (tendsto_const_nhds (x := ℘'[L] w)))
    have hval : ℘'[L] w - (2 * -1 * ℘'[L] w + ℘'[L] w) = 2 * ℘'[L] w := by ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hnot_bad_0, self_mem_nhdsWithin] with u hu hu0
    have hu1 : u ∉ L.lattice := fun h => hu (Or.inl (Or.inl h))
    have hu2 : u - w ∉ L.lattice := fun h => hu (Or.inl (Or.inr h))
    have hu3 : u + w ∉ L.lattice := fun h => hu (Or.inr h)
    have hPne_u : ℘[L] u ≠ ℘[L] w := fun heq => by
      rcases (hbad_eq u).mp (Or.inr (Or.inr heq)) with h | h | h
      · exact hu1 h
      · exact hu2 h
      · exact hu3 h
    have hsu : 2 * s u * (℘[L] u - ℘[L] w) = ℘'[L] u - ℘'[L] w := by
      dsimp only [s]; field_simp [sub_ne_zero.mpr hPne_u]
    have hswap : 2 * s u * (℘[L] (u + w) - ℘[L] u) + ℘'[L] u =
        2 * s u * (℘[L] (u + w) - ℘[L] w) + ℘'[L] w := by
      linear_combination -hsu
    dsimp only [h2]
    rw [hswap]
    have hmul : 2 * (u * s u) * ((℘[L] (u + w) - ℘[L] w) / u) =
        2 * s u * (℘[L] (u + w) - ℘[L] w) := by
      rw [mul_assoc 2, mul_div_assoc',
        show u * s u * (℘[L] (u + w) - ℘[L] w) = u * (s u * (℘[L] (u + w) - ℘[L] w)) by ring,
        mul_div_cancel_left₀ _ hu0, ← mul_assoc]
    rw [hmul]
  have hh1_zero_near : ∀ᶠ u in 𝓝[≠] (0 : ℂ), h1 u = 0 := by
    have hh2_ne : ∀ᶠ u in 𝓝[≠] (0 : ℂ), h2 u ≠ 0 :=
      hh2_lim.eventually_ne (mul_ne_zero two_ne_zero hPw'_ne)
    filter_upwards [hnot_bad_0, hh2_ne] with u hu h2ne
    exact (mul_eq_zero.mp (hprod_zero u hu)).resolve_right h2ne
  have hbad_ct : bad.Countable := by
    have hL_ct : (L.lattice : Set ℂ).Countable := by
      have heq : (L.lattice : Set ℂ) = Set.range fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂ := by
        ext x; simp only [SetLike.mem_coe, PeriodPair.mem_lattice, Set.mem_range, Prod.exists, eq_comm]
      rw [heq]; exact Set.countable_range _
    refine (hL_ct.union ?_).union ?_
    · refine (hL_ct.image (· + w)).mono fun u hu => ?_
      exact ⟨u - w, hu, sub_add_cancel u w⟩
    · refine (hL_ct.image (· - w)).mono fun u hu => ?_
      exact ⟨u + w, hu, add_sub_cancel_right u w⟩
  have hconn : IsPreconnected badᶜ :=
    (hbad_ct.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hh1_an : AnalyticOnNhd ℂ h1 badᶜ := by
    intro u hu
    have hu1 : u ∉ L.lattice := fun h => hu (Or.inl (Or.inl h))
    have hu2 : u - w ∉ L.lattice := fun h => hu (Or.inl (Or.inr h))
    have hu3 : u + w ∉ L.lattice := fun h => hu (Or.inr h)
    have hPne_u : ℘[L] u ≠ ℘[L] w := fun heq => by
      rcases (hbad_eq u).mp (Or.inr (Or.inr heq)) with h | h | h
      · exact hu1 h
      · exact hu2 h
      · exact hu3 h
    have ha1 := analyticAt_derivWeierstrassP_add L u w hu3
    have ha2 := analyticAt_weierstrassP_add L u w hu3
    have ha3 := L.analyticOnNhd_weierstrassP u hu1
    have ha4 := L.analyticOnNhd_derivWeierstrassP u hu1
    have hsa : AnalyticAt ℂ s u :=
      (ha4.sub analyticAt_const).div (analyticAt_const.mul (ha3.sub analyticAt_const))
        (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hPne_u))
    exact ha1.add (((analyticAt_const.mul hsa).mul (ha2.sub ha3)).add ha4)
  obtain ⟨s_open, hs_0, hs_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hnot_bad_0.and hh1_zero_near)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs_0
  let u1 : ℂ := (ε / 2 : ℝ)
  have hu1_ne : u1 ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
  have hu1_ball : u1 ∈ Metric.ball 0 ε := by
    simp only [u1, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  have hu1_mem : u1 ∈ badᶜ := (hs_sub ⟨hball hu1_ball, hu1_ne⟩).1
  have hu1_ev : ∀ᶠ u in 𝓝 u1, h1 u = 0 := by
    filter_upwards [(Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hu1_ball, hu1_ne⟩] with u hu
    exact (hs_sub ⟨hball hu.1, hu.2⟩).2
  have hh1_z : h1 z = 0 :=
    hh1_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hu1_mem
      ((hu1_ev.filter_mono nhdsWithin_le_nhds).frequently) hz_not_bad
  dsimp only [h1] at hh1_z
  linear_combination hh1_z

end Part3d

/-! ## Part5 -/
section Part5

open Complex Filter Topology PeriodPair WeierstrassCurve
open scoped Real UpperHalfPlane


/-! ### Part 5: `kerAddEquivOfAddEquiv` and `deriv_derivWeierstrassP_eq_of_ne_zero` -/

/-- Any `AddEquiv` induces an `AddEquiv` on the `m`-torsion subgroups. -/
def kerAddEquivOfAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (m : ℕ) :
    (nsmulAddMonoidHom m : A →+ A).ker ≃+ (nsmulAddMonoidHom m : B →+ B).ker where
  toFun a := ⟨e a.1, by
    rw [AddMonoidHom.mem_ker]; change m • e a.1 = 0
    rw [← map_nsmul, show m • a.1 = 0 from a.2, map_zero]⟩
  invFun b := ⟨e.symm b.1, by
    rw [AddMonoidHom.mem_ker]; change m • e.symm b.1 = 0
    rw [← map_nsmul, show m • b.1 = 0 from b.2, map_zero]⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_add' a₁ a₂ := Subtype.ext (map_add e a₁.1 a₂.1)

/-- Second derivative of `℘` at any point where `℘' ≠ 0`:
`deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2`. -/
lemma deriv_derivWeierstrassP_eq_of_ne_zero (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice)
    (h0 : ℘'[L] z ≠ 0) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have hev : ∀ᶠ w in 𝓝 z, ℘'[L] w ^ 2 = 4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃ := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact L.derivWeierstrassP_sq w hw
  have hP' : HasDerivAt ℘'[L] (deriv ℘'[L] z) z :=
    (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  have hP : HasDerivAt ℘[L] (℘'[L] z) z := by
    rw [← congrFun L.deriv_weierstrassP z]
    exact (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  have hL : HasDerivAt (fun w => ℘'[L] w ^ 2) (2 * ℘'[L] z * deriv ℘'[L] z) z := by
    have h := hP'.pow 2
    change HasDerivAt (fun w => ℘'[L] w ^ 2) (2 * ℘'[L] z ^ 1 * deriv ℘'[L] z) z at h
    exact h.congr_deriv (by ring)
  have hR : HasDerivAt (fun w => 4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃)
      (4 * (3 * ℘[L] z ^ 2 * ℘'[L] z) - L.g₂ * ℘'[L] z) z :=
    (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃ |>.congr_deriv (by ring)
  have heq : 2 * ℘'[L] z * deriv ℘'[L] z = 4 * (3 * ℘[L] z ^ 2 * ℘'[L] z) - L.g₂ * ℘'[L] z := by
    rw [← hL.deriv, Filter.EventuallyEq.deriv_eq hev, hR.deriv]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero h0)
  linear_combination heq

end Part5

/-! ## Part3e -/
section Part3e

open Complex Filter Topology PeriodPair WeierstrassCurve
open scoped Real UpperHalfPlane

/-! ### Part 3e: Parallelogram shift, `℘` divisor count = 2, bijection, and `weierstrassEquiv` -/

-- Note: appended inside `namespace LangTrotterH1` in the final single file.

private lemma coord_eq_of_parallelogram (τ : ℍ) (z₀ : ℂ) {s1 t1 s2 t2 : ℝ}
    (heq : z₀ + (s1 : ℂ) + (t1 : ℂ) * τ = z₀ + (s2 : ℂ) + (t2 : ℂ) * τ) :
    s1 = s2 ∧ t1 = t2 := by
  have him := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at him
  have ht : t1 = t2 := mul_right_cancel₀ (show (τ : ℂ).im ≠ 0 from τ.2.ne') (by linarith)
  have hre := congrArg Complex.re heq
  simp only [ht, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hre
  exact ⟨by linarith, ht⟩

/-- Unique representative modulo `(periodPairOfUpperHalf τ).lattice` in the half-open
parallelogram `z₀ + [0, 1) + [0, 1)τ`. -/
lemma exists_unique_rep_parallelogram (τ : ℍ) (z₀ z : ℂ) :
    ∃! w : ℂ, (w - z ∈ (periodPairOfUpperHalf τ).lattice) ∧
      ∃ s t : ℝ, 0 ≤ s ∧ s < 1 ∧ 0 ≤ t ∧ t < 1 ∧ w = z₀ + s + t * τ := by
  let t0 : ℝ := (z - z₀).im / τ.im
  let s0 : ℝ := (z - z₀).re - t0 * (τ : ℂ).re
  have hdecomp : z = z₀ + s0 + t0 * τ := by
    apply Complex.ext
    · simp only [s0, t0, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re]; ring
    · simp only [s0, t0, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        UpperHalfPlane.coe_im, Complex.sub_im]
      field_simp [τ.2.ne']
      ring
  let m : ℤ := ⌊s0⌋
  let n : ℤ := ⌊t0⌋
  let w : ℂ := z₀ + ((s0 - m : ℝ) : ℂ) + ((t0 - n : ℝ) : ℂ) * τ
  refine ⟨w, ⟨?_, s0 - m, t0 - n, sub_nonneg.mpr (Int.floor_le s0),
      by linarith [Int.lt_floor_add_one s0],
      sub_nonneg.mpr (Int.floor_le t0),
      by linarith [Int.lt_floor_add_one t0], rfl⟩, ?_⟩
  · rw [PeriodPair.mem_lattice]
    refine ⟨-m, -n, ?_⟩
    simp only [periodPairOfUpperHalf, w, Int.cast_neg, mul_one]
    push_cast
    linear_combination hdecomp
  · rintro w' ⟨hw'_lat, s', t', hs'0, hs'1, ht'0, ht'1, rfl⟩
    have hdiff : (z₀ + (s' : ℂ) + (t' : ℂ) * τ) - w ∈ (periodPairOfUpperHalf τ).lattice := by
      have h1 : (z₀ + (s' : ℂ) + (t' : ℂ) * τ - z) - (w - z) =
          (z₀ + (s' : ℂ) + (t' : ℂ) * τ) - w := by ring
      rw [← h1]
      exact sub_mem hw'_lat (by
        rw [PeriodPair.mem_lattice]
        exact ⟨-m, -n, by
          simp only [periodPairOfUpperHalf, w, Int.cast_neg, mul_one]
          push_cast; linear_combination hdecomp⟩)
    rw [PeriodPair.mem_lattice] at hdiff
    obtain ⟨a, b, hab⟩ := hdiff
    have him := congrArg Complex.im hab
    simp only [periodPairOfUpperHalf, w, mul_one, Complex.mul_im, Complex.add_im, Complex.sub_im,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, zero_add] at him
    have hb_eq : (b : ℝ) = t' - (t0 - n) :=
      mul_right_cancel₀ (show (τ : ℂ).im ≠ 0 from τ.2.ne') (by linarith)
    have hb0 : b = 0 := by
      have hlt1 : (-1 : ℝ) < (b : ℝ) := by linarith [Int.lt_floor_add_one t0]
      have hlt2 : (b : ℝ) < 1 := by linarith [Int.floor_le t0]
      have : (-1 : ℤ) < b := by exact_mod_cast hlt1
      have : b < (1 : ℤ) := by exact_mod_cast hlt2
      omega
    have hre := congrArg Complex.re hab
    simp only [periodPairOfUpperHalf, hb0, w, Int.cast_zero, zero_mul, add_zero, mul_one,
      Complex.intCast_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hre
    have ht_zero : t' - (t0 - n) = 0 := by rw [← hb_eq, hb0]; simp
    have htr : t' * (τ : ℂ).re = (t0 - n) * (τ : ℂ).re := by linarith [congrArg (· * (τ : ℂ).re) ht_zero]
    have ha_eq : (a : ℝ) = s' - (s0 - m) := by linarith
    have ha0 : a = 0 := by
      have hlt1 : (-1 : ℝ) < (a : ℝ) := by linarith [Int.lt_floor_add_one s0]
      have hlt2 : (a : ℝ) < 1 := by linarith [Int.floor_le s0]
      have : (-1 : ℤ) < a := by exact_mod_cast hlt1
      have : a < (1 : ℤ) := by exact_mod_cast hlt2
      omega
    have hs_eq : s' = s0 - m := by rw [ha0] at ha_eq; push_cast at ha_eq; linarith
    have ht_eq : t' = t0 - n := by linarith
    simp [w, hs_eq, ht_eq]

/-- Choose a parallelogram origin `z₀` whose boundary avoids `F + Λ` for any finite set `F`. -/
lemma exists_shift_avoiding_finite (τ : ℍ) (F : Finset ℂ) :
    ∃ z₀ : ℂ, ∀ u ∈ bdryParallelogram τ z₀,
      ∀ l ∈ (periodPairOfUpperHalf τ).lattice, u - l ∉ F := by
  let cT (z : ℂ) : ℝ := z.im / τ.im
  let cS (z : ℂ) : ℝ := z.re - cT z * (τ : ℂ).re
  let badS : Set ℝ := ⋃ x ∈ (F : Set ℂ), Set.range (fun k : ℤ => cS x + (k : ℝ))
  let badT : Set ℝ := ⋃ x ∈ (F : Set ℂ), Set.range (fun k : ℤ => cT x + (k : ℝ))
  have hbadS : badS.Countable :=
    F.countable_toSet.biUnion fun _ _ => Set.countable_range _
  have hbadT : badT.Countable :=
    F.countable_toSet.biUnion fun _ _ => Set.countable_range _
  have hunct : ¬ (Set.univ : Set ℝ).Countable := Cardinal.not_countable_real
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ ∉ badS := by
    by_contra h; push Not at h
    exact hunct (hbadS.mono fun r _ => h r)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ ∉ badT := by
    by_contra h; push Not at h
    exact hunct (hbadT.mono fun r _ => h r)
  refine ⟨(s₀ : ℂ) + (t₀ : ℂ) * τ, ?_⟩
  intro u hu l hl hxF
  obtain ⟨⟨s, t, hs0, hs1, ht0, ht1, rfl⟩, hnot_open⟩ := hu
  rw [PeriodPair.mem_lattice] at hl
  obtain ⟨a, b, hab⟩ := hl
  have hct_eq : cT (((s₀ : ℂ) + (t₀ : ℂ) * τ) + s + t * τ - l) = t₀ + t - b := by
    dsimp only [cT]
    rw [← hab]
    simp only [periodPairOfUpperHalf, mul_one, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_im, zero_mul, add_zero, zero_add]
    field_simp [τ.2.ne']
  have hcs_eq : cS (((s₀ : ℂ) + (t₀ : ℂ) * τ) + s + t * τ - l) = s₀ + s - a := by
    dsimp only [cS]
    rw [hct_eq, ← hab]
    simp only [periodPairOfUpperHalf, mul_one, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      mul_zero, sub_zero]
    ring
  by_cases hs_edge : s = 0 ∨ s = 1
  · apply hs₀
    refine Set.mem_biUnion hxF ?_
    rcases hs_edge with rfl | rfl
    · exact ⟨a, by rw [hcs_eq]; ring⟩
    · exact ⟨a - 1, by rw [hcs_eq]; push_cast; ring⟩
  · push Not at hs_edge
    have ht_edge : t = 0 ∨ t = 1 := by
      by_contra ht_not; push Not at ht_not
      exact hnot_open ⟨s, t, lt_of_le_of_ne hs0 (Ne.symm hs_edge.1),
        lt_of_le_of_ne hs1 hs_edge.2, lt_of_le_of_ne ht0 (Ne.symm ht_not.1),
        lt_of_le_of_ne ht1 ht_not.2, rfl⟩
    apply ht₀
    refine Set.mem_biUnion hxF ?_
    rcases ht_edge with rfl | rfl
    · exact ⟨b, by rw [hct_eq]; ring⟩
    · exact ⟨b - 1, by rw [hct_eq]; push_cast; ring⟩

/-- Every lattice point is a pole of order `-2` for `℘[L] · - a`. -/
lemma meromorphicOrderAt_weierstrassP_sub_lattice (L : PeriodPair) (a : ℂ) {l₀ : ℂ}
    (hl₀ : l₀ ∈ L.lattice) :
    meromorphicOrderAt (fun z => ℘[L] z - a) l₀ = (-2 : ℤ) := by
  have h1 : meromorphicOrderAt ℘[L] l₀ = (-2 : ℤ) := by
    simpa using L.order_weierstrassP l₀ hl₀
  have h2 : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun _ : ℂ => -a) l₀ :=
    (analyticAt_const (v := -a) (x := l₀)).meromorphicOrderAt_nonneg
  have hlt : meromorphicOrderAt ℘[L] l₀ < meromorphicOrderAt (fun _ : ℂ => -a) l₀ := by
    rw [h1]
    exact lt_of_lt_of_le (by decide : ((-2 : ℤ) : WithTop ℤ) < (0 : WithTop ℤ)) h2
  have hadd := meromorphicOrderAt_add_eq_left_of_lt
    (analyticAt_const (v := -a) (x := l₀)).meromorphicAt hlt
  rw [show (fun z => ℘[L] z - a) = ℘[L] + fun _ => -a from by ext z; simp [sub_eq_add_neg]]
  rw [hadd, h1]

/-- `℘[L] · - a` does not vanish identically near any point. -/
lemma meromorphicOrderAt_weierstrassP_sub_ne_top (L : PeriodPair) (a z : ℂ) :
    meromorphicOrderAt (fun u => ℘[L] u - a) z ≠ ⊤ := by
  let f : ℂ → ℂ := fun u => ℘[L] u - a
  intro htop
  have hzero_ev : f =ᶠ[𝓝[≠] z] 0 := meromorphicOrderAt_eq_top_iff.mp htop
  have hL_ct : (L.lattice : Set ℂ).Countable := by
    have heq : (L.lattice : Set ℂ) =
        Set.range fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂ := by
      ext x; simp only [SetLike.mem_coe, PeriodPair.mem_lattice, Set.mem_range, Prod.exists, eq_comm]
    rw [heq]; exact Set.countable_range _
  have hconn : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
    (hL_ct.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hf_an : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ := fun u hu =>
    (L.analyticOnNhd_weierstrassP u hu).sub analyticAt_const
  have hne_L : ∀ᶠ u in 𝓝[≠] z, u ∉ L.lattice := by
    by_cases hz : z ∈ L.lattice
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z),
        self_mem_nhdsWithin] with u hu huz hmem
      exact hu ⟨hmem, huz⟩
    · exact mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hev_both : ∀ᶠ u in 𝓝[≠] z, u ∉ L.lattice ∧ f u = 0 :=
    hne_L.and hzero_ev
  obtain ⟨s, hs_z, hs_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev_both
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs_z
  let z1 : ℂ := z + (ε / 2 : ℝ)
  have hz1_ne : z1 ≠ z := by
    intro h; have := congrArg Complex.re h
    simp [z1] at this; linarith
  have hz1_ball : z1 ∈ Metric.ball z ε := by
    simp only [z1, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have hz1_mem : z1 ∈ (L.lattice : Set ℂ)ᶜ := (hs_sub ⟨hball hz1_ball, hz1_ne⟩).1
  have hz1_ev : ∀ᶠ u in 𝓝 z1, f u = 0 := by
    filter_upwards [(Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz1_ball, hz1_ne⟩]
      with u hu
    exact (hs_sub ⟨hball hu.1, hu.2⟩).2
  have hf_zero_compl : ∀ u ∉ L.lattice, f u = 0 := fun u hu =>
    hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hz1_mem
      (hz1_ev.filter_mono nhdsWithin_le_nhds).frequently hu
  have h0_top : meromorphicOrderAt f 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with u hu hu0
    exact hf_zero_compl u (fun hm => hu ⟨hm, hu0⟩)
  rw [meromorphicOrderAt_weierstrassP_sub_lattice L a (zero_mem _)] at h0_top
  exact WithTop.coe_ne_top h0_top

/-- Periodicity of `MeromorphicOn.divisor` for periodic functions. -/
private lemma divisor_add_period {f : ℂ → ℂ} (hf : Meromorphic f) {c : ℂ}
    (hc : ∀ z, f (z + c) = f z) (z : ℂ) :
    MeromorphicOn.divisor f Set.univ (z + c) = MeromorphicOn.divisor f Set.univ z := by
  simp only [MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ _)]
  congr 1
  have h := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (x := z) (c := c) (f := f)
  simpa [Function.comp_def, show (fun x => f (x + c)) = f from funext hc] using h.symm

/-- Periodicity of `MeromorphicOn.divisor` under any lattice element. -/
private lemma divisor_add_lattice (τ : ℍ) {f : ℂ → ℂ} (hf : Meromorphic f)
    (h1 : ∀ z, f (z + 1) = f z) (h2 : ∀ z, f (z + τ) = f z)
    (z : ℂ) {l : ℂ} (hl : l ∈ (periodPairOfUpperHalf τ).lattice) :
    MeromorphicOn.divisor f Set.univ (z + l) = MeromorphicOn.divisor f Set.univ z := by
  have h1m : ∀ (k : ℤ) (w : ℂ),
      MeromorphicOn.divisor f Set.univ (w + (k : ℂ)) = MeromorphicOn.divisor f Set.univ w := by
    intro k
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      have hstep := divisor_add_period hf h1 (w + (n : ℂ))
      rw [show w + ((n : ℤ) + 1 : ℤ) = (w + (n : ℂ)) + 1 by push_cast; ring, hstep]
      simpa using ih w
    | pred n ih =>
      intro w
      have hstep := divisor_add_period hf h1 (w - (n : ℂ) - 1)
      rw [show w - (n : ℂ) - 1 + 1 = w - (n : ℂ) by ring] at hstep
      rw [show w + ((-(n : ℤ) - 1 : ℤ) : ℂ) = w - (n : ℂ) - 1 by push_cast; ring, ← hstep]
      simpa [sub_eq_add_neg] using ih w
  have h2m : ∀ (k : ℤ) (w : ℂ),
      MeromorphicOn.divisor f Set.univ (w + (k : ℂ) * τ) = MeromorphicOn.divisor f Set.univ w := by
    intro k
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      have hstep := divisor_add_period hf h2 (w + (n : ℂ) * τ)
      rw [show w + ((n : ℤ) + 1 : ℤ) * (τ : ℂ) = (w + (n : ℂ) * τ) + τ by push_cast; ring, hstep]
      simpa using ih w
    | pred n ih =>
      intro w
      have hstep := divisor_add_period hf h2 (w - (n : ℂ) * τ - τ)
      rw [show w - (n : ℂ) * τ - τ + τ = w - (n : ℂ) * τ by ring] at hstep
      rw [show w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (τ : ℂ) = w - (n : ℂ) * τ - τ by push_cast; ring, ← hstep]
      simpa [sub_eq_add_neg, neg_mul] using ih w
  rw [PeriodPair.mem_lattice] at hl
  obtain ⟨a, b, hab⟩ := hl
  rw [← hab]
  simp only [periodPairOfUpperHalf, mul_one]
  rw [show z + ((a : ℂ) + (b : ℂ) * τ) = (z + (b : ℂ) * τ) + (a : ℂ) by ring, h1m, h2m]

/-- Helper: `divisor f Set.univ u ≥ 0` when `f` is analytic at `u`. -/
private lemma divisor_nonneg_of_analyticAt {f : ℂ → ℂ} (hf : Meromorphic f) {u : ℂ}
    (han : AnalyticAt ℂ f u) :
    0 ≤ MeromorphicOn.divisor f Set.univ u := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ u)]
  have hge : (0 : WithTop ℤ) ≤ meromorphicOrderAt f u := han.meromorphicOrderAt_nonneg
  cases h : meromorphicOrderAt f u with
  | top => simp
  | coe n =>
    rw [h] at hge
    simp only [WithTop.untop₀_coe]
    exact_mod_cast hge

/-- For `L := periodPairOfUpperHalf τ` and any `a : ℂ`, the sum of multiplicities of zeros of
`℘[L] · - a` in a fundamental parallelogram avoiding poles/zeros on its boundary is exactly `2`. -/
private lemma weierstrassP_sum_orders' (τ : ℍ) (a : ℂ) :
    let L := periodPairOfUpperHalf τ
    let f : ℂ → ℂ := fun z => ℘[L] z - a
    ∃ (z₀ : ℂ) (S : Finset ℂ),
      (∀ u ∈ S, u ∈ openParallelogram τ z₀ ∧ u ∉ L.lattice ∧ f u = 0 ∧
        0 < MeromorphicOn.divisor f Set.univ u) ∧
      (∀ u ∈ openParallelogram τ z₀, u ∉ L.lattice → f u = 0 → u ∈ S) ∧
      (∀ u ∈ bdryParallelogram τ z₀, ℘[L] u ≠ a) ∧
      ∑ u ∈ S, MeromorphicOn.divisor f Set.univ u = 2 := by
  classical
  let L := periodPairOfUpperHalf τ
  let f : ℂ → ℂ := fun z => ℘[L] z - a
  have hf_mer : Meromorphic f := fun x =>
    (L.meromorphic_weierstrassP x).sub (analyticAt_const (v := a) (x := x)).meromorphicAt
  have hf_nt : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := meromorphicOrderAt_weierstrassP_sub_ne_top L a
  have h1 : ∀ z, f (z + 1) = f z := fun z => by
    simp only [f]
    have hmem : (1 : ℂ) ∈ L.lattice := by
      rw [PeriodPair.mem_lattice]; exact ⟨1, 0, by simp [L, periodPairOfUpperHalf]⟩
    rw [L.weierstrassP_add_coe z ⟨1, hmem⟩]
  have h2 : ∀ z, f (z + τ) = f z := fun z => by
    simp only [f]
    have hmem : (τ : ℂ) ∈ L.lattice := by
      rw [PeriodPair.mem_lattice]; exact ⟨0, 1, by simp [L, periodPairOfUpperHalf]⟩
    rw [L.weierstrassP_add_coe z ⟨τ, hmem⟩]
  have hcp_compact : IsCompact (closedParallelogram τ 0) := by
    have heq : closedParallelogram τ 0 = (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * τ) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext z; simp only [closedParallelogram, zero_add, Set.mem_ofPred_eq, Set.mem_image,
        Set.mem_prod, Set.mem_Icc, Prod.exists]
      exact ⟨fun ⟨s, t, hs0, hs1, ht0, ht1, hz⟩ => ⟨s, t, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, hz.symm⟩,
        fun ⟨s, t, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, hz⟩ => ⟨s, t, hs0, hs1, ht0, ht1, hz.symm⟩⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hfin_supp : (Function.support (MeromorphicOn.divisor f (closedParallelogram τ 0))).Finite :=
    MeromorphicOn.divisor_support_finite_of_subset hf_mer.meromorphicOn hcp_compact (Set.Subset.refl _)
  let F : Finset ℂ := insert 0 hfin_supp.toFinset
  obtain ⟨z₀, hz₀⟩ := exists_shift_avoiding_finite τ F
  have hbdry : ∀ u ∈ bdryParallelogram τ z₀, AnalyticAt ℂ f u ∧ f u ≠ 0 := by
    intro u hu
    obtain ⟨w, ⟨hw_diff, s, t, hs0, hs1, ht0, ht1, hw_eq⟩, _⟩ :=
      exists_unique_rep_parallelogram τ 0 u
    have hw_cp : w ∈ closedParallelogram τ 0 :=
      ⟨s, t, hs0, hs1.le, ht0, ht1.le, by simpa using hw_eq⟩
    have hw_not_F : w ∉ F := by
      have h := hz₀ u hu (u - w) (by
        have := neg_mem hw_diff; simpa [neg_sub] using this)
      simpa [sub_sub_cancel] using h
    have hw_ne0 : w ≠ 0 := fun h0 => hw_not_F (by simp [F, h0])
    have hw_not_L : w ∉ L.lattice := by
      intro hL
      have := exists_unique_rep_parallelogram τ 0 w
      have h0_rep : (0 - w ∈ L.lattice) ∧
          ∃ s' t' : ℝ, 0 ≤ s' ∧ s' < 1 ∧ 0 ≤ t' ∧ t' < 1 ∧ (0 : ℂ) = 0 + s' + t' * τ :=
        ⟨by simpa using neg_mem hL, 0, 0, le_rfl, one_pos, le_rfl, one_pos, by simp⟩
      have hw_rep : (w - w ∈ L.lattice) ∧
          ∃ s' t' : ℝ, 0 ≤ s' ∧ s' < 1 ∧ 0 ≤ t' ∧ t' < 1 ∧ w = 0 + s' + t' * τ :=
        ⟨by simp [zero_mem], s, t, hs0, hs1, ht0, ht1, hw_eq⟩
      exact hw_ne0 (this.unique hw_rep h0_rep)
    have hu_not_L : u ∉ L.lattice := fun huL =>
      hw_not_L (by simpa [sub_add_cancel] using add_mem huL hw_diff)
    have hw_an : AnalyticAt ℂ f w := (L.analyticOnNhd_weierstrassP w hw_not_L).sub analyticAt_const
    have hdiv_w0 : MeromorphicOn.divisor f (closedParallelogram τ 0) w = 0 := by
      by_contra hne
      exact hw_not_F (Finset.mem_insert_of_mem (hfin_supp.mem_toFinset.mpr hne))
    have hfw_ne : f w ≠ 0 := by
      intro h0
      rw [MeromorphicOn.divisor_apply hf_mer.meromorphicOn hw_cp, hw_an.meromorphicOrderAt_eq] at hdiv_w0
      have hord_ne : analyticOrderAt f w ≠ 0 := by
        rw [ne_eq, hw_an.analyticOrderAt_eq_zero]; exact not_not.mpr h0
      cases hord : analyticOrderAt f w with
      | top => exact hf_nt w (by rw [hw_an.meromorphicOrderAt_eq, hord]; rfl)
      | coe n =>
        rw [hord] at hdiv_w0
        change ((n : ℤ)) = 0 at hdiv_w0
        exact hord_ne (by rw [hord, show n = 0 by exact_mod_cast hdiv_w0]; rfl)
    have hfu_eq : f u = f w := by
      have := L.weierstrassP_add_coe w ⟨u - w, by simpa [neg_sub] using neg_mem hw_diff⟩
      dsimp only [f]; simpa [add_sub_cancel] using congrArg (· - a) this
    exact ⟨(L.analyticOnNhd_weierstrassP u hu_not_L).sub analyticAt_const, by rwa [hfu_eq]⟩
  obtain ⟨S0, hS0_in, hS0_all, hS0_sum⟩ := elliptic_sum_order_eq_zero τ z₀ hf_mer hf_nt h1 h2 hbdry
  obtain ⟨l₀, ⟨hl₀_lat, s0, t0, hs0, hs1, ht0, ht1, hl₀_eq⟩, hl₀_uniq⟩ :=
    exists_unique_rep_parallelogram τ z₀ 0
  simp only [sub_zero] at hl₀_lat
  have hl₀_open : l₀ ∈ openParallelogram τ z₀ := by
    have hnot_b : l₀ ∉ bdryParallelogram τ z₀ := by
      intro hb; have := hz₀ l₀ hb l₀ hl₀_lat; simp [F] at this
    refine ⟨s0, t0, ?_, hs1, ?_, ht1, hl₀_eq⟩
    · refine lt_of_le_of_ne hs0 fun h => hnot_b ⟨⟨s0, t0, hs0, hs1.le, ht0, ht1.le, hl₀_eq⟩, ?_⟩
      rintro ⟨s', t', hs'0, _, _, _, heq⟩
      have := (coord_eq_of_parallelogram τ z₀ (hl₀_eq.symm.trans heq)).1
      linarith
    · refine lt_of_le_of_ne ht0 fun h => hnot_b ⟨⟨s0, t0, hs0, hs1.le, ht0, ht1.le, hl₀_eq⟩, ?_⟩
      rintro ⟨s', t', _, _, ht'0, _, heq⟩
      have := (coord_eq_of_parallelogram τ z₀ (hl₀_eq.symm.trans heq)).2
      linarith
  have hl₀_div : MeromorphicOn.divisor f Set.univ l₀ = -2 := by
    rw [MeromorphicOn.divisor_apply hf_mer.meromorphicOn (Set.mem_univ l₀),
      meromorphicOrderAt_weierstrassP_sub_lattice L a hl₀_lat]; simp
  have hl₀_mem : l₀ ∈ S0 := hS0_all l₀ hl₀_open (by rw [hl₀_div]; decide)
  let S : Finset ℂ := S0.erase l₀
  have hS_not_L : ∀ u ∈ S, u ∉ L.lattice := by
    intro u hu huL
    obtain ⟨s, t, hs0', hs1', ht0', ht1', rfl⟩ := hS0_in u (Finset.mem_of_mem_erase hu)
    exact (Finset.ne_of_mem_erase hu)
      (hl₀_uniq _ ⟨by simpa using huL, s, t, hs0'.le, hs1', ht0'.le, ht1', rfl⟩)
  have hdiv_pos : ∀ u ∉ L.lattice, f u = 0 → 0 < MeromorphicOn.divisor f Set.univ u := by
    intro u huL hfu
    have han : AnalyticAt ℂ f u := (L.analyticOnNhd_weierstrassP u huL).sub analyticAt_const
    rw [MeromorphicOn.divisor_apply hf_mer.meromorphicOn (Set.mem_univ u), han.meromorphicOrderAt_eq]
    have hord_ne : analyticOrderAt f u ≠ 0 := by
      rw [ne_eq, han.analyticOrderAt_eq_zero]; exact not_not.mpr hfu
    cases hord : analyticOrderAt f u with
    | top => exfalso; apply hf_nt u; rw [han.meromorphicOrderAt_eq, hord]; rfl
    | coe n =>
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => hord_ne (by rw [hord, h0]; rfl)
      change (0 : ℤ) < (n : ℤ)
      exact_mod_cast hn
  refine ⟨z₀, S.filter fun u => 0 < MeromorphicOn.divisor f Set.univ u, ?_, ?_,
    fun u hu => sub_ne_zero.mp (hbdry u hu).2, ?_⟩
  · intro u hu
    obtain ⟨huS, hpos⟩ := Finset.mem_filter.mp hu
    have huL := hS_not_L u huS
    have han : AnalyticAt ℂ f u := (L.analyticOnNhd_weierstrassP u huL).sub analyticAt_const
    refine ⟨hS0_in u (Finset.mem_of_mem_erase huS), huL, ?_, hpos⟩
    by_contra hne
    rw [MeromorphicOn.divisor_apply hf_mer.meromorphicOn (Set.mem_univ u),
      han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne] at hpos
    simp at hpos
  · intro u hu_in huL hfu
    have hpos := hdiv_pos u huL hfu
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨fun h => huL (h ▸ hl₀_lat), hS0_all u hu_in hpos.ne'⟩, hpos⟩
  · have hsum_filt : ∑ u ∈ S.filter (fun u => 0 < MeromorphicOn.divisor f Set.univ u),
        MeromorphicOn.divisor f Set.univ u = ∑ u ∈ S, MeromorphicOn.divisor f Set.univ u := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u huS hnot => ?_
      have hle : MeromorphicOn.divisor f Set.univ u ≤ 0 := by
        simpa [Finset.mem_filter, huS] using hnot
      have hge := divisor_nonneg_of_analyticAt hf_mer
        ((L.analyticOnNhd_weierstrassP u (hS_not_L u huS)).sub analyticAt_const)
      omega
    rw [hsum_filt]
    have hsplit := Finset.add_sum_erase S0 (fun u => MeromorphicOn.divisor f Set.univ u) hl₀_mem
    rw [hl₀_div, hS0_sum] at hsplit
    change ∑ u ∈ S0.erase l₀, MeromorphicOn.divisor f Set.univ u = 2
    omega

/-- Helper: if `f` is analytic at `u` with `f u = 0`, `deriv f u = 0`, and `order ≠ ⊤`,
then `2 ≤ divisor f Set.univ u`. -/
private lemma two_le_divisor_of_deriv_eq_zero {f : ℂ → ℂ} (hf : Meromorphic f) {u : ℂ}
    (han : AnalyticAt ℂ f u) (hfu : f u = 0) (hd : deriv f u = 0)
    (hnt : meromorphicOrderAt f u ≠ ⊤) :
    2 ≤ MeromorphicOn.divisor f Set.univ u := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ u), han.meromorphicOrderAt_eq]
  have hdslope_an : AnalyticAt ℂ (dslope f u) u :=
    let ⟨_, hp⟩ := han; ⟨_, HasFPowerSeriesAt.has_fpower_series_dslope_fslope hp⟩
  have hdslope_0 : dslope f u u = 0 := by rw [dslope_same, hd]
  have hmul : f = (fun z : ℂ => z - u) * dslope f u := by
    ext z
    have h := sub_smul_dslope f u z
    rw [hfu, sub_zero, smul_eq_mul] at h
    exact h.symm
  have hge2 : (2 : ℕ∞) ≤ analyticOrderAt f u := by
    rw [hmul, analyticOrderAt_mul (f := fun z : ℂ => z - u) (g := dslope f u)
      (analyticAt_id.sub analyticAt_const) hdslope_an]
    have ho1 : (1 : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => z - u) u :=
      Order.one_le_iff_ne_zero.mpr
        ((analyticAt_id.sub analyticAt_const).analyticOrderAt_eq_zero.not.mpr
          (not_not.mpr (sub_self u)))
    have ho2 : (1 : ℕ∞) ≤ analyticOrderAt (dslope f u) u :=
      Order.one_le_iff_ne_zero.mpr (hdslope_an.analyticOrderAt_eq_zero.not.mpr (not_not.mpr hdslope_0))
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ analyticOrderAt (fun z => z - u) u + analyticOrderAt (dslope f u) u :=
        add_le_add ho1 ho2
  cases hord : analyticOrderAt f u with
  | top => exfalso; apply hnt; rw [han.meromorphicOrderAt_eq, hord]; rfl
  | coe n =>
    rw [hord] at hge2
    have hn : 2 ≤ n := by exact_mod_cast hge2
    change (2 : ℤ) ≤ (n : ℤ)
    exact_mod_cast hn

/-- Helper: representative of `z` in `openParallelogram τ z₀` when `z` is a zero of `℘[L] · - a`. -/
private lemma rep_in_openParallelogram_of_mem_S {τ : ℍ} {a z₀ : ℂ} {S : Finset ℂ}
    (hS_all : ∀ u ∈ openParallelogram τ z₀, u ∉ (periodPairOfUpperHalf τ).lattice →
      ℘[periodPairOfUpperHalf τ] u - a = 0 → u ∈ S)
    {z : ℂ} (hz : z ∉ (periodPairOfUpperHalf τ).lattice) (hPz : ℘[periodPairOfUpperHalf τ] z = a)
    (havoid : ∀ u ∈ bdryParallelogram τ z₀, ℘[periodPairOfUpperHalf τ] u ≠ a) :
    ∃ w ∈ S, w - z ∈ (periodPairOfUpperHalf τ).lattice := by
  let L := periodPairOfUpperHalf τ
  obtain ⟨w, ⟨hw_diff, s, t, hs0, hs1, ht0, ht1, hw_eq⟩, _⟩ :=
    exists_unique_rep_parallelogram τ z₀ z
  have hw_not_L : w ∉ L.lattice := fun hwL =>
    hz (by simpa [sub_sub_cancel] using sub_mem hwL hw_diff)
  have hPw : ℘[L] w = a := by
    have h := L.weierstrassP_add_coe z ⟨w - z, hw_diff⟩
    rw [show z + (w - z) = w by ring, hPz] at h
    exact h
  have hw_open : w ∈ openParallelogram τ z₀ := by
    have hnot_b : w ∉ bdryParallelogram τ z₀ := fun hb => havoid w hb hPw
    refine ⟨s, t, ?_, hs1, ?_, ht1, hw_eq⟩
    · refine lt_of_le_of_ne hs0 fun h => hnot_b ⟨⟨s, t, hs0, hs1.le, ht0, ht1.le, hw_eq⟩, ?_⟩
      rintro ⟨s', t', hs'0, _, _, _, heq⟩
      linarith [(coord_eq_of_parallelogram τ z₀ (hw_eq.symm.trans heq)).1]
    · refine lt_of_le_of_ne ht0 fun h => hnot_b ⟨⟨s, t, hs0, hs1.le, ht0, ht1.le, hw_eq⟩, ?_⟩
      rintro ⟨s', t', _, _, ht'0, _, heq⟩
      linarith [(coord_eq_of_parallelogram τ z₀ (hw_eq.symm.trans heq)).2]
  exact ⟨w, hS_all w hw_open hw_not_L (sub_eq_zero.mpr hPw), hw_diff⟩

/-- Surjectivity of `℘[L]` onto `ℂ`. -/
lemma weierstrassP_surj (τ : ℍ) (a : ℂ) :
    let L := periodPairOfUpperHalf τ
    ∃ z ∉ L.lattice, ℘[L] z = a := by
  obtain ⟨_, S, hS_in, _, _, hS_sum⟩ := weierstrassP_sum_orders' τ a
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hS_sum
    norm_num at hS_sum
  obtain ⟨z, hz⟩ := hne
  obtain ⟨_, hzL, hfz, _⟩ := hS_in z hz
  exact ⟨z, hzL, sub_eq_zero.mp hfz⟩

/-- `℘'[L] z = 0 ↔ 2 * z ∈ L.lattice` for `z ∉ L.lattice`. -/
lemma derivWeierstrassP_eq_zero_iff (τ : ℍ) {z : ℂ} (hz : z ∉ (periodPairOfUpperHalf τ).lattice) :
    ℘'[periodPairOfUpperHalf τ] z = 0 ↔ 2 * z ∈ (periodPairOfUpperHalf τ).lattice := by
  let L := periodPairOfUpperHalf τ
  constructor
  · intro h0
    by_contra h2z
    set a := ℘[L] z
    let f : ℂ → ℂ := fun u => ℘[L] u - a
    have hf_mer : Meromorphic f := fun x =>
      (L.meromorphic_weierstrassP x).sub (analyticAt_const (v := a) (x := x)).meromorphicAt
    have h1 : ∀ u, f (u + 1) = f u := fun u => by
      simp only [f]
      rw [L.weierstrassP_add_coe u ⟨1, by rw [PeriodPair.mem_lattice]; exact ⟨1, 0, by simp [L, periodPairOfUpperHalf]⟩⟩]
    have h2 : ∀ u, f (u + τ) = f u := fun u => by
      simp only [f]
      rw [L.weierstrassP_add_coe u ⟨τ, by rw [PeriodPair.mem_lattice]; exact ⟨0, 1, by simp [L, periodPairOfUpperHalf]⟩⟩]
    obtain ⟨z₀, S, hS_in, hS_all, havoid, hS_sum⟩ := weierstrassP_sum_orders' τ a
    obtain ⟨w1, hw1_S, hw1_diff⟩ := rep_in_openParallelogram_of_mem_S hS_all hz rfl havoid
    have hnz : -z ∉ L.lattice := by rwa [neg_mem_iff]
    obtain ⟨w2, hw2_S, hw2_diff⟩ :=
      rep_in_openParallelogram_of_mem_S hS_all hnz (L.weierstrassP_neg z) havoid
    have hne : w1 ≠ w2 := by
      intro heq
      apply h2z
      have hdiff := sub_mem hw1_diff hw2_diff
      have : (w1 - z) - (w2 - -z) = -(2 * z) := by rw [heq]; ring
      rw [this, neg_mem_iff] at hdiff
      exact hdiff
    have hw1_div : 2 ≤ MeromorphicOn.divisor f Set.univ w1 := by
      have := divisor_add_lattice τ hf_mer h1 h2 z hw1_diff
      rw [show z + (w1 - z) = w1 by ring] at this
      rw [this]
      refine two_le_divisor_of_deriv_eq_zero hf_mer
        ((L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const) (sub_self _) ?_
        (meromorphicOrderAt_weierstrassP_sub_ne_top L a z)
      have hd : HasDerivAt ℘[L] (℘'[L] z) z := by
        rw [← congrFun L.deriv_weierstrassP z]
        exact (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
      rw [(hd.sub_const a).deriv, h0]
    have hw2_div : 1 ≤ MeromorphicOn.divisor f Set.univ w2 := (hS_in w2 hw2_S).2.2.2
    have hpair_le : ∑ u ∈ ({w1, w2} : Finset ℂ), MeromorphicOn.divisor f Set.univ u ≤
        ∑ u ∈ S, MeromorphicOn.divisor f Set.univ u :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (by intro u hu; rcases Finset.mem_insert.mp hu with rfl | h
            · exact hw1_S
            · rw [Finset.mem_singleton.mp h]; exact hw2_S)
        (fun u hu _ => (hS_in u hu).2.2.2.le)
    rw [Finset.sum_pair hne, hS_sum] at hpair_le
    omega
  · intro h2z
    have h1 : ℘'[L] (-z) = ℘'[L] z := by
      have := L.derivWeierstrassP_add_coe (-z) ⟨2 * z, h2z⟩
      simpa [show -z + 2 * z = z by ring] using this.symm
    have h2 : ℘'[L] (-z) = -℘'[L] z := L.derivWeierstrassP_neg z
    linear_combination (h1.symm.trans h2) / 2

/-- `℘[L] u = ℘[L] v ↔ u - v ∈ L.lattice ∨ u + v ∈ L.lattice` for `u, v ∉ L.lattice`. -/
lemma weierstrassP_eq_iff (τ : ℍ) {u v : ℂ}
    (hu : u ∉ (periodPairOfUpperHalf τ).lattice) (hv : v ∉ (periodPairOfUpperHalf τ).lattice) :
    ℘[periodPairOfUpperHalf τ] u = ℘[periodPairOfUpperHalf τ] v ↔
      u - v ∈ (periodPairOfUpperHalf τ).lattice ∨ u + v ∈ (periodPairOfUpperHalf τ).lattice := by
  let L := periodPairOfUpperHalf τ
  constructor
  · intro heq
    by_contra hnot; push Not at hnot
    obtain ⟨hsub, hadd⟩ := hnot
    set a := ℘[L] v
    let f : ℂ → ℂ := fun x => ℘[L] x - a
    have hf_mer : Meromorphic f := fun x =>
      (L.meromorphic_weierstrassP x).sub (analyticAt_const (v := a) (x := x)).meromorphicAt
    have h1 : ∀ x, f (x + 1) = f x := fun x => by
      simp only [f]
      rw [L.weierstrassP_add_coe x ⟨1, by rw [PeriodPair.mem_lattice]; exact ⟨1, 0, by simp [L, periodPairOfUpperHalf]⟩⟩]
    have h2 : ∀ x, f (x + τ) = f x := fun x => by
      simp only [f]
      rw [L.weierstrassP_add_coe x ⟨τ, by rw [PeriodPair.mem_lattice]; exact ⟨0, 1, by simp [L, periodPairOfUpperHalf]⟩⟩]
    obtain ⟨z₀, S, hS_in, hS_all, havoid, hS_sum⟩ := weierstrassP_sum_orders' τ a
    obtain ⟨wu, hwu_S, hwu_diff⟩ := rep_in_openParallelogram_of_mem_S hS_all hu heq havoid
    obtain ⟨wv, hwv_S, hwv_diff⟩ := rep_in_openParallelogram_of_mem_S hS_all hv rfl havoid
    have hne_uv : wu ≠ wv := by
      intro h
      apply hsub
      have := sub_mem hwu_diff hwv_diff
      rw [show (wu - u) - (wv - v) = v - u by rw [h]; ring] at this
      simpa [neg_sub] using neg_mem this
    by_cases h2v : 2 * v ∈ L.lattice
    · have hP'v : ℘'[L] v = 0 := (derivWeierstrassP_eq_zero_iff τ hv).mpr h2v
      have hwv_div : 2 ≤ MeromorphicOn.divisor f Set.univ wv := by
        have := divisor_add_lattice τ hf_mer h1 h2 v hwv_diff
        rw [show v + (wv - v) = wv by ring] at this
        rw [this]
        refine two_le_divisor_of_deriv_eq_zero hf_mer
          ((L.analyticOnNhd_weierstrassP v hv).sub analyticAt_const) (sub_self _) ?_
          (meromorphicOrderAt_weierstrassP_sub_ne_top L a v)
        have hd : HasDerivAt ℘[L] (℘'[L] v) v := by
          rw [← congrFun L.deriv_weierstrassP v]
          exact (L.analyticOnNhd_weierstrassP v hv).differentiableAt.hasDerivAt
        rw [(hd.sub_const a).deriv, hP'v]
      have hwu_div : 1 ≤ MeromorphicOn.divisor f Set.univ wu := (hS_in wu hwu_S).2.2.2
      have hpair_le : ∑ x ∈ ({wu, wv} : Finset ℂ), MeromorphicOn.divisor f Set.univ x ≤
          ∑ x ∈ S, MeromorphicOn.divisor f Set.univ x :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
              · exact hwu_S
              · rw [Finset.mem_singleton.mp h]; exact hwv_S)
          (fun x hx _ => (hS_in x hx).2.2.2.le)
      rw [Finset.sum_pair hne_uv, hS_sum] at hpair_le
      omega
    · have hnv : -v ∉ L.lattice := by rwa [neg_mem_iff]
      obtain ⟨wnv, hwnv_S, hwnv_diff⟩ :=
        rep_in_openParallelogram_of_mem_S hS_all hnv (L.weierstrassP_neg v) havoid
      have hne_unv : wu ≠ wnv := by
        intro h
        apply hadd
        have := sub_mem hwu_diff hwnv_diff
        rw [show (wu - u) - (wnv - -v) = -(u + v) by rw [h]; ring, neg_mem_iff] at this
        exact this
      have hne_vnv : wv ≠ wnv := by
        intro h
        apply h2v
        have := sub_mem hwv_diff hwnv_diff
        rw [show (wv - v) - (wnv - -v) = -(2 * v) by rw [h]; ring, neg_mem_iff] at this
        exact this
      have h3_le : ∑ x ∈ ({wu, wv, wnv} : Finset ℂ), MeromorphicOn.divisor f Set.univ x ≤
          ∑ x ∈ S, MeromorphicOn.divisor f Set.univ x :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by intro x hx
              rcases Finset.mem_insert.mp hx with rfl | h
              · exact hwu_S
              · rcases Finset.mem_insert.mp h with rfl | h2
                · exact hwv_S
                · rw [Finset.mem_singleton.mp h2]; exact hwnv_S)
          (fun x hx _ => (hS_in x hx).2.2.2.le)
      rw [Finset.sum_insert (by simp [hne_uv, hne_unv]),
        Finset.sum_pair hne_vnv, hS_sum] at h3_le
      have h1u : 1 ≤ MeromorphicOn.divisor f Set.univ wu := (hS_in wu hwu_S).2.2.2
      have h1v : 1 ≤ MeromorphicOn.divisor f Set.univ wv := (hS_in wv hwv_S).2.2.2
      have h1nv : 1 ≤ MeromorphicOn.divisor f Set.univ wnv := (hS_in wnv hwnv_S).2.2.2
      omega
  · rintro (h | h)
    · have := L.weierstrassP_add_coe v ⟨u - v, h⟩
      simpa [add_sub_cancel] using this
    · have := L.weierstrassP_add_coe (-v) ⟨u + v, h⟩
      rw [L.weierstrassP_neg v] at this
      simpa [show -v + (u + v) = u by ring] using this

/-- The Weierstrass uniformization isomorphism `ℂ / Λ ≃+ E_L(ℂ)`. -/
noncomputable def weierstrassEquiv (τ : ℍ) :
    let L := periodPairOfUpperHalf τ
    (ℂ ⧸ L.lattice.toAddSubgroup) ≃+ (curveOfPeriodPair L).toAffine.Point := by
  classical
  let L := periodPairOfUpperHalf τ
  let W := curveOfPeriodPair L
  haveI : W.IsElliptic := curveOfPeriodPair_isElliptic τ
  have hns' : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (℘[L] z) (℘'[L] z / 2) := by
    intro z hz
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      WeierstrassCurve.Affine.equation_iff]
    have hsq := L.derivWeierstrassP_sq z hz
    simp only [W, curveOfPeriodPair]
    linear_combination hsq / 4
  let φ : ℂ → W.toAffine.Point := fun z =>
    if hz : z ∈ L.lattice then 0
    else WeierstrassCurve.Affine.Point.some _ _ (hns' z hz)
  have hφ_add_lat : ∀ (z l : ℂ), l ∈ L.lattice → φ (z + l) = φ z := by
    intro z l hl
    have hiff : (z + l ∈ L.lattice) ↔ (z ∈ L.lattice) :=
      ⟨fun h => by simpa using sub_mem h hl, fun h => add_mem h hl⟩
    by_cases hz : z ∈ L.lattice
    · simp [φ, hz, hiff.mpr hz]
    · have hzl : z + l ∉ L.lattice := mt hiff.mp hz
      simp only [φ, dif_neg hzl, dif_neg hz, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨L.weierstrassP_add_coe z ⟨l, hl⟩, by rw [L.derivWeierstrassP_add_coe z ⟨l, hl⟩]⟩
  have hφ_neg : ∀ z : ℂ, φ (-z) = -φ z := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hnz : -z ∈ L.lattice := neg_mem hz
      simp [φ, hz, hnz]
    · have hnz : -z ∉ L.lattice := by rwa [neg_mem_iff]
      simp only [φ, dif_neg hnz, dif_neg hz, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨L.weierstrassP_neg z, ?_⟩
      simp only [W, curveOfPeriodPair, WeierstrassCurve.Affine.negY, L.derivWeierstrassP_neg z]
      ring
  have hS_eq : ∀ u v : ℂ, u ∉ L.lattice → v ∉ L.lattice →
      ℘[L] u = ℘[L] v → u - v ∈ L.lattice ∨ u + v ∈ L.lattice :=
    fun u v hu hv heq => (weierstrassP_eq_iff τ hu hv).mp heq
  have hφ_add_gen : ∀ z w : ℂ, z ∉ L.lattice → w ∉ L.lattice →
      z + w ∉ L.lattice → z - w ∉ L.lattice → 2 * w ∉ L.lattice →
      (℘[L] (z + w) = ((℘'[L] z - ℘'[L] w) / (2 * (℘[L] z - ℘[L] w))) ^ 2 - ℘[L] z - ℘[L] w ∧
       ℘'[L] (z + w) = -(2 * ((℘'[L] z - ℘'[L] w) / (2 * (℘[L] z - ℘[L] w))) *
         (℘[L] (z + w) - ℘[L] z) + ℘'[L] z)) := by
    intro z w hz hw hzw hzsub h2w
    have hPne : ℘[L] z ≠ ℘[L] w := fun heq => by
      rcases hS_eq z w hz hw heq with h | h
      · exact hzsub h
      · exact hzw h
    have hP'w : ℘'[L] w ≠ 0 := mt (derivWeierstrassP_eq_zero_iff τ hw).mp h2w
    exact weierstrassP_add_formula_gen L hS_eq hw h2w hP'w hz hzw hPne
  have hφ_add : ∀ z₁ z₂ : ℂ, φ (z₁ + z₂) = φ z₁ + φ z₂ := by
    intro z₁ z₂
    by_cases h1 : z₁ ∈ L.lattice
    · rw [show φ z₁ = 0 from dif_pos h1, zero_add, add_comm]
      exact hφ_add_lat z₂ z₁ h1
    · by_cases h2 : z₂ ∈ L.lattice
      · simp only [φ, dif_pos h2, add_zero]
        exact hφ_add_lat z₁ z₂ h2
      · by_cases hadd : z₁ + z₂ ∈ L.lattice
        · have hneg : z₁ = -z₂ + (z₁ + z₂) := by ring
          have h1_eq : φ z₁ = -φ z₂ := by
            rw [hneg, hφ_add_lat (-z₂) (z₁ + z₂) hadd, hφ_neg z₂]
          have hzero_l : φ (z₁ + z₂) = 0 := dif_pos hadd
          rw [hzero_l, h1_eq, neg_add_cancel]
        · by_cases hsub : z₁ - z₂ ∈ L.lattice
          · -- Duplication case: `z₁ ≡ z₂ (mod L)` and `2 * z₂ ∉ L`
            have h2z₂ : 2 * z₂ ∉ L.lattice := fun h2l =>
              hadd (by rw [show z₁ + z₂ = (z₁ - z₂) + 2 * z₂ by ring]; exact add_mem hsub h2l)
            have hP'z₂ : ℘'[L] z₂ ≠ 0 := mt (derivWeierstrassP_eq_zero_iff τ h2).mp h2z₂
            have hz1_eq : φ z₁ = φ z₂ := by
              rw [show z₁ = z₂ + (z₁ - z₂) by ring]; exact hφ_add_lat z₂ (z₁ - z₂) hsub
            rw [show z₁ + z₂ = (z₂ + z₂) + (z₁ - z₂) by ring, hφ_add_lat _ _ hsub, hz1_eq]
            have h2eq : z₂ + z₂ = 2 * z₂ := by ring
            have h2z₂' : z₂ + z₂ ∉ L.lattice := by rwa [h2eq]
            have hy_ne : ℘'[L] z₂ / 2 ≠ W.toAffine.negY (℘[L] z₂) (℘'[L] z₂ / 2) := by
              simp only [W, curveOfPeriodPair, WeierstrassCurve.Affine.negY]
              intro heq
              apply hP'z₂; linear_combination heq
            simp only [φ, dif_neg h2z₂', dif_neg h2,
              WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne,
              WeierstrassCurve.Affine.Point.some.injEq]
            have hgood : ∀ᶠ u in 𝓝[≠] z₂,
                u ∉ L.lattice ∧ u + z₂ ∉ L.lattice ∧ u - z₂ ∉ L.lattice := by
              have hb1 : ∀ᶠ u in 𝓝[≠] z₂, u ∉ L.lattice :=
                mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds h2)
              have hb2 : ∀ᶠ u in 𝓝[≠] z₂, u + z₂ ∉ L.lattice :=
                mem_nhdsWithin_of_mem_nhds ((L.isClosed_lattice.isOpen_compl.preimage
                  (continuous_id.add continuous_const)).mem_nhds h2z₂')
              have hb3 : ∀ᶠ u in 𝓝[≠] z₂, u - z₂ ∉ L.lattice := by
                have hs : Tendsto (fun u : ℂ => u - z₂) (𝓝[≠] z₂) (𝓝[≠] 0) :=
                  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                    (by
                      have hc : ContinuousAt (fun u : ℂ => u - z₂) z₂ := by fun_prop
                      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
                    (by
                      filter_upwards [self_mem_nhdsWithin] with u hu h0
                      exact hu (Set.mem_singleton_iff.mpr (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0))))
                exact hs.eventually (by
                  filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
                    self_mem_nhdsWithin] with y hy hy0
                  exact fun hm => hy ⟨hm, hy0⟩)
              filter_upwards [hb1, hb2, hb3] with u hu1 hu2 hu3; exact ⟨hu1, hu2, hu3⟩
            let s_u : ℂ → ℂ := fun u => (℘'[L] u - ℘'[L] z₂) / (2 * (℘[L] u - ℘[L] z₂))
            set ℓ : ℂ := deriv ℘'[L] z₂ / (2 * ℘'[L] z₂)
            have hs_lim : Tendsto s_u (𝓝[≠] z₂) (𝓝 ℓ) := by
              have hnum : Tendsto (fun u => (℘'[L] u - ℘'[L] z₂) / (u - z₂))
                  (𝓝[≠] z₂) (𝓝 (deriv ℘'[L] z₂)) :=
                (hasDerivAt_iff_tendsto_slope.mp
                  (L.analyticOnNhd_derivWeierstrassP z₂ h2).differentiableAt.hasDerivAt).congr
                  fun u => by simp [slope_def_field]
              have hden : Tendsto (fun u => (℘[L] u - ℘[L] z₂) / (u - z₂))
                  (𝓝[≠] z₂) (𝓝 (℘'[L] z₂)) := by
                have h := hasDerivAt_iff_tendsto_slope.mp
                  (L.analyticOnNhd_weierstrassP z₂ h2).differentiableAt.hasDerivAt
                rw [congrFun L.deriv_weierstrassP z₂] at h
                exact h.congr fun u => by simp [slope_def_field]
              refine (Tendsto.div hnum (hden.const_mul 2)
                (mul_ne_zero two_ne_zero hP'z₂)).congr' ?_
              filter_upwards [self_mem_nhdsWithin] with u hu
              have hne : u - z₂ ≠ 0 := sub_ne_zero.mpr hu
              change ((℘'[L] u - ℘'[L] z₂) / (u - z₂)) / (2 * ((℘[L] u - ℘[L] z₂) / (u - z₂))) =
                (℘'[L] u - ℘'[L] z₂) / (2 * (℘[L] u - ℘[L] z₂))
              field_simp [hne]
            have hP_sum_lim : Tendsto (fun u => ℘[L] (u + z₂)) (𝓝[≠] z₂) (𝓝 (℘[L] (z₂ + z₂))) :=
              (AnalyticAt.comp_of_eq (f := fun x : ℂ => x + z₂) (g := ℘[L])
                (L.analyticOnNhd_weierstrassP (z₂ + z₂) h2z₂')
                (analyticAt_id.add analyticAt_const) rfl).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            have hP'_sum_lim : Tendsto (fun u => ℘'[L] (u + z₂)) (𝓝[≠] z₂) (𝓝 (℘'[L] (z₂ + z₂))) :=
              (AnalyticAt.comp_of_eq (f := fun x : ℂ => x + z₂) (g := ℘'[L])
                (L.analyticOnNhd_derivWeierstrassP (z₂ + z₂) h2z₂')
                (analyticAt_id.add analyticAt_const) rfl).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            have hP_u_lim : Tendsto ℘[L] (𝓝[≠] z₂) (𝓝 (℘[L] z₂)) :=
              (L.analyticOnNhd_weierstrassP z₂ h2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hP'_u_lim : Tendsto ℘'[L] (𝓝[≠] z₂) (𝓝 (℘'[L] z₂)) :=
              (L.analyticOnNhd_derivWeierstrassP z₂ h2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hx_eq : ℘[L] (z₂ + z₂) = ℓ ^ 2 - ℘[L] z₂ - ℘[L] z₂ :=
              tendsto_nhds_unique hP_sum_lim
                ((((hs_lim.pow 2).sub hP_u_lim).sub (tendsto_const_nhds (x := ℘[L] z₂))).congr'
                  (by filter_upwards [hgood] with u ⟨hu1, hu2, hu3⟩
                      exact (hφ_add_gen u z₂ hu1 h2 hu2 hu3 h2z₂).1.symm))
            have hy_eq : ℘'[L] (z₂ + z₂) = -(2 * ℓ * (℘[L] (z₂ + z₂) - ℘[L] z₂) + ℘'[L] z₂) :=
              tendsto_nhds_unique hP'_sum_lim
                (((((hs_lim.const_mul 2).mul (hP_sum_lim.sub hP_u_lim)).add hP'_u_lim).neg).congr'
                  (by filter_upwards [hgood] with u ⟨hu1, hu2, hu3⟩
                      exact (hφ_add_gen u z₂ hu1 h2 hu2 hu3 h2z₂).2.symm))
            have hslope_eq : W.toAffine.slope (℘[L] z₂) (℘[L] z₂) (℘'[L] z₂ / 2) (℘'[L] z₂ / 2) = ℓ := by
              rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
              simp only [W, curveOfPeriodPair, ℓ, WeierstrassCurve.Affine.negY,
                deriv_derivWeierstrassP_eq_of_ne_zero L h2 hP'z₂]
              field_simp [hP'z₂]; ring
            refine ⟨?_, ?_⟩
            · rw [WeierstrassCurve.Affine.addX, hslope_eq]
              simp only [W, curveOfPeriodPair]
              linear_combination hx_eq
            · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.addX, hslope_eq]
              simp only [W, curveOfPeriodPair, WeierstrassCurve.Affine.negY]
              linear_combination hy_eq / 2 - ℓ * hx_eq
          · -- Distinct points case: `z₁ - z₂ ∉ L`, `z₁ + z₂ ∉ L`
            have hPne : ℘[L] z₁ ≠ ℘[L] z₂ := fun heq => by
              rcases hS_eq z₁ z₂ h1 h2 heq with h | h
              · exact hsub h
              · exact hadd h
            simp only [φ, dif_neg hadd, dif_neg h1, dif_neg h2,
              WeierstrassCurve.Affine.Point.add_of_X_ne hPne,
              WeierstrassCurve.Affine.Point.some.injEq]
            have hgood : ∀ᶠ w in 𝓝[≠] z₂,
                w ∉ L.lattice ∧ z₁ + w ∉ L.lattice ∧ z₁ - w ∉ L.lattice ∧ 2 * w ∉ L.lattice := by
              have hb1 : ∀ᶠ w in 𝓝[≠] z₂, w ∉ L.lattice :=
                mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds h2)
              have hb2 : ∀ᶠ w in 𝓝[≠] z₂, z₁ + w ∉ L.lattice :=
                mem_nhdsWithin_of_mem_nhds ((L.isClosed_lattice.isOpen_compl.preimage
                  (continuous_const.add continuous_id)).mem_nhds hadd)
              have hb3 : ∀ᶠ w in 𝓝[≠] z₂, z₁ - w ∉ L.lattice :=
                mem_nhdsWithin_of_mem_nhds ((L.isClosed_lattice.isOpen_compl.preimage
                  (continuous_const.sub continuous_id)).mem_nhds hsub)
              have hb4 : ∀ᶠ w in 𝓝[≠] z₂, 2 * w ∉ L.lattice := by
                by_cases h2z₂ : 2 * z₂ ∈ L.lattice
                · have hs : Tendsto (fun w : ℂ => 2 * w - 2 * z₂) (𝓝[≠] z₂) (𝓝[≠] 0) :=
                    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                      (by
                        have hc : ContinuousAt (fun w : ℂ => 2 * w - 2 * z₂) z₂ := by fun_prop
                        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
                      (by
                        filter_upwards [self_mem_nhdsWithin] with w hw h0
                        apply hw; rw [Set.mem_singleton_iff]
                        have h0' : 2 * w - 2 * z₂ = 0 := Set.mem_singleton_iff.mp h0
                        linear_combination h0' / 2)
                  filter_upwards [hs.eventually (by
                    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
                      self_mem_nhdsWithin] with y hy hy0
                    exact fun hm => hy ⟨hm, hy0⟩)] with w hw hm
                  exact hw (sub_mem hm h2z₂)
                · exact mem_nhdsWithin_of_mem_nhds ((L.isClosed_lattice.isOpen_compl.preimage
                    (continuous_const.mul continuous_id)).mem_nhds h2z₂)
              filter_upwards [hb1, hb2, hb3, hb4] with w h1w h2w h3w h4w
              exact ⟨h1w, h2w, h3w, h4w⟩
            let s_w : ℂ → ℂ := fun w => (℘'[L] z₁ - ℘'[L] w) / (2 * (℘[L] z₁ - ℘[L] w))
            set ℓ : ℂ := (℘'[L] z₁ - ℘'[L] z₂) / (2 * (℘[L] z₁ - ℘[L] z₂))
            have hP_w_lim : Tendsto ℘[L] (𝓝[≠] z₂) (𝓝 (℘[L] z₂)) :=
              (L.analyticOnNhd_weierstrassP z₂ h2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hP'_w_lim : Tendsto ℘'[L] (𝓝[≠] z₂) (𝓝 (℘'[L] z₂)) :=
              (L.analyticOnNhd_derivWeierstrassP z₂ h2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hs_lim : Tendsto s_w (𝓝[≠] z₂) (𝓝 ℓ) :=
              Tendsto.div ((tendsto_const_nhds (x := ℘'[L] z₁)).sub hP'_w_lim)
                (((tendsto_const_nhds (x := ℘[L] z₁)).sub hP_w_lim).const_mul 2)
                (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hPne))
            have hP_sum_lim : Tendsto (fun w => ℘[L] (z₁ + w)) (𝓝[≠] z₂) (𝓝 (℘[L] (z₁ + z₂))) :=
              (AnalyticAt.comp_of_eq (f := fun x : ℂ => z₁ + x) (g := ℘[L])
                (L.analyticOnNhd_weierstrassP (z₁ + z₂) hadd)
                (analyticAt_const.add analyticAt_id) rfl).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            have hP'_sum_lim : Tendsto (fun w => ℘'[L] (z₁ + w)) (𝓝[≠] z₂) (𝓝 (℘'[L] (z₁ + z₂))) :=
              (AnalyticAt.comp_of_eq (f := fun x : ℂ => z₁ + x) (g := ℘'[L])
                (L.analyticOnNhd_derivWeierstrassP (z₁ + z₂) hadd)
                (analyticAt_const.add analyticAt_id) rfl).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            have hx_eq : ℘[L] (z₁ + z₂) = ℓ ^ 2 - ℘[L] z₁ - ℘[L] z₂ :=
              tendsto_nhds_unique hP_sum_lim
                ((((hs_lim.pow 2).sub (tendsto_const_nhds (x := ℘[L] z₁))).sub hP_w_lim).congr'
                  (by filter_upwards [hgood] with w ⟨hw1, hw2, hw3, hw4⟩
                      exact (hφ_add_gen z₁ w h1 hw1 hw2 hw3 hw4).1.symm))
            have hy_eq : ℘'[L] (z₁ + z₂) = -(2 * ℓ * (℘[L] (z₁ + z₂) - ℘[L] z₁) + ℘'[L] z₁) :=
              tendsto_nhds_unique hP'_sum_lim
                (((((hs_lim.const_mul 2).mul (hP_sum_lim.sub (tendsto_const_nhds (x := ℘[L] z₁)))).add
                  (tendsto_const_nhds (x := ℘'[L] z₁))).neg).congr'
                  (by filter_upwards [hgood] with w ⟨hw1, hw2, hw3, hw4⟩
                      exact (hφ_add_gen z₁ w h1 hw1 hw2 hw3 hw4).2.symm))
            have hslope_eq : W.toAffine.slope (℘[L] z₁) (℘[L] z₂) (℘'[L] z₁ / 2) (℘'[L] z₂ / 2) = ℓ := by
              rw [WeierstrassCurve.Affine.slope_of_X_ne hPne]
              simp only [ℓ]
              field_simp [sub_ne_zero.mpr hPne]
            refine ⟨?_, ?_⟩
            · rw [WeierstrassCurve.Affine.addX, hslope_eq]
              simp only [W, curveOfPeriodPair]
              linear_combination hx_eq
            · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.addX, hslope_eq]
              simp only [W, curveOfPeriodPair, WeierstrassCurve.Affine.negY]
              linear_combination hy_eq / 2 - ℓ * hx_eq
  let φHom : ℂ →+ W.toAffine.Point :=
    { toFun := φ
      map_zero' := by simp [φ, zero_mem]
      map_add' := hφ_add }
  have hker : L.lattice.toAddSubgroup ≤ φHom.ker := by
    intro l hl
    rw [AddMonoidHom.mem_ker]
    change φ l = 0
    simp [φ, show l ∈ L.lattice from hl]
  let qHom : (ℂ ⧸ L.lattice.toAddSubgroup) →+ W.toAffine.Point :=
    QuotientAddGroup.lift L.lattice.toAddSubgroup φHom hker
  have hq_inj : Function.Injective qHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine QuotientAddGroup.induction_on x (fun z hz => ?_) hx
    rw [QuotientAddGroup.eq_zero_iff]
    change z ∈ L.lattice
    by_contra hnot
    change φ z = 0 at hz
    simp [φ, dif_neg hnot] at hz
  have hq_surj : Function.Surjective qHom := by
    intro P
    cases P with
    | zero => exact ⟨0, map_zero qHom⟩
    | @some x y hxy =>
      obtain ⟨z, hzL, hPz⟩ := weierstrassP_surj τ x
      have hy_sq : y ^ 2 = (℘'[L] z / 2) ^ 2 := by
        have heq := (WeierstrassCurve.Affine.equation_iff (W := W.toAffine) x y).mp hxy.1
        have hsq := L.derivWeierstrassP_sq z hzL
        simp only [W, curveOfPeriodPair] at heq
        rw [← hPz] at heq
        linear_combination heq - hsq / 4
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy | hy
      · refine ⟨QuotientAddGroup.mk z, ?_⟩
        change φ z = WeierstrassCurve.Affine.Point.some x y hxy
        dsimp only [φ]
        rw [dif_neg hzL, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hPz, hy.symm⟩
      · refine ⟨QuotientAddGroup.mk (-z), ?_⟩
        have hnz : -z ∉ L.lattice := by rwa [neg_mem_iff]
        change φ (-z) = WeierstrassCurve.Affine.Point.some x y hxy
        dsimp only [φ]
        rw [dif_neg hnz, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨by rw [L.weierstrassP_neg z, hPz], by rw [L.derivWeierstrassP_neg z, hy]; ring⟩
  exact AddEquiv.ofBijective qHom ⟨hq_inj, hq_surj⟩

end Part3e

/-! ## Part4 -/
section Part4

open WeierstrassCurve


/-! ### Part 4: `E(ℚ̄)[m] ≃+ E(ℂ)[m]` via transcendence-basis endomorphisms -/

/-- Extend a `ℚ`-algebra embedding of a subfield `F` over which `ℂ` is algebraic to `ℂ`. -/
private lemma extend_algHom_of_isAlgebraic (F : IntermediateField ℚ ℂ)
    [Algebra.IsAlgebraic F ℂ] (e : F →ₐ[ℚ] ℂ) :
    ∃ f : ℂ →ₐ[ℚ] ℂ, ∀ z : F, f (z : ℂ) = e z := by
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := F) (E := ℂ) (M := ℂ) e
  exact ⟨f, fun z => DFunLike.congr_fun hf z⟩

/-- If `α : ℂ` is transcendental over `ℚ`, then for every `n : ℕ` there is a `ℚ`-algebra
endomorphism `f : ℂ →ₐ[ℚ] ℂ` with `f α = α + n`. -/
lemma exists_algHom_map_add_nat (α : ℂ) (hα : Transcendental ℚ α) (n : ℕ) :
    ∃ f : ℂ →ₐ[ℚ] ℂ, f α = α + n := by
  classical
  -- Step 1: Extend `{α}` to a transcendence basis `t` of `ℂ` over `ℚ`.
  have hα_ind : AlgebraicIndepOn ℚ id ({α} : Set ℂ) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff_injective_aeval]
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply hα
    let q : Polynomial ℚ := MvPolynomial.aeval (fun _ : ({α} : Set ℂ) => Polynomial.X) p
    have hq_aeval : Polynomial.aeval (R := ℚ) α q = 0 := by
      have := congrArg (fun x => x) hp
      have hcomp : Polynomial.aeval (R := ℚ) α q =
          MvPolynomial.aeval (fun x : ({α} : Set ℂ) => (x : ℂ)) p := by
        dsimp only [q]
        rw [Polynomial.aeval_def, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom]
        have := MvPolynomial.hom_eval₂ (p := p) (f := algebraMap ℚ (Polynomial ℚ))
          (g := fun _ : ({α} : Set ℂ) => (Polynomial.X : Polynomial ℚ))
          (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) α)
        have heq_fn : (fun _ : ({α} : Set ℂ) =>
            (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) α) Polynomial.X) =
            fun x : ({α} : Set ℂ) => (x : ℂ) := by
          ext x
          simp [Set.mem_singleton_iff.mp x.2]
        have heq_ring : (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) α).comp
            (algebraMap ℚ (Polynomial ℚ)) = algebraMap ℚ ℂ := by
          ext r; simp
        rw [heq_fn, heq_ring] at this
        simpa using this
      simpa [hcomp] using this
    have hq0 : q ≠ 0 := by
      intro hq0
      apply hp0
      have hinj : Function.Injective (MvPolynomial.aeval (R := ℚ)
          (fun _ : ({α} : Set ℂ) => (Polynomial.X : Polynomial ℚ))) := by
        let e : ({α} : Set ℂ) ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => ⟨α, Set.mem_singleton α⟩
            left_inv := fun ⟨x, hx⟩ => Subtype.ext (Set.mem_singleton_iff.mp hx).symm
            right_inv := fun _ => rfl }
        let eM : MvPolynomial ({α} : Set ℂ) ℚ ≃ₐ[ℚ] Polynomial ℚ :=
          (MvPolynomial.renameEquiv ℚ e).trans (MvPolynomial.pUnitAlgEquiv ℚ)
        have heq : MvPolynomial.aeval (R := ℚ) (fun _ : ({α} : Set ℂ) => Polynomial.X) =
            eM.toAlgHom := by
          apply MvPolynomial.algHom_ext
          intro x
          simp [eM, e]
        rw [heq]
        exact eM.injective
      exact hinj (by simpa [q] using hq0)
    exact ⟨q, hq0, hq_aeval⟩
  obtain ⟨t, hαt, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (A := ℂ) hα_ind
  have hα_mem : α ∈ t := hαt (Set.mem_singleton α)
  let αt : t := ⟨α, hα_mem⟩
  -- Step 2: Shift automorphism `eM` of `MvPolynomial t ℚ` sending `X αt ↦ X αt + n` and fixing others.
  let shift (c : ℚ) : MvPolynomial t ℚ →ₐ[ℚ] MvPolynomial t ℚ :=
    MvPolynomial.aeval fun b : t =>
      if b = αt then MvPolynomial.X αt + MvPolynomial.C c else MvPolynomial.X b
  have hshift_comp (c₁ c₂ : ℚ) : (shift c₁).comp (shift c₂) = shift (c₁ + c₂) := by
    apply MvPolynomial.algHom_ext
    intro b
    simp only [AlgHom.comp_apply, shift, MvPolynomial.aeval_X]
    split_ifs with hb
    · subst hb; simp [map_add, add_assoc]
    · simp [hb]
  have hshift_zero : shift 0 = AlgHom.id ℚ (MvPolynomial t ℚ) := by
    apply MvPolynomial.algHom_ext
    intro b
    simp only [shift, MvPolynomial.aeval_X, AlgHom.id_apply]
    split_ifs with hb
    · subst hb; simp
    · rfl
  let eM : MvPolynomial t ℚ ≃ₐ[ℚ] MvPolynomial t ℚ :=
    AlgEquiv.ofAlgHom (shift n) (shift (-n))
      (by rw [hshift_comp, add_neg_cancel, hshift_zero])
      (by rw [hshift_comp, neg_add_cancel, hshift_zero])
  -- Step 3: Transport `eM` to `A = Algebra.adjoin ℚ (Set.range (↑))`.
  let A : Subalgebra ℚ ℂ := Algebra.adjoin ℚ (Set.range ((↑) : t → ℂ))
  let ae : MvPolynomial t ℚ ≃ₐ[ℚ] A := ht.1.aevalEquiv
  let eA : A ≃ₐ[ℚ] A := (ae.symm.trans eM).trans ae
  have heA_α : (eA ⟨α, Algebra.subset_adjoin ⟨αt, rfl⟩⟩ : ℂ) = α + n := by
    have h1 : ae.symm ⟨α, Algebra.subset_adjoin ⟨αt, rfl⟩⟩ = MvPolynomial.X αt := by
      apply ae.injective
      apply Subtype.ext
      change ((ae (ae.symm ⟨α, _⟩)) : ℂ) = ((ht.1.aevalEquiv (MvPolynomial.X αt)) : ℂ)
      rw [ae.apply_symm_apply]
      change α = MvPolynomial.aeval ((↑) : t → ℂ) (MvPolynomial.X αt)
      simp [αt]
    change (ae (eM (ae.symm ⟨α, Algebra.subset_adjoin ⟨αt, rfl⟩⟩)) : ℂ) = α + n
    rw [h1]
    change MvPolynomial.aeval ((↑) : t → ℂ) (eM (MvPolynomial.X αt)) = α + n
    simp [eM, shift, αt]
  -- Step 4: Lift `eA` to the fraction field `F = IntermediateField.adjoin ℚ t`.
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ t
  let inclAF : A →+* F :=
    { toFun := fun a => ⟨a.1, by
        have hle : A ≤ F.toSubalgebra := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨b, rfl⟩
          exact IntermediateField.subset_adjoin ℚ t b.2
        exact hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra A F := inclAF.toAlgebra
  have hF_surj : ∀ y : F, ∃ a : A, ∃ b : nonZeroDivisors A,
      (y : ℂ) * (b : ℂ) = (a : ℂ) := by
    intro ⟨y, hy⟩
    change y ∈ IntermediateField.adjoin ℚ t at hy
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx =>
      exact ⟨⟨x, Algebra.subset_adjoin ⟨⟨x, hx⟩, rfl⟩⟩, 1, by simp⟩
    | algebraMap q =>
      exact ⟨⟨algebraMap ℚ ℂ q, Subalgebra.algebraMap_mem A q⟩, 1, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨ax, bx, hbx⟩ := ihx; obtain ⟨ay, by_, hby⟩ := ihy
      refine ⟨ax * by_ + ay * bx, bx * by_, ?_⟩
      push_cast [Submonoid.coe_mul]
      linear_combination (by_ : ℂ) * hbx + (bx : ℂ) * hby
    | mul x y _ _ ihx ihy =>
      obtain ⟨ax, bx, hbx⟩ := ihx; obtain ⟨ay, by_, hby⟩ := ihy
      refine ⟨ax * ay, bx * by_, ?_⟩
      push_cast [Submonoid.coe_mul]
      linear_combination (by_ : ℂ) * y * hbx + (ax : ℂ) * hby
    | inv x _ ihx =>
      by_cases hx0 : x = 0
      · exact ⟨0, 1, by simp [hx0]⟩
      · obtain ⟨ax, bx, hbx⟩ := ihx
        have hax0 : ax ≠ 0 := fun h0 => by
          rw [h0, Subalgebra.coe_zero] at hbx
          exact hx0 ((mul_eq_zero.mp hbx).resolve_right fun hb0 =>
            mem_nonZeroDivisors_iff_ne_zero.mp bx.2 (Subtype.ext hb0))
        refine ⟨bx, ⟨ax, mem_nonZeroDivisors_iff_ne_zero.mpr hax0⟩, ?_⟩
        have haxC : (ax : ℂ) ≠ 0 := fun h0 => hax0 (Subtype.ext h0)
        apply mul_left_cancel₀ haxC
        rw [← hbx]
        field_simp [hx0]
  haveI : IsFractionRing A F := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine isUnit_iff_ne_zero.mpr fun h0 => ?_
      have hx0 : ((x : A) : ℂ) = 0 := congrArg (fun z : F => (z : ℂ)) h0
      exact mem_nonZeroDivisors_iff_ne_zero.mp x.2 (Subtype.ext hx0)
    · intro y
      obtain ⟨a, b, hab⟩ := hF_surj y
      exact ⟨⟨a, b⟩, Subtype.ext hab⟩
    · intro x y h
      exact ⟨1, by
        simpa using (Subtype.ext (congrArg (fun z : F => (z : ℂ)) h) : x = y)⟩
  have heF_unit : ∀ b : nonZeroDivisors A, IsUnit ((inclAF.comp eA.toRingHom) b) := fun b =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      mem_nonZeroDivisors_iff_ne_zero.mp b.2 (eA.injective (by
        rw [map_zero]
        exact Subtype.ext (congrArg (fun z : F => (z : ℂ)) h0)))
  let eF : F →+* F := IsLocalization.lift (M := nonZeroDivisors A) (S := F) heF_unit
  have heF_α : (eF (inclAF ⟨α, Algebra.subset_adjoin ⟨αt, rfl⟩⟩) : ℂ) = α + n := by
    have := IsLocalization.lift_eq (M := nonZeroDivisors A) (S := F) heF_unit
      ⟨α, Algebra.subset_adjoin ⟨αt, rfl⟩⟩
    change (eF (algebraMap A F ⟨α, Algebra.subset_adjoin ⟨αt, rfl⟩⟩) : ℂ) = α + n
    rw [this]
    exact heA_α
  have heF_q (q : ℚ) : eF (algebraMap ℚ F q) = algebraMap ℚ F q := by
    have := IsLocalization.lift_eq (M := nonZeroDivisors A) (S := F) heF_unit
      (algebraMap ℚ A q)
    change eF (algebraMap A F (algebraMap ℚ A q)) = algebraMap ℚ F q
    rw [this]
    change inclAF (eA (algebraMap ℚ A q)) = algebraMap ℚ F q
    rw [eA.commutes]
    rfl
  -- Step 5: Extend `eF : F →+* ℂ` to `f : ℂ →+* ℂ` via `IsAlgClosed.lift` (since `ℂ / F` is algebraic).
  have hF_alg : Algebra.IsAlgebraic F ℂ := by
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hp0, hpx⟩ := ht.isAlgebraic.isAlgebraic x
    have hmap_ne : p.map (algebraMap A F) ≠ 0 := by
      intro h0
      apply hp0
      ext k
      have hk := congrArg (fun q : Polynomial F => q.coeff k) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      exact congrArg (fun z : F => (z : ℂ)) hk
    refine ⟨p.map (algebraMap A F), hmap_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hpx
  let eF_alg : F →ₐ[ℚ] ℂ :=
    { (F.val.toRingHom.comp eF) with
      commutes' := fun q => by
        change (eF (algebraMap ℚ F q) : ℂ) = algebraMap ℚ ℂ q
        rw [heF_q]; rfl }
  haveI : Algebra.IsAlgebraic F ℂ := hF_alg
  obtain ⟨f, hf⟩ := extend_algHom_of_isAlgebraic F eF_alg
  refine ⟨f, ?_⟩
  have hαF : α = (inclAF ⟨α, Algebra.subset_adjoin ⟨αt, rfl⟩⟩ : ℂ) := rfl
  conv_lhs => rw [hαF]
  exact (hf (inclAF ⟨α, Algebra.subset_adjoin ⟨αt, rfl⟩⟩)).trans heF_α

/-- For any elliptic curve `E` over `ℚ` and any `m : ℕ` with `m ≠ 0`, if `E(ℂ)[m]` is finite,
then `E(ℚ̄)[m] ≃+ E(ℂ)[m]`. -/
lemma torsionEquivComplex (E : WeierstrassCurve ℚ) [E.IsElliptic] (m : ℕ) :
    letI := Classical.decEq (AlgebraicClosure ℚ)
    letI := Classical.decEq ℂ
    Finite (nsmulAddMonoidHom m : (E.toAffine.baseChange ℂ).Point →+ _).ker →
    Nonempty ((nsmulAddMonoidHom m : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point →+ _).ker ≃+
      (nsmulAddMonoidHom m : (E.toAffine.baseChange ℂ).Point →+ _).ker) := by
  classical
  intro hfin
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let φ : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point →+
      (E.toAffine.baseChange ℂ).Point :=
    Affine.Point.map (W' := E.toAffine) ι
  let ψ : (nsmulAddMonoidHom m : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point →+ _).ker →+
      (nsmulAddMonoidHom m : (E.toAffine.baseChange ℂ).Point →+ _).ker :=
    { toFun := fun P => ⟨φ P.1, by
        rw [AddMonoidHom.mem_ker]
        change m • φ P.1 = 0
        rw [← map_nsmul, show m • P.1 = 0 from P.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun P Q => Subtype.ext (map_add φ P.1 Q.1) }
  have hψ_inj : Function.Injective ψ := fun P Q h =>
    Subtype.ext (Affine.Point.map_injective ι (congrArg Subtype.val h))
  have hmem_range (z : ℂ) (hz : IsAlgebraic ℚ z) : ∃ a : AlgebraicClosure ℚ, ι a = z := by
    obtain ⟨p, hp0, hpz⟩ := hz
    have hsplits : Polynomial.Splits (p.map (algebraMap ℚ (AlgebraicClosure ℚ))) :=
      IsAlgClosed.splits _
    have hmap : p.map (algebraMap ℚ ℂ) =
        (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).map ι.toRingHom := by
      rw [Polynomial.map_map]; congr 1; exact (AlgHom.comp_algebraMap ι).symm
    have hroots : z ∈ (p.map (algebraMap ℚ ℂ)).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp0), Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hpz
    rw [hmap, hsplits.roots_map ι.toRingHom] at hroots
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hroots
    exact ⟨a, ha⟩
  have hx_alg : ∀ x y : ℂ, (hxy : (E.toAffine.baseChange ℂ).Nonsingular x y) →
      m • (Affine.Point.some x y hxy : (E.toAffine.baseChange ℂ).Point) = 0 →
      IsAlgebraic ℚ x := by
    intro x y hxy hmP
    by_contra htr
    let g : ℕ → (nsmulAddMonoidHom m : (E.toAffine.baseChange ℂ).Point →+ _).ker := fun n =>
      let fn := Classical.choose (exists_algHom_map_add_nat x htr n)
      ⟨Affine.Point.map (W' := E.toAffine) fn (Affine.Point.some x y hxy), by
        rw [AddMonoidHom.mem_ker]
        change m • Affine.Point.map (W' := E.toAffine) fn _ = 0
        rw [← map_nsmul, hmP, map_zero]⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      have heq := congrArg Subtype.val hij
      simp only [g, Affine.Point.map_some, Affine.Point.some.injEq] at heq
      have hi := Classical.choose_spec (exists_algHom_map_add_nat x htr i)
      have hj := Classical.choose_spec (exists_algHom_map_add_nat x htr j)
      have hxij : x + i = x + j := by rw [← hi, ← hj, heq.1]
      exact_mod_cast add_left_cancel hxij
    haveI : Finite ℕ := Finite.of_injective g hg_inj
    exact not_finite ℕ
  have hy_alg : ∀ x y : ℂ, (E.toAffine.baseChange ℂ).Equation x y →
      IsAlgebraic ℚ x → IsAlgebraic ℚ y := by
    intro x y hxy hx
    obtain ⟨a, ha⟩ := hmem_range x hx
    let q0 : Polynomial (AlgebraicClosure ℚ) :=
      Polynomial.X ^ 2 +
        Polynomial.C (algebraMap ℚ (AlgebraicClosure ℚ) E.a₁ * a +
          algebraMap ℚ (AlgebraicClosure ℚ) E.a₃) * Polynomial.X -
        Polynomial.C (a ^ 3 + algebraMap ℚ (AlgebraicClosure ℚ) E.a₂ * a ^ 2 +
          algebraMap ℚ (AlgebraicClosure ℚ) E.a₄ * a +
          algebraMap ℚ (AlgebraicClosure ℚ) E.a₆)
    let q : Polynomial ℂ := q0.map ι.toRingHom
    have hq0_monic : q0.Monic := by
      have hdeg_lin : (Polynomial.C (algebraMap ℚ (AlgebraicClosure ℚ) E.a₁ * a +
          algebraMap ℚ (AlgebraicClosure ℚ) E.a₃) * Polynomial.X).degree <
          (Polynomial.X ^ 2 : Polynomial (AlgebraicClosure ℚ)).degree := by
        calc (Polynomial.C (algebraMap ℚ (AlgebraicClosure ℚ) E.a₁ * a +
                algebraMap ℚ (AlgebraicClosure ℚ) E.a₃) * Polynomial.X).degree
            ≤ (Polynomial.C (algebraMap ℚ (AlgebraicClosure ℚ) E.a₁ * a +
                algebraMap ℚ (AlgebraicClosure ℚ) E.a₃) :
                Polynomial (AlgebraicClosure ℚ)).degree +
              (Polynomial.X : Polynomial (AlgebraicClosure ℚ)).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + (1 : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by simp)
          _ < (2 : WithBot ℕ) := by decide
          _ = (Polynomial.X ^ 2 : Polynomial (AlgebraicClosure ℚ)).degree := by simp
      have h1 : (Polynomial.X ^ 2 + Polynomial.C (algebraMap ℚ (AlgebraicClosure ℚ) E.a₁ * a +
          algebraMap ℚ (AlgebraicClosure ℚ) E.a₃) * Polynomial.X).Monic :=
        (Polynomial.monic_X_pow 2).add_of_left hdeg_lin
      apply h1.sub_of_left
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_lin]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by simp : (0 : WithBot ℕ) < (Polynomial.X ^ 2 : Polynomial (AlgebraicClosure ℚ)).degree)
    have hq_eval : Polynomial.eval y q = 0 := by
      simp only [q, q0, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_pow,
        AlgHom.commutes, ha]
      simp only [Affine.equation_iff] at hxy
      change y ^ 2 + algebraMap ℚ ℂ E.a₁ * x * y + algebraMap ℚ ℂ E.a₃ * y =
        x ^ 3 + algebraMap ℚ ℂ E.a₂ * x ^ 2 + algebraMap ℚ ℂ E.a₄ * x + algebraMap ℚ ℂ E.a₆ at hxy
      linear_combination hxy
    have hroots : y ∈ q.roots :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hq0_monic.ne_zero)).mpr hq_eval
    have hsplits : q0.Splits := IsAlgClosed.splits _
    rw [show q = q0.map ι.toRingHom from rfl, hsplits.roots_map ι.toRingHom] at hroots
    obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp hroots
    rw [← hb]
    obtain ⟨p, hp0, hpb⟩ := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic b
    exact ⟨p, hp0, by
      have := congrArg ι hpb
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at this
      exact this⟩
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨P, hP⟩
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y hxy =>
      have hmP : m • (Affine.Point.some x y hxy : (E.toAffine.baseChange ℂ).Point) = 0 := hP
      have hx := hx_alg x y hxy hmP
      have hy := hy_alg x y hxy.1 hx
      obtain ⟨a, ha⟩ := hmem_range x hx
      obtain ⟨b, hb⟩ := hmem_range y hy
      have hab : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular a b := by
        rw [← E.toAffine.baseChange_nonsingular ι.injective]
        change (E.toAffine.baseChange ℂ).Nonsingular (ι a) (ι b)
        rwa [ha, hb]
      refine ⟨⟨Affine.Point.some a b hab, ?_⟩, Subtype.ext ?_⟩
      · rw [AddMonoidHom.mem_ker]
        apply Affine.Point.map_injective ι
        change Affine.Point.map ι (m • Affine.Point.some a b hab) = Affine.Point.map ι 0
        rw [map_nsmul, map_zero]
        have hmap_eq : Affine.Point.map (W' := E.toAffine) ι (Affine.Point.some a b hab) =
            Affine.Point.some x y hxy := by
          rw [Affine.Point.map_some, Affine.Point.some.injEq]
          exact ⟨ha, hb⟩
        rw [hmap_eq, hmP]
      · change Affine.Point.map ι (Affine.Point.some a b hab) = Affine.Point.some x y hxy
        rw [Affine.Point.map_some, Affine.Point.some.injEq]
        exact ⟨ha, hb⟩
  exact ⟨AddEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩⟩

end Part4

private noncomputable def pointAddEquivOfEq {W₁ W₂ : WeierstrassCurve ℂ} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point := by
  subst h; exact AddEquiv.refl _

end LangTrotterH1

theorem OMA.solution : OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1.H1 := by
  classical
  intro E hE n
  have hm : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  let EC : WeierstrassCurve ℂ := E.baseChange ℂ
  haveI : EC.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    simpa [EC, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using
      (algebraMap ℚ ℂ).isUnit_map hE.isUnit
  obtain ⟨τ, hτ_j⟩ := LangTrotterH1.exists_upperHalf_j_eq EC.j
  let L := LangTrotterH1.periodPairOfUpperHalf τ
  letI := LangTrotterH1.curveOfPeriodPair_isElliptic τ
  have hj_eq : EC.j = (LangTrotterH1.curveOfPeriodPair L).j := by
    rw [LangTrotterH1.curveOfPeriodPair_j_eq τ, hτ_j]
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq EC
    (LangTrotterH1.curveOfPeriodPair L) hj_eq
  let e1 : EC.toAffine.Point ≃+ (LangTrotterH1.curveOfPeriodPair L).toAffine.Point :=
    (LangTrotterH1.variableChangeAddEquiv C EC).trans (LangTrotterH1.pointAddEquivOfEq hC)
  let e2 : (ℂ ⧸ L.lattice.toAddSubgroup) ≃+
      (LangTrotterH1.curveOfPeriodPair L).toAffine.Point :=
    LangTrotterH1.weierstrassEquiv τ
  let eC : EC.toAffine.Point ≃+ (ℂ ⧸ L.lattice.toAddSubgroup) := e1.trans e2.symm
  let eTorC : (nsmulAddMonoidHom n.factorial : EC.toAffine.Point →+ _).ker ≃+
      (Fin 2 → ZMod n.factorial) :=
    (LangTrotterH1.kerAddEquivOfAddEquiv eC n.factorial).trans
      (LangTrotterH1.torusTorsionEquiv L n.factorial hm)
  haveI : NeZero n.factorial := ⟨hm⟩
  haveI : Finite (nsmulAddMonoidHom n.factorial : EC.toAffine.Point →+ _).ker :=
    Finite.of_equiv (Fin 2 → ZMod n.factorial) eTorC.symm.toEquiv
  obtain ⟨eQ⟩ := LangTrotterH1.torsionEquivComplex E n.factorial inferInstance
  exact ⟨eQ.trans eTorC⟩
