import OMAReductions.R_wp_varieties_R3

-- Credit: @longvvy

/-!
# Orders of nonvanishing for polynomial germs

We compare the two sets of orders before taking their infima. On the analytic
side one more derivative can be tested by fixing its last argument to each
coordinate vector. On the algebraic side, the corresponding formal partial
derivative lowers the exponent of that coordinate by one, without cancellation.
-/

namespace OriginDegree

open MvPolynomial
open scoped ContDiff

noncomputable section

variable {n : ℕ}

private abbrev polyFun (P : MvPolynomial (Fin n) ℂ) : (Fin n → ℂ) → ℂ :=
  fun z => eval z P

private theorem smooth (P : MvPolynomial (Fin n) ℂ) :
    ContDiff ℂ ∞ (polyFun P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    unfold polyFun
    simp only [eval_C]
    exact contDiff_const
  | add P Q hP hQ =>
    unfold polyFun
    simp only [map_add]
    exact hP.add hQ
  | mul_X P j hP =>
    unfold polyFun
    simp only [map_mul, eval_X]
    exact hP.mul (contDiff_apply ℂ ℂ j)

private theorem diffAt (P : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    DifferentiableAt ℂ (polyFun P) z :=
  (smooth P).differentiable (by simp) z

/-- Formal differentiation computes the derivative along a coordinate axis. -/
private theorem along_axis (i : Fin n) (P : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    fderiv ℂ (polyFun P) z (Pi.single i 1) = polyFun (pderiv i P) z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    unfold polyFun
    simp
  | add P Q hP hQ =>
    unfold polyFun
    simp only [map_add]
    rw [fderiv_fun_add (diffAt P z) (diffAt Q z), add_apply,
      hP, hQ]
  | mul_X P j hP =>
    have hj := hasFDerivAt_apply (𝕜 := ℂ) j z
    unfold polyFun
    simp only [map_mul, eval_X, pderiv_mul, map_add]
    rw [fderiv_fun_mul (diffAt P z) hj.differentiableAt, hj.fderiv,
      add_apply, smul_apply, smul_apply, hP]
    by_cases h : j = i
    · subst j
      simp [polyFun, add_comm, mul_comm]
    · simp [polyFun, pderiv_X_of_ne h, Pi.single_eq_of_ne h, mul_comm]

/-- Fixing the last slot first makes it possible to induct on the other slots. -/
private theorem fix_last (P : MvPolynomial (Fin n) ℂ) (k : ℕ)
    (m : Fin k → (Fin n → ℂ)) (i : Fin n) :
    iteratedFDeriv ℂ k (polyFun (pderiv i P)) 0 m =
      iteratedFDeriv ℂ k (fderiv ℂ (polyFun P)) 0 m (Pi.single i 1) := by
  have h : polyFun (pderiv i P) =
      fun z => fderiv ℂ (polyFun P) z (Pi.single i 1) :=
    funext fun z => (along_axis i P z).symm
  rw [h]
  have hd : ContDiff ℂ ∞ (fderiv ℂ (polyFun P)) :=
    (smooth P).fderiv_right (by simp)
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)
  exact iteratedFDeriv_clm_apply_const_apply hd hk

/-- A linear functional is detected by the coordinate vectors, also in dimension zero. -/
private theorem axes_detect (L : (Fin n → ℂ) →L[ℂ] ℂ)
    (h : ∀ i, L (Pi.single i 1) = 0) (v : Fin n → ℂ) : L v = 0 := by
  have expand : v = ∑ i, v i • (Pi.single i 1 : Fin n → ℂ) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  rw [expand, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h i, smul_zero]

private theorem next_order (P : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    iteratedFDeriv ℂ (k + 1) (polyFun P) 0 ≠ 0 ↔
      ∃ i, iteratedFDeriv ℂ k (polyFun (pderiv i P)) 0 ≠ 0 := by
  constructor
  · intro h
    by_contra! hz
    apply h
    ext m
    rw [iteratedFDeriv_succ_apply_right, zero_apply]
    apply axes_detect
    intro i
    rw [← fix_last, hz i, zero_apply]
  · rintro ⟨i, hi⟩ hz
    apply hi
    ext m
    have hm := DFunLike.congr_fun hz (Fin.snoc m (Pi.single i 1))
    rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last,
      zero_apply] at hm
    rw [fix_last, zero_apply]
    exact hm

/-- In characteristic zero the multiplier `m i + 1` never kills a coefficient. -/
private theorem partial_support (P : MvPolynomial (Fin n) ℂ)
    (i : Fin n) (m : Fin n →₀ ℕ) :
    m ∈ (pderiv i P).support ↔ m + Finsupp.single i 1 ∈ P.support := by
  have hc : (m i : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero (m i))
  rw [mem_support_iff, coeff_pderiv, mem_support_iff, mul_ne_zero_iff]
  exact and_iff_left hc

private theorem next_degree (P : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    (∃ i, ∃ m ∈ (pderiv i P).support, m.degree = k) ↔
      ∃ m ∈ P.support, m.degree = k + 1 := by
  constructor
  · rintro ⟨i, m, hm, hd⟩
    refine ⟨_, (partial_support P i m).mp hm, ?_⟩
    rw [map_add, Finsupp.degree_single, hd]
  · rintro ⟨m, hm, hd⟩
    have hn : m ≠ 0 := by
      intro h
      rw [h, map_zero] at hd
      exact Nat.succ_ne_zero k hd.symm
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    let m' := m - Finsupp.single i 1
    have he : m' + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
    refine ⟨i, m', (partial_support P i m').mpr (by rwa [he]), ?_⟩
    have hdeg := congrArg Finsupp.degree he
    rw [map_add, Finsupp.degree_single, hd] at hdeg
    exact Nat.add_right_cancel hdeg

private theorem order_zero (P : MvPolynomial (Fin n) ℂ) :
    iteratedFDeriv ℂ 0 (polyFun P) 0 ≠ 0 ↔
      ∃ m ∈ P.support, m.degree = 0 := by
  have h : polyFun P 0 = coeff 0 P := by
    rw [polyFun, eval_zero, constantCoeff_eq]
  simp only [Finsupp.degree_eq_zero_iff, exists_eq_right, mem_support_iff]
  constructor
  · intro hn hz
    apply hn
    ext m
    rw [iteratedFDeriv_zero_apply, h, hz, zero_apply]
  · intro hn hz
    apply hn
    have he := DFunLike.congr_fun hz (fun _ => 0)
    rwa [iteratedFDeriv_zero_apply, h, zero_apply] at he

theorem order_iff_degree (P : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    iteratedFDeriv ℂ k (polyFun P) 0 ≠ 0 ↔
      ∃ m ∈ P.support, m.degree = k := by
  induction k generalizing P with
  | zero => exact order_zero P
  | succ k ih =>
    rw [next_order, ← next_degree]
    exact exists_congr fun i => ih (pderiv i P)

end

end OriginDegree

theorem OMA.solution : OMA.R_wp_varieties_R3.H2 := by
  intro n P
  unfold OMA.S_wp_varieties.multiplicity
  apply congrArg sInf
  exact Set.ext fun k => OriginDegree.order_iff_degree P k
