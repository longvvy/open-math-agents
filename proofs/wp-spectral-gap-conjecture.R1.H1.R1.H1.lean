-- Credit: @longvvy
import OMAReductions.R_wp_spectral_gap_conjecture_R1_H1_R1

namespace OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1

open Filter MeasureTheory OMA.S_wp_spectral_gap_conjecture
open scoped Matrix

noncomputable section

local instance : MeasurableSpace SU2 := borel SU2

local instance : BorelSpace SU2 := ⟨rfl⟩

private def r5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)

private lemma r5_ne_zero : r5 ≠ 0 := by
  unfold r5
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'

private lemma r5_sq : r5 ^ 2 = 5 := by
  unfold r5
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

private lemma conj_r5 : (starRingEnd ℂ) r5 = r5 := by
  unfold r5
  exact Complex.conj_ofReal _

private def mat0 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + 2 * Complex.I) / r5, 0; 0, (1 - 2 * Complex.I) / r5]

private def mat1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / r5, 2 / r5; (-2) / r5, 1 / r5]

private lemma mat0_mem_SU2 : mat0 ∈ SU2 := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  have hr : r5 ≠ 0 := r5_ne_zero
  have hsq : r5 ^ 2 = 5 := r5_sq
  have hst : (starRingEnd ℂ) r5 = r5 := conj_r5
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat0, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two, hst, map_ofNat]
    · field_simp [hr]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -4 * hI + hsq.symm
    · field_simp [hr]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -4 * hI + hsq.symm
  · simp only [mat0, Matrix.det_fin_two_of, mul_zero, sub_zero]
    field_simp [hr]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -4 * hI + hsq.symm

private lemma mat1_mem_SU2 : mat1 ∈ SU2 := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  have hr : r5 ≠ 0 := r5_ne_zero
  have hsq : r5 ^ 2 = 5 := r5_sq
  have hst : (starRingEnd ℂ) r5 = r5 := conj_r5
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat1, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two, hst, map_ofNat]
    · field_simp [hr]; linear_combination hsq.symm
    · ring
    · ring
    · field_simp [hr]; linear_combination hsq.symm
  · simp only [mat1, Matrix.det_fin_two_of]
    field_simp [hr]
    linear_combination hsq.symm

private def u0 : SU2 := ⟨mat0, mat0_mem_SU2⟩

private def u1 : SU2 := ⟨mat1, mat1_mem_SU2⟩

private def U₀ : Fin 2 → SU2 := ![u0, u1]

private lemma U₀_not_comm : U₀ 0 * U₀ 1 ≠ U₀ 1 * U₀ 0 := by
  intro h
  have hval : (U₀ 0 : Matrix (Fin 2) (Fin 2) ℂ) * (U₀ 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (U₀ 1 : Matrix (Fin 2) (Fin 2) ℂ) * (U₀ 0 : Matrix (Fin 2) (Fin 2) ℂ) :=
    congrArg Subtype.val h
  have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hval
  simp only [U₀, u0, u1, Matrix.cons_val_zero, Matrix.cons_val_one,
    mat0, mat1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_fin_one,
    zero_mul, add_zero] at hent
  have hr : r5 ≠ 0 := r5_ne_zero
  have hsq : r5 ^ 2 = 5 := r5_sq
  have h5 : ((1 + 2 * Complex.I) / r5) * (2 / r5) = (2 + 4 * Complex.I) / 5 := by
    field_simp [hr]; rw [hsq]; ring
  have h5' : (2 / r5) * ((1 - 2 * Complex.I) / r5) = (2 - 4 * Complex.I) / 5 := by
    field_simp [hr]; rw [hsq]; ring
  rw [h5, h5'] at hent
  have him := congrArg Complex.im hent
  norm_num at him

private lemma open_pi_pos (μ : Measure SU2) (hHaar : μ.IsHaarMeasure)
    (hProb : IsProbabilityMeasure μ) (O : Set (Fin 2 → SU2))
    (hO : IsOpen O) (hU : U₀ ∈ O) :
    0 < (Measure.pi (fun _ : Fin 2 => μ)) O := by
  have : μ.IsHaarMeasure := hHaar
  have : IsProbabilityMeasure μ := hProb
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hO U₀ hU
  let V : Fin 2 → Set SU2 := fun i => if i ∈ I then u i else Set.univ
  have hV_open : ∀ i : Fin 2, IsOpen (V i) := by
    intro i; dsimp only [V]; split_ifs with hi
    · exact (hu i hi).1
    · exact isOpen_univ
  have hV_mem : ∀ i : Fin 2, U₀ i ∈ V i := by
    intro i; dsimp only [V]; split_ifs with hi
    · exact (hu i hi).2
    · exact Set.mem_univ _
  have hV_sub : Set.pi Set.univ V ⊆ O := by
    intro f hf
    apply hsub
    intro i hi
    have hfi : f i ∈ V i := hf i (Set.mem_univ i)
    dsimp only [V] at hfi
    rwa [if_pos (Finset.mem_coe.mp hi)] at hfi
  have hpos_i : ∀ i : Fin 2, 0 < μ (V i) := fun i =>
    (hV_open i).measure_pos μ ⟨U₀ i, hV_mem i⟩
  have hpi : (Measure.pi (fun _ : Fin 2 => μ)) (Set.pi Set.univ V) = ∏ i : Fin 2, μ (V i) :=
    Measure.pi_pi _ V
  have hprod_pos : 0 < ∏ i : Fin 2, μ (V i) := by
    rw [Fin.prod_univ_two]
    exact ENNReal.mul_pos (hpos_i 0).ne' (hpos_i 1).ne'
  exact lt_of_lt_of_le (hpi ▸ hprod_pos) (measure_mono hV_sub)

end

end OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1

theorem OMA.solution : OMA.R_wp_spectral_gap_conjecture_R1_H1_R1.H1 := by
  refine ⟨OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1.U₀,
    OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1.U₀_not_comm, ?_, ?_,
    OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1.open_pi_pos⟩
  · simp [OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1.U₀,
      OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1.u0,
      OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1.mat0,
      OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1.r5]
  · simp [OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1.U₀,
      OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1.u1,
      OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1.mat1,
      OMA.Proof_wp_spectral_gap_conjecture_R1_H1_R1_H1.r5]
