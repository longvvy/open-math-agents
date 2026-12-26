-- Credit: @longvvy
-- Uses `segre_logHeight` from `reductions/matsuzawa-height-decay-on-dense-orbits.R1.lean` (by @bigdegenenergy).
import OMAReductions.R_matsuzawa_height_decay_on_dense_orbits_R1

open OMA.S_matsuzawa_height_decay_on_dense_orbits
open OMA.R_matsuzawa_height_decay_on_dense_orbits_R1
open Filter Topology Height

theorem OMA.solution : OMA.R_matsuzawa_height_decay_on_dense_orbits_R1.H1 := by
  intro K _ _ p q hp hpq u v hu1 hlogv c hc a F
  classical
  have hv_ne : v ≠ 0 := fun h => by
    rw [h, logHeight_zero] at hlogv
    exact lt_irrefl 0 hlogv
  have hF_hom : ∀ j : Fin 3, (F j).IsHomogeneous 1 := by
    intro j
    fin_cases j
    · exact MvPolynomial.isHomogeneous_X K (2 : Fin 4)
    · exact MvPolynomial.isHomogeneous_X K (3 : Fin 4)
    · exact (MvPolynomial.isHomogeneous_X K (1 : Fin 4)).sub
        (MvPolynomial.isHomogeneous_X K (0 : Fin 4))
  obtain ⟨C, hC_bound⟩ := logHeight_eval_le' hF_hom
  have hlog_a : ∀ n : ℕ, logHeight (a n) = (p : ℝ) ^ n * logHeight u + (q : ℝ) ^ n * logHeight v := by
    intro n
    have hU : u ^ (p ^ n) ≠ 0 := fun h => pow_ne_zero (p ^ n) hu1 (congrFun h 1)
    have hV : v ^ (q ^ n) ≠ 0 := fun h => hv_ne (funext fun j => eq_zero_of_pow_eq_zero (congrFun h j))
    dsimp only [a]
    rw [logHeight_smul_eq_logHeight _ (hc n)]
    simpa only [logHeight_pow, Nat.cast_pow, Pi.pow_apply] using segre_logHeight (u ^ (p ^ n)) (v ^ (q ^ n)) hU hV
  have hF_lower : ∀ n : ℕ, (q : ℝ) ^ n * logHeight v ≤ logHeight (fun j => MvPolynomial.eval (a n) (F j)) := by
    intro n
    let emb : Fin 2 → Fin 3 := Fin.castSucc
    have hcomp : (fun j => MvPolynomial.eval (a n) (F j)) ∘ emb = (c n * u 1 ^ (p ^ n)) • (v ^ (q ^ n)) := by
      ext i
      fin_cases i <;> simp [emb, F, a, mul_assoc]
    have hle := logHeight_comp_le emb (fun j => MvPolynomial.eval (a n) (F j))
    rw [hcomp, logHeight_smul_eq_logHeight _ (mul_ne_zero (hc n) (pow_ne_zero _ hu1)),
      logHeight_pow, Nat.cast_pow] at hle
    exact hle
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq_pos : (0 : ℝ) < q := by linarith
  have hpq_lt1 : (p : ℝ) / q < 1 := (div_lt_one hq_pos).2 (by exact_mod_cast hpq)
  have hinvq_lt1 : (1 : ℝ) / q < 1 := (div_lt_one hq_pos).2 hq_gt1
  have ht1 : Tendsto (fun n : ℕ => ((p : ℝ) / q) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hpq_lt1
  have ht2 : Tendsto (fun n : ℕ => ((1 : ℝ) / q) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinvq_lt1
  have hupper_lim : Tendsto (fun n : ℕ => ((p : ℝ) / q) ^ n * (logHeight u / logHeight v) +
      ((1 : ℝ) / q) ^ n * (max C 0 / logHeight v)) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using
      (ht1.mul_const (logHeight u / logHeight v)).add (ht2.mul_const (max C 0 / logHeight v))
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (squeeze_zero (fun _ => abs_nonneg _) ?_ hupper_lim)
  intro n
  have hqv_pos : 0 < (q : ℝ) ^ n * logHeight v := mul_pos (pow_pos hq_pos n) hlogv
  have hpu_nonneg : 0 ≤ (p : ℝ) ^ n * logHeight u := mul_nonneg (by positivity) (logHeight_nonneg u)
  have hH_ge : (q : ℝ) ^ n * logHeight v ≤ heightH (a n) := by
    unfold heightH
    rw [hlog_a n]
    exact le_trans (le_add_of_nonneg_left hpu_nonneg) (le_max_right _ _)
  have hY_abs : |heightY 1 F (a n)| ≤ (p : ℝ) ^ n * logHeight u + max C 0 := by
    have hlow := hC_bound (a n)
    have hupp := hF_lower n
    simp only [heightY, Nat.cast_one, one_mul] at hlow ⊢
    rw [hlog_a n] at hlow ⊢
    rw [abs_le]
    constructor <;> linarith [le_max_left C 0, le_max_right C 0]
  change |heightY 1 F (a n) / heightH (a n)| ≤ _
  rw [abs_div, abs_of_pos (hqv_pos.trans_le hH_ge)]
  calc
    |heightY 1 F (a n)| / heightH (a n)
        ≤ ((p : ℝ) ^ n * logHeight u + max C 0) / ((q : ℝ) ^ n * logHeight v) :=
      div_le_div₀ (by positivity) hY_abs hqv_pos hH_ge
    _ = ((p : ℝ) / q) ^ n * (logHeight u / logHeight v) +
          ((1 : ℝ) / q) ^ n * (max C 0 / logHeight v) := by
      simp only [div_pow, one_pow]
      field_simp [hq_pos.ne', hlogv.ne']
