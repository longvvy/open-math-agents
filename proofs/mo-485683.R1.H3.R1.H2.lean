import OMAReductions.R_mo_485683_R1_H3_R1
import Mathlib

-- Credit: @longvvy

open Filter Topology
open scoped ENNReal

theorem OMA.solution : OMA.R_mo_485683_R1_H3_R1.H2 := by
  intro f c hcont hrat t ht
  by_cases hc : c = ⊤
  · subst hc
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos t)).ne']
    exact le_top
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hF : ContinuousOn (fun x : ℝ => ∑ n ∈ s, ENNReal.ofReal (f x n).re) (Set.Ioo 0 2) :=
    continuousOn_finsetSum s fun n _ =>
      ENNReal.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn (hcont n))
  have hG_eq : ∀ x : ℝ, ENNReal.ofReal (Real.exp x) * c =
      ENNReal.ofReal (Real.exp x * c.toReal) := fun x => by
    rw [ENNReal.ofReal_mul (Real.exp_pos x).le, ENNReal.ofReal_toReal hc]
  have hG : ContinuousOn (fun x : ℝ => ENNReal.ofReal (Real.exp x) * c) (Set.Ioo 0 2) := by
    simp_rw [hG_eq]
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.continuousOn.mul continuousOn_const)
  have hle : ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo 0 2 →
      (∑ n ∈ s, ENNReal.ofReal (f q n).re) ≤ ENNReal.ofReal (Real.exp q) * c := fun q hq =>
    (ENNReal.sum_le_tsum s).trans (hrat q hq)
  let A : Set ℝ := {x : ℝ | x ∈ Set.Ioo 0 2 ∧
    (∑ n ∈ s, ENNReal.ofReal (f x n).re) ≤ ENNReal.ofReal (Real.exp x) * c}
  have hmem : t ∈ closure A := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
    obtain ⟨q, hq⟩ := exists_rat_btwn (show t - min (ε / 2) (δ / 2) < t by
      have : 0 < min (ε / 2) (δ / 2) := lt_min (half_pos hε) (half_pos hδpos)
      linarith)
    have hdist : dist t (q : ℝ) < min (ε / 2) (δ / 2) := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hq.2])]
      linarith [hq.1]
    have hqIoo : (q : ℝ) ∈ Set.Ioo 0 2 :=
      hδball (by
        rw [Metric.mem_ball, dist_comm]
        exact (hdist.trans_le (min_le_right _ _)).trans (half_lt_self hδpos))
    refine ⟨q, ⟨hqIoo, hle q hqIoo⟩,
      (hdist.trans_le (min_le_left _ _)).trans (half_lt_self hε)⟩
  haveI : (𝓝[A] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have hsub : A ⊆ Set.Ioo 0 2 := fun _ hx => hx.1
  exact le_of_tendsto_of_tendsto
    ((hF t ht).mono_left (nhdsWithin_mono t hsub))
    ((hG t ht).mono_left (nhdsWithin_mono t hsub))
    (eventually_nhdsWithin_of_forall fun _ hx => hx.2)
