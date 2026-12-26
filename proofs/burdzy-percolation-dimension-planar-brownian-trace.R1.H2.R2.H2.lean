-- Credit: @longvvy
import OMAReductions.R_burdzy_percolation_dimension_planar_brownian_trace_R1_H2_R2

open Set Filter Topology

theorem OMA.solution :
    OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1_H2_R2.H2 := by
  intro K w hK happrox
  choose f hfK hf using happrox
  have hle : Filter.map f Filter.atTop ≤ Filter.principal K :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hfK))
  obtain ⟨γ, hγK, hcl⟩ := hK hle
  refine ⟨γ, hγK, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hU : {g : _ → _ | dist (g t) (γ t) < ε / 2} ∈ 𝓝 γ :=
    (continuous_apply t).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (γ t) (half_pos hε))
  have hN_ev : ∀ᶠ m : ℕ in Filter.atTop, 1 / ((m : ℝ) + 1) < ε / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have hN' : 2 / ε < (m : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hm)
    have hmul := (div_lt_iff₀ hε).mp hN'
    linarith
  have hV : {g | ∃ m : ℕ, f m = g ∧ 1 / ((m : ℝ) + 1) < ε / 2} ∈ Filter.map f Filter.atTop :=
    Filter.eventually_map.mpr (hN_ev.mono fun m hm => ⟨m, rfl, hm⟩)
  obtain ⟨g, hg_dist, m, rfl, hm_large⟩ :=
    Filter.NeBot.nonempty_of_mem (hf := hcl)
      (Filter.inter_mem (Filter.mem_inf_of_left hU) (Filter.mem_inf_of_right hV))
  obtain ⟨r, hr⟩ := hf m t
  refine ⟨w r, ⟨r, rfl⟩, ?_⟩
  calc dist (γ t) (w r) ≤ dist (γ t) (f m t) + dist (f m t) (w r) := dist_triangle _ _ _
    _ = dist (f m t) (γ t) + dist (f m t) (w r) := by rw [dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hg_dist (hr.trans hm_large.le)
    _ = ε := add_halves ε
