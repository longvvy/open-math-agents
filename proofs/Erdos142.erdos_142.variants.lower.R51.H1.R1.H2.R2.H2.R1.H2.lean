import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1

-- Credit: @longvvy

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2_H2_R1.H2 := by
  refine eventually_atTop.mpr ⟨⌈Real.exp 30⌉₊ + 1, fun N hN c => ?_⟩
  have hNexp : Real.exp 30 ≤ (N : ℝ) := by
    refine (Nat.le_ceil (Real.exp 30)).trans ?_
    exact_mod_cast le_trans (Nat.le_succ _) hN
  have hlog : 30 ≤ log (N : ℝ) := by
    rw [← Real.log_exp 30]
    exact Real.log_le_log (Real.exp_pos 30) hNexp
  have hrpow : log (N : ℝ) ^ (1 + (1 : ℝ)) = log (N : ℝ) ^ 2 := by
    rw [show (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hn1 : 0 < ⌈8 * log (N : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hn2 : 0 < ⌈2 * log (N : ℝ) ^ (1 + (1 : ℝ))⌉₊ := by
    rw [hrpow]
    exact Nat.ceil_pos.mpr (by positivity)
  let T : Finset (Fin ⌈8 * log (N : ℝ)⌉₊ × Fin ⌈2 * log (N : ℝ) ^ (1 + (1 : ℝ))⌉₊) :=
    Finset.univ
  have hTne : T.Nonempty := ⟨⟨⟨0, hn1⟩, ⟨0, hn2⟩⟩, Finset.mem_univ _⟩
  have hT_ub : (T.card : ℝ) ≤ (log (N : ℝ)) ^ 4 := by
    have hcard : T.card = ⌈8 * log (N : ℝ)⌉₊ * ⌈2 * log (N : ℝ) ^ (1 + (1 : ℝ))⌉₊ := by
      simp [T]
    have h1 : (⌈8 * log (N : ℝ)⌉₊ : ℝ) ≤ 9 * log (N : ℝ) := by
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * log (N : ℝ) by linarith)
      linarith
    have h2 : (⌈2 * log (N : ℝ) ^ (1 + (1 : ℝ))⌉₊ : ℝ) ≤ 3 * log (N : ℝ) ^ 2 := by
      rw [hrpow]
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * log (N : ℝ) ^ 2 by positivity)
      have hsq : 1 ≤ log (N : ℝ) ^ 2 := by nlinarith
      linarith
    rw [hcard, Nat.cast_mul]
    calc (⌈8 * log (N : ℝ)⌉₊ : ℝ) * (⌈2 * log (N : ℝ) ^ (1 + (1 : ℝ))⌉₊ : ℝ)
        ≤ (9 * log (N : ℝ)) * (3 * log (N : ℝ) ^ 2) :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)
      _ = 27 * log (N : ℝ) ^ 3 := by ring
      _ ≤ log (N : ℝ) * log (N : ℝ) ^ 3 := by
            nlinarith [show 0 ≤ log (N : ℝ) ^ 3 by positivity]
      _ = log (N : ℝ) ^ 4 := by ring
  let S := Finset.Icc 1 N
  have hfib : S.card = ∑ y ∈ T, (S.filter (fun x => c x = y)).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  have hex : ∃ y ∈ T, S.card ≤ (S.filter (fun x => c x = y)).card * T.card := by
    by_contra! hlt
    have hsum : ∑ y ∈ T, (S.filter (fun x => c x = y)).card * T.card < ∑ _y ∈ T, S.card :=
      Finset.sum_lt_sum_of_nonempty hTne (fun y hy => hlt y hy)
    rw [← Finset.sum_mul, ← hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact lt_irrefl _ hsum
  obtain ⟨y, _, hy⟩ := hex
  refine ⟨S.filter (fun x => c x = y), Finset.filter_subset _ _, ?_, fun a ha b hb => ?_⟩
  · have hS_card : S.card = N := by simp [S]
    rw [hS_card] at hy
    have hyR : (N : ℝ) ≤ ((S.filter (fun x => c x = y)).card : ℝ) * (T.card : ℝ) := by
      exact_mod_cast hy
    exact hyR.trans (mul_le_mul_of_nonneg_left hT_ub (Nat.cast_nonneg _))
  · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
