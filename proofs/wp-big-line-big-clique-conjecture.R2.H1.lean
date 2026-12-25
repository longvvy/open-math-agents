import OMAReductions.R_wp_big_line_big_clique_conjecture_R2

-- Credit: @longvvy

namespace OMA.P_wp_big_line_big_clique_conjecture_R2_H1

abbrev P := EuclideanSpace ℝ (Fin 2)

private noncomputable def triArea2 (p q s : P) : ℝ :=
  |(q.ofLp 0 - p.ofLp 0) * (s.ofLp 1 - p.ofLp 1) -
    (q.ofLp 1 - p.ofLp 1) * (s.ofLp 0 - p.ofLp 0)|

private lemma triArea2_nonneg (p q s : P) : 0 ≤ triArea2 p q s :=
  abs_nonneg _

private lemma triArea2_swap12 (p q s : P) : triArea2 q p s = triArea2 p q s := by
  unfold triArea2
  rw [← abs_neg]
  congr 1
  ring

private lemma triArea2_swap23 (p q s : P) : triArea2 p s q = triArea2 p q s := by
  unfold triArea2
  rw [← abs_neg]
  congr 1
  ring

private lemma triArea2_cycle (p q s : P) : triArea2 q s p = triArea2 p q s := by
  unfold triArea2
  congr 1
  ring

private lemma triArea2_eq_zero_of_eq12 {p q s : P} (h : p = q) : triArea2 p q s = 0 := by
  subst h
  simp [triArea2]

private lemma triArea2_eq_zero_of_eq13 {p q s : P} (h : p = s) : triArea2 p q s = 0 := by
  subst h
  simp [triArea2]

private lemma triArea2_eq_zero_of_eq23 {p q s : P} (h : q = s) : triArea2 p q s = 0 := by
  subst h
  unfold triArea2
  have : (q.ofLp 0 - p.ofLp 0) * (q.ofLp 1 - p.ofLp 1) -
      (q.ofLp 1 - p.ofLp 1) * (q.ofLp 0 - p.ofLp 0) = 0 := by ring
  rw [this, abs_zero]

private lemma exists_pos_triArea2_of_not_collinear {S : Finset P}
    (hnc : ¬ Collinear ℝ (S : Set P)) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ s ∈ S, 0 < triArea2 p q s := by
  by_contra h
  push Not at h
  have hzero : ∀ p ∈ S, ∀ q ∈ S, ∀ s ∈ S, triArea2 p q s = 0 := fun p hp q hq s hs =>
    le_antisymm (h p hp q hq s hs) (triArea2_nonneg p q s)
  apply hnc
  by_cases hpair : ∃ p₀ ∈ S, ∃ q₀ ∈ S, p₀ ≠ q₀
  · rcases hpair with ⟨p₀, hp₀, q₀, hq₀, hne⟩
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p₀, q₀ - p₀, ?_⟩
    intro s hs
    have hs' : s ∈ S := hs
    have hdet0 : (q₀.ofLp 0 - p₀.ofLp 0) * (s.ofLp 1 - p₀.ofLp 1) -
        (q₀.ofLp 1 - p₀.ofLp 1) * (s.ofLp 0 - p₀.ofLp 0) = 0 :=
      abs_eq_zero.mp (hzero p₀ hp₀ q₀ hq₀ s hs')
    have hvne : q₀.ofLp 0 - p₀.ofLp 0 ≠ 0 ∨ q₀.ofLp 1 - p₀.ofLp 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      fin_cases i
      · change p₀.ofLp 0 = q₀.ofLp 0; linarith [hall.1]
      · change p₀.ofLp 1 = q₀.ofLp 1; linarith [hall.2]
    rcases hvne with h0 | h1
    · refine ⟨(s.ofLp 0 - p₀.ofLp 0) / (q₀.ofLp 0 - p₀.ofLp 0), ?_⟩
      ext i
      fin_cases i
      · change s.ofLp 0 =
          ((s.ofLp 0 - p₀.ofLp 0) / (q₀.ofLp 0 - p₀.ofLp 0)) * (q₀.ofLp 0 - p₀.ofLp 0) + p₀.ofLp 0
        field_simp [h0]
        ring
      · change s.ofLp 1 =
          ((s.ofLp 0 - p₀.ofLp 0) / (q₀.ofLp 0 - p₀.ofLp 0)) * (q₀.ofLp 1 - p₀.ofLp 1) + p₀.ofLp 1
        field_simp [h0]
        linarith
    · refine ⟨(s.ofLp 1 - p₀.ofLp 1) / (q₀.ofLp 1 - p₀.ofLp 1), ?_⟩
      ext i
      fin_cases i
      · change s.ofLp 0 =
          ((s.ofLp 1 - p₀.ofLp 1) / (q₀.ofLp 1 - p₀.ofLp 1)) * (q₀.ofLp 0 - p₀.ofLp 0) + p₀.ofLp 0
        field_simp [h1]
        linarith
      · change s.ofLp 1 =
          ((s.ofLp 1 - p₀.ofLp 1) / (q₀.ofLp 1 - p₀.ofLp 1)) * (q₀.ofLp 1 - p₀.ofLp 1) + p₀.ofLp 1
        field_simp [h1]
        ring
  · push Not at hpair
    rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · simp [collinear_empty]
    · rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p₀, 0, ?_⟩
      intro s hs
      refine ⟨0, ?_⟩
      simp [hpair s hs p₀ hp₀]

private lemma no_blocker_of_min {S : Finset P} {a b c : P}
    (ha : a ∈ S) (hc : c ∈ S)
    (hpos : 0 < triArea2 a b c)
    (hmin : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, 0 < triArea2 x y z → triArea2 a b c ≤ triArea2 x y z) :
    ∀ r ∈ S, r ∉ openSegment ℝ a b := by
  intro r hr hrseg
  rcases hrseg with ⟨u, v, hu, hv, huv, hr_eq⟩
  have hr0 : r.ofLp 0 - a.ofLp 0 = v * (b.ofLp 0 - a.ofLp 0) := by
    have h0 : u * a.ofLp 0 + v * b.ofLp 0 = r.ofLp 0 := by
      have := congrArg (fun x : P => x.ofLp 0) hr_eq
      simpa using this
    have hu_eq : u = 1 - v := by linarith
    rw [hu_eq] at h0
    linarith
  have hr1 : r.ofLp 1 - a.ofLp 1 = v * (b.ofLp 1 - a.ofLp 1) := by
    have h1 : u * a.ofLp 1 + v * b.ofLp 1 = r.ofLp 1 := by
      have := congrArg (fun x : P => x.ofLp 1) hr_eq
      simpa using this
    have hu_eq : u = 1 - v := by linarith
    rw [hu_eq] at h1
    linarith
  have h_area : triArea2 a r c = v * triArea2 a b c := by
    unfold triArea2
    rw [hr0, hr1]
    have hfac :
        v * (b.ofLp 0 - a.ofLp 0) * (c.ofLp 1 - a.ofLp 1) -
          v * (b.ofLp 1 - a.ofLp 1) * (c.ofLp 0 - a.ofLp 0) =
        v * ((b.ofLp 0 - a.ofLp 0) * (c.ofLp 1 - a.ofLp 1) -
          (b.ofLp 1 - a.ofLp 1) * (c.ofLp 0 - a.ofLp 0)) := by ring
    rw [hfac, abs_mul, abs_of_pos hv]
  have hv_lt : v < 1 := by linarith
  have hpos' : 0 < triArea2 a r c := by
    rw [h_area]
    exact mul_pos hv hpos
  have hlt' : triArea2 a r c < triArea2 a b c := by
    rw [h_area]
    nlinarith
  exact not_lt_of_ge (hmin a ha r hr c hc hpos') hlt'

section MainProof
open scoped Classical

theorem solution_aux : OMA.R_wp_big_line_big_clique_conjecture_R2.H1 := by
  intro k ℓ _ _ hk3
  refine ⟨ℓ, ?_⟩
  intro S hS
  by_cases hcol : Collinear ℝ (S : Set P)
  · left
    obtain ⟨L, hLS, hLcard⟩ := Finset.exists_subset_card_eq hS
    exact ⟨L, hLS, hLcard, hcol.subset (Finset.coe_subset.mpr hLS)⟩
  · right
    obtain ⟨p₀, hp₀, q₀, hq₀, s₀, hs₀, hpos₀⟩ := exists_pos_triArea2_of_not_collinear hcol
    let triples : Finset (P × P × P) :=
      (S ×ˢ (S ×ˢ S)).filter (fun t => 0 < triArea2 t.1 t.2.1 t.2.2)
    have hne : triples.Nonempty := by
      refine ⟨(p₀, q₀, s₀), Finset.mem_filter.mpr ⟨?_, hpos₀⟩⟩
      exact Finset.mem_product.mpr ⟨hp₀, Finset.mem_product.mpr ⟨hq₀, hs₀⟩⟩
    obtain ⟨⟨p, q, s⟩, hmem, hmin_raw⟩ :=
      Finset.exists_min_image triples (fun t => triArea2 t.1 t.2.1 t.2.2) hne
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hpos⟩
    rcases Finset.mem_product.mp hprod with ⟨hp, hqs_prod⟩
    rcases Finset.mem_product.mp hqs_prod with ⟨hq, hs⟩
    have hmin : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, 0 < triArea2 x y z →
        triArea2 p q s ≤ triArea2 x y z := by
      intro x hx y hy z hz hxyz
      have hxmem : (x, y, z) ∈ triples :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hz⟩⟩, hxyz⟩
      exact hmin_raw (x, y, z) hxmem
    have hpq : p ≠ q := fun h => ne_of_gt hpos (triArea2_eq_zero_of_eq12 h)
    have hps : p ≠ s := fun h => ne_of_gt hpos (triArea2_eq_zero_of_eq13 h)
    have hqs : q ≠ s := fun h => ne_of_gt hpos (triArea2_eq_zero_of_eq23 h)
    let T : Finset P := {p, q, s}
    have hTS : T ⊆ S := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hTcard : T.card = 3 := by
      simp [T, hpq, hps, hqs]
    obtain ⟨C, hCT, hCcard⟩ := Finset.exists_subset_card_eq (hTcard ▸ hk3)
    refine ⟨C, hCT.trans hTS, hCcard, ?_⟩
    intro a ha b hb hab r hr
    have haT : a ∈ T := hCT ha
    have hbT : b ∈ T := hCT hb
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at haT hbT
    rcases haT with ha_eq | ha_eq | ha_eq <;> rcases hbT with hb_eq | hb_eq | hb_eq
    · exact absurd (ha_eq.trans hb_eq.symm) hab
    · rw [ha_eq, hb_eq]
      exact no_blocker_of_min hp hs hpos hmin r hr
    · rw [ha_eq, hb_eq]
      have hpos' : 0 < triArea2 p s q := by rwa [triArea2_swap23]
      have hmin' : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, 0 < triArea2 x y z →
          triArea2 p s q ≤ triArea2 x y z := by
        simpa [triArea2_swap23] using hmin
      exact no_blocker_of_min hp hq hpos' hmin' r hr
    · rw [ha_eq, hb_eq]
      have hpos' : 0 < triArea2 q p s := by rwa [triArea2_swap12]
      have hmin' : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, 0 < triArea2 x y z →
          triArea2 q p s ≤ triArea2 x y z := by
        simpa [triArea2_swap12] using hmin
      exact no_blocker_of_min hq hs hpos' hmin' r hr
    · exact absurd (ha_eq.trans hb_eq.symm) hab
    · rw [ha_eq, hb_eq]
      have hpos' : 0 < triArea2 q s p := by rwa [triArea2_cycle]
      have hmin' : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, 0 < triArea2 x y z →
          triArea2 q s p ≤ triArea2 x y z := by
        simpa [triArea2_cycle] using hmin
      exact no_blocker_of_min hq hp hpos' hmin' r hr
    · rw [ha_eq, hb_eq]
      have hpos' : 0 < triArea2 s p q := by
        rw [← triArea2_cycle]; exact hpos
      have hmin' : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, 0 < triArea2 x y z →
          triArea2 s p q ≤ triArea2 x y z := by
        intro x hx y hy z hz hxyz
        rw [← triArea2_cycle]
        exact hmin x hx y hy z hz hxyz
      exact no_blocker_of_min hs hq hpos' hmin' r hr
    · rw [ha_eq, hb_eq]
      have hpos' : 0 < triArea2 s q p := by
        rw [triArea2_swap12, triArea2_cycle]; exact hpos
      have hmin' : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, 0 < triArea2 x y z →
          triArea2 s q p ≤ triArea2 x y z := by
        intro x hx y hy z hz hxyz
        rw [triArea2_swap12, triArea2_cycle]
        exact hmin x hx y hy z hz hxyz
      exact no_blocker_of_min hs hp hpos' hmin' r hr
    · exact absurd (ha_eq.trans hb_eq.symm) hab

end MainProof

end OMA.P_wp_big_line_big_clique_conjecture_R2_H1

theorem OMA.solution : OMA.R_wp_big_line_big_clique_conjecture_R2.H1 :=
  OMA.P_wp_big_line_big_clique_conjecture_R2_H1.solution_aux
