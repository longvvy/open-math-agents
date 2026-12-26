-- Credit: @longvvy
import OMAReductions.R_oeis_a290015_R1_H1_R1

private def geomSum (c l : ℕ) : ℕ :=
  (List.range l).foldl (fun acc i => acc + c ^ i) 0

private lemma geomSum_eq (c l : ℕ) :
    geomSum c l = ∑ i ∈ Finset.range l, c ^ i := by
  unfold geomSum
  induction l with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, Finset.sum_range_succ]

private def checkRepunit : Bool :=
  (List.range 18).all fun b =>
    if b < 2 then true
    else
      let p := 1 + b + b ^ 2
      if p > 300 || !decide (Nat.Prime p) then true
      else
        (List.range 9).all fun l =>
          if l < 5 || !decide (Nat.Prime l) then true
          else
            (List.range 5).all fun c =>
              if c < 2 then true
              else if geomSum c l == p then (p == 31 || p == 8191) else true

private lemma checkRepunit_true : checkRepunit = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a290015_R1_H1_R1.H1 := by
  intro p b c l hp_le hp hb hc hl hl5 hpb hpcl
  have hpb' : p = 1 + b + b ^ 2 := by
    rw [hpb]
    simp [Finset.sum_range_succ]
  have hb_lt : b < 18 := by nlinarith
  have hcl_ge : c ^ (l - 1) ≤ p := by
    rw [hpcl]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hc_lt : c < 5 := by
    have hc4 : c ^ 4 ≤ c ^ (l - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    by_contra h
    push Not at h
    have : 625 ≤ c ^ 4 := calc 625 = 5 ^ 4 := by norm_num
      _ ≤ c ^ 4 := Nat.pow_le_pow_left h 4
    omega
  have hl_lt : l < 9 := by
    have h2l : 2 ^ (l - 1) ≤ c ^ (l - 1) := Nat.pow_le_pow_left hc (l - 1)
    by_contra h
    push Not at h
    have : 256 ≤ 2 ^ (l - 1) := calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsum_gt : 2 ^ 0 + 2 ^ 1 + 2 ^ 2 + 2 ^ 3 + 2 ^ 4 + 2 ^ 5 + 2 ^ 6 + 2 ^ 7 + 2 ^ 8 ≤ p := by
      rw [hpcl]
      have hsub : Finset.range 9 ⊆ Finset.range l := Finset.range_mono (by omega)
      calc 2 ^ 0 + 2 ^ 1 + 2 ^ 2 + 2 ^ 3 + 2 ^ 4 + 2 ^ 5 + 2 ^ 6 + 2 ^ 7 + 2 ^ 8
          = ∑ i ∈ Finset.range 9, 2 ^ i := by decide
        _ ≤ ∑ i ∈ Finset.range 9, c ^ i := Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left hc i)
        _ ≤ ∑ i ∈ Finset.range l, c ^ i := Finset.sum_le_sum_of_subset hsub
    omega
  have h1 := List.all_eq_true.mp checkRepunit_true b (List.mem_range.mpr hb_lt)
  have hb2 : ¬ b < 2 := by omega
  have hp_not_gt : ¬ (1 + b + b ^ 2 > 300) := by omega
  have hp_pr : decide (Nat.Prime (1 + b + b ^ 2)) = true := decide_eq_true (hpb' ▸ hp)
  simp only [hb2, ↓reduceIte, decide_eq_false hp_not_gt, hp_pr, Bool.not_true, Bool.or_self,
    Bool.false_eq_true] at h1
  have h2 := List.all_eq_true.mp h1 l (List.mem_range.mpr hl_lt)
  have hl5' : ¬ l < 5 := by omega
  have hl_pr : decide (Nat.Prime l) = true := decide_eq_true hl
  simp only [decide_eq_false hl5', hl_pr, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hc_lt)
  have hc2 : ¬ c < 2 := by omega
  have hgeom : (geomSum c l == 1 + b + b ^ 2) = true := by
    rw [beq_iff_eq, geomSum_eq, ← hpcl, hpb']
  simp only [hc2, ↓reduceIte, hgeom, Bool.or_eq_true, beq_iff_eq] at h3
  rw [← hpb'] at h3
  exact h3
