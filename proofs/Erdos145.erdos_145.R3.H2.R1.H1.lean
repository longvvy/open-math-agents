-- Credit: @GusEllerm
-- Credit: @bigdegenenergy
-- Credit: @longvvy
import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1

open Erdos145 Finset

namespace OMA.P_Erdos145_R3_H2_R1_H1

/-- Chebyshev-type bound: a dyadic shell contains at most `2^(j+2)/j` primes. -/
lemma shell_card (j : ℕ) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ 2 ^ j ≤ p ∧ p < 2 ^ (j + 1)) :
    j * F.card ≤ 2 ^ (j + 2) := by
  have h1 : (2 ^ j) ^ F.card ≤ ∏ p ∈ F, p :=
    Finset.pow_card_le_prod F (fun p => p) (2 ^ j) (fun p hp => (hF p hp).2.1)
  have h2 : ∏ p ∈ F, p ≤ primorial (2 ^ (j + 1)) := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      obtain ⟨hpp, _, hlt⟩ := hF p hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpp⟩
    · intro i hi _
      exact (mem_filter.mp hi).2.one_lt.le
  have h3 := primorial_le_four_pow (2 ^ (j + 1))
  have h4 : (2 : ℕ) ^ (j * F.card) ≤ 2 ^ (2 ^ (j + 2)) := by
    calc (2 : ℕ) ^ (j * F.card) = (2 ^ j) ^ F.card := by rw [pow_mul]
      _ ≤ 4 ^ (2 ^ (j + 1)) := h1.trans (h2.trans h3)
      _ = 2 ^ (2 ^ (j + 2)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        ring
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h4

lemma telescope (K : ℕ) :
    ∑ j ∈ range (K + 1), (if j = 0 then (0 : ℝ) else 4 / ((j : ℝ) * ((j : ℝ) + 1))) =
      4 - 4 / ((K : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    simp only [Nat.succ_ne_zero, if_false]
    push_cast
    field_simp
    ring

lemma sum_primes_le (N : ℕ) :
    ∑ p ∈ (range N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) ≤ 4 := by
  set T := (range N).filter Nat.Prime with hT
  have hmaps : ∀ p ∈ T, Nat.log 2 p ∈ range (Nat.log 2 N + 1) := by
    intro p hp
    obtain ⟨hpN, _⟩ := mem_filter.mp hp
    rw [mem_range] at hpN ⊢
    have := Nat.log_mono_right (b := 2) hpN.le
    omega
  rw [← sum_fiberwise_of_maps_to hmaps
    (fun p : ℕ => (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)))]
  let hh : ℕ → ℝ := fun j => if j = 0 then 0 else 4 / ((j : ℝ) * ((j : ℝ) + 1))
  have hfib : ∀ j ∈ range (Nat.log 2 N + 1),
      ∑ p ∈ T.filter (fun p => Nat.log 2 p = j), (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))
        ≤ hh j := by
    intro j _
    by_cases h0 : j = 0
    · subst h0
      have : ∑ p ∈ T.filter (fun p => Nat.log 2 p = 0),
          (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exfalso
        obtain ⟨hpT, hlog⟩ := mem_filter.mp hp
        have hp2 := (mem_filter.mp hpT).2.two_le
        have := Nat.log_pos (b := 2) (by norm_num) hp2
        omega
      rw [this]
      simp [hh]
    · set F := T.filter (fun p => Nat.log 2 p = j) with hF
      have hFp : ∀ p ∈ F, p.Prime ∧ 2 ^ j ≤ p ∧ p < 2 ^ (j + 1) := by
        intro p hp
        obtain ⟨hpT, hlog⟩ := mem_filter.mp hp
        have hpp := (mem_filter.mp hpT).2
        refine ⟨hpp, ?_, ?_⟩
        · have := Nat.pow_log_le_self 2 hpp.ne_zero
          rwa [hlog] at this
        · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
          rwa [hlog] at this
      have hcard := shell_card j F hFp
      have hterm : ∀ p ∈ F, (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) ≤
          1 / ((2 : ℝ) ^ j * ((j : ℝ) + 1)) := by
        intro p hp
        obtain ⟨hpT, hlog⟩ := mem_filter.mp hp
        rw [hlog]
        have h2j : (2 : ℝ) ^ j ≤ p := by exact_mod_cast (hFp p hp).2.1
        have hpos : (0 : ℝ) < 2 ^ j := by positivity
        apply one_div_le_one_div_of_le
        · positivity
        · exact mul_le_mul_of_nonneg_right h2j (by positivity)
      have hsum := Finset.sum_le_card_nsmul F _ _ hterm
      rw [nsmul_eq_mul] at hsum
      have hj : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have hc : (F.card : ℝ) * j ≤ 4 * 2 ^ j := by
        have : j * F.card ≤ 4 * 2 ^ j := by
          calc j * F.card ≤ 2 ^ (j + 2) := hcard
            _ = 4 * 2 ^ j := by ring
        have h' : ((j * F.card : ℕ) : ℝ) ≤ ((4 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h'
        linarith
      refine hsum.trans ?_
      simp only [hh, h0, if_false]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
  calc _ ≤ ∑ j ∈ range (Nat.log 2 N + 1), hh j := sum_le_sum hfib
    _ = 4 - 4 / (((Nat.log 2 N : ℕ) : ℝ) + 1) := telescope _
    _ ≤ 4 := by
      have : (0 : ℝ) ≤ 4 / (((Nat.log 2 N : ℕ) : ℝ) + 1) := by positivity
      linarith

lemma core (m G : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, ∃ p q : ℕ, p.Prime ∧ s n < p ^ 2 * q ∧ p ^ 2 * q < s (n + 1) ∧
      (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) ≤ p ∧ s (n + 1) ≤ G) :
    ∑ n ∈ S, ((s (n + 1) - s n : ℕ) : ℝ) ^ m ≤ 4 * G := by
  choose! P Q hP using hS
  set T := (range (G + 1)).filter Nat.Prime with hT
  have hmaps : ∀ n ∈ S, P n ∈ T := by
    intro n hn
    obtain ⟨hpp, h1, h2, h3, h4⟩ := hP n hn
    refine mem_filter.mpr ⟨mem_range.mpr ?_, hpp⟩
    have hp1 : P n ≤ P n ^ 2 := by
      have := hpp.pos
      nlinarith
    have hq : P n ^ 2 ≤ P n ^ 2 * Q n := by
      apply Nat.le_mul_of_pos_right
      rcases Nat.eq_zero_or_pos (Q n) with h | h
      · rw [h] at h1; simp at h1
      · exact h
    omega
  rw [← sum_fiberwise_of_maps_to hmaps (fun n : ℕ => ((s (n + 1) - s n : ℕ) : ℝ) ^ m)]
  have hbound : ∀ p ∈ T, ∑ n ∈ S.filter (fun n => P n = p), ((s (n + 1) - s n : ℕ) : ℝ) ^ m ≤
      (G : ℝ) * (1 / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))) := by
    intro p hpT
    have hpp : p.Prime := (mem_filter.mp hpT).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hL : (0 : ℝ) < (Nat.log 2 p : ℝ) + 1 := by positivity
    set Sp := S.filter (fun n => P n = p) with hSp
    -- cardinality bound
    have hcardN : Sp.card * p ^ 2 ≤ G := by
      have hmap : ∀ n ∈ Sp, Q n ∈ Icc 1 (G / p ^ 2) := by
        intro n hn
        obtain ⟨hnS, hPn⟩ := mem_filter.mp hn
        obtain ⟨_, h1, h2, h3, h4⟩ := hP n hnS
        rw [hPn] at h1 h2
        have hq1 : 1 ≤ Q n := by
          rcases Nat.eq_zero_or_pos (Q n) with h | h
          · rw [h] at h1; simp at h1
          · exact h
        refine mem_Icc.mpr ⟨hq1, ?_⟩
        rw [Nat.le_div_iff_mul_le (pow_pos hpp.pos 2)]
        have : p ^ 2 * Q n ≤ G := by omega
        linarith [mul_comm (Q n) (p ^ 2)]
      have hinj : Set.InjOn Q Sp := by
        intro n hn n' hn' hq
        obtain ⟨hnS, hPn⟩ := mem_filter.mp hn
        obtain ⟨hnS', hPn'⟩ := mem_filter.mp hn'
        obtain ⟨_, h1, h2, _, _⟩ := hP n hnS
        obtain ⟨_, h1', h2', _, _⟩ := hP n' hnS'
        rw [hPn] at h1 h2
        rw [hPn'] at h1' h2'
        have hmono := (Nat.nth_strictMono Nat.squarefree_infinite).monotone
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have h5 : s (n + 1) ≤ s n' := hmono (by omega)
          rw [hq] at h2
          omega
        · have h5 : s (n' + 1) ≤ s n := hmono (by omega)
          rw [← hq] at h2'
          omega
      have := Finset.card_le_card_of_injOn Q hmap hinj
      rw [Nat.card_Icc] at this
      have h2 : (G / p ^ 2) * p ^ 2 ≤ G := Nat.div_mul_le_self G (p ^ 2)
      calc Sp.card * p ^ 2 ≤ (G / p ^ 2 + 1 - 1) * p ^ 2 := Nat.mul_le_mul_right _ this
        _ = (G / p ^ 2) * p ^ 2 := by simp
        _ ≤ G := h2
    have hcard : (Sp.card : ℝ) * (p : ℝ) ^ 2 ≤ G := by exact_mod_cast hcardN
    -- termwise bound
    have hterm : ∀ n ∈ Sp, ((s (n + 1) - s n : ℕ) : ℝ) ^ m ≤
        (p : ℝ) / ((Nat.log 2 p : ℝ) + 1) := by
      intro n hn
      obtain ⟨hnS, hPn⟩ := mem_filter.mp hn
      obtain ⟨_, _, _, h3, _⟩ := hP n hnS
      rw [hPn] at h3
      have h3' : ((s (n + 1) - s n : ℕ) : ℝ) ^ m * ((Nat.log 2 p : ℝ) + 1) ≤ p := by
        exact_mod_cast h3
      rw [le_div_iff₀ hL]
      exact h3'
    have hsum := Finset.sum_le_card_nsmul Sp _ _ hterm
    rw [nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    calc (Sp.card : ℝ) * ((p : ℝ) / ((Nat.log 2 p : ℝ) + 1))
        = ((Sp.card : ℝ) * (p : ℝ) ^ 2) * (1 / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))) := by
          field_simp
      _ ≤ G * (1 / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  calc _ ≤ ∑ p ∈ T, (G : ℝ) * (1 / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1))) := sum_le_sum hbound
    _ = (G : ℝ) * ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) * ((Nat.log 2 p : ℝ) + 1)) := by rw [← mul_sum]
    _ ≤ (G : ℝ) * 4 := mul_le_mul_of_nonneg_left (sum_primes_le (G + 1)) (Nat.cast_nonneg _)
    _ = 4 * G := by ring

theorem main : OMA.R_Erdos145_erdos_145_R3_H2_R1.H1 := by
  intro m hm y hy large
  classical
  refine le_trans (core m ⌊y⌋₊ _ ?_) ?_
  · intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    obtain ⟨_, hle⟩ := mem_filter.mp hn1
    have hn2' : ∃ p q : ℕ, p.Prime ∧ s n < p ^ 2 * q ∧ p ^ 2 * q < s (n + 1) ∧
        (s (n + 1) - s n) ^ m * (Nat.log 2 p + 1) ≤ p := hn2
    obtain ⟨p, q, hp, h1, h2, h3⟩ := hn2'
    exact ⟨p, q, hp, h1, h2, h3, hle⟩
  · have := Nat.floor_le hy
    linarith

end OMA.P_Erdos145_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1.H1 :=
  OMA.P_Erdos145_R3_H2_R1_H1.main
