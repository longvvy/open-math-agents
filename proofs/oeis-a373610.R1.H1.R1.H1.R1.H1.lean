-- Credit: @longvvy
import OMAReductions.R_oeis_a373610_R1_H1_R1_H1_R1

/-!
Write `k < m * t` as `k = q * t + r` with `q = k / t < m` and `r = k % t < t ≤ m + 1`.
Then `q` is a sum of distinct divisors `d` of `m`, and `r ≤ m` is a sum of distinct divisors of `m`
(using `m` itself when `r = m`).  The divisors `d * t` of `m * t` are all `≥ t > r`, while the
divisors used for `r` are `≤ r < t`, so the two families are disjoint and add up to `k`.
-/

theorem OMA.solution : OMA.R_oeis_a373610_R1_H1_R1_H1_R1.H1 := by
  intro m t hm ht htm
  obtain ⟨hm0, hprac⟩ := hm
  have hmt : 0 < m * t := Nat.mul_pos hm0 ht
  refine ⟨hmt, ?_⟩
  intro k hk
  have hq : k / t < m := (Nat.div_lt_iff_lt_mul ht).mpr hk
  have hr : k % t < t := Nat.mod_lt _ ht
  obtain ⟨s, hs, hsum⟩ := hprac (k / t) hq
  obtain ⟨s', hs', hsum'⟩ : ∃ s' ⊆ m.divisors, ∑ d ∈ s', d = k % t := by
    rcases Nat.lt_or_ge (k % t) m with h | h
    · exact hprac _ h
    · have hrm : k % t = m := by omega
      refine ⟨{m}, ?_, by simp [hrm]⟩
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Nat.mem_divisors.mpr ⟨dvd_refl _, hm0.ne'⟩
  have hdisj : Disjoint (s.image (· * t)) s' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx1
    have hdpos : 0 < d := Nat.pos_of_mem_divisors (hs hd)
    have hle : d * t ≤ ∑ y ∈ s', y := by
      have := Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hx2
      simpa using this
    have h1 : t ≤ d * t := Nat.le_mul_of_pos_left t hdpos
    omega
  have hinj : ∀ x ∈ s, ∀ y ∈ s, x * t = y * t → x = y := by
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_right ht h
  refine ⟨s.image (· * t) ∪ s', ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      have := Nat.mem_divisors.mp (hs hd)
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right this.1 t, hmt.ne'⟩
    · have := Nat.mem_divisors.mp (hs' hx)
      exact Nat.mem_divisors.mpr ⟨this.1.mul_right t, hmt.ne'⟩
  · rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_mul, hsum, hsum']
    exact Nat.div_add_mod' k t
