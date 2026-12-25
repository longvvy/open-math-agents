import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3

-- Credit: @longvvy

namespace Mathoverflow75792R3H1

open Mathoverflow75792

private lemma reachable_two : Reachable 2 2 :=
  Reachable.add .one .one

private lemma reachable_two_pow (k : ℕ) (hk : 1 ≤ k) : Reachable (2 ^ k) (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using reachable_two
  | succ k hk ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul reachable_two

end Mathoverflow75792R3H1

open Mathoverflow75792 Mathoverflow75792R3H1 in
theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R3.H1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨1, by simpa using Reachable.one, by decide⟩
    · set k : ℕ := m / 2
      have hk1 : 1 ≤ k := by omega
      have hkm : k < m := by omega
      obtain ⟨d, hd, hdbnd⟩ := ih k hkm hk1
      have hpow : 2 ^ (Nat.log 2 k + 1) ≤ m := by
        rw [pow_succ']
        have := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
        omega
      have hlog_step : Nat.log 2 k + 1 ≤ Nat.log 2 m :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hpow
      have h2k_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have heven_id : (2 ^ k - 1) * (2 ^ k + 1) = 2 ^ (2 * k) - 1 := by
        have hsq : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
        have hmul : (2 ^ k - 1) * (2 ^ k + 1) + 1 = 2 ^ k * 2 ^ k := by
          have h1' : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel h2k_ge1
          zify [h2k_ge1] at h1' ⊢
          ring
        omega
      have heven_reach : Reachable (2 ^ (2 * k) - 1) (d + (2 * k + 1)) :=
        heven_id ▸ hd.mul ((reachable_two_pow k hk1).add .one)
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1'
      · have hmeq : m = 2 * k := by omega
        refine ⟨d + (2 * k + 1), hmeq ▸ heven_reach, ?_⟩
        omega
      · have hmeq : m = 2 * k + 1 := by omega
        have hodd_id : 2 * (2 ^ (2 * k) - 1) + 1 = 2 ^ (2 * k + 1) - 1 := by
          have h22k : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
          rw [pow_succ']
          omega
        have hodd_reach : Reachable (2 ^ (2 * k + 1) - 1) (2 + (d + (2 * k + 1)) + 1) :=
          hodd_id ▸ (reachable_two.mul heven_reach).add .one
        refine ⟨2 + (d + (2 * k + 1)) + 1, hmeq ▸ hodd_reach, ?_⟩
        omega
