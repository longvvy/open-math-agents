-- Credit: @longvvy

import OMAReductions.R_mo_321773_R1

open OMA.S_mo_321773 (op period1 rows)

section

private theorem rows_top_eq {n : ℕ} (hn : 0 < n) (k y : ℕ) : rows n k n y = y := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    have h : n - (k + 1) < n := by omega
    simpa only [rows, if_pos h] using ih

private theorem rows_stable_eq {n k l x y : ℕ} (hkl : k ≤ l) (hx : n - k ≤ x)
    (hx0 : 0 < x) : rows n l x y = rows n k x y := by
  induction l with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ l ih =>
    by_cases h : k ≤ l
    · have hlt : n - (l + 1) < x := by omega
      simpa only [rows, if_pos hlt] using ih h
    · obtain rfl : k = l + 1 := by omega
      rfl

private theorem rows_base_eq {n k x : ℕ} (hx : x = n - (k + 1)) :
    rows n (k + 1) x 1 = x + 1 := by
  have hlt : ¬ n - (k + 1) < x := by omega
  simp only [rows, if_neg hlt, if_pos (And.intro hx (Nat.le_refl 1))]
  rfl

private theorem rows_succ_eq {n k x : ℕ} (hx : x = n - (k + 1)) (j : ℕ) :
    rows n (k + 1) x (j + 2) = rows n k (rows n (k + 1) x (j + 1)) (x + 1) := by
  have hlt : ¬ n - (k + 1) < x := by omega
  have h₁ : 1 ≤ j + 1 := by omega
  have h₂ : 1 ≤ j + 2 := by omega
  simp only [rows, if_neg hlt, if_pos (And.intro hx h₁), if_pos (And.intro hx h₂)]
  rfl

private theorem rows_range {n : ℕ} (hn : 0 < n) (k x j : ℕ) (hx : n - k ≤ x)
    (hxn : x < n) : x < rows n k x (j + 1) ∧ rows n k x (j + 1) ≤ n := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    by_cases hlt : n - (k + 1) < x
    · simpa only [rows, if_pos hlt] using ih x j (by omega) hxn
    · have heq : x = n - (k + 1) := by omega
      induction j with
      | zero => rw [rows_base_eq heq]; omega
      | succ j hj =>
        rw [rows_succ_eq heq]
        by_cases ht : rows n (k + 1) x (j + 1) = n
        · rw [ht, rows_top_eq hn]
          omega
        · have hb := ih (rows n (k + 1) x (j + 1)) x (by omega) (by omega)
          omega

private theorem op_top_eq {n : ℕ} (hn : 0 < n) (y : ℕ) : op n n y = y :=
  rows_top_eq hn n y

private theorem op_range {n x j : ℕ} (hx : 0 < x) (hxn : x < n) :
    x < op n x (j + 1) ∧ op n x (j + 1) ≤ n :=
  rows_range (by omega) n x j (by omega) hxn

private theorem op_base {n x : ℕ} (hx : 0 < x) (hxn : x < n) :
    op n x 1 = x + 1 := by
  let k := n - (x + 1)
  have heq : x = n - (k + 1) := by dsimp [k]; omega
  unfold op
  rw [rows_stable_eq (k := k + 1) (by omega) (by omega) hx]
  exact rows_base_eq heq

private theorem op_step {n x : ℕ} (hx : 0 < x) (hxn : x < n) (j : ℕ) :
    op n x (j + 2) = op n (op n x (j + 1)) (x + 1) := by
  let k := n - (x + 1)
  have heq : x = n - (k + 1) := by dsimp [k]; omega
  have hk : k + 1 ≤ n := by dsimp [k]; omega
  have hacc := rows_range (n := n) (by omega) (k + 1) x j (by omega) hxn
  unfold op
  rw [rows_stable_eq (y := j + 2) hk (by omega) hx,
      rows_stable_eq (y := j + 1) hk (by omega) hx, rows_succ_eq heq]
  exact (rows_stable_eq (k := k) (by omega) (by omega) (by omega)).symm

private theorem period1_spec {n : ℕ} (hn : 1 < n) :
    1 ≤ period1 n ∧ op n 1 (period1 n) = n := by
  apply Nat.sInf_mem (s := {p : ℕ | 1 ≤ p ∧ op n 1 p = n})
  have reach : ∀ d j : ℕ, n - op n 1 (j + 1) = d → ∃ m : ℕ, op n 1 (m + 1) = n := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j hd
      by_cases htop : op n 1 (j + 1) = n
      · exact ⟨j, htop⟩
      · have hpos := op_range (n := n) (x := 1) (j := j) (by omega) hn
        have hlt : op n 1 (j + 1) < n := by omega
        have hstep := op_range (n := n) (x := op n 1 (j + 1)) (j := 1) (by omega) hlt
        have hnext := op_step (n := n) (x := 1) (by omega) hn j
        apply ih (n - op n 1 (j + 2)) (by omega) (j + 1) rfl
  obtain ⟨m, hm⟩ := reach (n - op n 1 1) 0 rfl
  exact ⟨m + 1, by omega, hm⟩

private def mod8 (v : ℕ) : ℕ := (v - 1) % 8 + 1

private def b8 (a b : ℕ) : ℕ :=
  match a with
  | 1 => 2 * ((b - 1) % 4 + 1)
  | 2 =>
    match (b - 1) % 4 with
    | 0 => 3
    | 1 => 4
    | 2 => 7
    | _ => 8
  | 3 => if b % 2 = 1 then 4 else 8
  | 4 => (b - 1) % 4 + 5
  | 5 => if b % 2 = 1 then 6 else 8
  | 6 => if b % 2 = 1 then 7 else 8
  | 7 => 8
  | _ => b

private theorem mod8_bounds (v : ℕ) : 1 ≤ mod8 v ∧ mod8 v ≤ 8 := by
  dsimp [mod8]
  omega

private theorem mod8_of_dvd {n : ℕ} (hn : 0 < n) (h8 : 8 ∣ n) : mod8 n = 8 := by
  dsimp [mod8]
  omega

private theorem mod8_succ {v : ℕ} (hv : 1 ≤ v) : mod8 (v + 1) = mod8 (mod8 v + 1) := by
  dsimp [mod8]
  omega

private theorem b8_base (a : ℕ) (ha1 : 1 ≤ a) (ha8 : a ≤ 8) :
    b8 a 1 = mod8 (a + 1) := by
  interval_cases a <;> decide

private theorem b8_step (a b : ℕ) (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hb1 : 1 ≤ b) (hb8 : b ≤ 8) :
    b8 (b8 a b) (mod8 (a + 1)) = b8 a (mod8 (b + 1)) := by
  interval_cases a <;> interval_cases b <;> decide

private theorem mod8_hom {n : ℕ} (hn : 0 < n) (h8 : 8 ∣ n) :
    ∀ x j : ℕ, 1 ≤ x → x ≤ n → mod8 (op n x (j + 1)) = b8 (mod8 x) (mod8 (j + 1)) := by
  have haux : ∀ d x j : ℕ, n - x = d → 1 ≤ x → x ≤ n →
      mod8 (op n x (j + 1)) = b8 (mod8 x) (mod8 (j + 1)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x j hd hx hxn
      by_cases htop : x = n
      · subst htop
        rw [op_top_eq hn, mod8_of_dvd hn h8]
        rfl
      · have hlt : x < n := by omega
        induction j with
        | zero =>
          rw [op_base (by omega) hlt, show mod8 1 = 1 by decide,
              b8_base (mod8 x) (mod8_bounds x).1 (mod8_bounds x).2, ← mod8_succ hx]
        | succ j hj =>
          have hpos := op_range (n := n) (x := x) (j := j) (by omega) hlt
          rw [op_step (by omega) hlt,
              ih (n - op n x (j + 1)) (by omega) (op n x (j + 1)) x rfl (by omega) hpos.2,
              hj, mod8_succ hx,
              b8_step (mod8 x) (mod8 (j + 1))
                (mod8_bounds x).1 (mod8_bounds x).2
                (mod8_bounds (j + 1)).1 (mod8_bounds (j + 1)).2,
              ← mod8_succ (by omega : 1 ≤ j + 1)]
  intro x j hx hxn
  exact haux (n - x) x j rfl hx hxn

end

theorem OMA.solution : OMA.R_mo_321773_R1.H1 := by
  intro n hn h8
  have hn1 : 1 < n := by omega
  obtain ⟨hp, he⟩ := period1_spec hn1
  refine ⟨by omega, ?_⟩
  have hproj := mod8_hom hn h8 1 (period1 n - 1) (by omega) (by omega)
  have hsub : period1 n - 1 + 1 = period1 n := by omega
  rw [hsub, he, mod8_of_dvd hn h8, show mod8 1 = 1 by decide] at hproj
  dsimp [b8, mod8] at hproj
  change 8 = 2 * ((period1 n - 1) % 8 % 4 + 1) at hproj
  rw [Nat.mod_mod_of_dvd (period1 n - 1) (by decide : 4 ∣ 8)] at hproj
  omega
