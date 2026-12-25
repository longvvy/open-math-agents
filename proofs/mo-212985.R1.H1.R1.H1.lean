-- Credit: @longvvy
import OMAReductions.R_mo_212985_R1_H1_R1
import Mathlib

namespace MO212985Aux

noncomputable def noDiv (n : ℕ) (d : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun d r => (decide (d + 1 < 2) || n % (d + 1) != 0) && r) d

theorem noDiv_zero (n : ℕ) : noDiv n 0 = true := rfl

theorem noDiv_succ (n d : ℕ) :
    noDiv n (d + 1) = ((decide (d + 1 < 2) || n % (d + 1) != 0) && noDiv n d) := rfl

theorem noDiv_iff (n : ℕ) : ∀ d, noDiv n d = true ↔ ∀ e, 2 ≤ e → e ≤ d → ¬ e ∣ n := by
  intro d
  induction d with
  | zero => simp [noDiv_zero]; intro e h1 h2; omega
  | succ d ih =>
    simp only [noDiv_succ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ e he1 he2
      rcases Nat.lt_or_ge e (d + 1) with h | h
      · exact h2 e he1 (by omega)
      · have : e = d + 1 := by omega
        subst this
        rcases h1 with h1 | h1
        · omega
        · intro hd; exact h1 (Nat.mod_eq_zero_of_dvd hd)
    · intro h
      refine ⟨?_, fun e he1 he2 => h e he1 (by omega)⟩
      by_cases h1 : d + 1 < 2
      · left; exact h1
      · right; intro hm
        exact h (d + 1) (by omega) le_rfl (Nat.dvd_of_mod_eq_zero hm)

noncomputable def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n (min (n - 1) 32)

theorem isP_iff (n : ℕ) (hn : n ≤ 1000) : isP n = true ↔ n.Prime := by
  unfold isP
  rw [Bool.and_eq_true, decide_eq_true_eq, noDiv_iff]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
    have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm32 : n.minFac ≤ 32 := by nlinarith
    have hmn : n.minFac < n := by nlinarith
    exact h n.minFac hm2 (by omega) hmd
  · intro hp
    refine ⟨hp.two_le, fun e he1 he2 hd => ?_⟩
    rcases (Nat.prime_def.1 hp).2 e hd with h1 | h1 <;> omega

noncomputable def sumP : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumP n + if isP (n + 1) then n + 1 else 0

def dOK (m acc : ℕ) : Bool :=
  decide (((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1) - 8 * (acc : ℤ) = 41) ∨
    ((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1) - 8 * (acc : ℤ) = 1233) ∨
    ((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1) - 8 * (acc : ℤ) = 1601) ∨
    ((2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1) - 8 * (acc : ℤ) = 1801))

noncomputable def loop (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ r n acc =>
      (isP (n + 1) || (2 * (n + 1) * (n + 1 + 1)) % (if isP (n + 1) then acc + (n + 1) else acc) != 0
        || dOK (n + 1) (if isP (n + 1) then acc + (n + 1) else acc)) &&
        r (n + 1) (if isP (n + 1) then acc + (n + 1) else acc)) k

theorem loop_zero (n acc : ℕ) : loop 0 n acc = true := rfl

theorem loop_succ (k n acc : ℕ) : loop (k + 1) n acc =
    ((isP (n + 1) || (2 * (n + 1) * (n + 1 + 1)) % (if isP (n + 1) then acc + (n + 1) else acc) != 0
        || dOK (n + 1) (if isP (n + 1) then acc + (n + 1) else acc)) &&
        loop k (n + 1) (if isP (n + 1) then acc + (n + 1) else acc)) := rfl

theorem loop_ok : loop 999 1 0 = true := by decide +kernel

theorem loop_sound : ∀ k n, loop k n (sumP n) = true → ∀ j < k,
    (isP (n + 1 + j) = true ∨ (2 * (n + 1 + j) * (n + 1 + j + 1)) % sumP (n + 1 + j) ≠ 0 ∨
      dOK (n + 1 + j) (sumP (n + 1 + j)) = true) := by
  intro k
  induction k with
  | zero => intro n _ j hj; omega
  | succ k ih =>
    intro n h j hj
    have hs : sumP (n + 1) = (if isP (n + 1) then sumP n + (n + 1) else sumP n) := by
      simp only [sumP]; split_ifs <;> simp
    rw [loop_succ] at h
    rw [← hs] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    rcases j with _ | j
    · simpa [or_assoc] using h1
    · have := ih (n + 1) h2 j (by omega)
      have e : n + 1 + 1 + j = n + 1 + (j + 1) := by omega
      rwa [e] at this

theorem sum_eq (m : ℕ) (hm : m ≤ 1000) :
    (∑ i ∈ (Finset.Icc (1 : ℤ) m).filter (fun i : ℤ => i.toNat.Prime), i) = (sumP m : ℤ) := by
  induction m with
  | zero => simp [sumP]
  | succ m ih =>
    have ih := ih (by omega)
    have e : Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) = insert ((m : ℤ) + 1) (Finset.Icc (1 : ℤ) m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.filter_insert]
    have hn : (m : ℤ) + 1 ∉ (Finset.Icc (1 : ℤ) m).filter (fun i : ℤ => i.toNat.Prime) := by
      simp
    have hp : ((m : ℤ) + 1).toNat = m + 1 := by omega
    simp only [hp]
    by_cases hP : (m + 1).Prime
    · rw [if_pos hP, Finset.sum_insert hn, ih]
      have : isP (m + 1) = true := (isP_iff _ hm).2 hP
      simp [sumP, this]; ring
    · rw [if_neg hP, ih]
      have : ¬ isP (m + 1) = true := fun h => hP ((isP_iff _ hm).1 h)
      simp [sumP, this]

end MO212985Aux

theorem OMA.solution : OMA.R_mo_212985_R1_H1_R1.H1 := by
  intro b hb2 hb1000 hnp
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = (m : ℤ) := ⟨b.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hnp
  intro s
  have hs : s = (MO212985Aux.sumP m : ℤ) := MO212985Aux.sum_eq m (by omega)
  intro hdiv d
  have hk := MO212985Aux.loop_sound 999 1
    (by
      have h0 : MO212985Aux.sumP 1 = 0 := by decide +kernel
      rw [h0]; exact MO212985Aux.loop_ok)
    (m - 2) (by omega)
  have e : 1 + 1 + (m - 2) = m := by omega
  rw [e] at hk
  rw [hs] at hdiv
  have hdiv' : MO212985Aux.sumP m ∣ 2 * m * (m + 1) := by exact_mod_cast hdiv
  rcases hk with h | h | h
  · exact absurd ((MO212985Aux.isP_iff m (by omega)).1 h) hnp
  · exact absurd (Nat.mod_eq_zero_of_dvd hdiv') h
  · have h' := of_decide_eq_true h
    show _ = _ ∨ _ = _ ∨ _ = _ ∨ _ = _
    simp only [d, hs]
    rcases h' with h | h | h | h
    · left; nlinarith
    · right; left; nlinarith
    · right; right; left; nlinarith
    · right; right; right; nlinarith
