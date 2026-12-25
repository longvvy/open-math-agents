import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1_H1_R1.H3 := by
  intro G _ S d hd hSd htop hExpG
  by_contra hExpC
  set e := Monoid.exponent (commutator G) with he_def
  have he_pos : 0 < e := Nat.pos_of_ne_zero hExpC
  let q : G →* Abelianization G := Abelianization.of
  have hqS : ∀ g : G, q g ^ d = 1 := by
    have hmem : ∀ g ∈ Subgroup.closure S, q g ^ d = 1 := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        rw [← map_pow, hSd x hx, map_one]
      | one =>
        simp
      | mul x y _ _ ihx ihy =>
        rw [map_mul, mul_pow, ihx, ihy, one_mul]
      | inv x _ ihx =>
        rw [map_inv, inv_pow, ihx, inv_one]
    intro g
    exact hmem g (htop.symm ▸ Subgroup.mem_top g)
  have hpow : ∀ g : G, g ^ (d * e) = 1 := by
    intro g
    have hgd : g ^ d ∈ commutator G := by
      rw [← Abelianization.ker_of]
      change q (g ^ d) = 1
      rw [map_pow]
      exact hqS g
    have hce : (⟨g ^ d, hgd⟩ : commutator G) ^ e = 1 :=
      Monoid.pow_exponent_eq_one (⟨g ^ d, hgd⟩ : commutator G)
    have hval : (g ^ d) ^ e = 1 := congrArg Subtype.val hce
    rwa [← pow_mul] at hval
  have hne : Monoid.exponent G ≠ 0 := by
    rw [Monoid.exponent_ne_zero]
    exact ⟨d * e, Nat.mul_pos hd he_pos, hpow⟩
  exact hne hExpG
