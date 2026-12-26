-- Credit: @longvvy
import OMAReductions.R_oeis_a120227_R1

namespace OMA.P_oeis_a120227_R1_H1

theorem solution : OMA.R_oeis_a120227_R1.H1 := by
  intro p hp
  by_cases hp5 : p = 5
  · subst hp5
    exact ⟨2, Or.inr (by decide), by decide, by decide⟩
  · refine ⟨0, Or.inl (by decide), ?_, fun h1 => hp.ne_one (Nat.dvd_one.mp h1)⟩
    intro h5
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)

end OMA.P_oeis_a120227_R1_H1

theorem OMA.solution : OMA.R_oeis_a120227_R1.H1 :=
  OMA.P_oeis_a120227_R1_H1.solution
