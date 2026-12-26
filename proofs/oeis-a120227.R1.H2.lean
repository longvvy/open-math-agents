-- Credit: @longvvy
import OMAReductions.R_oeis_a120227_R1

namespace OMA.P_oeis_a120227_R1_H2

theorem solution : OMA.R_oeis_a120227_R1.H2 := by
  intro M _ hM
  refine ⟨108, by omega, Or.inl (by decide), by norm_num, by norm_num⟩

end OMA.P_oeis_a120227_R1_H2

theorem OMA.solution : OMA.R_oeis_a120227_R1.H2 :=
  OMA.P_oeis_a120227_R1_H2.solution
