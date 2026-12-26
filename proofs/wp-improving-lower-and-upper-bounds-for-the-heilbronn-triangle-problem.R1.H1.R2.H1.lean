-- Credit: @longvvy
import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2

theorem OMA.solution : OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2.H1 := by
  intro p k C d d' hp
  have hb : d.b = d'.b := d.b_unique d' hp
  have hidx : p ^ d.b * p ^ d.e = p ^ d'.b * p ^ d'.e :=
    (d.row_lattice_index hp.ne_zero).symm.trans (d'.row_lattice_index hp.ne_zero)
  rw [hb] at hidx
  have hpow : p ^ d.e = p ^ d'.e := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hidx
  exact Nat.pow_right_injective hp.two_le hpow
