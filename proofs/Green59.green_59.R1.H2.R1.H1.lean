import OMAReductions.R_Green59_green_59_R1_H2_R1

-- Credit: @longvvy

/-! Multiplying a smooth positive integer by an admissible prime preserves smoothness. -/

theorem OMA.solution : OMA.R_Green59_green_59_R1_H2_R1.H1 := by
  intro j N p a hp hpj ha hsmooth q hq
  obtain ⟨hqprime, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
  rcases hqprime.dvd_mul.mp hqdvd with hqp | hqa
  · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp hqp
    rwa [hqeq]
  · exact hsmooth q (Nat.mem_primeFactors.mpr ⟨hqprime, hqa, ha.ne'⟩)
