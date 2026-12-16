import OMAReductions.R_mo_46444_R1_H2_R1

-- Credit: @longvvy
-- The decoder and a proof of H1 are due to @qixingyiguan in the parent reduction.
-- Here we apply the pigeonhole principle with codomain Fin (n - 1).

theorem OMA.solution : OMA.R_mo_46444_R1_H2_R1.H1 := by
  intro n hn G inst hG
  obtain ⟨D, hD⟩ := OMA.R_mo_46444_R1_H2_R1.decoder n (by omega)
  choose j hj hpos iso using fun i => hD (G i) (hG i)
  have pos (i : Fin n) : 0 < j i := hpos i hn
  let code : Fin n → Fin (n - 1) := fun i => ⟨j i - 1, by have := pos i; have := hj i; omega⟩
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by
    simp only [Fintype.card_fin]
    omega)
  have eq : j a = j b := by
    have h : j a - 1 = j b - 1 := congrArg Fin.val he
    have ha := pos a
    have hb := pos b
    omega
  obtain ⟨f⟩ := iso a
  obtain ⟨g⟩ := iso b
  rw [eq] at f
  exact ⟨a, b, hab, ⟨f.trans g.symm⟩⟩
