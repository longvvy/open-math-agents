import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R4

-- Credit: @longvvy

open SimpleGraph

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R4.H1 := by
  intro n k hn G _ hS T _ hstar
  obtain ⟨c, hc⟩ := hstar
  have hne : (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp] at hS
    simp at hS
    omega
  obtain ⟨v₀, hv₀⟩ := hne
  have hdeg : k ≤ (G.neighborFinset v₀).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using (Finset.mem_filter.mp hv₀).2
  obtain ⟨N, hNsub, hNcard⟩ := Finset.exists_subset_card_eq hdeg
  have hcard_eq : (Finset.univ.erase c : Finset (Fin (k + 1))).card = N.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin, hNcard]
    omega
  let e : {x : Fin (k + 1) // x ∈ Finset.univ.erase c} ≃ {v : Fin n // v ∈ N} :=
    Finset.equivOfCardEq hcard_eq
  let f : Fin (k + 1) → Fin n := fun x =>
    if hx : x = c then v₀ else (e ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩).1
  have hv₀_not_mem : v₀ ∉ N := fun hmem =>
    G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ v₀).mp (hNsub hmem))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    split_ifs at hxy with hx hy hy
    · exact hx.trans hy.symm
    · exact False.elim (hv₀_not_mem (hxy ▸ (e ⟨y, _⟩).2))
    · exact False.elim (hv₀_not_mem (hxy.symm ▸ (e ⟨x, _⟩).2))
    · have heq := e.injective (Subtype.ext hxy)
      exact congrArg Subtype.val heq
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro x y hTxy
  have hmem : c ∈ s(x, y) := hc s(x, y) (T.mem_edgeSet.mpr hTxy)
  rcases Sym2.mem_iff.mp hmem with rfl | rfl
  · have hne_yc : y ≠ c := hTxy.ne.symm
    have hfy : f y ∈ N := by
      dsimp only [f]
      rw [dif_neg hne_yc]
      exact (e ⟨y, _⟩).2
    have hfc : f c = v₀ := by simp [f]
    rw [hfc]
    exact (G.mem_neighborFinset v₀ (f y)).mp (hNsub hfy)
  · have hne_xc : x ≠ c := hTxy.ne
    have hfx : f x ∈ N := by
      dsimp only [f]
      rw [dif_neg hne_xc]
      exact (e ⟨x, _⟩).2
    have hfc : f c = v₀ := by simp [f]
    rw [hfc]
    exact (G.adj_comm v₀ (f x)).mp ((G.mem_neighborFinset v₀ (f x)).mp (hNsub hfx))
