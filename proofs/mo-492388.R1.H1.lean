import OMAReductions.R_mo_492388_R1

-- Credit: @longvvy

namespace OMA.P_mo_492388_R1_H1

private lemma extend_one {A : Set ℝ} (hA : A.Countable)
    (I : ℕ → Set ℝ) (g : ℕ → ℝ → ℕ)
    (hfin : ∀ n m, {x | x ∈ I n ∧ g n x ≤ m}.Finite)
    (hagree : ∀ i j, {x | x ∈ I i ∧ x ∈ I j ∧ g i x ≠ g j x}.Finite) :
    ∃ h : ℝ → ℕ,
      (∀ m : ℕ, {x | x ∈ A ∧ h x ≤ m}.Finite) ∧
      (∀ n : ℕ, {x | x ∈ I n ∧ h x ≠ g n x}.Finite) := by
  classical
  let E : ℕ → Set ℝ := fun n =>
    (⋃ i < n, {x | x ∈ I i ∧ x ∈ I n ∧ g i x ≠ g n x}) ∪ {x | x ∈ I n ∧ g n x ≤ n}
  have hE_fin : ∀ n, (E n).Finite := fun n =>
    ((Set.finite_lt_nat n).biUnion fun i _ => hagree i n).union (hfin n n)
  let J : ℕ → Set ℝ := fun n => I n \ E n
  have hJ_agree : ∀ {i j x}, x ∈ J i → x ∈ J j → g i x = g j x := by
    intro i j x hxi hxj
    rcases lt_trichotomy i j with hij | rfl | hji
    · by_contra hne
      exact hxj.2 (Or.inl (Set.mem_iUnion₂.mpr ⟨i, hij, hxi.1, hxj.1, hne⟩))
    · rfl
    · by_contra hne
      exact hxi.2 (Or.inl (Set.mem_iUnion₂.mpr ⟨j, hji, hxj.1, hxi.1, Ne.symm hne⟩))
  have hJ_gt : ∀ {n x}, x ∈ J n → n < g n x := by
    intro n x hx
    by_contra hle
    exact hx.2 (Or.inr ⟨hx.1, not_lt.mp hle⟩)
  have : Countable A := hA.to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat A
  let h : ℝ → ℕ := fun x =>
    if hJ : ∃ n, x ∈ J n then g hJ.choose x
    else if hxA : x ∈ A then e ⟨x, hxA⟩
    else 0
  refine ⟨h, ?_, ?_⟩
  · intro m
    have hsub : {x | x ∈ A ∧ h x ≤ m} ⊆
        (⋃ n < m, {x | x ∈ I n ∧ g n x ≤ m}) ∪ (Subtype.val '' (e ⁻¹' Set.Iic m)) := by
      rintro x ⟨hxA, hxm⟩
      by_cases hJ : ∃ n, x ∈ J n
      · have hxval : h x = g hJ.choose x := dif_pos hJ
        have hgm : g hJ.choose x ≤ m := hxval ▸ hxm
        have hnm : hJ.choose < m := lt_of_lt_of_le (hJ_gt hJ.choose_spec) hgm
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨hJ.choose, hnm, hJ.choose_spec.1, hgm⟩)
      · have hxval : h x = e ⟨x, hxA⟩ := by simp only [h, dif_neg hJ, dif_pos hxA]
        exact Or.inr ⟨⟨x, hxA⟩, show e ⟨x, hxA⟩ ≤ m from hxval ▸ hxm, rfl⟩
    exact (((Set.finite_lt_nat m).biUnion fun n _ => hfin n m).union
      (((Set.finite_Iic m).preimage he.injOn).image Subtype.val)).subset hsub
  · intro n
    refine (hE_fin n).subset ?_
    rintro x ⟨hxI, hne⟩
    by_contra hxE
    have hxJn : x ∈ J n := ⟨hxI, hxE⟩
    have hJ : ∃ k, x ∈ J k := ⟨n, hxJn⟩
    have hxval : h x = g hJ.choose x := dif_pos hJ
    exact hne (hxval.trans (hJ_agree hJ.choose_spec hxJn))

private lemma step_exists {K : Set (Set ℝ)}
    (hK_count : ∀ A ∈ K, A.Countable)
    (hK_trace : ∀ A : Set ℝ, A.Countable → ((fun B => A ∩ B) '' K).Countable)
    {r : ↥K → ↥K → Prop} (B : ↥K) (rec : ∀ C : ↥K, r C B → ℝ → ℕ)
    (hrec_fin : ∀ C (hCB : r C B), ∀ m, {x | x ∈ C.1 ∧ rec C hCB x ≤ m}.Finite)
    (hrec_agree : ∀ C₁ (hC₁ : r C₁ B) C₂ (hC₂ : r C₂ B),
      {x | x ∈ C₁.1 ∧ x ∈ C₂.1 ∧ rec C₁ hC₁ x ≠ rec C₂ hC₂ x}.Finite) :
    ∃ h : ℝ → ℕ,
      (∀ m : ℕ, {x | x ∈ B.1 ∧ h x ≤ m}.Finite) ∧
      (∀ C (hCB : r C B), {x | x ∈ B.1 ∧ x ∈ C.1 ∧ h x ≠ rec C hCB x}.Finite) := by
  classical
  let T : Set (Set ℝ) := {S | ∃ (C : ↥K), r C B ∧ S = B.1 ∩ C.1}
  have hT_count : T.Countable := by
    refine (hK_trace B.1 (hK_count B.1 B.2)).mono ?_
    rintro S ⟨C, _, rfl⟩
    exact ⟨C.1, C.2, rfl⟩
  by_cases hTne : T.Nonempty
  · obtain ⟨I, hIT⟩ := hT_count.exists_eq_range hTne
    have hI_mem : ∀ n, ∃ C : ↥K, r C B ∧ I n = B.1 ∩ C.1 := by
      intro n
      have : I n ∈ T := hIT ▸ Set.mem_range_self n
      exact this
    choose C hCB hIeq using hI_mem
    let g : ℕ → ℝ → ℕ := fun n => rec (C n) (hCB n)
    obtain ⟨h, hfin_h, hagree_h⟩ := extend_one (hK_count B.1 B.2) I g
      (fun n m => (hrec_fin (C n) (hCB n) m).subset fun x hx =>
        ⟨(hIeq n ▸ hx.1).2, hx.2⟩)
      (fun i j => (hrec_agree (C i) (hCB i) (C j) (hCB j)).subset fun x hx =>
        ⟨(hIeq i ▸ hx.1).2, (hIeq j ▸ hx.2.1).2, hx.2.2⟩)
    refine ⟨h, hfin_h, ?_⟩
    intro D hDB
    have hBD_mem : B.1 ∩ D.1 ∈ Set.range I := hIT ▸ ⟨D, hDB, rfl⟩
    obtain ⟨n, hn⟩ := hBD_mem
    refine ((hagree_h n).union (hrec_agree (C n) (hCB n) D hDB)).subset ?_
    rintro x ⟨hxB, hxD, hne⟩
    have hxIn : x ∈ I n := hn.symm ▸ ⟨hxB, hxD⟩
    have hxCn : x ∈ (C n).1 := (hIeq n ▸ hxIn).2
    by_cases h_eq : h x = g n x
    · exact Or.inr ⟨hxCn, hxD, fun heq => hne (h_eq.trans heq)⟩
    · exact Or.inl ⟨hxIn, h_eq⟩
  · obtain ⟨h, hfin_h, _⟩ := extend_one (hK_count B.1 B.2) (fun _ => ∅) (fun _ _ => 0)
      (fun _ _ => by simp)
      (fun _ _ => by simp)
    refine ⟨h, hfin_h, ?_⟩
    intro D hDB
    exact False.elim (hTne ⟨B.1 ∩ D.1, D, hDB, rfl⟩)

end OMA.P_mo_492388_R1_H1

theorem OMA.solution : OMA.R_mo_492388_R1.H1 := by
  classical
  rintro ⟨K, hK_count, hK_cof, hK_trace⟩
  let r : ↥K → ↥K → Prop := WellOrderingRel
  have hwf : WellFounded r := WellOrderingRel.isWellOrder.wf
  let step : ∀ B : ↥K, (∀ C : ↥K, r C B → ℝ → ℕ) → ℝ → ℕ := fun B rec =>
    if hrec :
        (∀ C (hCB : r C B), ∀ m, {x | x ∈ C.1 ∧ rec C hCB x ≤ m}.Finite) ∧
        (∀ C₁ (hC₁ : r C₁ B) C₂ (hC₂ : r C₂ B),
          {x | x ∈ C₁.1 ∧ x ∈ C₂.1 ∧ rec C₁ hC₁ x ≠ rec C₂ hC₂ x}.Finite) then
      (OMA.P_mo_492388_R1_H1.step_exists hK_count hK_trace B rec hrec.1 hrec.2).choose
    else fun _ => 0
  let G : ↥K → ℝ → ℕ := hwf.fix step
  have hG : ∀ B : ↥K,
      (∀ m : ℕ, {x | x ∈ B.1 ∧ G B x ≤ m}.Finite) ∧
      (∀ C : ↥K, r C B → {x | x ∈ B.1 ∧ x ∈ C.1 ∧ G B x ≠ G C x}.Finite) := by
    intro B
    refine hwf.induction
      (C := fun B : ↥K =>
        (∀ m : ℕ, {x | x ∈ B.1 ∧ G B x ≤ m}.Finite) ∧
        (∀ C : ↥K, r C B → {x | x ∈ B.1 ∧ x ∈ C.1 ∧ G B x ≠ G C x}.Finite)) B ?_
    intro B ih
    have hrec1 : ∀ C (hCB : r C B), ∀ m, {x | x ∈ C.1 ∧ G C x ≤ m}.Finite :=
      fun C hCB => (ih C hCB).1
    have hrec2 : ∀ C₁ (hC₁ : r C₁ B) C₂ (hC₂ : r C₂ B),
        {x | x ∈ C₁.1 ∧ x ∈ C₂.1 ∧ G C₁ x ≠ G C₂ x}.Finite := by
      intro C₁ hC₁ C₂ hC₂
      rcases trichotomous_of r C₁ C₂ with hlt | rfl | hgt
      · refine ((ih C₂ hC₂).2 C₁ hlt).subset ?_
        rintro x ⟨h1, h2, hne⟩
        exact ⟨h2, h1, hne.symm⟩
      · simp
      · exact (ih C₁ hC₁).2 C₂ hgt
    have hfix : G B = (OMA.P_mo_492388_R1_H1.step_exists
        hK_count hK_trace B (fun C _ => G C) hrec1 hrec2).choose := by
      change hwf.fix step B = _
      rw [WellFounded.fix_eq]
      exact dif_pos ⟨hrec1, hrec2⟩
    rw [hfix]
    exact (OMA.P_mo_492388_R1_H1.step_exists
      hK_count hK_trace B (fun C _ => G C) hrec1 hrec2).choose_spec
  have hG_agree : ∀ B₁ B₂ : ↥K, {x | x ∈ B₁.1 ∧ x ∈ B₂.1 ∧ G B₁ x ≠ G B₂ x}.Finite := by
    intro B₁ B₂
    rcases trichotomous_of r B₁ B₂ with hlt | rfl | hgt
    · refine ((hG B₂).2 B₁ hlt).subset ?_
      rintro x ⟨h1, h2, hne⟩
      exact ⟨h2, h1, hne.symm⟩
    · simp
    · exact (hG B₁).2 B₂ hgt
  let f : Set ℝ → ℝ → ℕ := fun A =>
    if hA : A.Countable then
      let h := hK_cof A hA
      G ⟨h.choose, h.choose_spec.1⟩
    else fun _ => 0
  refine ⟨f, ?_, ?_⟩
  · intro A hA n
    have hfA : f A = G ⟨(hK_cof A hA).choose, (hK_cof A hA).choose_spec.1⟩ := dif_pos hA
    rw [hfA]
    exact ((hG _).1 n).subset fun x hx => ⟨(hK_cof A hA).choose_spec.2 hx.1, hx.2⟩
  · intro A₁ A₂ hA₁ hA₂
    have hf₁ : f A₁ = G ⟨(hK_cof A₁ hA₁).choose, (hK_cof A₁ hA₁).choose_spec.1⟩ := dif_pos hA₁
    have hf₂ : f A₂ = G ⟨(hK_cof A₂ hA₂).choose, (hK_cof A₂ hA₂).choose_spec.1⟩ := dif_pos hA₂
    rw [hf₁, hf₂]
    exact (hG_agree _ _).subset fun x hx =>
      ⟨(hK_cof A₁ hA₁).choose_spec.2 hx.1, (hK_cof A₂ hA₂).choose_spec.2 hx.2.1, hx.2.2⟩
