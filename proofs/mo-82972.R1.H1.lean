import OMAReductions.R_mo_82972_R1

-- Credit: @longvvy
namespace OMA.P_mo_82972_R1_H1

open FirstOrder
open OMA.S_mo_82972 hiding main

universe u

section FormulaHelpers

variable {α : Type}

private def fMem (i j : α) : setLanguage.Formula α :=
  Language.Relations.formula₂ MemSymbol.mem (.var i) (.var j)

private def fEq (i j : α) : setLanguage.Formula α :=
  Language.Term.equal (.var i) (.var j)

private noncomputable def fAll (φ : setLanguage.Formula (α ⊕ Unit)) : setLanguage.Formula α :=
  φ.iAlls Unit

private noncomputable def fEx (φ : setLanguage.Formula (α ⊕ Unit)) : setLanguage.Formula α :=
  φ.iExs Unit

private noncomputable def fAlls (β : Type) [Finite β] (φ : setLanguage.Formula (α ⊕ β)) :
    setLanguage.Formula α :=
  φ.iAlls β

private def fSub {k : ℕ} (φ : setLanguage.Formula (Fin k)) (g : Fin k → α) :
    setLanguage.Formula α :=
  φ.relabel g

private lemma realize_fMem {M : Type u} (E : M → M → Prop) (w : α → M) (i j : α) :
    (letI := setStructure E; (fMem i j).Realize w) ↔ E (w i) (w j) := by
  letI := setStructure E
  exact Language.Formula.realize_rel₂

private lemma realize_fEq {M : Type u} (E : M → M → Prop) (w : α → M) (i j : α) :
    (letI := setStructure E; (fEq i j).Realize w) ↔ w i = w j := by
  letI := setStructure E
  exact Language.Formula.realize_equal

private lemma realize_fAll {M : Type u} (E : M → M → Prop) (w : α → M)
    (φ : setLanguage.Formula (α ⊕ Unit)) :
    (letI := setStructure E; (fAll φ).Realize w) ↔
      ∀ x : M, (letI := setStructure E; φ.Realize (Sum.elim w fun _ => x)) := by
  letI := setStructure E
  rw [fAll, Language.Formula.realize_iAlls]
  exact ⟨fun h x => h (fun _ => x), fun h x => by
    have : x = fun _ => x () := funext fun _ => rfl
    rw [this]; exact h (x ())⟩

private lemma realize_fEx {M : Type u} (E : M → M → Prop) (w : α → M)
    (φ : setLanguage.Formula (α ⊕ Unit)) :
    (letI := setStructure E; (fEx φ).Realize w) ↔
      ∃ x : M, (letI := setStructure E; φ.Realize (Sum.elim w fun _ => x)) := by
  letI := setStructure E
  rw [fEx, Language.Formula.realize_iExs]
  exact ⟨fun ⟨x, hx⟩ => ⟨x (), by
      have : (fun _ => x ()) = x := funext fun _ => rfl
      rw [this]; exact hx⟩,
    fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

private lemma realize_fAlls {β : Type} [Finite β] {M : Type u} (E : M → M → Prop) (w : α → M)
    (φ : setLanguage.Formula (α ⊕ β)) :
    (letI := setStructure E; (fAlls β φ).Realize w) ↔
      ∀ x : β → M, (letI := setStructure E; φ.Realize (Sum.elim w x)) := by
  letI := setStructure E
  exact Language.Formula.realize_iAlls

private lemma realize_fSub {k : ℕ} {M : Type u} (E : M → M → Prop) (w : α → M)
    (φ : setLanguage.Formula (Fin k)) (g : Fin k → α) :
    (letI := setStructure E; (fSub φ g).Realize w) ↔ Satisfies E φ (w ∘ g) := by
  letI := setStructure E
  exact Language.Formula.realize_relabel

private lemma realize_inf {M : Type u} (E : M → M → Prop) (w : α → M)
    (φ ψ : setLanguage.Formula α) :
    (letI := setStructure E; (φ ⊓ ψ).Realize w) ↔
      (letI := setStructure E; φ.Realize w) ∧ (letI := setStructure E; ψ.Realize w) := by
  letI := setStructure E
  exact Language.Formula.realize_inf

private lemma realize_sup {M : Type u} (E : M → M → Prop) (w : α → M)
    (φ ψ : setLanguage.Formula α) :
    (letI := setStructure E; (φ ⊔ ψ).Realize w) ↔
      (letI := setStructure E; φ.Realize w) ∨ (letI := setStructure E; ψ.Realize w) := by
  letI := setStructure E
  exact Language.Formula.realize_sup

private lemma realize_imp {M : Type u} (E : M → M → Prop) (w : α → M)
    (φ ψ : setLanguage.Formula α) :
    (letI := setStructure E; (φ.imp ψ).Realize w) ↔
      ((letI := setStructure E; φ.Realize w) → (letI := setStructure E; ψ.Realize w)) := by
  letI := setStructure E
  exact Language.Formula.realize_imp

private lemma realize_iff {M : Type u} (E : M → M → Prop) (w : α → M)
    (φ ψ : setLanguage.Formula α) :
    (letI := setStructure E; (φ.iff ψ).Realize w) ↔
      ((letI := setStructure E; φ.Realize w) ↔ (letI := setStructure E; ψ.Realize w)) := by
  letI := setStructure E
  exact Language.Formula.realize_iff

private lemma realize_not {M : Type u} (E : M → M → Prop) (w : α → M)
    (φ : setLanguage.Formula α) :
    (letI := setStructure E; φ.not.Realize w) ↔ ¬ (letI := setStructure E; φ.Realize w) := by
  letI := setStructure E
  exact Language.Formula.realize_not

private noncomputable def fIsEmpty (a : α) : setLanguage.Formula α :=
  fAll (fMem (.inr ()) (.inl a)).not

private lemma realize_fIsEmpty {M : Type u} (E : M → M → Prop) (w : α → M) (a : α) :
    (letI := setStructure E; (fIsEmpty a).Realize w) ↔ IsEmptySet E (w a) := by
  simp only [fIsEmpty, realize_fAll, realize_not, realize_fMem, Sum.elim_inl, Sum.elim_inr,
    IsEmptySet]

private noncomputable def fIsSubset (a b : α) : setLanguage.Formula α :=
  fAll ((fMem (.inr ()) (.inl a)).imp (fMem (.inr ()) (.inl b)))

private lemma realize_fIsSubset {M : Type u} (E : M → M → Prop) (w : α → M) (a b : α) :
    (letI := setStructure E; (fIsSubset a b).Realize w) ↔ IsSubset E (w a) (w b) := by
  simp only [fIsSubset, realize_fAll, realize_imp, realize_fMem, Sum.elim_inl, Sum.elim_inr,
    IsSubset]

private noncomputable def fIsPair (p a b : α) : setLanguage.Formula α :=
  fAll ((fMem (.inr ()) (.inl p)).iff (fEq (.inr ()) (.inl a) ⊔ fEq (.inr ()) (.inl b)))

private lemma realize_fIsPair {M : Type u} (E : M → M → Prop) (w : α → M) (p a b : α) :
    (letI := setStructure E; (fIsPair p a b).Realize w) ↔ IsPair E (w p) (w a) (w b) := by
  simp only [fIsPair, realize_fAll, realize_iff, realize_sup, realize_fMem, realize_fEq,
    Sum.elim_inl, Sum.elim_inr, IsPair]

private noncomputable def fIsSuccessor (s a : α) : setLanguage.Formula α :=
  fAll ((fMem (.inr ()) (.inl s)).iff (fMem (.inr ()) (.inl a) ⊔ fEq (.inr ()) (.inl a)))

private lemma realize_fIsSuccessor {M : Type u} (E : M → M → Prop) (w : α → M) (s a : α) :
    (letI := setStructure E; (fIsSuccessor s a).Realize w) ↔ IsSuccessor E (w s) (w a) := by
  simp only [fIsSuccessor, realize_fAll, realize_iff, realize_sup, realize_fMem, realize_fEq,
    Sum.elim_inl, Sum.elim_inr, IsSuccessor]

private noncomputable def fIsInductive (a : α) : setLanguage.Formula α :=
  fEx (fIsEmpty (.inr ()) ⊓ fMem (.inr ()) (.inl a)) ⊓
    fAll ((fMem (.inr ()) (.inl a)).imp
      (fEx (fIsSuccessor (.inr ()) (.inl (.inr ())) ⊓ fMem (.inr ()) (.inl (.inl a)))))

private lemma realize_fIsInductive {M : Type u} (E : M → M → Prop) (w : α → M) (a : α) :
    (letI := setStructure E; (fIsInductive a).Realize w) ↔ IsInductive E (w a) := by
  simp only [fIsInductive, realize_inf, realize_fEx, realize_fAll, realize_imp, realize_fIsEmpty,
    realize_fIsSuccessor, realize_fMem, Sum.elim_inl, Sum.elim_inr, IsInductive]

private noncomputable def fIsOrderedPair (p a b : α) : setLanguage.Formula α :=
  fEx (fEx (
    fIsPair (.inl (.inr ())) (.inl (.inl a)) (.inl (.inl a)) ⊓
    fIsPair (.inr ()) (.inl (.inl a)) (.inl (.inl b)) ⊓
    fIsPair (.inl (.inl p)) (.inl (.inr ())) (.inr ())))

private lemma realize_fIsOrderedPair {M : Type u} (E : M → M → Prop) (w : α → M) (p a b : α) :
    (letI := setStructure E; (fIsOrderedPair p a b).Realize w) ↔
      IsOrderedPair E (w p) (w a) (w b) := by
  simp only [fIsOrderedPair, realize_fEx, realize_inf, realize_fIsPair, Sum.elim_inl, Sum.elim_inr,
    IsOrderedPair, and_assoc]

private noncomputable def fRelated (r a b : α) : setLanguage.Formula α :=
  fEx (fIsOrderedPair (.inr ()) (.inl a) (.inl b) ⊓ fMem (.inr ()) (.inl r))

private lemma realize_fRelated {M : Type u} (E : M → M → Prop) (w : α → M) (r a b : α) :
    (letI := setStructure E; (fRelated r a b).Realize w) ↔ Related E (w r) (w a) (w b) := by
  simp only [fRelated, realize_fEx, realize_inf, realize_fIsOrderedPair, realize_fMem,
    Sum.elim_inl, Sum.elim_inr, Related]

private noncomputable def fIsFunctionOn (f a : α) : setLanguage.Formula α :=
  fAll ((fMem (.inr ()) (.inl f)).imp
    (fEx (fEx (fMem (.inl (.inr ())) (.inl (.inl (.inl a))) ⊓
      fIsOrderedPair (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ()))))) ⊓
  fAll ((fMem (.inr ()) (.inl a)).imp
    (fEx (fRelated (.inl (.inl f)) (.inl (.inr ())) (.inr ()) ⊓
      fAll ((fRelated (.inl (.inl (.inl f))) (.inl (.inl (.inr ()))) (.inr ())).imp
        (fEq (.inr ()) (.inl (.inr ())))))))

private lemma realize_fIsFunctionOn {M : Type u} (E : M → M → Prop) (w : α → M) (f a : α) :
    (letI := setStructure E; (fIsFunctionOn f a).Realize w) ↔ IsFunctionOn E (w f) (w a) := by
  simp only [fIsFunctionOn, realize_inf, realize_fAll, realize_fEx, realize_imp, realize_fMem,
    realize_fIsOrderedPair, realize_fRelated, realize_fEq, Sum.elim_inl, Sum.elim_inr,
    IsFunctionOn, ExistsUnique]

private noncomputable def fIsInjection (f a b : α) : setLanguage.Formula α :=
  fIsFunctionOn f a ⊓
  fAll (fAll ((fRelated (.inl (.inl f)) (.inl (.inr ())) (.inr ())).imp
    (fMem (.inr ()) (.inl (.inl b))))) ⊓
  fAll (fAll (fAll (
    (fRelated (.inl (.inl (.inl f))) (.inl (.inl (.inr ()))) (.inr ())).imp
    ((fRelated (.inl (.inl (.inl f))) (.inl (.inr ())) (.inr ())).imp
      (fEq (.inl (.inl (.inr ()))) (.inl (.inr ())))))))

private lemma realize_fIsInjection {M : Type u} (E : M → M → Prop) (w : α → M) (f a b : α) :
    (letI := setStructure E; (fIsInjection f a b).Realize w) ↔
      IsInjection E (w f) (w a) (w b) := by
  simp only [fIsInjection, realize_inf, realize_fIsFunctionOn, realize_fAll, realize_imp,
    realize_fRelated, realize_fMem, realize_fEq, Sum.elim_inl, Sum.elim_inr, IsInjection,
    and_assoc]

private noncomputable def fCardLE (a b : α) : setLanguage.Formula α :=
  fEx (fIsInjection (.inr ()) (.inl a) (.inl b))

private lemma realize_fCardLE {M : Type u} (E : M → M → Prop) (w : α → M) (a b : α) :
    (letI := setStructure E; (fCardLE a b).Realize w) ↔ CardLE E (w a) (w b) := by
  simp only [fCardLE, realize_fEx, realize_fIsInjection, Sum.elim_inl, Sum.elim_inr, CardLE]

private noncomputable def sExt : setLanguage.Sentence :=
  fAll (fAll ((fAll ((fMem (.inr ()) (.inl (.inl (.inr ())))).iff
      (fMem (.inr ()) (.inl (.inr ()))))).imp (fEq (.inl (.inr ())) (.inr ()))))

private lemma realize_sExt {M : Type u} (E : M → M → Prop) :
    (letI := setStructure E; M ⊨ sExt) ↔ Extensionality E := by
  simp only [Language.Sentence.Realize, sExt, realize_fAll, realize_imp, realize_iff,
    realize_fMem, realize_fEq, Sum.elim_inl, Sum.elim_inr, Extensionality]

private noncomputable def sEmpty : setLanguage.Sentence :=
  fEx (fIsEmpty (.inr ()))

private lemma realize_sEmpty {M : Type u} (E : M → M → Prop) :
    (letI := setStructure E; M ⊨ sEmpty) ↔ EmptySet E := by
  simp only [Language.Sentence.Realize, sEmpty, realize_fEx, realize_fIsEmpty, Sum.elim_inr,
    EmptySet]

private noncomputable def sPair : setLanguage.Sentence :=
  fAll (fAll (fEx (fIsPair (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ())))))

private lemma realize_sPair {M : Type u} (E : M → M → Prop) :
    (letI := setStructure E; M ⊨ sPair) ↔ Pairing E := by
  simp only [Language.Sentence.Realize, sPair, realize_fAll, realize_fEx, realize_fIsPair,
    Sum.elim_inl, Sum.elim_inr, Pairing]

private noncomputable def sUnion : setLanguage.Sentence :=
  fAll (fEx (fAll ((fMem (.inr ()) (.inl (.inr ()))).iff
    (fEx (fMem (.inr ()) (.inl (.inl (.inl (.inr ())))) ⊓ fMem (.inl (.inr ())) (.inr ()))))))

private lemma realize_sUnion {M : Type u} (E : M → M → Prop) :
    (letI := setStructure E; M ⊨ sUnion) ↔ OMA.S_mo_82972.Union E := by
  simp only [Language.Sentence.Realize, sUnion, realize_fAll, realize_fEx, realize_iff,
    realize_inf, realize_fMem, Sum.elim_inl, Sum.elim_inr, OMA.S_mo_82972.Union]

private noncomputable def sPower : setLanguage.Sentence :=
  fAll (fEx (fAll ((fMem (.inr ()) (.inl (.inr ()))).iff
    (fIsSubset (.inr ()) (.inl (.inl (.inr ())))))))

private lemma realize_sPower {M : Type u} (E : M → M → Prop) :
    (letI := setStructure E; M ⊨ sPower) ↔ PowerSet E := by
  simp only [Language.Sentence.Realize, sPower, realize_fAll, realize_fEx, realize_iff,
    realize_fMem, realize_fIsSubset, Sum.elim_inl, Sum.elim_inr, PowerSet]

private noncomputable def sInf : setLanguage.Sentence :=
  fEx (fIsInductive (.inr ()))

private lemma realize_sInf {M : Type u} (E : M → M → Prop) :
    (letI := setStructure E; M ⊨ sInf) ↔ Infinity E := by
  simp only [Language.Sentence.Realize, sInf, realize_fEx, realize_fIsInductive, Sum.elim_inr,
    Infinity]

private noncomputable def sFound : setLanguage.Sentence :=
  fAll ((fEx (fMem (.inr ()) (.inl (.inr ())))).imp
    (fEx (fMem (.inr ()) (.inl (.inr ())) ⊓
      fAll ((fMem (.inr ()) (.inl (.inl (.inr ())))).imp
        (fMem (.inr ()) (.inl (.inr ()))).not))))

private lemma realize_sFound {M : Type u} (E : M → M → Prop) :
    (letI := setStructure E; M ⊨ sFound) ↔ Foundation E := by
  simp only [Language.Sentence.Realize, sFound, realize_fAll, realize_fEx, realize_imp,
    realize_inf, realize_not, realize_fMem, Sum.elim_inl, Sum.elim_inr, Foundation]

private noncomputable def sSep (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) :
    setLanguage.Sentence :=
  fAlls (Fin n) (fAll (fEx (fAll ((fMem (.inr ()) (.inl (.inr ()))).iff
    (fMem (.inr ()) (.inl (.inl (.inr ()))) ⊓
      fSub φ (Fin.cons (.inr ()) (fun i => .inl (.inl (.inl (.inr i))))))))))

private lemma realize_sSep (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1)))
    {M : Type u} (E : M → M → Prop) :
    (letI := setStructure E; M ⊨ sSep n φ) ↔
      ∀ (v : Fin n → M) a, ∃ b, ∀ x, E x b ↔ E x a ∧ Satisfies E φ (Fin.cons x v) := by
  simp only [Language.Sentence.Realize, sSep, realize_fAlls, realize_fAll, realize_fEx,
    realize_iff, realize_inf, realize_fMem, realize_fSub, Sum.elim_inl, Sum.elim_inr,
    Function.comp_def]
  refine forall_congr' fun v => forall_congr' fun a => exists_congr fun b =>
    forall_congr' fun x => iff_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact iff_of_eq (congrArg (Satisfies E φ) (funext fun k => by
    cases k using Fin.cases <;> rfl))

private noncomputable def sRepl (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) :
    setLanguage.Sentence :=
  fAlls (Fin n) (fAll (
    (fAll ((fMem (.inr ()) (.inl (.inr ()))).imp
      (fEx (fSub φ (Fin.cons (.inl (.inr ())) (Fin.cons (.inr ())
          (fun i => .inl (.inl (.inl (.inr i)))))) ⊓
        fAll ((fSub φ (Fin.cons (.inl (.inl (.inr ()))) (Fin.cons (.inr ())
            (fun i => .inl (.inl (.inl (.inl (.inr i)))))))).imp
          (fEq (.inr ()) (.inl (.inr ())))))))).imp
    (fEx (fAll ((fMem (.inr ()) (.inl (.inr ()))).iff
      (fEx (fMem (.inr ()) (.inl (.inl (.inl (.inr ())))) ⊓
        fSub φ (Fin.cons (.inr ()) (Fin.cons (.inl (.inr ()))
          (fun i => .inl (.inl (.inl (.inl (.inr i))))))))))))))

private lemma realize_sRepl (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2)))
    {M : Type u} (E : M → M → Prop) :
    (letI := setStructure E; M ⊨ sRepl n φ) ↔
      ∀ (v : Fin n → M) a,
        (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y v))) →
          ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y v)) := by
  simp only [Language.Sentence.Realize, sRepl, realize_fAlls, realize_fAll, realize_fEx,
    realize_imp, realize_iff, realize_inf, realize_fMem, realize_fEq, realize_fSub,
    Sum.elim_inl, Sum.elim_inr, Function.comp_def, ExistsUnique]
  refine forall_congr' fun v => forall_congr' fun a => imp_congr ?_ ?_
  · refine forall_congr' fun x => imp_congr Iff.rfl (exists_congr fun y => and_congr ?_ ?_)
    · exact iff_of_eq (congrArg (Satisfies E φ) (funext fun k => by
        cases k using Fin.cases with
        | zero => rfl
        | succ k => cases k using Fin.cases <;> rfl))
    · refine forall_congr' fun y' => imp_congr ?_ Iff.rfl
      exact iff_of_eq (congrArg (Satisfies E φ) (funext fun k => by
        cases k using Fin.cases with
        | zero => rfl
        | succ k => cases k using Fin.cases <;> rfl))
  · refine exists_congr fun b => forall_congr' fun y => iff_congr Iff.rfl
      (exists_congr fun x => and_congr Iff.rfl ?_)
    exact iff_of_eq (congrArg (Satisfies E φ) (funext fun k => by
      cases k using Fin.cases with
      | zero => rfl
      | succ k => cases k using Fin.cases <;> rfl))

private noncomputable def sTotal : setLanguage.Sentence :=
  fAll (fAll (fCardLE (.inl (.inr ())) (.inr ()) ⊔ fCardLE (.inr ()) (.inl (.inr ()))))

private lemma realize_sTotal {M : Type u} (E : M → M → Prop) :
    (letI := setStructure E; M ⊨ sTotal) ↔ ∀ a b : M, CardLE E a b ∨ CardLE E b a := by
  simp only [Language.Sentence.Realize, sTotal, realize_fAll, realize_sup, realize_fCardLE,
    Sum.elim_inl, Sum.elim_inr]

private def zfTotalTheory : setLanguage.Theory :=
  {sExt, sEmpty, sPair, sUnion, sPower, sInf, sFound, sTotal} ∪
    Set.range (fun t : Σ n, setLanguage.Formula (Fin (n + 1)) => sSep t.1 t.2) ∪
    Set.range (fun t : Σ n, setLanguage.Formula (Fin (n + 2)) => sRepl t.1 t.2)

private lemma models_zfTotalTheory_iff {M : Type u} (E : M → M → Prop) :
    (letI := setStructure E; M ⊨ zfTotalTheory) ↔
      ModelsZF E ∧ ∀ a b : M, CardLE E a b ∨ CardLE E b a := by
  letI := setStructure E
  simp only [zfTotalTheory, Language.Theory.model_union_iff, Language.Theory.model_insert_iff,
    Language.Theory.model_singleton_iff, realize_sExt, realize_sEmpty, realize_sPair,
    realize_sUnion, realize_sPower, realize_sInf, realize_sFound, realize_sTotal]
  have hS : (M ⊨ Set.range (fun t : Σ n, setLanguage.Formula (Fin (n + 1)) => sSep t.1 t.2)) ↔
      Separation E := by
    constructor
    · intro h n φ
      exact (realize_sSep n φ E).mp (h.realize_of_mem _ ⟨⟨n, φ⟩, rfl⟩)
    · intro h
      refine ⟨fun _ ⟨⟨n, φ⟩, eq⟩ => ?_⟩
      exact eq ▸ (realize_sSep n φ E).mpr (h n φ)
  have hR : (M ⊨ Set.range (fun t : Σ n, setLanguage.Formula (Fin (n + 2)) => sRepl t.1 t.2)) ↔
      Replacement E := by
    constructor
    · intro h n φ
      exact (realize_sRepl n φ E).mp (h.realize_of_mem _ ⟨⟨n, φ⟩, rfl⟩)
    · intro h
      refine ⟨fun _ ⟨⟨n, φ⟩, eq⟩ => ?_⟩
      exact eq ▸ (realize_sRepl n φ E).mpr (h n φ)
  rw [hS, hR]
  simp only [ModelsZF]
  tauto

end FormulaHelpers

section ZFSetModel

private abbrev zfMem (x y : ZFSet.{0}) : Prop := x ∈ y

private lemma isPair_iff_zfSet {p a b : ZFSet.{0}} :
    IsPair zfMem p a b ↔ p = ({a, b} : ZFSet.{0}) := by
  constructor
  · intro h
    ext x
    rw [ZFSet.mem_pair]
    exact h x
  · rintro rfl x
    exact ZFSet.mem_pair

private lemma isOrderedPair_iff_zfSet {p a b : ZFSet.{0}} :
    IsOrderedPair zfMem p a b ↔ p = ZFSet.pair a b := by
  constructor
  · rintro ⟨l, r, hl, hr, hp⟩
    rw [isPair_iff_zfSet] at hl hr hp
    have hl' : l = ({a} : ZFSet.{0}) := by
      rw [hl]
      ext x
      simp [ZFSet.mem_singleton]
    rw [hp, hl', hr, ZFSet.pair]
  · rintro rfl
    refine ⟨{a}, {a, b}, ?_, ?_, ?_⟩
    · intro x; simp [zfMem, ZFSet.mem_singleton]
    · intro x; simp [zfMem]
    · intro x; simp [zfMem, ZFSet.pair]

private lemma related_iff_zfSet {r a b : ZFSet.{0}} :
    Related zfMem r a b ↔ ZFSet.pair a b ∈ r := by
  constructor
  · rintro ⟨p, hp, hpr⟩
    rwa [isOrderedPair_iff_zfSet.mp hp] at hpr
  · intro h
    exact ⟨ZFSet.pair a b, isOrderedPair_iff_zfSet.mpr rfl, h⟩

private lemma zfSet_modelsZF : ModelsZF zfMem := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Extensionality
    intro a b h
    exact ZFSet.ext h
  · -- EmptySet
    exact ⟨∅, fun x hx => ZFSet.notMem_empty x hx⟩
  · -- Pairing
    intro a b
    exact ⟨{a, b}, fun x => ZFSet.mem_pair⟩
  · -- Union
    intro a
    exact ⟨ZFSet.sUnion a, fun x => ZFSet.mem_sUnion⟩
  · -- PowerSet
    intro a
    exact ⟨ZFSet.powerset a, fun x => ZFSet.mem_powerset⟩
  · -- Infinity
    refine ⟨ZFSet.omega, ⟨∅, fun x hx => ZFSet.notMem_empty x hx, ZFSet.omega_zero⟩, ?_⟩
    intro x hx
    exact ⟨insert x x, fun y => by simp [zfMem, ZFSet.mem_insert_iff, or_comm], ZFSet.omega_succ hx⟩
  · -- Foundation
    intro a ⟨x, hx⟩
    have hne : a ≠ ∅ := fun h => ZFSet.notMem_empty x (h ▸ hx)
    obtain ⟨y, hy, hdisj⟩ := ZFSet.regularity a hne
    refine ⟨y, hy, fun z hza hzy => ?_⟩
    have hmem : z ∈ a ∩ y := ZFSet.mem_inter.mpr ⟨hza, hzy⟩
    rw [hdisj] at hmem
    exact ZFSet.notMem_empty z hmem
  · -- Separation
    intro n φ v a
    refine ⟨a.sep fun x => Satisfies zfMem φ (Fin.cons x v), fun x => ZFSet.mem_sep⟩
  · -- Replacement
    intro n φ v a huniq
    let f : a → ZFSet.{0} := fun x =>
      (huniq x.1 x.2).choose
    refine ⟨ZFSet.range f, fun y => ?_⟩
    change y ∈ ZFSet.range f ↔ _
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨x, hxa⟩, rfl⟩
      exact ⟨x, hxa, (huniq x hxa).choose_spec.1⟩
    · rintro ⟨x, hxa, hxy⟩
      refine ⟨⟨x, hxa⟩, ?_⟩
      exact ((huniq x hxa).choose_spec.2 y hxy).symm

private lemma zfSet_cardLE_of_embedding {a b : ZFSet.{0}} (g : a ↪ b) : CardLE zfMem a b := by
  let f : ZFSet.{0} := ZFSet.pairSep (fun x y => ∃ hx : x ∈ a, (g ⟨x, hx⟩).1 = y) a b
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    change p ∈ f at hp
    rw [ZFSet.mem_pairSep] at hp
    obtain ⟨x, hxa, y, _, rfl, _⟩ := hp
    exact ⟨x, y, hxa, isOrderedPair_iff_zfSet.mpr rfl⟩
  · intro x hxa
    refine ⟨(g ⟨x, hxa⟩).1, ?_, ?_⟩
    · dsimp only
      rw [related_iff_zfSet, ZFSet.mem_pairSep]
      exact ⟨x, hxa, (g ⟨x, hxa⟩).1, (g ⟨x, hxa⟩).2, rfl, hxa, rfl⟩
    · intro y hy
      rw [related_iff_zfSet, ZFSet.mem_pairSep] at hy
      obtain ⟨x', _, y', _, hpair, hx', hgx⟩ := hy
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpair
      exact hgx.symm
  · intro x y hxy
    rw [related_iff_zfSet, ZFSet.mem_pairSep] at hxy
    obtain ⟨x', _, y', hyb, hpair, _, _⟩ := hxy
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpair
    exact hyb
  · intro x x' y hx hx'
    rw [related_iff_zfSet, ZFSet.mem_pairSep] at hx hx'
    obtain ⟨x₁, _, y₁, _, hp₁, hx₁, hgx₁⟩ := hx
    obtain ⟨x₂, _, y₂, _, hp₂, hx₂, hgx₂⟩ := hx'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp₁
    obtain ⟨rfl, heqy⟩ := ZFSet.pair_inj.mp hp₂
    have hsub : g ⟨x, hx₁⟩ = g ⟨x', hx₂⟩ := Subtype.ext (by rw [hgx₁, hgx₂, heqy])
    exact congrArg Subtype.val (g.injective hsub)

private lemma zfSet_cardLE_total (a b : ZFSet.{0}) : CardLE zfMem a b ∨ CardLE zfMem b a := by
  rcases le_total (Cardinal.mk a) (Cardinal.mk b) with h | h
  · obtain ⟨g⟩ := (Cardinal.le_def a b).mp h
    exact Or.inl (zfSet_cardLE_of_embedding g)
  · obtain ⟨g⟩ := (Cardinal.le_def b a).mp h
    exact Or.inr (zfSet_cardLE_of_embedding g)

end ZFSetModel

private lemma exists_small_zfTotal_model :
    ∃ (M : Type) (E : M → M → Prop), ModelsZF E ∧
      ∀ a b : M, CardLE E a b ∨ CardLE E b a := by
  letI : setLanguage.Structure ZFSet.{0} := setStructure zfMem
  have hBig : ZFSet.{0} ⊨ zfTotalTheory :=
    (models_zfTotalTheory_iff zfMem).mpr ⟨zfSet_modelsZF, zfSet_cardLE_total⟩
  obtain ⟨S, hS⟩ := Language.exists_small_elementarySubstructure setLanguage ZFSet.{0}
  letI : Small.{0} S := hS
  let M : Type := Shrink.{0} S
  let e : M ≃ S := (equivShrink S).symm
  let E : M → M → Prop := fun x y => (e x : ZFSet.{0}) ∈ (e y : ZFSet.{0})
  letI : setLanguage.Structure M := setStructure E
  let iso : M ≃[setLanguage] S :=
    { toEquiv := e
      map_fun' := fun f _ => Empty.elim f
      map_rel' := fun r v => by
        cases r
        rfl }
  have hEq : M ≅[setLanguage] ZFSet.{0} :=
    iso.toElementaryEmbedding.elementarilyEquivalent.trans
      S.subtype.elementarilyEquivalent
  have hSmall : M ⊨ zfTotalTheory :=
    ⟨fun φ hφ => (hEq.realize_sentence φ).mpr (hBig.realize_of_mem φ hφ)⟩
  exact ⟨M, E, (models_zfTotalTheory_iff E).mp hSmall⟩

private lemma spectrum_eq_singleton {M : Type} {E : M → M → Prop}
    (hempty : EmptySet E) (htot : ∀ a b : M, CardLE E a b ∨ CardLE E b a) (n : ℕ) :
    HasMaximalAntichainOfSize E n ↔ n = 1 := by
  obtain ⟨e₀, _⟩ := hempty
  constructor
  · rintro ⟨A, hanti, hmax⟩
    match n with
    | 0 =>
      obtain ⟨i, _⟩ := hmax e₀
      exact Fin.elim0 i
    | 1 => rfl
    | k + 2 =>
      have hne : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by simp
      rcases htot (A ⟨0, by omega⟩) (A ⟨1, by omega⟩) with h | h
      · exact (hanti _ _ hne h).elim
      · exact (hanti _ _ hne.symm h).elim
  · rintro rfl
    refine ⟨fun _ => e₀, ?_, fun b => ⟨0, htot b e₀⟩⟩
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim

end OMA.P_mo_82972_R1_H1

theorem OMA.solution : OMA.R_mo_82972_R1.H1 := by
  obtain ⟨M, E, hZF, htot⟩ := OMA.P_mo_82972_R1_H1.exists_small_zfTotal_model
  exact ⟨M, E, hZF, OMA.P_mo_82972_R1_H1.spectrum_eq_singleton hZF.2.1 htot⟩
