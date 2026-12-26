import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3

-- Proof of Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H2.R3.H2
-- Credit: @longvvy

open Finset SimpleGraph

namespace Arxiv260706396H2Proof

/-! ### Part 1: Concrete Petersen graph and small cubic templates -/

def petInc : Fin 10 → Finset (Fin 15) :=
  ![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
    {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}]

def petEnds : Fin 15 → Sym2 (Fin 10) :=
  ![s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0),
    s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9),
    s(5, 7), s(6, 8), s(7, 9), s(5, 8), s(6, 9)]

lemma mem_petEnds_iff (w : Fin 10) (e : Fin 15) : w ∈ petEnds e ↔ e ∈ petInc w := by
  revert w e; decide

def petAdjBool : Fin 10 → Fin 10 → Bool
  | 0, 1 | 1, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 3 | 3, 2 => true
  | 3, 4 | 4, 3 => true
  | 4, 0 | 0, 4 => true
  | 0, 5 | 5, 0 => true
  | 1, 6 | 6, 1 => true
  | 2, 7 | 7, 2 => true
  | 3, 8 | 8, 3 => true
  | 4, 9 | 9, 4 => true
  | 5, 7 | 7, 5 => true
  | 6, 8 | 8, 6 => true
  | 7, 9 | 9, 7 => true
  | 5, 8 | 8, 5 => true
  | 6, 9 | 9, 6 => true
  | _, _ => false

def petEdgeOf (u v : Fin 10) : Fin 15 :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => 0
  | 1, 2 | 2, 1 => 1
  | 2, 3 | 3, 2 => 2
  | 3, 4 | 4, 3 => 3
  | 4, 0 | 0, 4 => 4
  | 0, 5 | 5, 0 => 5
  | 1, 6 | 6, 1 => 6
  | 2, 7 | 7, 2 => 7
  | 3, 8 | 8, 3 => 8
  | 4, 9 | 9, 4 => 9
  | 5, 7 | 7, 5 => 10
  | 6, 8 | 8, 6 => 11
  | 7, 9 | 9, 7 => 12
  | 5, 8 | 8, 5 => 13
  | 6, 9 | 9, 6 => 14
  | _, _ => 0

lemma petEnds_petEdgeOf (u v : Fin 10) (h : petAdjBool u v = true) :
    petEnds (petEdgeOf u v) = s(u, v) := by
  revert u v h; decide

lemma petEdgeOf_petEnds (e : Fin 15) (u v : Fin 10) (h : petEnds e = s(u, v)) :
    petEdgeOf u v = e := by
  revert e u v h; decide

lemma petAdj_of_petEnds (e : Fin 15) (u v : Fin 10) (h : petEnds e = s(u, v)) :
    petAdjBool u v = true := by
  revert e u v h; decide

lemma petAdj_card (w : Fin 10) : (univ.filter fun u : Fin 10 => petAdjBool w u = true).card = 3 := by
  revert w; decide

/-! ### Part 2: Finite loopless 3-regular multigraphs -/

def incEdges {W E : Type} [Fintype E] [DecidableEq W] (ends : E → Sym2 W) (v : W) : Finset E :=
  univ.filter (fun e => v ∈ ends e)

def Crosses {W : Type} (S : Finset W) (e : Sym2 W) : Prop :=
  ∃ x ∈ S, ∃ y ∉ S, e = s(x, y)

noncomputable def cutEdges {W E : Type} [Fintype E] [DecidableEq W]
    (ends : E → Sym2 W) (S : Finset W) : Finset E :=
  letI : DecidablePred (fun e => Crosses S (ends e)) := Classical.decPred _
  univ.filter (fun e => Crosses S (ends e))

lemma crosses_pair_iff {W : Type} [DecidableEq W] {S : Finset W} {x y : W} :
    Crosses S s(x, y) ↔ (x ∈ S ∧ y ∉ S) ∨ (x ∉ S ∧ y ∈ S) := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨x, hx, y, hy, rfl⟩
    · exact ⟨y, hy, x, hx, Sym2.eq_swap⟩

@[simp] lemma mem_cutEdges {W E : Type} [Fintype E] [DecidableEq W]
    (ends : E → Sym2 W) (S : Finset W) (e : E) :
    e ∈ cutEdges ends S ↔ Crosses S (ends e) := by
  classical
  simp [cutEdges]

structure CubicMulti (W E : Type) [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] where
  ends : E → Sym2 W
  loopless : ∀ e, ¬ (ends e).IsDiag
  cubic : ∀ v, (incEdges ends v).card = 3
  conn2 : ∀ S : Finset W, S.Nonempty → S ≠ univ → 2 ≤ (cutEdges ends S).card

def IsThreeEdgeColoring {W E : Type} [Fintype E] [DecidableEq W]
    (ends : E → Sym2 W) (c : E → Fin 3) : Prop :=
  ∀ v : W, ∀ e₁ ∈ incEdges ends v, ∀ e₂ ∈ incEdges ends v, e₁ ≠ e₂ → c e₁ ≠ c e₂

def HasThreeEdgeColoring {W E : Type} [Fintype E] [DecidableEq W]
    (ends : E → Sym2 W) : Prop :=
  ∃ c : E → Fin 3, IsThreeEdgeColoring ends c

lemma color_surj_at {W E : Type} [Fintype E] [DecidableEq W] [DecidableEq E]
    (ends : E → Sym2 W) (hcub : ∀ v, (incEdges ends v).card = 3)
    (c : E → Fin 3) (hc : IsThreeEdgeColoring ends c) (v : W) (k : Fin 3) :
    ∃ e ∈ incEdges ends v, c e = k := by
  have hinj : Set.InjOn c (incEdges ends v : Set E) := by
    intro e₁ h₁ e₂ h₂ hEq
    by_contra hne
    exact hc v e₁ h₁ e₂ h₂ hne hEq
  have hcard : ((incEdges ends v).image c).card = 3 := by
    rw [card_image_of_injOn hinj, hcub v]
  have heq : (incEdges ends v).image c = univ :=
    eq_univ_of_card _ (by simpa using hcard)
  exact mem_image.mp (heq ▸ mem_univ k)

lemma fin3_third (a b : Fin 3) (h : a ≠ b) : ∃ d : Fin 3, d ≠ a ∧ d ≠ b := by
  fin_cases a <;> fin_cases b <;>
    first | contradiction | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

lemma nodup_of_toFinset_card {α : Type} [DecidableEq α] {l : List α}
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t.toFinset
    · rw [insert_eq_of_mem ha] at h
      have := List.toFinset_card_le t
      omega
    · rw [card_insert_of_notMem ha] at h
      exact List.nodup_cons.mpr ⟨by simpa using ha, ih (by omega)⟩

lemma crosses_compl {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) (e : Sym2 W) :
    Crosses Sᶜ e ↔ Crosses S e := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, by simpa using hy, x, by simpa using hx, Sym2.eq_swap⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, by simpa using hy, x, by simpa using hx, Sym2.eq_swap⟩

lemma cutEdges_compl {W E : Type} [Fintype W] [DecidableEq W] [Fintype E]
    (ends : E → Sym2 W) (S : Finset W) :
    cutEdges ends Sᶜ = cutEdges ends S := by
  classical
  ext e
  simp only [mem_cutEdges, crosses_compl]

lemma other_end {W : Type} {e : Sym2 W} {u : W} (hu : u ∈ e) (hnl : ¬ e.IsDiag) :
    ∃ v : W, v ≠ u ∧ e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
  simp only [Sym2.mk_isDiag_iff] at hnl
  simp only [Sym2.mem_iff] at hu
  rcases hu with rfl | rfl
  · exact ⟨b, Ne.symm hnl, rfl⟩
  · exact ⟨a, hnl, Sym2.eq_swap⟩

lemma ends_eq_of_mem {W : Type} {e : Sym2 W} {u v : W}
    (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) : e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
  simp only [Sym2.mem_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne

lemma cubic_handshaking {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) : 3 * Fintype.card W = 2 * Fintype.card E := by
  have h1 : ∑ v : W, (incEdges M.ends v).card = 3 * Fintype.card W := by
    simp [M.cubic, mul_comm]
  have h2 : ∑ v : W, (incEdges M.ends v).card =
      ∑ e : E, (univ.filter fun v : W => v ∈ M.ends e).card := by
    simp only [incEdges, card_filter]; exact sum_comm
  have h3 : ∀ e : E, (univ.filter fun v : W => v ∈ M.ends e).card = 2 := by
    intro e
    have hnl := M.loopless e
    induction h : M.ends e using Sym2.ind with
    | _ a b =>
    have hab : a ≠ b := fun heq => hnl (by rw [h]; exact Sym2.mk_isDiag_iff.mpr heq)
    have : univ.filter (fun v : W => v ∈ s(a, b)) = {a, b} := by ext v; simp
    rw [this, card_pair hab]
  rw [← h1, h2, sum_congr rfl (fun e _ => h3 e)]
  simp [mul_comm]

lemma cubic_even_card {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) : Even (Fintype.card W) := by
  have := cubic_handshaking M
  exact ⟨Fintype.card W / 2, by omega⟩

lemma color_card_two {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) (hcard : Fintype.card W = 2) : HasThreeEdgeColoring M.ends := by
  have hE : Fintype.card E = 3 := by have := cubic_handshaking M; omega
  let f : E ≃ Fin 3 := Fintype.equivFinOfCardEq hE
  exact ⟨f, fun _ _ _ _ _ hne hEq => hne (f.injective hEq)⟩

lemma color_card_zero {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) (hcard : Fintype.card W = 0) : HasThreeEdgeColoring M.ends := by
  exact ⟨fun _ => 0, fun v => (Fintype.card_eq_zero_iff.mp hcard).elim v⟩

lemma incEdges_sdiff_pair {W E : Type} [Fintype E] [DecidableEq W] [DecidableEq E]
    (ends : E → Sym2 W) (hcub : ∀ v, (incEdges ends v).card = 3)
    {v : W} {e₁ e₂ : E} (h1 : e₁ ∈ incEdges ends v) (h2 : e₂ ∈ incEdges ends v) (hne : e₁ ≠ e₂) :
    ∃ e₃ : E, e₃ ∈ incEdges ends v ∧ e₃ ≠ e₁ ∧ e₃ ≠ e₂ ∧ incEdges ends v = {e₁, e₂, e₃} := by
  have hsub : ({e₁, e₂} : Finset E) ⊆ incEdges ends v := by
    intro e he; rcases mem_insert.mp he with rfl | h'
    · exact h1
    · rw [mem_singleton.mp h']; exact h2
  have hc : (incEdges ends v \ {e₁, e₂}).card = 1 := by
    rw [card_sdiff_of_subset hsub, hcub v, card_pair hne]
  obtain ⟨e₃, he₃⟩ := card_eq_one.mp hc
  have hm : e₃ ∈ incEdges ends v \ {e₁, e₂} := he₃ ▸ mem_singleton_self e₃
  have ⟨hm1, hm2⟩ := mem_sdiff.mp hm
  simp only [mem_insert, mem_singleton, not_or] at hm2
  refine ⟨e₃, hm1, hm2.1, hm2.2, ?_⟩
  ext e; constructor
  · intro he
    by_cases hp : e ∈ ({e₁, e₂} : Finset E)
    · rcases mem_insert.mp hp with rfl | h'
      · simp
      · rw [mem_singleton.mp h']; simp
    · have : e ∈ incEdges ends v \ {e₁, e₂} := mem_sdiff.mpr ⟨he, hp⟩
      rw [he₃, mem_singleton] at this; subst this; simp
  · intro he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption

/-- Helper: given a vertex `a` and `b`, if a multigraph is simple (no parallel edges),
build its underlying `SimpleGraph W`. -/
def multiToSimple {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) : SimpleGraph W where
  Adj u v := ∃ e : E, M.ends e = s(u, v)
  symm := ⟨fun _ _ ⟨e, he⟩ => ⟨e, he.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun u ⟨e, he⟩ => M.loopless e (he ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- If `M` has no parallel edges, `multiToSimple M` is 3-regular and transferring a
3-edge-coloring from `multiToSimple M` colors `M`. -/
lemma simple_of_no_double {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E)
    (hnodbl : ∀ e₁ e₂ : E, M.ends e₁ = M.ends e₂ → e₁ = e₂) :
    letI : DecidableRel (multiToSimple M).Adj := Classical.decRel _
    (∀ v, (multiToSimple M).degree v = 3) ∧
    (∀ (col : W → W → Fin 3), (∀ u v, col u v = col v u) →
      (∀ u v w, (multiToSimple M).Adj u v → (multiToSimple M).Adj u w → v ≠ w → col u v ≠ col u w) →
      HasThreeEdgeColoring M.ends) := by
  classical
  let G := multiToSimple M
  have hadj_iff : ∀ u v : W, G.Adj u v ↔ ∃ e : E, M.ends e = s(u, v) := fun _ _ => Iff.rfl
  refine ⟨?_, ?_⟩
  · intro v
    rw [← card_neighborFinset_eq_degree, ← M.cubic v]
    apply card_bij (fun w hw => Classical.choose ((hadj_iff v w).mp ((mem_neighborFinset G v w).mp hw)))
    · intro w hw
      have hch := Classical.choose_spec ((hadj_iff v w).mp ((mem_neighborFinset G v w).mp hw))
      simp only [incEdges, mem_filter, mem_univ, true_and, hch, Sym2.mem_mk_left]
    · intro w₁ hw₁ w₂ hw₂ hEq
      have h1 := Classical.choose_spec ((hadj_iff v w₁).mp ((mem_neighborFinset G v w₁).mp hw₁))
      have h2 := Classical.choose_spec ((hadj_iff v w₂).mp ((mem_neighborFinset G v w₂).mp hw₂))
      rw [hEq, h2] at h1
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h.symm
      · have := ((mem_neighborFinset G v w₁).mp hw₁).ne; exact absurd h this
    · intro e he
      simp only [incEdges, mem_filter, mem_univ, true_and] at he
      obtain ⟨w, _, hwe⟩ := other_end he (M.loopless e)
      have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr ((hadj_iff v w).mpr ⟨e, hwe⟩)
      refine ⟨w, hw, ?_⟩
      apply hnodbl
      rw [Classical.choose_spec ((hadj_iff v w).mp ((mem_neighborFinset G v w).mp hw)), hwe]
  · intro col hsym hprop
    refine ⟨fun e => Sym2.lift ⟨col, hsym⟩ (M.ends e), ?_⟩
    intro v e₁ h₁ e₂ h₂ hne
    simp only [incEdges, mem_filter, mem_univ, true_and] at h₁ h₂
    obtain ⟨u₁, _, he₁⟩ := other_end h₁ (M.loopless e₁)
    obtain ⟨u₂, _, he₂⟩ := other_end h₂ (M.loopless e₂)
    have hu : u₁ ≠ u₂ := fun h => hne (hnodbl e₁ e₂ (by rw [he₁, he₂, h]))
    dsimp only
    rw [he₁, he₂]
    exact hprop v u₁ u₂ ((hadj_iff v u₁).mpr ⟨e₁, he₁⟩) ((hadj_iff v u₂).mpr ⟨e₂, he₂⟩) hu

/-- Lifting a 3-edge-coloring from a template `T` given by `nbrs : Fin n → Finset (Fin n)`
and symmetric coloring `col : Fin n → Fin n → Fin 3`. -/
lemma color_from_nbrs {n : ℕ} {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E)
    (hnodbl : ∀ e₁ e₂ : E, M.ends e₁ = M.ends e₂ → e₁ = e₂)
    (nbrs : Fin n → Finset (Fin n)) (col : Fin n → Fin n → Fin 3)
    (hsym : ∀ i j, col i j = col j i)
    (hdeg : ∀ i, (nbrs i).card = 3)
    (hprop : ∀ i, ∀ j ∈ nbrs i, ∀ k ∈ nbrs i, j ≠ k → col i j ≠ col i k)
    (f : Fin n ≃ W)
    (hf : ∀ i, ∀ j ∈ nbrs i, (multiToSimple M).Adj (f i) (f j)) :
    HasThreeEdgeColoring M.ends := by
  classical
  have ⟨hreg, hcol⟩ := simple_of_no_double M hnodbl
  let G := multiToSimple M
  have hiff : ∀ i j, j ∈ nbrs i ↔ G.Adj (f i) (f j) := by
    intro i j
    constructor
    · exact hf i j
    · intro h
      have hsub : (nbrs i).image f ⊆ G.neighborFinset (f i) := by
        intro w hw
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
        exact (mem_neighborFinset G (f i) (f k)).mpr (hf i k hk)
      have heq : (nbrs i).image f = G.neighborFinset (f i) := by
        apply eq_of_subset_of_card_le hsub
        rw [card_image_of_injective _ f.injective, hdeg i, card_neighborFinset_eq_degree, hreg (f i)]
      have hfj : f j ∈ (nbrs i).image f := by
        rw [heq]; exact (mem_neighborFinset G (f i) (f j)).mpr h
      obtain ⟨k, hk, hfk⟩ := mem_image.mp hfj
      rwa [← f.injective hfk]
  apply hcol (fun u v => col (f.symm u) (f.symm v)) (fun u v => hsym _ _)
  intro u v w huv huw hne
  have hv : f.symm v ∈ nbrs (f.symm u) := (hiff _ _).mpr (by simpa using huv)
  have hw : f.symm w ∈ nbrs (f.symm u) := (hiff _ _).mpr (by simpa using huw)
  exact hprop (f.symm u) _ hv _ hw (fun h => hne (f.symm.injective h))

/-! ### Part 3: Reductions (double-edge, triangle, 4-cycle with shared neighbor) -/

lemma sym2_map_pmap {α : Type} {p : α → Prop} (s : Sym2 α) (hs : ∀ a ∈ s, p a) :
    (s.pmap (fun a ha => (⟨a, ha⟩ : {x // p x})) hs).map Subtype.val = s := by
  induction s using Sym2.ind with
  | _ a b => rfl

/-- Double-edge reduction: removes two vertices `u, v` sharing two edges and splices their
remaining incident edges into one new edge. -/
lemma color_of_double_edge {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) (h4 : 4 ≤ Fintype.card W)
    (u v : W) (huv : u ≠ v) (e₁ e₂ : E) (he₁₂ : e₁ ≠ e₂)
    (h1 : M.ends e₁ = s(u, v)) (h2 : M.ends e₂ = s(u, v))
    (ih : ∀ (W' E' : Type) [Fintype W'] [DecidableEq W'] [Fintype E'] [DecidableEq E']
      (M' : CubicMulti W' E'), Fintype.card W' = Fintype.card W - 2 → HasThreeEdgeColoring M'.ends) :
    HasThreeEdgeColoring M.ends := by
  classical
  have he₁u : e₁ ∈ incEdges M.ends u := by simp [incEdges, h1]
  have he₂u : e₂ ∈ incEdges M.ends u := by simp [incEdges, h2]
  obtain ⟨eu, heu_mem, heu_1, heu_2, hinc_u⟩ := incEdges_sdiff_pair M.ends M.cubic he₁u he₂u he₁₂
  have he₁v : e₁ ∈ incEdges M.ends v := by simp [incEdges, h1]
  have he₂v : e₂ ∈ incEdges M.ends v := by simp [incEdges, h2]
  obtain ⟨ev, hev_mem, hev_1, hev_2, hinc_v⟩ := incEdges_sdiff_pair M.ends M.cubic he₁v he₂v he₁₂
  have heuv_ne : eu ≠ ev := by
    intro hEq
    have hcut0 : cutEdges M.ends {u, v} = ∅ := by
      ext e
      simp only [mem_cutEdges, Finset.notMem_empty, iff_false]
      intro hcr
      have ⟨a, ha, b, hb, hbe⟩ := hcr
      have he_in : e ∈ incEdges M.ends a := by simp [incEdges, hbe]
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with ha | ha
      · rw [ha, hinc_u] at he_in; simp only [mem_insert, mem_singleton] at he_in
        rcases he_in with he | he | he
        · rw [he, h1, crosses_pair_iff] at hcr; simp at hcr
        · rw [he, h2, crosses_pair_iff] at hcr; simp at hcr
        · have hv_in : v ∈ M.ends e := by rw [he, hEq]; exact (mem_filter.mp hev_mem).2
          rw [hbe, Sym2.mem_iff] at hv_in
          rcases hv_in with hv' | hv'
          · exact huv (ha.symm.trans hv'.symm)
          · exact hb (by simp [hv'])
      · rw [ha, hinc_v] at he_in; simp only [mem_insert, mem_singleton] at he_in
        rcases he_in with he | he | he
        · rw [he, h1, crosses_pair_iff] at hcr; simp at hcr
        · rw [he, h2, crosses_pair_iff] at hcr; simp at hcr
        · have hu_in : u ∈ M.ends e := by rw [he, ← hEq]; exact (mem_filter.mp heu_mem).2
          rw [hbe, Sym2.mem_iff] at hu_in
          rcases hu_in with hu' | hu'
          · exact huv (hu'.trans ha)
          · exact hb (by simp [hu'])
    have hne_u : ({u, v} : Finset W) ≠ univ := fun hEq => by
      have := congrArg Finset.card hEq; rw [card_pair huv, card_univ] at this; omega
    have := M.conn2 {u, v} ⟨u, by simp⟩ hne_u
    rw [hcut0, card_empty] at this; omega
  obtain ⟨x, hxu, heu_ends⟩ := other_end (mem_filter.mp heu_mem).2 (M.loopless eu)
  obtain ⟨y, hyv, hev_ends⟩ := other_end (mem_filter.mp hev_mem).2 (M.loopless ev)
  have hxv : x ≠ v := by
    intro h
    have : eu ∈ incEdges M.ends v := by simp [incEdges, heu_ends, h]
    rw [hinc_v] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h'
    · exact heu_1 h'
    · exact heu_2 h'
    · exact heuv_ne h'
  have hyu : y ≠ u := by
    intro h
    have : ev ∈ incEdges M.ends u := by simp [incEdges, hev_ends, h]
    rw [hinc_u] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h'
    · exact hev_1 h'
    · exact hev_2 h'
    · exact heuv_ne h'.symm
  have hxy : x ≠ y := by
    intro h; rw [← h] at hev_ends hyv
    have heux : eu ∈ incEdges M.ends x := by simp [incEdges, heu_ends]
    have hevx : ev ∈ incEdges M.ends x := by simp [incEdges, hev_ends]
    have hsub : cutEdges M.ends {u, v, x} ⊆ incEdges M.ends x \ {eu, ev} := by
      intro e he
      rw [mem_cutEdges] at he
      obtain ⟨a, ha, b, hb, hbe⟩ := he
      have hcr : Crosses {u, v, x} (M.ends e) := ⟨a, ha, b, hb, hbe⟩
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with ha | ha | ha
      · exfalso
        have hm : e ∈ incEdges M.ends u := by simp [incEdges, ← ha, hbe]
        rw [hinc_u] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rw [h1, crosses_pair_iff] at hcr; simp at hcr
        · rw [h2, crosses_pair_iff] at hcr; simp at hcr
        · rw [heu_ends, crosses_pair_iff] at hcr; simp at hcr
      · exfalso
        have hm : e ∈ incEdges M.ends v := by simp [incEdges, ← ha, hbe]
        rw [hinc_v] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rw [h1, crosses_pair_iff] at hcr; simp at hcr
        · rw [h2, crosses_pair_iff] at hcr; simp at hcr
        · rw [hev_ends, crosses_pair_iff] at hcr; simp at hcr
      · refine mem_sdiff.mpr ⟨by simp [incEdges, ← ha, hbe], ?_⟩
        simp only [mem_insert, mem_singleton, not_or]
        constructor
        · intro he'; rw [he', heu_ends, crosses_pair_iff] at hcr; simp at hcr
        · intro he'; rw [he', hev_ends, crosses_pair_iff] at hcr; simp at hcr
    have hp : ({eu, ev} : Finset E) ⊆ incEdges M.ends x := by
      intro e he; rcases mem_insert.mp he with rfl | h'
      · exact heux
      · rw [mem_singleton.mp h']; exact hevx
    have hle : (cutEdges M.ends {u, v, x}).card ≤ 1 := by
      calc (cutEdges M.ends {u, v, x}).card
          ≤ (incEdges M.ends x \ {eu, ev}).card := card_le_card hsub
        _ = (incEdges M.ends x).card - ({eu, ev} : Finset E).card := card_sdiff_of_subset hp
        _ = 1 := by rw [M.cubic x, card_pair heuv_ne]
    have hcard3 : ({u, v, x} : Finset W).card = 3 := by
      rw [card_insert_of_notMem (by simp [huv, hxu.symm]), card_pair hxv.symm]
    have hne_u : ({u, v, x} : Finset W) ≠ univ := fun hEq => by
      have := congrArg Finset.card hEq; rw [hcard3, card_univ] at this; omega
    have := M.conn2 {u, v, x} ⟨u, by simp⟩ hne_u
    omega
  let W' := {w : W // w ≠ u ∧ w ≠ v}
  let E_old := {e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev}
  let E' := E_old ⊕ Unit
  let x' : W' := ⟨x, hxu, hxv⟩
  let y' : W' := ⟨y, hyu, hyv⟩
  have hok : ∀ e : E, e ≠ e₁ → e ≠ e₂ → e ≠ eu → e ≠ ev → ∀ w ∈ M.ends e, w ≠ u ∧ w ≠ v := by
    intro e ha hb hc hd w hw
    constructor
    · intro hwu; have : e ∈ incEdges M.ends u := by simp [incEdges, ← hwu, hw]
      rw [hinc_u] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h <;> contradiction
    · intro hwv; have : e ∈ incEdges M.ends v := by simp [incEdges, ← hwv, hw]
      rw [hinc_v] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h <;> contradiction
  let ends' : E' → Sym2 W' := fun e' =>
    match e' with
    | Sum.inl ⟨e, he⟩ => Sym2.pmap (fun w hw => ⟨w, hok e he.1 he.2.1 he.2.2.1 he.2.2.2 w hw⟩) (M.ends e) (fun _ h => h)
    | Sum.inr () => s(x', y')
  have hends_inl : ∀ e : E_old, (ends' (Sum.inl e)).map Subtype.val = M.ends e.1 := fun e => by
    cases e with | mk e he =>
    change Sym2.map Subtype.val (Sym2.pmap (fun w hw => (⟨w, hok e he.1 he.2.1 he.2.2.1 he.2.2.2 w hw⟩ : W')) (M.ends e) (fun _ h => h)) = M.ends e
    have hmap : ∀ (s : Sym2 W) (hs : ∀ w ∈ s, w ≠ u ∧ w ≠ v),
        Sym2.map Subtype.val (Sym2.pmap (fun w hw => (⟨w, hs w hw⟩ : W')) s (fun _ h => h)) = s := by
      intro s hs; induction s using Sym2.ind with | _ a b => rfl
    exact hmap (M.ends e) (hok e he.1 he.2.1 he.2.2.1 he.2.2.2)
  have hmem_inl : ∀ (e : E_old) (w : W'), w ∈ ends' (Sum.inl e) ↔ w.1 ∈ M.ends e.1 := by
    intro e w
    constructor
    · intro hm
      have hsub : w.1 ∈ (ends' (Sum.inl e)).map Subtype.val := Sym2.mem_map.mpr ⟨w, hm, rfl⟩
      rw [hends_inl e] at hsub; exact hsub
    · intro hm
      induction h : M.ends e.1 using Sym2.ind with
      | _ a b =>
      have hsub_eq : (ends' (Sum.inl e)).map Subtype.val = s(a, b) := by rw [hends_inl e, h]
      have ha_ok : a ≠ u ∧ a ≠ v := hok e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 a (by simp [h])
      have hb_ok : b ≠ u ∧ b ≠ v := hok e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 b (by simp [h])
      have hthis : ends' (Sum.inl e) = s(⟨a, ha_ok⟩, ⟨b, hb_ok⟩) := by
        apply Sym2.map.injective Subtype.val_injective
        rw [hsub_eq]; simp
      rw [hthis]; rw [h] at hm; simp only [Sym2.mem_iff] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl (Subtype.ext hm)
      · exact Or.inr (Subtype.ext hm)
  have hcross_inl : ∀ (S' : Finset W') (e : E_old),
      Crosses S' (ends' (Sum.inl e)) ↔ Crosses (S'.image Subtype.val) (M.ends e.1) := by
    intro S' e
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      refine ⟨a.1, mem_image_of_mem Subtype.val ha, b.1, ?_, ?_⟩
      · intro hb'; obtain ⟨c, hc, hce⟩ := mem_image.mp hb'
        exact hb (Subtype.ext hce ▸ hc)
      · rw [← hends_inl e, hab]; simp
    · rintro ⟨a, ha, b, hb, hab⟩
      have hne_a := hok e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 a (by simp [hab])
      have hne_b := hok e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 b (by simp [hab])
      refine ⟨⟨a, hne_a⟩, ?_, ⟨b, hne_b⟩, ?_, ?_⟩
      · obtain ⟨c, hc, hce⟩ := mem_image.mp ha
        have : c = ⟨a, hne_a⟩ := Subtype.ext hce
        exact this ▸ hc
      · intro hb'; exact hb (mem_image_of_mem Subtype.val hb')
      · apply Sym2.map.injective Subtype.val_injective
        rw [hends_inl e, hab]; simp
  let M' : CubicMulti W' E' := {
    ends := ends'
    loopless := by
      intro e'
      cases e' with
      | inl e =>
        intro hd; apply M.loopless e.1; rw [← hends_inl e]
        induction h : ends' (Sum.inl e) using Sym2.ind with
        | _ a b =>
          rw [h, Sym2.mk_isDiag_iff] at hd
          rw [hd]; simp
      | inr _ =>
        simp only [ends', Sym2.mk_isDiag_iff]
        intro h; exact hxy (congrArg Subtype.val h)
    cubic := by
      intro w
      rw [← M.cubic w.1]
      apply card_bij (fun (e' : E') _ => match e' with
        | Sum.inl e => e.1
        | Sum.inr () => if w.1 = x then eu else ev)
      · intro e' he'
        simp only [incEdges, mem_filter, mem_univ, true_and] at he' ⊢
        cases e' with
        | inl e => exact (hmem_inl e w).mp he'
        | inr _ =>
          simp only [ends', Sym2.mem_iff] at he'
          rcases he' with h | h
          · have hwx : w.1 = x := congrArg Subtype.val h
            simp only [hwx, ↓reduceIte, heu_ends, Sym2.mem_mk_right]
          · have hwy : w.1 = y := congrArg Subtype.val h
            rw [hwy, if_neg hxy.symm, hev_ends]; exact Sym2.mem_mk_right _ _
      · intro a _ b _ hEq
        cases a with
        | inl ea =>
          cases b with
          | inl eb => exact congrArg Sum.inl (Subtype.ext hEq)
          | inr _ =>
            dsimp at hEq; split_ifs at hEq
            · exact absurd hEq ea.2.2.2.1
            · exact absurd hEq ea.2.2.2.2
        | inr _ =>
          cases b with
          | inl eb =>
            dsimp at hEq; split_ifs at hEq
            · exact absurd hEq.symm eb.2.2.2.1
            · exact absurd hEq.symm eb.2.2.2.2
          | inr _ => rfl
      · intro e he
        simp only [incEdges, mem_filter, mem_univ, true_and] at he
        by_cases h_1 : e = e₁
        · subst h_1; rw [h1, Sym2.mem_iff] at he
          rcases he with h | h
          · exact absurd h w.2.1
          · exact absurd h w.2.2
        by_cases h_2 : e = e₂
        · subst h_2; rw [h2, Sym2.mem_iff] at he
          rcases he with h | h
          · exact absurd h w.2.1
          · exact absurd h w.2.2
        by_cases h_u : e = eu
        · subst h_u; rw [heu_ends, Sym2.mem_iff] at he
          rcases he with h | h
          · exact absurd h w.2.1
          · refine ⟨Sum.inr (), by simp only [incEdges, mem_filter, mem_univ, true_and, ends', Sym2.mem_iff]; exact Or.inl (Subtype.ext h), by simp [h]⟩
        by_cases h_v : e = ev
        · subst h_v; rw [hev_ends, Sym2.mem_iff] at he
          rcases he with h | h
          · exact absurd h w.2.2
          · refine ⟨Sum.inr (), by simp only [incEdges, mem_filter, mem_univ, true_and, ends', Sym2.mem_iff]; exact Or.inr (Subtype.ext h), ?_⟩
            have hne : w.1 ≠ x := by rw [h]; exact hxy.symm
            simp [hne]
        · refine ⟨Sum.inl ⟨e, h_1, h_2, h_u, h_v⟩, ?_, rfl⟩
          simp only [incEdges, mem_filter, mem_univ, true_and]
          exact (hmem_inl ⟨e, h_1, h_2, h_u, h_v⟩ w).mpr he
    conn2 := by
      have hcut_aux : ∀ S' : Finset W', S'.Nonempty → S' ≠ univ →
          ¬ (x' ∉ S' ∧ y' ∈ S') → 2 ≤ (cutEdges ends' S').card := by
        intro S' hne hnu hcase
        let S₀ := S'.image Subtype.val
        have hS₀_ne : S₀.Nonempty := hne.image Subtype.val
        have hS₀_nu : S₀ ≠ univ := by
          intro hEq
          apply hnu; apply eq_univ_of_forall; intro w
          have : w.1 ∈ S₀ := hEq ▸ mem_univ w.1
          obtain ⟨c, hc, hce⟩ := mem_image.mp this
          exact Subtype.ext hce ▸ hc
        by_cases hxy_in : (x' ∈ S' ∧ y' ∈ S') ∨ (x' ∉ S' ∧ y' ∉ S')
        · let S_lift := if x' ∈ S' then insert u (insert v S₀) else S₀
          have hSL_ne : S_lift.Nonempty := by
            dsimp only [S_lift]; split_ifs
            · exact ⟨u, by simp⟩
            · exact hS₀_ne
          have hSL_nu : S_lift ≠ univ := by
            dsimp only [S_lift]; split_ifs with hx'
            · intro hEq
              obtain ⟨w, hw⟩ : ∃ w : W', w ∉ S' := by
                by_contra hall; push Not at hall; exact hnu (eq_univ_of_forall hall)
              have hm : w.1 ∈ insert u (insert v S₀) := hEq ▸ mem_univ w.1
              simp only [mem_insert, w.2.1, w.2.2, false_or] at hm
              obtain ⟨c, hc, hce⟩ := mem_image.mp hm
              exact hw (Subtype.ext hce ▸ hc)
            · exact hS₀_nu
          have hle : (cutEdges M.ends S_lift).card ≤ (cutEdges ends' S').card := by
            apply card_le_card_of_injOn (fun e =>
              if h : e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev then (Sum.inl ⟨e, h⟩ : E') else (Sum.inr () : E'))
            · intro e he
              simp only [mem_coe, mem_cutEdges] at he
              have hnot_bad : e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev := by
                obtain ⟨a, ha, b, hb, hbe⟩ := he
                dsimp only [S_lift] at ha hb
                split_ifs at ha hb with hx'
                · have hy' : y' ∈ S' := by rcases hxy_in with ⟨_, hy⟩ | ⟨hnx, _⟩ <;> [exact hy; exact absurd hx' hnx]
                  have hxa : x ∈ insert u (insert v S₀) := mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem Subtype.val hx'))
                  have hya : y ∈ insert u (insert v S₀) := mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem Subtype.val hy'))
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro hh; rw [hh, h1, Sym2.eq_iff] at hbe; rcases hbe with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hb (h ▸ mem_insert_of_mem (mem_insert_self _ _)); exact hb (h ▸ mem_insert_self _ _)]
                  · intro hh; rw [hh, h2, Sym2.eq_iff] at hbe; rcases hbe with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hb (h ▸ mem_insert_of_mem (mem_insert_self _ _)); exact hb (h ▸ mem_insert_self _ _)]
                  · intro hh; rw [hh, heu_ends, Sym2.eq_iff] at hbe; rcases hbe with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hb (h ▸ hxa); exact hb (h ▸ mem_insert_self _ _)]
                  · intro hh; rw [hh, hev_ends, Sym2.eq_iff] at hbe; rcases hbe with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hb (h ▸ hya); exact hb (h ▸ mem_insert_of_mem (mem_insert_self _ _))]
                · have hny : y' ∉ S' := by rcases hxy_in with ⟨hx, _⟩ | ⟨_, hy⟩ <;> [exact absurd hx hx'; exact hy]
                  have ha' : a ≠ u ∧ a ≠ v := by obtain ⟨c, _, hce⟩ := mem_image.mp ha; exact hce ▸ c.2
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro hh; rw [hh, h1, Sym2.eq_iff] at hbe; rcases hbe with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact ha'.1 h.symm; exact ha'.2 h.symm]
                  · intro hh; rw [hh, h2, Sym2.eq_iff] at hbe; rcases hbe with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact ha'.1 h.symm; exact ha'.2 h.symm]
                  · intro hh; rw [hh, heu_ends, Sym2.eq_iff] at hbe; rcases hbe with ⟨h, _⟩ | ⟨_, h⟩
                    · exact ha'.1 h.symm
                    · obtain ⟨c, hc, hce⟩ := mem_image.mp ha
                      exact hx' (by rwa [show c = x' from Subtype.ext (hce.trans h.symm)] at hc)
                  · intro hh; rw [hh, hev_ends, Sym2.eq_iff] at hbe; rcases hbe with ⟨h, _⟩ | ⟨_, h⟩
                    · exact ha'.2 h.symm
                    · obtain ⟨c, hc, hce⟩ := mem_image.mp ha
                      exact hny (by rwa [show c = y' from Subtype.ext (hce.trans h.symm)] at hc)
              simp only [mem_coe, mem_cutEdges]
              rw [dif_pos hnot_bad]
              apply (hcross_inl S' ⟨e, hnot_bad⟩).mpr
              obtain ⟨a, ha, b, hb, hbe⟩ := he
              have ha' := hok e hnot_bad.1 hnot_bad.2.1 hnot_bad.2.2.1 hnot_bad.2.2.2 a (by simp [hbe])
              have hb' := hok e hnot_bad.1 hnot_bad.2.1 hnot_bad.2.2.1 hnot_bad.2.2.2 b (by simp [hbe])
              refine ⟨a, ?_, b, ?_, hbe⟩
              · dsimp only [S_lift] at ha; split_ifs at ha
                · simp only [mem_insert, ha'.1, ha'.2, false_or] at ha; exact ha
                · exact ha
              · dsimp only [S_lift] at hb; split_ifs at hb
                · intro h; exact hb (mem_insert_of_mem (mem_insert_of_mem h))
                · exact hb
            · intro a ha b hb hEq
              have hnot_bad : ∀ e ∈ cutEdges M.ends S_lift, e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev := by
                intro e he; rw [mem_cutEdges] at he
                obtain ⟨p, hp, q, hq, hpq⟩ := he
                dsimp only [S_lift] at hp hq
                split_ifs at hp hq with hx'
                · have hy' : y' ∈ S' := by rcases hxy_in with ⟨_, hy⟩ | ⟨hnx, _⟩ <;> [exact hy; exact absurd hx' hnx]
                  have hxa : x ∈ insert u (insert v S₀) := mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem Subtype.val hx'))
                  have hya : y ∈ insert u (insert v S₀) := mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem Subtype.val hy'))
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro hh; rw [hh, h1, Sym2.eq_iff] at hpq; rcases hpq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hq (by rw [← h]; exact mem_insert_of_mem (mem_insert_self _ _)); exact hq (by rw [← h]; exact mem_insert_self _ _)]
                  · intro hh; rw [hh, h2, Sym2.eq_iff] at hpq; rcases hpq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hq (by rw [← h]; exact mem_insert_of_mem (mem_insert_self _ _)); exact hq (by rw [← h]; exact mem_insert_self _ _)]
                  · intro hh; rw [hh, heu_ends, Sym2.eq_iff] at hpq; rcases hpq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hq (by rw [← h]; exact hxa); exact hq (by rw [← h]; exact mem_insert_self _ _)]
                  · intro hh; rw [hh, hev_ends, Sym2.eq_iff] at hpq; rcases hpq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hq (by rw [← h]; exact hya); exact hq (by rw [← h]; exact mem_insert_of_mem (mem_insert_self _ _))]
                · have hny : y' ∉ S' := by rcases hxy_in with ⟨hx, _⟩ | ⟨_, hy⟩ <;> [exact absurd hx hx'; exact hy]
                  have hp' : p ≠ u ∧ p ≠ v := by obtain ⟨c, _, hce⟩ := mem_image.mp hp; exact hce ▸ c.2
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro hh; rw [hh, h1, Sym2.eq_iff] at hpq; rcases hpq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hp'.1 h.symm; exact hp'.2 h.symm]
                  · intro hh; rw [hh, h2, Sym2.eq_iff] at hpq; rcases hpq with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hp'.1 h.symm; exact hp'.2 h.symm]
                  · intro hh; rw [hh, heu_ends, Sym2.eq_iff] at hpq; rcases hpq with ⟨h, _⟩ | ⟨_, h⟩
                    · exact hp'.1 h.symm
                    · obtain ⟨c, hc, hce⟩ := mem_image.mp hp
                      exact hx' (by rwa [show c = x' from Subtype.ext (hce.trans h.symm)] at hc)
                  · intro hh; rw [hh, hev_ends, Sym2.eq_iff] at hpq; rcases hpq with ⟨h, _⟩ | ⟨_, h⟩
                    · exact hp'.2 h.symm
                    · obtain ⟨c, hc, hce⟩ := mem_image.mp hp
                      exact hny (by rwa [show c = y' from Subtype.ext (hce.trans h.symm)] at hc)
              have hA := hnot_bad a ha; have hB := hnot_bad b hb
              dsimp only at hEq
              rw [dif_pos hA, dif_pos hB] at hEq
              exact congrArg Subtype.val (Sum.inl.inj hEq)
          exact le_trans (M.conn2 S_lift hSL_ne hSL_nu) hle
        · have hxy' : x' ∈ S' ∧ y' ∉ S' := by tauto
          let S₁ := insert u (insert v S₀)
          have hS₁_ne : S₁.Nonempty := ⟨u, by simp [S₁]⟩
          have hS₁_nu : S₁ ≠ univ := by
            intro hEq
            have hy_mem : y ∈ S₁ := hEq ▸ mem_univ y
            simp only [S₁, mem_insert] at hy_mem
            have hy0 : y ∈ S₀ := by rcases hy_mem with h | h | h <;> [exact absurd h hyu; exact absurd h hyv; exact h]
            obtain ⟨c, hc, hce⟩ := mem_image.mp hy0
            exact hxy'.2 (by rwa [show c = y' from Subtype.ext hce] at hc)
          have hle : (cutEdges M.ends S₁).card ≤ (cutEdges ends' S').card := by
            apply card_le_card_of_injOn (fun e =>
              if h : e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev then (Sum.inl ⟨e, h⟩ : E') else (Sum.inr () : E'))
            · intro e he
              simp only [mem_coe, mem_cutEdges] at he ⊢
              by_cases hgood : e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev
              · rw [dif_pos hgood]
                apply (hcross_inl S' ⟨e, hgood⟩).mpr
                obtain ⟨a, ha, b, hb, hbe⟩ := he
                have ha' : a ≠ u ∧ a ≠ v := hok e hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2 a (by simp [hbe])
                have ha0 : a ∈ S₀ := by simpa [S₁, ha'.1, ha'.2] using ha
                have hb0 : b ∉ S₀ := fun h => hb (mem_insert_of_mem (mem_insert_of_mem h))
                exact ⟨a, ha0, b, hb0, hbe⟩
              · rw [dif_neg hgood]
                change Crosses S' (ends' (Sum.inr ()))
                exact ⟨x', hxy'.1, y', hxy'.2, rfl⟩
            · intro a ha b hb hEq
              simp only [mem_coe, mem_cutEdges] at ha hb
              change (if h : a ≠ e₁ ∧ a ≠ e₂ ∧ a ≠ eu ∧ a ≠ ev then (Sum.inl ⟨a, h⟩ : E') else (Sum.inr () : E')) =
                (if h : b ≠ e₁ ∧ b ≠ e₂ ∧ b ≠ eu ∧ b ≠ ev then (Sum.inl ⟨b, h⟩ : E') else (Sum.inr () : E')) at hEq
              by_cases hA : a ≠ e₁ ∧ a ≠ e₂ ∧ a ≠ eu ∧ a ≠ ev
              · by_cases hB : b ≠ e₁ ∧ b ≠ e₂ ∧ b ≠ eu ∧ b ≠ ev
                · rw [dif_pos hA, dif_pos hB] at hEq
                  exact congrArg Subtype.val (Sum.inl.inj hEq)
                · rw [dif_pos hA, dif_neg hB] at hEq; cases hEq
              · by_cases hB : b ≠ e₁ ∧ b ≠ e₂ ∧ b ≠ eu ∧ b ≠ ev
                · rw [dif_neg hA, dif_pos hB] at hEq; cases hEq
                · have honly : ∀ e, Crosses S₁ (M.ends e) → ¬ (e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev) → e = ev := by
                    intro e hcr hbad
                    obtain ⟨p, hp, q, hq, hpe⟩ := hcr
                    simp only [S₁, mem_insert, not_or] at hq
                    by_cases h_1 : e = e₁
                    · subst h_1; rw [h1, Sym2.eq_iff] at hpe
                      rcases hpe with ⟨_, rfl⟩ | ⟨rfl, _⟩
                      · exact absurd rfl hq.2.1
                      · exact absurd rfl hq.1
                    by_cases h_2 : e = e₂
                    · subst h_2; rw [h2, Sym2.eq_iff] at hpe
                      rcases hpe with ⟨_, rfl⟩ | ⟨rfl, _⟩
                      · exact absurd rfl hq.2.1
                      · exact absurd rfl hq.1
                    by_cases h_u : e = eu
                    · subst h_u; rw [heu_ends, Sym2.eq_iff] at hpe
                      rcases hpe with ⟨_, rfl⟩ | ⟨rfl, _⟩
                      · exact absurd (mem_image_of_mem Subtype.val hxy'.1) hq.2.2
                      · exact absurd rfl hq.1
                    · by_contra hne; exact hbad ⟨h_1, h_2, h_u, hne⟩
                  rw [honly a ha hA, honly b hb hB]
          exact le_trans (M.conn2 S₁ hS₁_ne hS₁_nu) hle
      intro S' hne hnu
      by_cases hc : x' ∉ S' ∧ y' ∈ S'
      · rw [← cutEdges_compl ends' S']
        apply hcut_aux S'ᶜ
        · exact nonempty_iff_ne_empty.mpr (by intro h; apply hnu; simpa [compl_eq_empty_iff] using h)
        · intro h; exact absurd (by rw [← compl_compl S']; simp [h]) (nonempty_iff_ne_empty.mp hne)
        · simp [hc.1, hc.2]
      · exact hcut_aux S' hne hnu hc
  }
  have hcardW' : Fintype.card W' = Fintype.card W - 2 := by
    have : Fintype.card W' = (univ \ ({u, v} : Finset W)).card := by
      apply Fintype.card_of_subtype
      intro w; simp [not_or]
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ, card_pair huv]
  obtain ⟨c', hc'⟩ := ih W' E' M' hcardW'
  let α : Fin 3 := c' (Sum.inr ())
  let β : Fin 3 := α + 1
  let γ : Fin 3 := α + 2
  have hαβ : α ≠ β := (by decide : ∀ t : Fin 3, t ≠ t + 1) α
  have hαγ : α ≠ γ := (by decide : ∀ t : Fin 3, t ≠ t + 2) α
  have hβγ : β ≠ γ := (by decide : ∀ t : Fin 3, t + 1 ≠ t + 2) α
  let c : E → Fin 3 := fun e =>
    if e = e₁ then β
    else if e = e₂ then γ
    else if e = eu then α
    else if e = ev then α
    else if h : e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev then c' (Sum.inl ⟨e, h⟩) else 0
  have hcol_at_x : ∀ e : E_old, x ∈ M.ends e.1 → c' (Sum.inl e) ≠ α := by
    intro e he
    have h1' : Sum.inl e ∈ incEdges ends' x' := by
      simp only [incEdges, mem_filter, mem_univ, true_and]
      exact (hmem_inl e x').mpr he
    have h2' : Sum.inr () ∈ incEdges ends' x' := by simp [incEdges, ends']
    exact hc' x' (Sum.inl e) h1' (Sum.inr ()) h2' (by simp)
  have hcol_at_y : ∀ e : E_old, y ∈ M.ends e.1 → c' (Sum.inl e) ≠ α := by
    intro e he
    have h1' : Sum.inl e ∈ incEdges ends' y' := by
      simp only [incEdges, mem_filter, mem_univ, true_and]
      exact (hmem_inl e y').mpr he
    have h2' : Sum.inr () ∈ incEdges ends' y' := by simp [incEdges, ends']
    exact hc' y' (Sum.inl e) h1' (Sum.inr ()) h2' (by simp)
  have hce1 : c e₁ = β := by simp [c]
  have hce2 : c e₂ = γ := by simp [c, he₁₂.symm]
  have hceu : c eu = α := by simp [c, heu_1, heu_2]
  have hcev : c ev = α := by simp [c, hev_1, hev_2, heuv_ne.symm]
  refine ⟨c, ?_⟩
  intro w a ha b hb hne
  by_cases hwu : w = u
  · subst hwu
    rw [hinc_u] at ha hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb, hce1, hce2]; exact hβγ
    · rw [ha, hb, hce1, hceu]; exact hαβ.symm
    · rw [ha, hb, hce2, hce1]; exact hβγ.symm
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb, hce2, hceu]; exact hαγ.symm
    · rw [ha, hb, hceu, hce1]; exact hαβ
    · rw [ha, hb, hceu, hce2]; exact hαγ
    · exact absurd (ha.trans hb.symm) hne
  by_cases hwv : w = v
  · rw [hwv, hinc_v] at ha hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb, hce1, hce2]; exact hβγ
    · rw [ha, hb, hce1, hcev]; exact hαβ.symm
    · rw [ha, hb, hce2, hce1]; exact hβγ.symm
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha, hb, hce2, hcev]; exact hαγ.symm
    · rw [ha, hb, hcev, hce1]; exact hαβ
    · rw [ha, hb, hcev, hce2]; exact hαγ
    · exact absurd (ha.trans hb.symm) hne
  · let w' : W' := ⟨w, hwu, hwv⟩
    have ha_m : w ∈ M.ends a := (mem_filter.mp ha).2
    have hb_m : w ∈ M.ends b := (mem_filter.mp hb).2
    have hnot12 : ∀ e, w ∈ M.ends e → e ≠ e₁ ∧ e ≠ e₂ := by
      intro e hm; constructor
      · rintro rfl; rw [h1, Sym2.mem_iff] at hm; rcases hm with h | h <;> contradiction
      · rintro rfl; rw [h2, Sym2.mem_iff] at hm; rcases hm with h | h <;> contradiction
    have ⟨ha1, ha2⟩ := hnot12 a ha_m
    have ⟨hb1, hb2⟩ := hnot12 b hb_m
    by_cases hau : a = eu
    · rw [hau] at ha_m ⊢
      have hwx : w = x := by rw [heu_ends, Sym2.mem_iff] at ha_m; exact ha_m.resolve_left hwu
      have hbu : b ≠ eu := fun h => hne (hau.trans h.symm)
      have hbv : b ≠ ev := by
        intro h; rw [h, hev_ends, Sym2.mem_iff] at hb_m; exact hxy (hwx.symm.trans (hb_m.resolve_left hwv))
      have hb_old : b ≠ e₁ ∧ b ≠ e₂ ∧ b ≠ eu ∧ b ≠ ev := ⟨hb1, hb2, hbu, hbv⟩
      have hcb : c b = c' (Sum.inl ⟨b, hb_old⟩) := by simp [c, hb1, hb2, hbu, hbv]
      rw [hceu, hcb]
      exact (hcol_at_x ⟨b, hb_old⟩ (hwx ▸ hb_m)).symm
    by_cases hav : a = ev
    · rw [hav] at ha_m ⊢
      have hwy : w = y := by rw [hev_ends, Sym2.mem_iff] at ha_m; exact ha_m.resolve_left hwv
      have hbv : b ≠ ev := fun h => hne (hav.trans h.symm)
      have hbu : b ≠ eu := by
        intro h; rw [h, heu_ends, Sym2.mem_iff] at hb_m; exact hxy ((hb_m.resolve_left hwu).symm.trans hwy)
      have hb_old : b ≠ e₁ ∧ b ≠ e₂ ∧ b ≠ eu ∧ b ≠ ev := ⟨hb1, hb2, hbu, hbv⟩
      have hcb : c b = c' (Sum.inl ⟨b, hb_old⟩) := by simp [c, hb1, hb2, hbu, hbv]
      rw [hcev, hcb]
      exact (hcol_at_y ⟨b, hb_old⟩ (hwy ▸ hb_m)).symm
    by_cases hbu : b = eu
    · rw [hbu] at hb_m ⊢
      have hwx : w = x := by rw [heu_ends, Sym2.mem_iff] at hb_m; exact hb_m.resolve_left hwu
      have ha_old : a ≠ e₁ ∧ a ≠ e₂ ∧ a ≠ eu ∧ a ≠ ev := ⟨ha1, ha2, hau, hav⟩
      have hca : c a = c' (Sum.inl ⟨a, ha_old⟩) := by simp [c, ha1, ha2, hau, hav]
      rw [hceu, hca]
      exact hcol_at_x ⟨a, ha_old⟩ (hwx ▸ ha_m)
    by_cases hbv : b = ev
    · rw [hbv] at hb_m ⊢
      have hwy : w = y := by rw [hev_ends, Sym2.mem_iff] at hb_m; exact hb_m.resolve_left hwv
      have ha_old : a ≠ e₁ ∧ a ≠ e₂ ∧ a ≠ eu ∧ a ≠ ev := ⟨ha1, ha2, hau, hav⟩
      have hca : c a = c' (Sum.inl ⟨a, ha_old⟩) := by simp [c, ha1, ha2, hau, hav]
      rw [hcev, hca]
      exact hcol_at_y ⟨a, ha_old⟩ (hwy ▸ ha_m)
    · have ha_old : a ≠ e₁ ∧ a ≠ e₂ ∧ a ≠ eu ∧ a ≠ ev := ⟨ha1, ha2, hau, hav⟩
      have hb_old : b ≠ e₁ ∧ b ≠ e₂ ∧ b ≠ eu ∧ b ≠ ev := ⟨hb1, hb2, hbu, hbv⟩
      have : c a = c' (Sum.inl ⟨a, ha_old⟩) := by simp [c, ha1, ha2, hau, hav]
      have : c b = c' (Sum.inl ⟨b, hb_old⟩) := by simp [c, hb1, hb2, hbu, hbv]
      rw [‹c a = _›, ‹c b = _›]
      apply hc' w' (Sum.inl ⟨a, ha_old⟩) _ (Sum.inl ⟨b, hb_old⟩) _ (fun h => hne (congrArg Subtype.val (Sum.inl.inj h)))
      · simp only [incEdges, mem_filter, mem_univ, true_and]
        exact (hmem_inl ⟨a, ha_old⟩ w').mpr ha_m
      · simp only [incEdges, mem_filter, mem_univ, true_and]
        exact (hmem_inl ⟨b, hb_old⟩ w').mpr hb_m

/-- General 3-edge-cut contraction: given a subset `A ⊆ W` with `(cutEdges M.ends A).card = 3`,
contracting `A` to a single vertex produces a 2-edge-connected loopless cubic multigraph on
`{w : W // w ∉ A} ⊕ Unit`. -/
noncomputable def contract3Cut {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) (A : Finset W) (hcut : (cutEdges M.ends A).card = 3) :
    let W' := {w : W // w ∉ A} ⊕ Unit
    let E' := {e : E // ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y))}
    CubicMulti W' E' := by
  classical
  let W' := {w : W // w ∉ A} ⊕ Unit
  let E' := {e : E // ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y))}
  let proj : W → W' := fun w => if h : w ∉ A then Sum.inl ⟨w, h⟩ else Sum.inr ()
  have hproj_surj : Function.Surjective proj := by
    intro w'
    cases w' with
    | inl w => exact ⟨w.1, by simp [proj, w.2]⟩
    | inr _ =>
      by_contra hno
      push_neg at hno
      have hA0 : A = ∅ := by
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw; exact hno w (by simp [proj, hw])
      have : cutEdges M.ends A = ∅ := by
        rw [hA0]; ext e; simp [cutEdges, Crosses]
      rw [this, card_empty] at hcut; omega
  let ends' : E' → Sym2 W' := fun e' => (M.ends e'.1).map proj
  exact {
    ends := ends'
    loopless := by
      intro e' hd
      induction hxy : M.ends e'.1 using Sym2.ind with
      | _ x y =>
      have hne : x ≠ y := fun h => M.loopless e'.1 (by rw [hxy, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
      simp only [ends', hxy, Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · exact e'.2 ⟨x, hx, y, hy, hxy⟩
      · simp [proj, hx, hy] at hd
      · simp [proj, hx, hy] at hd
      · simp only [proj, hx, hy, not_false_eq_true, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hd
        exact hne hd
    cubic := by
      intro w'
      cases w' with
      | inl w =>
        rw [← M.cubic w.1]
        apply card_bij (fun (e' : E') _ => e'.1)
        · intro e' he'
          simp only [incEdges, mem_filter, mem_univ, true_and, ends'] at he' ⊢
          rw [Sym2.mem_map] at he'
          obtain ⟨a, ha, hap⟩ := he'
          have : a = w.1 := by
            by_cases haA : a ∈ A
            · simp [proj, haA] at hap
            · simp only [proj, haA, not_false_eq_true, ↓reduceDIte, Sum.inl.injEq] at hap
              exact congrArg Subtype.val hap
          rw [← this]; exact ha
        · intro a _ b _ hEq; exact Subtype.ext hEq
        · intro e he
          simp only [incEdges, mem_filter, mem_univ, true_and] at he
          have hnot : ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y)) := by
            rintro ⟨x, hx, y, hy, hxy⟩
            rw [hxy, Sym2.mem_iff] at he
            rcases he with h | h <;> [exact w.2 (h ▸ hx); exact w.2 (h ▸ hy)]
          refine ⟨⟨e, hnot⟩, ?_, rfl⟩
          simp only [incEdges, mem_filter, mem_univ, true_and, ends']
          have : proj w.1 ∈ (M.ends e).map proj := Sym2.mem_map.mpr ⟨w.1, he, rfl⟩
          simpa [proj, w.2] using this
      | inr _ =>
        rw [← hcut]
        apply card_bij (fun (e' : E') _ => e'.1)
        · intro e' he'
          simp only [incEdges, mem_filter, mem_univ, true_and, ends'] at he'
          simp only [mem_cutEdges]
          rw [Sym2.mem_map] at he'
          obtain ⟨a, ha, hap⟩ := he'
          have haA : a ∈ A := by
            by_contra hna; simp [proj, hna] at hap
          obtain ⟨b, _, hab⟩ := other_end ha (M.loopless e'.1)
          have hbA : b ∉ A := fun hbA => e'.2 ⟨a, haA, b, hbA, hab⟩
          exact ⟨a, haA, b, hbA, hab⟩
        · intro a _ b _ hEq; exact Subtype.ext hEq
        · intro e he
          simp only [mem_coe, mem_cutEdges, Crosses] at he
          obtain ⟨a, ha, b, hb, hab⟩ := he
          have hnot : ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y)) := by
            rintro ⟨x, hx, y, hy, hxy⟩
            rw [hab, Sym2.eq_iff] at hxy
            rcases hxy with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hb (h ▸ hy); exact hb (h ▸ hx)]
          refine ⟨⟨e, hnot⟩, ?_, rfl⟩
          simp only [incEdges, mem_filter, mem_univ, true_and, ends', hab, Sym2.map_mk, Sym2.mem_iff]
          left; simp [proj, ha]
    conn2 := by
      intro S' hne hnu
      let S : Finset W := univ.filter (fun w => proj w ∈ S')
      have hSne : S.Nonempty := by
        obtain ⟨w', hw'⟩ := hne
        obtain ⟨w, rfl⟩ := hproj_surj w'
        exact ⟨w, by simp [S, hw']⟩
      have hSnu : S ≠ univ := by
        intro hEq; apply hnu; apply eq_univ_of_forall; intro w'
        obtain ⟨w, rfl⟩ := hproj_surj w'
        have : w ∈ S := hEq ▸ mem_univ w
        simpa [S] using this
      have hle : (cutEdges M.ends S).card ≤ (cutEdges ends' S').card := by
        apply card_le_card_of_injOn (fun e =>
          if h : ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y)) then ⟨e, h⟩
          else
            Classical.choice (by
              have : (cutEdges M.ends A).Nonempty := card_pos.mp (by omega)
              obtain ⟨e0, he0⟩ := this
              simp only [mem_cutEdges, Crosses] at he0
              obtain ⟨a, _, b, hb, hab⟩ := he0
              exact ⟨⟨e0, by rintro ⟨x, hx, y, hy, hxy⟩; rw [hab, Sym2.eq_iff] at hxy; rcases hxy with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hb (h ▸ hy); exact hb (h ▸ hx)]⟩⟩))
        · intro e he
          simp only [mem_coe, mem_cutEdges, Crosses] at he
          obtain ⟨a, ha, b, hb, hab⟩ := he
          simp only [S, mem_filter, mem_univ, true_and] at ha hb
          have hnot : ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y)) := by
            rintro ⟨x, hx, y, hy, hxy⟩
            rw [hab, Sym2.eq_iff] at hxy
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hb (by simpa [proj, hx, hy] using ha)
            · exact hb (by simpa [proj, hx, hy] using ha)
          simp only [mem_coe, mem_cutEdges, Crosses, ends']
          rw [dif_pos hnot]
          simp only [hab, Sym2.map_mk]
          exact ⟨proj a, ha, proj b, hb, rfl⟩
        · intro a ha b hb hEq
          simp only [mem_coe, mem_cutEdges, Crosses] at ha hb
          have hna : ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends a = s(x, y)) := by
            obtain ⟨p, hp, q, hq, hpq⟩ := ha
            simp only [S, mem_filter, mem_univ, true_and] at hp hq
            rintro ⟨x, hx, y, hy, hxy⟩
            rw [hpq, Sym2.eq_iff] at hxy
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hq (by simpa [proj, hx, hy] using hp)
          have hnb : ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends b = s(x, y)) := by
            obtain ⟨p, hp, q, hq, hpq⟩ := hb
            simp only [S, mem_filter, mem_univ, true_and] at hp hq
            rintro ⟨x, hx, y, hy, hxy⟩
            rw [hpq, Sym2.eq_iff] at hxy
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hq (by simpa [proj, hx, hy] using hp)
          simp only [hna, hnb, ↓reduceDIte] at hEq
          exact congrArg Subtype.val hEq
      exact le_trans (M.conn2 S hSne hSnu) hle
  }

@[simp] lemma contract3Cut_ends {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) (A : Finset W) (hcut : (cutEdges M.ends A).card = 3)
    (e' : {e : E // ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y))}) :
    (contract3Cut M A hcut).ends e' =
      (M.ends e'.1).map (fun w => if h : w ∉ A then Sum.inl ⟨w, h⟩ else Sum.inr ()) := rfl

/-- Helper: cardinality of the vertex set of `contract3Cut`. -/
lemma card_contract3Cut {W : Type} [Fintype W] [DecidableEq W] (A : Finset W) :
    Fintype.card ({w : W // w ∉ A} ⊕ Unit) = Fintype.card W - A.card + 1 := by
  have h1 : Fintype.card {w : W // w ∉ A} = (univ \ A).card := by
    apply Fintype.card_of_subtype; intro w; simp
  rw [Fintype.card_sum, Fintype.card_unit, h1, card_sdiff_of_subset (subset_univ A), card_univ]

/-- Helper: in a 3-edge-coloring of `contract3Cut`, the three edges crossing `A` get distinct colors. -/
lemma cut_colors_distinct {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) (A : Finset W) (hcut : (cutEdges M.ends A).card = 3)
    (c' : {e : E // ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y))} → Fin 3)
    (hc' : IsThreeEdgeColoring (contract3Cut M A hcut).ends c')
    (e₁ e₂ : {e : E // ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y))})
    (h1 : Crosses A (M.ends e₁.1)) (h2 : Crosses A (M.ends e₂.1)) (hne : e₁.1 ≠ e₂.1) :
    c' e₁ ≠ c' e₂ := by
  classical
  have hm1 : e₁ ∈ incEdges (contract3Cut M A hcut).ends (Sum.inr ()) := by
    obtain ⟨x, hx, y, _, hxy⟩ := h1
    rw [incEdges, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [contract3Cut_ends, hxy, Sym2.mem_map]
    exact ⟨x, Sym2.mem_mk_left _ _, by simp [hx]⟩
  have hm2 : e₂ ∈ incEdges (contract3Cut M A hcut).ends (Sum.inr ()) := by
    obtain ⟨x, hx, y, _, hxy⟩ := h2
    rw [incEdges, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [contract3Cut_ends, hxy, Sym2.mem_map]
    exact ⟨x, Sym2.mem_mk_left _ _, by simp [hx]⟩
  exact hc' (Sum.inr ()) e₁ hm1 e₂ hm2 (fun h => hne (congrArg Subtype.val h))

/-- Triangle reduction: if `M` has a triangle `u-v-w`, contract `{u, v, w}` to one vertex. -/
lemma color_of_triangle {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) (h4 : 4 ≤ Fintype.card W)
    (hnodbl : ∀ e₁ e₂ : E, M.ends e₁ = M.ends e₂ → e₁ = e₂)
    (u v w : W) (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (euv evw ewu : E)
    (h_uv : M.ends euv = s(u, v)) (h_vw : M.ends evw = s(v, w)) (h_wu : M.ends ewu = s(w, u))
    (ih : ∀ (W' E' : Type) [Fintype W'] [DecidableEq W'] [Fintype E'] [DecidableEq E']
      (M' : CubicMulti W' E'), Fintype.card W' = Fintype.card W - 2 → HasThreeEdgeColoring M'.ends) :
    HasThreeEdgeColoring M.ends := by
  classical
  have hne_uv_wu : euv ≠ ewu := fun h => by
    have h := congrArg M.ends h
    rw [h_uv, h_wu, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hwu.symm h1; exact hvw h2]
  have hne_uv_vw : euv ≠ evw := fun h => by
    have h := congrArg M.ends h
    rw [h_uv, h_vw, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact huv h1; exact hwu.symm h1]
  have hne_vw_wu : evw ≠ ewu := fun h => by
    have h := congrArg M.ends h
    rw [h_vw, h_wu, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hvw h1; exact huv.symm h1]
  obtain ⟨eu, heu_m, heu_1, heu_2, hinc_u⟩ :=
    incEdges_sdiff_pair M.ends M.cubic (v := u) (by simp [incEdges, h_uv]) (by simp [incEdges, h_wu]) hne_uv_wu
  obtain ⟨ev, hev_m, hev_1, hev_2, hinc_v⟩ :=
    incEdges_sdiff_pair M.ends M.cubic (v := v) (by simp [incEdges, h_uv]) (by simp [incEdges, h_vw]) hne_uv_vw
  obtain ⟨ew, hew_m, hew_1, hew_2, hinc_w⟩ :=
    incEdges_sdiff_pair M.ends M.cubic (v := w) (by simp [incEdges, h_vw]) (by simp [incEdges, h_wu]) hne_vw_wu
  let A : Finset W := {u, v, w}
  have hAcard : A.card = 3 := by
    rw [card_insert_of_notMem (by simp [huv, hwu.symm]), card_pair hvw]
  have hout : ∀ (a b c : W) (ea : E), A = {a, b, c} → a ∈ A → b ∈ A → c ∈ A →
      a ≠ b → b ≠ c → c ≠ a → M.ends ea ≠ s(a, b) → M.ends ea ≠ s(c, a) → a ∈ M.ends ea →
      Crosses A (M.ends ea) := by
    intro a b c ea hAeq ha hb hc hab hbc hca h1 h2 hm
    obtain ⟨x, hxa, hax⟩ := other_end hm (M.loopless ea)
    refine ⟨a, ha, x, ?_, hax⟩
    intro hxA
    rw [hAeq] at hxA; simp only [mem_insert, mem_singleton] at hxA
    rcases hxA with hx | hx | hx
    · exact hxa hx
    · exact h1 (hx ▸ hax)
    · exact h2 (hx ▸ hax.trans Sym2.eq_swap)
  have heu_x : Crosses A (M.ends eu) :=
    hout u v w eu rfl (by simp [A]) (by simp [A]) (by simp [A]) huv hvw hwu
      (fun h => heu_1 (hnodbl _ _ (h.trans h_uv.symm)))
      (fun h => heu_2 (hnodbl _ _ (h.trans h_wu.symm))) (mem_filter.mp heu_m).2
  have hev_x : Crosses A (M.ends ev) :=
    hout v w u ev (by ext z; simp [A]; tauto) (by simp [A]) (by simp [A]) (by simp [A]) hvw hwu huv
      (fun h => hev_2 (hnodbl _ _ (h.trans h_vw.symm)))
      (fun h => hev_1 (hnodbl _ _ (h.trans h_uv.symm))) (mem_filter.mp hev_m).2
  have hew_x : Crosses A (M.ends ew) :=
    hout w u v ew (by ext z; simp [A]; tauto) (by simp [A]) (by simp [A]) (by simp [A]) hwu huv hvw
      (fun h => hew_2 (hnodbl _ _ (h.trans h_wu.symm)))
      (fun h => hew_1 (hnodbl _ _ (h.trans h_vw.symm))) (mem_filter.mp hew_m).2
  have hne_eu_ev : eu ≠ ev := by
    intro hEq; rw [hEq] at heu_m heu_1 heu_x
    obtain ⟨x, _, y, _, hxy⟩ := heu_x
    have hu_in : u ∈ s(x, y) := hxy ▸ (mem_filter.mp heu_m).2
    have hv_in : v ∈ s(x, y) := hxy ▸ (mem_filter.mp hev_m).2
    have := ends_eq_of_mem hu_in hv_in huv
    exact heu_1 (hnodbl _ _ (hxy.trans (this.trans h_uv.symm)))
  have hne_eu_ew : eu ≠ ew := by
    intro hEq; rw [hEq] at heu_m heu_2 heu_x
    obtain ⟨x, _, y, _, hxy⟩ := heu_x
    have := ends_eq_of_mem (hxy ▸ (mem_filter.mp heu_m).2) (hxy ▸ (mem_filter.mp hew_m).2) hwu.symm
    exact heu_2 (hnodbl _ _ (hxy.trans (this.trans (Sym2.eq_swap.trans h_wu.symm))))
  have hne_ev_ew : ev ≠ ew := by
    intro hEq; rw [hEq] at hev_m hev_2 hev_x
    obtain ⟨x, _, y, _, hxy⟩ := hev_x
    have := ends_eq_of_mem (hxy ▸ (mem_filter.mp hev_m).2) (hxy ▸ (mem_filter.mp hew_m).2) hvw
    exact hev_2 (hnodbl _ _ (hxy.trans (this.trans h_vw.symm)))
  have hcut_eq : cutEdges M.ends A = {eu, ev, ew} := by
    ext e; constructor
    · intro he
      simp only [mem_cutEdges, Crosses] at he
      obtain ⟨a, ha, b, hb, hab⟩ := he
      simp only [A, mem_insert, mem_singleton] at ha hb; push Not at hb
      rcases ha with ha | ha | ha
      · have hm : e ∈ incEdges M.ends u := by simp [incEdges, ← ha, hab]
        rw [hinc_u] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with he | he | he
        · rw [he, h_uv, Sym2.eq_iff] at hab; rcases hab with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hb.2.1
          · exact absurd h.symm hb.1
        · rw [he, h_wu, Sym2.eq_iff] at hab; rcases hab with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hb.1
          · exact absurd h.symm hb.2.2
        · simp [he]
      · have hm : e ∈ incEdges M.ends v := by simp [incEdges, ← ha, hab]
        rw [hinc_v] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with he | he | he
        · rw [he, h_uv, Sym2.eq_iff] at hab; rcases hab with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hb.2.1
          · exact absurd h.symm hb.1
        · rw [he, h_vw, Sym2.eq_iff] at hab; rcases hab with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hb.2.2
          · exact absurd h.symm hb.2.1
        · simp [he]
      · have hm : e ∈ incEdges M.ends w := by simp [incEdges, ← ha, hab]
        rw [hinc_w] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with he | he | he
        · rw [he, h_vw, Sym2.eq_iff] at hab; rcases hab with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hb.2.2
          · exact absurd h.symm hb.2.1
        · rw [he, h_wu, Sym2.eq_iff] at hab; rcases hab with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hb.1
          · exact absurd h.symm hb.2.2
        · simp [he]
    · intro he; simp only [mem_insert, mem_singleton] at he
      simp only [mem_cutEdges]
      rcases he with rfl | rfl | rfl <;> assumption
  have hcut : (cutEdges M.ends A).card = 3 := by
    rw [hcut_eq, card_insert_of_notMem (by simp [hne_eu_ev, hne_eu_ew]), card_pair hne_ev_ew]
  let M' := contract3Cut M A hcut
  have hcard' : Fintype.card ({z : W // z ∉ A} ⊕ Unit) = Fintype.card W - 2 := by
    rw [card_contract3Cut A, hAcard]; omega
  obtain ⟨c', hc'⟩ := ih _ _ M' hcard'
  have hnot_int : ∀ e, Crosses A (M.ends e) → ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y)) := by
    rintro e ⟨p, _, q, hq, hpq⟩ ⟨x, hx, y, hy, hxy⟩
    rw [hpq, Sym2.eq_iff] at hxy
    rcases hxy with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hq (h ▸ hy); exact hq (h ▸ hx)]
  let eu' : {e : E // ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y))} := ⟨eu, hnot_int eu heu_x⟩
  let ev' : {e : E // ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y))} := ⟨ev, hnot_int ev hev_x⟩
  let ew' : {e : E // ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y))} := ⟨ew, hnot_int ew hew_x⟩
  have hcu_cv : c' eu' ≠ c' ev' := cut_colors_distinct M A hcut c' hc' eu' ev' heu_x hev_x hne_eu_ev
  have hcu_cw : c' eu' ≠ c' ew' := cut_colors_distinct M A hcut c' hc' eu' ew' heu_x hew_x hne_eu_ew
  have hcv_cw : c' ev' ≠ c' ew' := cut_colors_distinct M A hcut c' hc' ev' ew' hev_x hew_x hne_ev_ew
  let c : E → Fin 3 := fun e =>
    if e = euv then c' ew'
    else if e = evw then c' eu'
    else if e = ewu then c' ev'
    else if h : ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y)) then c' ⟨e, h⟩ else 0
  refine ⟨c, ?_⟩
  intro z a ha b hb hne
  have htri : ∀ (_ _ : W) (e : E), e ≠ euv → e ≠ evw → e ≠ ewu →
      c e = if h : ¬ (∃ p ∈ A, ∃ q ∈ A, M.ends e = s(p, q)) then c' ⟨e, h⟩ else 0 := by
    intro _ _ e h1 h2 h3; simp [c, h1, h2, h3]
  have hc_uv : c euv = c' ew' := by dsimp only [c]; rw [if_pos rfl]
  have hc_vw : c evw = c' eu' := by dsimp only [c]; rw [if_neg hne_uv_vw.symm, if_pos rfl]
  have hc_wu : c ewu = c' ev' := by dsimp only [c]; rw [if_neg hne_uv_wu.symm, if_neg hne_vw_wu.symm, if_pos rfl]
  by_cases hzu : z = u
  · subst hzu; rw [hinc_u] at ha hb; simp only [mem_insert, mem_singleton] at ha hb
    have hnotv : eu ≠ evw := fun h => by
      obtain ⟨p, _, q, hq, hpq⟩ := heu_x
      rw [h, h_vw, Sym2.eq_iff] at hpq
      rcases hpq with ⟨_, hq'⟩ | ⟨hq', _⟩ <;> exact hq (hq'.symm ▸ by simp [A])
    have hc_u : c eu = c' eu' := by
      dsimp only [c]; rw [if_neg heu_1, if_neg hnotv, if_neg heu_2, dif_pos (hnot_int eu heu_x)]
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hne ⊢
    · exact absurd rfl hne
    · rw [hc_uv, hc_wu]; exact hcv_cw.symm
    · rw [hc_uv, hc_u]; exact hcu_cw.symm
    · rw [hc_wu, hc_uv]; exact hcv_cw
    · exact absurd rfl hne
    · rw [hc_wu, hc_u]; exact hcu_cv.symm
    · rw [hc_u, hc_uv]; exact hcu_cw
    · rw [hc_u, hc_wu]; exact hcu_cv
    · exact absurd rfl hne
  by_cases hzv : z = v
  · subst hzv; rw [hinc_v] at ha hb; simp only [mem_insert, mem_singleton] at ha hb
    have hnot_ev : ev ≠ ewu := fun h => by
      obtain ⟨p, _, q, hq, hpq⟩ := hev_x
      rw [h, h_wu, Sym2.eq_iff] at hpq
      rcases hpq with ⟨_, hq'⟩ | ⟨hq', _⟩ <;> exact hq (hq'.symm ▸ by simp [A])
    have hc_v : c ev = c' ev' := by
      dsimp only [c]; rw [if_neg hev_1, if_neg hev_2, if_neg hnot_ev, dif_pos (hnot_int ev hev_x)]
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hne ⊢
    · exact absurd rfl hne
    · rw [hc_uv, hc_vw]; exact hcu_cw.symm
    · rw [hc_uv, hc_v]; exact hcv_cw.symm
    · rw [hc_vw, hc_uv]; exact hcu_cw
    · exact absurd rfl hne
    · rw [hc_vw, hc_v]; exact hcu_cv
    · rw [hc_v, hc_uv]; exact hcv_cw
    · rw [hc_v, hc_vw]; exact hcu_cv.symm
    · exact absurd rfl hne
  by_cases hzw : z = w
  · subst hzw; rw [hinc_w] at ha hb; simp only [mem_insert, mem_singleton] at ha hb
    have hnot_ew : ew ≠ euv := fun h => by
      obtain ⟨p, _, q, hq, hpq⟩ := hew_x
      rw [h, h_uv, Sym2.eq_iff] at hpq
      rcases hpq with ⟨_, hq'⟩ | ⟨hq', _⟩ <;> exact hq (hq'.symm ▸ by simp [A])
    have hc_w : c ew = c' ew' := by
      dsimp only [c]; rw [if_neg hnot_ew, if_neg hew_1, if_neg hew_2, dif_pos (hnot_int ew hew_x)]
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hne ⊢
    · exact absurd rfl hne
    · rw [hc_vw, hc_wu]; exact hcu_cv
    · rw [hc_vw, hc_w]; exact hcu_cw
    · rw [hc_wu, hc_vw]; exact hcu_cv.symm
    · exact absurd rfl hne
    · rw [hc_wu, hc_w]; exact hcv_cw
    · rw [hc_w, hc_vw]; exact hcu_cw.symm
    · rw [hc_w, hc_wu]; exact hcv_cw.symm
    · exact absurd rfl hne
  · have hzA : z ∉ A := by simp [A, hzu, hzv, hzw]
    have hnot_tri : ∀ e, z ∈ M.ends e → e ≠ euv ∧ e ≠ evw ∧ e ≠ ewu := by
      intro e hm; refine ⟨?_, ?_, ?_⟩
      · rintro rfl; rw [h_uv, Sym2.mem_iff] at hm; rcases hm with h | h <;> contradiction
      · rintro rfl; rw [h_vw, Sym2.mem_iff] at hm; rcases hm with h | h <;> contradiction
      · rintro rfl; rw [h_wu, Sym2.mem_iff] at hm; rcases hm with h | h <;> contradiction
    have hnot_int_z : ∀ e, z ∈ M.ends e → ¬ (∃ x ∈ A, ∃ y ∈ A, M.ends e = s(x, y)) := by
      rintro e hm ⟨x, hx, y, hy, hxy⟩; rw [hxy, Sym2.mem_iff] at hm
      rcases hm with rfl | rfl <;> exact hzA (by assumption)
    have ha_m : z ∈ M.ends a := (mem_filter.mp ha).2
    have hb_m : z ∈ M.ends b := (mem_filter.mp hb).2
    have ⟨ha1, ha2, ha3⟩ := hnot_tri a ha_m
    have ⟨hb1, hb2, hb3⟩ := hnot_tri b hb_m
    have hna := hnot_int_z a ha_m
    have hnb := hnot_int_z b hb_m
    simp only [c, ha1, ha2, ha3, hb1, hb2, hb3, hna, hnb, ↓reduceIte, ↓reduceDIte]
    apply hc' (Sum.inl ⟨z, hzA⟩) ⟨a, hna⟩ _ ⟨b, hnb⟩ _ (fun h => hne (congrArg Subtype.val h))
    · simp only [incEdges, mem_filter, mem_univ, true_and, contract3Cut_ends]
      exact Sym2.mem_map.mpr ⟨z, ha_m, by simp only [hzA, not_false_eq_true, ↓reduceDIte]⟩
    · simp only [incEdges, mem_filter, mem_univ, true_and, contract3Cut_ends]
      exact Sym2.mem_map.mpr ⟨z, hb_m, by simp only [hzA, not_false_eq_true, ↓reduceDIte]⟩

/-! ### Part 4: Small cubic multigraphs (`|W| ≤ 8`) are 3-edge-colorable -/

def k33Nbrs : Fin 6 → Finset (Fin 6) :=
  ![{1, 2, 3}, {0, 4, 5}, {0, 4, 5}, {0, 4, 5}, {1, 2, 3}, {1, 2, 3}]

def k33Col (i j : Fin 6) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 4, 1 | 1, 4 => 1
  | 4, 2 | 2, 4 => 2
  | 4, 3 | 3, 4 => 0
  | 5, 1 | 1, 5 => 2
  | 5, 2 | 2, 5 => 0
  | 5, 3 | 3, 5 => 1
  | _, _ => 0

def q3Nbrs : Fin 8 → Finset (Fin 8) :=
  ![{1, 2, 3}, {0, 6, 7}, {0, 5, 7}, {0, 5, 6}, {5, 6, 7}, {2, 3, 4}, {1, 3, 4}, {1, 2, 4}]

def q3Col (i j : Fin 8) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 4, 5 | 5, 4 => 0
  | 4, 6 | 6, 4 => 1
  | 4, 7 | 7, 4 => 2
  | 1, 6 | 6, 1 => 2
  | 1, 7 | 7, 1 => 1
  | 2, 5 | 5, 2 => 2
  | 2, 7 | 7, 2 => 0
  | 3, 5 | 5, 3 => 1
  | 3, 6 | 6, 3 => 0
  | _, _ => 0

def m8Nbrs : Fin 8 → Finset (Fin 8) :=
  ![{1, 2, 3}, {0, 4, 6}, {0, 4, 7}, {0, 5, 7}, {1, 2, 5}, {3, 4, 6}, {1, 5, 7}, {2, 3, 6}]

def m8Col (i j : Fin 8) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 1, 6 | 6, 1 => 1
  | 6, 7 | 7, 6 => 0
  | 7, 3 | 3, 7 => 1
  | 3, 5 | 5, 3 => 0
  | 5, 4 | 4, 5 => 1
  | 4, 2 | 2, 4 => 0
  | 4, 1 | 1, 4 => 2
  | 5, 6 | 6, 5 => 2
  | 7, 2 | 2, 7 => 2
  | _, _ => 0

/-- Helper: extract 3 distinct neighbors of `v` in a simple 3-regular graph. -/
lemma three_nbrs {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3) (v : W) :
    ∃ a b c : W, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.neighborFinset v = {a, b, c} := by
  have h := hreg v; rw [← card_neighborFinset_eq_degree] at h
  exact card_eq_three.mp h

/-- Helper: if `G` is simple, 3-regular, triangle-free, then `N(v)` is an independent set,
and any neighbor `x` of `u ∈ N(v)` with `x ≠ v` lies outside `insert v (N v)`. -/
lemma not_adj_of_common {W : Type} {G : SimpleGraph W}
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    {v u w : W} (h1 : G.Adj v u) (h2 : G.Adj v w) : ¬ G.Adj u w :=
  htf u v w h1.symm h2

/-- Helper: pick the 2 other neighbors of `u` besides `v` in a 3-regular graph. -/
lemma two_other_nbrs {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3)
    {v u : W} (hvu : G.Adj v u) :
    ∃ x y : W, x ≠ y ∧ x ≠ v ∧ y ≠ v ∧ G.Adj u x ∧ G.Adj u y ∧
      G.neighborFinset u = {v, x, y} := by
  have hcard : (G.neighborFinset u \ {v}).card = 2 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr ((mem_neighborFinset G u v).mpr hvu.symm)),
        card_neighborFinset_eq_degree, hreg u, card_singleton]
  obtain ⟨x, y, hxy, heq⟩ := card_eq_two.mp hcard
  have hx : x ∈ G.neighborFinset u \ {v} := heq ▸ by simp
  have hy : y ∈ G.neighborFinset u \ {v} := heq ▸ by simp
  have ⟨hx1, hx2⟩ := mem_sdiff.mp hx
  have ⟨hy1, hy2⟩ := mem_sdiff.mp hy
  refine ⟨x, y, hxy, mem_singleton.not.mp hx2, mem_singleton.not.mp hy2,
          (mem_neighborFinset G u x).mp hx1, (mem_neighborFinset G u y).mp hy1, ?_⟩
  ext z; constructor
  · intro hz
    by_cases hzv : z = v
    · simp [hzv]
    · have : z ∈ G.neighborFinset u \ {v} := mem_sdiff.mpr ⟨hz, by simp [hzv]⟩
      rw [heq] at this; simp only [mem_insert, mem_singleton] at this ⊢; tauto
  · intro hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with hz | hz | hz
    · rw [hz]; exact (mem_neighborFinset G u v).mpr hvu.symm
    · rw [hz]; exact hx1
    · rw [hz]; exact hy1

/-- Every simple triangle-free 3-regular graph has at least 6 vertices. -/
lemma card_ge_six_of_tf {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) (hne : Nonempty W) :
    6 ≤ Fintype.card W := by
  obtain ⟨v₀⟩ := hne
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hn0⟩ := three_nbrs G hreg v₀
  have ha1 : G.Adj v₀ v₁ := (mem_neighborFinset G v₀ v₁).mp (hn0 ▸ by simp)
  have ha2 : G.Adj v₀ v₂ := (mem_neighborFinset G v₀ v₂).mp (hn0 ▸ by simp)
  have ha3 : G.Adj v₀ v₃ := (mem_neighborFinset G v₀ v₃).mp (hn0 ▸ by simp)
  obtain ⟨v₄, v₅, h45, h40, h50, ha14, ha15, _⟩ := two_other_nbrs G hreg ha1
  have h41 := ha14.ne.symm
  have h51 := ha15.ne.symm
  have h42 : v₄ ≠ v₂ := fun h => htf v₀ v₁ v₂ ha1 (h ▸ ha14) ha2
  have h43 : v₄ ≠ v₃ := fun h => htf v₀ v₁ v₃ ha1 (h ▸ ha14) ha3
  have h52 : v₅ ≠ v₂ := fun h => htf v₀ v₁ v₂ ha1 (h ▸ ha15) ha2
  have h53 : v₅ ≠ v₃ := fun h => htf v₀ v₁ v₃ ha1 (h ▸ ha15) ha3
  have hcard : ({v₀, v₁, v₂, v₃, v₄, v₅} : Finset W).card = 6 := by
    rw [card_insert_of_notMem (by simp [ha1.ne, ha2.ne, ha3.ne, h40.symm, h50.symm]),
        card_insert_of_notMem (by simp [h12, h13, h41.symm, h51.symm]),
        card_insert_of_notMem (by simp [h23, h42.symm, h52.symm]),
        card_insert_of_notMem (by simp [h43.symm, h53.symm]),
        card_pair h45]
  calc 6 = ({v₀, v₁, v₂, v₃, v₄, v₅} : Finset W).card := hcard.symm
    _ ≤ Fintype.card W := card_le_univ _

/-- Every 2-edge-connected loopless cubic multigraph on at most 8 vertices is 3-edge-colorable. -/
lemma color_le_eight : ∀ (n : ℕ), n ≤ 8 →
    ∀ (W E : Type) [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
      (M : CubicMulti W E), Fintype.card W = n → HasThreeEdgeColoring M.ends := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hle W E _ _ _ _ M hcard
  have hev := cubic_even_card M
  rw [hcard] at hev
  have hcase : n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 := by
    obtain ⟨k, hk⟩ := hev; omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl
  · exact color_card_zero M hcard
  · exact color_card_two M hcard
  all_goals
    classical
    by_cases hdbl : ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ M.ends e₁ = M.ends e₂
    · obtain ⟨e₁, e₂, hne, hEq⟩ := hdbl
      induction h : M.ends e₁ using Sym2.ind with
      | _ u v =>
      have huv : u ≠ v := fun hh => M.loopless e₁ (by rw [h, hh]; exact Sym2.mk_isDiag_iff.mpr rfl)
      exact color_of_double_edge M (by omega) u v huv e₁ e₂ hne h (hEq.symm.trans h)
        (fun W' E' _ _ _ _ M' hc' => ih (Fintype.card W - 2) (by omega) (by omega) W' E' M' hc')
    push_neg at hdbl
    have hnodbl : ∀ e₁ e₂ : E, M.ends e₁ = M.ends e₂ → e₁ = e₂ := fun e₁ e₂ h => by
      by_contra hne; exact hdbl e₁ e₂ hne h
    by_cases htri : ∃ u v w : W, ∃ euv evw ewu : E,
        u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ M.ends euv = s(u, v) ∧ M.ends evw = s(v, w) ∧ M.ends ewu = s(w, u)
    · obtain ⟨u, v, w, euv, evw, ewu, huv, hvw, hwu, h1, h2, h3⟩ := htri
      exact color_of_triangle M (by omega) hnodbl u v w huv hvw hwu euv evw ewu h1 h2 h3
        (fun W' E' _ _ _ _ M' hc' => ih (Fintype.card W - 2) (by omega) (by omega) W' E' M' hc')
    let G := multiToSimple M
    letI : DecidableRel G.Adj := Classical.decRel _
    have ⟨hreg, _⟩ := simple_of_no_double M hnodbl
    have htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
      rintro a b c h1 h2 h3
      have h1' : G.Adj a b := h1; have h2' : G.Adj b c := h2; have h3' : G.Adj a c := h3
      obtain ⟨e1, he1⟩ := h1; obtain ⟨e2, he2⟩ := h2; obtain ⟨e3, he3⟩ := h3
      exact htri ⟨a, b, c, e1, e2, e3, h1'.ne, h2'.ne, h3'.ne.symm, he1, he2, he3.trans Sym2.eq_swap⟩
    have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  · -- n = 4: impossible for triangle-free 3-regular simple graph!
    have := card_ge_six_of_tf G hreg htf hneW; omega
  · -- n = 6: must be K_{3,3}!
    obtain ⟨v₀⟩ := hneW
    obtain ⟨v₁, v₂, v₃, h12, h13, h23, hn0⟩ := three_nbrs G hreg v₀
    have ha1 : G.Adj v₀ v₁ := (mem_neighborFinset G v₀ v₁).mp (hn0 ▸ by simp)
    have ha2 : G.Adj v₀ v₂ := (mem_neighborFinset G v₀ v₂).mp (hn0 ▸ by simp)
    have ha3 : G.Adj v₀ v₃ := (mem_neighborFinset G v₀ v₃).mp (hn0 ▸ by simp)
    obtain ⟨v₄, v₅, h45, h40, h50, ha14, ha15, _⟩ := two_other_nbrs G hreg ha1
    have h41 := ha14.ne.symm; have h51 := ha15.ne.symm
    have h42 : v₄ ≠ v₂ := fun h => htf v₀ v₁ v₂ ha1 (h ▸ ha14) ha2
    have h43 : v₄ ≠ v₃ := fun h => htf v₀ v₁ v₃ ha1 (h ▸ ha14) ha3
    have h52 : v₅ ≠ v₂ := fun h => htf v₀ v₁ v₂ ha1 (h ▸ ha15) ha2
    have h53 : v₅ ≠ v₃ := fun h => htf v₀ v₁ v₃ ha1 (h ▸ ha15) ha3
    have hset : ({v₀, v₁, v₂, v₃, v₄, v₅} : Finset W) = univ := by
      apply eq_univ_of_card
      rw [card_insert_of_notMem (by simp [ha1.ne, ha2.ne, ha3.ne, h40.symm, h50.symm]),
          card_insert_of_notMem (by simp [h12, h13, h41.symm, h51.symm]),
          card_insert_of_notMem (by simp [h23, h42.symm, h52.symm]),
          card_insert_of_notMem (by simp [h43.symm, h53.symm]),
          card_pair h45, hcard]
    have hnbr_23 : ∀ u, (u = v₂ ∨ u = v₃) → G.Adj u v₄ ∧ G.Adj u v₅ := by
      intro u hu
      have hau : G.Adj v₀ u := by rcases hu with rfl | rfl <;> assumption
      obtain ⟨x, y, hxy, hx0, hy0, hux, huy, _⟩ := two_other_nbrs G hreg hau
      have hmem : ∀ z, G.Adj u z → z ≠ v₀ → z = v₄ ∨ z = v₅ := by
        intro z huz hz0
        have : z ∈ ({v₀, v₁, v₂, v₃, v₄, v₅} : Finset W) := hset ▸ mem_univ z
        simp only [mem_insert, mem_singleton] at this
        rcases this with hz | hz | hz | hz | hz | hz
        · exact absurd hz hz0
        · exfalso; rw [hz] at huz
          rcases hu with hu | hu <;> rw [hu] at huz
          · exact htf v₀ v₁ v₂ ha1 huz.symm ha2
          · exact htf v₀ v₁ v₃ ha1 huz.symm ha3
        · rcases hu with hu | hu
          · exfalso; rw [hz, hu] at huz; exact huz.ne rfl
          · exfalso; rw [hz, hu] at huz; exact htf v₀ v₂ v₃ ha2 huz.symm ha3
        · rcases hu with hu | hu
          · exfalso; rw [hz, hu] at huz; exact htf v₀ v₃ v₂ ha3 huz.symm ha2
          · exfalso; rw [hz, hu] at huz; exact huz.ne rfl
        · exact Or.inl hz
        · exact Or.inr hz
      rcases hmem x hux hx0 with rfl | rfl <;> rcases hmem y huy hy0 with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨hux, huy⟩
      · exact ⟨huy, hux⟩
      · exact absurd rfl hxy
    have ⟨ha24, ha25⟩ := hnbr_23 v₂ (Or.inl rfl)
    have ⟨ha34, ha35⟩ := hnbr_23 v₃ (Or.inr rfl)
    let fv : Fin 6 → W := ![v₀, v₁, v₂, v₃, v₄, v₅]
    have hfv_inj : Function.Injective fv := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [fv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
      all_goals first | rfl | (exfalso; exact (by
        first | exact ha1.ne hij | exact ha1.ne hij.symm | exact ha2.ne hij | exact ha2.ne hij.symm
              | exact ha3.ne hij | exact ha3.ne hij.symm | exact h40 hij | exact h40 hij.symm
              | exact h50 hij | exact h50 hij.symm | exact h12 hij | exact h12 hij.symm
              | exact h13 hij | exact h13 hij.symm | exact h41 hij | exact h41 hij.symm
              | exact h51 hij | exact h51 hij.symm | exact h23 hij | exact h23 hij.symm
              | exact h42 hij | exact h42 hij.symm | exact h52 hij | exact h52 hij.symm
              | exact h43 hij | exact h43 hij.symm | exact h53 hij | exact h53 hij.symm
              | exact h45 hij | exact h45 hij.symm))
    let f : Fin 6 ≃ W := Equiv.ofBijective fv ((Fintype.bijective_iff_injective_and_card fv).mpr ⟨hfv_inj, by simp [hcard]⟩)
    apply color_from_nbrs M hnodbl k33Nbrs k33Col (by decide) (by decide) (by decide) f
    intro i j hj
    fin_cases i
    · rcases (by simpa [k33Nbrs] using hj : j = 1 ∨ j = 2 ∨ j = 3) with h | h | h <;> rw [h] <;> dsimp [fv]
      · exact ha1
      · exact ha2
      · exact ha3
    · rcases (by simpa [k33Nbrs] using hj : j = 0 ∨ j = 4 ∨ j = 5) with h | h | h <;> rw [h] <;> dsimp [fv]
      · exact ha1.symm
      · exact ha14
      · exact ha15
    · rcases (by simpa [k33Nbrs] using hj : j = 0 ∨ j = 4 ∨ j = 5) with h | h | h <;> rw [h] <;> dsimp [fv]
      · exact ha2.symm
      · exact ha24
      · exact ha25
    · rcases (by simpa [k33Nbrs] using hj : j = 0 ∨ j = 4 ∨ j = 5) with h | h | h <;> rw [h] <;> dsimp [fv]
      · exact ha3.symm
      · exact ha34
      · exact ha35
    · rcases (by simpa [k33Nbrs] using hj : j = 1 ∨ j = 2 ∨ j = 3) with h | h | h <;> rw [h] <;> dsimp [fv]
      · exact ha14.symm
      · exact ha24.symm
      · exact ha34.symm
    · rcases (by simpa [k33Nbrs] using hj : j = 1 ∨ j = 2 ∨ j = 3) with h | h | h <;> rw [h] <;> dsimp [fv]
      · exact ha15.symm
      · exact ha25.symm
      · exact ha35.symm
  · -- n = 8: triangle-free 3-regular simple graph on 8 vertices is either Q_3 or M_8!
    obtain ⟨v₀⟩ := hneW
    obtain ⟨v₁, v₂, v₃, h12, h13, h23, hn0⟩ := three_nbrs G hreg v₀
    have ha1 : G.Adj v₀ v₁ := (mem_neighborFinset G v₀ v₁).mp (hn0 ▸ by simp)
    have ha2 : G.Adj v₀ v₂ := (mem_neighborFinset G v₀ v₂).mp (hn0 ▸ by simp)
    have ha3 : G.Adj v₀ v₃ := (mem_neighborFinset G v₀ v₃).mp (hn0 ▸ by simp)
    let N1 : Finset W := {v₁, v₂, v₃}
    let A0 : Finset W := {v₀, v₁, v₂, v₃}
    have hA0card : A0.card = 4 := by
      rw [card_insert_of_notMem (by simp [ha1.ne, ha2.ne, ha3.ne]),
          card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    let R : Finset W := univ \ A0
    have hRcard : R.card = 4 := by
      rw [card_sdiff_of_subset (subset_univ A0), card_univ, hcard, hA0card]
    have hN1_to_R : ∀ u ∈ N1, (G.neighborFinset u ∩ R).card = 2 := by
      intro u hu
      have hau : G.Adj v₀ u := by
        simp only [N1, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hsub : G.neighborFinset u ∩ R = G.neighborFinset u \ {v₀} := by
        ext z; simp only [mem_inter, mem_sdiff, R, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨hz, hzA⟩; exact ⟨hz, fun h => hzA (by simp [A0, h])⟩
        · rintro ⟨hz, hz0⟩; refine ⟨hz, ?_⟩
          simp only [A0, mem_insert, mem_singleton, not_or]
          refine ⟨hz0, ?_, ?_, ?_⟩
          · intro h1; rw [h1] at hz; exact htf v₀ v₁ u ha1 ((mem_neighborFinset G u v₁).mp hz).symm hau
          · intro h2; rw [h2] at hz; exact htf v₀ v₂ u ha2 ((mem_neighborFinset G u v₂).mp hz).symm hau
          · intro h3; rw [h3] at hz; exact htf v₀ v₃ u ha3 ((mem_neighborFinset G u v₃).mp hz).symm hau
      rw [hsub, card_sdiff_of_subset (singleton_subset_iff.mpr ((mem_neighborFinset G u v₀).mpr hau.symm)),
          card_neighborFinset_eq_degree, hreg u, card_singleton]
    -- Double count edges inside R: sum_{x in R} deg_R(x) = 6, so max deg_R(x) is 2 or 3.
    have hdeg_split : ∀ x ∈ R, (G.neighborFinset x ∩ N1).card + (G.neighborFinset x ∩ R).card = 3 := by
      intro x hx
      have hdis : Disjoint (G.neighborFinset x ∩ N1) (G.neighborFinset x ∩ R) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        have hn1 := (mem_inter.mp h1).2
        have hr := (mem_sdiff.mp (mem_inter.mp h2).2).2
        exact hr (mem_insert_of_mem hn1)
      have hu : (G.neighborFinset x ∩ N1) ∪ (G.neighborFinset x ∩ R) = G.neighborFinset x := by
        ext z; simp only [mem_union, mem_inter, R, mem_sdiff, mem_univ, true_and, A0, N1, mem_insert, mem_singleton]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hz0 : z ≠ v₀ := by
            intro h0; rw [h0] at h
            have := (mem_neighborFinset G x v₀).mp h
            have hmem : x ∈ G.neighborFinset v₀ := (mem_neighborFinset G v₀ x).mpr this.symm
            rw [hn0] at hmem
            exact (mem_sdiff.mp hx).2 (mem_insert_of_mem hmem)
          by_cases hzN : z = v₁ ∨ z = v₂ ∨ z = v₃
          · exact Or.inl ⟨h, hzN⟩
          · exact Or.inr ⟨h, by tauto⟩
      rw [← card_union_of_disjoint hdis, hu, card_neighborFinset_eq_degree, hreg x]
    have hsum_RN1 : ∑ x ∈ R, (G.neighborFinset x ∩ N1).card = 6 := by
      have h1 : ∑ x ∈ R, (G.neighborFinset x ∩ N1).card =
          ∑ u ∈ N1, (G.neighborFinset u ∩ R).card := by
        have hstep : ∀ (A B : Finset W), ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
          intro A B; apply sum_congr rfl; intro a _
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; congr 1; ext b; simp [mem_neighborFinset, and_comm]
        rw [hstep R N1, sum_comm, hstep N1 R]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro x _; simp [adj_comm]
      rw [h1, sum_congr rfl (fun u hu => hN1_to_R u hu)]
      have : N1.card = 3 := by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
      simp [this]
    have hsum_RR : ∑ x ∈ R, (G.neighborFinset x ∩ R).card = 6 := by
      have : ∑ x ∈ R, ((G.neighborFinset x ∩ N1).card + (G.neighborFinset x ∩ R).card) = 12 := by
        rw [sum_congr rfl hdeg_split]; simp [hRcard]
      rw [sum_add_distrib, hsum_RN1] at this; omega
    -- Case split: does some x in R have deg_R(x) = 3? (Yes => Q_3; No => M_8!)
    by_cases hstar : ∃ x ∈ R, (G.neighborFinset x ∩ R).card = 3
    · obtain ⟨v₄, hv₄R, hdeg4⟩ := hstar
      have hR_sdiff : (R \ {v₄}).card = 3 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hv₄R), hRcard, card_singleton]
      obtain ⟨v₅, v₆, v₇, h56, h57, h67, hR3⟩ := card_eq_three.mp hR_sdiff
      have hsub_R : G.neighborFinset v₄ ∩ R = R \ {v₄} := by
        apply eq_of_subset_of_card_le
        · intro z hz; simp only [mem_inter, mem_sdiff, mem_singleton] at hz ⊢
          exact ⟨hz.2, ((mem_neighborFinset G v₄ z).mp hz.1).ne.symm⟩
        · rw [hdeg4, hR_sdiff]
      have hsub_mem : ∀ z ∈ R \ {v₄}, G.Adj v₄ z := fun z hz =>
        (mem_neighborFinset G v₄ z).mp (mem_inter.mp (hsub_R.symm ▸ hz)).1
      have h45 : G.Adj v₄ v₅ := hsub_mem v₅ (by rw [hR3]; simp)
      have h46 : G.Adj v₄ v₆ := hsub_mem v₆ (by rw [hR3]; simp)
      have h47 : G.Adj v₄ v₇ := hsub_mem v₇ (by rw [hR3]; simp)
      have h5_R : ∀ z ∈ R, z ≠ v₄ → ∀ w ∈ R, w ≠ v₄ → ¬ G.Adj z w := by
        intro z hz hz4 w hw hw4
        have h1 : G.Adj v₄ z := (mem_neighborFinset G v₄ z).mp ((mem_inter.mp (hsub_R ▸ mem_sdiff.mpr ⟨hz, by simp [hz4]⟩)).1)
        have h2 : G.Adj v₄ w := (mem_neighborFinset G v₄ w).mp ((mem_inter.mp (hsub_R ▸ mem_sdiff.mpr ⟨hw, by simp [hw4]⟩)).1)
        exact htf z v₄ w h1.symm h2
      -- Each of v₅, v₆, v₇ has 2 neighbors in N1, and each of v₁, v₂, v₃ has 2 neighbors in {v₅, v₆, v₇}.
      have hmemR : ∀ z, z ∈ R ↔ z = v₄ ∨ z = v₅ ∨ z = v₆ ∨ z = v₇ := by
        intro z; constructor
        · intro hz
          by_cases h : z = v₄
          · exact Or.inl h
          · have : z ∈ R \ {v₄} := mem_sdiff.mpr ⟨hz, by simp [h]⟩
            rw [hR3] at this; simp only [mem_insert, mem_singleton] at this; tauto
        · intro hz; rcases hz with hz | hz | hz | hz
          · rw [hz]; exact hv₄R
          · exact (mem_sdiff.mp (by rw [hR3]; simp [hz])).1
          · exact (mem_sdiff.mp (by rw [hR3]; simp [hz])).1
          · exact (mem_sdiff.mp (by rw [hR3]; simp [hz])).1
      have hne_R : ∀ x ∈ R, x ≠ v₀ ∧ x ≠ v₁ ∧ x ≠ v₂ ∧ x ≠ v₃ := by
        intro x hx; have := (mem_sdiff.mp hx).2; simpa [A0, not_or] using this
      have hv5R : v₅ ∈ R := (hmemR v₅).mpr (by tauto)
      have hv6R : v₆ ∈ R := (hmemR v₆).mpr (by tauto)
      have hv7R : v₇ ∈ R := (hmemR v₇).mpr (by tauto)
      have hmiss_N1 : ∀ z ∈ R, z ≠ v₄ → ∃ u ∈ N1, (G.neighborFinset z ∩ N1) = N1 \ {u} := by
        intro z hz hz4
        have hdeg_zR : (G.neighborFinset z ∩ R).card = 1 := by
          have heq1 : G.neighborFinset z ∩ R = {v₄} := by
            ext w; simp only [mem_inter, mem_singleton]; constructor
            · rintro ⟨hw, hwR⟩
              by_contra hw4
              exact h5_R z hz hz4 w hwR hw4 ((mem_neighborFinset G z w).mp hw)
            · intro hw; rw [hw]
              exact ⟨(mem_neighborFinset G z v₄).mpr (hsub_mem z (mem_sdiff.mpr ⟨hz, by simp [hz4]⟩)).symm, hv₄R⟩
          rw [heq1, card_singleton]
        have hdeg_zN : (G.neighborFinset z ∩ N1).card = 2 := by
          have := hdeg_split z hz; omega
        have hs : (N1 \ (G.neighborFinset z ∩ N1)).card = 1 := by
          rw [card_sdiff_of_subset inter_subset_right,
              show N1.card = 3 from by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23], hdeg_zN]
        obtain ⟨u, hu⟩ := card_eq_one.mp hs
        have hum : u ∈ N1 := (mem_sdiff.mp (hu ▸ mem_singleton_self u)).1
        refine ⟨u, hum, ?_⟩
        ext t; constructor
        · intro ht; refine mem_sdiff.mpr ⟨(mem_inter.mp ht).2, ?_⟩
          simp only [mem_singleton]; intro htu; rw [htu] at ht
          exact (mem_sdiff.mp (hu ▸ mem_singleton_self u)).2 ht
        · intro ht; by_contra hn
          have : t ∈ N1 \ (G.neighborFinset z ∩ N1) := mem_sdiff.mpr ⟨(mem_sdiff.mp ht).1, hn⟩
          rw [hu, mem_singleton] at this; exact (mem_sdiff.mp ht).2 (mem_singleton.mpr this)
      obtain ⟨m5, hm5, he5⟩ := hmiss_N1 v₅ hv5R h45.ne.symm
      obtain ⟨m6, hm6, he6⟩ := hmiss_N1 v₆ hv6R h46.ne.symm
      obtain ⟨m7, hm7, he7⟩ := hmiss_N1 v₇ hv7R h47.ne.symm
      -- m5, m6, m7 are pairwise distinct (otherwise some u in N1 has 3 neighbors in {v5,v6,v7}!)
      have hm_ne : ∀ u ∈ N1, (({v₅, v₆, v₇} : Finset W).filter (fun z => G.Adj u z)).card = 2 := by
        intro u hu
        have h := hN1_to_R u hu
        have heq : G.neighborFinset u ∩ R = ({v₅, v₆, v₇} : Finset W).filter (fun z => G.Adj u z) := by
          ext z; simp only [mem_inter, mem_filter, mem_neighborFinset, hmemR, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hz, hz4 | hz'⟩
            · exfalso; rw [hz4] at hz
              have := hdeg_split v₄ hv₄R
              have h0 : (G.neighborFinset v₄ ∩ N1).card = 0 := by omega
              have hmem : u ∈ G.neighborFinset v₄ ∩ N1 := mem_inter.mpr ⟨(mem_neighborFinset G v₄ u).mpr hz.symm, hu⟩
              rw [card_eq_zero.mp h0] at hmem; simp at hmem
            · exact ⟨hz', hz⟩
          · rintro ⟨hz', hz⟩; exact ⟨hz, Or.inr hz'⟩
        rw [← heq, h]
      have hnot_miss_eq : ∀ z₁ ∈ ({v₅, v₆, v₇} : Finset W), ∀ z₂ ∈ ({v₅, v₆, v₇} : Finset W),
          z₁ ≠ z₂ → ∀ m₁ ∈ N1, ∀ m₂ ∈ N1,
          G.neighborFinset z₁ ∩ N1 = N1 \ {m₁} → G.neighborFinset z₂ ∩ N1 = N1 \ {m₂} → m₁ ≠ m₂ := by
        intro z₁ hz1 z₂ hz2 hz12 m₁ hm1 m₂ hm2 hE1 hE2 hEq
        subst hEq
        have hcard3 : ({v₅, v₆, v₇} : Finset W).card = 3 := by
          rw [card_insert_of_notMem (by simp [h56, h57]), card_pair h67]
        have hsub : (({v₅, v₆, v₇} : Finset W).filter (fun z => G.Adj m₁ z)).card ≤ 2 := by
          rw [hm_ne m₁ hm1]
        have hnm1 : ¬ G.Adj m₁ z₁ := by
          intro ha; have : m₁ ∈ G.neighborFinset z₁ ∩ N1 := mem_inter.mpr ⟨(mem_neighborFinset G z₁ m₁).mpr ha.symm, hm1⟩
          rw [hE1] at this; simp at this
        have hnm2 : ¬ G.Adj m₁ z₂ := by
          intro ha; have : m₁ ∈ G.neighborFinset z₂ ∩ N1 := mem_inter.mpr ⟨(mem_neighborFinset G z₂ m₁).mpr ha.symm, hm1⟩
          rw [hE2] at this; simp at this
        have : (({v₅, v₆, v₇} : Finset W).filter (fun z => G.Adj m₁ z)) ⊆ {v₅, v₆, v₇} \ {z₁, z₂} := by
          intro z hz; simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton] at hz ⊢
          refine ⟨hz.1, ?_⟩; rintro (h | h) <;> rw [h] at hz <;> [exact hnm1 hz.2; exact hnm2 hz.2]
        have hle1 : (({v₅, v₆, v₇} : Finset W).filter (fun z => G.Adj m₁ z)).card ≤ 1 := by
          calc _ ≤ ({v₅, v₆, v₇} \ {z₁, z₂} : Finset W).card := card_le_card this
            _ = 1 := by rw [card_sdiff_of_subset (by intro z hz; rcases mem_insert.mp hz with rfl | h' <;> [exact hz1; exact mem_singleton.mp h' ▸ hz2]), hcard3, card_pair hz12]
        have := hm_ne m₁ hm1; omega
      have h56m : m5 ≠ m6 := hnot_miss_eq v₅ (by simp) v₆ (by simp) h56 m5 hm5 m6 hm6 he5 he6
      have h57m : m5 ≠ m7 := hnot_miss_eq v₅ (by simp) v₇ (by simp) h57 m5 hm5 m7 hm7 he5 he7
      have h67m : m6 ≠ m7 := hnot_miss_eq v₆ (by simp) v₇ (by simp) h67 m6 hm6 m7 hm7 he6 he7
      -- Define bijection sending 0↦v₀, 1↦m5, 2↦m6, 3↦m7, 4↦v₄, 5↦v₅, 6↦v₆, 7↦v₇!
      have hadj_miss : ∀ z m u, G.neighborFinset z ∩ N1 = N1 \ {m} → u ∈ N1 → u ≠ m → G.Adj z u := by
        intro z m u hE hu hum
        have : u ∈ N1 \ {m} := mem_sdiff.mpr ⟨hu, by simp [hum]⟩
        rw [← hE] at this
        exact (mem_neighborFinset G z u).mp (mem_inter.mp this).1
      have ha0m : ∀ u ∈ N1, G.Adj v₀ u := by
        intro u hu; simp only [N1, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      let fv : Fin 8 → W := ![v₀, m5, m6, m7, v₄, v₅, v₆, v₇]
      let ql : List W := [v₀, m5, m6, m7, v₄, v₅, v₆, v₇]
      have hcard8 : ({v₀, m5, m6, m7, v₄, v₅, v₆, v₇} : Finset W).card = 8 := by
        have hm_notR : ∀ m ∈ N1, ∀ z ∈ R, m ≠ z := fun m hm z hz h => by
          rw [← h] at hz; exact (mem_sdiff.mp hz).2 (mem_insert_of_mem hm)
        have h0R : ∀ z ∈ R, v₀ ≠ z := fun z hz => (hne_R z hz).1.symm
        rw [card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨(ha0m m5 hm5).ne, (ha0m m6 hm6).ne, (ha0m m7 hm7).ne,
                h0R v₄ hv₄R, h0R v₅ hv5R, h0R v₆ hv6R, h0R v₇ hv7R⟩),
            card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨h56m, h57m, hm_notR m5 hm5 v₄ hv₄R, hm_notR m5 hm5 v₅ hv5R, hm_notR m5 hm5 v₆ hv6R, hm_notR m5 hm5 v₇ hv7R⟩),
            card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨h67m, hm_notR m6 hm6 v₄ hv₄R, hm_notR m6 hm6 v₅ hv5R, hm_notR m6 hm6 v₆ hv6R, hm_notR m6 hm6 v₇ hv7R⟩),
            card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨hm_notR m7 hm7 v₄ hv₄R, hm_notR m7 hm7 v₅ hv5R, hm_notR m7 hm7 v₆ hv6R, hm_notR m7 hm7 v₇ hv7R⟩),
            card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨h45.ne, h46.ne, h47.ne⟩),
            card_insert_of_notMem (by
              simp only [mem_insert, mem_singleton, not_or]
              exact ⟨h56, h57⟩),
            card_pair h67]
      have hql_nodup : ql.Nodup := by
        apply nodup_of_toFinset_card
        have : ql.toFinset = {v₀, m5, m6, m7, v₄, v₅, v₆, v₇} := by ext z; simp [ql]
        rw [this, hcard8]; rfl
      have hfv_eq : ∀ i : Fin 8, fv i = ql[i.val]'(by simp [ql]) := by
        intro i; fin_cases i <;> rfl
      have hfv_inj : Function.Injective fv := by
        intro i j hij
        rw [hfv_eq i, hfv_eq j] at hij
        exact Fin.ext (hql_nodup.getElem_inj_iff.mp hij)
      let f : Fin 8 ≃ W := Equiv.ofBijective fv ((Fintype.bijective_iff_injective_and_card fv).mpr ⟨hfv_inj, by simp [hcard]⟩)
      apply color_from_nbrs M hnodbl q3Nbrs q3Col (by decide) (by decide) (by decide) f
      intro i j hj
      fin_cases i
      · rcases (by simpa [q3Nbrs] using hj : j = 1 ∨ j = 2 ∨ j = 3) with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact ha0m _ hm5
        · exact ha0m _ hm6
        · exact ha0m _ hm7
      · rcases (by simpa [q3Nbrs] using hj : j = 0 ∨ j = 6 ∨ j = 7) with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact (ha0m _ hm5).symm
        · exact (hadj_miss v₆ m6 m5 he6 hm5 h56m).symm
        · exact (hadj_miss v₇ m7 m5 he7 hm5 h57m).symm
      · rcases (by simpa [q3Nbrs] using hj : j = 0 ∨ j = 5 ∨ j = 7) with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact (ha0m _ hm6).symm
        · exact (hadj_miss v₅ m5 m6 he5 hm6 h56m.symm).symm
        · exact (hadj_miss v₇ m7 m6 he7 hm6 h67m).symm
      · rcases (by simpa [q3Nbrs] using hj : j = 0 ∨ j = 5 ∨ j = 6) with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact (ha0m _ hm7).symm
        · exact (hadj_miss v₅ m5 m7 he5 hm7 h57m.symm).symm
        · exact (hadj_miss v₆ m6 m7 he6 hm7 h67m.symm).symm
      · rcases (by simpa [q3Nbrs] using hj : j = 5 ∨ j = 6 ∨ j = 7) with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact h45
        · exact h46
        · exact h47
      · rcases (by simpa [q3Nbrs] using hj : j = 2 ∨ j = 3 ∨ j = 4) with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact hadj_miss v₅ m5 m6 he5 hm6 h56m.symm
        · exact hadj_miss v₅ m5 m7 he5 hm7 h57m.symm
        · exact h45.symm
      · rcases (by simpa [q3Nbrs] using hj : j = 1 ∨ j = 3 ∨ j = 4) with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact hadj_miss v₆ m6 m5 he6 hm5 h56m
        · exact hadj_miss v₆ m6 m7 he6 hm7 h67m.symm
        · exact h46.symm
      · rcases (by simpa [q3Nbrs] using hj : j = 1 ∨ j = 2 ∨ j = 4) with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact hadj_miss v₇ m7 m5 he7 hm5 h57m
        · exact hadj_miss v₇ m7 m6 he7 hm6 h67m
        · exact h47.symm
    · -- No vertex in R has deg_R = 3. So every vertex in R has deg_R ∈ {1, 2} (cannot be 0 since |N1| = 3? No, even deg_R = 0 gives deg_N1 = 3, leaving 3 edges on remaining 3 vertices => a triangle!).
      -- Actually, sum = 6, max ≤ 2, and no triangle => G[R] is a path P_4: v4-v5-v6-v7!
      push_neg at hstar
      have hdeg_le2 : ∀ x ∈ R, (G.neighborFinset x ∩ R).card ≤ 2 := by
        intro x hx
        have h1 := hdeg_split x hx
        have h2 := hstar x hx
        omega
      -- Some vertex in R has deg_R = 2 (else sum ≤ 4 < 6).
      have hex2 : ∃ x ∈ R, (G.neighborFinset x ∩ R).card = 2 := by
        by_contra hall; push_neg at hall
        have hle1 : ∑ x ∈ R, (G.neighborFinset x ∩ R).card ≤ ∑ _x ∈ R, 1 := by
          apply sum_le_sum; intro x hx; have := hdeg_le2 x hx; have := hall x hx; omega
        rw [hsum_RR] at hle1; simp [hRcard] at hle1
      obtain ⟨v₅, hv₅R, hd5⟩ := hex2
      obtain ⟨v₄, v₆, h46, hv5_eq⟩ := card_eq_two.mp hd5
      have hv₄_in : v₄ ∈ G.neighborFinset v₅ ∩ R := by rw [hv5_eq]; simp
      have hv₆_in : v₆ ∈ G.neighborFinset v₅ ∩ R := by rw [hv5_eq]; simp
      have hv₄R : v₄ ∈ R := (mem_inter.mp hv₄_in).2
      have hv₆R : v₆ ∈ R := (mem_inter.mp hv₆_in).2
      have h54 : G.Adj v₅ v₄ := (mem_neighborFinset G v₅ v₄).mp (mem_inter.mp hv₄_in).1
      have h56 : G.Adj v₅ v₆ := (mem_neighborFinset G v₅ v₆).mp (mem_inter.mp hv₆_in).1
      have hnot46 : ¬ G.Adj v₄ v₆ := htf v₄ v₅ v₆ h54.symm h56
      have hR1 : (R \ {v₄, v₅, v₆}).card = 1 := by
        have hsub : ({v₄, v₅, v₆} : Finset W) ⊆ R := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hc3 : ({v₄, v₅, v₆} : Finset W).card = 3 := by
          rw [card_insert_of_notMem (by simp [h54.ne.symm, h46]), card_pair h56.ne]
        rw [card_sdiff_of_subset hsub, hRcard, hc3]
      obtain ⟨v₇, hv₇_eq⟩ := card_eq_one.mp hR1
      have ⟨hv₇R, hv₇_ne⟩ := mem_sdiff.mp (hv₇_eq ▸ mem_singleton_self v₇)
      simp only [mem_insert, mem_singleton, not_or] at hv₇_ne
      have hReq : R = {v₄, v₅, v₆, v₇} := by
        ext z; constructor
        · intro hz
          by_cases h : z ∈ ({v₄, v₅, v₆} : Finset W)
          · simp only [mem_insert, mem_singleton] at h ⊢; tauto
          · have : z ∈ R \ {v₄, v₅, v₆} := mem_sdiff.mpr ⟨hz, h⟩
            rw [hv₇_eq, mem_singleton] at this; simp [this]
        · intro hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
      -- Since v₅ only connects to v₄, v₆ in R, and v₄ ≁ v₆, the remaining sum of deg_R on {v₄, v₆, v₇} is 4.
      -- So deg_R(v₇) = 1 or 2. Since max deg_R ≤ 2 and v₇ cannot connect to v₅:
      -- v₇'s only possible neighbors in R are v₄ and v₆!
      have hnot57 : ¬ G.Adj v₅ v₇ := by
        intro ha; have : v₇ ∈ G.neighborFinset v₅ ∩ R := mem_inter.mpr ⟨(mem_neighborFinset G v₅ v₇).mpr ha, hv₇R⟩
        rw [hv5_eq] at this; simp [hv₇_ne.1, hv₇_ne.2.2] at this
      -- Count edges between {v₄, v₆} and v₇: since sum = 6, deg_R(v₄) + deg_R(v₆) + deg_R(v₇) = 4,
      -- and deg_R(v₄) = 1 + [v4~v7], deg_R(v₆) = 1 + [v6~v7], deg_R(v₇) = [v4~v7] + [v6~v7],
      -- so 2 + 2([v4~v7] + [v6~v7]) = 4 => [v4~v7] + [v6~v7] = 1!
      have hdeg_f : ∀ x ∈ ({v₄, v₆, v₇} : Finset W),
          (G.neighborFinset x ∩ R).card =
            (if x = v₄ then 1 else 0) + (if x = v₆ then 1 else 0) +
            (if x = v₄ ∧ G.Adj v₄ v₇ then 1 else 0) + (if x = v₆ ∧ G.Adj v₆ v₇ then 1 else 0) +
            (if x = v₇ ∧ G.Adj v₄ v₇ then 1 else 0) + (if x = v₇ ∧ G.Adj v₆ v₇ then 1 else 0) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx | hx <;> rw [hx]
        · have heq : G.neighborFinset v₄ ∩ R =
              if G.Adj v₄ v₇ then {v₅, v₇} else {v₅} := by
            split_ifs with h47
            · ext z; simp only [mem_inter, mem_neighborFinset, hReq, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hz, hz'⟩
                rcases hz' with hz' | hz' | hz' | hz' <;> rw [hz'] at hz ⊢
                · exact absurd rfl hz.ne
                · exact Or.inl rfl
                · exact absurd hz hnot46
                · exact Or.inr rfl
              · rintro (hz' | hz') <;> rw [hz']
                · exact ⟨h54.symm, Or.inr (Or.inl rfl)⟩
                · exact ⟨h47, Or.inr (Or.inr (Or.inr rfl))⟩
            · ext z; simp only [mem_inter, mem_neighborFinset, hReq, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hz, hz'⟩
                rcases hz' with hz' | hz' | hz' | hz' <;> rw [hz'] at hz ⊢
                · exact absurd rfl hz.ne
                · exact absurd hz hnot46
                · exact absurd hz h47
              · intro hz'; rw [hz']; exact ⟨h54.symm, Or.inr (Or.inl rfl)⟩
          rw [heq]
          by_cases h47 : G.Adj v₄ v₇
          · rw [if_pos h47, card_pair (Ne.symm hv₇_ne.2.1)]
            simp only [h46, h46.symm, hv₇_ne.1, Ne.symm hv₇_ne.1, hv₇_ne.2.1, Ne.symm hv₇_ne.2.1,
              hv₇_ne.2.2, Ne.symm hv₇_ne.2.2, h54.ne, h54.ne.symm, h56.ne, h56.ne.symm,
              h47, true_and, false_and, ↓reduceIte]
          · rw [if_neg h47, card_singleton]
            simp only [h46, h46.symm, hv₇_ne.1, Ne.symm hv₇_ne.1, hv₇_ne.2.1, Ne.symm hv₇_ne.2.1,
              hv₇_ne.2.2, Ne.symm hv₇_ne.2.2, h54.ne, h54.ne.symm, h56.ne, h56.ne.symm,
              h47, true_and, false_and, and_false, ↓reduceIte]
        · have heq : G.neighborFinset v₆ ∩ R =
              if G.Adj v₆ v₇ then {v₅, v₇} else {v₅} := by
            split_ifs with h67
            · ext z; simp only [mem_inter, mem_neighborFinset, hReq, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hz, hz'⟩
                rcases hz' with hz' | hz' | hz' | hz' <;> rw [hz'] at hz ⊢
                · exact absurd hz.symm hnot46
                · exact Or.inl rfl
                · exact absurd rfl hz.ne
                · exact Or.inr rfl
              · rintro (hz' | hz') <;> rw [hz']
                · exact ⟨h56.symm, Or.inr (Or.inl rfl)⟩
                · exact ⟨h67, Or.inr (Or.inr (Or.inr rfl))⟩
            · ext z; simp only [mem_inter, mem_neighborFinset, hReq, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hz, hz'⟩
                rcases hz' with hz' | hz' | hz' | hz' <;> rw [hz'] at hz ⊢
                · exact absurd hz.symm hnot46
                · exact absurd rfl hz.ne
                · exact absurd hz h67
              · intro hz'; rw [hz']; exact ⟨h56.symm, Or.inr (Or.inl rfl)⟩
          rw [heq]
          by_cases h67 : G.Adj v₆ v₇
          · rw [if_pos h67, card_pair (Ne.symm hv₇_ne.2.1)]
            simp only [h46, h46.symm, hv₇_ne.1, Ne.symm hv₇_ne.1, hv₇_ne.2.1, Ne.symm hv₇_ne.2.1,
              hv₇_ne.2.2, Ne.symm hv₇_ne.2.2, h54.ne, h54.ne.symm, h56.ne, h56.ne.symm,
              h67, true_and, false_and, ↓reduceIte]
          · rw [if_neg h67, card_singleton]
            simp only [h46, h46.symm, hv₇_ne.1, Ne.symm hv₇_ne.1, hv₇_ne.2.1, Ne.symm hv₇_ne.2.1,
              hv₇_ne.2.2, Ne.symm hv₇_ne.2.2, h54.ne, h54.ne.symm, h56.ne, h56.ne.symm,
              h67, true_and, false_and, and_false, ↓reduceIte]
        · have heq : G.neighborFinset v₇ ∩ R =
              (if G.Adj v₄ v₇ then {v₄} else ∅) ∪ (if G.Adj v₆ v₇ then {v₆} else ∅) := by
            ext z; simp only [mem_inter, mem_neighborFinset, hReq, mem_insert, mem_singleton, mem_union]
            by_cases h47 : G.Adj v₄ v₇ <;> by_cases h67 : G.Adj v₆ v₇
            · simp only [if_pos h47, if_pos h67, mem_singleton]; constructor
              · rintro ⟨hz, hz'⟩
                rcases hz' with hz' | hz' | hz' | hz' <;> rw [hz'] at hz ⊢
                · exact Or.inl rfl
                · exact absurd hz.symm hnot57
                · exact Or.inr rfl
                · exact absurd rfl hz.ne
              · rintro (hz' | hz') <;> rw [hz'] <;> [exact ⟨h47.symm, Or.inl rfl⟩; exact ⟨h67.symm, Or.inr (Or.inr (Or.inl rfl))⟩]
            · simp only [if_pos h47, if_neg h67, mem_singleton, Finset.notMem_empty, or_false]; constructor
              · rintro ⟨hz, hz'⟩
                rcases hz' with hz' | hz' | hz' | hz' <;> rw [hz'] at hz ⊢
                · exact absurd hz.symm hnot57
                · exact absurd hz.symm h67
                · exact absurd rfl hz.ne
              · intro hz'; rw [hz']; exact ⟨h47.symm, Or.inl rfl⟩
            · simp only [if_neg h47, if_pos h67, mem_singleton, Finset.notMem_empty, false_or]; constructor
              · rintro ⟨hz, hz'⟩
                rcases hz' with hz' | hz' | hz' | hz' <;> rw [hz'] at hz ⊢
                · exact absurd hz.symm h47
                · exact absurd hz.symm hnot57
                · exact absurd rfl hz.ne
              · intro hz'; rw [hz']; exact ⟨h67.symm, Or.inr (Or.inr (Or.inl rfl))⟩
            · simp only [if_neg h47, if_neg h67, Finset.notMem_empty, or_false, iff_false]
              rintro ⟨hz, hz'⟩
              rcases hz' with hz' | hz' | hz' | hz' <;> rw [hz'] at hz
              · exact h47 hz.symm
              · exact hnot57 hz.symm
              · exact h67 hz.symm
              · exact hz.ne rfl
          rw [heq]
          by_cases h47 : G.Adj v₄ v₇ <;> by_cases h67 : G.Adj v₆ v₇
          · simp only [if_pos h47, if_pos h67, h47, h67, true_and, false_and, ↓reduceIte,
              hv₇_ne.1, Ne.symm hv₇_ne.1, hv₇_ne.2.2, Ne.symm hv₇_ne.2.2,
              mem_singleton, notMem_empty, union_singleton]
            rw [card_pair h46.symm]
          · simp only [if_pos h47, if_neg h67, h47, h67, true_and, false_and, and_false, ↓reduceIte,
              hv₇_ne.1, Ne.symm hv₇_ne.1, hv₇_ne.2.2, Ne.symm hv₇_ne.2.2,
              union_empty, card_singleton]
          · simp only [if_neg h47, if_pos h67, h47, h67, true_and, false_and, and_false, ↓reduceIte,
              hv₇_ne.1, Ne.symm hv₇_ne.1, hv₇_ne.2.2, Ne.symm hv₇_ne.2.2,
              empty_union, card_singleton]
          · simp only [if_neg h47, if_neg h67, h47, h67, true_and, false_and, and_false, ↓reduceIte,
              hv₇_ne.1, Ne.symm hv₇_ne.1, hv₇_ne.2.2, Ne.symm hv₇_ne.2.2,
              empty_union, card_empty]
      have hxor : (G.Adj v₄ v₇ ∧ ¬ G.Adj v₆ v₇) ∨ (¬ G.Adj v₄ v₇ ∧ G.Adj v₆ v₇) := by
        have hsum3 : (G.neighborFinset v₄ ∩ R).card + (G.neighborFinset v₆ ∩ R).card +
            (G.neighborFinset v₇ ∩ R).card = 4 := by
          have : ∑ x ∈ R, (G.neighborFinset x ∩ R).card =
              (G.neighborFinset v₄ ∩ R).card + ((G.neighborFinset v₅ ∩ R).card +
                ((G.neighborFinset v₆ ∩ R).card + (G.neighborFinset v₇ ∩ R).card)) := by
            rw [hReq, sum_insert (by simp [h54.ne.symm, h46, Ne.symm hv₇_ne.1]),
                sum_insert (by simp [h56.ne, Ne.symm hv₇_ne.2.1]),
                sum_insert (by simp [Ne.symm hv₇_ne.2.2]), sum_singleton]
          rw [hsum_RR, hd5] at this; omega
        have d4 := hdeg_f v₄ (by simp)
        have d6 := hdeg_f v₆ (by simp)
        have d7 := hdeg_f v₇ (by simp)
        simp only [↓reduceIte, h46, h46.symm, hv₇_ne.1, Ne.symm hv₇_ne.1, hv₇_ne.2.2, Ne.symm hv₇_ne.2.2,
          true_and, false_and, and_false, and_true] at d4 d6 d7
        by_cases h47 : G.Adj v₄ v₇ <;> by_cases h67 : G.Adj v₆ v₇
        · simp only [if_pos h47, if_pos h67] at d4 d6 d7; omega
        · simp only [if_pos h47, if_neg h67] at d4 d6 d7; exact Or.inl ⟨h47, h67⟩
        · simp only [if_neg h47, if_pos h67] at d4 d6 d7; exact Or.inr ⟨h47, h67⟩
        · simp only [if_neg h47, if_neg h67] at d4 d6 d7; omega
      -- WLOG (by swapping v4 ↔ v6) we have the path v4 - v5 - v6 - v7!
      have hp4 : ∃ p4 p5 p6 p7 : W,
          p4 ∈ R ∧ p5 ∈ R ∧ p6 ∈ R ∧ p7 ∈ R ∧
          p4 ≠ p5 ∧ p4 ≠ p6 ∧ p4 ≠ p7 ∧ p5 ≠ p6 ∧ p5 ≠ p7 ∧ p6 ≠ p7 ∧
          G.Adj p4 p5 ∧ G.Adj p5 p6 ∧ G.Adj p6 p7 ∧
          (G.neighborFinset p4 ∩ R).card = 1 ∧ (G.neighborFinset p5 ∩ R).card = 2 ∧
          (G.neighborFinset p6 ∩ R).card = 2 ∧ (G.neighborFinset p7 ∩ R).card = 1 := by
        rcases hxor with ⟨h47, hn67⟩ | ⟨hn47, h67⟩
        · have d4 := hdeg_f v₄ (by simp); have d6 := hdeg_f v₆ (by simp); have d7 := hdeg_f v₇ (by simp)
          simp only [↓reduceIte, h46, h46.symm, hv₇_ne.1, Ne.symm hv₇_ne.1, hv₇_ne.2.2, Ne.symm hv₇_ne.2.2,
            true_and, false_and, and_false, and_true, if_pos h47, if_neg hn67] at d4 d6 d7
          exact ⟨v₇, v₄, v₅, v₆, hv₇R, hv₄R, hv₅R, hv₆R,
            hv₇_ne.1, hv₇_ne.2.1, hv₇_ne.2.2, h54.ne.symm, h46, h56.ne,
            h47.symm, h54.symm, h56, by omega, by omega, hd5, by omega⟩
        · have d4 := hdeg_f v₄ (by simp); have d6 := hdeg_f v₆ (by simp); have d7 := hdeg_f v₇ (by simp)
          simp only [↓reduceIte, h46, h46.symm, hv₇_ne.1, Ne.symm hv₇_ne.1, hv₇_ne.2.2, Ne.symm hv₇_ne.2.2,
            true_and, false_and, and_false, and_true, if_neg hn47, if_pos h67] at d4 d6 d7
          exact ⟨v₄, v₅, v₆, v₇, hv₄R, hv₅R, hv₆R, hv₇R,
            h54.ne.symm, h46, Ne.symm hv₇_ne.1, h56.ne, Ne.symm hv₇_ne.2.1, Ne.symm hv₇_ne.2.2,
            h54.symm, h56, h67, by omega, hd5, by omega, by omega⟩
      obtain ⟨p4, p5, p6, p7, hp4R, hp5R, hp6R, hp7R,
              h45n, h46n, h47n, h56n, h57n, h67n,
              hp45, hp56, hp67, hd4, hd5', hd6', hd7⟩ := hp4
      -- Map p4↦4, p5↦5, p6↦6, p7↦7, and find unique u3, u1, u2 in N1!
      have h5N : (G.neighborFinset p5 ∩ N1).card = 1 := by have := hdeg_split p5 hp5R; omega
      have h6N : (G.neighborFinset p6 ∩ N1).card = 1 := by have := hdeg_split p6 hp6R; omega
      have h4N : (G.neighborFinset p4 ∩ N1).card = 2 := by have := hdeg_split p4 hp4R; omega
      have h7N : (G.neighborFinset p7 ∩ N1).card = 2 := by have := hdeg_split p7 hp7R; omega
      obtain ⟨u3, hu3_eq⟩ := card_eq_one.mp h5N
      obtain ⟨u1, hu1_eq⟩ := card_eq_one.mp h6N
      have ⟨hu3a, hu3N⟩ := mem_inter.mp (hu3_eq ▸ mem_singleton_self u3)
      have ⟨hu1a, hu1N⟩ := mem_inter.mp (hu1_eq ▸ mem_singleton_self u1)
      have ha53 : G.Adj p5 u3 := (mem_neighborFinset G p5 u3).mp hu3a
      have ha61 : G.Adj p6 u1 := (mem_neighborFinset G p6 u1).mp hu1a
      have hu31 : u3 ≠ u1 := fun h => htf p5 p6 u3 hp56 (h ▸ ha61) ha53
      have hN1_card : N1.card = 3 := by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
      have hu2_card : (N1 \ {u1, u3}).card = 1 := by
        rw [card_sdiff_of_subset (by intro z hz; rcases mem_insert.mp hz with rfl | h' <;> [exact hu1N; exact mem_singleton.mp h' ▸ hu3N]),
            hN1_card, card_pair hu31.symm]
      obtain ⟨u2, hu2_eq⟩ := card_eq_one.mp hu2_card
      have ⟨hu2N, hu2_ne⟩ := mem_sdiff.mp (hu2_eq ▸ mem_singleton_self u2)
      simp only [mem_insert, mem_singleton, not_or] at hu2_ne
      have hN1_eq : N1 = {u1, u2, u3} := by
        ext z; constructor
        · intro hz
          by_cases h : z = u1 ∨ z = u3
          · simp only [mem_insert, mem_singleton]
            rcases h with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]
          · have : z ∈ N1 \ {u1, u3} := mem_sdiff.mpr ⟨hz, by simp [not_or.mp h]⟩
            rw [hu2_eq, mem_singleton] at this; simp [this]
        · intro hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
      have hp4_miss : G.neighborFinset p4 ∩ N1 = {u1, u2} := by
        apply eq_of_subset_of_card_le
        · intro z hz; have hzN := (mem_inter.mp hz).2
          rw [hN1_eq] at hzN; simp only [mem_insert, mem_singleton] at hzN ⊢
          rcases hzN with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · rw [h] at hz; exact absurd ((mem_neighborFinset G p4 u3).mp (mem_inter.mp hz).1) (htf p4 p5 u3 hp45 ha53)
        · rw [card_pair (Ne.symm hu2_ne.1), h4N]
      have hp7_miss : G.neighborFinset p7 ∩ N1 = {u2, u3} := by
        apply eq_of_subset_of_card_le
        · intro z hz; have hzN := (mem_inter.mp hz).2
          rw [hN1_eq] at hzN; simp only [mem_insert, mem_singleton] at hzN ⊢
          rcases hzN with h | h | h
          · rw [h] at hz; exact absurd ((mem_neighborFinset G p7 u1).mp (mem_inter.mp hz).1) (htf p7 p6 u1 hp67.symm ha61)
          · exact Or.inl h
          · exact Or.inr h
        · rw [card_pair hu2_ne.2, h7N]
      have ha41 : G.Adj p4 u1 := (mem_neighborFinset G p4 u1).mp (mem_inter.mp (show u1 ∈ G.neighborFinset p4 ∩ N1 by rw [hp4_miss]; simp)).1
      have ha42 : G.Adj p4 u2 := (mem_neighborFinset G p4 u2).mp (mem_inter.mp (show u2 ∈ G.neighborFinset p4 ∩ N1 by rw [hp4_miss]; simp)).1
      have ha72 : G.Adj p7 u2 := (mem_neighborFinset G p7 u2).mp (mem_inter.mp (show u2 ∈ G.neighborFinset p7 ∩ N1 by rw [hp7_miss]; simp)).1
      have ha73 : G.Adj p7 u3 := (mem_neighborFinset G p7 u3).mp (mem_inter.mp (show u3 ∈ G.neighborFinset p7 ∩ N1 by rw [hp7_miss]; simp)).1
      have ha0m : ∀ u ∈ N1, G.Adj v₀ u := by
        intro u hu; simp only [N1, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      let fv : Fin 8 → W := ![v₀, u1, u2, u3, p4, p5, p6, p7]
      have hfv_inj : Function.Injective fv := by
        have hv0_notR : ∀ z ∈ R, v₀ ≠ z := fun z hz h => by
          rw [← h] at hz; exact (mem_sdiff.mp hz).2 (by simp [A0])
        have hm_notR : ∀ m ∈ N1, ∀ z ∈ R, m ≠ z := fun m hm z hz h => by
          rw [← h] at hz; exact (mem_sdiff.mp hz).2 (mem_insert_of_mem hm)
        let lst : List W := [v₀, u1, u2, u3, p4, p5, p6, p7]
        have hnd : lst.Nodup := by
          have hpair_card : ({v₀, u1, u2, u3, p4, p5, p6, p7} : Finset W).card = 8 := by
            have hn4 : p4 ∉ ({p5, p6, p7} : Finset W) := by simp [h45n, h46n, h47n]
            have hn5 : p5 ∉ ({p6, p7} : Finset W) := by simp [h56n, h57n]
            have hR_c : ({p4, p5, p6, p7} : Finset W).card = 4 := by
              rw [card_insert_of_notMem hn4, card_insert_of_notMem hn5, card_pair h67n]
            have hu3_n : u3 ∉ ({p4, p5, p6, p7} : Finset W) := by simp [hm_notR u3 hu3N p4 hp4R, hm_notR u3 hu3N p5 hp5R, hm_notR u3 hu3N p6 hp6R, hm_notR u3 hu3N p7 hp7R]
            have hu2_n : u2 ∉ ({u3, p4, p5, p6, p7} : Finset W) := by simp [hu2_ne.2, hm_notR u2 hu2N p4 hp4R, hm_notR u2 hu2N p5 hp5R, hm_notR u2 hu2N p6 hp6R, hm_notR u2 hu2N p7 hp7R]
            have hu1_n : u1 ∉ ({u2, u3, p4, p5, p6, p7} : Finset W) := by simp [Ne.symm hu2_ne.1, Ne.symm hu31, hm_notR u1 hu1N p4 hp4R, hm_notR u1 hu1N p5 hp5R, hm_notR u1 hu1N p6 hp6R, hm_notR u1 hu1N p7 hp7R]
            have hv0_n : v₀ ∉ ({u1, u2, u3, p4, p5, p6, p7} : Finset W) := by
              simp [(ha0m u1 hu1N).ne, (ha0m u2 hu2N).ne, (ha0m u3 hu3N).ne, hv0_notR p4 hp4R, hv0_notR p5 hp5R, hv0_notR p6 hp6R, hv0_notR p7 hp7R]
            rw [card_insert_of_notMem hv0_n, card_insert_of_notMem hu1_n, card_insert_of_notMem hu2_n, card_insert_of_notMem hu3_n, hR_c]
          have : lst.toFinset = {v₀, u1, u2, u3, p4, p5, p6, p7} := by ext z; simp [lst]
          exact nodup_of_toFinset_card (by rw [this, hpair_card]; rfl)
        intro i j heq
        have : lst[i.val]'(by simpa [lst] using i.isLt) = lst[j.val]'(by simpa [lst] using j.isLt) := by
          fin_cases i <;> fin_cases j <;> simpa [fv, lst] using heq
        exact Fin.ext (hnd.getElem_inj_iff.mp this)
      let f : Fin 8 ≃ W := Equiv.ofBijective fv ((Fintype.bijective_iff_injective_and_card fv).mpr ⟨hfv_inj, by simp [hcard]⟩)
      apply color_from_nbrs M hnodbl m8Nbrs m8Col (by decide) (by decide) (by decide) f
      intro i j hj
      fin_cases i
      · rcases (by decide : ∀ j : Fin 8, j ∈ m8Nbrs 0 → j = 1 ∨ j = 2 ∨ j = 3) j hj with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact ha0m _ hu1N
        · exact ha0m _ hu2N
        · exact ha0m _ hu3N
      · rcases (by decide : ∀ j : Fin 8, j ∈ m8Nbrs 1 → j = 0 ∨ j = 4 ∨ j = 6) j hj with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact (ha0m _ hu1N).symm
        · exact ha41.symm
        · exact ha61.symm
      · rcases (by decide : ∀ j : Fin 8, j ∈ m8Nbrs 2 → j = 0 ∨ j = 4 ∨ j = 7) j hj with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact (ha0m _ hu2N).symm
        · exact ha42.symm
        · exact ha72.symm
      · rcases (by decide : ∀ j : Fin 8, j ∈ m8Nbrs 3 → j = 0 ∨ j = 5 ∨ j = 7) j hj with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact (ha0m _ hu3N).symm
        · exact ha53.symm
        · exact ha73.symm
      · rcases (by decide : ∀ j : Fin 8, j ∈ m8Nbrs 4 → j = 1 ∨ j = 2 ∨ j = 5) j hj with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact ha41
        · exact ha42
        · exact hp45
      · rcases (by decide : ∀ j : Fin 8, j ∈ m8Nbrs 5 → j = 3 ∨ j = 4 ∨ j = 6) j hj with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact ha53
        · exact hp45.symm
        · exact hp56
      · rcases (by decide : ∀ j : Fin 8, j ∈ m8Nbrs 6 → j = 1 ∨ j = 5 ∨ j = 7) j hj with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact ha61
        · exact hp56.symm
        · exact hp67
      · rcases (by decide : ∀ j : Fin 8, j ∈ m8Nbrs 7 → j = 2 ∨ j = 3 ∨ j = 6) j hj with h | h | h <;> rw [h] <;> dsimp [fv]
        · exact ha72
        · exact ha73
        · exact hp67.symm

/-! ### Part 5: 10-vertex cubic multigraphs are 3-edge-colorable or isomorphic to Petersen -/

def t2aNbrs : Fin 10 → Finset (Fin 10) :=
  ![{1, 3, 4}, {0, 2, 5}, {1, 3, 6}, {0, 2, 7}, {0, 5, 8},
    {1, 4, 9}, {2, 8, 9}, {3, 8, 9}, {4, 6, 7}, {5, 6, 7}]

def t2aCol (i j : Fin 10) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 0
  | 1, 2 | 2, 1 => 1
  | 2, 3 | 3, 2 => 0
  | 3, 0 | 0, 3 => 2
  | 0, 4 | 4, 0 => 1
  | 1, 5 | 5, 1 => 2
  | 2, 6 | 6, 2 => 2
  | 3, 7 | 7, 3 => 1
  | 8, 6 | 6, 8 => 1
  | 8, 7 | 7, 8 => 0
  | 9, 6 | 6, 9 => 0
  | 9, 7 | 7, 9 => 2
  | 8, 4 | 4, 8 => 2
  | 9, 5 | 5, 9 => 1
  | 4, 5 | 5, 4 => 0
  | _, _ => 0

def t2bNbrs : Fin 10 → Finset (Fin 10) :=
  ![{1, 3, 4}, {0, 2, 5}, {1, 3, 6}, {0, 2, 7}, {0, 6, 8},
    {1, 8, 9}, {2, 4, 9}, {3, 8, 9}, {4, 5, 7}, {5, 6, 7}]

def t2bCol (i j : Fin 10) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 0
  | 1, 2 | 2, 1 => 1
  | 2, 3 | 3, 2 => 0
  | 3, 0 | 0, 3 => 2
  | 0, 4 | 4, 0 => 1
  | 1, 5 | 5, 1 => 2
  | 2, 6 | 6, 2 => 2
  | 3, 7 | 7, 3 => 1
  | 8, 5 | 5, 8 => 1
  | 8, 7 | 7, 8 => 0
  | 9, 5 | 5, 9 => 0
  | 9, 7 | 7, 9 => 2
  | 8, 4 | 4, 8 => 2
  | 9, 6 | 6, 9 => 1
  | 4, 6 | 6, 4 => 0
  | _, _ => 0

def t1aNbrs : Fin 10 → Finset (Fin 10) :=
  ![{1, 3, 4}, {0, 2, 5}, {1, 3, 6}, {0, 2, 7}, {0, 6, 8},
    {1, 7, 8}, {2, 4, 9}, {3, 5, 9}, {4, 5, 9}, {6, 7, 8}]

def t1aCol (i j : Fin 10) : Fin 3 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 0
  | 1, 2 | 2, 1 => 1
  | 2, 3 | 3, 2 => 0
  | 3, 0 | 0, 3 => 1
  | 0, 4 | 4, 0 => 2
  | 1, 5 | 5, 1 => 2
  | 2, 6 | 6, 2 => 2
  | 3, 7 | 7, 3 => 2
  | 8, 9 | 9, 8 => 2
  | 8, 4 | 4, 8 => 0
  | 8, 5 | 5, 8 => 1
  | 9, 6 | 6, 9 => 0
  | 9, 7 | 7, 9 => 1
  | 4, 6 | 6, 4 => 1
  | 5, 7 | 7, 5 => 0
  | _, _ => 0

/-- 5-vertex 4-cycle-plus-shared-neighbor contraction: if `a-b-c-d-a` is a 4-cycle and `a, c`
share an external neighbor `x`, contracting `{a, b, c, d, x}` to a vertex yields a 6-vertex
cubic multigraph, whose 3-edge-coloring lifts back to `M`. -/
lemma color_of_c4_shared {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) (hcard : Fintype.card W = 10)
    (hnodbl : ∀ e₁ e₂ : E, M.ends e₁ = M.ends e₂ → e₁ = e₂)
    (htf : ∀ p q r, (multiToSimple M).Adj p q → (multiToSimple M).Adj q r → ¬ (multiToSimple M).Adj p r)
    (a b c d x : W)
    (hab : (multiToSimple M).Adj a b) (hbc : (multiToSimple M).Adj b c)
    (hcd : (multiToSimple M).Adj c d) (hda : (multiToSimple M).Adj d a)
    (hax : (multiToSimple M).Adj a x) (hcx : (multiToSimple M).Adj c x)
    (hac : a ≠ c) (hbd : b ≠ d) (hxb : x ≠ b) (hxd : x ≠ d) :
    HasThreeEdgeColoring M.ends := by
  classical
  have hxa : x ≠ a := hax.ne.symm
  have hxc : x ≠ c := hcx.ne.symm
  have hnbd : ¬ (multiToSimple M).Adj b d := htf b a d hab.symm hda.symm
  have hnbx : ¬ (multiToSimple M).Adj b x := htf b a x hab.symm hax
  have hndx : ¬ (multiToSimple M).Adj d x := htf d a x hda hax
  have hab_ne := hab.ne; have hbc_ne := hbc.ne; have hcd_ne := hcd.ne; have hda_ne := hda.ne
  obtain ⟨eab, heab⟩ := hab
  obtain ⟨ebc, hebc⟩ := hbc
  obtain ⟨ecd, hecd⟩ := hcd
  obtain ⟨eda, heda⟩ := hda
  obtain ⟨eax, heax⟩ := hax
  obtain ⟨ecx, hecx⟩ := hcx
  have he_ne : ∀ {p q r s : W} {e1 e2 : E}, M.ends e1 = s(p, q) → M.ends e2 = s(r, s) →
      s(p, q) ≠ s(r, s) → e1 ≠ e2 := fun h1 h2 hne heq => hne (by rw [← h1, heq, h2])
  have hne_ab_bc : eab ≠ ebc := he_ne heab hebc (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hab_ne h; exact hac h])
  have hne_cd_da : ecd ≠ eda := he_ne hecd heda (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hcd_ne h; exact hac.symm h])
  have hne_ax_cx : eax ≠ ecx := he_ne heax hecx (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hac h; exact hxa.symm h])
  have hne_ab_da : eab ≠ eda := he_ne heab heda (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hda_ne h.symm; exact hbd h])
  have hne_ab_ax : eab ≠ eax := he_ne heab heax (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hxb.symm h; exact hxa.symm h])
  have hne_da_ax : eda ≠ eax := he_ne heda heax (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hda_ne h; exact hxd.symm h])
  have hne_bc_cd : ebc ≠ ecd := he_ne hebc hecd (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hbc_ne h; exact hbd h])
  have hne_bc_cx : ebc ≠ ecx := he_ne hebc hecx (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hbc_ne h; exact hxb.symm h])
  have hne_cd_cx : ecd ≠ ecx := he_ne hecd hecx (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hxd.symm h; exact hxc.symm h])
  obtain ⟨eb, heb_m, heb_1, heb_2, hinc_b⟩ :=
    incEdges_sdiff_pair M.ends M.cubic (v := b) (by simp [incEdges, heab]) (by simp [incEdges, hebc]) hne_ab_bc
  obtain ⟨ed, hed_m, hed_1, hed_2, hinc_d⟩ :=
    incEdges_sdiff_pair M.ends M.cubic (v := d) (by simp [incEdges, hecd]) (by simp [incEdges, heda]) hne_cd_da
  obtain ⟨ex, hex_m, hex_1, hex_2, hinc_x⟩ :=
    incEdges_sdiff_pair M.ends M.cubic (v := x) (by simp [incEdges, heax]) (by simp [incEdges, hecx]) hne_ax_cx
  have hinc_a : incEdges M.ends a = {eab, eda, eax} := by
    apply Eq.symm; apply eq_of_subset_of_card_le
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [incEdges, heab, heda, heax]
    · rw [M.cubic a, card_insert_of_notMem (by simp [hne_ab_da, hne_ab_ax]), card_pair hne_da_ax]
  have hinc_c : incEdges M.ends c = {ebc, ecd, ecx} := by
    apply Eq.symm; apply eq_of_subset_of_card_le
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [incEdges, hebc, hecd, hecx]
    · rw [M.cubic c, card_insert_of_notMem (by simp [hne_bc_cd, hne_bc_cx]), card_pair hne_cd_cx]
  let A : Finset W := {a, b, c, d, x}
  have hAcard : A.card = 5 := by
    rw [card_insert_of_notMem (by simp [hab_ne, hac, hda_ne.symm, hxa.symm]),
        card_insert_of_notMem (by simp [hbc_ne, hbd, hxb.symm]),
        card_insert_of_notMem (by simp [hcd_ne, hxc.symm]),
        card_pair hxd.symm]
  have hout_b : Crosses A (M.ends eb) := by
    obtain ⟨y, hyb, hy⟩ := other_end (mem_filter.mp heb_m).2 (M.loopless eb)
    refine ⟨b, by simp [A], y, ?_, hy⟩
    simp only [A, mem_insert, mem_singleton, not_or]
    refine ⟨?_, hyb, ?_, ?_, ?_⟩
    · rintro rfl; exact heb_1 (hnodbl _ _ (hy.trans (Sym2.eq_swap.trans heab.symm)))
    · rintro rfl; exact heb_2 (hnodbl _ _ (hy.trans hebc.symm))
    · rintro rfl; exact hnbd ⟨eb, hy⟩
    · rintro rfl; exact hnbx ⟨eb, hy⟩
  have hout_d : Crosses A (M.ends ed) := by
    obtain ⟨y, hyd, hy⟩ := other_end (mem_filter.mp hed_m).2 (M.loopless ed)
    refine ⟨d, by simp [A], y, ?_, hy⟩
    simp only [A, mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, hyd, ?_⟩
    · rintro rfl; exact hed_2 (hnodbl _ _ (hy.trans heda.symm))
    · rintro rfl; exact hnbd ⟨ed, hy.trans Sym2.eq_swap⟩
    · rintro rfl; exact hed_1 (hnodbl _ _ (hy.trans (Sym2.eq_swap.trans hecd.symm)))
    · rintro rfl; exact hndx ⟨ed, hy⟩
  have hout_x : Crosses A (M.ends ex) := by
    obtain ⟨y, hyx, hy⟩ := other_end (mem_filter.mp hex_m).2 (M.loopless ex)
    refine ⟨x, by simp [A], y, ?_, hy⟩
    simp only [A, mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, hyx⟩
    · rintro rfl; exact hex_1 (hnodbl _ _ (hy.trans (Sym2.eq_swap.trans heax.symm)))
    · rintro rfl; exact hnbx ⟨ex, hy.trans Sym2.eq_swap⟩
    · rintro rfl; exact hex_2 (hnodbl _ _ (hy.trans (Sym2.eq_swap.trans hecx.symm)))
    · rintro rfl; exact hndx ⟨ex, hy.trans Sym2.eq_swap⟩
  have hne_eb_ed : eb ≠ ed := by
    intro hEq; rw [← hEq] at hed_m
    obtain ⟨y, _, hy⟩ := other_end (mem_filter.mp heb_m).2 (M.loopless eb)
    have hd_in : d ∈ s(b, y) := hy ▸ (mem_filter.mp hed_m).2
    have hby : y = d := ((Sym2.mem_iff.mp hd_in).resolve_left hbd.symm).symm
    exact hnbd ⟨eb, by rw [hy, hby]⟩
  have hne_eb_ex : eb ≠ ex := by
    intro hEq; rw [← hEq] at hex_m
    obtain ⟨y, _, hy⟩ := other_end (mem_filter.mp heb_m).2 (M.loopless eb)
    have hx_in : x ∈ s(b, y) := hy ▸ (mem_filter.mp hex_m).2
    have hby : y = x := ((Sym2.mem_iff.mp hx_in).resolve_left hxb).symm
    exact hnbx ⟨eb, by rw [hy, hby]⟩
  have hne_ed_ex : ed ≠ ex := by
    intro hEq; rw [← hEq] at hex_m
    obtain ⟨y, _, hy⟩ := other_end (mem_filter.mp hed_m).2 (M.loopless ed)
    have hx_in : x ∈ s(d, y) := hy ▸ (mem_filter.mp hex_m).2
    have hdy : y = x := ((Sym2.mem_iff.mp hx_in).resolve_left hxd).symm
    exact hndx ⟨ed, by rw [hy, hdy]⟩
  have hnot_int_of_cross : ∀ e, Crosses A (M.ends e) → ¬ (∃ p ∈ A, ∃ q ∈ A, M.ends e = s(p, q)) := by
    rintro e ⟨u, _, v, hv, huv⟩ ⟨p, hp, q, hq, hpq⟩
    rw [huv, Sym2.eq_iff] at hpq
    rcases hpq with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hv (h ▸ hq); exact hv (h ▸ hp)]
  have hcut_eq : cutEdges M.ends A = {ex, eb, ed} := by
    ext e; constructor
    · intro he
      rw [mem_cutEdges] at he
      obtain ⟨p, hp, q, hq, hpq⟩ := he
      have hno : (∃ u ∈ A, ∃ v ∈ A, M.ends e = s(u, v)) → False :=
        hnot_int_of_cross e ⟨p, hp, q, hq, hpq⟩
      simp only [A, mem_insert, mem_singleton] at hp
      rcases hp with hp | hp | hp | hp | hp
      · have hm : e ∈ incEdges M.ends a := by simp [incEdges, ← hp, hpq]
        rw [hinc_a] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with he | he | he
        · exact (hno ⟨a, by simp [A], b, by simp [A], he ▸ heab⟩).elim
        · exact (hno ⟨d, by simp [A], a, by simp [A], he ▸ heda⟩).elim
        · exact (hno ⟨a, by simp [A], x, by simp [A], he ▸ heax⟩).elim
      · have hm : e ∈ incEdges M.ends b := by simp [incEdges, ← hp, hpq]
        rw [hinc_b] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with he | he | he
        · exact (hno ⟨a, by simp [A], b, by simp [A], he ▸ heab⟩).elim
        · exact (hno ⟨b, by simp [A], c, by simp [A], he ▸ hebc⟩).elim
        · simp [he]
      · have hm : e ∈ incEdges M.ends c := by simp [incEdges, ← hp, hpq]
        rw [hinc_c] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with he | he | he
        · exact (hno ⟨b, by simp [A], c, by simp [A], he ▸ hebc⟩).elim
        · exact (hno ⟨c, by simp [A], d, by simp [A], he ▸ hecd⟩).elim
        · exact (hno ⟨c, by simp [A], x, by simp [A], he ▸ hecx⟩).elim
      · have hm : e ∈ incEdges M.ends d := by simp [incEdges, ← hp, hpq]
        rw [hinc_d] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with he | he | he
        · exact (hno ⟨c, by simp [A], d, by simp [A], he ▸ hecd⟩).elim
        · exact (hno ⟨d, by simp [A], a, by simp [A], he ▸ heda⟩).elim
        · simp [he]
      · have hm : e ∈ incEdges M.ends x := by simp [incEdges, ← hp, hpq]
        rw [hinc_x] at hm; simp only [mem_insert, mem_singleton] at hm
        rcases hm with he | he | he
        · exact (hno ⟨a, by simp [A], x, by simp [A], he ▸ heax⟩).elim
        · exact (hno ⟨c, by simp [A], x, by simp [A], he ▸ hecx⟩).elim
        · simp [he]
    · intro he; simp only [mem_insert, mem_singleton] at he
      simp only [mem_cutEdges]
      rcases he with rfl | rfl | rfl <;> assumption
  have hcut : (cutEdges M.ends A).card = 3 := by
    rw [hcut_eq, card_insert_of_notMem (by simp [hne_eb_ex.symm, hne_ed_ex.symm]), card_pair hne_eb_ed]
  let M' := contract3Cut M A hcut
  have hcard' : Fintype.card ({z : W // z ∉ A} ⊕ Unit) = 6 := by
    rw [card_contract3Cut A, hAcard, hcard]
  obtain ⟨c', hc'⟩ := color_le_eight 6 (by omega) _ _ M' hcard'
  let ex' : {e : E // ¬ (∃ p ∈ A, ∃ q ∈ A, M.ends e = s(p, q))} := ⟨ex, hnot_int_of_cross ex hout_x⟩
  let eb' : {e : E // ¬ (∃ p ∈ A, ∃ q ∈ A, M.ends e = s(p, q))} := ⟨eb, hnot_int_of_cross eb hout_b⟩
  let ed' : {e : E // ¬ (∃ p ∈ A, ∃ q ∈ A, M.ends e = s(p, q))} := ⟨ed, hnot_int_of_cross ed hout_d⟩
  have hαβ : c' ex' ≠ c' eb' := cut_colors_distinct M A hcut c' hc' ex' eb' hout_x hout_b hne_eb_ex.symm
  have hαγ : c' ex' ≠ c' ed' := cut_colors_distinct M A hcut c' hc' ex' ed' hout_x hout_d hne_ed_ex.symm
  have hβγ : c' eb' ≠ c' ed' := cut_colors_distinct M A hcut c' hc' eb' ed' hout_b hout_d hne_eb_ed
  let α : Fin 3 := c' ex'; let β : Fin 3 := c' eb'; let γ : Fin 3 := c' ed'
  -- Internal colors: x-a:β, x-c:γ, a-b:γ, a-d:α, b-c:α, c-d:β
  let c_col : E → Fin 3 := fun e =>
    if e = eax then β
    else if e = ecx then γ
    else if e = eab then γ
    else if e = eda then α
    else if e = ebc then α
    else if e = ecd then β
    else if h : ¬ (∃ p ∈ A, ∃ q ∈ A, M.ends e = s(p, q)) then c' ⟨e, h⟩ else 0
  have hne_pair : ∀ e ∈ ({ex, eb, ed} : Finset E),
      e ≠ eax ∧ e ≠ ecx ∧ e ≠ eab ∧ e ≠ eda ∧ e ≠ ebc ∧ e ≠ ecd := by
    intro e he
    have hcr : Crosses A (M.ends e) := by
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have hni := hnot_int_of_cross e hcr
    exact ⟨fun h => hni ⟨a, by simp [A], x, by simp [A], h ▸ heax⟩,
           fun h => hni ⟨c, by simp [A], x, by simp [A], h ▸ hecx⟩,
           fun h => hni ⟨a, by simp [A], b, by simp [A], h ▸ heab⟩,
           fun h => hni ⟨d, by simp [A], a, by simp [A], h ▸ heda⟩,
           fun h => hni ⟨b, by simp [A], c, by simp [A], h ▸ hebc⟩,
           fun h => hni ⟨c, by simp [A], d, by simp [A], h ▸ hecd⟩⟩
  have hcex : c_col ex = α := by
    have ⟨h1, h2, h3, h4, h5, h6⟩ := hne_pair ex (by simp)
    simp only [c_col, h1, h2, h3, h4, h5, h6, ↓reduceIte, hnot_int_of_cross ex hout_x, ↓reduceDIte]; rfl
  have hceb : c_col eb = β := by
    have ⟨h1, h2, h3, h4, h5, h6⟩ := hne_pair eb (by simp)
    simp only [c_col, h1, h2, h3, h4, h5, h6, ↓reduceIte, hnot_int_of_cross eb hout_b, ↓reduceDIte]; rfl
  have hced : c_col ed = γ := by
    have ⟨h1, h2, h3, h4, h5, h6⟩ := hne_pair ed (by simp)
    simp only [c_col, h1, h2, h3, h4, h5, h6, ↓reduceIte, hnot_int_of_cross ed hout_d, ↓reduceDIte]; rfl
  have hceax : c_col eax = β := by simp [c_col]
  have hcecx : c_col ecx = γ := by simp [c_col, hne_ax_cx.symm]
  have hceab : c_col eab = γ := by
    have h1 : eab ≠ ecx := he_ne heab hecx (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hac h; exact hbc_ne h])
    simp [c_col, hne_ab_ax, h1]
  have hceda : c_col eda = α := by
    have h1 : eda ≠ ecx := he_ne heda hecx (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hcd_ne h.symm; exact hxd h.symm])
    simp [c_col, hne_da_ax, h1, hne_ab_da.symm]
  have hcebc : c_col ebc = α := by
    have h1 : ebc ≠ eax := he_ne hebc heax (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hab_ne h.symm; exact hxb h.symm])
    have h2 : ebc ≠ eda := he_ne hebc heda (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hbd h; exact hab_ne h.symm])
    simp [c_col, h1, hne_bc_cx, hne_ab_bc.symm, h2]
  have hcecd : c_col ecd = β := by
    have h1 : ecd ≠ eax := he_ne hecd heax (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hac h.symm; exact hxc h.symm])
    have h2 : ecd ≠ eab := he_ne hecd heab (by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hac h.symm; exact hbc_ne h.symm])
    simp [c_col, h1, hne_cd_cx, h2, hne_cd_da, hne_bc_cd.symm]
  refine ⟨c_col, ?_⟩
  intro z e1 he1 e2 he2 hne
  by_cases hza : z = a
  · rw [hza, hinc_a] at he1 he2; simp only [mem_insert, mem_singleton] at he1 he2
    rcases he1 with he1 | he1 | he1 <;> rcases he2 with he2 | he2 | he2
    · exact absurd (he1.trans he2.symm) hne
    · rw [he1, he2, hceab, hceda]; exact hαβ.symm |> fun _ => hαγ.symm
    · rw [he1, he2, hceab, hceax]; exact hβγ.symm
    · rw [he1, he2, hceda, hceab]; exact hαγ
    · exact absurd (he1.trans he2.symm) hne
    · rw [he1, he2, hceda, hceax]; exact hαβ
    · rw [he1, he2, hceax, hceab]; exact hβγ
    · rw [he1, he2, hceax, hceda]; exact hαβ.symm
    · exact absurd (he1.trans he2.symm) hne
  by_cases hzb : z = b
  · rw [hzb, hinc_b] at he1 he2; simp only [mem_insert, mem_singleton] at he1 he2
    rcases he1 with he1 | he1 | he1 <;> rcases he2 with he2 | he2 | he2
    · exact absurd (he1.trans he2.symm) hne
    · rw [he1, he2, hceab, hcebc]; exact hαγ.symm
    · rw [he1, he2, hceab, hceb]; exact hβγ.symm
    · rw [he1, he2, hcebc, hceab]; exact hαγ
    · exact absurd (he1.trans he2.symm) hne
    · rw [he1, he2, hcebc, hceb]; exact hαβ
    · rw [he1, he2, hceb, hceab]; exact hβγ
    · rw [he1, he2, hceb, hcebc]; exact hαβ.symm
    · exact absurd (he1.trans he2.symm) hne
  by_cases hzc : z = c
  · rw [hzc, hinc_c] at he1 he2; simp only [mem_insert, mem_singleton] at he1 he2
    rcases he1 with he1 | he1 | he1 <;> rcases he2 with he2 | he2 | he2
    · exact absurd (he1.trans he2.symm) hne
    · rw [he1, he2, hcebc, hcecd]; exact hαβ
    · rw [he1, he2, hcebc, hcecx]; exact hαγ
    · rw [he1, he2, hcecd, hcebc]; exact hαβ.symm
    · exact absurd (he1.trans he2.symm) hne
    · rw [he1, he2, hcecd, hcecx]; exact hβγ
    · rw [he1, he2, hcecx, hcebc]; exact hαγ.symm
    · rw [he1, he2, hcecx, hcecd]; exact hβγ.symm
    · exact absurd (he1.trans he2.symm) hne
  by_cases hzd : z = d
  · rw [hzd, hinc_d] at he1 he2; simp only [mem_insert, mem_singleton] at he1 he2
    rcases he1 with he1 | he1 | he1 <;> rcases he2 with he2 | he2 | he2
    · exact absurd (he1.trans he2.symm) hne
    · rw [he1, he2, hcecd, hceda]; exact hαβ.symm
    · rw [he1, he2, hcecd, hced]; exact hβγ
    · rw [he1, he2, hceda, hcecd]; exact hαβ
    · exact absurd (he1.trans he2.symm) hne
    · rw [he1, he2, hceda, hced]; exact hαγ
    · rw [he1, he2, hced, hcecd]; exact hβγ.symm
    · rw [he1, he2, hced, hceda]; exact hαγ.symm
    · exact absurd (he1.trans he2.symm) hne
  by_cases hzx : z = x
  · rw [hzx, hinc_x] at he1 he2; simp only [mem_insert, mem_singleton] at he1 he2
    rcases he1 with he1 | he1 | he1 <;> rcases he2 with he2 | he2 | he2
    · exact absurd (he1.trans he2.symm) hne
    · rw [he1, he2, hceax, hcecx]; exact hβγ
    · rw [he1, he2, hceax, hcex]; exact hαβ.symm
    · rw [he1, he2, hcecx, hceax]; exact hβγ.symm
    · exact absurd (he1.trans he2.symm) hne
    · rw [he1, he2, hcecx, hcex]; exact hαγ.symm
    · rw [he1, he2, hcex, hceax]; exact hαβ
    · rw [he1, he2, hcex, hcecx]; exact hαγ
    · exact absurd (he1.trans he2.symm) hne
  · have hzA : z ∉ A := by simp [A, hza, hzb, hzc, hzd, hzx]
    have hnot_int_z : ∀ e, z ∈ M.ends e → ¬ (∃ p ∈ A, ∃ q ∈ A, M.ends e = s(p, q)) := by
      rintro e hm ⟨p, hp, q, hq, hpq⟩; rw [hpq, Sym2.mem_iff] at hm
      rcases hm with rfl | rfl <;> exact hzA (by assumption)
    have hnot_6 : ∀ e, z ∈ M.ends e → e ≠ eax ∧ e ≠ ecx ∧ e ≠ eab ∧ e ≠ eda ∧ e ≠ ebc ∧ e ≠ ecd := by
      intro e hm; have hni := hnot_int_z e hm
      exact ⟨fun h => hni ⟨a, by simp [A], x, by simp [A], h ▸ heax⟩,
             fun h => hni ⟨c, by simp [A], x, by simp [A], h ▸ hecx⟩,
             fun h => hni ⟨a, by simp [A], b, by simp [A], h ▸ heab⟩,
             fun h => hni ⟨d, by simp [A], a, by simp [A], h ▸ heda⟩,
             fun h => hni ⟨b, by simp [A], c, by simp [A], h ▸ hebc⟩,
             fun h => hni ⟨c, by simp [A], d, by simp [A], h ▸ hecd⟩⟩
    have hm1 := (mem_filter.mp he1).2; have hm2 := (mem_filter.mp he2).2
    have hni1 := hnot_int_z e1 hm1; have hni2 := hnot_int_z e2 hm2
    have ⟨a1, a2, a3, a4, a5, a6⟩ := hnot_6 e1 hm1
    have ⟨b1, b2, b3, b4, b5, b6⟩ := hnot_6 e2 hm2
    simp only [c_col, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, hni1, hni2, ↓reduceIte, ↓reduceDIte]
    apply hc' (Sum.inl ⟨z, hzA⟩) ⟨e1, hni1⟩ _ ⟨e2, hni2⟩ _ (fun h => hne (congrArg Subtype.val h))
    · simp only [incEdges, mem_filter, mem_univ, true_and, contract3Cut_ends]
      exact Sym2.mem_map.mpr ⟨z, hm1, by simp [hzA]⟩
    · simp only [incEdges, mem_filter, mem_univ, true_and, contract3Cut_ends]
      exact Sym2.mem_map.mpr ⟨z, hm2, by simp [hzA]⟩

/-- Helper: color a simple 10-vertex cubic graph with a 4-cycle whose 4 external neighbors
are distinct and whose remaining 2 vertices `u, v` are adjacent (covers 1a, 1b, 1c uniformly!). -/
lemma color_c4_adj_uv {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (M : CubicMulti W E) (hcard : Fintype.card W = 10)
    (hnodbl : ∀ e₁ e₂ : E, M.ends e₁ = M.ends e₂ → e₁ = e₂)
    (htf : ∀ p q r, (multiToSimple M).Adj p q → (multiToSimple M).Adj q r → ¬ (multiToSimple M).Adj p r)
    (a b c d a' b' c' d' u v : W)
    (hdist : ({a, b, c, d, a', b', c', d', u, v} : Finset W).card = 10)
    (hab : (multiToSimple M).Adj a b) (hbc : (multiToSimple M).Adj b c)
    (hcd : (multiToSimple M).Adj c d) (hda : (multiToSimple M).Adj d a)
    (haa' : (multiToSimple M).Adj a a') (hbb' : (multiToSimple M).Adj b b')
    (hcc' : (multiToSimple M).Adj c c') (hdd' : (multiToSimple M).Adj d d')
    (huv : (multiToSimple M).Adj u v) :
    HasThreeEdgeColoring M.ends := by
  classical
  let G := multiToSimple M
  have ⟨hreg, hcol⟩ := simple_of_no_double M hnodbl
  let Q : Finset W := {a', b', c', d'}
  let C4 : Finset W := {a, b, c, d}
  have huniv : ({a, b, c, d, a', b', c', d', u, v} : Finset W) = univ :=
    eq_univ_of_card _ (by rw [hdist, hcard])
  -- Extract pairwise distinctness from card = 10
  let lst : List W := [a, b, c, d, a', b', c', d', u, v]
  have hnodup : lst.Nodup := by
    have hlen : lst.toFinset.card = lst.length := by
      have : lst.toFinset = {a, b, c, d, a', b', c', d', u, v} := by
        ext z; simp [lst]
      rw [this, hdist]; rfl
    exact nodup_of_toFinset_card hlen
  have hpair_ne : ∀ {i j : Fin 10}, i ≠ j → lst[i.val]'(by simp [lst]) ≠ lst[j.val]'(by simp [lst]) := by
    intro i j hij heq
    exact hij (Fin.ext (hnodup.getElem_inj_iff.mp heq))
  have hmk_n : ∀ {p x1 x2 x3 : W}, G.Adj p x1 → G.Adj p x2 → G.Adj p x3 →
      x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → G.neighborFinset p = {x1, x2, x3} := by
    intro p x1 x2 x3 h1 h2 h3 n12 n13 n23
    apply Eq.symm; apply eq_of_subset_of_card_le
    · intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with ht | ht | ht <;> rw [ht] <;> simp [mem_neighborFinset, h1, h2, h3]
    · rw [card_insert_of_notMem (by simp [n12, n13]), card_pair n23, card_neighborFinset_eq_degree, hreg p]
  have ha_n : G.neighborFinset a = {b, d, a'} :=
    hmk_n hab hda.symm haa' (hpair_ne (i := 1) (j := 3) (by decide)) (hpair_ne (i := 1) (j := 4) (by decide)) (hpair_ne (i := 3) (j := 4) (by decide))
  have hb_n : G.neighborFinset b = {a, c, b'} :=
    hmk_n hab.symm hbc hbb' (hpair_ne (i := 0) (j := 2) (by decide)) (hpair_ne (i := 0) (j := 5) (by decide)) (hpair_ne (i := 2) (j := 5) (by decide))
  have hc_n : G.neighborFinset c = {b, d, c'} :=
    hmk_n hbc.symm hcd hcc' (hpair_ne (i := 1) (j := 3) (by decide)) (hpair_ne (i := 1) (j := 6) (by decide)) (hpair_ne (i := 3) (j := 6) (by decide))
  have hd_n : G.neighborFinset d = {a, c, d'} :=
    hmk_n hda hcd.symm hdd' (hpair_ne (i := 0) (j := 2) (by decide)) (hpair_ne (i := 0) (j := 7) (by decide)) (hpair_ne (i := 2) (j := 7) (by decide))
  -- u and v each have 2 neighbors in Q, disjoint (triangle-free!), so Q = {p1, p2, q1, q2}
  have hnot_C4 : ∀ w, w = u ∨ w = v → ∀ z ∈ C4, ¬ G.Adj w z := by
    intro w hw z hz hadj
    have hzc : z = a ∨ z = b ∨ z = c ∨ z = d := by simpa [C4] using hz
    rcases hzc with hza | hzb | hzc | hzd
    · rw [hza] at hadj
      have hm : w ∈ ({b, d, a'} : Finset W) := ha_n ▸ (mem_neighborFinset G a w).mpr hadj.symm
      rcases hw with hw | hw <;> rw [hw] at hm <;> simp only [mem_insert, mem_singleton] at hm <;>
        rcases hm with h | h | h <;> first
          | exact hpair_ne (i := 8) (j := 1) (by decide) h | exact hpair_ne (i := 8) (j := 3) (by decide) h | exact hpair_ne (i := 8) (j := 4) (by decide) h
          | exact hpair_ne (i := 9) (j := 1) (by decide) h | exact hpair_ne (i := 9) (j := 3) (by decide) h | exact hpair_ne (i := 9) (j := 4) (by decide) h
    · rw [hzb] at hadj
      have hm : w ∈ ({a, c, b'} : Finset W) := hb_n ▸ (mem_neighborFinset G b w).mpr hadj.symm
      rcases hw with hw | hw <;> rw [hw] at hm <;> simp only [mem_insert, mem_singleton] at hm <;>
        rcases hm with h | h | h <;> first
          | exact hpair_ne (i := 8) (j := 0) (by decide) h | exact hpair_ne (i := 8) (j := 2) (by decide) h | exact hpair_ne (i := 8) (j := 5) (by decide) h
          | exact hpair_ne (i := 9) (j := 0) (by decide) h | exact hpair_ne (i := 9) (j := 2) (by decide) h | exact hpair_ne (i := 9) (j := 5) (by decide) h
    · rw [hzc] at hadj
      have hm : w ∈ ({b, d, c'} : Finset W) := hc_n ▸ (mem_neighborFinset G c w).mpr hadj.symm
      rcases hw with hw | hw <;> rw [hw] at hm <;> simp only [mem_insert, mem_singleton] at hm <;>
        rcases hm with h | h | h <;> first
          | exact hpair_ne (i := 8) (j := 1) (by decide) h | exact hpair_ne (i := 8) (j := 3) (by decide) h | exact hpair_ne (i := 8) (j := 6) (by decide) h
          | exact hpair_ne (i := 9) (j := 1) (by decide) h | exact hpair_ne (i := 9) (j := 3) (by decide) h | exact hpair_ne (i := 9) (j := 6) (by decide) h
    · rw [hzd] at hadj
      have hm : w ∈ ({a, c, d'} : Finset W) := hd_n ▸ (mem_neighborFinset G d w).mpr hadj.symm
      rcases hw with hw | hw <;> rw [hw] at hm <;> simp only [mem_insert, mem_singleton] at hm <;>
        rcases hm with h | h | h <;> first
          | exact hpair_ne (i := 8) (j := 0) (by decide) h | exact hpair_ne (i := 8) (j := 2) (by decide) h | exact hpair_ne (i := 8) (j := 7) (by decide) h
          | exact hpair_ne (i := 9) (j := 0) (by decide) h | exact hpair_ne (i := 9) (j := 2) (by decide) h | exact hpair_ne (i := 9) (j := 7) (by decide) h
  obtain ⟨p1, p2, hp12, hp1v, hp2v, hup1, hup2, hu_n⟩ := two_other_nbrs G hreg huv.symm
  obtain ⟨q1, q2, hq12, hq1u, hq2u, hvq1, hvq2, hv_n⟩ := two_other_nbrs G hreg huv
  have hmemQ : ∀ z, z ∈ Q ↔ z = a' ∨ z = b' ∨ z = c' ∨ z = d' := by intro z; simp [Q]
  have hinQ : ∀ w, (w = u ∨ w = v) → ∀ z, G.Adj w z → z ≠ u → z ≠ v → z ∈ Q := by
    intro w hw z hadj hzu hzv
    have hz_all : z ∈ ({a, b, c, d, a', b', c', d', u, v} : Finset W) := huniv ▸ mem_univ z
    simp only [mem_insert, mem_singleton] at hz_all
    rcases hz_all with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · rw [hz] at hadj; exact absurd hadj (hnot_C4 w hw a (by simp [C4]))
    · rw [hz] at hadj; exact absurd hadj (hnot_C4 w hw b (by simp [C4]))
    · rw [hz] at hadj; exact absurd hadj (hnot_C4 w hw c (by simp [C4]))
    · rw [hz] at hadj; exact absurd hadj (hnot_C4 w hw d (by simp [C4]))
    · simp [Q, hz]
    · simp [Q, hz]
    · simp [Q, hz]
    · simp [Q, hz]
    · exact absurd hz hzu
    · exact absurd hz hzv
  have hp1Q : p1 ∈ Q := hinQ u (Or.inl rfl) p1 hup1 hup1.ne.symm hp1v
  have hp2Q : p2 ∈ Q := hinQ u (Or.inl rfl) p2 hup2 hup2.ne.symm hp2v
  have hq1Q : q1 ∈ Q := hinQ v (Or.inr rfl) q1 hvq1 hq1u hvq1.ne.symm
  have hq2Q : q2 ∈ Q := hinQ v (Or.inr rfl) q2 hvq2 hq2u hvq2.ne.symm
  have hdisj : ∀ p, (p = p1 ∨ p = p2) → ∀ q, (q = q1 ∨ q = q2) → p ≠ q := by
    intro p hp q hq hEq; subst hEq
    have h1 : G.Adj u p := by rcases hp with rfl | rfl <;> assumption
    have h2 : G.Adj v p := by rcases hq with rfl | rfl <;> assumption
    exact htf u v p huv h2 h1
  have hp1q1 : p1 ≠ q1 := hdisj p1 (Or.inl rfl) q1 (Or.inl rfl)
  have hp1q2 : p1 ≠ q2 := hdisj p1 (Or.inl rfl) q2 (Or.inr rfl)
  have hp2q1 : p2 ≠ q1 := hdisj p2 (Or.inr rfl) q1 (Or.inl rfl)
  have hp2q2 : p2 ≠ q2 := hdisj p2 (Or.inr rfl) q2 (Or.inr rfl)
  have hQcard : Q.card = 4 := by
    change ({a', b', c', d'} : Finset W).card = 4
    have h45 : a' ≠ b' := hpair_ne (i := 4) (j := 5) (by decide)
    have h46 : a' ≠ c' := hpair_ne (i := 4) (j := 6) (by decide)
    have h47 : a' ≠ d' := hpair_ne (i := 4) (j := 7) (by decide)
    have h56 : b' ≠ c' := hpair_ne (i := 5) (j := 6) (by decide)
    have h57 : b' ≠ d' := hpair_ne (i := 5) (j := 7) (by decide)
    have h67 : c' ≠ d' := hpair_ne (i := 6) (j := 7) (by decide)
    rw [card_insert_of_notMem (by simp [h45, h46, h47]),
        card_insert_of_notMem (by simp [h56, h57]),
        card_pair h67]
  have hQeq : Q = {p1, p2, q1, q2} := by
    apply Eq.symm; apply eq_of_subset_of_card_le
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    · rw [hQcard, card_insert_of_notMem (by simp [hp12, hp1q1, hp1q2]),
          card_insert_of_notMem (by simp [hp2q1, hp2q2]),
          card_pair hq12]
  -- p1 has 3 neighbors: u, its unique C4-neighbor, and 1 neighbor in {q1, q2} (cannot be p2 by triangle-free!).
  have huniq_c4 : ∀ z ∈ Q, ∃! w, w ∈ C4 ∧ G.Adj z w := by
    intro z hz
    simp only [Q, mem_insert, mem_singleton] at hz
    have hc4_of : ∀ w₀, w₀ ∈ C4 → G.Adj z w₀ → ∃! w, w ∈ C4 ∧ G.Adj z w := by
      intro w₀ hw₀ ha₀; refine ⟨w₀, ⟨hw₀, ha₀⟩, ?_⟩
      rintro w₁ ⟨hw₁, ha₁⟩; by_contra hne
      -- Two distinct vertices of C4 share z => either adjacent (triangle!) or opposite (wait: we proved C4 neighbors of a,b,c,d are {a',b',c',d'} distinct!).
      have hbad : ∀ x ∈ C4, ∀ y ∈ Q, G.Adj x y → (x = a ∧ y = a') ∨ (x = b ∧ y = b') ∨ (x = c ∧ y = c') ∨ (x = d ∧ y = d') := by
        intro x hx y hy hxy
        simp only [C4, mem_insert, mem_singleton] at hx
        rcases hx with hx | hx | hx | hx
        · rw [hx] at hxy
          have : y ∈ ({b, d, a'} : Finset W) := ha_n ▸ (mem_neighborFinset G a y).mpr hxy
          simp only [mem_insert, mem_singleton] at this
          rcases this with hyb | hyd | hya'
          · exfalso; rw [hyb] at hy; simp only [Q, mem_insert, mem_singleton] at hy; rcases hy with h | h | h | h <;>
              first | exact hpair_ne (i := 1) (j := 4) (by decide) h | exact hpair_ne (i := 1) (j := 5) (by decide) h
                    | exact hpair_ne (i := 1) (j := 6) (by decide) h | exact hpair_ne (i := 1) (j := 7) (by decide) h
          · exfalso; rw [hyd] at hy; simp only [Q, mem_insert, mem_singleton] at hy; rcases hy with h | h | h | h <;>
              first | exact hpair_ne (i := 3) (j := 4) (by decide) h | exact hpair_ne (i := 3) (j := 5) (by decide) h
                    | exact hpair_ne (i := 3) (j := 6) (by decide) h | exact hpair_ne (i := 3) (j := 7) (by decide) h
          · exact Or.inl ⟨hx, hya'⟩
        · rw [hx] at hxy
          have : y ∈ ({a, c, b'} : Finset W) := hb_n ▸ (mem_neighborFinset G b y).mpr hxy
          simp only [mem_insert, mem_singleton] at this
          rcases this with hya | hyc | hyb'
          · exfalso; rw [hya] at hy; simp only [Q, mem_insert, mem_singleton] at hy; rcases hy with h | h | h | h <;>
              first | exact hpair_ne (i := 0) (j := 4) (by decide) h | exact hpair_ne (i := 0) (j := 5) (by decide) h
                    | exact hpair_ne (i := 0) (j := 6) (by decide) h | exact hpair_ne (i := 0) (j := 7) (by decide) h
          · exfalso; rw [hyc] at hy; simp only [Q, mem_insert, mem_singleton] at hy; rcases hy with h | h | h | h <;>
              first | exact hpair_ne (i := 2) (j := 4) (by decide) h | exact hpair_ne (i := 2) (j := 5) (by decide) h
                    | exact hpair_ne (i := 2) (j := 6) (by decide) h | exact hpair_ne (i := 2) (j := 7) (by decide) h
          · exact Or.inr (Or.inl ⟨hx, hyb'⟩)
        · rw [hx] at hxy
          have : y ∈ ({b, d, c'} : Finset W) := hc_n ▸ (mem_neighborFinset G c y).mpr hxy
          simp only [mem_insert, mem_singleton] at this
          rcases this with hyb | hyd | hyc'
          · exfalso; rw [hyb] at hy; simp only [Q, mem_insert, mem_singleton] at hy; rcases hy with h | h | h | h <;>
              first | exact hpair_ne (i := 1) (j := 4) (by decide) h | exact hpair_ne (i := 1) (j := 5) (by decide) h
                    | exact hpair_ne (i := 1) (j := 6) (by decide) h | exact hpair_ne (i := 1) (j := 7) (by decide) h
          · exfalso; rw [hyd] at hy; simp only [Q, mem_insert, mem_singleton] at hy; rcases hy with h | h | h | h <;>
              first | exact hpair_ne (i := 3) (j := 4) (by decide) h | exact hpair_ne (i := 3) (j := 5) (by decide) h
                    | exact hpair_ne (i := 3) (j := 6) (by decide) h | exact hpair_ne (i := 3) (j := 7) (by decide) h
          · exact Or.inr (Or.inr (Or.inl ⟨hx, hyc'⟩))
        · rw [hx] at hxy
          have : y ∈ ({a, c, d'} : Finset W) := hd_n ▸ (mem_neighborFinset G d y).mpr hxy
          simp only [mem_insert, mem_singleton] at this
          rcases this with hya | hyc | hyd'
          · exfalso; rw [hya] at hy; simp only [Q, mem_insert, mem_singleton] at hy; rcases hy with h | h | h | h <;>
              first | exact hpair_ne (i := 0) (j := 4) (by decide) h | exact hpair_ne (i := 0) (j := 5) (by decide) h
                    | exact hpair_ne (i := 0) (j := 6) (by decide) h | exact hpair_ne (i := 0) (j := 7) (by decide) h
          · exfalso; rw [hyc] at hy; simp only [Q, mem_insert, mem_singleton] at hy; rcases hy with h | h | h | h <;>
              first | exact hpair_ne (i := 2) (j := 4) (by decide) h | exact hpair_ne (i := 2) (j := 5) (by decide) h
                    | exact hpair_ne (i := 2) (j := 6) (by decide) h | exact hpair_ne (i := 2) (j := 7) (by decide) h
          · exact Or.inr (Or.inr (Or.inr ⟨hx, hyd'⟩))
      have hzQ : z ∈ Q := by simp [Q, hz]
      have h0 := hbad w₀ hw₀ z hzQ ha₀.symm
      have h1 := hbad w₁ hw₁ z hzQ ha₁.symm
      rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h1 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        first
          | exact hne rfl
          | exact hpair_ne (i := 4) (j := 5) (by decide) h | exact hpair_ne (i := 4) (j := 6) (by decide) h | exact hpair_ne (i := 4) (j := 7) (by decide) h
          | exact hpair_ne (i := 5) (j := 4) (by decide) h | exact hpair_ne (i := 5) (j := 6) (by decide) h | exact hpair_ne (i := 5) (j := 7) (by decide) h
          | exact hpair_ne (i := 6) (j := 4) (by decide) h | exact hpair_ne (i := 6) (j := 5) (by decide) h | exact hpair_ne (i := 6) (j := 7) (by decide) h
          | exact hpair_ne (i := 7) (j := 4) (by decide) h | exact hpair_ne (i := 7) (j := 5) (by decide) h | exact hpair_ne (i := 7) (j := 6) (by decide) h
    rcases hz with rfl | rfl | rfl | rfl
    · exact hc4_of a (by simp [C4]) haa'.symm
    · exact hc4_of b (by simp [C4]) hbb'.symm
    · exact hc4_of c (by simp [C4]) hcc'.symm
    · exact hc4_of d (by simp [C4]) hdd'.symm
  -- p1's unique neighbor in Q is either q1 or q2 (cannot be p2 by triangle-free!).
  have hQ_match : (G.Adj p1 q1 ∧ G.Adj p2 q2) ∨ (G.Adj p1 q2 ∧ G.Adj p2 q1) := by
    have hdeg_Q : ∀ z ∈ Q, (G.neighborFinset z ∩ Q).card = 1 := by
      intro z hz
      obtain ⟨w₀, ⟨hw₀C, ha₀⟩, huniq⟩ := huniq_c4 z hz
      have hu_or_v : ∃ r, (r = u ∨ r = v) ∧ G.Adj z r := by
        rw [hQeq] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨u, Or.inl rfl, hup1.symm⟩
        · exact ⟨u, Or.inl rfl, hup2.symm⟩
        · exact ⟨v, Or.inr rfl, hvq1.symm⟩
        · exact ⟨v, Or.inr rfl, hvq2.symm⟩
      obtain ⟨r, hr, hzr⟩ := hu_or_v
      have hwr : w₀ ≠ r := fun h => by
        subst h; rcases hr with rfl | rfl <;> simp only [C4, mem_insert, mem_singleton] at hw₀C <;>
          rcases hw₀C with hh | hh | hh | hh <;> first
            | exact hpair_ne (i := 8) (j := 0) (by decide) hh | exact hpair_ne (i := 8) (j := 1) (by decide) hh
            | exact hpair_ne (i := 8) (j := 2) (by decide) hh | exact hpair_ne (i := 8) (j := 3) (by decide) hh
            | exact hpair_ne (i := 9) (j := 0) (by decide) hh | exact hpair_ne (i := 9) (j := 1) (by decide) hh
            | exact hpair_ne (i := 9) (j := 2) (by decide) hh | exact hpair_ne (i := 9) (j := 3) (by decide) hh
      have hcard1 : (G.neighborFinset z \ {w₀, r}).card = 1 := by
        rw [card_sdiff_of_subset (by intro t ht; rcases mem_insert.mp ht with h | h <;> [exact h ▸ (mem_neighborFinset G z w₀).mpr ha₀; exact (mem_singleton.mp h) ▸ (mem_neighborFinset G z r).mpr hzr]),
            card_neighborFinset_eq_degree, hreg z, card_pair hwr]
      have heq : G.neighborFinset z ∩ Q = G.neighborFinset z \ {w₀, r} := by
        ext t; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton, not_or]
        constructor
        · rintro ⟨ht, htQ⟩; refine ⟨ht, ?_, ?_⟩
          · rintro rfl; simp only [Q, C4, mem_insert, mem_singleton] at htQ hw₀C
            rcases hw₀C with rfl | rfl | rfl | rfl <;> rcases htQ with hh | hh | hh | hh <;> first
              | exact hpair_ne (i := 0) (j := 4) (by decide) hh | exact hpair_ne (i := 0) (j := 5) (by decide) hh | exact hpair_ne (i := 0) (j := 6) (by decide) hh | exact hpair_ne (i := 0) (j := 7) (by decide) hh
              | exact hpair_ne (i := 1) (j := 4) (by decide) hh | exact hpair_ne (i := 1) (j := 5) (by decide) hh | exact hpair_ne (i := 1) (j := 6) (by decide) hh | exact hpair_ne (i := 1) (j := 7) (by decide) hh
              | exact hpair_ne (i := 2) (j := 4) (by decide) hh | exact hpair_ne (i := 2) (j := 5) (by decide) hh | exact hpair_ne (i := 2) (j := 6) (by decide) hh | exact hpair_ne (i := 2) (j := 7) (by decide) hh
              | exact hpair_ne (i := 3) (j := 4) (by decide) hh | exact hpair_ne (i := 3) (j := 5) (by decide) hh | exact hpair_ne (i := 3) (j := 6) (by decide) hh | exact hpair_ne (i := 3) (j := 7) (by decide) hh
          · rintro rfl; rcases hr with rfl | rfl <;> simp only [Q, mem_insert, mem_singleton] at htQ <;>
              rcases htQ with hh | hh | hh | hh <;> first
                | exact hpair_ne (i := 8) (j := 4) (by decide) hh | exact hpair_ne (i := 8) (j := 5) (by decide) hh | exact hpair_ne (i := 8) (j := 6) (by decide) hh | exact hpair_ne (i := 8) (j := 7) (by decide) hh
                | exact hpair_ne (i := 9) (j := 4) (by decide) hh | exact hpair_ne (i := 9) (j := 5) (by decide) hh | exact hpair_ne (i := 9) (j := 6) (by decide) hh | exact hpair_ne (i := 9) (j := 7) (by decide) hh
        · rintro ⟨ht, htw, htr⟩; refine ⟨ht, ?_⟩
          have : t ∈ ({a, b, c, d, a', b', c', d', u, v} : Finset W) := huniv ▸ mem_univ t
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h | h | h | h | h | h | h | h
          · exact absurd (huniq a ⟨by simp [C4], (mem_neighborFinset G z a).mp (h ▸ ht)⟩) (h ▸ htw)
          · exact absurd (huniq b ⟨by simp [C4], (mem_neighborFinset G z b).mp (h ▸ ht)⟩) (h ▸ htw)
          · exact absurd (huniq c ⟨by simp [C4], (mem_neighborFinset G z c).mp (h ▸ ht)⟩) (h ▸ htw)
          · exact absurd (huniq d ⟨by simp [C4], (mem_neighborFinset G z d).mp (h ▸ ht)⟩) (h ▸ htw)
          · rw [h]; simp [Q]
          · rw [h]; simp [Q]
          · rw [h]; simp [Q]
          · rw [h]; simp [Q]
          · rw [h] at ht htr
            rcases hr with hr | hr
            · exact absurd hr.symm htr
            · exfalso; exact htf z u v ((mem_neighborFinset G z u).mp ht) huv (hr ▸ hzr)
          · rw [h] at ht htr
            rcases hr with hr | hr
            · exfalso; exact htf z v u ((mem_neighborFinset G z v).mp ht) huv.symm (hr ▸ hzr)
            · exact absurd hr.symm htr
      rw [heq, hcard1]
    obtain ⟨t1, ht1⟩ := card_eq_one.mp (hdeg_Q p1 hp1Q)
    have ⟨ht1a, ht1Q⟩ := mem_inter.mp (ht1 ▸ mem_singleton_self t1)
    have hp1t1 : G.Adj p1 t1 := (mem_neighborFinset G p1 t1).mp ht1a
    have ht1_q : t1 = q1 ∨ t1 = q2 := by
      rw [hQeq] at ht1Q; simp only [mem_insert, mem_singleton] at ht1Q
      rcases ht1Q with h | h | h | h
      · rw [h] at hp1t1; exact absurd rfl hp1t1.ne
      · rw [h] at hp1t1; exact absurd hp1t1 (htf p1 u p2 hup1.symm hup2)
      · exact Or.inl h
      · exact Or.inr h
    rcases ht1_q with ht1q | ht1q
    · rw [ht1q] at hp1t1; left; refine ⟨hp1t1, ?_⟩
      obtain ⟨t2, ht2⟩ := card_eq_one.mp (hdeg_Q p2 hp2Q)
      have ⟨ht2a, ht2Q⟩ := mem_inter.mp (ht2 ▸ mem_singleton_self t2)
      have hp2t2 : G.Adj p2 t2 := (mem_neighborFinset G p2 t2).mp ht2a
      rw [hQeq] at ht2Q; simp only [mem_insert, mem_singleton] at ht2Q
      rcases ht2Q with h | h | h | h
      · rw [h] at hp2t2; exact absurd hp2t2.symm (htf p1 u p2 hup1.symm hup2)
      · rw [h] at hp2t2; exact absurd rfl hp2t2.ne
      · exfalso; rw [h] at hp2t2
        have h1m : p2 ∈ G.neighborFinset q1 ∩ Q := mem_inter.mpr ⟨(mem_neighborFinset G q1 p2).mpr hp2t2.symm, hp2Q⟩
        have h2m : p1 ∈ G.neighborFinset q1 ∩ Q := mem_inter.mpr ⟨(mem_neighborFinset G q1 p1).mpr hp1t1.symm, hp1Q⟩
        have hc := hdeg_Q q1 hq1Q
        have hle := card_le_card (show ({p1, p2} : Finset W) ⊆ G.neighborFinset q1 ∩ Q by intro z hz; rcases mem_insert.mp hz with hz' | hz' <;> [exact hz' ▸ h2m; exact (mem_singleton.mp hz') ▸ h1m])
        rw [card_pair hp12, hc] at hle; omega
      · rw [h] at hp2t2; exact hp2t2
    · rw [ht1q] at hp1t1; right; refine ⟨hp1t1, ?_⟩
      obtain ⟨t2, ht2⟩ := card_eq_one.mp (hdeg_Q p2 hp2Q)
      have ⟨ht2a, ht2Q⟩ := mem_inter.mp (ht2 ▸ mem_singleton_self t2)
      have hp2t2 : G.Adj p2 t2 := (mem_neighborFinset G p2 t2).mp ht2a
      rw [hQeq] at ht2Q; simp only [mem_insert, mem_singleton] at ht2Q
      rcases ht2Q with h | h | h | h
      · rw [h] at hp2t2; exact absurd hp2t2.symm (htf p1 u p2 hup1.symm hup2)
      · rw [h] at hp2t2; exact absurd rfl hp2t2.ne
      · rw [h] at hp2t2; exact hp2t2
      · exfalso; rw [h] at hp2t2
        have h1m : p2 ∈ G.neighborFinset q2 ∩ Q := mem_inter.mpr ⟨(mem_neighborFinset G q2 p2).mpr hp2t2.symm, hp2Q⟩
        have h2m : p1 ∈ G.neighborFinset q2 ∩ Q := mem_inter.mpr ⟨(mem_neighborFinset G q2 p1).mpr hp1t1.symm, hp1Q⟩
        have hc := hdeg_Q q2 hq2Q
        have hle := card_le_card (show ({p1, p2} : Finset W) ⊆ G.neighborFinset q2 ∩ Q by intro z hz; rcases mem_insert.mp hz with hz' | hz' <;> [exact hz' ▸ h2m; exact (mem_singleton.mp hz') ▸ h1m])
        rw [card_pair hp12, hc] at hle; omega
  -- Swap q1, q2 WLOG so p1~q1, p2~q2!
  have hmatch : ∃ r1 r2 : W, r1 ≠ r2 ∧ (r1 = q1 ∧ r2 = q2 ∨ r1 = q2 ∧ r2 = q1) ∧
      G.Adj v r1 ∧ G.Adj v r2 ∧ G.Adj p1 r1 ∧ G.Adj p2 r2 := by
    rcases hQ_match with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨q1, q2, hq12, Or.inl ⟨rfl, rfl⟩, hvq1, hvq2, h1, h2⟩
    · exact ⟨q2, q1, hq12.symm, Or.inr ⟨rfl, rfl⟩, hvq2, hvq1, h1, h2⟩
  obtain ⟨r1, r2, hr12, hr_eq, hvr1, hvr2, hp1r1, hp2r2⟩ := hmatch
  have hQeq' : Q = {p1, p2, r1, r2} := by
    rcases hr_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hQeq
    · rw [h1, h2, hQeq]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> rintro (h | h | h | h) <;> simp [h]
  -- EXPLICIT UNIVERSAL COLORING: spokes + uv get 2; C4 alternates 0,1; 6-cycle u-p1-r1-v-r2-p2-u alternates 0,1!
  let col : W → W → Fin 3 := fun x y =>
    if s(x, y) = s(a, b) ∨ s(x, y) = s(c, d) ∨ s(x, y) = s(u, p1) ∨ s(x, y) = s(r1, v) ∨ s(x, y) = s(r2, p2) then 0
    else if s(x, y) = s(b, c) ∨ s(x, y) = s(d, a) ∨ s(x, y) = s(p1, r1) ∨ s(x, y) = s(v, r2) ∨ s(x, y) = s(p2, u) then 1
    else 2
  apply hcol col (fun x y => by simp only [col, Sym2.eq_swap])
  intro x y z hxy hxz hne
  have hne_sym : ∀ {p q r s : W}, p ≠ r → p ≠ s → s(p, q) ≠ s(r, s) := fun h1 h2 heq => by
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact h1 h
    · exact h2 h
  have hmem_in_Q : ∀ w ∈ Q, (w = p1 ∨ w = p2 ∨ w = r1 ∨ w = r2) := fun w hw => by rw [hQeq'] at hw; simpa using hw
  -- Every vertex's 3 incident edges get {0, 1, 2}!
  have hx_mem : x ∈ ({a, b, c, d, a', b', c', d', u, v} : Finset W) := huniv ▸ mem_univ x
  have hfin3_ne : ∀ (x₀ a₁ a₂ a₃ : W) (f : W → Fin 3),
      G.Adj x₀ y → G.Adj x₀ z →
      G.neighborFinset x₀ = {a₁, a₂, a₃} → f a₁ ≠ f a₂ → f a₁ ≠ f a₃ → f a₂ ≠ f a₃ →
      f y ≠ f z := by
    intro x₀ a₁ a₂ a₃ f hxy₀ hxz₀ hn h12 h13 h23
    have hy' : y ∈ ({a₁, a₂, a₃} : Finset W) := hn ▸ (mem_neighborFinset G x₀ y).mpr hxy₀
    have hz' : z ∈ ({a₁, a₂, a₃} : Finset W) := hn ▸ (mem_neighborFinset G x₀ z).mpr hxz₀
    simp only [mem_insert, mem_singleton] at hy' hz'
    rcases hy' with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact h12 | exact h13 | exact h23 | exact h12.symm | exact h13.symm | exact h23.symm
  have hnot_c4_q : ∀ p ∈ C4, ∀ q ∈ Q, p ≠ q := by
    intro p hp q hq h; subst h
    simp only [C4, Q, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with h | h | h | h <;> first
      | exact hpair_ne (i := 0) (j := 4) (by decide) h | exact hpair_ne (i := 0) (j := 5) (by decide) h | exact hpair_ne (i := 0) (j := 6) (by decide) h | exact hpair_ne (i := 0) (j := 7) (by decide) h
      | exact hpair_ne (i := 1) (j := 4) (by decide) h | exact hpair_ne (i := 1) (j := 5) (by decide) h | exact hpair_ne (i := 1) (j := 6) (by decide) h | exact hpair_ne (i := 1) (j := 7) (by decide) h
      | exact hpair_ne (i := 2) (j := 4) (by decide) h | exact hpair_ne (i := 2) (j := 5) (by decide) h | exact hpair_ne (i := 2) (j := 6) (by decide) h | exact hpair_ne (i := 2) (j := 7) (by decide) h
      | exact hpair_ne (i := 3) (j := 4) (by decide) h | exact hpair_ne (i := 3) (j := 5) (by decide) h | exact hpair_ne (i := 3) (j := 6) (by decide) h | exact hpair_ne (i := 3) (j := 7) (by decide) h
  have hnot_c4_uv : ∀ p ∈ C4, ∀ w, (w = u ∨ w = v) → p ≠ w := by
    intro p hp w hw h; subst h
    simp only [C4, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hw with h | h <;> first
      | exact hpair_ne (i := 0) (j := 8) (by decide) h | exact hpair_ne (i := 0) (j := 9) (by decide) h
      | exact hpair_ne (i := 1) (j := 8) (by decide) h | exact hpair_ne (i := 1) (j := 9) (by decide) h
      | exact hpair_ne (i := 2) (j := 8) (by decide) h | exact hpair_ne (i := 2) (j := 9) (by decide) h
      | exact hpair_ne (i := 3) (j := 8) (by decide) h | exact hpair_ne (i := 3) (j := 9) (by decide) h
  have hnot_q_uv : ∀ q ∈ Q, ∀ w, (w = u ∨ w = v) → q ≠ w := by
    intro q hq w hw h; subst h
    simp only [Q, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> rcases hw with h | h <;> first
      | exact hpair_ne (i := 4) (j := 8) (by decide) h | exact hpair_ne (i := 4) (j := 9) (by decide) h
      | exact hpair_ne (i := 5) (j := 8) (by decide) h | exact hpair_ne (i := 5) (j := 9) (by decide) h
      | exact hpair_ne (i := 6) (j := 8) (by decide) h | exact hpair_ne (i := 6) (j := 9) (by decide) h
      | exact hpair_ne (i := 7) (j := 8) (by decide) h | exact hpair_ne (i := 7) (j := 9) (by decide) h
  have h_in_sym : ∀ {p q r s : W}, s(p, q) = s(r, s) → p = r ∨ p = s := fun h => by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
  have hp1_r1 : p1 ≠ r1 := hp1r1.ne
  have hp1_r2 : p1 ≠ r2 := by rcases hr_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hp1q2; exact hp1q1]
  have hp2_r1 : p2 ≠ r1 := by rcases hr_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hp2q1; exact hp2q2]
  have hp2_r2 : p2 ≠ r2 := hp2r2.ne
  have hr1_u : r1 ≠ u := hnot_q_uv r1 (by rw [hQeq']; simp) u (Or.inl rfl)
  have hr2_u : r2 ≠ u := hnot_q_uv r2 (by rw [hQeq']; simp) u (Or.inl rfl)
  have hr1_v : r1 ≠ v := hnot_q_uv r1 (by rw [hQeq']; simp) v (Or.inr rfl)
  have hr2_v : r2 ≠ v := hnot_q_uv r2 (by rw [hQeq']; simp) v (Or.inr rfl)
  have hp1_u : p1 ≠ u := hnot_q_uv p1 hp1Q u (Or.inl rfl)
  have hp2_u : p2 ≠ u := hnot_q_uv p2 hp2Q u (Or.inl rfl)
  have hcol_q_c4 : ∀ q ∈ Q, ∀ w ∈ C4, col q w = 2 := by
    intro q hq w hw
    simp only [col]
    split_ifs with h0 h1
    · exfalso; rcases h0 with h | h | h | h | h <;> rw [Sym2.eq_iff] at h <;>
        rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact hnot_c4_q a (by simp [C4]) q hq hA.symm
      · exact hnot_c4_q b (by simp [C4]) q hq hA.symm
      · exact hnot_c4_q c (by simp [C4]) q hq hA.symm
      · exact hnot_c4_q d (by simp [C4]) q hq hA.symm
      · exact hnot_q_uv q hq u (Or.inl rfl) hA
      · exact hnot_c4_uv w hw u (Or.inl rfl) hB
      · exact hnot_c4_uv w hw v (Or.inr rfl) hB
      · exact hnot_q_uv q hq v (Or.inr rfl) hA
      · exact hnot_c4_q w hw p2 (by rw [hQeq']; simp) hB
      · exact hnot_c4_q w hw r2 (by rw [hQeq']; simp) hB
    · exfalso; rcases h1 with h | h | h | h | h <;> rw [Sym2.eq_iff] at h <;>
        rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact hnot_c4_q b (by simp [C4]) q hq hA.symm
      · exact hnot_c4_q c (by simp [C4]) q hq hA.symm
      · exact hnot_c4_q d (by simp [C4]) q hq hA.symm
      · exact hnot_c4_q a (by simp [C4]) q hq hA.symm
      · exact hnot_c4_q w hw r1 (by rw [hQeq']; simp) hB
      · exact hnot_c4_q w hw p1 (by rw [hQeq']; simp) hB
      · exact hnot_q_uv q hq v (Or.inr rfl) hA
      · exact hnot_c4_uv w hw v (Or.inr rfl) hB
      · exact hnot_c4_uv w hw u (Or.inl rfl) hB
      · exact hnot_q_uv q hq u (Or.inl rfl) hA
    · rfl
  have hcol_ab : col a b = 0 := by simp [col]
  have hcol_cd : col c d = 0 := by simp [col]
  have hcol_bc : col b c = 1 := by
    simp only [col]
    have h0 : ¬ (s(b, c) = s(a, b) ∨ s(b, c) = s(c, d) ∨ s(b, c) = s(u, p1) ∨ s(b, c) = s(r1, v) ∨ s(b, c) = s(r2, p2)) := by
      rintro (h | h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpair_ne (i := 1) (j := 0) (by decide) h1
      · exact hpair_ne (i := 2) (j := 0) (by decide) h2
      · exact hpair_ne (i := 1) (j := 2) (by decide) h1
      · exact hpair_ne (i := 1) (j := 3) (by decide) h1
      · exact hnot_c4_uv b (by simp [C4]) u (Or.inl rfl) h1
      · exact hnot_c4_q b (by simp [C4]) p1 hp1Q h1
      · exact hnot_c4_q b (by simp [C4]) r1 (by rw [hQeq']; simp) h1
      · exact hnot_c4_uv b (by simp [C4]) v (Or.inr rfl) h1
      · exact hnot_c4_q b (by simp [C4]) r2 (by rw [hQeq']; simp) h1
      · exact hnot_c4_q b (by simp [C4]) p2 hp2Q h1
    simp only [h0, ↓reduceIte, true_or, or_true]
  have hcol_da : col d a = 1 := by
    simp only [col]
    have h0 : ¬ (s(d, a) = s(a, b) ∨ s(d, a) = s(c, d) ∨ s(d, a) = s(u, p1) ∨ s(d, a) = s(r1, v) ∨ s(d, a) = s(r2, p2)) := by
      rintro (h | h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpair_ne (i := 3) (j := 0) (by decide) h1
      · exact hpair_ne (i := 3) (j := 1) (by decide) h1
      · exact hpair_ne (i := 3) (j := 2) (by decide) h1
      · exact hpair_ne (i := 0) (j := 2) (by decide) h2
      · exact hnot_c4_uv d (by simp [C4]) u (Or.inl rfl) h1
      · exact hnot_c4_q d (by simp [C4]) p1 hp1Q h1
      · exact hnot_c4_q d (by simp [C4]) r1 (by rw [hQeq']; simp) h1
      · exact hnot_c4_uv d (by simp [C4]) v (Or.inr rfl) h1
      · exact hnot_c4_q d (by simp [C4]) r2 (by rw [hQeq']; simp) h1
      · exact hnot_c4_q d (by simp [C4]) p2 hp2Q h1
    simp only [h0, ↓reduceIte, true_or, or_true]
  have hcol_up1 : col u p1 = 0 := by simp [col]
  have hcol_r1v : col r1 v = 0 := by simp [col]
  have hcol_r2p2 : col r2 p2 = 0 := by simp [col]
  have hcol_uv : col u v = 2 := by
    simp only [col]
    have h0 : ¬ (s(u, v) = s(a, b) ∨ s(u, v) = s(c, d) ∨ s(u, v) = s(u, p1) ∨ s(u, v) = s(r1, v) ∨ s(u, v) = s(r2, p2)) := by
      rintro (h | h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot_c4_uv a (by simp [C4]) u (Or.inl rfl) h1.symm
      · exact hnot_c4_uv b (by simp [C4]) u (Or.inl rfl) h1.symm
      · exact hnot_c4_uv c (by simp [C4]) u (Or.inl rfl) h1.symm
      · exact hnot_c4_uv d (by simp [C4]) u (Or.inl rfl) h1.symm
      · exact hp1v h2.symm
      · exact hnot_q_uv p1 hp1Q u (Or.inl rfl) h1.symm
      · exact hr1_u h1.symm
      · exact huv.ne h1
      · exact hnot_q_uv r2 (by rw [hQeq']; simp) u (Or.inl rfl) h1.symm
      · exact hnot_q_uv p2 hp2Q u (Or.inl rfl) h1.symm
    have h1 : ¬ (s(u, v) = s(b, c) ∨ s(u, v) = s(d, a) ∨ s(u, v) = s(p1, r1) ∨ s(u, v) = s(v, r2) ∨ s(u, v) = s(p2, u)) := by
      rintro (h | h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot_c4_uv b (by simp [C4]) u (Or.inl rfl) h1.symm
      · exact hnot_c4_uv c (by simp [C4]) u (Or.inl rfl) h1.symm
      · exact hnot_c4_uv d (by simp [C4]) u (Or.inl rfl) h1.symm
      · exact hnot_c4_uv a (by simp [C4]) u (Or.inl rfl) h1.symm
      · exact hnot_q_uv p1 hp1Q u (Or.inl rfl) h1.symm
      · exact hnot_q_uv r1 (by rw [hQeq']; simp) u (Or.inl rfl) h1.symm
      · exact huv.ne h1
      · exact hr2_u h1.symm
      · exact hnot_q_uv p2 hp2Q u (Or.inl rfl) h1.symm
      · exact hp2v h2.symm
    rw [if_neg h0, if_neg h1]
  have hcol_p1r1 : col p1 r1 = 1 := by
    simp only [col]
    have h0 : ¬ (s(p1, r1) = s(a, b) ∨ s(p1, r1) = s(c, d) ∨ s(p1, r1) = s(u, p1) ∨ s(p1, r1) = s(r1, v) ∨ s(p1, r1) = s(r2, p2)) := by
      rintro (h | h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot_c4_q a (by simp [C4]) p1 hp1Q h1.symm
      · exact hnot_c4_q b (by simp [C4]) p1 hp1Q h1.symm
      · exact hnot_c4_q c (by simp [C4]) p1 hp1Q h1.symm
      · exact hnot_c4_q d (by simp [C4]) p1 hp1Q h1.symm
      · exact hp1_u h1
      · exact hr1_u h2
      · exact hp1_r1 h1
      · exact hnot_q_uv p1 hp1Q v (Or.inr rfl) h1
      · exact hp1_r2 h1
      · exact hp12 h1
    simp only [h0, ↓reduceIte, true_or, or_true]
  have hcol_vr2 : col v r2 = 1 := by
    simp only [col]
    have h0 : ¬ (s(v, r2) = s(a, b) ∨ s(v, r2) = s(c, d) ∨ s(v, r2) = s(u, p1) ∨ s(v, r2) = s(r1, v) ∨ s(v, r2) = s(r2, p2)) := by
      rintro (h | h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot_c4_uv a (by simp [C4]) v (Or.inr rfl) h1.symm
      · exact hnot_c4_uv b (by simp [C4]) v (Or.inr rfl) h1.symm
      · exact hnot_c4_uv c (by simp [C4]) v (Or.inr rfl) h1.symm
      · exact hnot_c4_uv d (by simp [C4]) v (Or.inr rfl) h1.symm
      · exact huv.ne.symm h1
      · exact hp1v h1.symm
      · exact hr1_v h1.symm
      · exact hr12 h2.symm
      · exact hr2_v h1.symm
      · exact hp2v h1.symm
    simp only [h0, ↓reduceIte, true_or, or_true]
  have hcol_p2u : col p2 u = 1 := by
    simp only [col]
    have h0 : ¬ (s(p2, u) = s(a, b) ∨ s(p2, u) = s(c, d) ∨ s(p2, u) = s(u, p1) ∨ s(p2, u) = s(r1, v) ∨ s(p2, u) = s(r2, p2)) := by
      rintro (h | h | h | h | h) <;> rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot_c4_q a (by simp [C4]) p2 hp2Q h1.symm
      · exact hnot_c4_q b (by simp [C4]) p2 hp2Q h1.symm
      · exact hnot_c4_q c (by simp [C4]) p2 hp2Q h1.symm
      · exact hnot_c4_q d (by simp [C4]) p2 hp2Q h1.symm
      · exact hp2_u h1
      · exact hp12.symm h1
      · exact hp2_r1 h1
      · exact hp2v h1
      · exact hp2_r2 h1
      · exact hr2_u h2.symm
    simp only [h0, ↓reduceIte, true_or, or_true]
  simp only [mem_insert, mem_singleton] at hx_mem
  have hsym_col : ∀ p q, col p q = col q p := fun p q => by simp only [col, Sym2.eq_swap]
  have hQ_nbr : ∀ q ∈ Q, ∃ w₀ ∈ C4, ∃ r s, q = q ∧ (G.neighborFinset q = {w₀, r, s}) ∧
      col q w₀ = 2 ∧ ((col q r = 0 ∧ col q s = 1) ∨ (col q r = 1 ∧ col q s = 0)) := by
    intro q hq
    obtain ⟨w₀, ⟨hw₀C, ha₀⟩, _⟩ := huniq_c4 q hq
    have hc2 : col q w₀ = 2 := hcol_q_c4 q hq w₀ hw₀C
    rw [hQeq'] at hq; simp only [mem_insert, mem_singleton] at hq
    rcases hq with hq | hq | hq | hq <;> rw [hq] at ha₀ hc2 ⊢
    · refine ⟨w₀, hw₀C, u, r1, rfl, ?_, hc2, Or.inl ⟨by rw [hsym_col, hcol_up1], hcol_p1r1⟩⟩
      apply Eq.symm; apply eq_of_subset_of_card_le
      · intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with ht | ht | ht <;> rw [ht] <;> simp [mem_neighborFinset, ha₀, hup1.symm, hp1r1]
      · rw [card_insert_of_notMem (by simp [hnot_c4_uv w₀ hw₀C u (Or.inl rfl), hnot_c4_q w₀ hw₀C r1 (by rw [hQeq']; simp)]),
            card_pair hr1_u.symm, card_neighborFinset_eq_degree, hreg p1]
    · refine ⟨w₀, hw₀C, r2, u, rfl, ?_, hc2, Or.inl ⟨by rw [hsym_col, hcol_r2p2], hcol_p2u⟩⟩
      apply Eq.symm; apply eq_of_subset_of_card_le
      · intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with ht | ht | ht <;> rw [ht] <;> simp [mem_neighborFinset, ha₀, hp2r2, hup2.symm]
      · rw [card_insert_of_notMem (by simp [hnot_c4_q w₀ hw₀C r2 (by rw [hQeq']; simp), hnot_c4_uv w₀ hw₀C u (Or.inl rfl)]),
            card_pair hr2_u, card_neighborFinset_eq_degree, hreg p2]
    · refine ⟨w₀, hw₀C, v, p1, rfl, ?_, hc2, Or.inl ⟨hcol_r1v, by rw [hsym_col, hcol_p1r1]⟩⟩
      apply Eq.symm; apply eq_of_subset_of_card_le
      · intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with ht | ht | ht <;> rw [ht] <;> simp [mem_neighborFinset, ha₀, hvr1.symm, hp1r1.symm]
      · rw [card_insert_of_notMem (by simp [hnot_c4_uv w₀ hw₀C v (Or.inr rfl), hnot_c4_q w₀ hw₀C p1 hp1Q]),
            card_pair hp1v.symm, card_neighborFinset_eq_degree, hreg r1]
    · refine ⟨w₀, hw₀C, p2, v, rfl, ?_, hc2, Or.inl ⟨hcol_r2p2, by rw [hsym_col, hcol_vr2]⟩⟩
      apply Eq.symm; apply eq_of_subset_of_card_le
      · intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with ht | ht | ht <;> rw [ht] <;> simp [mem_neighborFinset, ha₀, hp2r2.symm, hvr2.symm]
      · rw [card_insert_of_notMem (by simp [hnot_c4_q w₀ hw₀C p2 hp2Q, hnot_c4_uv w₀ hw₀C v (Or.inr rfl)]),
            card_pair hp2v, card_neighborFinset_eq_degree, hreg r2]
  rcases hx_mem with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at hxy hxz ⊢
  · exact hfin3_ne a b d a' (col a) hxy hxz ha_n
      (by rw [hcol_ab, hsym_col a d, hcol_da]; decide)
      (by rw [hcol_ab, hsym_col a a', hcol_q_c4 a' (by simp [Q]) a (by simp [C4])]; decide)
      (by rw [hsym_col a d, hcol_da, hsym_col a a', hcol_q_c4 a' (by simp [Q]) a (by simp [C4])]; decide)
  · exact hfin3_ne b a c b' (col b) hxy hxz hb_n
      (by rw [hsym_col b a, hcol_ab, hcol_bc]; decide)
      (by rw [hsym_col b a, hcol_ab, hsym_col b b', hcol_q_c4 b' (by simp [Q]) b (by simp [C4])]; decide)
      (by rw [hcol_bc, hsym_col b b', hcol_q_c4 b' (by simp [Q]) b (by simp [C4])]; decide)
  · exact hfin3_ne c b d c' (col c) hxy hxz hc_n
      (by rw [hsym_col c b, hcol_bc, hcol_cd]; decide)
      (by rw [hsym_col c b, hcol_bc, hsym_col c c', hcol_q_c4 c' (by simp [Q]) c (by simp [C4])]; decide)
      (by rw [hcol_cd, hsym_col c c', hcol_q_c4 c' (by simp [Q]) c (by simp [C4])]; decide)
  · exact hfin3_ne d a c d' (col d) hxy hxz hd_n
      (by rw [hcol_da, hsym_col d c, hcol_cd]; decide)
      (by rw [hcol_da, hsym_col d d', hcol_q_c4 d' (by simp [Q]) d (by simp [C4])]; decide)
      (by rw [hsym_col d c, hcol_cd, hsym_col d d', hcol_q_c4 d' (by simp [Q]) d (by simp [C4])]; decide)
  · obtain ⟨w₀, _, r, s, _, hn, hc2, h01 | h10⟩ := hQ_nbr a' (by simp [Q])
    · exact hfin3_ne a' w₀ r s (col a') hxy hxz hn (by rw [hc2, h01.1]; decide) (by rw [hc2, h01.2]; decide) (by rw [h01.1, h01.2]; decide)
    · exact hfin3_ne a' w₀ r s (col a') hxy hxz hn (by rw [hc2, h10.1]; decide) (by rw [hc2, h10.2]; decide) (by rw [h10.1, h10.2]; decide)
  · obtain ⟨w₀, _, r, s, _, hn, hc2, h01 | h10⟩ := hQ_nbr b' (by simp [Q])
    · exact hfin3_ne b' w₀ r s (col b') hxy hxz hn (by rw [hc2, h01.1]; decide) (by rw [hc2, h01.2]; decide) (by rw [h01.1, h01.2]; decide)
    · exact hfin3_ne b' w₀ r s (col b') hxy hxz hn (by rw [hc2, h10.1]; decide) (by rw [hc2, h10.2]; decide) (by rw [h10.1, h10.2]; decide)
  · obtain ⟨w₀, _, r, s, _, hn, hc2, h01 | h10⟩ := hQ_nbr c' (by simp [Q])
    · exact hfin3_ne c' w₀ r s (col c') hxy hxz hn (by rw [hc2, h01.1]; decide) (by rw [hc2, h01.2]; decide) (by rw [h01.1, h01.2]; decide)
    · exact hfin3_ne c' w₀ r s (col c') hxy hxz hn (by rw [hc2, h10.1]; decide) (by rw [hc2, h10.2]; decide) (by rw [h10.1, h10.2]; decide)
  · obtain ⟨w₀, _, r, s, _, hn, hc2, h01 | h10⟩ := hQ_nbr d' (by simp [Q])
    · exact hfin3_ne d' w₀ r s (col d') hxy hxz hn (by rw [hc2, h01.1]; decide) (by rw [hc2, h01.2]; decide) (by rw [h01.1, h01.2]; decide)
    · exact hfin3_ne d' w₀ r s (col d') hxy hxz hn (by rw [hc2, h10.1]; decide) (by rw [hc2, h10.2]; decide) (by rw [h10.1, h10.2]; decide)
  · exact hfin3_ne u v p1 p2 (col u) hxy hxz hu_n
      (by rw [hcol_uv, hcol_up1]; decide)
      (by rw [hcol_uv, hsym_col u p2, hcol_p2u]; decide)
      (by rw [hcol_up1, hsym_col u p2, hcol_p2u]; decide)
  · exact hfin3_ne v u r1 r2 (col v) hxy hxz (by
      rw [hv_n]; rcases hr_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; ext t; simp only [mem_insert, mem_singleton]; constructor <;> rintro (ht | ht | ht) <;> simp [ht])
      (by rw [hsym_col v u, hcol_uv, hsym_col v r1, hcol_r1v]; decide)
      (by rw [hsym_col v u, hcol_uv, hcol_vr2]; decide)
      (by rw [hsym_col v r1, hcol_r1v, hcol_vr2]; decide)

/-- Helper: match a 10-vertex cubic multigraph to `t2aNbrs` and obtain a 3-edge-coloring. -/
private lemma color_of_t2a {W E : Type} [Fintype W] [DecidableEq W]
    [Fintype E] [DecidableEq E] (M : CubicMulti W E) (hcard : Fintype.card W = 10)
    (hnodbl : ∀ e₁ e₂ : E, M.ends e₁ = M.ends e₂ → e₁ = e₂)
    (fv : Fin 10 → W) (hinj : ∀ i j : Fin 10, i ≠ j → fv i ≠ fv j)
    (h01 : (multiToSimple M).Adj (fv 0) (fv 1)) (h12 : (multiToSimple M).Adj (fv 1) (fv 2))
    (h23 : (multiToSimple M).Adj (fv 2) (fv 3)) (h30 : (multiToSimple M).Adj (fv 3) (fv 0))
    (h04 : (multiToSimple M).Adj (fv 0) (fv 4)) (h15 : (multiToSimple M).Adj (fv 1) (fv 5))
    (h26 : (multiToSimple M).Adj (fv 2) (fv 6)) (h37 : (multiToSimple M).Adj (fv 3) (fv 7))
    (h45 : (multiToSimple M).Adj (fv 4) (fv 5))
    (h84 : (multiToSimple M).Adj (fv 8) (fv 4)) (h86 : (multiToSimple M).Adj (fv 8) (fv 6))
    (h87 : (multiToSimple M).Adj (fv 8) (fv 7))
    (h95 : (multiToSimple M).Adj (fv 9) (fv 5)) (h96 : (multiToSimple M).Adj (fv 9) (fv 6))
    (h97 : (multiToSimple M).Adj (fv 9) (fv 7)) :
    HasThreeEdgeColoring M.ends := by
  have hinj' : Function.Injective fv := fun i j h => by by_contra hne; exact hinj i j hne h
  apply color_from_nbrs M hnodbl t2aNbrs t2aCol (by decide) (by decide) (by decide)
    (Equiv.ofBijective fv ((Fintype.bijective_iff_injective_and_card fv).mpr ⟨hinj', by simp [hcard]⟩))
  intro i j hj
  fin_cases i
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2aNbrs 0 → j = 1 ∨ j = 3 ∨ j = 4) j hj with h | h | h <;> rw [h]
    exacts [h01, h30.symm, h04]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2aNbrs 1 → j = 0 ∨ j = 2 ∨ j = 5) j hj with h | h | h <;> rw [h]
    exacts [h01.symm, h12, h15]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2aNbrs 2 → j = 1 ∨ j = 3 ∨ j = 6) j hj with h | h | h <;> rw [h]
    exacts [h12.symm, h23, h26]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2aNbrs 3 → j = 0 ∨ j = 2 ∨ j = 7) j hj with h | h | h <;> rw [h]
    exacts [h30, h23.symm, h37]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2aNbrs 4 → j = 0 ∨ j = 5 ∨ j = 8) j hj with h | h | h <;> rw [h]
    exacts [h04.symm, h45, h84.symm]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2aNbrs 5 → j = 1 ∨ j = 4 ∨ j = 9) j hj with h | h | h <;> rw [h]
    exacts [h15.symm, h45.symm, h95.symm]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2aNbrs 6 → j = 2 ∨ j = 8 ∨ j = 9) j hj with h | h | h <;> rw [h]
    exacts [h26.symm, h86.symm, h96.symm]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2aNbrs 7 → j = 3 ∨ j = 8 ∨ j = 9) j hj with h | h | h <;> rw [h]
    exacts [h37.symm, h87.symm, h97.symm]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2aNbrs 8 → j = 4 ∨ j = 6 ∨ j = 7) j hj with h | h | h <;> rw [h]
    exacts [h84, h86, h87]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2aNbrs 9 → j = 5 ∨ j = 6 ∨ j = 7) j hj with h | h | h <;> rw [h]
    exacts [h95, h96, h97]

/-- Helper: match a 10-vertex cubic multigraph to `t2bNbrs` and obtain a 3-edge-coloring. -/
private lemma color_of_t2b {W E : Type} [Fintype W] [DecidableEq W]
    [Fintype E] [DecidableEq E] (M : CubicMulti W E) (hcard : Fintype.card W = 10)
    (hnodbl : ∀ e₁ e₂ : E, M.ends e₁ = M.ends e₂ → e₁ = e₂)
    (fv : Fin 10 → W) (hinj : ∀ i j : Fin 10, i ≠ j → fv i ≠ fv j)
    (h01 : (multiToSimple M).Adj (fv 0) (fv 1)) (h12 : (multiToSimple M).Adj (fv 1) (fv 2))
    (h23 : (multiToSimple M).Adj (fv 2) (fv 3)) (h30 : (multiToSimple M).Adj (fv 3) (fv 0))
    (h04 : (multiToSimple M).Adj (fv 0) (fv 4)) (h15 : (multiToSimple M).Adj (fv 1) (fv 5))
    (h26 : (multiToSimple M).Adj (fv 2) (fv 6)) (h37 : (multiToSimple M).Adj (fv 3) (fv 7))
    (h46 : (multiToSimple M).Adj (fv 4) (fv 6))
    (h84 : (multiToSimple M).Adj (fv 8) (fv 4)) (h85 : (multiToSimple M).Adj (fv 8) (fv 5))
    (h87 : (multiToSimple M).Adj (fv 8) (fv 7))
    (h95 : (multiToSimple M).Adj (fv 9) (fv 5)) (h96 : (multiToSimple M).Adj (fv 9) (fv 6))
    (h97 : (multiToSimple M).Adj (fv 9) (fv 7)) :
    HasThreeEdgeColoring M.ends := by
  have hinj' : Function.Injective fv := fun i j h => by by_contra hne; exact hinj i j hne h
  apply color_from_nbrs M hnodbl t2bNbrs t2bCol (by decide) (by decide) (by decide)
    (Equiv.ofBijective fv ((Fintype.bijective_iff_injective_and_card fv).mpr ⟨hinj', by simp [hcard]⟩))
  intro i j hj
  fin_cases i
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2bNbrs 0 → j = 1 ∨ j = 3 ∨ j = 4) j hj with h | h | h <;> rw [h]
    exacts [h01, h30.symm, h04]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2bNbrs 1 → j = 0 ∨ j = 2 ∨ j = 5) j hj with h | h | h <;> rw [h]
    exacts [h01.symm, h12, h15]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2bNbrs 2 → j = 1 ∨ j = 3 ∨ j = 6) j hj with h | h | h <;> rw [h]
    exacts [h12.symm, h23, h26]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2bNbrs 3 → j = 0 ∨ j = 2 ∨ j = 7) j hj with h | h | h <;> rw [h]
    exacts [h30, h23.symm, h37]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2bNbrs 4 → j = 0 ∨ j = 6 ∨ j = 8) j hj with h | h | h <;> rw [h]
    exacts [h04.symm, h46, h84.symm]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2bNbrs 5 → j = 1 ∨ j = 8 ∨ j = 9) j hj with h | h | h <;> rw [h]
    exacts [h15.symm, h85.symm, h95.symm]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2bNbrs 6 → j = 2 ∨ j = 4 ∨ j = 9) j hj with h | h | h <;> rw [h]
    exacts [h26.symm, h46.symm, h96.symm]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2bNbrs 7 → j = 3 ∨ j = 8 ∨ j = 9) j hj with h | h | h <;> rw [h]
    exacts [h37.symm, h87.symm, h97.symm]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2bNbrs 8 → j = 4 ∨ j = 5 ∨ j = 7) j hj with h | h | h <;> rw [h]
    exacts [h84, h85, h87]
  · rcases (by decide : ∀ j : Fin 10, j ∈ t2bNbrs 9 → j = 5 ∨ j = 6 ∨ j = 7) j hj with h | h | h <;> rw [h]
    exacts [h95, h96, h97]

/-- 10-vertex cubic multigraph with a 4-cycle and non-adjacent remaining pair u, v is 3-edge-colorable. -/
private lemma color_c4_nonadj_uv {W E : Type} [Fintype W] [DecidableEq W]
    [Fintype E] [DecidableEq E] (M : CubicMulti W E) (hcard : Fintype.card W = 10)
    (hnodbl : ∀ e₁ e₂ : E, M.ends e₁ = M.ends e₂ → e₁ = e₂)
    (htf : ∀ a b c : W, (multiToSimple M).Adj a b → (multiToSimple M).Adj b c → ¬ (multiToSimple M).Adj a c)
    (a b c d a' b' c' d' u v : W)
    (hdist10 : ({a, b, c, d, a', b', c', d', u, v} : Finset W).card = 10)
    (hab : (multiToSimple M).Adj a b) (hbc : (multiToSimple M).Adj b c)
    (hcd : (multiToSimple M).Adj c d) (hda : (multiToSimple M).Adj d a)
    (haa' : (multiToSimple M).Adj a a') (hbb' : (multiToSimple M).Adj b b')
    (hcc' : (multiToSimple M).Adj c c') (hdd' : (multiToSimple M).Adj d d')
    (huv_adj : ¬ (multiToSimple M).Adj u v) :
    HasThreeEdgeColoring M.ends := by
  classical
  let G := multiToSimple M
  letI : DecidableRel G.Adj := Classical.decRel _
  have ⟨hreg, _⟩ := simple_of_no_double M hnodbl
  have hnd10 : ([a, b, c, d, a', b', c', d', u, v] : List W).Nodup := by
    have : ([a, b, c, d, a', b', c', d', u, v] : List W).toFinset = {a, b, c, d, a', b', c', d', u, v} := by
      ext z; simp
    exact nodup_of_toFinset_card (by rw [this, hdist10]; rfl)
  have hne : ∀ (i j : Fin 10), i ≠ j →
      ([a, b, c, d, a', b', c', d', u, v] : List W)[i.val]'(by simpa using i.isLt) ≠
      ([a, b, c, d, a', b', c', d', u, v] : List W)[j.val]'(by simpa using j.isLt) :=
    fun i j hij h => hij (Fin.ext (hnd10.getElem_inj_iff.mp h))
  have ha'a : a' ≠ a := hne 4 0 (by decide)
  have ha'b : a' ≠ b := hne 4 1 (by decide)
  have ha'c : a' ≠ c := hne 4 2 (by decide)
  have ha'd : a' ≠ d := hne 4 3 (by decide)
  have hb'a : b' ≠ a := hne 5 0 (by decide)
  have hb'b : b' ≠ b := hne 5 1 (by decide)
  have hb'c : b' ≠ c := hne 5 2 (by decide)
  have hb'd : b' ≠ d := hne 5 3 (by decide)
  have hc'a : c' ≠ a := hne 6 0 (by decide)
  have hc'b : c' ≠ b := hne 6 1 (by decide)
  have hc'c : c' ≠ c := hne 6 2 (by decide)
  have hc'd : c' ≠ d := hne 6 3 (by decide)
  have hd'a : d' ≠ a := hne 7 0 (by decide)
  have hd'b : d' ≠ b := hne 7 1 (by decide)
  have hd'c : d' ≠ c := hne 7 2 (by decide)
  have hd'd : d' ≠ d := hne 7 3 (by decide)
  have ha'b' : a' ≠ b' := hne 4 5 (by decide)
  have h_ac : a' ≠ c' := hne 4 6 (by decide)
  have hd'a' : d' ≠ a' := hne 7 4 (by decide)
  have hb'c' : b' ≠ c' := hne 5 6 (by decide)
  have h_bd : b' ≠ d' := hne 5 7 (by decide)
  have hc'd' : c' ≠ d' := hne 6 7 (by decide)
  have huv_ne : u ≠ v := hne 8 9 (by decide)
  have hn_eq : ∀ p q r s : W, q ≠ r → q ≠ s → r ≠ s → G.Adj p q → G.Adj p r → G.Adj p s →
      G.neighborFinset p = {q, r, s} := fun p q r s hqr hqs hrs hpq hpr hps => by
    apply (eq_of_subset_of_card_le ?_ ?_).symm
    · intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact (mem_neighborFinset G p _).mpr (by assumption)
    · rw [card_neighborFinset_eq_degree, hreg p, card_insert_of_notMem (by simp [hqr, hqs]), card_pair hrs]
  have hn_a : G.neighborFinset a = {b, d, a'} :=
    hn_eq a b d a' (hne 1 3 (by decide)) ha'b.symm ha'd.symm hab hda.symm haa'
  have hn_b : G.neighborFinset b = {a, c, b'} :=
    hn_eq b a c b' (hne 0 2 (by decide)) hb'a.symm hb'c.symm hab.symm hbc hbb'
  have hn_c : G.neighborFinset c = {b, d, c'} :=
    hn_eq c b d c' (hne 1 3 (by decide)) hc'b.symm hc'd.symm hbc.symm hcd hcc'
  have hn_d : G.neighborFinset d = {a, c, d'} :=
    hn_eq d a c d' (hne 0 2 (by decide)) hd'a.symm hd'c.symm hda hcd.symm hdd'
  let S8 : Finset W := {a, b, c, d, a', b', c', d'}
  have hcard8 : S8.card = 8 := by
    rw [card_insert_of_notMem (by simp [hab.ne, (show a ≠ c from hne 0 2 (by decide)), hda.ne.symm, ha'a.symm, hb'a.symm, hc'a.symm, hd'a.symm]),
        card_insert_of_notMem (by simp [hbc.ne, (show b ≠ d from hne 1 3 (by decide)), ha'b.symm, hb'b.symm, hc'b.symm, hd'b.symm]),
        card_insert_of_notMem (by simp [hcd.ne, ha'c.symm, hb'c.symm, hc'c.symm, hd'c.symm]),
        card_insert_of_notMem (by simp [ha'd.symm, hb'd.symm, hc'd.symm, hd'd.symm]),
        card_insert_of_notMem (by simp [ha'b', h_ac, hd'a'.symm]),
        card_insert_of_notMem (by simp [hb'c', h_bd]),
        card_pair hc'd']
  have hu_nS : u ∉ S8 := by
    simp only [S8, mem_insert, mem_singleton, not_or]
    exact ⟨hne 8 0 (by decide), hne 8 1 (by decide), hne 8 2 (by decide), hne 8 3 (by decide),
      hne 8 4 (by decide), hne 8 5 (by decide), hne 8 6 (by decide), hne 8 7 (by decide)⟩
  have hv_nS : v ∉ S8 := by
    simp only [S8, mem_insert, mem_singleton, not_or]
    exact ⟨hne 9 0 (by decide), hne 9 1 (by decide), hne 9 2 (by decide), hne 9 3 (by decide),
      hne 9 4 (by decide), hne 9 5 (by decide), hne 9 6 (by decide), hne 9 7 (by decide)⟩
  have hS2 : univ \ S8 = {u, v} := by
    apply (eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> [exact mem_sdiff.mpr ⟨mem_univ _, hu_nS⟩; exact mem_sdiff.mpr ⟨mem_univ _, hv_nS⟩]
    · rw [card_sdiff_of_subset (subset_univ S8), card_univ, hcard, hcard8, card_pair huv_ne]
  -- u ≁ v: u and v each have 3 neighbors in Q = {a', b', c', d'}, so they share 2 neighbors p1, p2
  -- and have unique private neighbors r (of u) and s (of v), with r ~ s!
  let Q : Finset W := {a', b', c', d'}
  have hQcard : Q.card = 4 := by
    rw [card_insert_of_notMem (by simp [ha'b', h_ac, hd'a'.symm]),
        card_insert_of_notMem (by simp [hb'c', h_bd]), card_pair hc'd']
  have hsubQ : ∀ w, (w = u ∨ w = v) → G.neighborFinset w ⊆ Q := by
    intro w hw z hz
    have hadj := (mem_neighborFinset G w z).mp hz
    have hmem_all : z ∈ insert u (insert v S8) := by
      have : insert u (insert v S8) = univ := eq_univ_of_card _ (by
        rw [card_insert_of_notMem (by simp [huv_ne, hu_nS]), card_insert_of_notMem hv_nS, hcard8, hcard])
      exact this ▸ mem_univ z
    have hnw : z ≠ u ∧ z ≠ v := by
      rcases hw with rfl | rfl
      · exact ⟨hadj.ne.symm, fun h => huv_adj (h ▸ hadj)⟩
      · exact ⟨fun h => huv_adj (h ▸ hadj).symm, hadj.ne.symm⟩
    simp only [mem_insert, mem_singleton, hnw.1, hnw.2, false_or, S8] at hmem_all
    rcases hmem_all with h | h | h | h | h | h | h | h <;> rw [h] at hadj
    · have hwS : w ∈ S8 := by
        have : w ∈ G.neighborFinset a := (mem_neighborFinset G a w).mpr hadj.symm
        rw [hn_a] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h' <;> rw [h'] <;> simp [S8]
      rcases hw with hw | hw <;> [exact (hu_nS (hw ▸ hwS)).elim; exact (hv_nS (hw ▸ hwS)).elim]
    · have hwS : w ∈ S8 := by
        have : w ∈ G.neighborFinset b := (mem_neighborFinset G b w).mpr hadj.symm
        rw [hn_b] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h' <;> rw [h'] <;> simp [S8]
      rcases hw with hw | hw <;> [exact (hu_nS (hw ▸ hwS)).elim; exact (hv_nS (hw ▸ hwS)).elim]
    · have hwS : w ∈ S8 := by
        have : w ∈ G.neighborFinset c := (mem_neighborFinset G c w).mpr hadj.symm
        rw [hn_c] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h' <;> rw [h'] <;> simp [S8]
      rcases hw with hw | hw <;> [exact (hu_nS (hw ▸ hwS)).elim; exact (hv_nS (hw ▸ hwS)).elim]
    · have hwS : w ∈ S8 := by
        have : w ∈ G.neighborFinset d := (mem_neighborFinset G d w).mpr hadj.symm
        rw [hn_d] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' | h' <;> rw [h'] <;> simp [S8]
      rcases hw with hw | hw <;> [exact (hu_nS (hw ▸ hwS)).elim; exact (hv_nS (hw ▸ hwS)).elim]
    · rw [h]; simp [Q]
    · rw [h]; simp [Q]
    · rw [h]; simp [Q]
    · rw [h]; simp [Q]
  have hmiss_u : (Q \ G.neighborFinset u).card = 1 := by
    rw [card_sdiff_of_subset (hsubQ u (Or.inl rfl)), hQcard, card_neighborFinset_eq_degree, hreg u]
  have hmiss_v : (Q \ G.neighborFinset v).card = 1 := by
    rw [card_sdiff_of_subset (hsubQ v (Or.inr rfl)), hQcard, card_neighborFinset_eq_degree, hreg v]
  obtain ⟨s, hs_eq⟩ := card_eq_one.mp hmiss_u
  obtain ⟨r, hr_eq⟩ := card_eq_one.mp hmiss_v
  have ⟨hsQ, hsnu⟩ := mem_sdiff.mp (hs_eq ▸ mem_singleton_self s)
  have ⟨hrQ, hrnv⟩ := mem_sdiff.mp (hr_eq ▸ mem_singleton_self r)
  have hQ_sdiff_eq : ∀ {w : W} {t : W}, G.neighborFinset w ⊆ Q → Q \ G.neighborFinset w = {t} →
      G.neighborFinset w = Q \ {t} := by
    intro w t hsub hsd
    ext z; constructor
    · intro hz; refine mem_sdiff.mpr ⟨hsub hz, ?_⟩
      simp only [mem_singleton]; intro hzt; rw [hzt] at hz
      exact (mem_sdiff.mp (hsd ▸ mem_singleton_self t)).2 hz
    · intro hz; by_contra hnw
      have : z ∈ Q \ G.neighborFinset w := mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, hnw⟩
      rw [hsd, mem_singleton] at this; exact (mem_sdiff.mp hz).2 (mem_singleton.mpr this)
  have hu_eq : G.neighborFinset u = Q \ {s} := hQ_sdiff_eq (hsubQ u (Or.inl rfl)) hs_eq
  have hv_eq : G.neighborFinset v = Q \ {r} := hQ_sdiff_eq (hsubQ v (Or.inr rfl)) hr_eq
  have hQ_c4 : ∀ z ∈ Q, ∃ w₀ ∈ ({a, b, c, d} : Finset W), G.Adj z w₀ ∧
      ∀ w₁ ∈ ({a, b, c, d} : Finset W), G.Adj z w₁ → w₁ = w₀ := by
    intro z hz; simp only [Q, mem_insert, mem_singleton] at hz
    rcases hz with hz | hz | hz | hz <;> rw [hz]
    · refine ⟨a, by simp, haa'.symm, fun w₁ hw₁ h => ?_⟩
      simp only [mem_insert, mem_singleton] at hw₁; rcases hw₁ with hw1 | hw1 | hw1 | hw1 <;> rw [hw1] at h ⊢
      · have : a' ∈ ({a, c, b'} : Finset W) := hn_b ▸ (mem_neighborFinset G b a').mpr h.symm; simp [ha'a, ha'c, ha'b'] at this
      · have : a' ∈ ({b, d, c'} : Finset W) := hn_c ▸ (mem_neighborFinset G c a').mpr h.symm; simp [ha'b, ha'd, h_ac] at this
      · have : a' ∈ ({a, c, d'} : Finset W) := hn_d ▸ (mem_neighborFinset G d a').mpr h.symm; simp [ha'a, ha'c, hd'a'.symm] at this
    · refine ⟨b, by simp, hbb'.symm, fun w₁ hw₁ h => ?_⟩
      simp only [mem_insert, mem_singleton] at hw₁; rcases hw₁ with hw1 | hw1 | hw1 | hw1 <;> rw [hw1] at h ⊢
      · have : b' ∈ ({b, d, a'} : Finset W) := hn_a ▸ (mem_neighborFinset G a b').mpr h.symm; simp [hb'b, hb'd, ha'b'.symm] at this
      · have : b' ∈ ({b, d, c'} : Finset W) := hn_c ▸ (mem_neighborFinset G c b').mpr h.symm; simp [hb'b, hb'd, hb'c'] at this
      · have : b' ∈ ({a, c, d'} : Finset W) := hn_d ▸ (mem_neighborFinset G d b').mpr h.symm; simp [hb'a, hb'c, h_bd] at this
    · refine ⟨c, by simp, hcc'.symm, fun w₁ hw₁ h => ?_⟩
      simp only [mem_insert, mem_singleton] at hw₁; rcases hw₁ with hw1 | hw1 | hw1 | hw1 <;> rw [hw1] at h ⊢
      · have : c' ∈ ({b, d, a'} : Finset W) := hn_a ▸ (mem_neighborFinset G a c').mpr h.symm; simp [hc'b, hc'd, Ne.symm h_ac] at this
      · have : c' ∈ ({a, c, b'} : Finset W) := hn_b ▸ (mem_neighborFinset G b c').mpr h.symm; simp [hc'a, hc'c, hb'c'.symm] at this
      · have : c' ∈ ({a, c, d'} : Finset W) := hn_d ▸ (mem_neighborFinset G d c').mpr h.symm; simp [hc'a, hc'c, hc'd'] at this
    · refine ⟨d, by simp, hdd'.symm, fun w₁ hw₁ h => ?_⟩
      simp only [mem_insert, mem_singleton] at hw₁; rcases hw₁ with hw1 | hw1 | hw1 | hw1 <;> rw [hw1] at h ⊢
      · have : d' ∈ ({b, d, a'} : Finset W) := hn_a ▸ (mem_neighborFinset G a d').mpr h.symm; simp [hd'b, hd'd, hd'a'] at this
      · have : d' ∈ ({a, c, b'} : Finset W) := hn_b ▸ (mem_neighborFinset G b d').mpr h.symm; simp [hd'a, hd'c, Ne.symm h_bd] at this
      · have : d' ∈ ({b, d, c'} : Finset W) := hn_c ▸ (mem_neighborFinset G c d').mpr h.symm; simp [hd'b, hd'd, hc'd'.symm] at this
  have hQ_not_c4 : ∀ z ∈ Q, ∀ w ∈ ({a, b, c, d} : Finset W), z ≠ w := by
    intro z hz w hw h; subst h
    simp only [Q, mem_insert, mem_singleton] at hz hw
    rcases hw with rfl | rfl | rfl | rfl <;> rcases hz with h | h | h | h <;>
      first | exact ha'a h.symm | exact hb'a h.symm | exact hc'a h.symm | exact hd'a h.symm
            | exact ha'b h.symm | exact hb'b h.symm | exact hc'b h.symm | exact hd'b h.symm
            | exact ha'c h.symm | exact hb'c h.symm | exact hc'c h.symm | exact hd'c h.symm
            | exact ha'd h.symm | exact hb'd h.symm | exact hc'd h.symm | exact hd'd h.symm
  have hQ_not_uv : ∀ z ∈ Q, z ≠ u ∧ z ≠ v := fun z hz => by
    have hzS : z ∈ S8 := by
      simp only [Q, mem_insert, mem_singleton] at hz
      rcases hz with h | h | h | h <;> rw [h] <;> simp [S8]
    exact ⟨fun h => hu_nS (h ▸ hzS), fun h => hv_nS (h ▸ hzS)⟩
  have hsat : ∀ t ∈ Q, t ≠ r → t ≠ s → ∀ q ∈ Q, ¬ G.Adj t q := by
    intro t ht htr hts q hq htq
    obtain ⟨wt, hwtC, htwt, _⟩ := hQ_c4 t ht
    have htu : G.Adj u t := (mem_neighborFinset G u t).mp (by rw [hu_eq]; exact mem_sdiff.mpr ⟨ht, by simp [hts]⟩)
    have htv : G.Adj v t := (mem_neighborFinset G v t).mp (by rw [hv_eq]; exact mem_sdiff.mpr ⟨ht, by simp [htr]⟩)
    have hwt_u : wt ≠ u := fun h => hu_nS (by
      simp only [mem_insert, mem_singleton] at hwtC
      rw [← h]; rcases hwtC with h' | h' | h' | h' <;> rw [h'] <;> simp [S8])
    have hwt_v : wt ≠ v := fun h => hv_nS (by
      simp only [mem_insert, mem_singleton] at hwtC
      rw [← h]; rcases hwtC with h' | h' | h' | h' <;> rw [h'] <;> simp [S8])
    have ht_n : G.neighborFinset t = {wt, u, v} := by
      apply Eq.symm; apply eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [mem_neighborFinset, htwt, htu.symm, htv.symm]
      · rw [card_insert_of_notMem (by simp [hwt_u, hwt_v]), card_pair huv_ne, card_neighborFinset_eq_degree, hreg t]
    have : q ∈ ({wt, u, v} : Finset W) := ht_n ▸ (mem_neighborFinset G t q).mpr htq
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact hQ_not_c4 q hq wt hwtC h
    · exact (hQ_not_uv q hq).1 h
    · exact (hQ_not_uv q hq).2 h
  have huniv_all : insert u (insert v S8) = univ := eq_univ_of_card _ (by
    rw [card_insert_of_notMem (by simp [huv_ne, hu_nS]), card_insert_of_notMem hv_nS, hcard8, hcard])
  -- r ≠ s (otherwise r has degree ≤ 1!)
  have hrs : r ≠ s := by
    rintro rfl
    obtain ⟨w₀, hw₀C, hrw₀, hrw_u⟩ := hQ_c4 r hrQ
    have hr_sub : G.neighborFinset r ⊆ {w₀} := by
      intro z hz; simp only [mem_singleton]
      have hzr := (mem_neighborFinset G r z).mp hz
      have hz_all : z ∈ insert u (insert v S8) := huniv_all ▸ mem_univ z
      simp only [mem_insert, mem_singleton, S8] at hz_all
      rcases hz_all with hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hzr ⊢
      · exact absurd ((mem_neighborFinset G u r).mpr hzr.symm) hsnu
      · exact absurd ((mem_neighborFinset G v r).mpr hzr.symm) hrnv
      · exact hrw_u a (by simp) hzr
      · exact hrw_u b (by simp) hzr
      · exact hrw_u c (by simp) hzr
      · exact hrw_u d (by simp) hzr
      · by_cases h : a' = r
        · exact absurd rfl (h ▸ hzr.ne)
        · exact absurd hzr.symm (hsat a' (by simp [Q]) h h r hrQ)
      · by_cases h : b' = r
        · exact absurd rfl (h ▸ hzr.ne)
        · exact absurd hzr.symm (hsat b' (by simp [Q]) h h r hrQ)
      · by_cases h : c' = r
        · exact absurd rfl (h ▸ hzr.ne)
        · exact absurd hzr.symm (hsat c' (by simp [Q]) h h r hrQ)
      · by_cases h : d' = r
        · exact absurd rfl (h ▸ hzr.ne)
        · exact absurd hzr.symm (hsat d' (by simp [Q]) h h r hrQ)
    have := card_le_card hr_sub; rw [card_neighborFinset_eq_degree, hreg r, card_singleton] at this; omega
  -- r ~ s (since r's 3rd neighbor cannot be in C4, cannot be v, cannot be in Q \ {r, s}!)
  have h_rs_adj : G.Adj r s := by
    obtain ⟨wr, hwrC, hrwr, hrw_u⟩ := hQ_c4 r hrQ
    have hur : G.Adj u r := (mem_neighborFinset G u r).mp (by rw [hu_eq]; exact mem_sdiff.mpr ⟨hrQ, by simp [hrs]⟩)
    have hcard1 : (G.neighborFinset r \ {wr, u}).card = 1 := by
      have hwu : wr ≠ u := fun h => hu_nS (by
        simp only [mem_insert, mem_singleton] at hwrC
        rw [← h]; rcases hwrC with h' | h' | h' | h' <;> rw [h'] <;> simp [S8])
      rw [card_sdiff_of_subset (by intro t ht; rcases mem_insert.mp ht with h' | h' <;> [exact h' ▸ (mem_neighborFinset G r wr).mpr hrwr; exact (mem_singleton.mp h') ▸ (mem_neighborFinset G r u).mpr hur.symm]),
          card_neighborFinset_eq_degree, hreg r, card_pair hwu]
    obtain ⟨t, ht_eq⟩ := card_eq_one.mp hcard1
    have ⟨ht_m, ht_ne⟩ := mem_sdiff.mp (ht_eq ▸ mem_singleton_self t)
    simp only [mem_insert, mem_singleton, not_or] at ht_ne
    have hrt : G.Adj r t := (mem_neighborFinset G r t).mp ht_m
    have ht_all : t ∈ insert u (insert v S8) := huniv_all ▸ mem_univ t
    simp only [mem_insert, mem_singleton, S8] at ht_all
    have ht_s : t = s := by
      rcases ht_all with ht' | ht' | ht' | ht' | ht' | ht' | ht' | ht' | ht' | ht' <;> rw [ht'] at hrt ht_ne ⊢
      · exact absurd rfl ht_ne.2
      · exact absurd ((mem_neighborFinset G v r).mpr hrt.symm) hrnv
      · exact absurd (hrw_u a (by simp) hrt) ht_ne.1
      · exact absurd (hrw_u b (by simp) hrt) ht_ne.1
      · exact absurd (hrw_u c (by simp) hrt) ht_ne.1
      · exact absurd (hrw_u d (by simp) hrt) ht_ne.1
      · by_contra hns; exact hsat a' (by simp [Q]) hrt.ne.symm hns r hrQ hrt.symm
      · by_contra hns; exact hsat b' (by simp [Q]) hrt.ne.symm hns r hrQ hrt.symm
      · by_contra hns; exact hsat c' (by simp [Q]) hrt.ne.symm hns r hrQ hrt.symm
      · by_contra hns; exact hsat d' (by simp [Q]) hrt.ne.symm hns r hrQ hrt.symm
    exact ht_s ▸ hrt
  -- Rotate/reflect the 4-cycle so that r = a0', and s ∈ {b0', c0'}!
  have hrot : ∃ a0 b0 c0 d0 a0' b0' c0' d0' : W,
      ({a0, b0, c0, d0, a0', b0', c0', d0', u, v} : Finset W).card = 10 ∧
      G.Adj a0 b0 ∧ G.Adj b0 c0 ∧ G.Adj c0 d0 ∧ G.Adj d0 a0 ∧
      G.Adj a0 a0' ∧ G.Adj b0 b0' ∧ G.Adj c0 c0' ∧ G.Adj d0 d0' ∧
      Q = {a0', b0', c0', d0'} ∧ r = a0' ∧ (s = b0' ∨ s = c0') := by
    have hperm : ∀ (x0 x1 x2 x3 y0 y1 y2 y3 : W),
        ({x0, x1, x2, x3, y0, y1, y2, y3} : Finset W) = S8 →
        G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 → G.Adj x3 x0 →
        G.Adj x0 y0 → G.Adj x1 y1 → G.Adj x2 y2 → G.Adj x3 y3 →
        Q = {y0, y1, y2, y3} → r = y0 → s ≠ y0 →
        (s = y1 ∨ s = y2) →
        ∃ a0 b0 c0 d0 a0' b0' c0' d0' : W,
          ({a0, b0, c0, d0, a0', b0', c0', d0', u, v} : Finset W).card = 10 ∧
          G.Adj a0 b0 ∧ G.Adj b0 c0 ∧ G.Adj c0 d0 ∧ G.Adj d0 a0 ∧
          G.Adj a0 a0' ∧ G.Adj b0 b0' ∧ G.Adj c0 c0' ∧ G.Adj d0 d0' ∧
          Q = {a0', b0', c0', d0'} ∧ r = a0' ∧ (s = b0' ∨ s = c0') := by
      intro x0 x1 x2 x3 y0 y1 y2 y3 hS h01 h12 h23 h30 h00 h11 h22 h33 hQ hr _ hs12
      refine ⟨x0, x1, x2, x3, y0, y1, y2, y3, ?_, h01, h12, h23, h30, h00, h11, h22, h33, hQ, hr, hs12⟩
      have : ({x0, x1, x2, x3, y0, y1, y2, y3, u, v} : Finset W) = insert u (insert v S8) := by
        rw [← hS]; ext z; simp only [mem_insert, mem_singleton]
        constructor <;> rintro (hz | hz | hz | hz | hz | hz | hz | hz | hz | hz) <;> simp [hz]
      rw [this, card_insert_of_notMem (by simp [huv_ne, hu_nS]), card_insert_of_notMem hv_nS, hcard8]
    have hSQ : ∀ (x0 x1 x2 x3 y0 y1 y2 y3 : W),
        x0 ∈ ({a, b, c, d} : Finset W) → x1 ∈ ({a, b, c, d} : Finset W) →
        x2 ∈ ({a, b, c, d} : Finset W) → x3 ∈ ({a, b, c, d} : Finset W) →
        y0 ∈ Q → y1 ∈ Q → y2 ∈ Q → y3 ∈ Q →
        a ∈ ({x0, x1, x2, x3} : Finset W) → b ∈ ({x0, x1, x2, x3} : Finset W) →
        c ∈ ({x0, x1, x2, x3} : Finset W) → d ∈ ({x0, x1, x2, x3} : Finset W) →
        a' ∈ ({y0, y1, y2, y3} : Finset W) → b' ∈ ({y0, y1, y2, y3} : Finset W) →
        c' ∈ ({y0, y1, y2, y3} : Finset W) → d' ∈ ({y0, y1, y2, y3} : Finset W) →
        ({x0, x1, x2, x3, y0, y1, y2, y3} : Finset W) = S8 ∧ Q = {y0, y1, y2, y3} := by
      intro x0 x1 x2 x3 y0 y1 y2 y3 hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 ha_ b_ c_ d_ ha' b' c' d'
      constructor <;> ext z <;> simp only [S8, Q, mem_insert, mem_singleton] at hx0 hx1 hx2 hx3 hy0 hy1 hy2 hy3 ha_ b_ c_ d_ ha' b' c' d' ⊢ <;> constructor
      · rintro (hz | hz | hz | hz | hz | hz | hz | hz) <;> rw [hz]
        · rcases hx0 with h | h | h | h <;> simp [h]
        · rcases hx1 with h | h | h | h <;> simp [h]
        · rcases hx2 with h | h | h | h <;> simp [h]
        · rcases hx3 with h | h | h | h <;> simp [h]
        · rcases hy0 with h | h | h | h <;> simp [h]
        · rcases hy1 with h | h | h | h <;> simp [h]
        · rcases hy2 with h | h | h | h <;> simp [h]
        · rcases hy3 with h | h | h | h <;> simp [h]
      · rintro (hz | hz | hz | hz | hz | hz | hz | hz) <;> rw [hz]
        · rcases ha_ with h | h | h | h <;> simp [h]
        · rcases b_ with h | h | h | h <;> simp [h]
        · rcases c_ with h | h | h | h <;> simp [h]
        · rcases d_ with h | h | h | h <;> simp [h]
        · rcases ha' with h | h | h | h <;> simp [h]
        · rcases b' with h | h | h | h <;> simp [h]
        · rcases c' with h | h | h | h <;> simp [h]
        · rcases d' with h | h | h | h <;> simp [h]
      · rintro (hz | hz | hz | hz) <;> rw [hz]
        · exact ha'
        · exact b'
        · exact c'
        · exact d'
      · rintro (hz | hz | hz | hz) <;> rw [hz]
        · exact hy0
        · exact hy1
        · exact hy2
        · exact hy3
    have hS1 : ({a, d, c, b, a', d', c', b'} : Finset W) = S8 ∧ Q = {a', d', c', b'} :=
      hSQ a d c b a' d' c' b' (by simp) (by simp) (by simp) (by simp) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hS2 : ({b, a, d, c, b', a', d', c'} : Finset W) = S8 ∧ Q = {b', a', d', c'} :=
      hSQ b a d c b' a' d' c' (by simp) (by simp) (by simp) (by simp) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hS3 : ({b, c, d, a, b', c', d', a'} : Finset W) = S8 ∧ Q = {b', c', d', a'} :=
      hSQ b c d a b' c' d' a' (by simp) (by simp) (by simp) (by simp) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hS4 : ({c, d, a, b, c', d', a', b'} : Finset W) = S8 ∧ Q = {c', d', a', b'} :=
      hSQ c d a b c' d' a' b' (by simp) (by simp) (by simp) (by simp) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hS5 : ({c, b, a, d, c', b', a', d'} : Finset W) = S8 ∧ Q = {c', b', a', d'} :=
      hSQ c b a d c' b' a' d' (by simp) (by simp) (by simp) (by simp) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hS6 : ({d, a, b, c, d', a', b', c'} : Finset W) = S8 ∧ Q = {d', a', b', c'} :=
      hSQ d a b c d' a' b' c' (by simp) (by simp) (by simp) (by simp) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hS7 : ({d, c, b, a, d', c', b', a'} : Finset W) = S8 ∧ Q = {d', c', b', a'} :=
      hSQ d c b a d' c' b' a' (by simp) (by simp) (by simp) (by simp) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp [Q]) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    simp only [Q, mem_insert, mem_singleton] at hrQ hsQ
    rcases hrQ with hr' | hr' | hr' | hr'
    · rcases hsQ with hs' | hs' | hs' | hs'
      · exact absurd (hr'.trans hs'.symm) hrs
      · exact hperm a b c d a' b' c' d' rfl hab hbc hcd hda haa' hbb' hcc' hdd' rfl hr' (fun h => hrs (hr'.trans h.symm)) (Or.inl hs')
      · exact hperm a b c d a' b' c' d' rfl hab hbc hcd hda haa' hbb' hcc' hdd' rfl hr' (fun h => hrs (hr'.trans h.symm)) (Or.inr hs')
      · exact hperm a d c b a' d' c' b' hS1.1 hda.symm hcd.symm hbc.symm hab.symm haa' hdd' hcc' hbb' hS1.2 hr' (fun h => hrs (hr'.trans h.symm)) (Or.inl hs')
    · rcases hsQ with hs' | hs' | hs' | hs'
      · exact hperm b a d c b' a' d' c' hS2.1 hab.symm hda.symm hcd.symm hbc.symm hbb' haa' hdd' hcc' hS2.2 hr' (fun h => hrs (hr'.trans h.symm)) (Or.inl hs')
      · exact absurd (hr'.trans hs'.symm) hrs
      · exact hperm b c d a b' c' d' a' hS3.1 hbc hcd hda hab hbb' hcc' hdd' haa' hS3.2 hr' (fun h => hrs (hr'.trans h.symm)) (Or.inl hs')
      · exact hperm b c d a b' c' d' a' hS3.1 hbc hcd hda hab hbb' hcc' hdd' haa' hS3.2 hr' (fun h => hrs (hr'.trans h.symm)) (Or.inr hs')
    · rcases hsQ with hs' | hs' | hs' | hs'
      · exact hperm c d a b c' d' a' b' hS4.1 hcd hda hab hbc hcc' hdd' haa' hbb' hS4.2 hr' (fun h => hrs (hr'.trans h.symm)) (Or.inr hs')
      · exact hperm c b a d c' b' a' d' hS5.1 hbc.symm hab.symm hda.symm hcd.symm hcc' hbb' haa' hdd' hS5.2 hr' (fun h => hrs (hr'.trans h.symm)) (Or.inl hs')
      · exact absurd (hr'.trans hs'.symm) hrs
      · exact hperm c d a b c' d' a' b' hS4.1 hcd hda hab hbc hcc' hdd' haa' hbb' hS4.2 hr' (fun h => hrs (hr'.trans h.symm)) (Or.inl hs')
    · rcases hsQ with hs' | hs' | hs' | hs'
      · exact hperm d a b c d' a' b' c' hS6.1 hda hab hbc hcd hdd' haa' hbb' hcc' hS6.2 hr' (fun h => hrs (hr'.trans h.symm)) (Or.inl hs')
      · exact hperm d a b c d' a' b' c' hS6.1 hda hab hbc hcd hdd' haa' hbb' hcc' hS6.2 hr' (fun h => hrs (hr'.trans h.symm)) (Or.inr hs')
      · exact hperm d c b a d' c' b' a' hS7.1 hcd.symm hbc.symm hab.symm hda.symm hdd' hcc' hbb' haa' hS7.2 hr' (fun h => hrs (hr'.trans h.symm)) (Or.inl hs')
      · exact absurd (hr'.trans hs'.symm) hrs
  obtain ⟨a0, b0, c0, d0, a0', b0', c0', d0', hd10, h01, h12, h23, h30, h00, h11, h22, h33, hQ0, hr_eq, hs_case⟩ := hrot
  have hfv_of : ∀ (fv : Fin 10 → W), (∀ i j : Fin 10, i ≠ j → fv i ≠ fv j) →
      (∀ (nb : Fin 10 → Finset (Fin 10)) (co : Fin 10 → Fin 10 → Fin 3),
        (∀ i j, co i j = co j i) → (∀ i, (nb i).card = 3) →
        (∀ i, ∀ j ∈ nb i, ∀ k ∈ nb i, j ≠ k → co i j ≠ co i k) →
        (∀ i, ∀ j ∈ nb i, G.Adj (fv i) (fv j)) → HasThreeEdgeColoring M.ends) := by
    intro fv hinj nb co hsym hdeg hprop hf
    have hinj' : Function.Injective fv := fun i j h => by by_contra hne; exact hinj i j hne h
    exact color_from_nbrs M hnodbl nb co hsym hdeg hprop
      (Equiv.ofBijective fv ((Fintype.bijective_iff_injective_and_card fv).mpr ⟨hinj', by simp [hcard]⟩)) hf
  let fv : Fin 10 → W := ![a0, b0, c0, d0, a0', b0', c0', d0', u, v]
  have hfv_inj : ∀ i j : Fin 10, i ≠ j → fv i ≠ fv j := by
    let lst : List W := [a0, b0, c0, d0, a0', b0', c0', d0', u, v]
    have hnd : lst.Nodup := by
      have : lst.toFinset = {a0, b0, c0, d0, a0', b0', c0', d0', u, v} := by ext z; simp [lst]
      exact nodup_of_toFinset_card (by rw [this, hd10]; rfl)
    intro i j hij heq
    have : lst[i.val]'(by simpa [lst] using i.isLt) = lst[j.val]'(by simpa [lst] using j.isLt) := by
      fin_cases i <;> fin_cases j <;> simpa [fv, lst] using heq
    exact hij (Fin.ext (hnd.getElem_inj_iff.mp this))
  have h_adj_sdiff : ∀ (w x y : W), G.neighborFinset w = Q \ {y} → x ∈ Q → x ≠ y → G.Adj w x :=
    fun w x y hw hx hne => (mem_neighborFinset G w x).mp (by rw [hw]; exact mem_sdiff.mpr ⟨hx, by rwa [mem_singleton]⟩)
  rcases hs_case with hs_eq | hs_eq
  · -- Case 2a: r = a0', s = b0' => match t2aNbrs!
    have h_a0'b0' : G.Adj a0' b0' := by rw [← hr_eq, ← hs_eq]; exact h_rs_adj
    have hQ4 : ∀ i : Fin 10, (i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) → fv i ∈ Q := fun i hi => by
      rw [hQ0]; rcases hi with rfl | rfl | rfl | rfl <;> simp [fv]
    have hu_c0' : G.Adj u c0' := h_adj_sdiff u c0' b0' (hs_eq ▸ hu_eq) (hQ4 6 (by decide)) (hfv_inj 6 5 (by decide))
    have hu_d0' : G.Adj u d0' := h_adj_sdiff u d0' b0' (hs_eq ▸ hu_eq) (hQ4 7 (by decide)) (hfv_inj 7 5 (by decide))
    have hu_a0' : G.Adj u a0' := h_adj_sdiff u a0' b0' (hs_eq ▸ hu_eq) (hQ4 4 (by decide)) (hfv_inj 4 5 (by decide))
    have hv_c0' : G.Adj v c0' := h_adj_sdiff v c0' a0' (hr_eq ▸ hv_eq) (hQ4 6 (by decide)) (hfv_inj 6 4 (by decide))
    have hv_d0' : G.Adj v d0' := h_adj_sdiff v d0' a0' (hr_eq ▸ hv_eq) (hQ4 7 (by decide)) (hfv_inj 7 4 (by decide))
    have hv_b0' : G.Adj v b0' := h_adj_sdiff v b0' a0' (hr_eq ▸ hv_eq) (hQ4 5 (by decide)) (hfv_inj 5 4 (by decide))
    exact color_of_t2a M hcard hnodbl fv hfv_inj
      h01 h12 h23 h30 h00 h11 h22 h33 h_a0'b0' hu_a0' hu_c0' hu_d0' hv_b0' hv_c0' hv_d0'
  · -- Case 2b: r = a0', s = c0' => match t2bNbrs!
    have h_a0'c0' : G.Adj a0' c0' := by rw [← hr_eq, ← hs_eq]; exact h_rs_adj
    have hQ4 : ∀ i : Fin 10, (i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) → fv i ∈ Q := fun i hi => by
      rw [hQ0]; rcases hi with rfl | rfl | rfl | rfl <;> simp [fv]
    have hu_b0' : G.Adj u b0' := h_adj_sdiff u b0' c0' (hs_eq ▸ hu_eq) (hQ4 5 (by decide)) (hfv_inj 5 6 (by decide))
    have hu_d0' : G.Adj u d0' := h_adj_sdiff u d0' c0' (hs_eq ▸ hu_eq) (hQ4 7 (by decide)) (hfv_inj 7 6 (by decide))
    have hu_a0' : G.Adj u a0' := h_adj_sdiff u a0' c0' (hs_eq ▸ hu_eq) (hQ4 4 (by decide)) (hfv_inj 4 6 (by decide))
    have hv_b0' : G.Adj v b0' := h_adj_sdiff v b0' a0' (hr_eq ▸ hv_eq) (hQ4 5 (by decide)) (hfv_inj 5 4 (by decide))
    have hv_d0' : G.Adj v d0' := h_adj_sdiff v d0' a0' (hr_eq ▸ hv_eq) (hQ4 7 (by decide)) (hfv_inj 7 4 (by decide))
    have hv_c0' : G.Adj v c0' := h_adj_sdiff v c0' a0' (hr_eq ▸ hv_eq) (hQ4 6 (by decide)) (hfv_inj 6 4 (by decide))
    exact color_of_t2b M hcard hnodbl fv hfv_inj
      h01 h12 h23 h30 h00 h11 h22 h33 h_a0'c0' hu_a0' hu_b0' hu_d0' hv_b0' hv_c0' hv_d0'

/-- Helper: verify all 15 Petersen adjacencies from a map `gv : Fin 10 → W`. -/
private lemma pet_adj_of_15 {W : Type} (G : SimpleGraph W) (gv : Fin 10 → W)
    (h01 : G.Adj (gv 0) (gv 1)) (h12 : G.Adj (gv 1) (gv 2)) (h23 : G.Adj (gv 2) (gv 3))
    (h34 : G.Adj (gv 3) (gv 4)) (h40 : G.Adj (gv 4) (gv 0))
    (h05 : G.Adj (gv 0) (gv 5)) (h16 : G.Adj (gv 1) (gv 6)) (h27 : G.Adj (gv 2) (gv 7))
    (h38 : G.Adj (gv 3) (gv 8)) (h49 : G.Adj (gv 4) (gv 9))
    (h57 : G.Adj (gv 5) (gv 7)) (h68 : G.Adj (gv 6) (gv 8)) (h79 : G.Adj (gv 7) (gv 9))
    (h58 : G.Adj (gv 5) (gv 8)) (h69 : G.Adj (gv 6) (gv 9)) :
    ∀ i j : Fin 10, petAdjBool i j = true → G.Adj (gv i) (gv j) := by
  intro i j hij
  fin_cases i
  · rcases (by decide : ∀ j : Fin 10, petAdjBool 0 j = true → j = 1 ∨ j = 4 ∨ j = 5) j hij with h | h | h <;> rw [h]
    exacts [h01, h40.symm, h05]
  · rcases (by decide : ∀ j : Fin 10, petAdjBool 1 j = true → j = 0 ∨ j = 2 ∨ j = 6) j hij with h | h | h <;> rw [h]
    exacts [h01.symm, h12, h16]
  · rcases (by decide : ∀ j : Fin 10, petAdjBool 2 j = true → j = 1 ∨ j = 3 ∨ j = 7) j hij with h | h | h <;> rw [h]
    exacts [h12.symm, h23, h27]
  · rcases (by decide : ∀ j : Fin 10, petAdjBool 3 j = true → j = 2 ∨ j = 4 ∨ j = 8) j hij with h | h | h <;> rw [h]
    exacts [h23.symm, h34, h38]
  · rcases (by decide : ∀ j : Fin 10, petAdjBool 4 j = true → j = 3 ∨ j = 0 ∨ j = 9) j hij with h | h | h <;> rw [h]
    exacts [h34.symm, h40, h49]
  · rcases (by decide : ∀ j : Fin 10, petAdjBool 5 j = true → j = 0 ∨ j = 7 ∨ j = 8) j hij with h | h | h <;> rw [h]
    exacts [h05.symm, h57, h58]
  · rcases (by decide : ∀ j : Fin 10, petAdjBool 6 j = true → j = 1 ∨ j = 8 ∨ j = 9) j hij with h | h | h <;> rw [h]
    exacts [h16.symm, h68, h69]
  · rcases (by decide : ∀ j : Fin 10, petAdjBool 7 j = true → j = 2 ∨ j = 5 ∨ j = 9) j hij with h | h | h <;> rw [h]
    exacts [h27.symm, h57.symm, h79]
  · rcases (by decide : ∀ j : Fin 10, petAdjBool 8 j = true → j = 3 ∨ j = 5 ∨ j = 6) j hij with h | h | h <;> rw [h]
    exacts [h38.symm, h58.symm, h68.symm]
  · rcases (by decide : ∀ j : Fin 10, petAdjBool 9 j = true → j = 4 ∨ j = 6 ∨ j = 7) j hij with h | h | h <;> rw [h]
    exacts [h49.symm, h69.symm, h79.symm]

/-- A 10-vertex loopless simple cubic graph of girth ≥ 5 is isomorphic to the Petersen graph. -/
private lemma girth5_petersen {W E : Type} [Fintype W] [DecidableEq W]
    [Fintype E] [DecidableEq E] (M : CubicMulti W E) (hcard : Fintype.card W = 10)
    (hnodbl : ∀ e₁ e₂ : E, M.ends e₁ = M.ends e₂ → e₁ = e₂)
    (htf : ∀ a b c : W, (multiToSimple M).Adj a b → (multiToSimple M).Adj b c → ¬ (multiToSimple M).Adj a c)
    (hc4 : ¬ ∃ a b c d : W, a ≠ c ∧ b ≠ d ∧ (multiToSimple M).Adj a b ∧ (multiToSimple M).Adj b c ∧
      (multiToSimple M).Adj c d ∧ (multiToSimple M).Adj d a) :
    ∃ (fv : W ≃ Fin 10) (fe : E ≃ Fin 15),
      ∀ v e, v ∈ M.ends e ↔ fe e ∈ petInc (fv v) := by
  classical
  let G := multiToSimple M
  letI : DecidableRel G.Adj := Classical.decRel _
  have ⟨hreg, _⟩ := simple_of_no_double M hnodbl
  have hn4 : ∀ a b c d : W, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a :=
    fun a b c d hac hbd hab hbc hcd hda => hc4 ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
  have hv0 : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hv0
  obtain ⟨x1, x4, x5, hx14, hx15, hx45, hn0⟩ := three_nbrs G hreg v0
  have ha01 : G.Adj v0 x1 := (mem_neighborFinset G v0 x1).mp (hn0 ▸ by simp)
  have ha04 : G.Adj v0 x4 := (mem_neighborFinset G v0 x4).mp (hn0 ▸ by simp)
  have ha05 : G.Adj v0 x5 := (mem_neighborFinset G v0 x5).mp (hn0 ▸ by simp)
  obtain ⟨x2, x6, hx26, hx20, hx60, ha12, ha16, hn1⟩ := two_other_nbrs G hreg ha01
  obtain ⟨x3, x9, hx39, hx30, hx90, ha43, ha49, hn4_⟩ := two_other_nbrs G hreg ha04
  obtain ⟨x7, x8, hx78, hx70, hx80, ha57, ha58, hn5⟩ := two_other_nbrs G hreg ha05
  -- All 10 vertices are pairwise distinct (no triangles and no 4-cycles!)
  have hdis_n2 : ∀ {p q r s : W}, G.Adj v0 p → G.Adj v0 q → p ≠ q →
      G.Adj p r → G.Adj q s → r ≠ v0 → s ≠ v0 → r ≠ s := by
    intro p q r s h0p h0q hpq hpr hqs hr0 hs0 hrs; subst hrs
    exact hn4 v0 p r q hr0.symm hpq h0p hpr hqs.symm h0q.symm
  have hx_not_n1 : ∀ {p q r : W}, G.Adj v0 p → G.Adj v0 q → G.Adj p r → r ≠ q := by
    intro p q r h0p h0q hpr hrq; subst hrq
    exact htf v0 p r h0p hpr h0q
  have h23 := hdis_n2 ha01 ha04 hx14 ha12 ha43 hx20 hx30
  have h29 := hdis_n2 ha01 ha04 hx14 ha12 ha49 hx20 hx90
  have h63 := hdis_n2 ha01 ha04 hx14 ha16 ha43 hx60 hx30
  have h69 := hdis_n2 ha01 ha04 hx14 ha16 ha49 hx60 hx90
  have h27 := hdis_n2 ha01 ha05 hx15 ha12 ha57 hx20 hx70
  have h28 := hdis_n2 ha01 ha05 hx15 ha12 ha58 hx20 hx80
  have h67 := hdis_n2 ha01 ha05 hx15 ha16 ha57 hx60 hx70
  have h68 := hdis_n2 ha01 ha05 hx15 ha16 ha58 hx60 hx80
  have h37 := hdis_n2 ha04 ha05 hx45 ha43 ha57 hx30 hx70
  have h38 := hdis_n2 ha04 ha05 hx45 ha43 ha58 hx30 hx80
  have h97 := hdis_n2 ha04 ha05 hx45 ha49 ha57 hx90 hx70
  have h98 := hdis_n2 ha04 ha05 hx45 ha49 ha58 hx90 hx80
  let N2 : Finset W := {x2, x6, x3, x9, x7, x8}
  -- Every vertex in N2 has its 2 other neighbors in N2, NOT in its own pair (no triangles),
  -- and NOT both in the same other pair (no 4-cycles)!
  have h_in_N2 : ∀ {w p : W}, w ∈ N2 → G.Adj p w → p ∈ ({x1, x4, x5} : Finset W) →
      ∀ z, G.Adj w z → z ≠ p → z ∈ N2 := by
    intro w p hw hpw hp z hwz hzp
    have hne0 : z ≠ v0 := by
      intro hz0; rw [hz0] at hwz; simp only [mem_insert, mem_singleton] at hp
      rcases hp with hp | hp | hp <;> rw [hp] at hpw
      · exact htf v0 x1 w ha01 hpw hwz.symm
      · exact htf v0 x4 w ha04 hpw hwz.symm
      · exact htf v0 x5 w ha05 hpw hwz.symm
    have huniv : ({v0, x1, x4, x5, x2, x6, x3, x9, x7, x8} : Finset W) = univ := by
      apply eq_univ_of_card
      rw [card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨ha01.ne, ha04.ne, ha05.ne, hx20.symm, hx60.symm, hx30.symm, hx90.symm, hx70.symm, hx80.symm⟩),
          card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨hx14, hx15, ha12.ne, ha16.ne, (hx_not_n1 ha04 ha01 ha43).symm, (hx_not_n1 ha04 ha01 ha49).symm, (hx_not_n1 ha05 ha01 ha57).symm, (hx_not_n1 ha05 ha01 ha58).symm⟩),
          card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨hx45, (hx_not_n1 ha01 ha04 ha12).symm, (hx_not_n1 ha01 ha04 ha16).symm, ha43.ne, ha49.ne, (hx_not_n1 ha05 ha04 ha57).symm, (hx_not_n1 ha05 ha04 ha58).symm⟩),
          card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨(hx_not_n1 ha01 ha05 ha12).symm, (hx_not_n1 ha01 ha05 ha16).symm, (hx_not_n1 ha04 ha05 ha43).symm, (hx_not_n1 ha04 ha05 ha49).symm, ha57.ne, ha58.ne⟩),
          card_insert_of_notMem (by simp [hx26, h23, h29, h27, h28]),
          card_insert_of_notMem (by simp [h63, h69, h67, h68]),
          card_insert_of_notMem (by simp [hx39, h37, h38]),
          card_insert_of_notMem (by simp [h97, h98]),
          card_pair hx78, hcard]
    have hzm : z ∈ ({v0, x1, x4, x5, x2, x6, x3, x9, x7, x8} : Finset W) := huniv ▸ mem_univ z
    simp only [mem_insert, mem_singleton] at hzm
    have hne_w0 : v0 ≠ w := by
      intro h0; rw [← h0] at hw; simp only [N2, mem_insert, mem_singleton] at hw
      rcases hw with h | h | h | h | h | h <;> first | exact hx20 h.symm | exact hx60 h.symm | exact hx30 h.symm | exact hx90 h.symm | exact hx70 h.symm | exact hx80 h.symm
    rcases hzm with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
    · exact absurd hz hne0
    · exfalso; rw [hz] at hzp hwz; simp only [mem_insert, mem_singleton] at hp
      rcases hp with hp | hp | hp <;> rw [hp] at hzp hpw
      · exact hzp rfl
      · exact hn4 v0 x1 w x4 hne_w0 hx14 ha01 hwz.symm hpw.symm ha04.symm
      · exact hn4 v0 x1 w x5 hne_w0 hx15 ha01 hwz.symm hpw.symm ha05.symm
    · exfalso; rw [hz] at hzp hwz; simp only [mem_insert, mem_singleton] at hp
      rcases hp with hp | hp | hp <;> rw [hp] at hzp hpw
      · exact hn4 v0 x4 w x1 hne_w0 hx14.symm ha04 hwz.symm hpw.symm ha01.symm
      · exact hzp rfl
      · exact hn4 v0 x4 w x5 hne_w0 hx45 ha04 hwz.symm hpw.symm ha05.symm
    · exfalso; rw [hz] at hzp hwz; simp only [mem_insert, mem_singleton] at hp
      rcases hp with hp | hp | hp <;> rw [hp] at hzp hpw
      · exact hn4 v0 x5 w x1 hne_w0 hx15.symm ha05 hwz.symm hpw.symm ha01.symm
      · exact hn4 v0 x5 w x4 hne_w0 hx45.symm ha05 hwz.symm hpw.symm ha04.symm
      · exact hzp rfl
    · rw [hz]; simp [N2]
    · rw [hz]; simp [N2]
    · rw [hz]; simp [N2]
    · rw [hz]; simp [N2]
    · rw [hz]; simp [N2]
    · rw [hz]; simp [N2]
  -- Find the two neighbors of x2 in N2: one in {x3, x9}, one in {x7, x8}!
  obtain ⟨u2, v2, huv2, hu21, hv21, h2u, h2v, _⟩ := two_other_nbrs G hreg ha12
  have hu2N : u2 ∈ N2 := h_in_N2 (by simp [N2]) ha12 (by simp) u2 h2u hu21
  have hv2N : v2 ∈ N2 := h_in_N2 (by simp [N2]) ha12 (by simp) v2 h2v hv21
  have hsplit_pair : ∀ {z : W}, z ∈ N2 → G.Adj x2 z → (z = x3 ∨ z = x9) ∨ (z = x7 ∨ z = x8) := by
    intro z hz h2z; simp only [N2, mem_insert, mem_singleton] at hz
    rcases hz with hz | hz | hz | hz | hz | hz
    · rw [hz] at h2z; exact absurd rfl h2z.ne
    · rw [hz] at h2z; exact absurd h2z (htf x2 x1 x6 ha12.symm ha16)
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr hz)
  have h_not_both_49 : ∀ {z₁ z₂ : W}, G.Adj x2 z₁ → G.Adj x2 z₂ → z₁ ≠ z₂ →
      ((z₁ = x3 ∧ z₂ = x9) ∨ (z₁ = x9 ∧ z₂ = x3)) → False := by
    rintro z₁ z₂ h1 h2 _ (⟨hz1, hz2⟩ | ⟨hz1, hz2⟩)
    · rw [hz1] at h1; rw [hz2] at h2
      exact hn4 x2 x3 x4 x9 (hx_not_n1 ha01 ha04 ha12) hx39 h1 ha43.symm ha49 h2.symm
    · rw [hz1] at h1; rw [hz2] at h2
      exact hn4 x2 x9 x4 x3 (hx_not_n1 ha01 ha04 ha12) hx39.symm h1 ha49.symm ha43 h2.symm
  have h_not_both_58 : ∀ {z₁ z₂ : W}, G.Adj x2 z₁ → G.Adj x2 z₂ → z₁ ≠ z₂ →
      ((z₁ = x7 ∧ z₂ = x8) ∨ (z₁ = x8 ∧ z₂ = x7)) → False := by
    rintro z₁ z₂ h1 h2 _ (⟨hz1, hz2⟩ | ⟨hz1, hz2⟩)
    · rw [hz1] at h1; rw [hz2] at h2
      exact hn4 x2 x7 x5 x8 (hx_not_n1 ha01 ha05 ha12) hx78 h1 ha57.symm ha58 h2.symm
    · rw [hz1] at h1; rw [hz2] at h2
      exact hn4 x2 x8 x5 x7 (hx_not_n1 ha01 ha05 ha12) hx78.symm h1 ha58.symm ha57 h2.symm
  -- WLOG choose (y3, y9) = permutation of (x3, x9) and (y7, y8) = permutation of (x7, x8) with x2~y3, x2~y7!
  have hex_2 : ∃ y3 y9 y7 y8 : W,
      ((y3 = x3 ∧ y9 = x9) ∨ (y3 = x9 ∧ y9 = x3)) ∧
      ((y7 = x7 ∧ y8 = x8) ∨ (y7 = x8 ∧ y8 = x7)) ∧
      G.Adj x2 y3 ∧ G.Adj x2 y7 := by
    rcases hsplit_pair hu2N h2u with (hu | hu) | (hu | hu) <;>
      rcases hsplit_pair hv2N h2v with (hv | hv) | (hv | hv)
    · exact absurd (hu.trans hv.symm) huv2
    · exact (h_not_both_49 h2u h2v huv2 (Or.inl ⟨hu, hv⟩)).elim
    · exact ⟨x3, x9, x7, x8, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, hu ▸ h2u, hv ▸ h2v⟩
    · exact ⟨x3, x9, x8, x7, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, hu ▸ h2u, hv ▸ h2v⟩
    · exact (h_not_both_49 h2u h2v huv2 (Or.inr ⟨hu, hv⟩)).elim
    · exact absurd (hu.trans hv.symm) huv2
    · exact ⟨x9, x3, x7, x8, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, hu ▸ h2u, hv ▸ h2v⟩
    · exact ⟨x9, x3, x8, x7, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, hu ▸ h2u, hv ▸ h2v⟩
    · exact ⟨x3, x9, x7, x8, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, hv ▸ h2v, hu ▸ h2u⟩
    · exact ⟨x9, x3, x7, x8, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, hv ▸ h2v, hu ▸ h2u⟩
    · exact absurd (hu.trans hv.symm) huv2
    · exact (h_not_both_58 h2u h2v huv2 (Or.inl ⟨hu, hv⟩)).elim
    · exact ⟨x3, x9, x8, x7, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, hv ▸ h2v, hu ▸ h2u⟩
    · exact ⟨x9, x3, x8, x7, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, hv ▸ h2v, hu ▸ h2u⟩
    · exact (h_not_both_58 h2u h2v huv2 (Or.inr ⟨hu, hv⟩)).elim
    · exact absurd (hu.trans hv.symm) huv2
  obtain ⟨y3, y9, y7, y8, h39p, h78p, ha23, ha27⟩ := hex_2
  have ha4y3 : G.Adj x4 y3 := by rcases h39p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1]; rw [h1]] <;> assumption
  have ha4y9 : G.Adj x4 y9 := by rcases h39p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h2]; rw [h2]] <;> assumption
  have ha5y7 : G.Adj x5 y7 := by rcases h78p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1]; rw [h1]] <;> assumption
  have ha5y8 : G.Adj x5 y8 := by rcases h78p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h2]; rw [h2]] <;> assumption
  have hN2eq : N2 = {x2, x6, y3, y9, y7, y8} := by
    rcases h39p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h78p with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h1, h2, h3, h4]
    · rw [h1, h2, h3, h4]; ext z; simp only [N2, mem_insert, mem_singleton]; constructor <;> rintro (h | h | h | h | h | h) <;> simp [h]
    · rw [h1, h2, h3, h4]; ext z; simp only [N2, mem_insert, mem_singleton]; constructor <;> rintro (h | h | h | h | h | h) <;> simp [h]
    · rw [h1, h2, h3, h4]; ext z; simp only [N2, mem_insert, mem_singleton]; constructor <;> rintro (h | h | h | h | h | h) <;> simp [h]
  -- Remaining edges in N2 are forced uniquely: y3~y8, y7~y9, x6~y8, x6~y9!
  have h38_adj : G.Adj y3 y8 := by
    obtain ⟨p, q, hpq, hp4, hq4, h3p, h3q, _⟩ := two_other_nbrs G hreg ha4y3
    have hpN : p ∈ N2 := h_in_N2 (by rw [hN2eq]; simp) ha4y3 (by simp) p h3p hp4
    have hqN : q ∈ N2 := h_in_N2 (by rw [hN2eq]; simp) ha4y3 (by simp) q h3q hq4
    have hne_2 : ∀ z, G.Adj y3 z → z ≠ x2 → z ∈ N2 → z = y8 := by
      intro z h3z hz2 hzN; rw [hN2eq] at hzN; simp only [mem_insert, mem_singleton] at hzN
      rcases hzN with hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at h3z hz2 ⊢
      · exact absurd rfl hz2
      · exfalso; exact hn4 y3 x2 x1 x6 (hx_not_n1 ha04 ha01 ha4y3) hx26 ha23.symm ha12.symm ha16 h3z.symm
      · exact absurd rfl h3z.ne
      · exfalso; exact htf y3 x4 y9 ha4y3.symm ha4y9 h3z
      · exfalso; exact htf y3 x2 y7 ha23.symm ha27 h3z
    by_cases hp2 : p = x2
    · subst hp2; exact (hne_2 q h3q hpq.symm hqN) ▸ h3q
    · exact (hne_2 p h3p hp2 hpN) ▸ h3p
  have h79_adj : G.Adj y7 y9 := by
    obtain ⟨p, q, hpq, hp5, hq5, h7p, h7q, _⟩ := two_other_nbrs G hreg ha5y7
    have hpN : p ∈ N2 := h_in_N2 (by rw [hN2eq]; simp) ha5y7 (by simp) p h7p hp5
    have hqN : q ∈ N2 := h_in_N2 (by rw [hN2eq]; simp) ha5y7 (by simp) q h7q hq5
    have hne_2 : ∀ z, G.Adj y7 z → z ≠ x2 → z ∈ N2 → z = y9 := by
      intro z h7z hz2 hzN; rw [hN2eq] at hzN; simp only [mem_insert, mem_singleton] at hzN
      rcases hzN with hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at h7z hz2 ⊢
      · exact absurd rfl hz2
      · exfalso; exact hn4 y7 x2 x1 x6 (hx_not_n1 ha05 ha01 ha5y7) hx26 ha27.symm ha12.symm ha16 h7z.symm
      · exfalso; exact htf y7 x2 y3 ha27.symm ha23 h7z
      · exact absurd rfl h7z.ne
      · exfalso; exact htf y7 x5 y8 ha5y7.symm ha5y8 h7z
    by_cases hp2 : p = x2
    · subst hp2; exact (hne_2 q h7q hpq.symm hqN) ▸ h7q
    · exact (hne_2 p h7p hp2 hpN) ▸ h7p
  have h6_adj : G.Adj x6 y8 ∧ G.Adj x6 y9 := by
    obtain ⟨p, q, hpq, hp1, hq1, h6p, h6q, _⟩ := two_other_nbrs G hreg ha16
    have hpN : p ∈ N2 := h_in_N2 (by rw [hN2eq]; simp) ha16 (by simp) p h6p hp1
    have hqN : q ∈ N2 := h_in_N2 (by rw [hN2eq]; simp) ha16 (by simp) q h6q hq1
    have hmem : ∀ z, G.Adj x6 z → z ∈ N2 → z = y8 ∨ z = y9 := by
      intro z h6z hzN; rw [hN2eq] at hzN; simp only [mem_insert, mem_singleton] at hzN
      rcases hzN with hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at h6z ⊢
      · exfalso; exact htf x6 x1 x2 ha16.symm ha12 h6z
      · exact absurd rfl h6z.ne
      · exfalso; exact hn4 x6 x1 x2 y3 hx26.symm (hx_not_n1 ha04 ha01 ha4y3).symm ha16.symm ha12 ha23 h6z.symm
      · exact Or.inr rfl
      · exfalso; exact hn4 x6 x1 x2 y7 hx26.symm (hx_not_n1 ha05 ha01 ha5y7).symm ha16.symm ha12 ha27 h6z.symm
      · exact Or.inl rfl
    rcases hmem p h6p hpN with rfl | rfl <;> rcases hmem q h6q hqN with rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨h6p, h6q⟩
    · exact ⟨h6q, h6p⟩
    · exact absurd rfl hpq
  -- Build the explicit bijection fv : W ≃ Fin 10!
  let gv : Fin 10 → W := ![v0, x1, x2, y3, x4, x5, x6, y7, y8, y9]
  have hgv_inj : Function.Injective gv := by
    let lst : List W := [v0, x1, x2, y3, x4, x5, x6, y7, y8, y9]
    have hnd : lst.Nodup := by
      have hcard10 : ({v0, x1, x2, y3, x4, x5, x6, y7, y8, y9} : Finset W).card = 10 := by
        have h_all : ({v0, x1, x2, y3, x4, x5, x6, y7, y8, y9} : Finset W) = univ := by
          apply eq_univ_of_forall; intro z
          have hmem_z : z ∈ insert v0 (insert x1 (insert x4 (insert x5 N2))) := by
            have : insert v0 (insert x1 (insert x4 (insert x5 N2))) = univ := eq_univ_of_card _ (by
              rw [card_insert_of_notMem (by
                    simp only [N2, mem_insert, mem_singleton, not_or]
                    exact ⟨ha01.ne, ha04.ne, ha05.ne, hx20.symm, hx60.symm, hx30.symm, hx90.symm, hx70.symm, hx80.symm⟩),
                  card_insert_of_notMem (by
                    simp only [N2, mem_insert, mem_singleton, not_or]
                    exact ⟨hx14, hx15, ha12.ne, ha16.ne, (hx_not_n1 ha04 ha01 ha43).symm, (hx_not_n1 ha04 ha01 ha49).symm, (hx_not_n1 ha05 ha01 ha57).symm, (hx_not_n1 ha05 ha01 ha58).symm⟩),
                  card_insert_of_notMem (by
                    simp only [N2, mem_insert, mem_singleton, not_or]
                    exact ⟨hx45, (hx_not_n1 ha01 ha04 ha12).symm, (hx_not_n1 ha01 ha04 ha16).symm, ha43.ne, ha49.ne, (hx_not_n1 ha05 ha04 ha57).symm, (hx_not_n1 ha05 ha04 ha58).symm⟩),
                  card_insert_of_notMem (by
                    simp only [N2, mem_insert, mem_singleton, not_or]
                    exact ⟨(hx_not_n1 ha01 ha05 ha12).symm, (hx_not_n1 ha01 ha05 ha16).symm, (hx_not_n1 ha04 ha05 ha43).symm, (hx_not_n1 ha04 ha05 ha49).symm, ha57.ne, ha58.ne⟩),
                  card_insert_of_notMem (by simp [hx26, h23, h29, h27, h28]),
                  card_insert_of_notMem (by simp [h63, h69, h67, h68]),
                  card_insert_of_notMem (by simp [hx39, h37, h38]),
                  card_insert_of_notMem (by simp [h97, h98]),
                  card_pair hx78, hcard])
            exact this ▸ mem_univ z
          rw [hN2eq] at hmem_z
          simp only [mem_insert, mem_singleton] at hmem_z ⊢
          rcases hmem_z with h | h | h | h | h | h | h | h | h | h <;> simp [h]
        rw [h_all, card_univ, hcard]
      have : lst.toFinset = {v0, x1, x2, y3, x4, x5, x6, y7, y8, y9} := by ext z; simp [lst]
      exact nodup_of_toFinset_card (by rw [this, hcard10]; rfl)
    intro i j heq
    have : lst[i.val]'(by simpa [lst] using i.isLt) = lst[j.val]'(by simpa [lst] using j.isLt) := by
      fin_cases i <;> fin_cases j <;> simpa [gv, lst] using heq
    exact Fin.ext (hnd.getElem_inj_iff.mp this)
  let g : Fin 10 ≃ W := Equiv.ofBijective gv ((Fintype.bijective_iff_injective_and_card gv).mpr ⟨hgv_inj, by simp [hcard]⟩)
  let fv : W ≃ Fin 10 := g.symm
  have hpet_imp : ∀ i j : Fin 10, petAdjBool i j = true → G.Adj (g i) (g j) :=
    pet_adj_of_15 G gv ha01 ha12 ha23 ha4y3.symm ha04.symm ha05 ha16 ha27 h38_adj ha4y9 ha5y7 h6_adj.1 h79_adj ha5y8 h6_adj.2
  have hpet_iff : ∀ i j : Fin 10, petAdjBool i j = true ↔ G.Adj (g i) (g j) := by
    intro i j; constructor
    · exact hpet_imp i j
    · intro h
      have hsub : (univ.filter fun k : Fin 10 => petAdjBool i k = true).image g ⊆ G.neighborFinset (g i) := by
        intro w hw; obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
        exact (mem_neighborFinset G (g i) (g k)).mpr (hpet_imp i k (mem_filter.mp hk).2)
      have heq : (univ.filter fun k : Fin 10 => petAdjBool i k = true).image g = G.neighborFinset (g i) := by
        apply eq_of_subset_of_card_le hsub
        rw [card_image_of_injective _ g.injective, petAdj_card i, card_neighborFinset_eq_degree, hreg (g i)]
      have hgj : g j ∈ (univ.filter fun k : Fin 10 => petAdjBool i k = true).image g := by
        rw [heq]; exact (mem_neighborFinset G (g i) (g j)).mpr h
      obtain ⟨k, hk, hgk⟩ := mem_image.mp hgj
      rw [← g.injective hgk]; exact (mem_filter.mp hk).2
  -- Build the edge bijection fe : E ≃ Fin 15!
  let fe_fn : E → Fin 15 := fun e =>
    Sym2.lift ⟨fun x y => petEdgeOf (fv x) (fv y), fun x y => by
      have : ∀ a b : Fin 10, petEdgeOf a b = petEdgeOf b a := by decide
      exact this _ _⟩ (M.ends e)
  have hpet_ends_fe : ∀ e : E, petEnds (fe_fn e) = (M.ends e).map fv := by
    intro e
    induction h : M.ends e using Sym2.ind with
    | _ x y =>
    have hadj : G.Adj x y := ⟨e, h⟩
    have hpa : petAdjBool (fv x) (fv y) = true := (hpet_iff (fv x) (fv y)).mpr (by simpa [fv] using hadj)
    simp only [fe_fn, h, Sym2.lift_mk, Sym2.map_mk]
    exact petEnds_petEdgeOf (fv x) (fv y) hpa
  have hfe_inj : Function.Injective fe_fn := by
    intro e1 e2 hEq
    apply hnodbl
    apply Sym2.map.injective fv.injective
    rw [← hpet_ends_fe e1, ← hpet_ends_fe e2, hEq]
  have hEcard : Fintype.card E = 15 := by have := cubic_handshaking M; omega
  let fe : E ≃ Fin 15 := Equiv.ofBijective fe_fn ((Fintype.bijective_iff_injective_and_card fe_fn).mpr ⟨hfe_inj, by simp [hEcard]⟩)
  refine ⟨fv, fe, ?_⟩
  intro v e
  rw [← mem_petEnds_iff (fv v) (fe e)]
  change v ∈ M.ends e ↔ fv v ∈ petEnds (fe_fn e)
  rw [hpet_ends_fe e]
  constructor
  · intro h; exact Sym2.mem_map.mpr ⟨_, h, rfl⟩
  · intro h; rw [Sym2.mem_map] at h; obtain ⟨w, hw, hwe⟩ := h; exact fv.injective hwe ▸ hw

/-- Every 2-edge-connected loopless cubic multigraph on 10 vertices is either 3-edge-colorable
or isomorphic to the concrete Petersen incidence `petInc`. -/
lemma cubicMulti_10_color_or_petersen {W E : Type} [Fintype W] [DecidableEq W]
    [Fintype E] [DecidableEq E] (M : CubicMulti W E) (hcard : Fintype.card W = 10) :
    HasThreeEdgeColoring M.ends ∨
      ∃ (fv : W ≃ Fin 10) (fe : E ≃ Fin 15),
        ∀ v e, v ∈ M.ends e ↔ fe e ∈ petInc (fv v) := by
  classical
  -- Step 1: Double edge => reduce to 8 vertices => 3-edge-colorable!
  by_cases hdbl : ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ M.ends e₁ = M.ends e₂
  · left
    obtain ⟨e₁, e₂, hne, hEq⟩ := hdbl
    induction h : M.ends e₁ using Sym2.ind with
    | _ u v =>
    have huv : u ≠ v := fun hh => M.loopless e₁ (by rw [h, hh]; exact Sym2.mk_isDiag_iff.mpr rfl)
    exact color_of_double_edge M (by omega) u v huv e₁ e₂ hne h (hEq.symm.trans h)
      (fun W' E' _ _ _ _ M' hc' => color_le_eight 8 (by omega) W' E' M' (by omega))
  push_neg at hdbl
  have hnodbl : ∀ e₁ e₂ : E, M.ends e₁ = M.ends e₂ → e₁ = e₂ := fun e₁ e₂ h => by
    by_contra hne; exact hdbl e₁ e₂ hne h
  -- Step 2: Triangle => contract to 8 vertices => 3-edge-colorable!
  by_cases htri : ∃ u v w : W, ∃ euv evw ewu : E,
      u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ M.ends euv = s(u, v) ∧ M.ends evw = s(v, w) ∧ M.ends ewu = s(w, u)
  · left
    obtain ⟨u, v, w, euv, evw, ewu, huv, hvw, hwu, h1, h2, h3⟩ := htri
    exact color_of_triangle M (by omega) hnodbl u v w huv hvw hwu euv evw ewu h1 h2 h3
      (fun W' E' _ _ _ _ M' hc' => color_le_eight 8 (by omega) W' E' M' (by omega))
  let G := multiToSimple M
  letI : DecidableRel G.Adj := Classical.decRel _
  have ⟨hreg, _⟩ := simple_of_no_double M hnodbl
  have htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
    rintro a b c h1 h2 h3
    have h1' : G.Adj a b := h1; have h2' : G.Adj b c := h2; have h3' : G.Adj a c := h3
    obtain ⟨e1, he1⟩ := h1; obtain ⟨e2, he2⟩ := h2; obtain ⟨e3, he3⟩ := h3
    exact htri ⟨a, b, c, e1, e2, e3, h1'.ne, h2'.ne, h3'.ne.symm, he1, he2, he3.trans Sym2.eq_swap⟩
  -- Step 3: Does G contain a 4-cycle?
  by_cases hc4 : ∃ a b c d : W, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
  · left
    obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ := hc4
    have hcard_c4 : ({a, b, c, d} : Finset W).card = 4 := by
      rw [card_insert_of_notMem (by simp [hab.ne, hac, hda.ne.symm]),
          card_insert_of_notMem (by simp [hbc.ne, hbd]),
          card_pair hcd.ne]
    -- Find unique external neighbors a', b', c', d' outside {a, b, c, d}!
    have hext : ∀ p q r : W, q ≠ r → G.Adj p q → G.Adj p r →
        ∃ p' : W, p' ≠ q ∧ p' ≠ r ∧ p' ≠ p ∧ G.Adj p p' ∧ G.neighborFinset p = {q, r, p'} := by
      intro p q r hqr hpq hpr
      have hcard1 : (G.neighborFinset p \ {q, r}).card = 1 := by
        rw [card_sdiff_of_subset (by intro t ht; rcases mem_insert.mp ht with h | h <;> [exact h ▸ (mem_neighborFinset G p q).mpr hpq; exact (mem_singleton.mp h) ▸ (mem_neighborFinset G p r).mpr hpr]),
            card_neighborFinset_eq_degree, hreg p, card_pair hqr]
      obtain ⟨p', hp'⟩ := card_eq_one.mp hcard1
      have ⟨hm, hne⟩ := mem_sdiff.mp (hp' ▸ mem_singleton_self p')
      simp only [mem_insert, mem_singleton, not_or] at hne
      have ha : G.Adj p p' := (mem_neighborFinset G p p').mp hm
      refine ⟨p', hne.1, hne.2, ha.ne.symm, ha, ?_⟩
      ext t; constructor
      · intro ht
        by_cases h : t = q ∨ t = r
        · simp only [mem_insert, mem_singleton]; tauto
        · have : t ∈ G.neighborFinset p \ {q, r} := mem_sdiff.mpr ⟨ht, by simp [not_or.mp h]⟩
          rw [hp', mem_singleton] at this; simp [this]
      · intro ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with ht | ht | ht <;> rw [ht]
        · exact (mem_neighborFinset G p q).mpr hpq
        · exact (mem_neighborFinset G p r).mpr hpr
        · exact hm
    obtain ⟨a', ha'b, ha'd, ha'a, haa', hn_a⟩ := hext a b d hbd hab hda.symm
    obtain ⟨b', hb'a, hb'c, hb'b, hbb', hn_b⟩ := hext b a c hac hab.symm hbc
    obtain ⟨c', hc'b, hc'd, hc'c, hcc', hn_c⟩ := hext c b d hbd hbc.symm hcd
    obtain ⟨d', hd'a, hd'c, hd'd, hdd', hn_d⟩ := hext d a c hac hda hcd.symm
    have ha'c : a' ≠ c := fun h => htf b a c hab.symm (h ▸ haa') hbc
    have hb'd : b' ≠ d := fun h => htf a b d hab (h ▸ hbb') hda.symm
    have hc'a : c' ≠ a := fun h => htf b c a hbc (h ▸ hcc') hab.symm
    have hd'b : d' ≠ b := fun h => htf c d b hcd (h ▸ hdd') hbc.symm
    -- Adjacent external neighbors cannot coincide (triangle-free!)
    have ha'b' : a' ≠ b' := fun h => htf a b a' hab (h ▸ hbb') haa'
    have hb'c' : b' ≠ c' := fun h => htf b c b' hbc (h ▸ hcc') hbb'
    have hc'd' : c' ≠ d' := fun h => htf c d c' hcd (h ▸ hdd') hcc'
    have hd'a' : d' ≠ a' := fun h => htf d a d' hda (h ▸ haa') hdd'
    -- Case 3a: a' = c' => 5-vertex contraction!
    by_cases h_ac : a' = c'
    · subst h_ac
      exact color_of_c4_shared M hcard hnodbl htf a b c d a' hab hbc hcd hda haa' hcc' hac hbd ha'b ha'd
    -- Case 3b: b' = d' => 5-vertex contraction!
    by_cases h_bd : b' = d'
    · subst h_bd
      exact color_of_c4_shared M hcard hnodbl htf b c d a b' hbc hcd hda hab hbb' hdd' hbd hac.symm hb'c hb'a
    -- Case 3c: a', b', c', d' are all distinct!
    have hcard8 : ({a, b, c, d, a', b', c', d'} : Finset W).card = 8 := by
      rw [card_insert_of_notMem (by simp [hab.ne, hac, hda.ne.symm, ha'a.symm, hb'a.symm, hc'a.symm, hd'a.symm]),
          card_insert_of_notMem (by simp [hbc.ne, hbd, ha'b.symm, hb'b.symm, hc'b.symm, hd'b.symm]),
          card_insert_of_notMem (by simp [hcd.ne, ha'c.symm, hb'c.symm, hc'c.symm, hd'c.symm]),
          card_insert_of_notMem (by simp [ha'd.symm, hb'd.symm, hc'd.symm, hd'd.symm]),
          card_insert_of_notMem (by simp [ha'b', h_ac, hd'a'.symm]),
          card_insert_of_notMem (by simp [hb'c', h_bd]),
          card_pair hc'd']
    let S8 : Finset W := {a, b, c, d, a', b', c', d'}
    have hcard2 : (univ \ S8).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ S8), card_univ, hcard, hcard8]
    obtain ⟨u, v, huv_ne, hS2⟩ := card_eq_two.mp hcard2
    have hmem_u : u ∈ univ \ S8 := by rw [hS2]; simp
    have hmem_v : v ∈ univ \ S8 := by rw [hS2]; simp
    have ⟨_, hu_nS⟩ := mem_sdiff.mp hmem_u
    have ⟨_, hv_nS⟩ := mem_sdiff.mp hmem_v
    have hdist10 : ({a, b, c, d, a', b', c', d', u, v} : Finset W).card = 10 := by
      have : ({a, b, c, d, a', b', c', d', u, v} : Finset W) = insert u (insert v S8) := by
        ext z; simp only [S8, mem_insert, mem_singleton]
        constructor <;> rintro (h | h | h | h | h | h | h | h | h | h) <;> simp [h]
      rw [this, card_insert_of_notMem (by simp [huv_ne, hu_nS]), card_insert_of_notMem hv_nS, hcard8]
    by_cases huv_adj : G.Adj u v
    · exact color_c4_adj_uv M hcard hnodbl htf a b c d a' b' c' d' u v hdist10
        hab hbc hcd hda haa' hbb' hcc' hdd' huv_adj
    · exact color_c4_nonadj_uv M hcard hnodbl htf a b c d a' b' c' d' u v hdist10
        hab hbc hcd hda haa' hbb' hcc' hdd' huv_adj
  · exact Or.inr (girth5_petersen M hcard hnodbl htf hc4)

end Arxiv260706396H2Proof

/-! ### Part 6: Suppressing degree-2 vertices of `G` and final theorem -/

section Suppression

open Arxiv260706396H2Proof

/-- In a graph where `v` has degree 2 and is adjacent to `prev`, there is a unique other neighbor. -/
private lemma next_deg2_existsUnique {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {prev cur : V}
    (h : G.Adj prev cur) (h2 : G.degree cur = 2) :
    ∃! nxt : V, G.Adj cur nxt ∧ nxt ≠ prev := by
  have hc : (G.neighborFinset cur \ {prev}).card = 1 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr ((mem_neighborFinset G cur prev).mpr h.symm)),
        card_neighborFinset_eq_degree, h2, card_singleton]
  obtain ⟨nxt, hnxt⟩ := card_eq_one.mp hc
  have ⟨hm, hne⟩ := mem_sdiff.mp (hnxt ▸ mem_singleton_self nxt)
  refine ⟨nxt, ⟨(mem_neighborFinset G cur nxt).mp hm, mem_singleton.not.mp hne⟩, ?_⟩
  intro y ⟨hya, hyne⟩
  have : y ∈ G.neighborFinset cur \ {prev} :=
    mem_sdiff.mpr ⟨(mem_neighborFinset G cur y).mpr hya, by simp [hyne]⟩
  rw [hnxt, mem_singleton] at this
  exact this

/-- A maximal chain of degree-2 vertices between two degree-3 vertices, represented as a `List V`. -/
private def IsFullChain {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : List V) : Prop :=
  ∃ (h2 : 2 ≤ L.length),
    G.degree (L[0]'(by omega)) = 3 ∧
    G.degree (L[L.length - 1]'(by omega)) = 3 ∧
    (∀ i, (hi : i + 1 < L.length) → G.Adj (L[i]'(by omega)) (L[i + 1]'hi)) ∧
    (∀ i, 0 < i → (hi : i + 1 < L.length) → G.degree (L[i]'(by omega)) = 2) ∧
    (∀ i, (hi : i + 2 < L.length) → L[i]'(by omega) ≠ L[i + 2]'hi)

private lemma isFullChain_reverse {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : List V} (h : IsFullChain G L) :
    IsFullChain G L.reverse := by
  obtain ⟨h2, hfirst, hlast, hadj, hmid, hnb⟩ := h
  have hlen : L.reverse.length = L.length := List.length_reverse
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : L.reverse[0]'(by omega) = L[L.length - 1]'(by omega) := by simp [List.getElem_reverse]
    rw [h1]; exact hlast
  · have h1 : L.reverse[L.reverse.length - 1]'(by omega) = L[0]'(by omega) := by
      simp [List.getElem_reverse, hlen]
    rw [h1]; exact hfirst
  · intro i hi
    have hi' : i + 1 < L.length := by omega
    simp only [List.getElem_reverse]
    have hidx : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
    have hstep := hadj (L.length - 1 - (i + 1)) (by omega)
    simpa [hidx] using hstep.symm
  · intro i h0 hi
    convert hmid (L.length - 1 - i) (by omega) (by omega) using 2
    exact List.getElem_reverse (by omega)
  · intro i hi
    simp only [List.getElem_reverse]
    have hidx : L.length - 1 - (i + 2) + 2 = L.length - 1 - i := by omega
    have hne := hnb (L.length - 1 - (i + 2)) (by omega)
    intro hEq
    apply hne
    simpa [hidx] using hEq.symm

/-- Two `IsFullChain`s starting with the same directed edge `(a, b)` are equal. -/
private lemma isFullChain_unique_start {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L₁ L₂ : List V}
    (h1 : IsFullChain G L₁) (h2 : IsFullChain G L₂)
    (he0 : L₁[0]'(by obtain ⟨h, _⟩ := h1; omega) = L₂[0]'(by obtain ⟨h, _⟩ := h2; omega))
    (he1 : L₁[1]'(by obtain ⟨h, _⟩ := h1; omega) = L₂[1]'(by obtain ⟨h, _⟩ := h2; omega)) :
    L₁ = L₂ := by
  obtain ⟨hl1, _, hlast1, hadj1, hmid1, hnb1⟩ := h1
  obtain ⟨hl2, _, hlast2, hadj2, hmid2, hnb2⟩ := h2
  have hagree : ∀ k, (hk1 : k < L₁.length) → (hk2 : k < L₂.length) → L₁[k]'hk1 = L₂[k]'hk2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => intro _ _; exact he0
      | 1 => intro _ _; exact he1
      | k + 2 =>
        intro hk1 hk2
        have hprev : L₁[k]'(by omega) = L₂[k]'(by omega) := ih k (by omega) (by omega) (by omega)
        have hcur : L₁[k + 1]'(by omega) = L₂[k + 1]'(by omega) := ih (k + 1) (by omega) (by omega) (by omega)
        have hdeg : G.degree (L₁[k + 1]'(by omega)) = 2 := hmid1 (k + 1) (by omega) (by omega)
        have ⟨_, _, huniq⟩ := next_deg2_existsUnique G (hadj1 k (by omega)) hdeg
        have ha1 : G.Adj (L₁[k + 1]'(by omega)) (L₁[k + 2]'hk1) := hadj1 (k + 1) hk1
        have ha2 : G.Adj (L₁[k + 1]'(by omega)) (L₂[k + 2]'hk2) := by
          rw [hcur]; exact hadj2 (k + 1) hk2
        have hn1 : L₁[k + 2]'hk1 ≠ L₁[k]'(by omega) := (hnb1 k hk1).symm
        have hn2 : L₂[k + 2]'hk2 ≠ L₁[k]'(by omega) := by
          rw [hprev]; exact (hnb2 k hk2).symm
        exact (huniq _ ⟨ha1, hn1⟩).trans (huniq _ ⟨ha2, hn2⟩).symm
  have hlen : L₁.length = L₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1' := hlast1
      have h2' := hmid2 (L₁.length - 1) (by omega) (by omega)
      rw [← hagree (L₁.length - 1) (by omega) (by omega)] at h2'
      omega
    · have h1' := hmid1 (L₂.length - 1) (by omega) (by omega)
      have h2' := hlast2
      rw [hagree (L₂.length - 1) (by omega) (by omega)] at h1'
      omega
  apply List.ext_getElem hlen
  intro i h1' h2'
  exact hagree i h1' h2'

/-- Forward-stepping sequence from `(prev, cur)` while vertices have degree 2. -/
private noncomputable def walkSeq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h23 : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (prev cur : V) (h : G.Adj prev cur) : ℕ → {p : V × V // G.Adj p.1 p.2}
  | 0 => ⟨(prev, cur), h⟩
  | k + 1 =>
    let q := walkSeq G h23 prev cur h k
    if h2 : G.degree q.1.2 = 2 then
      let nxt := Classical.choose (next_deg2_existsUnique G q.2 h2)
      ⟨(q.1.2, nxt), (Classical.choose_spec (next_deg2_existsUnique G q.2 h2)).1.1⟩
    else q

/-- For any edge `(prev, cur)` with `deg prev = 3`, `walkSeq` hits a degree-3 vertex,
producing a unique `IsFullChain` starting with `[prev, cur]`. -/
private lemma exists_fullChain_of_deg3 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h23 : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    {prev cur : V} (h : G.Adj prev cur) (hp3 : G.degree prev = 3) :
    ∃ (L : List V) (hL : IsFullChain G L),
      L[0]'(by have := hL.1; omega) = prev ∧ L[1]'(by have := hL.1; omega) = cur := by
  classical
  let ws := walkSeq G h23 prev cur h
  let v : ℕ → V := fun k => match k with
    | 0 => prev
    | k + 1 => (ws k).1.2
  have hv0 : v 0 = prev := rfl
  have hv1 : v 1 = cur := rfl
  have hstep_deg2 : ∀ k, (∀ j, 1 ≤ j → j ≤ k → G.degree (v j) = 2) → G.degree (v (k + 1)) = 2 →
      G.Adj (v (k + 1)) (v (k + 2)) ∧ v (k + 2) ≠ v k := by
    intro k hprev2 h2
    have hws_val : (ws (k + 1)).1 =
        ((ws k).1.2, Classical.choose (next_deg2_existsUnique G (ws k).2 h2)) := by
      dsimp only [ws, walkSeq]; rw [dif_pos h2]
    have hpair : (ws k).1.1 = v k := by
      cases k with
      | zero => rfl
      | succ k =>
        have hk2 : G.degree (ws k).1.2 = 2 := hprev2 (k + 1) (by omega) (by omega)
        simp [ws, walkSeq, hk2, v]
    have hspec := (Classical.choose_spec (next_deg2_existsUnique G (ws k).2 h2)).1
    exact ⟨by simpa [v, hws_val] using hspec.1, by simpa [v, hws_val, hpair] using hspec.2⟩
  -- Wait: if deg(v (k+1)) = 2 for all k, then by pigeonhole on Fintype V, there exist i < j with v i = v j!
  have hhit : ∃ k : ℕ, 1 ≤ k ∧ G.degree (v k) = 3 := by
    by_contra hno
    push Not at hno
    have hall2 : ∀ k : ℕ, 1 ≤ k → G.degree (v k) = 2 := by
      intro k hk; rcases h23 (v k) with h2 | h3
      · exact h2
      · exact absurd h3 (hno k hk)
    have hpair_eq : ∀ k : ℕ, (ws k).1.1 = v k := by
      intro k; cases k with
      | zero => rfl
      | succ k => simp [ws, walkSeq, hall2 (k + 1) (by omega), v]
    have hrep : ∃ j : ℕ, ∃ i < j, v i = v j := by
      have : ¬ Function.Injective v := fun hinj => by
        have := Finite.of_injective v hinj
        exact @Infinite.not_finite ℕ _ this
      unfold Function.Injective at this; push Not at this
      obtain ⟨a, b, hab, hne⟩ := this
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact ⟨b, a, h, hab⟩
      · exact ⟨a, b, h, hab.symm⟩
    let j := Nat.find hrep
    obtain ⟨i, hij, hvi⟩ := Nat.find_spec hrep
    have hmin : ∀ j' < j, ∀ i' < j', v i' ≠ v j' := fun j' hj' i' hi' hEq =>
      Nat.find_min hrep hj' ⟨i', hi', hEq⟩
    have hi_pos : 1 ≤ i := by
      by_contra h0; have : i = 0 := by omega
      subst this; have := hall2 j (by omega); rw [← hvi, hv0, hp3] at this; omega
    have hj_step : G.Adj (v (j - 1)) (v j) := by
      have hws_j : (ws (j - 1)).1 = (v (j - 1), v j) := by
        ext
        · exact hpair_eq (j - 1)
        · have : j = (j - 1) + 1 := by omega
          rw [this]; rfl
      simpa [hws_j] using (ws (j - 1)).2
    have hi_prev : G.Adj (v i) (v (i - 1)) := by
      have hws_i : (ws (i - 1)).1 = (v (i - 1), v i) := by
        ext
        · exact hpair_eq (i - 1)
        · have : i = (i - 1) + 1 := by omega
          rw [this]; rfl
      exact (by simpa [hws_i] using (ws (i - 1)).2 : G.Adj (v (i - 1)) (v i)).symm
    have hstep_i : G.Adj (v i) (v (i + 1)) ∧ v (i + 1) ≠ v (i - 1) := by
      have hi1 : (i - 1) + 1 = i := by omega
      have hi2 : (i - 1) + 2 = i + 1 := by omega
      have hs := hstep_deg2 (i - 1) (fun t ht _ => hall2 t ht) (by rw [hi1]; exact hall2 i hi_pos)
      rwa [hi1, hi2] at hs
    obtain ⟨hi_next, hi_nb⟩ := hstep_i
    have hnbr_i : G.neighborFinset (v i) = {v (i - 1), v (i + 1)} := by
      apply Eq.symm; apply eq_of_subset_of_card_le
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [mem_neighborFinset, hi_prev, hi_next]
      · rw [card_pair hi_nb.symm, card_neighborFinset_eq_degree, hall2 i hi_pos]
    have hmem : v (j - 1) ∈ ({v (i - 1), v (i + 1)} : Finset V) :=
      hnbr_i ▸ (mem_neighborFinset G (v i) (v (j - 1))).mpr (hvi ▸ hj_step.symm)
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with hEq | hEq
    · exact hmin (j - 1) (by omega) (i - 1) (by omega) hEq.symm
    · by_cases hj1 : j = i + 1
      · have hprev : v (j - 1) = v i := by congr 1; omega
        exact hj_step.ne (hprev.trans hvi)
      · by_cases hjeq : i + 1 = j - 1
        · have hj_eq : j = i + 2 := by omega
          have hnb2 := (hstep_deg2 i (fun t ht _ => hall2 t ht) (hall2 (i + 1) (by omega))).2
          exact hnb2 (hj_eq ▸ hvi.symm)
        · exact hmin (j - 1) (by omega) (i + 1) (by omega) hEq.symm
  let m := Nat.find hhit
  have ⟨hm1, hm3⟩ := Nat.find_spec hhit
  have hmid2 : ∀ k, 1 ≤ k → k < m → G.degree (v k) = 2 := by
    intro k hk1 hkm
    rcases h23 (v k) with h2 | h3
    · exact h2
    · exact absurd ⟨hk1, h3⟩ (Nat.find_min hhit hkm)
  have hpair_eq_m : ∀ k, k < m → (ws k).1.1 = v k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k _ => intro hk; simp [ws, walkSeq, hmid2 (k + 1) (by omega) (by omega), v]
  let L : List V := (List.range (m + 1)).map v
  have hLlen : L.length = m + 1 := by simp [L]
  refine ⟨L, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, by simp [L, hv0], by simp [L, hv1]⟩
  · have h0_eq : L[0]'(by omega) = prev := by simp [L, hv0]
    rw [h0_eq]; exact hp3
  · have hm_eq : L[L.length - 1]'(by omega) = v m := by
      simp only [L, List.getElem_map, List.getElem_range, hLlen, Nat.add_sub_cancel]
    rw [hm_eq]; exact hm3
  · intro i hi
    have him : i < m := by omega
    simp only [L, List.getElem_map, List.getElem_range]
    have hws_i : (ws i).1 = (v i, v (i + 1)) := by
      ext
      · exact hpair_eq_m i him
      · rfl
    simpa [hws_i] using (ws i).2
  · intro i hi0 hi
    have hvi : L[i]'(by omega) = v i := by simp [L]
    rw [hvi]; exact hmid2 i (by omega) (by omega)
  · intro i hi
    have him : i + 1 < m := by omega
    simp only [L, List.getElem_map, List.getElem_range]
    have h2 := hmid2 (i + 1) (by omega) him
    have hws_val : (ws (i + 1)).1 =
        ((ws i).1.2, Classical.choose (next_deg2_existsUnique G (ws i).2 h2)) := by
      dsimp only [ws, walkSeq]; rw [dif_pos h2]
    have hspec := (Classical.choose_spec (next_deg2_existsUnique G (ws i).2 h2)).1
    have hne : v (i + 2) ≠ v i := by
      have : (ws i).1.1 = v i := hpair_eq_m i (by omega)
      simpa [v, hws_val, this] using hspec.2
    exact hne.symm

/-- Edge list of a vertex chain `L`. -/
private def chainEdges {V : Type} (L : List V) : List (Sym2 V) :=
  L.zipWith (fun a b => s(a, b)) L.tail

private lemma mem_chainEdges_iff {V : Type} {L : List V} {e : Sym2 V} :
    e ∈ chainEdges L ↔ ∃ i, ∃ (hi : i + 1 < L.length), e = s(L[i]'(by omega), L[i + 1]'hi) := by
  simp only [chainEdges, List.mem_iff_getElem, List.length_zipWith, List.length_tail,
             List.getElem_zipWith, List.getElem_tail]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩

private lemma mem_chainEdges_reverse {V : Type} {L : List V} {e : Sym2 V} :
    e ∈ chainEdges L.reverse ↔ e ∈ chainEdges L := by
  have hgc : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a = b → L[a]'ha = L[b]'hb := by
    intro _ _ _ _ h; subst h; rfl
  simp only [mem_chainEdges_iff, List.length_reverse, List.getElem_reverse]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨L.length - 1 - (i + 1), by omega, ?_⟩
    rw [Sym2.eq_swap]; congr 1
    exact hgc _ _ (by omega)
  · rintro ⟨i, hi, rfl⟩
    refine ⟨L.length - 1 - (i + 1), by omega, ?_⟩
    rw [Sym2.eq_swap]; congr 1 <;> exact hgc _ _ (by omega)

private lemma chainEdges_subset_edgeSet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L : List V} (h : IsFullChain G L)
    {e : Sym2 V} (he : e ∈ chainEdges L) : e ∈ G.edgeFinset := by
  obtain ⟨_, _, _, hadj, _, _⟩ := h
  obtain ⟨i, hi, rfl⟩ := mem_chainEdges_iff.mp he
  exact mem_edgeFinset.mpr (hadj i hi)

/-- Any two `IsFullChain`s sharing an edge are either equal or reverses of each other! -/
private lemma isFullChain_eq_or_reverse_of_mem {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L₁ L₂ : List V}
    (h1 : IsFullChain G L₁) (h2 : IsFullChain G L₂)
    {e : Sym2 V} (he1 : e ∈ chainEdges L₁) (he2 : e ∈ chainEdges L₂) :
    L₁ = L₂ ∨ L₁ = L₂.reverse := by
  -- Helper: if L₁ and L₂ agree on a directed edge (L₁[i], L₁[i+1]) = (L₂[j], L₂[j+1]), then L₁ = L₂!
  have hdir : ∀ {A B : List V}, IsFullChain G A → IsFullChain G B →
      ∀ i j, (hi : i + 1 < A.length) → (hj : j + 1 < B.length) →
        A[i]'(by omega) = B[j]'(by omega) → A[i + 1]'hi = B[j + 1]'hj → A = B := by
    intro A B hA hB i j hi hj h0 h1
    obtain ⟨hA2, hA0, hAlast, hAadj, hAmid, hAnb⟩ := hA
    obtain ⟨hB2, hB0, hBlast, hBadj, hBmid, hBnb⟩ := hB
    -- Go backward from (i, j) to prove i = j!
    have hback : ∀ d, d ≤ i → d ≤ j →
        A[i - d]'(by omega) = B[j - d]'(by omega) ∧ A[i + 1 - d]'(by omega) = B[j + 1 - d]'(by omega) := by
      intro d; induction d with
      | zero => intro _ _; exact ⟨h0, h1⟩
      | succ d ih =>
        intro hdi hdj
        have ⟨hc, hn⟩ := ih (by omega) (by omega)
        have hdeg : G.degree (A[i - d]'(by omega)) = 2 := hAmid (i - d) (by omega) (by omega)
        have ⟨_, _, huniq⟩ := next_deg2_existsUnique G (hAadj (i - d) (by omega)).symm hdeg
        have ha1 : G.Adj (A[i - d]'(by omega)) (A[i - (d + 1)]'(by omega)) := by
          simpa [show i - (d + 1) + 1 = i - d by omega] using (hAadj (i - (d + 1)) (by omega)).symm
        have ha2 : G.Adj (A[i - d]'(by omega)) (B[j - (d + 1)]'(by omega)) := by
          rw [hc]; simpa [show j - (d + 1) + 1 = j - d by omega] using (hBadj (j - (d + 1)) (by omega)).symm
        have hne1 : A[i - (d + 1)]'(by omega) ≠ A[i - d + 1]'(by omega) := by
          simpa [show i - (d + 1) + 2 = i - d + 1 by omega] using hAnb (i - (d + 1)) (by omega)
        have hne2 : B[j - (d + 1)]'(by omega) ≠ A[i - d + 1]'(by omega) := by
          have : B[j - d + 1]'(by omega) = A[i - d + 1]'(by omega) := by
            simpa [show i + 1 - d = i - d + 1 by omega, show j + 1 - d = j - d + 1 by omega] using hn.symm
          rw [← this]
          simpa [show j - (d + 1) + 2 = j - d + 1 by omega] using hBnb (j - (d + 1)) (by omega)
        have heq_prev := (huniq _ ⟨ha1, hne1⟩).trans (huniq _ ⟨ha2, hne2⟩).symm
        exact ⟨heq_prev, by simpa [show i + 1 - (d + 1) = i - d by omega, show j + 1 - (d + 1) = j - d by omega] using hc⟩
    have hij : i = j := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h0' := (hback i le_rfl (by omega)).1
        simp only [Nat.sub_self] at h0'
        have hd3 := hA0; rw [h0'] at hd3
        have hd2 := hBmid (j - i) (by omega) (by omega)
        omega
      · have h0' := (hback j (by omega) le_rfl).1
        simp only [Nat.sub_self] at h0'
        have hd3 := hB0; rw [← h0'] at hd3
        have hd2 := hAmid (i - j) (by omega) (by omega)
        omega
    subst hij
    have hb := hback i le_rfl le_rfl
    simp only [Nat.sub_self] at hb
    exact isFullChain_unique_start G ⟨hA2, hA0, hAlast, hAadj, hAmid, hAnb⟩
      ⟨hB2, hB0, hBlast, hBadj, hBmid, hBnb⟩ hb.1 (by simpa [show i + 1 - i = 1 by omega] using hb.2)
  obtain ⟨i, hi, rfl⟩ := mem_chainEdges_iff.mp he1
  obtain ⟨j, hj, hEq⟩ := mem_chainEdges_iff.mp he2
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
  · exact Or.inl (hdir h1 h2 i j hi hj ha0 ha1)
  · right
    have hrev := isFullChain_reverse G h2
    have hlen : L₂.reverse.length = L₂.length := List.length_reverse
    apply hdir h1 hrev i (L₂.length - 1 - (j + 1)) hi (by omega)
    · simpa [List.getElem_reverse, show L₂.length - 1 - (L₂.length - 1 - (j + 1)) = j + 1 by omega] using ha0
    · simpa [List.getElem_reverse, show L₂.length - 1 - (L₂.length - 1 - (j + 1) + 1) = j by omega] using ha1

private lemma walk_adj_getElem {V : Type} {G : SimpleGraph V} {x y : V} (r : G.Walk x y) :
    ∀ i (hi : i + 1 < r.support.length), G.Adj (r.support[i]'(by omega)) (r.support[i + 1]'hi) := by
  induction r with
  | nil => intro i hi; simp at hi
  | cons hxy r ih =>
    intro i hi; cases i with
    | zero =>
      cases r with
      | nil => exact hxy
      | cons _ _ => exact hxy
    | succ i => exact ih i (by simpa using hi)

private lemma walk_getElem_zero {V : Type} {G : SimpleGraph V} {x y : V} (r : G.Walk x y) :
    r.support[0]'(by rw [Walk.length_support]; omega) = x := by
  cases r <;> rfl

private lemma walk_getElem_last {V : Type} {G : SimpleGraph V} {x y : V} (r : G.Walk x y) :
    r.support[r.length]'(by rw [Walk.length_support]; omega) = y := by
  induction r with
  | nil => rfl
  | cons _ r ih => simpa using ih

/-- Every edge of `G` belongs to some `IsFullChain`! -/
private lemma exists_fullChain_of_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h23 : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (hconn : G.Connected) (hWne : ∃ v : V, G.degree v = 3)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∃ L : List V, IsFullChain G L ∧ e ∈ chainEdges L := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := mem_edgeFinset.mp he
  by_cases ha3 : G.degree a = 3
  · obtain ⟨L, hL, h0, h1⟩ := exists_fullChain_of_deg3 G h23 hab ha3
    exact ⟨L, hL, mem_chainEdges_iff.mpr ⟨0, by obtain ⟨h, _⟩ := hL; omega, by simp [h0, h1]⟩⟩
  by_cases hb3 : G.degree b = 3
  · obtain ⟨L, hL, h0, h1⟩ := exists_fullChain_of_deg3 G h23 hab.symm hb3
    exact ⟨L, hL, mem_chainEdges_iff.mpr ⟨0, by obtain ⟨h, _⟩ := hL; omega, by simp [h0, h1, Sym2.eq_swap]⟩⟩
  -- Both a and b have degree 2! Take a shortest walk from a to any degree-3 vertex!
  have ha2 : G.degree a = 2 := (h23 a).resolve_right ha3
  have hP : ∃ n : ℕ, ∃ w : V, G.degree w = 3 ∧ ∃ p : G.Walk a w, p.length = n := by
    obtain ⟨w, hw3⟩ := hWne
    obtain ⟨p⟩ := hconn a w
    exact ⟨p.length, w, hw3, p, rfl⟩
  let n := Nat.find hP
  obtain ⟨w, hw3, p, hplen⟩ := Nat.find_spec hP
  have hn_pos : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    have hpl0 : p.length = 0 := hplen.trans hn0
    cases p with
    | nil => exact ha3 hw3
    | cons _ _ => simp at hpl0
  have hsup_deg2 : ∀ i, (hi : i < n) → G.degree (p.support[i]'(by rw [Walk.length_support]; omega)) = 2 := by
    intro i hi
    rcases h23 (p.support[i]'(by rw [Walk.length_support]; omega)) with h2 | h3
    · exact h2
    · exfalso
      have htake : ∀ {x y : V} (r : G.Walk x y) (k : ℕ) (hk : k < r.support.length),
          ∃ q : G.Walk x (r.support[k]'hk), q.length = k := by
        intro x y r; induction r with
        | nil =>
          intro k hk; simp at hk; cases hk
          exact ⟨Walk.nil, rfl⟩
        | @cons x y z hxy r ih =>
          intro k hk; cases k with
          | zero => exact ⟨Walk.nil, rfl⟩
          | succ k =>
            obtain ⟨q, hq⟩ := ih k (by simpa using hk)
            exact ⟨Walk.cons hxy q, by simp [hq]⟩
      obtain ⟨q, hq⟩ := htake p i (by rw [Walk.length_support]; omega)
      exact Nat.find_min hP (by omega) ⟨_, h3, q, hq⟩
  -- Reverse p.support to start at w (deg 3) and end at a (deg 2), with all vertices after w having deg 2!
  let revP := p.reverse
  have hrev_len : revP.length = n := by rw [Walk.length_reverse, hplen]
  have hrev_sup_len : revP.support.length = n + 1 := by rw [Walk.length_support, hrev_len]
  have hpen_adj : G.Adj w (revP.support[1]'(by omega)) := by
    simpa [walk_getElem_zero revP] using walk_adj_getElem revP 0 (by omega)
  -- Extend revP from (w, revP.support[1]) into the unique IsFullChain L!
  obtain ⟨L, hL, hL0, hL1⟩ := exists_fullChain_of_deg3 G h23 hpen_adj hw3
  have hL_keep : IsFullChain G L := hL
  -- Notice: revP is a simple path (since it has minimal length!), so revP.support[k] ≠ revP.support[k+2]!
  have hrev_nodup : revP.support.Nodup := by
    have hsplit : ∀ {x y : V} (r : G.Walk x y) (i : ℕ) (hi : i < r.support.length),
        ∃ (p1 : G.Walk x (r.support[i]'hi)) (p2 : G.Walk (r.support[i]'hi) y),
          p1.length = i ∧ p2.length = r.length - i := by
      intro x y r; induction r with
      | nil => intro i hi; simp at hi; subst hi; exact ⟨Walk.nil, Walk.nil, rfl, rfl⟩
      | @cons x y z hxy r ih =>
        intro i hi; cases i with
        | zero => exact ⟨Walk.nil, Walk.cons hxy r, rfl, by simp⟩
        | succ i =>
          obtain ⟨p1, p2, hp1, hp2⟩ := ih i (by simpa using hi)
          exact ⟨Walk.cons hxy p1, p2, by simp [hp1], by simp [hp2]⟩
    have hrev_min : ∀ r' : G.Walk w a, revP.length ≤ r'.length := fun r' => by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hP (show r'.reverse.length < n by rw [Walk.length_reverse]; omega) ⟨w, hw3, r'.reverse, rfl⟩
    by_contra hnd
    have hdup : ∃ i j : ℕ, ∃ (hi : i < revP.support.length) (hj : j < revP.support.length),
        i < j ∧ revP.support[i]'hi = revP.support[j]'hj := by
      by_contra hno; push Not at hno; apply hnd
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact absurd hij (hno i j hi hj hlt)
      · exact Fin.ext heq
      · exact absurd hij.symm (hno j i hj hi hgt)
    obtain ⟨i, j, hi, hj, hij, hEq⟩ := hdup
    obtain ⟨p1, _, hp1, _⟩ := hsplit revP i hi
    obtain ⟨_, p2, _, hp2⟩ := hsplit revP j hj
    let shortcut : G.Walk w a := p1.append (p2.copy hEq.symm rfl)
    have hslen : shortcut.length < revP.length := by
      simp only [shortcut, Walk.length_append, Walk.length_copy, hp1, hp2]
      omega
    exact absurd hslen (not_lt.mpr (hrev_min shortcut))
  -- By induction on k ≤ n, L[k] = revP.support[k]!
  have hL_match : ∀ k, (hk : k ≤ n) → ∃ (hkL : k < L.length), L[k]'hkL = revP.support[k]'(by omega) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => intro _; exact ⟨by have := hL.1; omega, by rw [hL0, walk_getElem_zero revP]⟩
      | 1 => intro _; exact ⟨by have := hL.1; omega, by exact hL1⟩
      | k + 2 =>
        intro hk
        obtain ⟨hkL0, h0⟩ := ih k (by omega) (by omega)
        obtain ⟨hkL1, h1⟩ := ih (k + 1) (by omega) (by omega)
        have hdeg_r1 : G.degree (revP.support[k + 1]'(by omega)) = 2 := by
          have heq_s : revP.support[k + 1]'(by omega) = p.support[n - (k + 1)]'(by rw [Walk.length_support]; omega) := by
            have hp_len : p.length = n := hplen
            simp only [revP, Walk.support_reverse, List.getElem_reverse, Walk.length_support]
            congr 1; omega
          rw [heq_s]; exact hsup_deg2 (n - (k + 1)) (by omega)
        have hkL2 : k + 2 < L.length := by
          by_contra hge; push Not at hge
          have hlast : L.length - 1 = k + 1 := by omega
          obtain ⟨_, _, hl3, _⟩ := hL
          have hLeq : L[L.length - 1]'(by omega) = L[k + 1]'hkL1 := by congr 1
          have h3 : G.degree (L[k + 1]'hkL1) = 3 := by rw [← hLeq]; exact hl3
          rw [h1, hdeg_r1] at h3; omega
        refine ⟨hkL2, ?_⟩
        obtain ⟨_, _, _, hLadj, _, hLnb⟩ := hL
        have ha_r : G.Adj (revP.support[k]'(by omega)) (revP.support[k + 1]'(by omega)) :=
          walk_adj_getElem revP k (by omega)
        have ⟨_, _, huniq⟩ := next_deg2_existsUnique G ha_r hdeg_r1
        have h1' : G.Adj (revP.support[k + 1]'(by omega)) (L[k + 2]'hkL2) := by
          rw [← h1]; exact hLadj (k + 1) hkL2
        have hn1' : L[k + 2]'hkL2 ≠ revP.support[k]'(by omega) := by
          rw [← h0]; exact (hLnb k hkL2).symm
        have h2' : G.Adj (revP.support[k + 1]'(by omega)) (revP.support[k + 2]'(by omega)) :=
          walk_adj_getElem revP (k + 1) (by omega)
        have hn2' : revP.support[k + 2]'(by omega) ≠ revP.support[k]'(by omega) := fun heq => by
          have := hrev_nodup.getElem_inj_iff.mp heq; omega
        exact (huniq _ ⟨h1', hn1'⟩).trans (huniq _ ⟨h2', hn2'⟩).symm
  obtain ⟨hnL, hn_eq⟩ := hL_match n le_rfl
  obtain ⟨hn1L, hn1_eq⟩ := hL_match (n - 1) (by omega)
  have hL_end_a : L[n]'hnL = a := by
    rw [hn_eq]
    have : revP.support[n]'(by omega) = revP.support[revP.length]'(by rw [Walk.length_support]; omega) := by
      congr 1; exact hrev_len.symm
    rw [this]; exact walk_getElem_last revP
  have hL_end_prev_adj : G.Adj a (L[n - 1]'hn1L) := by
    obtain ⟨_, _, _, hLadj, _⟩ := hL
    have := hLadj (n - 1) (by omega)
    have hidx : n - 1 + 1 = n := by omega
    have hL_eq : L[n - 1 + 1]'(by omega) = L[n]'hnL := by congr 1
    rw [hL_eq, hL_end_a] at this
    exact this.symm
  have hL_next_len : n + 1 < L.length := by
    by_contra hge; push Not at hge
    have hlast : L.length - 1 = n := by omega
    obtain ⟨_, _, hl3, _⟩ := hL
    have hLeq : L[L.length - 1]'(by omega) = L[n]'hnL := by congr 1
    have h3 : G.degree (L[n]'hnL) = 3 := by rw [← hLeq]; exact hl3
    rw [hL_end_a] at h3; exact ha3 h3
  obtain ⟨_, _, _, hLadj, _, hLnb⟩ := hL
  have hL_next_adj : G.Adj a (L[n + 1]'hL_next_len) := by
    have := hLadj n hL_next_len; rw [hL_end_a] at this; exact this
  have hL_nb_a : L[n + 1]'hL_next_len ≠ L[n - 1]'hn1L := by
    simpa [show n - 1 + 1 + 1 = n + 1 by omega] using (hLnb (n - 1) (by omega)).symm
  have hnbr_a : G.neighborFinset a = {L[n - 1]'hn1L, L[n + 1]'hL_next_len} := by
    apply Eq.symm; apply eq_of_subset_of_card_le
    · intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp [mem_neighborFinset, hL_end_prev_adj, hL_next_adj]
    · rw [card_pair hL_nb_a.symm, card_neighborFinset_eq_degree, ha2]
  have hb_in : b ∈ ({L[n - 1]'hn1L, L[n + 1]'hL_next_len} : Finset V) :=
    hnbr_a ▸ (mem_neighborFinset G a b).mpr hab
  refine ⟨L, hL_keep, ?_⟩
  simp only [mem_insert, mem_singleton] at hb_in
  rcases hb_in with hb_eq | hb_eq
  · exact mem_chainEdges_iff.mpr ⟨n - 1, by omega, by
      have hidx : L[n - 1 + 1]'(by omega) = L[n]'hnL := by congr 1; omega
      rw [hidx, hL_end_a, ← hb_eq, Sym2.eq_swap]⟩
  · exact mem_chainEdges_iff.mpr ⟨n, hL_next_len, by rw [hL_end_a, ← hb_eq]⟩

end Suppression

open Arxiv260706396H2Proof in
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3.H2 := by
  classical
  intro V _ _ G _ hconn hbr h23 h10 hno4
  let W := {v : V // G.degree v = 3}
  have hWcard : Fintype.card W = 10 := by
    have : Fintype.card W = (univ.filter fun v : V => G.degree v = 3).card :=
      Fintype.card_of_subtype _ (fun v => by simp)
    omega
  -- Suppress degree-2 chains into a 10-vertex 2-edge-connected loopless cubic multigraph M!
  -- Every chain is uniquely determined by its pair of reverse darts!
  let Dart := Σ v : W, {u : V // G.Adj v.1 u}
  have hchain_d : ∀ d : Dart, ∃ (L : List V) (hL : IsFullChain G L),
      L[0]'(by have := hL.1; omega) = d.1.1 ∧
      L[1]'(by have := hL.1; omega) = d.2.1 :=
    fun d => exists_fullChain_of_deg3 G h23 d.2.2 d.1.2
  let chainL : Dart → List V := fun d => Classical.choose (hchain_d d)
  have hchainL : ∀ d : Dart, ∃ (hL : IsFullChain G (chainL d)),
      (chainL d)[0]'(by have := hL.1; omega) = d.1.1 ∧
      (chainL d)[1]'(by have := hL.1; omega) = d.2.1 :=
    fun d => Classical.choose_spec (hchain_d d)
  let revDart : Dart → Dart := fun d =>
    let hr := isFullChain_reverse G (hchainL d).choose
    ⟨⟨(chainL d).reverse[0]'(by have := hr.1; omega), hr.2.1⟩,
     ⟨(chainL d).reverse[1]'(by have := hr.1; omega), hr.2.2.2.1 0 (by have := hr.1; omega)⟩⟩
  have hchain_rev : ∀ d : Dart, chainL (revDart d) = (chainL d).reverse := fun d =>
    isFullChain_unique_start G (hchainL (revDart d)).choose (isFullChain_reverse G (hchainL d).choose)
      (hchainL (revDart d)).choose_spec.1 (hchainL (revDart d)).choose_spec.2
  have hrev_inv : ∀ d : Dart, revDart (revDart d) = d := by
    intro d
    have h1 := hchain_rev (revDart d)
    rw [hchain_rev d, List.reverse_reverse] at h1
    have he0 : (revDart (revDart d)).1.1 = d.1.1 := by
      rw [← (hchainL (revDart (revDart d))).choose_spec.1, ← (hchainL d).choose_spec.1]; simp [h1]
    have he1 : (revDart (revDart d)).2.1 = d.2.1 := by
      rw [← (hchainL (revDart (revDart d))).choose_spec.2, ← (hchainL d).choose_spec.2]; simp [h1]
    cases d1 : revDart (revDart d) with | mk v1 u1 =>
    cases d2 : d with | mk v2 u2 =>
    rw [d1, d2] at he0 he1
    have hv : v1 = v2 := Subtype.ext he0
    subst hv
    have hu : u1 = u2 := Subtype.ext he1
    subst hu; rfl
  -- No self-loop chains! (Otherwise the 3rd edge at v is a bridge!)
  have hno_loop : ∀ d : Dart, (revDart d).1 ≠ d.1 := by
    intro d hEq
    have hL := (hchainL d).choose
    have hr := isFullChain_reverse G hL
    have hv : (revDart d).1.1 = d.1.1 := congrArg Subtype.val hEq
    have hne_u : (revDart d).2.1 ≠ d.2.1 := by
      intro hu
      have hd_eq : revDart d = d := by
        cases d1 : revDart d with | mk v1 u1 =>
        cases d2 : d with | mk v2 u2 =>
        rw [d1, d2] at hv hu
        have hv' : v1 = v2 := Subtype.ext hv; subst hv'
        have hu' : u1 = u2 := Subtype.ext hu; subst hu'; rfl
      -- Then chainL d = (chainL d).reverse!
      have hpal : (chainL d).reverse = chainL d := by rw [← hchain_rev d, hd_eq]
      obtain ⟨h2L, _, _, hadj, hmid, hnb⟩ := hL
      have hpal_get : ∀ i (hi : i < (chainL d).length),
          (chainL d)[(chainL d).length - 1 - i]'(by omega) = (chainL d)[i]'hi := by
        intro i hi
        have := congrArg (fun l : List V => l[i]?) hpal
        rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at this
        exact Option.some.inj this
      by_cases hlen2 : (chainL d).length = 2
      · exact (hadj 0 (by omega)).ne (by simpa [hlen2] using (hpal_get 0 (by omega)).symm)
      · -- Odd or even palindrome: if odd, middle step violates hnb; if even, middle edge is a self-loop!
        let m := (chainL d).length / 2
        by_cases hodd : (chainL d).length % 2 = 1
        · exact hnb (m - 1) (by omega) (by
            have := hpal_get (m - 1) (by omega)
            have hidx : (chainL d).length - 1 - (m - 1) = m - 1 + 2 := by omega
            simpa [hidx] using this.symm)
        · exact (hadj (m - 1) (by omega)).ne (by
            have := hpal_get (m - 1) (by omega)
            have hidx : (chainL d).length - 1 - (m - 1) = m - 1 + 1 := by omega
            simpa [hidx] using this.symm)
    -- Find the unique 3rd neighbor w3 of d.1.1 (not d.2.1 and not (revDart d).2.1)!
    have hcard1 : (G.neighborFinset d.1.1 \ {d.2.1, (revDart d).2.1}).card = 1 := by
      rw [card_sdiff_of_subset (by intro t ht; rcases mem_insert.mp ht with rfl | h' <;>
            [exact (mem_neighborFinset G d.1.1 d.2.1).mpr d.2.2;
             exact mem_singleton.mp h' ▸ (mem_neighborFinset G d.1.1 (revDart d).2.1).mpr (hv ▸ (revDart d).2.2)]),
          card_neighborFinset_eq_degree, d.1.2, card_pair hne_u.symm]
    obtain ⟨w3, hw3⟩ := card_eq_one.mp hcard1
    have ⟨hw3_m, hw3_ne⟩ := mem_sdiff.mp (hw3 ▸ mem_singleton_self w3)
    simp only [mem_insert, mem_singleton, not_or] at hw3_ne
    have ha3 : G.Adj d.1.1 w3 := (mem_neighborFinset G d.1.1 w3).mp hw3_m
    let S : Finset V := (chainL d).toFinset
    -- Every edge leaving S is s(d.1.1, w3)!
    have hex_out : ∃ z : W, z ≠ d.1 := by
      have : 1 < Fintype.card W := by omega
      obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card this d.1
      exact ⟨z, hz⟩
    obtain ⟨z, hz⟩ := hex_out
    have hz_nS : z.1 ∉ S := by
      intro hmem
      obtain ⟨i, hi, hiz⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem)
      obtain ⟨h2L, h0, hlast, _, hmid, _⟩ := hL
      by_cases hi0 : i = 0
      · subst hi0; exact hz (Subtype.ext (hiz.symm.trans (hchainL d).choose_spec.1))
      by_cases hil : i = (chainL d).length - 1
      · subst hil
        have : (chainL d)[(chainL d).length - 1]'hi = (revDart d).1.1 := by
          change _ = (chainL d).reverse[0]'(by simp; omega); simp [List.getElem_reverse]
        exact hz (Subtype.ext (hiz.symm.trans (this.trans hv)))
      · have := hmid i (by omega) (by omega); rw [hiz, z.2] at this; omega
    have hnb := hbr s(d.1.1, w3) ha3
    rw [isBridge_iff, not_not] at hnb
    -- S is closed under G.deleteEdges {s(d.1.1, w3)}, contradicting reachability from d.1.1 to z.1!
    have hclosed : ∀ x y, (G.deleteEdges {s(d.1.1, w3)}).Adj x y → x ∈ S → y ∈ S := by
      intro x y hxy hx
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      obtain ⟨h2L, h0, hlast, hadj, hmid, hnb'⟩ := hL
      by_cases hi0 : i = 0
      · subst hi0; have hx0 : x = d.1.1 := hix.symm.trans (hchainL d).choose_spec.1
        subst hx0
        have hy_n : y ∈ G.neighborFinset d.1.1 := (mem_neighborFinset G d.1.1 y).mpr hxy.1
        have hne_w3 : y ≠ w3 := fun h => hxy.2 (by rw [h])
        have hy_in : y = d.2.1 ∨ y = (revDart d).2.1 := by
          by_contra hno; push_neg at hno
          have : y ∈ G.neighborFinset d.1.1 \ {d.2.1, (revDart d).2.1} :=
            mem_sdiff.mpr ⟨hy_n, by simp [hno]⟩
          rw [hw3, mem_singleton] at this; exact hne_w3 this
        rcases hy_in with rfl | rfl
        · rw [← (hchainL d).choose_spec.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)
        · have : (revDart d).2.1 = (chainL d)[(chainL d).length - 2]'(by omega) := by
            change (chainL d).reverse[1]'(by simp; omega) = _
            simp [List.getElem_reverse, show (chainL d).length - 1 - 1 = (chainL d).length - 2 by omega]
          rw [this]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      by_cases hil : i = (chainL d).length - 1
      · subst hil
        have hxl : x = d.1.1 := by
          have : (chainL d)[(chainL d).length - 1]'hi = (revDart d).1.1 := by
            change _ = (chainL d).reverse[0]'(by simp; omega); simp [List.getElem_reverse]
          exact hix.symm.trans (this.trans hv)
        subst hxl
        have hy_n : y ∈ G.neighborFinset d.1.1 := (mem_neighborFinset G d.1.1 y).mpr hxy.1
        have hne_w3 : y ≠ w3 := fun h => hxy.2 (by rw [h])
        have hy_in : y = d.2.1 ∨ y = (revDart d).2.1 := by
          by_contra hno; push_neg at hno
          have : y ∈ G.neighborFinset d.1.1 \ {d.2.1, (revDart d).2.1} :=
            mem_sdiff.mpr ⟨hy_n, by simp [hno]⟩
          rw [hw3, mem_singleton] at this; exact hne_w3 this
        rcases hy_in with rfl | rfl
        · rw [← (hchainL d).choose_spec.2]; exact List.mem_toFinset.mpr (List.getElem_mem _)
        · have : (revDart d).2.1 = (chainL d)[(chainL d).length - 2]'(by omega) := by
            change (chainL d).reverse[1]'(by simp; omega) = _
            simp [List.getElem_reverse, show (chainL d).length - 1 - 1 = (chainL d).length - 2 by omega]
          rw [this]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      · have hdeg2 := hmid i (by omega) (by omega)
        have hdeg2_x : G.degree x = 2 := by rw [← hix]; exact hdeg2
        have hprev_a : G.Adj x (chainL d)[i - 1] := by
          rw [← hix]; simpa [show i - 1 + 1 = i by omega] using (hadj (i - 1) (by omega)).symm
        have hnext_a : G.Adj x (chainL d)[i + 1] := by
          rw [← hix]; exact hadj i (by omega)
        have hnbr : G.neighborFinset x = {(chainL d)[i - 1]'(by omega), (chainL d)[i + 1]'(by omega)} := by
          apply Eq.symm; apply eq_of_subset_of_card_le
          · intro t ht; simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl <;> simp [mem_neighborFinset, hprev_a, hnext_a]
          · rw [card_pair (by simpa [show i - 1 + 2 = i + 1 by omega] using hnb' (i - 1) (by omega)),
                card_neighborFinset_eq_degree, hdeg2_x]
        have : y ∈ ({(chainL d)[i - 1]'(by omega), (chainL d)[i + 1]'(by omega)} : Finset V) :=
          hnbr ▸ (mem_neighborFinset G x y).mpr hxy.1
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
    have hw3_nS : w3 ∉ S := by
      intro hmem
      have hreach_z : ∀ {p q : V}, (G.deleteEdges {s(d.1.1, w3)}).Walk p q → p ∈ S → q ∈ S := by
        intro p q pw; induction pw with
        | nil => exact id
        | cons hpq _ ih => intro hp; exact ih (hclosed _ _ hpq hp)
      obtain ⟨pw⟩ := hconn d.1.1 z.1
      have : ∀ {p q : V}, G.Walk p q → p ∈ S → q ∈ S := by
        intro p q pw; induction pw with
        | nil => exact id
        | @cons p t q hpt _ ih =>
          intro hp
          by_cases he : s(p, t) = s(d.1.1, w3)
          · apply ih; rw [Sym2.eq_iff] at he; rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hmem
            · rw [← (hchainL d).choose_spec.1]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          · exact ih (hclosed p t (by rw [deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨hpt, he⟩) hp)
      exact hz_nS (this pw (by rw [← (hchainL d).choose_spec.1]; exact List.mem_toFinset.mpr (List.getElem_mem _)))
    obtain ⟨pw⟩ := hnb
    have hreach_S : ∀ {p q : V}, (G.deleteEdges {s(d.1.1, w3)}).Walk p q → p ∈ S → q ∈ S := by
      intro p q pw; induction pw with
      | nil => exact id
      | cons hpq _ ih => intro hp; exact ih (hclosed _ _ hpq hp)
    exact hw3_nS (hreach_S pw (by rw [← (hchainL d).choose_spec.1]; exact List.mem_toFinset.mpr (List.getElem_mem _)))
  -- Build the suppressed edge type E by picking one dart from each {d, revDart d} pair!
  let idx : Dart ≃ Fin (Fintype.card Dart) := Fintype.equivFin Dart
  have hrev_ne : ∀ d : Dart, revDart d ≠ d := fun d h => hno_loop d (congrArg Sigma.fst h)
  let E := {d : Dart // idx d < idx (revDart d)}
  let canon : Dart → E := fun d =>
    if h : idx d < idx (revDart d) then ⟨d, h⟩
    else ⟨revDart d, by
      have hne : idx d ≠ idx (revDart d) := fun heq => hrev_ne d (idx.injective heq).symm
      rw [hrev_inv d]; omega⟩
  have hcanon_rev : ∀ d : Dart, canon (revDart d) = canon d := by
    intro d
    by_cases h : idx d < idx (revDart d)
    · have h2 : ¬ idx (revDart d) < idx (revDart (revDart d)) := by rw [hrev_inv d]; omega
      dsimp only [canon]; rw [dif_pos h, dif_neg h2]; exact Subtype.ext (hrev_inv d)
    · have hne : idx d ≠ idx (revDart d) := fun heq => hrev_ne d (idx.injective heq).symm
      have h2 : idx (revDart d) < idx (revDart (revDart d)) := by rw [hrev_inv d]; omega
      dsimp only [canon]; rw [dif_neg h, dif_pos h2]
  let ends : E → Sym2 W := fun e => s(e.1.1, (revDart e.1).1)
  have hinc_eq : ∀ (v : W) (e : E), v ∈ ends e ↔ (canon e.1).1.1 = v ∨ (revDart e.1).1 = v := by
    intro v e; simp only [ends, canon, e.2, ↓reduceDIte, Sym2.mem_iff]; exact or_congr eq_comm eq_comm
  have hcub : ∀ v : W, (incEdges ends v).card = 3 := by
    intro v
    suffices h : (G.neighborFinset v.1).card = (incEdges ends v).card by
      rw [← h, card_neighborFinset_eq_degree, v.2]
    apply card_bij (fun (u : V) hu => canon ⟨v, ⟨u, (mem_neighborFinset G v.1 u).mp hu⟩⟩)
    · intro u hu
      simp only [incEdges, mem_filter, mem_univ, true_and, ends]
      dsimp only [canon]; split_ifs
      · exact Sym2.mem_mk_left _ _
      · have hrv : (revDart (revDart ⟨v, ⟨u, (mem_neighborFinset G v.1 u).mp hu⟩⟩)).1 = v := by
          rw [hrev_inv]
        exact Sym2.mem_iff.mpr (Or.inr hrv.symm)
    · intro u1 hu1 u2 hu2 hEq
      have h12 : (⟨v, ⟨u1, (mem_neighborFinset G v.1 u1).mp hu1⟩⟩ : Dart) =
                 ⟨v, ⟨u2, (mem_neighborFinset G v.1 u2).mp hu2⟩⟩ ∨
                 (⟨v, ⟨u1, (mem_neighborFinset G v.1 u1).mp hu1⟩⟩ : Dart) =
                 revDart ⟨v, ⟨u2, (mem_neighborFinset G v.1 u2).mp hu2⟩⟩ := by
        dsimp only [canon] at hEq
        split_ifs at hEq
        · exact Or.inl (congrArg Subtype.val hEq)
        · exact Or.inr (congrArg Subtype.val hEq)
        · right; have := congrArg (fun x : E => revDart x.1) hEq
          dsimp only at this; rw [hrev_inv] at this; exact this
        · left; have := congrArg (fun x : E => revDart x.1) hEq
          dsimp only at this; rw [hrev_inv, hrev_inv] at this; exact this
      rcases h12 with h | h
      · exact congrArg (fun d : Dart => d.2.1) h
      · exact absurd (congrArg Sigma.fst h).symm (hno_loop _)
    · intro e he
      simp only [incEdges, mem_filter, mem_univ, true_and, ends, Sym2.mem_iff] at he
      rcases he with rfl | hrv
      · refine ⟨e.1.2.1, (mem_neighborFinset G e.1.1.1 e.1.2.1).mpr e.1.2.2, ?_⟩
        exact Subtype.ext (by simp [canon, e.2])
      · refine ⟨(revDart e.1).2.1, (mem_neighborFinset G v.1 (revDart e.1).2.1).mpr (hrv ▸ (revDart e.1).2.2), ?_⟩
        have hdeq : (⟨v, ⟨(revDart e.1).2.1, hrv ▸ (revDart e.1).2.2⟩⟩ : Dart) = revDart e.1 :=
          (by rintro ⟨v', u'⟩ h; subst h; rfl : ∀ (d : Dart) (h : d.1 = v), (⟨v, ⟨d.2.1, h ▸ d.2.2⟩⟩ : Dart) = d) (revDart e.1) hrv.symm
        rw [hdeq, hcanon_rev]; exact Subtype.ext (by simp [canon, e.2])
  -- Map every edge of G to its unique suppressed edge in E!
  have hex_chain : ∀ e ∈ G.edgeFinset, ∃ d : Dart, e ∈ chainEdges (chainL d) := by
    intro e he
    have hWne : ∃ v : V, G.degree v = 3 := by
      have ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
      exact ⟨x.1, x.2⟩
    obtain ⟨L, hL, hmem⟩ := exists_fullChain_of_edge G h23 hconn hWne he
    have hL2 : 2 ≤ L.length := hL.1
    let d : Dart := ⟨⟨L[0]'(by omega), hL.2.1⟩,
                     ⟨L[1]'(by omega), hL.2.2.2.1 0 (by omega)⟩⟩
    have : chainL d = L := isFullChain_unique_start G (hchainL d).choose hL (hchainL d).choose_spec.1 (hchainL d).choose_spec.2
    exact ⟨d, this.symm ▸ hmem⟩
  let chainOf : (e : Sym2 V) → e ∈ G.edgeFinset → E := fun e he => canon (Classical.choose (hex_chain e he))
  have hchainOf_mem : ∀ e (he : e ∈ G.edgeFinset), e ∈ chainEdges (chainL (chainOf e he).1) := by
    intro e he
    have hsp := Classical.choose_spec (hex_chain e he)
    dsimp only [chainOf, canon]
    split_ifs
    · exact hsp
    · rw [hchain_rev, mem_chainEdges_reverse]; exact hsp
  have hchainOf_eq : ∀ e (he : e ∈ G.edgeFinset) (d : Dart), e ∈ chainEdges (chainL d) → chainOf e he = canon d := by
    intro e he d hd
    have hsp := Classical.choose_spec (hex_chain e he)
    rcases isFullChain_eq_or_reverse_of_mem G (hchainL _).choose (hchainL d).choose hsp hd with h | h
    · have hdeq : Classical.choose (hex_chain e he) = d := by
        cases d1 : Classical.choose (hex_chain e he) with | mk v1 u1 =>
        cases d2 : d with | mk v2 u2 =>
        have h0 : v1.1 = v2.1 := by
          have hL1 := (hchainL (Classical.choose (hex_chain e he))).choose_spec.1
          have hL2 := (hchainL d).choose_spec.1
          have hget := congrArg (fun l : List V => l[0]?) h
          rw [List.getElem?_eq_getElem (by have := (hchainL (Classical.choose (hex_chain e he))).choose.1; omega),
              List.getElem?_eq_getElem (by have := (hchainL d).choose.1; omega)] at hget
          have heq0 := Option.some.inj hget
          rw [hL1, hL2, d1, d2] at heq0; exact heq0
        have h1 : u1.1 = u2.1 := by
          have hL1 := (hchainL (Classical.choose (hex_chain e he))).choose_spec.2
          have hL2 := (hchainL d).choose_spec.2
          have hget := congrArg (fun l : List V => l[1]?) h
          rw [List.getElem?_eq_getElem (by have := (hchainL (Classical.choose (hex_chain e he))).choose.1; omega),
              List.getElem?_eq_getElem (by have := (hchainL d).choose.1; omega)] at hget
          have heq1 := Option.some.inj hget
          rw [hL1, hL2, d1, d2] at heq1; exact heq1
        have hv : v1 = v2 := Subtype.ext h0; subst hv
        have hu : u1 = u2 := Subtype.ext h1; subst hu; rfl
      simp [chainOf, hdeq]
    · have hdeq : Classical.choose (hex_chain e he) = revDart d := by
        rw [← hchain_rev d] at h
        cases d1 : Classical.choose (hex_chain e he) with | mk v1 u1 =>
        cases d2 : revDart d with | mk v2 u2 =>
        have h0 : v1.1 = v2.1 := by
          have hL1 := (hchainL (Classical.choose (hex_chain e he))).choose_spec.1
          have hL2 := (hchainL (revDart d)).choose_spec.1
          have hget := congrArg (fun l : List V => l[0]?) h
          rw [List.getElem?_eq_getElem (by have := (hchainL (Classical.choose (hex_chain e he))).choose.1; omega),
              List.getElem?_eq_getElem (by have := (hchainL (revDart d)).choose.1; omega)] at hget
          have heq0 := Option.some.inj hget
          rw [hL1, hL2, d1, d2] at heq0; exact heq0
        have h1 : u1.1 = u2.1 := by
          have hL1 := (hchainL (Classical.choose (hex_chain e he))).choose_spec.2
          have hL2 := (hchainL (revDart d)).choose_spec.2
          have hget := congrArg (fun l : List V => l[1]?) h
          rw [List.getElem?_eq_getElem (by have := (hchainL (Classical.choose (hex_chain e he))).choose.1; omega),
              List.getElem?_eq_getElem (by have := (hchainL (revDart d)).choose.1; omega)] at hget
          have heq1 := Option.some.inj hget
          rw [hL1, hL2, d1, d2] at heq1; exact heq1
        have hv : v1 = v2 := Subtype.ext h0; subst hv
        have hu : u1 = u2 := Subtype.ext h1; subst hu; rfl
      simp [chainOf, hdeq, hcanon_rev]
  -- Every degree-2 vertex's two incident edges belong to the same chain!
  have hdeg2_same : ∀ (x : V), G.degree x = 2 →
      ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) (hx1 : x ∈ e₁),
      ∀ e₂ (h2 : e₂ ∈ G.edgeFinset) (hx2 : x ∈ e₂),
        chainOf e₁ h1 = chainOf e₂ h2 := by
    intro x hx2deg e₁ h1 hx1 e₂ h2 hx2
    let d := (chainOf e₁ h1).1
    have hL := (hchainL d).choose
    have hL2 : 2 ≤ (chainL d).length := hL.1
    have hm1 : e₁ ∈ chainEdges (chainL d) := hchainOf_mem e₁ h1
    obtain ⟨i, hi, he1_eq⟩ := mem_chainEdges_iff.mp hm1
    have hx_in : x = (chainL d)[i]'(by omega) ∨ x = (chainL d)[i + 1]'hi := by
      rw [he1_eq, Sym2.mem_iff] at hx1; exact hx1
    obtain ⟨j, hj0, hjl, hxj⟩ : ∃ j, 0 < j ∧ ∃ (hj : j + 1 < (chainL d).length), (chainL d)[j]'(by omega) = x := by
      rcases hx_in with h | h
      · have hi0 : 0 < i := by
          by_contra hc; have hi_eq : i = 0 := by omega
          have h3 : G.degree ((chainL d)[0]'(by omega)) = 3 := hL.2.1
          have hxi : (chainL d)[0]'(by omega) = x := by
            have : (chainL d)[0]'(by omega) = (chainL d)[i]'(by omega) := by congr 1; exact hi_eq.symm
            rw [this, ← h]
          rw [hxi, hx2deg] at h3; omega
        exact ⟨i, hi0, hi, h.symm⟩
      · have hil : i + 1 + 1 < (chainL d).length := by
          by_contra hc; have hi_eq : i + 1 = (chainL d).length - 1 := by omega
          have h3 : G.degree ((chainL d)[(chainL d).length - 1]'(by omega)) = 3 := hL.2.2.1
          have hxi : (chainL d)[(chainL d).length - 1]'(by omega) = x := by
            have : (chainL d)[(chainL d).length - 1]'(by omega) = (chainL d)[i + 1]'hi := by congr 1; exact hi_eq.symm
            rw [this, ← h]
          rw [hxi, hx2deg] at h3; omega
        exact ⟨i + 1, by omega, hil, h.symm⟩
    obtain ⟨_, _, _, hadj, hmid, hnb⟩ := hL
    have hprev_a : G.Adj x (chainL d)[j - 1] := by
      rw [← hxj]; simpa [show j - 1 + 1 = j by omega] using (hadj (j - 1) (by omega)).symm
    have hnext_a : G.Adj x (chainL d)[j + 1] := by
      rw [← hxj]; exact hadj j hjl
    have hnbr : G.neighborFinset x = {(chainL d)[j - 1]'(by omega), (chainL d)[j + 1]'(by omega)} := by
      apply Eq.symm; apply eq_of_subset_of_card_le
      · intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [mem_neighborFinset, hprev_a, hnext_a]
      · rw [card_pair (by simpa [show j - 1 + 2 = j + 1 by omega] using hnb (j - 1) (by omega)),
            card_neighborFinset_eq_degree, hx2deg]
    obtain ⟨y, _, hy⟩ := other_end hx2 (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp h2))
    have hy_in : y ∈ ({(chainL d)[j - 1]'(by omega), (chainL d)[j + 1]'(by omega)} : Finset V) :=
      hnbr ▸ (mem_neighborFinset G x y).mpr (mem_edgeFinset.mp (hy ▸ h2))
    have he2_mem : e₂ ∈ chainEdges (chainL d) := by
      simp only [mem_insert, mem_singleton] at hy_in
      rcases hy_in with hy' | hy'
      · exact mem_chainEdges_iff.mpr ⟨j - 1, by omega, by
          have hidx : (chainL d)[j - 1 + 1]'(by omega) = (chainL d)[j]'(by omega) := by congr 1; omega
          rw [hy, hy', hidx, hxj, Sym2.eq_swap]⟩
      · exact mem_chainEdges_iff.mpr ⟨j, hjl, by rw [hy, hy', hxj]⟩
    have := hchainOf_eq e₂ h2 d he2_mem
    have hcanon_d : canon d = chainOf e₁ h1 := Subtype.ext (by simp [canon, (chainOf e₁ h1).2, d])
    rw [this, hcanon_d]
  -- Prove 2-edge-connectivity of the suppressed multigraph M!
  have hconn2 : ∀ S : Finset W, S.Nonempty → S ≠ univ → 2 ≤ (cutEdges ends S).card := by
    intro S hSne hSnu
    let K := cutEdges ends S
    -- Define the vertex set inS : V → Prop assigning each deg-2 chain's internal vertices to the
    -- endpoint NOT in S (so every edge crossing inS is the FIRST edge leaving S of some chain in K!).
    let inS : V → Prop := fun v =>
      if h3 : G.degree v = 3 then (⟨v, h3⟩ : W) ∈ S
      else ∃ e : Sym2 V, ∃ (he : e ∈ G.edgeFinset), v ∈ e ∧
        (chainOf e he).1.1 ∈ S ∧ (revDart (chainOf e he).1).1 ∈ S
    have hcross_eq : ∀ f (hf : f ∈ G.edgeFinset) (x y : V), f = s(x, y) → inS x → ¬ inS y →
        chainOf f hf ∈ K ∧ f = s((chainOf f hf).1.1.1, (chainOf f hf).1.2.1) ∨
        chainOf f hf ∈ K ∧ f = s((revDart (chainOf f hf).1).1.1, (revDart (chainOf f hf).1).2.1) := by
      intro f hf x y hxy hx hy
      let e := chainOf f hf
      have hmem : f ∈ chainEdges (chainL e.1) := hchainOf_mem f hf
      by_cases hboth : e.1.1 ∈ S ∧ (revDart e.1).1 ∈ S
      · exfalso; apply hy; by_cases hy3 : G.degree y = 3
        · -- y is one of the two endpoints of chainL e.1, both in S!
          obtain ⟨i, hi, heq⟩ := mem_chainEdges_iff.mp hmem
          have : y = (chainL e.1)[i]'(by omega) ∨ y = (chainL e.1)[i + 1]'hi := by
            have hmy : y ∈ f := hxy ▸ Sym2.mem_mk_right _ _
            rw [heq, Sym2.mem_iff] at hmy; exact hmy
          obtain ⟨_, _, _, _, hmid, _⟩ := (hchainL e.1).choose
          have hdeg_end : ∀ k, (hk : k < (chainL e.1).length) → G.degree ((chainL e.1)[k]'hk) = 3 →
              k = 0 ∨ k = (chainL e.1).length - 1 := by
            intro k hk h3k; by_contra hn; push_neg at hn; have := hmid k (by omega) (by omega); omega
          simp only [inS, hy3, ↓reduceDIte]
          rcases this with hy' | hy'
          · rcases hdeg_end i (by omega) (hy' ▸ hy3) with rfl | h
            · have : (⟨y, hy3⟩ : W) = e.1.1 := Subtype.ext (hy'.trans (hchainL e.1).choose_spec.1); rw [this]; exact hboth.1
            · omega
          · rcases hdeg_end (i + 1) hi (hy' ▸ hy3) with h | h
            · omega
            · have : (⟨y, hy3⟩ : W) = (revDart e.1).1 := Subtype.ext (hy'.trans (by
                change (chainL e.1)[i + 1]'hi = (chainL e.1).reverse[0]'(by simp; omega)
                simp [List.getElem_reverse, h]))
              rw [this]; exact hboth.2
        · simp only [inS, hy3, ↓reduceDIte]
          exact ⟨f, hf, by simp [hxy], hboth.1, hboth.2⟩
      by_cases hnone : e.1.1 ∉ S ∧ (revDart e.1).1 ∉ S
      · exfalso; by_cases hx3 : G.degree x = 3
        · obtain ⟨i, hi, heq⟩ := mem_chainEdges_iff.mp hmem
          have : x = (chainL e.1)[i]'(by omega) ∨ x = (chainL e.1)[i + 1]'hi := by
            have hmx : x ∈ f := hxy ▸ Sym2.mem_mk_left _ _
            rw [heq, Sym2.mem_iff] at hmx; exact hmx
          obtain ⟨_, _, _, _, hmid, _⟩ := (hchainL e.1).choose
          have hdeg_end : ∀ k, (hk : k < (chainL e.1).length) → G.degree ((chainL e.1)[k]'hk) = 3 →
              k = 0 ∨ k = (chainL e.1).length - 1 := by
            intro k hk h3k; by_contra hn; push_neg at hn; have := hmid k (by omega) (by omega); omega
          simp only [inS, hx3, ↓reduceDIte] at hx
          rcases this with hx' | hx'
          · rcases hdeg_end i (by omega) (hx' ▸ hx3) with rfl | h
            · have : (⟨x, hx3⟩ : W) = e.1.1 := Subtype.ext (hx'.trans (hchainL e.1).choose_spec.1); exact hnone.1 (this ▸ hx)
            · omega
          · rcases hdeg_end (i + 1) hi (hx' ▸ hx3) with h | h
            · omega
            · have : (⟨x, hx3⟩ : W) = (revDart e.1).1 := Subtype.ext (hx'.trans (by
                change (chainL e.1)[i + 1]'hi = (chainL e.1).reverse[0]'(by simp; omega)
                simp [List.getElem_reverse, h]))
              exact hnone.2 (this ▸ hx)
        · simp only [inS, hx3, ↓reduceDIte] at hx
          obtain ⟨f', hf', hxf', hb1, hb2⟩ := hx
          have hfeq : e = chainOf f' hf' := hdeg2_same x ((h23 x).resolve_right hx3) f hf (by simp [hxy]) f' hf' hxf'
          exact hnone.1 (by rw [hfeq]; exact hb1)
      · -- Exactly one of e.1.1 and (revDart e.1).1 is in S, so e ∈ K!
        have heK : e ∈ K := by
          simp only [K, mem_cutEdges, Crosses, ends]
          by_cases h1 : e.1.1 ∈ S
          · exact ⟨e.1.1, h1, (revDart e.1).1, fun h2 => hboth ⟨h1, h2⟩, rfl⟩
          · have h2 : (revDart e.1).1 ∈ S := by tauto
            exact ⟨(revDart e.1).1, h2, e.1.1, h1, Sym2.eq_swap⟩
        -- Since inS x, x must be a degree-3 endpoint in S!
        have hx3 : G.degree x = 3 := by
          by_contra hnx
          simp only [inS, hnx, ↓reduceDIte] at hx
          obtain ⟨f', hf', hxf', hb1, hb2⟩ := hx
          have hfeq : e = chainOf f' hf' := hdeg2_same x ((h23 x).resolve_right hnx) f hf (by simp [hxy]) f' hf' hxf'
          exact hboth ⟨by rw [hfeq]; exact hb1, by rw [hfeq]; exact hb2⟩
        obtain ⟨i, hi, heq⟩ := mem_chainEdges_iff.mp hmem
        have hx_in : x = (chainL e.1)[i]'(by omega) ∨ x = (chainL e.1)[i + 1]'hi := by
          have hmx : x ∈ f := hxy ▸ Sym2.mem_mk_left _ _
          rw [heq, Sym2.mem_iff] at hmx; exact hmx
        obtain ⟨_, _, _, _, hmid, _⟩ := (hchainL e.1).choose
        have hdeg_end : ∀ k, (hk : k < (chainL e.1).length) → G.degree ((chainL e.1)[k]'hk) = 3 →
            k = 0 ∨ k = (chainL e.1).length - 1 := by
          intro k hk h3k; by_contra hn; push_neg at hn; have := hmid k (by omega) (by omega); omega
        rcases hx_in with hx' | hx'
        · rcases hdeg_end i (by omega) (hx' ▸ hx3) with hi0 | h
          · left; refine ⟨heK, heq.trans ?_⟩
            have h0 : (chainL e.1)[i]'(by omega) = e.1.1.1 := by
              have := (hchainL e.1).choose_spec.1
              simpa [hi0] using this
            have h1 : (chainL e.1)[i + 1]'hi = e.1.2.1 := by
              have := (hchainL e.1).choose_spec.2
              simpa [hi0] using this
            rw [h0, h1]
          · omega
        · rcases hdeg_end (i + 1) hi (hx' ▸ hx3) with h | h
          · omega
          · right; refine ⟨heK, heq.trans (Sym2.eq_swap.trans ?_)⟩
            have h0 : (chainL e.1)[i + 1]'hi = (revDart e.1).1.1 := by
              change _ = (chainL e.1).reverse[0]'(by simp; omega); simp [List.getElem_reverse, h]
            have h1 : (chainL e.1)[i]'(by omega) = (revDart e.1).2.1 := by
              change _ = (chainL e.1).reverse[1]'(by simp; omega)
              simp [List.getElem_reverse, show (chainL e.1).length - 1 - 1 = i by omega]
            rw [h0, h1]
    -- First show K is nonempty (else no edge crosses inS, contradicting G.Connected!)
    obtain ⟨a, haS⟩ := hSne
    have hb_ex : ∃ b : W, b ∉ S := by
      by_contra hall; push_neg at hall; exact hSnu (eq_univ_of_forall hall)
    obtain ⟨b, hbS⟩ := hb_ex
    have hK_ne : K.Nonempty := by
      by_contra hK0
      rw [not_nonempty_iff_eq_empty] at hK0
      obtain ⟨pw⟩ := hconn a.1 b.1
      have hstay : ∀ {p q : V}, G.Walk p q → inS p → inS q := by
        intro p q pw; induction pw with
        | nil => exact id
        | @cons p t q hpt _ ih =>
          intro hp; apply ih; by_contra ht
          rcases hcross_eq s(p, t) (mem_edgeFinset.mpr hpt) p t rfl hp ht with ⟨heK, _⟩ | ⟨heK, _⟩ <;>
            rw [hK0] at heK <;> simp at heK
      have ha_in : inS a.1 := by simp [inS, a.2, haS]
      have hb_in : inS b.1 := hstay pw ha_in
      simp [inS, b.2] at hb_in; exact hbS hb_in
    -- Next show K.card ≠ 1 (else the unique firstEdge leaving S is a bridge of G!)
    have hK_ne1 : K.card ≠ 1 := by
      intro h1
      obtain ⟨e0, he0⟩ := card_eq_one.mp h1
      have he0K : e0 ∈ K := he0 ▸ mem_singleton_self e0
      have hcr : Crosses S (ends e0) := (mem_filter.mp he0K).2
      have hnot_inS_deg2 : ∀ z, G.degree z ≠ 3 → ¬ (inS z ∧ ∃ e he, z ∈ e ∧ chainOf e he = e0) := by
        rintro z hz3 ⟨hz, e, he, hze, hce⟩
        simp only [inS, hz3, ↓reduceDIte] at hz
        obtain ⟨e', he', hze', hb1, hb2⟩ := hz
        have hsame := hdeg2_same z ((h23 z).resolve_right hz3) e he hze e' he' hze'
        have hb1' : e0.1.1 ∈ S := by rw [← hce, hsame]; exact hb1
        have hb2' : (revDart e0.1).1 ∈ S := by rw [← hce, hsame]; exact hb2
        obtain ⟨p, hp, q, hq, hpq⟩ := hcr
        dsimp only [ends] at hpq; rw [Sym2.eq_iff] at hpq
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hq (by assumption)
      -- Better: directly prove the unique crossing edge is a bridge!
      have hside : (e0.1.1 ∈ S ∧ (revDart e0.1).1 ∉ S) ∨ ((revDart e0.1).1 ∈ S ∧ e0.1.1 ∉ S) := by
        obtain ⟨p, hp, q, hq, hpq⟩ := hcr
        dsimp only [ends] at hpq; rw [Sym2.eq_iff] at hpq
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hp, hq⟩
        · exact Or.inr ⟨hp, hq⟩
      have hbridge_of : ∀ (d : Dart), canon d = e0 → d.1 ∈ S → (revDart d).1 ∉ S → False := by
        intro d hd hdS hrdS
        have hno_br := hbr s(d.1.1, d.2.1) d.2.2
        rw [isBridge_iff, not_not] at hno_br
        obtain ⟨pw⟩ := hno_br
        have hstay : ∀ {p q : V}, (G.deleteEdges {s(d.1.1, d.2.1)}).Walk p q → inS p → inS q := by
          intro p q pw; induction pw with
          | nil => exact id
          | @cons p t q hpt _ ih =>
            intro hp; apply ih; by_contra ht
            rw [deleteEdges_adj, Set.mem_singleton_iff] at hpt
            apply hpt.2
            have hpt_f : s(p, t) ∈ G.edgeFinset := mem_edgeFinset.mpr (by simpa [mem_edgeSet] using hpt.1)
            rcases hcross_eq s(p, t) hpt_f p t rfl hp ht with ⟨heK, heq⟩ | ⟨heK, heq⟩
            · have he_e0 : chainOf s(p, t) hpt_f = e0 := mem_singleton.mp (he0 ▸ heK)
              rw [he_e0, ← hd] at heq
              by_cases hde : d = (canon d).1
              · rw [← hde] at heq; exact heq
              · have : revDart d = (canon d).1 := by
                  dsimp only [canon] at hde ⊢; split_ifs at hde ⊢
                  · exact absurd rfl hde
                  · rfl
                rw [← this] at heq
                exfalso; have hp_in : p ∈ s((revDart d).1.1, (revDart d).2.1) := by rw [← heq]; simp
                rcases Sym2.mem_iff.mp hp_in with h1 | h1
                · rw [h1] at hp; simp [inS, (revDart d).1.2] at hp; exact hrdS hp
                · have hd2 : G.degree (revDart d).2.1 ≠ 3 := by
                    intro h3; have hlen2 : (chainL d).length = 2 := by
                      obtain ⟨h2L, _, _, _, hmid, _⟩ := (hchainL d).choose
                      by_contra hne
                      have hmid_d := hmid ((chainL d).length - 2) (by omega) (by omega)
                      have : (revDart d).2.1 = (chainL d)[(chainL d).length - 2]'(by omega) := by
                        change (chainL d).reverse[1]'(by simp; omega) = _
                        simp [List.getElem_reverse, show (chainL d).length - 1 - 1 = (chainL d).length - 2 by omega]
                      rw [this] at h3; omega
                    have h2d : (revDart d).2.1 = d.1.1 := by
                      change (chainL d).reverse[1]'(by simp; omega) = d.1.1
                      simp [List.getElem_reverse, hlen2, (hchainL d).choose_spec.1]
                    have h1d : (revDart d).1.1 = d.2.1 := by
                      change (chainL d).reverse[0]'(by simp; omega) = d.2.1
                      simp [List.getElem_reverse, hlen2, (hchainL d).choose_spec.2]
                    rw [h2d, h1d] at heq; exact hpt.2 (heq.trans Sym2.eq_swap)
                  rw [h1] at hp; exact hnot_inS_deg2 _ hd2 ⟨hp, s(p, t), hpt_f, Sym2.mem_iff.mpr (Or.inl h1.symm), he_e0⟩
            · have he_e0 : chainOf s(p, t) hpt_f = e0 := mem_singleton.mp (he0 ▸ heK)
              rw [he_e0, ← hd] at heq
              by_cases hde : d = (canon d).1
              · rw [← hde] at heq
                exfalso
                have hp_in : p ∈ s((revDart d).1.1, (revDart d).2.1) := by rw [← heq]; simp
                rcases Sym2.mem_iff.mp hp_in with h1 | h1
                · rw [h1] at hp; simp [inS, (revDart d).1.2] at hp; exact hrdS hp
                · by_cases hlen2 : (chainL d).length = 2
                  · have h2d : (revDart d).2.1 = d.1.1 := by
                      change (chainL d).reverse[1]'(by simp; omega) = d.1.1
                      simp [List.getElem_reverse, hlen2, (hchainL d).choose_spec.1]
                    have h1d : (revDart d).1.1 = d.2.1 := by
                      change (chainL d).reverse[0]'(by simp; omega) = d.2.1
                      simp [List.getElem_reverse, hlen2, (hchainL d).choose_spec.2]
                    rw [h2d, h1d] at heq; exact hpt.2 (heq.trans Sym2.eq_swap)
                  · have hd2 : G.degree (revDart d).2.1 ≠ 3 := by
                      obtain ⟨h2L, _, _, _, hmid, _⟩ := (hchainL d).choose
                      have := hmid ((chainL d).length - 2) (by omega) (by omega)
                      have hrev1 : (revDart d).2.1 = (chainL d)[(chainL d).length - 2]'(by omega) := by
                        change (chainL d).reverse[1]'(by simp; omega) = _
                        simp [List.getElem_reverse, show (chainL d).length - 1 - 1 = (chainL d).length - 2 by omega]
                      rw [hrev1]; omega
                    rw [h1] at hp; exact hnot_inS_deg2 _ hd2 ⟨hp, s(p, t), hpt_f, Sym2.mem_iff.mpr (Or.inl h1.symm), he_e0⟩
              · have : revDart d = (canon d).1 := by
                  dsimp only [canon] at hde ⊢; split_ifs at hde ⊢
                  · exact absurd rfl hde
                  · rfl
                rw [← this, hrev_inv d] at heq; exact heq
        have hd_in : inS d.1.1 := by simp [inS, d.1.2, hdS]
        have hd2_in : inS d.2.1 := hstay pw hd_in
        by_cases hd2_3 : G.degree d.2.1 = 3
        · have : (⟨d.2.1, hd2_3⟩ : W) = (revDart d).1 := by
            have hlen2 : (chainL d).length = 2 := by
              obtain ⟨h2L, _, _, _, hmid, _⟩ := (hchainL d).choose
              by_contra hne
              have := hmid 1 (by omega) (by omega)
              rw [(hchainL d).choose_spec.2] at this; omega
            apply Subtype.ext
            change d.2.1 = (chainL d).reverse[0]'(by simp; omega)
            simp [List.getElem_reverse, hlen2, (hchainL d).choose_spec.2]
          simp [inS, hd2_3, this] at hd2_in; exact hrdS hd2_in
        · have hd2_ch : chainOf s(d.1.1, d.2.1) (mem_edgeFinset.mpr d.2.2) = e0 := by
            rw [← hd]; exact hchainOf_eq _ (mem_edgeFinset.mpr d.2.2) d (mem_chainEdges_iff.mpr ⟨0, by obtain ⟨h, _⟩ := (hchainL d).choose; omega, by simp [(hchainL d).choose_spec.1, (hchainL d).choose_spec.2]⟩)
          exact hnot_inS_deg2 d.2.1 hd2_3 ⟨hd2_in, s(d.1.1, d.2.1), mem_edgeFinset.mpr d.2.2, by simp, hd2_ch⟩
      rcases hside with ⟨h1s, h2s⟩ | ⟨h1s, h2s⟩
      · exact hbridge_of e0.1 (Subtype.ext (by simp [canon, e0.2])) h1s h2s
      · exact hbridge_of (revDart e0.1) (by rw [hcanon_rev]; exact Subtype.ext (by simp [canon, e0.2])) h1s (by rwa [hrev_inv])
    have := hK_ne.card_pos
    exact (by change 2 ≤ K.card; omega)
  let M : CubicMulti W E := {
    ends := ends
    loopless := fun e hd => by
      simp only [ends, Sym2.mk_isDiag_iff] at hd
      exact hno_loop e.1 hd.symm
    cubic := hcub
    conn2 := hconn2
  }
  -- At every degree-3 vertex `v`, `chainOf` bijects incident edges of `G` onto `incEdges ends ⟨v, hv3⟩`!
  have hdeg3_mem : ∀ (v : W) (e : Sym2 V) (he : e ∈ G.edgeFinset),
      v.1 ∈ e → chainOf e he ∈ incEdges ends v := by
    intro v e he hve
    simp only [incEdges, mem_filter, mem_univ, true_and, ends, Sym2.mem_iff]
    obtain ⟨i, hi, hiq⟩ := mem_chainEdges_iff.mp (hchainOf_mem e he)
    obtain ⟨_, _, _, _, hmid, _⟩ := (hchainL (chainOf e he).1).choose
    have hv_in : v.1 = (chainL (chainOf e he).1)[i]'(by omega) ∨ v.1 = (chainL (chainOf e he).1)[i + 1]'hi := by
      rw [hiq, Sym2.mem_iff] at hve; exact hve
    rcases hv_in with h | h
    · have hi0 : i = 0 := by by_contra hne; have := hmid i (by omega) (by omega); rw [← h, v.2] at this; omega
      subst hi0; exact Or.inl (Subtype.ext (h.trans (hchainL _).choose_spec.1))
    · have hil : i + 1 = (chainL (chainOf e he).1).length - 1 := by
        by_contra hne; have := hmid (i + 1) (by omega) (by omega); rw [← h, v.2] at this; omega
      right; apply Subtype.ext
      have : ((revDart (chainOf e he).1).1.1) = (chainL (chainOf e he).1).reverse[0]'(by simp; omega) := rfl
      rw [this]; simp [List.getElem_reverse, ← hil, h]
  have hdeg3_inj : ∀ (v : W) (e1 : Sym2 V) (h1 : e1 ∈ G.edgeFinset) (hv1 : v.1 ∈ e1)
      (e2 : Sym2 V) (h2 : e2 ∈ G.edgeFinset) (hv2 : v.1 ∈ e2),
      chainOf e1 h1 = chainOf e2 h2 → e1 = e2 := by
    intro v e1 h1 hv1 e2 h2 hv2 hch
    let e0 := chainOf e1 h1
    have huniq_at : ∀ e (he : e ∈ G.edgeFinset), v.1 ∈ e → e ∈ chainEdges (chainL e0.1) →
        e = if e0.1.1 = v then s(e0.1.1.1, e0.1.2.1) else s((revDart e0.1).1.1, (revDart e0.1).2.1) := by
      intro e he hve hm
      obtain ⟨i, hi, hiq⟩ := mem_chainEdges_iff.mp hm
      obtain ⟨_, _, _, _, hmid, _⟩ := (hchainL e0.1).choose
      have hv_in : v.1 = (chainL e0.1)[i]'(by omega) ∨ v.1 = (chainL e0.1)[i + 1]'hi := by
        rw [hiq, Sym2.mem_iff] at hve; exact hve
      rcases hv_in with h | h
      · have hi0 : i = 0 := by by_contra hne; have := hmid i (by omega) (by omega); rw [← h, v.2] at this; omega
        subst hi0
        have heq_v : e0.1.1 = v := Subtype.ext ((hchainL e0.1).choose_spec.1.symm.trans h.symm)
        simp only [heq_v, ↓reduceIte, hiq, (hchainL e0.1).choose_spec.1, (hchainL e0.1).choose_spec.2]
      · have hil : i + 1 = (chainL e0.1).length - 1 := by
          by_contra hne; have := hmid (i + 1) (by omega) (by omega); rw [← h, v.2] at this; omega
        have hrev_v : (revDart e0.1).1 = v := Subtype.ext (by
          change (chainL e0.1).reverse[0]'(by simp; omega) = v.1; simp [List.getElem_reverse, ← hil, h])
        have hne_v : e0.1.1 ≠ v := fun heq => hno_loop e0.1 (hrev_v.trans heq.symm)
        rw [if_neg hne_v, hiq, Sym2.eq_swap]
        have h0 : (chainL e0.1)[i + 1]'hi = (revDart e0.1).1.1 := by
          change _ = (chainL e0.1).reverse[0]'(by simp; omega); simp [List.getElem_reverse, hil]
        have h1' : (chainL e0.1)[i]'(by omega) = (revDart e0.1).2.1 := by
          change _ = (chainL e0.1).reverse[1]'(by simp; omega)
          simp [List.getElem_reverse, show (chainL e0.1).length - 1 - 1 = i by omega]
        rw [h0, h1']
    have hm1 := hchainOf_mem e1 h1
    have hm2 := hchainOf_mem e2 h2
    rw [← hch] at hm2
    exact (huniq_at e1 h1 hv1 hm1).trans (huniq_at e2 h2 hv2 hm2).symm
  have hdeg3_surj : ∀ (v : W) (e0 : E), e0 ∈ incEdges ends v →
      ∃ e : Sym2 V, ∃ (he : e ∈ G.edgeFinset), v.1 ∈ e ∧ chainOf e he = e0 := by
    intro v e0 he0
    simp only [incEdges, mem_filter, mem_univ, true_and, ends, Sym2.mem_iff] at he0
    rcases he0 with rfl | hrv
    · have hm0 : s(e0.1.1.1, e0.1.2.1) ∈ G.edgeFinset := mem_edgeFinset.mpr e0.1.2.2
      refine ⟨s(e0.1.1.1, e0.1.2.1), hm0, by simp, ?_⟩
      rw [hchainOf_eq _ hm0 e0.1 (mem_chainEdges_iff.mpr ⟨0, by obtain ⟨h, _⟩ := (hchainL e0.1).choose; omega, by simp [(hchainL e0.1).choose_spec.1, (hchainL e0.1).choose_spec.2]⟩)]
      exact Subtype.ext (by simp [canon, e0.2])
    · have hm0 : s((revDart e0.1).1.1, (revDart e0.1).2.1) ∈ G.edgeFinset := mem_edgeFinset.mpr (revDart e0.1).2.2
      refine ⟨s((revDart e0.1).1.1, (revDart e0.1).2.1), hm0, by simp [hrv], ?_⟩
      rw [hchainOf_eq _ hm0 (revDart e0.1) (mem_chainEdges_iff.mpr ⟨0, by obtain ⟨h, _⟩ := (hchainL (revDart e0.1)).choose; omega, by simp [(hchainL (revDart e0.1)).choose_spec.1, (hchainL (revDart e0.1)).choose_spec.2]⟩), hcanon_rev]
      exact Subtype.ext (by simp [canon, e0.2])
  -- Apply our 10-vertex theorem to M!
  rcases cubicMulti_10_color_or_petersen M hWcard with ⟨c, hc⟩ | ⟨fv, fe, hiff⟩
  · -- Contradiction: a 3-edge-coloring of M lifts to a 4-flow (S, T) of G!
    exfalso; apply hno4
    let S : Finset (Sym2 V) := G.edgeFinset.filter fun e =>
      ∃ (he : e ∈ G.edgeFinset), c (chainOf e he) = 0 ∨ c (chainOf e he) = 2
    let T : Finset (Sym2 V) := G.edgeFinset.filter fun e =>
      ∃ (he : e ∈ G.edgeFinset), c (chainOf e he) = 1 ∨ c (chainOf e he) = 2
    refine ⟨S, T, filter_subset _ _, filter_subset _ _, ?_, ?_, ?_⟩
    · ext e; simp only [S, T, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro he
        match hval : c (chainOf e he) with
        | ⟨0, _⟩ => exact Or.inl ⟨he, he, Or.inl hval⟩
        | ⟨1, _⟩ => exact Or.inr ⟨he, he, Or.inl hval⟩
        | ⟨2, _⟩ => exact Or.inl ⟨he, he, Or.inr hval⟩
    · intro v; rcases h23 v with hv2 | hv3
      · have hc2 : (G.edgeFinset.filter (v ∈ ·)).card = 2 := by
          rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree, hv2]
        obtain ⟨e1, e2, he12, heq⟩ := card_eq_two.mp hc2
        have ⟨h1m, h1v⟩ := mem_filter.mp (show e1 ∈ G.edgeFinset.filter (v ∈ ·) by rw [heq]; simp)
        have ⟨h2m, h2v⟩ := mem_filter.mp (show e2 ∈ G.edgeFinset.filter (v ∈ ·) by rw [heq]; simp)
        have hsame := hdeg2_same v hv2 e1 h1m h1v e2 h2m h2v
        by_cases hp : c (chainOf e1 h1m) = 0 ∨ c (chainOf e1 h1m) = 2
        · have : S.filter (v ∈ ·) = {e1, e2} := by
            ext e; simp only [S, mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨hm, _⟩, hv⟩
              have : e ∈ G.edgeFinset.filter (v ∈ ·) := mem_filter.mpr ⟨hm, hv⟩
              rw [heq] at this; simpa using this
            · rintro (rfl | rfl)
              · exact ⟨⟨h1m, h1m, hp⟩, h1v⟩
              · exact ⟨⟨h2m, h2m, hsame ▸ hp⟩, h2v⟩
          rw [this, card_pair he12]; exact ⟨1, rfl⟩
        · have : S.filter (v ∈ ·) = ∅ := by
            ext e; simp only [S, mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨⟨hm, he, hval⟩, hv⟩
            have : e ∈ G.edgeFinset.filter (v ∈ ·) := mem_filter.mpr ⟨hm, hv⟩
            rw [heq] at this; simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | rfl
            · exact hp hval
            · exact hp (hsame ▸ hval)
          rw [this, card_empty]; exact ⟨0, rfl⟩
      · have hbij : (S.filter (v ∈ ·)).card = ({0, 2} : Finset (Fin 3)).card := by
          apply card_bij (fun e he => c (chainOf e (mem_filter.mp (mem_filter.mp he).1).1))
          · intro e he; obtain ⟨_, _, hval⟩ := mem_filter.mp (mem_filter.mp he).1
            rcases hval with h | h <;> simp [h]
          · intro e1 h1 e2 h2 hEq
            have h1m := mem_filter.mp (mem_filter.mp h1).1
            have h2m := mem_filter.mp (mem_filter.mp h2).1
            have hv1 := (mem_filter.mp h1).2
            have hv2 := (mem_filter.mp h2).2
            apply hdeg3_inj ⟨v, hv3⟩ e1 h1m.1 hv1 e2 h2m.1 hv2
            by_contra hch_ne
            exact hc ⟨v, hv3⟩ _ (hdeg3_mem ⟨v, hv3⟩ e1 h1m.1 hv1) _ (hdeg3_mem ⟨v, hv3⟩ e2 h2m.1 hv2) hch_ne hEq
          · intro k hk
            obtain ⟨e0, he0_m, he0_c⟩ := color_surj_at ends hcub c hc ⟨v, hv3⟩ k
            obtain ⟨e, hem, hve, hche⟩ := hdeg3_surj ⟨v, hv3⟩ e0 he0_m
            have hval : c (chainOf e hem) = 0 ∨ c (chainOf e hem) = 2 := by
              rw [hche, he0_c]; simpa using hk
            exact ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨hem, hem, hval⟩, hve⟩, by rw [hche, he0_c]⟩
        rw [hbij]; exact ⟨1, by decide⟩
    · intro v; rcases h23 v with hv2 | hv3
      · have hc2 : (G.edgeFinset.filter (v ∈ ·)).card = 2 := by
          rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree, hv2]
        obtain ⟨e1, e2, he12, heq⟩ := card_eq_two.mp hc2
        have ⟨h1m, h1v⟩ := mem_filter.mp (show e1 ∈ G.edgeFinset.filter (v ∈ ·) by rw [heq]; simp)
        have ⟨h2m, h2v⟩ := mem_filter.mp (show e2 ∈ G.edgeFinset.filter (v ∈ ·) by rw [heq]; simp)
        have hsame := hdeg2_same v hv2 e1 h1m h1v e2 h2m h2v
        by_cases hp : c (chainOf e1 h1m) = 1 ∨ c (chainOf e1 h1m) = 2
        · have : T.filter (v ∈ ·) = {e1, e2} := by
            ext e; simp only [T, mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨⟨hm, _⟩, hv⟩
              have : e ∈ G.edgeFinset.filter (v ∈ ·) := mem_filter.mpr ⟨hm, hv⟩
              rw [heq] at this; simpa using this
            · rintro (rfl | rfl)
              · exact ⟨⟨h1m, h1m, hp⟩, h1v⟩
              · exact ⟨⟨h2m, h2m, hsame ▸ hp⟩, h2v⟩
          rw [this, card_pair he12]; exact ⟨1, rfl⟩
        · have : T.filter (v ∈ ·) = ∅ := by
            ext e; simp only [T, mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨⟨hm, he, hval⟩, hv⟩
            have : e ∈ G.edgeFinset.filter (v ∈ ·) := mem_filter.mpr ⟨hm, hv⟩
            rw [heq] at this; simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | rfl
            · exact hp hval
            · exact hp (hsame ▸ hval)
          rw [this, card_empty]; exact ⟨0, rfl⟩
      · have hbij : (T.filter (v ∈ ·)).card = ({1, 2} : Finset (Fin 3)).card := by
          apply card_bij (fun e he => c (chainOf e (mem_filter.mp (mem_filter.mp he).1).1))
          · intro e he; obtain ⟨_, _, hval⟩ := mem_filter.mp (mem_filter.mp he).1
            rcases hval with h | h <;> simp [h]
          · intro e1 h1 e2 h2 hEq
            have h1m := mem_filter.mp (mem_filter.mp h1).1
            have h2m := mem_filter.mp (mem_filter.mp h2).1
            have hv1 := (mem_filter.mp h1).2
            have hv2 := (mem_filter.mp h2).2
            apply hdeg3_inj ⟨v, hv3⟩ e1 h1m.1 hv1 e2 h2m.1 hv2
            by_contra hch_ne
            exact hc ⟨v, hv3⟩ _ (hdeg3_mem ⟨v, hv3⟩ e1 h1m.1 hv1) _ (hdeg3_mem ⟨v, hv3⟩ e2 h2m.1 hv2) hch_ne hEq
          · intro k hk
            obtain ⟨e0, he0_m, he0_c⟩ := color_surj_at ends hcub c hc ⟨v, hv3⟩ k
            obtain ⟨e, hem, hve, hche⟩ := hdeg3_surj ⟨v, hv3⟩ e0 he0_m
            have hval : c (chainOf e hem) = 1 ∨ c (chainOf e hem) = 2 := by
              rw [hche, he0_c]; simpa using hk
            exact ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨hem, hem, hval⟩, hve⟩, by rw [hche, he0_c]⟩
        rw [hbij]; exact ⟨1, by decide⟩
  · -- Petersen isomorphism: pull back K along φ(e) = fe (chainOf e)!
    let φ : Sym2 V → Fin 15 := fun e =>
      if he : e ∈ G.edgeFinset then fe (chainOf e he) else 0
    refine ⟨φ, fun K hK v => ?_⟩
    rcases h23 v with hv2 | hv3
    · have hc2 : (G.edgeFinset.filter (v ∈ ·)).card = 2 := by
        rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree, hv2]
      obtain ⟨e1, e2, he12, heq⟩ := card_eq_two.mp hc2
      have ⟨h1m, h1v⟩ := mem_filter.mp (show e1 ∈ G.edgeFinset.filter (v ∈ ·) by rw [heq]; simp)
      have ⟨h2m, h2v⟩ := mem_filter.mp (show e2 ∈ G.edgeFinset.filter (v ∈ ·) by rw [heq]; simp)
      have hsame : φ e1 = φ e2 := by
        simp [φ, mem_edgeFinset.mp h1m, mem_edgeFinset.mp h2m, hdeg2_same v hv2 e1 h1m h1v e2 h2m h2v]
      by_cases hmemK : φ e1 ∈ K
      · have : (G.edgeFinset.filter (fun e => φ e ∈ K)).filter (v ∈ ·) = {e1, e2} := by
          ext e; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨⟨hm, _⟩, hv⟩
            have : e ∈ G.edgeFinset.filter (v ∈ ·) := mem_filter.mpr ⟨hm, hv⟩
            rw [heq] at this; simpa using this
          · rintro (rfl | rfl) <;> [exact ⟨⟨h1m, hmemK⟩, h1v⟩; exact ⟨⟨h2m, hsame ▸ hmemK⟩, h2v⟩]
        rw [this, card_pair he12]; exact ⟨1, rfl⟩
      · have : (G.edgeFinset.filter (fun e => φ e ∈ K)).filter (v ∈ ·) = ∅ := by
          ext e; simp only [mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hm, hK'⟩, hv⟩
          have : e ∈ G.edgeFinset.filter (v ∈ ·) := mem_filter.mpr ⟨hm, hv⟩
          rw [heq] at this; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl <;> [exact hmemK hK'; exact hmemK (hsame ▸ hK')]
        rw [this, card_empty]; exact ⟨0, rfl⟩
    · have hbij : ((G.edgeFinset.filter (fun e => φ e ∈ K)).filter (v ∈ ·)).card =
          (K ∩ petInc (fv ⟨v, hv3⟩)).card := by
        apply card_bij (fun e _ => φ e)
        · intro e he
          have hmf := mem_filter.mp he
          have hmf1 := mem_filter.mp hmf.1
          have hem := hmf1.1
          have hK' := hmf1.2
          have hve := hmf.2
          refine mem_inter.mpr ⟨hK', ?_⟩
          simp only [φ, hem, ↓reduceDIte]
          rw [← hiff ⟨v, hv3⟩ (chainOf e hem)]
          exact (mem_filter.mp (hdeg3_mem ⟨v, hv3⟩ e hem hve)).2
        · intro e1 h1 e2 h2 hEq
          have hm1 := mem_filter.mp h1; have h1m := (mem_filter.mp hm1.1).1; have hv1 := hm1.2
          have hm2 := mem_filter.mp h2; have h2m := (mem_filter.mp hm2.1).1; have hv2 := hm2.2
          simp only [φ, h1m, h2m, ↓reduceDIte] at hEq
          exact hdeg3_inj ⟨v, hv3⟩ e1 h1m hv1 e2 h2m hv2 (fe.injective hEq)
        · intro k hk
          have ⟨hkK, hkP⟩ := mem_inter.mp hk
          let e0 : E := fe.symm k
          have he0_m : e0 ∈ incEdges ends ⟨v, hv3⟩ := by
            simp only [incEdges, mem_filter, mem_univ, true_and]
            rw [hiff ⟨v, hv3⟩ e0]; simpa [e0] using hkP
          obtain ⟨e, hem, hve, hche⟩ := hdeg3_surj ⟨v, hv3⟩ e0 he0_m
          have hes : e ∈ G.edgeSet := mem_edgeFinset.mp hem
          refine ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨hem, ?_⟩, hve⟩, ?_⟩
          · simp [φ, hes, hche, e0, hkK]
          · simp [φ, hes, hche, e0]
      rw [hbij]; exact hK (fv ⟨v, hv3⟩)
