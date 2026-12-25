import OMAReductions.R_Erdos761_erdos_761_parts_ii_R1
import Mathlib

-- Step Erdos761.erdos_761.parts.ii.R1.H2: Sauer–Shelah bound for acyclic orientations
-- Credit: @longvvy

/-!
# Sauer–Shelah bound for acyclic orientations

This file proves `OMA.R_Erdos761_erdos_761_parts_ii_R1.H2`.
Any edge subset shattered by acyclic orientations cannot contain a cycle (since a cycle can be
oriented cyclically), so it is a forest and has fewer than `max 1 |V(B)|` edges. Applying
Mathlib's Sauer–Shelah lemma yields the desired bound on the number of acyclic orientations.
-/

namespace Erdos761H2Aux

open Finset

private def edgeRel {n : ℕ} {B : Finset (Fin n × Fin n)} (y : B → Bool) (a b : Fin n) : Prop :=
  ∃ e : B, (y e = true ∧ e.val = (a, b)) ∨ (y e = false ∧ e.val = (b, a))

private def toSet {α : Type*} [Fintype α] [DecidableEq α] (y : α → Bool) : Finset α :=
  Finset.univ.filter (fun e => y e = true)

private lemma mem_toSet {α : Type*} [Fintype α] [DecidableEq α] (y : α → Bool) (e : α) :
    e ∈ toSet y ↔ y e = true := by
  simp [toSet]

private lemma toSet_injective {α : Type*} [Fintype α] [DecidableEq α] :
    Function.Injective (toSet (α := α)) := by
  intro y₁ y₂ h
  funext e
  have he : y₁ e = true ↔ y₂ e = true := by
    rw [← mem_toSet, ← mem_toSet, h]
  cases hy1 : y₁ e <;> cases hy2 : y₂ e <;> simp_all

private def verts {n : ℕ} {B : Finset (Fin n × Fin n)} (S : Finset B) : Finset (Fin n) :=
  S.image (fun e => e.val.1) ∪ S.image (fun e => e.val.2)

private lemma mem_verts {n : ℕ} {B : Finset (Fin n × Fin n)} {S : Finset B} {v : Fin n} :
    v ∈ verts S ↔ ∃ e ∈ S, e.val.1 = v ∨ e.val.2 = v := by
  simp only [verts, mem_union, mem_image]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, he, Or.inl h⟩
    · exact ⟨e, he, Or.inr h⟩
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩

private lemma verts_subset_endpoints {n : ℕ} {B : Finset (Fin n × Fin n)} (S : Finset B) :
    verts S ⊆ B.image Prod.fst ∪ B.image Prod.snd := by
  intro v hv
  rw [mem_verts] at hv
  obtain ⟨e, _, h | h⟩ := hv
  · exact mem_union_left _ (mem_image.mpr ⟨e.val, e.property, h⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨e.val, e.property, h⟩)

private lemma verts_erase_subset {n : ℕ} {B : Finset (Fin n × Fin n)} (T : Finset B) (e : B) :
    verts (T.erase e) ⊆ verts T := by
  intro v hv
  rw [mem_verts] at hv ⊢
  obtain ⟨e', he', h⟩ := hv
  exact ⟨e', mem_of_mem_erase he', h⟩

private lemma not_rev_mem_zip_rotate {α : Type*} [DecidableEq α]
    {cyc : List α} (hnd : cyc.Nodup) (hlen : 3 ≤ cyc.length) {a b : α}
    (h1 : (a, b) ∈ cyc.zip (cyc.rotate 1)) : (b, a) ∉ cyc.zip (cyc.rotate 1) := by
  intro h2
  rw [List.mem_iff_getElem] at h1 h2
  obtain ⟨i, hi, hpi⟩ := h1
  obtain ⟨j, hj, hpj⟩ := h2
  have hlen_zip : (cyc.zip (cyc.rotate 1)).length = cyc.length := by simp
  have hi' : i < cyc.length := hlen_zip ▸ hi
  have hj' : j < cyc.length := hlen_zip ▸ hj
  have h1l : cyc[i]'hi' = a := by simpa using congrArg Prod.fst hpi
  have h1r : cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = b := by
    have := congrArg Prod.snd hpi
    simpa [List.getElem_rotate] using this
  have h2l : cyc[j]'hj' = b := by simpa using congrArg Prod.fst hpj
  have h2r : cyc[(j + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = a := by
    have := congrArg Prod.snd hpj
    simpa [List.getElem_rotate] using this
  have hij : (i + 1) % cyc.length = j := by
    exact (List.Nodup.getElem_inj_iff hnd).mp (h1r.trans h2l.symm)
  have hji : (j + 1) % cyc.length = i := by
    exact (List.Nodup.getElem_inj_iff hnd).mp (h2r.trans h1l.symm)
  have hmod : (i + 2) % cyc.length = i := by
    have h1 : ((i + 1) % cyc.length + 1) % cyc.length = i := by rw [hij]; exact hji
    rwa [Nat.mod_add_mod, show i + 1 + 1 = i + 2 by omega] at h1
  by_cases hlt : i + 2 < cyc.length
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · have hmod2 : (i + 2) % cyc.length = i + 2 - cyc.length := by
      have : i + 2 = cyc.length + (i + 2 - cyc.length) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2] at hmod; omega

private lemma transGen_of_zip_rotate {α : Type*} {R : α → α → Prop}
    {cyc : List α} (hc : cyc ≠ [])
    (hR : ∀ p ∈ cyc.zip (cyc.rotate 1), R p.1 p.2) :
    Relation.TransGen R (cyc.head hc) (cyc.head hc) := by
  have hlen : 0 < cyc.length := List.length_pos_of_ne_nil hc
  have hstep : ∀ i (hi : i < cyc.length),
      R (cyc[i]'hi) (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ hlen)) := by
    intro i hi
    have hmem : (cyc[i]'hi, cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ hlen)) ∈
        cyc.zip (cyc.rotate 1) := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [hi], ?_⟩
      simp [List.getElem_rotate]
    exact hR _ hmem
  have hreach : ∀ k, 1 ≤ k → k ≤ cyc.length →
      Relation.TransGen R (cyc[0]'hlen) (cyc[k % cyc.length]'(Nat.mod_lt _ hlen)) := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        exact Relation.TransGen.single (hstep 0 hlen)
      · have hk_pos : 1 ≤ k := by omega
        have hk_lt : k < cyc.length := by omega
        have prev := ih hk_pos (by omega)
        have heq : k % cyc.length = k := Nat.mod_eq_of_lt hk_lt
        have prev' : Relation.TransGen R (cyc[0]'hlen) (cyc[k]'hk_lt) := by
          simpa [heq] using prev
        exact prev'.tail (hstep k hk_lt)
  have hfin := hreach cyc.length hlen le_rfl
  have hhead : cyc[0]'hlen = cyc.head hc := (List.head_eq_getElem_zero hc).symm
  simpa [Nat.mod_self, hhead] using hfin

private lemma isChain_getElem {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} (h : l.IsChain R) (i : ℕ) (hi : i + 1 < l.length),
      R l[i] l[i + 1]
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: _ :: _, h, 0, _ => by
    rw [List.isChain_cons_cons] at h
    exact h.1
  | _ :: _ :: _, h, i + 1, hi => by
    rw [List.isChain_cons_cons] at h
    exact isChain_getElem h.2 i (by simpa using hi)

private lemma exists_longest_simple_chain {n : ℕ} {adj : Fin n → Fin n → Prop}
    {a b : Fin n} (hab : adj a b) (hne : a ≠ b) :
    ∃ p : List (Fin n), p.Nodup ∧ p.IsChain adj ∧ 2 ≤ p.length ∧
      ∀ q : List (Fin n), q.Nodup → q.IsChain adj → q.length ≤ p.length := by
  classical
  let lengths : Finset ℕ := (Finset.range (n + 1)).filter
    (fun k => ∃ q : List (Fin n), q.length = k ∧ q.Nodup ∧ q.IsChain adj)
  have h2_le : 2 ≤ n := by
    have : ([a, b] : List (Fin n)).length ≤ Fintype.card (Fin n) :=
      (by simp [hne] : ([a, b] : List (Fin n)).Nodup).length_le_card
    simpa using this
  have h2_mem : 2 ∈ lengths := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), [a, b], rfl, ?_, ?_⟩
    · simp [hne]
    · simp [hab]
  let m := lengths.max' ⟨2, h2_mem⟩
  have hm_mem : m ∈ lengths := max'_mem lengths ⟨2, h2_mem⟩
  have hm_ge : 2 ≤ m := le_max' lengths 2 h2_mem
  obtain ⟨p, hp_len, hp_nd, hp_ch⟩ := (mem_filter.mp hm_mem).2
  refine ⟨p, hp_nd, hp_ch, hp_len ▸ hm_ge, ?_⟩
  intro q hq_nd hq_ch
  have hq_le_n : q.length ≤ n := by
    simpa using hq_nd.length_le_card
  have hq_mem : q.length ∈ lengths :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), q, rfl, hq_nd, hq_ch⟩
  have : q.length ≤ m := le_max' lengths q.length hq_mem
  omega

section ShattersForest

variable {n : ℕ} {B : Finset (Fin n × Fin n)}

private lemma no_self_loop_of_shatters {bad : Finset (B → Bool)}
    (hbad : ∀ y : B → Bool, y ∈ bad → ¬ ∃ v : Fin n, Relation.TransGen (edgeRel y) v v)
    {T : Finset B} (hsh : (bad.image toSet).Shatters T) {e : B} :
    e.val.1 ≠ e.val.2 := by
  intro heq
  obtain ⟨u, hu⟩ := hsh.nonempty
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
  apply hbad y hy
  refine ⟨e.val.1, Relation.TransGen.single ⟨e, ?_⟩⟩
  cases hy_e : y e
  · right; exact ⟨rfl, Prod.ext rfl heq.symm⟩
  · left; exact ⟨rfl, Prod.ext rfl heq.symm⟩

private lemma no_reversed_of_shatters {bad : Finset (B → Bool)}
    (hbad : ∀ y : B → Bool, y ∈ bad → ¬ ∃ v : Fin n, Relation.TransGen (edgeRel y) v v)
    {T : Finset B} (hsh : (bad.image toSet).Shatters T)
    {e₁ e₂ : B} (he₁ : e₁ ∈ T) (he₂ : e₂ ∈ T) {a b : Fin n}
    (h1 : e₁.val = (a, b)) (h2 : e₂.val = (b, a)) : False := by
  have hsub : ({e₁, e₂} : Finset B) ⊆ T := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  obtain ⟨u, hu, hTu⟩ := hsh hsub
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
  have hy1 : y e₁ = true := by
    have : e₁ ∈ T ∩ toSet y := hTu ▸ mem_insert_self e₁ {e₂}
    exact (mem_toSet y e₁).mp (mem_inter.mp this).2
  have hy2 : y e₂ = true := by
    have : e₂ ∈ T ∩ toSet y := hTu ▸ mem_insert_of_mem (mem_singleton_self e₂)
    exact (mem_toSet y e₂).mp (mem_inter.mp this).2
  apply hbad y hy
  refine ⟨a, ?_⟩
  have hr1 : edgeRel y a b := ⟨e₁, Or.inl ⟨hy1, h1⟩⟩
  have hr2 : edgeRel y b a := ⟨e₂, Or.inl ⟨hy2, h2⟩⟩
  exact (Relation.TransGen.single hr1).tail hr2

private lemma no_cycle_of_shatters {bad : Finset (B → Bool)}
    (hbad : ∀ y : B → Bool, y ∈ bad → ¬ ∃ v : Fin n, Relation.TransGen (edgeRel y) v v)
    {T : Finset B} (hsh : (bad.image toSet).Shatters T)
    {c : List (Fin n)} (hnd : c.Nodup) (hlen : 3 ≤ c.length)
    (hcy : ∀ p ∈ c.zip (c.rotate 1), ∃ e ∈ T, e.val = p ∨ e.val = (p.2, p.1)) :
    False := by
  classical
  let arcs : List (Fin n × Fin n) := c.zip (c.rotate 1)
  let t : Finset B := T.filter (fun e => e.val ∈ arcs)
  have ht_sub : t ⊆ T := filter_subset _ T
  obtain ⟨u, hu, hTu⟩ := hsh ht_sub
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
  have hmem_iff : ∀ e ∈ T, y e = true ↔ e.val ∈ arcs := by
    intro e he
    have : e ∈ T ∩ toSet y ↔ e ∈ t := by rw [hTu]
    simpa [t, mem_toSet, he] using this
  have hR : ∀ p ∈ arcs, edgeRel y p.1 p.2 := by
    intro p hp
    obtain ⟨e, heT, hdir | hrev⟩ := hcy p hp
    · refine ⟨e, Or.inl ⟨(hmem_iff e heT).mpr (hdir ▸ hp), hdir⟩⟩
    · have hnot : e.val ∉ arcs := by
        rw [hrev]
        exact not_rev_mem_zip_rotate hnd hlen hp
      have hy_false : y e = false := by
        cases hye : y e
        · rfl
        · exfalso; exact hnot ((hmem_iff e heT).mp hye)
      refine ⟨e, Or.inr ⟨hy_false, hrev⟩⟩
  have hne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  exact hbad y hy ⟨c.head hne, transGen_of_zip_rotate hne hR⟩

private lemma exists_leaf_edge_of_shatters {bad : Finset (B → Bool)}
    (hbad : ∀ y : B → Bool, y ∈ bad → ¬ ∃ v : Fin n, Relation.TransGen (edgeRel y) v v)
    {T : Finset B} (hsh : (bad.image toSet).Shatters T) (hT : T.Nonempty) :
    ∃ e ∈ T, e.val.1 ∉ verts (T.erase e) ∨ e.val.2 ∉ verts (T.erase e) := by
  by_contra hno
  push Not at hno
  let adj : Fin n → Fin n → Prop := fun u v => ∃ e ∈ T, e.val = (u, v) ∨ e.val = (v, u)
  have hsym : ∀ u v, adj u v → adj v u := fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩
  have hirr : ∀ v, ¬ adj v v := by
    rintro v ⟨e, _, h | h⟩
    · exact no_self_loop_of_shatters hbad hsh (e := e) (by rw [h])
    · exact no_self_loop_of_shatters hbad hsh (e := e) (by rw [h])
  have htwo : ∀ v w, adj v w → ∃ u, adj v u ∧ u ≠ w := by
    rintro v w ⟨e, he, hvw | hwv⟩
    · have hv : v ∈ verts (T.erase e) := by
        have := (hno e he).1
        simpa [hvw] using this
      obtain ⟨e', he', he'1 | he'2⟩ := mem_verts.mp hv
      · refine ⟨e'.val.2, ⟨e', mem_of_mem_erase he', Or.inl (Prod.ext he'1 rfl)⟩, ?_⟩
        intro huw
        have hval : e'.val = e.val := by
          rw [hvw]; exact Prod.ext he'1 huw
        exact (mem_erase.mp he').1 (Subtype.ext hval)
      · refine ⟨e'.val.1, ⟨e', mem_of_mem_erase he', Or.inr (Prod.ext rfl he'2)⟩, ?_⟩
        intro huw
        exact no_reversed_of_shatters hbad hsh he (mem_of_mem_erase he') hvw (Prod.ext huw he'2)
    · have hv : v ∈ verts (T.erase e) := by
        have := (hno e he).2
        simpa [hwv] using this
      obtain ⟨e', he', he'1 | he'2⟩ := mem_verts.mp hv
      · refine ⟨e'.val.2, ⟨e', mem_of_mem_erase he', Or.inl (Prod.ext he'1 rfl)⟩, ?_⟩
        intro huw
        exact no_reversed_of_shatters hbad hsh he (mem_of_mem_erase he') hwv (Prod.ext he'1 huw)
      · refine ⟨e'.val.1, ⟨e', mem_of_mem_erase he', Or.inr (Prod.ext rfl he'2)⟩, ?_⟩
        intro huw
        have hval : e'.val = e.val := by
          rw [hwv]; exact Prod.ext huw he'2
        exact (mem_erase.mp he').1 (Subtype.ext hval)
  obtain ⟨e₀, he₀⟩ := hT
  have he₀_adj : adj e₀.val.1 e₀.val.2 := ⟨e₀, he₀, Or.inl rfl⟩
  have he₀_ne : e₀.val.1 ≠ e₀.val.2 := no_self_loop_of_shatters hbad hsh (e := e₀)
  obtain ⟨p, hp_nd, hp_ch, hp_len, hp_max⟩ := exists_longest_simple_chain he₀_adj he₀_ne
  match p, hp_nd, hp_ch, hp_len, hp_max with
  | v :: w :: rest, hp_nd, hp_ch, hp_len, hp_max =>
    rw [List.isChain_cons_cons] at hp_ch
    obtain ⟨u, hvu, huw⟩ := htwo v w hp_ch.1
    have hcons_ch : (u :: v :: w :: rest).IsChain adj := by
      rw [List.isChain_cons_cons]
      exact ⟨hsym v u hvu, List.isChain_cons_cons.mpr hp_ch⟩
    have hnot_nd : ¬ (u :: v :: w :: rest).Nodup := by
      intro hnd'
      have hle := hp_max (u :: v :: w :: rest) hnd' hcons_ch
      simp at hle
    have hu_mem : u ∈ v :: w :: rest := by
      rw [List.nodup_cons] at hnot_nd
      by_contra h
      exact hnot_nd ⟨h, hp_nd⟩
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hu_mem
    have hk_ne0 : k ≠ 0 := by
      rintro rfl
      simp only [List.getElem_cons_zero] at hpk
      subst hpk
      exact hirr v hvu
    have hk_ne1 : k ≠ 1 := by
      rintro rfl
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpk
      exact huw hpk.symm
    have hk_ge2 : 2 ≤ k := by omega
    let q : List (Fin n) := v :: w :: rest
    let cyc : List (Fin n) := q.take (k + 1)
    have hq_len : q.length = rest.length + 2 := by simp [q]
    have hk_lt_q : k < q.length := hk
    have hc_len : cyc.length = k + 1 := by
      simp only [cyc, List.length_take]
      omega
    have hc_nd : cyc.Nodup := hp_nd.sublist (List.take_sublist _ _)
    have hcy : ∀ x ∈ cyc.zip (cyc.rotate 1), adj x.1 x.2 := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      have hi' : i < cyc.length := by simpa using hi
      have hx1 : x.1 = cyc[i]'hi' := by simpa using (congrArg Prod.fst hxi).symm
      have hx2 : x.2 = cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) := by
        simpa [List.getElem_rotate] using (congrArg Prod.snd hxi).symm
      rw [hx1, hx2]
      by_cases hik : i < k
      · have hmod : (i + 1) % cyc.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod, cyc, List.getElem_take]
        exact isChain_getElem (List.isChain_cons_cons.mpr hp_ch) i (by omega)
      · have hik_eq : k = i := by omega
        subst hik_eq
        have hmod : (k + 1) % cyc.length = 0 := by rw [hc_len]; exact Nat.mod_self _
        simp only [hmod, cyc, List.getElem_take]
        have hck : q[k]'hk_lt_q = u := hpk
        have hc0 : q[0]'(by omega) = v := rfl
        rw [hck, hc0]
        exact hsym v u hvu
    exact no_cycle_of_shatters hbad hsh hc_nd (by omega) hcy

private lemma card_add_one_le_card_verts_of_shatters {bad : Finset (B → Bool)}
    (hbad : ∀ y : B → Bool, y ∈ bad → ¬ ∃ v : Fin n, Relation.TransGen (edgeRel y) v v)
    (T : Finset B) : (bad.image toSet).Shatters T → T.Nonempty →
    T.card + 1 ≤ (verts T).card := by
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hsh hT
    obtain ⟨e, heT, hleaf⟩ := exists_leaf_edge_of_shatters hbad hsh hT
    let T' := T.erase e
    have hss : T' ⊂ T := erase_ssubset heT
    have hsub : T' ⊆ T := erase_subset e T
    rcases T'.eq_empty_or_nonempty with hT'e | hT'ne
    · have hTeq : T = {e} := by
        ext x
        by_cases hxe : x = e
        · subst hxe; simp [heT]
        · have hx' : x ∉ T' := by simp [hT'e]
          simp only [T', mem_erase] at hx'
          simp [hxe, show x ∉ T from fun h => hx' ⟨hxe, h⟩]
      subst hTeq
      have hne : e.val.1 ≠ e.val.2 := no_self_loop_of_shatters hbad hsh (e := e)
      have hv : verts ({e} : Finset B) = {e.val.1, e.val.2} := by
        ext v; simp [mem_verts, eq_comm]
      rw [hv, card_singleton, card_pair hne]
    · have hih := ih T' hss (hsh.mono_right hsub) hT'ne
      have hv_ss : verts T' ⊂ verts T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨verts_erase_subset T e, ?_⟩
        intro heq
        rcases hleaf with h1 | h2
        · apply h1; rw [heq]; exact mem_verts.mpr ⟨e, heT, Or.inl rfl⟩
        · apply h2; rw [heq]; exact mem_verts.mpr ⟨e, heT, Or.inr rfl⟩
      have hv_lt : (verts T').card < (verts T).card := card_lt_card hv_ss
      have hc_eq : T'.card + 1 = T.card := card_erase_add_one heT
      omega

end ShattersForest

end Erdos761H2Aux

theorem OMA.solution : OMA.R_Erdos761_erdos_761_parts_ii_R1.H2 := by
  classical
  intro n B
  let bad : Finset (B → Bool) :=
    Finset.univ.filter (fun y => ¬ ∃ v : Fin n, Relation.TransGen (Erdos761H2Aux.edgeRel y) v v)
  refine ⟨bad, ?_, ?_⟩
  · have hbad : ∀ y : B → Bool, y ∈ bad →
        ¬ ∃ v : Fin n, Relation.TransGen (Erdos761H2Aux.edgeRel y) v v := by
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    let 𝒜 : Finset (Finset B) := bad.image Erdos761H2Aux.toSet
    have hcard_eq : bad.card = 𝒜.card := by
      exact (Finset.card_image_of_injective bad Erdos761H2Aux.toSet_injective).symm
    let m : ℕ := (B.image Prod.fst ∪ B.image Prod.snd).card
    have hvc : ∀ S ∈ 𝒜.shatterer, S.card < max 1 m := by
      intro S hS
      have hsh : 𝒜.Shatters S := Finset.mem_shatterer.mp hS
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · simp only [Finset.card_empty]; omega
      · have h1 := Erdos761H2Aux.card_add_one_le_card_verts_of_shatters hbad S hsh hSne
        have h2 : (Erdos761H2Aux.verts S).card ≤ m :=
          Finset.card_le_card (Erdos761H2Aux.verts_subset_endpoints S)
        omega
    have hvcDim : 𝒜.vcDim < max 1 m := by
      unfold Finset.vcDim
      exact (Finset.sup_lt_iff (show 0 < max 1 m by omega)).mpr hvc
    calc
      bad.card = 𝒜.card := hcard_eq
      _ ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
      _ ≤ ∑ j ∈ Finset.Iic 𝒜.vcDim, (Fintype.card B).choose j :=
        Finset.card_shatterer_le_sum_vcDim
      _ = ∑ j ∈ Finset.Iic 𝒜.vcDim, B.card.choose j := by
        simp [Fintype.card_coe]
      _ ≤ ∑ j ∈ Finset.range (max 1 m), B.card.choose j := by
        apply Finset.sum_le_sum_of_subset
        intro j hj
        rw [Finset.mem_Iic] at hj
        exact Finset.mem_range.mpr (by omega)
  · intro y hy
    by_contra h
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
