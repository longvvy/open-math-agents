import OMAReductions.R_mo_485458_R1_H3_R1
import Mathlib

-- Credit: @longvvy

open MeasureTheory Filter OMA.S_mo_485458
open scoped ENNReal Topology

namespace IsolatedVertexBound

private lemma exists_algebraicIndependent_fin :
    ∀ m : ℕ, ∃ f : Fin m → ℝ, AlgebraicIndependent ℚ f
  | 0 => ⟨Fin.elim0, algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ ℝ).injective⟩
  | m + 1 => by
      obtain ⟨f, hf⟩ := exists_algebraicIndependent_fin m
      let S : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range f)
      have hS_count : Countable S := by
        have hMv_count : Countable (MvPolynomial (Fin m) ℚ) :=
          Function.Injective.countable (f := AddMonoidAlgebra.coeff)
            (fun ⟨_⟩ ⟨_⟩ h => congrArg AddMonoidAlgebra.ofCoeff h)
        have hsurj : Function.Surjective
            (fun p : MvPolynomial (Fin m) ℚ =>
              (⟨MvPolynomial.aeval f p, by
                dsimp only [S]
                rw [Algebra.adjoin_range_eq_range_aeval]
                exact ⟨p, rfl⟩⟩ : S)) := by
          rintro ⟨a, ha⟩
          dsimp only [S] at ha
          rw [Algebra.adjoin_range_eq_range_aeval] at ha
          rcases ha with ⟨p, rfl⟩
          exact ⟨p, rfl⟩
        exact Function.Surjective.countable hsurj
      have hPoly_count : Countable (Polynomial S) :=
        Function.Injective.countable (f := fun p : Polynomial S => p.toFinsupp.coeff)
          (fun a b h => Polynomial.ext fun k => congrArg (fun u : ℕ →₀ S => u k) h)
      have halg_count : Set.Countable {r : ℝ | IsAlgebraic S r} := by
        have hsub : {r : ℝ | IsAlgebraic S r} ⊆
            ⋃ p : {p : Polynomial S // p ≠ 0}, {r : ℝ | Polynomial.aeval r p.1 = 0} := by
          rintro r ⟨p, hp0, hpr⟩
          exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hpr⟩
        refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
        have hmap_ne : p.1.map (algebraMap S ℝ) ≠ 0 := by
          intro h0
          apply p.2
          exact Polynomial.map_injective (algebraMap S ℝ) Subtype.val_injective (by simpa using h0)
        have hfin : {r : ℝ | Polynomial.aeval r p.1 = 0}.Finite := by
          refine Set.Finite.subset (p.1.map (algebraMap S ℝ)).roots.toFinset.finite_toSet ?_
          intro r hr
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne,
            Polynomial.IsRoot]
          change Polynomial.aeval r p.1 = 0 at hr
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hr
          exact hr
        exact hfin.countable
      have hex_tr : ∃ a : ℝ, Transcendental S a := by
        by_contra hall
        push Not at hall
        have huniv : (Set.univ : Set ℝ) ⊆ {r : ℝ | IsAlgebraic S r} := by
          intro r _
          by_contra hnot
          exact hall r hnot
        have hc : Set.Countable (Set.univ : Set ℝ) := halg_count.mono huniv
        have hcr : Countable ℝ := (Set.countable_univ_iff).mp hc
        exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) hcr
      obtain ⟨a, ha⟩ := hex_tr
      have hopt : AlgebraicIndependent ℚ (fun o : Option (Fin m) => o.elim a f) :=
        (hf.option_iff_transcendental a).mpr ha
      let e : Fin (m + 1) ≃ Option (Fin m) := finSuccEquiv m
      exact ⟨(fun o : Option (Fin m) => o.elim a f) ∘ e, hopt.comp e e.injective⟩

private lemma no_isolate {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    {G : SimpleGraph (Fin n)} (hG : GenericallyUniversallyRigid G d)
    (v : Fin n) (hv : ∀ u, ¬ G.Adj v u) : False := by
  let e : Fin n × Fin d ≃ Fin (Fintype.card (Fin n × Fin d)) := Fintype.equivFin _
  obtain ⟨g, hg⟩ := exists_algebraicIndependent_fin (Fintype.card (Fin n × Fin d))
  have hf : AlgebraicIndependent ℚ (g ∘ e) := hg.comp e e.injective
  let x : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => g (e (i, k)))
  have hx : AlgebraicIndependent ℚ (fun p : Fin n × Fin d => x p.1 p.2) := hf
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨w, hw⟩ := exists_ne v
  let y := fun i => if i = v then x w else x i
  have hy : ∀ a b, G.Adj a b → dist (x a) (x b) = dist (y a) (y b) := by
    intro a b hab
    have ha : a ≠ v := fun h => hv b (h ▸ hab)
    have hb : b ≠ v := fun h => hv a (h ▸ hab.symm)
    simp [y, ha, hb]
  have h := hG x hx d le_rfl y hy w v
  have he : x w = x v := dist_eq_zero.mp (by simpa [y, hw] using h)
  exact hw (congrArg Prod.fst (hf.injective
    (show (g ∘ e) (w, ⟨0, hd⟩) = (g ∘ e) (v, ⟨0, hd⟩) from
      congrFun (congrArg WithLp.ofLp he) ⟨0, hd⟩)))

private lemma measurableSet_singleton_simpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
  have h1 : ({G} : Set (SimpleGraph (Fin n))) =
      ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
    ext H; simp [SimpleGraph.ext_iff, funext_iff]
  rw [h1]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
  have h2 : {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} =
      (fun H : SimpleGraph (Fin n) => H.Adj u v) ⁻¹' {G.Adj u v} := by
    ext H; simp [eq_iff_iff]
  rw [h2]
  exact MeasurableSet.of_discrete.preimage (by fun_prop)

open SimpleGraph ProbabilityTheory unitInterval

private def avoid {n : ℕ} (s : Finset (Sym2 (Fin n))) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ e ∈ s, e ∉ G.edgeSet}

private lemma avoid_prob {n : ℕ} (p : I) (s : Finset (Sym2 (Fin n)))
    (hs : ∀ e ∈ s, ¬ e.IsDiag) :
    (binomialRandom (Fin n) p).real (avoid s) = (1 - (p : ℝ)) ^ s.card := by
  classical
  let _ : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
    ⟨measurableSet_singleton_simpleGraph⟩
  have heq : (fun f : Sym2 (Fin n) → Prop => {i | f i}) ⁻¹'
      (fromEdgeSet ⁻¹' avoid s) = (s : Set _).pi (fun _ => ({False} : Set Prop)) := by
    ext f
    simp only [Set.mem_preimage, avoid, Set.mem_ofPred_eq, edgeSet_fromEdgeSet,
      Set.mem_sdiff, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff, eq_iff_iff]
    simp +contextual [Sym2.diagSet, hs]
  rw [measureReal_def, binomialRandom_eq_map, Measure.map_apply measurable_fromEdgeSet
    (Set.toFinite _).measurableSet, setBernoulli_apply', heq,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton _)]
  have hprod : (∏ _e ∈ s, (toNNReal (σ p) : ℝ≥0∞)).toReal = (1 - (p : ℝ)) ^ s.card := by
    simp
  refine Eq.trans (congrArg ENNReal.toReal (Finset.prod_congr rfl ?_)) hprod
  intro e he
  simp [Set.indicator, hs e he, Sym2.diagSet]

private abbrev starEdges {n : ℕ} (v : Fin n) := (⊤ : SimpleGraph (Fin n)).incidenceFinset v

private lemma star_good {n : ℕ} (v : Fin n) : ∀ e ∈ starEdges v, ¬ e.IsDiag := by
  intro e he
  exact not_isDiag_of_mem_edgeSet (⊤ : SimpleGraph (Fin n))
    (incidenceSet_subset _ v ((mem_incidenceFinset _ v e).mp he))

private lemma star_card {n : ℕ} (v : Fin n) : (starEdges v).card = n - 1 := by
  rw [starEdges, card_incidenceFinset_eq_degree]
  simpa using complete_graph_degree v

private lemma joint {n : ℕ} (p : I) (hp : (p : ℝ) < 1) (u v : Fin n) (h : u ≠ v) :
    (binomialRandom (Fin n) p).real (avoid (starEdges u) ∩ avoid (starEdges v)) =
      ((1 - (p : ℝ)) ^ (n - 1)) ^ 2 / (1 - (p : ℝ)) := by
  have he : avoid (starEdges u) ∩ avoid (starEdges v) =
      avoid (starEdges u ∪ starEdges v) := by
    ext G
    simp only [avoid, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    grind
  have hi : starEdges u ∩ starEdges v = {s(u,v)} := by
    apply Finset.coe_injective
    rw [Finset.coe_inter, Finset.coe_singleton, starEdges, starEdges,
      coe_incidenceFinset, coe_incidenceFinset]
    exact incidenceSet_inter_incidenceSet_of_adj _ ((top_adj u v).mpr h)
  have hc := Finset.card_union_add_card_inter (starEdges u) (starEdges v)
  rw [hi, Finset.card_singleton, star_card, star_card] at hc
  rw [he, avoid_prob p _ (by
    intro e he'
    exact (Finset.mem_union.mp he').elim (star_good u e) (star_good v e)),
    eq_div_iff (sub_pos.mpr hp).ne', ← pow_succ, hc, pow_add, sq]

section Moments

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (B : Fin n → Set Ω)

private noncomputable def countIso (ω : Ω) : ℝ := ∑ i, (B i).indicator 1 ω

private lemma first_moment (a : ℝ) (ha : ∀ i, P.real (B i) = a) :
    (∫ ω, countIso B ω ∂P) = n * a := by
  unfold countIso
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp_rw [integral_indicator_one (Set.toFinite _).measurableSet, ha]
  simp

private lemma second_moment (a b : ℝ) (hb : 0 ≤ b) (ha : ∀ i, P.real (B i) = a)
    (hab : ∀ i j, i ≠ j → P.real (B i ∩ B j) = b) :
    (∫ ω, countIso B ω ^ 2 ∂P) ≤ n * a + (n : ℝ) ^ 2 * b := by
  have hpair (i j : Fin n) :
      (∫ ω, (B i).indicator (1 : Ω → ℝ) ω * (B j).indicator 1 ω ∂P) ≤
        (if i = j then a else 0) + b := by
    have hi (ω : Ω) : (B i).indicator (1 : Ω → ℝ) ω * (B j).indicator 1 ω =
        (B i ∩ B j).indicator 1 ω := by
      by_cases h : ω ∈ B i <;> by_cases k : ω ∈ B j <;> simp [h, k]
    simp_rw [hi, integral_indicator_one (Set.toFinite _).measurableSet]
    by_cases h : i = j
    · subst j
      simp [ha, hb]
    · simp [h, hab i j h]
  unfold countIso
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then a else 0) + b) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      exact Finset.sum_le_sum fun j _ => hpair i j
    _ = _ := by simp [Finset.sum_add_distrib]; ring

private lemma bound_event (A : Set Ω) (hz : ∀ ω ∈ A, countIso B ω = 0)
    (a q : ℝ) (hq : 0 < q) (hm : 0 < (n : ℝ) * a)
    (ha : ∀ i, P.real (B i) = a)
    (hab : ∀ i j, i ≠ j → P.real (B i ∩ B j) = a ^ 2 / q) :
    P.real A ≤ 1 / (n * a) + (1 - q) / q := by
  let m := (n : ℝ) * a
  have h : (∫ ω, A.indicator (1 : Ω → ℝ) ω * m ^ 2 ∂P) ≤
      ∫ ω, (countIso B ω ^ 2 - 2 * m * countIso B ω) + m ^ 2 ∂P := by
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro ω
    by_cases hω : ω ∈ A
    · simp [hω, hz ω hω]
    · simp only [Set.indicator_of_notMem hω, zero_mul]
      nlinarith [sq_nonneg (countIso B ω - m)]
  rw [integral_mul_const, integral_indicator_one (Set.toFinite _).measurableSet,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    first_moment P B a ha, integral_const, probReal_univ, one_smul] at h
  have h2 := second_moment P B a (a ^ 2 / q) (by positivity) ha hab
  change 0 < m at hm
  apply le_of_mul_le_mul_right _ (pow_pos hm 2)
  calc
    P.real A * m ^ 2 ≤ m + (n : ℝ) ^ 2 * (a ^ 2 / q) - 2 * m * m + m ^ 2 :=
      h.trans (by gcongr)
    _ = _ := by
      change _ = (1 / m + (1 - q) / q) * m ^ 2
      field_simp
      dsimp [m]
      ring

end Moments

private lemma small_bound {n : ℕ} (hn : 2 ≤ n) {p δ : ℝ} (hd : 0 < δ)
    (hlog : 4 * Real.log (2 / δ) < Real.log n)
    (hsmall : Real.log n / n < min (1 / 2) (δ / 2))
    (hp0 : 0 ≤ p) (hp : p ≤ Real.log n / (2 * n)) :
    1 / (n * (1 - p) ^ (n - 1)) + (1 - (1 - p)) / (1 - p) < δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hnp := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp hp
  have h2p : 2 * p ≤ Real.log n / n := (le_div_iff₀ hn0).mpr (by linarith)
  have hquarter : p < 1 / 4 := by linarith [(lt_min_iff.mp hsmall).1]
  have hq : 0 < 1 - p := by linarith
  have h1 : -(3 / 2) * p ≤ Real.log (1 - p) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos hq)
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hq]
    nlinarith [mul_nonneg hp0 (show 0 ≤ 1 / 4 - p by linarith)]
  have hm : 0 < (n : ℝ) * (1 - p) ^ (n - 1) := by positivity
  have hbig : 2 / δ < n * (1 - p) ^ (n - 1) := by
    rw [← Real.log_lt_log_iff (by positivity) hm, Real.log_mul hn0.ne' (by positivity),
      Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n : ℝ) - 1 by linarith)]
  have hi : 1 / (n * (1 - p) ^ (n - 1)) < δ / 2 := by
    rw [div_lt_div_iff₀ hm (by norm_num : (0 : ℝ) < 2)]
    linarith [(div_lt_iff₀ hd).mp hbig]
  have hj : (1 - (1 - p)) / (1 - p) ≤ 2 * p := by
    rw [div_le_iff₀ hq]
    nlinarith
  linarith [(lt_min_iff.mp hsmall).2]

private lemma graph_bound {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (p : I) (hp : (p : ℝ) < 1) :
    (rigidityProbability n d p).toReal ≤
      1 / (n * (1 - (p : ℝ)) ^ (n - 1)) + (1 - (1 - (p : ℝ))) / (1 - (p : ℝ)) := by
  classical
  let _ : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
    ⟨measurableSet_singleton_simpleGraph⟩
  have hq := sub_pos.mpr hp
  have hn0 : 0 < n := by omega
  refine bound_event (binomialRandom (Fin n) p) (fun i => avoid (starEdges i))
    {G | GenericallyUniversallyRigid G d} ?_ _ _ hq (by positivity) ?_ (joint p hp)
  · intro G hG
    apply Finset.sum_eq_zero
    intro i _
    apply Set.indicator_of_notMem
    intro hi
    apply no_isolate hn hd hG i
    intro j hij
    refine hi s(i,j) ?_ ((mem_edgeSet _).mpr hij)
    rw [starEdges, mem_incidenceFinset, mem_incidenceSet, top_adj]
    exact hij.ne
  · intro i
    rw [avoid_prob p _ (star_good i), star_card]

end IsolatedVertexBound

open IsolatedVertexBound

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1.H1 := by
  intro d hd δ hδ
  have ht : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 (0 : ℝ)) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 2, hl.eventually (eventually_gt_atTop (4 * Real.log (2 / δ))),
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 2) (δ / 2) by positivity))]
    with n hn hlog hsmall
  intro p hp
  have hp1 : (p : ℝ) < 1 := by
    have hs : Real.log n / n < 1 / 2 := (lt_min_iff.mp hsmall).1
    linarith [show Real.log n / (2 * n) = Real.log n / n / 2 by ring]
  exact (graph_bound hn hd p hp1).trans_lt (small_bound hn hδ hlog hsmall p.2.1 hp)
