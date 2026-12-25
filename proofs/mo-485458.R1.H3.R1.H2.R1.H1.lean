import OMAReductions.R_mo_485458_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @longvvy

namespace OMA.Proof_mo_485458_R1_H3_R1_H2_R1_H1

open OMA.S_mo_485458

private lemma real_inner_eq_of_norm_dist_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {a₁ b₁ : E₁} {a₂ b₂ : E₂}
    (ha : ‖a₁‖ = ‖a₂‖) (hb : ‖b₁‖ = ‖b₂‖) (hab : dist a₁ b₁ = dist a₂ b₂) :
    inner ℝ a₁ b₁ = inner ℝ a₂ b₂ := by
  have h1 : ‖a₁ - b₁‖ ^ 2 = ‖a₁‖ ^ 2 - 2 * inner ℝ a₁ b₁ + ‖b₁‖ ^ 2 := norm_sub_sq_real a₁ b₁
  have h2 : ‖a₂ - b₂‖ ^ 2 = ‖a₂‖ ^ 2 - 2 * inner ℝ a₂ b₂ + ‖b₂‖ ^ 2 := norm_sub_sq_real a₂ b₂
  have hd : ‖a₁ - b₁‖ = ‖a₂ - b₂‖ := by simpa [dist_eq_norm] using hab
  rw [hd, ha, hb] at h1
  linarith

private lemma linearIndependent_sub_of_algebraicIndependent {n d : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x i.1 i.2))
    {T : Finset (Fin n)} (hT : T.card = d + 1)
    {u₀ : Fin n} (hu₀ : u₀ ∈ T) :
    ∃ e : Fin d ≃ {u : Fin n // u ∈ T.erase u₀},
      LinearIndependent ℝ (fun i : Fin d => x (e i).1 - x u₀) := by
  classical
  have hcard : Fintype.card {u : Fin n // u ∈ T.erase u₀} = d := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hu₀, hT]
    omega
  let e : Fin d ≃ {u : Fin n // u ∈ T.erase u₀} := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨e, ?_⟩
  let P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin d) ℚ) :=
    Matrix.of fun i j => MvPolynomial.X ((e i).1, j) - MvPolynomial.X (u₀, j)
  let M : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j => x (e i).1 j - x u₀ j
  have hdet_ne : M.det ≠ 0 := by
    let φ : MvPolynomial (Fin n × Fin d) ℚ →ₐ[ℚ] ℝ :=
      MvPolynomial.aeval (fun p : Fin n × Fin d => x p.1 p.2)
    have hP_ne : P.det ≠ 0 := by
      let ev : Fin n × Fin d → ℚ := fun p =>
        if ∃ i : Fin d, (e i).1 = p.1 ∧ i = p.2 then 1 else 0
      have hmap : P.map (MvPolynomial.eval ev) = (1 : Matrix (Fin d) (Fin d) ℚ) := by
        ext i j
        simp only [P, Matrix.map_apply, Matrix.of_apply, map_sub, MvPolynomial.eval_X,
          Matrix.one_apply, ev]
        have hu₀_ne : ∀ k : Fin d, (e k).1 ≠ u₀ := by
          intro k
          exact (Finset.mem_erase.mp (e k).2).1
        have h1 : (if ∃ k : Fin d, (e k).1 = (e i).1 ∧ k = j then (1 : ℚ) else 0) =
            if i = j then 1 else 0 := by
          congr 1
          apply propext
          constructor
          · rintro ⟨k, hk, rfl⟩
            have : e k = e i := Subtype.ext hk
            exact (e.injective this).symm
          · rintro rfl
            exact ⟨i, rfl, rfl⟩
        have h2 : (if ∃ k : Fin d, (e k).1 = u₀ ∧ k = j then (1 : ℚ) else 0) = 0 := by
          rw [if_neg]
          rintro ⟨k, hk, _⟩
          exact hu₀_ne k hk
        rw [h1, h2, sub_zero]
      intro h0
      have h1 : MvPolynomial.eval ev P.det = 1 := by
        rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, Matrix.det_one]
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hφ_inj : Function.Injective φ := algebraicIndependent_iff_injective_aeval.mp hx
    have hφ_ne : φ P.det ≠ 0 := by
      intro h0
      exact hP_ne (hφ_inj (by simpa [map_zero] using h0))
    have hφ_det : φ P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P, M, φ]
    rwa [← hφ_det]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hvec : Matrix.vecMul g M = 0 := by
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v.ofLp j) hg
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
  have hmul : g = 0 := by
    have := congrArg (fun v => Matrix.vecMul v M⁻¹) hvec
    rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hunit,
      Matrix.vecMul_one] at this
    exact this
  exact fun i => congrFun hmul i

private lemma basisOfCardEq {n d : ℕ} (hd : 0 < d)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x i.1 i.2))
    {T : Finset (Fin n)} (hT : T.card = d + 1)
    {u₀ : Fin n} (hu₀ : u₀ ∈ T) :
    ∃ (e : Fin d ≃ {u : Fin n // u ∈ T.erase u₀})
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d, b i = x (e i).1 - x u₀ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨e, hli⟩ := linearIndependent_sub_of_algebraicIndependent hx hT hu₀
  have hcard : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simp
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  refine ⟨e, b, fun i => ?_⟩
  simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]

private lemma trilateration_step {n d D : ℕ} (hd : 0 < d)
    {G : SimpleGraph (Fin n)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x i.1 i.2))
    {y : Fin n → EuclideanSpace ℝ (Fin D)}
    (hy : ∀ u v, G.Adj u v → dist (x u) (x v) = dist (y u) (y v))
    {v₀ : Fin n}
    {L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)}
    (hL_inner : ∀ p q, inner ℝ (L p) (L q) = inner ℝ p q)
    {B : Finset (Fin n)} (hB : B.card = d + 1)
    (hB_eq : ∀ u ∈ B, y u - y v₀ = L (x u - x v₀))
    {w : Fin n} (hw_adj : ∀ u ∈ B, G.Adj w u) :
    y w - y v₀ = L (x w - x v₀) := by
  let x' : Fin n → EuclideanSpace ℝ (Fin d) := fun u => x u - x v₀
  let y' : Fin n → EuclideanSpace ℝ (Fin D) := fun u => y u - y v₀
  let z : EuclideanSpace ℝ (Fin D) := y' w - L (x' w)
  suffices hz : z = 0 by
    exact sub_eq_zero.mp hz
  have hkey : ∀ u ∈ B, 2 * inner ℝ (L (x' w - x' u)) z + ‖z‖ ^ 2 = 0 := by
    intro u hu
    have hdiff : y' w - y' u = L (x' w - x' u) + z := by
      have hbu : y' u = L (x' u) := hB_eq u hu
      simp only [z, hbu, map_sub]
      abel
    have hdist_sq : ‖y' w - y' u‖ ^ 2 = ‖x' w - x' u‖ ^ 2 := by
      have hd' : dist (y w) (y u) = dist (x w) (x u) := (hy w u (hw_adj u hu)).symm
      have hd'' : ‖y' w - y' u‖ = ‖x' w - x' u‖ := by
        simpa [dist_eq_norm, x', y', sub_sub_sub_cancel_right] using hd'
      rw [hd'']
    have hL_norm_sq : ‖L (x' w - x' u)‖ ^ 2 = ‖x' w - x' u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hL_inner]
    have hexpand : ‖L (x' w - x' u) + z‖ ^ 2 =
        ‖L (x' w - x' u)‖ ^ 2 + 2 * inner ℝ (L (x' w - x' u)) z + ‖z‖ ^ 2 :=
      norm_add_sq_real (L (x' w - x' u)) z
    rw [hdiff, hexpand, hL_norm_sq] at hdist_sq
    linarith
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hB_ne
  obtain ⟨e, b, hb⟩ := basisOfCardEq hd hx hB hu₀
  have horth_basis : ∀ i : Fin d, inner ℝ (L (b i)) z = 0 := by
    intro i
    have hmem : (e i).1 ∈ B := (Finset.mem_erase.mp (e i).2).2
    have h1 := hkey (e i).1 hmem
    have h0 := hkey u₀ hu₀
    have hsub : inner ℝ (L (x' w - x' u₀)) z - inner ℝ (L (x' w - x' (e i).1)) z = 0 := by linarith
    have hlin : (x' w - x' u₀) - (x' w - x' (e i).1) = b i := by
      rw [hb i]
      simp [x']
    rw [← inner_sub_left, ← map_sub, hlin] at hsub
    exact hsub
  have horth_all : ∀ p : EuclideanSpace ℝ (Fin d), inner ℝ (L p) z = 0 := by
    intro p
    have hp : p = ∑ i : Fin d, b.repr p i • b i := (b.sum_repr p).symm
    rw [hp, map_sum, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, real_inner_smul_left, horth_basis i, mul_zero]
  have hnorm_sq : ‖z‖ ^ 2 = 0 := by
    have h0 := hkey u₀ hu₀
    rw [horth_all (x' w - x' u₀), mul_zero, zero_add] at h0
    exact h0
  have hnorm : ‖z‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
  exact norm_eq_zero.mp hnorm

end OMA.Proof_mo_485458_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H2_R1.H1 := by
  classical
  intro d hd n G ⟨S₀, S₁, hS₀_card, hS₀_clique, hS₁_adj, hRest⟩ x hx D _hD y hy
  have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hS₀_ne
  let x' : Fin n → EuclideanSpace ℝ (Fin d) := fun u => x u - x v₀
  let y' : Fin n → EuclideanSpace ℝ (Fin D) := fun u => y u - y v₀
  obtain ⟨e₀, b₀, hb₀⟩ :=
    OMA.Proof_mo_485458_R1_H3_R1_H2_R1_H1.basisOfCardEq hd hx hS₀_card hv₀
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    b₀.constr ℝ (fun i => y' (e₀ i).1)
  have hL_basis : ∀ i : Fin d, L (b₀ i) = y' (e₀ i).1 := by
    intro i
    simp [L]
  have hL_inner_basis : ∀ i j : Fin d, inner ℝ (L (b₀ i)) (L (b₀ j)) = inner ℝ (b₀ i) (b₀ j) := by
    intro i j
    rw [hL_basis i, hL_basis j, hb₀ i, hb₀ j]
    have hi_mem : (e₀ i).1 ∈ S₀ := (Finset.mem_erase.mp (e₀ i).2).2
    have hi_ne : (e₀ i).1 ≠ v₀ := (Finset.mem_erase.mp (e₀ i).2).1
    have hj_mem : (e₀ j).1 ∈ S₀ := (Finset.mem_erase.mp (e₀ j).2).2
    have hj_ne : (e₀ j).1 ≠ v₀ := (Finset.mem_erase.mp (e₀ j).2).1
    have hni : ‖x (e₀ i).1 - x v₀‖ = ‖y' (e₀ i).1‖ := by
      simpa [dist_eq_norm, y'] using hy (e₀ i).1 v₀ (hS₀_clique _ hi_mem _ hv₀ hi_ne)
    have hnj : ‖x (e₀ j).1 - x v₀‖ = ‖y' (e₀ j).1‖ := by
      simpa [dist_eq_norm, y'] using hy (e₀ j).1 v₀ (hS₀_clique _ hj_mem _ hv₀ hj_ne)
    by_cases hij : i = j
    · subst hij
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hni]
    · have hij_ne : (e₀ i).1 ≠ (e₀ j).1 := by
        intro heq
        exact hij (e₀.injective (Subtype.ext heq))
      have hdij : dist (x (e₀ i).1 - x v₀) (x (e₀ j).1 - x v₀) =
          dist (y' (e₀ i).1) (y' (e₀ j).1) := by
        simpa [dist_eq_norm, y', sub_sub_sub_cancel_right] using
          hy (e₀ i).1 (e₀ j).1 (hS₀_clique _ hi_mem _ hj_mem hij_ne)
      exact (OMA.Proof_mo_485458_R1_H3_R1_H2_R1_H1.real_inner_eq_of_norm_dist_eq
        hni hnj hdij).symm
  have hL_inner : ∀ p q : EuclideanSpace ℝ (Fin d), inner ℝ (L p) (L q) = inner ℝ p q := by
    intro p q
    have hp : p = ∑ i : Fin d, b₀.repr p i • b₀ i := (b₀.sum_repr p).symm
    have hq : q = ∑ j : Fin d, b₀.repr q j • b₀ j := (b₀.sum_repr q).symm
    rw [hp, hq, map_sum, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, real_inner_smul_left, real_inner_smul_left, inner_sum, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, real_inner_smul_right, real_inner_smul_right, hL_inner_basis i j]
  have hL_S₀ : ∀ u ∈ S₀, y u - y v₀ = L (x u - x v₀) := by
    intro u hu
    by_cases huv : u = v₀
    · subst huv; simp
    · let u' : {u : Fin n // u ∈ S₀.erase v₀} := ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩⟩
      let i : Fin d := e₀.symm u'
      have hi : (e₀ i).1 = u := congrArg Subtype.val (e₀.apply_symm_apply u')
      rw [← hi, ← hb₀ i, hL_basis i]
  have hL_S₁ : ∀ u ∈ S₁, y u - y v₀ = L (x u - x v₀) := by
    intro u hu
    exact OMA.Proof_mo_485458_R1_H3_R1_H2_R1_H1.trilateration_step
      hd hx hy hL_inner hS₀_card hL_S₀ (fun v hv => hS₁_adj u hu v hv)
  have hL_all : ∀ u : Fin n, y u - y v₀ = L (x u - x v₀) := by
    intro u
    by_cases hu0 : u ∈ S₀
    · exact hL_S₀ u hu0
    · by_cases hu1 : u ∈ S₁
      · exact hL_S₁ u hu1
      · have hcard_le : d + 1 ≤ (S₁.filter (fun v => G.Adj u v)).card := hRest u hu0 hu1
        obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hcard_le
        refine OMA.Proof_mo_485458_R1_H3_R1_H2_R1_H1.trilateration_step
          hd hx hy hL_inner hB_card ?_ ?_
        · intro v hv
          exact hL_S₁ v (Finset.mem_filter.mp (hB_sub hv)).1
        · intro v hv
          exact (Finset.mem_filter.mp (hB_sub hv)).2
  intro u v
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : y u - y v = L (x u - x v) := by
    have := congrArg₂ (· - ·) (hL_all u) (hL_all v)
    simpa [sub_sub_sub_cancel_right, map_sub] using this
  rw [hsub]
  have hsq : ‖L (x u - x v)‖ ^ 2 = ‖x u - x v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hL_inner]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq |>.symm
