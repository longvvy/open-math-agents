-- Credit: @longvvy
import OMAReductions.R_arxiv_2511_03668_R3

/-!
# Proof of `OMA.R_arxiv_2511_03668_R3.H1`: Diameter-graph `(d + 1)`-colorability for two-distance sets in `ℝ²` and `ℝ³`

We prove `OMA.R_arxiv_2511_03668_R3.H1` by pure elementary Euclidean inner-product geometry and
finite graph theory:
- For `d = 2`: using the 2D Lagrange identity, the diameter graph contains no diamond (`K_4 - e`,
  two equilateral triangles sharing an edge), and every graph on at most `6` vertices with no
  diamond is `3`-colorable.
- For `d = 3`: every graph on at most `6` vertices with no `K_5` is `4`-colorable; for `|X| ≥ 7`,
  we prove every vertex has diameter-degree at most `3` (hence greedy `4`-coloring by induction on
  `|X|`). Indeed, if `o` had `4` diameter-neighbors `u₀, u₁, u₂, u₃` and two extra points `w₁ ≠ w₂`,
  the `4 × 4` Gram determinant `det(2⟨vᵢ, vⱼ⟩) = 0` classifies all `11` four-vertex graphs on the
  unit sphere: `5` have strictly positive determinant on `0 < t < 1`, `4` have explicit nullvectors
  eliminating every extra point via a single linear relation, `2K₂` (`t = 1/2`) is eliminated by one
  `4 × 4` sub-determinant, and `P₄` (`t² - 3t + 1 = 0`) admits at most two rigid extra vectors whose
  squared distance is `1 + t > 1`.
-/

namespace Arxiv251103668H1

open scoped BigOperators RealInnerProductSpace

private theorem dist_sq_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dist x y ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs]

private theorem inner_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = ∑ i : Fin d, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private theorem two_inner_sub_eq {d : ℕ} (o x y : EuclideanSpace ℝ (Fin d)) :
    2 * inner ℝ (x - o) (y - o) = dist x o ^ 2 + dist y o ^ 2 - dist x y ^ 2 := by
  rw [inner_eq_sum, dist_sq_eq_sum x o, dist_sq_eq_sum y o, dist_sq_eq_sum x y,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.sub_apply]
  ring

private theorem equidistant_card_le {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (a : ℝ)
    (ha : 0 < a) (hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a) :
    X.card ≤ d + 1 := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let Y : Finset (EuclideanSpace ℝ (Fin d)) := X.erase x₀
  have hcard : X.card = Y.card + 1 := (Finset.card_erase_add_one hx₀).symm
  rw [hcard]
  have hinner : ∀ u ∈ Y, ∀ v ∈ Y,
      inner ℝ (u - x₀) (v - x₀) = if u = v then a ^ 2 else a ^ 2 / 2 := by
    intro u hu v hv
    have huX : u ∈ X := Finset.mem_of_mem_erase hu
    have hvX : v ∈ X := Finset.mem_of_mem_erase hv
    have hu0 : u ≠ x₀ := Finset.ne_of_mem_erase hu
    have hv0 : v ≠ x₀ := Finset.ne_of_mem_erase hv
    have hdu : dist u x₀ = a := hdist u huX x₀ hx₀ hu0
    have hdv : dist v x₀ = a := hdist v hvX x₀ hx₀ hv0
    have hpol := two_inner_sub_eq x₀ u v
    by_cases huv : u = v
    · subst huv; rw [if_pos rfl]; rw [dist_self, hdu] at hpol; linarith
    · rw [if_neg huv]; rw [hdu, hdv, hdist u huX v hvX huv] at hpol; linarith
  let vec : Y → EuclideanSpace ℝ (Fin d) := fun u => u.1 - x₀
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnorm0 : ‖∑ u : Y, c u • vec u‖ ^ 2 = 0 := by
      rw [hc, norm_zero, zero_pow (by norm_num)]
    have hexp : ‖∑ u : Y, c u • vec u‖ ^ 2 =
        (a ^ 2 / 2) * (∑ u : Y, (c u) ^ 2) + (a ^ 2 / 2) * (∑ u : Y, c u) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hsub : ∀ u v : Y,
          c u * (c v * inner ℝ (vec u) (vec v)) =
          (a ^ 2 / 2) * (c u * c v) + if u = v then (a ^ 2 / 2) * (c u) ^ 2 else 0 := by
        intro u v
        have hi := hinner u.1 u.2 v.1 v.2
        change inner ℝ (vec u) (vec v) = _ at hi
        rw [hi]
        by_cases huv : u = v
        · subst huv; simp; ring
        · have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
          simp [huv, hne]; ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        ← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring
    rw [hexp] at hnorm0
    have ha2 : 0 < a ^ 2 / 2 := by positivity
    have hsum_sq_eq : ∑ u : Y, (c u) ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ u : Y, (c u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ (a ^ 2 / 2) * (∑ u : Y, c u) ^ 2 := by positivity
      nlinarith
    intro u
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg (c v)).mp
      hsum_sq_eq u (Finset.mem_univ u))
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, finrank_euclideanSpace_fin] at hle
  omega

/-! ### Dimension `d = 2`: No diamond (`K_4 - e`) implies `3`-colorability for `|X| ≤ 6` -/

private theorem lagrange_2d_contra {b p0 p1 q0 q1 r0 r1 : ℝ} (hb : 0 < b)
    (hp : p0 ^ 2 + p1 ^ 2 = b ^ 2)
    (hq : q0 ^ 2 + q1 ^ 2 = b ^ 2)
    (hr : r0 ^ 2 + r1 ^ 2 = b ^ 2)
    (hduv : (q0 - p0) ^ 2 + (q1 - p1) ^ 2 = b ^ 2)
    (hdvw : (r0 - p0) ^ 2 + (r1 - p1) ^ 2 = b ^ 2)
    (hduw : (q0 - r0) ^ 2 + (q1 - r1) ^ 2 ≤ b ^ 2) :
    q0 = r0 ∧ q1 = r1 := by
  have hpq : 2 * (p0 * q0 + p1 * q1) = b ^ 2 := by
    linear_combination hp + hq - hduv
  have hpr : 2 * (p0 * r0 + p1 * r1) = b ^ 2 := by
    linear_combination hp + hr - hdvw
  have hcq : (p0 * q1 - p1 * q0) ^ 2 = (3 / 4 : ℝ) * b ^ 4 := by
    linear_combination (q0 ^ 2 + q1 ^ 2) * hp + b ^ 2 * hq - (1 / 4 : ℝ) * (2 * (p0 * q0 + p1 * q1) + b ^ 2) * hpq
  have hcr : (p0 * r1 - p1 * r0) ^ 2 = (3 / 4 : ℝ) * b ^ 4 := by
    linear_combination (r0 ^ 2 + r1 ^ 2) * hp + b ^ 2 * hr - (1 / 4 : ℝ) * (2 * (p0 * r0 + p1 * r1) + b ^ 2) * hpr
  have hpm : (p0 * q1 - p1 * q0) = (p0 * r1 - p1 * r0) ∨
      (p0 * q1 - p1 * q0) = -(p0 * r1 - p1 * r0) := by
    have hdiff : ((p0 * q1 - p1 * q0) - (p0 * r1 - p1 * r0)) *
        ((p0 * q1 - p1 * q0) + (p0 * r1 - p1 * r0)) = 0 := by
      linear_combination hcq - hcr
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hb2 : 0 < b ^ 2 := by positivity
  rcases hpm with hsame | hopp
  · have h1 : p0 * (q0 - r0) + p1 * (q1 - r1) = 0 := by linarith
    have h2 : p0 * (q1 - r1) - p1 * (q0 - r0) = 0 := by linarith
    have hzero : b ^ 2 * ((q0 - r0) ^ 2 + (q1 - r1) ^ 2) = 0 := by
      linear_combination -((q0 - r0) ^ 2 + (q1 - r1) ^ 2) * hp +
        (p0 * (q0 - r0) + p1 * (q1 - r1)) * h1 + (p0 * (q1 - r1) - p1 * (q0 - r0)) * h2
    have hqr0 : (q0 - r0) ^ 2 + (q1 - r1) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hb2)
    have h0a : (q0 - r0) ^ 2 = 0 := by nlinarith [sq_nonneg (q0 - r0), sq_nonneg (q1 - r1)]
    have h0b : (q1 - r1) ^ 2 = 0 := by nlinarith [sq_nonneg (q0 - r0), sq_nonneg (q1 - r1)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h0a), sub_eq_zero.mp (sq_eq_zero_iff.mp h0b)⟩
  · exfalso
    have hneg : b ^ 2 * (q0 * r0 + q1 * r1) = -(1 / 2 : ℝ) * b ^ 4 := by
      linear_combination -(q0 * r0 + q1 * r1) * hp +
        (1 / 4 : ℝ) * (2 * (p0 * r0 + p1 * r1)) * hpq + (1 / 4 : ℝ) * b ^ 2 * hpr +
        (p0 * q1 - p1 * q0) * (by linarith [hopp] : (p0 * r1 - p1 * r0) + (p0 * q1 - p1 * q0) = 0) - hcq
    have hqr : q0 * r0 + q1 * r1 = -(1 / 2 : ℝ) * b ^ 2 := by
      have hmul : b ^ 2 * (q0 * r0 + q1 * r1 + (1 / 2 : ℝ) * b ^ 2) = 0 := by linear_combination hneg
      have hsum := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hb2)
      linarith
    have h3 : (q0 - r0) ^ 2 + (q1 - r1) ^ 2 = 3 * b ^ 2 := by
      linear_combination hq + hr - 2 * hqr
    linarith

private theorem no_diamond_2d {b : ℝ} (hb : 0 < b)
    (o v u w : EuclideanSpace ℝ (Fin 2)) (huw : u ≠ w)
    (hov : dist o v = b) (hou : dist o u = b) (how : dist o w = b)
    (huv : dist u v = b) (hvw : dist v w = b) (hd : dist u w ≤ b) : False := by
  have hp : (v 0 - o 0) ^ 2 + (v 1 - o 1) ^ 2 = b ^ 2 := by
    have h := dist_sq_eq_sum v o; rw [dist_comm, hov, Fin.sum_univ_two] at h; exact h.symm
  have hq : (u 0 - o 0) ^ 2 + (u 1 - o 1) ^ 2 = b ^ 2 := by
    have h := dist_sq_eq_sum u o; rw [dist_comm, hou, Fin.sum_univ_two] at h; exact h.symm
  have hr : (w 0 - o 0) ^ 2 + (w 1 - o 1) ^ 2 = b ^ 2 := by
    have h := dist_sq_eq_sum w o; rw [dist_comm, how, Fin.sum_univ_two] at h; exact h.symm
  have hduv : ((u 0 - o 0) - (v 0 - o 0)) ^ 2 + ((u 1 - o 1) - (v 1 - o 1)) ^ 2 = b ^ 2 := by
    have h := dist_sq_eq_sum u v; rw [huv, Fin.sum_univ_two] at h; linarith
  have hdvw : ((w 0 - o 0) - (v 0 - o 0)) ^ 2 + ((w 1 - o 1) - (v 1 - o 1)) ^ 2 = b ^ 2 := by
    have h := dist_sq_eq_sum w v; rw [dist_comm, hvw, Fin.sum_univ_two] at h; linarith
  have hduw : ((u 0 - o 0) - (w 0 - o 0)) ^ 2 + ((u 1 - o 1) - (w 1 - o 1)) ^ 2 ≤ b ^ 2 := by
    have h := dist_sq_eq_sum u w; rw [Fin.sum_univ_two] at h
    have hsq : dist u w ^ 2 ≤ b ^ 2 := by nlinarith [dist_nonneg (x := u) (y := w)]
    linarith
  obtain ⟨h0, h1⟩ := lagrange_2d_contra hb hp hq hr hduv hdvw hduw
  apply huw
  ext i
  fin_cases i
  · change u 0 = w 0; linarith
  · change u 1 = w 1; linarith

private theorem color3_of_three_indep {α : Type*} [DecidableEq α]
    (E : α → α → Prop)
    (S : Finset α) (P0 P1 P2 : α → Prop) [DecidablePred P0] [DecidablePred P1] [DecidablePred P2]
    (hcov : ∀ u ∈ S, P0 u ∨ P1 u ∨ P2 u)
    (h0 : ∀ u ∈ S, ∀ v ∈ S, P0 u → P0 v → ¬ E u v)
    (h1 : ∀ u ∈ S, ∀ v ∈ S, P1 u → P1 v → ¬ E u v)
    (h2 : ∀ u ∈ S, ∀ v ∈ S, P2 u → P2 v → ¬ E u v) :
    ∃ c : S → Fin 3, ∀ x y : S, E x.1 y.1 → c x ≠ c y := by
  refine ⟨fun u => if P0 u.1 then 0 else if P1 u.1 then 1 else 2, fun x y hxy => ?_⟩
  by_cases hx0 : P0 x.1 <;> by_cases hy0 : P0 y.1
  · exact absurd hxy (h0 x.1 x.2 y.1 y.2 hx0 hy0)
  · simp only [if_pos hx0, if_neg hy0]; split_ifs <;> decide
  · simp only [if_neg hx0, if_pos hy0]; split_ifs <;> decide
  · simp only [if_neg hx0, if_neg hy0]
    by_cases hx1 : P1 x.1 <;> by_cases hy1 : P1 y.1
    · exact absurd hxy (h1 x.1 x.2 y.1 y.2 hx1 hy1)
    · simp only [if_pos hx1, if_neg hy1]; decide
    · simp only [if_neg hx1, if_pos hy1]; decide
    · exfalso
      have hx2 : P2 x.1 := ((hcov x.1 x.2).resolve_left hx0).resolve_left hx1
      have hy2 : P2 y.1 := ((hcov y.1 y.2).resolve_left hy0).resolve_left hy1
      exact h2 x.1 x.2 y.1 y.2 hx2 hy2 hxy

private theorem color3_of_card_le_six_no_diamond {α : Type*} [DecidableEq α]
    (E : α → α → Prop) [DecidableRel E]
    (hirr : ∀ x, ¬ E x x) (hsym : ∀ x y, E x y → E y x)
    (hnd : ∀ a b c d, c ≠ d → E a b → E a c → E b c → E a d → E b d → False) :
    ∀ n : ℕ, n ≤ 6 → ∀ S : Finset α, S.card = n →
      ∃ c : S → Fin 3, ∀ x y : S, E x.1 y.1 → c x ≠ c y := by
  intro n
  induction n with
  | zero =>
    intro _ S hS
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
    exact ⟨fun x => absurd x.2 (Finset.notMem_empty _), fun x => absurd x.2 (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro hle S hS
    by_cases hdeg : ∃ x ∈ S, (S.filter (fun y => E x y)).card ≤ 2
    · obtain ⟨x, hx, hcx⟩ := hdeg
      let S' := S.erase x
      have hS' : S'.card = m := by rw [Finset.card_erase_of_mem hx, hS]; omega
      obtain ⟨c', hc'⟩ := ih (by omega) S' hS'
      let used : Finset (Fin 3) := (S.filter (fun y => E x y)).attach.image fun y =>
        c' ⟨y.1, Finset.mem_erase.mpr ⟨fun heq => by
          have hxy : E x y.1 := (Finset.mem_filter.mp y.2).2
          rw [heq] at hxy
          exact hirr x hxy,
          (Finset.mem_filter.mp y.2).1⟩⟩
      have hused_lt : used.card < (Finset.univ : Finset (Fin 3)).card := by
        calc used.card ≤ (S.filter (fun y => E x y)).attach.card := Finset.card_image_le
          _ = (S.filter (fun y => E x y)).card := Finset.card_attach
          _ ≤ 2 := hcx
          _ < 3 := by decide
      obtain ⟨col, -, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      refine ⟨fun z => if hz : z.1 = x then col else c' ⟨z.1, Finset.mem_erase.mpr ⟨hz, z.2⟩⟩, ?_⟩
      intro a b hab
      by_cases ha : a.1 = x <;> by_cases hb : b.1 = x
      · rw [ha, hb] at hab; exact absurd hab (hirr x)
      · simp only [dif_pos ha, dif_neg hb]
        intro heq
        apply hcol_not
        rw [heq]
        refine Finset.mem_image.mpr ⟨⟨b.1, Finset.mem_filter.mpr ⟨b.2, ha ▸ hab⟩⟩, Finset.mem_attach _ _, rfl⟩
      · simp only [dif_neg ha, dif_pos hb]
        intro heq
        apply hcol_not
        rw [← heq]
        refine Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_filter.mpr ⟨a.2, hsym _ _ (hb ▸ hab)⟩⟩, Finset.mem_attach _ _, rfl⟩
      · simp only [dif_neg ha, dif_neg hb]
        exact hc' ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩ ⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩ hab
    · push Not at hdeg
      obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
      have hdx : 3 ≤ (S.filter (fun y => E x y)).card := hdeg x hx
      obtain ⟨N, hNsub, hNcard⟩ := Finset.exists_subset_card_eq hdx
      obtain ⟨y1, y2, y3, h12, h13, h23, hNeq⟩ := Finset.card_eq_three.mp hNcard
      have hy_mem : ∀ y ∈ N, y ∈ S ∧ E x y := fun y hy => Finset.mem_filter.mp (hNsub hy)
      have hxy1 : E x y1 := (hy_mem y1 (by rw [hNeq]; simp)).2
      have hxy2 : E x y2 := (hy_mem y2 (by rw [hNeq]; simp)).2
      have hxy3 : E x y3 := (hy_mem y3 (by rw [hNeq]; simp)).2
      have hex_iso : ∃ a b c : α, ({a, b, c} : Finset α) = {y1, y2, y3} ∧
          a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ E c a ∧ ¬ E c b := by
        by_cases e12 : E y1 y2
        · have h13' : ¬ E y1 y3 := fun h => hnd x y1 y2 y3 h23 hxy1 hxy2 e12 hxy3 h
          have h23' : ¬ E y2 y3 := fun h => hnd x y2 y1 y3 h13 hxy2 hxy1 (hsym _ _ e12) hxy3 h
          exact ⟨y1, y2, y3, rfl, h12, h13, h23, fun h => h13' (hsym _ _ h), fun h => h23' (hsym _ _ h)⟩
        · by_cases e13 : E y1 y3
          · have h23' : ¬ E y2 y3 := fun h => hnd x y3 y1 y2 h12 hxy3 hxy1 (hsym _ _ e13) hxy2 (hsym _ _ h)
            exact ⟨y1, y3, y2, by ext z; simp [or_comm], h13, h12, h23.symm,
              fun h => e12 (hsym _ _ h), h23'⟩
          · exact ⟨y2, y3, y1, by ext z; simp [or_comm, or_left_comm], h23, h12.symm, h13.symm, e12, e13⟩
      obtain ⟨a, b, c, habc_eq, hab, hac, hbc, hca, hcb⟩ := hex_iso
      have haN : a ∈ N := by rw [hNeq, ← habc_eq]; simp
      have hbN : b ∈ N := by rw [hNeq, ← habc_eq]; simp
      have hcN : c ∈ N := by rw [hNeq, ← habc_eq]; simp
      have haS := (hy_mem a haN).1; have hxa := (hy_mem a haN).2
      have hbS := (hy_mem b hbN).1; have hxb := (hy_mem b hbN).2
      have hcS := (hy_mem c hcN).1; have hxc := (hy_mem c hcN).2
      have hxa_ne : x ≠ a := fun h => hirr x (h ▸ hxa)
      have hxb_ne : x ≠ b := fun h => hirr x (h ▸ hxb)
      have hxc_ne : x ≠ c := fun h => hirr x (h ▸ hxc)
      let F4 : Finset α := {x, a, b, c}
      have hF4_sub : F4 ⊆ S := by
        intro z hz; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hF4_card : F4.card = 4 := by
        simp [F4, hxa_ne, hxb_ne, hxc_ne, hab, hac, hbc]
      let R : Finset α := S \ F4
      have hR_card_le : R.card ≤ 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hF4_sub
        change R.card + F4.card = S.card at h1
        omega
      have hcR : (S.filter (fun y => E c y)) ⊆ insert x R := by
        intro z hz
        obtain ⟨hzS, hcz⟩ := Finset.mem_filter.mp hz
        by_cases hzx : z = x
        · simp [hzx]
        · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzS, ?_⟩)
          simp only [F4, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨hzx, fun h => hca (h ▸ hcz), fun h => hcb (h ▸ hcz), fun h => hirr c (h ▸ hcz)⟩
      have hR_ge2 : 2 ≤ R.card := by
        have h1 : 3 ≤ (insert x R).card := le_trans (hdeg c hcS) (Finset.card_le_card hcR)
        have h2 : (insert x R).card ≤ R.card + 1 := Finset.card_insert_le _ _
        omega
      have hR_eq2 : R.card = 2 := by omega
      obtain ⟨z1, z2, hz12, hReq⟩ := Finset.card_eq_two.mp hR_eq2
      have hS_eq : S = {x, a, b, c, z1, z2} := by
        have hu := Finset.sdiff_union_of_subset hF4_sub
        change R ∪ F4 = S at hu
        rw [← hu]
        ext u; simp only [hReq, F4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hz1R : z1 ∈ R := by rw [hReq]; simp
      have hz2R : z2 ∈ R := by rw [hReq]; simp
      have hz1_notF : z1 ∉ F4 := (Finset.mem_sdiff.mp hz1R).2
      have hz2_notF : z2 ∉ F4 := (Finset.mem_sdiff.mp hz2R).2
      have hcz1 : E c z1 := by
        by_contra hnc
        have hsub : S.filter (fun y => E c y) ⊆ {x, z2} := by
          intro u hu
          have h1 := hcR hu
          rw [hReq] at h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
          rcases h1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd (Finset.mem_filter.mp hu).2 hnc
          · exact Or.inr rfl
        have hle2 := le_trans (hdeg c hcS) (le_trans (Finset.card_le_card hsub) Finset.card_le_two)
        omega
      have hcz2 : E c z2 := by
        by_contra hnc
        have hsub : S.filter (fun y => E c y) ⊆ {x, z1} := by
          intro u hu
          have h1 := hcR hu
          rw [hReq] at h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
          rcases h1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (Finset.mem_filter.mp hu).2 hnc
        have hle2 := le_trans (hdeg c hcS) (le_trans (Finset.card_le_card hsub) Finset.card_le_two)
        omega
      have hmem_six : ∀ u ∈ S, u = x ∨ u = a ∨ u = b ∨ u = c ∨ u = z1 ∨ u = z2 := by
        intro u hu; rw [hS_eq] at hu; simpa using hu
      by_cases eab : E a b
      · have ha_R : E a z1 ∨ E a z2 := by
          by_contra hno; push Not at hno
          have hsub : S.filter (fun y => E a y) ⊆ {x, b} := by
            intro u hu; obtain ⟨huS, hau⟩ := Finset.mem_filter.mp hu
            rcases hmem_six u huS with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · exact absurd hau (hirr _)
            · simp
            · exact absurd (hsym _ _ hau) hca
            · exact absurd hau hno.1
            · exact absurd hau hno.2
          have := le_trans (hdeg a haS) (le_trans (Finset.card_le_card hsub) Finset.card_le_two)
          omega
        have hb_R : E b z1 ∨ E b z2 := by
          by_contra hno; push Not at hno
          have hsub : S.filter (fun y => E b y) ⊆ {x, a} := by
            intro u hu; obtain ⟨huS, hbu⟩ := Finset.mem_filter.mp hu
            rcases hmem_six u huS with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact absurd hbu (hirr _)
            · exact absurd (hsym _ _ hbu) hcb
            · exact absurd hbu hno.1
            · exact absurd hbu hno.2
          have := le_trans (hdeg b hbS) (le_trans (Finset.card_le_card hsub) Finset.card_le_two)
          omega
        have h_no_both1 : ¬ (E a z1 ∧ E b z1) := fun ⟨h1, h2⟩ =>
          hnd a b x z1 (fun h => hz1_notF (by simp [F4, h])) eab (hsym _ _ hxa) (hsym _ _ hxb) h1 h2
        have h_no_both2 : ¬ (E a z2 ∧ E b z2) := fun ⟨h1, h2⟩ =>
          hnd a b x z2 (fun h => hz2_notF (by simp [F4, h])) eab (hsym _ _ hxa) (hsym _ _ hxb) h1 h2
        have hpair_col : ∀ w1 w2 : α,
            (∀ u ∈ S, u = x ∨ u = a ∨ u = b ∨ u = c ∨ u = w1 ∨ u = w2) →
            E c w2 → ¬ E b w1 → E b w2 →
            ∃ col : S → Fin 3, ∀ u v : S, E u.1 v.1 → col u ≠ col v := by
          intro w1 w2 hcov6 hcw2 hnbw1 hbw2
          have hnxw2 : ¬ E x w2 := fun hxw2 =>
            hnd x w2 b c hbc hxw2 hxb (hsym _ _ hbw2) hxc (hsym _ _ hcw2)
          refine color3_of_three_indep E S
            (fun u => u = a ∨ u = c) (fun u => u = b ∨ u = w1) (fun u => u = x ∨ u = w2)
            (fun u hu => by
              rcases hcov6 u hu with h | h | h | h | h | h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl (Or.inl h))
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inl (Or.inr h))
              · exact Or.inr (Or.inr (Or.inr h)))
            (fun u _ v _ hu hv huv => by
              rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at huv
              · exact hirr a huv
              · exact hca (hsym _ _ huv)
              · exact hca huv
              · exact hirr c huv)
            (fun u _ v _ hu hv huv => by
              rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at huv
              · exact hirr b huv
              · exact hnbw1 huv
              · exact hnbw1 (hsym _ _ huv)
              · exact hirr w1 huv)
            (fun u _ v _ hu hv huv => by
              rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at huv
              · exact hirr x huv
              · exact hnxw2 huv
              · exact hnxw2 (hsym _ _ huv)
              · exact hirr w2 huv)
        rcases ha_R with haz1 | haz2
        · have hnbz1 : ¬ E b z1 := fun h => h_no_both1 ⟨haz1, h⟩
          have hbz2 : E b z2 := hb_R.resolve_left hnbz1
          exact hpair_col z1 z2 hmem_six hcz2 hnbz1 hbz2
        · have hnbz2 : ¬ E b z2 := fun h => h_no_both2 ⟨haz2, h⟩
          have hbz1 : E b z1 := hb_R.resolve_right hnbz2
          exact hpair_col z2 z1 (fun u hu => by
            rcases hmem_six u hu with h | h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
            hcz1 hnbz2 hbz1
      · have haz1 : E a z1 := by
          by_contra hna
          have hsub : S.filter (fun y => E a y) ⊆ {x, z2} := by
            intro u hu; obtain ⟨huS, hau⟩ := Finset.mem_filter.mp hu
            rcases hmem_six u huS with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · exact absurd hau (hirr _)
            · exact absurd hau eab
            · exact absurd (hsym _ _ hau) hca
            · exact absurd hau hna
            · simp
          have := le_trans (hdeg a haS) (le_trans (Finset.card_le_card hsub) Finset.card_le_two)
          omega
        have hnxz1 : ¬ E x z1 := fun hxz1 =>
          hnd x z1 a c hac hxz1 hxa (hsym _ _ haz1) hxc (hsym _ _ hcz1)
        exact color3_of_three_indep E S
          (fun u => u = a ∨ u = b ∨ u = c) (fun u => u = x ∨ u = z1) (fun u => u = z2)
          (fun u hu => by
            rcases hmem_six u hu with h | h | h | h | h | h
            · exact Or.inr (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inl (Or.inr h))
            · exact Or.inr (Or.inr h))
          (fun u _ v _ hu hv huv => by
            rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at huv
            · exact hirr a huv
            · exact eab huv
            · exact hca (hsym _ _ huv)
            · exact eab (hsym _ _ huv)
            · exact hirr b huv
            · exact hcb (hsym _ _ huv)
            · exact hca huv
            · exact hcb huv
            · exact hirr c huv)
          (fun u _ v _ hu hv huv => by
            rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at huv
            · exact hirr x huv
            · exact hnxz1 huv
            · exact hnxz1 (hsym _ _ huv)
            · exact hirr z1 huv)
          (fun u _ v _ hu hv huv => by rw [hu, hv] at huv; exact hirr z2 huv)

/-! ### Dimension `d = 3`: Graph-theoretic base case `|X| ≤ 6` without `K_5` -/

private theorem color4_of_card_le_four {α : Type*} [DecidableEq α]
    (E : α → α → Prop) (hirr : ∀ x, ¬ E x x)
    (S : Finset α) (hle : S.card ≤ 4) :
    ∃ c : S → Fin 4, ∀ x y : S, E x.1 y.1 → c x ≠ c y := by
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨fun x => ⟨(e x).1, Nat.lt_of_lt_of_le (e x).2 hle⟩, fun x y hxy heq => ?_⟩
  have hval : (e x).1 = (e y).1 := by simpa using congrArg Fin.val heq
  have h2 : x = y := e.injective (Fin.ext hval)
  exact hirr x.1 (h2 ▸ hxy)

private theorem color4_of_indep_and_rest {α : Type*} [DecidableEq α]
    (E : α → α → Prop) (hirr : ∀ x, ¬ E x x)
    (S : Finset α) (P0 : α → Prop) [DecidablePred P0]
    (h0 : ∀ u ∈ S, ∀ v ∈ S, P0 u → P0 v → ¬ E u v)
    (hrest : (S.filter fun u => ¬ P0 u).card ≤ 3) :
    ∃ c : S → Fin 4, ∀ x y : S, E x.1 y.1 → c x ≠ c y := by
  let R := S.filter fun u => ¬ P0 u
  have hRle : R.card ≤ 3 := hrest
  let e : R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  refine ⟨fun x =>
    if hx : P0 x.1 then 0
    else ⟨(e ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩).1 + 1, by
      have hlt := (e ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩).2; omega⟩, ?_⟩
  intro x y hxy
  by_cases hx : P0 x.1 <;> by_cases hy : P0 y.1
  · exact absurd hxy (h0 x.1 x.2 y.1 y.2 hx hy)
  · simp only [dif_pos hx, dif_neg hy]; intro h; have hv : (0 : ℕ) = (e _).1 + 1 := congrArg Fin.val h; omega
  · simp only [dif_neg hx, dif_pos hy]; intro h; have hv : (e _).1 + 1 = 0 := congrArg Fin.val h; omega
  · simp only [dif_neg hx, dif_neg hy]
    intro h
    have hv : (e ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩).1 + 1 =
        (e ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy⟩⟩).1 + 1 := congrArg Fin.val h
    have he : (⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩ : R) =
        ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy⟩⟩ := e.injective (Fin.ext (by omega))
    have hxy_eq : x.1 = y.1 := by simpa using congrArg Subtype.val he
    rw [hxy_eq] at hxy
    exact hirr y.1 hxy

private theorem color4_of_two_indep_and_rest {α : Type*} [DecidableEq α]
    (E : α → α → Prop) (hirr : ∀ x, ¬ E x x)
    (S : Finset α) (P0 P1 : α → Prop) [DecidablePred P0] [DecidablePred P1]
    (h0 : ∀ u ∈ S, ∀ v ∈ S, P0 u → P0 v → ¬ E u v)
    (h1 : ∀ u ∈ S, ∀ v ∈ S, P1 u → P1 v → ¬ E u v)
    (hrest : (S.filter fun u => ¬ P0 u ∧ ¬ P1 u).card ≤ 2) :
    ∃ c : S → Fin 4, ∀ x y : S, E x.1 y.1 → c x ≠ c y := by
  let Q := S.filter fun u => ¬ P0 u ∧ ¬ P1 u
  have hQle : Q.card ≤ 2 := hrest
  let e : Q ≃ Fin Q.card := Fintype.equivFinOfCardEq (Fintype.card_coe Q)
  refine ⟨fun x =>
    if hx0 : P0 x.1 then 0
    else if hx1 : P1 x.1 then 1
    else ⟨(e ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx0, hx1⟩⟩).1 + 2, by
      have hlt := (e ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx0, hx1⟩⟩).2; omega⟩, ?_⟩
  intro x y hxy
  by_cases hx0 : P0 x.1 <;> by_cases hy0 : P0 y.1
  · exact absurd hxy (h0 x.1 x.2 y.1 y.2 hx0 hy0)
  · simp only [dif_pos hx0, dif_neg hy0]
    by_cases hy1 : P1 y.1
    · simp only [dif_pos hy1]; decide
    · simp only [dif_neg hy1]; intro h; have hv : (0 : ℕ) = (e _).1 + 2 := congrArg Fin.val h; omega
  · simp only [dif_neg hx0, dif_pos hy0]
    by_cases hx1 : P1 x.1
    · simp only [dif_pos hx1]; decide
    · simp only [dif_neg hx1]; intro h; have hv : (e _).1 + 2 = 0 := congrArg Fin.val h; omega
  · simp only [dif_neg hx0, dif_neg hy0]
    by_cases hx1 : P1 x.1 <;> by_cases hy1 : P1 y.1
    · exact absurd hxy (h1 x.1 x.2 y.1 y.2 hx1 hy1)
    · simp only [dif_pos hx1, dif_neg hy1]; intro h; have hv : (1 : ℕ) = (e _).1 + 2 := congrArg Fin.val h; omega
    · simp only [dif_neg hx1, dif_pos hy1]; intro h; have hv : (e _).1 + 2 = 1 := congrArg Fin.val h; omega
    · simp only [dif_neg hx1, dif_neg hy1]
      intro h
      have hv : (e ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx0, hx1⟩⟩).1 + 2 =
          (e ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy0, hy1⟩⟩).1 + 2 := congrArg Fin.val h
      have he : (⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx0, hx1⟩⟩ : Q) =
          ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy0, hy1⟩⟩ := e.injective (Fin.ext (by omega))
      have hxy_eq : x.1 = y.1 := congrArg (fun (z : Q) => z.1) he
      rw [hxy_eq] at hxy
      exact hirr y.1 hxy

private theorem color4_of_card_le_six_no_K5 {α : Type*} [DecidableEq α]
    (E : α → α → Prop) (hirr : ∀ x, ¬ E x x) (hsym : ∀ x y, E x y → E y x)
    (hnoK5 : ∀ T : Finset α, T.card = 5 → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → E x y) → False)
    (S : Finset α) (hle : S.card ≤ 6) :
    ∃ c : S → Fin 4, ∀ x y : S, E x.1 y.1 → c x ≠ c y := by
  by_cases h4 : S.card ≤ 4
  · exact color4_of_card_le_four E hirr S h4
  · by_cases h5 : S.card = 5
    · have hex : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ E u v := by
        by_contra hall; push Not at hall; exact hnoK5 S h5 hall
      obtain ⟨u, hu, v, hv, huv, hnuv⟩ := hex
      refine color4_of_indep_and_rest E hirr S (fun z => z = u ∨ z = v) ?_ ?_
      · intro a _ b _ ha hb hab
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab
        · exact hirr u hab
        · exact hnuv hab
        · exact hnuv (hsym _ _ hab)
        · exact hirr v hab
      · have hsub : ({u, v} : Finset α) ⊆ S := by
          intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        have hfeq : (S.filter fun z => ¬ (z = u ∨ z = v)) = S \ {u, v} := by
          ext z; simp [Finset.mem_sdiff, Finset.mem_filter]
        rw [hfeq]
        have := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_pair huv] at this; omega
    · have h6 : S.card = 6 := by omega
      obtain ⟨u, hu, v, hv, huv, hnuv⟩ : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ E u v := by
        by_contra hall; push Not at hall
        obtain ⟨T, hTS, hT5⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ S.card)
        exact hnoK5 T hT5 (fun x hx y hy hxy => hall x (hTS hx) y (hTS hy) hxy)
      let R := S \ {u, v}
      have huv_sub : ({u, v} : Finset α) ⊆ S := by
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      have hR4 : R.card = 4 := by
        have h1 := Finset.card_sdiff_add_card_eq_card huv_sub
        change R.card + ({u, v} : Finset α).card = S.card at h1
        rw [Finset.card_pair huv] at h1; omega
      by_cases hRne : ∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧ ¬ E p q
      · obtain ⟨p, hpR, q, hqR, hpq, hnpq⟩ := hRne
        refine color4_of_two_indep_and_rest E hirr S (fun z => z = u ∨ z = v) (fun z => z = p ∨ z = q) ?_ ?_ ?_
        · intro a _ b _ ha hb hab
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab
          · exact hirr u hab
          · exact hnuv hab
          · exact hnuv (hsym _ _ hab)
          · exact hirr v hab
        · intro a _ b _ ha hb hab
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab
          · exact hirr p hab
          · exact hnpq hab
          · exact hnpq (hsym _ _ hab)
          · exact hirr q hab
        · have hpq_sub : ({p, q} : Finset α) ⊆ R := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          have hfeq : (S.filter fun z => ¬ (z = u ∨ z = v) ∧ ¬ (z = p ∨ z = q)) = R \ {p, q} := by
            ext z; simp only [R, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [hfeq]
          have h1 := Finset.card_sdiff_add_card_eq_card hpq_sub
          rw [Finset.card_pair hpq] at h1; omega
      · push Not at hRne
        have hRu : ∃ p ∈ R, ¬ E u p := by
          by_contra hall; push Not at hall
          have huR : u ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
          refine hnoK5 (insert u R) (by rw [Finset.card_insert_of_notMem huR, hR4]) ?_
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxR <;> rcases Finset.mem_insert.mp hy with rfl | hyR
          · exact absurd rfl hxy
          · exact hall y hyR
          · exact hsym _ _ (hall x hxR)
          · exact hRne x hxR y hyR hxy
        have hRv : ∃ q ∈ R, ¬ E v q := by
          by_contra hall; push Not at hall
          have hvR : v ∉ R := fun h => (Finset.mem_sdiff.mp h).2 (by simp)
          refine hnoK5 (insert v R) (by rw [Finset.card_insert_of_notMem hvR, hR4]) ?_
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxR <;> rcases Finset.mem_insert.mp hy with rfl | hyR
          · exact absurd rfl hxy
          · exact hall y hyR
          · exact hsym _ _ (hall x hxR)
          · exact hRne x hxR y hyR hxy
        obtain ⟨p, hpR, hnup⟩ := hRu
        obtain ⟨q, hqR, hnvq⟩ := hRv
        by_cases hpq : p = q
        · subst hpq
          refine color4_of_indep_and_rest E hirr S (fun z => z = u ∨ z = v ∨ z = p) ?_ ?_
          · intro a _ b _ ha hb hab
            rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab
            · exact hirr u hab
            · exact hnuv hab
            · exact hnup hab
            · exact hnuv (hsym _ _ hab)
            · exact hirr v hab
            · exact hnvq hab
            · exact hnup (hsym _ _ hab)
            · exact hnvq (hsym _ _ hab)
            · exact hirr p hab
          · have hfeq : (S.filter fun z => ¬ (z = u ∨ z = v ∨ z = p)) = R.erase p := by
              ext z; simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_singleton]; tauto
            rw [hfeq, Finset.card_erase_of_mem hpR, hR4]
        · refine color4_of_two_indep_and_rest E hirr S (fun z => z = u ∨ z = p) (fun z => z = v ∨ z = q) ?_ ?_ ?_
          · intro a _ b _ ha hb hab
            rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab
            · exact hirr u hab
            · exact hnup hab
            · exact hnup (hsym _ _ hab)
            · exact hirr p hab
          · intro a _ b _ ha hb hab
            rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab
            · exact hirr v hab
            · exact hnvq hab
            · exact hnvq (hsym _ _ hab)
            · exact hirr q hab
          · have hpq_sub : ({p, q} : Finset α) ⊆ R := by
              intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
            have hfeq : (S.filter fun z => ¬ (z = u ∨ z = p) ∧ ¬ (z = v ∨ z = q)) = R \ {p, q} := by
              ext z; simp only [R, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
            rw [hfeq]
            have h1 := Finset.card_sdiff_add_card_eq_card hpq_sub
            rw [Finset.card_pair hpq] at h1; omega

/-! ### Dimension `d = 3`: Gram-matrix algebra forbidding degree `≥ 4` when `|X| ≥ 7` -/

/-- Determinant of a symmetric `4 × 4` matrix with upper-triangular entries `(a00..a33)`. -/
private def det4sym (a00 a01 a02 a03 a11 a12 a13 a22 a23 a33 : ℝ) : ℝ :=
  a00 * (a11 * (a22 * a33 - a23 * a23) - a12 * (a12 * a33 - a13 * a23) + a13 * (a12 * a23 - a13 * a22))
  - a01 * (a01 * (a22 * a33 - a23 * a23) - a12 * (a02 * a33 - a03 * a23) + a13 * (a02 * a23 - a03 * a22))
  + a02 * (a01 * (a12 * a33 - a13 * a23) - a11 * (a02 * a33 - a03 * a23) + a13 * (a02 * a13 - a03 * a12))
  - a03 * (a01 * (a12 * a23 - a13 * a22) - a11 * (a02 * a23 - a03 * a22) + a12 * (a02 * a13 - a03 * a12))

/-- Any four vectors in `ℝ³` have vanishing `4 × 4` scaled Gram determinant. -/
private theorem gram4_det_eq_zero (v0 v1 v2 v3 : EuclideanSpace ℝ (Fin 3)) :
    det4sym
      (2 * inner ℝ v0 v0) (2 * inner ℝ v0 v1) (2 * inner ℝ v0 v2) (2 * inner ℝ v0 v3)
      (2 * inner ℝ v1 v1) (2 * inner ℝ v1 v2) (2 * inner ℝ v1 v3)
      (2 * inner ℝ v2 v2) (2 * inner ℝ v2 v3) (2 * inner ℝ v3 v3) = 0 := by
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![v0, v1, v2, v3]
  have hnotli : ¬ LinearIndependent ℝ v := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnotli
  push Not at hnotli
  obtain ⟨c, hc_sum, i₀, hi₀⟩ := hnotli
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => 2 * inner ℝ (v i) (v j)
  have hmul : M.mulVec c = 0 := by
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 : ∑ j : Fin 4, 2 * inner ℝ (v i) (v j) * c j =
        2 * inner ℝ (v i) (∑ j : Fin 4, c j • v j) := by
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right]; ring
    rw [h1, hc_sum, inner_zero_right, mul_zero]
  have hdet0 : M.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h => hi₀ (congrFun h i₀), hmul⟩
  have hdet_eq : M.det = det4sym
      (2 * inner ℝ v0 v0) (2 * inner ℝ v0 v1) (2 * inner ℝ v0 v2) (2 * inner ℝ v0 v3)
      (2 * inner ℝ v1 v1) (2 * inner ℝ v1 v2) (2 * inner ℝ v1 v3)
      (2 * inner ℝ v2 v2) (2 * inner ℝ v2 v3) (2 * inner ℝ v3 v3) := by
    have hfin4 : ∀ (N : Matrix (Fin 4) (Fin 4) ℝ),
        N.det =
          N 0 0 * (N 1 1 * (N 2 2 * N 3 3 - N 2 3 * N 3 2) - N 1 2 * (N 2 1 * N 3 3 - N 2 3 * N 3 1) +
            N 1 3 * (N 2 1 * N 3 2 - N 2 2 * N 3 1)) -
          N 0 1 * (N 1 0 * (N 2 2 * N 3 3 - N 2 3 * N 3 2) - N 1 2 * (N 2 0 * N 3 3 - N 2 3 * N 3 0) +
            N 1 3 * (N 2 0 * N 3 2 - N 2 2 * N 3 0)) +
          N 0 2 * (N 1 0 * (N 2 1 * N 3 3 - N 2 3 * N 3 1) - N 1 1 * (N 2 0 * N 3 3 - N 2 3 * N 3 0) +
            N 1 3 * (N 2 0 * N 3 1 - N 2 1 * N 3 0)) -
          N 0 3 * (N 1 0 * (N 2 1 * N 3 2 - N 2 2 * N 3 1) - N 1 1 * (N 2 0 * N 3 2 - N 2 2 * N 3 0) +
            N 1 2 * (N 2 0 * N 3 1 - N 2 1 * N 3 0)) := by
      intro N
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
      have a00 : (0 : Fin 4).succAbove 0 = 1 := rfl
      have a01 : (0 : Fin 4).succAbove 1 = 2 := rfl
      have a02 : (0 : Fin 4).succAbove 2 = 3 := rfl
      have a10 : (1 : Fin 4).succAbove 0 = 0 := rfl
      have a11 : (1 : Fin 4).succAbove 1 = 2 := rfl
      have a12 : (1 : Fin 4).succAbove 2 = 3 := rfl
      have a20 : (2 : Fin 4).succAbove 0 = 0 := rfl
      have a21 : (2 : Fin 4).succAbove 1 = 1 := rfl
      have a22 : (2 : Fin 4).succAbove 2 = 3 := rfl
      have a30 : (3 : Fin 4).succAbove 0 = 0 := rfl
      have a31 : (3 : Fin 4).succAbove 1 = 1 := rfl
      have a32 : (3 : Fin 4).succAbove 2 = 2 := rfl
      have s0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      have s1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      have s2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      have p0 : (-1 : ℝ) ^ (0 : Fin 4).val = 1 := by norm_num
      have p1 : (-1 : ℝ) ^ (1 : Fin 4).val = -1 := by norm_num
      have p2 : (-1 : ℝ) ^ (2 : Fin 4).val = 1 := by norm_num
      have p3 : (-1 : ℝ) ^ (3 : Fin 4).val = -1 := by norm_num
      rw [a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32, s0, s1, s2, p0, p1, p2, p3]
      ring
    rw [hfin4 M]
    have e0 : v 0 = v0 := rfl
    have e1 : v 1 = v1 := rfl
    have e2 : v 2 = v2 := rfl
    have e3 : v 3 = v3 := rfl
    simp only [M, Matrix.of_apply, e0, e1, e2, e3]
    rw [real_inner_comm v1 v0, real_inner_comm v2 v0, real_inner_comm v3 v0,
        real_inner_comm v2 v1, real_inner_comm v3 v1, real_inner_comm v3 v2]
    unfold det4sym
    ring
  rw [← hdet_eq]
  exact hdet0

/-- Quadratic expansion of `2 * ‖c0•v0 + c1•v1 + c2•v2 + c3•v3‖²` in terms of `2 * ⟪vᵢ, vⱼ⟫`. -/
private theorem two_norm_sq_lin4 {d : ℕ} (c0 c1 c2 c3 : ℝ)
    (v0 v1 v2 v3 : EuclideanSpace ℝ (Fin d)) :
    2 * ‖c0 • v0 + c1 • v1 + c2 • v2 + c3 • v3‖ ^ 2 =
      c0 ^ 2 * (2 * inner ℝ v0 v0) + c1 ^ 2 * (2 * inner ℝ v1 v1) +
      c2 ^ 2 * (2 * inner ℝ v2 v2) + c3 ^ 2 * (2 * inner ℝ v3 v3) +
      2 * c0 * c1 * (2 * inner ℝ v0 v1) + 2 * c0 * c2 * (2 * inner ℝ v0 v2) +
      2 * c0 * c3 * (2 * inner ℝ v0 v3) + 2 * c1 * c2 * (2 * inner ℝ v1 v2) +
      2 * c1 * c3 * (2 * inner ℝ v1 v3) + 2 * c2 * c3 * (2 * inner ℝ v2 v3) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm v0 v1, real_inner_comm v0 v2, real_inner_comm v0 v3,
      real_inner_comm v1 v2, real_inner_comm v1 v3, real_inner_comm v2 v3]
  ring

/-- If a linear combination of four vectors has zero scaled norm-squared, it pairs to zero with any `w`. -/
private theorem lin_rel_of_gram_zero {d : ℕ} (c0 c1 c2 c3 : ℝ)
    (v0 v1 v2 v3 w : EuclideanSpace ℝ (Fin d))
    (hq : c0 ^ 2 * (2 * inner ℝ v0 v0) + c1 ^ 2 * (2 * inner ℝ v1 v1) +
      c2 ^ 2 * (2 * inner ℝ v2 v2) + c3 ^ 2 * (2 * inner ℝ v3 v3) +
      2 * c0 * c1 * (2 * inner ℝ v0 v1) + 2 * c0 * c2 * (2 * inner ℝ v0 v2) +
      2 * c0 * c3 * (2 * inner ℝ v0 v3) + 2 * c1 * c2 * (2 * inner ℝ v1 v2) +
      2 * c1 * c3 * (2 * inner ℝ v1 v3) + 2 * c2 * c3 * (2 * inner ℝ v2 v3) = 0) :
    c0 * (2 * inner ℝ v0 w) + c1 * (2 * inner ℝ v1 w) +
    c2 * (2 * inner ℝ v2 w) + c3 * (2 * inner ℝ v3 w) = 0 := by
  have hnorm : ‖c0 • v0 + c1 • v1 + c2 • v2 + c3 • v3‖ ^ 2 = 0 := by
    have h := two_norm_sq_lin4 c0 c1 c2 c3 v0 v1 v2 v3
    linarith
  have hvec : c0 • v0 + c1 • v1 + c2 • v2 + c3 • v3 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hi : 2 * inner ℝ (c0 • v0 + c1 • v1 + c2 • v2 + c3 • v3) w = 0 := by
    rw [hvec, inner_zero_left, mul_zero]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hi
  linarith

/-- Bundled scaled distance data for an extra point `w` relative to `0, v0, v1, v2, v3`. -/
private structure ExtData (t : ℝ) (v0 v1 v2 v3 w : EuclideanSpace ℝ (Fin 3)) where
  d0 : ℝ
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ
  d4 : ℝ
  hd0 : d0 = t ∨ d0 = 1
  hd1 : d1 = t ∨ d1 = 1
  hd2 : d2 = t ∨ d2 = 1
  hd3 : d3 = t ∨ d3 = 1
  hd4 : d4 = t ∨ d4 = 1
  hw0 : 2 * inner ℝ w w = 2 * d0
  hw1 : 2 * inner ℝ v0 w = d0 + 1 - d1
  hw2 : 2 * inner ℝ v1 w = d0 + 1 - d2
  hw3 : 2 * inner ℝ v2 w = d0 + 1 - d3
  hw4 : 2 * inner ℝ v3 w = d0 + 1 - d4

/-! #### The 5 immediately impossible 4-vertex graphs on the unit sphere (`det > 0` on `(0, 1)`) -/

private theorem case_E0 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (v0 v1 v2 v3 : EuclideanSpace ℝ (Fin 3))
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 2 - t) (h02 : 2 * inner ℝ v0 v2 = 2 - t)
    (h03 : 2 * inner ℝ v0 v3 = 2 - t) (h12 : 2 * inner ℝ v1 v2 = 2 - t)
    (h13 : 2 * inner ℝ v1 v3 = 2 - t) (h23 : 2 * inner ℝ v2 v3 = 2 - t) : False := by
  have hd := gram4_det_eq_zero v0 v1 v2 v3
  rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hd
  unfold det4sym at hd
  have hfac : t ^ 3 * (8 - 3 * t) = 0 := by linarith
  have hpos : 0 < t ^ 3 * (8 - 3 * t) := mul_pos (pow_pos ht0 3) (by linarith)
  linarith

private theorem case_K13 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (v0 v1 v2 v3 : EuclideanSpace ℝ (Fin 3))
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 1) (h02 : 2 * inner ℝ v0 v2 = 1)
    (h03 : 2 * inner ℝ v0 v3 = 1) (h12 : 2 * inner ℝ v1 v2 = 2 - t)
    (h13 : 2 * inner ℝ v1 v3 = 2 - t) (h23 : 2 * inner ℝ v2 v3 = 2 - t) : False := by
  have hd := gram4_det_eq_zero v0 v1 v2 v3
  rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hd
  unfold det4sym at hd
  have hfac : t ^ 2 * (9 - 4 * t) = 0 := by linarith
  have hpos : 0 < t ^ 2 * (9 - 4 * t) := mul_pos (pow_pos ht0 2) (by linarith)
  linarith

private theorem case_C4 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (v0 v1 v2 v3 : EuclideanSpace ℝ (Fin 3))
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 2 - t) (h02 : 2 * inner ℝ v0 v2 = 1)
    (h03 : 2 * inner ℝ v0 v3 = 1) (h12 : 2 * inner ℝ v1 v2 = 1)
    (h13 : 2 * inner ℝ v1 v3 = 1) (h23 : 2 * inner ℝ v2 v3 = 2 - t) : False := by
  have hd := gram4_det_eq_zero v0 v1 v2 v3
  rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hd
  unfold det4sym at hd
  have hfac : t ^ 2 * (2 - t) * (6 - t) = 0 := by linarith
  have hpos : 0 < t ^ 2 * (2 - t) * (6 - t) :=
    mul_pos (mul_pos (pow_pos ht0 2) (by linarith)) (by linarith)
  linarith

private theorem case_K4_e {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (v0 v1 v2 v3 : EuclideanSpace ℝ (Fin 3))
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 1) (h02 : 2 * inner ℝ v0 v2 = 1)
    (h03 : 2 * inner ℝ v0 v3 = 1) (h12 : 2 * inner ℝ v1 v2 = 1)
    (h13 : 2 * inner ℝ v1 v3 = 1) (h23 : 2 * inner ℝ v2 v3 = 2 - t) : False := by
  have hd := gram4_det_eq_zero v0 v1 v2 v3
  rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hd
  unfold det4sym at hd
  have hfac : t * (8 - 3 * t) = 0 := by linarith
  have hpos : 0 < t * (8 - 3 * t) := mul_pos ht0 (by linarith)
  linarith

private theorem case_K4 {t : ℝ} (_ht0 : 0 < t) (_ht1 : t < 1)
    (v0 v1 v2 v3 : EuclideanSpace ℝ (Fin 3))
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 1) (h02 : 2 * inner ℝ v0 v2 = 1)
    (h03 : 2 * inner ℝ v0 v3 = 1) (h12 : 2 * inner ℝ v1 v2 = 1)
    (h13 : 2 * inner ℝ v1 v3 = 1) (h23 : 2 * inner ℝ v2 v3 = 1) : False := by
  have hd := gram4_det_eq_zero v0 v1 v2 v3
  rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hd
  unfold det4sym at hd
  norm_num at hd


private theorem alg_K2_2K1_no_ext {t d0 d1 d2 d3 d4 : ℝ}
    (htlo : (17 / 50 : ℝ) < t) (hthi : t < (7 / 20 : ℝ))
    (hp : 4 * t ^ 2 - 13 * t + 4 = 0)
    (hd0 : d0 = t ∨ d0 = 1) (hd1 : d1 = t ∨ d1 = 1) (hd2 : d2 = t ∨ d2 = 1)
    (hd3 : d3 = t ∨ d3 = 1) (hd4 : d4 = t ∨ d4 = 1)
    (hlin : (((4 : ℝ)) + ((-2 : ℝ)) * t) * (d0 + 1 - d1) + (((4 : ℝ)) + ((-2 : ℝ)) * t) * (d0 + 1 - d2) +
            (((-3 : ℝ))) * (d0 + 1 - d3) + (((-3 : ℝ))) * (d0 + 1 - d4) = 0) :
    False := by
  have hp' : ((4 : ℝ)) + ((-13 : ℝ)) * t + ((4 : ℝ)) * t ^ 2 = 0 := by linarith
  rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hd3 with h3 | h3 <;> rcases hd4 with h4 | h4
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-4 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((5 : ℝ)) + ((-7 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((5 : ℝ)) + ((-7 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((8 : ℝ)) + ((-10 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-9 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 : ℝ)) + ((-15 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 : ℝ)) + ((-15 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((6 : ℝ)) + ((-21 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-9 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 : ℝ)) + ((-15 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 : ℝ)) + ((-15 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((6 : ℝ)) + ((-21 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((-5 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-8 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-8 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-11 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 : ℝ)) = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 : ℝ)) = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((6 : ℝ)) + ((-3 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((5 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-1 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-1 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-7 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((5 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-1 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-1 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-7 / 2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-4 : ℝ)) + ((2 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-4 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith

private theorem alg_P3_K1_no_ext {t d0 d1 d2 d3 d4 : ℝ}
    (htlo : (29 / 100 : ℝ) < t) (hthi : t < (3 / 10 : ℝ))
    (hp : t ^ 3 - 8 * t ^ 2 + 16 * t - 4 = 0)
    (hd0 : d0 = t ∨ d0 = 1) (hd1 : d1 = t ∨ d1 = 1) (hd2 : d2 = t ∨ d2 = 1)
    (hd3 : d3 = t ∨ d3 = 1) (hd4 : d4 = t ∨ d4 = 1)
    (hlin : (((6 : ℝ)) * t + ((-2 : ℝ)) * t ^ 2) * (d0 + 1 - d1) + (((2 : ℝ)) + ((-4 : ℝ)) * t + ((1 : ℝ)) * t ^ 2) * (d0 + 1 - d2) +
            (((2 : ℝ)) + ((-4 : ℝ)) * t + ((1 : ℝ)) * t ^ 2) * (d0 + 1 - d3) + (((-4 : ℝ)) + ((4 : ℝ)) * t + ((-1 : ℝ)) * t ^ 2) * (d0 + 1 - d4) = 0) :
    False := by
  have hp' : ((-4 : ℝ)) + ((16 : ℝ)) * t + ((-8 : ℝ)) * t ^ 2 + ((1 : ℝ)) * t ^ 3 = 0 := by linarith
  rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hd3 with h3 | h3 <;> rcases hd4 with h4 | h4
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) * t + ((-1 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((10 : ℝ)) * t + ((-4 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-8 : ℝ)) * t + ((2 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-1 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-8 : ℝ)) * t + ((2 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-1 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-18 : ℝ)) * t + ((5 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((2 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-10 : ℝ)) * t + ((2 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    nlinarith [sq_nonneg (t - (29 / 100 : ℝ)), sq_nonneg (t - (3 / 10 : ℝ)), sq_nonneg (t - (59 / 200 : ℝ))]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-8 : ℝ)) + ((28 : ℝ)) * t + ((-9 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-2 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-8 : ℝ)) + ((36 : ℝ)) * t + ((-12 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-3 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-6 : ℝ)) + ((18 : ℝ)) * t + ((-6 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-6 : ℝ)) + ((26 : ℝ)) * t + ((-9 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-2 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-6 : ℝ)) + ((18 : ℝ)) * t + ((-6 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-6 : ℝ)) + ((26 : ℝ)) * t + ((-9 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-2 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-4 : ℝ)) + ((8 : ℝ)) * t + ((-3 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-4 : ℝ)) + ((16 : ℝ)) * t + ((-6 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-12 : ℝ)) * t + ((4 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    nlinarith [sq_nonneg (t - (29 / 100 : ℝ)), sq_nonneg (t - (3 / 10 : ℝ)), sq_nonneg (t - (59 / 200 : ℝ))]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-4 : ℝ)) * t + ((1 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    nlinarith [sq_nonneg (t - (29 / 100 : ℝ)), sq_nonneg (t - (3 / 10 : ℝ)), sq_nonneg (t - (59 / 200 : ℝ))]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((6 : ℝ)) + ((-22 : ℝ)) * t + ((7 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((2 : ℝ))) * hp'
    nlinarith [sq_nonneg (t - (29 / 100 : ℝ)), sq_nonneg (t - (3 / 10 : ℝ)), sq_nonneg (t - (59 / 200 : ℝ))]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((6 : ℝ)) + ((-14 : ℝ)) * t + ((4 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    nlinarith [sq_nonneg (t - (29 / 100 : ℝ)), sq_nonneg (t - (3 / 10 : ℝ)), sq_nonneg (t - (59 / 200 : ℝ))]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((6 : ℝ)) + ((-22 : ℝ)) * t + ((7 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((2 : ℝ))) * hp'
    nlinarith [sq_nonneg (t - (29 / 100 : ℝ)), sq_nonneg (t - (3 / 10 : ℝ)), sq_nonneg (t - (59 / 200 : ℝ))]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((6 : ℝ)) + ((-14 : ℝ)) * t + ((4 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    nlinarith [sq_nonneg (t - (29 / 100 : ℝ)), sq_nonneg (t - (3 / 10 : ℝ)), sq_nonneg (t - (59 / 200 : ℝ))]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((8 : ℝ)) + ((-32 : ℝ)) * t + ((10 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((3 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((8 : ℝ)) + ((-24 : ℝ)) * t + ((7 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((2 : ℝ))) * hp'
    nlinarith [sq_nonneg (t - (29 / 100 : ℝ)), sq_nonneg (t - (3 / 10 : ℝ)), sq_nonneg (t - (59 / 200 : ℝ))]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-4 : ℝ)) + ((14 : ℝ)) * t + ((-4 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-4 : ℝ)) + ((22 : ℝ)) * t + ((-7 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-2 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((4 : ℝ)) * t + ((-1 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((12 : ℝ)) * t + ((-4 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((4 : ℝ)) * t + ((-1 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((12 : ℝ)) * t + ((-4 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-6 : ℝ)) * t + ((2 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) * t + ((-1 : ℝ)) * t ^ 2 = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    nlinarith [mul_pos (sub_pos.mpr htlo) (sub_pos.mpr hthi)]

private theorem alg_K3_K1_no_ext {t d0 d1 d2 d3 d4 : ℝ}
    (htlo : (9 / 25 : ℝ) < t) (hthi : t < (37 / 100 : ℝ))
    (hp : 3 * t ^ 2 - 12 * t + 4 = 0)
    (hd0 : d0 = t ∨ d0 = 1) (hd1 : d1 = t ∨ d1 = 1) (hd2 : d2 = t ∨ d2 = 1)
    (hd3 : d3 = t ∨ d3 = 1) (hd4 : d4 = t ∨ d4 = 1)
    (hlin : (((2 : ℝ))) * (d0 + 1 - d1) + (((2 : ℝ))) * (d0 + 1 - d2) +
            (((2 : ℝ))) * (d0 + 1 - d3) + (((-6 : ℝ)) + ((3 : ℝ)) * t) * (d0 + 1 - d4) = 0) :
    False := by
  have hp' : ((4 : ℝ)) + ((-12 : ℝ)) * t + ((3 : ℝ)) * t ^ 2 = 0 := by linarith
  rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hd3 with h3 | h3 <;> rcases hd4 with h4 | h4
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((6 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((5 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((8 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((5 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((8 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-4 : ℝ)) + ((7 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((10 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((5 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((8 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-4 : ℝ)) + ((7 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((10 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-4 : ℝ)) + ((7 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((10 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-6 : ℝ)) + ((9 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-4 : ℝ)) + ((12 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-6 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((6 : ℝ)) + ((-3 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-4 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-4 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-4 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith

private theorem alg_paw_no_ext {t d0 d1 d2 d3 d4 : ℝ}
    (htlo : (11 / 40 : ℝ) < t) (hthi : t < (69 / 250 : ℝ))
    (hp : 4 * t ^ 2 - 12 * t + 3 = 0)
    (hd0 : d0 = t ∨ d0 = 1) (hd1 : d1 = t ∨ d1 = 1) (hd2 : d2 = t ∨ d2 = 1)
    (hd3 : d3 = t ∨ d3 = 1) (hd4 : d4 = t ∨ d4 = 1)
    (hlin : (((-1 : ℝ)) + ((4 : ℝ)) * t) * (d0 + 1 - d1) + (((-2 : ℝ)) * t) * (d0 + 1 - d2) +
            (((-2 : ℝ)) * t) * (d0 + 1 - d3) + (((2 : ℝ)) + ((-4 : ℝ)) * t) * (d0 + 1 - d4) = 0) :
    False := by
  have hp' : ((3 : ℝ)) + ((-12 : ℝ)) * t + ((4 : ℝ)) * t ^ 2 = 0 := by linarith
  rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hd3 with h3 | h3 <;> rcases hd4 with h4 | h4
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-4 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-10 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((5 / 2 : ℝ)) + ((-8 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((7 / 2 : ℝ)) + ((-14 : ℝ)) * t = 0 := by linear_combination hlin - (((-3 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((5 / 2 : ℝ)) + ((-8 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((7 / 2 : ℝ)) + ((-14 : ℝ)) * t = 0 := by linear_combination hlin - (((-3 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((4 : ℝ)) + ((-12 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((5 : ℝ)) + ((-18 : ℝ)) * t = 0 := by linear_combination hlin - (((-2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((3 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-3 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 / 2 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 / 2 : ℝ)) + ((-7 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 / 2 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 / 2 : ℝ)) + ((-7 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-5 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 : ℝ)) + ((-11 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((3 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-3 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 / 2 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 / 2 : ℝ)) + ((-7 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 / 2 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 / 2 : ℝ)) + ((-7 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) + ((-5 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((3 : ℝ)) + ((-11 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-3 : ℝ)) + ((10 : ℝ)) * t = 0 := by linear_combination hlin - (((2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-2 : ℝ)) + ((4 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-3 / 2 : ℝ)) + ((6 : ℝ)) * t = 0 := by linear_combination hlin - (((3 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 / 2 : ℝ)) = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-3 / 2 : ℝ)) + ((6 : ℝ)) * t = 0 := by linear_combination hlin - (((3 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 / 2 : ℝ)) = 0 := by linear_combination hlin - (((1 / 2 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-4 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith

private theorem alg_2K2_no_ext {d0 d1 d2 d3 d4 : ℝ}
    (hd0 : d0 = (1 / 2 : ℝ) ∨ d0 = 1) (hd1 : d1 = (1 / 2 : ℝ) ∨ d1 = 1)
    (hd2 : d2 = (1 / 2 : ℝ) ∨ d2 = 1) (hd3 : d3 = (1 / 2 : ℝ) ∨ d3 = 1)
    (hd4 : d4 = (1 / 2 : ℝ) ∨ d4 = 1)
    (hlin : (d0 + 1 - d1) - (d0 + 1 - d2) - (d0 + 1 - d3) + (d0 + 1 - d4) = 0)
    (hdet : det4sym 2 (3 / 2 : ℝ) (3 / 2 : ℝ) (d0 + 1 - d1) 2 1 (d0 + 1 - d2) 2 (d0 + 1 - d3) (2 * d0) = 0) :
    False := by
  rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;> rcases hd3 with rfl | rfl <;> rcases hd4 with rfl | rfl
  · unfold det4sym at hdet; norm_num at hdet
  · norm_num at hlin
  · norm_num at hlin
  · unfold det4sym at hdet; norm_num at hdet
  · norm_num at hlin
  · unfold det4sym at hdet; norm_num at hdet
  · norm_num at hlin
  · norm_num at hlin
  · norm_num at hlin
  · norm_num at hlin
  · unfold det4sym at hdet; norm_num at hdet
  · norm_num at hlin
  · unfold det4sym at hdet; norm_num at hdet
  · norm_num at hlin
  · norm_num at hlin
  · unfold det4sym at hdet; norm_num at hdet
  · unfold det4sym at hdet; norm_num at hdet
  · norm_num at hlin
  · norm_num at hlin
  · unfold det4sym at hdet; norm_num at hdet
  · norm_num at hlin
  · unfold det4sym at hdet; norm_num at hdet
  · norm_num at hlin
  · norm_num at hlin
  · norm_num at hlin
  · norm_num at hlin
  · unfold det4sym at hdet; norm_num at hdet
  · norm_num at hlin
  · unfold det4sym at hdet; norm_num at hdet
  · norm_num at hlin
  · norm_num at hlin
  · unfold det4sym at hdet; norm_num at hdet

private theorem alg_P4_classify {t d0 d1 d2 d3 d4 : ℝ}
    (htlo : (38 / 100 : ℝ) < t) (hthi : t < (39 / 100 : ℝ))
    (hp : t ^ 2 - 3 * t + 1 = 0)
    (hd0 : d0 = t ∨ d0 = 1) (hd1 : d1 = t ∨ d1 = 1) (hd2 : d2 = t ∨ d2 = 1)
    (hd3 : d3 = t ∨ d3 = 1) (hd4 : d4 = t ∨ d4 = 1)
    (hlin : t * (d0 + 1 - d1) + (-t) * (d0 + 1 - d2) +
            (t - 1) * (d0 + 1 - d3) + (1 - t) * (d0 + 1 - d4) = 0)
    (hdet : det4sym 2 1 (2 - t) (d0 + 1 - d1) 2 1 (d0 + 1 - d2) 2 (d0 + 1 - d3) (2 * d0) = 0) :
    (d0 = t ∧ d1 = 1 ∧ d2 = 1 ∧ d3 = t ∧ d4 = t) ∨
    (d0 = 1 ∧ d1 = t ∧ d2 = t ∧ d3 = 1 ∧ d4 = 1) := by
  have hp' : ((1 : ℝ)) + ((-3 : ℝ)) * t + ((1 : ℝ)) * t ^ 2 = 0 := by linarith
  rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hd3 with h3 | h3 <;> rcases hd4 with h4 | h4
  · exfalso
    have hdet' := hdet
    rw [h0, h1, h2, h3] at hdet'
    unfold det4sym at hdet'
    have hrem : ((-1 : ℝ)) + ((3 : ℝ)) * t = 0 := by linear_combination hdet' - (((1 : ℝ)) + ((-4 : ℝ)) * t) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · exfalso
    have hdet' := hdet
    rw [h0, h1, h2, h3] at hdet'
    unfold det4sym at hdet'
    have hrem : ((1 : ℝ)) + ((-4 : ℝ)) * t = 0 := by linear_combination hdet' - (((-4 : ℝ)) + ((-4 : ℝ)) * t) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-3 : ℝ)) * t = 0 := by linear_combination hlin - (((-2 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((3 : ℝ)) * t = 0 := by linear_combination hlin - (((2 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · exact Or.inl ⟨h0, h1, h2, h3, h4⟩
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · exfalso
    have hdet' := hdet
    rw [h0, h1, h2, h3] at hdet'
    unfold det4sym at hdet'
    have hrem : ((4 : ℝ)) + ((-7 : ℝ)) * t = 0 := by linear_combination hdet' - (((-4 : ℝ)) + ((-5 : ℝ)) * t + ((1 : ℝ)) * t ^ 2) * hp'
    linarith
  · exfalso
    have hdet' := hdet
    rw [h0, h1, h2, h3] at hdet'
    unfold det4sym at hdet'
    have hrem : ((1 : ℝ)) * t = 0 := by linear_combination hdet' - (((-5 : ℝ)) * t + ((1 : ℝ)) * t ^ 2) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · exact Or.inr ⟨h0, h1, h2, h3, h4⟩
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-3 : ℝ)) * t = 0 := by linear_combination hlin - (((-2 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) + ((-2 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((1 : ℝ)) * t = 0 := by linear_combination hlin - ((0 : ℝ)) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((3 : ℝ)) * t = 0 := by linear_combination hlin - (((2 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) + ((2 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · exfalso
    have hdet' := hdet
    rw [h0, h1, h2, h3] at hdet'
    unfold det4sym at hdet'
    have hrem : ((1 : ℝ)) = 0 := by linear_combination hdet' - (((-4 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((-1 : ℝ)) * t = 0 := by linear_combination hlin - (((-1 : ℝ))) * hp'
    linarith
  · exfalso
    rw [h0, h1, h2, h3, h4] at hlin
    have hrem : ((1 : ℝ)) * t = 0 := by linear_combination hlin - (((1 : ℝ))) * hp'
    linarith
  · exfalso
    have hdet' := hdet
    rw [h0, h1, h2, h3] at hdet'
    unfold det4sym at hdet'
    have hrem : ((3 : ℝ)) + ((-1 : ℝ)) * t = 0 := by linear_combination hdet' - (((-3 : ℝ))) * hp'
    linarith


/-! #### Geometric wrappers for the 6 solvable 4-vertex graphs -/

private theorem case_K2_2K1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (v0 v1 v2 v3 w : EuclideanSpace ℝ (Fin 3))
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 1) (h02 : 2 * inner ℝ v0 v2 = 2 - t)
    (h03 : 2 * inner ℝ v0 v3 = 2 - t) (h12 : 2 * inner ℝ v1 v2 = 2 - t)
    (h13 : 2 * inner ℝ v1 v3 = 2 - t) (h23 : 2 * inner ℝ v2 v3 = 2 - t)
    (hw : ExtData t v0 v1 v2 v3 w) : False := by
  have hd := gram4_det_eq_zero v0 v1 v2 v3
  rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hd
  unfold det4sym at hd
  have hfac : t * (4 * t ^ 2 - 13 * t + 4) = 0 := by linarith
  have hp : 4 * t ^ 2 - 13 * t + 4 = 0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt ht0)
  have htlo : (17 / 50 : ℝ) < t := by nlinarith
  have hthi : t < (7 / 20 : ℝ) := by nlinarith
  have hlin := lin_rel_of_gram_zero (4 + (-2) * t) (4 + (-2) * t) (-3) (-3) v0 v1 v2 v3 w (by
    rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23]; linear_combination (-6) * hp)
  rw [hw.hw1, hw.hw2, hw.hw3, hw.hw4] at hlin
  exact alg_K2_2K1_no_ext htlo hthi hp hw.hd0 hw.hd1 hw.hd2 hw.hd3 hw.hd4 hlin

private theorem case_P3_K1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (v0 v1 v2 v3 w : EuclideanSpace ℝ (Fin 3))
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 1) (h02 : 2 * inner ℝ v0 v2 = 1)
    (h03 : 2 * inner ℝ v0 v3 = 2 - t) (h12 : 2 * inner ℝ v1 v2 = 2 - t)
    (h13 : 2 * inner ℝ v1 v3 = 2 - t) (h23 : 2 * inner ℝ v2 v3 = 2 - t)
    (hw : ExtData t v0 v1 v2 v3 w) : False := by
  have hd := gram4_det_eq_zero v0 v1 v2 v3
  rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hd
  unfold det4sym at hd
  have hfac : t * (t ^ 3 - 8 * t ^ 2 + 16 * t - 4) = 0 := by linarith
  have hp : t ^ 3 - 8 * t ^ 2 + 16 * t - 4 = 0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt ht0)
  have htlo : (29 / 100 : ℝ) < t := by
    by_contra hle; push Not at hle
    have h1 : (t - 29 / 100) * (t ^ 2 - (771 / 100) * t + 137641 / 10000) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
    linarith
  have hthi : t < (3 / 10 : ℝ) := by
    by_contra hge; push Not at hge
    have h1 : 0 ≤ (t - 3 / 10) * (t ^ 2 - (77 / 10) * t + 1369 / 100) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg (t - 1)])
    linarith
  have hlin := lin_rel_of_gram_zero ((6) * t + (-2) * t ^ 2) ((2) + (-4) * t + (1) * t ^ 2)
    ((2) + (-4) * t + (1) * t ^ 2) ((-4) + (4) * t + (-1) * t ^ 2) v0 v1 v2 v3 w (by
      rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23]
      linear_combination (6 * t - 2 * t ^ 2) * hp)
  rw [hw.hw1, hw.hw2, hw.hw3, hw.hw4] at hlin
  exact alg_P3_K1_no_ext htlo hthi hp hw.hd0 hw.hd1 hw.hd2 hw.hd3 hw.hd4 hlin

private theorem case_K3_K1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (v0 v1 v2 v3 w : EuclideanSpace ℝ (Fin 3))
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 1) (h02 : 2 * inner ℝ v0 v2 = 1)
    (h03 : 2 * inner ℝ v0 v3 = 2 - t) (h12 : 2 * inner ℝ v1 v2 = 1)
    (h13 : 2 * inner ℝ v1 v3 = 2 - t) (h23 : 2 * inner ℝ v2 v3 = 2 - t)
    (hw : ExtData t v0 v1 v2 v3 w) : False := by
  have hd := gram4_det_eq_zero v0 v1 v2 v3
  rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hd
  unfold det4sym at hd
  have hp : 3 * t ^ 2 - 12 * t + 4 = 0 := by linarith
  have htlo : (9 / 25 : ℝ) < t := by nlinarith
  have hthi : t < (37 / 100 : ℝ) := by nlinarith
  have hlin := lin_rel_of_gram_zero 2 2 2 ((-6) + 3 * t) v0 v1 v2 v3 w (by
    rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23]; linear_combination (-6) * hp)
  rw [hw.hw1, hw.hw2, hw.hw3, hw.hw4] at hlin
  exact alg_K3_K1_no_ext htlo hthi hp hw.hd0 hw.hd1 hw.hd2 hw.hd3 hw.hd4 hlin

private theorem case_paw {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (v0 v1 v2 v3 w : EuclideanSpace ℝ (Fin 3))
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 1) (h02 : 2 * inner ℝ v0 v2 = 1)
    (h03 : 2 * inner ℝ v0 v3 = 1) (h12 : 2 * inner ℝ v1 v2 = 1)
    (h13 : 2 * inner ℝ v1 v3 = 2 - t) (h23 : 2 * inner ℝ v2 v3 = 2 - t)
    (hw : ExtData t v0 v1 v2 v3 w) : False := by
  have hd := gram4_det_eq_zero v0 v1 v2 v3
  rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hd
  unfold det4sym at hd
  have hp : 4 * t ^ 2 - 12 * t + 3 = 0 := by linarith
  have htlo : (11 / 40 : ℝ) < t := by nlinarith
  have hthi : t < (69 / 250 : ℝ) := by nlinarith
  have hlin := lin_rel_of_gram_zero ((-1) + 4 * t) ((-2) * t) ((-2) * t) ((2) + (-4) * t) v0 v1 v2 v3 w (by
    rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23]; linear_combination (2 - 8 * t) * hp)
  rw [hw.hw1, hw.hw2, hw.hw3, hw.hw4] at hlin
  exact alg_paw_no_ext htlo hthi hp hw.hd0 hw.hd1 hw.hd2 hw.hd3 hw.hd4 hlin

private theorem case_2K2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (v0 v1 v2 v3 w : EuclideanSpace ℝ (Fin 3))
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 2 - t) (h02 : 2 * inner ℝ v0 v2 = 2 - t)
    (h03 : 2 * inner ℝ v0 v3 = 1) (h12 : 2 * inner ℝ v1 v2 = 1)
    (h13 : 2 * inner ℝ v1 v3 = 2 - t) (h23 : 2 * inner ℝ v2 v3 = 2 - t)
    (hw : ExtData t v0 v1 v2 v3 w) : False := by
  have hd := gram4_det_eq_zero v0 v1 v2 v3
  rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hd
  unfold det4sym at hd
  have ht_half : t = 1 / 2 := by nlinarith
  subst ht_half
  have hlin := lin_rel_of_gram_zero 1 (-1) (-1) 1 v0 v1 v2 v3 w (by
    rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23]; norm_num)
  rw [hw.hw1, hw.hw2, hw.hw3, hw.hw4] at hlin
  have hlin' : (hw.d0 + 1 - hw.d1) - (hw.d0 + 1 - hw.d2) -
      (hw.d0 + 1 - hw.d3) + (hw.d0 + 1 - hw.d4) = 0 := by linarith
  have hdw := gram4_det_eq_zero v0 v1 v2 w
  rw [hv0, hv1, hv2, h01, h02, h12, hw.hw0, hw.hw1, hw.hw2, hw.hw3] at hdw
  have hdw' : det4sym 2 (3 / 2 : ℝ) (3 / 2 : ℝ) (hw.d0 + 1 - hw.d1) 2 1 (hw.d0 + 1 - hw.d2)
      2 (hw.d0 + 1 - hw.d3) (2 * hw.d0) = 0 := by
    convert hdw using 2 <;> norm_num
  exact alg_2K2_no_ext hw.hd0 hw.hd1 hw.hd2 hw.hd3 hw.hd4 hlin' hdw'

private theorem case_P4 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (v0 v1 v2 v3 w1 w2 : EuclideanSpace ℝ (Fin 3)) (hwne : w1 ≠ w2)
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 1) (h02 : 2 * inner ℝ v0 v2 = 2 - t)
    (h03 : 2 * inner ℝ v0 v3 = 1) (h12 : 2 * inner ℝ v1 v2 = 1)
    (h13 : 2 * inner ℝ v1 v3 = 2 - t) (h23 : 2 * inner ℝ v2 v3 = 2 - t)
    (hw1 : ExtData t v0 v1 v2 v3 w1) (hw2 : ExtData t v0 v1 v2 v3 w2)
    (hw12 : dist w1 w2 ^ 2 = t ∨ dist w1 w2 ^ 2 = 1) : False := by
  have hd := gram4_det_eq_zero v0 v1 v2 v3
  rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hd
  unfold det4sym at hd
  have hfac : (t ^ 2 - 3 * t + 1) * (t ^ 2 - 3 * t - 3) = 0 := by linarith
  have hneg : t ^ 2 - 3 * t - 3 < 0 := by nlinarith
  have hp : t ^ 2 - 3 * t + 1 = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_lt hneg)
  have htlo : (38 / 100 : ℝ) < t := by nlinarith
  have hthi : t < (39 / 100 : ℝ) := by nlinarith
  have hvec_class : ∀ (w : EuclideanSpace ℝ (Fin 3)) (hw : ExtData t v0 v1 v2 v3 w),
      w = (t - 1) • v0 + v2 ∨ w = v0 + (1 - t) • v1 + (t - 1) • v2 := by
    intro w hw
    have hlin := lin_rel_of_gram_zero t (-t) (t - 1) (1 - t) v0 v1 v2 v3 w (by
      rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23]; linear_combination (-2 * t) * hp)
    rw [hw.hw1, hw.hw2, hw.hw3, hw.hw4] at hlin
    have hdw := gram4_det_eq_zero v0 v1 v2 w
    rw [hv0, hv1, hv2, h01, h02, h12, hw.hw0, hw.hw1, hw.hw2, hw.hw3] at hdw
    rcases alg_P4_classify htlo hthi hp hw.hd0 hw.hd1 hw.hd2 hw.hd3 hw.hd4 hlin hdw with
      ⟨r0, r1, r2, r3, _⟩ | ⟨r0, r1, r2, r3, _⟩
    · left
      have hsq : 2 * ‖(1 : ℝ) • w + (1 - t) • v0 + (0 : ℝ) • v1 + (-1 : ℝ) • v2‖ ^ 2 = 0 := by
        rw [two_norm_sq_lin4, hw.hw0, hv0, hv1, hv2, h01, h02, h12]
        rw [real_inner_comm v0 w, real_inner_comm v1 w, real_inner_comm v2 w,
            hw.hw1, hw.hw2, hw.hw3, r0, r1, r2, r3]
        linear_combination (-2) * hp
      have h0 : (1 : ℝ) • w + (1 - t) • v0 + (0 : ℝ) • v1 + (-1 : ℝ) • v2 = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      rw [one_smul, zero_smul, add_zero, neg_one_smul] at h0
      have h2 : -((1 - t) • v0) = (t - 1) • v0 := by rw [← neg_smul]; congr 1; ring
      have h3 : w + (1 - t) • v0 = v2 := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
      calc w = w + (1 - t) • v0 + -((1 - t) • v0) := by abel
        _ = v2 + (t - 1) • v0 := by rw [h3, h2]
        _ = (t - 1) • v0 + v2 := add_comm _ _
    · right
      have hsq : 2 * ‖(1 : ℝ) • w + (-1 : ℝ) • v0 + (t - 1) • v1 + (1 - t) • v2‖ ^ 2 = 0 := by
        rw [two_norm_sq_lin4, hw.hw0, hv0, hv1, hv2, h01, h02, h12]
        rw [real_inner_comm v0 w, real_inner_comm v1 w, real_inner_comm v2 w,
            hw.hw1, hw.hw2, hw.hw3, r0, r1, r2, r3]
        linear_combination (-2) * hp
      have h0 : (1 : ℝ) • w + (-1 : ℝ) • v0 + (t - 1) • v1 + (1 - t) • v2 = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      rw [one_smul, neg_one_smul] at h0
      have h1 : (t - 1) • v1 = -((1 - t) • v1) := by rw [← neg_smul]; congr 1; ring
      have h2 : (1 - t) • v2 = -((t - 1) • v2) := by rw [← neg_smul]; congr 1; ring
      rw [h1, h2] at h0
      exact eq_of_sub_eq_zero (by
        have : w - (v0 + (1 - t) • v1 + (t - 1) • v2) =
            w + -v0 + -((1 - t) • v1) + -((t - 1) • v2) := by abel
        rw [this]; exact h0)
  have hdist_p0p1 : dist ((t - 1) • v0 + v2) (v0 + (1 - t) • v1 + (t - 1) • v2) ^ 2 = 1 + t := by
    rw [dist_eq_norm]
    have hdiff : ((t - 1) • v0 + v2) - (v0 + (1 - t) • v1 + (t - 1) • v2) =
        (t - 2) • v0 + (t - 1) • v1 + (2 - t) • v2 + (0 : ℝ) • v3 := by
      rw [zero_smul, add_zero]
      have h1 : (t - 1) • v0 - v0 = (t - 2) • v0 := by
        rw [show (t - 2) • v0 = (t - 1) • v0 - (1 : ℝ) • v0 by rw [← sub_smul]; congr 1; ring, one_smul]
      have h2 : -((1 - t) • v1) = (t - 1) • v1 := by rw [← neg_smul]; congr 1; ring
      have h3 : v2 - (t - 1) • v2 = (2 - t) • v2 := by
        rw [show (2 - t) • v2 = (1 : ℝ) • v2 - (t - 1) • v2 by rw [← sub_smul]; congr 1; ring, one_smul]
      calc ((t - 1) • v0 + v2) - (v0 + (1 - t) • v1 + (t - 1) • v2)
          = ((t - 1) • v0 - v0) + -((1 - t) • v1) + (v2 - (t - 1) • v2) := by abel
        _ = (t - 2) • v0 + (t - 1) • v1 + (2 - t) • v2 := by rw [h1, h2, h3]
    rw [hdiff]
    have hsq := two_norm_sq_lin4 (t - 2) (t - 1) (2 - t) 0 v0 v1 v2 v3
    rw [hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23] at hsq
    linear_combination (1 / 2 : ℝ) * hsq + t * hp
  rcases hvec_class w1 hw1 with rfl | rfl <;> rcases hvec_class w2 hw2 with rfl | rfl
  · exact hwne rfl
  · rw [hdist_p0p1] at hw12; rcases hw12 with h | h <;> linarith
  · rw [dist_comm, hdist_p0p1] at hw12; rcases hw12 with h | h <;> linarith
  · exact hwne rfl


private theorem no_four_diam_nbhd_with_two_extra {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (v0 v1 v2 v3 w1 w2 : EuclideanSpace ℝ (Fin 3))
    (hwne : w1 ≠ w2)
    (hv0 : 2 * inner ℝ v0 v0 = 2) (hv1 : 2 * inner ℝ v1 v1 = 2)
    (hv2 : 2 * inner ℝ v2 v2 = 2) (hv3 : 2 * inner ℝ v3 v3 = 2)
    (h01 : 2 * inner ℝ v0 v1 = 1 ∨ 2 * inner ℝ v0 v1 = 2 - t)
    (h02 : 2 * inner ℝ v0 v2 = 1 ∨ 2 * inner ℝ v0 v2 = 2 - t)
    (h03 : 2 * inner ℝ v0 v3 = 1 ∨ 2 * inner ℝ v0 v3 = 2 - t)
    (h12 : 2 * inner ℝ v1 v2 = 1 ∨ 2 * inner ℝ v1 v2 = 2 - t)
    (h13 : 2 * inner ℝ v1 v3 = 1 ∨ 2 * inner ℝ v1 v3 = 2 - t)
    (h23 : 2 * inner ℝ v2 v3 = 1 ∨ 2 * inner ℝ v2 v3 = 2 - t)
    (hw1 : ExtData t v0 v1 v2 v3 w1)
    (hw2 : ExtData t v0 v1 v2 v3 w2)
    (hw12 : dist w1 w2 ^ 2 = t ∨ dist w1 w2 ^ 2 = 1) : False := by
  rcases h01 with h01 | h01 <;> rcases h02 with h02 | h02 <;> rcases h03 with h03 | h03 <;>
    rcases h12 with h12 | h12 <;> rcases h13 with h13 | h13 <;> rcases h23 with h23 | h23
  · exact case_K4 ht0 ht1 v0 v1 v2 v3 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23
  · exact case_K4_e ht0 ht1 v0 v1 v2 v3 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23
  · exact case_K4_e ht0 ht1 v0 v2 v1 v3 hv0 hv2 hv1 hv3 h02 h01 h03 (by rw [real_inner_comm]; exact h12) h23 h13
  · exact case_paw ht0 ht1 v0 v1 v2 v3 w1 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23 ⟨hw1.d0, hw1.d1, hw1.d2, hw1.d3, hw1.d4, hw1.hd0, hw1.hd1, hw1.hd2, hw1.hd3, hw1.hd4, hw1.hw0, hw1.hw1, hw1.hw2, hw1.hw3, hw1.hw4⟩
  · exact case_K4_e ht0 ht1 v0 v3 v1 v2 hv0 hv3 hv1 hv2 h03 h01 h02 (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h23) h12
  · exact case_paw ht0 ht1 v0 v1 v3 v2 w1 hv0 hv1 hv3 hv2 h01 h03 h02 h13 h12 (by rw [real_inner_comm]; exact h23) ⟨hw1.d0, hw1.d1, hw1.d2, hw1.d4, hw1.d3, hw1.hd0, hw1.hd1, hw1.hd2, hw1.hd4, hw1.hd3, hw1.hw0, hw1.hw1, hw1.hw2, hw1.hw4, hw1.hw3⟩
  · exact case_paw ht0 ht1 v0 v2 v3 v1 w1 hv0 hv2 hv3 hv1 h02 h03 h01 h23 (by rw [real_inner_comm]; exact h12) (by rw [real_inner_comm]; exact h13) ⟨hw1.d0, hw1.d1, hw1.d3, hw1.d4, hw1.d2, hw1.hd0, hw1.hd1, hw1.hd3, hw1.hd4, hw1.hd2, hw1.hw0, hw1.hw1, hw1.hw3, hw1.hw4, hw1.hw2⟩
  · exact case_K13 ht0 ht1 v0 v1 v2 v3 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23
  · exact case_K4_e ht0 ht1 v1 v2 v0 v3 hv1 hv2 hv0 hv3 h12 (by rw [real_inner_comm]; exact h01) h13 (by rw [real_inner_comm]; exact h02) h23 h03
  · exact case_paw ht0 ht1 v1 v0 v2 v3 w1 hv1 hv0 hv2 hv3 (by rw [real_inner_comm]; exact h01) h12 h13 h02 h03 h23 ⟨hw1.d0, hw1.d2, hw1.d1, hw1.d3, hw1.d4, hw1.hd0, hw1.hd2, hw1.hd1, hw1.hd3, hw1.hd4, hw1.hw0, hw1.hw2, hw1.hw1, hw1.hw3, hw1.hw4⟩
  · exact case_paw ht0 ht1 v2 v0 v1 v3 w1 hv2 hv0 hv1 hv3 (by rw [real_inner_comm]; exact h02) (by rw [real_inner_comm]; exact h12) h23 h01 h03 h13 ⟨hw1.d0, hw1.d3, hw1.d1, hw1.d2, hw1.d4, hw1.hd0, hw1.hd3, hw1.hd1, hw1.hd2, hw1.hd4, hw1.hw0, hw1.hw3, hw1.hw1, hw1.hw2, hw1.hw4⟩
  · exact case_K3_K1 ht0 ht1 v0 v1 v2 v3 w1 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23 ⟨hw1.d0, hw1.d1, hw1.d2, hw1.d3, hw1.d4, hw1.hd0, hw1.hd1, hw1.hd2, hw1.hd3, hw1.hd4, hw1.hw0, hw1.hw1, hw1.hw2, hw1.hw3, hw1.hw4⟩
  · exact case_C4 ht0 ht1 v0 v3 v1 v2 hv0 hv3 hv1 hv2 h03 h01 h02 (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h23) h12
  · exact case_P4 ht0 ht1 v0 v1 v3 v2 w1 w2 hwne hv0 hv1 hv3 hv2 h01 h03 h02 h13 h12 (by rw [real_inner_comm]; exact h23) ⟨hw1.d0, hw1.d1, hw1.d2, hw1.d4, hw1.d3, hw1.hd0, hw1.hd1, hw1.hd2, hw1.hd4, hw1.hd3, hw1.hw0, hw1.hw1, hw1.hw2, hw1.hw4, hw1.hw3⟩ ⟨hw2.d0, hw2.d1, hw2.d2, hw2.d4, hw2.d3, hw2.hd0, hw2.hd1, hw2.hd2, hw2.hd4, hw2.hd3, hw2.hw0, hw2.hw1, hw2.hw2, hw2.hw4, hw2.hw3⟩ hw12
  · exact case_P4 ht0 ht1 v0 v2 v3 v1 w1 w2 hwne hv0 hv2 hv3 hv1 h02 h03 h01 h23 (by rw [real_inner_comm]; exact h12) (by rw [real_inner_comm]; exact h13) ⟨hw1.d0, hw1.d1, hw1.d3, hw1.d4, hw1.d2, hw1.hd0, hw1.hd1, hw1.hd3, hw1.hd4, hw1.hd2, hw1.hw0, hw1.hw1, hw1.hw3, hw1.hw4, hw1.hw2⟩ ⟨hw2.d0, hw2.d1, hw2.d3, hw2.d4, hw2.d2, hw2.hd0, hw2.hd1, hw2.hd3, hw2.hd4, hw2.hd2, hw2.hw0, hw2.hw1, hw2.hw3, hw2.hw4, hw2.hw2⟩ hw12
  · exact case_P3_K1 ht0 ht1 v0 v1 v2 v3 w1 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23 ⟨hw1.d0, hw1.d1, hw1.d2, hw1.d3, hw1.d4, hw1.hd0, hw1.hd1, hw1.hd2, hw1.hd3, hw1.hd4, hw1.hw0, hw1.hw1, hw1.hw2, hw1.hw3, hw1.hw4⟩
  · exact case_K4_e ht0 ht1 v1 v3 v0 v2 hv1 hv3 hv0 hv2 h13 (by rw [real_inner_comm]; exact h01) h12 (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h23) h02
  · exact case_paw ht0 ht1 v1 v0 v3 v2 w1 hv1 hv0 hv3 hv2 (by rw [real_inner_comm]; exact h01) h13 h12 h03 h02 (by rw [real_inner_comm]; exact h23) ⟨hw1.d0, hw1.d2, hw1.d1, hw1.d4, hw1.d3, hw1.hd0, hw1.hd2, hw1.hd1, hw1.hd4, hw1.hd3, hw1.hw0, hw1.hw2, hw1.hw1, hw1.hw4, hw1.hw3⟩
  · exact case_C4 ht0 ht1 v0 v2 v1 v3 hv0 hv2 hv1 hv3 h02 h01 h03 (by rw [real_inner_comm]; exact h12) h23 h13
  · exact case_P4 ht0 ht1 v0 v1 v2 v3 w1 w2 hwne hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23 ⟨hw1.d0, hw1.d1, hw1.d2, hw1.d3, hw1.d4, hw1.hd0, hw1.hd1, hw1.hd2, hw1.hd3, hw1.hd4, hw1.hw0, hw1.hw1, hw1.hw2, hw1.hw3, hw1.hw4⟩ ⟨hw2.d0, hw2.d1, hw2.d2, hw2.d3, hw2.d4, hw2.hd0, hw2.hd1, hw2.hd2, hw2.hd3, hw2.hd4, hw2.hw0, hw2.hw1, hw2.hw2, hw2.hw3, hw2.hw4⟩ hw12
  · exact case_paw ht0 ht1 v3 v0 v1 v2 w1 hv3 hv0 hv1 hv2 (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h23) h01 h02 h12 ⟨hw1.d0, hw1.d4, hw1.d1, hw1.d2, hw1.d3, hw1.hd0, hw1.hd4, hw1.hd1, hw1.hd2, hw1.hd3, hw1.hw0, hw1.hw4, hw1.hw1, hw1.hw2, hw1.hw3⟩
  · exact case_K3_K1 ht0 ht1 v0 v1 v3 v2 w1 hv0 hv1 hv3 hv2 h01 h03 h02 h13 h12 (by rw [real_inner_comm]; exact h23) ⟨hw1.d0, hw1.d1, hw1.d2, hw1.d4, hw1.d3, hw1.hd0, hw1.hd1, hw1.hd2, hw1.hd4, hw1.hd3, hw1.hw0, hw1.hw1, hw1.hw2, hw1.hw4, hw1.hw3⟩
  · exact case_P4 ht0 ht1 v0 v3 v2 v1 w1 w2 hwne hv0 hv3 hv2 hv1 h03 h02 h01 (by rw [real_inner_comm]; exact h23) (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h12) ⟨hw1.d0, hw1.d1, hw1.d4, hw1.d3, hw1.d2, hw1.hd0, hw1.hd1, hw1.hd4, hw1.hd3, hw1.hd2, hw1.hw0, hw1.hw1, hw1.hw4, hw1.hw3, hw1.hw2⟩ ⟨hw2.d0, hw2.d1, hw2.d4, hw2.d3, hw2.d2, hw2.hd0, hw2.hd1, hw2.hd4, hw2.hd3, hw2.hd2, hw2.hw0, hw2.hw1, hw2.hw4, hw2.hw3, hw2.hw2⟩ hw12
  · exact case_P3_K1 ht0 ht1 v0 v1 v3 v2 w1 hv0 hv1 hv3 hv2 h01 h03 h02 h13 h12 (by rw [real_inner_comm]; exact h23) ⟨hw1.d0, hw1.d1, hw1.d2, hw1.d4, hw1.d3, hw1.hd0, hw1.hd1, hw1.hd2, hw1.hd4, hw1.hd3, hw1.hw0, hw1.hw1, hw1.hw2, hw1.hw4, hw1.hw3⟩
  · exact case_paw ht0 ht1 v1 v2 v3 v0 w1 hv1 hv2 hv3 hv0 h12 h13 (by rw [real_inner_comm]; exact h01) h23 (by rw [real_inner_comm]; exact h02) (by rw [real_inner_comm]; exact h03) ⟨hw1.d0, hw1.d2, hw1.d3, hw1.d4, hw1.d1, hw1.hd0, hw1.hd2, hw1.hd3, hw1.hd4, hw1.hd1, hw1.hw0, hw1.hw2, hw1.hw3, hw1.hw4, hw1.hw1⟩
  · exact case_K13 ht0 ht1 v1 v0 v2 v3 hv1 hv0 hv2 hv3 (by rw [real_inner_comm]; exact h01) h12 h13 h02 h03 h23
  · exact case_P4 ht0 ht1 v1 v2 v3 v0 w1 w2 hwne hv1 hv2 hv3 hv0 h12 h13 (by rw [real_inner_comm]; exact h01) h23 (by rw [real_inner_comm]; exact h02) (by rw [real_inner_comm]; exact h03) ⟨hw1.d0, hw1.d2, hw1.d3, hw1.d4, hw1.d1, hw1.hd0, hw1.hd2, hw1.hd3, hw1.hd4, hw1.hd1, hw1.hw0, hw1.hw2, hw1.hw3, hw1.hw4, hw1.hw1⟩ ⟨hw2.d0, hw2.d2, hw2.d3, hw2.d4, hw2.d1, hw2.hd0, hw2.hd2, hw2.hd3, hw2.hd4, hw2.hd1, hw2.hw0, hw2.hw2, hw2.hw3, hw2.hw4, hw2.hw1⟩ hw12
  · exact case_P3_K1 ht0 ht1 v1 v0 v2 v3 w1 hv1 hv0 hv2 hv3 (by rw [real_inner_comm]; exact h01) h12 h13 h02 h03 h23 ⟨hw1.d0, hw1.d2, hw1.d1, hw1.d3, hw1.d4, hw1.hd0, hw1.hd2, hw1.hd1, hw1.hd3, hw1.hd4, hw1.hw0, hw1.hw2, hw1.hw1, hw1.hw3, hw1.hw4⟩
  · exact case_P4 ht0 ht1 v1 v3 v2 v0 w1 w2 hwne hv1 hv3 hv2 hv0 h13 h12 (by rw [real_inner_comm]; exact h01) (by rw [real_inner_comm]; exact h23) (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h02) ⟨hw1.d0, hw1.d2, hw1.d4, hw1.d3, hw1.d1, hw1.hd0, hw1.hd2, hw1.hd4, hw1.hd3, hw1.hd1, hw1.hw0, hw1.hw2, hw1.hw4, hw1.hw3, hw1.hw1⟩ ⟨hw2.d0, hw2.d2, hw2.d4, hw2.d3, hw2.d1, hw2.hd0, hw2.hd2, hw2.hd4, hw2.hd3, hw2.hd1, hw2.hw0, hw2.hw2, hw2.hw4, hw2.hw3, hw2.hw1⟩ hw12
  · exact case_P3_K1 ht0 ht1 v1 v0 v3 v2 w1 hv1 hv0 hv3 hv2 (by rw [real_inner_comm]; exact h01) h13 h12 h03 h02 (by rw [real_inner_comm]; exact h23) ⟨hw1.d0, hw1.d2, hw1.d1, hw1.d4, hw1.d3, hw1.hd0, hw1.hd2, hw1.hd1, hw1.hd4, hw1.hd3, hw1.hw0, hw1.hw2, hw1.hw1, hw1.hw4, hw1.hw3⟩
  · exact case_2K2 ht0 ht1 v0 v2 v3 v1 w1 hv0 hv2 hv3 hv1 h02 h03 h01 h23 (by rw [real_inner_comm]; exact h12) (by rw [real_inner_comm]; exact h13) ⟨hw1.d0, hw1.d1, hw1.d3, hw1.d4, hw1.d2, hw1.hd0, hw1.hd1, hw1.hd3, hw1.hd4, hw1.hd2, hw1.hw0, hw1.hw1, hw1.hw3, hw1.hw4, hw1.hw2⟩
  · exact case_K2_2K1 ht0 ht1 v0 v1 v2 v3 w1 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23 ⟨hw1.d0, hw1.d1, hw1.d2, hw1.d3, hw1.d4, hw1.hd0, hw1.hd1, hw1.hd2, hw1.hd3, hw1.hd4, hw1.hw0, hw1.hw1, hw1.hw2, hw1.hw3, hw1.hw4⟩
  · exact case_K4_e ht0 ht1 v2 v3 v0 v1 hv2 hv3 hv0 hv1 h23 (by rw [real_inner_comm]; exact h02) (by rw [real_inner_comm]; exact h12) (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h13) h01
  · exact case_C4 ht0 ht1 v0 v1 v2 v3 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23
  · exact case_paw ht0 ht1 v2 v0 v3 v1 w1 hv2 hv0 hv3 hv1 (by rw [real_inner_comm]; exact h02) h23 (by rw [real_inner_comm]; exact h12) h03 h01 (by rw [real_inner_comm]; exact h13) ⟨hw1.d0, hw1.d3, hw1.d1, hw1.d4, hw1.d2, hw1.hd0, hw1.hd3, hw1.hd1, hw1.hd4, hw1.hd2, hw1.hw0, hw1.hw3, hw1.hw1, hw1.hw4, hw1.hw2⟩
  · exact case_P4 ht0 ht1 v0 v2 v1 v3 w1 w2 hwne hv0 hv2 hv1 hv3 h02 h01 h03 (by rw [real_inner_comm]; exact h12) h23 h13 ⟨hw1.d0, hw1.d1, hw1.d3, hw1.d2, hw1.d4, hw1.hd0, hw1.hd1, hw1.hd3, hw1.hd2, hw1.hd4, hw1.hw0, hw1.hw1, hw1.hw3, hw1.hw2, hw1.hw4⟩ ⟨hw2.d0, hw2.d1, hw2.d3, hw2.d2, hw2.d4, hw2.hd0, hw2.hd1, hw2.hd3, hw2.hd2, hw2.hd4, hw2.hw0, hw2.hw1, hw2.hw3, hw2.hw2, hw2.hw4⟩ hw12
  · exact case_paw ht0 ht1 v3 v0 v2 v1 w1 hv3 hv0 hv2 hv1 (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h23) (by rw [real_inner_comm]; exact h13) h02 h01 (by rw [real_inner_comm]; exact h12) ⟨hw1.d0, hw1.d4, hw1.d1, hw1.d3, hw1.d2, hw1.hd0, hw1.hd4, hw1.hd1, hw1.hd3, hw1.hd2, hw1.hw0, hw1.hw4, hw1.hw1, hw1.hw3, hw1.hw2⟩
  · exact case_P4 ht0 ht1 v0 v3 v1 v2 w1 w2 hwne hv0 hv3 hv1 hv2 h03 h01 h02 (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h23) h12 ⟨hw1.d0, hw1.d1, hw1.d4, hw1.d2, hw1.d3, hw1.hd0, hw1.hd1, hw1.hd4, hw1.hd2, hw1.hd3, hw1.hw0, hw1.hw1, hw1.hw4, hw1.hw2, hw1.hw3⟩ ⟨hw2.d0, hw2.d1, hw2.d4, hw2.d2, hw2.d3, hw2.hd0, hw2.hd1, hw2.hd4, hw2.hd2, hw2.hd3, hw2.hw0, hw2.hw1, hw2.hw4, hw2.hw2, hw2.hw3⟩ hw12
  · exact case_K3_K1 ht0 ht1 v0 v2 v3 v1 w1 hv0 hv2 hv3 hv1 h02 h03 h01 h23 (by rw [real_inner_comm]; exact h12) (by rw [real_inner_comm]; exact h13) ⟨hw1.d0, hw1.d1, hw1.d3, hw1.d4, hw1.d2, hw1.hd0, hw1.hd1, hw1.hd3, hw1.hd4, hw1.hd2, hw1.hw0, hw1.hw1, hw1.hw3, hw1.hw4, hw1.hw2⟩
  · exact case_P3_K1 ht0 ht1 v0 v2 v3 v1 w1 hv0 hv2 hv3 hv1 h02 h03 h01 h23 (by rw [real_inner_comm]; exact h12) (by rw [real_inner_comm]; exact h13) ⟨hw1.d0, hw1.d1, hw1.d3, hw1.d4, hw1.d2, hw1.hd0, hw1.hd1, hw1.hd3, hw1.hd4, hw1.hd2, hw1.hw0, hw1.hw1, hw1.hw3, hw1.hw4, hw1.hw2⟩
  · exact case_paw ht0 ht1 v2 v1 v3 v0 w1 hv2 hv1 hv3 hv0 (by rw [real_inner_comm]; exact h12) h23 (by rw [real_inner_comm]; exact h02) h13 (by rw [real_inner_comm]; exact h01) (by rw [real_inner_comm]; exact h03) ⟨hw1.d0, hw1.d3, hw1.d2, hw1.d4, hw1.d1, hw1.hd0, hw1.hd3, hw1.hd2, hw1.hd4, hw1.hd1, hw1.hw0, hw1.hw3, hw1.hw2, hw1.hw4, hw1.hw1⟩
  · exact case_P4 ht0 ht1 v1 v2 v0 v3 w1 w2 hwne hv1 hv2 hv0 hv3 h12 (by rw [real_inner_comm]; exact h01) h13 (by rw [real_inner_comm]; exact h02) h23 h03 ⟨hw1.d0, hw1.d2, hw1.d3, hw1.d1, hw1.d4, hw1.hd0, hw1.hd2, hw1.hd3, hw1.hd1, hw1.hd4, hw1.hw0, hw1.hw2, hw1.hw3, hw1.hw1, hw1.hw4⟩ ⟨hw2.d0, hw2.d2, hw2.d3, hw2.d1, hw2.d4, hw2.hd0, hw2.hd2, hw2.hd3, hw2.hd1, hw2.hd4, hw2.hw0, hw2.hw2, hw2.hw3, hw2.hw1, hw2.hw4⟩ hw12
  · exact case_K13 ht0 ht1 v2 v0 v1 v3 hv2 hv0 hv1 hv3 (by rw [real_inner_comm]; exact h02) (by rw [real_inner_comm]; exact h12) h23 h01 h03 h13
  · exact case_P3_K1 ht0 ht1 v2 v0 v1 v3 w1 hv2 hv0 hv1 hv3 (by rw [real_inner_comm]; exact h02) (by rw [real_inner_comm]; exact h12) h23 h01 h03 h13 ⟨hw1.d0, hw1.d3, hw1.d1, hw1.d2, hw1.d4, hw1.hd0, hw1.hd3, hw1.hd1, hw1.hd2, hw1.hd4, hw1.hw0, hw1.hw3, hw1.hw1, hw1.hw2, hw1.hw4⟩
  · exact case_P4 ht0 ht1 v2 v3 v1 v0 w1 w2 hwne hv2 hv3 hv1 hv0 h23 (by rw [real_inner_comm]; exact h12) (by rw [real_inner_comm]; exact h02) (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h01) ⟨hw1.d0, hw1.d3, hw1.d4, hw1.d2, hw1.d1, hw1.hd0, hw1.hd3, hw1.hd4, hw1.hd2, hw1.hd1, hw1.hw0, hw1.hw3, hw1.hw4, hw1.hw2, hw1.hw1⟩ ⟨hw2.d0, hw2.d3, hw2.d4, hw2.d2, hw2.d1, hw2.hd0, hw2.hd3, hw2.hd4, hw2.hd2, hw2.hd1, hw2.hw0, hw2.hw3, hw2.hw4, hw2.hw2, hw2.hw1⟩ hw12
  · exact case_2K2 ht0 ht1 v0 v1 v3 v2 w1 hv0 hv1 hv3 hv2 h01 h03 h02 h13 h12 (by rw [real_inner_comm]; exact h23) ⟨hw1.d0, hw1.d1, hw1.d2, hw1.d4, hw1.d3, hw1.hd0, hw1.hd1, hw1.hd2, hw1.hd4, hw1.hd3, hw1.hw0, hw1.hw1, hw1.hw2, hw1.hw4, hw1.hw3⟩
  · exact case_P3_K1 ht0 ht1 v2 v0 v3 v1 w1 hv2 hv0 hv3 hv1 (by rw [real_inner_comm]; exact h02) h23 (by rw [real_inner_comm]; exact h12) h03 h01 (by rw [real_inner_comm]; exact h13) ⟨hw1.d0, hw1.d3, hw1.d1, hw1.d4, hw1.d2, hw1.hd0, hw1.hd3, hw1.hd1, hw1.hd4, hw1.hd2, hw1.hw0, hw1.hw3, hw1.hw1, hw1.hw4, hw1.hw2⟩
  · exact case_K2_2K1 ht0 ht1 v0 v2 v1 v3 w1 hv0 hv2 hv1 hv3 h02 h01 h03 (by rw [real_inner_comm]; exact h12) h23 h13 ⟨hw1.d0, hw1.d1, hw1.d3, hw1.d2, hw1.d4, hw1.hd0, hw1.hd1, hw1.hd3, hw1.hd2, hw1.hd4, hw1.hw0, hw1.hw1, hw1.hw3, hw1.hw2, hw1.hw4⟩
  · exact case_paw ht0 ht1 v3 v1 v2 v0 w1 hv3 hv1 hv2 hv0 (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h23) (by rw [real_inner_comm]; exact h03) h12 (by rw [real_inner_comm]; exact h01) (by rw [real_inner_comm]; exact h02) ⟨hw1.d0, hw1.d4, hw1.d2, hw1.d3, hw1.d1, hw1.hd0, hw1.hd4, hw1.hd2, hw1.hd3, hw1.hd1, hw1.hw0, hw1.hw4, hw1.hw2, hw1.hw3, hw1.hw1⟩
  · exact case_P4 ht0 ht1 v1 v3 v0 v2 w1 w2 hwne hv1 hv3 hv0 hv2 h13 (by rw [real_inner_comm]; exact h01) h12 (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h23) h02 ⟨hw1.d0, hw1.d2, hw1.d4, hw1.d1, hw1.d3, hw1.hd0, hw1.hd2, hw1.hd4, hw1.hd1, hw1.hd3, hw1.hw0, hw1.hw2, hw1.hw4, hw1.hw1, hw1.hw3⟩ ⟨hw2.d0, hw2.d2, hw2.d4, hw2.d1, hw2.d3, hw2.hd0, hw2.hd2, hw2.hd4, hw2.hd1, hw2.hd3, hw2.hw0, hw2.hw2, hw2.hw4, hw2.hw1, hw2.hw3⟩ hw12
  · exact case_P4 ht0 ht1 v2 v3 v0 v1 w1 w2 hwne hv2 hv3 hv0 hv1 h23 (by rw [real_inner_comm]; exact h02) (by rw [real_inner_comm]; exact h12) (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h13) h01 ⟨hw1.d0, hw1.d3, hw1.d4, hw1.d1, hw1.d2, hw1.hd0, hw1.hd3, hw1.hd4, hw1.hd1, hw1.hd2, hw1.hw0, hw1.hw3, hw1.hw4, hw1.hw1, hw1.hw2⟩ ⟨hw2.d0, hw2.d3, hw2.d4, hw2.d1, hw2.d2, hw2.hd0, hw2.hd3, hw2.hd4, hw2.hd1, hw2.hd2, hw2.hw0, hw2.hw3, hw2.hw4, hw2.hw1, hw2.hw2⟩ hw12
  · exact case_2K2 ht0 ht1 v0 v1 v2 v3 w1 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23 ⟨hw1.d0, hw1.d1, hw1.d2, hw1.d3, hw1.d4, hw1.hd0, hw1.hd1, hw1.hd2, hw1.hd3, hw1.hd4, hw1.hw0, hw1.hw1, hw1.hw2, hw1.hw3, hw1.hw4⟩
  · exact case_K13 ht0 ht1 v3 v0 v1 v2 hv3 hv0 hv1 hv2 (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h23) h01 h02 h12
  · exact case_P3_K1 ht0 ht1 v3 v0 v1 v2 w1 hv3 hv0 hv1 hv2 (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h23) h01 h02 h12 ⟨hw1.d0, hw1.d4, hw1.d1, hw1.d2, hw1.d3, hw1.hd0, hw1.hd4, hw1.hd1, hw1.hd2, hw1.hd3, hw1.hw0, hw1.hw4, hw1.hw1, hw1.hw2, hw1.hw3⟩
  · exact case_P3_K1 ht0 ht1 v3 v0 v2 v1 w1 hv3 hv0 hv2 hv1 (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h23) (by rw [real_inner_comm]; exact h13) h02 h01 (by rw [real_inner_comm]; exact h12) ⟨hw1.d0, hw1.d4, hw1.d1, hw1.d3, hw1.d2, hw1.hd0, hw1.hd4, hw1.hd1, hw1.hd3, hw1.hd2, hw1.hw0, hw1.hw4, hw1.hw1, hw1.hw3, hw1.hw2⟩
  · exact case_K2_2K1 ht0 ht1 v0 v3 v1 v2 w1 hv0 hv3 hv1 hv2 h03 h01 h02 (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h23) h12 ⟨hw1.d0, hw1.d1, hw1.d4, hw1.d2, hw1.d3, hw1.hd0, hw1.hd1, hw1.hd4, hw1.hd2, hw1.hd3, hw1.hw0, hw1.hw1, hw1.hw4, hw1.hw2, hw1.hw3⟩
  · exact case_K3_K1 ht0 ht1 v1 v2 v3 v0 w1 hv1 hv2 hv3 hv0 h12 h13 (by rw [real_inner_comm]; exact h01) h23 (by rw [real_inner_comm]; exact h02) (by rw [real_inner_comm]; exact h03) ⟨hw1.d0, hw1.d2, hw1.d3, hw1.d4, hw1.d1, hw1.hd0, hw1.hd2, hw1.hd3, hw1.hd4, hw1.hd1, hw1.hw0, hw1.hw2, hw1.hw3, hw1.hw4, hw1.hw1⟩
  · exact case_P3_K1 ht0 ht1 v1 v2 v3 v0 w1 hv1 hv2 hv3 hv0 h12 h13 (by rw [real_inner_comm]; exact h01) h23 (by rw [real_inner_comm]; exact h02) (by rw [real_inner_comm]; exact h03) ⟨hw1.d0, hw1.d2, hw1.d3, hw1.d4, hw1.d1, hw1.hd0, hw1.hd2, hw1.hd3, hw1.hd4, hw1.hd1, hw1.hw0, hw1.hw2, hw1.hw3, hw1.hw4, hw1.hw1⟩
  · exact case_P3_K1 ht0 ht1 v2 v1 v3 v0 w1 hv2 hv1 hv3 hv0 (by rw [real_inner_comm]; exact h12) h23 (by rw [real_inner_comm]; exact h02) h13 (by rw [real_inner_comm]; exact h01) (by rw [real_inner_comm]; exact h03) ⟨hw1.d0, hw1.d3, hw1.d2, hw1.d4, hw1.d1, hw1.hd0, hw1.hd3, hw1.hd2, hw1.hd4, hw1.hd1, hw1.hw0, hw1.hw3, hw1.hw2, hw1.hw4, hw1.hw1⟩
  · exact case_K2_2K1 ht0 ht1 v1 v2 v0 v3 w1 hv1 hv2 hv0 hv3 h12 (by rw [real_inner_comm]; exact h01) h13 (by rw [real_inner_comm]; exact h02) h23 h03 ⟨hw1.d0, hw1.d2, hw1.d3, hw1.d1, hw1.d4, hw1.hd0, hw1.hd2, hw1.hd3, hw1.hd1, hw1.hd4, hw1.hw0, hw1.hw2, hw1.hw3, hw1.hw1, hw1.hw4⟩
  · exact case_P3_K1 ht0 ht1 v3 v1 v2 v0 w1 hv3 hv1 hv2 hv0 (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h23) (by rw [real_inner_comm]; exact h03) h12 (by rw [real_inner_comm]; exact h01) (by rw [real_inner_comm]; exact h02) ⟨hw1.d0, hw1.d4, hw1.d2, hw1.d3, hw1.d1, hw1.hd0, hw1.hd4, hw1.hd2, hw1.hd3, hw1.hd1, hw1.hw0, hw1.hw4, hw1.hw2, hw1.hw3, hw1.hw1⟩
  · exact case_K2_2K1 ht0 ht1 v1 v3 v0 v2 w1 hv1 hv3 hv0 hv2 h13 (by rw [real_inner_comm]; exact h01) h12 (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h23) h02 ⟨hw1.d0, hw1.d2, hw1.d4, hw1.d1, hw1.d3, hw1.hd0, hw1.hd2, hw1.hd4, hw1.hd1, hw1.hd3, hw1.hw0, hw1.hw2, hw1.hw4, hw1.hw1, hw1.hw3⟩
  · exact case_K2_2K1 ht0 ht1 v2 v3 v0 v1 w1 hv2 hv3 hv0 hv1 h23 (by rw [real_inner_comm]; exact h02) (by rw [real_inner_comm]; exact h12) (by rw [real_inner_comm]; exact h03) (by rw [real_inner_comm]; exact h13) h01 ⟨hw1.d0, hw1.d3, hw1.d4, hw1.d1, hw1.d2, hw1.hd0, hw1.hd3, hw1.hd4, hw1.hd1, hw1.hd2, hw1.hw0, hw1.hw3, hw1.hw4, hw1.hw1, hw1.hw2⟩
  · exact case_E0 ht0 ht1 v0 v1 v2 v3 hv0 hv1 hv2 hv3 h01 h02 h03 h12 h13 h23


/-! ### Final assembly for `d = 3` and `d = 2` -/

private theorem deg_le_three_of_card_ge_seven {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (X : Finset (EuclideanSpace ℝ (Fin 3))) (h7 : 7 ≤ X.card)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b)
    (o : EuclideanSpace ℝ (Fin 3)) (ho : o ∈ X) :
    (X.filter (fun y => dist o y = b)).card ≤ 3 := by
  classical
  by_contra hgt; push Not at hgt
  obtain ⟨N, hNsub, hN4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ (X.filter (fun y => dist o y = b)).card)
  obtain ⟨u0, hu0N, hu0_card⟩ : ∃ u0 ∈ N, (N.erase u0).card = 3 := by
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
    exact ⟨u0, hu0, by rw [Finset.card_erase_of_mem hu0, hN4]⟩
  obtain ⟨u1, u2, u3, h12, h13, h23, hN3⟩ := Finset.card_eq_three.mp hu0_card
  have hNeq : N = {u0, u1, u2, u3} := by
    have := Finset.insert_erase hu0N
    rw [hN3] at this; exact this.symm
  have hu01 : u0 ≠ u1 := fun h => (Finset.notMem_erase u0 N) (by rw [hN3]; simp [h])
  have hu02 : u0 ≠ u2 := fun h => (Finset.notMem_erase u0 N) (by rw [hN3]; simp [h])
  have hu03 : u0 ≠ u3 := fun h => (Finset.notMem_erase u0 N) (by rw [hN3]; simp [h])
  have hN_spec : ∀ u ∈ N, u ∈ X ∧ dist o u = b := fun u hu => Finset.mem_filter.mp (hNsub hu)
  have hu0X : u0 ∈ X := (hN_spec u0 (by rw [hNeq]; simp)).1
  have hu1X : u1 ∈ X := (hN_spec u1 (by rw [hNeq]; simp)).1
  have hu2X : u2 ∈ X := (hN_spec u2 (by rw [hNeq]; simp)).1
  have hu3X : u3 ∈ X := (hN_spec u3 (by rw [hNeq]; simp)).1
  have hdo0 : dist o u0 = b := (hN_spec u0 (by rw [hNeq]; simp)).2
  have hdo1 : dist o u1 = b := (hN_spec u1 (by rw [hNeq]; simp)).2
  have hdo2 : dist o u2 = b := (hN_spec u2 (by rw [hNeq]; simp)).2
  have hdo3 : dist o u3 = b := (hN_spec u3 (by rw [hNeq]; simp)).2
  have hb_pos : 0 < b := lt_trans ha hab
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have ho_notN : o ∉ N := fun h => by have := (hN_spec o h).2; rw [dist_self] at this; linarith
  let S5 : Finset (EuclideanSpace ℝ (Fin 3)) := insert o N
  have hS5_sub : S5 ⊆ X := Finset.insert_subset ho (fun u hu => (hN_spec u hu).1)
  have hS5_card : S5.card = 5 := by rw [Finset.card_insert_of_notMem ho_notN, hN4]
  have hrest_ge2 : 2 ≤ (X \ S5).card := by
    have := Finset.card_sdiff_add_card_eq_card hS5_sub; omega
  obtain ⟨P2, hP2sub, hP2card⟩ := Finset.exists_subset_card_eq hrest_ge2
  obtain ⟨p1, p2, hp12, hP2eq⟩ := Finset.card_eq_two.mp hP2card
  have hp1R : p1 ∈ X \ S5 := hP2sub (by rw [hP2eq]; simp)
  have hp2R : p2 ∈ X \ S5 := hP2sub (by rw [hP2eq]; simp)
  have hp1X : p1 ∈ X := (Finset.mem_sdiff.mp hp1R).1
  have hp2X : p2 ∈ X := (Finset.mem_sdiff.mp hp2R).1
  have hp1_not : p1 ∉ S5 := (Finset.mem_sdiff.mp hp1R).2
  have hp2_not : p2 ∉ S5 := (Finset.mem_sdiff.mp hp2R).2
  let t : ℝ := (a / b) ^ 2
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    have hlt : a / b < 1 := (div_lt_one hb_pos).mpr hab
    have hnn : 0 ≤ a / b := by positivity
    nlinarith
  let sc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => b⁻¹ • (x - o)
  have hsc_dist : ∀ x y : EuclideanSpace ℝ (Fin 3), dist (sc x) (sc y) ^ 2 = (dist x y / b) ^ 2 := by
    intro x y
    have hsub : sc x - sc y = b⁻¹ • (x - y) := by simp only [sc, ← smul_sub, sub_sub_sub_cancel_right]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hb_pos,
        ← dist_eq_norm, div_eq_inv_mul]
  have hsc_inner : ∀ x y : EuclideanSpace ℝ (Fin 3),
      2 * inner ℝ (sc x) (sc y) = (dist x o / b) ^ 2 + (dist y o / b) ^ 2 - (dist x y / b) ^ 2 := by
    intro x y
    simp only [sc, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hpol := two_inner_sub_eq o x y
    have h1 : 2 * (b⁻¹ * (b⁻¹ * inner ℝ (x - o) (y - o))) = (b ^ 2)⁻¹ * (2 * inner ℝ (x - o) (y - o)) := by ring
    rw [h1, hpol]
    field_simp [hb_ne]
  have hsc_self : ∀ u : EuclideanSpace ℝ (Fin 3), dist o u = b → 2 * inner ℝ (sc u) (sc u) = 2 := by
    intro u hdu
    rw [hsc_inner, dist_comm u o, hdu, dist_self]
    field_simp [hb_ne]; ring
  have hsc_pair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist o x = b → dist o y = b →
      2 * inner ℝ (sc x) (sc y) = 1 ∨ 2 * inner ℝ (sc x) (sc y) = 2 - t := by
    intro x hx y hy hxy hdx hdy
    rw [hsc_inner, dist_comm x o, dist_comm y o, hdx, hdy]
    rcases hdist x hx y hy hxy with hda | hdb
    · right; rw [hda]; dsimp only [t]; field_simp [hb_ne]; ring
    · left; rw [hdb]; field_simp [hb_ne]; ring
  have hsq_two : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (dist x y / b) ^ 2 = t ∨ (dist x y / b) ^ 2 = 1 := by
    intro x hx y hy hxy
    rcases hdist x hx y hy hxy with hda | hdb
    · left; rw [hda]
    · right; rw [hdb, div_self hb_ne, one_pow]
  have mkExt : ∀ p ∈ X, p ∉ S5 → ExtData t (sc u0) (sc u1) (sc u2) (sc u3) (sc p) := by
    intro p hpX hp_not
    have hpo : p ≠ o := fun h => hp_not (by simp [S5, h])
    have hp0 : p ≠ u0 := fun h => hp_not (by simp [S5, hNeq, h])
    have hp1 : p ≠ u1 := fun h => hp_not (by simp [S5, hNeq, h])
    have hp2 : p ≠ u2 := fun h => hp_not (by simp [S5, hNeq, h])
    have hp3 : p ≠ u3 := fun h => hp_not (by simp [S5, hNeq, h])
    refine ⟨(dist p o / b) ^ 2, (dist p u0 / b) ^ 2, (dist p u1 / b) ^ 2,
      (dist p u2 / b) ^ 2, (dist p u3 / b) ^ 2,
      hsq_two p hpX o ho hpo, hsq_two p hpX u0 hu0X hp0, hsq_two p hpX u1 hu1X hp1,
      hsq_two p hpX u2 hu2X hp2, hsq_two p hpX u3 hu3X hp3, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsc_inner, dist_self]; field_simp [hb_ne]; ring
    · rw [hsc_inner, dist_comm u0 o, hdo0, dist_comm u0 p]; field_simp [hb_ne]; ring
    · rw [hsc_inner, dist_comm u1 o, hdo1, dist_comm u1 p]; field_simp [hb_ne]; ring
    · rw [hsc_inner, dist_comm u2 o, hdo2, dist_comm u2 p]; field_simp [hb_ne]; ring
    · rw [hsc_inner, dist_comm u3 o, hdo3, dist_comm u3 p]; field_simp [hb_ne]; ring
  have hwne : sc p1 ≠ sc p2 := by
    intro heq
    have h1 : b⁻¹ • (p1 - o) = b⁻¹ • (p2 - o) := heq
    have h2 : p1 - o = p2 - o := smul_right_injective _ (inv_ne_zero hb_ne) h1
    exact hp12 (sub_left_inj.mp h2)
  have hw12 : dist (sc p1) (sc p2) ^ 2 = t ∨ dist (sc p1) (sc p2) ^ 2 = 1 := by
    rw [hsc_dist]; exact hsq_two p1 hp1X p2 hp2X hp12
  exact no_four_diam_nbhd_with_two_extra ht0 ht1 (sc u0) (sc u1) (sc u2) (sc u3) (sc p1) (sc p2)
    hwne (hsc_self u0 hdo0) (hsc_self u1 hdo1) (hsc_self u2 hdo2) (hsc_self u3 hdo3)
    (hsc_pair u0 hu0X u1 hu1X hu01 hdo0 hdo1) (hsc_pair u0 hu0X u2 hu2X hu02 hdo0 hdo2)
    (hsc_pair u0 hu0X u3 hu3X hu03 hdo0 hdo3) (hsc_pair u1 hu1X u2 hu2X h12 hdo1 hdo2)
    (hsc_pair u1 hu1X u3 hu3X h13 hdo1 hdo3) (hsc_pair u2 hu2X u3 hu3X h23 hdo2 hdo3)
    (mkExt p1 hp1X hp1_not) (mkExt p2 hp2X hp2_not) hw12

private theorem color4_3d {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ n : ℕ, ∀ X : Finset (EuclideanSpace ℝ (Fin 3)), X.card = n →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      ∃ c : X → Fin 4, ∀ x y : X, dist x.1 y.1 = b → c x ≠ c y := by
  classical
  intro n
  induction n with
  | zero =>
    intro X hX _
    obtain rfl : X = ∅ := Finset.card_eq_zero.mp hX
    exact ⟨fun x => absurd x.2 (Finset.notMem_empty _), fun x => absurd x.2 (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro X hX hdist
    have hb_pos : 0 < b := lt_trans ha hab
    by_cases hle6 : m + 1 ≤ 6
    · refine color4_of_card_le_six_no_K5 (fun x y => dist x y = b)
        (fun x h => by rw [dist_self] at h; linarith)
        (fun x y h => by rwa [dist_comm]) ?_ X (by omega)
      intro T hT5 hTk
      have hle4 := equidistant_card_le T b hb_pos hTk
      omega
    · obtain ⟨o, ho⟩ : X.Nonempty := Finset.card_pos.mp (by omega)
      have hdeg : (X.filter (fun y => dist o y = b)).card ≤ 3 :=
        deg_le_three_of_card_ge_seven ha hab X (by omega) hdist o ho
      let X' := X.erase o
      have hX' : X'.card = m := by rw [Finset.card_erase_of_mem ho, hX]; omega
      have hdist' : ∀ x ∈ X', ∀ y ∈ X', x ≠ y → dist x y = a ∨ dist x y = b :=
        fun x hx y hy hxy => hdist x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      obtain ⟨c', hc'⟩ := ih X' hX' hdist'
      let used : Finset (Fin 4) := (X.filter (fun y => dist o y = b)).attach.image fun y =>
        c' ⟨y.1, Finset.mem_erase.mpr ⟨fun heq => by
          have hdy : dist o y.1 = b := (Finset.mem_filter.mp y.2).2
          rw [heq, dist_self] at hdy; linarith,
          (Finset.mem_filter.mp y.2).1⟩⟩
      have hused_lt : used.card < (Finset.univ : Finset (Fin 4)).card := by
        calc used.card ≤ (X.filter (fun y => dist o y = b)).attach.card := Finset.card_image_le
          _ = (X.filter (fun y => dist o y = b)).card := Finset.card_attach
          _ ≤ 3 := hdeg
          _ < 4 := by decide
      obtain ⟨col, -, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      refine ⟨fun z => if hz : z.1 = o then col else c' ⟨z.1, Finset.mem_erase.mpr ⟨hz, z.2⟩⟩, ?_⟩
      intro x y hxy
      by_cases hx : x.1 = o <;> by_cases hy : y.1 = o
      · rw [hx, hy, dist_self] at hxy; linarith
      · simp only [dif_pos hx, dif_neg hy]
        intro heq; apply hcol_not; rw [heq]
        exact Finset.mem_image.mpr ⟨⟨y.1, Finset.mem_filter.mpr ⟨y.2, hx ▸ hxy⟩⟩, Finset.mem_attach _ _, rfl⟩
      · simp only [dif_neg hx, dif_pos hy]
        intro heq; apply hcol_not; rw [← heq]
        exact Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_filter.mpr ⟨x.2, by rw [dist_comm]; exact hy ▸ hxy⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      · simp only [dif_neg hx, dif_neg hy]
        exact hc' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ hxy

end Arxiv251103668H1

theorem OMA.solution : OMA.R_arxiv_2511_03668_R3.H1 := by
  classical
  intro d hd X _ hcard_le a b ha hab hdist
  have hb_pos : 0 < b := lt_trans ha hab
  rcases hd with rfl | rfl
  · have h6 : (Finset.univ : Finset X).card ≤ 6 := by
      have hch : Nat.choose (2 + 2) 2 = 6 := by decide
      rw [Finset.card_univ, Fintype.card_coe]
      omega
    obtain ⟨c, hc⟩ := Arxiv251103668H1.color3_of_card_le_six_no_diamond
      (fun (x y : X) => dist x.1 y.1 = b)
      (fun x h => by rw [dist_self] at h; linarith)
      (fun x y h => by rwa [dist_comm])
      (fun o v u w huw hov hou huv how hvw => by
        have huw' : u.1 ≠ w.1 := fun h => huw (Subtype.ext h)
        have hle : dist u.1 w.1 ≤ b := by
          rcases hdist u.1 u.2 w.1 w.2 huw' with hda | hdb <;> linarith
        exact Arxiv251103668H1.no_diamond_2d hb_pos o.1 v.1 u.1 w.1 huw' hov hou how
          (by rwa [dist_comm]) hvw hle)
      (Finset.univ : Finset X).card h6 Finset.univ rfl
    exact ⟨fun x => c ⟨x, Finset.mem_univ x⟩, fun x y hxy => hc ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩ hxy⟩
  · exact Arxiv251103668H1.color4_3d ha hab X.card X rfl hdist

