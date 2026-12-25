import OMAReductions.R_mo_506354_R2

/-!
# Proof of `mo-506354.R2.H1`

Finite coordinatewise strict-Lipschitz interpolation in the Euclidean plane via Helly / 1D
open-interval intersection on each coordinate.
-/

-- Credit: @longvvy

namespace OMA.P_mo_506354_R2_H1

open OMA.S_mo_506354

section MainProof
open scoped Classical

theorem solution_aux : OMA.R_mo_506354_R2.H1 := by
  intro s x hne hlip
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  let lo : Fin 2 → ℝ := fun j =>
    (s.image (fun p => p.2 j - dist x p.1 / 2)).max' (hs.image _)
  let hi : Fin 2 → ℝ := fun j =>
    (s.image (fun p => p.2 j + dist x p.1 / 2)).min' (hs.image _)
  have hlt : ∀ j : Fin 2, lo j < hi j := by
    intro j
    have hlo_mem : lo j ∈ s.image (fun p => p.2 j - dist x p.1 / 2) := Finset.max'_mem _ _
    have hhi_mem : hi j ∈ s.image (fun p => p.2 j + dist x p.1 / 2) := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hlo_mem with ⟨p, hp, hlo_eq⟩
    rcases Finset.mem_image.mp hhi_mem with ⟨q, hq, hhi_eq⟩
    rw [← hlo_eq, ← hhi_eq]
    by_cases hpq : p = q
    · subst hpq
      have hpos : 0 < dist x p.1 := dist_pos.mpr (hne p hp)
      linarith
    · have h1 : 2 * |p.2 j - q.2 j| < dist p.1 q.1 := hlip p hp q hq hpq j
      have h2 : p.2 j - q.2 j ≤ |p.2 j - q.2 j| := le_abs_self _
      have h3 : dist p.1 q.1 ≤ dist p.1 x + dist x q.1 := dist_triangle p.1 x q.1
      rw [dist_comm p.1 x] at h3
      linarith
  let y : Plane := WithLp.toLp 2 (fun j : Fin 2 => (lo j + hi j) / 2)
  refine ⟨y, ?_⟩
  intro p hp j
  have hlo_ge : p.2 j - dist x p.1 / 2 ≤ lo j :=
    Finset.le_max' (s.image (fun p => p.2 j - dist x p.1 / 2)) (p.2 j - dist x p.1 / 2)
      (Finset.mem_image_of_mem (fun p => p.2 j - dist x p.1 / 2) hp)
  have hhi_le : hi j ≤ p.2 j + dist x p.1 / 2 :=
    Finset.min'_le (s.image (fun p => p.2 j + dist x p.1 / 2)) (p.2 j + dist x p.1 / 2)
      (Finset.mem_image_of_mem (fun p => p.2 j + dist x p.1 / 2) hp)
  have hyj : y j = (lo j + hi j) / 2 := rfl
  have hgap : lo j < hi j := hlt j
  have habs : |y j - p.2 j| < dist x p.1 / 2 := by
    rw [hyj, abs_lt]
    constructor <;> linarith
  linarith

end MainProof

end OMA.P_mo_506354_R2_H1

theorem OMA.solution : OMA.R_mo_506354_R2.H1 :=
  OMA.P_mo_506354_R2_H1.solution_aux
