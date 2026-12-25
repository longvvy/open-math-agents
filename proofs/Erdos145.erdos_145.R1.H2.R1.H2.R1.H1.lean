import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1

/-!
Packing lemma for long squarefree gaps (`Erdos145.erdos_145.R1.H2.R1.H2.R1.H1`):
for `k ≥ 2`, each squarefree gap `s (n + 1) - s n` with `⌊log₂(s (n + 1) - s n)⌋ = k`
contributes `2^(k - 1)` pairwise disjoint starting positions `v = s n + t` in `bad x k`.
-/

-- Credit: @longvvy

namespace Erdos145Packing

open Finset Erdos145

private lemma s_strictMono : StrictMono s :=
  Nat.nth_strictMono Nat.squarefree_infinite

private lemma s_pos (n : ℕ) : 1 ≤ s n := by
  have hsq : Squarefree (s n) := Nat.nth_mem_of_infinite Nat.squarefree_infinite n
  have hne : s n ≠ 0 := by
    intro h0
    rw [h0] at hsq
    exact not_squarefree_zero hsq
  omega

private lemma not_squarefree_between (n m : ℕ) (h1 : s n < m) (h2 : m < s (n + 1)) :
    ¬ Squarefree m := by
  intro hm
  have hc : s (Nat.count Squarefree m) = m := Nat.nth_count hm
  have hlt1 : n < Nat.count Squarefree m := s_strictMono.lt_iff_lt.mp (by rw [hc]; exact h1)
  have hlt2 : Nat.count Squarefree m < n + 1 := s_strictMono.lt_iff_lt.mp (by rw [hc]; exact h2)
  omega

private lemma s_succ_le_two_mul (n : ℕ) : s (n + 1) ≤ 2 * s n := by
  have hpos : s n ≠ 0 := by have := s_pos n; omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (s n) hpos
  by_contra hgt
  exact not_squarefree_between n p hlt (by omega) hp.squarefree

private lemma card_A_le (x : ℝ) : (A x).card ≤ ⌊x⌋₊ + 1 := by
  have hinj : Function.Injective s := Nat.nth_injective Nat.squarefree_infinite
  have hsub : (A x).image s ⊆ Icc 0 ⌊x⌋₊ := by
    intro y hy
    rcases mem_image.mp hy with ⟨n, hn, rfl⟩
    exact mem_preimage.mp hn
  calc
    (A x).card = ((A x).image s).card := (card_image_of_injective (A x) hinj).symm
    _ ≤ (Icc 0 ⌊x⌋₊).card := card_le_card hsub
    _ = ⌊x⌋₊ + 1 := by simp

end Erdos145Packing

open Finset Erdos145 Erdos145Packing in
theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1.H1 := by
  classical
  intro x _ k
  set S := (A x).filter (fun n => Nat.log 2 (s (n + 1) - s n) = k)
  set bad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2 ^ k / 2 : ℕ), ¬ Squarefree (v + j)
  by_cases hk : k ≤ 1
  · have hdiv : 2 ^ k / 2 ≤ 1 := by
      interval_cases k <;> decide
    have hbad : bad = range (2 * ⌊x⌋₊ + 5) := by
      rw [filter_eq_self]
      intro v _ j hj
      rw [mem_Ioo] at hj
      omega
    have hcard_bad : bad.card = 2 * ⌊x⌋₊ + 5 := by
      rw [hbad, card_range]
    have hS_le : S.card ≤ ⌊x⌋₊ + 1 := (card_filter_le _ _).trans (card_A_le x)
    have hpow_le : 2 ^ k ≤ 2 := by
      interval_cases k <;> decide
    calc
      2 ^ k * S.card ≤ 2 * (⌊x⌋₊ + 1) := Nat.mul_le_mul hpow_le hS_le
      _ ≤ 4 * (2 * ⌊x⌋₊ + 5) := by omega
      _ = 4 * bad.card := by rw [hcard_bad]
  · have hk2 : 2 ≤ k := by omega
    set m : ℕ := 2 ^ (k - 1)
    have h2m : 2 ^ k = 2 * m := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      ring
    have hdiv : 2 ^ k / 2 = m := by omega
    let φ : ℕ × ℕ → ℕ := fun p => s p.1 + p.2
    have hgap : ∀ n ∈ S, 2 ^ k ≤ s (n + 1) - s n := by
      intro n hn
      have hlog : Nat.log 2 (s (n + 1) - s n) = k := (mem_filter.mp hn).2
      have hgt : s n < s (n + 1) := s_strictMono (Nat.lt_succ_self n)
      have hne : s (n + 1) - s n ≠ 0 := by omega
      rw [← hlog]
      exact Nat.pow_log_le_self 2 hne
    have hmaps : (S ×ˢ range m).image φ ⊆ bad := by
      intro v hv
      rcases mem_image.mp hv with ⟨⟨n, t⟩, hnt, rfl⟩
      rcases mem_product.mp hnt with ⟨hn, ht⟩
      rw [mem_range] at ht
      have hgap_n : 2 ^ k ≤ s (n + 1) - s n := hgap n hn
      have hnA : n ∈ A x := (mem_filter.mp hn).1
      have hsn_le : s n ≤ ⌊x⌋₊ := (mem_Icc.mp (mem_preimage.mp hnA)).2
      have hsn1_le : s (n + 1) ≤ 2 * s n := s_succ_le_two_mul n
      refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
      · dsimp only [φ]; omega
      · intro j hj
        rw [mem_Ioo] at hj
        dsimp only [φ]
        exact not_squarefree_between n (s n + t + j) (by omega) (by omega)
    have hinj : Set.InjOn φ ↑(S ×ˢ range m) := by
      rintro ⟨n₁, t₁⟩ h1 ⟨n₂, t₂⟩ h2 heq
      rcases mem_product.mp (mem_coe.mp h1) with ⟨hn₁, ht₁⟩
      rcases mem_product.mp (mem_coe.mp h2) with ⟨hn₂, ht₂⟩
      rw [mem_range] at ht₁ ht₂
      have hg₁ : 2 ^ k ≤ s (n₁ + 1) - s n₁ := hgap n₁ hn₁
      have hg₂ : 2 ^ k ≤ s (n₂ + 1) - s n₂ := hgap n₂ hn₂
      have hne : n₁ = n₂ := by
        rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
        · have hle : s (n₁ + 1) ≤ s n₂ := s_strictMono.monotone (by omega)
          dsimp only [φ] at heq
          omega
        · rfl
        · have hle : s (n₂ + 1) ≤ s n₁ := s_strictMono.monotone (by omega)
          dsimp only [φ] at heq
          omega
      subst hne
      dsimp only [φ] at heq
      have ht : t₁ = t₂ := by omega
      subst ht
      rfl
    have hcard : S.card * m ≤ bad.card := by
      calc
        S.card * m = (S ×ˢ range m).card := by rw [card_product, card_range]
        _ = ((S ×ˢ range m).image φ).card := (card_image_of_injOn hinj).symm
        _ ≤ bad.card := card_le_card hmaps
    change 2 ^ k * S.card ≤ 4 * bad.card
    rw [h2m]
    calc
      2 * m * S.card = 2 * (S.card * m) := by ring
      _ ≤ 4 * bad.card := by omega
