import OMAReductions.R_mo_85863_R1_H2_R1

-- Proof of mo-85863.R1.H2.R1.H1
-- Credit: @longvvy

noncomputable section

namespace OMA.P_mo_85863_R1_H2_R1_H1

open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1 OMA.R_mo_85863_R1_H2_R1

private def Pos (p : ℤ[X]) : Prop := ∀ i, 0 ≤ p.coeff i

private theorem pos_prod (s : Finset ℕ) (f : ℕ → ℤ[X]) (hf : ∀ j ∈ s, Pos (f j)) :
    Pos (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact pos_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact pos_mul (hf a (mem_insert_self a s)) (ih fun j hj => hf j (mem_insert_of_mem hj))

private theorem pos_C_nat (n : ℕ) : Pos (n : ℤ[X]) := by
  intro i
  rw [← map_natCast C n, coeff_C]
  split_ifs <;> positivity

private def ModEq (r : ℕ) (p q : ℤ[X]) : Prop := (X ^ (r + 1) : ℤ[X]) ∣ p - q

private theorem modEq_refl (r : ℕ) (p : ℤ[X]) : ModEq r p p := by
  simp [ModEq]

private theorem modEq_symm {r : ℕ} {p q : ℤ[X]} (h : ModEq r p q) : ModEq r q p := by
  have : q - p = -(p - q) := by ring
  rw [ModEq, this]
  exact dvd_neg.mpr h

private theorem modEq_trans {r : ℕ} {p q s : ℤ[X]} (h1 : ModEq r p q) (h2 : ModEq r q s) :
    ModEq r p s := by
  have : p - s = (p - q) + (q - s) := by ring
  rw [ModEq, this]
  exact dvd_add h1 h2

private theorem modEq_add {r : ℕ} {p1 q1 p2 q2 : ℤ[X]}
    (h1 : ModEq r p1 q1) (h2 : ModEq r p2 q2) : ModEq r (p1 + p2) (q1 + q2) := by
  have : (p1 + p2) - (q1 + q2) = (p1 - q1) + (p2 - q2) := by ring
  rw [ModEq, this]
  exact dvd_add h1 h2

private theorem modEq_sub {r : ℕ} {p1 q1 p2 q2 : ℤ[X]}
    (h1 : ModEq r p1 q1) (h2 : ModEq r p2 q2) : ModEq r (p1 - p2) (q1 - q2) := by
  have : (p1 - p2) - (q1 - q2) = (p1 - q1) - (p2 - q2) := by ring
  rw [ModEq, this]
  exact dvd_sub h1 h2

private theorem modEq_mul {r : ℕ} {p1 q1 p2 q2 : ℤ[X]}
    (h1 : ModEq r p1 q1) (h2 : ModEq r p2 q2) : ModEq r (p1 * p2) (q1 * q2) := by
  have : p1 * p2 - q1 * q2 = (p1 - q1) * p2 + q1 * (p2 - q2) := by ring
  rw [ModEq, this]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private theorem modEq_mul_left {r : ℕ} (c : ℤ[X]) {p q : ℤ[X]} (h : ModEq r p q) :
    ModEq r (c * p) (c * q) :=
  modEq_mul (modEq_refl r c) h

private theorem modEq_mul_right {r : ℕ} (c : ℤ[X]) {p q : ℤ[X]} (h : ModEq r p q) :
    ModEq r (p * c) (q * c) :=
  modEq_mul h (modEq_refl r c)

private theorem modEq_sum {r : ℕ} (s : Finset ℕ) (f g : ℕ → ℤ[X])
    (h : ∀ i ∈ s, ModEq r (f i) (g i)) : ModEq r (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [ModEq, ← sum_sub_distrib]
  exact Finset.dvd_sum h

private theorem modEq_prod {r : ℕ} (s : Finset ℕ) (f g : ℕ → ℤ[X])
    (h : ∀ i ∈ s, ModEq r (f i) (g i)) : ModEq r (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact modEq_refl r 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact modEq_mul (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem modEq_coeff {r : ℕ} {p q : ℤ[X]} (h : ModEq r p q) : p.coeff r = q.coeff r := by
  have hc := X_pow_dvd_iff.mp h r (Nat.lt_succ_self r)
  simpa [coeff_sub, sub_eq_zero] using hc

private theorem coeff_nonneg_of_modEq_pos {r : ℕ} {p q : ℤ[X]}
    (h : ModEq r p q) (hq : Pos q) : 0 ≤ p.coeff r := by
  rw [modEq_coeff h]
  exact hq r

private def invF (r j : ℕ) : ℤ[X] := ∑ t ∈ range (r + 1), X ^ (j * t)

private theorem pos_invF (r j : ℕ) : Pos (invF r j) :=
  pos_sum _ _ fun _ _ => pos_x _

private theorem one_sub_X_pow_mul_invF {r j : ℕ} (hj : 0 < j) :
    ModEq r ((1 - X ^ j) * invF r j) 1 := by
  have h : (1 - (X : ℤ[X]) ^ j) * invF r j = 1 - X ^ (j * (r + 1)) := by
    unfold invF
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, mul_add, ih]
      have hx : (X : ℤ[X]) ^ j * X ^ (j * (r + 1)) = X ^ (j * (r + 1 + 1)) := by
        rw [← pow_add]; congr 1; ring
      linear_combination -hx
  rw [ModEq, h, show (1 - (X : ℤ[X]) ^ (j * (r + 1))) - 1 = -(X ^ (j * (r + 1))) by ring]
  exact dvd_neg.mpr (pow_dvd_pow X (Nat.le_mul_of_pos_left (r + 1) hj))

private def invPoch (r N : ℕ) : ℤ[X] := ∏ j ∈ Icc 1 N, invF r j

private def pochShift (a n : ℕ) : ℤ[X] := ∏ i ∈ range n, (1 - X ^ (a + i))

private def invPochShift (r a n : ℕ) : ℤ[X] := ∏ i ∈ range n, invF r (a + i)

private theorem pos_invPoch (r N : ℕ) : Pos (invPoch r N) :=
  pos_prod _ _ fun _ _ => pos_invF r _

private theorem pos_invPochShift (r a n : ℕ) : Pos (invPochShift r a n) :=
  pos_prod _ _ fun _ _ => pos_invF r _

private theorem invPoch_succ (r N : ℕ) : invPoch r (N + 1) = invPoch r N * invF r (N + 1) := by
  unfold invPoch
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (a := 1) (b := N) (by omega),
    Finset.prod_insert (by simp)]
  exact mul_comm _ _

private theorem qPoch_add (a b : ℕ) : qPoch (a + b) = qPoch a * pochShift (a + 1) b := by
  induction b with
  | zero => simp [pochShift]
  | succ b ih =>
    rw [← Nat.add_assoc, poch_end, ih]
    unfold pochShift
    rw [prod_range_succ, ← mul_assoc, show a + 1 + b = a + b + 1 by omega]

private theorem qPoch_mul_invPoch (r N : ℕ) : ModEq r (qPoch N * invPoch r N) 1 := by
  rw [qPoch, invPoch, ← Finset.prod_mul_distrib]
  have h := modEq_prod (r := r) (Icc 1 N) (fun j => (1 - X ^ j) * invF r j) (fun _ => 1)
    fun j hj => one_sub_X_pow_mul_invF (by have := mem_Icc.mp hj; omega)
  simpa using h

private theorem pochShift_mul_invPochShift {r a n : ℕ} (ha : 0 < a) :
    ModEq r (pochShift a n * invPochShift r a n) 1 := by
  rw [pochShift, invPochShift, ← Finset.prod_mul_distrib]
  have h := modEq_prod (r := r) (range n) (fun i => (1 - X ^ (a + i)) * invF r (a + i))
    (fun _ => 1) fun i _ => one_sub_X_pow_mul_invF (by omega)
  simpa using h

private theorem modEq_cancel_qPoch {r N : ℕ} {p q : ℤ[X]}
    (h : ModEq r (qPoch N * p) (qPoch N * q)) : ModEq r p q := by
  have h1 := modEq_mul_left (invPoch r N) h
  have hp : ModEq r p (invPoch r N * (qPoch N * p)) := by
    have := modEq_mul_right p (modEq_symm (qPoch_mul_invPoch r N))
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hq : ModEq r (invPoch r N * (qPoch N * q)) q := by
    have := modEq_mul_right q (qPoch_mul_invPoch r N)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  exact modEq_trans hp (modEq_trans h1 hq)

private theorem modEq_cancel_pochShift {r a n : ℕ} (ha : 0 < a) {p q : ℤ[X]}
    (h : ModEq r (pochShift a n * p) (pochShift a n * q)) : ModEq r p q := by
  have h1 := modEq_mul_left (invPochShift r a n) h
  have hp : ModEq r p (invPochShift r a n * (pochShift a n * p)) := by
    have := modEq_mul_right p (modEq_symm (pochShift_mul_invPochShift (r := r) (n := n) ha))
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hq : ModEq r (invPochShift r a n * (pochShift a n * q)) q := by
    have := modEq_mul_right q (pochShift_mul_invPochShift (r := r) (n := n) ha)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  exact modEq_trans hp (modEq_trans h1 hq)

private theorem modEq_qbinom_invPoch (r N : ℕ) :
    ModEq r (qbinom (N + r) N) (invPoch r N) := by
  apply modEq_cancel_qPoch (N := N)
  have hl : qPoch N * qbinom (N + r) N = ∏ i ∈ range N, (1 - X ^ (N + r - i)) := by
    rw [mul_comm, q_cancel]
  rw [hl]
  have h1 : ModEq r (∏ i ∈ range N, (1 - (X : ℤ[X]) ^ (N + r - i))) 1 := by
    have h := modEq_prod (r := r) (range N) (fun i => 1 - (X : ℤ[X]) ^ (N + r - i))
      (fun _ => 1) fun i hi => by
        have hi' := mem_range.mp hi
        rw [ModEq, show (1 - (X : ℤ[X]) ^ (N + r - i)) - 1 = -(X ^ (N + r - i)) by ring]
        exact dvd_neg.mpr (pow_dvd_pow X (by omega))
    simpa using h
  exact modEq_trans h1 (modEq_symm (qPoch_mul_invPoch r N))

private theorem one_sub_mul_invPoch_succ (r N : ℕ) :
    ModEq r ((1 - X ^ (N + 1)) * invPoch r (N + 1)) (invPoch r N) := by
  rw [invPoch_succ]
  have h := modEq_mul_left (invPoch r N) (one_sub_X_pow_mul_invF (r := r) (j := N + 1) (by omega))
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

private theorem one_sub_mul_qbinom {k b : ℕ} (hk : 0 < k) :
    (1 - X ^ (b + 1)) * qbinom k (b + 1) = (1 - X ^ k) * qbinom (k - 1) b := by
  by_cases hb : b + 1 ≤ k
  · apply mul_right_cancel₀ (mul_ne_zero (poch_ne b) (poch_ne (k - 1 - b)))
    have h1 := qFactor hb
    have h2 := qFactor (show b ≤ k - 1 by omega)
    have h3 : qPoch k = (1 - X ^ k) * qPoch (k - 1) := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.succ_sub_one, poch_end, mul_comm]
    rw [show k - (b + 1) = k - 1 - b by omega] at h1
    calc
      (1 - X ^ (b + 1)) * qbinom k (b + 1) * (qPoch b * qPoch (k - 1 - b))
          = qbinom k (b + 1) * ((qPoch b * (1 - X ^ (b + 1))) * qPoch (k - 1 - b)) := by ring
      _ = qbinom k (b + 1) * (qPoch (b + 1) * qPoch (k - 1 - b)) := by rw [← poch_end]
      _ = qPoch k := h1
      _ = (1 - X ^ k) * qPoch (k - 1) := h3
      _ = (1 - X ^ k) * (qbinom (k - 1) b * (qPoch b * qPoch (k - 1 - b))) := by rw [h2]
      _ = (1 - X ^ k) * qbinom (k - 1) b * (qPoch b * qPoch (k - 1 - b)) := by ring
  · rw [qzero (by omega : k < b + 1), qzero (by omega : k - 1 < b)]
    ring

/-! ## The q-Beta function and its Pascal identities -/

private def beta1 (r A B : ℕ) : ℤ[X] := qPoch A * qPoch B * invPoch r (A + B + 1)

private theorem beta1_comm (r A B : ℕ) : beta1 r A B = beta1 r B A := by
  unfold beta1
  rw [Nat.add_comm A B, mul_comm (qPoch A)]

private theorem beta1_pascal (r A B : ℕ) :
    ModEq r (beta1 r (A + 1) B + X ^ (A + 1) * beta1 r A (B + 1)) (beta1 r A B) := by
  unfold beta1
  rw [poch_end A, poch_end B,
    show A + 1 + B + 1 = (A + B + 1) + 1 by omega,
    show A + (B + 1) + 1 = (A + B + 1) + 1 by omega]
  have hx : (X : ℤ[X]) ^ (A + 1) * X ^ (B + 1) = X ^ ((A + B + 1) + 1) := by
    rw [← pow_add]; congr 1; omega
  have halg :
      qPoch A * (1 - X ^ (A + 1)) * qPoch B * invPoch r ((A + B + 1) + 1) +
        X ^ (A + 1) * (qPoch A * (qPoch B * (1 - X ^ (B + 1))) * invPoch r ((A + B + 1) + 1)) =
      qPoch A * qPoch B * ((1 - X ^ ((A + B + 1) + 1)) * invPoch r ((A + B + 1) + 1)) := by
    linear_combination -(qPoch A * qPoch B * invPoch r ((A + B + 1) + 1)) * hx
  rw [halg]
  exact modEq_mul_left (qPoch A * qPoch B) (one_sub_mul_invPoch_succ r (A + B + 1))

private theorem beta1_pascal' (r A B : ℕ) :
    ModEq r (X ^ (B + 1) * beta1 r (A + 1) B + beta1 r A (B + 1)) (beta1 r A B) := by
  have h := beta1_pascal r B A
  rw [beta1_comm r (B + 1) A, beta1_comm r B (A + 1), beta1_comm r B A, add_comm] at h
  exact h

private theorem beta1_step (r A B : ℕ) :
    ModEq r (beta1 r A B - X ^ (A + B + 3) * beta1 r (A + 1) (B + 1))
      (beta1 r (A + 1) B + X ^ (A + 1) * beta1 r A (B + 2)) := by
  have h1 := modEq_symm (beta1_pascal r A B)
  have h2 := modEq_mul_left (X ^ (A + 1)) (modEq_symm (beta1_pascal' r A (B + 1)))
  have h3 := modEq_trans h1 (modEq_add (modEq_refl r _) h2)
  have hx : (X : ℤ[X]) ^ (A + 1) * X ^ (B + 2) = X ^ (A + B + 3) := by
    rw [← pow_add]; congr 1; omega
  have h4 := modEq_sub h3 (modEq_refl r (X ^ (A + B + 3) * beta1 r (A + 1) (B + 1)))
  have halg :
      (beta1 r (A + 1) B + X ^ (A + 1) * (X ^ (B + 1 + 1) * beta1 r (A + 1) (B + 1) +
        beta1 r A (B + 1 + 1))) - X ^ (A + B + 3) * beta1 r (A + 1) (B + 1) =
      beta1 r (A + 1) B + X ^ (A + 1) * beta1 r A (B + 2) := by
    linear_combination beta1 r (A + 1) (B + 1) * hx
  rw [halg] at h4
  exact h4

/-! ## The alternating beta sum E and its exact positive expansion -/

private def E (r k A B : ℕ) : ℤ[X] :=
  ∑ a ∈ range (k + 1), (-1 : ℤ[X]) ^ a * X ^ (a * (A + B + 2 + a) + a.choose 2) *
    qbinom k a * beta1 r (A + a) (B + a)

private theorem E_comm (r k A B : ℕ) : E r k A B = E r k B A := by
  unfold E
  apply sum_congr rfl
  intro a _
  rw [beta1_comm, show A + B + 2 + a = B + A + 2 + a by omega]

private theorem E_succ (r k A B : ℕ) :
    ModEq r (E r (k + 1) A B) (E r k (A + 1) B + X ^ (A + 1) * E r k A (B + 2)) := by
  let g (a : ℕ) : ℤ[X] :=
    (-1 : ℤ[X]) ^ a * X ^ (a * (A + B + 3 + a) + a.choose 2) * qbinom k a *
      beta1 r (A + a) (B + a)
  let h (a : ℕ) : ℤ[X] :=
    (-1 : ℤ[X]) ^ a * X ^ (a * (A + B + 3 + a) + a.choose 2) * qbinom k a *
      (X ^ (A + B + 2 * a + 3) * beta1 r (A + a + 1) (B + a + 1))
  have hsplit : E r (k + 1) A B = ∑ a ∈ range (k + 1), (g a - h a) := by
    unfold E
    rw [sum_range_succ']
    have h0 : (-1 : ℤ[X]) ^ 0 * X ^ (0 * (A + B + 2 + 0) + (0 : ℕ).choose 2) *
        qbinom (k + 1) 0 * beta1 r (A + 0) (B + 0) = g 0 := by
      simp [g, qbinom]
    rw [h0]
    have hterm : ∀ b ∈ range (k + 1),
        (-1 : ℤ[X]) ^ (b + 1) * X ^ ((b + 1) * (A + B + 2 + (b + 1)) + (b + 1).choose 2) *
          qbinom (k + 1) (b + 1) * beta1 r (A + (b + 1)) (B + (b + 1)) =
        g (b + 1) - h b := by
      intro b _
      have hc : (b + 1).choose 2 = b.choose 2 + b := by
        rw [Nat.choose_succ_succ b 1, Nat.choose_one_right, add_comm]
      have he1 : (b + 1) * (A + B + 2 + (b + 1)) + (b + 1).choose 2 + (b + 1) =
          (b + 1) * (A + B + 3 + (b + 1)) + (b + 1).choose 2 := by ring
      have he2 : (b + 1) * (A + B + 2 + (b + 1)) + (b + 1).choose 2 =
          (b * (A + B + 3 + b) + b.choose 2) + (A + B + 2 * b + 3) := by
        rw [hc]; ring
      have hx1 : (X : ℤ[X]) ^ ((b + 1) * (A + B + 2 + (b + 1)) + (b + 1).choose 2) *
          X ^ (b + 1) = X ^ ((b + 1) * (A + B + 3 + (b + 1)) + (b + 1).choose 2) := by
        rw [← pow_add, he1]
      have hx2 : (X : ℤ[X]) ^ ((b + 1) * (A + B + 2 + (b + 1)) + (b + 1).choose 2) =
          X ^ (b * (A + B + 3 + b) + b.choose 2) * X ^ (A + B + 2 * b + 3) := by
        rw [← pow_add, he2]
      dsimp only [g, h]
      rw [show qbinom (k + 1) (b + 1) = qbinom k b + X ^ (b + 1) * qbinom k (b + 1) from rfl,
        show A + (b + 1) = A + b + 1 by omega, show B + (b + 1) = B + b + 1 by omega,
        pow_succ (-1 : ℤ[X])]
      linear_combination
        (-1 : ℤ[X]) ^ b * (-1) * qbinom k (b + 1) * beta1 r (A + b + 1) (B + b + 1) * hx1 +
        (-1 : ℤ[X]) ^ b * (-1) * qbinom k b * beta1 r (A + b + 1) (B + b + 1) * hx2
    rw [sum_congr rfl hterm, sum_sub_distrib]
    have hg : (∑ b ∈ range (k + 1), g (b + 1)) + g 0 = ∑ a ∈ range (k + 1), g a := by
      have hh := sum_range_succ' (f := g) (k + 1)
      rw [sum_range_succ (n := k + 1)] at hh
      have htop : g (k + 1) = 0 := by simp [g, qzero (Nat.lt_succ_self k)]
      rw [htop, add_zero] at hh
      exact hh.symm
    rw [sub_add_eq_add_sub, hg, ← sum_sub_distrib]
  rw [hsplit]
  have hrhs : E r k (A + 1) B + X ^ (A + 1) * E r k A (B + 2) =
      ∑ a ∈ range (k + 1), (-1 : ℤ[X]) ^ a * X ^ (a * (A + B + 3 + a) + a.choose 2) *
        qbinom k a * (beta1 r (A + a + 1) (B + a) + X ^ (A + a + 1) * beta1 r (A + a) (B + a + 2)) := by
    unfold E
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    have he1 : A + 1 + B + 2 + a = A + B + 3 + a := by omega
    have he2 : a * (A + (B + 2) + 2 + a) + a.choose 2 + (A + 1) =
        (a * (A + B + 3 + a) + a.choose 2) + (A + a + 1) := by ring
    have hx : (X : ℤ[X]) ^ (A + 1) * X ^ (a * (A + (B + 2) + 2 + a) + a.choose 2) =
        X ^ (a * (A + B + 3 + a) + a.choose 2) * X ^ (A + a + 1) := by
      rw [← pow_add, ← pow_add, show A + 1 + (a * (A + (B + 2) + 2 + a) + a.choose 2) =
        a * (A + (B + 2) + 2 + a) + a.choose 2 + (A + 1) by omega, he2]
    rw [he1, show A + 1 + a = A + a + 1 by omega, show B + 2 + a = B + a + 2 by omega]
    linear_combination (-1 : ℤ[X]) ^ a * qbinom k a * beta1 r (A + a) (B + a + 2) * hx
  rw [hrhs]
  apply modEq_sum
  intro a _
  have hst := beta1_step r (A + a) (B + a)
  rw [show A + a + (B + a) + 3 = A + B + 2 * a + 3 by omega] at hst
  have hg : g a - h a = (-1 : ℤ[X]) ^ a * X ^ (a * (A + B + 3 + a) + a.choose 2) *
      qbinom k a * (beta1 r (A + a) (B + a) - X ^ (A + B + 2 * a + 3) *
        beta1 r (A + a + 1) (B + a + 1)) := by
    dsimp only [g, h]; ring
  rw [hg]
  exact modEq_mul_left _ hst

private theorem E_closed (r k A B : ℕ) :
    ModEq r (E r k A B)
      (∑ j ∈ range (k + 1), X ^ (j * (A + 1)) * qbinom k j * beta1 r (A + k - j) (B + 2 * j)) := by
  induction k generalizing A B with
  | zero =>
    simp [E, qbinom]
    exact modEq_refl r _
  | succ k ih =>
    have h1 := E_succ r k A B
    have h2 := modEq_add (ih (A + 1) B) (modEq_mul_left (X ^ (A + 1)) (ih A (B + 2)))
    refine modEq_trans (modEq_trans h1 h2) ?_
    have heq :
        (∑ j ∈ range (k + 1), X ^ (j * (A + 1 + 1)) * qbinom k j *
            beta1 r (A + 1 + k - j) (B + 2 * j)) +
          X ^ (A + 1) * ∑ j ∈ range (k + 1), X ^ (j * (A + 1)) * qbinom k j *
            beta1 r (A + k - j) (B + 2 + 2 * j) =
        ∑ j ∈ range (k + 1 + 1), X ^ (j * (A + 1)) * qbinom (k + 1) j *
            beta1 r (A + (k + 1) - j) (B + 2 * j) := by
      let u (j : ℕ) : ℤ[X] :=
        X ^ (j * (A + 1 + 1)) * qbinom k j * beta1 r (A + 1 + k - j) (B + 2 * j)
      let v (j : ℕ) : ℤ[X] :=
        X ^ ((j + 1) * (A + 1)) * qbinom k j * beta1 r (A + k - j) (B + 2 * (j + 1))
      symm
      rw [sum_range_succ']
      have h0 : X ^ (0 * (A + 1)) * qbinom (k + 1) 0 * beta1 r (A + (k + 1) - 0) (B + 2 * 0) =
          u 0 := by
        simp [u, qbinom, Nat.add_assoc, Nat.add_comm 1 k]
      rw [h0]
      have hstep : ∀ j ∈ range (k + 1),
          X ^ ((j + 1) * (A + 1)) * qbinom (k + 1) (j + 1) *
              beta1 r (A + (k + 1) - (j + 1)) (B + 2 * (j + 1)) =
          v j + u (j + 1) := by
        intro j _
        dsimp only [u, v]
        rw [show qbinom (k + 1) (j + 1) = qbinom k j + X ^ (j + 1) * qbinom k (j + 1) from rfl,
          show A + (k + 1) - (j + 1) = A + k - j by omega,
          show A + 1 + k - (j + 1) = A + k - j by omega]
        have hx : (X : ℤ[X]) ^ ((j + 1) * (A + 1)) * X ^ (j + 1) = X ^ ((j + 1) * (A + 1 + 1)) := by
          rw [← pow_add]; congr 1
        linear_combination qbinom k (j + 1) * beta1 r (A + k - j) (B + 2 * (j + 1)) * hx
      rw [sum_congr rfl hstep, sum_add_distrib]
      have hu : (∑ j ∈ range (k + 1), u (j + 1)) + u 0 = ∑ j ∈ range (k + 1), u j := by
        have hh := sum_range_succ' (f := u) (k + 1)
        rw [sum_range_succ (n := k + 1)] at hh
        have htop : u (k + 1) = 0 := by simp [u, qzero (Nat.lt_succ_self k)]
        rw [htop, add_zero] at hh
        exact hh.symm
      have hv : X ^ (A + 1) * ∑ j ∈ range (k + 1), X ^ (j * (A + 1)) * qbinom k j *
            beta1 r (A + k - j) (B + 2 + 2 * j) = ∑ j ∈ range (k + 1), v j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        dsimp only [v]
        have hx : (X : ℤ[X]) ^ (A + 1) * X ^ (j * (A + 1)) = X ^ ((j + 1) * (A + 1)) := by
          rw [← pow_add]; congr 1; ring
        rw [show B + 2 + 2 * j = B + 2 * (j + 1) by omega]
        linear_combination qbinom k j * beta1 r (A + k - j) (B + 2 * (j + 1)) * hx
      rw [hv]
      linear_combination hu
    rw [heq]
    exact modEq_refl r _

/-! ## Connection to the target sum H1 -/

private def Hsum (m k r : ℕ) : ℤ[X] :=
  ∑ a ∈ range (k + 1), (-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) *
    qbinom k a * (qbinom (m + a) a * qPoch a) ^ 2 *
    qbinom (2 * m + 2 * a + r) (2 * m + 2 * a)

private theorem qPoch_sq_mul_Hsum {m k r : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ModEq r (qPoch m ^ 2 * Hsum m k r)
      ((1 - X ^ m) * E r k m (m - 1) - X ^ (2 * m + 1) * (1 - X ^ k) * E r (k - 1) m (m + 1)) := by
  have hstep1 : ModEq r (qPoch m ^ 2 * Hsum m k r)
      (∑ a ∈ range (k + 1), (-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) *
        qbinom k a * (1 - X ^ (m + a)) * beta1 r (m - 1 + a) (m + a)) := by
    unfold Hsum
    rw [mul_sum]
    apply modEq_sum
    intro a _
    have hf := qFactor (Nat.le_add_left a m)
    rw [Nat.add_sub_cancel] at hf
    have hsq : qPoch m ^ 2 * (qbinom (m + a) a * qPoch a) ^ 2 = qPoch (m + a) ^ 2 := by
      have : qPoch m * (qbinom (m + a) a * qPoch a) = qPoch (m + a) := by
        rw [← hf]; ring
      rw [← mul_pow, this]
    have hpoch : qPoch (m + a) ^ 2 * invPoch r (2 * m + 2 * a) =
        (1 - X ^ (m + a)) * beta1 r (m - 1 + a) (m + a) := by
      unfold beta1
      rw [show (m - 1 + a) + (m + a) + 1 = 2 * m + 2 * a by omega]
      have hp : qPoch (m + a) = qPoch (m - 1 + a) * (1 - X ^ (m + a)) := by
        have hma : m + a = (m - 1 + a) + 1 := by omega
        nth_rw 1 [hma]
        rw [poch_end, ← hma]
      rw [sq (qPoch (m + a))]
      nth_rw 1 [hp]
      ring
    have hinv := modEq_qbinom_invPoch r (2 * m + 2 * a)
    have hmul := modEq_mul_left
      ((-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) * qbinom k a * qPoch (m + a) ^ 2) hinv
    have hl : qPoch m ^ 2 * ((-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) *
        qbinom k a * (qbinom (m + a) a * qPoch a) ^ 2 *
        qbinom (2 * m + 2 * a + r) (2 * m + 2 * a)) =
      (-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) * qbinom k a * qPoch (m + a) ^ 2 *
        qbinom (2 * m + 2 * a + r) (2 * m + 2 * a) := by
      linear_combination (-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) *
        qbinom k a * qbinom (2 * m + 2 * a + r) (2 * m + 2 * a) * hsq
    rw [hl]
    refine modEq_trans hmul ?_
    rw [mul_assoc, hpoch]
    have : (-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) * qbinom k a *
        ((1 - X ^ (m + a)) * beta1 r (m - 1 + a) (m + a)) =
      (-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) * qbinom k a *
        (1 - X ^ (m + a)) * beta1 r (m - 1 + a) (m + a) := by ring
    rw [this]
    exact modEq_refl r _
  refine modEq_trans hstep1 ?_
  have hsplit :
      (∑ a ∈ range (k + 1), (-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) *
          qbinom k a * (1 - X ^ (m + a)) * beta1 r (m - 1 + a) (m + a)) =
      (1 - X ^ m) * E r k m (m - 1) -
        X ^ (2 * m + 1) * (1 - X ^ k) * E r (k - 1) m (m + 1) := by
    have hsplit_term : ∀ a ∈ range (k + 1),
        (-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) *
          qbinom k a * (1 - X ^ (m + a)) * beta1 r (m - 1 + a) (m + a) =
        (1 - X ^ m) * ((-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + 1 + a) + a.choose 2) *
          qbinom k a * beta1 r (m - 1 + a) (m + a)) +
        (-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) *
          ((1 - X ^ a) * qbinom k a) * beta1 r (m - 1 + a) (m + a) := by
      intro a _
      have hx1 : (X : ℤ[X]) ^ (m + a) = X ^ a * X ^ m := by rw [← pow_add, Nat.add_comm]
      have hx2 : (X : ℤ[X]) ^ (a * (2 * m + a) + a.choose 2) * X ^ a =
          X ^ (a * (2 * m + 1 + a) + a.choose 2) := by
        rw [← pow_add]; congr 1; ring
      have h1 : (1 - (X : ℤ[X]) ^ (m + a)) = (1 - X ^ m) * X ^ a + (1 - X ^ a) := by
        linear_combination -hx1
      rw [h1]
      linear_combination -((-1 : ℤ[X]) ^ a * (1 - X ^ m) * qbinom k a *
        beta1 r (m - 1 + a) (m + a)) * hx2
    rw [sum_congr rfl hsplit_term, sum_add_distrib, ← mul_sum]
    have hE1 : (∑ a ∈ range (k + 1), (-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + 1 + a) + a.choose 2) *
        qbinom k a * beta1 r (m - 1 + a) (m + a)) = E r k m (m - 1) := by
      rw [E_comm]
      unfold E
      apply sum_congr rfl
      intro a _
      rw [show m - 1 + m + 2 + a = 2 * m + 1 + a by omega]
    rw [hE1]
    have hE2 : (∑ a ∈ range (k + 1), (-1 : ℤ[X]) ^ a * X ^ (a * (2 * m + a) + a.choose 2) *
        ((1 - X ^ a) * qbinom k a) * beta1 r (m - 1 + a) (m + a)) =
      -(X ^ (2 * m + 1) * (1 - X ^ k) * E r (k - 1) m (m + 1)) := by
      rw [sum_range_succ']
      simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero]
      have hk1 : k = (k - 1) + 1 := by omega
      nth_rw 1 [hk1]
      unfold E
      rw [mul_sum, ← sum_neg_distrib]
      apply sum_congr rfl
      intro b _
      rw [one_sub_mul_qbinom hk, pow_succ (-1 : ℤ[X]),
        show m - 1 + (b + 1) = m + b by omega,
        show m + (b + 1) = m + 1 + b by omega]
      have hc : (b + 1).choose 2 = b.choose 2 + b := by
        rw [Nat.choose_succ_succ b 1, Nat.choose_one_right, add_comm]
      have he : (b + 1) * (2 * m + (b + 1)) + (b + 1).choose 2 =
          (2 * m + 1) + (b * (m + (m + 1) + 2 + b) + b.choose 2) := by
        rw [hc]; ring
      rw [he, pow_add]
      ring
    rw [hE2]
    ring
  rw [hsplit]
  exact modEq_refl r _

/-! ## Combining the beta expansion and proving positivity of each piece -/

private theorem Hsum_beta_decomp {m k r : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    ModEq r (Hsum m k r)
      ((1 - X ^ m) * beta1 r (m + k) (m - 1) * invPoch r m ^ 2 +
        ∑ i ∈ range k, X ^ ((i + 1) * (m + 1)) * qbinom k (i + 1) *
          ((1 - X ^ m) ^ 2 + X ^ (m + i + 1) * (1 - X ^ (m - i - 1))) *
          beta1 r (m + k - 1 - i) (m + 1 + 2 * i) * invPoch r m ^ 2) := by
  have hm : 0 < m := by omega
  have h1 := qPoch_sq_mul_Hsum (r := r) hk hm
  have h2 := modEq_sub
    (modEq_mul_left (1 - X ^ m) (E_closed r k m (m - 1)))
    (modEq_mul_left (X ^ (2 * m + 1) * (1 - X ^ k)) (E_closed r (k - 1) m (m + 1)))
  have h3 := modEq_trans h1 h2
  have hcomb :
      (1 - X ^ m) * (∑ j ∈ range (k + 1), X ^ (j * (m + 1)) * qbinom k j *
          beta1 r (m + k - j) (m - 1 + 2 * j)) -
        X ^ (2 * m + 1) * (1 - X ^ k) * (∑ i ∈ range (k - 1 + 1), X ^ (i * (m + 1)) *
          qbinom (k - 1) i * beta1 r (m + (k - 1) - i) (m + 1 + 2 * i)) =
      (1 - X ^ m) * beta1 r (m + k) (m - 1) +
        ∑ i ∈ range k, X ^ ((i + 1) * (m + 1)) * qbinom k (i + 1) *
          ((1 - X ^ m) ^ 2 + X ^ (m + i + 1) * (1 - X ^ (m - i - 1))) *
          beta1 r (m + k - 1 - i) (m + 1 + 2 * i) := by
    rw [sum_range_succ' (n := k), show k - 1 + 1 = k by omega, mul_add, mul_sum, mul_sum]
    simp only [zero_mul, pow_zero, one_mul, qbinom, Nat.sub_zero]
    rw [add_sub_right_comm, ← sum_sub_distrib, add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [show m + k - (i + 1) = m + k - 1 - i by omega,
        show m + (k - 1) - i = m + k - 1 - i by omega,
        show m - 1 + 2 * (i + 1) = m + 1 + 2 * i by omega]
    have hqb := one_sub_mul_qbinom (b := i) hk
    have hx1 : (X : ℤ[X]) ^ (2 * m + 1) * X ^ (i * (m + 1)) =
        X ^ ((i + 1) * (m + 1)) * X ^ m := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have hx2 : (X : ℤ[X]) ^ (m + i + 1) * X ^ (m - i - 1) = X ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    have hx3 : (X : ℤ[X]) ^ m * X ^ (i + 1) = X ^ (m + i + 1) := by
      rw [← pow_add, Nat.add_assoc]
    have hx4 : (X : ℤ[X]) ^ (2 * m) = (X ^ m) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    have hbr : (1 - (X : ℤ[X]) ^ m) - X ^ m * (1 - X ^ (i + 1)) =
        (1 - X ^ m) ^ 2 + X ^ (m + i + 1) * (1 - X ^ (m - i - 1)) := by
      linear_combination hx2 + hx3 + hx4
    calc
      (1 - X ^ m) * (X ^ ((i + 1) * (m + 1)) * qbinom k (i + 1) *
          beta1 r (m + k - 1 - i) (m + 1 + 2 * i)) -
        X ^ (2 * m + 1) * (1 - X ^ k) * (X ^ (i * (m + 1)) * qbinom (k - 1) i *
          beta1 r (m + k - 1 - i) (m + 1 + 2 * i))
          = (1 - X ^ m) * X ^ ((i + 1) * (m + 1)) * qbinom k (i + 1) *
              beta1 r (m + k - 1 - i) (m + 1 + 2 * i) -
            (X ^ (2 * m + 1) * X ^ (i * (m + 1))) * ((1 - X ^ k) * qbinom (k - 1) i) *
              beta1 r (m + k - 1 - i) (m + 1 + 2 * i) := by ring
      _ = X ^ ((i + 1) * (m + 1)) * qbinom k (i + 1) *
            ((1 - X ^ m) - X ^ m * (1 - X ^ (i + 1))) *
            beta1 r (m + k - 1 - i) (m + 1 + 2 * i) := by rw [hx1, ← hqb]; ring
      _ = _ := by rw [hbr]
  rw [hcomb] at h3
  have h4 := modEq_mul_right (invPoch r m ^ 2) h3
  have hl : ModEq r (Hsum m k r) (qPoch m ^ 2 * Hsum m k r * invPoch r m ^ 2) := by
    have hsq := modEq_mul (qPoch_mul_invPoch r m) (qPoch_mul_invPoch r m)
    have hsq' := modEq_mul_left (Hsum m k r) (modEq_symm hsq)
    simpa [sq, mul_comm, mul_left_comm, mul_assoc] using hsq'
  refine modEq_trans hl (modEq_trans h4 ?_)
  rw [add_mul, sum_mul]
  exact modEq_refl r _

private theorem piece0_pos {m k r : ℕ} (hm : 0 < m) :
    ModEq r ((1 - X ^ m) * beta1 r (m + k) (m - 1) * invPoch r m ^ 2)
      (invPoch r m * invPochShift r (m + k + 1) m) := by
  apply modEq_cancel_qPoch (N := m)
  apply modEq_cancel_qPoch (N := m)
  apply modEq_cancel_qPoch (N := 2 * m + k)
  have hL : ModEq r
      (qPoch (2 * m + k) * (qPoch m * (qPoch m *
        ((1 - X ^ m) * beta1 r (m + k) (m - 1) * invPoch r m ^ 2))))
      (qPoch (m + k) * qPoch m) := by
    unfold beta1
    rw [show m + k + (m - 1) + 1 = 2 * m + k by omega]
    have h1 := modEq_mul (qPoch_mul_invPoch r m) (qPoch_mul_invPoch r m)
    have h2 := modEq_mul h1 (qPoch_mul_invPoch r (2 * m + k))
    have h3 := modEq_mul_left ((1 - X ^ m) * qPoch (m + k) * qPoch (m - 1)) h2
    have hm1 : qPoch (m - 1) * (1 - X ^ m) = qPoch m := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact (poch_end m').symm
    have h4 : (1 - X ^ m) * qPoch (m + k) * qPoch (m - 1) * (1 * 1 * 1) =
        qPoch (m + k) * qPoch m := by
      rw [mul_one, mul_one, mul_one]; linear_combination qPoch (m + k) * hm1
    rw [h4] at h3
    convert h3 using 1
    ring
  have hR : ModEq r
      (qPoch (2 * m + k) * (qPoch m * (qPoch m * (invPoch r m * invPochShift r (m + k + 1) m))))
      (qPoch (m + k) * qPoch m) := by
    have hsplit : qPoch (2 * m + k) = qPoch (m + k) * pochShift (m + k + 1) m := by
      rw [show 2 * m + k = (m + k) + m by omega, qPoch_add]
    rw [hsplit]
    have h1 := modEq_mul (qPoch_mul_invPoch r m)
      (pochShift_mul_invPochShift (r := r) (a := m + k + 1) (n := m) (by omega))
    have h2 := modEq_mul_left (qPoch (m + k) * qPoch m) h1
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2
  exact modEq_trans hL (modEq_symm hR)

private theorem piece2_pos {m k r i : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hi : i < k)
    (him : i + 1 < m) :
    ModEq r
      (qbinom k (i + 1) * (1 - X ^ (m - i - 1)) * beta1 r (m + k - 1 - i) (m + 1 + 2 * i) *
        invPoch r m ^ 2)
      (qbinom (m + k - 1 - i) m * qbinom (m - i - 1) 1 *
        invPochShift r 2 i * invPochShift r (k + 1) (m - k) *
        invPochShift r (m + 2 + 2 * i) (m + k - i)) := by
  apply modEq_cancel_qPoch (N := m)
  apply modEq_cancel_qPoch (N := m)
  apply modEq_cancel_qPoch (N := 2 * m + k + i + 1)
  apply modEq_cancel_qPoch (N := i + 1)
  apply modEq_cancel_qPoch (N := k - 1 - i)
  have hL : ModEq r
      (qPoch (k - 1 - i) * (qPoch (i + 1) * (qPoch (2 * m + k + i + 1) * (qPoch m * (qPoch m *
        (qbinom k (i + 1) * (1 - X ^ (m - i - 1)) *
          beta1 r (m + k - 1 - i) (m + 1 + 2 * i) * invPoch r m ^ 2))))))
      (qPoch k * (1 - X ^ (m - i - 1)) * qPoch (m + k - 1 - i) * qPoch (m + 1 + 2 * i)) := by
    unfold beta1
    rw [show m + k - 1 - i + (m + 1 + 2 * i) + 1 = 2 * m + k + i + 1 by omega]
    have h1 := modEq_mul (qPoch_mul_invPoch r m) (qPoch_mul_invPoch r m)
    have h2 := modEq_mul h1 (qPoch_mul_invPoch r (2 * m + k + i + 1))
    have hf := qFactor (show i + 1 ≤ k by omega)
    rw [show k - (i + 1) = k - 1 - i by omega] at hf
    have h3 := modEq_mul_left
      (qPoch k * (1 - X ^ (m - i - 1)) * qPoch (m + k - 1 - i) * qPoch (m + 1 + 2 * i)) h2
    simp only [mul_one] at h3
    convert h3 using 1
    linear_combination
      (1 - X ^ (m - i - 1)) * qPoch (m + k - 1 - i) * qPoch (m + 1 + 2 * i) *
      (qPoch m * invPoch r m) * (qPoch m * invPoch r m) *
      (qPoch (2 * m + k + i + 1) * invPoch r (2 * m + k + i + 1)) * hf
  have hR : ModEq r
      (qPoch (k - 1 - i) * (qPoch (i + 1) * (qPoch (2 * m + k + i + 1) * (qPoch m * (qPoch m *
        (qbinom (m + k - 1 - i) m * qbinom (m - i - 1) 1 *
          invPochShift r 2 i * invPochShift r (k + 1) (m - k) *
          invPochShift r (m + 2 + 2 * i) (m + k - i)))))))
      (qPoch k * (1 - X ^ (m - i - 1)) * qPoch (m + k - 1 - i) * qPoch (m + 1 + 2 * i)) := by
    have hs1 : qPoch (i + 1) = (1 - X) * pochShift 2 i := by
      have := qPoch_add 1 i
      rw [show 1 + i = i + 1 by omega] at this
      rw [this]
      simp [qPoch]
    have hs2 : qPoch m = qPoch k * pochShift (k + 1) (m - k) := by
      rw [← qPoch_add, Nat.add_sub_of_le hkm]
    have hs3 : qPoch (2 * m + k + i + 1) =
        qPoch (m + 1 + 2 * i) * pochShift (m + 2 + 2 * i) (m + k - i) := by
      rw [show 2 * m + k + i + 1 = (m + 1 + 2 * i) + (m + k - i) by omega, qPoch_add,
        show m + 1 + 2 * i + 1 = m + 2 + 2 * i by omega]
    have hlr : (1 - X) * qbinom (m - i - 1) 1 = 1 - X ^ (m - i - 1) := by
      have := lower_ratio (m - i - 1) 0
      simpa [qbinom] using this
    have hf := qFactor (show m ≤ m + k - 1 - i by omega)
    rw [show m + k - 1 - i - m = k - 1 - i by omega] at hf
    have hc1 := pochShift_mul_invPochShift (r := r) (a := 2) (n := i) (by omega)
    have hc2 := pochShift_mul_invPochShift (r := r) (a := k + 1) (n := m - k) (by omega)
    have hc3 := pochShift_mul_invPochShift (r := r) (a := m + 2 + 2 * i) (n := m + k - i) (by omega)
    have hc := modEq_mul (modEq_mul hc1 hc2) hc3
    have hmul := modEq_mul_left
      (qPoch k * (1 - X ^ (m - i - 1)) * qPoch (m + k - 1 - i) * qPoch (m + 1 + 2 * i)) hc
    simp only [mul_one] at hmul
    convert hmul using 1
    nth_rw 1 [hs1, hs3, hs2]
    calc
      qPoch (k - 1 - i) * ((1 - X) * pochShift 2 i * (qPoch (m + 1 + 2 * i) *
        pochShift (m + 2 + 2 * i) (m + k - i) * (qPoch k * pochShift (k + 1) (m - k) *
        (qPoch m * (qbinom (m + k - 1 - i) m * qbinom (m - i - 1) 1 * invPochShift r 2 i *
        invPochShift r (k + 1) (m - k) * invPochShift r (m + 2 + 2 * i) (m + k - i))))))
          = qPoch k * ((1 - X) * qbinom (m - i - 1) 1) *
              (qbinom (m + k - 1 - i) m * (qPoch m * qPoch (k - 1 - i))) *
              qPoch (m + 1 + 2 * i) *
              ((pochShift 2 i * invPochShift r 2 i) *
               (pochShift (k + 1) (m - k) * invPochShift r (k + 1) (m - k)) *
               (pochShift (m + 2 + 2 * i) (m + k - i) *
                invPochShift r (m + 2 + 2 * i) (m + k - i))) := by ring
      _ = _ := by rw [hlr, hf]
  exact modEq_trans hL (modEq_symm hR)

private theorem piece1a_pos {m k r i : ℕ} (hkm : k ≤ m) (hi : i < k)
    (hki : k - i ≤ m - 1) :
    ModEq r
      (qbinom k (i + 1) * (1 - X ^ m) ^ 2 * beta1 r (m + k - 1 - i) (m + 1 + 2 * i) *
        invPoch r m ^ 2)
      (qbinom k (i + 1) * qbinom (m + k - 1 - i) (m - 1) *
        invPochShift r (k - i + 1) (m - 1 - (k - i)) *
        invPochShift r (m + 2 + 2 * i) (m + k - i)) := by
  apply modEq_cancel_qPoch (N := m)
  apply modEq_cancel_qPoch (N := m)
  apply modEq_cancel_qPoch (N := 2 * m + k + i + 1)
  have hL : ModEq r
      (qPoch (2 * m + k + i + 1) * (qPoch m * (qPoch m *
        (qbinom k (i + 1) * (1 - X ^ m) ^ 2 *
          beta1 r (m + k - 1 - i) (m + 1 + 2 * i) * invPoch r m ^ 2))))
      (qbinom k (i + 1) * (1 - X ^ m) ^ 2 * qPoch (m + k - 1 - i) * qPoch (m + 1 + 2 * i)) := by
    unfold beta1
    rw [show m + k - 1 - i + (m + 1 + 2 * i) + 1 = 2 * m + k + i + 1 by omega]
    have h1 := modEq_mul (qPoch_mul_invPoch r m) (qPoch_mul_invPoch r m)
    have h2 := modEq_mul h1 (qPoch_mul_invPoch r (2 * m + k + i + 1))
    have h3 := modEq_mul_left
      (qbinom k (i + 1) * (1 - X ^ m) ^ 2 * qPoch (m + k - 1 - i) * qPoch (m + 1 + 2 * i)) h2
    simp only [mul_one] at h3
    convert h3 using 1
    ring
  have hR : ModEq r
      (qPoch (2 * m + k + i + 1) * (qPoch m * (qPoch m *
        (qbinom k (i + 1) * qbinom (m + k - 1 - i) (m - 1) *
          invPochShift r (k - i + 1) (m - 1 - (k - i)) *
          invPochShift r (m + 2 + 2 * i) (m + k - i)))))
      (qbinom k (i + 1) * (1 - X ^ m) ^ 2 * qPoch (m + k - 1 - i) * qPoch (m + 1 + 2 * i)) := by
    have hm1 : qPoch m = qPoch (m - 1) * (1 - X ^ m) := by
      have hme : m = (m - 1) + 1 := by omega
      nth_rw 1 [hme]; rw [poch_end, ← hme]
    have hs1 : qPoch (m - 1) = qPoch (k - i) * pochShift (k - i + 1) (m - 1 - (k - i)) := by
      rw [← qPoch_add, Nat.add_sub_of_le hki]
    have hs2 : qPoch (2 * m + k + i + 1) =
        qPoch (m + 1 + 2 * i) * pochShift (m + 2 + 2 * i) (m + k - i) := by
      rw [show 2 * m + k + i + 1 = (m + 1 + 2 * i) + (m + k - i) by omega, qPoch_add,
        show m + 1 + 2 * i + 1 = m + 2 + 2 * i by omega]
    have hf := qFactor (show m - 1 ≤ m + k - 1 - i by omega)
    rw [show m + k - 1 - i - (m - 1) = k - i by omega] at hf
    have hc1 := pochShift_mul_invPochShift (r := r) (a := k - i + 1) (n := m - 1 - (k - i)) (by omega)
    have hc2 := pochShift_mul_invPochShift (r := r) (a := m + 2 + 2 * i) (n := m + k - i) (by omega)
    have hc := modEq_mul hc1 hc2
    have hmul := modEq_mul_left
      (qbinom k (i + 1) * (1 - X ^ m) ^ 2 * qPoch (m + k - 1 - i) * qPoch (m + 1 + 2 * i)) hc
    simp only [mul_one] at hmul
    convert hmul using 1
    rw [hs2, hm1]
    nth_rw 2 [hs1]
    calc
      qPoch (m + 1 + 2 * i) * pochShift (m + 2 + 2 * i) (m + k - i) *
        (qPoch (m - 1) * (1 - X ^ m) * (qPoch (k - i) *
        pochShift (k - i + 1) (m - 1 - (k - i)) * (1 - X ^ m) *
        (qbinom k (i + 1) * qbinom (m + k - 1 - i) (m - 1) *
        invPochShift r (k - i + 1) (m - 1 - (k - i)) *
        invPochShift r (m + 2 + 2 * i) (m + k - i))))
          = qbinom k (i + 1) * (1 - X ^ m) ^ 2 *
              (qbinom (m + k - 1 - i) (m - 1) * (qPoch (m - 1) * qPoch (k - i))) *
              qPoch (m + 1 + 2 * i) *
              ((pochShift (k - i + 1) (m - 1 - (k - i)) *
                invPochShift r (k - i + 1) (m - 1 - (k - i))) *
               (pochShift (m + 2 + 2 * i) (m + k - i) *
                invPochShift r (m + 2 + 2 * i) (m + k - i))) := by ring
      _ = _ := by rw [hf]
  exact modEq_trans hL (modEq_symm hR)

private theorem piece1b_pos {m r : ℕ} (hm : 3 ≤ m) :
    ModEq r
      (qbinom m 1 * (1 - X ^ m) ^ 2 * beta1 r (2 * m - 1) (m + 1) * invPoch r m ^ 2)
      (qbinom m 1 * qbinom (m + 1) 2 * invPochShift r 3 (m - 3) * invPochShift r (2 * m) (m + 2)) := by
  apply modEq_cancel_qPoch (N := m)
  apply modEq_cancel_qPoch (N := m)
  apply modEq_cancel_qPoch (N := 3 * m + 1)
  have hL : ModEq r
      (qPoch (3 * m + 1) * (qPoch m * (qPoch m *
        (qbinom m 1 * (1 - X ^ m) ^ 2 * beta1 r (2 * m - 1) (m + 1) * invPoch r m ^ 2))))
      (qbinom m 1 * (1 - X ^ m) ^ 2 * qPoch (2 * m - 1) * qPoch (m + 1)) := by
    unfold beta1
    rw [show 2 * m - 1 + (m + 1) + 1 = 3 * m + 1 by omega]
    have h1 := modEq_mul (qPoch_mul_invPoch r m) (qPoch_mul_invPoch r m)
    have h2 := modEq_mul h1 (qPoch_mul_invPoch r (3 * m + 1))
    have h3 := modEq_mul_left
      (qbinom m 1 * (1 - X ^ m) ^ 2 * qPoch (2 * m - 1) * qPoch (m + 1)) h2
    simp only [mul_one] at h3
    convert h3 using 1
    ring
  have hR : ModEq r
      (qPoch (3 * m + 1) * (qPoch m * (qPoch m *
        (qbinom m 1 * qbinom (m + 1) 2 * invPochShift r 3 (m - 3) * invPochShift r (2 * m) (m + 2)))))
      (qbinom m 1 * (1 - X ^ m) ^ 2 * qPoch (2 * m - 1) * qPoch (m + 1)) := by
    have hm1 : qPoch m = qPoch (m - 1) * (1 - X ^ m) := by
      have hme : m = (m - 1) + 1 := by omega
      nth_rw 1 [hme]; rw [poch_end, ← hme]
    have hs1 : qPoch (m - 1) = qPoch 2 * pochShift 3 (m - 3) := by
      have := qPoch_add 2 (m - 3)
      rw [show 2 + (m - 3) = m - 1 by omega] at this
      exact this
    have hs2 : qPoch (3 * m + 1) = qPoch (2 * m - 1) * pochShift (2 * m) (m + 2) := by
      have := qPoch_add (2 * m - 1) (m + 2)
      rw [show 2 * m - 1 + (m + 2) = 3 * m + 1 by omega,
          show 2 * m - 1 + 1 = 2 * m by omega] at this
      exact this
    have hf := qFactor (show 2 ≤ m + 1 by omega)
    rw [show m + 1 - 2 = m - 1 by omega] at hf
    have hc1 := pochShift_mul_invPochShift (r := r) (a := 3) (n := m - 3) (by omega)
    have hc2 := pochShift_mul_invPochShift (r := r) (a := 2 * m) (n := m + 2) (by omega)
    have hc := modEq_mul hc1 hc2
    have hmul := modEq_mul_left
      (qbinom m 1 * (1 - X ^ m) ^ 2 * qPoch (2 * m - 1) * qPoch (m + 1)) hc
    simp only [mul_one] at hmul
    convert hmul using 1
    rw [hs2, hm1]
    nth_rw 2 [hs1]
    calc
      qPoch (2 * m - 1) * pochShift (2 * m) (m + 2) *
        (qPoch (m - 1) * (1 - X ^ m) * (qPoch 2 * pochShift 3 (m - 3) * (1 - X ^ m) *
        (qbinom m 1 * qbinom (m + 1) 2 * invPochShift r 3 (m - 3) *
        invPochShift r (2 * m) (m + 2))))
          = qbinom m 1 * (1 - X ^ m) ^ 2 * qPoch (2 * m - 1) *
              (qbinom (m + 1) 2 * (qPoch 2 * qPoch (m - 1))) *
              ((pochShift 3 (m - 3) * invPochShift r 3 (m - 3)) *
               (pochShift (2 * m) (m + 2) * invPochShift r (2 * m) (m + 2))) := by ring
      _ = _ := by rw [hf]
  exact modEq_trans hL (modEq_symm hR)

private theorem case_1_1 (r : ℕ) : 0 ≤ (Hsum 1 1 r).coeff r := by
  let P : ℤ[X] := (1 + X + 2 * X ^ 2) * invPochShift r 3 2
  have hP : Pos P := by
    apply pos_mul _ (pos_invPochShift r 3 2)
    exact pos_add (pos_add pos_one (by simpa using pos_x 1))
      (pos_mul (pos_C_nat 2) (pos_x 2))
  apply coeff_nonneg_of_modEq_pos _ hP
  apply modEq_cancel_qPoch (N := 4)
  have hL : ModEq r (qPoch 4 * Hsum 1 1 r)
      ((1 - X ^ 3) * (1 - X ^ 4) - X ^ 3 * (1 - X ^ 2) ^ 2) := by
    unfold Hsum
    rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
    have hqb10 : qbinom 1 0 = 1 := rfl
    have hqb11 : qbinom 1 1 = 1 := OMA.R_mo_85863_R1.diag 1
    have hqP0 : qPoch 0 = 1 := by simp [qPoch]
    have htail1 : qbinom (1 + 1) 1 * qPoch 1 = 1 - X ^ 2 := by
      rw [q_cancel]; simp
    have hch0 : (0 : ℕ).choose 2 = 0 := rfl
    have hch1 : (1 : ℕ).choose 2 = 0 := rfl
    rw [hqb10, hqb11, hqP0, htail1, hch0, hch1]
    simp only [pow_zero, pow_one, Nat.reduceMul, Nat.reduceAdd, one_mul, mul_one, one_pow]
    have hq2 := modEq_qbinom_invPoch r 2
    have hq4 := modEq_qbinom_invPoch r 4
    have h1 := modEq_mul_left (qPoch 4) (modEq_add hq2
      (modEq_mul_left ((-1 : ℤ[X]) * X ^ 3 * (1 - X ^ 2) ^ 2) hq4))
    refine modEq_trans h1 ?_
    rw [mul_add]
    have hq4s : qPoch 4 = qPoch 2 * pochShift 3 2 := qPoch_add 2 2
    have hps : pochShift 3 2 = (1 - X ^ 3) * (1 - X ^ 4) := by
      simp [pochShift, prod_range_succ]
    have ht1 : ModEq r (qPoch 4 * invPoch r 2) ((1 - X ^ 3) * (1 - X ^ 4)) := by
      rw [hq4s, hps]
      have := modEq_mul_left ((1 - X ^ 3) * (1 - X ^ 4)) (qPoch_mul_invPoch r 2)
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have ht2 : ModEq r
        (qPoch 4 * ((-1 : ℤ[X]) * X ^ 3 * (1 - X ^ 2) ^ 2 * invPoch r 4))
        (-(X ^ 3 * (1 - X ^ 2) ^ 2)) := by
      have := modEq_mul_left ((-1 : ℤ[X]) * X ^ 3 * (1 - X ^ 2) ^ 2)
        (qPoch_mul_invPoch r 4)
      have halg : (-1 : ℤ[X]) * X ^ 3 * (1 - X ^ 2) ^ 2 * 1 =
          -(X ^ 3 * (1 - X ^ 2) ^ 2) := by ring
      rw [halg] at this
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    simpa [sub_eq_add_neg] using modEq_add ht1 ht2
  have hR : ModEq r (qPoch 4 * P)
      ((1 - X ^ 3) * (1 - X ^ 4) - X ^ 3 * (1 - X ^ 2) ^ 2) := by
    have hq4s : qPoch 4 = qPoch 2 * pochShift 3 2 := qPoch_add 2 2
    have hq2e : qPoch 2 = (1 - X) * (1 - X ^ 2) := by
      rw [poch_end, poch_end]; simp [qPoch]
    dsimp only [P]
    rw [hq4s]
    have hc := modEq_mul_left (qPoch 2 * (1 + X + 2 * X ^ 2))
      (pochShift_mul_invPochShift (r := r) (a := 3) (n := 2) (by omega))
    have halg : qPoch 2 * (1 + X + 2 * X ^ 2) * 1 =
        (1 - X ^ 3) * (1 - X ^ 4) - X ^ 3 * (1 - X ^ 2) ^ 2 := by
      rw [hq2e]; ring
    rw [halg] at hc
    simpa [mul_comm, mul_left_comm, mul_assoc] using hc
  exact modEq_trans hL (modEq_symm hR)

private theorem case_2_2 (r : ℕ) : 0 ≤ (Hsum 2 2 r).coeff r := by
  let Q : ℤ[X] := 1 + X + 2 * X ^ 2 + 3 * X ^ 3 + 5 * X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6 +
    4 * X ^ 7 + 5 * X ^ 8 + 3 * X ^ 9 + 2 * X ^ 10
  let P : ℤ[X] := Q * invPochShift r 5 4 + X ^ 6 * invPochShift r 6 3
  have hQ : Pos Q := by
    dsimp only [Q]
    refine pos_add (pos_add (pos_add (pos_add (pos_add (pos_add (pos_add (pos_add
      (pos_add (pos_add pos_one (by simpa using pos_x 1))
        (pos_mul (pos_C_nat 2) (pos_x 2)))
        (pos_mul (pos_C_nat 3) (pos_x 3)))
        (pos_mul (pos_C_nat 5) (pos_x 4)))
        (pos_mul (pos_C_nat 4) (pos_x 5)))
        (pos_mul (pos_C_nat 4) (pos_x 6)))
        (pos_mul (pos_C_nat 4) (pos_x 7)))
        (pos_mul (pos_C_nat 5) (pos_x 8)))
        (pos_mul (pos_C_nat 3) (pos_x 9)))
        (pos_mul (pos_C_nat 2) (pos_x 10))
  have hP : Pos P :=
    pos_add (pos_mul hQ (pos_invPochShift r 5 4)) (pos_mul (pos_x 6) (pos_invPochShift r 6 3))
  apply coeff_nonneg_of_modEq_pos _ hP
  apply modEq_cancel_qPoch (N := 8)
  have hq4e : qPoch 4 = (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) := by
    rw [poch_end, poch_end, poch_end, poch_end]; simp [qPoch]
  have hps54 : pochShift 5 4 = (1 - X ^ 5) * (1 - X ^ 6) * (1 - X ^ 7) * (1 - X ^ 8) := by
    simp [pochShift, prod_range_succ]
  have hps72 : pochShift 7 2 = (1 - X ^ 7) * (1 - X ^ 8) := by
    simp [pochShift, prod_range_succ]
  have hL : ModEq r (qPoch 8 * Hsum 2 2 r)
      ((1 - X ^ 5) * (1 - X ^ 6) * (1 - X ^ 7) * (1 - X ^ 8) -
        X ^ 5 * (1 + X) * (1 - X ^ 3) ^ 2 * ((1 - X ^ 7) * (1 - X ^ 8)) +
        X ^ 13 * ((1 - X ^ 3) * (1 - X ^ 4)) ^ 2) := by
    unfold Hsum
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
    have hqb20 : qbinom 2 0 = 1 := rfl
    have hqb21 : qbinom 2 1 = 1 + X := by simp [qbinom]
    have hqb22 : qbinom 2 2 = 1 := OMA.R_mo_85863_R1.diag 2
    have hqP0 : qPoch 0 = 1 := by simp [qPoch]
    have htail1 : qbinom (2 + 1) 1 * qPoch 1 = 1 - X ^ 3 := by
      rw [q_cancel]; simp
    have htail2 : qbinom (2 + 2) 2 * qPoch 2 = (1 - X ^ 4) * (1 - X ^ 3) := by
      rw [q_cancel]; simp [prod_range_succ]
    have hch0 : (0 : ℕ).choose 2 = 0 := rfl
    have hch1 : (1 : ℕ).choose 2 = 0 := rfl
    have hch2 : (2 : ℕ).choose 2 = 1 := rfl
    rw [hqb20, hqb21, hqb22, hqP0, htail1, htail2, hch0, hch1, hch2]
    simp only [pow_zero, pow_one, Nat.reduceMul, Nat.reduceAdd, one_mul, mul_one, one_pow]
    rw [mul_add, mul_add]
    have h0 : ModEq r (qPoch 8 * qbinom (4 + r) 4)
        ((1 - X ^ 5) * (1 - X ^ 6) * (1 - X ^ 7) * (1 - X ^ 8)) := by
      have h1 := modEq_mul_left (qPoch 8) (modEq_qbinom_invPoch r 4)
      refine modEq_trans h1 ?_
      rw [show (8 : ℕ) = 4 + 4 by rfl, qPoch_add, hps54]
      have := modEq_mul_left ((1 - X ^ 5) * (1 - X ^ 6) * (1 - X ^ 7) * (1 - X ^ 8))
        (qPoch_mul_invPoch r 4)
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have h1 : ModEq r (qPoch 8 * ((-1 : ℤ[X]) * X ^ 5 * (1 + X) * (1 - X ^ 3) ^ 2 *
          qbinom (6 + r) 6))
        (-(X ^ 5 * (1 + X) * (1 - X ^ 3) ^ 2 * ((1 - X ^ 7) * (1 - X ^ 8)))) := by
      have ha := modEq_mul_left
        (qPoch 8 * ((-1 : ℤ[X]) * X ^ 5 * (1 + X) * (1 - X ^ 3) ^ 2))
        (modEq_qbinom_invPoch r 6)
      refine modEq_trans (by simpa [mul_assoc] using ha) ?_
      rw [show (8 : ℕ) = 6 + 2 by rfl, qPoch_add, hps72]
      have := modEq_mul_left
        ((-1 : ℤ[X]) * X ^ 5 * (1 + X) * (1 - X ^ 3) ^ 2 * ((1 - X ^ 7) * (1 - X ^ 8)))
        (qPoch_mul_invPoch r 6)
      have halg : (-1 : ℤ[X]) * X ^ 5 * (1 + X) * (1 - X ^ 3) ^ 2 *
          ((1 - X ^ 7) * (1 - X ^ 8)) * 1 =
        -(X ^ 5 * (1 + X) * (1 - X ^ 3) ^ 2 * ((1 - X ^ 7) * (1 - X ^ 8))) := by ring
      rw [halg] at this
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have h2 : ModEq r (qPoch 8 * ((-1 : ℤ[X]) ^ 2 * X ^ 13 * ((1 - X ^ 4) * (1 - X ^ 3)) ^ 2 *
          qbinom (8 + r) 8))
        (X ^ 13 * ((1 - X ^ 3) * (1 - X ^ 4)) ^ 2) := by
      have ha := modEq_mul_left
        (qPoch 8 * ((-1 : ℤ[X]) ^ 2 * X ^ 13 * ((1 - X ^ 4) * (1 - X ^ 3)) ^ 2))
        (modEq_qbinom_invPoch r 8)
      refine modEq_trans (by simpa [mul_assoc] using ha) ?_
      have := modEq_mul_left
        ((-1 : ℤ[X]) ^ 2 * X ^ 13 * ((1 - X ^ 4) * (1 - X ^ 3)) ^ 2)
        (qPoch_mul_invPoch r 8)
      have halg : (-1 : ℤ[X]) ^ 2 * X ^ 13 * ((1 - X ^ 4) * (1 - X ^ 3)) ^ 2 * 1 =
          X ^ 13 * ((1 - X ^ 3) * (1 - X ^ 4)) ^ 2 := by ring
      rw [halg] at this
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    simpa [sub_eq_add_neg] using modEq_add (modEq_add h0 h1) h2
  have hR : ModEq r (qPoch 8 * P)
      ((1 - X ^ 5) * (1 - X ^ 6) * (1 - X ^ 7) * (1 - X ^ 8) -
        X ^ 5 * (1 + X) * (1 - X ^ 3) ^ 2 * ((1 - X ^ 7) * (1 - X ^ 8)) +
        X ^ 13 * ((1 - X ^ 3) * (1 - X ^ 4)) ^ 2) := by
    dsimp only [P]
    rw [mul_add]
    have ht1 : ModEq r (qPoch 8 * (Q * invPochShift r 5 4)) (qPoch 4 * Q) := by
      rw [show (8 : ℕ) = 4 + 4 by rfl, qPoch_add]
      have := modEq_mul_left (qPoch 4 * Q)
        (pochShift_mul_invPochShift (r := r) (a := 5) (n := 4) (by omega))
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have ht2 : ModEq r (qPoch 8 * (X ^ 6 * invPochShift r 6 3)) (qPoch 5 * X ^ 6) := by
      rw [show (8 : ℕ) = 5 + 3 by rfl, qPoch_add]
      have := modEq_mul_left (qPoch 5 * X ^ 6)
        (pochShift_mul_invPochShift (r := r) (a := 6) (n := 3) (by omega))
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    refine modEq_trans (modEq_add ht1 ht2) ?_
    have hq5e : qPoch 5 = qPoch 4 * (1 - X ^ 5) := poch_end 4
    have halg : qPoch 4 * Q + qPoch 5 * X ^ 6 =
        (1 - X ^ 5) * (1 - X ^ 6) * (1 - X ^ 7) * (1 - X ^ 8) -
          X ^ 5 * (1 + X) * (1 - X ^ 3) ^ 2 * ((1 - X ^ 7) * (1 - X ^ 8)) +
          X ^ 13 * ((1 - X ^ 3) * (1 - X ^ 4)) ^ 2 := by
      rw [hq5e, hq4e]
      dsimp only [Q]
      ring
    rw [halg]
    exact modEq_refl r _
  exact modEq_trans hL (modEq_symm hR)

theorem H1_proof : OMA.R_mo_85863_R1_H2_R1.H1 := by
  intro m k r hk hkm
  change 0 ≤ (Hsum m k r).coeff r
  by_cases h11 : m = 1 ∧ k = 1
  · rcases h11 with ⟨rfl, rfl⟩
    exact case_1_1 r
  by_cases h22 : m = 2 ∧ k = 2
  · rcases h22 with ⟨rfl, rfl⟩
    exact case_2_2 r
  have hm : 0 < m := by omega
  have hdec := Hsum_beta_decomp (r := r) hk hkm
  let T0 : ℤ[X] := invPoch r m * invPochShift r (m + k + 1) m
  let T1 (i : ℕ) : ℤ[X] :=
    if k - i ≤ m - 1 then
      X ^ ((i + 1) * (m + 1)) * (qbinom k (i + 1) * qbinom (m + k - 1 - i) (m - 1) *
        invPochShift r (k - i + 1) (m - 1 - (k - i)) *
        invPochShift r (m + 2 + 2 * i) (m + k - i))
    else
      X ^ (m + 1) * (qbinom m 1 * qbinom (m + 1) 2 *
        invPochShift r 3 (m - 3) * invPochShift r (2 * m) (m + 2))
  let T2 (i : ℕ) : ℤ[X] :=
    if i + 1 < m then
      X ^ ((i + 1) * (m + 1) + (m + i + 1)) * (qbinom (m + k - 1 - i) m * qbinom (m - i - 1) 1 *
        invPochShift r 2 i * invPochShift r (k + 1) (m - k) *
        invPochShift r (m + 2 + 2 * i) (m + k - i))
    else 0
  have hT0 : Pos T0 := pos_mul (pos_invPoch r m) (pos_invPochShift r (m + k + 1) m)
  have hT1 : ∀ i ∈ range k, Pos (T1 i) := by
    intro i _
    dsimp only [T1]
    split_ifs
    · exact pos_mul (pos_x _) (pos_mul (pos_mul (pos_mul (pos_q _ _) (pos_q _ _))
        (pos_invPochShift _ _ _)) (pos_invPochShift _ _ _))
    · exact pos_mul (pos_x _) (pos_mul (pos_mul (pos_mul (pos_q _ _) (pos_q _ _))
        (pos_invPochShift _ _ _)) (pos_invPochShift _ _ _))
  have hT2 : ∀ i ∈ range k, Pos (T2 i) := by
    intro i _
    dsimp only [T2]
    split_ifs
    · exact pos_mul (pos_x _) (pos_mul (pos_mul (pos_mul (pos_mul (pos_q _ _) (pos_q _ _))
        (pos_invPochShift _ _ _)) (pos_invPochShift _ _ _)) (pos_invPochShift _ _ _))
    · exact pos_zero
  have hPos : Pos (T0 + ∑ i ∈ range k, (T1 i + T2 i)) :=
    pos_add hT0 (pos_sum _ _ fun i hi => pos_add (hT1 i hi) (hT2 i hi))
  apply coeff_nonneg_of_modEq_pos _ hPos
  refine modEq_trans hdec (modEq_add (piece0_pos hm) (modEq_sum _ _ _ fun i hi => ?_))
  have hi' := mem_range.mp hi
  have hsplit :
      X ^ ((i + 1) * (m + 1)) * qbinom k (i + 1) *
          ((1 - X ^ m) ^ 2 + X ^ (m + i + 1) * (1 - X ^ (m - i - 1))) *
          beta1 r (m + k - 1 - i) (m + 1 + 2 * i) * invPoch r m ^ 2 =
      X ^ ((i + 1) * (m + 1)) * (qbinom k (i + 1) * (1 - X ^ m) ^ 2 *
          beta1 r (m + k - 1 - i) (m + 1 + 2 * i) * invPoch r m ^ 2) +
      X ^ ((i + 1) * (m + 1) + (m + i + 1)) * (qbinom k (i + 1) * (1 - X ^ (m - i - 1)) *
          beta1 r (m + k - 1 - i) (m + 1 + 2 * i) * invPoch r m ^ 2) := by
    rw [pow_add]; ring
  rw [hsplit]
  apply modEq_add
  · dsimp only [T1]
    split_ifs with hki
    · exact modEq_mul_left _ (piece1a_pos hkm hi' hki)
    · have hi0 : i = 0 := by omega
      have hkm_eq : k = m := by omega
      have hm3 : 3 ≤ m := by omega
      subst hi0
      rw [hkm_eq]
      simpa only [zero_add, one_mul, mul_zero, add_zero, show m + m - 1 - 0 = 2 * m - 1 by omega]
        using modEq_mul_left (X ^ (m + 1)) (piece1b_pos (r := r) hm3)
  · dsimp only [T2]
    split_ifs with him
    · exact modEq_mul_left _ (piece2_pos hk hkm hi' him)
    · have hzero : m - i - 1 = 0 := by omega
      rw [hzero]
      simp only [pow_zero, sub_self, mul_zero, zero_mul]
      exact modEq_refl r 0

end OMA.P_mo_85863_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_85863_R1_H2_R1.H1 :=
  OMA.P_mo_85863_R1_H2_R1_H1.H1_proof
