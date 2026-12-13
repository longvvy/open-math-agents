import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R1

-- Credit: @longvvy

/-! Medium-prime `(2/3)^(2s-1)` digit-box sieve and dyadic harmonic block bound on `(2^s, 2^(2s)]`. -/

private lemma mod_div_pow_eq {p x j m : ℕ} (hp : 0 < p) (hjm : j < m) :
    ((x % p ^ m) / p ^ j) % p = (x / p ^ j) % p := by
  have hsplit : p ^ m = p ^ j * (p * p ^ (m - j - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hdiv : x = x % p ^ m + p ^ j * (p * (p ^ (m - j - 1) * (x / p ^ m))) := by
    calc x = x % p ^ m + p ^ m * (x / p ^ m) := (Nat.mod_add_div x (p ^ m)).symm
      _ = x % p ^ m + (p ^ j * (p * p ^ (m - j - 1))) * (x / p ^ m) := by rw [hsplit]
      _ = x % p ^ m + p ^ j * (p * (p ^ (m - j - 1) * (x / p ^ m))) := by ring
  conv_rhs => rw [hdiv]
  rw [Nat.add_mul_div_left _ _ (pow_pos hp j), Nat.add_mul_mod_self_left]

private lemma eq_of_digits_eq {p m x y : ℕ} (hp : 0 < p) (hx : x < p ^ m) (hy : y < p ^ m)
    (hdig : ∀ j < m, (x / p ^ j) % p = (y / p ^ j) % p) : x = y := by
  induction m generalizing x y with
  | zero =>
    simp only [pow_zero] at hx hy
    omega
  | succ m ih =>
    have h0 : x % p = y % p := by simpa using hdig 0 (Nat.zero_lt_succ m)
    have hx' : x / p < p ^ m := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [← pow_succ])
    have hy' : y / p < p ^ m := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [← pow_succ])
    have hdiv : x / p = y / p := by
      apply ih hx' hy'
      intro j hj
      have hj' := hdig (j + 1) (Nat.succ_lt_succ hj)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hj'
    rw [← Nat.div_add_mod x p, ← Nat.div_add_mod y p, hdiv, h0]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R1.H1 := by
  classical
  intro k M
  by_cases hM0 : M = 0
  · subst M
    exact ⟨0, fun s T _ _ => by simp⟩
  have hM : 0 < M := Nat.pos_of_ne_zero hM0
  refine ⟨max (M + 10) (500 * (k + 1) + 10), fun s T hs hT => ?_⟩
  have hsM : M + 10 ≤ s := le_trans (le_max_left _ _) hs
  have hsk : 500 * (k + 1) + 10 ≤ s := le_trans (le_max_right _ _) hs
  have hs10 : 10 ≤ s := by omega
  have h2s_gt_s : s < 2 ^ s := Nat.lt_two_pow_self
  have hM_lt_2s : M < 2 ^ s := by omega
  have h2s_pos : 0 < 2 ^ s := pow_pos (by decide) s
  let m := 2 * s - 1
  have hm1 : m + 1 = 2 * s := by omega
  let P := (Finset.Ioc (2 ^ s) ((2 ^ s) ^ 2)).filter Nat.Prime
  let R := (Finset.range M).filter (fun r => M ≤ r + (k + 1))
  have hR_card : R.card ≤ k + 1 := by
    have hinj : Set.InjOn (fun r => M - 1 - r) (R : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ h
      dsimp only at h
      have h₁ := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h₂ := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      omega
    have hmem : ∀ r ∈ R, M - 1 - r ∈ Finset.range (k + 1) := by
      intro r hr
      obtain ⟨hrM, hrk⟩ := Finset.mem_filter.mp hr
      have := Finset.mem_range.mp hrM
      exact Finset.mem_range.mpr (by omega)
    simpa using Finset.card_le_card_of_injOn (fun r => M - 1 - r) hmem hinj
  let middle_p := fun p : ℕ => (Finset.range (M * T)).filter fun x =>
    M ≤ x % M + (k + 1) ∧ ∃ q : ℕ, x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  have hsub : ((Finset.range (M * T)).filter fun x =>
      M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧ p ≤ (2 ^ s) ^ 2 ∧
        x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j) ⊆ P.biUnion middle_p := by
    intro x hx
    obtain ⟨hxR, hxM, p, q, hp, hlo, hhi, hxq, hdig⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hp⟩,
        Finset.mem_filter.mpr ⟨hxR, hxM, q, hxq, hdig⟩⟩
  have hcard_sum : ((Finset.range (M * T)).filter fun x =>
      M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧ p ≤ (2 ^ s) ^ 2 ∧
        x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j).card ≤
      ∑ p ∈ P, (middle_p p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ p ∈ P, 3 ^ m * (middle_p p).card ≤
      (k + 1) * 2 ^ m * (T / p + (2 ^ (2 * s)) ^ m) := by
    intro p hpP
    have hp_mem := Finset.mem_filter.mp hpP
    have hp_lo : 2 ^ s < p := (Finset.mem_Ioc.mp hp_mem.1).1
    have hp_hi : p ≤ (2 ^ s) ^ 2 := (Finset.mem_Ioc.mp hp_mem.1).2
    have hp : p.Prime := hp_mem.2
    have hp3 : 3 ≤ p := by
      have : 4 ≤ 2 ^ s := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hhalf_pos : 0 < (p + 1) / 2 := by omega
    let B_p := (Finset.range (p ^ m)).filter fun y =>
      ∀ j < m, 2 * ((y / p ^ j) % p) < p
    have hBp_card : B_p.card ≤ ((p + 1) / 2) ^ m := by
      let G : ℕ → Fin m → Fin ((p + 1) / 2) := fun y j =>
        if hy : y ∈ B_p then
          ⟨(y / p ^ j.val) % p, by
            have := (Finset.mem_filter.mp hy).2 j.val j.isLt
            omega⟩
        else ⟨0, hhalf_pos⟩
      have hG_mem : ∀ y ∈ B_p, G y ∈ (Finset.univ : Finset (Fin m → Fin ((p + 1) / 2))) :=
        fun _ _ => Finset.mem_univ _
      have hG_inj : Set.InjOn G (B_p : Set ℕ) := by
        intro y₁ hy₁ y₂ hy₂ heq
        apply eq_of_digits_eq hp.pos (Finset.mem_range.mp (Finset.mem_filter.mp hy₁).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hy₂).1)
        intro j hj
        have hy₁' : y₁ ∈ B_p := Finset.mem_coe.mp hy₁
        have hy₂' : y₂ ∈ B_p := Finset.mem_coe.mp hy₂
        have hfj := congrArg (fun f => (f ⟨j, hj⟩).val) heq
        dsimp only [G] at hfj
        rw [dif_pos hy₁', dif_pos hy₂'] at hfj
        exact hfj
      simpa using Finset.card_le_card_of_injOn G hG_mem hG_inj
    let φ : ℕ → (ℕ × ℕ) × ℕ := fun x =>
      ((x % M, (x / p) % p ^ m), ((x / p) / p ^ m) / M)
    have hφ_mem : ∀ x ∈ middle_p p,
        φ x ∈ (R ×ˢ B_p) ×ˢ Finset.range (T / p ^ (m + 1) + 1) := by
      intro x hx
      obtain ⟨hxMT, hxM, q, rfl, hdig⟩ := Finset.mem_filter.mp hx
      have hxq : p * q / p = q := Nat.mul_div_cancel_left q hp.pos
      have hr_mem : (p * q) % M ∈ R :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM), hxM⟩
      have hq_mem : (p * q / p) % p ^ m ∈ B_p := by
        rw [hxq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_⟩
        intro j hj
        rw [mod_div_pow_eq hp.pos hj]
        have hstep := hdig (j + 1)
        have hsplit : p ^ j * ((q / p ^ j) % p) ≤ q % p ^ (j + 1) := by
          rw [pow_succ, Nat.mod_mul]
          exact Nat.le_add_left _ _
        have hmul : 2 * (p ^ j * ((q / p ^ j) % p)) < p ^ j * p := by
          rw [← pow_succ]
          exact (Nat.mul_le_mul_left 2 hsplit).trans_lt hstep
        have hmul' : p ^ j * (2 * ((q / p ^ j) % p)) < p ^ j * p := by
          nlinarith only [hmul]
        exact Nat.lt_of_mul_lt_mul_left hmul'
      have hb_mem : (p * q / p / p ^ m) / M ∈ Finset.range (T / p ^ (m + 1) + 1) := by
        rw [hxq]
        refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
        apply (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr
        have hxlt : p * q < M * T := Finset.mem_range.mp hxMT
        have h1 : (q / p ^ m) * p ^ (m + 1) ≤ p * q := by
          calc (q / p ^ m) * p ^ (m + 1) = p * (p ^ m * (q / p ^ m)) := by
                rw [pow_succ']; ring
            _ ≤ p * q := Nat.mul_le_mul_left p (Nat.mul_div_le q (p ^ m))
        have h2 : M * (((q / p ^ m) / M) * p ^ (m + 1)) ≤ (q / p ^ m) * p ^ (m + 1) := by
          calc M * (((q / p ^ m) / M) * p ^ (m + 1))
              = (M * ((q / p ^ m) / M)) * p ^ (m + 1) := by ring
            _ ≤ (q / p ^ m) * p ^ (m + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_div_le (q / p ^ m) M)
        have hltM : M * (((q / p ^ m) / M) * p ^ (m + 1)) < M * T :=
          (h2.trans h1).trans_lt hxlt
        exact (Nat.lt_of_mul_lt_mul_left hltM).le
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hr_mem, hq_mem⟩, hb_mem⟩
    have hφ_inj : Set.InjOn φ (middle_p p : Set ℕ) := by
      have aux : ∀ x y : ℕ, x ∈ middle_p p → y ∈ middle_p p → x ≤ y → φ x = φ y → x = y := by
        intro x y hx hy hxy hφ
        obtain ⟨_, _, qx, rfl, _⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, _, qy, rfl, _⟩ := Finset.mem_filter.mp hy
        have hqx : p * qx / p = qx := Nat.mul_div_cancel_left qx hp.pos
        have hqy : p * qy / p = qy := Nat.mul_div_cancel_left qy hp.pos
        have hmodM : (p * qx) % M = (p * qy) % M := congrArg (fun z => z.1.1) hφ
        have hmodp : qx % p ^ m = qy % p ^ m := by
          simpa [φ, hqx, hqy] using congrArg (fun z => z.1.2) hφ
        have hdivM : (qx / p ^ m) / M = (qy / p ^ m) / M := by
          simpa [φ, hqx, hqy] using congrArg Prod.snd hφ
        have hqxy : qx ≤ qy := Nat.le_of_mul_le_mul_left hxy hp.pos
        have hqdiv_le : qx / p ^ m ≤ qy / p ^ m := Nat.div_le_div_right hqxy
        have hdiff_y : p * qy - p * qx = p ^ (m + 1) * (qy / p ^ m - qx / p ^ m) := by
          have hdx : qx = qx % p ^ m + p ^ m * (qx / p ^ m) := (Nat.mod_add_div qx (p ^ m)).symm
          have hdy : qy = qy % p ^ m + p ^ m * (qy / p ^ m) := (Nat.mod_add_div qy (p ^ m)).symm
          have hq_sub : qy - qx = p ^ m * (qy / p ^ m - qx / p ^ m) := by
            rw [Nat.mul_sub_left_distrib]
            omega
          rw [pow_succ', ← Nat.mul_sub_left_distrib, hq_sub]
          ring
        have hMdvd : M ∣ p * qy - p * qx := (Nat.modEq_iff_dvd' hxy).mp hmodM
        rw [hdiff_y] at hMdvd
        have hM_lt_p : M < p := by omega
        have hcop : Nat.Coprime M (p ^ (m + 1)) :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM hM_lt_p)).symm.pow_right _
        have hMdvd_diff : M ∣ qy / p ^ m - qx / p ^ m := hcop.dvd_of_dvd_mul_left hMdvd
        have hltM : qy / p ^ m - qx / p ^ m < M := by
          have h1 := Nat.div_add_mod (qx / p ^ m) M
          have h2 := Nat.div_add_mod (qy / p ^ m) M
          have hm1 := Nat.mod_lt (qx / p ^ m) hM
          have hm2 := Nat.mod_lt (qy / p ^ m) hM
          rw [hdivM] at h1
          omega
        have hdiff0 : qy / p ^ m - qx / p ^ m = 0 := Nat.eq_zero_of_dvd_of_lt hMdvd_diff hltM
        have hqdiv_eq : qx / p ^ m = qy / p ^ m := by omega
        have hqeq : qx = qy := by
          rw [← Nat.mod_add_div qx (p ^ m), hmodp, hqdiv_eq, Nat.mod_add_div]
        rw [hqeq]
      intro x hx y hy hφ
      rcases le_total x y with hxy | hyx
      · exact aux x y hx hy hxy hφ
      · exact (aux y x hy hx hyx hφ.symm).symm
    have hmp_card : (middle_p p).card ≤ R.card * B_p.card * (T / p ^ (m + 1) + 1) := by
      have := Finset.card_le_card_of_injOn φ hφ_mem hφ_inj
      simpa [Finset.card_product, Nat.mul_assoc] using this
    have hmp_card2 : (middle_p p).card ≤ (k + 1) * ((p + 1) / 2) ^ m * (T / p ^ (m + 1) + 1) :=
      hmp_card.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hR_card hBp_card))
    have h3half : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
    have h3pow : 3 ^ m * ((p + 1) / 2) ^ m ≤ 2 ^ m * p ^ m := by
      calc 3 ^ m * ((p + 1) / 2) ^ m = (3 * ((p + 1) / 2)) ^ m := (Nat.mul_pow _ _ _).symm
        _ ≤ (2 * p) ^ m := Nat.pow_le_pow_left h3half m
        _ = 2 ^ m * p ^ m := Nat.mul_pow 2 p m
    have hdiv_le : p ^ m * (T / p ^ (m + 1)) ≤ T / p := by
      apply (Nat.le_div_iff_mul_le hp.pos).mpr
      calc (p ^ m * (T / p ^ (m + 1))) * p = p ^ (m + 1) * (T / p ^ (m + 1)) := by
            rw [pow_succ]; ring
        _ ≤ T := Nat.mul_div_le T (p ^ (m + 1))
    have hpm_hi : p ^ m ≤ (2 ^ (2 * s)) ^ m := by
      have : p ≤ 2 ^ (2 * s) := by simpa [← pow_mul, Nat.mul_comm] using hp_hi
      exact Nat.pow_le_pow_left this m
    calc 3 ^ m * (middle_p p).card
        ≤ 3 ^ m * ((k + 1) * ((p + 1) / 2) ^ m * (T / p ^ (m + 1) + 1)) :=
          Nat.mul_le_mul_left _ hmp_card2
      _ = (k + 1) * (3 ^ m * ((p + 1) / 2) ^ m) * (T / p ^ (m + 1) + 1) := by ring
      _ ≤ (k + 1) * (2 ^ m * p ^ m) * (T / p ^ (m + 1) + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3pow)
      _ = (k + 1) * 2 ^ m * (p ^ m * (T / p ^ (m + 1)) + p ^ m) := by ring
      _ ≤ (k + 1) * 2 ^ m * (T / p + (2 ^ (2 * s)) ^ m) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hdiv_le hpm_hi)
  have hsum_div : ∑ p ∈ P, T / p ≤ s * T := by
    have hP_sub : P ⊆ (Finset.Ico s (2 * s)).biUnion (fun j => Finset.Ioc (2 ^ j) (2 ^ (j + 1))) := by
      intro p hpP
      have hIoc := (Finset.mem_filter.mp hpP).1
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
      have hhi' : p ≤ 2 ^ (2 * s) := by simpa [← pow_mul, Nat.mul_comm] using hhi
      have hp1 : 2 ^ s ≤ p - 1 := by omega
      have hpm1_lt : p - 1 < 2 ^ (2 * s) := by omega
      let j := Nat.log 2 (p - 1)
      have hj_lo : s ≤ j := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hp1
      have hj_hi : j < 2 * s := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hpm1_lt
      have hpow_lo : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
      have hpow_hi : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) (p - 1)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj_lo, hj_hi⟩,
        Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Ico s (2 * s) : Set ℕ)
        (fun j => Finset.Ioc (2 ^ j) (2 ^ (j + 1))) := by
      intro i _ j _ hij
      change Disjoint (Finset.Ioc (2 ^ i) (2 ^ (i + 1))) (Finset.Ioc (2 ^ j) (2 ^ (j + 1)))
      rw [Finset.disjoint_left]
      intro x hxi hxj
      obtain ⟨hilo, hihi⟩ := Finset.mem_Ioc.mp hxi
      obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ioc.mp hxj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hlt
        omega
      · have hle : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hlt
        omega
    calc ∑ p ∈ P, T / p
        ≤ ∑ p ∈ (Finset.Ico s (2 * s)).biUnion (fun j => Finset.Ioc (2 ^ j) (2 ^ (j + 1))), T / p :=
          Finset.sum_le_sum_of_subset hP_sub
      _ = ∑ j ∈ Finset.Ico s (2 * s), ∑ p ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), T / p :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ j ∈ Finset.Ico s (2 * s), T := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc ∑ p ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), T / p
              ≤ ∑ _p ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), (T / 2 ^ j) := by
                refine Finset.sum_le_sum fun p hp => ?_
                exact Nat.div_le_div_left (Finset.mem_Ioc.mp hp).1.le (pow_pos (by decide) j)
            _ = (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).card * (T / 2 ^ j) := by simp
            _ = 2 ^ j * (T / 2 ^ j) := by
                rw [Nat.card_Ioc, pow_succ]
                congr 1
                omega
            _ ≤ T := Nat.mul_div_le T (2 ^ j)
      _ = s * T := by
          simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
          congr 1
          omega
  have hP_card : P.card ≤ 2 ^ (2 * s) := by
    have hsubIoc : P ⊆ Finset.Ioc 0 (2 ^ (2 * s)) := by
      intro p hpP
      have hIoc := (Finset.mem_filter.mp hpP).1
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
      have hhi' : p ≤ 2 ^ (2 * s) := by simpa [← pow_mul, Nat.mul_comm] using hhi
      exact Finset.mem_Ioc.mpr ⟨by omega, hhi'⟩
    exact (Finset.card_le_card hsubIoc).trans (by simp)
  have hpow_T : P.card * (2 ^ (2 * s)) ^ m ≤ T / 2 ^ s := by
    apply (Nat.le_div_iff_mul_le h2s_pos).mpr
    calc P.card * (2 ^ (2 * s)) ^ m * 2 ^ s
        ≤ 2 ^ (2 * s) * (2 ^ (2 * s)) ^ m * 2 ^ s :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hP_card)
      _ = (2 ^ (2 * s)) ^ (m + 1) * 2 ^ s := by rw [pow_succ']
      _ = (2 ^ s) ^ (4 * s + 1) := by
          rw [hm1, show (2 ^ (2 * s)) ^ (2 * s) = (2 ^ s) ^ (4 * s) by
            rw [← pow_mul, ← pow_mul]; congr 1; ring]
          rw [pow_succ]
      _ ≤ T := hT
  have hmain_3m : 3 ^ m * (2 ^ s * ((Finset.range (M * T)).filter fun x =>
      M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧ p ≤ (2 ^ s) ^ 2 ∧
        x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j).card) ≤
      ((k + 1) * 2 ^ m * (2 ^ s * s + 1)) * T := by
    calc 3 ^ m * (2 ^ s * ((Finset.range (M * T)).filter fun x =>
        M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧ p ≤ (2 ^ s) ^ 2 ∧
          x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j).card)
        ≤ 2 ^ s * (3 ^ m * ∑ p ∈ P, (middle_p p).card) := by
          calc 3 ^ m * (2 ^ s * _) = 2 ^ s * (3 ^ m * _) := by ring
            _ ≤ 2 ^ s * (3 ^ m * ∑ p ∈ P, (middle_p p).card) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard_sum)
      _ = 2 ^ s * ∑ p ∈ P, 3 ^ m * (middle_p p).card := by rw [Finset.mul_sum]
      _ ≤ 2 ^ s * ∑ p ∈ P, (k + 1) * 2 ^ m * (T / p + (2 ^ (2 * s)) ^ m) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum hterm)
      _ = (k + 1) * 2 ^ m * (2 ^ s * (∑ p ∈ P, T / p) + 2 ^ s * (P.card * (2 ^ (2 * s)) ^ m)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ (k + 1) * 2 ^ m * (2 ^ s * (s * T) + 2 ^ s * (T / 2 ^ s)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hsum_div)
            (Nat.mul_le_mul_left _ hpow_T))
      _ ≤ (k + 1) * 2 ^ m * (2 ^ s * (s * T) + T) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_div_le T (2 ^ s)) _)
      _ = ((k + 1) * 2 ^ m * (2 ^ s * s + 1)) * T := by ring
  have hcoef : (k + 1) * 2 ^ m * (2 ^ s * s + 1) ≤ 3 ^ m := by
    have hbin : Nat.choose s 2 * 8 ^ (s - 2) ≤ 9 ^ s := by
      have hpow9 : 9 ^ s = ∑ j ∈ Finset.range (s + 1), 8 ^ j * Nat.choose s j := by
        simpa [show (8 : ℕ) + 1 = 9 by decide] using (add_pow (8 : ℕ) 1 s)
      have hmem : s - 2 ∈ Finset.range (s + 1) := Finset.mem_range.mpr (by omega)
      have hterm_le := Finset.single_le_sum (f := fun j => 8 ^ j * Nat.choose s j)
        (fun _ _ => Nat.zero_le _) hmem
      have hch : Nat.choose s (s - 2) = Nat.choose s 2 := Nat.choose_symm (by omega)
      rw [hpow9]
      simpa [hch, Nat.mul_comm] using hterm_le
    have h64 : Nat.choose s 2 * 8 ^ s ≤ 64 * 9 ^ s := by
      have h8 : 64 * 8 ^ (s - 2) = 8 ^ s := by
        rw [show (64 : ℕ) = 8 ^ 2 by decide, ← pow_add]
        congr 1
        omega
      calc Nat.choose s 2 * 8 ^ s = 64 * (Nat.choose s 2 * 8 ^ (s - 2)) := by rw [← h8]; ring
        _ ≤ 64 * 9 ^ s := Nat.mul_le_mul_left 64 hbin
    have hch2 : 2 * Nat.choose s 2 = s * (s - 1) := by
      rw [Nat.choose_two_right]
      have hd : 2 ∣ s * (s - 1) := Nat.even_mul_pred_self s |>.two_dvd
      exact Nat.mul_div_cancel' hd
    have hs_pred : s = (s - 1) + 1 := by omega
    have hlin : 384 * (k + 1) * (s + 1) ≤ s * (s - 1) := by
      let t := s - 1
      have hst : s = t + 1 := by omega
      have htk : 500 * (k + 1) + 9 ≤ t := by omega
      rw [hst]
      change 384 * (k + 1) * (t + 1 + 1) ≤ (t + 1) * t
      nlinarith
    have hlin2 : 192 * (k + 1) * (s + 1) ≤ Nat.choose s 2 := by nlinarith [hlin, hch2]
    have h8s : 3 * ((k + 1) * 2 ^ m * (2 ^ s * s + 1)) ≤ 3 * ((k + 1) * (s + 1) * 8 ^ s) := by
      have h2m : 2 ^ m ≤ 4 ^ s := by
        calc 2 ^ m ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 4 ^ s := by rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
      have h8eq : 4 ^ s * 2 ^ s = 8 ^ s := by rw [← Nat.mul_pow]
      have hss : 2 ^ s * s + 1 ≤ 2 ^ s * (s + 1) := by nlinarith
      calc 3 * ((k + 1) * 2 ^ m * (2 ^ s * s + 1))
          ≤ 3 * ((k + 1) * 4 ^ s * (2 ^ s * (s + 1))) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2m) hss)
        _ = 3 * ((k + 1) * (s + 1) * (4 ^ s * 2 ^ s)) := by ring
        _ = 3 * ((k + 1) * (s + 1) * 8 ^ s) := by rw [h8eq]
    have h9eq : 3 ^ (m + 1) = 9 ^ s := by rw [hm1, pow_mul, show (3 : ℕ) ^ 2 = 9 by decide]
    have h64_3 : 64 * (3 * ((k + 1) * 2 ^ m * (2 ^ s * s + 1))) ≤ 64 * (3 * 3 ^ m) := by
      calc 64 * (3 * ((k + 1) * 2 ^ m * (2 ^ s * s + 1)))
          ≤ 64 * (3 * ((k + 1) * (s + 1) * 8 ^ s)) := Nat.mul_le_mul_left 64 h8s
        _ = (192 * (k + 1) * (s + 1)) * 8 ^ s := by ring
        _ ≤ Nat.choose s 2 * 8 ^ s := Nat.mul_le_mul_right _ hlin2
        _ ≤ 64 * 9 ^ s := h64
        _ = 64 * 3 ^ (m + 1) := by rw [h9eq]
        _ = 64 * (3 * 3 ^ m) := by rw [pow_succ']
    omega
  have hfinal_3m : 3 ^ m * (2 ^ s * ((Finset.range (M * T)).filter fun x =>
      M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧ p ≤ (2 ^ s) ^ 2 ∧
        x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j).card) ≤ 3 ^ m * T :=
    hmain_3m.trans (Nat.mul_le_mul_right T hcoef)
  have hfinal_2s := Nat.le_of_mul_le_mul_left hfinal_3m (pow_pos (by decide) m)
  exact (Nat.le_div_iff_mul_le h2s_pos).mpr (by simpa [Nat.mul_comm] using hfinal_2s)
