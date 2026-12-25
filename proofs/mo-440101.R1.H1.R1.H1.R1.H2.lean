import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @longvvy

private lemma exponent_dvd_of_le {G : Type} [Group G] {H K : Subgroup G}
    (hle : H ≤ K) : Monoid.exponent H ∣ Monoid.exponent K :=
  Monoid.exponent_dvd_of_monoidHom (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1_H1_R1.H2 := by
  intro G _ a hMax
  let generated : List G → Subgroup G := fun l => Subgroup.closure {x | x ∈ l}
  let r : List G → List G → Prop := fun new old =>
    ∃ x, new = x :: old ∧ x ^ Monoid.exponent (generated old) ≠ 1 ∧ a ∉ generated new
  change WellFounded r
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨?_⟩
  rintro ⟨f, hstep⟩
  have hmono : Monotone (fun n => generated (f n)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    obtain ⟨x, hx, _, _⟩ := hstep n
    rw [hx]
    exact Subgroup.closure_mono fun y hy => List.mem_cons_of_mem x hy
  let U : Subgroup G := ⨆ n : ℕ, generated (f n)
  have haU : a ∉ U := by
    intro ha
    obtain ⟨n, hn⟩ := (Subgroup.mem_iSup_of_directed hmono.directed_le).mp ha
    obtain ⟨_, _, _, ha'⟩ := hstep n
    exact ha' (hmono (Nat.le_succ n) hn)
  have hchain : ∀ c ⊆ {H : Subgroup G | a ∉ H}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub ∈ {H : Subgroup G | a ∉ H}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro ha
    have hne : c.Nonempty := ⟨y, hy⟩
    have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
    obtain ⟨H, hHc, haH⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp ha
    exact hc hHc haH
  obtain ⟨M, hUM, hMmax⟩ := zorn_le_nonempty₀ {H : Subgroup G | a ∉ H} hchain U haU
  have heM_ne : Monoid.exponent M ≠ 0 := hMax M hMmax
  have heM_pos : 0 < Monoid.exponent M := Nat.pos_of_ne_zero heM_ne
  have hdvd : ∀ n : ℕ, Monoid.exponent (generated (f n)) ∣ Monoid.exponent M := fun n =>
    exponent_dvd_of_le ((le_iSup (fun k => generated (f k)) n).trans hUM)
  have hpos : ∀ n : ℕ, 0 < Monoid.exponent (generated (f n)) := fun n =>
    Nat.pos_of_dvd_of_pos (hdvd n) heM_pos
  have hlt : ∀ n : ℕ, Monoid.exponent (generated (f n)) < Monoid.exponent (generated (f (n + 1))) := by
    intro n
    obtain ⟨x, hx, hpow, _⟩ := hstep n
    have hd1 : Monoid.exponent (generated (f n)) ∣ Monoid.exponent (generated (f (n + 1))) :=
      exponent_dvd_of_le (hmono (Nat.le_succ n))
    have hle1 : Monoid.exponent (generated (f n)) ≤ Monoid.exponent (generated (f (n + 1))) :=
      Nat.le_of_dvd (hpos (n + 1)) hd1
    refine lt_of_le_of_ne hle1 fun heq => hpow ?_
    have hxmem : x ∈ generated (f (n + 1)) := by
      rw [hx]
      exact Subgroup.subset_closure (List.mem_cons_self ..)
    have h1 : (⟨x, hxmem⟩ : generated (f (n + 1))) ^ Monoid.exponent (generated (f (n + 1))) = 1 :=
      Monoid.pow_exponent_eq_one (⟨x, hxmem⟩ : generated (f (n + 1)))
    rw [← heq] at h1
    exact congrArg Subtype.val h1
  have hgrow : ∀ n : ℕ, n < Monoid.exponent (generated (f n)) := by
    intro n
    induction n with
    | zero => exact hpos 0
    | succ n ih => exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ih) (hlt n)
  have hleM : Monoid.exponent (generated (f (Monoid.exponent M))) ≤ Monoid.exponent M :=
    Nat.le_of_dvd heM_pos (hdvd (Monoid.exponent M))
  exact (hgrow (Monoid.exponent M)).not_ge hleM
