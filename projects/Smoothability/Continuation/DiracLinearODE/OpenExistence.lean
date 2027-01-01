import Continuation.DiracLinearODE.CompactExistence

/-! # Existence for a continuous linear ODE on an open interval

Compact-interval solutions are glued by uniqueness along a nested exhaustion.
-/

noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff

namespace ODE

/-- A continuous family of bounded linear operators on a real Banach space has a
solution on the whole open interval with any prescribed value at an interior time. -/
theorem exists_linearODE_solution_on_Ioo
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {A : ℝ → (G →L[ℝ] G)} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hA : ContinuousOn A (Ioo a b)) (z₀ : G) :
    ∃ Z : ℝ → G, Z t₀ = z₀ ∧
      ∀ t ∈ Ioo a b, HasDerivAt Z (A t (Z t)) t := by
  classical
  have hh0a : a < t₀ := ht₀.1
  have hh0b : t₀ < b := ht₀.2
  let α : ℕ → ℝ := fun n => a + (t₀ - a) / ((n : ℝ) + 2)
  let β : ℕ → ℝ := fun n => b - (b - t₀) / ((n : ℝ) + 2)
  have hden : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := fun n => by positivity
  have hden_ge1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 2 := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hα_lt_a : ∀ n, a < α n := fun n => by
    change a < a + (t₀ - a) / ((n : ℝ) + 2)
    have h : 0 < (t₀ - a) / ((n : ℝ) + 2) := div_pos (by linarith) (hden n)
    linarith
  have hβ_lt_b : ∀ n, β n < b := fun n => by
    change b - (b - t₀) / ((n : ℝ) + 2) < b
    have h : 0 < (b - t₀) / ((n : ℝ) + 2) := div_pos (by linarith) (hden n)
    linarith
  have hα_le_h0 : ∀ n, α n ≤ t₀ := fun n => by
    change a + (t₀ - a) / ((n : ℝ) + 2) ≤ t₀
    have h : (t₀ - a) / ((n : ℝ) + 2) ≤ t₀ - a := by
      rw [div_le_iff₀ (hden n)]
      calc t₀ - a = (t₀ - a) * 1 := (mul_one _).symm
        _ ≤ (t₀ - a) * ((n : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left (hden_ge1 n) (by linarith)
    linarith
  have hh0_le_β : ∀ n, t₀ ≤ β n := fun n => by
    change t₀ ≤ b - (b - t₀) / ((n : ℝ) + 2)
    have h : (b - t₀) / ((n : ℝ) + 2) ≤ b - t₀ := by
      rw [div_le_iff₀ (hden n)]
      calc b - t₀ = (b - t₀) * 1 := (mul_one _).symm
        _ ≤ (b - t₀) * ((n : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left (hden_ge1 n) (by linarith)
    linarith
  have h_exists : ∀ n : ℕ, ∃ Z : ℝ → G, Z t₀ = z₀ ∧
      ∀ t ∈ Icc (α n) (β n), HasDerivWithinAt Z (A t (Z t)) (Icc (α n) (β n)) t :=
    fun n => exists_linearODE_solution_on_Icc_subset
      (hα_lt_a n) (hβ_lt_b n) (hα_le_h0 n) (hh0_le_β n) hA (z₀)
  choose Zn hZn_initial hZn_deriv using h_exists
  have hα_mono : ∀ k₁ k₂, k₁ ≤ k₂ → α k₂ ≤ α k₁ := by
    intro k₁ k₂ hk
    change a + (t₀ - a) / ((k₂ : ℝ) + 2) ≤ a + (t₀ - a) / ((k₁ : ℝ) + 2)
    have h_le : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) + 2 := by exact_mod_cast by linarith
    have hd2 : (t₀ - a) / ((k₂ : ℝ) + 2) ≤ (t₀ - a) / ((k₁ : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by linarith) (hden k₁) h_le
    linarith
  have hβ_mono : ∀ k₁ k₂, k₁ ≤ k₂ → β k₁ ≤ β k₂ := by
    intro k₁ k₂ hk
    change b - (b - t₀) / ((k₁ : ℝ) + 2) ≤ b - (b - t₀) / ((k₂ : ℝ) + 2)
    have h_le : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) + 2 := by exact_mod_cast by linarith
    have hd2 : (b - t₀) / ((k₂ : ℝ) + 2) ≤ (b - t₀) / ((k₁ : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by linarith) (hden k₁) h_le
    linarith
  have h_unique : ∀ n m : ℕ, ∀ s ∈ Ioo (α (min n m)) (β (min n m)),
      Zn n s = Zn m s := by
    intro n m s hs_min
    set N := min n m
    have hαn_le : α n ≤ α N := hα_mono N n (min_le_left _ _)
    have hαm_le : α m ≤ α N := hα_mono N m (min_le_right _ _)
    have hβn_ge : β N ≤ β n := hβ_mono N n (min_le_left _ _)
    have hβm_ge : β N ≤ β m := hβ_mono N m (min_le_right _ _)
    have h_subset_n : Ioo (α N) (β N) ⊆ Icc (α n) (β n) := fun u hu =>
      ⟨le_of_lt (lt_of_le_of_lt hαn_le hu.1), le_of_lt (lt_of_lt_of_le hu.2 hβn_ge)⟩
    have h_subset_m : Ioo (α N) (β N) ⊆ Icc (α m) (β m) := fun u hu =>
      ⟨le_of_lt (lt_of_le_of_lt hαm_le hu.1), le_of_lt (lt_of_lt_of_le hu.2 hβm_ge)⟩
    have h_h0_in_N : t₀ ∈ Ioo (α N) (β N) := by
      refine ⟨?_, ?_⟩
      · change a + (t₀ - a) / ((N : ℝ) + 2) < t₀
        have h_pos : 0 < (t₀ - a) / ((N : ℝ) + 2) :=
          div_pos (by linarith) (hden N)
        have h_lt : (t₀ - a) / ((N : ℝ) + 2) < t₀ - a := by
          have h_den_gt1 : (1 : ℝ) < (N : ℝ) + 2 := by
            have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith
          have h_h0a_pos : 0 < t₀ - a := by linarith
          calc (t₀ - a) / ((N : ℝ) + 2)
              < (t₀ - a) / 1 := by
                apply div_lt_div_of_pos_left h_h0a_pos (by norm_num) h_den_gt1
            _ = t₀ - a := by norm_num
        linarith
      · change t₀ < b - (b - t₀) / ((N : ℝ) + 2)
        have h_pos : 0 < (b - t₀) / ((N : ℝ) + 2) :=
          div_pos (by linarith) (hden N)
        have h_lt : (b - t₀) / ((N : ℝ) + 2) < b - t₀ := by
          have h_den_gt1 : (1 : ℝ) < (N : ℝ) + 2 := by
            have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith
          have h_bh0_pos : 0 < b - t₀ := by linarith
          calc (b - t₀) / ((N : ℝ) + 2)
              < (b - t₀) / 1 := by
                apply div_lt_div_of_pos_left h_bh0_pos (by norm_num) h_den_gt1
            _ = b - t₀ := by norm_num
        linarith
    have h_subN_to_Ioo : Ioo (α N) (β N) ⊆ Ioo a b := fun u hu =>
      ⟨lt_of_lt_of_le (hα_lt_a N) hu.1.le, lt_of_le_of_lt hu.2.le (hβ_lt_b N)⟩
    have hA_cont_N : ContinuousOn (A) (Ioo (α N) (β N)) :=
      hA.mono h_subN_to_Ioo
    have h_Zn_deriv_open : ∀ u ∈ Ioo (α N) (β N), HasDerivAt (Zn n) (A u (Zn n u)) u := by
      intro u hu
      have hd := hZn_deriv n u (h_subset_n hu)
      exact hd.hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hαn_le hu.1) (lt_of_lt_of_le hu.2 hβn_ge))
    have h_Zm_deriv_open : ∀ u ∈ Ioo (α N) (β N), HasDerivAt (Zn m) (A u (Zn m u)) u := by
      intro u hu
      have hd := hZn_deriv m u (h_subset_m hu)
      exact hd.hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hαm_le hu.1) (lt_of_lt_of_le hu.2 hβm_ge))
    have h_match : Zn n t₀ = Zn m t₀ := by rw [hZn_initial, hZn_initial]
    exact linearODE_unique_on_Ioo (A := A) h_h0_in_N hA_cont_N
      h_Zn_deriv_open h_Zm_deriv_open h_match hs_min
  have h_exhaust : ∀ t ∈ Ioo a b, ∃ n : ℕ, t ∈ Ioo (α n) (β n) := by
    intro t ht
    have hta : 0 < t - a := by linarith [ht.1]
    have htb : 0 < b - t := by linarith [ht.2]
    obtain ⟨N, hN⟩ :=
      exists_nat_gt (max ((t₀ - a) / (t - a)) ((b - t₀) / (b - t)))
    have hN1 : (t₀ - a) / (t - a) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hN2 : (b - t₀) / (b - t) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    refine ⟨N, ?_, ?_⟩
    · change a + (t₀ - a) / ((N : ℝ) + 2) < t
      have h_den : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have h_key : (t₀ - a) / ((N : ℝ) + 2) < t - a := by
        rw [div_lt_iff₀ h_den]
        have h_eq : (t₀ - a) = (t₀ - a) / (t - a) * (t - a) := by field_simp
        rw [h_eq]
        rw [mul_comm (t - a) ((N : ℝ) + 2)]
        calc (t₀ - a) / (t - a) * (t - a)
            < (N : ℝ) * (t - a) := mul_lt_mul_of_pos_right hN1 hta
          _ ≤ ((N : ℝ) + 2) * (t - a) :=
              mul_le_mul_of_nonneg_right (by linarith) hta.le
      linarith
    · change t < b - (b - t₀) / ((N : ℝ) + 2)
      have h_den : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have h_key : (b - t₀) / ((N : ℝ) + 2) < b - t := by
        rw [div_lt_iff₀ h_den]
        have h_eq : (b - t₀) = (b - t₀) / (b - t) * (b - t) := by field_simp
        rw [h_eq]
        rw [mul_comm (b - t) ((N : ℝ) + 2)]
        calc (b - t₀) / (b - t) * (b - t)
            < (N : ℝ) * (b - t) := mul_lt_mul_of_pos_right hN2 htb
          _ ≤ ((N : ℝ) + 2) * (b - t) :=
              mul_le_mul_of_nonneg_right (by linarith) htb.le
      linarith
  let Z : ℝ → G := fun t =>
    if h : ∃ n, t ∈ Ioo (α n) (β n) then Zn (Nat.find h) t else z₀
  refine ⟨Z, ?_, ?_⟩
  · have h_h0_mem : ∃ n, t₀ ∈ Ioo (α n) (β n) := by
      refine ⟨0, ?_, ?_⟩
      · change a + (t₀ - a) / ((0 : ℕ) + 2 : ℝ) < t₀
        have : 0 < (t₀ - a) / ((0 : ℕ) + 2 : ℝ) :=
          div_pos (by linarith) (by norm_num)
        linarith
      · change t₀ < b - (b - t₀) / ((0 : ℕ) + 2 : ℝ)
        have : 0 < (b - t₀) / ((0 : ℕ) + 2 : ℝ) :=
          div_pos (by linarith) (by norm_num)
        linarith
    change (if h : ∃ n, t₀ ∈ Ioo (α n) (β n) then Zn (Nat.find h) t₀ else z₀) = z₀
    rw [dite_eq_left h_h0_mem]
    exact hZn_initial _
  · intro t ht
    obtain ⟨N, hN⟩ := h_exhaust t ht
    have h_ex_t : ∃ n, t ∈ Ioo (α n) (β n) := ⟨N, hN⟩
    let N₀ := Nat.find h_ex_t
    have hN0_spec : t ∈ Ioo (α N₀) (β N₀) := Nat.find_spec h_ex_t
    have h_in_Icc : t ∈ Icc (α N₀) (β N₀) := ⟨hN0_spec.1.le, hN0_spec.2.le⟩
    have h_nhd : Icc (α N₀) (β N₀) ∈ 𝓝 t := Icc_mem_nhds hN0_spec.1 hN0_spec.2
    have hd_within := hZn_deriv N₀ t h_in_Icc
    have hd : HasDerivAt (Zn N₀) (A t (Zn N₀ t)) t := hd_within.hasDerivAt h_nhd
    have h_Z_eq_eventually : Z =ᶠ[𝓝 t] Zn N₀ := by
      have h_nhd_open : Ioo (α N₀) (β N₀) ∈ 𝓝 t := Ioo_mem_nhds hN0_spec.1 hN0_spec.2
      filter_upwards [h_nhd_open] with s hs
      have h_ex_s : ∃ n, s ∈ Ioo (α n) (β n) := ⟨N₀, hs⟩
      change (if h : ∃ n, s ∈ Ioo (α n) (β n) then Zn (Nat.find h) s else z₀) = Zn N₀ s
      rw [dite_eq_left h_ex_s]
      let M_s := Nat.find h_ex_s
      have hMs_spec : s ∈ Ioo (α M_s) (β M_s) := Nat.find_spec h_ex_s
      apply h_unique M_s N₀ s
      refine ⟨?_, ?_⟩
      · rcases le_total M_s N₀ with h | h
        · rw [min_eq_left h]; exact hMs_spec.1
        · rw [min_eq_right h]; exact hs.1
      · rcases le_total M_s N₀ with h | h
        · rw [min_eq_left h]; exact hMs_spec.2
        · rw [min_eq_right h]; exact hs.2
    have h_Z_t_eq : Z t = Zn N₀ t := h_Z_eq_eventually.eq_of_nhds
    rw [h_Z_t_eq]
    exact hd.congr_of_eventuallyEq h_Z_eq_eventually

end ODE
