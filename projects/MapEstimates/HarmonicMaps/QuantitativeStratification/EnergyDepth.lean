/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.BlowupSourceBudget
import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import HarmonicMaps.Analysis.Sobolev.RegularizedBaseline

/-!
# Finite energy depth from actual local covering gaps

Every edge
carries a genuine local energy gap, a retained query margin and a fine relative
radius; no cumulative parent decrement is assumed. Energy budgets are always
rederived from the original map. Existence of the local covering outputs remains
separate.

Source: Chow--Jiang--Naber, Chapter9, working v65,
`l:annular_decomp:cumulative_baseline_conditional`.
-/

open MeasureTheory Set Metric
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem baseline_image_bddAbove {Ω : Set E}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (p : E) (R : ℝ) :
    BddAbove ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R) := by
  refine ⟨‖(16 * R) ^ (2 - (d : ℝ))‖ *
    (∫ z in Ω, weakEnergyDensity hu z), ?_⟩
  rintro t ⟨z, _, rfl⟩
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
    norm_regularizedDirichletEnergy_le hu z (16 * R))

private theorem baseline_nonneg {Ω : Set E}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (p : E) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R) :=
  (regularizedDirichletEnergy_nonneg hu p (mul_pos (by norm_num) hR).le).trans
    (le_csSup (baseline_image_bddAbove hu p R) ⟨p, mem_ball_self hR, rfl⟩)

private theorem integral_energy_blowup_one {o : E}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)) :
    (∫ z in ball (0 : E) 20, weakEnergyDensity (fun j =>
      (hu j).compAddSmul o (by norm_num : (1 : ℝ) ≠ 0)) z) =
        ∫ z in ball o 20, weakEnergyDensity hu z := by
  simp_rw [weakEnergyDensity_compAddSmul]
  have hp : (fun z => o + (1 : ℝ) • z) ⁻¹' ball o 20 = ball (0 : E) 20 := by
    simpa only [smul_zero, add_zero, one_mul] using
      preimage_add_smul_ball o (0 : E) (by norm_num : (0 : ℝ) < 1) 20
  simp only [one_pow, one_mul]
  rw [← hp, integral_comp_add_smul volume (weakEnergyDensity hu) o (by norm_num)]
  simp only [one_pow, inv_one, abs_one, one_smul]

/-- Any finite path of genuine local E outputs has uniformly bounded depth.
The hypotheses are local gaps against the actual inner balls, not cumulative
parent gaps. Retaining intersection with the original unit ball supplies one
energy budget independently at every depth. The local covering construction
itself, and its geometric packing conclusions, are not asserted here. -/
theorem IsDomainStationary.energy_depth_le_of_original_source_local_gaps
    {o : E} {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)}
    (h : IsDomainStationary hu) {Λ : ℝ}
    (henergy : (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ)
    (hM : sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1) ≤ Λ)
    {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (N : ℕ)
    (p x : ℕ → E) (R r : ℕ → ℝ)
    (hp0 : p 0 = o) (hR0 : R 0 = 1)
    (hR : ∀ j ≤ N, 0 < R j)
    (hretain : ∀ j ≤ N, (ball (p j) (R j) ∩ ball o 1).Nonempty) :
    let B := max (Λ + 1) ((20 : ℝ) ^ ((d : ℝ) - 2) * Λ)
    let ξ := min ξ₀ 1
    let χ := min (1 / 64) (ξ / (2 * (4 * (16 : ℝ) ^ (1 - (d : ℝ)) * B + 1)))
    (∀ j < N, 0 < r j ∧ r j / R j ≤ χ ∧
      (ball (x j) (r j) ∩ ball (p j) (R j)).Nonempty ∧
      dist (p (j + 1)) (x j) + 17 * R (j + 1) ≤ 20 * r j ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * R (j + 1))) ''
        ball (p (j + 1)) (R (j + 1))) <
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * r j)) ''
        ball (x j) (r j)) - ξ₀) →
    (∀ (j : ℕ) (hj : j ≤ N),
      ball (p j) (20 * R j) ⊆ ball o 20 ∧
      (∫ z in ball (0 : E) 20, weakEnergyDensity (fun a =>
        (hu a).compAddSmul (p j) (hR j hj).ne') z) ≤ B ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * R j)) ''
        ball (p j) (R j)) ≤
      sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1) - j * ξ / 2) ∧
      (N : ℝ) ≤ 2 * Λ / ξ := by
  dsimp only
  let B := max (Λ + 1) ((20 : ℝ) ^ ((d : ℝ) - 2) * Λ)
  let ξ := min ξ₀ 1
  let χ := min (1 / 64) (ξ / (2 * (4 * (16 : ℝ) ^ (1 - (d : ℝ)) * B + 1)))
  intro hstep
  have hξ : 0 < ξ := lt_min hξ₀ (by norm_num)
  have hΛB : Λ ≤ B := (by linarith : Λ ≤ Λ + 1).trans (le_max_left _ _)
  have hradius : ∀ j ≤ N, R j ≤ 1 ∧ (0 < j → R j ≤ 1 / 32) := by
    intro j hj
    induction j with
    | zero => simp only [hR0]; norm_num
    | succ j ih =>
      have hjN : j < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj
      obtain ⟨hr, hsize, _, hquery, _⟩ := hstep j hjN
      have hr64 : r j ≤ R j / 64 := by
        have hh := (div_le_iff₀ (hR j hjN.le)).mp (hsize.trans (min_le_left _ _))
        linarith only [hh]
      have hs : R (j + 1) ≤ 2 * r j := by
        have hd := dist_nonneg (x := p (j + 1)) (y := x j)
        linarith only [hquery, hd, hr]
      have hprev := (ih hjN.le).1
      constructor
      · linarith only [hs, hr64, hprev]
      · intro _
        linarith only [hs, hr64, hprev]
  have horig (z : E) (hz : z ∈ ball o 1) :
      regularizedDirichletEnergy hu z 16 ≤ Λ := by
    have hb : BddAbove ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1) := by
      simpa only [mul_one] using baseline_image_bddAbove hu o 1
    exact (le_csSup hb ⟨z, hz, rfl⟩).trans hM
  have hbudgets (j : ℕ) (hj : j ≤ N) :
      ball (p j) (20 * R j) ⊆ ball o 20 ∧
      (∫ z in ball (0 : E) 20, weakEnergyDensity (fun a =>
        (hu a).compAddSmul (p j) (hR j hj).ne') z) ≤ B := by
    by_cases hz : j = 0
    · subst j
      constructor
      · simpa only [hp0, hR0, mul_one] using (Subset.rfl : ball o 20 ⊆ ball o 20)
      · simpa only [weakEnergyDensity_compAddSmul, hp0, hR0] using
          (integral_energy_blowup_one hu).le.trans (henergy.trans hΛB)
    · obtain ⟨hsource, _, hbound, _⟩ := h.original_source_budget_of_small_ball_meets
        henergy horig (hR j hj) ((hradius j hj).2 (Nat.pos_of_ne_zero hz)) (hretain j hj)
      exact ⟨hsource, hbound.trans (le_max_right _ _)⟩
  have hdecrement (j : ℕ) (hj : j < N) :
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * R (j + 1))) ''
        ball (p (j + 1)) (R (j + 1))) <
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * R j)) ''
        ball (p j) (R j)) - ξ / 2 := by
    obtain ⟨hr, hsize, hmeet, hquery, hgap⟩ := hstep j hj
    have hparent := hbudgets j hj.le
    exact (h.parent_baseline_gap_and_child_source measurableSet_ball (p j) (hR j hj.le)
      hparent.1 hparent.2 hr hsize hmeet (hR (j + 1) (Nat.succ_le_of_lt hj))
      hquery (min_le_left _ _) hgap).2.2.2.2
  have hdepth : ∀ j ≤ N,
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * R j)) ''
        ball (p j) (R j)) ≤
      sSup ((fun z => regularizedDirichletEnergy hu z 16) '' ball o 1) - j * ξ / 2 := by
    intro j hj
    induction j with
    | zero => simp only [hp0, hR0, mul_one, Nat.cast_zero, zero_mul, zero_div, sub_zero, le_refl]
    | succ j ih =>
      have hjN : j < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj
      have hprev := ih hjN.le
      have hdrop := hdecrement j hjN
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hprev, hdrop]
  refine ⟨fun j hj => ⟨(hbudgets j hj).1, (hbudgets j hj).2, hdepth j hj⟩, ?_⟩
  have hnonneg := baseline_nonneg hu (p N) (hR N le_rfl)
  have hlast := hdepth N le_rfl
  apply (le_div_iff₀ hξ).mpr
  nlinarith only [hnonneg, hlast, hM]

end DeGiorgi
