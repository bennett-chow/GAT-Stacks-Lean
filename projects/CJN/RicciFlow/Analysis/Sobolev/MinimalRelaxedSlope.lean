/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeRecovery

/-!
# The canonical norm-minimal relaxed slope

Finite Cheeger energy has a unique energy-attaining slope in the actual closed
relaxed-slope relation. Choose that canonical L2 class, prove nonnegativity and
minimal L2 norm, and characterize the finite-energy domain by its existence.
Pointwise comparison with every relaxed slope and locality remain separate.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The unique norm-minimal relaxed slope of an actual finite-energy L2 class. -/
def minimalRelaxedSlope {μ : Measure X} (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) : Lp ℝ 2 μ :=
  (exists_relaxedSlope_energy_eq u hu).choose

theorem minimalRelaxedSlope_spec {μ : Measure X} (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) :
    IsRelaxedSlope μ u (minimalRelaxedSlope u hu) ∧
      cheegerEnergy μ u = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖minimalRelaxedSlope u hu‖ ^ 2) :=
  (exists_relaxedSlope_energy_eq u hu).choose_spec

theorem minimalRelaxedSlope_nonneg {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) : 0 ≤ minimalRelaxedSlope u hu :=
  (minimalRelaxedSlope_spec u hu).1.nonneg

theorem minimalRelaxedSlope_norm_le {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) {G : Lp ℝ 2 μ} (hG : IsRelaxedSlope μ u G) :
    ‖minimalRelaxedSlope u hu‖ ≤ ‖G‖ := by
  have he := (minimalRelaxedSlope_spec u hu).2
  have h := hG.cheegerEnergy_le
  rw [he] at h
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (sq_nonneg _)] at ht
  nlinarith [norm_nonneg (minimalRelaxedSlope u hu), norm_nonneg G]

theorem minimalRelaxedSlope_eq_iff {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (G : Lp ℝ 2 μ) :
    G = minimalRelaxedSlope u hu ↔ IsRelaxedSlope μ u G ∧
      cheegerEnergy μ u = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖G‖ ^ 2) := by
  constructor
  · rintro rfl
    exact minimalRelaxedSlope_spec u hu
  · rintro ⟨hG, he⟩
    exact hG.eq_of_energy_eq (minimalRelaxedSlope_spec u hu).1 he
      (minimalRelaxedSlope_spec u hu).2

theorem cheegerEnergy_ne_top_iff_exists_relaxedSlope {μ : Measure X} (u : Lp ℝ 2 μ) :
    cheegerEnergy μ u ≠ ∞ ↔ ∃ G, IsRelaxedSlope μ u G := by
  constructor
  · intro hu
    exact ⟨minimalRelaxedSlope u hu, (minimalRelaxedSlope_spec u hu).1⟩
  · rintro ⟨G, hG⟩
    exact hG.cheegerEnergy_ne_top
end MeasureTheory
