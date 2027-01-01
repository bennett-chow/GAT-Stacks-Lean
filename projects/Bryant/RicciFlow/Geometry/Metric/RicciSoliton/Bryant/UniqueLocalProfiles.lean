/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Reconstruction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.ProfileUniqueness

/-! # Actual local steady profiles with uniqueness of the positive germ

The existence witness is constructed from the scalar initial parameters.
Uniqueness compares arbitrary original locally smooth positive-side competitors.
-/
noncomputable section
open Set
open scoped ContDiff
open DifferentialGeometry.Geometry
namespace BryantProfile

/-- Every radial derivative and potential anchor determine an actual local smooth
profile pair whose nonnegative half-germ is unique among original steady profiles. -/
theorem exists_unique_local_profiles (k b : ℝ) :
    ∃ (d : ℝ) (_ : 0 < d) (A B : ℝ → ℝ),
      ContDiffOn ℝ ∞ A (Ioo (-d) d) ∧ ContDiffOn ℝ ∞ B (Ioo (-d) d) ∧
      A 0 = 1 ∧ B 0 = b ∧ HasDerivAt A k 0 ∧ HasDerivAt B (6 * k) 0 ∧
      (∀ s ∈ Icc (-d) d, 1 / 2 ≤ A s) ∧
      (∀ s ∈ Ioo (-d) d,
        radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0) ∧
      (∀ (e : ℝ) (C D : ℝ → ℝ), 0 < e →
        ContDiffOn ℝ ∞ C (Ioo (-e) e) → ContDiffOn ℝ ∞ D (Ioo (-e) e) →
        C 0 = 1 → deriv C 0 = k → D 0 = b →
        (∀ s ∈ Ioo (0 : ℝ) e,
          radialSteadyRadialResidual C D s = 0 ∧ radialSteadyTangentialResidual C D s = 0) →
        ∃ r : ℝ, 0 < r ∧ r < d ∧ r < e ∧ EqOn A C (Icc 0 r) ∧ EqOn B D (Icc 0 r)) := by
  obtain ⟨d, hd, A, B, hA, hB, hA0, hB0, hAd, hBd, hpos, heq⟩ := exists_local_profiles k b
  refine ⟨d, hd, A, B, hA, hB, hA0, hB0, hAd, hBd, hpos, heq, ?_⟩
  intro e C D he hC hD hC0 hCk hD0 hCD
  apply exists_eqOn_profiles k b hd he hA hB hC hD hA0 hC0 hAd.deriv hCk hB0 hD0
    _ hCD
  intro s hs
  exact heq s ⟨by linarith [hs.1], hs.2⟩

/-- The scalar-one tip normalization has an actual smooth profile witness and
uniqueness on a positive closed interval for every original local competitor. -/
theorem exists_normalized_unique_local_profiles :
    ∃ (d : ℝ) (_ : 0 < d) (A B : ℝ → ℝ),
      ContDiffOn ℝ ∞ A (Ioo (-d) d) ∧ ContDiffOn ℝ ∞ B (Ioo (-d) d) ∧
      A 0 = 1 ∧ B 0 = 0 ∧ HasDerivAt A (-1 / 36) 0 ∧ HasDerivAt B (-1 / 6) 0 ∧
      (∀ s ∈ Icc (-d) d, 1 / 2 ≤ A s) ∧
      (∀ s ∈ Ioo (-d) d,
        radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0) ∧
      (∀ (e : ℝ) (C D : ℝ → ℝ), 0 < e →
        ContDiffOn ℝ ∞ C (Ioo (-e) e) → ContDiffOn ℝ ∞ D (Ioo (-e) e) →
        C 0 = 1 → deriv C 0 = -1 / 36 → D 0 = 0 →
        (∀ s ∈ Ioo (0 : ℝ) e,
          radialSteadyRadialResidual C D s = 0 ∧ radialSteadyTangentialResidual C D s = 0) →
        ∃ r : ℝ, 0 < r ∧ r < d ∧ r < e ∧ EqOn A C (Icc 0 r) ∧ EqOn B D (Icc 0 r)) := by
  convert exists_unique_local_profiles (-1 / 36) 0 using 1
  norm_num

end BryantProfile
