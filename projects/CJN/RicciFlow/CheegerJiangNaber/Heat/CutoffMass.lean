/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.KernelIntegration
import RicciFlow.MeasureTheory.Integral.CutoffMass

/-! The mass defect of a cutoff applied to the actual positive heat kernel. -/

noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A strictly positive heat density preserves exactly the positive-measure sets. -/
theorem PositiveHeatKernel.kernelMeasure_pos_iff (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x : M) (s : Set M) :
    0 < kernelMeasure g K.density t x s ↔
      0 < riemannianVolumeMeasure I M g s := by
  have hpos : {y | ENNReal.ofReal (K.density t x y) ≠ 0} = univ := by
    ext y
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.mpr (K.positive t ht x y)).ne'
  rw [pos_iff_ne_zero, pos_iff_ne_zero, kernelMeasure]
  apply not_congr
  simpa only [hpos, univ_inter] using
    (withDensity_apply_eq_zero (μ := riemannianVolumeMeasure I M g) (s := s)
      (K.measurable_density ht x).ennreal_ofReal)

/-- Cutting off a positive heat distribution loses mass whenever the cutoff is
below one on a set of positive Riemannian volume. -/
theorem PositiveHeatKernel.integral_cutoff_square_lt_one (K : PositiveHeatKernel g)
    {t : ℝ} (ht : 0 < t) (x : M) {φ : M → ℝ} (hφ : Continuous φ)
    (h0 : ∀ y, 0 ≤ φ y) (h1 : ∀ y, φ y ≤ 1)
    (hdefect : 0 < riemannianVolumeMeasure I M g {y | φ y < 1}) :
    (∫ y, φ y ^ 2 * K.density t x y ∂riemannianVolumeMeasure I M g) < 1 := by
  let := K.isProbabilityMeasure ht x
  rw [← K.integral_kernelMeasure ht x]
  exact MeasureTheory.integral_cutoff_square_lt_one
    hφ.aestronglyMeasurable h0 h1 ((K.kernelMeasure_pos_iff ht x _).mpr hdefect)

end CheegerJiangNaber
