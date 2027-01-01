/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldGenerator
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldTestEvolution

/-! # Short-time probability of every physical neighborhood of an orbifold pole -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Function
open DifferentialGeometry BryantBlueprint BryantBlueprint.SphericalEnd
open scoped NNReal ENNReal Topology Manifold ContDiff
universe u v
namespace BryantOrbifold
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

/-- A neighborhood of any steady orbifold pole has actual backward heat probability
at least `1-Cτ` at elapsed time `τ`. The same constant works for all terminal times. -/
theorem CylindricalModel.exists_shortTime_mass_bound (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (p : X) {U : Set X} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ C : ℝ≥0, ∀ (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)),
      1 - C * ((t : ℝ) - s) ≤ (backwardProbabilityIn e t p s : Measure X).real U := by
  obtain ⟨χ,hχ,hone,hK,hsub⟩ := A.exists_smooth_bump hU hp
  obtain ⟨C,hC⟩ := exists_abs_driftedHeatOperator_le g f χ hK
  refine ⟨C, ?_⟩
  intro t s
  let a : Iio (0 : ℝ) := ⟨s, (mem_Iio.mp s.2).trans (mem_Iio.mp t.2)⟩
  let μ := (backwardProbabilityIn e t p s : Measure X)
  have h := (abs_le.mp (H.abs_test_sub_initial_le he χ hχ C hC a t s.2 p)).1
  have hinit : χ p = 1 := hone.self_of_nhds
  have hi := integral_backwardProbabilityIn e t p s χ.continuous
  have hμ : (∫ y, χ y ∂μ) ≤ μ.real U := by
    have hm := integral_mono (χ.continuous.integrable_of_hasCompactSupport (μ := μ) hK)
      ((integrable_const (μ := μ) (1 : ℝ)).indicator hU.measurableSet)
      (fun y => show χ y ≤ U.indicator (fun _ => (1 : ℝ)) y from by
        by_cases hy : y ∈ U
        · simpa only [indicator_of_mem hy] using (hχ y).2
        · rw [indicator_of_notMem hy]
          exact le_of_eq (image_eq_zero_of_notMem_tsupport (fun h => hy (hsub h))))
    simpa only [integral_indicator_const _ hU.measurableSet, smul_eq_mul, mul_one] using hm
  change (∫ y, χ y ∂μ) = kernelEvolutionIn e a χ t p at hi
  rw [← hi, hinit] at h
  change 1 - C * ((t : ℝ) - a) ≤ μ.real U
  linarith only [h, hμ]

end BryantOrbifold
