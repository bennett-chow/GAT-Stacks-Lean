/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Actual power moments on compact reference cylinders -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every nonnegative real power of a jointly continuous scalar field on a
compact original cylinder is integrable there. Its product-measure moment equals
the actual iterated time-space integral, including the original time faces. -/
theorem compact_cylinder_power_integral
    (q : SmoothRiemannianMetric I M) {a b p : ℝ} (hab : a ≤ b) (hp : 0 ≤ p)
    {K : Set M} (hK : IsCompact K) {u : ℝ → M → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K)) :
    IntegrableOn (fun z : ℝ × M => u z.1 z.2 ^ p) (Icc a b ×ˢ K)
      (volume.prod (riemannianVolumeMeasure I M q)) ∧
    (∫ z in Icc a b ×ˢ K, u z.1 z.2 ^ p ∂volume.prod (riemannianVolumeMeasure I M q)) =
      (∫ t in a..b, ∫ x in K, u t x ^ p ∂riemannianVolumeMeasure I M q) := by
  let μ := riemannianVolumeMeasure I M q
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hcont : ContinuousOn (fun z : ℝ × M => u z.1 z.2 ^ p) (Icc a b ×ˢ K) :=
    hu.rpow_const (fun _ _ => Or.inr hp)
  have hi : IntegrableOn (fun z : ℝ × M => u z.1 z.2 ^ p) (Icc a b ×ˢ K)
      (volume.prod μ) := hcont.integrableOn_compact (isCompact_Icc.prod hK)
  refine ⟨hi, ?_⟩
  have hi' : Integrable (fun z : ℝ × M => u z.1 z.2 ^ p)
      ((volume.restrict (Icc a b)).prod (μ.restrict K)) := by
    rwa [Measure.prod_restrict]
  have he := integral_prod (fun z : ℝ × M => u z.1 z.2 ^ p) hi'
  rw [Measure.prod_restrict] at he
  change (∫ z in Icc a b ×ˢ K, u z.1 z.2 ^ p ∂volume.prod μ) = _
  rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

end RicciFlow.Analysis.Parabolic
