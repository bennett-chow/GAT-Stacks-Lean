/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract

/-!
# The original volume rate depends only on the original closed slab

Agreement of actual metric families on the closed interval preserves the
canonical within-time volume rate, including its endpoint values.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original endpoint-safe volume rate is invariant under arbitrary
changes of the total metric family away from the original closed interval. -/
theorem volumeRateWithin_congr_metric
    {g g' : ℝ → SmoothRiemannianMetric I M} {a b t : ℝ}
    (he : EqOn g' g (Icc a b)) (ht : t ∈ Icc a b) (x : M) :
    volumeRateWithin g' a b t x = volumeRateWithin g a b t x := by
  unfold volumeRateWithin
  rw [he ht]
  congr 3
  funext i j
  exact derivWithin_congr (fun r hr => by rw [he hr]) (by rw [he ht])

end RicciFlow.Analysis.Heat.Evolving
