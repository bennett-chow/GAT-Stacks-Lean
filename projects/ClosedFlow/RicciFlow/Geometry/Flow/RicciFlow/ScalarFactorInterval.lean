/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ScalarFactor
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # Scalar polynomial positivity from actual interval geometry

The exact admitted slab supplies its analytic solution certificate. The
original metric and initial scalar bound are retained; no kernel is needed.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

/-- The sharp scalar Riccati lifespan forces the scalar-time parameter
strictly below half the dimension, including at the admitted terminal face. -/
theorem IsRicciFlowOn.scalar_time_lt_half_dimension
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hflow : IsRicciFlowOn g J) {s t Rmin : ℝ}
    (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) :
    Rmin * (t - s) < (Module.finrank ℝ E : ℝ) / 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : IsRicciFlowOn S.base.metric D.carrier := hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
  have hd := (scalar_lower_bound_slab S hS (fun _ h => h) (fun _ h => h)
    hR t ⟨hst.le, le_rfl⟩).1
  let n : ℝ := Module.finrank ℝ E
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  change 0 < 1 - (2 / n) * Rmin * (t - s) at hd
  have he : n * (1 - (2 / n) * Rmin * (t - s)) =
      n - 2 * Rmin * (t - s) := by field_simp
  have hp := mul_pos hn' hd
  rw [he] at hp
  change Rmin * (t - s) < n / 2
  linarith

/-- The polynomial scalar factor is positive on an admitted nondegenerate
window of an actual Ricci flow. Nonemptiness is needed for the scalar ODE
argument, but no connectedness, kernel or analytic solution premise is used. -/
theorem IsRicciFlowOn.scalar_polynomial_factor_pos
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hflow : IsRicciFlowOn g J) {s t Rmin : ℝ}
    (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) :
    0 < (Module.finrank ℝ E : ℝ) - Rmin * (t - s) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : IsRicciFlowOn S.base.metric D.carrier := hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
  exact DifferentialGeometry.PDE.RicciFlow.scalar_polynomial_factor_pos S hS
    (fun _ h => h) (fun _ h => h) hR t ⟨hst.le, le_rfl⟩

end RicciFlow.Geometry.Flow
