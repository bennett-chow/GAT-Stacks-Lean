/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.HeatAdjoint

/-! The super-Ricci inequality follows from the actual Ricci-flow equation. -/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- An actual Ricci flow satisfies the super-Ricci inequality on every subset
of its regular time domain. No curvature sign is imposed. -/
theorem superRicci_of_isSolutionOn {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {U : Set ℝ} (hU : U ⊆ D.regular) :
    ∀ q ∈ U, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (S.base.metric q) y V V ≤
        deriv (fun r => (S.base.metric r).inner y V V) q := by
  intro q hq y V
  have hd := metricDerivAt S hS ⟨q, hU hq⟩ y V V
  change HasDerivAt (fun r => (S.base.metric r).inner y V V)
    (-2 * S.ricciAt q y (vec2 V V)) q at hd
  have he : deriv (fun r => (S.base.metric r).inner y V V) q =
      -2 * ricciTensor (S.base.metric q) y V V := by
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hd.deriv
  exact he.symm.le

end RicciFlow.Geometry.Flow
