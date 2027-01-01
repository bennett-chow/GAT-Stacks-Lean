/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison on the prescribed regular locus.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Congruence

/-! # The Ricci equation on the given manifold

A fixed change of coordinates can be undone before stating the equation.
The argument uses neither compactness nor a limit at an endpoint.
-/

noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace MMPCheck

variable {F V Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace V] [TopologicalSpace Z]
    [ChartedSpace F V] [ChartedSpace F Z] [IsManifold 𝓘(ℝ, F) ∞ V]
    [IsManifold 𝓘(ℝ, F) ∞ Z] [T2Space V] [T2Space Z]

local notation "II" => 𝓘(ℝ, F)

/-- Recover the solution on Z by pulling back along the inverse of b. -/
theorem given_ricci {I : RealTimeInterval} (b : V ≃ₘ⟮II, II⟯ Z)
    (gZ : ℝ → SmoothRiemannianMetric II Z)
    (hs : IsSolutionOn ({ base.metric := fun s => Diffeomorph.pullbackMetricCross (gZ s) b } :
      SolutionOn (I := II) (M := V) I)) :
    IsSolutionOn ({ base.metric := gZ } : SolutionOn (I := II) (M := Z) I) := by
  let g := fun s => Diffeomorph.pullbackMetricCross (gZ s) b
  let S : SolutionOn (I := II) (M := V) I := { base.metric := g }
  have hv := IsSolutionOn.pullback S hs b.symm
  refine IsSolutionOn.congr_metric (D := I)
    (g := fun s => Diffeomorph.pullbackMetricCross (g s) b.symm) (h := gZ) hv ?_
  intro s _
  simp only [g, Diffeomorph.pullbackMetricCross_trans, Diffeomorph.symm_trans_self,
    Diffeomorph.pullbackMetricCross_refl]

end MMPCheck
end
