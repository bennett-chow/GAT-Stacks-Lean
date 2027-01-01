/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted verification of the zero-dimensional incoming limit.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit

/-! # Smooth convergence of the constant metric on a point -/

open Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

/-- The metric and every chart derivative are constant in time.
The rate constant on each compact chart set is zero. -/
theorem point_limit {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [Subsingleton F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ) :
    nativeDiscPointLimit (fun _ => h) h T := by
  refine ⟨fun _ _ _ => tendsto_const_nhds, ?_⟩
  intro x r H Q
  constructor
  · intro k
    constructor
    · apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
      intro U hU
      exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hU
    intro V _ _ σ _
    refine ⟨0, le_rfl, ?_⟩
    intro t _ z _
    simp [H, Q]
  intro V _ _ σ _
  refine ⟨0, le_rfl, ?_⟩
  intro t _ z _
  simp [H, Q]

end MMPCheck
