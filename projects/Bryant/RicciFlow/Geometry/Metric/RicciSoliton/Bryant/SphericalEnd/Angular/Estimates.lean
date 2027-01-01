/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.FixedMarking
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.MarkingChange
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Volume.LevelBounds

/-! # The spherical-end estimate fields from intrinsic geometric data -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => Metric.sphere (0 : V) 1
local notation "∞₄" => comap (norm : V → ℝ) atTop
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The change of angular marking preserves the leading scalar limit and all
curvature-scale bounds already proved in the original flow coordinates. -/
theorem change_marking_curvature [T2Space M] (C D : NormalEndChart g f) {ψ : S → S}
    (hmap : ∀ s > C.start, D.levelSphereMap s = C.levelSphereMap s ∘ ψ)
    (hR : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) ∞₄ (𝓝 (3 / 2 : ℝ)))
    (hRm : C.ScaledCurvatureEstimates) :
    Tendsto (fun x => ‖x‖ * metricScalarAt g (D.chart x)) ∞₄ (𝓝 (3 / 2 : ℝ)) ∧
      D.ScaledCurvatureEstimates := by
  refine ⟨fun U hU => ?_, fun k => ?_⟩
  · exact C.eventually_of_levelSphereMap hmap
      (Q := fun r p => r * metricScalarAt g p ∈ U) (hR hU)
  · obtain ⟨K, hK, hb⟩ := hRm k
    exact ⟨K, hK, C.eventually_of_levelSphereMap hmap (Q := fun r p =>
      DifferentialGeometry.Tensor0SBundle.normSq0S g p (4 + k)
        (DifferentialGeometry.CheegerGromovCompactness.iterCov g 4 (metricRm04 g) k p) ≤
        K / r ^ (2 + k)) hb⟩

end BryantBlueprint.NormalEndChart

namespace BryantBlueprint.IntrinsicSphericalEndEstimates
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Smooth convergence of the fixed marked level metrics, the leading scalar limit
and the curvature scale estimates give all the target fields on a smooth soliton. -/
theorem of_intrinsic_limits (C : NormalEndChart g f) (hf : Tendsto f (cocompact M) atTop)
    (h : C.IntrinsicRoundLimit)
    (hR : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : V → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    (hRm : C.ScaledCurvatureEstimates) : IntrinsicSphericalEndEstimates C :=
  ⟨SphericalLevelBounds.of_limits C hf (h.uniformRound C) hR,
    h.boundedAngularMetricJets C, hRm⟩

end BryantBlueprint.IntrinsicSphericalEndEstimates

namespace BryantOrbifold.SmoothExterior
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T3Space N] [SigmaCompactSpace N] (E : SmoothExterior g f N)

/-- On an orbifold exterior the same intrinsic limits give all the estimate fields
using exhaustion on the underlying orbifold. -/
theorem estimates_of_intrinsic_limits (C : NormalEndChart E.metric E.potential)
    (hf : Tendsto f (cocompact X) atTop) (h : C.IntrinsicRoundLimit)
    (hR : Tendsto (fun x => ‖x‖ * metricScalarAt E.metric (C.chart x))
      (comap (norm : V → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    (hRm : C.ScaledCurvatureEstimates) : IntrinsicSphericalEndEstimates C :=
  ⟨E.sphericalLevelBounds_of_limits C hf (h.uniformRound C) hR,
    h.boundedAngularMetricJets C, hRm⟩

end BryantOrbifold.SmoothExterior
