/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RoundMarking
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.OrbifoldReduction

/-! # The normalized spherical-end conclusions from ambient curvature on a normal chart

The hypotheses concern the ambient soliton metric in an arbitrary normal chart.
The selected chart has a single round marking, curvature-scale bounds, the leading
scalar asymptotic, and cubic sublevel volume growth. For the regular exterior of
an orbifold the potential exhausts the underlying orbifold.
-/

noncomputable section
open Filter Manifold Set
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "L∞" => comap (norm : V → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M] [T3Space M]
  [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The normalized smooth spherical-end conclusion, including the angular derivatives
in one chart and the volume of entire potential sublevels. -/
def sphericalEndOfCylindricalCurvature (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    (hf : Tendsto f (cocompact M) atTop) (hc : C.ScaledCurvatureEstimates)
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 (1 / 3 : ℝ))) :
    {D : NormalEndChart g f // IntrinsicSphericalEndEstimates D} := by
  let h := C.exists_round_marking_of_cylindrical_curvature hs hc hlap hric
  refine ⟨h.choose, ?_⟩
  obtain ⟨ψ,_,_,hround,hR,hRm⟩ := h.choose_spec
  exact IntrinsicSphericalEndEstimates.of_intrinsic_limits h.choose hf hround hR hRm

end BryantBlueprint.NormalEndChart

namespace BryantOrbifold.SmoothExterior
universe u
variable {X : Type u} [TopologicalSpace X] [SecondCountableTopology X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type u} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T3Space N] [SigmaCompactSpace N]
local notation "L∞" => comap (norm : V → ℝ) atTop

/-- The normalized orbifold spherical-end conclusion uses the given exterior, with
a single new angular marking. Its potential can have an inner end on the exterior. -/
def sphericalEndOfCylindricalCurvature (E : SmoothExterior g f N)
    (C : NormalEndChart E.metric E.potential) (hs : SolitonEquations g f)
    (hf : Tendsto f (cocompact X) atTop) (hc : C.ScaledCurvatureEstimates)
    (hlap : Tendsto (fun x => ΔG E.metric ⟨metricScalarAt E.metric, metricScalar_smooth E.metric⟩
      (C.chart x) / metricScalarAt E.metric (C.chart x) ^ 2) L∞ (𝓝 0))
    (hric : Tendsto (fun x => normSq0S E.metric (C.chart x) 2 (metricRicciAt E.metric (C.chart x)) /
      metricScalarAt E.metric (C.chart x) ^ 2) L∞ (𝓝 (1 / 3 : ℝ))) : SphericalExterior g f := by
  let h := C.exists_round_marking_of_cylindrical_curvature (E.soliton hs) hc hlap hric
  refine { Space := N, exterior := E, chart := h.choose, estimates := ?_ }
  obtain ⟨ψ,_,_,hround,hR,hRm⟩ := h.choose_spec
  exact E.estimates_of_intrinsic_limits h.choose hf hround hR hRm

end BryantOrbifold.SmoothExterior
