/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceRound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.GramInduction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PolarTimeJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.RescaledCurvature

/-! # All Cartesian metric jets from geometric spherical-end estimates

In the fixed angular chart the normalized level metrics have bounded derivatives.
The normal evolution is an equation for their radial derivative. The covariant
curvature estimates and the Christoffel formula control its right hand side at the
preceding order. Inverting the radial speed uses one more derivative of the scalar.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The coordinate regularity needed for the six rotations follows from bounds on the
intrinsic curvature derivatives and on the pure angular derivatives of the level metric. -/
theorem polynomialGram_of_intrinsic (hs : PositiveSolitonChart g f)
    (hr : C.UniformRoundLimit) (ha : C.BoundedAngularMetricJets)
    (hcurv : C.IntrinsicCurvatureBounds)
    (hl : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ))) :
    PolynomialJetGrowth C.gram := by
  have hR := C.scalar_zero_of_leading hl
  have hi := PolynomialSize.inverseGram (G := C.gram) (m := 1)
    (by simpa only [pow_one] using hr.inverse_ellipticity C hR)
  change ∀ n, JetBoundAlong id n C.gram
  intro n
  induction n with
  | zero => exact C.gramJet_zero_of_angular ha hR
  | succ n ih =>
    obtain ⟨hRic, hS⟩ := C.curvature_jetBounds hcurv n ih hi
    exact C.gramJet_succ_of_evolution ha hS hR
      (C.timePartial_polarGram_bounds hs ih hRic (hS.mono (Nat.le_succ n)) hR)

end BryantBlueprint.NormalEndChart
