/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyPhysicalGauge

/-! # Canonical space-time and metric coordinates for the actual smooth singularity model -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))

/-- Physical canonical Ricci-flow coordinates on the original measured steady source.
Both the topology and the transition probabilities refer to the given source. -/
def physicalCanonicalCoordinates : (M × Iio (0 : ℝ)) ≃ₜ (P.flow.restrict hdom).SpaceTime := by
  let : ConnectedSpace M := H.connected
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  let : MetrizableSpace M := (e ⟨-1, by norm_num⟩).isEmbedding.metrizableSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hF := S.isHConcentrated_of_stationary_presentation hB hdom he exists_smooth_source_cutoff
  apply (steadyProductGauge g f H.complete H.steady).trans
  apply stationarySpacetimeHomeomorph he exists_smooth_source_cutoff
    (MetricFlow.IsHConcentrated.restrict P.flow hF hdom)
  intro φ hφ hK hn
  exact H.exists_initial_test_time_bound he ⟨φ, hφ⟩ hK hn

theorem physicalCanonicalCoordinates_apply (q : M × Iio (0 : ℝ)) :
    letI := H.connected
    H.physicalCanonicalCoordinates hB hdom e he q =
      ⟨q.2, e q.2 (canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady q.2 q.1)⟩ := by
  rfl

include he in
/-- Each physical canonical chart slice is globally distance preserving. -/
theorem physicalCanonicalCoordinates_edist (t : Iio (0 : ℝ)) (x y : M) :
    letI := H.connected
    let Φ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady (t : ℝ)
    edist (e t (Φ x)) (e t (Φ y)) =
      riemannianEDistOf (canonicalMetricFamily g (-f) 0 H.complete H.steady t) x y := by
  let := H.connected
  dsimp only
  rw [he.distance, steady_canonical_metric_pullback, riemannianEDistOf_pullbackMetricCross]

end BryantBlueprint.SmoothCylindricalModel
