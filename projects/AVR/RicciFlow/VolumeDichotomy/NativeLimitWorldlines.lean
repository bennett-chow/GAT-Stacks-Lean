/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.InitialRegularityDischarge
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.VolumeDichotomy.RegularLimitWorldlines
import RicciFlow.VolumeDichotomy.ClosedStrongLimitLine

/-! # Native spacetime chart compatibility and survival on an ancient pole limit -/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {hh : 0 ≤ h} {H : ℝ≥0}
  {P : ∀ n, MetricFlowPair.{u} (closedPoleSlab n h hh).carrier}

/-- Time independence of the regular transitions on the actual restricted
flow follows from its native concentration and local initial heat regularity. -/
theorem AncientPoleLimit.compatible_charts (X : AncientPoleLimit hh H P)
    (φ ψ : X.strictPast.RegularChart) : φ.toRegularPartChart.Compatible ψ.toRegularPartChart := by
  have hconc : X.strictPast.IsHConcentrated H :=
    IsHConcentrated.restrict X.limit.flow (X.bounds _ Subset.rfl).concentrated _
  exact RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
    (transitionsTimeIndependent_of_isHConcentrated RicciFlow.Analysis.Heat.localInitialRegularity
      hconc) φ ψ

/-- An actual four-dimensional regular intrinsic ancient limit with
nonnegative curvature has forward-surviving worldlines at all interior times. -/
theorem AncientPoleLimit.survives_forward (X : AncientPoleLimit hh H P)
    (hint : X.strictPast.IsIntrinsic)
    (hreg : ∀ (t : Iio h) (y : X.strictPast.Slice t), X.strictPast.HasLocalDimension ⟨t, y⟩ 4)
    (hcone : ∀ (φ : X.strictPast.RegularChart) (s : ℝ), s ∈ φ.openTimes → ∀ y : φ.Carrier,
      metricAlgebraicCurvatureTensorAt (φ.metric s) y ∈ algebraicCurvatureOperatorNonnegativeCone)
    {a b : ℝ} (ha : a < h) (hb : b < h) (hab : a ≤ b) (x : SliceManifold X.strictPast a 4) :
    let hIn : (Iio h).Nontrivial :=
      ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩
    b ∈ (X.strictPast.regularPartSpacetime ordConnected_Iio hIn X.compatible_charts).survivalTimes
      (x : X.strictPast.regularPart) := by
  apply forward_survival_of_regular_intrinsic_limit X.strictPast X.compatible_charts hint _ hreg
    hcone ha hb hab x
  intro t
  exact X.limit.nonempty_slice ⟨t,X.allTimes.ge (le_of_lt (show (t : ℝ) < h from t.2))⟩

end RicciFlow.VolumeDichotomy
