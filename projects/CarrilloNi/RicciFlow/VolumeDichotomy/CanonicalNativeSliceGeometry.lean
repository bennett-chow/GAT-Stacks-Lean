/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CanonicalProductCoordinateGeometry
import RicciFlow.VolumeDichotomy.SplitRegularSliceFactors
import RicciFlow.VolumeDichotomy.TangentGoodSliceRicci
import RicciFlow.VolumeDichotomy.TangentSliceTopology
import RicciFlow.VolumeDichotomy.WorldlineForwardSurvival

/-! # Actual complete native slices and their canonical Gaussian coordinate -/
noncomputable section
open Bundle Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The actual canonical coordinate on the native four-dimensional slice manifold. -/
def InteriorGaussianSplit.nativeSliceCoordinate
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (t : Iio h) (x : SliceManifold F t 4) : ℝ :=
  L.lineCoordinate t (SliceManifold.toSlice t.2 x)

/-- Nonnegative actual regular-chart curvature gives actual native-slice Ricci nonnegativity. -/
theorem nativeSlice_ricci_nonneg_of_ambient_cone
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (hin : (Iio h).Nontrivial)
    (hcone : AmbientRegularCurvatureCone F) (t : ℝ) :
    ∀ x : SliceManifold F t 4, ∀ w : TangentSpace (𝓡 4) x,
      0 ≤ ricciTensor (SliceManifold.metric F t 4) x w w :=
  sliceMetric_ricci_nonneg_of_regular_charts F ordConnected_Iio hin t 4
    (fun φ ht x w => ricciTensor_nonnegative_of_curvatureOperator_nonnegative
      (φ.metric t) x (hcone φ t ht x) w)

/-- Fully regular intrinsic nonempty native slices are complete and connected;
these are consequences of their actual full-slice realization. -/
theorem nativeSlice_complete_connected
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (hin : (Iio h).Nontrivial)
    (hall : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t)) (t : Iio h) :
    CompleteWorldlineSlice F ordConnected_Iio hin t 4 ∧ ConnectedSpace (SliceManifold F t 4) := by
  let z : F.Slice t := Classical.choice (hne t)
  let R := goodSliceRealization F ordConnected_Iio hin t.2 4 z (hall t) (hint t)
  exact ⟨R.riemannianMetricComplete, R.connectedSpace (hint t)⟩

/-- On the actual complete native slice, the specified Gaussian coordinate is
smooth, harmonic, and has actual unit gradient. No operator hypotheses are inputs. -/
theorem InteriorGaussianSplit.nativeSliceCoordinate_geometry
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hin : (Iio h).Nontrivial)
    (hall : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t, x⟩ 4)
    (hint : F.IsIntrinsic) (hne : ∀ t : Iio h, Nonempty (F.Slice t))
    (hcone : AmbientRegularCurvatureCone F) (t : Iio h) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (L.nativeSliceCoordinate t) ∧
      (∀ x, laplacian (LeviCivita (SliceManifold.metric F t 4)) (SliceManifold.metric F t 4)
        (L.nativeSliceCoordinate t) x = 0) ∧
      ∀ x, normGradSqFun (SliceManifold.metric F t 4) (L.nativeSliceCoordinate t) x = 1 := by
  let z : F.Slice t := Classical.choice (hne t)
  let R := goodSliceRealization F ordConnected_Iio hin t.2 4 z (hall t) (hint t)
  let _ : ConnectedSpace R.model.M := R.connectedSpace (hint t)
  have hRic : RicciBoundedBelow R.model.metric 0 := by
    intro x w
    rw [zero_mul]
    exact nativeSlice_ricci_nonneg_of_ambient_cone hin hcone t x w
  let y₀ := ((L.identify t).symm z).ofLp.1
  exact R.productCoordinate_geometry (by simp) hRic (L.identify t) y₀
end RicciFlow.VolumeDichotomy
