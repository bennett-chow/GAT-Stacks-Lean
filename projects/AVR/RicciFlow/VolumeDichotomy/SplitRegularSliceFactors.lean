/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SpecifiedBusemannFactor
import RicciFlow.VolumeDichotomy.SplitLineSpaceTime
import RicciFlow.VolumeDichotomy.TangentGoodSliceRicci
import DifferentialGeometry.Geometry.Curvature.RicciNonnegativeConvergence

/-! # The specified Gaussian factor has complete smooth three-dimensional slices -/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Cached actual nonnegative curvature on all native regular charts. -/
def AmbientRegularCurvatureCone {I : Set ℝ} (F : MetricFlow.{u} I) : Prop :=
  ∀ (φ : F.RegularChart) (t : ℝ), t ∈ φ.openTimes → ∀ x : φ.Carrier,
    metricAlgebraicCurvatureTensorAt (φ.metric t) x ∈ algebraicCurvatureOperatorNonnegativeCone

private theorem split_past_nontrivial (h : ℝ) : (Iio h).Nontrivial := by
  refine ⟨h-2,?_,h-1,?_,?_⟩
  · change h-2 < h
    linarith
  · change h-1 < h
    linarith
  · intro he
    linarith

/-- The actual full-slice realization, based at the specified factor's zero section. -/
def splitRegularSliceRealization {h : ℝ} {F : MetricFlow.{u} (Iio h)}
    (L : InteriorGaussianSplit F) (t : Iio h) (y₀ : L.factor.Slice t)
    (hreg : ∀ x : F.Slice t, F.HasLocalDimension ⟨t,x⟩ 4) (hint : F.IsIntrinsicAt t) :
    RiemannianSliceRealization (I := 𝓡 4) (F.Slice t) :=
  goodSliceRealization F ordConnected_Iio (split_past_nontrivial h) t.2 4
    (L.identify t (WithLp.toLp 2 (y₀,0))) hreg hint

/-- Every fully regular intrinsic slice of the actual split has a complete
smooth three-model isometric to its specified metric factor, with its zero section. -/
theorem InteriorGaussianSplit.specificFactor_on_regular_slice
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (t : Iio h) (y₀ : L.factor.Slice t)
    (hreg : ∀ x : F.Slice t, F.HasLocalDimension ⟨t,x⟩ 4) (hint : F.IsIntrinsicAt t)
    (hcone : AmbientRegularCurvatureCone F) :
    let R := splitRegularSliceRealization L t y₀ hreg hint
    ∃ D : SpecificMetricThreeFactor R.model.metric (L.factor.Slice t),
      (∀ n : D.Carrier, R.identify (D.product (n,0)) =
        L.identify t (WithLp.toLp 2 (D.identify n,0))) ∧
      ∀ (n : D.Carrier) (r : ℝ), L.lineCoordinate t (R.identify (D.product (n,r))) = r := by
  intro R
  let : ConnectedSpace R.model.M := R.connectedSpace hint
  have hRicChart (φ : F.RegularChart) (ht : (t:ℝ) ∈ φ.openTimes)
      (x : φ.Carrier) (v : TangentSpace (𝓡 φ.dim) x) :
      0 ≤ ricciTensor (φ.metric t) x v v :=
    ricciTensor_nonnegative_of_curvatureOperator_nonnegative (φ.metric t) x (hcone φ t ht x) v
  have hRicR := goodSliceRealization_ricci_nonneg F ordConnected_Iio
    (split_past_nontrivial h) t.2 4 (L.identify t (WithLp.toLp 2 (y₀,0))) hreg hint hRicChart
  have hRic : RicciBoundedBelow R.model.metric 0 := by
    intro x v
    rw [zero_mul]
    exact hRicR x v
  simpa only [InteriorGaussianSplit.lineCoordinate] using
    R.exists_specific_complete_smooth_threeFactor (by simp) hRic (L.identify t) y₀

/-- One reusable same-split proposition: each fully regular ambient slice
realizes the actual factor with the exact zero-coordinate section. -/
def InteriorGaussianSplit.SpecificSmoothThreeFactorSlices
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hreg : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t,x⟩ 4)
    (hint : ∀ t : Iio h, F.IsIntrinsicAt t) : Prop :=
  ∀ (t : Iio h) (y₀ : L.factor.Slice t),
    let R := splitRegularSliceRealization L t y₀ (hreg t) (hint t)
    ∃ D : SpecificMetricThreeFactor R.model.metric (L.factor.Slice t),
      (∀ n : D.Carrier, R.identify (D.product (n,0)) =
        L.identify t (WithLp.toLp 2 (D.identify n,0))) ∧
      ∀ (n : D.Carrier) (r : ℝ), L.lineCoordinate t (R.identify (D.product (n,r))) = r

/-- Cached ambient cone and actual all-slice regularity produce the specified
smooth factor slices; factor realization is a conclusion, not a premise. -/
theorem InteriorGaussianSplit.specificSmoothThreeFactorSlices_of_ambient_cone
    {h : ℝ} {F : MetricFlow.{u} (Iio h)} (L : InteriorGaussianSplit F)
    (hreg : ∀ t : Iio h, ∀ x : F.Slice t, F.HasLocalDimension ⟨t,x⟩ 4)
    (hint : ∀ t : Iio h, F.IsIntrinsicAt t) (hcone : AmbientRegularCurvatureCone F) :
    L.SpecificSmoothThreeFactorSlices hreg hint := by
  intro t y₀
  exact L.specificFactor_on_regular_slice t y₀ (hreg t) (hint t) hcone
end RicciFlow.VolumeDichotomy
