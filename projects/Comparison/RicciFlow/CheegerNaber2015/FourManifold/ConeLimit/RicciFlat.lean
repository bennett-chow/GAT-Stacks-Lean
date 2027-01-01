/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.PolarDiffeomorphism
import RicciFlow.CheegerNaber2015.FourManifold.Cone.LinkCurvature
import DifferentialGeometry.Geometry.Curvature.RicciPullback
import DifferentialGeometry.Geometry.Curvature.Product

/-! The positive transverse cone metric is Ricci-flat. -/
noncomputable section
open Metric Manifold Set Filter
open scoped ContDiff Manifold Topology InnerProductSpace
namespace Metric.SplitCone
open DifferentialGeometry DifferentialGeometry.Geometry Geometry.Curvature FourManifold
variable {k n d : ℕ} {Z : Type*} [MetricSpace Z]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝓑" => ModelWithCorners.prod (𝓡 k) 𝓘(ℝ)
local notation "𝓟" => ModelWithCorners.prod 𝓑 (𝓡 d)
local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 d)
local notation "𝓠" => ModelWithCorners.prod (𝓡 k) 𝓣

private theorem mfderiv_angularRegroup [ChartedSpace (Euc d) Z]
    (x : Euc k × (positiveRadius × Z)) (v : TangentSpace 𝓠 x) :
    mfderiv 𝓠 𝓟 (fun p : Euc k × (positiveRadius × Z) => ((p.1, p.2.1), p.2.2)) x v =
      ((v.1, v.2.1), v.2.2) := by
  have h₁ : MDifferentiableAt 𝓠 (𝓡 k) (fun p : Euc k × (positiveRadius × Z) => p.1) x :=
    mdifferentiableAt_fst
  have h₂ : MDifferentiableAt 𝓠 𝓣 (fun p : Euc k × (positiveRadius × Z) => p.2) x :=
    mdifferentiableAt_snd
  have hr := (mdifferentiableAt_fst (I := 𝓘(ℝ)) (I' := 𝓡 d)).comp x h₂
  have hz := (mdifferentiableAt_snd (I := 𝓘(ℝ)) (I' := 𝓡 d)).comp x h₂
  have h := mfderiv_prodMk (h₁.prodMk hr) hz
  rw [mfderiv_prodMk h₁ hr, mfderiv_comp x mdifferentiableAt_fst h₂,
    mfderiv_comp x mdifferentiableAt_snd h₂, mfderiv_fst, mfderiv_fst, mfderiv_snd,
    mfderiv_snd] at h
  exact DFunLike.congr_fun h v

/-- Reassociate the Cartesian factors with their distinct model vector spaces. -/
def angularRegroup [ChartedSpace (Euc d) Z] :
    Diffeomorph 𝓠 𝓟 (Euc k × (positiveRadius × Z)) ((Euc k × positiveRadius) × Z) ∞ where
  toEquiv := (Equiv.prodAssoc _ _ _).symm
  contMDiff_toFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd)
  contMDiff_invFun := (contMDiff_fst.comp contMDiff_fst).prodMk
    ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)

set_option backward.isDefEq.respectTransparency false in
/-- Regrouping the polar variables splits off the full, flat horizontal factor as a
Riemannian product, leaving an actual warped metric on the transverse cone. -/
theorem pullback_angularPolarMetric_regroup (S : SmoothAngularLink n k d Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    Diffeomorph.pullbackMetricCross (angularPolarMetric S)
      angularRegroup =
        (euclideanMetric (E := Euc k)).prod (smoothConeMetric S.linkMetric) := by
  let := S.linkAtlas
  let := S.linkManifold
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  change (angularPolarMetric S).inner ((x.1, x.2.1), x.2.2)
    (mfderiv 𝓠 𝓟 (fun p => ((p.1, p.2.1), p.2.2)) x v)
    (mfderiv 𝓠 𝓟 (fun p => ((p.1, p.2.1), p.2.2)) x w) = _
  rw [mfderiv_angularRegroup, mfderiv_angularRegroup, angularPolarMetric_inner,
    SmoothRiemannianMetric.prod_inner, euclideanMetric_inner, smoothConeMetric_inner]
  ring

/-- Ricci-flatness of the ambient regular region implies Ricci-flatness of the entire
positive transverse cone with respect to its own Levi-Civita connection. -/
theorem ricciTensor_smoothConeMetric_threeLink_eq_zero [CompactSpace Z]
    (S : SmoothAngularLink n k d Z) (hn : n = k + d + 1) (x : positiveRadius × Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ricciTensor (smoothConeMetric S.linkMetric) x = 0 := by
  let := S.regionAtlas
  let := S.linkAtlas
  let := S.regionManifold
  let := S.linkManifold
  ext v w
  let p : Euc k × (positiveRadius × Z) := (0, x)
  let g := (euclideanMetric (E := Euc k)).prod (smoothConeMetric S.linkMetric)
  have h := ricciTensor_productMetric (euclideanMetric (E := Euc k)) (smoothConeMetric S.linkMetric)
    p (0, v) (0, w)
  change ricciTensor g p (0, v) (0, w) = ricciTensor _ _ 0 0 + ricciTensor _ x v w at h
  simp only [map_zero, zero_add] at h
  rw [← h]
  change ricciTensor ((euclideanMetric (E := Euc k)).prod (smoothConeMetric S.linkMetric)) p _ _ = _
  rw [← pullback_angularPolarMetric_regroup]
  erw [ricciTensor_pullbackMetricCross (I := 𝓠) (J := 𝓟) (angularPolarMetric S) angularRegroup p]
  erw [← S.polarDiffeomorph_metric hn, ricciTensor_pullbackMetricCross (I := 𝓟) (J := 𝓡 n)
    S.regionMetric (S.polarDiffeomorph hn), S.ricciFlat]
  rfl

end Metric.SplitCone
