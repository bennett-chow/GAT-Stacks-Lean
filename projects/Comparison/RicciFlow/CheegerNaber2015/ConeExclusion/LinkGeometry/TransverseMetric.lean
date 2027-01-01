/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.ConeMetric
import DifferentialGeometry.Geometry.Curvature.RicciPullback
import DifferentialGeometry.Geometry.Curvature.Product

/-! The positive transverse three-dimensional cone metric is Ricci-flat. -/
noncomputable section
open Metric Manifold Set Filter
open scoped ContDiff Manifold Topology InnerProductSpace
namespace Metric.SplitCone
open DifferentialGeometry DifferentialGeometry.Geometry Geometry.Curvature
variable {k n : ℕ} {Z : Type*} [MetricSpace Z]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
local notation "𝓑" => ModelWithCorners.prod (𝓡 k) 𝓘(ℝ)
local notation "𝓟" => ModelWithCorners.prod 𝓑 (𝓡 2)
local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local notation "𝓠" => ModelWithCorners.prod (𝓡 k) 𝓣

/-- The Riemannian cone on the actual induced surface metric at positive radii. -/
def transverseMetric (S : SmoothSurfaceLink n k Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    SmoothRiemannianMetric 𝓣 (positiveRadius × Z) := by
  let := S.linkAtlas
  let := S.linkManifold
  exact radiusMetric.warpedProduct S.linkMetric Subtype.val contMDiff_subtype_val
    (fun r => r.property)

theorem transverseMetric_inner (S : SmoothSurfaceLink n k Z) (x : positiveRadius × Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ v w : TangentSpace 𝓣 x, (transverseMetric S).inner x v w =
      v.1 * w.1 + x.1.val ^ 2 * S.linkMetric.inner x.2 v.2 w.2 := by
  let := S.linkAtlas
  let := S.linkManifold
  intro v w
  erw [transverseMetric, SmoothRiemannianMetric.warpedProduct_inner, radiusMetric_inner]

private theorem mfderiv_regroup [ChartedSpace (Euc 2) Z]
    (x : Euc k × (positiveRadius × Z)) (v : TangentSpace 𝓠 x) :
    mfderiv 𝓠 𝓟 (fun p : Euc k × (positiveRadius × Z) => ((p.1, p.2.1), p.2.2)) x v =
      ((v.1, v.2.1), v.2.2) := by
  have h₁ : MDifferentiableAt 𝓠 (𝓡 k) (fun p : Euc k × (positiveRadius × Z) => p.1) x :=
    mdifferentiableAt_fst
  have h₂ : MDifferentiableAt 𝓠 𝓣 (fun p : Euc k × (positiveRadius × Z) => p.2) x :=
    mdifferentiableAt_snd
  have hr := (mdifferentiableAt_fst (I := 𝓘(ℝ)) (I' := 𝓡 2)).comp x h₂
  have hz := (mdifferentiableAt_snd (I := 𝓘(ℝ)) (I' := 𝓡 2)).comp x h₂
  have h := mfderiv_prodMk (h₁.prodMk hr) hz
  rw [mfderiv_prodMk h₁ hr, mfderiv_comp x mdifferentiableAt_fst h₂,
    mfderiv_comp x mdifferentiableAt_snd h₂, mfderiv_fst, mfderiv_fst, mfderiv_snd,
    mfderiv_snd] at h
  exact DFunLike.congr_fun h v

/-- Reassociate the Cartesian factors with their distinct model vector spaces. -/
def polarRegroup [ChartedSpace (Euc 2) Z] :
    Diffeomorph 𝓠 𝓟 (Euc k × (positiveRadius × Z)) ((Euc k × positiveRadius) × Z) ∞ where
  toEquiv := (Equiv.prodAssoc _ _ _).symm
  contMDiff_toFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd)
  contMDiff_invFun := (contMDiff_fst.comp contMDiff_fst).prodMk
    ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)

set_option backward.isDefEq.respectTransparency false in
/-- Regrouping the polar variables splits off the full, flat horizontal factor as a
Riemannian product, leaving an actual warped metric on the transverse three-manifold. -/
theorem pullback_polarMetric_regroup (S : SmoothSurfaceLink n k Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    Diffeomorph.pullbackMetricCross (polarMetric S)
      polarRegroup =
        (euclideanMetric (E := Euc k)).prod (transverseMetric S) := by
  let := S.linkAtlas
  let := S.linkManifold
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  change (polarMetric S).inner ((x.1, x.2.1), x.2.2)
    (mfderiv 𝓠 𝓟 (fun p => ((p.1, p.2.1), p.2.2)) x v)
    (mfderiv 𝓠 𝓟 (fun p => ((p.1, p.2.1), p.2.2)) x w) = _
  rw [mfderiv_regroup, mfderiv_regroup, polarMetric_inner, SmoothRiemannianMetric.prod_inner,
    euclideanMetric_inner, transverseMetric_inner]
  ring

/-- Ricci-flatness of the ambient regular region implies Ricci-flatness of the entire
positive transverse cone with respect to its own, three-dimensional Levi-Civita connection. -/
theorem ricciTensor_transverseMetric_eq_zero [CompactSpace Z] (S : SmoothSurfaceLink n k Z)
    (hn : n = k + 3) (x : positiveRadius × Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ricciTensor (transverseMetric S) x = 0 := by
  let := S.regionAtlas
  let := S.linkAtlas
  let := S.regionManifold
  let := S.linkManifold
  ext v w
  let p : Euc k × (positiveRadius × Z) := (0, x)
  let g := (euclideanMetric (E := Euc k)).prod (transverseMetric S)
  have h := ricciTensor_productMetric (euclideanMetric (E := Euc k)) (transverseMetric S)
    p (0, v) (0, w)
  change ricciTensor g p (0, v) (0, w) = ricciTensor _ _ 0 0 + ricciTensor _ x v w at h
  simp only [map_zero, zero_add] at h
  rw [← h]
  change ricciTensor ((euclideanMetric (E := Euc k)).prod (transverseMetric S)) p _ _ = _
  rw [← pullback_polarMetric_regroup]
  erw [ricciTensor_pullbackMetricCross (I := 𝓠) (J := 𝓟) (polarMetric S) polarRegroup p]
  erw [← S.polarDiffeomorph_metric hn, ricciTensor_pullbackMetricCross (I := 𝓟) (J := 𝓡 n)
    S.regionMetric (S.polarDiffeomorph hn), S.ricciFlat]
  rfl

end Metric.SplitCone
