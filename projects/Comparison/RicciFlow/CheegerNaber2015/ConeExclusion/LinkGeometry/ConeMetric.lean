/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.PolarMetric
import DifferentialGeometry.Geometry.Metric.WarpedProduct
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic

/-! A global smooth polar diffeomorphism pulling the ambient metric back to the cone metric. -/
noncomputable section
open Metric Manifold Set Filter
open scoped ContDiff Manifold Topology InnerProductSpace
namespace Metric.SplitCone
open DifferentialGeometry DifferentialGeometry.Geometry
variable {k n : ℕ} {Z : Type*} [MetricSpace Z]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
local notation "D" => ((Euc k × positiveRadius) × Z)
local notation "𝓑" => ModelWithCorners.prod (𝓡 k) 𝓘(ℝ)
local notation "𝓟" => ModelWithCorners.prod 𝓑 (𝓡 2)

/-- The standard positive radial line with its Euclidean Riemannian metric. -/
def radiusMetric : SmoothRiemannianMetric 𝓘(ℝ) positiveRadius :=
  (euclideanMetric (E := ℝ)).restrictOpen positiveRadius

theorem radiusMetric_inner (r : positiveRadius) (v w : ℝ) :
    radiusMetric.inner r v w = v * w := by change w * v = _; ring

/-- The standard metric on ℝᵏ times the positive radial line, warped against the angular metric. -/
def polarMetric (S : SmoothSurfaceLink n k Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    SmoothRiemannianMetric 𝓟 D := by
  let := S.linkAtlas
  let := S.linkManifold
  exact ((euclideanMetric (E := Euc k)).prod radiusMetric).warpedProduct S.linkMetric
    (fun x => x.2.val) (contMDiff_subtype_val.comp contMDiff_snd) (fun x => x.2.property)

theorem polarMetric_inner (S : SmoothSurfaceLink n k Z) (p : D) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ v w : TangentSpace 𝓟 p, (polarMetric S).inner p v w =
      ⟪v.1.1, w.1.1⟫_ℝ + v.1.2 * w.1.2 + p.1.2.val ^ 2 * S.linkMetric.inner p.2 v.2 w.2 := by
  let := S.linkAtlas
  let := S.linkManifold
  intro v w
  erw [polarMetric, SmoothRiemannianMetric.warpedProduct_inner, SmoothRiemannianMetric.prod_inner,
    euclideanMetric_inner, radiusMetric_inner]
  rfl

namespace SmoothSurfaceLink
variable [CompactSpace Z]

/-- The full product parametrization is a smooth diffeomorphism with the given regular
region. The dimension assumption gives the surjectivity of its isometric differential. -/
def polarDiffeomorph (S : SmoothSurfaceLink n k Z) (hn : n = k + 3) :
    letI := S.regionAtlas
    letI := S.linkAtlas
    Diffeomorph 𝓟 (𝓡 n) D (positiveRegion k Z) ∞ := by
  let := S.regionAtlas
  let := S.linkAtlas
  let := S.regionManifold
  let := S.linkManifold
  have : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp [hn]⟩
  have hd := S.contMDiff_polarPoint
  have hD (p : D) : (mfderiv 𝓟 (𝓡 n) polarPoint p).IsInvertible := by
    let L := mfderiv 𝓟 (𝓡 n) polarPoint p
    have hinj : Function.Injective L := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hne
      have h := S.inner_polarPoint p v v
      rw [← polarMetric_inner S] at h
      change L v = 0 at hv
      change S.regionMetric.inner (polarPoint p) (L v) (L v) = _ at h
      rw [hv, map_zero] at h
      exact ((polarMetric S).pos p v hne).ne' h.symm
    refine ⟨(L.toLinearMap.linearEquivOfInjective hinj ?_).toContinuousLinearEquiv, rfl⟩
    change Module.finrank ℝ ((Euc k × ℝ) × Euc 2) = Module.finrank ℝ (Euc n)
    simp [hn]
  have he := Coordinates.contMDiffOn_isLocalDiffeomorphOn_infty isOpen_univ hd.contMDiffOn
    (fun p _ => ((hd p).mdifferentiableAt (by simp)).isInvertible_mfderiv_iff.mp (hD p))
  exact (show IsLocalDiffeomorph 𝓟 (𝓡 n) ∞ polarPoint from (fun p => he ⟨p, trivial⟩))
    |>.diffeomorphOfBijective bijective_polarPoint

theorem polarDiffeomorph_apply (S : SmoothSurfaceLink n k Z) (hn : n = k + 3) (p : D) :
    letI := S.regionAtlas
    letI := S.linkAtlas
    S.polarDiffeomorph hn p = polarPoint p := rfl

/-- The actual ambient Ricci-flat metric pulls back globally to the cone metric. -/
theorem polarDiffeomorph_metric (S : SmoothSurfaceLink n k Z) (hn : n = k + 3) :
    letI := S.regionAtlas
    letI := S.linkAtlas
    letI := S.regionManifold
    letI := S.linkManifold
    Diffeomorph.pullbackMetricCross S.regionMetric (S.polarDiffeomorph hn) = polarMetric S := by
  let := S.regionAtlas
  let := S.linkAtlas
  let := S.regionManifold
  let := S.linkManifold
  have : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp [hn]⟩
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [polarMetric_inner]
  exact S.inner_polarPoint p v w

end SmoothSurfaceLink
end Metric.SplitCone
