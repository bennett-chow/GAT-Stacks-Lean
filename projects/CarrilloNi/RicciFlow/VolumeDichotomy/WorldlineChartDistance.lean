/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.Basic
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Distance decrease in genuine spacetime product charts

The manifold below is a local flow-chart carrier. No completeness or global
ordinary-flow product is assumed.
-/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]

/-- The actual Ricci-flow equation with nonnegative Ricci curvature makes every
fixed tangent quadratic form nonincreasing on its time interval. -/
theorem metric_quad_antitoneOn_of_nonneg_ricci
    {g : ℝ → SmoothRiemannianMetric J N} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hT : Convex ℝ T)
    (hRic : ∀ t ∈ T, ∀ x : N, ∀ v : TangentSpace J x, 0 ≤ ricciTensor (g t) x v v)
    (x : N) (v : TangentSpace J x) : AntitoneOn (fun t => (g t).inner x v v) T := by
  apply antitoneOn_of_deriv_nonpos hT
  · exact fun t ht => (hg.equation t ht x v v).continuousWithinAt
  · exact fun t ht => (hg.hasDerivAt ht x v v).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hg.hasDerivAt ht x v v).deriv]
    nlinarith [hRic t (interior_subset ht) x v]

/-- Intrinsic distances decrease on a common chart, including incomplete charts. -/
theorem edist_antitoneOn_of_nonneg_ricci
    {g : ℝ → SmoothRiemannianMetric J N} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hT : Convex ℝ T)
    (hRic : ∀ t ∈ T, ∀ x : N, ∀ v : TangentSpace J x, 0 ≤ ricciTensor (g t) x v v)
    (x y : N) : AntitoneOn (fun t => riemannianEDistOf (g t) x y) T := by
  intro s hs t ht hst
  exact edistOf_mono (g t) (g s)
    (fun z v => metric_quad_antitoneOn_of_nonneg_ricci hg hT hRic z v hs ht hst) x y

/-- The length variation of every transported curve decreases on a common chart;
this uses the actual metric distance definition and needs no minimizing curve. -/
theorem curveVariation_antitoneOn_of_nonneg_ricci
    {g : ℝ → SmoothRiemannianMetric J N} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hT : Convex ℝ T)
    (hRic : ∀ t ∈ T, ∀ x : N, ∀ v : TangentSpace J x, 0 ≤ ricciTensor (g t) x v v)
    (γ : ℝ → N) (a b : ℝ) :
    AntitoneOn (fun t => riemannianCurveVariation (g t) γ a b) T := by
  intro s hs t ht hst
  simpa only [Real.sqrt_one, ENNReal.ofReal_one, one_mul] using
    riemannianCurveVariation_le_of_quad (g s) (g t) zero_lt_one
      (fun z v => by simpa only [one_mul] using
        metric_quad_antitoneOn_of_nonneg_ricci hg hT hRic z v hs ht hst) γ a b


end Metric

/-- For actual atlas-chart worldlines, the later ambient slice distance is
bounded by the earlier intrinsic chart distance. This is a local transport
estimate on the genuine atlas spacetime, not an assumed ordinary global flow. -/
theorem spacetime_sliceEDist_le_earlier_chart_distance
    {I : Set ℝ} {X : Type*} [TopologicalSpace X]
    (S : RicciFlow.Geometry.RicciFlowSpacetime I X)
    (φ : RicciFlow.Geometry.SpacetimeChart I X S.time) (hφ : φ ∈ S.atlas)
    (hRic : ∀ t ∈ φ.times, ∀ x : φ.Carrier, ∀ v : TangentSpace (𝓡 φ.dim) x,
      0 ≤ ricciTensor (φ.metric t) x v v)
    (x y : φ.Carrier) {s t : ℝ} (hs : s ∈ φ.times) (ht : t ∈ φ.times) (hst : s ≤ t) :
    S.sliceEDist t (φ (x, ⟨t,ht⟩)) (φ (y, ⟨t,ht⟩)) ≤
      riemannianEDistOf (φ.metric s) x y := by
  exact (S.sliceEDist_le hφ x y ⟨t,ht⟩ rfl).trans
    (edist_antitoneOn_of_nonneg_ricci φ.isRicciFlowOn φ.ordConnected_times.convex
      hRic x y hs ht hst)

end RicciFlow.VolumeDichotomy
