/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RegularSliceAffineHeight
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentParallelSlices
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.Regular
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.ParallelSheet

/-!
# Kernel phases rule out isolated orbifold singularities on a tangent slice

The measured characteristic identity is imposed on the actual metric-flow
points. On a metric realization by an isolated four-orbifold it determines
the normalized real height in the regular metric. Its nonvanishing parallel
gradient excludes isotropy by extension on the punctured uniformizers.
-/
noncomputable section
open Set Filter Manifold MeasureTheory Bamler Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric
open BryantBlueprint.SphericalEnd
open scoped Topology Manifold ContDiff
namespace BryantOrbifold.RiemannianMetric
universe u v
variable {I : Set ℝ} {P : MetricFlowPair.{u} I} {X : Type v}
  [TopologicalSpace X] [T3Space X] [SecondCountableTopology X] {A : Atlas X}

/-- A global real height of positive energy, proved parallel in the metric-flow
charts of an orbifold tangent, gives a unit affine height on its regular
manifold and trivial isotropy everywhere. -/
theorem regular_and_unit_affine_of_parallel_height (g : RiemannianMetric A)
    (t : P.times) (ht : (t : ℝ) ∈ interior I)
    (e : X ≃ₜ P.flow.Slice t) (he : ∀ x y, edist (e x) (e y) = g.lengthEDist x y)
    (hreg : ∀ x : A.regularOpen, P.flow.IsRegularPoint ⟨t, e x⟩)
    {K : ℝ} (hK : 0 < K) (h : HasRegularParallelHeight P.flow t K) :
    (∀ x, A.Regular x) ∧ ∃ B : C^∞⟮model, A.regularOpen; ℝ⟯,
      ∀ x, normGradSqFun g.regularMetric B x = 1 ∧
        ∀ v w : TangentSpace model x, hessFun g.regularMetric B x v w = 0 := by
  obtain ⟨f, _, hcharts⟩ := h
  let j : A.regularOpen → P.flow.Slice t := e ∘ Subtype.val
  have hj : Topology.IsOpenEmbedding j := e.isOpenEmbedding.comp
    A.regularOpen.isOpen.isOpenEmbedding_subtypeVal
  have hd (x : A.regularOpen) : ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      edist (j a) (j b) = riemannianEDistOf g.regularMetric a b := by
    obtain ⟨V,hV,h⟩ := g.exists_nhds_regularEDist_eq x
    exact ⟨V,hV,fun p hp q hq => (he p q).trans (h p hp q hq)⟩
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  obtain ⟨hs,hh⟩ := P.affine_height_of_regular_slice_realization (by decide : 4 ≠ 0)
    g.regularMetric ht j hj hd hreg f K hcharts
  let B : C^∞⟮model, A.regularOpen; ℝ⟯ :=
    ⟨fun x => (Real.sqrt K)⁻¹ * f (j x),contMDiff_const.mul hs⟩
  have hu (x : A.regularOpen) : normGradSqFun g.regularMetric B x = 1 := by
    change normGradSqFun g.regularMetric (fun y => (Real.sqrt K)⁻¹ * (f ∘ j) y) x = 1
    rw [normGradSqFun_const_mul g.regularMetric (hs.mdifferentiableAt (by simp)),(hh x).1,
      inv_pow,Real.sq_sqrt hK.le,inv_mul_cancel₀ hK.ne']
  have ha (x : A.regularOpen) (v w : TangentSpace model x) :
      hessFun g.regularMetric B x v w = 0 := by
    change hessFun g.regularMetric ((Real.sqrt K)⁻¹ • (f ∘ j)) x v w = 0
    rw [hessFun_smul]
    change (Real.sqrt K)⁻¹ * hessFun g.regularMetric (f ∘ j) x v w = 0
    rw [(hh x).2, mul_zero]
  let W : Cₛ^∞⟮model; V, (TangentSpace model : A.regularOpen → Type _)⟯ :=
    ⟨gradFun g.regularMetric B,gradFun_contMDiff_total_section g.regularMetric B.contMDiff⟩
  refine ⟨g.regular_of_nonvanishing_parallel W ?_ ?_, B, fun x => ⟨hu x,ha x⟩⟩
  · intro x
    ext1 v
    apply (metricFlatEquiv g.regularMetric x).injective
    ext w
    change g.regularMetric.inner x (LeviCivita g.regularMetric W x v) w =
      g.regularMetric.inner x 0 w
    rw [map_zero]
    exact (hessFun_eq_cov_grad g.regularMetric B.contMDiff x v w).symm.trans (ha x v w)
  · intro x hx
    have h := hu x
    change g.regularMetric.inner x (W x) (W x) = 1 at h
    simp [hx] at h

end BryantOrbifold.RiemannianMetric
