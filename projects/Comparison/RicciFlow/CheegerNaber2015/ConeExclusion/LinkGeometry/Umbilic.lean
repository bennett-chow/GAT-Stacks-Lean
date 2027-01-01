/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.ConeChristoffel
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.UnitSlice

/-! The unit link in its transverse cone has second fundamental form equal to minus its metric. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace Metric.SplitCone
open DifferentialGeometry Geometry Geometry.Connection Geometry.Operator Geometry.Riemannian
open Geometry.Riemannian.Geodesic Tensor.Coordinates TensorMetric Tensor.Tensor0SRiemannian
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
variable {k n : ℕ} {Z : Type*} [MetricSpace Z]

private theorem centeredGram_apply [ChartedSpace V Z] [IsManifold (𝓡 2) ∞ Z]
    (g : SmoothRiemannianMetric (𝓡 2) Z) (x : Z) (v w : V) :
    chartGramBilin g x x v w = g.inner x v w := by
  have h (u : V) : trivFromE (I := 𝓡 2) x x u = u := by
    have hh := trivToE_trivFromE (I := 𝓡 2) x (FiberBundle.mem_baseSet_trivializationAt' x) u
    rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source V x),
      mfderiv_extChartAt_self] at hh
    exact hh
  simp only [chartGramBilin_eq_innerJinv, modelInnerAt_apply, chartJinv_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg₂ (fun a b => g.inner x a b) (h v) (h w)

theorem secondFundamentalForm_coneUnitSlice (S : SmoothSurfaceLink n k Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ (x : Z) (v w : TangentSpace (𝓡 2) x),
      secondFundamentalFormAmbientAt S.linkMetric (transverseMetric S) coneUnitSlice x v w =
        (-S.linkMetric.inner x v w, 0) := by
  let := S.linkAtlas
  let := S.linkManifold
  intro x v w
  let g := S.linkMetric
  let G := transverseMetric S
  let p := coneUnitSlice x
  let a := extChartAt (𝓡 2) x x
  let b := extChartAt 𝓣 p p
  let L := tangentLinearMapToModel (mfderiv (𝓡 2) 𝓣 coneUnitSlice x)
  let F := writtenInExtChartAt (𝓡 2) 𝓣 x coneUnitSlice
  let B := secondFundamentalFormAmbientAt g G coneUnitSlice x v w
  have hrad : B.1 = -g.inner x v w := by
    change (fderiv ℝ (fderiv ℝ F) a (show V from v) (show V from w) +
      chartChristoffelContraction G p (L v) (L w) b -
      L (chartChristoffelContraction g x v w a)).1 = _
    have hL (u : V) : L u = (0, u) := mfderiv_coneUnitSlice x u
    erw [show fderiv ℝ (fderiv ℝ F) a = 0 from fderiv_fderiv_writtenInExtChartAt_coneUnitSlice x,
      hL v, hL w, hL (chartChristoffelContraction g x v w a)]
    change (0 : ℝ) + (chartChristoffelContraction G p (0, v) (0, w) b).1 - 0 = _
    erw [zero_add, sub_zero, chartChristoffelContraction_transverseMetric_fst S p b
      (mem_extChartAt_target p), show b.1 = 1 from rfl,
      show (extChartAt (𝓡 2) p.2).symm b.2 = x from extChartAt_to_inv x,
      centeredGram_apply]
    change -1 * g.inner x v w = -g.inner x v w
    ring
  have horth := secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map
    contMDiff_coneUnitSlice (transverseMetric_unitSlice_inner S) x v w B.2
  change G.inner p B (mfderiv (𝓡 2) 𝓣 coneUnitSlice x B.2) = 0 at horth
  erw [mfderiv_coneUnitSlice x B.2] at horth
  erw [transverseMetric_inner S p] at horth
  have hz : B.2 = 0 := by
    by_contra hne
    have hp := g.pos x B.2 hne
    change B.1 * 0 + (1 : ℝ) ^ 2 * g.inner x B.2 B.2 = 0 at horth
    linarith
  exact Prod.ext hrad hz

end Metric.SplitCone
