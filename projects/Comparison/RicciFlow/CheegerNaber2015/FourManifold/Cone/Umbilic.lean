/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Cone.AngularConnection
import RicciFlow.CheegerNaber2015.FourManifold.Cone.UnitSlice

/-! The unit link in its transverse cone has second fundamental form equal to minus its metric. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open Metric.SplitCone DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator
open Geometry.Riemannian
open Geometry.Riemannian.Geodesic Tensor.Coordinates TensorMetric Tensor.Tensor0SRiemannian
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "ConeModel" d:arg => ModelWithCorners.prod 𝓘(ℝ) (𝓡 d)
variable {m : ℕ} {Z : Type*} [TopologicalSpace Z]

private theorem centeredGram_apply [ChartedSpace (Euc m) Z] [IsManifold (𝓡 m) ∞ Z]
    (g : SmoothRiemannianMetric (𝓡 m) Z) (x : Z) (v w : (Euc m)) :
    chartGramBilin g x x v w = g.inner x v w := by
  have h (u : (Euc m)) : trivFromE (I := 𝓡 m) x x u = u := by
    have hh := trivToE_trivFromE (I := 𝓡 m) x (FiberBundle.mem_baseSet_trivializationAt' x) u
    rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source (Euc m) x),
      mfderiv_extChartAt_self] at hh
    exact hh
  simp only [chartGramBilin_eq_innerJinv, modelInnerAt_apply, chartJinv_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg₂ (fun a b => g.inner x a b) (h v) (h w)

theorem secondFundamentalForm_smoothConeUnitSlice [T2Space Z]
    [ChartedSpace (Euc m) Z] [IsManifold (𝓡 m) ∞ Z]
    (g : SmoothRiemannianMetric (𝓡 m) Z) (x : Z) (v w : TangentSpace (𝓡 m) x) :
    secondFundamentalFormAmbientAt g (smoothConeMetric g) coneUnitSlice x v w =
      (-g.inner x v w, 0) := by
  let G := smoothConeMetric g
  let p := coneUnitSlice x
  let a := extChartAt (𝓡 m) x x
  let b := extChartAt (ConeModel m) p p
  let L := tangentLinearMapToModel (mfderiv (𝓡 m) (ConeModel m) coneUnitSlice x)
  let F := writtenInExtChartAt (𝓡 m) (ConeModel m) x coneUnitSlice
  let B := secondFundamentalFormAmbientAt g G coneUnitSlice x v w
  have hrad : B.1 = -g.inner x v w := by
    change (fderiv ℝ (fderiv ℝ F) a (show (Euc m) from v) (show (Euc m) from w) +
      chartChristoffelContraction G p (L v) (L w) b -
      L (chartChristoffelContraction g x v w a)).1 = _
    have hL (u : (Euc m)) : L u = (0, u) := mfderiv_positiveConeUnitSlice x u
    erw [show fderiv ℝ (fderiv ℝ F) a = 0 from
      fderiv_fderiv_writtenInExtChartAt_positiveConeUnitSlice x,
      hL v, hL w, hL (chartChristoffelContraction g x v w a)]
    change (0 : ℝ) + (chartChristoffelContraction G p (0, v) (0, w) b).1 - 0 = _
    erw [zero_add, sub_zero, chartChristoffelContraction_smoothConeMetric_fst g p b
      (mem_extChartAt_target p), show b.1 = 1 from rfl,
      show (extChartAt (𝓡 m) p.2).symm b.2 = x from extChartAt_to_inv x,
      centeredGram_apply]
    change -1 * g.inner x v w = -g.inner x v w
    ring
  have horth := secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map
    contMDiff_positiveConeUnitSlice (smoothConeMetric_unitSlice_inner g) x v w B.2
  change G.inner p B (mfderiv (𝓡 m) (ConeModel m) coneUnitSlice x B.2) = 0 at horth
  erw [mfderiv_positiveConeUnitSlice x B.2] at horth
  erw [smoothConeMetric_inner g p] at horth
  have hz : B.2 = 0 := by
    by_contra hne
    have hp := g.pos x B.2 hne
    change B.1 * 0 + (1 : ℝ) ^ 2 * g.inner x B.2 B.2 = 0 at horth
    linarith
  exact Prod.ext hrad hz

end DifferentialGeometry.FourManifold
