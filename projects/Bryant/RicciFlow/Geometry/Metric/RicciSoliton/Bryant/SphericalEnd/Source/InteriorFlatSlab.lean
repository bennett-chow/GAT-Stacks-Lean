/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomFlatChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedInfinitesimalSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MeasuredRoundSeed

/-! # Flatness at every time of a smooth interior tangent chart -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
open SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
variable {t : (ofConjugateHeatFlowSupport μ).times}
  {x : (ofConjugateHeatFlowSupport μ).flow.Slice t}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- Every curvature component vanishes at all times of each nondegenerate compact negative
time slab. The ambient Euclidean slice identification is only needed almost everywhere. -/
theorem ZoomAtlas.flat_on_slab (A : E.ZoomAtlas p) {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hround : HasRoundThreeCylinderSlices Q₀) (e : Q₀.AEIsometry (ofConjugateHeatFlowSupport μ))
    (ht : (t : ℝ) < 0)
    (hV : (ofConjugateHeatFlowSupport μ).IsTangentFlowAt t x (ofConjugateHeatFlowSupport ν))
    (i : A.chartIndex) {a b : ℝ} (hab : a < b) (hb : b < 0)
    (hslab : Icc a b ⊆ (A.chart i).lim.times) (y : (A.chart i).lim.Carrier)
    (X Y Z W : TangentSpace (𝓡 (A.chart i).lim.dim) y) :
    EqOn (fun s => metricRm04StandardAt ((A.chart i).lim.metric s) y X Y Z W)
      (fun _ => 0) (Icc a b) := by
  let φ := (A.chart i).lim
  have he := ae_euclidean_embedding_of_round_seed_tangent
    (ae_round_coordinates_of_seed hround e) t ht x hV
  have hae : (fun s => metricRm04StandardAt (φ.metric s) y X Y Z W)
      =ᵐ[volume.restrict (Icc a b)] (fun _ => 0) := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [he] with s hs hmem
    have hneg := hmem.2.trans_lt hb
    obtain ⟨j,hj,_⟩ := hs hneg.le hneg
    exact A.chart_curvature_zero i ⟨s,hslab hmem⟩ hneg y j hj X Y Z W
  apply Measure.eqOn_of_ae_eq hae _ continuousOn_const
  · rw [closure_interior_Icc hab.ne]
  · have hS := φ.isRicciFlowOn.isSolutionOn_closed hab hslab
    rw [continuousOn_iff_continuous_domRestrict]
    let v := vec4 (I := 𝓡 φ.dim) X Y Z W
    have hc := hS.rm04Cont.eval_continuous (P := Icc a b) (τ := fun s : Icc a b => s.val)
      (b := fun _ => y) continuous_subtype_val (fun s => s.2) continuous_const
      (v := fun k _ => v k) (fun k => continuous_const)
    exact hc.congr fun _ => rfl

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
