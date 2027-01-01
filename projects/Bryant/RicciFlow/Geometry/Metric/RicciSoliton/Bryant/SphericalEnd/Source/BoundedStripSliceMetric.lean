/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BoundedStripGlobalChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedWorldlineDistance
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesRegularChart
import RicciFlow.Geometry.Curvature.Metric.NormConversion

/-! # Complete global smooth slices and the closed-slab solution of a regular strip -/
noncomputable section
open Bundle Set Filter Topology MeasureTheory Manifold Bamler Bamler.SmoothFlow DifferentialGeometry
open Bamler.MetricFlow DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open scoped Bundle Topology Manifold ContDiff ENNReal
universe u
namespace Bamler.MetricFlow.RegularChart
variable {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart) (r : φ.times)
private abbrev actualTime : I := ⟨r, φ.times_subset r.2⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A global regular slice in an intrinsic complete fiber is connected and has the
actual fiber distance and the complete Riemannian metric of the chart. -/
theorem connected_edist_complete_of_full_slice (hleft : IsLeftAccumulationTime I (r : ℝ))
    (honto : Function.Surjective (φ.slice r)) (hi : F.IsIntrinsicAt (actualTime φ r))
    (hne : Nonempty (F.Slice (actualTime φ r))) :
    ConnectedSpace φ.Carrier ∧
      (∀ x y, edist (φ.slice r x) (φ.slice r y) = riemannianEDistOf (φ.metric r) x y) ∧
      RiemannianMetricComplete (φ.metric r) := by
  let T := F.Slice (actualTime φ r)
  have hlen : IsLengthSpace T := hi
  have hjo := φ.isOpenEmbedding_slice_of_leftAccumulation r hleft
  let E := (Equiv.ofBijective (φ.slice r) ⟨hjo.injective,honto⟩).toHomeomorphOfContinuousOpen
    hjo.continuous hjo.isOpenMap
  let : PathConnectedSpace T := ⟨hne,fun x y => by
    obtain ⟨γ,_⟩ := hlen.hasApproxMidpoints.exists_path_lipschitzWith x y zero_lt_one
    exact ⟨γ⟩⟩
  let : PathConnectedSpace φ.Carrier := E.symm.pathConnectedSpace
  let : TopologicalSpace.MetrizableSpace φ.Carrier := Manifold.metrizableSpace (𝓡 φ.dim) φ.Carrier
  let g := φ.metric r
  let X := RiemannianSlice g
  let e : X ≃ₜ T := (RiemannianSlice.homeomorph g).symm.trans E
  have hloc (x : X) : ∀ᶠ y in 𝓝 x, edist (e x) (e y) = edist x y := by
    let v := (RiemannianSlice.homeomorph g).symm
    obtain ⟨U,hU,h⟩ := φ.localIsometry r (v x)
    filter_upwards [v.continuous.continuousAt.tendsto.eventually hU] with y hy
    exact h _ (mem_of_mem_nhds hU) _ hy
  have hiso := (RiemannianSlice.isLengthSpace g).isometry_of_locally_edist_eq hlen e hloc
  have hd (x y : φ.Carrier) : edist (φ.slice r x) (φ.slice r y) = riemannianEDistOf g x y :=
    hiso ((RiemannianSlice.ofManifold g) x) ((RiemannianSlice.ofManifold g) y)
  refine ⟨inferInstance,hd,⟨?_⟩⟩
  let : Bundle.RiemannianBundle (fun x : φ.Carrier => TangentSpace (𝓡 φ.dim) x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin φ.dim))
      (fun x : φ.Carrier => TangentSpace (𝓡 φ.dim) x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
  let Λ : EMetricSpace φ.Carrier := EMetricSpace.ofRiemannianMetric (𝓡 φ.dim) _
  let : PseudoEMetricSpace φ.Carrier := Λ.toPseudoEMetricSpace
  let : UniformSpace φ.Carrier := Λ.toUniformSpace
  have h : Isometry (φ.slice r) := fun x y => hd x y
  exact (h.isUniformInducing.completeSpace_congr honto).2 inferInstance

/-- The chart's smooth Ricci equation is a native solution on every interior
closed slab, with the squared curvature bound used in forward uniqueness. -/
theorem solutionOn_closed_of_curvature_bound {a b C : ℝ} (ha : a ∈ φ.times) (hb : b ∈ φ.times)
    (hab : a < b) (hC : ∀ s ∈ φ.times, ∀ y, curvDerivNorm 0 (φ.metric s) y ≤ C) :
    let S := toSolutionOn φ.metric (RealTimeInterval.closed a b hab.le)
    IsSolutionOn S ∧ ∀ s ∈ Icc a b, ∀ y,
      normSq0S (S.base.metric s) y 4 (S.base.rm04 s y) ≤ C ^ 2 := by
  exact ⟨φ.isSolutionOn_closed ha hb hab,fun s hs y =>
    RicciFlow.Geometry.Curvature.normSqRm_le_sq_of_curvDerivNorm_le _ _ (hC s
      (φ.ordConnected_times.out ha hb hs) y)⟩

end Bamler.MetricFlow.RegularChart
