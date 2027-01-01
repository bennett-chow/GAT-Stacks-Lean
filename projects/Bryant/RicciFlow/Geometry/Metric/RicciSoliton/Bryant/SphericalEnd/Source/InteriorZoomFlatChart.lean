/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupChartMetric
import RicciFlow.Geometry.Metric.EuclideanDistance

/-! # Flat smooth charts on a Euclidean-embedded slice of a physical infinitesimal tangent -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open RicciFlow.Geometry
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- The limit chart has dimension four, inherited from the actual compact approximants. -/
theorem ZoomAtlas.chart_dim (A : E.ZoomAtlas p) (i : A.chartIndex)
    (s : (A.chart i).lim.times) (hs : (s : ℝ) < 0) (y : (A.chart i).lim.Carrier) :
    (A.chart i).lim.dim = 4 := by
  let K := A.chart i
  obtain ⟨n,hn,_,hD⟩ := K.eventually_embedding.exists
  let j := A.index n
  let φ := K.chart n
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  have hleft (r : ℝ) (hr : r ∈ E.window j) : ∃ v ∈ E.window j, v < r := by
    obtain ⟨v,hv,hvr⟩ := exists_between hr.1
    exact ⟨v,⟨hv,hvr.le.trans hr.2⟩,hvr⟩
  let ψ := ricciFlowHeatKernelSupportRegularChart ordConnected_Ioc hleft (E.slab_ricci j)
    (E.slab_kernel j) (E.greatest j) (E.point j).val
  let z := K.toCarrier n y
  have ht := hn s.2
  have hd : φ.dim = 4 := φ.dim_eq_of_toSpaceTime_eq ψ ht
    (show (s : ℝ) ∈ ψ.times from ⟨φ.times_subset ht,hs⟩) (y := z)
    (z := (φ.slice ⟨s, ht⟩ z).val) rfl
  have h := ((hD y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (Euc K.lim.dim) = Module.finrank ℝ (Euc φ.dim) at h
  simpa only [finrank_euclideanSpace_fin, hd, K] using h

/-- Any isometric embedding of the ambient metric slice in Euclidean four-space restricts
to a smooth flat coordinate system at each point of the supported convergence chart. -/
theorem ZoomAtlas.chart_pullEuclidean (A : E.ZoomAtlas p) (i : A.chartIndex)
    (s : (A.chart i).lim.times) (hs : (s : ℝ) < 0) (y : (A.chart i).lim.Carrier)
    (j : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, (A.chart i).lim.times_subset s.2⟩ → Euc 4)
    (hj : Isometry j) :
    let φ := (A.chart i).lim
    let χ := j ∘ φ.slice s
    ∃ h : IsLocalDiffeomorph (𝓡 φ.dim) (𝓘(ℝ, Euc 4)) ∞ χ,
      localPullMetric (euclideanMetric (E := Euc 4)) χ h = φ.metric s := by
  let φ := (A.chart i).lim
  exact (chart_pullMetric φ _ s (j ∘ φ.slice s) (A.chart_dim i s hs y)
    (hj.injective.comp (φ.injective_slice s)) (fun a b =>
      (riemannianEDistOf_euclideanMetric _ _).trans (hj.edist_eq _ _))).2

/-- All components of the curvature tensor vanish on this chart. -/
theorem ZoomAtlas.chart_curvature_zero (A : E.ZoomAtlas p) (i : A.chartIndex)
    (s : (A.chart i).lim.times) (hs : (s : ℝ) < 0) (y : (A.chart i).lim.Carrier)
    (j : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s, (A.chart i).lim.times_subset s.2⟩ → Euc 4)
    (hj : Isometry j) (X Y Z W : TangentSpace (𝓡 (A.chart i).lim.dim) y) :
    metricRm04StandardAt ((A.chart i).lim.metric s) y X Y Z W = 0 := by
  have hd := A.chart_dim i s hs y
  let : NeZero (Module.finrank ℝ (Euc (A.chart i).lim.dim)) := ⟨by simp [hd, Euc]⟩
  let : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
  obtain ⟨h,he⟩ := A.chart_pullEuclidean i s hs y j hj
  rw [← he, metricRm04StdAt_localPullMetric]
  simp [metricRm04StandardAt_apply, euclideanMetric_metricRm04At_eq_zero]

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
