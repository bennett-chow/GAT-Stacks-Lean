/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceTransitionJetsNearPoint
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientTransitionMetrics
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientOverlapLimit
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Smooth convergence of the actual changes of regular chart

One physical tail gives the overlap identification, both metric limits, and
convergence of every coordinate derivative. The limit map is the unique
change of coordinates at the given time in the prescribed limiting flow.
-/
noncomputable section
open Set Filter Function Metric TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u

private theorem jets_between_equal_dimensional_charts {a b : ℕ} (dim : a = b)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin a)) X] [ChartedSpace (EuclideanSpace ℝ (Fin b)) Y]
    [IsManifold (𝓡 a) ∞ X] [IsManifold (𝓡 b) ∞ Y] [T2Space X] [T2Space Y]
    [SigmaCompactSpace X] [SigmaCompactSpace Y]
    (m : SmoothRiemannianMetric (𝓡 a) X) (g : SmoothRiemannianMetric (𝓡 b) Y)
    (M : ℕ → SmoothRiemannianMetric (𝓡 a) X) (G : ℕ → SmoothRiemannianMetric (𝓡 b) Y)
    (hm : MetricCInfConvergenceOnCompacts M m m) (hg : MetricCInfConvergenceOnCompacts G g g)
    (φ : ℕ → X → Y) (η : X → Y) (hc : Continuous η)
    (row : ∀ k, ∃ d : IsLocalDiffeomorph (𝓡 a) (𝓡 b) ∞ (φ k), localPullMetric (G k) (φ k) d = M k)
    (joint : ∀ p, Tendsto (fun v : ℕ × X => φ v.1 v.2) (atTop ×ˢ 𝓝 p) (𝓝 (η p))) (p : X) :
    let x := metricChartEuclideanEquiv m p (extChartAt (𝓡 a) p p)
    ∃ r : ℝ, 0 < r ∧ MapCInfConvergenceOnCompacts (ball x r)
      (fun k => euclideanChartExpression m g (φ k) p (η p))
      (euclideanChartExpression m g η p (η p)) := by
  subst b
  exact closedRegularSlice_transition_jets_near_point m g M G hm hg φ η hc
    (.of_forall row) joint p

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- All targets and domains come from the specified overlap on the original
subsequence. Only the tail offset and the radii of the coordinate balls are chosen. -/
theorem original_strict_past_transition_jets_on_prescribed_overlap (σ : ℕ → ℕ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ A.lim.times) (hb : t ∈ B.lim.times)
    (U : Opens A.lim.Carrier) (V : Opens B.lim.Carrier) [Nonempty U] [Nonempty V]
    (S : Set A.lim.Carrier) (hS : IsCompact S) (hU : (U : Set A.lim.Carrier) ⊆ S)
    (overlap : ∀ p ∈ S, ∃ q ∈ V, A.lim.toSpaceTime (p, ⟨t, ha⟩) =
      B.lim.toSpaceTime (q, ⟨t, hb⟩)) :
    let m := (A.lim.metric t).restrictOpen U
    let g := (B.lim.metric t).restrictOpen V
    ∃ η : U → V, Continuous η ∧ (∀ x, A.lim.toSpaceTime (x.val, ⟨t, ha⟩) =
      B.lim.toSpaceTime ((η x).val, ⟨t, hb⟩)) ∧
      ∃ (o : ℕ) (htA : ∀ k, t ∈ (A.chart (k + o)).times)
        (htB : ∀ k, t ∈ (B.chart (k + o)).times) (φ : ℕ → U → V),
        (∀ k x, ((A.chart (k + o)).slice ⟨t,htA k⟩ (A.toCarrier (k + o) x.val)).val =
          ((B.chart (k + o)).slice ⟨t,htB k⟩ (B.toCarrier (k + o) (φ k x).val)).val) ∧
        ∀ p : U, ∃ r : ℝ, 0 < r ∧ MapCInfConvergenceOnCompacts
          (ball (metricChartEuclideanEquiv m p (extChartAt (𝓡 A.lim.dim) p p)) r)
          (fun k => euclideanChartExpression m g (φ k) p (η p))
          (euclideanChartExpression m g η p (η p)) := by
  classical
  intro m g
  obtain ⟨f,cont,agree⟩ := P.original_strict_past_unique_overlap_map σ A B t ha hb V S overlap
  let inc (x : U) : S := ⟨x.val,hU x.property⟩
  let η := f ∘ inc
  have hc : Continuous η := cont.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨o, htA, htB, φ, da, db, dφ, data, hm, hg, tests⟩ :=
    P.original_strict_past_isometric_transitions_with_metric_limits σ A B t ha hb U V
      S hS hU overlap
  refine ⟨η, hc, fun x => (agree (inc x) (η x)).mpr rfl, o, htA, htB, φ,
    fun k x => (congrFun (data k).1 x).symm, ?_⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 A.lim.dim) U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 B.lim.dim) V.isOpen)
  have dim := (P.original_strict_past_chart_dimension σ A ha (Classical.arbitrary U).val).trans
    (P.original_strict_past_chart_dimension σ B hb (Classical.arbitrary V).val).symm
  have joint (p : U) : Tendsto (fun v : ℕ × U => φ v.1 v.2) (atTop ×ˢ 𝓝 p) (𝓝 (η p)) := by
    let : MetrizableSpace V := Manifold.metrizableSpace (𝓡 B.lim.dim) V
    let : MetricSpace V := TopologicalSpace.metrizableSpaceMetric V
    let fallback := Classical.arbitrary V
    let f₀ (x : A.lim.Carrier) := if hx : x ∈ S then f ⟨x,hx⟩ else fallback
    let f₁ (y : B.lim.Carrier) : V := if hy : y ∈ V then ⟨y,hy⟩ else fallback
    have c₀ : ContinuousOn f₀ S := continuousOn_iff_continuous_domRestrict.mpr (by
      apply cont.congr
      intro z
      change f z = (if hz : z.val ∈ S then f ⟨z.val, hz⟩ else fallback)
      rw [dite_eq_left z.property])
    have c₁ : ContinuousOn f₁ V := continuousOn_iff_continuous_domRestrict.mpr (by
      apply continuous_id.congr
      intro z
      change z = (if hz : z.val ∈ V then ⟨z.val, hz⟩ else fallback)
      split
      · rfl
      · rename_i h
        exact False.elim (h z.property))
    have raw := tests f₀ f₁ c₀ c₁ (fun x hx y hy eq => by
      simpa only [f₀,f₁,dite_eq_left hx,dite_eq_left hy] using ((agree ⟨x,hx⟩ ⟨y,hy⟩).mp eq).symm)
    have uni : TendstoUniformly φ η atTop := by
      simpa only [f₀,f₁,dite_eq_left (Subtype.prop _),dite_eq_left (hU (Subtype.prop _)),
        η,inc,comp_def] using raw
    have reindex : TendstoUniformly (fun v : ℕ × U => φ v.1) η (atTop ×ˢ 𝓝 p) :=
      fun s hs => tendsto_fst.eventually (uni s hs)
    exact reindex.tendsto_comp hc.continuousAt tendsto_snd
  exact jets_between_equal_dimensional_charts dim m g _ _ hm hg φ η hc
    (fun k => ⟨dφ k,(data k).2⟩) joint

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
