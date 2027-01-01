/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientOverlapMovingPoints
import RicciFlow.VolumeDichotomy.ClosedRegularSliceTransitionJetsNearPoint
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSignedLimit
import RicciFlow.VolumeDichotomy.ClosedRegularSliceObservableJets
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSignedSlice

/-! # Jets of actual zero-extended tests on overlapping physical charts -/
noncomputable section
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.TensorMetric
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

private theorem overlap_observable_jets_of_equal_dimension {d₁ d₂ : ℕ} (eqdim : d₁ = d₂)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) X] [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) Y]
    [IsManifold (𝓡 d₁) ∞ X] [IsManifold (𝓡 d₂) ∞ Y] [T2Space X] [T2Space Y]
    [SigmaCompactSpace X] [SigmaCompactSpace Y]
    (m : SmoothRiemannianMetric (𝓡 d₁) X) (g : SmoothRiemannianMetric (𝓡 d₂) Y)
    (m' : ℕ → SmoothRiemannianMetric (𝓡 d₁) X) (g' : ℕ → SmoothRiemannianMetric (𝓡 d₂) Y)
    (hm : MetricCInfConvergenceOnCompacts m' m m) (hg : MetricCInfConvergenceOnCompacts g' g g)
    (φ : ℕ → X → Y) (η : X → Y) (cont : Continuous η)
    (sη : ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ η)
    (row : ∀ k, ∃ d : IsLocalDiffeomorph (𝓡 d₁) (𝓡 d₂) ∞ (φ k),
      localPullMetric (g' k) (φ k) d = m' k)
    (joint : ∀ p, Tendsto (fun z : ℕ × X => φ z.1 z.2) (atTop ×ˢ 𝓝 p) (𝓝 (η p))) (p : X) :
    let w := (extChartAt (𝓡 d₁) p).symm ∘ (metricChartEuclideanEquiv m p).symm
    ∃ r : ℝ, 0 < r ∧ ∀ f : Y → ℝ, ContMDiff (𝓡 d₂) 𝓘(ℝ) ∞ f →
      MapCInfConvergenceOnCompacts (Metric.ball (metricChartEuclideanEquiv m p
        (extChartAt (𝓡 d₁) p p)) r) (fun k z => f (φ k (w z))) (fun z => f (η (w z))) := by
  subst d₂
  obtain ⟨r,hr,jet⟩ := closedRegularSlice_transition_jets_near_point m g m' g' hm hg φ η cont
    (.of_forall row) joint p
  exact closedRegularSlice_observable_jets_near_point m g φ η (fun k => (row k).choose.contMDiff)
    sη p (joint p) r hr jet

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On a precompact overlap, the zero extension through the second physical
chart, pulled back through the first, converges in every derivative to the
limiting pulled-back test. The charts, row offset and coordinate neighborhood
are fixed before choosing any smooth observable. -/
theorem original_smooth_seed_jets_on_prescribed_overlap (σ : ℕ → ℕ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ interior A.lim.times) (hb : t ∈ interior B.lim.times)
    (U : Opens A.lim.Carrier) (V : Opens B.lim.Carrier) [Nonempty U] [Nonempty V]
    (S : Set A.lim.Carrier) (hS : IsCompact S) (hU : (U : Set A.lim.Carrier) ⊆ S)
    (overlap : ∀ p ∈ S, ∃ q ∈ V, A.lim.toSpaceTime (p, ⟨t, interior_subset ha⟩) =
      B.lim.toSpaceTime (q, ⟨t, interior_subset hb⟩)) :
    ∃ η : U → V, (∀ x, A.lim.toSpaceTime (x.val, ⟨t, interior_subset ha⟩) =
      B.lim.toSpaceTime ((η x).val, ⟨t, interior_subset hb⟩)) ∧
      ∃ (o : ℕ) (htA : ∀ k, t ∈ (A.chart (k + o)).times)
        (htB : ∀ k, t ∈ (B.chart (k + o)).times),
        let a k (x : U) := ((A.chart (k + o)).slice ⟨t, htA k⟩ (A.toCarrier (k + o) x.val)).val
        let b k y := ((B.chart (k + o)).slice ⟨t, htB k⟩ (B.toCarrier (k + o) y)).val
        let m := (A.lim.metric t).restrictOpen U
        ∀ p : U, let w := (extChartAt (𝓡 A.lim.dim) p).symm ∘ (metricChartEuclideanEquiv m p).symm
          ∃ r : ℝ, 0 < r ∧ ∀ f : B.lim.Carrier → ℝ, ContMDiff (𝓡 B.lim.dim) 𝓘(ℝ) ∞ f →
            MapCInfConvergenceOnCompacts (Metric.ball (metricChartEuclideanEquiv m p
              (extChartAt (𝓡 A.lim.dim) p p)) r) (fun k z => (b k).extend f 0 (a k (w z)))
              (fun z => f (η (w z)).val) := by
  classical
  obtain ⟨η,cη,eq,o,atime,btime,φ,da,db,dφ,row,hm,hg,joint⟩ :=
    P.original_strict_past_overlap_maps_and_moving_points σ A B t (interior_subset ha)
      (interior_subset hb) U V S hS hU overlap
  let dtA := P.original_strict_past_chart_dimension σ A (interior_subset ha)
    (Classical.arbitrary U).val
  let dtB := P.original_strict_past_chart_dimension σ B (interior_subset hb)
    (Classical.arbitrary V).val
  have ta : t ∈ A.lim.openTimes := ⟨interior_subset ha,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ha)⟩
  have tb : t ∈ B.lim.openTimes := ⟨interior_subset hb,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hb)⟩
  let vA := A.lim.toSliceManifold ta dtA ∘ (Subtype.val : U → _)
  let vB := B.lim.toSliceManifold tb dtB ∘ (Subtype.val : V → _)
  have hA := isLocalDiffeomorph_comp (A.lim.isLocalDiffeomorph_toSliceManifold ta dtA)
    (isLocalDiffeomorph_subtype_val (I := 𝓡 A.lim.dim) U)
  have hB := isLocalDiffeomorph_comp (B.lim.isLocalDiffeomorph_toSliceManifold tb dtB)
    (isLocalDiffeomorph_subtype_val (I := 𝓡 B.lim.dim) V)
  have agree : vB ∘ η = vA := by
    funext x
    apply SliceManifold.injective_toSlice (A.lim.times_subset ta.1)
    change B.lim.slice ⟨t, tb.1⟩ (η x).val = A.lim.slice ⟨t, ta.1⟩ x.val
    simpa only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] using (eq x).symm
  have sη : IsLocalDiffeomorph (𝓡 A.lim.dim) (𝓡 B.lim.dim) ∞ η := by
    intro x
    apply isLocalDiffeomorphAt_of_comp_right cη.continuousAt (hB (η x))
    change IsLocalDiffeomorphAt _ _ _ (vB ∘ η) x
    rw [agree]
    exact hA x
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 A.lim.dim) U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 B.lim.dim) V.isOpen)
  refine ⟨η,eq,o,atime,btime,?_⟩
  intro a b m p w
  obtain ⟨r,hr,cv⟩ := overlap_observable_jets_of_equal_dimension (dtA.trans dtB.symm) m
    ((B.lim.metric t).restrictOpen V) _ _ hm hg φ η cη sη.contMDiff
    (fun k => ⟨dφ k,(row k).2⟩) joint p
  refine ⟨r,hr,?_⟩
  intro f sf
  apply (cv (f ∘ Subtype.val) (sf.comp contMDiff_subtype_val)).congr_eventually Metric.isOpen_ball
  · filter_upwards [(tendsto_add_atTop_nat o).eventually B.eventually_embedding] with k emb
    have inj : Injective (b k) := fun _ _ eq => emb.2.1
      ((B.chart (k+o)).injective_slice _ (Subtype.ext eq))
    intro z _
    change (b k).extend f 0 (a k (w z)) = f (φ k (w z)).val
    rw [← show b k (φ k (w z)).val = a k (w z) from congrFun (row k).1 (w z),inj.extend_apply]
  · exact fun _ _ => rfl

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
