/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartDimension
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # Ordinary Riemannian volume of a closed source's regular chart packings

On any open interior comparison window the canonical support inclusion
maps disjoint chart pieces to disjoint subsets of the original closed
manifold. This compares the native spacetime slice content directly with
ordinary volume, including when the original time slab has a left endpoint.
-/
noncomputable section
open Set Function MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Measure
open RicciFlow.Geometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff BigOperators ENNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
variable {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
  (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)

/-- Every open subset of a native source chart has the ordinary volume
of its image, even for an empty chart. -/
theorem closedActualSliceCoordinates_volume
    (φ : (closedPoleHeatPair hh n g hg p).flow.RegularChart)
    (t : φ.times) (ht : (t : ℝ) < h) (ha : -((n : ℝ) + 1) < (t : ℝ))
    {U : Set φ.Carrier} (hU : IsOpen U) :
    riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U =
      riemannianVolumeMeasure 𝓘(ℝ, E) N (g t)
        (closedActualSliceCoordinates hh n g hg p φ t ht '' U) := by
  rcases U.eq_empty_or_nonempty with hEmpty | ⟨x, _⟩
  · simp [hEmpty]
  have hd := closedActualSliceChart_dim_eq hh n g hg p φ t ht ha x
  exact riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (φ.metric t) (g t) _ (isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
      (closedActualSliceCoordinates_localDiffeomorph hh n g hg p φ t ht hd))
    (closedActualSliceCoordinates_openEmbedding hh n g hg p φ t ht ha).injective
    (fun y v w => ((closedActualSliceCoordinates_smooth_metric hh n g hg p φ t ht hd).2 y v w).symm)
    hU.measurableSet

/-- An injective slice map that preserves ordinary chart volumes on open pieces
bounds the intrinsic regular-part packing volume by the ambient measure. -/
theorem regularPart_sliceVolume_le_of_chart_volumes {I : Set ℝ} (F : MetricFlow.{u} I)
    (hc : I.OrdConnected) (hn : I.Nontrivial)
    (compat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (t : I) {X : Type*} [MeasurableSpace X] (μ : Measure X) (e : F.Slice t → X)
    (he : Injective e)
    (hopen : ∀ (c : F.RegularChart) (ht : (t : ℝ) ∈ c.times) (U : Set c.Carrier), IsOpen U →
      MeasurableSet ((fun y => e (c.slice ⟨t, ht⟩ y)) '' U))
    (hvol : ∀ (c : F.RegularChart) (ht : (t : ℝ) ∈ c.times) (U : Set c.Carrier), IsOpen U →
      riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t) U =
        μ ((fun y => e (c.slice ⟨t, ht⟩ y)) '' U))
    (A : Set F.regularPart) (V : Set X)
    (hV : ∀ (x : F.Slice t) (hx : (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart),
      ⟨⟨t, x⟩, hx⟩ ∈ A → e x ∈ V) :
    (F.regularPartSpacetime hc hn compat).sliceVolume t A ≤ μ V := by
  classical
  let S := F.regularPartSpacetime hc hn compat
  refine iSup_le fun k => iSup_le fun φ => iSup_le fun hφ => iSup_le fun times =>
    iSup_le fun U => iSup_le fun openU => iSup_le fun contained => iSup_le fun disjoint => ?_
  choose c heq using hφ
  have eq : φ = fun j => (c j).toRegularPartChart := funext fun j => (heq j).symm
  subst φ
  let q (j : Fin k) (y : (c j).Carrier) : F.Slice t := (c j).slice ⟨t, (times j).1⟩ y
  let B (j : Fin k) := (fun y => e (q j y)) '' U j
  let z (j : Fin k) (y : (c j).Carrier) := (c j).toRegularPartChart (y, ⟨t, times j⟩)
  have hz (j : Fin k) {y} (hy : y ∈ U j) : z j y ∈ S.chartSliceImage
      (c j).toRegularPartChart t (U j) := ⟨y, hy, times j, rfl⟩
  have hm (j : Fin k) : MeasurableSet (B j) := hopen (c j) (times j).1 _ (openU j)
  have hd : Pairwise (fun j l => Disjoint (B j) (B l)) := by
    intro j l hjl
    apply disjoint_left.mpr
    rintro x ⟨v, hv, rfl⟩ ⟨w, hw, hx⟩
    apply disjoint_left.mp (disjoint hjl) (hz j hv)
    have hzw : z l w = z j v := Subtype.ext (congrArg (fun y : F.Slice t =>
      (⟨t, y⟩ : F.SpaceTime)) (he hx))
    exact hzw ▸ hz l hw
  calc
    _ = ∑ j, μ (B j) := Finset.sum_congr rfl fun j _ => hvol (c j) (times j).1 _ (openU j)
    _ = μ (⋃ j, B j) := by rw [measure_iUnion hd hm, tsum_fintype]
    _ ≤ _ := measure_mono (iUnion_subset fun j => by
      rintro x ⟨y, hy, rfl⟩
      exact hV (q j y) (z j y).2 (contained j (hz j hy)))

/-- On a time restriction of the original support flow, its regular-part
slice volume is bounded by the ordinary volume of any set containing
the underlying points of that slice. The ordinary set may be nonmeasurable. -/
theorem originalWindow_regular_sliceVolume_le_ordinary
    {W : Set ℝ} (hW : W ⊆ (closedPoleSlab n h hh).carrier)
    (ho : IsOpen W) (hc : W.OrdConnected) (hn : W.Nontrivial)
    (hleft : ∀ q : W, IsLeftAccumulationTime W q)
    (t : W) (ht : (t : ℝ) < h) (ha : -((n : ℝ) + 1) < (t : ℝ)) :
    let F := (closedPoleHeatPair hh n g hg p).flow.restrict hW
    ∀ compat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart,
      ∀ (A : Set F.regularPart) (V : Set N),
      (∀ z ∈ A, (z.val.time : ℝ) = t → z.val.point.val ∈ V) →
        (F.regularPartSpacetime hc hn compat).sliceVolume t A ≤
          riemannianVolumeMeasure 𝓘(ℝ, E) N (g t) V := by
  intro F compat A V hV
  apply regularPart_sliceVolume_le_of_chart_volumes F hc hn compat t (X := N)
    (riemannianVolumeMeasure 𝓘(ℝ, E) N (g t)) (fun y => (y.val : N))
    Subtype.val_injective
  · intro c hs U hU
    let φ := c.liftTimeRestrictionOfLeftAccumulation (hJI := hW)
      (ho.preimage continuous_subtype_val) hleft
    let : TopologicalSpace φ.Carrier := φ.topologicalSpace
    exact ((closedActualSliceCoordinates_openEmbedding hh n g hg p φ ⟨t, hs⟩ ht ha).isOpenMap
      _ hU).measurableSet
  · intro c hs U hU
    let φ := c.liftTimeRestrictionOfLeftAccumulation (hJI := hW)
      (ho.preimage continuous_subtype_val) hleft
    exact closedActualSliceCoordinates_volume hh n g hg p φ ⟨t, hs⟩ ht ha hU
  · intro x hx hmem
    exact hV ⟨⟨t, x⟩, hx⟩ hmem rfl

end RicciFlow.VolumeDichotomy
