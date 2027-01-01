/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.SmoothSections
import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.SmoothAtlas

/-! The smooth atlas on the positive-radius region of a split cone. -/
noncomputable section
open Metric Manifold Set Filter WithLp
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone
open DifferentialGeometry
variable {k n : ℕ} {Z : Type*} [MetricSpace Z]
local notation "Axes" => EuclideanSpace ℝ (Fin k)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The part of the model where the link radius is strictly positive. -/
def positiveRegion (k : ℕ) (Z : Type*) [MetricSpace Z] : TopologicalSpace.Opens (SplitCone k Z) :=
  ⟨{x | ‖x.fst‖ ^ 2 < dist x vertex ^ 2},
    isOpen_lt ((WithLp.continuous_fst ..).norm.pow 2) ((continuous_id.dist continuous_const).pow 2)⟩

theorem mem_positiveRegion_iff (x : SplitCone k Z) :
    x ∈ positiveRegion k Z ↔ 0 < x.snd.radius := by
  change ‖x.fst‖ ^ 2 < dist x vertex ^ 2 ↔ _
  rw [dist_vertex_sq, lt_add_iff_pos_right, sq_pos_iff]
  exact ⟨fun h => lt_of_le_of_ne x.snd.radius_nonneg (Ne.symm h), fun h => h.ne'⟩

/-- Restrict an ambient exact model chart to an open subset with the induced distance. -/
def _root_.DifferentialGeometry.RiemannianModelChart.onOpen {X : Type*} [MetricSpace X]
    (U : TopologicalSpace.Opens X) (p : U) (C : RiemannianModelChart n (p : X)) :
    RiemannianModelChart n p where
  chart := (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).trans C.chart
  mem_source := ⟨mem_univ _, C.mem_source⟩
  modelMetric := C.modelMetric
  distance := fun x hx y hy => C.distance x.val hx.2 y.val hy.2

/-- The restricted chart has the original inverse wherever the restricted chart is defined. -/
theorem coe_onOpen_symm {X : Type*} [MetricSpace X] (U : TopologicalSpace.Opens X)
    (p : U) (C : RiemannianModelChart n (p : X)) {y : Euc n}
    (hy : y ∈ (C.onOpen U p).chart.target) :
    ((C.onOpen U p).chart.symm y : X) = C.chart.symm y := by
  exact (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).right_inv hy.2

/-- The native level parameters on the positive region form a smooth map in the
atlas of its original ambient distance charts. -/
theorem contMDiff_positiveRegion_levelParameters
    (A : ∀ p : positiveRegion k Z, RiemannianModelChart n (p : SplitCone k Z)) :
    letI := riemannianModelChartedSpace (fun p => (A p).onOpen _ p)
    ContMDiff (𝓡 n) 𝓘(ℝ, Axes × ℝ) ∞ (fun x : positiveRegion k Z => levelParameters x.val) := by
  let := riemannianModelChartedSpace (fun p => (A p).onOpen _ p)
  intro x
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ]
  let C := A x
  let D := C.onOpen (positiveRegion k Z) x
  change ContMDiffAt (𝓡 n) 𝓘(ℝ, Axes × ℝ) ∞
    (fun y => levelParameters ((D.chart.symm y).val)) (C.chart x.val)
  apply (contDiffAt_levelParameters C).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [D.chart.open_target.mem_nhds (D.chart.map_source D.mem_source)] with y hy
  exact congrArg levelParameters (coe_onOpen_symm _ x C hy)

end Metric.SplitCone
