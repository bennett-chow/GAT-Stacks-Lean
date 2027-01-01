/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrientedMetricChartExistence
public import Smoothability.Topology.SimplyConnectedBundleOrientation
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Metrics, orientations, and normalized charts of actual tangent bundles

A smooth rank-four real vector bundle over a simply connected boundaryless manifold
has a metric, an actual continuous bundle orientation, and normalized charts of its
original total-space topology. The metric is constructed by partitions of unity;
the orientation is constructed by lifting the identity to the orientation covering.
Local path connectedness follows from the given boundaryless manifold charts.

The compact tangent-bundle corollaries assume no metric, orientation, normalized
chart family, or separate finite-dimensionality witness. Rank four supplies finite
dimensionality. The quadratic form in every chart is that of the same chosen metric.
-/

public section
noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff

namespace Smoothability

section VectorBundle

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [SigmaCompactSpace B] [SimplyConnectedSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- A rank-four `C^n` real vector bundle has a `C^n` metric, an actual orientation,
and normalized original charts. All three are constructed from the stated hypotheses. -/
theorem exists_contMDiffRiemannianMetric_orientation_charts_of_simplyConnected
    (n : ℕ∞) [ContMDiffVectorBundle n F E IB] (hF : Module.finrank ℝ F = 4) :
    ∃ g : ContMDiffRiemannianMetric IB n F E,
      ∃ o : VectorBundleOrientation F E (Fin 4),
        ∀ x : B, ∃ c : OrientedMetricBundleChart F E
          (fun y => (g.inner y).toBilinForm.toQuadraticMap) o, x ∈ c.chart.baseSet := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  let : LocallyPathConnectedSpace HB := IB.toHomeomorph.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace HB B
  let : ∀ y, ContinuousSMul ℝ (E y) :=
    fun y => vectorBundle_fiber_continuousSMul ℝ F E y
  let : ∀ y, ContinuousConstSMul ℝ (E y) := fun y => inferInstance
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric
    (IB := IB) (n := n) (F := F) (E := E)
  obtain ⟨o⟩ := nonempty_vectorBundleOrientation_of_simplyConnected
    (F := F) (E := E) (ι := Fin 4) (by simpa only [Fintype.card_fin] using hF.symm)
  refine ⟨g, o, fun x => ?_⟩
  simpa only [ContMDiffRiemannianMetric.toContinuousRiemannianMetric] using
    exists_orientedMetricBundleChart_of_continuousRiemannianMetric
      hF g.toContinuousRiemannianMetric o x

/-- The continuous-metric form of the construction, retaining the given fibre and
total-space topologies and one common metric and orientation for all local charts. -/
theorem exists_continuousRiemannianMetric_orientation_charts_of_simplyConnected
    (n : ℕ∞) [ContMDiffVectorBundle n F E IB] (hF : Module.finrank ℝ F = 4) :
    ∃ g : ContinuousRiemannianMetric F E,
      ∃ o : VectorBundleOrientation F E (Fin 4),
        ∀ x : B, ∃ c : OrientedMetricBundleChart F E
          (fun y => (g.inner y).toBilinForm.toQuadraticMap) o, x ∈ c.chart.baseSet := by
  obtain ⟨g, o, hc⟩ :=
    exists_contMDiffRiemannianMetric_orientation_charts_of_simplyConnected
      (IB := IB) (E := E) n hF
  refine ⟨g.toContinuousRiemannianMetric, o, fun x => ?_⟩
  simpa only [ContMDiffRiemannianMetric.toContinuousRiemannianMetric] using hc x

end VectorBundle

section TangentBundle

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]

/-- The original tangent bundle of a simply connected compact Hausdorff smooth
four-manifold without boundary has a smooth metric, an actual bundle orientation,
and normalized charts at every point. No orientability or chart-existence grant is used. -/
theorem exists_tangent_contMDiffRiemannianMetric_orientation_charts
    (hF : Module.finrank ℝ F = 4) :
    ∃ g : ContMDiffRiemannianMetric I ∞ F (TangentSpace I : M → Type),
      ∃ o : VectorBundleOrientation F (TangentSpace I : M → Type) (Fin 4),
        ∀ x : M, ∃ c : OrientedMetricBundleChart F (TangentSpace I : M → Type)
          (fun y => (g.inner y).toBilinForm.toQuadraticMap) o, x ∈ c.chart.baseSet := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  exact exists_contMDiffRiemannianMetric_orientation_charts_of_simplyConnected
    (IB := I) (E := (TangentSpace I : M → Type)) (⊤ : ℕ∞) hF

/-- A genuine continuous tangent metric, actual tangent orientation, and normalized
original tangent charts exist under the stated smooth-manifold hypotheses. -/
theorem exists_tangent_continuousRiemannianMetric_orientation_charts
    (hF : Module.finrank ℝ F = 4) :
    ∃ g : ContinuousRiemannianMetric F (TangentSpace I : M → Type),
      ∃ o : VectorBundleOrientation F (TangentSpace I : M → Type) (Fin 4),
        ∀ x : M, ∃ c : OrientedMetricBundleChart F (TangentSpace I : M → Type)
          (fun y => (g.inner y).toBilinForm.toQuadraticMap) o, x ∈ c.chart.baseSet := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  exact exists_continuousRiemannianMetric_orientation_charts_of_simplyConnected
    (IB := I) (E := (TangentSpace I : M → Type)) (⊤ : ℕ∞) hF

end TangentBundle
end Smoothability
