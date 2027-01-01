/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Hyperbolic.ThickPart
import DifferentialGeometry.Geometry.Hyperbolic.Truncation.NonemptyHG03
import DifferentialGeometry.Geometry.Curvature.Metric.SectionalIdentity

/-! # Thick marks and torus cusp ends of a finite-volume hyperbolic model -/

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Hyperbolic
open Riemannian.Topology (UniversalCover SemilocallySimplyConnectedSpace
  manifold_semilocallySimplyConnectedSpace)
open Set Filter
open scoped Manifold ENNReal Topology

namespace RicciFlowStacksProject.HyperbolicCores

universe u

/-- The book's metric has curvature -1/4. In the metric scaled to curvature -1,
project the lifts moved by at least δ by every nonidentity deck transformation. -/
def normalizedThickPart (H : FiniteVolumeHyperbolicModel.{u}) (δ : ℝ) : Set H.Carrier := by
  letI : Inhabited H.Carrier := ⟨H.basepoint⟩
  letI : LocallyPathConnectedSpace H.Carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) H.Carrier
  letI : SemilocallySimplyConnectedSpace H.Carrier :=
    manifold_semilocallySimplyConnectedSpace (I := 𝓡 3)
  let g := scaleMetric (1 / 4 : ℝ) (by norm_num) H.metric
  let lifted := UniversalCover.liftedMetric (I := 𝓡 3) g
  exact (UniversalCover.proj : UniversalCover H.Carrier → H.Carrier) ''
    {x | ∀ γ : FundamentalGroup H.Carrier (default : H.Carrier), γ ≠ 1 →
      ENNReal.ofReal δ ≤ riemannianEDistOf lifted x (γ • x)}

/-- Compactness holds for every positive displacement threshold. -/
theorem normalizedThickPart_isCompact (H : FiniteVolumeHyperbolicModel.{u})
    {δ : ℝ} (hδ : 0 < δ) :
    IsCompact (normalizedThickPart H δ) := by
  simpa only [normalizedThickPart, neg_neg] using
    isCompact_image_setOf_le_normalized_deck_displacement H.metric H.complete
      (-(1 / 4)) (by norm_num) H.basepoint
      (fun p => Curvature.metricRm04StandardAt_eq_of_sectionalCurvature_eq H.metric
        (-(1 / 4)) p (H.curvature p)) H.finite_volume δ hδ

/-- Actual comparison marks with a common positive threshold subconverge in that thick part. -/
theorem thick_marks_subconverge (H : FiniteVolumeHyperbolicModel.{u}) {δ : ℝ} (hδ : 0 < δ)
    (x : ℕ → H.Carrier) (hx : ∀ j, x j ∈ normalizedThickPart H δ) :
    ∃ z ∈ normalizedThickPart H δ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 z) := by
  let _ : TopologicalSpace.MetrizableSpace H.Carrier := Manifold.metrizableSpace (𝓡 3) H.Carrier
  exact (normalizedThickPart_isCompact H hδ).tendsto_subseq hx

/-- A truncation exists for every model; its compact connected core and finitely many
torus cusp embeddings exhaust the model, and its cusp count equals its number of ends. -/
theorem exists_compact_connected_cusp_core (H : FiniteVolumeHyperbolicModel.{u}) :
    ∃ T : HyperbolicTruncation H,
      IsCompact (range T.inclusion) ∧ IsConnected (range T.inclusion) ∧
      range T.inclusion ∪ (⋃ i, range (T.cuspMap i)) = univ ∧
      DifferentialGeometry.Geometry.Topology.endCount H.Carrier = (T.count : ℕ∞) := by
  obtain ⟨T⟩ := nonempty_hyperbolicTruncation_HG03 H
  let _ : ConnectedSpace T.core.Carrier := T.connected
  exact ⟨T, isCompact_range T.inclusion.continuous, isConnected_range T.inclusion.continuous,
    T.exhausts, T.endCount_eq_count⟩

end RicciFlowStacksProject.HyperbolicCores

#print axioms RicciFlowStacksProject.HyperbolicCores.normalizedThickPart_isCompact
#print axioms RicciFlowStacksProject.HyperbolicCores.thick_marks_subconverge
#print axioms RicciFlowStacksProject.HyperbolicCores.exists_compact_connected_cusp_core
