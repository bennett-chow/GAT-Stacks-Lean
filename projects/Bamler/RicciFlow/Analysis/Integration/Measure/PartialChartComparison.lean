/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianHausdorffTransport
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Topology.SigmaCompactOpen
import RicciFlow.Topology.Manifold.PartialChartFrontier

/-!
# Exact area and volume distortion under a controlled partial chart

Intrinsic distances on the open chart need not equal ambient distances.
Isometric-embedding Hausdorff transport resolves that distinction locally.
The estimates hold for every set, including sets with infinite boundary area.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [J.Boundaryless] in
/-- A pointwise metric upper bound on a chart gives the Hausdorff distortion
L^d on every subset of its source, without a global ambient-distance hypothesis. -/
theorem partial_chart_hausdorff_image_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Φ.source) {L : ℝ} (hL : 0 < L)
    (hmetric : ∀ x ∈ U, ∀ v : TangentSpace I x,
      h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v) ≤ L ^ 2 * g.inner x v v)
    (d : ℕ) {S : Set M} (hS : S ⊆ U) :
    riemannianHausdorffMeasure h d (Φ '' S) ≤
      ENNReal.ofReal L ^ d * riemannianHausdorffMeasure g d S := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let gU := g.restrictOpen U
  let f : U → N := fun x => Φ x
  let S' : Set U := Subtype.val ⁻¹' S
  let F := PartialDiffeomorph.toOpensDiffeo Φ hU
  have hf : ContMDiff I J ∞ f := by
    intro x
    rw [contMDiffAt_subtype_iff]
    exact Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hU x.property))
  have himm : ∀ x : U, Function.Injective (mfderiv I J f x) := by
    intro x
    rw [mfderiv_restrict_open]
    exact ((Φ.isLocalDiffeomorphAt I J ∞ (hU x.property)).mfderivToContinuousLinearEquiv
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)).injective
  let qU := h.pullback f hf himm
  have hemb : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.comp F.toHomeomorph.isEmbedding
  have himage : f '' S' = Φ '' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hS hx⟩, hx, rfl⟩
  have hval : (Subtype.val : U → M) '' S' = S := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hx
      exact ⟨⟨x, hS hx⟩, hx, rfl⟩
  have htarget : riemannianHausdorffMeasure qU d S' =
      riemannianHausdorffMeasure h d (Φ '' S) := by
    rw [← himage]
    apply image_riemannianHausdorffMeasure_eq_of_isometric_embedding qU h hf hemb
    intro x v w
    rfl
  have hsource : riemannianHausdorffMeasure gU d S' =
      riemannianHausdorffMeasure g d S := by
    rw [← hval]
    apply image_riemannianHausdorffMeasure_eq_of_isometric_embedding gU g
      (contMDiff_subtype_val (U := U)) Topology.IsEmbedding.subtypeVal
    intro x v w
    rw [mfderiv_subtype_val]
    rfl
  rw [← htarget, ← hsource]
  apply riemannianHausdorffMeasure_le_of_inner_le gU qU hL
  intro x v
  rw [SmoothRiemannianMetric.pullback_inner, mfderiv_restrict_open]
  exact hmetric x x.property v

omit [J.Boundaryless] in
/-- The reverse quadratic comparison controls source measure by image measure.
This uses intrinsic pullback measure, so no global inverse-distance bound is needed. -/
theorem partial_chart_hausdorff_le_image
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Φ.source) {L : ℝ} (hL : 0 < L)
    (hmetric : ∀ x ∈ U, ∀ v : TangentSpace I x,
      g.inner x v v ≤ L ^ 2 *
        h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v))
    (d : ℕ) {S : Set M} (hS : S ⊆ U) :
    riemannianHausdorffMeasure g d S ≤
      ENNReal.ofReal L ^ d * riemannianHausdorffMeasure h d (Φ '' S) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let gU := g.restrictOpen U
  let f : U → N := fun x => Φ x
  let S' : Set U := Subtype.val ⁻¹' S
  let F := PartialDiffeomorph.toOpensDiffeo Φ hU
  have hf : ContMDiff I J ∞ f := by
    intro x
    rw [contMDiffAt_subtype_iff]
    exact Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hU x.property))
  have himm : ∀ x : U, Function.Injective (mfderiv I J f x) := by
    intro x
    rw [mfderiv_restrict_open]
    exact ((Φ.isLocalDiffeomorphAt I J ∞ (hU x.property)).mfderivToContinuousLinearEquiv
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)).injective
  let qU := h.pullback f hf himm
  have hemb : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.comp F.toHomeomorph.isEmbedding
  have himage : f '' S' = Φ '' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hS hx⟩, hx, rfl⟩
  have hval : (Subtype.val : U → M) '' S' = S := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hx
      exact ⟨⟨x, hS hx⟩, hx, rfl⟩
  have htarget : riemannianHausdorffMeasure qU d S' =
      riemannianHausdorffMeasure h d (Φ '' S) := by
    rw [← himage]
    apply image_riemannianHausdorffMeasure_eq_of_isometric_embedding qU h hf hemb
    intro x v w
    rfl
  have hsource : riemannianHausdorffMeasure gU d S' =
      riemannianHausdorffMeasure g d S := by
    rw [← hval]
    apply image_riemannianHausdorffMeasure_eq_of_isometric_embedding gU g
      (contMDiff_subtype_val (U := U)) Topology.IsEmbedding.subtypeVal
    intro x v w
    rw [mfderiv_subtype_val]
    rfl
  rw [← htarget, ← hsource]
  apply riemannianHausdorffMeasure_le_of_inner_le qU gU hL
  intro x v
  rw [SmoothRiemannianMetric.pullback_inner, mfderiv_restrict_open]
  exact hmetric x x.property v

/-- Top-dimensional Hausdorff comparison is actual Riemannian volume comparison.
The proof retains ENNReal measures and does not convert infinite values to zero. -/
theorem partial_chart_volume_image_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Φ.source) {L : ℝ} (hL : 0 < L)
    (hmetric : ∀ x ∈ U, ∀ v : TangentSpace I x,
      h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v) ≤ L ^ 2 * g.inner x v v)
    {S : Set M} (hS : S ⊆ U) :
    riemannianVolumeMeasure J N h (Φ '' S) ≤
      ENNReal.ofReal L ^ n * riemannianVolumeMeasure I M g S := by
  rw [riemannianVolumeMeasure_eq_riemannianHausdorffMeasure,
    riemannianVolumeMeasure_eq_riemannianHausdorffMeasure]
  exact partial_chart_hausdorff_image_le g h Φ U hU hL hmetric n hS

omit [J.Boundaryless] in
/-- Actual boundary area comparison on any domain whose compact closure lies
inside the chart. The domain need not itself be closed. -/
theorem partial_chart_boundaryArea_le_image
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Φ.source) {L : ℝ} (hL : 0 < L)
    (hmetric : ∀ x ∈ U, ∀ v : TangentSpace I x,
      g.inner x v v ≤ L ^ 2 *
        h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v))
    {S : Set M} (hK : IsCompact (closure S)) (hS : closure S ⊆ U) :
    boundaryArea g S ≤ ENNReal.ofReal L ^ (n - 1) * boundaryArea h (Φ '' S) := by
  have he := RicciFlow.Topology.image_frontier_of_compact_closure
    Φ.toOpenPartialHomeomorph hK (hS.trans hU)
  change Φ '' frontier S = frontier (Φ '' S) at he
  have hh := partial_chart_hausdorff_le_image g h Φ U hU hL hmetric (n - 1)
    (frontier_subset_closure.trans hS)
  rw [he] at hh
  simpa only [boundaryArea, finrank_euclideanSpace, Fintype.card_fin] using hh

end RicciFlow.Analysis.Integration.Measure
