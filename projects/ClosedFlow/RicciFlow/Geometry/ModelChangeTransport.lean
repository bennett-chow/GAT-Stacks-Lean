/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Topology.Manifold.LinearModelChange
import RicciFlow.Pseudolocality.CurvatureVolume.Pullback
import RicciFlow.Analysis.Heat.Evolving.KernelPullback

/-! # Reading an `E`-modelled Ricci flow in the model `ℝ^{dim E}`

A manifold `M` modelled on a finite-dimensional inner product space `E` is read in the
model `EuclideanSpace ℝ (Fin (finrank E))` through the linear isometry of the standard
orthonormal basis of `E`. The points of `M` are unchanged: `ModelChanged E M` is the type
`M` with its charts composed with that isometry (`LinearModelChange`), and the identity is a
smooth diffeomorphism `modelChangeDiffeomorph E M` between the two structures. A metric is
transported by the actual cross-model pullback (`modelChangedMetric`).

## Shared core (all proved here)

* `modelChangedMetric_edist`: the Riemannian distance is unchanged;
* `modelChangedMetric_volume`: the Riemannian volume measure is unchanged;
* `curvatureNorm_modelChanged`: the curvature norm `|Rm|` is unchanged;
* `isRicciFlowOn_modelChanged`: a Ricci flow on a nondegenerate closed slab is a Ricci flow;
* `isEvolvingHeatKernelOn_modelChanged`: the same kernel is a heat kernel of the transported
  flow on every time set on which the original is.

The model change of Bamler's metric flows built from these data is in
`RicciFlow.Bamler.MetricFlow.ModelChangeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Geometry.ModelChange

universe u uE

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The linear isometry `E ≃ ℝ^{dim E}` of the standard orthonormal basis of `E`. -/
def euclideanModelEquiv : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv

/-- The manifold `M` read in the model `ℝ^{dim E}`; the points of `M` are unchanged. -/
abbrev ModelChanged (M : Type u) : Type u := LinearModelChange M (euclideanModelEquiv E)

variable (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M]

instance instSigmaCompactSpaceModelChanged [SigmaCompactSpace M] :
    SigmaCompactSpace (ModelChanged E M) :=
  ‹SigmaCompactSpace M›

instance instIsManifoldModelChanged :
    IsManifold (𝓡 (Module.finrank ℝ E)) ∞ (ModelChanged E M) :=
  LinearModelChange.isManifold (euclideanModelEquiv E)

/-- The identity of points as a smooth diffeomorphism from the `ℝ^{dim E}` structure to
the `E` structure. -/
def modelChangeDiffeomorph :
    ModelChanged E M ≃ₘ⟮𝓡 (Module.finrank ℝ E), 𝓘(ℝ, E)⟯ M :=
  LinearModelChange.diffeomorph (euclideanModelEquiv E)

variable {E M}

/-- An `E`-model metric read in the model `ℝ^{dim E}` (actual cross-model pullback along
the identity). -/
def modelChangedMetric (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    SmoothRiemannianMetric (𝓡 (Module.finrank ℝ E)) (ModelChanged E M) :=
  Diffeomorph.pullbackMetricCross g (modelChangeDiffeomorph E M)

/-! ## Distance, volume and curvature -/

/-- The Riemannian distance is unchanged by the model change. -/
theorem modelChangedMetric_edist (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x y : ModelChanged E M) :
    riemannianEDistOf (modelChangedMetric g) x y = riemannianEDistOf g (x : M) (y : M) :=
  riemannianEDistOf_pullbackMetricCross g (modelChangeDiffeomorph E M) x y

section Volume
variable [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The Riemannian volume measure is unchanged by the model change. -/
theorem modelChangedMetric_volume (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    riemannianVolumeMeasure (𝓡 (Module.finrank ℝ E)) (ModelChanged E M)
        (modelChangedMetric g) = riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  have h := riemannianVolumeMeasure_pullback_cross g (modelChangeDiffeomorph E M)
  have hid : ((modelChangeDiffeomorph E M).symm : M → ModelChanged E M) = id := rfl
  rw [hid] at h
  exact h.trans (Measure.map_id (μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g))

/-- The curvature norm `|Rm|` is unchanged by the model change. -/
theorem curvatureNorm_modelChanged (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (x : ModelChanged E M) :
    RicciFlow.Pseudolocality.curvatureNorm (modelChangedMetric g) x =
      RicciFlow.Pseudolocality.curvatureNorm g (x : M) :=
  RicciFlow.Pseudolocality.curvatureNorm_pullbackCross g (modelChangeDiffeomorph E M) x

end Volume

/-! ## Ricci flow and heat kernel -/

section Flow

/-- A Ricci flow on a nondegenerate closed slab is a Ricci flow in the model `ℝ^{dim E}`. -/
theorem isRicciFlowOn_modelChanged {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ}
    (hab : a < b) (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b)) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn (fun t => modelChangedMetric (g t)) (Icc a b) :=
  RicciFlow.Pseudolocality.isRicciFlowOn_pullbackCross (M := ModelChanged E M)
    (N := M) hab hg (modelChangeDiffeomorph E M)

variable [CompactSpace M]

/-- The slice volumes are unchanged by the model change. -/
theorem sliceVolume_modelChanged (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (t : ℝ) :
    sliceVolume (fun s => modelChangedMetric (g s)) t = sliceVolume g t :=
  modelChangedMetric_volume (g t)

/-- The same kernel is a heat kernel of the model-changed flow. -/
theorem isEvolvingHeatKernelOn_modelChanged {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {V : Set ℝ} {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn g V K)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g V) :
    IsEvolvingHeatKernelOn (fun t => modelChangedMetric (g t)) V
      (K : KernelFunction (ModelChanged E M)) :=
  hK.pullbackCross hg (modelChangeDiffeomorph E M)

end Flow

end RicciFlow.Geometry.ModelChange
