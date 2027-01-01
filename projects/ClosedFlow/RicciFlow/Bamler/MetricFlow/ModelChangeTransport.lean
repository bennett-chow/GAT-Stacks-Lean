/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.ModelChangeTransport
import RicciFlow.Bamler.MetricFlow.RicciFlowOn
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.Entropy.NashPullback
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # Bamler's metric flow of an `E`-modelled Ricci flow, read in `ℝ^{dim E}`

The metric flow `metricFlowOfRicciFlowOn` of an `E`-modelled Ricci flow `(M, g_t)` with heat
kernel `K` and the metric flow of the same flow read in the model `ℝ^{dim E}`
(`RicciFlow.Geometry.ModelChange.modelChangedMetric`, same points, same kernel) are flow
isometric through the identity of points (`modelChangeFlowIsometry`). The Nash entropy and the
curvature radius are unchanged (`pointedNashEntropy_modelChanged`,
`curvatureRadius_modelChanged`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal

namespace Bamler.SmoothFlow

universe u uE

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

/-- The Nash entropy is unchanged by the model change. -/
theorem pointedNashEntropy_modelChanged (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : KernelFunction M) (s t : ℝ) (x : M) :
    RicciFlow.Bamler.Entropy.pointedNashEntropy (fun r => modelChangedMetric (g r))
        (K : KernelFunction (ModelChanged E M)) s t (x : ModelChanged E M) =
      RicciFlow.Bamler.Entropy.pointedNashEntropy g K s t x :=
  RicciFlow.Bamler.Entropy.pointedNashEntropy_pullbackCross g K
    (modelChangeDiffeomorph E M) s t x

/-- A solution read in the model `ℝ^{dim E}`. -/
def modelChangedSolution {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) :
    SolutionOn (I := 𝓡 (Module.finrank ℝ E)) (M := ModelChanged E M) D where
  base := { metric := fun t => modelChangedMetric (S.base.metric t) }

omit [CompactSpace M] in
@[simp] theorem modelChangedSolution_metric {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (t : ℝ) :
    (modelChangedSolution S).base.metric t = modelChangedMetric (S.base.metric t) :=
  rfl

/-- The curvature radius is unchanged by the model change. -/
theorem curvatureRadius_modelChanged {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (x : M) (t : ℝ) :
    curvatureRadius (modelChangedSolution S) (x : ModelChanged E M) t =
      curvatureRadius S x t := by
  have hd : (fun s => riemannianEDistOf ((modelChangedSolution S).base.metric s)) =
      fun s => riemannianEDistOf (S.base.metric s) := by
    funext s a b
    exact modelChangedMetric_edist (S.base.metric s) a b
  have hF : (fun s (y : ModelChanged E M) => Real.sqrt (Tensor0SBundle.normSq0S
        ((modelChangedSolution S).base.metric s) y 4
        ((modelChangedSolution S).base.rm04 s y))) =
      fun s (y : M) => Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric s) y 4
        (S.base.rm04 s y)) := by
    funext s y
    exact curvatureNorm_modelChanged (S.base.metric s) y
  unfold curvatureRadius
  rw [hd, hF]
  rfl

variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M} {J : Set ℝ}

instance instNeZeroFinrankModelChanged :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- **The model change of Bamler's metric flow.** The metric flow of an `E`-modelled Ricci
flow and that of the same flow read in `ℝ^{dim E}` are flow isometric through the identity
of points. -/
def modelChangeFlowIsometry (hJ : OrdConnected J)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) (hK : IsEvolvingHeatKernelOn g J K)
    (hflow' : RicciFlow.Geometry.Flow.IsRicciFlowOn (fun t => modelChangedMetric (g t)) J)
    (hK' : IsEvolvingHeatKernelOn (fun t => modelChangedMetric (g t)) J
      (K : KernelFunction (ModelChanged E M))) :
    MetricFlow.FlowIsometry (metricFlowOfRicciFlowOn hJ hflow' hK')
      (metricFlowOfRicciFlowOn hJ hflow hK) where
  slice t :=
    { toEquiv := Equiv.refl M
      isometry_toFun := fun x y =>
        (modelChangedMetric_edist (g t) x y).symm }
  map_kernel s t hst x := by
    have h1 := metricFlowOfRicciFlowOn_kernel hJ hflow' hK' hst x
    have h2 := metricFlowOfRicciFlowOn_kernel hJ hflow hK hst x
    have h3 : conjugateKernelMeasure (fun r => modelChangedMetric (g r))
        (K : KernelFunction (ModelChanged E M)) t x s = conjugateKernelMeasure g K t x s := by
      unfold conjugateKernelMeasure
      rw [sliceVolume_modelChanged]
      rfl
    change Measure.map id _ = _
    erw [h1, h2, h3]
    exact Measure.map_id

@[simp] theorem modelChangeFlowIsometry_slice_apply (hJ : OrdConnected J)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) (hK : IsEvolvingHeatKernelOn g J K)
    (hflow' : RicciFlow.Geometry.Flow.IsRicciFlowOn (fun t => modelChangedMetric (g t)) J)
    (hK' : IsEvolvingHeatKernelOn (fun t => modelChangedMetric (g t)) J
      (K : KernelFunction (ModelChanged E M))) (t : J)
    (x : (metricFlowOfRicciFlowOn hJ hflow' hK').Slice t) :
    ((modelChangeFlowIsometry hJ hflow hK hflow' hK').slice t x : M) = (x : M) :=
  rfl

end Bamler.SmoothFlow
