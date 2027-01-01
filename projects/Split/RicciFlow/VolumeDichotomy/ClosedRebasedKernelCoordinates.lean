/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedKernelSliceRebase
import RicciFlow.VolumeDichotomy.ClosedKernelScaling
import RicciFlow.VolumeDichotomy.TangentKernelMap

/-! # The closed kernels in ordinary coordinates after changing the pole and the scale

The distinguished probability is based at the new pole. The transition
identities allow every later spatial point. Both use the same ordinary
closed flow and the actual affine time change.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance {I : Set ℝ} (F : MetricFlow.{u} I) (s : I) :
    MeasurableSpace (F.Slice s) := F.measurableSpace s
private local instance {I : Set ℝ} (F : MetricFlow.{u} I) (s : I) :
    BorelSpace (F.Slice s) := F.borelSpace s

variable {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
  (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)
private abbrev row := closedPoleHeatPair hh n g hg p
private abbrev K := heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth

private abbrev ordinary := evolvingMetricFlowOfSuperRicciFlowOn ordConnected_Icc
  (metricFamilySmoothOn_of_forall_locallySmooth hg.locallySmooth)
  (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
  (hg.isSuperRicciFlowOn.mono interior_subset)
private local instance (s : (closedPoleSlab n h hh).carrier) :
    MeasurableSpace ((row hh n g hg p).flow.Slice s) :=
  (row hh n g hg p).flow.measurableSpace s
private local instance (s : (closedPoleSlab n h hh).carrier) :
    MetricSpace ((ordinary hh n g hg).Slice s) := (ordinary hh n g hg).metric s
private local instance (s : (closedPoleSlab n h hh).carrier) :
    MeasurableSpace ((ordinary hh n g hg).Slice s) :=
  (ordinary hh n g hg).measurableSpace s
private local instance (s : (closedPoleSlab n h hh).carrier) :
    CompactSpace ((ordinary hh n g hg).Slice s) :=
  RiemannianSlice.instCompactSpace (g s)

/-- The support inclusion transports the closed pair's transition kernel
to the ordinary conjugate measure, including at zero time separation. -/
theorem closedPoleHeatPair_map_transition
    (s t : (closedPoleSlab n h hh).carrier) (hst : s ≤ t)
    (x : (row hh n g hg p).flow.Slice t) :
    ((row hh n g hg p).flow.kernel s t hst x).map (fun y => (y.val : N)) =
      conjugateKernelMeasure g (K hh n g hg) t x.val s := by
  rcases hst.eq_or_lt with rfl | hst'
  · change (((row hh n g hg p).flow.kernel s s le_rfl) x).map (fun y => (y.val : N)) = _
    have hmeas : Measurable (fun y : (row hh n g hg p).flow.Slice s => (y.val : N)) :=
      measurable_subtype_coe
    rw [(row hh n g hg p).flow.kernel_refl,Kernel.id_apply,
      Measure.map_dirac' hmeas,conjugateKernelMeasure_self]
  · rw [conjugateKernelMeasure_of_lt g (K hh n g hg) hst' x.val]
    ext A hA
    rw [withDensity_apply _ hA]
    exact superRicciFlowHeatKernelPair_map_kernel (M := N) ordConnected_Icc
      (metricFamilySmoothOn_of_forall_locallySmooth hg.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
        hg.locallySmooth)
      (hg.isSuperRicciFlowOn.mono interior_subset)
      (isGreatest_Icc (by have := Nat.cast_nonneg (α := ℝ) n; linarith)) p hst' x A

variable (b : (row hh n g hg p).times) (z : (row hh n g hg p).flow.Slice b)
  (c : ℝ≥0) [NeZero c]
private abbrev based := (row hh n g hg p).flow.rescaledPointedPair b z c

/-- Actual distinguished probability on the based rescaling, at any of
its strict-past times, in the original closed manifold coordinates. -/
theorem rebasedClosed_map_probability_to_manifold (s : (based hh n g hg p b z c).times) :
    ((based hh n g hg p b z c).conjugate.probability s).toMeasure.map
        (fun y => (y.val.val.val : N)) =
      conjugateKernelMeasure g (K hh n g hg) b z.val (b + (s : ℝ)/(c:ℝ)^2) := by
  let P := row hh n g hg p
  let σ := rescaledPointedOldTime P.flow b z c s
  let t : P.times := ⟨σ,σ.property.1⟩
  let π := fun y : (based hh n g hg p b z c).flow.Slice s => (y.val.val : P.flow.Slice t)
  have hπ : Measurable π := (continuous_subtype_val.comp ScaledMetric.continuous_val).measurable
  have hv : Measurable (fun y : P.flow.Slice t => (y.val : N)) := by
    change Measurable (Subtype.val : {y : N // _} → N)
    exact measurable_subtype_coe
  calc
    _ = (((based hh n g hg p b z c).conjugate.probability s).toMeasure.map π).map
        (fun y : P.flow.Slice t => (y.val : N)) := by
      simpa only [Function.comp_def,π] using!
        (Measure.map_map hv hπ
          (μ := ((based hh n g hg p b z c).conjugate.probability s).toMeasure)).symm
    _ = (P.flow.kernel t b σ.property.2.le z).map
        (fun y : P.flow.Slice t => (y.val : N)) := by
      exact congrArg (Measure.map (fun y : P.flow.Slice t => (y.val : N)))
        (rescaledPointedPair_map_probability P.flow b z c s)
    _ = _ := by
      simpa only [t,σ,rescaledPointedOldTime_coe] using!
        closedPoleHeatPair_map_transition hh n g hg p t b σ.property.2.le z

/-- Every transition of the based rescaling has the original ordinary
closed kernel at its own pole and the two affine old times. -/
theorem rebasedClosed_map_transition_to_manifold
    (s t : (based hh n g hg p b z c).times) (hst : s ≤ t)
    (x : (based hh n g hg p b z c).flow.Slice t) :
    ((based hh n g hg p b z c).flow.kernel s t hst x).map (fun y => (y.val.val.val : N)) =
      conjugateKernelMeasure g (K hh n g hg)
        (b+(t : ℝ)/(c:ℝ)^2) x.val.val.val (b+(s : ℝ)/(c:ℝ)^2) := by
  let P := row hh n g hg p
  let σ := fun u => rescaledPointedOldTime P.flow b z c u
  let old := fun u => (⟨σ u,(σ u).property.1⟩ : P.times)
  let π := fun y : (based hh n g hg p b z c).flow.Slice s => (y.val.val : P.flow.Slice (old s))
  have hπ : Measurable π := (continuous_subtype_val.comp ScaledMetric.continuous_val).measurable
  have hv : Measurable (fun y : P.flow.Slice (old s) => (y.val : N)) := by
    change Measurable (Subtype.val : {y : N // _} → N)
    exact measurable_subtype_coe
  calc
    _ = (((based hh n g hg p b z c).flow.kernel s t hst x).map π).map
        (fun y : P.flow.Slice (old s) => (y.val : N)) := by
      simpa only [Function.comp_def,π] using!
        (Measure.map_map hv hπ
          (μ := (based hh n g hg p b z c).flow.kernel s t hst x)).symm
    _ = (P.flow.kernel (old s) (old t)
        (rescaledPointedOldTime_le P.flow b z c s t hst) x.val.val).map
        (fun y : P.flow.Slice (old s) => (y.val : N)) := by
      exact congrArg (Measure.map (fun y : P.flow.Slice (old s) => (y.val : N)))
        (rescaledPointedPair_map_kernel P.flow b z c s t hst x)
    _ = _ := by
      simpa only [old,σ,rescaledPointedOldTime_coe] using!
        closedPoleHeatPair_map_transition hh n g hg p (old s) (old t)
          (rescaledPointedOldTime_le P.flow b z c s t hst) x.val.val

end RicciFlow.VolumeDichotomy
