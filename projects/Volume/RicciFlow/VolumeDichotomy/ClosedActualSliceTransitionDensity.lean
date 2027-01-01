/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartDimension
import RicciFlow.Geometry.Measure.PartialIsometryDensity
import RicciFlow.VolumeDichotomy.ClosedRebasedKernelCoordinates
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # Identification of actual two-point transition densities in a closed row -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
  (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
  (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)
  (φ : (closedPoleHeatPair hh n g hg p).flow.RegularChart)
  (t : φ.times) (ht : (t : ℝ) < h)

/-- A continuous chart representative of the transition measure from any later
source point is the ordinary two-point kernel at that point, including poles
away from the original distinguished trajectory. -/
theorem closedActualSliceChart_transition_density_eq
    (u : (closedPoleSlab n h hh).carrier) (htu : (t : ℝ) < u)
    (z : (closedPoleHeatPair hh n g hg p).flow.Slice u)
    (hinterior : -((n : ℝ) + 1) < (t : ℝ)) {v : φ.Carrier → ℝ}
    (hv : Continuous v) (hv0 : ∀ y, 0 ≤ v y)
    (hν : ((closedPoleHeatPair hh n g hg p).flow.kernel
      ⟨t, φ.times_subset t.2⟩ u htu.le z).comap (φ.slice t) =
        (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
          (fun y => ENNReal.ofReal (v y))) (y : φ.Carrier) :
    v y = heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth z.val u
      (closedActualSliceCoordinates hh n g hg p φ t ht y) t := by
  let : BorelSpace N := ⟨rfl⟩
  let F := (closedPoleHeatPair hh n g hg p).flow
  let τ : (closedPoleSlab n h hh).carrier := ⟨t, φ.times_subset t.2⟩
  let met : MetricSpace (F.Slice τ) := F.metric τ
  let ms : MeasurableSpace (F.Slice τ) := F.measurableSpace τ
  let : BorelSpace (F.Slice τ) := F.borelSpace τ
  let iso : F.Slice τ ≃ᵢ RiemannianSlice (g t) := closedPoleFullSliceIsometry hh n g hg p τ ht
  let e := iso.toHomeomorph.trans (RiemannianSlice.homeomorph (g t)).symm
  let μ := F.kernel τ u htu.le z
  let w := fun x => heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth z.val u x t
  have hdim := closedActualSliceChart_dim_eq hh n g hg p φ t ht hinterior y
  have hsmooth := closedActualSliceCoordinates_smooth_metric hh n g hg p φ t ht hdim
  have hlocal := closedActualSliceCoordinates_localDiffeomorph hh n g hg p φ t ht hdim
  have hacc : IsLeftAccumulationTime (closedPoleSlab n h hh).carrier (t : ℝ) :=
    isLeftAccumulationTime_of_Ioo_subset hinterior (fun s hs => ⟨hs.1.le, hs.2.le.trans ht.le⟩)
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    hg.locallySmooth (c := (t : ℝ)) (φ.times_subset t.2) u u.2 htu.le
  have hw : Continuous w := (KernelSmoothOn.contMDiff_spatial (I := 𝓘(ℝ, E))
    hK.smooth le_rfl htu le_rfl).continuous.comp (continuous_const.prodMk continuous_id)
  have hw0 : ∀ x, 0 ≤ w x := fun x => (hK.positive t u le_rfl htu le_rfl z.val x).le
  have hμ : μ.comap e.symm = (riemannianVolumeMeasure 𝓘(ℝ, E) N (g t)).withDensity
      (fun x => ENNReal.ofReal (w x)) := by
    have hrow := closedPoleHeatPair_map_transition hh n g hg p τ u htu.le z
    exact (e.toMeasurableEquiv.comap_symm (μ := μ)).trans (hrow.trans
      (conjugateKernelMeasure_of_lt g
        (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) htu z.val))
  have heq := RicciFlow.Geometry.Measure.eqOn_density_of_isLocalDiffeomorphOn
    (φ.metric t) (g t) isOpen_univ hlocal
    (fun a _ => hsmooth.2 a) μ (φ.measurableEmbedding_slice t.2 hacc)
    e.symm.toMeasurableEquiv.measurableEmbedding
    (fun x _ => by exact e.symm_apply_apply (φ.slice t x))
    (ENNReal.continuous_ofReal.comp hv) (ENNReal.continuous_ofReal.comp hw) hν hμ
  exact (ENNReal.ofReal_eq_ofReal_iff (hv0 y) (hw0 _)).mp (heq (mem_univ y))

end RicciFlow.VolumeDichotomy
