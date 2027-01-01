/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartDimension
import RicciFlow.Geometry.Measure.PartialIsometryDensity
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugateMeasure
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # Continuous native chart densities are the literal ordinary kernel -/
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

/-- Identification for any continuous nonnegative representation of the
actual distinguished measure in the native chart. The measure premise is
the exact conclusion of native chart-density production, not a convergence
or a pointwise kernel-identification premise. -/
theorem closedActualSliceChart_density_eq
    (hinterior : -((n : ℝ) + 1) < (t : ℝ)) {v : φ.Carrier → ℝ}
    (hv : Continuous v) (hv0 : ∀ y, 0 ≤ v y)
    (hν : (((closedPoleHeatPair hh n g hg p).conjugate.probability
      ⟨t, φ.times_subset t.2⟩).toMeasure).comap (φ.slice t) =
        (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).withDensity
          (fun y => ENNReal.ofReal (v y))) (y : φ.Carrier) :
    v y = heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth p h
      (closedActualSliceCoordinates hh n g hg p φ t ht y) t := by
  let : BorelSpace N := ⟨rfl⟩
  let F := (closedPoleHeatPair hh n g hg p).flow
  let τ : (closedPoleSlab n h hh).carrier := ⟨t, φ.times_subset t.2⟩
  let met : MetricSpace (F.Slice τ) := F.metric τ
  let ms : MeasurableSpace (F.Slice τ) := F.measurableSpace τ
  let : BorelSpace (F.Slice τ) := F.borelSpace τ
  let iso : F.Slice τ ≃ᵢ RiemannianSlice (g t) := closedPoleFullSliceIsometry hh n g hg p τ ht
  let e := iso.toHomeomorph.trans (RiemannianSlice.homeomorph (g t)).symm
  let μ := ((closedPoleHeatPair hh n g hg p).conjugate.probability τ).toMeasure
  let w := fun x => heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth p h x t
  have hdim := closedActualSliceChart_dim_eq hh n g hg p φ t ht hinterior y
  have hsmooth := closedActualSliceCoordinates_smooth_metric hh n g hg p φ t ht hdim
  have hlocal := closedActualSliceCoordinates_localDiffeomorph hh n g hg p φ t ht hdim
  have hacc : IsLeftAccumulationTime (closedPoleSlab n h hh).carrier (t : ℝ) :=
    isLeftAccumulationTime_of_Ioo_subset hinterior (fun s hs => ⟨hs.1.le, hs.2.le.trans ht.le⟩)
  have htop : h ∈ (closedPoleSlab n h hh).carrier := ⟨(φ.times_subset t.2).1.trans ht.le, le_rfl⟩
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    hg.locallySmooth (c := (t : ℝ)) (φ.times_subset t.2) h htop ht.le
  have hw : Continuous w := (KernelSmoothOn.contMDiff_spatial (I := 𝓘(ℝ, E))
    hK.smooth le_rfl ht le_rfl).continuous.comp (continuous_const.prodMk continuous_id)
  have hw0 : ∀ x, 0 ≤ w x := fun x => (hK.positive t h le_rfl ht le_rfl p x).le
  have hμ : μ.comap e.symm = (riemannianVolumeMeasure 𝓘(ℝ, E) N (g t)).withDensity
      (fun x => ENNReal.ofReal (w x)) := by
    exact (e.toMeasurableEquiv.comap_symm (μ := μ)).trans
      (closedActualSlice_probability_map hh n g hg p ⟨t, φ.times_subset t.2⟩ ht)
  have heq := RicciFlow.Geometry.Measure.eqOn_density_of_isLocalDiffeomorphOn
    (φ.metric t) (g t) isOpen_univ hlocal
    (fun a _ => hsmooth.2 a) μ (φ.measurableEmbedding_slice t.2 hacc)
    e.symm.toMeasurableEquiv.measurableEmbedding
    (fun x _ => by exact e.symm_apply_apply (φ.slice t x))
    (ENNReal.continuous_ofReal.comp hv) (ENNReal.continuous_ofReal.comp hw) hν hμ
  exact (ENNReal.ofReal_eq_ofReal_iff (hv0 y) (hw0 _)).mp (heq (mem_univ y))

/-- The density produced by native regular-chart conjugate regularity is
pointwise the actual ordinary heat kernel. Its measure and continuity
premises are discharged here from the native producer. -/
theorem closedActualSliceChart_native_density_eq
    (hinterior : -((n : ℝ) + 1) < (t : ℝ)) (htopen : (t : ℝ) ∈ φ.openTimes)
    (y : φ.Carrier) :
    let J := Ico (-((n : ℝ) + 1)) h
    let hJI : J ⊆ (closedPoleSlab n h hh).carrier := fun _ hs => ⟨hs.1, hs.2.le⟩
    let μ := (closedPoleHeatPair hh n g hg p).conjugate.restrict
      (closedPoleHeatPair hh n g hg p).flow hJI
    φ.chartConjugateDensity hJI ordConnected_Ico μ t y =
      heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth p h
        (closedActualSliceCoordinates hh n g hg p φ t ht y) t := by
  let J := Ico (-((n : ℝ) + 1)) h
  let hJI : J ⊆ (closedPoleSlab n h hh).carrier := fun _ hs => ⟨hs.1, hs.2.le⟩
  let μ := (closedPoleHeatPair hh n g hg p).conjugate.restrict
    (closedPoleHeatPair hh n g hg p).flow hJI
  have htJ : (t : ℝ) ∈ J := ⟨hinterior.le,ht⟩
  obtain ⟨r₀,htr₀,hr₀h⟩ := exists_between ht
  have hr₀J : r₀ ∈ J := ⟨hinterior.le.trans htr₀.le,hr₀h⟩
  obtain ⟨r,hrJ,hrφ,htr⟩ := exists_gt_mem_of_mem_nhdsWithin ordConnected_Ico
    htopen.2 hJI htJ hr₀J htr₀
  have hr : ∃ r, r ∈ J ∧ r ∈ φ.times ∧ (t : ℝ) < r := ⟨r,hrJ,hrφ,htr⟩
  exact closedActualSliceChart_density_eq hh n g hg p φ t ht hinterior
    (φ.continuous_chartConjugateDensity hJI ordConnected_Ico μ htJ t.2 hr)
    (φ.chartConjugateDensity_nonneg hJI ordConnected_Ico μ htJ t.2 hr)
    (φ.comap_eq_withDensity_chartConjugateDensity hJI ordConnected_Ico μ htJ t.2 hr) y

/-- The ordinary stage chart is a genuine smooth partial diffeomorphism
around the given native chart point, and its metric is the actual stage metric. -/
theorem exists_closedActualSliceChart
    (hinterior : -((n : ℝ) + 1) < (t : ℝ)) (y : φ.Carrier) :
    ∃ Φ : PartialDiffeomorph (𝓡 φ.dim) 𝓘(ℝ, E) φ.Carrier N ∞,
      y ∈ Φ.source ∧
      EqOn (closedActualSliceCoordinates hh n g hg p φ t ht) Φ Φ.source ∧
      ∀ x ∈ Φ.source, ∀ v w : TangentSpace (𝓡 φ.dim) x,
        (φ.metric t).inner x v w =
          (g t).inner (Φ x) (mfderiv (𝓡 φ.dim) 𝓘(ℝ, E) Φ x v)
            (mfderiv (𝓡 φ.dim) 𝓘(ℝ, E) Φ x w) := by
  have hdim := closedActualSliceChart_dim_eq hh n g hg p φ t ht hinterior y
  have hlocal := closedActualSliceCoordinates_localDiffeomorph hh n g hg p φ t ht hdim
  have hmetric := (closedActualSliceCoordinates_smooth_metric hh n g hg p φ t ht hdim).2
  obtain ⟨Φ,hy,hEq⟩ := hlocal ⟨y,mem_univ y⟩
  refine ⟨Φ,hy,hEq,fun x hx v w => ?_⟩
  have hev : (Φ : φ.Carrier → N) =ᶠ[𝓝 x]
      closedActualSliceCoordinates hh n g hg p φ t ht :=
    Filter.eventually_of_mem (Φ.open_source.mem_nhds hx) fun z hz => (hEq hz).symm
  rw [hev.mfderiv_eq,← hEq hx]
  exact (hmetric x v w).symm

end RicciFlow.VolumeDichotomy
