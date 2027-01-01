/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactChartSobolev
import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison

/-! Local chart almost-everywhere transport without global compactness. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Coordinate almost-everywhere properties pull back on relatively compact
chart domains of a possibly noncompact manifold. -/
theorem ae_chart_of_ae_local_compact
    (g : SmoothRiemannianMetric I M) (a : M) {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ Chart.chartTargetEuclid (I := I) a)
    {P : V → Prop} (hP : ∀ᵐ y ∂volume.restrict Ω, P y) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict
      ((chartAt H a).source ∩ (fun x => toEuclidean (E := E) (extChartAt I a x)) ⁻¹' Ω),
      P (toEuclidean (E := E) (extChartAt I a x)) := by
  let K := (extChartAt I a).symm '' ((toEuclidean (E := E)).symm '' closure Ω)
  have htarget : (toEuclidean (E := E)).symm '' closure Ω ⊆ (extChartAt I a).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hΩT hz
    rw [← hwz, ContinuousLinearEquiv.symm_apply_apply]
    exact hw
  have hK : IsCompact K :=
    (hΩc.image (toEuclidean (E := E)).symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) a).mono htarget)
  have hKs : K ⊆ (chartAt H a).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I a).map_target (htarget hy)
  let U := (chartAt H a).source ∩ (fun x => toEuclidean (E := E) (extChartAt I a x)) ⁻¹' Ω
  have hUK : U ⊆ K := by
    intro x hx
    refine ⟨extChartAt I a x, ⟨toEuclidean (E := E) (extChartAt I a x),
      subset_closure hx.2, ContinuousLinearEquiv.symm_apply_apply _ _⟩, ?_⟩
    exact (extChartAt I a).left_inv (by simpa only [extChartAt_source] using hx.1)
  rw [ae_restrict_iff' hΩ.measurableSet] at hP
  obtain ⟨N, hNsub, hN, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hn : ∀ᵐ y ∂(volume : Measure V), y ∉ N := measure_eq_zero_iff_ae_notMem.mp hNzero
  have hchart := Chart.ae_chart_of_volume g a hN.compl hn
  have hKae : ∀ᵐ x ∂(chartLocalMeasure g a).restrict K,
      x ∈ (chartAt H a).source → toEuclidean (E := E) (extChartAt I a x) ∉ N :=
    hchart.filter_mono (ae_mono Measure.restrict_le_self)
  rw [← riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g a hK hKs] at hKae
  have hUae := hKae.filter_mono (ae_mono (Measure.restrict_mono hUK le_rfl))
  have hUmeas : MeasurableSet U := by
    have hc : ContinuousOn (fun x => toEuclidean (E := E) (extChartAt I a x))
        (chartAt H a).source :=
      (toEuclidean (E := E)).continuous.comp_continuousOn (by
        simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) a)
    exact (hc.isOpen_inter_preimage (chartAt H a).open_source hΩ).measurableSet
  filter_upwards [hUae, ae_restrict_mem hUmeas] with x hx hxU
  by_contra hp
  exact hx hxU.1 (hNsub (fun h => hp (h hxU.2)))
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
