/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction

/-! # Uniform local-volume transfer to a compact chart

This uses the pinned noncompact chart restriction operator. Its norm is fixed
before the energy function, so it can subsequently be integrated in time.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ E)) → ℝ)

/-- Ordinary coordinate volume on a relatively compact chart is controlled
by physical volume on one compact spatial set. No compactness of the manifold
or global moment of the scalar function is required. -/
theorem exists_compact_chart_energy_transfer
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {Ω : Set EuStd}
    (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := E) '' (extChartAt 𝓘(ℝ, E) α).target) :
    ∃ C : Set M, IsCompact C ∧ C ⊆ (chartAt E α).source ∧
      ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ e : M → ℝ, Measurable e →
        IntegrableOn e C (riemannianVolumeMeasure 𝓘(ℝ, E) M g) →
        (∀ y, 0 ≤ e y) →
        (∫⁻ z in Ω, ENNReal.ofReal
          (e ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z)))) ≤
          A * ∫⁻ y in C, ENNReal.ofReal (e y)
            ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
  classical
  let x : EuStd → M := fun z =>
    (extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z)
  have htarget {z : EuStd} (hz : z ∈ closure Ω) :
      (toEuclidean (E := E)).symm z ∈ (extChartAt 𝓘(ℝ, E) α).target := by
    obtain ⟨y, hy, rfl⟩ := hΩs hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
  have hxc : ContinuousOn x (closure Ω) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) α).comp
      (toEuclidean (E := E)).symm.continuous.continuousOn (fun _ hz => htarget hz)
  let C := x '' closure Ω
  have hC : IsCompact C := hΩc.image_of_continuousOn hxc
  have hCs : C ⊆ (chartAt E α).source := by
    rintro y ⟨z, hz, rfl⟩
    simpa only [extChartAt_source] using
      (extChartAt 𝓘(ℝ, E) α).map_target (htarget hz)
  let R := chartRestrictionLp g α hΩ hΩc hΩs 1
  refine ⟨C, hC, hCs, ‖R‖ₑ, by finiteness, ?_⟩
  intro e he hei hen
  let F := C.indicator e
  have hFi : Integrable F (riemannianVolumeMeasure 𝓘(ℝ, E) M g) :=
    (integrable_indicator_iff hC.measurableSet).mpr hei
  have hF : MemLp F 1 (riemannianVolumeMeasure 𝓘(ℝ, E) M g) :=
    memLp_one_iff_integrable.mpr hFi
  let U := hF.toLp F
  have hU := chartRestrictionLp_coeFn g α hΩ hΩc hΩs 1 U
  have hU' := ae_chartInverse_of_ae g α hΩ hΩc hΩs (MemLp.coeFn_toLp hF)
  have hRU : (R U : EuStd → ℝ) =ᵐ[volume.restrict Ω] fun z => e (x z) := by
    filter_upwards [hU, hU', ae_restrict_mem hΩ] with z hz hz' hzΩ
    rw [hz, hz']
    exact indicator_of_mem (show x z ∈ C from ⟨z, subset_closure hzΩ, rfl⟩) e
  have hRn : ‖R U‖ₑ = ∫⁻ z in Ω, ENNReal.ofReal (e (x z)) := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hRU,
      eLpNorm_one_eq_lintegral_enorm ((Lp.memLp (R U)).aestronglyMeasurable.congr hRU)]
    simp only [Real.enorm_eq_ofReal (hen _)]
  have hUn : ‖U‖ₑ = ∫⁻ y in C, ENNReal.ofReal (e y)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g := by
    rw [Lp.enorm_toLp, eLpNorm_one_eq_lintegral_enorm hFi.aestronglyMeasurable,
      ← lintegral_indicator hC.measurableSet]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ C
    · simp only [F, indicator_of_mem hy, Real.enorm_eq_ofReal (hen y)]
    · simp only [F, indicator_of_notMem hy, enorm_zero]
  simpa only [hRn, hUn, x] using R.le_opENorm U

end RicciFlow.VolumeDichotomy
