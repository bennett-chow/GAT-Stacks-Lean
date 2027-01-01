/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction

/-! # Actual coordinate weighted mass on compact chart sets -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Geometry.Measure
open DifferentialGeometry DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual coordinate density converts the nonnegative integral on a compact
chart set exactly into Riemannian mass on its chart image. -/
theorem lintegral_chartDensity_comp_eq
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (u : M → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ y in K, ENNReal.ofReal (chartDensityOnE g p y) * u ((extChartAt I p).symm y)
      ∂modelHaar (E := E)) =
    ∫⁻ x in (extChartAt I p).symm '' K, u x ∂riemannianVolumeMeasure I M g := by
  classical
  let Q := (extChartAt I p).symm '' K
  have hQ : IsCompact Q := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) p).mono hKt)
  have hQs : Q ⊆ (chartAt H p).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I p).map_target (hKt hy)
  have hm (y : E) (hy : y ∈ (extChartAt I p).target) :
      (extChartAt I p).symm y ∈ Q ↔ y ∈ K := by
    constructor
    · rintro ⟨z, hz, heq⟩
      have hzy := (extChartAt I p).symm.injOn (hKt hz) hy heq
      exact hzy ▸ hz
    · exact fun hy => ⟨y, hy, rfl⟩
  change _ = ∫⁻ x in Q, u x ∂riemannianVolumeMeasure I M g
  rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g p hQ hQs]
  have heq := chartLocalMeasure_lintegral g p (hu.indicator hQ.measurableSet)
  rw [lintegral_indicator hQ.measurableSet] at heq
  rw [heq]
  calc
    _ = ∫⁻ y in (extChartAt I p).target,
        K.indicator (fun y => ENNReal.ofReal (chartDensityOnE g p y) *
          u ((extChartAt I p).symm y)) y ∂modelHaar (E := E) := by
      rw [lintegral_indicator hK.measurableSet, Measure.restrict_restrict_of_subset hKt]
    _ = _ := by
      apply setLIntegral_congr_fun (measurableSet_extChartAt_target (I := I) p)
      intro y hy
      dsimp only
      by_cases hk : y ∈ K
      · rw [indicator_of_mem hk, indicator_of_mem ((hm y hy).mpr hk)]
        rfl
      · rw [indicator_of_notMem hk, indicator_of_notMem (mt (hm y hy).mp hk), mul_zero]

/-- Coordinate weighted mass on a compact chart set is bounded by the global
Riemannian mass, with the actual volume density and no compactness of the manifold. -/
theorem lintegral_chartDensity_comp_le
    (g : SmoothRiemannianMetric I M) (p : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (u : M → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ y in K, ENNReal.ofReal (chartDensityOnE g p y) * u ((extChartAt I p).symm y)
      ∂modelHaar (E := E)) ≤ ∫⁻ x, u x ∂riemannianVolumeMeasure I M g := by
  rw [lintegral_chartDensity_comp_eq g p hK hKt u hu]
  exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

/-- The real-valued weighted mass on any subset of a compact chart set is
controlled by global mass. This applies to open coordinate balls contained in
a compact chart set, and uses the precise product in the slice-mass estimate. -/
theorem lintegral_ofReal_mul_chartDensity_le
    (g : SmoothRiemannianMetric I M) (p : M) {A K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) (hAK : A ⊆ K)
    (u : M → ℝ) (hu : Measurable u) :
    (∫⁻ y in A, ENNReal.ofReal (u ((extChartAt I p).symm y) * chartDensityOnE g p y)
      ∂modelHaar (E := E)) ≤ ∫⁻ x, ENNReal.ofReal (u x) ∂riemannianVolumeMeasure I M g := by
  calc
    _ ≤ ∫⁻ y in K, ENNReal.ofReal (u ((extChartAt I p).symm y) * chartDensityOnE g p y)
        ∂modelHaar (E := E) := lintegral_mono_set hAK
    _ = ∫⁻ y in K, ENNReal.ofReal (chartDensityOnE g p y) *
        ENNReal.ofReal (u ((extChartAt I p).symm y)) ∂modelHaar (E := E) := by
      apply lintegral_congr
      intro y
      rw [mul_comm]
      exact ENNReal.ofReal_mul (show 0 ≤ chartDensityOnE g p y from Real.sqrt_nonneg _)
    _ ≤ _ := lintegral_chartDensity_comp_le g p hK hKt _ (ENNReal.measurable_ofReal.comp hu)

/-- In the pinned Euclidean chart representation, the weighted coordinate mass
uses ordinary Euclidean volume with no untracked Haar normalization factor. -/
theorem lintegral_euclidean_chartDensity_le
    (g : SmoothRiemannianMetric I M) (p : M)
    {A K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hK : IsCompact K) (hKt : (toEuclidean (E := E)) ⁻¹' K ⊆ (extChartAt I p).target)
    (hAK : A ⊆ K) (u : M → ℝ) (hu : Measurable u) :
    (∫⁻ z in A, ENNReal.ofReal
      (u ((extChartAt I p).symm ((toEuclidean (E := E)).symm z)) *
        chartDensityOnE g p ((toEuclidean (E := E)).symm z))) ≤
      ∫⁻ x, ENNReal.ofReal (u x) ∂riemannianVolumeMeasure I M g := by
  let e := toEuclidean (E := E)
  have he : MeasurePreserving e (modelHaar (E := E)) volume :=
    ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩
  have hchange := he.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun z => ENNReal.ofReal (u ((extChartAt I p).symm (e.symm z)) *
      chartDensityOnE g p (e.symm z))) A
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hchange
  rw [← hchange]
  exact lintegral_ofReal_mul_chartDensity_le g p
    (e.toHomeomorph.isCompact_preimage.mpr hK) hKt (preimage_mono hAK) u hu

end RicciFlow.Geometry.Measure
