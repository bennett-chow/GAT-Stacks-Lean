/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of coordinate averages with smooth resolution volume.
-/
import RicciFlow.Analysis.Complex.ComplexMixedTraceVolume

/-! # A single volume bound on a compact part of a holomorphic chart

The volume in the chart is the Gram density times the Haar measure of
the same real basis. The reciprocal of a positive lower bound for that
density works for all balls contained in the prescribed compact set.
The inverse chart only needs to be measurable on its domain.
-/

noncomputable section
open Set Filter Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology ENNReal
open private chartParam from RicciFlow.Analysis.Complex.ComplexMixedTraceVolume

namespace MMPCheck

private theorem chart_lower_density {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    [T2Space E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure M) (ρ : Measure E) (c : OpenPartialHomeomorph M E) (D : E → ℝ)
    (hv : (ν.restrict c.source).map c =
      (ρ.restrict c.target).withDensity (fun z => ENNReal.ofReal (D z)))
    (hd : ContinuousOn D c.target) (hp : ∀ z ∈ c.target, 0 < D z)
    {K : Set E} (hK : IsCompact K) (hsub : K ⊆ c.target) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : Set E, B ⊆ K →
      (ρ.restrict B).map c.symm ≤ ENNReal.ofReal a • ν := by
  obtain ⟨d, hd₀, hle⟩ := hK.exists_forall_le' (hd.mono hsub) (fun z hz => hp z (hsub hz))
  let τ := (ρ.restrict c.target).withDensity (fun z => ENNReal.ofReal (D z))
  have hi : AEMeasurable c.symm τ :=
    (c.continuousOn_symm.aemeasurable c.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hmap : τ.map c.symm = ν.restrict c.source := by
    have hf : AEMeasurable c (ν.restrict c.source) :=
      c.continuousOn.aemeasurable c.open_source.measurableSet
    have hg : AEMeasurable c.symm ((ν.restrict c.source).map c) := by
      rw [hv]
      exact hi
    have he : c.symm ∘ c =ᵐ[ν.restrict c.source] id := by
      filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hx
      exact c.left_inv hx
    unfold τ
    rw [← hv, AEMeasurable.map_map_of_aemeasurable hg hf, Measure.map_congr he, Measure.map_id]
  have hdom : ρ.restrict K ≤ ENNReal.ofReal d⁻¹ • τ := by
    have he : (ρ.restrict c.target).withDensity (K.indicator 1) = ρ.restrict K := by
      rw [withDensity_indicator_one hK.measurableSet, Measure.restrict_restrict_of_subset hsub]
    rw [← he]
    unfold τ
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ K
    · simp only [indicator_of_mem hz, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      rw [← ENNReal.ofReal_mul (inv_pos.mpr hd₀).le]
      simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal ((one_le_inv_mul₀ hd₀).mpr (hle z hz))
    · rw [indicator_of_notMem hz]
      exact zero_le
  refine ⟨d⁻¹, inv_pos.mpr hd₀, ?_⟩
  intro B hB
  have h := (Measure.restrict_mono_set ρ hB).trans hdom
  refine (Measure.map_mono_of_aemeasurable h (hi.smul_measure _)).trans ?_
  rw [Measure.map_smul _ hi, hmap, ← Measure.restrict_smul]
  exact Measure.restrict_le_self

attribute [local instance] ComplexManifold.realIsManifold
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same coefficient controls the inverse images of coordinate
balls of arbitrary radii and centers, as long as they stay inside K. -/
theorem chart_lower_volume (h : SmoothRiemannianMetric II M) (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas IC ∞ M) {m : ℕ} (e : Module.Basis (Fin m) ℝ E)
    {K : Set E} (hK : IsCompact K) (hsub : K ⊆ c.target) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : Set E, B ⊆ K →
      (e.addHaar.restrict B).map c.symm ≤ ENNReal.ofReal a • riemannianVolumeMeasure II M h := by
  refine chart_lower_density _ _ c (MixedTrace.chartGramDensity h c e)
    (MixedTrace.map_riemannianVolumeMeasure_chart h c hc e)
    (MixedTrace.chartGramDensity_continuousOn h c hc e) ?_ hK hsub
  intro z hz
  let L := paramDerivEquiv (chartParam c hc) hz
  let B := e.map L.toLinearEquiv
  have hD : MixedTrace.chartGramDensity h c e z =
      Real.sqrt (MixedTrace.metricGram h (c.symm z) B).det := rfl
  rw [hD]
  exact Real.sqrt_pos.mpr (MixedTrace.metricGram_posDef h (c.symm z) B).det_pos

/-- Specialize to the real model measure used in physical chart integrals. -/
theorem chart_lower_modelHaar (h : SmoothRiemannianMetric II M)
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas IC ∞ M)
    {K : Set E} (hK : IsCompact K) (hsub : K ⊆ c.target) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : Set E, B ⊆ K →
      ((modelHaar : Measure E).restrict B).map c.symm ≤
        ENNReal.ofReal a • riemannianVolumeMeasure II M h :=
  chart_lower_volume h c hc (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) hK hsub

end MMPCheck
end
