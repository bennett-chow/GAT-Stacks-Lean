/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration

/-! # The area formula on a compact parameter set, for arbitrary integrands

`lintegral_image_compact_eq`: for `f : E → M` of class `C¹` on an open `U` and injective on a
compact `B ⊆ U`, and for **every** `φ : M → [0, ∞]` (measurable or not),
`∫_{f(B)} φ dvol_g = ∫_B √det(f^* g) · (φ ∘ f) dx`.

The measurable version is `lintegral_image_eq_lintegral_paramDensity_mul`. On a compact
parameter set `f|_B` is a closed embedding, hence a measurable embedding, so the change of
variables holds for lower integrals as well. This is used for kernel densities whose
measurability is not part of the data (`LimitRowSpacetimeMass.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The area formula on a compact parameter set, for an arbitrary integrand.** -/
theorem lintegral_image_compact_eq (g : SmoothRiemannianMetric I M) {f : E → M} {U B : Set E}
    (hU : IsOpen U) (hB : IsCompact B) (hBU : B ⊆ U) (hf : ContMDiffOn 𝓘(ℝ, E) I 1 f U)
    (hinj : InjOn f B) (φ : M → ℝ≥0∞) :
    ∫⁻ y in f '' B, φ y ∂riemannianVolumeMeasure I M g =
      ∫⁻ x in B, ENNReal.ofReal (paramDensity (I := I) g f x) * φ (f x)
        ∂(modelHaar (E := E)) := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simp
  have hBm : MeasurableSet B := hB.measurableSet
  rw [← map_withDensity_paramDensity g hU hBm hBU hf hinj]
  set J : E → ℝ≥0∞ := fun x => ENNReal.ofReal (paramDensity (I := I) g f x) with hJ
  set μB : Measure E := ((modelHaar (E := E)).restrict B).withDensity J with hμB
  -- a globally measurable modification of `f`
  set f' : E → M := B.piecewise f (fun _ => f b) with hf'
  have hfc : ContinuousOn f B := hf.continuousOn.mono hBU
  have hf'm : Measurable f' := hfc.measurable_piecewise continuousOn_const hBm
  have hae : ∀ᵐ x ∂μB, x ∈ B :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hBm)
  have hff' : f =ᵐ[μB] f' := by
    filter_upwards [hae] with x hx
    simp [hf', hx]
  rw [Measure.map_congr hff']
  -- `μB` is carried by `B`
  set ν : Measure B := Measure.comap ((↑) : B → E) μB with hνdef
  have hν : ν.map ((↑) : B → E) = μB := by
    rw [hνdef, map_comap_subtype_coe hBm, hμB, restrict_withDensity hBm,
      Measure.restrict_restrict hBm, inter_self]
  have hcomp : f' ∘ ((↑) : B → E) = B.domRestrict f := by
    funext x
    simp [hf', Set.domRestrict]
  have hemb : MeasurableEmbedding (B.domRestrict f) := by
    have : CompactSpace B := isCompact_iff_compactSpace.mp hB
    exact (hfc.domRestrict.isClosedEmbedding hinj.injective).measurableEmbedding
  calc ∫⁻ y, φ y ∂μB.map f' = ∫⁻ y, φ y ∂(ν.map ((↑) : B → E)).map f' := by rw [hν]
    _ = ∫⁻ y, φ y ∂ν.map (B.domRestrict f) := by
        rw [Measure.map_map hf'm measurable_subtype_coe, hcomp]
    _ = ∫⁻ x, φ (B.domRestrict f x) ∂ν := hemb.lintegral_map _
    _ = ∫⁻ x, φ (f' x) ∂ν.map ((↑) : B → E) := by
        rw [(MeasurableEmbedding.subtype_coe hBm).lintegral_map]
        refine lintegral_congr fun x => ?_
        rw [← hcomp]
        rfl
    _ = ∫⁻ x, φ (f' x) ∂μB := by rw [hν]
    _ = _ := by
        rw [hμB, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
          (((continuousOn_paramDensity g hU hf).mono hBU).aemeasurable hBm).ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        exact setLIntegral_congr_fun hBm fun x hx => by simp [hf', hx]

end RicciFlow.Bamler.Structure
