/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionBounds
import RicciFlow.Bamler.Structure.DistanceExpansionRegularity
import RicciFlow.MeasureTheory.Integral.RealDensity

/-! # Retained heat-test expectation gives actual kernel overlap -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A lower expectation for the actual heat test supplies a lower kernel
overlap. Compact smoothness proves both integrability inputs, and the
probability-density conversion introduces no extra scale factor. -/
theorem kernel_overlap_ge_of_heatTest
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s t T₀ T₁ W A B c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t)
    (ht₀ : t < T₀) (h₀b : T₀ ≤ b) (ht₁ : t < T₁) (h₁b : T₁ ≤ b)
    (hst : s < t) (h₁ : 1 ≤ (T₀ - t) / (t - s)) (hA : (T₀ - t) / (t - s) ≤ A)
    (hB : 0 ≤ B) (hW : W ≤ 0) (p q : M)
    (hf : ∀ x, -B ≤ kernelPotential g K t T₀ p x)
    (hP : c ≤ ∫ x, selfsimilarHeatTest g K T₀ s p W t x
      ∂conjugateKernelMeasure g K T₁ q t) :
    c / selfsimilarHeatTestConstant (Module.finrank ℝ E) A B ≤
      ∫ x, K p T₀ x t * K q T₁ x t ∂sliceVolume g t := by
  let ν := conjugateKernelMeasure g K T₁ q t
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat ht₁.le h₁b q
  have huc := (selfsimilarHeatTest_contMDiff hK hat ht₀ h₀b p W (s := s)).continuous
  have hkc : Continuous (fun x => K p T₀ x t) :=
    (hK.smooth.contMDiff_spatial hat ht₀ h₀b).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hqc : Continuous (fun x => K q T₁ x t) :=
    (hK.smooth.contMDiff_spatial hat ht₁ h₁b).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono (hi huc) (hi (continuous_const.mul hkc))
    (fun x => selfsimilarHeatTest_le_kernel hK hat ht₀ h₀b hst h₁ hA hB hW p hf x)
  simp only [Pi.mul_apply] at hmono
  rw [integral_const_mul] at hmono
  have hb := hP.trans hmono
  dsimp only [ν] at hb
  rw [conjugateKernelMeasure_of_lt g K ht₁,
    integral_withDensity_ofReal hqc.aemeasurable
      (Eventually.of_forall fun x => (hK.positive t T₁ hat ht₁ h₁b q x).le)] at hb
  have hC : 0 < selfsimilarHeatTestConstant (Module.finrank ℝ E) A B :=
    selfsimilarHeatTestConstant_pos _ (lt_of_lt_of_le zero_lt_one (h₁.trans hA))
  exact (div_le_iff₀ hC).mpr (by simpa only [smul_eq_mul, mul_comm] using hb)

end RicciFlow.Bamler.Structure
