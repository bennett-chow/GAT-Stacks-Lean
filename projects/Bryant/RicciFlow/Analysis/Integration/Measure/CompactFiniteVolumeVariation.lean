/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetime
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation

/-!
# Compactly supported moving-volume differentiation

The original changing Riemannian integral is differentiated with only joint
continuity of the integrand and its actual time derivative. No spatial
regularity of the scalar integrand is required.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal NNReal
open DifferentialGeometry
namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasureOnCompacts g

open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature

/-- Differentiate the actual changing-volume integral using only joint
continuity of the integrand and its actual time derivative. No spatial
regularity or joint smoothness of the scalar integrand is assumed.
The original manifold may be noncompact and have infinite total volume. -/
theorem hasDerivAt_integral_riemannianVolume_compact_of_continuous_derivative
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (f f' : ℝ → M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hf' : ContinuousOn (Function.uncurry f') (J ×ˢ univ))
    (hd : ∀ t ∈ J, ∀ x, HasDerivAt (fun r => f r x) (f' t x) t)
    {Q : Set M} (hQ : IsCompact Q)
    (hzero : ∀ r ∈ J, ∀ x ∉ Q, f r x = 0)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun r => ∫ x, f r x ∂riemannianVolumeMeasure (I := I) (M := M) (g r))
      (∫ x, f' t x + (1 / 2) * traceTimeDerivMetric I g t x * f t x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) t := by
  have hgram (α : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    chartGramMatrix_joint_contMDiffOn g J hg α i j
  let ρ : ℝ → M → ℝ := fun r x => riemannianVolumeDensity (g t) (g r) x
  let A : ℝ → M → ℝ := fun r x => (1 / 2) * traceTimeDerivMetric I g r x
  have hρ : ContinuousOn (Function.uncurry ρ) (J ×ˢ univ) :=
    (riemannianVolumeDensity_family_contMDiffOn (g t) g hJ hgram).continuousOn
  have hA : ContinuousOn (Function.uncurry A) (J ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn hJ hgram)
  let F : ℝ → M → ℝ := fun r x => ρ r x * f r x
  let F' : ℝ → M → ℝ := fun r x => A r x * ρ r x * f r x + ρ r x * f' r x
  have hF : ContinuousOn (Function.uncurry F) (J ×ˢ univ) := hρ.mul hf
  have hF' : ContinuousOn (Function.uncurry F') (J ×ˢ univ) :=
    ((hA.mul hρ).mul hf).add (hρ.mul hf')
  have hdF (r : ℝ) (hr : r ∈ J) (x : M) : HasDerivAt (fun v => F v x) (F' r x) r :=
    (hasDerivAt_riemannianVolumeDensity_of_chartGram_contMDiffOn (g t) hJ hgram hr x).mul
      (hd r hr x)
  have hint := DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
    (μ := riemannianVolumeMeasure (I := I) (M := M) (g t)) hJ hQ
    (fun r x hr hx => by simp only [F, hzero r hr x hx, mul_zero]) hF hF' hdF ht
  have he (r : ℝ) : (∫ x, F r x ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) =
      ∫ x, f r x ∂riemannianVolumeMeasure (I := I) (M := M) (g r) := by
    simpa only [F, ρ, smul_eq_mul] using
      (integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (g t) (g r) (f r)).symm
  simpa only [he, F', ρ, A, riemannianVolumeDensity_self, mul_one, one_mul, add_comm] using hint

end DifferentialGeometry.Integral.Measure
