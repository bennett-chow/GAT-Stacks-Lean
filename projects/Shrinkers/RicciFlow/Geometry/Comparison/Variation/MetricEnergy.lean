/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Variation.ParametricEnergy

/-!
# Variation of actual curve energy under a varying metric

The curve is fixed while the metric varies. The derivative is obtained by
actual differentiation under the integral; no energy derivative is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Topology
open DifferentialGeometry
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {P E H M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The time derivative of actual curve energy for a fixed curve and a smooth metric family. -/
theorem hasDerivAt_curveEnergy_metricFamily
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => curveEnergy (g s) γ a b)
      (∫ r in a..b, deriv (fun s => (g s).inner (γ r)
        (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))) t) t := by
  have hQ := curveEnergyDensity_contDiffOn_metricFamily g hg
    (fun p : ℝ × ℝ => γ p.2) (hγ.comp contDiff_snd.contMDiff)
  exact Analysis.Calculus.hasDerivAt_paramIntervalIntegral _ hJ isOpen_univ
    (subset_univ _) ht (hQ.of_le (by simp))

end DifferentialGeometry.Geometry.Riemannian.Variation
