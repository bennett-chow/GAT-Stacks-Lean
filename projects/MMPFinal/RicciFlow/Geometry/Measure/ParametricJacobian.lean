/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.DiffeomorphJacobian
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily

/-!
# Smooth geometric Jacobians of families of diffeomorphisms

A jointly smooth family has a jointly smooth canonical volume Jacobian.
The derivative formula here is the metric trace variation; identification
with divergence of the generating vector field is a separate obligation.
Neither compactness nor metric completeness of the manifold is required.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
/-- Joint smoothness of the actual Riemannian Jacobian of a smooth family. -/
theorem riemannianJacobian_family_contMDiff
    (g : SmoothRiemannianMetric I M) (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ p.1)) p.2) := by
  have hgram := chartGramMatrix_pullback_joint_contMDiffOn
    (I := I) (J := I) (IP := 𝓘(ℝ, ℝ))
    (fun _ : ℝ => g) Set.univ
    (g.contMDiff.comp contMDiff_snd).contMDiffOn Φ (by simpa using hΦ)
  have h := riemannianVolumeDensity_family_contMDiffOn g
    (fun t => Diffeomorph.pullbackMetric g (Φ t)) isOpen_univ
    (fun α i j => by
      simpa only [Diffeomorph.pullbackMetricCross_eq_pullbackMetric] using (hgram α i j))
  simpa only [Set.univ_prod_univ, contMDiffOn_univ] using h

/-- A smooth positive reference density preserves joint smoothness of the Jacobian. -/
theorem weightedRiemannianJacobian_family_contMDiff
    (g : SmoothRiemannianMetric I M) (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ p.1)) p.2 *
          m (Φ p.1 p.2) / m p.2) := by
  exact ((riemannianJacobian_family_contMDiff g Φ hΦ).mul (hm.comp hΦ)).div₀
    (hm.comp contMDiff_snd) (fun p => ne_of_gt (hmpos p.2))

/-- The canonical Jacobian evolves by half the trace of the pulled-back metric derivative. -/
theorem hasDerivAt_riemannianJacobian_family
    (g : SmoothRiemannianMetric I M) (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (t : ℝ) (x : M) :
    HasDerivAt (fun s => riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ s)) x)
      ((1 / 2) * traceTimeDerivMetric (I := I) (fun s => Diffeomorph.pullbackMetric g (Φ s)) t x *
        riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ t)) x) t := by
  have hgram := chartGramMatrix_pullback_joint_contMDiffOn
    (I := I) (J := I) (IP := 𝓘(ℝ, ℝ))
    (fun _ : ℝ => g) Set.univ
    (g.contMDiff.comp contMDiff_snd).contMDiffOn Φ (by simpa using hΦ)
  exact hasDerivAt_riemannianVolumeDensity_of_chartGram_contMDiffOn g isOpen_univ
    (fun α i j => by
      simpa only [Diffeomorph.pullbackMetricCross_eq_pullbackMetric] using (hgram α i j))
    (Set.mem_univ t) x
end DifferentialGeometry.Integral.Measure

