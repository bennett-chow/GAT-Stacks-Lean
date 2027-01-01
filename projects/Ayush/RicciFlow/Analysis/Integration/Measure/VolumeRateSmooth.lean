/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetime
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
import DifferentialGeometry.Bundle.PartialMfderiv.Basic

/-!
# Smoothness of the actual metric volume rate

The time derivative of the canonical positive volume density identifies the
half-trace rate. This proves its joint smoothness without introducing an
independent potential or an assumption on scalar derivative regularity.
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
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The actual half-trace volume rate is jointly smooth on the original
open coefficient domain. It is the logarithmic derivative of the actual
positive volume density relative to any fixed reference metric. -/
theorem contMDiffOn_half_traceTimeDerivMetric
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (1 / 2) * traceTimeDerivMetric I g p.1 p.2) (J ×ˢ univ) := by
  have hρ := contMDiffOn_riemannianVolumeDensity_fixed q g hJ hg
  have hdρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun r => riemannianVolumeDensity q (g r) p.2) p.1)
      (J ×ˢ univ) := by
    intro p hp
    exact (timeDeriv_smoothAt (hρ.contMDiffAt
      ((hJ.prod isOpen_univ).mem_nhds hp)) (by simp)).contMDiffWithinAt
  have hquot := hdρ.div₀ hρ (fun p _ => (riemannianVolumeDensity_pos q (g p.1) p.2).ne')
  apply hquot.congr
  intro p hp
  simp only [Pi.div_apply]
  rw [(hasDerivAt_riemannianVolumeDensity_of_chartGram_contMDiffOn q hJ
    (fun α i j => DifferentialGeometry.Geometry.Curvature.chartGramMatrix_joint_contMDiffOn
      g J hg α i j) hp.1 p.2).deriv]
  exact (mul_div_cancel_right₀ _ (riemannianVolumeDensity_pos q (g p.1) p.2).ne').symm

end DifferentialGeometry.Integral.Measure
