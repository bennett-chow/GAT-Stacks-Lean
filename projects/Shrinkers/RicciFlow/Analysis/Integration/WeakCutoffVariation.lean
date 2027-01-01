/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactSupportManifoldDerivatives
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily

/-! # Moving volume variation with a continuous compact cutoff -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates RicciFlow.Geometry.Metric.Family
namespace RicciFlow.Analysis.Integration
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- Moving-volume differentiation needs only continuity of a fixed compact
cutoff. No spatial derivative of that cutoff occurs in this formula. -/
theorem weak_cutoff_integral_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : LocallySmoothOn g J) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry f) (J ×ˢ univ))
    (χ : M → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => ∫ x, χ x * f s x ∂riemannianVolumeMeasure I M (g s))
      (∫ x, χ x * (deriv (fun s => f s x) t +
        (1 / 2) * traceTimeDerivMetric I g t x * f t x)
        ∂riemannianVolumeMeasure I M (g t)) t := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure I M (g t)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hgram := chartGramMatrix_joint_contMDiffOn g J hg.contMDiffOn
  let F := fun p : ℝ × M => riemannianVolumeDensity (g t) (g p.1) p.2 * f p.1 p.2
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ F (J ×ˢ univ) :=
    (riemannianVolumeDensity_family_contMDiffOn (g t) g hJ hgram).mul hf
  have hd := hasDerivAt_integral_mul_compact_support hJ μ F hF χ hχ hχc ht
  have heq (s : ℝ) :
      (∫ x, χ x * f s x ∂riemannianVolumeMeasure I M (g s)) =
        ∫ x, χ x * F (s, x) ∂μ := by
    rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (g t) (g s)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul, F]
    ring
  have hder (x : M) : deriv (fun s => F (s, x)) t =
      deriv (fun s => f s x) t + (1 / 2) * traceTimeDerivMetric I g t x * f t x := by
    have hat := (hf.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
    have hfd : DifferentiableAt ℝ (fun s => f s x) t :=
      (contMDiffAt_iff_contDiffAt.mp hat).differentiableAt (by simp)
    have hr := hasDerivAt_riemannianVolumeDensity_of_chartGram_contMDiffOn
      (g t) hJ hgram ht x
    have hp := hr.mul hfd.hasDerivAt
    change HasDerivAt (fun s => F (s, x)) _ t at hp
    rw [hp.deriv, riemannianVolumeDensity_self]
    ring
  simpa only [← heq, hder] using hd

end RicciFlow.Analysis.Integration
