/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointPairing
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-! # Signed weighted pairing in backward time on a closed manifold -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pairing with any actual backward heat weight differentiates to the signed
backward source. Neither factor is required to be a kernel or normalized. -/
theorem backward_heat_weight_pairing_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : LocallySmoothOn g J) (v h : ℝ → M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v) (J ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h) (J ×ˢ univ))
    (heq : ∀ t ∈ J, ∀ x, HasDerivAt (fun s => h s x)
      (-laplacian (LeviCivita (g t)) (g t) (h t) x) t)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => ∫ x, v s x * h s x ∂riemannianVolumeMeasure I M (g s))
      (∫ x, (deriv (fun s => v s x) t - laplacian (LeviCivita (g t)) (g t) (v t) x +
        (1 / 2) * traceTimeDerivMetric I g t x * v t x) * h t x
        ∂riemannianVolumeMeasure I M (g t)) t := by
  have hp := DifferentialGeometry.Analysis.Parabolic.heat_adjoint_pairing_hasDerivAt hJ ht g
    (chartGramMatrix_joint_contMDiffOn g J hg.contMDiffOn) hv hh
  apply hp.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  rw [(heq t ht x).deriv]
  ring

end RicciFlow.Analysis.Entropy
