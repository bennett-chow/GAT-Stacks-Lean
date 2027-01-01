/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
/-!
# Poincare

Both sharp kernel Poincare bounds for smooth initial data, and reverse
Poincare for continuous initial data. The proof uses actual heat energy
dissipation and Bochner monotonicity; it does not depend on a Fisher bound.
All results are conditional on one supplied canonical evolving kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Reverse Poincare for merely continuous initial data, from actual variance
dissipation and positive-time gradient monotonicity; no Fisher estimate is used. -/
theorem kernelEvolution_reverse_poincare
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    2 * (t-s) * (g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
      (gradientFun (g t) (kernelEvolution g K s φ t) x) ≤
        ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) := by
  let A := kernelHeatEnergy g K s t φ x
  have ha := kernelHeatEnergy_antitoneOn_positive hK hg has hst htb φ hφ hSR x
  have hi := (kernelEvolution_variance_energy hK hg has hst htb φ hφ x).1
  have hl : (t-s) * A t ≤ ∫ r in s..t, A r := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hst.le
      (intervalIntegrable_const (c := A t)) hi
      (fun r hr => ha ⟨hr.1,hr.2.le⟩ ⟨hst,le_rfl⟩ hr.2.le)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  rw [variance_conjugateKernel_eq_energy hK hg has hst htb φ hφ x]
  dsimp only [A] at hl
  rw [kernelHeatEnergy_terminal] at hl
  linarith

/-- Both sharp Poincare bounds for smooth initial data and the same actual
conjugate probability, with the two gradients at their correct times. -/
theorem kernelEvolution_two_poincare
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    (2 * (t-s) * (g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
      (gradientFun (g t) (kernelEvolution g K s φ t) x) ≤
        ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s)) ∧
    (ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) ≤
      2 * (t-s) * ∫ y, (g s).inner y (gradientFun (g s) φ y)
        (gradientFun (g s) φ y) ∂conjugateKernelMeasure g K t x s) := by
  refine ⟨kernelEvolution_reverse_poincare hK hg has hst htb φ hφ.continuous hSR x, ?_⟩
  let A := kernelHeatEnergy g K s t φ x
  have ha := kernelHeatEnergy_antitoneOn hK hg has hst htb φ hφ hSR x
  have hi := (kernelEvolution_variance_energy hK hg has hst htb φ hφ.continuous x).1
  have hu : (∫ r in s..t, A r) ≤ (t-s) * A s := by
    have h := intervalIntegral.integral_mono_on hst.le hi
      (intervalIntegrable_const (c := A s))
      (fun r hr => ha ⟨le_rfl,hst.le⟩ hr hr.1)
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  rw [variance_conjugateKernel_eq_energy hK hg has hst htb φ hφ.continuous x]
  dsimp only [A] at hu
  rw [kernelHeatEnergy_initial,hK.kernelEvolution_eq_integral has hst.le htb] at hu
  linarith
end RicciFlow.Analysis.Heat.Evolving
