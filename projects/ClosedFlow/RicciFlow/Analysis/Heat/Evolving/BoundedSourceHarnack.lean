/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AveragedHarnack

/-! # Averaged Harnack for a bounded nonnegative source

The exponent-two comparison uses the same supplied kernel at all three times.
The intermediate measure may be the terminal Dirac measure. This is a source
estimate; an entropy application must separately derive its source and budget.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth source in `[0,C]` satisfies the square-root averaged Harnack bound. -/
theorem kernelEvolution_bounded_source_harnack
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hpos : ∀ y, 0 ≤ φ y) (hbound : ∀ y, φ y ≤ C)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x z : M) :
    kernelEvolution g K s φ t z ≤
      Real.exp ((∫ y, (riemannianEDistOf (g t) z y).toReal ^ 2
        ∂conjugateKernelMeasure g K b x t) / (4 * (t - s))) *
        Real.sqrt (C * kernelEvolution g K s φ b x) := by
  have hh := kernelEvolution_averaged_power_harnack hK hg has hst htb
    φ hφ hpos hSR (p := 2) (by norm_num) x z
  norm_num only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, mul_one,
    ← Real.sqrt_eq_rpow] at hh
  let := hK.isProbabilityMeasure_conjugate has (hst.le.trans htb) le_rfl x
  have hi := hφ.continuous.integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure g K b x s) (HasCompactSupport.of_compactSpace _)
  have hi2 := (hφ.continuous.pow 2).integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure g K b x s) (HasCompactSupport.of_compactSpace _)
  have he : kernelEvolution g K s (fun y => φ y ^ 2) b x ≤
      C * kernelEvolution g K s φ b x := by
    rw [hK.kernelEvolution_eq_integral has (hst.le.trans htb) le_rfl,
      hK.kernelEvolution_eq_integral has (hst.le.trans htb) le_rfl,
      ← integral_const_mul]
    exact integral_mono hi2 (hi.const_mul C) (fun y => by
      nlinarith [hpos y, hbound y])
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Real.exp_pos _).le)

/-- Separating the source time from the target time by `η` replaces the varying
Harnack exponent by one fixed moment coefficient. -/
theorem kernelEvolution_bounded_source_harnack_of_gap
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s t C η M₀ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hη : 0 < η) (hgap : η ≤ t - s) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hpos : ∀ y, 0 ≤ φ y) (hbound : ∀ y, φ y ≤ C)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x z : M)
    (hmoment : (∫ y, (riemannianEDistOf (g t) z y).toReal ^ 2
      ∂conjugateKernelMeasure g K b x t) ≤ M₀) :
    kernelEvolution g K s φ t z ≤
      Real.exp (M₀ / (4 * η)) * Real.sqrt (C * kernelEvolution g K s φ b x) := by
  have hst : s < t := by linarith
  have hM : 0 ≤ ∫ y, (riemannianEDistOf (g t) z y).toReal ^ 2
      ∂conjugateKernelMeasure g K b x t := integral_nonneg (fun _ => sq_nonneg _)
  apply (kernelEvolution_bounded_source_harnack hK hg has hst htb
    φ hφ hpos hbound hSR x z).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  exact (div_le_div_of_nonneg_left hM (by positivity)
    (mul_le_mul_of_nonneg_left hgap (by norm_num))).trans
      (div_le_div_of_nonneg_right hmoment (by positivity))

end RicciFlow.Analysis.Heat.Evolving
