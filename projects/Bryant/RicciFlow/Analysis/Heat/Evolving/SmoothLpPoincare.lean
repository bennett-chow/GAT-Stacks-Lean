/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LpPoincareAboveTwo
import RicciFlow.Geometry.Operator.Gradient.ZeroDimension

/-! # Higher-exponent Poincare for smooth data in every dimension -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth mean-zero data satisfy the higher-exponent conjugate Poincare
bound in every dimension. In dimension zero, quadratic Poincare forces
the actual function to vanish almost everywhere. -/
theorem kernel_lp_poincare_ge_two_of_mean_zero_smooth
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (hmean : ∫ y, h y ∂conjugateKernelMeasure g K t x s = 0)
    {p : ℝ} (hp : 2 ≤ p) :
    lpNorm h (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) ≤
      Real.sqrt (2 * (p - 1)) * Real.sqrt (t - s) *
        lpNorm (fun y => Real.sqrt (normGradSqFun (g s) h y))
          (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) := by
  by_cases hn : Module.finrank ℝ E = 0
  · let μ := conjugateKernelMeasure g K t x s
    let := hK.isProbabilityMeasure_conjugate has hst.le htb x
    have hm (q : ENNReal) : MemLp h q μ :=
      hh.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hb := (kernelEvolution_two_poincare hK hg has hst htb h hh hSR x).2
    rw [ProbabilityTheory.variance_eq_sub (hm 2), hmean] at hb
    change (∫ y, h y ^ 2 ∂μ) - 0 ^ 2 ≤
      2 * (t - s) * ∫ y, normGradSqFun (g s) h y ∂μ at hb
    simp only [normGradSqFun_eq_zero_of_finrank_eq_zero hn,
      integral_zero, mul_zero, zero_pow two_ne_zero, sub_zero] at hb
    have hz : (fun y => h y ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (h y))
        (hm 2).integrable_sq).mp (le_antisymm hb (integral_nonneg (fun y => sq_nonneg _)))
    have hhzero : h =ᵐ[μ] 0 := by
      filter_upwards [hz] with y hy
      change h y ^ 2 = 0 at hy
      change h y = 0
      nlinarith only [hy]
    have hnorm : lpNorm h (ENNReal.ofReal p) μ = 0 :=
      (lpNorm_eq_zero (hm _) (by positivity)).mpr hhzero
    rw [hnorm]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) lpNorm_nonneg
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact kernel_lp_poincare_ge_two_of_mean_zero hK hg has hst htb h
      (hh.of_le (by simp)) hSR x hmean hp

end RicciFlow.Analysis.Heat.Evolving
