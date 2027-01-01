/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy
import RicciFlow.Analysis.Heat.Evolving.MomentComparison
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Spacetime Cauchy--Schwarz for actual gradient pairings -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The absolute pairing of two smooth gradients is controlled by their
actual spacetime energies against the same moving conjugate measure.
No Ricci equation, mean normalization or separate integrability premise
is required. Degenerate time bands are included. -/
theorem integral_abs_gradient_pairing_le_sqrt_energies
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    (∫ t in s..d, ∫ x, |(g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (v t) x)| ∂ν t) ≤
      Real.sqrt (∫ t in s..d, ∫ x, normGradSqFun (g t) (u t) x ∂ν t) *
        Real.sqrt (∫ t in s..d, ∫ x, normGradSqFun (g t) (v t) x ∂ν t) := by
  dsimp only
  let U := fun t x => Real.sqrt (normGradSqFun (g t) (u t) x)
  let V := fun t x => Real.sqrt (normGradSqFun (g t) (v t) x)
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hUc : ContinuousOn (Function.uncurry U) (Icc s d ×ˢ univ) :=
    (gradient_norm_sq_continuousOn_family g hmetric u hu).sqrt
  have hVc : ContinuousOn (Function.uncurry V) (Icc s d ×ˢ univ) :=
    (gradient_norm_sq_continuousOn_family g hmetric v hv).sqrt
  have hPc := (gradient_pairing_continuousOn_family g hmetric u v hu hv).abs
  have hb := moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => |(g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (v t) x)|)
    (fun t x => |U t x * V t x|) (fun _ _ => 0)
    hPc (hUc.mul hVc).abs continuousOn_const 1 (fun t _ x => by
      simp only [one_mul, add_zero]
      exact (abs_inner_le_sqrt_mul_sqrt (g t) x _ _).trans (le_abs_self _))
  simp only [one_mul, integral_zero, intervalIntegral.integral_zero, add_zero] at hb
  have hcs := (abs_product_time_integrable_and_le_sqrt_energies
    hK hg has hsd hdT hTb p U V hUc hVc).2
  have hU (t : ℝ) (x : M) : U t x ^ 2 = normGradSqFun (g t) (u t) x :=
    Real.sq_sqrt (normGradSqFun_nonneg (g t) (u t) x)
  have hV (t : ℝ) (x : M) : V t x ^ 2 = normGradSqFun (g t) (v t) x :=
    Real.sq_sqrt (normGradSqFun_nonneg (g t) (v t) x)
  simp only [hU, hV] at hcs
  exact hb.trans hcs

end RicciFlow.Analysis.Heat.Evolving
