/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.MomentComparison
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import RicciFlow.Geometry.Operator.Gradient.AddBounds

/-! # A quadratic triangle bound for actual spacetime gradient energy -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Comparing two functions through a third costs at most twice the
sum of their gradient errors relative to that third function. Closed-band
smoothness supplies all integrability; no heat equation is assumed. -/
theorem integral_gradient_difference_le_two
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u v q : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ))
    (hq : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry q) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    (∫ t in s..d, ∫ x, normGradSqFun (g t) (fun y => v t y - u t y) x ∂ν t) ≤
      2 * ((∫ t in s..d, ∫ x, normGradSqFun (g t) (fun y => v t y - q t y) x ∂ν t) +
        ∫ t in s..d, ∫ x, normGradSqFun (g t) (fun y => u t y - q t y) x ∂ν t) := by
  have htime : Icc s d ⊆ Icc a b := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans (hdT.le.trans hTb)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hslice (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (f t) :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  exact moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
    (fun t x => normGradSqFun (g t) (fun y => v t y - u t y) x)
    (fun t x => normGradSqFun (g t) (fun y => v t y - q t y) x)
    (fun t x => normGradSqFun (g t) (fun y => u t y - q t y) x)
    (gradient_norm_sq_continuousOn_family g hmetric (fun t x => v t x - u t x) (hv.sub hu))
    (gradient_norm_sq_continuousOn_family g hmetric (fun t x => v t x - q t x) (hv.sub hq))
    (gradient_norm_sq_continuousOn_family g hmetric (fun t x => u t x - q t x) (hu.sub hq)) 2
    (fun t ht x => by
      have hf : MDifferentiableAt I 𝓘(ℝ) (fun y => v t y - q t y) x :=
        ((hslice v hv t ht).sub (hslice q hq t ht)).mdifferentiableAt (by simp)
      have hh : MDifferentiableAt I 𝓘(ℝ) (fun y => u t y - q t y) x :=
        ((hslice u hu t ht).sub (hslice q hq t ht)).mdifferentiableAt (by simp)
      have hp := normGradSqFun_add_add_sub (g t) hf hh
      have hsame : (fun y => (v t y - q t y) - (u t y - q t y)) =
          fun y => v t y - u t y := by funext y; ring
      rw [hsame] at hp
      have hn := normGradSqFun_nonneg (g t) (fun y => (v t y - q t y) + (u t y - q t y)) x
      linarith only [hp, hn])

end RicciFlow.Analysis.Heat.Evolving
