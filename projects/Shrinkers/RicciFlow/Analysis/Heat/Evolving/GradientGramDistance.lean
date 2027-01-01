/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientGram
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Difference energies of the actual gradient Gram form -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pairwise squared distances for the Gram realization are exactly the
actual integrated gradient energies of differences, including equal indices. -/
theorem integral_gradient_difference_sq_eq_gram
    {ι : Type*} [Finite ι] {g : ℝ → SmoothRiemannianMetric I M}
    {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ι → ℝ → M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc s d ×ˢ univ)) (i j : ι) :
    (∫ t in s..d, ∫ x, normGradSqFun (g t) (fun y => u i t y - u j t y) x
      ∂conjugateKernelMeasure g K T p t) =
      gradientGram g K T p s d u i i + gradientGram g K T p s d u j j -
        2 * gradientGram g K T p s d u i j := by
  classical
  let := Fintype.ofFinite ι
  let c : ι → ℝ := Pi.single i 1 - Pi.single j 1
  have hc (t : ℝ) : (∑ k, c k • u k t) = fun x => u i t x - u j t x := by
    change (∑ k, c k • u k t) = u i t - u j t
    simp only [c, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hh := integral_gradient_pairing_sum_smul hK hg has hsd hdT hTb p u hu c c
  simp_rw [hc] at hh
  have hsymm : gradientGram g K T p s d u j i = gradientGram g K T p s d u i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun (gradientGram_isHermitian g K T p s d u) i) j
  change (∫ t in s..d, ∫ x, normGradSqFun (g t) (fun y => u i t y - u j t y) x
    ∂conjugateKernelMeasure g K T p t) = _ at hh
  simp only [c, Pi.sub_apply, Pi.single_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hh
  rw [hh, hsymm]
  ring

end RicciFlow.Analysis.Heat.Evolving
