/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplitting
import RicciFlow.Geometry.Manifold.WithinParameterDerivative

/-! # Monotonicity of the weak splitting tolerance -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The extended heat error can use the ordinary derivative, without
regularity or integrability assumptions. The two endpoints are null for
the time measure. This also covers degenerate and empty bands. -/
theorem splittingHeatError_eq_lintegral_deriv
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) (u : ℝ → M → ℝ) :
    splittingHeatError g K T ε r p u = ENNReal.ofReal r⁻¹ *
      ∫⁻ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
        ∫⁻ x, ENNReal.ofReal |deriv (fun s => u s x) t - sliceLaplacian g t (u t) x|
          ∂conjugateKernelMeasure g K T p t := by
  unfold splittingHeatError
  congr 1
  apply lintegral_congr_ae
  filter_upwards [RicciFlow.Analysis.Calculus.eventually_deriv_eq_derivWithin_Icc u
    (splittingStart T ε r) (splittingEnd T ε r)] with t ht
  apply lintegral_congr
  intro x
  rw [ht x]

/-- Increasing a positive tolerance shrinks the time band and preserves
the actual weak splitting map. No heat-kernel equation or metric-family
regularity is needed, and the larger band may be degenerate or empty. -/
theorem IsWeakSplittingMap.mono
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε ε' r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (h : IsWeakSplittingMap g K T ε r p y) (hε : 0 < ε) (hee : ε ≤ ε') :
    IsWeakSplittingMap g K T ε' r p y := by
  have hsub : Icc (splittingStart T ε' r) (splittingEnd T ε' r) ⊆
      Icc (splittingStart T ε r) (splittingEnd T ε r) := by
    apply Icc_subset_Icc
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hε hee)
        (sq_nonneg r)) T
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_right hee (sq_nonneg r)) T
  refine ⟨fun i => (h.smooth i).mono (prod_mono hsub Subset.rfl), ?_, ?_⟩
  · intro i
    apply le_trans ?_ ((h.heat i).trans (ENNReal.ofReal_le_ofReal hee))
    rw [splittingHeatError_eq_lintegral_deriv, splittingHeatError_eq_lintegral_deriv]
    exact mul_le_mul_right (lintegral_mono_set hsub) _
  · intro i j
    apply le_trans ?_ ((h.gram i j).trans (ENNReal.ofReal_le_ofReal hee))
    unfold splittingGramError
    exact mul_le_mul_right (lintegral_mono_set hsub) _

end RicciFlow.Bamler.Structure
