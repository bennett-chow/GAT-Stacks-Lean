/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingIntegral

/-! # Finite real error budgets from the actual weak splitting predicate

These reverse the existing constructor interfaces. Within-time residuals
are retained, and finiteness is derived from the original smooth map.
-/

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
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The extended heat error equals the finite interval integral of the
within-time residual, including the source's inverse-radius factor. -/
theorem splittingHeatError_eq_ofReal_intervalIntegral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ)) :
    splittingHeatError g K T ε r p u = ENNReal.ofReal (r⁻¹ *
      ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
        |derivWithin (fun s => u s x) (Icc (splittingStart T ε r) (splittingEnd T ε r)) t -
          sliceLaplacian g t (u t) x| ∂conjugateKernelMeasure g K T p t) := by
  rw [splittingHeatError_eq_ofReal_integral hK hg has hTb hε₀ hε₁ hr p u hu]
  have hsd := (splitting_time_order (T := T) hε₀ hε₁ hr).1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsd.le]
  congr 2
  apply intervalIntegral.integral_congr_Ioo_of_le hsd.le
  intro t ht
  apply integral_congr_ae
  filter_upwards with x
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- Every actual weak coordinate has finite heat residual at most
epsilon times the radius on its full original band. -/
theorem IsWeakSplittingMap.heat_integral_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) {p : M} {k : ℕ}
    {y : Fin k → ℝ → M → ℝ} (hy : IsWeakSplittingMap g K T ε r p y) (i : Fin k) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      |derivWithin (fun s => y i s x) (Icc (splittingStart T ε r) (splittingEnd T ε r)) t -
        sliceLaplacian g t (y i t) x| ∂conjugateKernelMeasure g K T p t) ≤ ε * r := by
  have hh := hy.heat i
  rw [splittingHeatError_eq_ofReal_intervalIntegral hK hg has hTb hε₀ hε₁ hr p
    (y i) (hy.smooth i)] at hh
  have hb := mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff hε₀.le).mp hh) hr.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_comm] using hb

/-- Every actual weak Gram entry has finite absolute error at most
epsilon times the squared radius on its full original band. -/
theorem IsWeakSplittingMap.gram_integral_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) {p : M} {k : ℕ}
    {y : Fin k → ℝ → M → ℝ} (hy : IsWeakSplittingMap g K T ε r p y) (i j : Fin k) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
        (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p t) ≤ ε * r ^ 2 := by
  have hh := hy.gram i j
  rw [splittingGramError_eq_ofReal_integral hK hg has hTb hε₀ hε₁ hr p y hy.smooth] at hh
  have hb := mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff hε₀.le).mp hh) (sq_nonneg r)
  have hcancel : r ^ 2 * (r⁻¹ ^ 2) = 1 := by field_simp [hr.ne']
  rw [← mul_assoc, hcancel, one_mul] at hb
  have hsd := (splitting_time_order (T := T) hε₀ hε₁ hr).1
  simpa only [intervalIntegral.integral_of_le hsd.le, ← integral_Icc_eq_integral_Ioc, mul_comm]
    using hb

end RicciFlow.Bamler.Structure
