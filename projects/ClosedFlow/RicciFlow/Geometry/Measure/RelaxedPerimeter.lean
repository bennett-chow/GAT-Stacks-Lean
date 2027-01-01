/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-! # Relaxed weighted perimeter

This is the smooth [0,1] relaxation in EntropyRevision iteration136,
cor:isoperimetry. The metric and reference measure are explicit and independent.
No equivalence to a different notion of perimeter is asserted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M]
/-- Smooth unit-interval approximations to an indicator in genuine L1 norm. -/
structure IsSmoothUnitApproximation (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] (μ : Measure M) (A : Set M) (h : ℕ → M → ℝ) : Prop where
  smooth : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (h n)
  mem_Icc : ∀ n x, h n x ∈ Icc (0 : ℝ) 1
  tendsto_eLpNorm : Tendsto
    (fun n => eLpNorm (h n - A.indicator (fun _ => (1 : ℝ))) 1 μ) atTop (𝓝 0)
/-- Relaxed weighted perimeter: infimum of liminf gradient integrals over all
smooth unit-interval L1 approximations. An empty approximation class gives infinity. -/
noncomputable def relaxedWeightedPerimeter (g : SmoothRiemannianMetric I M)
    (μ : Measure M) (A : Set M) : ℝ≥0∞ :=
  ⨅ h : ℕ → M → ℝ, ⨅ _ : IsSmoothUnitApproximation I μ A h,
    liminf (fun n => ENNReal.ofReal (∫ x,
      Real.sqrt (g.inner x (gradientFun g (h n) x) (gradientFun g (h n) x)) ∂μ)) atTop

/-- No existence of a smooth approximation is required to define the perimeter. -/
theorem relaxedWeightedPerimeter_eq_top_of_no_approximation
    (g : SmoothRiemannianMetric I M) (μ : Measure M) (A : Set M)
    (h : ∀ f, ¬ IsSmoothUnitApproximation I μ A f) :
    relaxedWeightedPerimeter g μ A = ⊤ := by
  simp [relaxedWeightedPerimeter, h]

/-- Each actual approximation gives an upper bound for the relaxed perimeter. -/
theorem relaxedWeightedPerimeter_le_liminf
    (g : SmoothRiemannianMetric I M) {μ : Measure M} {A : Set M}
    {h : ℕ → M → ℝ} (hh : IsSmoothUnitApproximation I μ A h) :
    relaxedWeightedPerimeter g μ A ≤
      liminf (fun n => ENNReal.ofReal (∫ x,
        Real.sqrt (g.inner x (gradientFun g (h n) x) (gradientFun g (h n) x)) ∂μ)) atTop :=
  iInf_le_of_le h (iInf_le_of_le hh le_rfl)
end DifferentialGeometry
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M]
@[simp] theorem relaxedWeightedPerimeter_empty (g : SmoothRiemannianMetric I M)
    (μ : Measure M) : relaxedWeightedPerimeter g μ ∅ = 0 := by
  apply le_antisymm ?_ (show (0 : ℝ≥0∞) ≤ _ from zero_le)
  have h0 : IsSmoothUnitApproximation I μ ∅ (fun _ _ => 0) := by
    constructor
    · exact fun _ => contMDiff_const
    · exact fun _ _ => ⟨le_rfl, zero_le_one⟩
    · simp
  have hb := relaxedWeightedPerimeter_le_liminf g h0
  simpa only [gradientFun_const, map_zero, Real.sqrt_zero, integral_zero,
    ENNReal.ofReal_zero, liminf_const] using hb
@[simp] theorem relaxedWeightedPerimeter_univ (g : SmoothRiemannianMetric I M)
    (μ : Measure M) : relaxedWeightedPerimeter g μ univ = 0 := by
  apply le_antisymm ?_ (show (0 : ℝ≥0∞) ≤ _ from zero_le)
  have h1 : IsSmoothUnitApproximation I μ univ (fun _ _ => 1) := by
    constructor
    · exact fun _ => contMDiff_const
    · exact fun _ _ => ⟨zero_le_one, le_rfl⟩
    · simp
  have hb := relaxedWeightedPerimeter_le_liminf g h1
  simpa only [gradientFun_const, map_zero, Real.sqrt_zero, integral_zero,
    ENNReal.ofReal_zero, liminf_const] using hb
end DifferentialGeometry

