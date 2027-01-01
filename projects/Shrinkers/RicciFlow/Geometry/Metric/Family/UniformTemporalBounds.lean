/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.Comparison

/-! # Uniform time comparison on the original closed slab -/

noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- One quadratic derivative constant supplies the same uniform temporal factor
for every pair of times, with its square root for the actual extended distance. -/
theorem uniform_temporal_bounds_of_quadratic_derivative_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun t => (g t).inner x v v) d (Icc a b) r ∧
        |d| ≤ C * (g r).inner x v v) :
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      Real.exp (-(C * (b - a))) * (g t).inner x v v ≤ (g s).inner x v v ∧
      (g s).inner x v v ≤ Real.exp (C * (b - a)) * (g t).inner x v v) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x y : M,
      riemannianEDistOf (g s) x y ≤
        ENNReal.ofReal (Real.exp (C * (b - a) / 2)) * riemannianEDistOf (g t) x y) := by
  have htime {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      |s - t| ≤ b - a := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hpos (t : ℝ) (x : M) (v : TangentSpace I x) : 0 ≤ (g t).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((g t).pos x v hv).le
  have hupper {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
      (x : M) (v : TangentSpace I x) :
      (g s).inner x v v ≤ Real.exp (C * (b - a)) * (g t).inner x v v :=
    (inner_le_exp_mul_inner_of_abs_deriv_le g x v
      (fun r hr => hderiv r hr x v) hs ht).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htime hs ht) hC)) (hpos t x v))
  constructor
  · intro s hs t ht x v
    refine ⟨?_, hupper hs ht x v⟩
    calc
      Real.exp (-(C * (b - a))) * (g t).inner x v v ≤
          Real.exp (-(C * (b - a))) *
            (Real.exp (C * (b - a)) * (g s).inner x v v) :=
        mul_le_mul_of_nonneg_left (hupper ht hs x v) (Real.exp_pos _).le
      _ = (g s).inner x v v := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · intro s hs t ht x y
    apply (riemannianEDistOf_le_exp_mul_of_abs_deriv_le g hderiv hs ht x y).trans
    apply mul_le_mul' ?_ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (htime hs ht) (div_nonneg hC (by norm_num : (0:ℝ) ≤ 2))
    nlinarith
end RicciFlow.Geometry.Metric.Family
