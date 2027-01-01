/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.MinimalRelaxedSlope

/-! Linear operations on functions and their relaxed slope bounds. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Zero has the zero relaxed slope for any measure. -/
theorem isRelaxedSlope_zero (μ : Measure X) : IsRelaxedSlope μ 0 0 := by
  apply subset_closure
  refine ⟨fun _ => 0, 0, LipschitzWith.const 0, ?_, ?_⟩
  · exact (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)).symm
  · filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with x hx
    rw [hx]
    exact (LipschitzWith.const (0 : ℝ)).pointwiseLipschitz_toReal_le x

/-- Multiplication of a function by a real scalar multiplies a relaxed slope
by the scalar's absolute value. -/
theorem IsRelaxedSlope.smul {μ : Measure X} {f g : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) (c : ℝ) :
    IsRelaxedSlope μ (c • f) (|c| • g) := by
  obtain ⟨u, v, F, A, hF, hfu, hFv, hu, hv⟩ :=
    (isRelaxedSlope_iff_exists_sequence μ f g).mp hfg
  apply (isRelaxedSlope_iff_exists_sequence μ (c • f) (|c| • g)).mpr
  refine ⟨fun i => c • u i, fun i => |c| • v i, fun i x => c * F i x,
    fun i => ‖c‖₊ * A i, fun i => (lipschitzWith_smul c).comp (hF i), ?_, ?_,
    hu.const_smul c, hv.const_smul |c|⟩
  · intro i
    filter_upwards [hfu i, Lp.coeFn_smul c (u i)] with x hx hy
    simp only [hy, Pi.smul_apply, smul_eq_mul, hx]
  · intro i
    filter_upwards [hFv i, Lp.coeFn_smul |c| (v i)] with x hx hy
    rw [pointwiseLipschitz_const_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg c), hy]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)

/-- Relaxed slope bounds are subadditive under addition of their functions. -/
theorem IsRelaxedSlope.add {μ : Measure X} {f g u v : Lp ℝ 2 μ}
    (hfg : IsRelaxedSlope μ f g) (huv : IsRelaxedSlope μ u v) :
    IsRelaxedSlope μ (f + u) (g + v) := by
  have hhalf : IsRelaxedSlope μ ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • u)
      ((1 / 2 : ℝ) • g + (1 / 2 : ℝ) • v) :=
    (convex_lipschitzSlopeGraph μ).closure hfg huv
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h := hhalf.smul 2
  norm_num [smul_add, smul_smul] at h
  exact h

/-- A nonzero scalar gives an exact equivalence of relaxed slope fibers. -/
theorem isRelaxedSlope_smul_iff {μ : Measure X} {f g : Lp ℝ 2 μ}
    {c : ℝ} (hc : c ≠ 0) :
    IsRelaxedSlope μ (c • f) (|c| • g) ↔ IsRelaxedSlope μ f g := by
  constructor
  · intro h
    have hh := h.smul c⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ hc, abs_inv,
      inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_smul] using hh
  · exact fun h => h.smul c
/-- The zero slope is the norm minimum for zero. -/
theorem isMinimalRelaxedSlope_zero (μ : Measure X) : IsMinimalRelaxedSlope μ 0 0 := by
  refine ⟨isRelaxedSlope_zero μ, ?_⟩
  intro h _
  simpa only [norm_zero] using norm_nonneg h

/-- Norm-minimal relaxed slopes respect arbitrary real scalar multiplication. -/
theorem IsMinimalRelaxedSlope.smul {μ : Measure X} {f g : Lp ℝ 2 μ}
    (hg : IsMinimalRelaxedSlope μ f g) (c : ℝ) :
    IsMinimalRelaxedSlope μ (c • f) (|c| • g) := by
  by_cases hc : c = 0
  · subst c
    simpa only [abs_zero, zero_smul] using isMinimalRelaxedSlope_zero μ
  refine ⟨hg.1.smul c, ?_⟩
  intro v hv
  have hback : IsRelaxedSlope μ f (|c⁻¹| • v) := by
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hv.smul c⁻¹
  calc
    ‖|c| • g‖ = |c| * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs, abs_abs]
    _ ≤ |c| * ‖|c⁻¹| • v‖ := mul_le_mul_of_nonneg_left (hg.2 _ hback) (abs_nonneg c)
    _ = ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_abs, abs_inv, ← mul_assoc,
        mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]

end MeasureTheory
