/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.SolitonDefectTrace
import RicciFlow.Geometry.Metric.TensorYoung
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-! # A one-sided pointwise bound for the scalar soliton source -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The scalar-curvature source after weighted integration by parts has
a lower bound controlled by curvature energies, tensor defect, and the
second scalar soliton error. The square discarded here fixes the direction
of the eventual monotonicity estimate. No compactness or flow is needed. -/
theorem scalar_soliton_source_ge_young
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (W : ℝ) (x : M) :
    let n : ℝ := Module.finrank ℝ E
    let q := normGradSqFun g f x
    let L := laplacian (LeviCivita g) g f x
    let R := metricScalarAt g x
    let D := metricRicciAt g x + hessTensorAt g f x - (1 / (2 * τ)) • metricTensor0S g x
    let C := τ * (L - q) + f x - n / 2 - W
    (-β * τ * (normSq0S g x 2 (metricRicciAt g x) + (1 + 2 * n) * q ^ 2 +
        2 * n ^ 2 * normSq0S g x 2 (hessTensorAt g f x)) -
      3 * τ * normSq0S g x 2 D / β - |C| * |f x - n / 2 - W| / τ ≤
    2 * τ * inner0S g x 2 (metricRicciAt g x) D -
      2 * τ * D (vec2 (gradientFun g f x) (gradientFun g f x)) +
      (-τ * (q + R) + f x - W) * (L - q)) := by
  let n : ℝ := Module.finrank ℝ E
  let q := normGradSqFun g f x
  let L := laplacian (LeviCivita g) g f x
  let R := metricScalarAt g x
  let D := metricRicciAt g x + hessTensorAt g f x - (1 / (2 * τ)) • metricTensor0S g x
  let z := L - q
  let A := f x - n / 2 - W
  let C := τ * z + f x - n / 2 - W
  let B := R + L - n / (2 * τ)
  let d := normSq0S g x 2 D
  let v := gradientFun g f x
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 ≤ d := normSq0S_nonneg g x 2 D
  have hRic := two_abs_inner0S_le_young g x 2 (metricRicciAt g x) D hβ
  have hRic' := mul_le_mul_of_nonneg_left hRic hτ.le
  have hRD : -β * τ * normSq0S g x 2 (metricRicciAt g x) - τ * d / β ≤
      2 * τ * inner0S g x 2 (metricRicciAt g x) D := by
    have hh := mul_le_mul_of_nonneg_left (neg_abs_le (inner0S g x 2 (metricRicciAt g x) D))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hτ.le)
    dsimp only [d] at hRic' ⊢
    simp only [div_eq_mul_inv] at hRic' ⊢
    nlinarith only [hRic', hh]
  have hgrad := two_abs_tensor02_apply_self_le_young g x D v hβ
  have hgrad' := mul_le_mul_of_nonneg_left hgrad hτ.le
  have hDG : -β * τ * q ^ 2 - τ * d / β ≤ -2 * τ * D (vec2 v v) := by
    have hh := mul_le_mul_of_nonneg_left (le_abs_self (D (vec2 v v)))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hτ.le)
    change τ * (2 * |D (vec2 v v)|) ≤ τ * (β * q ^ 2 + d / β) at hgrad'
    simp only [div_eq_mul_inv] at hgrad' ⊢
    nlinarith only [hgrad', hh]
  have hB : B ^ 2 ≤ n * d := by
    have hh := ricciHessian_shift_trace_sq_le g hf (1 / (2 * τ)) x
    simpa only [B, R, L, n, d, D, div_mul_eq_mul_div, one_mul] using hh
  have hBz : (B * z) ^ 2 ≤ (n * z ^ 2) * d := by
    have hh := mul_le_mul_of_nonneg_right hB (sq_nonneg z)
    nlinarith only [hh]
  have hBy := Real.abs_le_young_of_sq_le_mul (mul_nonneg hn (sq_nonneg z)) hd hβ hBz
  have hBy' := mul_le_mul_of_nonneg_left hBy hτ.le
  have hBZ : -β * τ * n * z ^ 2 - τ * d / (4 * β) ≤ -τ * B * z := by
    have hh := mul_le_mul_of_nonneg_left (le_abs_self (B * z)) hτ.le
    simp only [div_eq_mul_inv] at hBy' ⊢
    nlinarith only [hBy', hh]
  have hCA : C * A ≤ |C| * |A| := by simpa only [abs_mul] using le_abs_self (C * A)
  have hCZ : -(|C| * |A| / τ) ≤ C * z := by
    apply (neg_le_iff_add_nonneg).mpr
    apply (nonneg_of_mul_nonneg_left (b := τ) ?_ hτ)
    rw [add_mul, div_mul_cancel₀ _ hτ.ne']
    rw [show C = τ * z + A by dsimp only [C, A]; ring] at hCA ⊢
    nlinarith only [hCA, sq_nonneg (τ * z + A)]
  have heq : -τ * (q + R) + f x - W = C - τ * B := by
    dsimp only [C, A, z, B]
    field_simp [hτ.ne']
    ring
  have hthird : -β * τ * n * z ^ 2 - τ * d / (4 * β) - |C| * |A| / τ ≤
      (-τ * (q + R) + f x - W) * z := by
    rw [heq]
    nlinarith only [hBZ, hCZ]
  have hL := laplacian_sq_le_dim_mul_normSq_hessTensorAt g hf x
  have hz : n * z ^ 2 ≤ 2 * n * q ^ 2 + 2 * n ^ 2 * normSq0S g x 2 (hessTensorAt g f x) := by
    have hh := mul_le_mul_of_nonneg_left hL hn
    have hz' := mul_nonneg hn (sq_nonneg (L + q))
    dsimp only [z, L, n] at hh hz' ⊢
    nlinarith only [hh, hz']
  have hz' := mul_le_mul_of_nonneg_left hz (mul_nonneg hβ.le hτ.le)
  have hr : 0 ≤ τ * d / (4 * β) := div_nonneg (mul_nonneg hτ.le hd) (by positivity)
  have hsum := add_le_add (add_le_add hRD hDG) hthird
  change -β * τ * (normSq0S g x 2 (metricRicciAt g x) + (1 + 2 * n) * q ^ 2 +
    2 * n ^ 2 * normSq0S g x 2 (hessTensorAt g f x)) - 3 * τ * d / β -
      |C| * |A| / τ ≤ _
  change _ ≤ 2 * τ * inner0S g x 2 (metricRicciAt g x) D - 2 * τ * D (vec2 v v) +
    (-τ * (q + R) + f x - W) * z
  simp only [div_eq_mul_inv, mul_inv_rev] at hsum hr ⊢
  nlinarith only [hsum, hz', hr]

end DifferentialGeometry.PDE.RicciFlow.Entropy
