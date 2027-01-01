/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingPrefixDenominators
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.OrderedJacobianAffineAction
import RicciFlow.Geometry.Operator.Gradient.Affine

/-! # Original-unit prefix lower bounds from a transformed strong splitting map

If a centred lower-triangular transform of original coordinates is a strong
splitting map, then the half-age prefix means of the original coordinates are
bounded below after multiplying by the diagonal prefix scales.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
/-- The first transformed coordinate of a centred lower-triangular action
has regularized-at-zero gradient length `B 0 0` times the original one. -/
theorem regularizedGradientLength_zero_centered_lowerTriangular_first
    (g : ℝ → SmoothRiemannianMetric I M) (y : Fin 2 → ℝ → M → ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.IsLowerTriangular) (hB0 : 0 < B 0 0)
    (c : Fin 2 → ℝ) (t : ℝ) (x : M) (hy : MDifferentiableAt I 𝓘(ℝ) (y 0 t) x) :
    regularizedGradientLength g
      ((fun i s z => ∑ j, B i j * (y j s z - c j)) 0) 0 t x =
      B 0 0 * regularizedGradientLength g (y 0) 0 t x := by
  have h01 : B 0 1 = 0 := hB (by decide)
  have hfun : (fun z => ∑ j, B 0 j * (y j t z - c j)) =
      fun z => B 0 0 * (y 0 t z - c 0) := by
    funext z
    simp only [Fin.sum_univ_two, h01, zero_mul, add_zero]
  dsimp only [regularizedGradientLength]
  have hmul : normGradSqFun (g t) (fun z => B 0 0 * (y 0 t z - c 0)) x =
      B 0 0 ^ 2 * normGradSqFun (g t) (fun z => y 0 t z - c 0) x :=
    normGradSqFun_const_mul (g t) (hy.sub mdifferentiableAt_const) (B 0 0)
  rw [hfun, hmul, normGradSqFun_sub_const (g t) hy (c 0)]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0.le]

/-- If a centred lower-triangular transform of the original coordinates is
strong, both original half-age prefix means are bounded below in original
units, scaled by the diagonal prefix products `B 0 0` and `B.det`. -/
theorem IsStrongSplittingMap.transformed_prefix_lower_original_units
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T η r : ℝ} {p : M} {y : Fin 2 → ℝ → M → ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsLowerTriangular)
    (hB0 : 0 < B 0 0) (hB1 : 0 < B 1 1) {c : Fin 2 → ℝ}
    (hy : IsStrongSplittingMap g K T η r p (fun i s z => ∑ j, B i j * (y j s z - c j)))
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ha : a ≤ splittingStart T η r) (hTb : T ≤ b)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 24)) (hr : 0 < r)
    (hdiff : ∀ j, ∀ t ∈ Icc (T - r ^ 2) (T - r ^ 2 / 2), ∀ x,
      MDifferentiableAt I 𝓘(ℝ) (y j t) x) :
    r ^ 2 / 4 ≤ B 0 0 * ∫ t in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x,
      regularizedGradientLength g (y 0) 0 t x ∂conjugateKernelMeasure g K T p t ∧
    r ^ 2 / 4 ≤ B.det * ∫ t in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x,
      regularizedOrderedTwoJacobian g y 0 t x ∂conjugateKernelMeasure g K T p t := by
  obtain ⟨h1, h2⟩ := hy.half_age_prefix_jacobian_integrals_ge hK hg ha hTb hη hr
  have hvw : T - r ^ 2 ≤ T - r ^ 2 / 2 := by nlinarith only [sq_nonneg r]
  have hdet : B.det = B 0 0 * B 1 1 := by
    rw [Matrix.det_of_isLowerTriangular B hB, Fin.prod_univ_two]
  have hdet0 : 0 < B.det := hdet ▸ mul_pos hB0 hB1
  constructor
  · refine h1.trans_eq ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hvw] at ht
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      regularizedGradientLength_zero_centered_lowerTriangular_first g y B hB hB0 c t x
        (hdiff 0 t ht x))
  · refine h2.trans_eq ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hvw] at ht
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [regularizedOrderedTwoJacobian_zero_centered_lowerTriangular g y B hB c t x
      (fun j => hdiff j t ht x), abs_of_pos hdet0]

end RicciFlow.Bamler.Structure
