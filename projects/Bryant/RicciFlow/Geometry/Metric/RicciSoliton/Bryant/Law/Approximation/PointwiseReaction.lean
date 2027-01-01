/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.ReactionCoercivity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.ReactionSplitting

/-! # A pointwise coercive estimate for the geometric Brendle deviation -/

noncomputable section
open Set Manifold Filter
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Connection

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {x : M}

/-- The reacted norm has a strict elliptic gap once the rescaled curvature is close
to the cylinder and the rescaled deviation is small. The size of the source and of
the normal row determines the rate obtainable from the maximum principle. -/
theorem PositiveSolitonChart.brendle_pointwise_reaction (hs : PositiveSolitonChart g f)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : BryantComparison.IsMetricOrthonormal g x e) {q : ℝ} (hX : gradFun g f x = q • e 0)
    {r t C : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hR₁ : metricScalarAt g x ≤ 1) (hR : r * metricScalarAt g x ≤ 8 / 5)
    (hR₂ : r * (metricScalarAt g x) ^ 2 ≤ C * t)
    (hsmall : r * √(normSq0S g x 2 (brendleDeviation g f x)) ≤ 1 / 64)
    (hcurv : ∀ a b i j, |r * metricRm04StandardAt g x (e a) (e b) (e i) (e j) -
      cylinderCurvatureEntry a b i j| ≤ 1 / 65536)
    (hn : ∀ i, r * |tensorFrameEntries e (brendleDeviation g f x) 0 i| ≤ C * t)
    (hsrc : ∀ a b, r ^ 2 * |brendleFrameSource e g f a b| ≤ C * t) :
    let T := brendleDeviation g f
    let N := √(normSq0S g x 2 (T x))
    let D := inner0S g x 2 (weightedRoughLaplacian0S g (-f) T x) (T x)
    (-(3 / 2) * r ^ 2 * N ^ 2 - 32 * C * t * (r * N) - 13 * C ^ 2 * t ^ 2 ≤ 2 * r ^ 3 * D) := by
  let T := brendleDeviation g f
  let U := tensorFrameEntries e (T x)
  let Ric := tensorFrameEntries e (metricRicciAt g x)
  let Rm := fun a b i j => metricRm04StandardAt g x (e a) (e b) (e i) (e j)
  let R := metricScalarAt g x
  let P := transverseMatrix R
  let A := weightedRoughLaplacian0S g (-f) T x
  let N := √(normSq0S g x 2 (T x))
  let E := brendleFrameSource e g f
  let d := C*t/r
  have hn₀ : 0 ≤ N := Real.sqrt_nonneg _
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hC ht) hr.le
  have hd' : r*d = C*t := mul_div_cancel₀ _ hr.ne'
  have hu : ∀ i j, |U i j| ≤ N := abs_frameEntry_le_tensor_norm e he (T x)
  have hU : frameInner U U = N^2 := (normSq0S_eq_frameInner e he (T x)).symm.trans
    (Real.sq_sqrt (normSq0S_nonneg g x 2 (T x))).symm
  have hsym (a b) : U a b = U b a := by
    dsimp only [U, tensorFrameEntries, T]
    rw [brendleDeviation_apply, brendleDeviation_apply, ricciTensor_symm g x (e a) (e b),
      g.symm x (e a) (e b)]
    ring
  have hRc (a b) : 3*Ric a b = U a b + R*P a b := by
    dsimp only [Ric, U, tensorFrameEntries, T]
    rw [metricRicciAt_apply_eq_ricciTensor, brendleDeviation_apply,
      transverseMatrix_eq e hs.toSteadySolitonEquations he hX]
    change 3*_ = 3*_ - R*P a b + R*P a b
    ring
  have hn' (i) : |U 0 i| ≤ d := (le_div_iff₀ hr).mpr
    ((mul_comm ..).le.trans (hn i))
  have hQ := perturbed_cylinderReaction_le (r := r) (R := R) (d := d) (η := 1/65536)
    (by norm_num) hn₀ hsym (sum_brendleDeviation_frame e hs.toSteadySolitonEquations he)
    hn' hu hcurv
  rw [hU] at hQ
  have hP := transverseReaction_lower (hs.scalar_pos x).le hR₁ hn₀ hRc hu hU
  have hE (a b) : |r^2*E a b| ≤ C*t := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact hsrc a b
  have hE' := frameInner_source_bound (mul_nonneg hC ht) hE hu
  have heq : frameInner (fun i j => r^2*E i j) U = r^2*frameInner E U := by
    simp only [frameInner, Finset.mul_sum, mul_assoc]
  rw [heq] at hE'
  have hD : inner0S g x 2 A (T x) = -2*frameInner (frameCurvatureAction Rm U) U -
      2/3*R*N^2 + (2*frameInner Ric Ric-2/3*R^2)*frameInner P U + frameInner E U := by
    rw [inner0S_eq_frameInner e he]
    have hD (a b) : tensorFrameEntries e A a b = -2*frameCurvatureAction Rm U a b -
        2/3*R*U a b + (2*frameInner Ric Ric-2/3*R^2)*P a b + E a b := by
      rw [← show normSq0S g x 2 (metricRicciAt g x) = _ from normSq0S_eq_frameInner e he _]
      exact hs.brendleFrameEquation e he hX a b
    change frameInner (tensorFrameEntries e A) U = _
    rw [← hU]
    simp only [frameInner, hD, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have hElo := (abs_le.mp hE').1
  apply brendle_reaction_coercive (D := inner0S g x 2 A (T x)) hr hn₀ hd hR hsmall
    hR₂ hd'.le hQ hP _ hD
  linarith only [hElo]

end BryantBlueprint
