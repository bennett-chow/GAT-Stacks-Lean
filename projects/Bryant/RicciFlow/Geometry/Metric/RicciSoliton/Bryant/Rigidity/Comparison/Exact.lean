/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Differential

/-! # The exact scalar comparison equation

The normal is the unit positive gradient of the potential. Tangential energies are
displayed in any orthonormal completion of this normal. The resulting differential
inequality is independent of the choice of frame. -/

set_option autoImplicit false
noncomputable section

open Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace BryantComparison

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {φ : ℝ → ℝ}

/-- Scalar differential evaluated as a real number. -/
def dEval (u : M → ℝ) (x : M) (Y : TangentSpace I₄ x) : ℝ :=
  mfderiv I₄ 𝓘(ℝ, ℝ) u x Y

/-- Squared intrinsic gradient of a scalar function restricted to the three tangent directions. -/
def tangentEnergy (u : M → ℝ) (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x)) : ℝ :=
  ∑ i : Fin 3, dEval u x (b i.succ) ^ 2

/-- Squared norm of the trace-free tangential restriction of Ricci. -/
def shearEnergy (g : SmoothRiemannianMetric I₄ M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x)) : ℝ :=
  ∑ i, ∑ j, (levelShear (ricciMatrix g x b) i j) ^ 2

omit [SigmaCompactSpace M] in
/-- Orthogonal splitting of the intrinsic Ricci norm after the contracted Bianchi identity. -/
theorem Local.ricci_norm_comparison (hs : PositiveSolitonChart g f) (hφ : ContDiff ℝ ∞ φ)
    (x : M) (q : ℝ) (hq : 0 < q) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (hb : IsMetricOrthonormal g x b) (hX : gradFun g f x = q • b 0) :
    let R := metricScalarAt g x
    let p := deriv φ (f x)
    let w := difference g f hφ
    let v := dEval w x (gradFun g f x) / q ^ 2
    normSq0S g x 2 (metricRicciAt g x) =
      (R ^ 2 + R * (p + v) + (p + v) ^ 2) / 3 +
        tangentEnergy w x b / (2 * q ^ 2) + shearEnergy g x b := by
  let w := difference g f hφ
  let p := deriv φ (f x)
  let D := mfderiv I₄ 𝓘(ℝ, ℝ) w x
  let A := ricciMatrix g x b
  have h₀ : dEval w x (gradFun g f x) = q * dEval w x (b 0) := by
    rw [hX]
    exact D.map_smul q (b 0)
  have hnormal : dEval w x (b 0) = -2 * (q * A 0 0) - p * q := by
    have h := Local.difference_differential hs hφ x (b 0)
    rw [hX] at h
    simp only [map_smul, smul_apply, smul_eq_mul, hb 0 0, ite_true, mul_one] at h
    exact h
  have hrr : A 0 0 = -(p + dEval w x (gradFun g f x) / q ^ 2) / 2 := by
    rw [h₀, hnormal]
    field_simp
    ring
  have hrt (i : Fin 3) : A 0 i.succ = -dEval w x (b i.succ) / (2 * q) := by
    have h := Local.difference_differential hs hφ x (b i.succ)
    rw [hX] at h
    have he : dEval w x (b i.succ) = -2 * (q * A 0 i.succ) := by
      simp only [map_smul, smul_apply, smul_eq_mul, hb 0 i.succ,
        Ne.symm (Fin.succ_ne_zero i), ite_false, mul_zero, sub_zero] at h
      exact h
    rw [he]
    field_simp
  exact (ricciMatrix_norm g x b hb).symm.trans (by
    simpa only [A, w, p, tangentEnergy, shearEnergy, ricciMatrix_trace g x b hb] using
      ricci_block_norm_of_scalar_differential A (ricciMatrix_symm g x b) p
        (dEval w x (gradFun g f x) / q ^ 2) q (fun i => dEval w x (b i.succ))
        hq.ne' hrr hrt)

theorem ricci_norm_comparison (hs : NormalizedSmoothSoliton g f) (hφ : ContDiff ℝ ∞ φ)
    (x : M) (q : ℝ) (hq : 0 < q) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (hb : IsMetricOrthonormal g x b) (hX : gradFun g f x = q • b 0) :
    let R := metricScalarAt g x
    let p := deriv φ (f x)
    let w := difference g f hφ
    let v := dEval w x (gradFun g f x) / q ^ 2
    normSq0S g x 2 (metricRicciAt g x) =
      (R ^ 2 + R * (p + v) + (p + v) ^ 2) / 3 +
        tangentEnergy w x b / (2 * q ^ 2) + shearEnergy g x b :=
  Local.ricci_norm_comparison hs.toChart hφ x q hq b hb hX

/-- The scalar profile equation at one potential value. It is invariant under translation. -/
def ProfileEquationAt (φ : ℝ → ℝ) (s : ℝ) : Prop :=
  (1 - φ s) * deriv (deriv φ) s + deriv φ s +
    (2 / 3) * ((φ s) ^ 2 + φ s * deriv φ s + (deriv φ s) ^ 2) = 0

omit [SigmaCompactSpace M] in
/-- Exact comparison (Lemma 4.1), in any frame whose positive normal is the gradient direction. -/
theorem Local.exact_comparison (hs : PositiveSolitonChart g f) (hφ : ContDiff ℝ ∞ φ)
    (x : M) (hODE : ProfileEquationAt φ (f x)) (q : ℝ) (hq : 0 < q)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x)) (hb : IsMetricOrthonormal g x b)
    (hX : gradFun g f x = q • b 0) :
    let w := difference g f hφ
    let R := metricScalarAt g x
    let F := φ (f x)
    let p := deriv φ (f x)
    let pp := deriv (deriv φ) (f x)
    let Xw := dEval w x (gradFun g f x)
    weightedLaplacian g (-f) w x + 2 * (R + 2 * p) / (3 * q ^ 2) * Xw -
      (pp - 4 / 3 * F - 2 / 3 * p) * w x =
      -(2 / 3) * (w x) ^ 2 - (2 / 3) * (Xw / q ^ 2) ^ 2 -
        tangentEnergy w x b / q ^ 2 - 2 * shearEnergy g x b := by
  dsimp only
  rw [Local.laplacian_difference hs hφ x, Local.ricci_norm_comparison hs hφ x q hq b hb hX]
  simp only [difference_apply]
  have h := scalar_comparison_expansion (metricScalarAt g x) (φ (f x)) (deriv φ (f x))
    (deriv (deriv φ) (f x)) (dEval (difference g f hφ) x (gradFun g f x) / q ^ 2)
    (tangentEnergy (difference g f hφ) x b / q ^ 2) (shearEnergy g x b) hODE
  linear_combination h

theorem exact_comparison (hs : NormalizedSmoothSoliton g f) (hφ : ContDiff ℝ ∞ φ)
    (x : M) (hODE : ProfileEquationAt φ (f x)) (q : ℝ) (hq : 0 < q)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x)) (hb : IsMetricOrthonormal g x b)
    (hX : gradFun g f x = q • b 0) :
    let w := difference g f hφ
    let R := metricScalarAt g x
    let F := φ (f x)
    let p := deriv φ (f x)
    let pp := deriv (deriv φ) (f x)
    let Xw := dEval w x (gradFun g f x)
    weightedLaplacian g (-f) w x + 2 * (R + 2 * p) / (3 * q ^ 2) * Xw -
      (pp - 4 / 3 * F - 2 / 3 * p) * w x =
      -(2 / 3) * (w x) ^ 2 - (2 / 3) * (Xw / q ^ 2) ^ 2 -
        tangentEnergy w x b / q ^ 2 - 2 * shearEnergy g x b :=
  Local.exact_comparison hs.toChart hφ x hODE q hq b hb hX

omit [SigmaCompactSpace M] in
/-- The frame-independent linear elliptic inequality on the regular set of the potential. -/
theorem Local.comparison_le_zero (hs : PositiveSolitonChart g f) (hφ : ContDiff ℝ ∞ φ)
    (x : M) (hx : gradFun g f x ≠ 0) (hODE : ProfileEquationAt φ (f x)) :
    let w := difference g f hφ
    let R := metricScalarAt g x
    let F := φ (f x)
    let p := deriv φ (f x)
    let pp := deriv (deriv φ) (f x)
    weightedLaplacian g (-f) w x +
        2 * (R + 2 * p) / (3 * (1 - R)) * dEval w x (gradFun g f x) -
        (pp - 4 / 3 * F - 2 / 3 * p) * w x ≤ 0 := by
  obtain ⟨q, b, hq, hq₂, hb, hX⟩ := exists_gradient_frame x hx
  have h := Local.exact_comparison hs hφ x hODE q hq b hb hX
  have hscalar := hs.hamilton x
  have hsq : 1 - metricScalarAt g x = q ^ 2 := by linarith
  dsimp only at h ⊢
  rw [hsq, h]
  have htan : 0 ≤ tangentEnergy (difference g f hφ) x b :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hshear : 0 ≤ shearEnergy g x b :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [sq_nonneg (difference g f hφ x),
    sq_nonneg (dEval (difference g f hφ) x (gradFun g f x) / q ^ 2),
    div_nonneg htan (sq_nonneg q), hshear]

theorem comparison_le_zero (hs : NormalizedSmoothSoliton g f) (hφ : ContDiff ℝ ∞ φ)
    (x : M) (hx : gradFun g f x ≠ 0) (hODE : ProfileEquationAt φ (f x)) :
    let w := difference g f hφ
    let R := metricScalarAt g x
    let F := φ (f x)
    let p := deriv φ (f x)
    let pp := deriv (deriv φ) (f x)
    weightedLaplacian g (-f) w x +
        2 * (R + 2 * p) / (3 * (1 - R)) * dEval w x (gradFun g f x) -
        (pp - 4 / 3 * F - 2 / 3 * p) * w x ≤ 0 :=
  Local.comparison_le_zero hs.toChart hφ x hx hODE

end BryantComparison
