/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.Contract
import RicciFlow.Analysis.LinearAlgebra.EuclideanMatrixPerturbation
import DifferentialGeometry.Bundle.PartialMfderiv.Basic

/-! Matrix coordinate actions, their multiplication order and actual differentials. -/

noncomputable section
open Matrix Finset Bundle Manifold WithLp
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian

@[simp] theorem transformCoordinates_one {M : Type*} {k : ℕ} (u : Fin k → M → ℝ) :
    transformCoordinates (1 : Matrix (Fin k) (Fin k) ℝ) u = u := by
  funext a x
  simp [transformCoordinates, Matrix.one_apply]

/-- The matrices act on coordinate columns from the left. -/
theorem transformCoordinates_mul {M : Type*} {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → M → ℝ) :
    transformCoordinates (A * B) u = transformCoordinates A (transformCoordinates B u) := by
  funext a x
  simp only [transformCoordinates, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Changing the coordinate frame uses `A*B⁻¹`, in that order. -/
theorem transformCoordinates_transition {M : Type*} {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → M → ℝ) (hB : B.det ≠ 0) :
    transformCoordinates (A * B⁻¹) (transformCoordinates B u) = transformCoordinates A u := by
  rw [← transformCoordinates_mul, mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Constant row combinations act on the actual scalar differentials at any
point where the original coordinates are differentiable. -/
theorem mvfderiv_transformCoordinates {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (u : Fin k → M → ℝ) {x : M}
    (hu : ∀ b, MDifferentiableAt I 𝓘(ℝ, ℝ) (u b) x)
    (w : TangentSpace I x) (a : Fin k) :
    mvfderiv I (transformCoordinates A u a) x w = ∑ b, A a b * mvfderiv I (u b) x w := by
  have he : transformCoordinates A u a = ∑ b, A a b • u b := by
    funext y
    simp [transformCoordinates]
  rw [he, mvfderiv_finset_sum_at _ _ w (fun b _ => (hu b).const_smul (A a b))]
  apply sum_congr rfl
  intro b _
  have hh := congrArg (fun T => T w) (mvfderiv_const_mul I (A a b) (hu b))
  exact hh

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- An arbitrary fixed matrix transforms the joint differential with an
explicit rank factor in the infinity operator convention. -/
theorem IsHarmonicSplittingOnBall.differential_transform_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r ε : ℝ} (h : IsHarmonicSplittingOnBall g u p r ε)
    (A : Matrix (Fin k) (Fin k) ℝ) (x : M) (hx : x ∈ riemannianBallOf g p r)
    (w : TangentSpace I x) :
    ‖toLp 2 (fun a => mvfderiv I (transformCoordinates A u a) x w)‖ ≤
      (k : ℝ) * ‖A‖ * (1 + ε) * Real.sqrt (g.inner x w w) := by
  have hU : IsOpen (riemannianBallOf g p r) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hd (a : Fin k) : MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x :=
    ((h.smooth a).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  simp_rw [mvfderiv_transformCoordinates A u hd w]
  have hm := Matrix.norm_toLp_mulVec_le A (fun a => mvfderiv I (u a) x w)
  apply hm.trans
  calc
    _ ≤ (k : ℝ) * ‖A‖ * ((1 + ε) * Real.sqrt (g.inner x w w)) :=
      mul_le_mul_of_nonneg_left (h.differential x hx w) (by positivity)
    _ = _ := by ring

end CheegerJiangNaber
