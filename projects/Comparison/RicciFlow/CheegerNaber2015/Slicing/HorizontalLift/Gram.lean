/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.Profile
import RicciFlow.CheegerNaber2015.Transformation.GradientGram
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! Smoothness and all-direction derivative control of the actual gradient Gram matrix. -/

noncomputable section

open Bundle Manifold Set Filter Finset
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection Geometry.Riemannian Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Sum of invariant Hilbert--Schmidt Hessian lengths of the original tuple. -/
def hessianSum (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (x : M) : ℝ :=
  ∑ a, Real.sqrt (normSq0S g x 2 (hessTensorAt g (u a) x))

omit [I.Boundaryless] [T2Space M] in
theorem hessianSum_nonneg (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (x : M) : 0 ≤ hessianSum g u x :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- The existing gradient Gram matrix in the parameter norm of the cutoffs. -/
def gram (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (x : M) : Parameters k :=
  gradientGram g u x

/-- Smooth Gram coefficients, bundled in the coordinate parameter norm. -/
theorem contMDiffOn_gradientGram (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    ContMDiffOn I 𝓘(ℝ, Parameters k) ∞ (gram g u) U := by
  apply contMDiffOn_pi_space.mpr
  intro a
  exact contMDiffOn_pi_space.mpr fun b => contMDiffOn_inner_gradFun g hU (hu a) (hu b)

/-- The matrix derivative in every tangent direction is bounded by the sum
of Hessian lengths of the splitting components times the metric speed. -/
theorem norm_mfderiv_gradientGram_apply_le (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) {x : M} (hx : x ∈ U)
    (hG : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 2)
    (w : TangentSpace I x) :
    ‖mfderiv I 𝓘(ℝ, Parameters k) (gram g u) x w‖ ≤
      (4 * hessianSum g u x) * Real.sqrt (g.inner x w w) := by
  have hb : 0 ≤ (4 * hessianSum g u x) * Real.sqrt (g.inner x w w) :=
    mul_nonneg (mul_nonneg (by norm_num) (hessianSum_nonneg g u x)) (Real.sqrt_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro b
  let L : Parameters k →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin k → ℝ) a)
  let φ := fun y => g.inner y (gradFun g (u a) y) (gradFun g (u b) y)
  have hd := ((contMDiffOn_gradientGram g u hU hu).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hp : mfderiv I 𝓘(ℝ, ℝ) φ x w = (mfderiv I 𝓘(ℝ, Parameters k) (gram g u) x w) a b :=
    DFunLike.congr_fun ((L.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv) w
  have hH (i : Fin k) : Real.sqrt (normSq0S g x 2 (hessTensorAt g (u i) x)) ≤ hessianSum g u x :=
    Finset.single_le_sum (f := fun j => Real.sqrt (normSq0S g x 2 (hessTensorAt g (u j) x)))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
  have hpair := sqrt_inner_gradFun_pairing_le_of_contMDiffOn g hU hx (hu a) (hu b)
  have hgrad : Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ 4 * hessianSum g u x := by
    apply hpair.trans
    have h₁ := mul_le_mul (hH a) (hG b) (Real.sqrt_nonneg _) (hessianSum_nonneg g u x)
    have h₂ := mul_le_mul (hH b) (hG a) (Real.sqrt_nonneg _) (hessianSum_nonneg g u x)
    linarith
  calc
    _ = |g.inner x (gradFun g φ x) w| :=
      congrArg (fun t : ℝ => |t|) (hp.symm.trans (inner_gradFun g φ x w).symm)
    _ ≤ _ := (abs_inner_le_sqrt_mul_sqrt g x (gradFun g φ x) w).trans
      (mul_le_mul_of_nonneg_right hgrad (Real.sqrt_nonneg _))

end DifferentialGeometry.HorizontalLift
