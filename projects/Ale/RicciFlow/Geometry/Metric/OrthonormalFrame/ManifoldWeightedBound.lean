/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.ManifoldWeightedAtlasDerivative
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Uniform bounds for manifold weighted-center derivatives

The sample directional bound gives the full two-slot tensor norm. The scalar
weight term uses exact duality, so it has no additional dimension loss.
-/

noncomputable section
open Bundle Matrix Filter Set
open scoped Matrix.Norms.L2Operator Manifold ContDiff Topology
namespace FiberBundle.WeightedCoframeData
variable {n E : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [TopologicalSpace (TotalSpace (EuclideanSpace ℝ n) V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle (EuclideanSpace ℝ n) V] [VectorBundle ℝ (EuclideanSpace ℝ n) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ n) V I]
  [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ n) V]
  {ι : Type*} {β : ι → Type*} [∀ i, Fintype (β i)]

/-- Directional sample bounds and the total scalar differential norm control
the full covariant derivative of the actual center atlas. -/
theorem sqrt_sum_norm_covariantDerivative_centerAtlas_le_of_bounds
    (A : WeightedCoframeData I n V β)
    {cov : CovariantDerivative I (EuclideanSpace ℝ n) V}
    (hcov : cov.IsMetricCompatible) (i : ι) {x : M} (hx : x ∈ A.domain i)
    (T : EuclideanSpace ℝ n →L[ℝ] TangentSpace I x)
    {B W : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ A.radius i x)
    (hsample : ∀ b v w, ‖cov (fun y => (A.sample i b y).symm w) x (T v)‖ ≤
      B * ‖v‖ * ‖w‖)
    (hweight : ∑ b, ‖(mvfderiv I (A.weight i b) x).comp T‖ ≤ W) :
    Real.sqrt (∑ j, ∑ k, ‖cov
      (fun y => (A.centerAtlas.coframe i y).symm (EuclideanSpace.single k 1))
        x (T (EuclideanSpace.single j 1))‖ ^ 2) ≤
      (1 - A.radius i x)⁻¹ * ((Fintype.card n : ℝ) * B + A.radius i x * W) := by
  classical
  have hb (b : β i) : Real.sqrt (∑ j, ∑ k, ‖cov
      (fun y => (A.sample i b y).symm (EuclideanSpace.single k 1))
        x (T (EuclideanSpace.single j 1))‖ ^ 2) ≤ (Fintype.card n : ℝ) * B := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg _) hB, ?_⟩
    calc
      _ ≤ ∑ _j : n, ∑ _k : n, B ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro k _
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        simpa only [PiLp.norm_single, norm_one, mul_one] using
          hsample b (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hw (b : β i) :
      Real.sqrt (∑ j, (mvfderiv I (A.weight i b) x (T (EuclideanSpace.single j 1))) ^ 2) =
        ‖(mvfderiv I (A.weight i b) x).comp T‖ := by
    have hh := (EuclideanSpace.basisFun n ℝ).norm_dual
      ((mvfderiv I (A.weight i b) x).comp T)
    simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply] at hh
    rw [← hh, Real.sqrt_sq (norm_nonneg _)]
  have hh := A.sqrt_sum_norm_covariantDerivative_centerAtlas_manifold_le hcov i hx
    (fun j => T (EuclideanSpace.single j 1))
  simp_rw [hw] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr
    (sub_nonneg.mpr (A.radius_lt_one i x hx).le)))
  apply add_le_add _ (mul_le_mul_of_nonneg_left hweight hr)
  calc
    _ ≤ ∑ b, A.weight i b x * ((Fintype.card n : ℝ) * B) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb b) (A.weight_nonneg i x hx b)
    _ = _ := by rw [← Finset.sum_mul, A.weight_sum i x hx, one_mul]

end FiberBundle.WeightedCoframeData
