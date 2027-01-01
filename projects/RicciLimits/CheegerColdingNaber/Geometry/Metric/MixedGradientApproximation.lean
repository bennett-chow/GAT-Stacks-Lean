/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.MixedGradientSegments
import CheegerColdingNaber.Topology.MetricSpace.ApproximateBoxDirections

/-! Actual mixed-gradient bounds with explicit product-approximation errors.
Source: CN15 published (3.107)--(3.111), with the safe square-root angular error. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Connection Tensor0SBundle Geometry.Operator Geometry.Riemannian
open Geometry.Riemannian.Exponential Geometry.Riemannian.VolumeComparison

private theorem sqrt_gradient_defect_le (A q : ℝ) (hA : 1 ≤ A) :
    Real.sqrt (A ^ 2 + 1 - 2 * q) ≤
      Real.sqrt (A ^ 2 - 1) + Real.sqrt 2 * Real.sqrt (max 0 (1 - q)) := by
  have ha : 0 ≤ A ^ 2 - 1 := by nlinarith
  have hb : 0 ≤ max 0 (1 - q) := le_max_left _ _
  have hs : (Real.sqrt 2 * Real.sqrt (max 0 (1 - q))) ^ 2 = 2 * max 0 (1 - q) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hb]
  apply (Real.sqrt_le_left (by positivity)).mpr
  nlinarith [Real.sq_sqrt ha, le_max_right (0 : ℝ) (1 - q),
    mul_nonneg (Real.sqrt_nonneg (A ^ 2 - 1))
      (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (max 0 (1 - q))))]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- Actual mixed gradients away from a product strip have an explicit approximation
error plus the Hessian energy of their genuine minimizing segment. -/
theorem enorm_inner_gradFun_le_of_product_approximation
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (x y : M) (hpath : ∀ t ∈ Icc (0 : ℝ) 1, minJoin g hEnorm x y t ∈ U)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1,
      let z := minJoin g hEnorm x y t
      g.inner z (gradFun g f z) (gradFun g f z) ≤ A ^ 2)
    (hhg : ∀ t ∈ Icc (0 : ℝ) 1,
      let z := minJoin g hEnorm x y t
      Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) ≤ B)
    {Y : Type*} [PseudoMetricSpace Y] (F : M → WithLp 2 (ℝ × Y)) (V : Y → ℝ)
    (C : ℝ≥0) (hV : LipschitzWith C V) {ε δ D : ℝ}
    (hε : 0 ≤ ε) (hεδ : ε < δ) (hD : 0 ≤ D)
    (hdist : |dist x y - dist (F x) (F y)| ≤ ε)
    (hfx : |f x - (F x).fst| ≤ ε) (hfy : |f y - (F y).fst| ≤ ε)
    (hhx : |h x - V (F x).snd| ≤ ε) (hhy : |h y - V (F y).snd| ≤ ε)
    (htrans : dist (F x).snd (F y).snd ≤ D)
    (hsep : δ ≤ |(F x).fst - (F y).fst|) :
    ‖g.inner x (gradFun g f x) (gradFun g h x)‖ₑ ≤
      ENNReal.ofReal (((C : ℝ) * D + 2 * ε) / (δ - ε) +
        B * (Real.sqrt (A ^ 2 - 1) + Real.sqrt 2 *
          (D / δ + Real.sqrt (3 * ε / (δ - ε))))) +
      riemannianEDist I x y * ∫⁻ t in Icc (0 : ℝ) 1,
        let z := minJoin g hEnorm x y t
        ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z)) *
          Real.sqrt (g.inner z (gradFun g h z) (gradFun g h z)) +
          Real.sqrt (normSq0S g z 2 (hessTensorAt g h z)) *
          Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z))) := by
  have hdreal : (riemannianEDist I x y).toReal = dist x y := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hlong := WithLp.dist_fst_le (F x) (F y)
  rw [Real.dist_eq] at hlong
  have hdpos : 0 < (riemannianEDist I x y).toReal := by
    rw [hdreal]
    linarith [(abs_le.mp hdist).1]
  have H := enorm_inner_gradFun_le_endpoint_quotients_add_hessian g hEnorm hU hf hh x y
    hpath hdpos hB hfg hhg
  rw [hdreal, abs_sub_comm (h y) (h x), abs_sub_comm (f y) (f x)] at H
  have HQ := WithLp.source_direction_quotients_le_of_approximation F f h V C hV x y
    hε hεδ hD hdist hfx hfy hhx hhy htrans hsep
  apply H.trans
  refine add_le_add ?_ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add HQ.1
  apply mul_le_mul_of_nonneg_left _ hB
  have hs := sqrt_gradient_defect_le A (|f x - f y| / dist x y) hA
  rw [← mul_div_assoc] at hs
  apply hs.trans
  refine add_le_add le_rfl ?_
  exact mul_le_mul_of_nonneg_left HQ.2 (Real.sqrt_nonneg 2)
end DifferentialGeometry
