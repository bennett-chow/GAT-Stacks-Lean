/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianPythagoreanIntegrated
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.MinJoinEndpointGradientVelocityL1
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianEndpointMean
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.MinJoinDistanceFTC
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianEndpointDerivative
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.GradientAlongCurve
import DifferentialGeometry.Geometry.Comparison.Distance.Gradient
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanOscillation

/-! Integrated actual Pythagorean discrepancy along minimizing geodesics. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Geodesic Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [MetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- The integrated Pythagorean estimate with its actual velocity error
eliminated using squared-gradient excess and scalar endpoint separation.
Only the actual connecting and comparison Hessian integrals remain. No
measurability hypothesis is imposed on the family of connecting segments. -/
theorem enorm_pythagorean_discrepancy_increment_le_hessian_and_endpoint_defect
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x p q : M)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      MapsTo (minJoin g hEnorm x (minJoin g hEnorm p q t)) (Icc (0 : ℝ) 1) U)
    {ε : ℝ}
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, g.inner (minJoin g hEnorm p q t)
      (gradFun g f (minJoin g hEnorm p q t)) (gradFun g f (minJoin g hEnorm p q t)) ≤ 1 + ε) :
    let σ := minJoin g hEnorm p q
    let α := f q - f p
    let Hseg := fun y z => (riemannianEDist I y z) ^ 2 * ∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm y z t) 2
        (hessTensorAt g f (minJoin g hEnorm y z t))))
    ‖((riemannianEDist I x q).toReal ^ 2 - (f q - f x) ^ 2) -
        ((riemannianEDist I x p).toReal ^ 2 - (f p - f x) ^ 2)‖ₑ ≤
      2 * (ENNReal.ofReal |α| * (∫⁻ t in Icc (0 : ℝ) 1, Hseg x (σ t)) +
        ENNReal.ofReal (dist x p + dist p q) *
          ENNReal.ofReal (Real.sqrt ((riemannianEDist I p q).toReal ^ 2 -
            α ^ 2 + ε * α ^ 2))) + ENNReal.ofReal (2 * |α|) * Hseg p q := by
  let σ := minJoin g hEnorm p q
  let α := f q - f p
  let Q := fun t => g.inner (σ t)
    (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t))
    (mfderiv 𝓘(ℝ, ℝ) I σ t 1 - α • gradFun g f (σ t))
  let Eerr := fun t => ENNReal.ofReal (Real.sqrt (Q t))
  let R := dist x p + dist p q
  let Hseg := fun y z => (riemannianEDist I y z) ^ 2 * ∫⁻ t in Icc (0 : ℝ) 1,
    ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm y z t) 2
      (hessTensorAt g f (minJoin g hEnorm y z t))))
  let μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  have hσU : MapsTo σ (Icc (0 : ℝ) 1) U := by
    intro t ht
    simpa only [minJoin_one] using hpath t ht (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  have hQ : ContinuousOn Q (Icc (0 : ℝ) 1) :=
    continuousOn_minJoin_scaled_gradient_velocity_energy g hEnorm hU hf p q α hσU
  have hE : AEMeasurable Eerr μ :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_sqrt.comp_continuousOn hQ)).aemeasurable measurableSet_Icc
  have hR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (riemannianEDist I x (σ t)).toReal ≤ R := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
    have hL := (lipschitzWith_minJoin g hEnorm p q).dist_le_mul 0 t
    simp only [minJoin_zero, coe_nndist, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg ht.1] at hL
    have hs : dist p (σ t) ≤ dist p q :=
      hL.trans (by simpa using mul_le_mul_of_nonneg_left ht.2 (dist_nonneg : 0 ≤ dist p q))
    exact (dist_triangle x p (σ t)).trans (add_le_add le_rfl hs)
  have hV := lintegral_minJoin_endpoint_gradient_velocity_error_le g hEnorm hU hf p q hσU hgrad
  have hI :
      (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal |α| * Hseg x (σ t) +
        ENNReal.ofReal ((riemannianEDist I x (σ t)).toReal * Real.sqrt (Q t))) ≤
      ENNReal.ofReal |α| * (∫⁻ t in Icc (0 : ℝ) 1, Hseg x (σ t)) +
        ENNReal.ofReal R * ENNReal.ofReal (Real.sqrt
          ((riemannianEDist I p q).toReal ^ 2 - α ^ 2 + ε * α ^ 2)) := by
    calc
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
          ENNReal.ofReal |α| * Hseg x (σ t) + ENNReal.ofReal R * Eerr t := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        apply add_le_add le_rfl
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hR t ht)) le_rfl
      _ = ENNReal.ofReal |α| * (∫⁻ t in Icc (0 : ℝ) 1, Hseg x (σ t)) +
          ENNReal.ofReal R * (∫⁻ t in Icc (0 : ℝ) 1, Eerr t) := by
        have hRE : AEMeasurable (fun t => ENNReal.ofReal R * Eerr t) μ :=
          aemeasurable_const.mul hE
        rw [lintegral_add_right' (fun t => ENNReal.ofReal |α| * Hseg x (σ t)) hRE,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hV)
  have hb := enorm_pythagorean_discrepancy_increment_le_hessian_and_velocity_error
    g hEnorm hU hf x p q hpath
  exact hb.trans (add_le_add (mul_le_mul' le_rfl hI) le_rfl)
end DifferentialGeometry
