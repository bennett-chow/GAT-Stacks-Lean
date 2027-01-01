/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HessianMinJoinVariation
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanOscillation

/-! Endpoint coordinate differences approximate actual geodesic derivatives. -/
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
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- The derivative at every point of the canonical minimizing segment differs
from the actual endpoint increment by its distance-squared Hessian integral.
This controls the endpoint derivatives needed in first-variation arguments. -/
theorem enorm_deriv_minJoin_sub_endpoint_difference_le_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (x y : M)
    (hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖deriv (f ∘ minJoin g hEnorm x y) t - (f y - f x)‖ₑ ≤
      (riemannianEDist I x y) ^ 2 * ∫⁻ a in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm x y a) 2
          (hessTensorAt g f (minJoin g hEnorm x y a)))) := by
  let γ := minJoin g hEnorm x y
  let μ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    intrinsicGeodesic_contMDiff g hEnorm x (minimizingVec g hEnorm x y)
  have hpre : IsOpen (γ ⁻¹' U) := hU.preimage hγ.continuous
  have hcomp : ContDiffOn ℝ ∞ (f ∘ γ) (γ ⁻¹' U) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp hγ.contMDiffOn (fun _ hz => hz))
  have hd : ContDiffOn ℝ 1 (deriv (f ∘ γ)) (Icc (0 : ℝ) 1) :=
    (hcomp.deriv_of_isOpen hpre (by simp)).mono hpath
  have hi : Integrable (deriv (f ∘ γ)) μ := hd.continuousOn.integrableOn_Icc
  have hFTC := intervalIntegral.integral_deriv_of_contDiffOn_Icc
    ((hcomp.of_le (by simp)).mono hpath : ContDiffOn ℝ 1 (f ∘ γ) (Icc (0 : ℝ) 1))
    zero_le_one
  rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] at hFTC
  change (∫ a, deriv (f ∘ γ) a ∂μ) = f (γ 1) - f (γ 0) at hFTC
  simp only [γ, minJoin_one, minJoin_zero] at hFTC
  rw [← hFTC]
  apply (enorm_sub_integral_le_lintegral_enorm_sub hi (deriv (f ∘ γ) t)).trans
  calc
    _ ≤ ∫⁻ _a, ((riemannianEDist I x y) ^ 2 * (∫⁻ z in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt (normSq0S g (γ z) 2 (hessTensorAt g f (γ z)))))) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
      exact enorm_deriv_minJoin_sub_le_lintegral_hessian g hEnorm hU hf x y hpath ha ht
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]
end DifferentialGeometry
