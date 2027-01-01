/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.HessianUniformPair
import CheegerColdingNaber.Geometry.Metric.HessianMeanMass

/-! Uniformly good actual segments from normalized Hessian L2 energy.
This is the zero-model Hessian-to-geodesic estimate underlying CC96 (2.31). -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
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
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual normalized Hessian L2 energy selects one source minimizing
segment with derivative and affine errors uniformly below η. The exact endpoint
volumes enter the smallness threshold, so no absolute noncollapse is assumed. -/
theorem exists_minJoin_pair_with_uniform_errors_of_normalized_hessian_energy
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B U K : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hballK : {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)} ⊆ K)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hE : (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂(riemannianVolumeMeasure I M g)[|{y : M |
        riemannianEDist I o y < ENNReal.ofReal (3 * r)}]) ≤ ε ^ 2)
    {η : ℝ≥0∞}
    (hsmall :
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        ENNReal.ofReal (2 * r) ^ 2 *
        (riemannianVolumeMeasure I M g A + riemannianVolumeMeasure I M g B) *
        (riemannianVolumeMeasure I M g
          {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)} * ENNReal.ofReal ε) <
        η * (riemannianVolumeMeasure I M g A * riemannianVolumeMeasure I M g B)) :
    ∃ x ∈ A, ∃ y ∈ B, (x, y) ∈ minimizingPairDomain g hEnorm ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (f ∘ minJoin g hEnorm x y) t - (f y - f x)‖ₑ < η ∧
      ‖f (minJoin g hEnorm x y t) - ((1 - t) * f x + t * f y)‖ₑ < η := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hmass := lintegral_hessian_norm_le_mass_mul_of_normalized_energy g
    (μ := μ) hU hK hKU hballK hf hε hE
  apply exists_minJoin_pair_with_uniform_errors_of_hessian_mass_lt g hEnorm hn o hq hr
    hA hB hAsub hBsub hU (hballK.trans hKU) hRic hf
  exact (mul_le_mul' le_rfl hmass).trans_lt hsmall
end DifferentialGeometry
