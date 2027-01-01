/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.HessianTripleSelection
import CheegerColdingNaber.Geometry.Metric.HessianMeanMass

/-! Selecting actual triples from normalized invariant Hessian L2 energy.
This is a zero-model prerequisite for the comparison in CC96 (2.67)--(2.79). -/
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

/-- Actual normalized Hessian L2 energy selects three endpoints with small
direct and nested Hessian errors. Relative endpoint volumes enter the exact
threshold, without an absolute noncollapse assumption. -/
theorem exists_minJoin_triple_with_small_hessian_errors_of_normalized_energy
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B C U K₀ : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hCsub : C ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hU : IsOpen U)
    (hK : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hballK : {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)} ⊆ K₀)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hE : (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂(riemannianVolumeMeasure I M g)[|{y : M |
        riemannianEDist I o y < ENNReal.ofReal (9 * r)}]) ≤ ε ^ 2)
    {η : ℝ≥0∞}
    (hsmall :
      let μ := riemannianVolumeMeasure I M g
      let D := {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      let K := fun R : ℝ => ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) * ENNReal.ofReal (2 * R)
      K r * (μ B + μ C) *
        (μ A * ENNReal.ofReal (2 * r) + ENNReal.ofReal (6 * r) * K (3 * r) * (μ A + μ D)) *
          (μ {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)} * ENNReal.ofReal ε) <
            η * (μ A * (μ B * μ C))) :
    let Hseg := fun y z => riemannianEDist I y z ^ 2 * ∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm y z t) 2
        (hessTensorAt g f (minJoin g hEnorm y z t))))
    ∃ x ∈ A, ∃ p ∈ B, ∃ z ∈ C, Hseg p z + riemannianEDist I p z *
      (∫⁻ t in Icc (0 : ℝ) 1, Hseg x (minJoin g hEnorm p z t)) < η := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hmass := lintegral_hessian_norm_le_mass_mul_of_normalized_energy g
    (μ := μ) hU hK hKU hballK hf hε hE
  apply exists_minJoin_triple_with_small_hessian_errors g hEnorm hn o hq hr
    hA hB hC hAsub hBsub hCsub hRic hU (hballK.trans hKU) hf
  exact (mul_le_mul' le_rfl hmass).trans_lt hsmall
end DifferentialGeometry
