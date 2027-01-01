/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientSegments
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.TripleSegmentSelection

/-! Selecting actual triples with controlled connecting-segment Hessian errors.
This is a zero-model prerequisite for the comparison in CC96 (2.67)--(2.79). -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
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

/-- Small actual Hessian mass selects a triple with controlled direct and
nested Hessian integrals. All comparison segments remain in the given open
smoothness domain by the ninefold-ball hypothesis. -/
theorem exists_minJoin_triple_with_small_hessian_errors
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B C U : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hCsub : C ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hU : IsOpen U)
    (hballU : {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)} ⊆ U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {η : ℝ≥0∞}
    (hsmall :
      let μ := riemannianVolumeMeasure I M g
      let D := {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      let K := fun R : ℝ => ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * R))) * ENNReal.ofReal (2 * R)
      K r * (μ B + μ C) *
        (μ A * ENNReal.ofReal (2 * r) + ENNReal.ofReal (6 * r) * K (3 * r) * (μ A + μ D)) *
          (∫⁻ z in {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)},
            ENNReal.ofReal (Real.sqrt (normSq0S g z 2 (hessTensorAt g f z))) ∂μ) <
            η * (μ A * (μ B * μ C))) :
    let Hseg := fun y z => riemannianEDist I y z ^ 2 * ∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (normSq0S g (minJoin g hEnorm y z t) 2
        (hessTensorAt g f (minJoin g hEnorm y z t))))
    ∃ x ∈ A, ∃ p ∈ B, ∃ z ∈ C, Hseg p z + riemannianEDist I p z *
      (∫⁻ t in Icc (0 : ℝ) 1, Hseg x (minJoin g hEnorm p z t)) < η := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let Hnorm := fun y => ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)))
  let G := U.indicator Hnorm
  have hc : ContinuousOn Hnorm U := by
    intro y hy
    exact ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.comp
      (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf hy)).continuousWithinAt
  have hG : Measurable G := hc.measurable_piecewise continuous_const.continuousOn
    hU.measurableSet
  have henergy :
      (∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}, G y ∂μ) =
      ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (9 * r)}, Hnorm y ∂μ := by
    apply setLIntegral_congr_fun
    · exact (isOpen_lt ((continuous_riemannianEDist_to (I := I) o).congr
        (fun _ => riemannianEDist_comm)) continuous_const).measurableSet
    · intro y hy
      exact indicator_of_mem (hballU hy) _
  dsimp only [μ, Hnorm] at henergy
  obtain ⟨x, hxA, p, hpB, z, hzC, htr⟩ :=
    exists_minJoin_triple_with_small_combined_segment_error g hEnorm hn o hq hr hA hB hC
      hAsub hBsub hCsub hRic G hG (η := η) (by simpa only [henergy] using hsmall)
  have hσ3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      riemannianEDist I o (minJoin g hEnorm p z t) < ENNReal.ofReal (3 * r) :=
    minJoin_mem_ball_three_mul g hEnorm o hr (hBsub hpB) (hCsub hzC) ht
  have hσU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : minJoin g hEnorm p z t ∈ U :=
    hballU ((hσ3 t ht).trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  have hx3 : riemannianEDist I o x < ENNReal.ofReal (3 * r) :=
    (hAsub hxA).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      minJoin g hEnorm x (minJoin g hEnorm p z t) s ∈ U := by
    apply hballU
    have hb := minJoin_mem_ball_three_mul g hEnorm o (show 0 < 3 * r by positivity)
      hx3 (hσ3 t ht) hs
    change riemannianEDist I o (minJoin g hEnorm x (minJoin g hEnorm p z t) s) <
      ENNReal.ofReal (9 * r)
    simpa only [show (3 : ℝ) * (3 * r) = 9 * r by ring] using hb
  have hdir : (∫⁻ t in Icc (0 : ℝ) 1, G (minJoin g hEnorm p z t)) =
      ∫⁻ t in Icc (0 : ℝ) 1, Hnorm (minJoin g hEnorm p z t) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact indicator_of_mem (hσU t ht) _
  have hnested : (∫⁻ t in Icc (0 : ℝ) 1,
      riemannianEDist I x (minJoin g hEnorm p z t) ^ 2 *
        (∫⁻ s in Icc (0 : ℝ) 1, G (minJoin g hEnorm x (minJoin g hEnorm p z t) s))) =
      ∫⁻ t in Icc (0 : ℝ) 1,
        riemannianEDist I x (minJoin g hEnorm p z t) ^ 2 *
          (∫⁻ s in Icc (0 : ℝ) 1, Hnorm (minJoin g hEnorm x (minJoin g hEnorm p z t) s)) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    apply congrArg (fun a : ℝ≥0∞ => riemannianEDist I x (minJoin g hEnorm p z t) ^ 2 * a)
    apply setLIntegral_congr_fun measurableSet_Icc
    intro s hs
    exact indicator_of_mem (hpath t ht s hs) _
  refine ⟨x, hxA, p, hpB, z, hzC, ?_⟩
  simpa only [hdir, hnested] using htr
end DifferentialGeometry
