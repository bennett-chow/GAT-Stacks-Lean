/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/

import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientSegments
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanSquare

/-! Actual minimizing-segment control of squared function oscillation. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison
section Segments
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


/-- Squared endpoint variation is controlled by length squared times the
unit-interval integral of the actual squared gradient. -/
theorem enorm_sub_sq_le_lintegral_gradient_sq_minJoin
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {f : M → ℝ} (x y : M)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt I 𝓘(ℝ, ℝ) 1 f (minJoin g hEnorm x y t)) :
    ‖f y - f x‖ₑ ^ 2 ≤ riemannianEDist I x y ^ 2 *
      ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal (g.inner (minJoin g hEnorm x y t)
          (gradFun g f (minJoin g hEnorm x y t))
          (gradFun g f (minJoin g hEnorm x y t))) := by
  let ν := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let F := fun t => ENNReal.ofReal (Real.sqrt (g.inner (minJoin g hEnorm x y t)
    (gradFun g f (minJoin g hEnorm x y t)) (gradFun g f (minJoin g hEnorm x y t))))
  have hc : ContinuousOn F (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.comp
      (continuousAt_inner_gradFun g (hf t ht) (hf t ht))).comp
        (minJoin_cont g hEnorm x y).continuousAt).continuousWithinAt
  have hm : AEMeasurable F ν := hc.aemeasurable measurableSet_Icc
  have hsq := sq_lintegral_le_lintegral_sq hm
  have hp := pow_le_pow_left' (enorm_sub_le_lintegral_gradient_minJoin g hEnorm x y hf) 2
  rw [mul_pow] at hp
  apply hp.trans ((mul_le_mul' le_rfl hsq).trans_eq ?_)
  congr 1
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only [F]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (metric_inner_self_nonneg g _ _)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pairwise squared oscillation is controlled by the actual squared gradient
on a triple ball, with the squared radius and relative endpoint volumes. -/
theorem lintegral_pair_enorm_sub_sq_le_gradient_sq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B U : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hU : IsOpen U)
    (hballU : {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)} ⊆ U)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U) :
    (∫⁻ xy in A ×ˢ B, ‖f xy.1 - f xy.2‖ₑ ^ 2
      ∂((Integral.Measure.riemannianVolumeMeasure I M g).prod
        (Integral.Measure.riemannianVolumeMeasure I M g))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        ENNReal.ofReal (2 * r) ^ 2 *
        (Integral.Measure.riemannianVolumeMeasure I M g A +
          Integral.Measure.riemannianVolumeMeasure I M g B) *
        ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
          ENNReal.ofReal (g.inner y (gradFun g f y) (gradFun g f y))
          ∂Integral.Measure.riemannianVolumeMeasure I M g := by
  let μ := Integral.Measure.riemannianVolumeMeasure I M g
  let G := fun y => (U.indicator (fun z =>
    ENNReal.ofReal (Real.sqrt (g.inner z (gradFun g f z) (gradFun g f z)))) y) ^ 2
  have hG : Measurable G := (measurable_indicator_gradient_norm g hU hf).pow_const 2
  have hGU {y : M} (hy : y ∈ U) : G y =
      ENNReal.ofReal (g.inner y (gradFun g f y) (gradFun g f y)) := by
    dsimp only [G]
    rw [indicator_of_mem hy, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (metric_inner_self_nonneg g y _)]
  have hseg := lintegral_minJoin_le_of_subsets_ball g hEnorm hn o hq hr hA hB
    hAsub hBsub hRic G hG
  have henergy :
      (∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}, G y ∂μ) =
      ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
        ENNReal.ofReal (g.inner y (gradFun g f y) (gradFun g f y)) ∂μ := by
    apply setLIntegral_congr_fun
    · exact (isOpen_lt ((continuous_riemannianEDist_to (I := I) o).congr
        (fun _ => riemannianEDist_comm)) continuous_const).measurableSet
    · intro y hy
      exact hGU (hballU hy)
  rw [henergy] at hseg
  have hpoint {xy : M × M} (hxy : xy ∈ A ×ˢ B) :
      ‖f xy.1 - f xy.2‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * r) *
        (riemannianEDist I xy.1 xy.2 * ∫⁻ t in Icc (0 : ℝ) 1,
          G (minJoin g hEnorm xy.1 xy.2 t)) := by
    have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : minJoin g hEnorm xy.1 xy.2 t ∈ U :=
      hballU (minJoin_mem_ball_three_mul g hEnorm o hr (hAsub hxy.1) (hBsub hxy.2) ht)
    have h := enorm_sub_sq_le_lintegral_gradient_sq_minJoin g hEnorm xy.1 xy.2
      (fun t ht => hf.contMDiffAt (hU.mem_nhds (hpath t ht)))
    have hdist : riemannianEDist I xy.1 xy.2 ≤ ENNReal.ofReal (2 * r) := by
      calc
        _ ≤ riemannianEDist I xy.1 o + riemannianEDist I o xy.2 := riemannianEDist_triangle
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add
          (by rw [riemannianEDist_comm]; exact (hAsub hxy.1).le) (hBsub hxy.2).le
        _ = _ := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
    calc
      _ = ‖f xy.2 - f xy.1‖ₑ ^ 2 := by rw [enorm_sub_rev]
      _ ≤ _ := h
      _ = riemannianEDist I xy.1 xy.2 ^ 2 *
          ∫⁻ t in Icc (0 : ℝ) 1, G (minJoin g hEnorm xy.1 xy.2 t) := by
        congr 1
        apply setLIntegral_congr_fun measurableSet_Icc
        intro t ht
        exact (hGU (hpath t ht)).symm
      _ ≤ _ := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul' (mul_le_mul' hdist le_rfl) (le_refl
            (∫⁻ t in Icc (0 : ℝ) 1, G (minJoin g hEnorm xy.1 xy.2 t)))
  calc
    _ ≤ ∫⁻ xy in A ×ˢ B, ENNReal.ofReal (2 * r) *
        (riemannianEDist I xy.1 xy.2 * ∫⁻ t in Icc (0 : ℝ) 1,
          G (minJoin g hEnorm xy.1 xy.2 t)) ∂μ.prod μ :=
      setLIntegral_mono' (hA.prod hB) (fun xy hxy => hpoint hxy)
    _ = ENNReal.ofReal (2 * r) * ∫⁻ xy in A ×ˢ B,
        (riemannianEDist I xy.1 xy.2 * ∫⁻ t in Icc (0 : ℝ) 1,
          G (minJoin g hEnorm xy.1 xy.2 t)) ∂μ.prod μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := (mul_le_mul' le_rfl hseg).trans_eq (by ring)
end Segments
end DifferentialGeometry
