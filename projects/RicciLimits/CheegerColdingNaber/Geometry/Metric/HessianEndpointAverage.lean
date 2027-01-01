/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.HessianEndpointDerivative

/-! Averaged geodesic directional errors from the actual segment inequality.
This is the zero-model Hessian-to-geodesic estimate underlying CC96 (2.31). -/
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

/-- The actual two-endpoint segment inequality controls the average error
between a geodesic derivative and its scalar endpoint increment. The estimate
uses the true invariant Hessian, relative source volumes and a triple-ball
Ricci lower bound; no absolute noncollapse or supplied product map is needed. -/
theorem lintegral_deriv_minJoin_endpoint_error_le_hessian
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    {A B U : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsub : A ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hBsub : B ⊆ {y : M | riemannianEDist I o y < ENNReal.ofReal r})
    (hU : IsOpen U)
    (hballU : {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)} ⊆ U)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫⁻ xy in A ×ˢ B,
      ‖deriv (f ∘ minJoin g hEnorm xy.1 xy.2) t - (f xy.2 - f xy.1)‖ₑ
      ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        ENNReal.ofReal (2 * r) ^ 2 *
        (riemannianVolumeMeasure I M g A + riemannianVolumeMeasure I M g B) *
        ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
          ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)))
          ∂riemannianVolumeMeasure I M g := by
  classical
  let Hnorm := fun y => ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)))
  let G := U.indicator Hnorm
  have hc : ContinuousOn Hnorm U := by
    intro x hx
    exact ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.comp
      (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf hx)).continuousWithinAt
  have hG : Measurable G := hc.measurable_piecewise continuous_const.continuousOn
    hU.measurableSet
  have hseg := lintegral_minJoin_le_of_subsets_ball g hEnorm hn o hq hr hA hB
    hAsub hBsub hRic G hG
  have henergy :
      (∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
        G y ∂riemannianVolumeMeasure I M g) =
      ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
        Hnorm y ∂riemannianVolumeMeasure I M g := by
    apply setLIntegral_congr_fun
    · exact (isOpen_lt ((continuous_riemannianEDist_to (I := I) o).congr
        (fun _ => riemannianEDist_comm)) continuous_const).measurableSet
    · intro y hy
      exact indicator_of_mem (hballU hy) _
  rw [henergy] at hseg
  calc
    _ ≤ ∫⁻ xy in A ×ˢ B, ENNReal.ofReal (2 * r) * (riemannianEDist I xy.1 xy.2 *
        ∫⁻ z in Icc (0 : ℝ) 1, G (minJoin g hEnorm xy.1 xy.2 z))
        ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g)) := by
      apply setLIntegral_mono' (hA.prod hB)
      intro xy hxy
      have hpath : MapsTo (minJoin g hEnorm xy.1 xy.2) (Icc (0 : ℝ) 1) U :=
        fun z hz => hballU (minJoin_mem_ball_three_mul g hEnorm o hr
          (hAsub hxy.1) (hBsub hxy.2) hz)
      have hbound := enorm_deriv_minJoin_sub_endpoint_difference_le_hessian
        g hEnorm hU hf xy.1 xy.2 hpath ht
      have hdist : riemannianEDist I xy.1 xy.2 ≤ ENNReal.ofReal (2 * r) := by
        calc
          _ ≤ riemannianEDist I xy.1 o + riemannianEDist I o xy.2 :=
            riemannianEDist_triangle
          _ ≤ ENNReal.ofReal r + ENNReal.ofReal r :=
            add_le_add (by rw [riemannianEDist_comm]; exact (hAsub hxy.1).le)
              (hBsub hxy.2).le
          _ = _ := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
      have hid : (∫⁻ z in Icc (0 : ℝ) 1, G (minJoin g hEnorm xy.1 xy.2 z)) =
          ∫⁻ z in Icc (0 : ℝ) 1, Hnorm (minJoin g hEnorm xy.1 xy.2 z) := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro z hz
        exact indicator_of_mem (hpath hz) _
      rw [hid]
      apply hbound.trans
      rw [pow_two, mul_assoc]
      exact mul_le_mul' hdist le_rfl
    _ = ENNReal.ofReal (2 * r) * ∫⁻ xy in A ×ˢ B,
        riemannianEDist I xy.1 xy.2 * (∫⁻ z in Icc (0 : ℝ) 1,
          G (minJoin g hEnorm xy.1 xy.2 z))
          ∂((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := (mul_le_mul' le_rfl hseg).trans_eq (by dsimp only [Hnorm]; ring)
end DifferentialGeometry
