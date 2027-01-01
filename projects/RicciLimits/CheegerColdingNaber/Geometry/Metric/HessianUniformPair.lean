/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.HessianAffineSegment

/-! One actual minimizing segment with uniform derivative and affine errors.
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

/-- Small actual Hessian mass selects endpoints in prescribed measurable
sets whose canonical minimizing segment has uniformly small derivative and
scalar interpolation errors. A single segment works for every time in [0,1];
The selected pair lies in the actual full-measure minimizing domain.
No approximate product chart or geodesic is supplied as a hypothesis. -/
theorem exists_minJoin_pair_with_uniform_errors_of_hessian_mass_lt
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
    {η : ℝ≥0∞}
    (hsmall :
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        ENNReal.ofReal (2 * r) ^ 2 *
        (riemannianVolumeMeasure I M g A + riemannianVolumeMeasure I M g B) *
        (∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)},
          ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)))
          ∂riemannianVolumeMeasure I M g) <
        η * (riemannianVolumeMeasure I M g A * riemannianVolumeMeasure I M g B)) :
    ∃ x ∈ A, ∃ y ∈ B, (x, y) ∈ minimizingPairDomain g hEnorm ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (f ∘ minJoin g hEnorm x y) t - (f y - f x)‖ₑ < η ∧
      ‖f (minJoin g hEnorm x y t) - ((1 - t) * f x + t * f y)‖ₑ < η := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let Hnorm := fun y => ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)))
  let G := U.indicator Hnorm
  let P := fun xy : M × M => ENNReal.ofReal (2 * r) * (riemannianEDist I xy.1 xy.2 *
    ∫⁻ t in Icc (0 : ℝ) 1, G (minJoin g hEnorm xy.1 xy.2 t))
  have hc : ContinuousOn Hnorm U := by
    intro x hx
    exact ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.comp
      (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf hx)).continuousWithinAt
  have hG : Measurable G := hc.measurable_piecewise continuous_const.continuousOn
    hU.measurableSet
  have hseg := lintegral_minJoin_le_of_subsets_ball g hEnorm hn o hq hr hA hB
    hAsub hBsub hRic G hG
  have henergy :
      (∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}, G y ∂μ) =
      ∫⁻ y in {y : M | riemannianEDist I o y < ENNReal.ofReal (3 * r)}, Hnorm y ∂μ := by
    apply setLIntegral_congr_fun
    · exact (isOpen_lt ((continuous_riemannianEDist_to (I := I) o).congr
        (fun _ => riemannianEDist_comm)) continuous_const).measurableSet
    · intro y hy
      exact indicator_of_mem (hballU hy) _
  rw [henergy] at hseg
  have hP : (∫⁻ xy in A ×ˢ B, P xy ∂μ.prod μ) < η * (μ A * μ B) := by
    calc
      _ = ENNReal.ofReal (2 * r) * ∫⁻ xy in A ×ˢ B, riemannianEDist I xy.1 xy.2 *
          (∫⁻ t in Icc (0 : ℝ) 1, G (minJoin g hEnorm xy.1 xy.2 t)) ∂μ.prod μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl hseg
      _ < _ := by
        convert hsmall using 1
        dsimp only [μ, Hnorm]
        ring
  have hex : ∃ xy ∈ A ×ˢ B, xy ∈ minimizingPairDomain g hEnorm ∧ P xy < η := by
    by_contra hnone
    push Not at hnone
    have hle : η * (μ A * μ B) ≤ ∫⁻ xy in A ×ˢ B, P xy ∂μ.prod μ := by
      calc
        _ = ∫⁻ _xy in A ×ˢ B, η ∂μ.prod μ := by
          rw [setLIntegral_const, Measure.prod_prod]
        _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae (ae_mem_minimizingPairDomain g hEnorm),
            ae_restrict_mem (hA.prod hB)] with xy hxyD hxyAB
          exact hnone xy hxyAB hxyD
    exact (not_lt_of_ge hle) hP
  obtain ⟨⟨x, y⟩, hxy, hxyD, hxyP⟩ := hex
  have hpath : MapsTo (minJoin g hEnorm x y) (Icc (0 : ℝ) 1) U :=
    fun t ht => hballU (minJoin_mem_ball_three_mul g hEnorm o hr
      (hAsub hxy.1) (hBsub hxy.2) ht)
  have hid : (∫⁻ t in Icc (0 : ℝ) 1, G (minJoin g hEnorm x y t)) =
      ∫⁻ t in Icc (0 : ℝ) 1, Hnorm (minJoin g hEnorm x y t) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact indicator_of_mem (hpath ht) _
  have hdist : riemannianEDist I x y ≤ ENNReal.ofReal (2 * r) := by
    calc
      _ ≤ riemannianEDist I x o + riemannianEDist I o y := riemannianEDist_triangle
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r :=
        add_le_add (by rw [riemannianEDist_comm]; exact (hAsub hxy.1).le) (hBsub hxy.2).le
      _ = _ := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
  have hb : riemannianEDist I x y ^ 2 *
      (∫⁻ t in Icc (0 : ℝ) 1, Hnorm (minJoin g hEnorm x y t)) < η := by
    apply lt_of_le_of_lt ?_ hxyP
    dsimp only [P]
    rw [hid, pow_two, mul_assoc]
    exact mul_le_mul' hdist le_rfl
  refine ⟨x, hxy.1, y, hxy.2, hxyD, ?_⟩
  intro t ht
  exact ⟨(enorm_deriv_minJoin_sub_endpoint_difference_le_hessian g hEnorm hU hf x y
    hpath ht).trans_lt hb, (enorm_minJoin_sub_affine_endpoints_le_hessian g hEnorm hU hf
      x y hpath ht).trans_lt hb⟩
end DifferentialGeometry
