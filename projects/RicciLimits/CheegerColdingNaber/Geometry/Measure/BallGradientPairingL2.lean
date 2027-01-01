/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import CheegerColdingNaber.MeasureTheory.ContinuousTestL2Transport

/-! Canonical L2 representatives and actual normalized bounds for mixed gradients. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Operator Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth local gradient pairings have canonical L2 representatives on the
actual closed-ball probability. A pointwise bound on the first gradient gives
the exact normalized upper-energy bound for that representative. -/
theorem exists_ball_gradient_pairing_l2_norm_sq_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {q v : M → ℝ}
    (hq : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ q (riemannianBallOf g o (2 * R)))
    (hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v (riemannianBallOf g o (2 * R)))
    {B : ℝ} (hB : ∀ x ∈ riemannianClosedBallOf g o R, normGradSqFun g q x ≤ B) :
    ∃ w : Lp ℝ 2 (riemannianBallProbability g hg o R hR : Measure _),
      (w =ᵐ[(riemannianBallProbability g hg o R hR : Measure _)]
        fun x : riemannianClosedBallOf g o R => g.inner x (gradFun g q x) (gradFun g v x)) ∧
      ‖w‖ ^ 2 ≤ B * ((∫ x in riemannianBallOf g o R, normGradSqFun g v x
        ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R)) := by
  let K := riemannianClosedBallOf g o R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (hg.closedEBall_isCompact o R)
  let μ := (riemannianBallProbability g hg o R hR : Measure K)
  have hU : IsOpen (riemannianBallOf g o (2 * R)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hKU : K ⊆ riemannianBallOf g o (2 * R) := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le |>.mpr (by linarith))
  have hc : Continuous (fun x : K => g.inner x (gradFun g q x) (gradFun g v x)) :=
    ((contMDiffOn_inner_gradFun g hU hq hv).continuousOn.mono hKU).domRestrict
  have he : Continuous (fun x : K => normGradSqFun g v x) :=
    ((contMDiffOn_inner_gradFun g hU hv hv).continuousOn.mono hKU).domRestrict
  let T : C(K, ℝ) := ⟨_, hc⟩
  let w : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ T
  refine ⟨w, ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) T, ?_⟩
  have hp (x : K) : (T x) ^ 2 ≤ B * normGradSqFun g v x := by
    have hcs := abs_inner_le_sqrt_mul_sqrt g (x : M) (gradFun g q x) (gradFun g v x)
    have hs := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow,
      Real.sq_sqrt (metric_inner_self_nonneg g x (gradFun g q x)),
      Real.sq_sqrt (metric_inner_self_nonneg g x (gradFun g v x))] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (hB x x.property)
      (metric_inner_self_nonneg g x (gradFun g v x)))
  have hint : (∫ x : K, (T x) ^ 2 ∂μ) ≤ B * ∫ x : K, normGradSqFun g v x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono ((T.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul he).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hp
  change ‖ContinuousMap.toLp 2 μ ℝ T‖ ^ 2 ≤ _
  rw [norm_sq_continuous_toLp_eq_integral]
  apply hint.trans_eq
  congr 1
  rw [integral_riemannianBallProbability g hg o R hR (normGradSqFun g v)]
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, measureReal_def, div_eq_mul_inv, mul_comm]
end DifferentialGeometry
