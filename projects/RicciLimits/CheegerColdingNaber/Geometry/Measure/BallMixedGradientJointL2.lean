/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import CheegerColdingNaber.Geometry.Metric.MixedGradientOperator
import CheegerColdingNaber.MeasureTheory.ContinuousTestL2Transport

/-! Sharp joint L2 energy of actual mixed gradients on canonical ball probabilities. -/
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

/-- A differential operator bound on the open ball bounds the joint squared
norm of all actual mixed-gradient coefficients on its canonical probability.
The exact normalized source energy appears without a dimension factor. -/
theorem exists_ball_mixed_gradient_joint_l2_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {k : ℕ}
    (q : M → EuclideanSpace ℝ (Fin k)) (v : M → ℝ)
    (hq : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ q
      (riemannianBallOf g o (2 * R)))
    (hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v (riemannianBallOf g o (2 * R)))
    {B : ℝ} :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ x ∈ riemannianBallOf g o R,
      ‖(show TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin k) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) q x)‖ ≤ B) →
    ∃ c : Fin k → Lp ℝ 2 (riemannianBallProbability g hg o R hR : Measure _),
      (∀ α, c α =ᵐ[(riemannianBallProbability g hg o R hR : Measure _)]
        fun x : riemannianClosedBallOf g o R =>
          g.inner x (gradFun g (fun y => q y α) x) (gradFun g v x)) ∧
      ∑ α, ‖c α‖ ^ 2 ≤ B ^ 2 * ((∫ x in riemannianBallOf g o R, normGradSqFun g v x
        ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hop
  let K := riemannianClosedBallOf g o R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (hg.closedEBall_isCompact o R)
  let μ := (riemannianBallProbability g hg o R hR : Measure K)
  have hU : IsOpen (riemannianBallOf g o (2 * R)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hKU : K ⊆ riemannianBallOf g o (2 * R) := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le |>.mpr (by linarith))
  have hqc (α : Fin k) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => q y α)
      (riemannianBallOf g o (2 * R)) :=
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contMDiff
      |>.comp_contMDiffOn hq
  let T (α : Fin k) : C(K, ℝ) := ⟨_,
    ((contMDiffOn_inner_gradFun g hU (hqc α) hv).continuousOn.mono hKU).domRestrict⟩
  let c (α : Fin k) : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (T α)
  have he : Continuous (fun x : K => normGradSqFun g v x) :=
    ((contMDiffOn_inner_gradFun g hU hv hv).continuousOn.mono hKU).domRestrict
  have hmem : ∀ᵐ x : K ∂μ, (x : M) ∈ riemannianBallOf g o R := by
    have hball : MeasurableSet (riemannianBallOf g o R) :=
      (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
    apply (ae_map_iff measurable_subtype_coe.aemeasurable hball).mp
    rw [map_subtype_riemannianBallProbability g hg o R hR]
    exact Measure.ae_smul_measure (ae_restrict_mem hball) _
  have hp : ∀ᵐ x : K ∂μ, ∑ α, (T α x) ^ 2 ≤ B ^ 2 * normGradSqFun g v x := by
    filter_upwards [hmem] with x hx
    have hh := sum_sq_inner_grad_components_le_norm_mfderiv_sq_mul g q v
      ((hq.contMDiffAt (hU.mem_nhds (hKU x.property))).mdifferentiableAt (by simp))
    apply hh.trans
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀
        (norm_nonneg (show TangentSpace I (x : M) →L[ℝ] EuclideanSpace ℝ (Fin k) from
          mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) q x)) (hop x hx) 2)
      (metric_inner_self_nonneg g x (gradFun g v x))
  refine ⟨c, fun α => ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) (T α), ?_⟩
  have hi (α : Fin k) : Integrable (fun x : K => (T α x) ^ 2) μ :=
    ((T α).continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint : (∫ x : K, ∑ α, (T α x) ^ 2 ∂μ) ≤
      B ^ 2 * ∫ x : K, normGradSqFun g v x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (integrable_finsetSum _ fun α _ => hi α)
      ((continuous_const.mul he).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hp
  simp only [c, norm_sq_continuous_toLp_eq_integral]
  rw [← integral_finsetSum _ fun α _ => hi α]
  apply hint.trans_eq
  congr 1
  rw [integral_riemannianBallProbability g hg o R hR (normGradSqFun g v)]
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, measureReal_def, div_eq_mul_inv, mul_comm]
end DifferentialGeometry
