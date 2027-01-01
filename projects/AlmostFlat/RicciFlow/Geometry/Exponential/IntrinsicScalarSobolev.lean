/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicNormalizedSheetMeasure
import RicciFlow.Geometry.Operator.Gradient.PullbackBound
import RicciFlow.Analysis.Sobolev.ModelEnergyConstant

/-! # A collapse-independent normalized scalar Sobolev estimate

The actual exponential sheet bounds and a genuine Euclidean cutoff transfer
the proved scalar Sobolev inequality. The constant depends only on the model,
the diameter bound and the exponent, not on total volume or injectivity radius.
The exponent is conjugate to the dimension; dimension one is a separate case.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Analysis.Sobolev
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine normalized scalar Sobolev inequality from local exponential
metric control on five diameter margins. The displayed constant contains no
manifold or metric. The exponent assumption implies dimension at least two. -/
theorem integral_norm_rpow_le_of_intrinsicFrame_control
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (o : M) {L R : ℝ}
    (hL : 0 < L) (hsR : 5 * L ≤ R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm o) (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm o x v w)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let μ := riemannianVolumeMeasure I M g
    let μ₁ := (μ univ)⁻¹ • μ
    (∫ y, ‖f y‖ ^ (2 * (p : ℝ)) ∂μ₁) ^ ((p : ℝ)⁻¹) ≤
      modelSobolevEnergyConstant E L p *
        ((∫ y, ‖f y‖ ^ 2 ∂μ₁) + ∫ y, normGradSqFun g f y ∂μ₁) := by
  change ∀ x : M, ∀ v : TangentSpace I x,
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) at hEnorm
  let μ := riemannianVolumeMeasure I M g
  let μ₁ := (μ univ)⁻¹ • μ
  let c := (2 : ℝ) ^ Module.finrank ℝ E
  let A := (volume : Measure E).real (Metric.ball (0 : E) L) / c
  let B := c * (volume : Measure E).real (Metric.ball (0 : E) (5 * L))
  let F := intrinsicFramedExp g hEnorm o
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hμ0 : μ univ ≠ 0 := isOpen_univ.measure_ne_zero μ ⟨o, mem_univ o⟩
  have hμinv : (μ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hμ0
  have hc : 0 < c := by positivity
  have hvol : 0 < (volume : Measure E).real (Metric.ball (0 : E) L) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hL))
      measure_ball_lt_top.ne
  have hA : 0 < A := div_pos hvol hc
  have hB : 0 ≤ B := mul_nonneg hc.le measureReal_nonneg
  have heA : ENNReal.ofReal A = (ENNReal.ofReal c)⁻¹ *
      volume (Metric.ball (0 : E) L) := by
    rw [ENNReal.ofReal_div_of_pos hc, Measure.real,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne, div_eq_mul_inv, mul_comm]
  have heB : ENNReal.ofReal B = ENNReal.ofReal c *
      volume (Metric.ball (0 : E) (5 * L)) := by
    rw [ENNReal.ofReal_mul hc.le, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  obtain ⟨hlo, hhi⟩ := intrinsicFramedExp_pushforward_normalized_bounds
    g hEnorm G o hL hsR hdiam hloc hmetric hcomp
  have hlower : ENNReal.ofReal A • μ₁ ≤
      Measure.map F (volume.restrict (Metric.ball (0 : E) ((4 * L) / 2))) := by
    rw [heA, show (4 * L) / 2 = 2 * L by ring]
    exact hlo
  have hupper : Measure.map F (volume.restrict (Metric.ball (0 : E) (4 * L))) ≤
      ENNReal.ofReal B • μ₁ := by
    rw [heB]
    exact hhi
  have hf₂ : Integrable (fun y => ‖f y‖ ^ 2) μ₁ :=
    ((hf.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (μ := μ) (isClosed_tsupport _).isCompact).smul_measure hμinv
  have hpf : Continuous (fun y => ‖f y‖ ^ (2 * (p : ℝ))) :=
    hf.continuous.norm.rpow_const (fun _ => Or.inr (by positivity))
  have hfp : Integrable (fun y => ‖f y‖ ^ (2 * (p : ℝ))) μ₁ :=
    (hpf.integrable_of_hasCompactSupport
      (μ := μ) (isClosed_tsupport _).isCompact).smul_measure hμinv
  have hq : Integrable (normGradSqFun g f) μ₁ :=
    ((normGradSqFun_continuous g hf).integrable_of_hasCompactSupport
      (μ := μ) (isClosed_tsupport _).isCompact).smul_measure hμinv
  have hu : ContDiff ℝ 1 (f ∘ F) :=
    (contMDiff_iff_contDiff.mp (hf.comp (intrinsicFrame_smooth g hEnorm o))).of_le (by simp)
  have hd (x : E) (hx : x ∈ Metric.ball (0 : E) (4 * L)) :
      ‖fderiv ℝ (f ∘ F) x‖ ^ 2 ≤ 2 * normGradSqFun g f (F x) := by
    have hxR := Metric.ball_subset_ball (by linarith : 4 * L ≤ R) hx
    apply norm_fderiv_comp_sq_le_of_pullback_metric_bound g
      ((intrinsicFrame_smooth g hEnorm o).mdifferentiable (by simp) x)
      (hf.mdifferentiable (by simp) (F x)) (by norm_num)
    intro v
    rw [← intrinsicFrameMetric_apply, ← hmetric x hxR]
    exact (hcomp x hxR v).2
  have hh := integral_norm_rpow_le_of_nested_ball_pushforward μ₁
    (intrinsicFrame_smooth g hEnorm o).continuous.measurable (by positivity : 0 < 4 * L)
    hp hA hB (by norm_num : (0 : ℝ) ≤ 2) hlower hupper hf₂ hfp hu hq
      (normGradSqFun_nonneg g f) hd
  let C := (eLpNormLESNormFDerivOneConst (volume : Measure E) p : ℝ) * B /
    A ^ ((p : ℝ)⁻¹)
  let K := 1 + 2 * (Real.radialSmoothCutoffDerivativeConstant / (4 * L)) ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hf0 : 0 ≤ ∫ y, ‖f y‖ ^ 2 ∂μ₁ := integral_nonneg fun _ => sq_nonneg _
  have hq0 : 0 ≤ ∫ y, normGradSqFun g f y ∂μ₁ :=
    integral_nonneg (normGradSqFun_nonneg g f)
  norm_num only [show (2 : ℝ) * 2 = 4 by norm_num] at hh
  change _ ≤ C * (K * (∫ y, ‖f y‖ ^ 2 ∂μ₁) + 4 * ∫ y, normGradSqFun g f y ∂μ₁) at hh
  apply hh.trans
  have hconst : modelSobolevEnergyConstant E L p = 1 + C * (K + 4) := by
    dsimp only [modelSobolevEnergyConstant, C, K, A, B, c]
    ring
  rw [hconst]
  change C * (K * _ + 4 * _) ≤ (1 + C * (K + 4)) * (_ + _)
  nlinarith [mul_nonneg hK hq0, mul_nonneg hC hf0, mul_nonneg hC hq0,
    mul_nonneg hC (mul_nonneg hK hq0)]

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
