/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicEuclideanSheetMeasure
import RicciFlow.Geometry.Integration.EuclideanBallComparison
import RicciFlow.Geometry.Operator.Gradient.PullbackBound
import RicciFlow.Analysis.Sobolev.InnerProductBallTransfer

/-! # Scalar variance from controlled intrinsic exponential coordinates

The exponential need only be a local diffeomorphism, with quadratic metric
comparison on three diameter margins. Actual sheet multiplicities, positive
base volume, and source ball volumes cancel. The resulting constant is
independent of collapse and of the injectivity radius.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal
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

/-- The actual manifold scalar Poincare estimate from local exponential control.
No lower volume or injectivity-radius bound is supplied or used. -/
theorem integral_norm_sub_average_sq_le_of_intrinsicFrame_control
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (p : M) {L R : ℝ}
    (hL : 0 < L) (hsR : 3 * L ≤ R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖^2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖^2)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let μ := riemannianVolumeMeasure I M g
    (∫ y, ‖f y - ⨍ z, f z ∂μ‖ ^ 2 ∂μ) ≤
      (16 * (24 : ℝ) ^ Module.finrank ℝ E * L ^ 2) *
        ∫ y, normGradSqFun g f y ∂μ := by
  change ∀ x : M, ∀ v : TangentSpace I x,
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) at hEnorm
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) E G
  let j := Real.sqrt ((2 : ℝ) ^ Module.finrank ℝ E)
  let J := ENNReal.ofReal j
  let F := intrinsicFramedExp g hEnorm p
  let ρ := Measure.map F (volume.restrict (Metric.ball (0 : E) (2 * L)))
  let a := ν.real (Metric.ball (0 : E) L)
  let b := μ.real univ * j
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure G
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts G
  have hμ0 : μ univ ≠ 0 := isOpen_univ.measure_ne_zero μ ⟨p, mem_univ p⟩
  have hμfin : μ univ ≠ ⊤ := measure_ne_top μ univ
  have hν0 : ν (Metric.ball (0 : E) L) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero ν (Metric.nonempty_ball.mpr hL)
  have hνfin : ν (Metric.ball (0 : E) L) ≠ ⊤ := measure_ball_lt_top.ne
  have ha : 0 < a := ENNReal.toReal_pos hν0 hνfin
  have hj : 0 < j := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < b := mul_pos (ENNReal.toReal_pos hμ0 hμfin) hj
  have hae : ENNReal.ofReal a = ν (Metric.ball (0 : E) L) := ENNReal.ofReal_toReal hνfin
  have hbe : ENNReal.ofReal b = μ univ * J := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ μ.real univ), Measure.real,
      ENNReal.ofReal_toReal hμfin]
  have hsub : Metric.ball (0 : E) (2 * L) ⊆ Metric.ball (0 : E) R :=
    Metric.ball_subset_ball (by linarith)
  have hpush := intrinsicFramedExp_pushforward_euclidean_bounds g hEnorm G p
    (s := 2 * L) hL.le (by linarith) (by norm_num : (0 : ℝ) < 2)
    hdiam hloc hmetric (fun x hx v => by
      obtain ⟨hl, hu⟩ := hcomp x (hsub hx) v
      exact ⟨by linarith, hu⟩)
  change ν (Metric.ball (0 : E) (2 * L - L)) • μ ≤ (μ univ * J) • ρ ∧
    μ univ • ρ ≤ (J * ν (Metric.ball (0 : E) (2 * L + L))) • μ at hpush
  rw [show 2 * L - L = L by ring, show 2 * L + L = 3 * L by ring] at hpush
  have hlo : ENNReal.ofReal a • μ ≤ ENNReal.ofReal b • ρ := by
    simpa only [hae, hbe] using hpush.1
  have hvol := volume_ball_le_mul_volume_ball_of_metric_bounds G
    (s := L) (t := 3 * L) (Q := 2) (c := 3) (by norm_num) (by norm_num) le_rfl
    (fun x hx v => (hcomp x (Metric.ball_subset_ball hsR hx) v).2)
    (fun x hx v => by
      have hh := (hcomp x (Metric.ball_subset_ball (by linarith : L ≤ R) hx) v).1
      linarith)
  norm_num only [show (2 : ℝ) * 3 = 6 by norm_num] at hvol
  have hjj : J * (J * ENNReal.ofReal ((6 : ℝ) ^ Module.finrank ℝ E)) =
      ENNReal.ofReal ((12 : ℝ) ^ Module.finrank ℝ E) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hj.le,
      show j * j = (2 : ℝ) ^ Module.finrank ℝ E from Real.mul_self_sqrt (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    norm_num
  have hhi : ENNReal.ofReal b • ρ ≤
      ENNReal.ofReal ((12 : ℝ) ^ Module.finrank ℝ E * a) • μ := by
    rw [hbe, ENNReal.ofReal_mul (by positivity), hae]
    calc
      _ = J • (μ univ • ρ) := by rw [← mul_smul, mul_comm]
      _ ≤ J • ((J * ν (Metric.ball (0 : E) (3 * L))) • μ) := by
        gcongr 1
        exact hpush.2
      _ ≤ J • ((J * (ENNReal.ofReal ((6 : ℝ) ^ Module.finrank ℝ E) *
          ν (Metric.ball (0 : E) L))) • μ) := by gcongr
      _ = _ := by rw [← mul_smul, ← mul_assoc J J, ← mul_assoc, mul_assoc J J, hjj]
  have hfm : MemLp f 2 μ := by
    obtain ⟨C, hC⟩ := (isCompact_univ.image hf.continuous).isBounded.exists_norm_le
    exact MemLp.of_bound hf.continuous.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC _ (mem_image_of_mem f (mem_univ x)))
  have hq : Integrable (normGradSqFun g f) μ :=
    (normGradSqFun_continuous g hf).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hu : ContDiff ℝ 1 (f ∘ F) :=
    (contMDiff_iff_contDiff.mp (hf.comp (intrinsicFrame_smooth g hEnorm p))).of_le (by simp)
  have hd (x : E) (hx : x ∈ Metric.ball (0 : E) (2 * L)) :
      ‖fderiv ℝ (f ∘ F) x‖ ^ 2 ≤ 2 * normGradSqFun g f (F x) := by
    apply norm_fderiv_comp_sq_le_of_pullback_metric_bound g
      ((intrinsicFrame_smooth g hEnorm p).mdifferentiable (by simp) x)
      (hf.mdifferentiable (by simp) (F x)) (by norm_num)
    intro v
    rw [← intrinsicFrameMetric_apply, ← hmetric x (hsub hx)]
    exact (hcomp x (hsub hx) v).2
  have hh := integral_norm_sub_average_sq_le_of_scaled_ball_pushforward μ
    (intrinsicFrame_smooth g hEnorm p).continuous.measurable ha hb
    (by positivity : 0 ≤ (12 : ℝ) ^ Module.finrank ℝ E) (by norm_num : (0 : ℝ) ≤ 2)
    hlo hhi hfm hu hq (normGradSqFun_nonneg g f) hd
  apply hh.trans_eq
  congr 1
  rw [show (24 : ℝ) = 2 * 12 by norm_num]
  simp only [pow_succ, mul_pow]
  ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
