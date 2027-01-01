/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicFiberCount
import RicciFlow.Geometry.Integration.ParametricMetric
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Multiplicity

/-! # Integrating actual intrinsic exponential sheet counts

Path lifting compares actual fibers at different points. The pinned area
formula then integrates their cardinalities against the actual Riemannian measure.
Only pointwise path existence is used; there is no measurable choice of geodesics.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]


open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem lintegral_intrinsicFiberBall_eq_paramDensity
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p : M) {s R : ℝ} (hsR : s ≤ R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R)) :
    (∫⁻ q, {z : E | z ∈ Metric.ball (0 : E) s ∧
      intrinsicFramedExp g hEnorm p z = q}.encard.toENNReal
        ∂riemannianVolumeMeasure I M g) =
      ∫⁻ z in Metric.ball (0 : E) s,
        ENNReal.ofReal (paramDensity g (intrinsicFramedExp g hEnorm p) z) ∂modelHaar := by
  have htloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) s) :=
    fun x => hloc ⟨x, Metric.ball_subset_ball hsR x.property⟩
  have hinj := (isLocalDiffeomorph_restrict_open
    ⟨Metric.ball (0 : E) s, Metric.isOpen_ball⟩ htloc).isLocalHomeomorph.isLocallyInjective
  exact lintegral_encard_fiber_eq_lintegral_paramDensity g Metric.isOpen_ball
    measurableSet_ball (Metric.ball_subset_ball hsR)
    (((intrinsicFrame_smooth g hEnorm p).of_le (by simp)).contMDiffOn) hinj

/-- The actual sheet count times base volume lies between the source density
volumes of the two margin balls. A diameter bound is primary input; short paths,
fiber injections and the area formula are proved/reused in the proof. -/
theorem intrinsicFramedExp_sheet_count_density_bounds
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (p q : M) {s L R : ℝ} (hL : 0 ≤ L) (hsR : s + L ≤ R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R)) :
    (∫⁻ z in Metric.ball (0 : E) (s - L),
      ENNReal.ofReal (paramDensity g (intrinsicFramedExp g hEnorm p) z) ∂modelHaar) ≤
      {z : E | z ∈ Metric.ball (0 : E) s ∧
        intrinsicFramedExp g hEnorm p z = q}.encard.toENNReal *
          riemannianVolumeMeasure I M g univ ∧
    {z : E | z ∈ Metric.ball (0 : E) s ∧
        intrinsicFramedExp g hEnorm p z = q}.encard.toENNReal *
          riemannianVolumeMeasure I M g univ ≤
      ∫⁻ z in Metric.ball (0 : E) (s + L),
        ENNReal.ofReal (paramDensity g (intrinsicFramedExp g hEnorm p) z) ∂modelHaar := by
  have hlo (y : M) := encard_intrinsicFramedExp_fiber_ball_le_of_riemannianEDist_le
    g hEnorm p y q (s := s - L) hL (hdiam y q) (by linarith) hloc
  have hhi (y : M) := encard_intrinsicFramedExp_fiber_ball_le_of_riemannianEDist_le
    g hEnorm p q y hL (hdiam q y) hsR hloc
  simp only [sub_add_cancel] at hlo
  constructor
  · rw [← lintegral_intrinsicFiberBall_eq_paramDensity g hEnorm p (by linarith) hloc,
      ← lintegral_const]
    exact lintegral_mono (fun y => ENat.toENNReal_mono (hlo y))
  · rw [← lintegral_intrinsicFiberBall_eq_paramDensity g hEnorm p hsR hloc,
      ← lintegral_const]
    exact lintegral_mono (fun y => ENat.toENNReal_mono (hhi y))

/-- The sheet-count inequalities for an actual source metric agreeing with the
intrinsic exponential pullback, including a complete global metric extension. -/
theorem intrinsicFramedExp_sheet_count_volume_bounds
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (p q : M) {s L R : ℝ}
    (hL : 0 ≤ L) (hsR : s + L ≤ R)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w) :
    riemannianVolumeMeasure 𝓘(ℝ, E) E G (Metric.ball (0 : E) (s - L)) ≤
      {z : E | z ∈ Metric.ball (0 : E) s ∧
        intrinsicFramedExp g hEnorm p z = q}.encard.toENNReal *
          riemannianVolumeMeasure I M g univ ∧
    {z : E | z ∈ Metric.ball (0 : E) s ∧
        intrinsicFramedExp g hEnorm p z = q}.encard.toENNReal *
          riemannianVolumeMeasure I M g univ ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) E G (Metric.ball (0 : E) (s + L)) := by
  have hvol {t : ℝ} (ht : t ≤ R) :
      riemannianVolumeMeasure 𝓘(ℝ, E) E G (Metric.ball (0 : E) t) =
        ∫⁻ z in Metric.ball (0 : E) t,
          ENNReal.ofReal (paramDensity g (intrinsicFramedExp g hEnorm p) z) ∂modelHaar := by
    apply riemannianVolumeMeasure_eq_lintegral_paramDensity_of_metric_pullback
      g G _ measurableSet_ball
    intro x hx v w
    exact (hmetric x (Metric.ball_subset_ball ht hx) v w).trans
      (intrinsicFrameMetric_apply g hEnorm p x v w)
  rw [hvol (show s - L ≤ R by linarith), hvol hsR]
  exact intrinsicFramedExp_sheet_count_density_bounds g hEnorm p q hL hsR hdiam hloc

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
