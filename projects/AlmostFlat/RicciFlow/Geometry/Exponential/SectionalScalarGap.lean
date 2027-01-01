/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicScalarGap
import RicciFlow.Geometry.Exponential.SectionalMetricExtension

/-! # Collapse-uniform scalar Poincare inequality from sectional pinching

Curvature control constructs the actual exponential ball, the local
diffeomorphism, and the compared pullback metric. The conclusion depends only
on dimension and the diameter bound. No frame, chart, multiplicity, volume
lower bound, or source Poincare inequality is an input.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Curvature DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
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

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A dimension-only scalar variance estimate on the actual pinched metric.
The allowed curvature-diameter scale is chosen before the manifold and function
through the already constructed dimensional exponential radius. -/
theorem integral_norm_sub_average_sq_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K)
    (hdiam : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal L)
    (hsmall : 6 * L ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let μ := riemannianVolumeMeasure I M g
    (∫ y, ‖f y - ⨍ z, f z ∂μ‖ ^ 2 ∂μ) ≤
      (16 * (24 : ℝ) ^ Module.finrank ℝ E * L ^ 2) *
        ∫ y, normGradSqFun g f y ∂μ := by
  classical
  change ∀ x : M, ∀ v : TangentSpace I x,
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) at hEnorm
  by_cases hM : Nonempty M
  · let p : M := hM.some
    let R := sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K / 2
    obtain ⟨G, _, hm, hc, _, _⟩ :=
      exists_complete_intrinsic_frame_metric_of_sectional_bound g hEnorm hK hsec p
    have hloc := (intrinsicFrame_control_of_sectional_bound g hEnorm hK hsec p).2
    have hR : 0 < R := by dsimp [R]; linarith
    have hsR : 3 * L ≤ R := by dsimp [R]; linarith
    have hnorm (x : E) (hx : x ∈ Metric.ball (0 : E) R) : ‖x‖ ≤ R := by
      exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
    apply integral_norm_sub_average_sq_le_of_intrinsicFrame_control g hEnorm G p hL hsR hdiam
      (fun x => hloc ⟨x, ?_⟩) (fun x hx => hm x (hnorm x hx))
      (fun x hx => hc x (hnorm x hx)) hf
    have hx := hnorm x x.property
    simp only [Metric.mem_ball, dist_zero_right]
    dsimp [R] at hx hR
    linarith
  · let : IsEmpty M := not_nonempty_iff.mp hM
    have hμ : riemannianVolumeMeasure I M g = 0 := Subsingleton.elim _ _
    simp only [hμ, integral_zero_measure, mul_zero, le_refl]

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
