/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Bounds.SectionalToRiemann
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.LocalJacobi

/-! # A dimensional exponential radius from sectional pinching

The radius constant is chosen from the dimension alone. On a complete
Riemannian manifold with sectional curvature bounded by `K > 0`, the actual
framed exponential is a local diffeomorphism on the ball of radius `c(n)/sqrt K`,
and its pulled-back metric lies between one half and twice the Euclidean metric.
We reuse the existing intrinsic Jacobi estimates, after converting the actual
sectional bound into the required Hilbert–Schmidt curvature bound.
-/

noncomputable section
open Bundle Set Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Curvature Exponential

/-- A positive radius constant depending only on dimension. Its value in
zero dimension is harmless; the Jacobi consumer below assumes positive dimension. -/
def sectionalControlRadius (n : ℕ) : ℝ :=
  if hn : 0 < n then
    (exists_uniform_gronwall_scale n hn).choose / Real.sqrt (18 * (n : ℝ) ^ 2)
  else 1

/-- The chosen dimensional radius is strictly positive. -/
theorem sectionalControlRadius_pos (n : ℕ) : 0 < sectionalControlRadius n := by
  unfold sectionalControlRadius
  split_ifs with hn
  · exact div_pos (exists_uniform_gronwall_scale n hn).choose_spec.1 (by positivity)
  · exact zero_lt_one

/-- The dimensional radius gives the precise Gronwall error used by the existing
Jacobi distortion theorem after the sectional-to-tensor norm conversion. -/
theorem sectionalControlRadius_error (n : ℕ) (hn : 0 < n) {K s : ℝ}
    (hK : 0 < K) (hs : 0 ≤ s) (hsmall : s ≤ sectionalControlRadius n / Real.sqrt K) :
    gronwallBound 0 (max (Real.sqrt (n : ℝ) * (18 * (n : ℝ) ^ 2 * K) * s ^ 2) 1)
      (Real.sqrt (n : ℝ) * (18 * (n : ℝ) ^ 2 * K) * s ^ 2) 1 ≤ 1 / 4 := by
  apply (exists_uniform_gronwall_scale n hn).choose_spec.2
    (18 * (n : ℝ) ^ 2 * K) (by positivity) s hs
  simpa only [sectionalControlRadius, dite_eq_left hn, Real.sqrt_mul (by positivity :
    0 ≤ 18 * (n : ℝ) ^ 2), div_div] using hsmall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- A complete manifold with the stated sectional bound has a quantitatively
controlled actual exponential on the full dimensional curvature-scale ball.
No injectivity radius, chart-radius or Jacobi-field bound is supplied as input. -/
theorem intrinsicFrame_control_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M) :
    let r := sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K
    (∀ z ∈ Metric.ball (0 : E) r, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ intrinsicFrameMetric (I := I) g hEnorm p z v v ∧
        intrinsicFrameMetric (I := I) g hEnorm p z v v ≤ 2 * ‖v‖ ^ 2) ∧
    IsLocalDiffeomorphOn (modelWithCornersSelf ℝ E) I ∞
      (intrinsicFramedExp (I := I) g hEnorm p) (Metric.ball (0 : E) r) := by
  let n := Module.finrank ℝ E
  let r := sectionalControlRadius n / Real.sqrt K
  let C := 18 * (n : ℝ) ^ 2 * K
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hRm : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal r →
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ C := by
    intro y _
    exact Geometry.sqrt_normSq0S_metricRm04_le_of_sectional_bound g y hK.le (hsec y)
  have herr (s : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) :
      gronwallBound 0 (max (Real.sqrt (n : ℝ) * C * s ^ 2) 1)
        (Real.sqrt (n : ℝ) * C * s ^ 2) 1 ≤ 1 / 4 :=
    sectionalControlRadius_error n hn hK hs hsr
  refine ⟨?_, intrinsicFrame_localOn_of_local_curvature g hEnorm p hC le_rfl hRm herr⟩
  intro z hz v
  have hzr : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  exact intrinsicFrameMetric_bounds_of_local_curvature g hEnorm p hC hRm hzr
    (herr ‖z‖ (norm_nonneg _) hzr.le) v

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
