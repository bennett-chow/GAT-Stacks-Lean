import Continuation.SignatureTransportMetric.All

/-! Original endpoint transport preserves lengths of differences and Hodge eigenspaces. -/
noncomputable section
open Bundle Set DifferentialGeometry IndexTheory
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I (2 : ℕ∞) γ) {L : ℝ} (hL : 0 < L)
    (v w : TangentSpace I (γ 0)) :
    let T := parallelTransportLinearMapOnIcc g γ hγ hL
    g.inner (γ L) (T v - T w) (T v - T w) = g.inner (γ 0) (v - w) (v - w) := by
  dsimp only
  rw [← map_sub, parallelTransportLinearMapOnIcc_inner]

variable [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ) I (2 : ℕ∞) γ) {L : ℝ} (hL : 0 < L)
    (a : TangentSpace I (γ 0) [⋀^Fin 2]→L[ℝ] ℝ) (ε : ℝ)
    (heigen : metricHodgeStarTwoFormEndomorphism g o (γ 0) a = ε • a)
    (ha : a ≠ 0) :
    let T := (parallelTransportLinearEquivOnIcc g γ hγ hL).toContinuousLinearEquiv
    metricHodgeStarTwoFormEndomorphism g o (γ L) (T.continuousAlternatingMapCongrLeft a) =
      ε • T.continuousAlternatingMapCongrLeft a ∧ T.continuousAlternatingMapCongrLeft a ≠ 0 := by
  dsimp only
  constructor
  · rw [metricHodgeStarTwoFormEndomorphism_parallelTransport g o γ hγ hL a, heigen, map_smul]
  · intro hz
    apply ha
    apply ((parallelTransportLinearEquivOnIcc g γ hγ hL).toContinuousLinearEquiv
      |>.continuousAlternatingMapCongrLeft).injective
    rw [map_zero]
    exact hz

end
