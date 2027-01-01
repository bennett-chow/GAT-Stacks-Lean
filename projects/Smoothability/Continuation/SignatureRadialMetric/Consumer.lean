import Continuation.SignatureRadialMetric.All
/-! Consumers of the actual metric, original radial inverse and Hodge eigenspaces. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open Exponential Variation DifferentialGeometry.Tensor0SBundle IndexTheory
open scoped Manifold ContDiff
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

example (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p) (u w : TangentSpace I p)
    (a b : TangentSpace I y) :
    g.inner y (radialTransportLinearMapAt g p y u) (radialTransportLinearMapAt g p y w) =
        g.inner p u w ∧
      g.inner p (radialTransportInverseAt g p y hy a) (radialTransportInverseAt g p y hy b) =
        g.inner y a b :=
  ⟨radialTransportSection_inner_eq g p u w y hy, radialTransportInverseAt_inner_eq g p y hy a b⟩

example (g : SmoothRiemannianMetric I M) (p : M) (v u : TangentSpace I p)
    (hv : @norm E _ v < radialRadius g p) :
    g.inner (expMap g p ((-(1 / 2 : ℝ)) • v))
      (radialParallelTransportSection g p hv u (-(1 / 2 : ℝ)))
      (radialParallelTransportSection g p hv u (-(1 / 2 : ℝ))) = g.inner p u u :=
  radialParallelTransportSection_inner_eq g p hv u u ⟨by norm_num, by norm_num⟩
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ)
    (ha : metricHodgeStarTwoFormEndomorphism g o p a = c • a) :
    metricHodgeStarTwoFormEndomorphism g o y
        (a.compContinuousLinearMap (radialTransportInverseAt g p y hy)) =
      c • a.compContinuousLinearMap (radialTransportInverseAt g p y hy) := by
  rw [metricHodgeStarTwoFormEndomorphism_radialTransport, ha]
  ext v
  rfl

example (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (ha : a ≠ 0) :
    a.compContinuousLinearMap (radialTransportInverseAt g p y hy) ≠ 0 := by
  intro hz
  apply ha
  ext v
  have h := congrArg (fun f : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ =>
    f (fun i => radialTransportLinearMapAt g p y (v i))) hz
  change a (fun i => radialTransportInverseAt g p y hy
    (radialTransportLinearMapAt g p y (v i))) = 0 at h
  simp only [radialTransportInverseAt_left_inverse] at h
  exact h
end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p : Fin 0 → ℝ) (u w : TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p) :
    g.inner p (radialTransportSection g p u p) (radialTransportSection g p w p) = g.inner p u w :=
  radialTransportSection_inner_eq g p u w p (mem_radialTransportSectionDomain_self g p)
