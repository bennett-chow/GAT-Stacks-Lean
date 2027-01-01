import Continuation.SignatureRadialAlternating.All

/-! Actual Hodge star commutes with pullback by the original radial transport. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem star_radial_pullback
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (a : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → TangentSpace I p) :
    metricHodgeStarTwoFormEndomorphism g o y a
        (fun i => radialTransportSection g p (v i) y) =
      metricHodgeStarTwoFormEndomorphism g o p
        (a.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap) v := by
  let T := (radialTransportLinearMapAt g p y).toContinuousLinearMap
  let A := a.compContinuousLinearMap T
  have hInv (u : TangentSpace I y) : T (radialTransportInverseAt g p y hy u) = u := by
    obtain ⟨w, rfl⟩ := radialTransportLinearMapAt_surjective g p y hy u
    change radialTransportLinearMapAt g p y
      (radialTransportInverseAt g p y hy (radialTransportLinearMapAt g p y w)) = _
    rw [radialTransportInverseAt_left_inverse]
  have hA : A.compContinuousLinearMap (radialTransportInverseAt g p y hy) = a := by
    ext w
    change a (fun i => T (radialTransportInverseAt g p y hy (w i))) = a w
    simp only [hInv]
  have h := metricHodgeStarTwoFormEndomorphism_radialTransport g o p y hy A
  rw [hA] at h
  have hv (i : Fin 2) : radialTransportInverseAt g p y hy
      (radialTransportSection g p (v i) y) = v i :=
    radialTransportInverseAt_left_inverse g p y hy (v i)
  have he := congrArg (fun α : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ =>
    α (fun i => radialTransportSection g p (v i) y)) h
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, hv] using he

/-- Pullback of an arbitrary endpoint two-form by actual radial transport
commutes with Hodge star. -/
theorem metricHodgeStarTwoFormEndomorphism_radial_pullback
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (a : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    (metricHodgeStarTwoFormEndomorphism g o y a).compContinuousLinearMap
        (radialTransportLinearMapAt g p y).toContinuousLinearMap =
      metricHodgeStarTwoFormEndomorphism g o p
        (a.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap) := by
  ext v
  exact star_radial_pullback g o p y hy a v

end IndexTheory
