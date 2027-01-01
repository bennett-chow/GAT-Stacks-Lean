import Continuation.SignatureRadialAlternating.All
/-! Actual radial forms: inverse compositions, nonzero transport, Hodge and degree zero. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

example (g : SmoothRiemannianMetric I M) (p y : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (hy : y ∈ radialTransportSectionDomain g p) :
    (radialTransportAlternatingSection g p a y).compContinuousLinearMap
      (radialTransportLinearMapAt g p y).toContinuousLinearMap = a := by
  ext v
  exact radialTransportAlternatingSection_apply_radial g p y a hy v

example (g : SmoothRiemannianMetric I M) (p y : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (ha : a ≠ 0)
    (hy : y ∈ radialTransportSectionDomain g p) :
    radialTransportAlternatingSection g p a y ≠ 0 := by
  intro hz
  apply ha
  ext v
  have h := radialTransportAlternatingSection_apply_radial g p y a hy v
  rw [hz] at h
  exact h.symm

example (g : SmoothRiemannianMetric I M) (p y : M) {k : ℕ}
    (b : TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) (hy : y ∈ radialTransportSectionDomain g p) :
    radialTransportAlternatingSection g p
      (b.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap) y =
        b := by
  ext v
  simp only [radialTransportAlternatingSection, dite_eq_left hy,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact radialTransportInverseAt_right_inverse g p y hy (v i)

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p y : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (ha : IndexTheory.metricHodgeStarTwoFormEndomorphism g o p a = a) :
    IndexTheory.metricHodgeStarTwoFormEndomorphism g o y
      (radialTransportAlternatingSection g p a y) = radialTransportAlternatingSection g p a y := by
  rw [metricHodgeStarTwoFormEndomorphism_radialAlternatingSection, ha]

example (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X : TangentSpace I p) :
    radialTransportAlternatingSection g p a p = a ∧
      (LeviCivita g).alternating k (radialTransportAlternatingSection g p a) p X = 0 :=
  ⟨radialTransportAlternatingSection_center g p a,
    radialTransportAlternatingSection_nabla_center_zero g p a X⟩
end

private local instance (p : Fin 0 → ℝ) :
    NormedAddCommGroup (TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p) := tangentSpaceNormedAddCommGroup p
private local instance (p : Fin 0 → ℝ) :
    NormedSpace ℝ (TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p) := tangentSpaceNormedSpace p

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p : Fin 0 → ℝ) (a : TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p [⋀^Fin 0]→L[ℝ] ℝ)
    (ha : a ≠ 0) : radialTransportAlternatingSection g p a p ≠ 0 := by
  rwa [radialTransportAlternatingSection_center]
