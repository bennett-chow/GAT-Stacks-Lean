import Continuation.SignatureAlternatingHessian.All
/-! Degree zero, exact two-slot normalization, nonzero forms and zero-dimensional centers. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.Variation
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

example (g : SmoothRiemannianMetric I M) (p : M) (X Y : TangentSpace I p)
    (a : TangentSpace I p [⋀^Fin 0]→L[ℝ] ℝ) :
    riemannOp ((LeviCivita g).alternating 0) p X Y a = 0 := by
  ext v
  change riemannOp ((LeviCivita g).alternating 0) p X Y a v = (0 : ℝ)
  simp only [riemannOp_alternating_apply, Finset.univ_eq_empty, Finset.sum_empty,
    neg_zero]

example (g : SmoothRiemannianMetric I M) (p : M) (X Y U W : TangentSpace I p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ((LeviCivita g).alternating 2).hessian (LeviCivita g)
        (radialTransportAlternatingSection g p a) p X Y ![U, W] =
      (1 / 2 : ℝ) * (- a ![riemannOp (LeviCivita g) p X Y U, W] -
        a ![U, riemannOp (LeviCivita g) p X Y W]) := by
  rw [radialTransportAlternatingSection_hessian_center_eq_half_curvature,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, riemannOp_alternating_two_apply]

example (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (ha : a ≠ 0) :
    radialTransportAlternatingSection g p a p ≠ 0 ∧
      rawBundleConnLap g ((LeviCivita g).alternating k)
        (radialTransportAlternatingSection g p a) p = 0 := by
  refine ⟨?_, rawBundleConnLap_radialAlternatingSection_center_zero g p a⟩
  rwa [radialTransportAlternatingSection_center]

example (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) {ι : Type*} [Fintype ι]
    (X : ι → TangentSpace I p) :
    (∑ i, ((LeviCivita g).alternating k).hessian (LeviCivita g)
      (radialTransportAlternatingSection g p a) p (X i) (X i)) = 0 := by
  simp only [radialTransportAlternatingSection_hessian_center_self, Finset.sum_const_zero]
end

private local instance (p : Fin 0 → ℝ) :
    NormedAddCommGroup (TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p) := tangentSpaceNormedAddCommGroup p
private local instance (p : Fin 0 → ℝ) :
    NormedSpace ℝ (TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p) := tangentSpaceNormedSpace p

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p : Fin 0 → ℝ) (a : TangentSpace 𝓘(ℝ, Fin 0 → ℝ) p [⋀^Fin 0]→L[ℝ] ℝ) :
    rawBundleConnLap g ((LeviCivita g).alternating 0)
      (radialTransportAlternatingSection g p a) p = 0 :=
  rawBundleConnLap_radialAlternatingSection_center_zero g p a
