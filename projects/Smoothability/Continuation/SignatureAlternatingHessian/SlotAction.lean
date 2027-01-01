import Continuation.SignatureAlternatingHessian.Curvature

/-! The induced alternating curvature is the original negative slot action. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Variation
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

/-- Curvature of the induced connection on covariant alternating forms acts
by the negative tangent curvature in each slot, in every degree. -/
theorem riemannOp_alternating_apply
    (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M)
    (X Y : TangentSpace I x)
    (a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (u : Fin k → TangentSpace I x) :
    riemannOp ((LeviCivita g).alternating k) x X Y a u =
      - ∑ j, a (Function.update u j (riemannOp (LeviCivita g) x X Y (u j))) := by
  have h := congrArg (fun b : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ => b u)
    (radialTransportAlternatingSection_hessian_center_eq_half_curvature g x a X Y)
  change ((LeviCivita g).alternating k).hessian (LeviCivita g)
      (radialTransportAlternatingSection g x a) x X Y u =
        (1 / 2 : ℝ) * riemannOp ((LeviCivita g).alternating k) x X Y a u at h
  rw [radialTransportAlternatingSection_hessian_center_apply] at h
  simp only [ContinuousAlternatingMap.map_update_smul, smul_eq_mul, ← Finset.mul_sum] at h
  linarith

/-- In degree two the induced curvature is the negative action in both slots;
there is no factorial normalization. -/
theorem riemannOp_alternating_two_apply
    (g : SmoothRiemannianMetric I M) (x : M)
    (X Y U W : TangentSpace I x)
    (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    riemannOp ((LeviCivita (I := I) g).alternating 2) x X Y a ![U, W] =
      - a ![riemannOp (LeviCivita (I := I) g) x X Y U, W] -
        a ![U, riemannOp (LeviCivita (I := I) g) x X Y W] := by
  rw [riemannOp_alternating_apply, Fin.sum_univ_two]
  change -(a (Function.update ![U, W] 0 (riemannOp (LeviCivita (I := I) g) x X Y U)) +
    a (Function.update ![U, W] 1 (riemannOp (LeviCivita (I := I) g) x X Y W))) = _
  have h0 : Function.update ![U, W] 0 (riemannOp (LeviCivita (I := I) g) x X Y U) =
      ![riemannOp (LeviCivita (I := I) g) x X Y U, W] := by
    funext i
    fin_cases i <;> simp
  have h1 : Function.update ![U, W] 1 (riemannOp (LeviCivita (I := I) g) x X Y W) =
      ![U, riemannOp (LeviCivita (I := I) g) x X Y W] := by
    funext i
    fin_cases i <;> simp
  rw [h0, h1]
  ring

end DifferentialGeometry.Geometry.Connection
