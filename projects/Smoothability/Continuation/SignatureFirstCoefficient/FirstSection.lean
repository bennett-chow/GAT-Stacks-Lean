import Continuation.SignatureLeadingTrace.All
import Continuation.DiracRadialIntegral.RadialSmoothness

/-! # The actual first radial heat coefficient on two-forms

The first coefficient is constructed by integrating the actual negative
Laplace-type operator applied to the leading coefficient and transporting the
result out from the fixed center. Regularity is local in the second variable.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The first coefficient of the radial heat transport recursion for the actual
two-form operator `-tr ∇² + K`. -/
def radialHeatFirstSection (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ := fun y =>
  (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ •
    radialTransportAlternatingSection g p
      (radialIntegral 0 (fun v : E =>
        Real.sqrt (normalJacobian g p v) •
          (show TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ from
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (radialHeatLeadingSection g p a) (expMap g p (show TangentSpace I p from v)) -
              metricTwoFormCurvaturePotential g (expMap g p (show TangentSpace I p from v))
                (radialHeatLeadingSection g p a
                  (expMap g p (show TangentSpace I p from v)))).compContinuousLinearMap
                (radialTransportLinearMapAt g p
                  (expMap g p (show TangentSpace I p from v))).toContinuousLinearMap))
          (normalChartAt g p y)) y

/-- The first coefficient at the center is the actual endomorphism `s/6 - K`. -/
@[simp] theorem radialHeatFirstSection_center
    (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    radialHeatFirstSection g p a p =
      ((1 / 6 : ℝ) * metricScalarAt g p) • a - metricTwoFormCurvaturePotential g p a := by
  have hT : (radialTransportLinearMapAt g p p).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (TangentSpace I p) := by
    ext v
    exact radialTransportSection_center g p v
  simp only [radialHeatFirstSection, normalChartAt_centre, radialIntegral_zero,
    normalJacobian_zero, Real.sqrt_one, inv_one, one_smul, zero_add,
    Nat.cast_one, radialTransportAlternatingSection_center]
  erw [expMap_zero, rawBundleConnLap_radialHeatLeadingSection_center,
    radialHeatLeadingSection_center, hT]
  rfl

end IndexTheory
