import IndexTheory.Geometry.AngularForm
import IndexTheory.Geometry.AngularFiberPullback
import IndexTheory.Integration.SphereRadialIntegral

/-! # Positive unit-fiber normalization of the actual Chern angular form -/
noncomputable section
open Bundle Manifold DifferentialGeometry Module
open DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff Topology
namespace IndexTheory.AngularForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3+1) := ⟨by simp⟩

/-- The actual angular form restricts in every positive orthonormal fiber frame
 to the standard radial form divided by the sphere volume 2π². -/
theorem four_fiberParametrizationOfBasis (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ho : b.orientation = o.orientation x) :
    DifferentialForm.pullback (fiberParametrizationOfBasis g x b hb)
      (fiberParametrizationOfBasis g x b hb).contMDiff (four g o) =
      (1 / (2 * Real.pi ^ 2)) • DifferentialForm.pullback
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet) := by
  rw [four, combineAngularNumerators4, DifferentialForm.pullback_add,
    DifferentialForm.pullback_smul, DifferentialForm.pullback_smul,
    zeroNumerator_fiberParametrizationOfBasis g o x b hb ho,
    oneNumerator_fiberParametrizationOfBasis, smul_zero, add_zero, smul_smul]
  congr 1
  field_simp
  ring

/-- The actual angular form has integral +1 on every metric unit tangent fiber,
parametrized by any positive orthonormal frame. The integration metric on S³ is arbitrary. -/
theorem integral_four_fiberParametrizationOfBasis (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ho : b.orientation = o.orientation x)
    (q : SmoothRiemannianMetric (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    integralTopForm q (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback (fiberParametrizationOfBasis g x b hb)
        (fiberParametrizationOfBasis g x b hb).contMDiff (four g o)) = 1 := by
  rw [four_fiberParametrizationOfBasis g o x b hb ho, integralTopForm_smul,
    integralTopForm_radial_unitSphere_four]
  field_simp

end IndexTheory.AngularForm
