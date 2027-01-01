import Continuation.DiracOriginalIntegral.IntegralComparison
import Continuation.SignatureExteriorCovariant.ExteriorComparison
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes

/-! Closed Stokes for the original top-form integral and exterior derivative. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- Exact top forms integrate to zero against the original oriented metric volume. -/
theorem integralTopForm_exteriorDerivative_eq_zero {n : ℕ} [Nontrivial E]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n + 1))
    (α : DifferentialForm I M n) :
    integralTopForm g o (DifferentialForm.exteriorDerivative α) = 0 := by
  rw [integralTopForm_eq_intrinsic, differentialFormEquivSmoothForm_apply]
  have hd : (fun x => DifferentialForm.exteriorDerivative α x) =
      TauCeti.mextDeriv (fun x => α x) :=
    funext (DifferentialForm.exteriorDerivative_eq_mextDeriv α)
  change TauCeti.integralTopForm (ManifoldOrientation.equivOrientation o)
    (fun x => DifferentialForm.exteriorDerivative α x) = 0
  rw [hd]
  apply TauCeti.integralTopForm_mextDeriv_eq_zero
  · exact (TauCeti.isSmoothForm_def 1 _).mpr (α.contMDiff.of_le (by simp))
  · exact (isClosed_tsupport _).isCompact

end IndexTheory
