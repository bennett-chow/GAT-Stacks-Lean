import IndexTheory.Index.SpinCDeterminantIntegralClass4
import IndexTheory.SpinCIndex.Applications.IntegralRealDeRhamPairing4
import IndexTheory.Index.OriginalSmoothCoefficientHomology
import Mathlib.Tactic.Linter

/-! The canonical real de Rham image of the independently constructed
original determinant class. Its definition uses actual coefficient change
and the owner's proved de Rham equivalence; it is independent of a metric,
orientation, supplied fundamental class, curvature and index formula.
The unsquared comparison with the actual curvature form remains open. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantDeRhamImage4
open Bundle Set Topology TensorProduct
open scoped Manifold ContDiff TensorProduct
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.DifferentialForm
open IndexTheory.Donaldson IndexTheory.DeRham IndexTheory.SpinCIndex
open DeterminantIntegralClass4
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold I₄ ∞ M] [CompactSpace M] [T2Space M]
  {ι : Type*} (C : SpinCCocycle4 I₄ M ι)

def realImage : deRhamCohomology (IM := I₄) (M := M) 2 :=
  (deRhamEquiv I₄ 2).symm
    (IntegralRealSmoothComparison4.integralRealSmoothMap I₄
      (1 ⊗ₜ[ℤ] firstChernClass C))

theorem realImage_coefficient :
    deRhamHom 2 (realImage C) =
      IntegralRealSmoothComparison4.integralRealSmoothMap I₄
        (1 ⊗ₜ[ℤ] firstChernClass C) :=
  (deRhamEquiv I₄ 2).apply_symm_apply _

theorem realImage_eq_comparison (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    realImage C =
      IntegralRealSmoothComparison4.integralRealDeRhamEquiv4 u hu
        (1 ⊗ₜ[ℤ] firstChernClass C) := rfl

theorem realImage_unique (a : deRhamCohomology (IM := I₄) (M := M) 2)
    (ha : deRhamHom 2 a =
      IntegralRealSmoothComparison4.integralRealSmoothMap I₄
        (1 ⊗ₜ[ℤ] firstChernClass C)) : a = realImage C :=
  (deRhamEquiv I₄ 2).injective (ha.trans (realImage_coefficient C).symm)

theorem realImage_square_pairing
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hcal : IsDeRhamFundamentalClass g o
      (OriginalSmoothCoefficientHomology.smoothCoefficientHomology I₄ 4 u)) :
    deRhamTwoFormPairing g o (realImage C) (realImage C) =
      (intersectionForm u (firstChernClass C) (firstChernClass C) : ℝ) := by
  rw [realImage_eq_comparison C u hu]
  rw [IntegralRealDeRhamPairing4.integralRealDeRhamEquiv4_pairing_of_calibration
    g o u hu hcal,ProSignatureCarrierConsumer.realIntersection_tmul]
  simp only [mul_one]

end IndexTheory.Index.Spin4.DeterminantDeRhamImage4
#lint- only unusedArguments simpNF checkType synTaut
