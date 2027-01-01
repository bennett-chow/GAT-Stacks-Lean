import Continuation.DeterminantThom.Calibration.IntegralEuclideanModelSimplex
import Continuation.DeterminantThom.Topology.Homology.ComplexLocalThomClass
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-! Original model-simplex and calibrated determinant-class producer. -/


noncomputable section
open CategoryTheory Set Module DifferentialGeometry.Topology
open IndexTheory.SpinCIndex IntegralEuclideanModelSimplex
namespace SpinCIndexProComplexCalibration
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

def complexModelIso : integralLocalHomology 2 (0 : E₂) ≃ₗ[ℤ]
    integralLocalHomology 2 (0 : ℂ) :=
  (integralRelativeHomologyHomeomorphIso 2
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
    ({0}ᶜ : Set E₂) ({0}ᶜ : Set ℂ)
    (by
      intro x hx h
      apply hx
      apply Complex.orthonormalBasisOneI.repr.symm.injective
      exact h.trans (map_zero _).symm)
    (by
      intro z hz h
      apply hz
      apply Complex.orthonormalBasisOneI.repr.injective
      exact h.trans (map_zero _).symm)).toLinearEquiv

theorem standardComplexCoordinates (v : E₂) :
    Complex.orthonormalBasisOneI.repr.symm v = v 0 + v 1 * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply v

theorem standardComplexOrientation :
    Orientation.map (Fin 2) Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation =
        Complex.basisOneI.orientation := by
  rw [← Basis.orientation_map]
  congr 1

def positiveGenerator : integralLocalHomology 2 (0 : ℂ) :=
  complexModelIso (integralEuclideanModelSimplex 1)


def calibrationSign : ℤ := integralEuclideanLocalTopZeroEquiv ℂ 0 (by simp) positiveGenerator

theorem positiveGenerator_eq_signed_original :
    positiveGenerator = calibrationSign • IndexTheory.Index.ComplexLocalThomClass.localGenerator :=
      by
  apply (integralEuclideanLocalTopZeroEquiv ℂ 0 (by simp)).injective
  simp only [map_zsmul, IndexTheory.Index.ComplexLocalThomClass.localGenerator,
    LinearEquiv.apply_symm_apply, calibrationSign]
  simp


def positiveThomClass : integralRelativeCohomology 2
  IndexTheory.Index.ComplexLocalThomClass.puncturedPlane :=
  calibrationSign • IndexTheory.Index.ComplexLocalThomClass.normalizedClass

end SpinCIndexProComplexCalibration
