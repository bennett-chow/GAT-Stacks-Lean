import IndexTheory.Index.SpinorQuadratic4
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.QuadraticPolarization4
open scoped ComplexConjugate
local notation "C6" => EuclideanSpace ℂ (Fin 6)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance

private theorem derivative_symm (ψ φ : positiveSpinors) :
    swQuadraticRealDerivative ψ φ = swQuadraticRealDerivative φ ψ := by
  change swQuadraticReal (ψ+φ) - swQuadraticReal ψ - swQuadraticReal φ =
    swQuadraticReal (φ+ψ) - swQuadraticReal φ - swQuadraticReal ψ
  rw [add_comm ψ φ]
  abel

private def derivativeFamily :
    positiveSpinors →L[ℝ] (positiveSpinors →L[ℝ] (Fin 6 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := swQuadraticRealDerivative
      map_add' := by
        intro ψ χ
        apply ContinuousLinearMap.ext
        intro φ
        change swQuadraticRealDerivative (ψ+χ) φ =
          swQuadraticRealDerivative ψ φ + swQuadraticRealDerivative χ φ
        rw [derivative_symm, map_add, derivative_symm φ ψ, derivative_symm φ χ]
      map_smul' := by
        intro r ψ
        apply ContinuousLinearMap.ext
        intro φ
        change swQuadraticRealDerivative (r • ψ) φ = r • swQuadraticRealDerivative ψ φ
        rw [derivative_symm, map_smul, derivative_symm φ ψ]
        }

private def imaginaryCoefficients : (Fin 6 → ℝ) →L[ℝ] C6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F => WithLp.toLp 2 (fun p => Complex.I * (F p : ℂ))
      map_add' := by
        intro F G
        ext p
        simp [mul_add]
      map_smul' := by
        intro r F
        ext p
        simp [Complex.real_smul, mul_left_comm] }

/-- The actual normalized quadratic polarization is real-linear in BOTH slots,
with the Euclidean increasing-pair exterior coefficient norm on its output. -/
def polarization : positiveSpinors →L[ℝ] (positiveSpinors →L[ℝ] C6) :=
  ((ContinuousLinearMap.compL ℝ positiveSpinors (Fin 6 → ℝ) C6) imaginaryCoefficients).comp
    ((1/2 : ℝ) • derivativeFamily)

theorem polarization_apply (ψ φ : positiveSpinors) (p : Fin 6) :
    polarization ψ φ p = Complex.I * (((1/2 : ℝ) * swQuadraticRealDerivative ψ φ p : ℝ) : ℂ) := rfl

theorem polarization_symmetric (ψ φ : positiveSpinors) :
    polarization ψ φ = polarization φ ψ := by
  ext p
  rw [polarization_apply, polarization_apply, derivative_symm]

/-- On the diagonal this is exactly the original imaginary SW quadratic map. -/
theorem polarization_diagonal (ψ : positiveSpinors) (p : Fin 6) :
    polarization ψ ψ p = swQuadratic ψ p := by
  have hdiag : (1/2 : ℝ) * swQuadraticRealDerivative ψ ψ p = swQuadraticReal ψ p := by
    change (1/2 : ℝ) * (swQuadraticReal (ψ+ψ) p - swQuadraticReal ψ p - swQuadraticReal ψ p) =
      swQuadraticReal ψ p
    fin_cases p <;>
      simp [swQuadraticReal, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
  rw [polarization_apply, hdiag]
  rfl

/-- A single finite-model operator constant bounds the actual polarization. -/
theorem polarization_norm_le (ψ φ : positiveSpinors) :
    ‖polarization ψ φ‖ ≤ ‖polarization‖ * ‖ψ‖ * ‖φ‖ :=
  (polarization ψ).le_opNorm φ |>.trans
    (mul_le_mul_of_nonneg_right (polarization.le_opNorm ψ) (norm_nonneg φ))

end IndexTheory.Index.Spin4.QuadraticPolarization4
