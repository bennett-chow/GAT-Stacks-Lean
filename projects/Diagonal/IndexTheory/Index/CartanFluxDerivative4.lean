import IndexTheory.Index.CartanBracketTrace4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CartanFluxDerivative4
open scoped BigOperators
open ContinuousAlternatingMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem coordinate_eq (γ : V [⋀^Fin 3]→L[ℝ] ℝ) (e : Fin 4 → V) (i : Fin 4) :
    OneTwoWedgeFlux4.fluxCoordinates γ e i = (-1 : ℝ)^i.val • γ (i.removeNth e) := by
  fin_cases i <;> norm_num [OneTwoWedgeFlux4.fluxCoordinates] <;>
    congr 2 <;> ext j <;> fin_cases j <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The directional derivative sum in Cartan's formula is exactly the
coordinate derivative trace of the actual oriented flux. No regularity is
assumed for this normalization identity of the total fderiv operation. -/
theorem alternating_derivative_eq_flux_trace
    (γ : E → V [⋀^Fin 3]→L[ℝ] ℝ) (e : E → Fin 4 → V) (x : E) (X : Fin 4 → E) :
    (∑ i : Fin 4, (-1 : ℤ)^i.val •
      fderiv ℝ (fun y => γ y (i.removeNth (e y))) x (X i)) =
    ∑ i : Fin 4, fderiv ℝ (fun y => OneTwoWedgeFlux4.fluxCoordinates (γ y) (e y) i) x (X i) := by
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => OneTwoWedgeFlux4.fluxCoordinates (γ y) (e y) i) =
      (-1 : ℝ)^i.val • (fun y => γ y (i.removeNth (e y))) := by
    funext y
    exact coordinate_eq (γ y) (e y) i
  rw [he, fderiv_const_smul_field]
  simp only [Pi.smul_apply, _root_.smul_apply, zsmul_eq_mul,
    smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Full pinned Cartan formula in a genuine noncommuting frame. The explicit
connection coefficients must still come from the actual geometric connection. -/
theorem exterior_eq_flux_trace
    (ω : E → E [⋀^Fin 3]→L[ℝ] ℝ) (X : Fin 4 → E → E) {x : E}
    (hω : DifferentiableAt ℝ ω x) (hX : ∀ i, DifferentiableAt ℝ (X i) x)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hΓ : ∀ i j k, Γ i j k = -Γ i k j)
    (hbracket : ∀ i j, VectorField.lieBracket ℝ (X i) (X j) x =
      ∑ k, (Γ i j k - Γ j i k) • X k x) :
    extDeriv ω x (X · x) =
      (∑ i : Fin 4, fderiv ℝ
        (fun y => OneTwoWedgeFlux4.fluxCoordinates (ω y) (X · y) i) x (X i x)) +
      ∑ i : Fin 4, ∑ k : Fin 4, Γ i k i * OneTwoWedgeFlux4.fluxCoordinates (ω x) (X · x) k := by
  rw [extDeriv_apply_vectorField hω hX]
  simp_rw [hbracket]
  rw [sub_eq_add_neg, CartanBracketTrace4.bracket_trace (ω x) (X · x) Γ hΓ,
    alternating_derivative_eq_flux_trace ω (fun y i => X i y) x (fun i => X i x)]
end IndexTheory.Index.CartanFluxDerivative4
#lint- only unusedArguments simpNF synTaut
