import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Inversion
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# The negative-metric Clifford symbol

These are local algebraic symbol identities in the actual Clifford algebra and
its representations. They apply in particular to the cotangent fiber of a
Riemannian manifold. Constructing a smooth spin-c bundle, identifying a Dirac
operator's principal symbol, and proving Fredholmness are separate obligations.
-/

namespace IndexTheory.Index

noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Riemannian Clifford convention is `c(v)^2 = -‖v‖²`. -/
def negativeMetricQuadraticForm : QuadraticForm ℝ E :=
  -LinearMap.BilinMap.toQuadraticMap (innerₗ E)

@[simp] theorem negativeMetricQuadraticForm_apply (v : E) :
    negativeMetricQuadraticForm E v = -‖v‖ ^ 2 := by
  simp [negativeMetricQuadraticForm]

variable {E}

/-- Clifford multiplication by a vector in the negative-metric Clifford algebra. -/
def cliffordSymbol (v : E) : CliffordAlgebra (negativeMetricQuadraticForm E) :=
  CliffordAlgebra.ι (negativeMetricQuadraticForm E) v

/-- The principal algebraic square identity. -/
theorem cliffordSymbol_sq (v : E) :
    cliffordSymbol v * cliffordSymbol v =
      (-‖v‖ ^ 2) • (1 : CliffordAlgebra (negativeMetricQuadraticForm E)) := by
  rw [cliffordSymbol, CliffordAlgebra.ι_sq_scalar, negativeMetricQuadraticForm_apply,
    Algebra.algebraMap_eq_smul_one]

/-- Polarization gives the negative-metric Clifford anticommutation rule. -/
theorem cliffordSymbol_anticomm (v w : E) :
    cliffordSymbol v * cliffordSymbol w + cliffordSymbol w * cliffordSymbol v =
      (-2 * inner ℝ v w) • (1 : CliffordAlgebra (negativeMetricQuadraticForm E)) := by
  have hp : QuadraticMap.polar (negativeMetricQuadraticForm E) v w =
      -2 * inner ℝ v w := by
    simp only [QuadraticMap.polar, negativeMetricQuadraticForm, neg_apply,
      LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply,
      inner_add_left, inner_add_right, real_inner_comm w v]
    ring
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := negativeMetricQuadraticForm E) v w
  rw [hp, Algebra.algebraMap_eq_smul_one] at h
  exact h

/-- Bivector commutator; this is the local algebra behind the spin-connection sign. -/
theorem cliffordSymbol_bivector_commutator (v w z : E) :
    (cliffordSymbol v * cliffordSymbol w) * cliffordSymbol z -
      cliffordSymbol z * (cliffordSymbol v * cliffordSymbol w) =
        (-2 * inner ℝ w z) • cliffordSymbol v -
          (-2 * inner ℝ v z) • cliffordSymbol w := by
  calc
    _ = cliffordSymbol v *
          (cliffordSymbol w * cliffordSymbol z + cliffordSymbol z * cliffordSymbol w) -
        (cliffordSymbol v * cliffordSymbol z + cliffordSymbol z * cliffordSymbol v) *
          cliffordSymbol w := by noncomm_ring
    _ = _ := by
      rw [cliffordSymbol_anticomm, cliffordSymbol_anticomm,
        mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- For `∇e_j = ∑ᵢ e_i ωⁱ_j`, the elementary skew matrix with entry `ωⁱ_j = 1`
lifts to `-c(e_i)c(e_j)/2`, agreeing with `-∑ᵢⱼ ωⁱ_j c(e_i)c(e_j)/4`.
This theorem checks its action on `e_j`; it is not a constructed spin connection. -/
theorem cliffordSymbol_spinPlane_sign (v w : E)
    (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0) :
    ((-1 / 2 : ℝ) • (cliffordSymbol v * cliffordSymbol w)) * cliffordSymbol w -
      cliffordSymbol w * ((-1 / 2 : ℝ) • (cliffordSymbol v * cliffordSymbol w)) =
        cliffordSymbol v := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, cliffordSymbol_bivector_commutator]
  simp [hw, hvw, smul_smul]

/-- The explicit inverse at a nonzero covector, defined everywhere by totalized division. -/
def cliffordSymbolInverse (v : E) : CliffordAlgebra (negativeMetricQuadraticForm E) :=
  (-(‖v‖ ^ 2)⁻¹) • cliffordSymbol v

theorem cliffordSymbol_mul_inverse {v : E} (hv : v ≠ 0) :
    cliffordSymbol v * cliffordSymbolInverse v = 1 := by
  have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  rw [cliffordSymbolInverse, mul_smul_comm, cliffordSymbol_sq, smul_smul]
  simp [hn]

theorem cliffordSymbol_inverse_mul {v : E} (hv : v ≠ 0) :
    cliffordSymbolInverse v * cliffordSymbol v = 1 := by
  have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  rw [cliffordSymbolInverse, smul_mul_assoc, cliffordSymbol_sq, smul_smul]
  simp [hn]

theorem cliffordSymbol_isUnit {v : E} (hv : v ≠ 0) :
    IsUnit (cliffordSymbol v) :=
  ⟨⟨cliffordSymbol v, cliffordSymbolInverse v,
    cliffordSymbol_mul_inverse hv, cliffordSymbol_inverse_mul hv⟩, rfl⟩

theorem cliffordSymbol_mul_injective {v : E} (hv : v ≠ 0) :
    Function.Injective (fun a => cliffordSymbol v * a) :=
  (cliffordSymbol_isUnit hv).mul_right_injective

/-- Invertibility survives every algebra representation, including representations
into complex-linear endomorphisms of a Hermitian spinor fiber. -/
theorem cliffordSymbol_image_isUnit {A : Type*} [Semiring A] [Algebra ℝ A]
    (ρ : CliffordAlgebra (negativeMetricQuadraticForm E) →ₐ[ℝ] A)
    {v : E} (hv : v ≠ 0) : IsUnit (ρ (cliffordSymbol v)) :=
  (cliffordSymbol_isUnit hv).map ρ

section Representation

variable {S : Type*} [AddCommGroup S] [Module ℝ S]

/-- The same symbol in an actual representation of the Clifford algebra. -/
def representedCliffordSymbol
    (ρ : CliffordAlgebra (negativeMetricQuadraticForm E) →ₐ[ℝ] Module.End ℝ S)
    (v : E) : Module.End ℝ S :=
  ρ (cliffordSymbol v)

theorem representedCliffordSymbol_sq
    (ρ : CliffordAlgebra (negativeMetricQuadraticForm E) →ₐ[ℝ] Module.End ℝ S)
    (v : E) (s : S) :
    representedCliffordSymbol ρ v (representedCliffordSymbol ρ v s) =
      (-‖v‖ ^ 2) • s := by
  have h := congrArg (fun a => ρ a s) (cliffordSymbol_sq v)
  simpa [representedCliffordSymbol, map_smul] using h

/-- The explicit inverse acts in every Clifford representation. -/
def representedCliffordSymbolEquiv
    (ρ : CliffordAlgebra (negativeMetricQuadraticForm E) →ₐ[ℝ] Module.End ℝ S)
    (v : E) (hv : v ≠ 0) : S ≃ₗ[ℝ] S where
  toLinearMap := representedCliffordSymbol ρ v
  invFun s := (-(‖v‖ ^ 2)⁻¹) • representedCliffordSymbol ρ v s
  left_inv s := by
    change (-(‖v‖ ^ 2)⁻¹) •
      representedCliffordSymbol ρ v (representedCliffordSymbol ρ v s) = s
    have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
    rw [representedCliffordSymbol_sq, smul_smul]
    simp [hn]
  right_inv s := by
    change representedCliffordSymbol ρ v
      ((-(‖v‖ ^ 2)⁻¹) • representedCliffordSymbol ρ v s) = s
    have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
    rw [map_smul, representedCliffordSymbol_sq, smul_smul]
    simp [hn]

theorem representedCliffordSymbol_injective
    (ρ : CliffordAlgebra (negativeMetricQuadraticForm E) →ₐ[ℝ] Module.End ℝ S)
    {v : E} (hv : v ≠ 0) : Function.Injective (representedCliffordSymbol ρ v) :=
  (representedCliffordSymbolEquiv ρ v hv).injective

end Representation

end
end IndexTheory.Index
