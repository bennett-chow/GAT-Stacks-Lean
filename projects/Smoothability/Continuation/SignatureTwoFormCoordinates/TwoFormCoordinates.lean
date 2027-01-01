import Continuation.SignatureTwoFormCoordinates.WedgeCoordinates4
import Continuation.SignatureTwoFormCoordinates.ElementaryCovector
import Continuation.SignatureTwoFormCoordinates.ContinuousDualBasis

/-! Original six-coordinate formulas for actual continuous two-forms. -/

noncomputable section
open scoped BigOperators
open ContinuousAlternatingMap
namespace IndexTheory
open CurvatureCoordinates4
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual alternating form with the prescribed six coordinates in a basis. -/
def twoFormOfCoordinates (b : Module.Basis (Fin 4) ℝ V) (a : Fin 6 → ℝ) :
    V [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ p : Fin 6, a p • elementaryCovector b.cDualBasis ![pairLeft p,pairRight p]

private theorem twoFormOfCoordinates_apply_basis
    (b : Module.Basis (Fin 4) ℝ V) (a : Fin 6 → ℝ) (i j : Fin 4) :
    twoFormOfCoordinates b a ![b i,b j] = twoFormValue a i j := by
  have he (p : Fin 6) :
      elementaryCovector b.cDualBasis ![pairLeft p,pairRight p] ![b i,b j] =
        (if pairLeft p = i then 1 else 0) * (if pairRight p = j then 1 else 0) -
        (if pairLeft p = j then 1 else 0) * (if pairRight p = i then 1 else 0) := by
    rw [elementaryCovector_apply]
    change Matrix.det !![b.cDualBasis (pairLeft p) (b i), b.cDualBasis (pairLeft p) (b j);
      b.cDualBasis (pairRight p) (b i), b.cDualBasis (pairRight p) (b j)] = _
    rw [Matrix.det_fin_two]
    change b.cDualBasis (pairLeft p) (b i) * b.cDualBasis (pairRight p) (b j) -
      b.cDualBasis (pairLeft p) (b j) * b.cDualBasis (pairRight p) (b i) = _
    simp only [b.cDualBasis_apply_self]
  simp only [twoFormOfCoordinates, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, he]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, pairLeft, pairRight, twoFormValue]

@[simp] theorem twoFormCoordinates_ofCoordinates
    (b : Module.Basis (Fin 4) ℝ V) (a : Fin 6 → ℝ) :
    twoFormCoordinates (twoFormOfCoordinates b a) b = a := by
  funext p
  exact (twoFormOfCoordinates_apply_basis b a (pairLeft p) (pairRight p)).trans
    (twoFormValue_pair a p)

theorem twoFormValue_twoFormCoordinates
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) (b : Fin 4 → V) (i j : Fin 4) :
    twoFormValue (twoFormCoordinates α b) i j = α ![b i,b j] := by
  exact twoFormValue_reconstruct (fun i j => α ![b i,b j])
    (fun i j => twoForm_swap α (b j) (b i)) i j

@[simp] theorem twoFormOfCoordinates_coordinates
    (b : Module.Basis (Fin 4) ℝ V) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormOfCoordinates b (twoFormCoordinates α b) = α := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro v _
  have hv : (fun i => b (v i)) = ![b (v 0),b (v 1)] := by
    funext i; fin_cases i <;> rfl
  change twoFormOfCoordinates b (twoFormCoordinates α b) (fun i => b (v i)) =
    α (fun i => b (v i))
  rw [hv,twoFormOfCoordinates_apply_basis,twoFormValue_twoFormCoordinates]

/-- Six-coordinate equivalence for actual alternating two-forms. -/
def twoFormCoordinatesEquiv (b : Module.Basis (Fin 4) ℝ V) :
    (V [⋀^Fin 2]→L[ℝ] ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun α := twoFormCoordinates α b
  invFun a := twoFormOfCoordinates b a
  left_inv := twoFormOfCoordinates_coordinates b
  right_inv := twoFormCoordinates_ofCoordinates b
  map_add' α β := by ext p; rfl
  map_smul' c α := by ext p; rfl


end IndexTheory
