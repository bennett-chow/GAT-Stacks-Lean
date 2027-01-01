import DifferentialGeometry.Geometry.Metric.ExteriorPower
import IndexTheory.Index.TwoFormWedge4

/-!
# Six coordinates of actual alternating two-forms

Evaluation on increasing pairs identifies PC/GC's continuous alternating
2-forms in a four-dimensional frame with the shared six-coordinate model.
The metric comparison uses the existing exterior-power musical equivalence;
it distinguishes the canonical exterior metric from the inherited ordered
multilinear-tensor metric by the factor `2! = 2`.

This file does not introduce a smooth Hodge star or a form Laplacian.
-/

namespace IndexTheory.Index.TwoFormCoordinates4

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix
open TwoFormRepresentation4 TwoFormWedge4

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem apply_swap (α : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    α ![v, u] = -α ![u, v] := by
  have h := α.toAlternatingMap.map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide)
  have he : (![u, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, u] := by
    ext i
    fin_cases i <;> rfl
  exact he ▸ h

/-- The full skew evaluation matrix is recovered from increasing-pair coordinates. -/
theorem skewMatrix_coordinates (α : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) :
    skewMatrix (coordinates α e) = (fun i j => α ![e i, e j]) := by
  exact skewMatrix_entries _ (fun i j => apply_swap α (e i) (e j))

/-- Actual two-form evaluation on a four-frame, as a linear map. -/
def coordinatesLinearMap (e : Fin 4 → V) :
    (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun α := coordinates α e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A two-form is determined by its six coordinates in any basis. -/
theorem coordinatesLinearMap_injective (e : Module.Basis (Fin 4) ℝ V) :
    Function.Injective (coordinatesLinearMap e) := by
  intro α β h
  have hm : (fun i j => α ![e i, e j]) = (fun i j => β ![e i, e j]) := by
    rw [← skewMatrix_coordinates α e, ← skewMatrix_coordinates β e]
    exact congrArg skewMatrix h
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply e.ext_alternating
  intro v _
  have hv : (fun i => e (v i)) = ![e (v 0), e (v 1)] := by
    ext i
    fin_cases i <;> rfl
  change α (fun i => e (v i)) = β (fun i => e (v i))
  rw [hv]
  exact congrFun (congrFun hm (v 0)) (v 1)

private def formBilinear (α : V [⋀^Fin 2]→L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ V ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    α.toContinuousMultilinearMap.curryLeft

private theorem formBilinear_apply (α : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    formBilinear α u v = α ![u, v] := by
  change α (Fin.cons u (Fin.snoc 0 v)) = α ![u, v]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem apply_sum_expansion (α : V [⋀^Fin 2]→L[ℝ] ℝ)
    (e : Fin 4 → V) (u v : Fin 4 → ℝ) :
    α ![∑ i, u i • e i, ∑ j, v j • e j] =
      ∑ i, ∑ j, u i * v j * α ![e i, e j] := by
  rw [← formBilinear_apply]
  simp only [map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, formBilinear_apply,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Column-convention change of a four-frame; no invertibility is needed here. -/
def changeFrame (e : Fin 4 → V) (g : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → V :=
  fun j => ∑ i, g i j • e i

/-- Actual two-form coordinates transform by the transpose exterior-square
matrix when the vector frame changes by `e' = e g`. -/
theorem coordinates_changeFrame (α : V [⋀^Fin 2]→L[ℝ] ℝ)
    (e : Fin 4 → V) (g : Matrix (Fin 4) (Fin 4) ℝ) :
    coordinates α (changeFrame e g) =
      (exteriorSquare g)ᵀ.mulVec (coordinates α e) := by
  have ha (i j : Fin 4) : α ![e i, e j] = skewMatrix (coordinates α e) i j :=
    (congrFun (congrFun (skewMatrix_coordinates α e) i) j).symm
  ext p
  change α ![∑ i, g i (pairFirst p) • e i, ∑ j, g j (pairSecond p) • e j] = _
  rw [apply_sum_expansion]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, exteriorSquare]
  simp_rw [ha]
  fin_cases p <;>
    simp [skewMatrix, pairFirst, pairSecond, Fin.sum_univ_succ] <;> ring

/-- The infinitesimal contravariant action on actual continuous two-forms.
Polarization of existing pullbacks constructs the operator without a new form type. -/
def infinitesimalAction (L : V →L[ℝ] V) :
    (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin 2]→L[ℝ] ℝ) :=
  ContinuousLinearMap.id ℝ _ + ContinuousAlternatingMap.compContinuousLinearMapCLM L -
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.id ℝ V + L)

/-- The constructed operator is precisely the negative action in both covector slots. -/
theorem infinitesimalAction_apply (L : V →L[ℝ] V)
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    infinitesimalAction L α ![u, v] = -α ![L u, v] - α ![u, L v] := by
  have ht (T : V →L[ℝ] V) : T ∘ ![u, v] = ![T u, T v] := by
    ext i
    fin_cases i <;> rfl
  change α ![u, v] + α (L ∘ ![u, v]) -
    α ((ContinuousLinearMap.id ℝ V + L) ∘ ![u, v]) = _
  rw [ht, ht]
  change α ![u, v] + α ![L u, L v] - α ![u + L u, v + L v] = _
  simp only [← formBilinear_apply, map_add, _root_.add_apply]
  ring

/-- The constructed action is a Lie algebra representation on actual two-forms. -/
theorem infinitesimalAction_lie (L K : V →L[ℝ] V) :
    infinitesimalAction (L.comp K - K.comp L) =
      (infinitesimalAction L).comp (infinitesimalAction K) -
        (infinitesimalAction K).comp (infinitesimalAction L) := by
  ext α v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.sub_apply, infinitesimalAction_apply]
  simp only [← formBilinear_apply, map_sub, _root_.sub_apply]
  ring

/-- The real matrix from the finite calculation is the coordinate representation
of the actual induced action on continuous alternating two-forms. -/
theorem coordinates_infinitesimalAction (L : V →L[ℝ] V)
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V)
    (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : ∀ j, L (e j) = ∑ i, A i j • e i) :
    coordinates (infinitesimalAction L α) e =
      (covectorAction A).mulVec (coordinates α e) := by
  have ha (i j : Fin 4) : α ![e i, e j] = skewMatrix (coordinates α e) i j :=
    (congrFun (congrFun (skewMatrix_coordinates α e) i) j).symm
  ext p
  change infinitesimalAction L α ![e (pairFirst p), e (pairSecond p)] = _
  rw [infinitesimalAction_apply]
  simp only [← formBilinear_apply]
  simp only [hL, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul]
  simp only [formBilinear_apply]
  simp_rw [ha]
  simp only [Matrix.mulVec, dotProduct, covectorAction, action,
    Matrix.neg_apply, Matrix.transpose_apply]
  fin_cases p <;>
    simp [skewMatrix, pairFirst, pairSecond, Fin.sum_univ_succ] <;> ring

/-- A metric/skew endomorphism acts by the exact six-dimensional curvature
representation used in the signature contraction. -/
theorem coordinates_infinitesimalAction_skew (L : V →L[ℝ] V)
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) (v : Fin 6 → ℝ)
    (hL : ∀ j, L (e j) = ∑ i, skewMatrix v i j • e i) :
    coordinates (infinitesimalAction L α) e =
      (action (skewMatrix v)).mulVec (coordinates α e) := by
  rw [coordinates_infinitesimalAction L α e (skewMatrix v) hL,
    covectorAction_skewMatrix]

variable [FiniteDimensional ℝ V]

private instance alternatingFiniteDimensional : FiniteDimensional ℝ (V [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ V)).finiteDimensional_of_finite

/-- The coordinate equivalence is on the actual upstream continuous alternating
maps, with evaluation as its forward map. -/
def coordinatesEquiv (e : Module.Basis (Fin 4) ℝ V) :
    (V [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (Fin 6 → ℝ) :=
  (LinearEquiv.ofInjectiveOfFinrankEq (coordinatesLinearMap e)
    (coordinatesLinearMap_injective e) (by
      rw [ContinuousAlternatingMap.finrank_continuousAlternatingMap,
        Module.finrank_eq_card_basis e]
      norm_num [Nat.choose])).toContinuousLinearEquiv

@[simp] theorem coordinatesEquiv_apply (e : Module.Basis (Fin 4) ℝ V)
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) : coordinatesEquiv e α = coordinates α e := rfl

private theorem sum_finTwo (f : (Fin 2 → Fin 4) → ℝ) :
    ∑ v, f v = ∑ i, ∑ j, f ![i, j] := by
  calc
    _ = ∑ p : Fin 4 × Fin 4, f ((finTwoArrowEquiv (Fin 4)).symm p) :=
      (Equiv.sum_comp (finTwoArrowEquiv (Fin 4)).symm f).symm
    _ = _ := Fintype.sum_prod_type _

omit [FiniteDimensional ℝ V] in
/-- The inherited ordered-tensor pairing has exactly twice the increasing-pair
pairing, for any four vectors. -/
theorem ordered_pairing_eq_two_dotProduct (α β : V [⋀^Fin 2]→L[ℝ] ℝ)
    (e : Fin 4 → V) :
    (∑ v : Fin 2 → Fin 4, α (fun i => e (v i)) * β (fun i => e (v i))) =
      2 * dotProduct (coordinates α e) (coordinates β e) := by
  rw [sum_finTwo]
  have he (i j : Fin 4) : (fun k => e (![i, j] k)) = ![e i, e j] := by
    ext k
    fin_cases k <;> rfl
  simp only [he]
  have ha (i j : Fin 4) : α ![e i, e j] = skewMatrix (coordinates α e) i j :=
    (congrFun (congrFun (skewMatrix_coordinates α e) i) j).symm
  have hb (i j : Fin 4) : β ![e i, e j] = skewMatrix (coordinates β e) i j :=
    (congrFun (congrFun (skewMatrix_coordinates β e) i) j).symm
  simp only [ha, hb]
  simp [skewMatrix, dotProduct, Fin.sum_univ_succ]
  ring

end Normed

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The six increasing coordinates use the canonical exterior-power metric.
The proof consumes PC/GC's factorial metric-comparison theorem. -/
theorem exterior_inner_eq_dotProduct (e : OrthonormalBasis (Fin 4) ℝ V)
    (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    inner ℝ ((exteriorPower.musicalEquiv 2).symm α)
      ((exteriorPower.musicalEquiv 2).symm β) =
      dotProduct (coordinates α e) (coordinates β e) := by
  have h := exteriorPower.sum_mul_eq_factorial_mul_inner 2 e α β
  rw [ordered_pairing_eq_two_dotProduct] at h
  norm_num at h
  linarith

/-- The associated exterior-power squared norm has no degree-two factorial. -/
theorem exterior_norm_sq (e : OrthonormalBasis (Fin 4) ℝ V)
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    ‖(exteriorPower.musicalEquiv 2).symm α‖ ^ 2 =
      ∑ p, (coordinates α e p) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, exterior_inner_eq_dotProduct e]
  simp only [dotProduct, pow_two]

end Inner
end
end IndexTheory.Index.TwoFormCoordinates4
