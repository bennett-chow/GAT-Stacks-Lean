import Continuation.SignatureTwoFormCoordinates.All

/-! Consumers of the actual original forms, quotient wedge and both coordinate inverses. -/

noncomputable section

open ContinuousAlternatingMap IndexTheory

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin 4) ℝ V) (α : V [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormCoordinatesEquiv b).symm (twoFormCoordinatesEquiv b α) = α :=
  (twoFormCoordinatesEquiv b).symm_apply_apply α

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin 4) ℝ V) (a : Fin 6 → ℝ) :
    twoFormCoordinatesEquiv b ((twoFormCoordinatesEquiv b).symm a) = a :=
  (twoFormCoordinatesEquiv b).apply_symm_apply a

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin 4) ℝ V) (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    CurvatureCoordinates4.wedgeTop (twoFormCoordinates α b) (twoFormCoordinates β b) =
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (by fun_prop) α β b := by
  rw [wedgeTop_twoFormCoordinates, wedgeProduct_eq_pairedWedge]

private def b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := Pi.basisFun ℝ (Fin 4)

example :
    wedgeProduct (twoFormOfCoordinates b ![1, 0, 0, 0, 0, 1])
      (twoFormOfCoordinates b ![1, 0, 0, 0, 0, 1]) (ContinuousLinearMap.mul ℝ ℝ) b = 2 := by
  rw [← wedgeTop_twoFormCoordinates, twoFormCoordinates_ofCoordinates]
  norm_num [CurvatureCoordinates4.wedgeTop]

example :
    wedgeProduct (twoFormOfCoordinates b ![0, 1, 0, 0, 1, 0])
      (twoFormOfCoordinates b ![0, 1, 0, 0, 1, 0]) (ContinuousLinearMap.mul ℝ ℝ) b = -2 := by
  rw [← wedgeTop_twoFormCoordinates, twoFormCoordinates_ofCoordinates]
  norm_num [CurvatureCoordinates4.wedgeTop]

example :
    wedgeProduct (constOfIsEmpty ℝ ℝ (Fin 0) (2 : ℝ))
      (constOfIsEmpty ℝ ℝ (Fin 0) (3 : ℝ)) (ContinuousLinearMap.mul ℝ ℝ) ![] = 6 := by
  let : Unique (Equiv.Perm (Fin (0 + 0))) :=
    ⟨⟨Equiv.refl _⟩, fun σ => Equiv.ext fun i => Fin.elim0 i⟩
  rw [wedgeProduct_eq_pairedWedge, pairedWedge_apply, Fintype.sum_unique]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_smul]
  change Equiv.Perm.sign (1 : Equiv.Perm (Fin 0)) • ((2 : ℝ) * 3) = 6
  norm_num

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 0]→L[ℝ] ℝ) (β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) =
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (by fun_prop) α β :=
  wedgeProduct_eq_pairedWedge α β _

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 2]→L[ℝ] ℝ) (β : V [⋀^Fin 0]→L[ℝ] ℝ) :
    wedgeProduct α β (ContinuousLinearMap.mul ℝ ℝ) =
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (by fun_prop) α β :=
  wedgeProduct_eq_pairedWedge α β _
