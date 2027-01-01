import IndexTheory.Index.SpinCIntrinsicCurvatureAction4
import IndexTheory.Index.SpinorQuadratic4

noncomputable section
open scoped Manifold ContDiff Matrix
namespace IndexTheory.Index.MetricComplexTwoForm4
open TwoFormRepresentation4 Spin4 Spin4.IntrinsicCurvatureAction4

abbrev C6 := EuclideanSpace ℂ (Fin 6)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Literal increasing-pair evaluation in an actual real four-frame. -/
def coordinates (e : Fin 4 → V) (α : V [⋀^Fin 2]→L[ℝ] ℂ) : C6 :=
  WithLp.toLp 2 (complexFormCoordinates α e)

private theorem coordinates_injective (e : Module.Basis (Fin 4) ℝ V) :
    Function.Injective (coordinates e) := by
  intro α β h
  have hr : Complex.reCLM.compContinuousAlternatingMap α =
      Complex.reCLM.compContinuousAlternatingMap β := by
    apply TwoFormCoordinates4.coordinatesLinearMap_injective e
    funext p
    exact congrArg (fun z : C6 => (z p).re) h
  have hi : Complex.imCLM.compContinuousAlternatingMap α =
      Complex.imCLM.compContinuousAlternatingMap β := by
    apply TwoFormCoordinates4.coordinatesLinearMap_injective e
    funext p
    exact congrArg (fun z : C6 => (z p).im) h
  ext v
  apply Complex.ext
  · exact congrArg (fun f : V [⋀^Fin 2]→L[ℝ] ℝ => f v) hr
  · exact congrArg (fun f : V [⋀^Fin 2]→L[ℝ] ℝ => f v) hi

variable [FiniteDimensional ℝ V]

/-- Inverse coordinate realization in the original continuous alternating maps. -/
def evaluation (e : Module.Basis (Fin 4) ℝ V) (z : C6) :
    V [⋀^Fin 2]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap
    ((TwoFormCoordinates4.coordinatesEquiv e).symm (fun p => (z p).re)) +
  (Complex.I • Complex.ofRealCLM).compContinuousAlternatingMap
    ((TwoFormCoordinates4.coordinatesEquiv e).symm (fun p => (z p).im))

@[simp] theorem coordinates_evaluation (e : Module.Basis (Fin 4) ℝ V) (z : C6) :
    coordinates e (evaluation e z) = z := by
  ext p
  have hr := congrFun ((TwoFormCoordinates4.coordinatesEquiv e).apply_symm_apply
    (fun p => (z p).re)) p
  have hi := congrFun ((TwoFormCoordinates4.coordinatesEquiv e).apply_symm_apply
    (fun p => (z p).im)) p
  change ((TwoFormCoordinates4.coordinatesEquiv e)
    ((TwoFormCoordinates4.coordinatesEquiv e).symm (fun p => (z p).re)) p : ℂ) +
    Complex.I * ((TwoFormCoordinates4.coordinatesEquiv e)
      ((TwoFormCoordinates4.coordinatesEquiv e).symm (fun p => (z p).im)) p : ℂ) = z p
  rw [hr,hi]
  apply Complex.ext <;> simp

@[simp] theorem evaluation_coordinates (e : Module.Basis (Fin 4) ℝ V)
    (α : V [⋀^Fin 2]→L[ℝ] ℂ) : evaluation e (coordinates e α) = α :=
  coordinates_injective e (coordinates_evaluation e (coordinates e α))

/-- The original alternating-form topology is continuously complex-linearly
identified with the Hermitian six-dimensional coefficient space. This is not
an isometry for the raw alternating-map operator norm. -/
def coordinatesEquiv (e : Module.Basis (Fin 4) ℝ V) :
    (V [⋀^Fin 2]→L[ℝ] ℂ) ≃L[ℂ] C6 := by
  let E : (V [⋀^Fin 2]→L[ℝ] ℂ) ≃ₗ[ℂ] C6 :=
    { toFun := coordinates e
      invFun := evaluation e
      left_inv := evaluation_coordinates e
      right_inv := coordinates_evaluation e
      map_add' := by intro α β; ext p; rfl
      map_smul' := by intro c α; ext p; rfl }
  letI : FiniteDimensional ℂ (V [⋀^Fin 2]→L[ℝ] ℂ) := E.symm.finiteDimensional
  exact E.toContinuousLinearEquiv

@[simp] theorem coordinatesEquiv_apply (e : Module.Basis (Fin 4) ℝ V)
    (α : V [⋀^Fin 2]→L[ℝ] ℂ) : coordinatesEquiv e α = coordinates e α := rfl

@[simp] theorem coordinatesEquiv_symm_apply (e : Module.Basis (Fin 4) ℝ V)
    (z : C6) : (coordinatesEquiv e).symm z = evaluation e z := rfl

omit [FiniteDimensional ℝ V] in
/-- Literal coefficient norm in the chosen frame. -/
theorem coordinates_norm_sq (e : Fin 4 → V) (α : V [⋀^Fin 2]→L[ℝ] ℂ) :
    ‖coordinates e α‖ ^ 2 = ∑ p : Fin 6,
      ‖α ![e (pairFirst p),e (pairSecond p)]‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

section Inner
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The Hermitian coefficient norm is the complexification of PC/GC's
canonical exterior metric, with no ordered-tensor factorial. -/
theorem coordinates_norm_sq_exterior (e : OrthonormalBasis (Fin 4) ℝ W)
    (α : W [⋀^Fin 2]→L[ℝ] ℂ) :
    ‖coordinates e α‖ ^ 2 =
      ‖(exteriorPower.musicalEquiv 2).symm
        (Complex.reCLM.compContinuousAlternatingMap α)‖ ^ 2 +
      ‖(exteriorPower.musicalEquiv 2).symm
        (Complex.imCLM.compContinuousAlternatingMap α)‖ ^ 2 := by
  rw [coordinates_norm_sq,TwoFormCoordinates4.exterior_norm_sq e,
    TwoFormCoordinates4.exterior_norm_sq e,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply,TwoFormWedge4.coordinates,pow_two]

/-- Every orthonormal four-frame computes the same exterior Hermitian norm. -/
theorem coordinates_norm_eq (e f : OrthonormalBasis (Fin 4) ℝ W)
    (α : W [⋀^Fin 2]→L[ℝ] ℂ) : ‖coordinates e α‖ = ‖coordinates f α‖ := by
  have h : ‖coordinates e α‖ ^ 2 = ‖coordinates f α‖ ^ 2 := by
    rw [coordinates_norm_sq_exterior e,coordinates_norm_sq_exterior f]
  nlinarith [norm_nonneg (coordinates e α),norm_nonneg (coordinates f α)]

/-- The genuine SW quadratic form has its existing fixed metric normalization. -/
theorem quadratic_norm_sq (e : OrthonormalBasis (Fin 4) ℝ W)
    (ψ : positiveSpinors) :
    ‖coordinates e (swQuadraticForm e ψ)‖ ^ 2 = ‖ψ‖ ^ 4 / 8 := by
  rw [coordinates_norm_sq]
  simp only [swQuadraticForm_coordinates,swQuadratic]
  have h (p : Fin 6) : ‖Complex.I * (swQuadraticReal ψ p : ℂ)‖ ^ 2 =
      (swQuadraticReal ψ p)^2 := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp_rw [h]
  exact swQuadraticReal_norm_sq ψ

end Inner
end IndexTheory.Index.MetricComplexTwoForm4
