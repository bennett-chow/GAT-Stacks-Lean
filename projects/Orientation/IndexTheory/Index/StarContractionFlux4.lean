import IndexTheory.Index.ComplexTwoFormContraction4
import IndexTheory.Index.OneTwoWedgeFlux4
import IndexTheory.Index.PhysicalExteriorWedgeEnergy4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.StarContractionFlux4
open ContinuousAlternatingMap MetricComplexTwoForm4 MetricTwoFormRange4
open OneTwoWedgeFlux4 ComplexTwoFormContraction4 PhysicalExteriorWedgeEnergy4
open TwoFormRepresentation4
open scoped BigOperators
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def formBilinear (β : V [⋀^Fin 2]→L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ V ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    β.toContinuousMultilinearMap.curryLeft
private theorem formBilinear_apply (β : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    formBilinear β u v = β ![u,v] := by
  change β (Fin.cons u (Fin.snoc 0 v)) = β ![u,v]
  congr 1; ext i; fin_cases i <;> rfl

/-- The finite contraction has precisely the normalized three-form flux signs.
The hypothesis identifies six actual form evaluations, not a surrogate star. -/
theorem contraction_eq_wedge_flux
    (a : V [⋀^Fin 1]→L[ℝ] ℝ) (θ : V [⋀^Fin 2]→L[ℝ] ℝ)
    (β : V [⋀^Fin 2]→L[ℝ] ℂ) (e : Fin 4 → V)
    (hβ : MetricComplexTwoForm4.coordinates e β = starOperator (imaginaryCoordinates θ e)) :
    (fun i => imaginaryContraction β (∑ j, a ![e j] • e j) (e i)) =
      fluxCoordinates (wedgeProduct a θ (ContinuousLinearMap.mul ℝ ℝ)) e := by
  let γ := Complex.imCLM.compContinuousAlternatingMap β
  have he (i j : Fin 4) : γ ![e i,e j] =
      skewMatrix (fun p => (starOperator (imaginaryCoordinates θ e) p).im) i j := by
    have h := TwoFormCoordinates4.skewMatrix_coordinates γ e
    have hc : TwoFormWedge4.coordinates γ e =
        fun p => (starOperator (imaginaryCoordinates θ e) p).im := by
      funext p
      exact congrArg (fun z : C6 => (z p).im) hβ
    rw [hc] at h
    exact (congrFun (congrFun h i) j).symm
  have hexp (i : Fin 4) :
      imaginaryContraction β (∑ j, a ![e j] • e j) (e i) =
        -(∑ j, a ![e j] * γ ![e j,e i]) := by
    rw [imaginaryContraction_apply]
    change -(γ ![∑ j, a ![e j] • e j,e i]) = _
    rw [← formBilinear_apply]
    simp only [_root_.map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
      formBilinear_apply]
  rw [wedge_fluxCoordinates]
  ext i
  rw [hexp]
  simp_rw [he]
  fin_cases i <;>
    simp [skewMatrix,starOperator_apply,imaginaryCoordinates,TwoFormWedge4.coordinates,
      pairFirst,pairSecond,Fin.sum_univ_succ] <;> ring
end IndexTheory.Index.StarContractionFlux4
#print axioms IndexTheory.Index.StarContractionFlux4.contraction_eq_wedge_flux
#lint- only unusedArguments simpNF synTaut
