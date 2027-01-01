import IndexTheory.Index.InteriorRetainedChartData

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.InteriorRetainedChartProducer
open Set Topology
open scoped ContDiff
open SplitSubmersionLevelSet MixedRadiusPhaseTransition InteriorRetainedChartData RegularPhaseSlice
variable {A E F : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace (A × E)]

/-- An actual bounded right inverse and an actual retained-interior neighborhood
produce a positive interior chart by the inverse function theorem. Its kernel
is the literal derivative of the equation and selected physical phase. -/
theorem exists_actual_data (f : A × E → F) (ℓ : E →L[ℂ] ℂ)
    (S U : Set (A × E)) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hlocal : ∀ x ∈ U, x ∈ S ↔ f x=0)
    (a : A × E) (ha : a ∈ U) (hphase : 0<(ℓ a.2).re)
    (R : (F × ℝ) →L[ℝ] A × E)
    (hR : (fderiv ℝ (interiorEquation f ℓ) a).comp R=ContinuousLinearMap.id ℝ _) :
    ∃ I : Data f ℓ S (fderiv ℝ (interiorEquation f ℓ) a),
      a ∈ I.chart.source ∧ I.chart.source ⊆ U := by
  let V : Set (A × E) := U ∩ {x | 0<(ℓ x.2).re}
  have hvopen : IsOpen V := hU.inter (isOpen_lt continuous_const (by fun_prop))
  have hfa : ContDiffOn ℝ ∞ (interiorEquation f ℓ) V :=
    (hf.mono inter_subset_left).prodMk (show ContDiffOn ℝ ∞ (phaseFunctional (A:=A) ℓ) V from
      (phaseFunctional (A:=A) ℓ).contDiff.contDiffOn)
  obtain ⟨j,hj,haj,hjV,hji⟩ := exists_smooth_coordinateChart hvopen hfa ⟨ha,hphase⟩ R hR
  refine ⟨⟨R,hR,j,hj,fun x hx => (hjV hx).2,
    fun x hx => hlocal x (hjV hx).1,hji⟩,haj,fun x hx => (hjV hx).1⟩

end IndexTheory.Index.InteriorRetainedChartProducer
#lint- only unusedArguments simpNF synTaut
