import Continuation.SpinCCompatibility.Donor.SpinCConnectionTransition
import Continuation.SpinCCompatibility.Donor.MvfderivCLM

/-! Selected native SpinC declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/



namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology Matrix ComplexConjugate
open TwoFormRepresentation4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*}

variable [I.Boundaryless]

private theorem differentiableAt_in_base_chart
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : M → W} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, W) f x) :
    DifferentiableAt ℝ (fun z => f ((extChartAt I x).symm z)) ((extChartAt I x) x) := by
  simpa only [writtenInExtChartAt, mfld_simps, I.range_eq_univ,
    differentiableWithinAt_univ, Function.comp_def] using
      hf.differentiableWithinAt_writtenInExtChartAt

private theorem mvfderiv_in_base_chart
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : M → W} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, W) f x)
    (X : TangentSpace I x) :
    mvfderiv I f x X =
      fderiv ℝ (fun z => f ((extChartAt I x).symm z)) ((extChartAt I x) x)
        (tangentSpaceCastModel I x X) := by
  change mfderiv I 𝓘(ℝ, W) f x X = _
  rw [hf.mfderiv_abuse]
  simp only [writtenInExtChartAt, mfld_simps, I.range_eq_univ, fderivWithin_univ]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem spinCMatrix_connection_transition_mvfderiv {g : M → CliffordSpinC4} {x : M}
    (hU : MDifferentiableAt I 𝓘(ℝ, SpinMatrix)
      (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x)
    (hR : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (fun y => spinCTangentCLM (g y)) x)
    (hδ : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => (spinCDeterminant (g y) : ℂ)) x)
    (X : TangentSpace I x)
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) (a : ℂ) :
    mvfderiv I (fun y => (spinCMatrixRepresentation (g y) : SpinMatrix)) x X +
      spinCMatrix (rotationCoefficients
        (spinCTangentConjugate (g x) T -
          (mvfderiv I (fun y => spinCTangentCLM (g y)) x X).comp (spinCTangentCLM (g x)⁻¹)),
        a - (spinCDeterminant (g x) : ℂ)⁻¹ *
          mvfderiv I (fun y => (spinCDeterminant (g y) : ℂ)) x X) *
        (spinCMatrixRepresentation (g x) : SpinMatrix) =
      (spinCMatrixRepresentation (g x) : SpinMatrix) * spinCMatrix (rotationCoefficients T, a)
        := by
  let g' : E → CliffordSpinC4 := fun z => g ((extChartAt I x).symm z)
  have hg : g' ((extChartAt I x) x) = g x := by
    dsimp only [g']
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
  have h := spinCMatrix_connection_transition
    (g := g') (differentiableAt_in_base_chart hU) (differentiableAt_in_base_chart hR)
    (tangentSpaceCastModel I x X) hT a
  rw [mvfderiv_in_base_chart hU, mvfderiv_in_base_chart hR, mvfderiv_in_base_chart hδ]
  simpa only [spinCTangentLogDerivative, spinCDeterminantLogDerivative, hg] using h

end
end IndexTheory.Index.Spin4
