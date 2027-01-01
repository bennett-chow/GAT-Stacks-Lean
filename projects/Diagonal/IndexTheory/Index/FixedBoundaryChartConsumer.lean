import IndexTheory.Index.SameGraphHalfspaceConsumer
import IndexTheory.Index.RadiusPhaseKernelDimension
import IndexTheory.Index.FixedBoundaryModel

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.FixedBoundaryChartConsumer
open Set Metric Topology
open SplitSubmersionLevelSet EquivariantRadiusPhaseChart EquivariantRadialRegularity
open RetainedRadiusLocalization RegularPhaseSlice
open scoped ContDiff
variable {A E F K H : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The exact same-graph boundary contract gives a chart in the common finite
halfspace model. This consumes the actual triple right inverse and retains the
original quotient, source, recovery ball and signed radius. The phase-kernel
index identity and finite dimension remain explicit until the genuine SW
translation comparison supplies them. No smooth boundary atlas is asserted. -/
theorem exists_fixed_boundary_chart
    (f : A × E → F) (P : (A × E) →L[ℝ] K) (δ r : ℝ)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (x : A × E) (ℓ : E →L[ℂ] ℂ)
    (hc : SameGraphHalfspaceConsumer.HasExactBoundaryChart f P δ r hf hP x ℓ)
    (eK : K ≃ₗᵢ[ℝ] H) (hfd : DifferentiableAt ℝ f x)
    [FiniteDimensional ℝ ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker]
    (k : ℤ) (hk : (Module.finrank ℝ ((fderiv ℝ f x).prod (phaseFunctional ℓ)).ker : ℤ)=2*k-1) :
    let D := fderiv ℝ (radiusPhaseEquation f ℓ P (r^2)) x
    let S := retainedSet f P δ r
    let hS := retainedSet_invariant f P δ r hf hP
    let act := RetainedPhysicalQuotient.physicalAction S (0:E) hS
    1≤k ∧ ∃ xS : S, xS.val=x ∧
    ∃ B : ((F × ℝ) × ℝ) →L[ℝ] A × E,
    ∃ hB : D.comp B=ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ),
    ∃ e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)),
      (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=
        coordinateMap D B hB (radiusPhaseEquation f ℓ P (r^2)) ∧
      x ∈ e.source ∧ x ∈ ball 0 δ ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    ∃ c : D.ker ≃L[ℝ] EuclideanSpace ℝ (Fin (2*k-2).toNat),
    ∃ qc : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (FixedBoundaryModel.Halfspace (EuclideanSpace ℝ (Fin (2*k-2).toNat))),
      qc.source=@Quotient.mk S (@MulAction.orbitRel Circle S _ act) ''
        {y : S | y.val ∈ e.source ∩ ball 0 δ ∧ y.val.2 ∈ CirclePhaseSlice.sliceSet ℓ} ∧
      qc.target=(FixedBoundaryModel.halfspaceCoordinates c).symm ⁻¹'
        RetainedRadiusHalfspace.parameterDomain (recoveryChart e δ) ∧
      @Quotient.mk S (@MulAction.orbitRel Circle S _ act) xS ∈ qc.source ∧
      (qc (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) xS)).val=
        (c (kernelProjection D B hB x),0) := by
  dsimp only
  obtain ⟨xS,hxS,B,hB,e,he,hx,hxδ,hei,qc,hsource,htarget,hcenter,hcoord⟩ := hc
  obtain ⟨⟨c⟩,hkpos⟩ := RadiusPhaseKernelDimension.exists_actual_kernel_coordinates
    ℓ P eK (r^2) x hfd B hB k hk
  refine ⟨hkpos,xS,hxS,B,hB,e,he,hx,hxδ,hei,c,
    FixedBoundaryModel.transportChart c qc,hsource,?_,hcenter,?_⟩
  · rw [FixedBoundaryModel.transportChart_target,htarget]
  · exact FixedBoundaryModel.transportChart_boundary_center c qc _ _ hcoord

end IndexTheory.Index.FixedBoundaryChartConsumer
set_option pp.proofs true in
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @IndexTheory.Index.FixedBoundaryChartConsumer.exists_fixed_boundary_chart
#print axioms IndexTheory.Index.FixedBoundaryChartConsumer.exists_fixed_boundary_chart
#lint- only unusedArguments simpNF synTaut
