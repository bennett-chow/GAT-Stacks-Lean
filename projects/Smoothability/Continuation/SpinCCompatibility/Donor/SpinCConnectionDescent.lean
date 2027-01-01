import Continuation.SpinCCompatibility.Donor.SpinCManifoldTransition
import Continuation.SpinCCompatibility.Donor.SpinCTangentRegularity
import Continuation.SpinCCompatibility.Donor.NativeChiralRestriction4
import Continuation.SpinCCompatibility.Donor.NativeDiracLinearity
import Continuation.SpinCCompatibility.Donor.NativeConnectionLocalFormula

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

private theorem affineMatrix_mem_chirality_eigenspace (A : SpinMatrix)
    (hA : chirality * A = A * chirality) (eigenvalue : ℂ) {ψ : SpinorFiber}
    (hψ : ψ ∈ fiberChirality.eigenspace eigenvalue) :
    A.toEuclideanLin ψ ∈ fiberChirality.eigenspace eigenvalue := by
  rw [Module.End.mem_eigenspace_iff] at hψ ⊢
  have h := congrArg (fun B : SpinMatrix => B.toEuclideanLin ψ) hA
  simp only [Matrix.toLpLin_mul_same] at h
  change fiberChirality (A.toEuclideanLin ψ) = A.toEuclideanLin (fiberChirality ψ) at h
  rw [h, hψ, map_smul]

private theorem affinePositiveActionMatrixCLM_coe (A : SpinMatrix)
    (hA : chirality * A = A * chirality) (ψ : positiveSpinors) :
    (positiveActionMatrixCLM A ψ : SpinorFiber) = A.toEuclideanLin ψ := by
  let z : positiveSpinors := ⟨A.toEuclideanLin ψ,
    affineMatrix_mem_chirality_eigenspace A hA 1 ψ.property⟩
  exact congrArg Subtype.val (positiveSpinorEquiv.apply_symm_apply z)

private theorem affineNegativeActionMatrixCLM_coe (A : SpinMatrix)
    (hA : chirality * A = A * chirality) (ψ : negativeSpinors) :
    (negativeActionMatrixCLM A ψ : SpinorFiber) = A.toEuclideanLin ψ := by
  let z : negativeSpinors := ⟨A.toEuclideanLin ψ,
    affineMatrix_mem_chirality_eigenspace A hA (-1) ψ.property⟩
  exact congrArg Subtype.val (negativeSpinorEquiv.apply_symm_apply z)

private def affinePositiveRealExtract : SpinMatrix →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors)
  :=
  (ContinuousLinearMap.restrictScalarsL ℂ positiveSpinors positiveSpinors ℝ ℝ).comp
    positiveActionMatrixCLM

private def affineNegativeRealExtract : SpinMatrix →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors)
  :=
  (ContinuousLinearMap.restrictScalarsL ℂ negativeSpinors negativeSpinors ℝ ℝ).comp
    negativeActionMatrixCLM

private theorem affinePositiveRealExtract_mul (A B : SpinMatrix)
    (hB : chirality * B = B * chirality) :
    affinePositiveRealExtract (A * B) = (affinePositiveRealExtract A).comp
      (affinePositiveRealExtract B) := by
  apply ContinuousLinearMap.ext
  intro ψ
  change positiveSpinorEquiv (positiveProjection ((A * B).toEuclideanLin ψ)) =
    positiveSpinorEquiv (positiveProjection (A.toEuclideanLin
      (positiveActionMatrixCLM B ψ : SpinorFiber)))
  rw [affinePositiveActionMatrixCLM_coe B hB, Matrix.toLpLin_mul_same]
  rfl

private theorem affineNegativeRealExtract_mul (A B : SpinMatrix)
    (hB : chirality * B = B * chirality) :
    affineNegativeRealExtract (A * B) = (affineNegativeRealExtract A).comp
      (affineNegativeRealExtract B) := by
  apply ContinuousLinearMap.ext
  intro ψ
  change negativeSpinorEquiv (negativeProjection ((A * B).toEuclideanLin ψ)) =
    negativeSpinorEquiv (negativeProjection (A.toEuclideanLin
      (negativeActionMatrixCLM B ψ : SpinorFiber)))
  rw [affineNegativeActionMatrixCLM_coe B hB, Matrix.toLpLin_mul_same]
  rfl

private theorem affineMvfderiv_clm_comp_apply
    {W Q : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : W →L[ℝ] Q) {f : M → W} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, W) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => L (f y)) x X = L (mvfderiv I f x X) := by
  have h := (mdifferentiableAt_const (c := L)).mvfderiv_clm_apply hf
  rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
  exact congrArg (fun D => D X) h

namespace SpinCConnectionForms4
variable {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
variable [I.Boundaryless]

set_option backward.isDefEq.respectTransparency false in
theorem matrixForm_overlap (i j : ι) (x : M) (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    (X : TangentSpace I x) :
    mvfderiv I (fun y => (spinCMatrixRepresentation (C.transition i j y) : SpinMatrix)) x X +
      A.matrixForm j x X * (spinCMatrixRepresentation (C.transition i j x) : SpinMatrix) =
      (spinCMatrixRepresentation (C.transition i j x) : SpinMatrix) * A.matrixForm i x X := by
  have hnhds := ((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx
  have hU := ((C.contMDiffOn_matrix i j).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hR := ((C.contMDiffOn_tangentAction i j).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hδ := ((C.contMDiffOn_determinant i j).contMDiffAt hnhds).mdifferentiableAt (by simp)
  change _ + spinCMatrix (rotationCoefficients (A.tangentForm j x X), A.determinantForm j x X) *
    _ = _
  rw [A.tangent_overlap i j x hx X, A.determinant_overlap i j x hx X]
  exact spinCMatrix_connection_transition_mvfderiv hU hR hδ X (A.tangent_skew i x hx.1 X)
    (A.determinantForm i x X)

private theorem affinePositiveRealExtract_transition (g : CliffordSpinC4) :
    affinePositiveRealExtract (spinCMatrixRepresentation g) =
      (spinCPositiveEquiv g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ := by
  change (positiveActionMatrixCLM (spinCMatrixRepresentation g)).restrictScalars ℝ = _
  rw [positiveActionMatrixCLM_spinC]

private theorem affineNegativeRealExtract_transition (g : CliffordSpinC4) :
    affineNegativeRealExtract (spinCMatrixRepresentation g) =
      (spinCNegativeEquiv g).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ := by
  change (negativeActionMatrixCLM (spinCMatrixRepresentation g)).restrictScalars ℝ = _
  rw [negativeActionMatrixCLM_spinC]

set_option backward.isDefEq.respectTransparency false in
theorem positiveForm_overlap (i j : ι) (x : M) (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    (X : TangentSpace I x) :
    mvfderiv I (C.positiveRealCore.coordChange i j) x X +
      (A.positiveForm j x X).comp (C.positiveRealCore.coordChange i j x) =
      (C.positiveRealCore.coordChange i j x).comp (A.positiveForm i x X) := by
  have hU := ((C.contMDiffOn_matrix i j).contMDiffAt
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt (by simp)
  have hB : chirality * A.matrixForm i x X = A.matrixForm i x X * chirality :=
    spinCMatrix_chirality _
  have h := congrArg affinePositiveRealExtract (A.matrixForm_overlap i j x hx X)
  rw [map_add, affinePositiveRealExtract_mul _ _ (spinCMatrixRepresentation_chirality _),
    affinePositiveRealExtract_mul _ _ hB] at h
  rw [← affineMvfderiv_clm_comp_apply affinePositiveRealExtract hU X] at h
  have htr : C.positiveRealCore.coordChange i j = fun y =>
      (spinCPositiveEquiv (C.transition i j
        y)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ := rfl
  have hform (k : ι) : A.positiveForm k x X =
      affinePositiveRealExtract (A.matrixForm k x X) := rfl
  rw [htr, hform, hform]
  simpa only [affinePositiveRealExtract_transition] using h

set_option backward.isDefEq.respectTransparency false in
theorem negativeForm_overlap (i j : ι) (x : M) (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    (X : TangentSpace I x) :
    mvfderiv I (C.negativeRealCore.coordChange i j) x X +
      (A.negativeForm j x X).comp (C.negativeRealCore.coordChange i j x) =
      (C.negativeRealCore.coordChange i j x).comp (A.negativeForm i x X) := by
  have hU := ((C.contMDiffOn_matrix i j).contMDiffAt
    (((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt (by simp)
  have hB : chirality * A.matrixForm i x X = A.matrixForm i x X * chirality :=
    spinCMatrix_chirality _
  have h := congrArg affineNegativeRealExtract (A.matrixForm_overlap i j x hx X)
  rw [map_add, affineNegativeRealExtract_mul _ _ (spinCMatrixRepresentation_chirality _),
    affineNegativeRealExtract_mul _ _ hB] at h
  rw [← affineMvfderiv_clm_comp_apply affineNegativeRealExtract hU X] at h
  have htr : C.negativeRealCore.coordChange i j = fun y =>
      (spinCNegativeEquiv (C.transition i j
        y)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ := rfl
  have hform (k : ι) : A.negativeForm k x X =
      affineNegativeRealExtract (A.matrixForm k x X) := rfl
  rw [htr, hform, hform]
  simpa only [affineNegativeRealExtract_transition] using h

theorem positiveCovariantDerivative_localFormula
    {s : ∀ x, C.positiveCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x)
    (i : ι) (hx : x ∈ C.baseSet i) (X : TangentSpace I x) :
    (C.positiveCore.localTriv i ⟨x, A.positiveCovariantDerivative s x X⟩).2 =
      mvfderiv I (coreChartCoordinates C.positiveRealCore i s) x X +
        A.positiveForm i x X (coreChartCoordinates C.positiveRealCore i s x) :=
  coreChartCovariantDerivative_localFormula C.positiveRealCore A.positiveForm
    A.positiveForm_overlap hs i hx X

theorem negativeCovariantDerivative_localFormula
    {s : ∀ x, C.negativeCore.Fiber x} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x)
    (i : ι) (hx : x ∈ C.baseSet i) (X : TangentSpace I x) :
    (C.negativeCore.localTriv i ⟨x, A.negativeCovariantDerivative s x X⟩).2 =
      mvfderiv I (coreChartCoordinates C.negativeRealCore i s) x X +
        A.negativeForm i x X (coreChartCoordinates C.negativeRealCore i s x) :=
  coreChartCovariantDerivative_localFormula C.negativeRealCore A.negativeForm
    A.negativeForm_overlap hs i hx X

end SpinCConnectionForms4

end
end IndexTheory.Index.Spin4
