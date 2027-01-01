import Continuation.DeterminantCurvature.Tensor.Exterior.DifferentialForm
import Continuation.SignatureAlternatingSections.All
import Continuation.SignatureTwoFormCoordinates.ElementaryCovector
import Continuation.SignatureTwoFormCoordinates.ContinuousDualBasis

/-! Original bundle conversions, projection normalization and genuine smooth Hom consumers. -/

noncomputable section
open Bundle DifferentialGeometry
open scoped Manifold ContDiff

section Sections
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F E IB]

example {s : ℕ} [NeZero (s.factorial : 𝕜)] (α : AlternatingSection 𝕜 F IB E n s) :
    α.toMultilinearSection.alternatization = α :=
  MultilinearSection.alternatization_toMultilinearSection α

example {s : ℕ} [NeZero (s.factorial : 𝕜)] (A : MultilinearSection 𝕜 F IB E n s) :
    A.alternatization.toMultilinearSection.alternatization = A.alternatization :=
  MultilinearSection.alternatization_toMultilinearSection _

example {s : ℕ} (α : AlternatingSection 𝕜 F IB E n s) :
    ContMDiff IB (IB.prod 𝓘(𝕜, ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)) n
      (fun x => TotalSpace.mk' (ContinuousMultilinearMap 𝕜 (fun _ : Fin s => F) 𝕜)
        x (α.toMultilinearSection x)) :=
  α.toMultilinearSection.contMDiff

example {s : ℕ} (A : MultilinearSection 𝕜 F IB E n s) :
    ContMDiff IB (IB.prod 𝓘(𝕜, F [⋀^Fin s]→L[𝕜] 𝕜)) n
      (fun x => TotalSpace.mk' (F [⋀^Fin s]→L[𝕜] 𝕜) x (A.alternatization x)) :=
  A.alternatization.contMDiff
end Sections

private def basis : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
private def area : (Fin 2 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.elementaryCovector basis.cDualBasis id

private theorem area_basis : area basis = 1 := by
  rw [area, ContinuousAlternatingMap.elementaryCovector_apply]
  simp only [id_eq, Module.Basis.cDualBasis_apply_self]
  change (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1
  exact Matrix.det_one

example : ContinuousMultilinearMap.normalizedAlternatizationCLM
    area.toContinuousMultilinearMap basis = 1 := by
  rw [ContinuousMultilinearMap.normalizedAlternatizationCLM_apply_toContinuousMultilinearMap]
  exact area_basis

example : ContinuousMultilinearMap.alternatizationCLM
    area.toContinuousMultilinearMap basis = 2 := by
  rw [ContinuousMultilinearMap.alternatizationCLM_apply,
    ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap]
  simp [area_basis]

example : ContinuousMultilinearMap.normalizedAlternatizationCLM
    (ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (3 : ℝ)).toContinuousMultilinearMap
      Fin.elim0 = 3 := by
  rw [ContinuousMultilinearMap.normalizedAlternatizationCLM_apply_toContinuousMultilinearMap]
  rfl

section Hom
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

example (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (f x • ContinuousLinearMap.id ℝ (V x))) := by
  apply Geometry.Connection.Realization.contMDiff_clm_section_of_pointwise
  intro Y
  exact hf.smul_section Y.contMDiff
end Hom
