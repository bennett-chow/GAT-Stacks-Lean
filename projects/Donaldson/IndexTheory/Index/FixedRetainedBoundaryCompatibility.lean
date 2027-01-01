import IndexTheory.Index.FixedBoundaryCompatibility

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.FixedRetainedBoundaryCompatibility
open Set Topology
open scoped ContDiff
open RadiusBoundaryChartData RetainedBoundaryCompatibility
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {f : A × E → F} {ℓ m : E →L[ℂ] ℂ} {P : (A × E) →L[ℝ] K} {c : ℝ}
  {S : Set (A × E)} {D₁ D₂ : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}

/-- The actual retained quotient boundary charts have smooth complete overlap
extensions in ONE common Euclidean tangential model. The two bounded linear
kernel identifications are explicit outputs of the finite-index construction;
no equal norms, numerical index formula or quotient manifold is assumed. -/
theorem actual_fixed_extensions (C : Data f ℓ P c S D₁) (D : Data f m P c S D₂)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (act : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (qC : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (RetainedRadiusHalfspace.Halfspace D₁))
    (qD : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (RetainedRadiusHalfspace.Halfspace D₂))
    (hC : C.Spec act qC) (hD : D.Spec act qD) (n : ℕ)
    (cC : D₁.ker ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (cD : D₂.ker ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    let qC' := FixedBoundaryModel.transportChart cC qC
    let qD' := FixedBoundaryModel.transportChart cD qD
    let t' := FixedFiniteDimensionalModel.conjugate (FixedBoundaryModel.ambientCoordinates cC)
      (FixedBoundaryModel.ambientCoordinates cD) (ambientTransition C D hf hP)
    ContDiffOn ℝ ∞ t' t'.source ∧ ContDiffOn ℝ ∞ t'.symm t'.target ∧
      (qC'.symm.trans qD').source=Subtype.val ⁻¹' t'.source ∧
      (∀ p ∈ (qC'.symm.trans qD').source, ((qC'.symm.trans qD') p).val=t' p.val) ∧
      (∀ q ∈ (qD'.symm.trans qC').source, ((qD'.symm.trans qC') q).val=t'.symm q.val) ∧
      (∀ p, (t' p).2=p.2) ∧ (∀ q, (t'.symm q).2=q.2) := by
  have h := smooth_ambient_extension C D hf hP hS act ha qC qD hC hD
  exact FixedBoundaryCompatibility.transport_extensions cC cD qC qD (ambientTransition C D hf hP)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

end IndexTheory.Index.FixedRetainedBoundaryCompatibility
set_option pp.proofs true in
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @IndexTheory.Index.FixedRetainedBoundaryCompatibility.actual_fixed_extensions
#print axioms IndexTheory.Index.FixedRetainedBoundaryCompatibility.actual_fixed_extensions
#lint- only unusedArguments simpNF synTaut
