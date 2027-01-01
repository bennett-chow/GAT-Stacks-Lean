import IndexTheory.Index.FixedRetainedBoundaryCompatibility
import IndexTheory.Index.RadiusPreservingDerivative

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ActualBoundaryNormalDerivative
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

/-- Actual quotient boundary overlap extensions preserve the literal last
radius on the whole ambient domain. Their normal derivative is exactly one,
and their full determinant equals the tangential determinant. This compares
orientations but does not assume or construct a global orientation. -/
theorem actual_normal_determinant (C : Data f ℓ P c S D₁) (D : Data f m P c S D₂)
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
    let t' := FixedFiniteDimensionalModel.conjugate (FixedBoundaryModel.ambientCoordinates cC)
      (FixedBoundaryModel.ambientCoordinates cD) (ambientTransition C D hf hP)
    ∀ p ∈ t'.source,
      (∀ v, (fderiv ℝ t' p v).2=v.2) ∧
      (fderiv ℝ t' p).toLinearMap.det=
        (RadiusPreservingDerivative.tangent (fderiv ℝ t' p)).toLinearMap.det ∧
      (fderiv ℝ t' p (0,1)).2=1 := by
  dsimp only
  have h := FixedRetainedBoundaryCompatibility.actual_fixed_extensions
    C D hf hP hS act ha qC qD hC hD n cC cD
  let t := FixedFiniteDimensionalModel.conjugate (FixedBoundaryModel.ambientCoordinates cC)
    (FixedBoundaryModel.ambientCoordinates cD) (ambientTransition C D hf hP)
  intro p hp
  have hd : DifferentiableAt ℝ t p :=
    (h.1.differentiableOn (by simp) p hp).differentiableAt (t.open_source.mem_nhds hp)
  have hr : ∀ y, (t y).2=y.2 := h.2.2.2.2.2.1
  have hnormal := RadiusPreservingDerivative.snd_fderiv t p hd hr
  exact ⟨hnormal,RadiusPreservingDerivative.determinant_fderiv_eq_tangent t p hd hr,
    hnormal (0,1)⟩
end IndexTheory.Index.ActualBoundaryNormalDerivative
#lint- only unusedArguments simpNF synTaut
