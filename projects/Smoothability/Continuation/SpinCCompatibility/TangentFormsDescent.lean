import Continuation.SpinCCompatibility.TangentFormsCompatibility

/-! # Proved affine transition laws for the actual SpinC connection -/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "RMat" => Matrix (Fin 4) (Fin 4) ℝ

section Chain
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The vector-valued manifold derivative commutes with a fixed continuous linear map. -/
theorem mvfderiv_clm_comp (L : F →L[ℝ] G) (f : M → F) (x : M)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (v : TangentSpace I x) :
    mvfderiv I (fun y => L (f y)) x v = L (mvfderiv I f x v) := by
  have h := TauCeti.mvfderiv_comp_apply_of_differentiableAt L.differentiableAt hf v
  rw [ContinuousLinearMap.fderiv] at h
  exact h
end Chain

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

set_option backward.isDefEq.respectTransparency false in
/-- The transition derivative is computed from the actual cross-frame matrix. -/
theorem tangentTransition_derivative (a b x : M) (hx : x ∈ c.cover a ⊓ c.cover b)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => Spin4.spinCTangentCLM ((spinCCocycle c).transition a b y)) x v =
      tangentMatrix (mvfderiv I (c.frameChangeMatrix a b) x v) := by
  have he : (fun y => Spin4.spinCTangentCLM ((spinCCocycle c).transition a b y))
      =ᶠ[𝓝 x] (fun y => tangentMatrix (c.frameChangeMatrix a b y)) :=
    Filter.eventuallyEq_of_mem ((c.cover a ⊓ c.cover b).isOpen.mem_nhds hx)
      (fun y hy => tangentTransition_eq c a b y hy)
  have hcomp : HasMFDerivAt I 𝓘(ℝ, V →L[ℝ] V)
      (fun y => tangentMatrix (c.frameChangeMatrix a b y)) x
      (tangentMatrix.toContinuousLinearMap.comp (mvfderiv I (c.frameChangeMatrix a b) x)) :=
    HasMFDerivAt.comp (x := x) (f := c.frameChangeMatrix a b)
      (g := tangentMatrix.toContinuousLinearMap) (g' := tangentMatrix.toContinuousLinearMap)
      tangentMatrix.toContinuousLinearMap.hasMFDerivAt
      (mdifferentiableAt_frameChange c a b x hx).hasMFDerivAt
  rw [mvfderiv_apply_eq_mfderiv_apply, (hcomp.congr_of_eventuallyEq he).mfderiv]
  rfl

/-- Entry extraction commutes with the actual transition derivative. -/
theorem frameChange_derivative_entry (a b x : M) (hx : x ∈ c.cover a ⊓ c.cover b)
    (v : TangentSpace I x) (i j : Fin 4) :
    (mvfderiv I (c.frameChangeMatrix a b) x v) i j =
      mvfderiv I (fun y => c.frameChangeMatrix a b y i j) x v := by
  let L : RMat →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.proj j : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).comp
        (LinearMap.proj i : RMat →ₗ[ℝ] (Fin 4 → ℝ)))
  exact (mvfderiv_clm_comp L _ x (mdifferentiableAt_frameChange c a b x hx) v).symm

/-- The existing entrywise Levi-Civita gauge law gives the full operator identity. -/
theorem tangentForm_transition_derivative (a b x : M)
    (hx : x ∈ c.cover a ⊓ c.cover b) (v : TangentSpace I x) :
    mvfderiv I (fun y => Spin4.spinCTangentCLM ((spinCCocycle c).transition a b y)) x v +
        (tangentForm c b x v).comp
          (Spin4.spinCTangentCLM ((spinCCocycle c).transition a b x)) =
      (Spin4.spinCTangentCLM ((spinCCocycle c).transition a b x)).comp
        (tangentForm c a x v) := by
  rw [tangentTransition_derivative c a b x hx, tangentTransition_eq c a b x hx,
    tangentForm_apply, tangentForm_apply, ← tangentMatrix_comp, ← tangentMatrix_comp,
    ← map_add]
  congr 1
  ext i j
  rw [Matrix.add_apply, frameChange_derivative_entry c a b x hx]
  exact c.frameConnectionMatrix_gauge a b x hx.1 hx.2 v i j

/-- The genuine tangent representation and its inverse cancel on the actual tangent model. -/
theorem spinCTangentCLM_mul_inv (g : Spin4.CliffordSpinC4) :
    Spin4.spinCTangentCLM g * Spin4.spinCTangentCLM g⁻¹ = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change Spin4.spinCTangentIsometry g (Spin4.spinCTangentIsometry g⁻¹ v) = v
  rw [map_inv]
  exact (Spin4.spinCTangentIsometry g).apply_symm_apply v

/-- Full Cartan overlap law, proved for the original Levi-Civita tangent form. -/
theorem tangentForm_overlap (a b x : M) (hx : x ∈ c.cover a ⊓ c.cover b)
    (v : TangentSpace I x) :
    tangentForm c b x v =
      Spin4.spinCTangentConjugate ((spinCCocycle c).transition a b x)
        (tangentForm c a x v) -
      (mvfderiv I (fun y => Spin4.spinCTangentCLM ((spinCCocycle c).transition a b y)) x v).comp
         (Spin4.spinCTangentCLM ((spinCCocycle c).transition a b x)⁻¹) := by
  let R := Spin4.spinCTangentCLM ((spinCCocycle c).transition a b x)
  let R' := Spin4.spinCTangentCLM ((spinCCocycle c).transition a b x)⁻¹
  let D := mvfderiv I
    (fun y => Spin4.spinCTangentCLM ((spinCCocycle c).transition a b y)) x v
  have h : D + tangentForm c b x v * R = R * tangentForm c a x v :=
    tangentForm_transition_derivative c a b x hx v
  have hi : R * R' = 1 := spinCTangentCLM_mul_inv _
  have h' := congrArg (fun T : V →L[ℝ] V => T * R') h
  rw [add_mul, mul_assoc, hi, mul_one, mul_assoc] at h'
  change tangentForm c b x v = R * (tangentForm c a x v * R') - D * R'
  exact eq_sub_of_add_eq (by simpa only [add_comm] using h')

/-- The complete genuine donor connection data, derived from the original Levi-Civita
connection and the canonical trivial determinant connection. -/
def spinCConnectionForms : Spin4.SpinCConnectionForms4 (spinCCocycle c) where
  tangentForm := tangentForm c
  determinantForm := fun _ _ => 0
  tangent_skew := tangentForm_skew c
  determinant_imaginary := by intros; simp
  tangent_overlap := tangentForm_overlap c
  determinant_overlap := by
    intro a b x _ v
    have he : (fun y => (Spin4.spinCDeterminant ((spinCCocycle c).transition a b y) : ℂ)) =
        fun _ : M => (1 : ℂ) := by
      funext y
      rw [spinCCocycle_determinant]
      rfl
    rw [he]
    simp [mvfderiv]

/-- The assembled geometric connection has exactly the original canonical spin coefficient. -/
theorem spinCConnectionForms_matrixForm (a x : M) (v : TangentSpace I x) :
    (spinCConnectionForms c).matrixForm a x v = Spin4.spinCMatrix
      ((fun p => c.frameConnectionMatrix a x v
        (TwoFormRepresentation4.pairFirst p) (TwoFormRepresentation4.pairSecond p)), 0) := by
  change Spin4.spinCMatrix (Spin4.rotationCoefficients (tangentForm c a x v), 0) = _
  rw [tangentForm_apply]
  have h := realEndMatrix_tangentMatrix (c.frameConnectionMatrix a x v)
  congr 2
  funext p
  exact congrFun (congrFun h (TwoFormRepresentation4.pairFirst p))
    (TwoFormRepresentation4.pairSecond p)

end Smoothability.SpinSpinCCompatibility
