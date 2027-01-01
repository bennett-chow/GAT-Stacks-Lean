import IndexTheory.Index.ComplexLocalThomClass
import IndexTheory.Index.CompactVaryingKernelStabilization
import IndexTheory.Index.UniversalCircle4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.PhaseKernelStabilization
open Set Topology
open scoped ContDiff
section Kernel
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual kernel transport when both source and equation target have genuine
bounded symmetries. The source and every inherited kernel norm are retained. -/
def kernelTransport (A₀ A₁ : X →L[ℝ] F) (e : X ≃L[ℝ] X) (f : F ≃L[ℝ] F)
    (h : A₁.comp e.toContinuousLinearMap = f.toContinuousLinearMap.comp A₀) :
    A₀.ker ≃L[ℝ] A₁.ker :=
  ContinuousLinearEquiv.equivOfInverse
    ((e.toContinuousLinearMap.comp A₀.ker.subtypeL).codRestrict A₁.ker (by
      intro x
      have he := congrArg (fun T : X →L[ℝ] F => T x.val) h
      change A₁ (e x.val) = 0
      change A₁ (e x.val) = f (A₀ x.val) at he
      have hk : A₀ x.val = 0 := x.property
      rw [he,hk,map_zero]))
    ((e.symm.toContinuousLinearMap.comp A₁.ker.subtypeL).codRestrict A₀.ker (by
      intro x
      have he := congrArg (fun T : X →L[ℝ] F => T (e.symm x.val)) h
      change A₁ (e (e.symm x.val)) = f (A₀ (e.symm x.val)) at he
      have hk : A₁ x.val = 0 := x.property
      rw [e.apply_symm_apply,hk] at he
      apply f.injective
      rw [map_zero]
      exact he.symm))
    (by intro x; apply Subtype.ext; exact e.symm_apply_apply x.val)
    (by intro x; apply Subtype.ext; exact e.apply_symm_apply x.val)

theorem kernelTransport_apply (A₀ A₁ : X →L[ℝ] F) (e : X ≃L[ℝ] X) (f : F ≃L[ℝ] F)
    (h : A₁.comp e.toContinuousLinearMap = f.toContinuousLinearMap.comp A₀) (x : A₀.ker) :
    (kernelTransport A₀ A₁ e f h x).val = e x.val := rfl
end Kernel

section Phase
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Genuine complex scalar multiplication by a unit phase. -/
def phaseEquiv (z : Circle) : E ≃L[ℂ] E :=
  ContinuousLinearEquiv.equivOfInverse
    ((z : ℂ) • ContinuousLinearMap.id ℂ E)
    (((z⁻¹ : Circle) : ℂ) • ContinuousLinearMap.id ℂ E)
    (by intro x; simp [smul_smul,Circle.coe_inv,Circle.coe_ne_zero])
    (by intro x; simp [smul_smul,Circle.coe_inv,Circle.coe_ne_zero])

/-- The derivative of the actual affine physical-spinor action. -/
def shiftLinear (z : Circle) : (P × E) ≃L[ℝ] (P × E) :=
  (ContinuousLinearEquiv.refl ℝ P).prodCongr ((phaseEquiv (E := E) z).restrictScalars ℝ)

theorem hasFDerivAt_shift (u : E) (z : Circle) (x : P × E) :
    HasFDerivAt (UniversalCircle4.shiftCircle u z) (shiftLinear (P := P) z).toContinuousLinearMap x := by
  have he : UniversalCircle4.shiftCircle (P := P) u z =
      fun y => shiftLinear (P := P) z y + (0,(z : ℂ) • u-u) := by
    funext y
    apply Prod.ext
    · simp [UniversalCircle4.shiftCircle,shiftLinear]
    · change (z : ℂ) • (u+y.2)-u = (z : ℂ) • y.2 + ((z : ℂ) • u-u)
      rw [smul_add]
      abel
  rw [he]
  exact (shiftLinear (P := P) (E := E) z).toContinuousLinearMap.hasFDerivAt.add_const _

/-- Differentiate the WHOLE actual equivariance identity, retaining its
actual source phase and complex target phase maps. -/
theorem derivative_equivariant (G : P × E → F) (u : E)
    (hG : ContDiff ℝ ∞ G)
    (heq : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (z : Circle) (x : P × E) :
    (fderiv ℝ G (UniversalCircle4.shiftCircle u z x)).comp
      (shiftLinear (P := P) z).toContinuousLinearMap =
      ((phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp (fderiv ℝ G x) := by
  have hf := hG.differentiable (by simp)
  have h₁ := (hf (UniversalCircle4.shiftCircle u z x)).hasFDerivAt.comp x (hasFDerivAt_shift u z x)
  have h₂ := ((phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp x
    (hf x).hasFDerivAt
  have he : G ∘ UniversalCircle4.shiftCircle u z =
      ((phaseEquiv (E := F) z).restrictScalars ℝ) ∘ G := funext (heq z)
  rw [he] at h₁
  exact h₁.unique h₂

/-- Actual curvature invariance gives identity action on its original target. -/
theorem derivative_invariant (f : P × E → Z) (u : E)
    (hf : ContDiff ℝ ∞ f)
    (hinv : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle u z x) = f x)
    (z : Circle) (x : P × E) :
    (fderiv ℝ f (UniversalCircle4.shiftCircle u z x)).comp
      (shiftLinear (P := P) z).toContinuousLinearMap = fderiv ℝ f x := by
  have hd := hf.differentiable (by simp)
  have h := (hd (UniversalCircle4.shiftCircle u z x)).hasFDerivAt.comp x (hasFDerivAt_shift u z x)
  have he : f ∘ UniversalCircle4.shiftCircle u z = f := funext (hinv z)
  rw [he] at h
  exact h.unique (hd x).hasFDerivAt

/-- Actual orbit transport of original universal derivative kernels. -/
def phaseKernelEquiv (G : P × E → F) (u : E) (hG : ContDiff ℝ ∞ G)
    (heq : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (z : Circle) (x : P × E) :
    (fderiv ℝ G x).ker ≃L[ℝ] (fderiv ℝ G (UniversalCircle4.shiftCircle u z x)).ker :=
  kernelTransport _ _ (shiftLinear z) ((phaseEquiv z).restrictScalars ℝ)
    (derivative_equivariant G u hG heq z x)

theorem restricted_intertwining (G : P × E → F) (f : P × E → Z) (u : E)
    (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f)
    (heq : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (hinv : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle u z x) = f x)
    (z : Circle) (x : P × E) :
    (LevelSetFredholmCriticalValues.restrictedDerivative G f (UniversalCircle4.shiftCircle u z x)).comp
      (phaseKernelEquiv G u hG heq z x).toContinuousLinearMap =
        LevelSetFredholmCriticalValues.restrictedDerivative G f x := by
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun A : P × E →L[ℝ] Z => A v.val) (derivative_invariant f u hf hinv z x)

/-- The entire genuine restricted curvature homotopy intertwines with the
same source phase map and identity target action, for every real time. -/
theorem homotopy_intertwining (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hG : ContDiff ℝ ∞ G) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (heq : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (hi₁ : ∀ (z : Circle) x, f₁ (UniversalCircle4.shiftCircle u z x) = f₁ x)
    (hi₂ : ∀ (z : Circle) x, f₂ (UniversalCircle4.shiftCircle u z x) = f₂ x)
    (z : Circle) (x : P × E) (t : ℝ) :
    (RestrictedCurvatureHomotopy.family G f₁ f₂ (UniversalCircle4.shiftCircle u z x) t).comp
      (phaseKernelEquiv G u hG heq z x).toContinuousLinearMap =
        RestrictedCurvatureHomotopy.family G f₁ f₂ x t := by
  unfold RestrictedCurvatureHomotopy.family
  rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,ContinuousLinearMap.sub_comp,
    restricted_intertwining G f₂ u hG h₂ heq hi₂,
    restricted_intertwining G f₁ u hG h₁ heq hi₁]

/-- A genuine augmentation inverse transports along the actual orbit while
its SAME original real curvature subspace W is unchanged. -/
theorem transport_inverse (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hG : ContDiff ℝ ∞ G) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (heq : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (hi₁ : ∀ (z : Circle) x, f₁ (UniversalCircle4.shiftCircle u z x) = f₁ x)
    (hi₂ : ∀ (z : Circle) x, f₂ (UniversalCircle4.shiftCircle u z x) = f₂ x)
    (z : Circle) (x : P × E) (t : ℝ) (W : Submodule ℝ Z)
    (R : Z →L[ℝ] (fderiv ℝ G x).ker × W)
    (hR : (CompactFredholmStabilization.augmented W
      (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).comp R = ContinuousLinearMap.id ℝ Z) :
    ∃ S : Z →L[ℝ] (fderiv ℝ G (UniversalCircle4.shiftCircle u z x)).ker × W,
      (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f₁ f₂ (UniversalCircle4.shiftCircle u z x) t)).comp S =
          ContinuousLinearMap.id ℝ Z :=
  ⟨CompactVaryingKernelStabilization.transportRightInverse (phaseKernelEquiv G u hG heq z x) W R,
    CompactVaryingKernelStabilization.comp_transportRightInverse _ _ (phaseKernelEquiv G u hG heq z x)
      (homotopy_intertwining G f₁ f₂ u hG h₁ h₂ heq hi₁ hi₂ z x t) W R hR⟩
/-- Exact original-kernel orbit transport and SAME-W inverse formulas.
The source phase and the real W coordinate are both explicit. -/
def Package (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E) : Prop :=
  ∀ (z : Circle) (x : P × E),
    ∃ e : (fderiv ℝ G x).ker ≃L[ℝ] (fderiv ℝ G (UniversalCircle4.shiftCircle u z x)).ker,
      (∀ v, (e v).val = shiftLinear (P := P) z v.val) ∧
      (∀ t : ℝ, (RestrictedCurvatureHomotopy.family G f₁ f₂
        (UniversalCircle4.shiftCircle u z x) t).comp e.toContinuousLinearMap =
          RestrictedCurvatureHomotopy.family G f₁ f₂ x t) ∧
      ∀ (t : ℝ) (W : Submodule ℝ Z) (R : Z →L[ℝ] (fderiv ℝ G x).ker × W),
        (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).comp R = ContinuousLinearMap.id ℝ Z →
        ∃ S : Z →L[ℝ] (fderiv ℝ G (UniversalCircle4.shiftCircle u z x)).ker × W,
          (CompactFredholmStabilization.augmented W
            (RestrictedCurvatureHomotopy.family G f₁ f₂ (UniversalCircle4.shiftCircle u z x) t)).comp S =
              ContinuousLinearMap.id ℝ Z ∧
          (∀ y, (S y).1.val = shiftLinear (P := P) z (R y).1.val) ∧
          (∀ y, (S y).2 = (R y).2)

theorem package (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hG : ContDiff ℝ ∞ G) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (heq : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (hi₁ : ∀ (z : Circle) x, f₁ (UniversalCircle4.shiftCircle u z x) = f₁ x)
    (hi₂ : ∀ (z : Circle) x, f₂ (UniversalCircle4.shiftCircle u z x) = f₂ x) :
    Package G f₁ f₂ u := by
  intro z x
  let e := phaseKernelEquiv G u hG heq z x
  refine ⟨e,fun _ => rfl,homotopy_intertwining G f₁ f₂ u hG h₁ h₂ heq hi₁ hi₂ z x,?_⟩
  intro t W R hR
  refine ⟨CompactVaryingKernelStabilization.transportRightInverse e W R,
    CompactVaryingKernelStabilization.comp_transportRightInverse _ _ e
      (homotopy_intertwining G f₁ f₂ u hG h₁ h₂ heq hi₁ hi₂ z x t) W R hR,
    fun _ => rfl,fun _ => rfl⟩
end Phase
end IndexTheory.Index.PhaseKernelStabilization
#lint- only unusedArguments simpNF synTaut
