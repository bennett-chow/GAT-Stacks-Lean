import IndexTheory.Index.PhysicalNormalizationTransport
import IndexTheory.Index.OrbitPhaseTransport
import Mathlib.Tactic.Linter

/-! Differentiate the actual translated Circle-equivariant equation and
its original orbit. These identities bind physical normalization to the
previously proved orientation transport between literal derivative kernels. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.PhysicalEquivariantDerivative
open Set Topology
open RegularPhaseSlice PhysicalPhaseTransition CirclePhaseSlice
open PhysicalNormalizationDerivative PhysicalNormalizationTransport

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem rotation_orbit (u : E) (z : Circle) (x : P × E) :
    rotation z (orbitVector (x.1,u+x.2)) =
      orbitVector ((UniversalCircle4.shiftCircle u z x).1,
        u+(UniversalCircle4.shiftCircle u z x).2) := by
  apply Prod.ext
  · rfl
  · change (z : ℂ) • (Complex.I • (u+x.2)) =
      Complex.I • (u+(UniversalCircle4.shiftCircle u z x).2)
    rw [shifted_physical]
    exact smul_comm _ _ _

theorem derivative_intertwines
    (f : P × E → F) (hf : Differentiable ℝ f) (u : E)
    (U : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) (y : P × E), f (UniversalCircle4.shiftCircle u z y) = U z (f y))
    (z : Circle) (x v : P × E) :
    fderiv ℝ f (UniversalCircle4.shiftCircle u z x) (rotation z v) =
      U z (fderiv ℝ f x v) := by
  have hl := (hf (UniversalCircle4.shiftCircle u z x)).hasFDerivAt.comp x
    (hasFDerivAt_shift u z x)
  have hr := (U z).toContinuousLinearEquiv.hasFDerivAt.comp x (hf x).hasFDerivAt
  have he : f ∘ UniversalCircle4.shiftCircle u z = (U z) ∘ f := by
    funext y
    exact heq z y
  rw [he] at hl
  exact congrArg (fun C : (P × E) →L[ℝ] F => C v) (hl.unique hr)

theorem orbit_tangent
    (f : P × E → F) (u : E) {x : P × E}
    (hf : DifferentiableAt ℝ f x) (hx : f x = 0)
    (U : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) (y : P × E), f (UniversalCircle4.shiftCircle u z y) = U z (f y)) :
    fderiv ℝ f x (orbitVector (x.1,u+x.2)) = 0 := by
  have hc : UniversalCircle4.shiftCircle u (Circle.exp (0 : ℝ)) x = x := by
    simp [UniversalCircle4.shiftCircle]
  have hfd : HasFDerivAt f (fderiv ℝ f x)
      (UniversalCircle4.shiftCircle u (Circle.exp (0 : ℝ)) x) := hc.symm ▸ hf.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 (hasDerivAt_shift u x)
  have he : (fun t : ℝ => f (UniversalCircle4.shiftCircle u (Circle.exp t) x)) =
      fun _ => (0 : F) := by
    funext t
    rw [heq,hx,map_zero]
  change HasDerivAt (fun t : ℝ => f (UniversalCircle4.shiftCircle u (Circle.exp t) x)) _ _ at hcomp
  rw [he] at hcomp
  exact hcomp.unique (hasDerivAt_const 0 (0 : F))

/-- The same actual derivative intertwining at the normalized representative. -/
theorem derivative_normalized
    (f : P × E → F) (hf : Differentiable ℝ f) (u : E)
    (U : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) (y : P × E), f (UniversalCircle4.shiftCircle u z y) = U z (f y))
    (m : E →L[ℂ] ℂ) {x : P × E} (hx : m (u+x.2) ≠ 0) (v : P × E) :
    fderiv ℝ f (PhysicalPhaseTransition.normalize u m x)
        (rotation (phase ⟨m (u+x.2),hx⟩)⁻¹ v) =
      U (phase ⟨m (u+x.2),hx⟩)⁻¹ (fderiv ℝ f x v) := by
  rw [normalize_eq_shift u m hx]
  exact derivative_intertwines f hf u U heq _ x v

end IndexTheory.Index.PhysicalEquivariantDerivative
#lint- only unusedArguments simpNF checkType synTaut
