import IndexTheory.FredholmOrientation.S06FieldInterface
import IndexTheory.FredholmOrientation.SplitRegularLocus
import IndexTheory.Index.PhysicalEquivariantDerivative
import IndexTheory.Index.OriginalProductCircleAction
import Mathlib.Tactic.Linter

/-! The invariant open locus needed for regularity only on a compact set.
The maps and the translated physical circle action are unchanged. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.PhysicalSplitLocus

open Set Topology IndexTheory.Index
open scoped ContDiff

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Nonzero configurations at which the same joined derivative has a bounded right inverse. -/
def openSet (G : P × E → F) (f : P × E → Z) (u : E) : Set (P × E) :=
  {x | u + x.2 ≠ 0 ∧ SplitRegularLocus.Split ((fderiv ℝ G x).prod (fderiv ℝ f x))}

theorem isOpen [CompleteSpace P] [CompleteSpace E]
    (G : P × E → F) (f : P × E → Z) (u : E)
    (hG : ContDiff ℝ ∞ G) (hf : ContDiff ℝ ∞ f) : IsOpen (openSet G f u) := by
  have hA : Continuous (fun x => (fderiv ℝ G x).prod (fderiv ℝ f x)) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((hG.continuous_fderiv (by simp)).prodMk (hf.continuous_fderiv (by simp)))
  exact (isOpen_ne.preimage (continuous_const.add continuous_snd)).inter
    (SplitRegularLocus.isOpen_preimage _ hA)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem shift_one (u : E) (x : P × E) : UniversalCircle4.shiftCircle u 1 x = x := by
  apply Prod.ext
  · rfl
  · simp [UniversalCircle4.shiftCircle]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem shift_mul (u : E) (z t : Circle) (x : P × E) :
    UniversalCircle4.shiftCircle u (z * t) x =
      UniversalCircle4.shiftCircle u z (UniversalCircle4.shiftCircle u t x) := by
  apply Prod.ext
  · rfl
  · simp only [UniversalCircle4.shiftCircle, Circle.coe_mul, mul_smul]
    congr 1
    congr 1
    abel

theorem joint_intertwines
    (G : P × E → F) (f : P × E → Z) (u : E)
    (hGd : Differentiable ℝ G) (hfd : Differentiable ℝ f)
    (hG : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle u z x) = f x)
    (z : Circle) (x v : P × E) :
    ((fderiv ℝ G (UniversalCircle4.shiftCircle u z x)).prod
      (fderiv ℝ f (UniversalCircle4.shiftCircle u z x)))
        (PhysicalNormalizationTransport.rotation z v) =
      OriginalProductCircleAction.fixedSecond F Z z
        (((fderiv ℝ G x).prod (fderiv ℝ f x)) v) := by
  have he (t : Circle) (y : P × E) :
      (G (UniversalCircle4.shiftCircle u t y), f (UniversalCircle4.shiftCircle u t y)) =
        OriginalProductCircleAction.fixedSecond F Z t (G y, f y) := by
    change (_, _) = ((t : ℂ) • G y, f y)
    rw [hG, hf]
  have h := PhysicalEquivariantDerivative.derivative_intertwines
    (fun y => (G y, f y)) (hGd.prodMk hfd) u
    (OriginalProductCircleAction.fixedSecond F Z) he z x v
  rw [((hGd _).hasFDerivAt.prodMk (hfd _).hasFDerivAt).fderiv,
    ((hGd _).hasFDerivAt.prodMk (hfd _).hasFDerivAt).fderiv] at h
  exact h

theorem invariant
    (G : P × E → F) (f : P × E → Z) (u : E)
    (hGd : Differentiable ℝ G) (hfd : Differentiable ℝ f)
    (hG : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle u z x) = f x)
    (z : Circle) (x : P × E) :
    UniversalCircle4.shiftCircle u z x ∈ openSet G f u ↔ x ∈ openSet G f u := by
  have forward (t : Circle) (y : P × E) (hy : y ∈ openSet G f u) :
      UniversalCircle4.shiftCircle u t y ∈ openSet G f u := by
    constructor
    · have hp : u + (UniversalCircle4.shiftCircle u t y).2 = (t : ℂ) • (u + y.2) := by
        simp only [UniversalCircle4.shiftCircle]
        abel
      rw [hp]
      exact smul_ne_zero (Circle.coe_ne_zero t) hy.1
    · exact SplitRegularLocus.transport _ _ (PhysicalNormalizationTransport.rotation t)
        (OriginalProductCircleAction.fixedSecond F Z t).toContinuousLinearEquiv
        (joint_intertwines G f u hGd hfd hG hf t y) hy.2
  constructor
  · intro hx
    have hi := forward z⁻¹ (UniversalCircle4.shiftCircle u z x) hx
    simpa only [← shift_mul, inv_mul_cancel, shift_one] using hi
  · exact forward z x

end IndexTheory.FredholmOrientation.PhysicalSplitLocus

#lint- only unusedArguments simpNF checkType synTaut
