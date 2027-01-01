import IndexTheory.Index.S06FieldInterface
import IndexTheory.Index.PhaseFiberKernelTransport
import IndexTheory.Index.LiteralShapeNonpositivityNear
import IndexTheory.Index.OriginalProductCircleAction
import Mathlib.Tactic.Linter

/-!
# S06 glue, steps A0 and G: the joined map of the SW-shaped equations

Codex's orientation consumers work with the kernels of `d(joined G f1 η)`, where
`joined G f1 η x = (G x, f1 x - η)`. Air's interface (`S06FieldInterface`) uses the kernels of
`(dG).prod (df1)`. This file identifies the two and supplies the analytic inputs of the
consumers for the SW-shaped maps of `LiteralShapeNonpositivityNear.index_nonpos_of_literal_shapes`.

* A0. `fderiv_joined`: `d(joined G f1 η) = (dG).prod (df1)` at points where `G` and `f1` are
  differentiable; `continuousKernelOrientation_joined` transfers Air's package to the joined
  family.
* G. For `G x = D x.1 (u + x.2)` and `f1 x = B (u + x.2) (u + x.2) - (c + L x.1)`:
  - `contDiff_curvature`: `f1` is smooth;
  - `joined_shift`: `joined G f1 η` is equivariant for Codex's `fixedSecond F Z`;
  - `fiber_shift_iff`: the `η`-fibre is circle-invariant.
-/
noncomputable section
set_option autoImplicit false

namespace IndexTheory.Index.S06GlueJoined
open Set Topology
open scoped ContDiff
open IndexTheory.Index.S06FieldInterface
open IndexTheory.Index.PhaseEquationKernelOrder

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [CompleteSpace P] [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
/-- **A0.** The derivative of the joined map is the product of the two derivatives. -/
theorem fderiv_joined (G : P × E → F) (f1 : P × E → Z) (η : Z) {x : P × E}
    (hG : DifferentiableAt ℝ G x) (hf1 : DifferentiableAt ℝ f1 x) :
    fderiv ℝ (joined G f1 η) x = (fderiv ℝ G x).prod (fderiv ℝ f1 x) := by
  change fderiv ℝ (fun y => (G y, f1 y - η)) x = _
  rw [DifferentiableAt.fderiv_prodMk hG (hf1.sub_const η), fderiv_sub_const]

omit [CompleteSpace P] [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
/-- Codex's package depends on the operator family only through its value. -/
theorem continuousKernelOrientation_congr {B : Type} [TopologicalSpace B]
    {A₁ A₂ : B → P × E →L[ℝ] F × Z} (h : A₁ = A₂) (hA : ContinuousKernelOrientation A₂) :
    ContinuousKernelOrientation A₁ :=
  h ▸ hA

omit [CompleteSpace P] [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
/-- **A0, package form.** Air's package for `(dG).prod (df1)` over any set of points is a
package for `d(joined G f1 η)`. -/
theorem continuousKernelOrientation_joined (G : P × E → F) (f1 : P × E → Z) (η : Z)
    (hG : Differentiable ℝ G) (hf1 : Differentiable ℝ f1) (S : Set (P × E))
    (hS : ContinuousKernelOrientation
      (fun x : S => (fderiv ℝ G x.val).prod (fderiv ℝ f1 x.val))) :
    ContinuousKernelOrientation (fun x : S => fderiv ℝ (joined G f1 η) x.val) :=
  continuousKernelOrientation_congr
    (funext fun x => fderiv_joined G f1 η (hG x.val) (hf1 x.val)) hS

omit [CompleteSpace P] [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F] in
/-- **G.** The curvature component of the SW-shaped equations is smooth. -/
theorem contDiff_curvature (f1 : P × E → Z) (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z)
    (c : Z) (u : E) (hf1 : f1 = fun x => B (u + x.2) (u + x.2) - (c + L x.1)) :
    ContDiff ℝ ∞ f1 := by
  have hv : ContDiff ℝ ∞ (fun x : P × E => u + x.2) := contDiff_const.add contDiff_snd
  rw [hf1]
  exact ((B.contDiff.comp hv).clm_apply hv).sub
    (contDiff_const.add (L.contDiff.comp contDiff_fst))

omit [CompleteSpace P] [IsScalarTower ℝ ℂ E] [CompleteSpace E] [CompleteSpace F] in
/-- **G.** The joined SW-shaped map is equivariant for the fixed-second action: the Dirac
component has weight one and the curvature component is invariant. -/
theorem joined_shift (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G = fun x => D x.1 (u + x.2))
    (hf1 : f1 = fun x => B (u + x.2) (u + x.2) - (c + L x.1))
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v) = B v v) (η : Z)
    (z : Circle) (x : P × E) :
    joined G f1 η (UniversalCircle4.shiftCircle u z x) =
      OriginalProductCircleAction.fixedSecond F Z z (joined G f1 η x) := by
  have hc := LiteralShapeNonpositivityNear.curvature_shift_invariant f1 L B c u hf1 hinv z x
  rw [OriginalProductCircleAction.fixedSecond_apply]
  change (G (UniversalCircle4.shiftCircle u z x),
      f1 (UniversalCircle4.shiftCircle u z x) - η) = ((z : ℂ) • G x, f1 x - η)
  rw [hc]
  congr 1
  rw [hG]
  change D x.1 (u + ((z : ℂ) • (u + x.2) - u)) = (z : ℂ) • D x.1 (u + x.2)
  rw [add_sub_cancel, map_smul]

omit [CompleteSpace P] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
/-- **G.** The `η`-fibre of the SW-shaped equations is circle-invariant. -/
theorem fiber_shift_iff (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G = fun x => D x.1 (u + x.2))
    (hf1 : f1 = fun x => B (u + x.2) (u + x.2) - (c + L x.1))
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v) = B v v) (η : Z) :
    ∀ (z : Circle) x, UniversalCircle4.shiftCircle u z x ∈
      RegularFiberQuotientPatch.equationFiber G f1 η ↔
        x ∈ RegularFiberQuotientPatch.equationFiber G f1 η :=
  PhaseChartDataCompatibility.physical_joint_fiber_invariant G f1 D u hG
    (LiteralShapeNonpositivityNear.curvature_shift_invariant f1 L B c u hf1 hinv) η

end IndexTheory.Index.S06GlueJoined

#lint- only unusedArguments simpNF checkType synTaut
