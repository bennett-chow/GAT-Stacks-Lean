import IndexTheory.Index.JointRegularFredholm
import IndexTheory.Index.RegularFredholmKernelOrientation
import IndexTheory.Index.OrbitDirectionKernelSplit
import IndexTheory.Index.RegularPhaseSlice
import Mathlib.Tactic.Linter

/-! The actual transverse phase equation at a regular Fredholm point.
Its Fredholmness, bounded splitting and index drop are conclusions. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.Index.OrbitPhaseRegularity
open Module

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (A : E →L[ℝ] F) (L : E →L[ℝ] ℝ) (w : E)
  (hA : A.IsFredholm) (hreg : Function.Surjective A)
  (hw : A w = 0) (hL : L w ≠ 0)

include hA hreg hw hL in
/-- The literal joint phase operator is regular Fredholm. -/
theorem regular : (A.prod L).IsFredholm ∧ Function.Surjective (A.prod L) := by
  let : FiniteDimensional ℝ A.ker := hA.finite_ker
  let e := RegularFiberLinear.combinedKernelEquiv A L
  have hfin : FiniteDimensional ℝ (A.prod L).ker :=
    FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  let R := RegularFredholmKernelOrientation.rightInverse A hA
  have hR := RegularFredholmKernelOrientation.comp_rightInverse A hA hreg
  let T := RegularPhaseSlice.jointRightInverse R L w
  have hT : (A.prod L).comp T = ContinuousLinearMap.id ℝ (F × ℝ) :=
    RegularPhaseSlice.joint_comp_rightInverse A R hR L w hw hL
  refine ⟨JointRegularFredholm.fredholm_of_split_finite (A.prod L) T hT hfin,?_⟩
  intro y
  exact ⟨T y, congrArg (fun C : F × ℝ →L[ℝ] F × ℝ => C y) hT⟩

include hA hw hL in
/-- The vertical factor is the original orbit tangent, with real dimension
one even before any orientation or quotient atlas has been chosen. -/
theorem kernel_dimension :
    finrank ℝ A.ker = 1 + finrank ℝ (A.prod L).ker := by
  let : FiniteDimensional ℝ A.ker := hA.finite_ker
  let e := RegularFiberLinear.combinedKernelEquiv A L
  let : FiniteDimensional ℝ (A.prod L).ker :=
    FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  simpa only [Module.finrank_prod, Module.finrank_self] using
    (OrbitDirectionKernelSplit.split A L w hw hL).toLinearEquiv.finrank_eq.symm

include hA hreg hw hL in
/-- Exact index drop for the SAME actual phase operator. -/
theorem index :
    (A.prod L).toLinearMap.index = A.toLinearMap.index - 1 := by
  have hp := regular A L w hA hreg hw hL
  rw [LinearMap.index_of_surjective hp.2, LinearMap.index_of_surjective hreg,
    kernel_dimension A L w hA hw hL]
  push_cast
  ring

end IndexTheory.Index.OrbitPhaseRegularity
#lint- only unusedArguments simpNF checkType synTaut
