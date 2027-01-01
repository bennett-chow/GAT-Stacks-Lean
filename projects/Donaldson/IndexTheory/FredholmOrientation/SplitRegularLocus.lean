import IndexTheory.Index.SplitKernelFamily
import IndexTheory.Index.RegularFredholmKernelOrientation
import Mathlib.Tactic.Linter

/-! The open split-surjective locus, without a regular-value assumption.
This is the neighborhood on which the S06 construction is run. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.SplitRegularLocus

open Set Topology IndexTheory.Index

variable {B X Y : Type*} [TopologicalSpace B]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A bounded right inverse, on the original source and target. -/
def Split (A : X →L[ℝ] Y) : Prop :=
  ∃ R : Y →L[ℝ] X, A.comp R = ContinuousLinearMap.id ℝ Y

theorem surjective {A : X →L[ℝ] Y} (hA : Split A) : Function.Surjective A := by
  obtain ⟨R, hR⟩ := hA
  exact fun y => ⟨R y, congrArg (fun T : Y →L[ℝ] Y => T y) hR⟩

theorem of_fredholm {A : X →L[ℝ] Y} (hA : A.IsFredholm)
    (hs : Function.Surjective A) : Split A :=
  ⟨RegularFredholmKernelOrientation.rightInverse A hA,
    RegularFredholmKernelOrientation.comp_rightInverse A hA hs⟩

theorem isOpen [CompleteSpace X] : IsOpen {A : X →L[ℝ] Y | Split A} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro A ⟨R, hR⟩
  apply Filter.mem_of_superset
    ((SplitKernelFamily.isOpen_domain A R hR).mem_nhds
      (SplitKernelFamily.center_mem_domain A R hR))
  intro T hT
  exact ⟨SplitKernelFamily.rightInverse A R hR T,
    SplitKernelFamily.comp_rightInverse A R hR hT⟩

theorem isOpen_preimage [CompleteSpace X] (A : B → X →L[ℝ] Y) (hA : Continuous A) :
    IsOpen {b | Split (A b)} := isOpen.preimage hA

/-- Literal conjugacy transports the right inverse, not just kernel dimension. -/
theorem transport (A T : X →L[ℝ] Y) (e : X ≃L[ℝ] X) (f : Y ≃L[ℝ] Y)
    (h : ∀ v, T (e v) = f (A v)) (hA : Split A) : Split T := by
  obtain ⟨R, hR⟩ := hA
  refine ⟨e.toContinuousLinearMap.comp (R.comp f.symm.toContinuousLinearMap), ?_⟩
  ext y
  change T (e (R (f.symm y))) = y
  rw [h]
  have hy := congrArg (fun S : Y →L[ℝ] Y => S (f.symm y)) hR
  change A (R (f.symm y)) = f.symm y at hy
  rw [hy, f.apply_symm_apply]

end IndexTheory.FredholmOrientation.SplitRegularLocus

#lint- only unusedArguments simpNF checkType synTaut
