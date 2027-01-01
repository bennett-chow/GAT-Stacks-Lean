import IndexTheory.Index.StabilizedKernelOrientationCancellation
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linter

/-! Independence of the bounded right inverse used in actual kernel
orientation cancellation. The space of right inverses is affine. Its explicit
linear interpolation induces a continuous family of genuine kernel splits,
and the induced orientation is locally constant along that family. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.Index.KernelCancellationRightInverseIndependence

open DifferentialGeometry.Topology.Manifold
open StabilizedKernelOrientationCancellation

variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def path (R S : F →L[ℝ] E) (t : ℝ) : F →L[ℝ] E :=
  (1 - t) • R + t • S

theorem path_zero (R S : F →L[ℝ] E) : path R S 0 = R := by simp [path]

theorem path_one (R S : F →L[ℝ] E) : path R S 1 = S := by simp [path]

theorem path_rightInverse (A : E →L[ℝ] F) (R S : F →L[ℝ] E)
    (hR : A.comp R = ContinuousLinearMap.id ℝ F)
    (hS : A.comp S = ContinuousLinearMap.id ℝ F) (t : ℝ) :
    A.comp (path R S t) = ContinuousLinearMap.id ℝ F := by
  ext y
  change A ((1 - t) • R y + t • S y) = y
  rw [map_add, map_smul, map_smul,
    StabilizationTransition.apply_rightInverse A R hR,
    StabilizationTransition.apply_rightInverse A S hS,
    ← add_smul, sub_add_cancel, one_smul]

variable (A : E →L[ℝ] F) (R S : F →L[ℝ] E)
  (hR : A.comp R = ContinuousLinearMap.id ℝ F)
  (hS : A.comp S = ContinuousLinearMap.id ℝ F)
  (J : W →L[ℝ] F)

/-- The split varies in the actual operator norm on maps into the same
augmented kernel. -/
theorem continuous_split_path [FiniteDimensional ℝ W] [FiniteDimensional ℝ A.ker] :
    Continuous (fun t : ℝ =>
      (split A (path R S t) (path_rightInverse A R S hR hS t) J :
        W × A.ker →L[ℝ] (A.coprod J).ker)) := by
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun t : ℝ =>
    (⟨(v.2.val - ((1 - t) • R (J v.1) + t • S (J v.1)), v.1), _⟩ :
      (A.coprod J).ker))
  fun_prop

/-- Cancellation is independent of which genuine bounded right inverse is
used. No orientation equality or determinant sign is assumed. -/
theorem orientation_independent
    {ιW ιK ιS : Type*} [Fintype ιW]
    [Fintype ιK] [DecidableEq ιK] [Fintype ιS] [DecidableEq ιS]
    (bW : Module.Basis ιW ℝ W) (bK : Module.Basis ιK ℝ A.ker)
    (σ : ιW ⊕ ιK ≃ ιS) (o : Orientation ℝ (A.coprod J).ker ιS) :
    orientation A R hR J bW bK σ o = orientation A S hS J bW bK σ o := by
  let : FiniteDimensional ℝ W := bW.finiteDimensional_of_finite
  let : FiniteDimensional ℝ A.ker := bK.finiteDimensional_of_finite
  let f : ℝ → Orientation ℝ A.ker ιK := fun t =>
    orientation A (path R S t) (path_rightInverse A R S hR hS t) J bW bK σ o
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro t
    exact splitInducedOrientation_eventually_eq bW bK σ
      (fun t => split A (path R S t) (path_rightInverse A R S hR hS t) J) t
      (continuous_split_path A R S hR hS J).continuousAt o
  simpa only [f, path_zero, path_one] using hf.apply_eq_of_preconnectedSpace 0 1

end IndexTheory.Index.KernelCancellationRightInverseIndependence

#lint- only unusedArguments simpNF checkType synTaut
