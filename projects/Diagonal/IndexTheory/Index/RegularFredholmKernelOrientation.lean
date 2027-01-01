import IndexTheory.Index.KernelCancellationRightInverseIndependence
import IndexTheory.Index.FiniteCokernelSurjectivity
import Mathlib.Tactic.Linter

/-! At a regular Fredholm operator, construct the bounded right inverse
internally and cancel the actual stabilizing factor. No splitting or
unstabilized orientation is supplied as an input. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.Index.RegularFredholmKernelOrientation

open StabilizedKernelOrientationCancellation

variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def rightInverse (A : E →L[ℝ] F) (hA : A.IsFredholm) : F →L[ℝ] E :=
  hA.nonempty_fredholmPackage.some.quasiInverse

theorem comp_rightInverse (A : E →L[ℝ] F) (hA : A.IsFredholm)
    (hreg : Function.Surjective A) :
    A.comp (rightInverse A hA) = ContinuousLinearMap.id ℝ F := by
  ext y
  exact fredholmPackage_quasiInverse_on_range A hA.nonempty_fredholmPackage.some (hreg y)

variable (A : E →L[ℝ] F) (hA : A.IsFredholm)
  (hreg : Function.Surjective A) (J : W →L[ℝ] F)
  {ιW ιK ιS : Type*}
  [Fintype ιK] [DecidableEq ιK] [Fintype ιS] [DecidableEq ιS]
  (bW : Module.Basis ιW ℝ W) (bK : Module.Basis ιK ℝ A.ker)
  (σ : ιW ⊕ ιK ≃ ιS)

def cancelledOrientation (o : Orientation ℝ (A.coprod J).ker ιS) :
    Orientation ℝ A.ker ιK :=
  orientation A (rightInverse A hA) (comp_rightInverse A hA hreg) J bW bK σ o

theorem cancelledOrientation_eq_iff (b : Module.Basis ιK ℝ A.ker)
    (o : Orientation ℝ (A.coprod J).ker ιS) :
    b.orientation = cancelledOrientation A hA hreg J bW bK σ o ↔
      (DifferentialGeometry.Topology.Manifold.splitFrameBasis bW b σ
        (split A (rightInverse A hA) (comp_rightInverse A hA hreg) J).toLinearEquiv).orientation = o :=
  orientation_eq_iff A _ _ J bW bK σ b o

/-- Every actual bounded right inverse computes the same constructed orientation. -/
theorem cancelledOrientation_eq [Fintype ιW]
    (R : F →L[ℝ] E) (hR : A.comp R = ContinuousLinearMap.id ℝ F)
    (o : Orientation ℝ (A.coprod J).ker ιS) :
    cancelledOrientation A hA hreg J bW bK σ o = orientation A R hR J bW bK σ o :=
  KernelCancellationRightInverseIndependence.orientation_independent A
    (rightInverse A hA) R (comp_rightInverse A hA hreg) hR J bW bK σ o

theorem cancelledOrientation_basis_independent (bK' : Module.Basis ιK ℝ A.ker)
    (o : Orientation ℝ (A.coprod J).ker ιS) :
    cancelledOrientation A hA hreg J bW bK σ o =
      cancelledOrientation A hA hreg J bW bK' σ o :=
  orientation_basis_independent A _ _ J bW bK σ bK' o

end IndexTheory.Index.RegularFredholmKernelOrientation

#lint- only unusedArguments simpNF checkType synTaut
