import IndexTheory.Index.UpstreamSplitInducedOrientation
import IndexTheory.Index.StabilizationTransition
import Mathlib.Tactic.Linter

/-!
Cancel the actual finite stabilizing factor from the orientation of the
literal augmented kernel. The split is constructed from the existing bounded
right inverse and the actual stabilizing map; no replacement kernel is used.
The convention places the stabilizer first. Global bundle continuity and
orientation descent require their own subsequent proofs.
-/

noncomputable section
set_option Elab.async false

namespace IndexTheory.Index.StabilizedKernelOrientationCancellation

open DifferentialGeometry.Topology.Manifold

variable {E F W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (A : E →L[ℝ] F) (R : F →L[ℝ] E)
  (hR : A.comp R = ContinuousLinearMap.id ℝ F) (J : W →L[ℝ] F)

/-- Stabilizer first, followed by the literal kernel of the original map. -/
def split : (W × A.ker) ≃L[ℝ] (A.coprod J).ker :=
  (ContinuousLinearEquiv.prodComm ℝ W A.ker).trans
    (StabilizationTransition.kernelEquiv A R hR J).symm

theorem split_apply (w : W) (k : A.ker) :
    (split A R hR J (w, k)).val = (k.val - R (J w), w) := rfl

theorem split_stabilizer (v : W × A.ker) :
    (split A R hR J v).val.2 = v.1 := rfl

theorem split_original_kernel (k : A.ker) :
    (split A R hR J (0, k)).val = (k.val, 0) := by
  rw [split_apply, map_zero, map_zero, sub_zero]

theorem split_symm_apply (v : (A.coprod J).ker) :
    ((split A R hR J).symm v).1 = v.val.2 ∧
      (((split A R hR J).symm v).2 : E) = v.val.1 + R (J v.val.2) :=
  ⟨rfl, rfl⟩

variable {ιW ιK ιS : Type*}
  [Fintype ιK] [DecidableEq ιK] [Fintype ιS] [DecidableEq ιS]
  (bW : Module.Basis ιW ℝ W) (bK : Module.Basis ιK ℝ A.ker)
  (σ : ιW ⊕ ιK ≃ ιS)

/-- The induced orientation on the actual unstabilized kernel. -/
def orientation (o : Orientation ℝ (A.coprod J).ker ιS) :
    Orientation ℝ A.ker ιK :=
  splitInducedOrientation bW bK σ (split A R hR J).toLinearEquiv o

/-- The auxiliary basis of the original kernel does not affect cancellation. -/
theorem orientation_basis_independent (bK' : Module.Basis ιK ℝ A.ker)
    (o : Orientation ℝ (A.coprod J).ker ιS) :
    orientation A R hR J bW bK σ o = orientation A R hR J bW bK' σ o :=
  splitInducedOrientation_basis_independent bW bK bK' σ _ o

/-- The exact stabilizer-first sign convention, on the original augmented kernel. -/
theorem orientation_eq_iff (b : Module.Basis ιK ℝ A.ker)
    (o : Orientation ℝ (A.coprod J).ker ιS) :
    b.orientation = orientation A R hR J bW bK σ o ↔
      (splitFrameBasis bW b σ (split A R hR J).toLinearEquiv).orientation = o :=
  splitInducedOrientation_eq_iff bK

theorem orientation_neg (o : Orientation ℝ (A.coprod J).ker ιS) :
    orientation A R hR J bW bK σ (-o) = -orientation A R hR J bW bK σ o :=
  splitInducedOrientation_neg bW bK σ _ o

end IndexTheory.Index.StabilizedKernelOrientationCancellation

#lint- only unusedArguments simpNF checkType synTaut
