import IndexTheory.Index.KernelOrientationPathTransport
import Mathlib.Tactic.Linter

/-! Recover the exact actual orientation field from a genuine section of the
given orientation cover, retaining its topology and every original fiber. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.GivenOrientationSectionRecovery
open Set Topology Bundle
open GivenKernelOrientationSection KernelOrientationPathTransport
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {B E F V ι : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : B → E →L[ℝ] F) (Z : VectorBundleCore ℝ B V ι)
  (e : ∀ b, V ≃L[ℝ] (A b).ker) {n : ℕ} (hdim : Module.finrank ℝ V = n)
  (s : C(B,(KernelOrientationCover.core Z hdim).TotalSpace))
  (hs : ∀ b, (KernelOrientationCover.core Z hdim).proj (s b) = b)

include hs
theorem sectionRay_actualOrientation :
    sectionRay A Z e hdim (actualOrientation A Z e hdim s) = s := by
  funext b
  change (⟨b, Orientation.map (Fin n) (e b).symm.toLinearEquiv
    (Orientation.map (Fin n) (e b).toLinearEquiv (s b).2)⟩ :
    (KernelOrientationCover.core Z hdim).TotalSpace) = s b
  have h : Orientation.map (Fin n) (e b).symm.toLinearEquiv
      (Orientation.map (Fin n) (e b).toLinearEquiv (s b).2) = (s b).2 :=
    (Orientation.map (Fin n) (e b).toLinearEquiv).symm_apply_apply _
  exact (congrArg (fun r => (⟨b,r⟩ : (KernelOrientationCover.core Z hdim).TotalSpace)) h).trans
    (section_eta Z hdim s hs b).symm

theorem continuous_recovered :
    Continuous (sectionRay A Z e hdim (actualOrientation A Z e hdim s)) := by
  rw [sectionRay_actualOrientation A Z e hdim s hs]
  exact s.continuous

end IndexTheory.Index.GivenOrientationSectionRecovery
#lint- only unusedArguments simpNF checkType synTaut
