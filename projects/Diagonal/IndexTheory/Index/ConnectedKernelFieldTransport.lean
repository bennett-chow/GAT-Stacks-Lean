import IndexTheory.Index.KernelOrientationPathTransport
import Mathlib.Tactic.Linter

/-! Connected transport of an actual continuous kernel-orientation field.
The supplied field, whole kernel bundle, and ambient vectors are retained. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ConnectedKernelFieldTransport
open Set Topology Bundle
open GivenKernelOrientationSection KernelOrientationPathTransport
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {B E F V ι : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : B → E →L[ℝ] F) (Z : VectorBundleCore ℝ B V ι)
  (e : ∀ b, V ≃L[ℝ] (A b).ker) {n : ℕ} (hdim : Module.finrank ℝ V = n)
  (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
  (hbase : ∀ z, (H z).val.1 = z.1)
  (he : ∀ b v, (H ⟨b,v⟩).val.2 = (e b v : E))
  (o : ∀ b, Orientation ℝ (A b).ker (Fin n))
  (ho : Continuous (sectionRay A Z e hdim o))

include H hbase he ho

/-- A continuous connected family through the identity preserves the exact
original orientation field. Orientation equivariance is a conclusion. -/
theorem preserves_field
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → B) (hf : Continuous f) (x₀ : X) (b₀ : B) (hb₀ : f x₀ = b₀)
    (q : ∀ x, (A b₀).ker ≃L[ℝ] (A (f x)).ker)
    (hq₀ : ∀ v, (q x₀ v : E) = (v : E))
    (hq : ∀ v : (A b₀).ker, Continuous (fun x : X => (q x v : E)))
    (x : X) :
    Orientation.map (Fin n) (q x).toLinearEquiv (o b₀) = o (f x) := by
  let s : C(B,(KernelOrientationCover.core Z hdim).TotalSpace) :=
    ⟨sectionRay A Z e hdim o,ho⟩
  have hs (b : B) : (KernelOrientationCover.core Z hdim).proj (s b) = b := rfl
  have h := preserves_actual_orientation_of_anchor A Z e hdim H hbase he s hs
    f hf x₀ b₀ hb₀ q hq₀ hq x
  have hso (b : B) : actualOrientation A Z e hdim s b = o b := by
    change Orientation.map (Fin n) (e b).toLinearEquiv
      (Orientation.map (Fin n) (e b).symm.toLinearEquiv (o b)) = o b
    exact (Orientation.map (Fin n) (e b).toLinearEquiv).apply_symm_apply (o b)
  simpa only [hso] using h

end IndexTheory.Index.ConnectedKernelFieldTransport
#lint- only unusedArguments simpNF checkType synTaut
