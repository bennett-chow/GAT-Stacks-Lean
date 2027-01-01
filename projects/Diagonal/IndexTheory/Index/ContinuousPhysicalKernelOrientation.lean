import IndexTheory.Index.ConnectedKernelFieldTransport
import IndexTheory.Index.PhysicalEquivariantDerivative
import Mathlib.Tactic.Linter

/-! Derive original Circle equivariance of a continuous equation-kernel
orientation, rather than adding it as an orientation premise. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ContinuousPhysicalKernelOrientation
open Set Topology Bundle
open GivenKernelOrientationSection PhysicalNormalizationTransport PhysicalEquivariantDerivative
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {P E F V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (f : P × E → F) (hf : Differentiable ℝ f) (u : E)
  (U : Circle →* F ≃ₗᵢ[ℝ] F)
  (heq : ∀ (z : Circle) (x : P × E), f (UniversalCircle4.shiftCircle u z x) = U z (f x))
  (K : Set (P × E))
  (hK : ∀ (z : Circle) x, x ∈ K → UniversalCircle4.shiftCircle u z x ∈ K)

omit f hf U heq in
def onBase (z : Circle) (x : K) : K :=
  ⟨UniversalCircle4.shiftCircle u z x.val,hK z x.val x.property⟩

def kernelTransport (z : Circle) (x : K) :
    (fderiv ℝ f x.val).ker ≃L[ℝ] (fderiv ℝ f (onBase u K hK z x).val).ker :=
  RegularKernelOrientationTransport.kernelEquiv _ _ (rotation z)
    (U z).toContinuousLinearEquiv (derivative_intertwines f hf u U heq z x.val)

theorem kernelTransport_coe (z : Circle) (x : K) (v : (fderiv ℝ f x.val).ker) :
    (kernelTransport f hf u U heq K hK z x v).val = rotation z v.val := rfl

theorem preserves_orientation
    (Z : VectorBundleCore ℝ K V ι)
    (e : ∀ x : K, V ≃L[ℝ] (fderiv ℝ f x.val).ker)
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal (fun x : K => fderiv ℝ f x.val))
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ x v, (H ⟨x,v⟩).val.2 = (e x v : P × E))
    {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (o : ∀ x : K, Orientation ℝ (fderiv ℝ f x.val).ker (Fin n))
    (ho : Continuous (sectionRay (fun x : K => fderiv ℝ f x.val) Z e hdim o))
    (z : Circle) (x : K) :
    Orientation.map (Fin n) (kernelTransport f hf u U heq K hK z x).toLinearEquiv
      (o x) = o (onBase u K hK z x) := by
  have hc : Continuous (fun z : Circle => onBase u K hK z x) := by
    unfold onBase UniversalCircle4.shiftCircle
    fun_prop
  have h1 : onBase u K hK 1 x = x := by
    apply Subtype.ext
    simp [onBase,UniversalCircle4.shiftCircle]
  have hq1 (v : (fderiv ℝ f x.val).ker) :
      (kernelTransport f hf u U heq K hK 1 x v).val = v.val := by
    rw [kernelTransport_coe,PhysicalNormalizationTransport.rotation_apply]
    simp
  have hq (v : (fderiv ℝ f x.val).ker) :
      Continuous (fun z : Circle => (kernelTransport f hf u U heq K hK z x v).val) := by
    simp only [kernelTransport_coe,PhysicalNormalizationTransport.rotation_apply]
    fun_prop
  exact ConnectedKernelFieldTransport.preserves_field
    (fun x : K => fderiv ℝ f x.val) Z e hdim H hbase he o ho
    (fun z : Circle => onBase u K hK z x) hc 1 x h1
    (fun z => kernelTransport f hf u U heq K hK z x) hq1 hq z

omit f hf U heq in
/-- Normalize within the same invariant set; membership is produced by the
actual Circle shift identity. -/
def normalizedBase (m : E →L[ℂ] ℂ) (x : K) (hx : m (u+x.val.2) ≠ 0) : K :=
  ⟨PhysicalPhaseTransition.normalize u m x.val,by
    rw [PhysicalPhaseTransition.normalize_eq_shift u m hx]
    exact hK _ x.val x.property⟩

/-- The exact orientation premise required by physical phase cancellation is
now a theorem from a continuous original kernel orientation. -/
theorem normalized_preserves_orientation
    (Z : VectorBundleCore ℝ K V ι)
    (e : ∀ x : K, V ≃L[ℝ] (fderiv ℝ f x.val).ker)
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal (fun x : K => fderiv ℝ f x.val))
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ x v, (H ⟨x,v⟩).val.2 = (e x v : P × E))
    {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (o : ∀ x : K, Orientation ℝ (fderiv ℝ f x.val).ker (Fin n))
    (ho : Continuous (sectionRay (fun x : K => fderiv ℝ f x.val) Z e hdim o))
    (m : E →L[ℂ] ℂ) (x : K) (hx : m (u+x.val.2) ≠ 0) :
    Orientation.map (Fin n)
      (RegularKernelOrientationTransport.kernelEquiv
        (fderiv ℝ f x.val) (fderiv ℝ f (PhysicalPhaseTransition.normalize u m x.val))
        (rotation (CirclePhaseSlice.phase ⟨m (u+x.val.2),hx⟩)⁻¹)
        (U (CirclePhaseSlice.phase ⟨m (u+x.val.2),hx⟩)⁻¹).toContinuousLinearEquiv
        (derivative_normalized f hf u U heq m hx)).toLinearEquiv (o x) =
      o (normalizedBase u K hK m x hx) := by
  let z := (CirclePhaseSlice.phase ⟨m (u+x.val.2),hx⟩)⁻¹
  have ht (y : K) (hy : y.val = UniversalCircle4.shiftCircle u z x.val)
      (T : (fderiv ℝ f x.val).ker ≃L[ℝ] (fderiv ℝ f y.val).ker)
      (hT : ∀ v, (T v).val = rotation z v.val) :
      Orientation.map (Fin n) T.toLinearEquiv (o x) = o y := by
    have hy' : y = onBase u K hK z x := Subtype.ext hy
    subst y
    have heqT : T = kernelTransport f hf u U heq K hK z x := by
      apply ContinuousLinearEquiv.ext
      funext v
      apply Subtype.ext
      exact hT v
    rw [heqT]
    exact preserves_orientation f hf u U heq K hK Z e H hbase he hdim o ho z x
  exact ht (normalizedBase u K hK m x hx)
    (PhysicalPhaseTransition.normalize_eq_shift u m hx) _ (fun _ => rfl)

end IndexTheory.Index.ContinuousPhysicalKernelOrientation
#lint- only unusedArguments simpNF checkType synTaut
