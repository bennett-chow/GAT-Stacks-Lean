import IndexTheory.Index.KernelOrientationPathTransport
import IndexTheory.Index.CurvatureJoinedInitialOrientation
import IndexTheory.Index.JoinedKernelCircleAction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RetainedJoinedCircleOrientation
open Module Set Topology Bundle
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual phase map on a retained invariant subset of the original
configuration carrier. This uses the physical shifted spinor formula. -/
def onRetained (u : E) (K : Set (P × E))
    (hK : ∀ (z : Circle) x, x ∈ K → UniversalCircle4.shiftCircle u z x ∈ K)
    (z : Circle) (x : K) : K := ⟨UniversalCircle4.shiftCircle u z x.val,hK z x.val x.property⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem onRetained_one (u : E) (K : Set (P × E))
    (hK : ∀ (z : Circle) x, x ∈ K → UniversalCircle4.shiftCircle u z x ∈ K) (x : K) :
    onRetained u K hK 1 x = x := by
  apply Subtype.ext
  change UniversalCircle4.shiftCircle u 1 x.val = x.val
  simp [UniversalCircle4.shiftCircle]

omit [NormedSpace ℝ P] in
theorem continuous_onRetained (u : E) (K : Set (P × E))
    (hK : ∀ (z : Circle) x, x ∈ K → UniversalCircle4.shiftCircle u z x ∈ K) (x : K) :
    Continuous (fun z : Circle => onRetained u K hK z x) := by
  unfold onRetained UniversalCircle4.shiftCircle
  fun_prop

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ F] in
/-- Full original preimages of subsets of the actual Circle quotient are
invariant. No compactness lift or choice of orbit representatives is assumed. -/
theorem quotient_preimage_invariant (G : P × E → F) (u : E)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (K : Set (UniversalCircleQuotient4.orbitQuotient a)) :
    let S := {x : P × E | u+x.2≠0 ∧ G x=0}
    let K₀ : Set (P × E) := Subtype.val '' ((Quotient.mk (MulAction.orbitRel Circle S)) ⁻¹' K)
    ∀ (z : Circle) x, x ∈ K₀ → UniversalCircle4.shiftCircle u z x ∈ K₀ := by
  let := a
  intro S K₀ z x hx
  obtain ⟨y,hy,rfl⟩ := hx
  refine ⟨z • y,?_,ha z y⟩
  have hq : Quotient.mk (MulAction.orbitRel Circle S) (z • y) = Quotient.mk _ y :=
    Quotient.sound ⟨z,rfl⟩
  change Quotient.mk (MulAction.orbitRel Circle S) (z • y) ∈ K
  rwa [hq]

/-- The actual original joined-kernel phase equivalence, with only the
proved equality of its base representatives used to view it over K. -/
def fiberEquiv (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hp : PhaseKernelStabilization.Package G f₁ f₂ u)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (W : Submodule ℝ Z) (K : Set (P × E))
    (hreg : ∀ x ∈ K, u+x.2≠0 ∧ G x=0)
    (hK : ∀ (z : Circle) x, x ∈ K → UniversalCircle4.shiftCircle u z x ∈ K)
    (z : Circle) (x : K) (t : ℝ) :
    (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x.val,t)).ker ≃L[ℝ]
      (JoinedCurvatureKernelFamily.family G f₁ f₂ W ((onRetained u K hK z x).val,t)).ker := by
  let y : {x : P × E | u+x.2≠0 ∧ G x=0} := ⟨x.val,hreg x.val x.property⟩
  let q := JoinedKernelCircleAction.fiberEquiv G f₁ f₂ u hp a ha W z y t
  have heq : (JoinedCurvatureKernelFamily.family G f₁ f₂ W
      ((@SMul.smul _ _ a.toSMul z y).val,t)).ker =
      (JoinedCurvatureKernelFamily.family G f₁ f₂ W ((onRetained u K hK z x).val,t)).ker := by
    rw [ha]
    rfl
  exact q.trans (LinearIsometryEquiv.ofEq _ _ heq).toContinuousLinearEquiv

theorem fiberEquiv_apply (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hp : PhaseKernelStabilization.Package G f₁ f₂ u)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (W : Submodule ℝ Z) (K : Set (P × E))
    (hreg : ∀ x ∈ K, u+x.2≠0 ∧ G x=0)
    (hK : ∀ (z : Circle) x, x ∈ K → UniversalCircle4.shiftCircle u z x ∈ K)
    (z : Circle) (x : K) (t : ℝ)
    (v : (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x.val,t)).ker) :
    (fiberEquiv G f₁ f₂ u hp a ha W K hreg hK z x t v).val =
      (PhaseKernelStabilization.shiftLinear (P := P) z v.val.1,v.val.2) := rfl

/-- Any actual continuous section on the SAME joined interval cover is
preserved by the original Circle phase maps on every retained kernel.
Continuity of the transported rays is proved from the actual ambient formula,
then connectedness of Circle and covering uniqueness are applied. -/
theorem preserves_orientation (G : P × E → F) (f₁ f₂ : P × E → Z) (u : E)
    (hp : PhaseKernelStabilization.Package G f₁ f₂ u)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (W : Submodule ℝ Z) (K : Set (P × E))
    (hreg : ∀ x ∈ K, u+x.2≠0 ∧ G x=0)
    (hK : ∀ (z : Circle) x, x ∈ K → UniversalCircle4.shiftCircle u z x ∈ K)
    (n : ℕ)
    (V : VectorBundleCore ℝ (K × Icc (0 : ℝ) 1) (Fin n → ℝ) (K × Icc (0 : ℝ) 1))
    (H : V.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
      (fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)))
    (φ : ∀ xt : K × Icc (0 : ℝ) 1, (Fin n → ℝ) ≃L[ℝ]
      (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f₁ f₂ xt.1.val xt.2.val)).ker)
    (hφ : ∀ xt v, (H ⟨xt,v⟩).val.2 = ((φ xt v).val.1.val,(φ xt v).val.2))
    (hbase : ∀ z, (H z).val.1 = z.1)
    (s : C(K × Icc (0 : ℝ) 1, (KernelOrientationCover.core V (n := n) (by simp)).TotalSpace))
    (hs : ∀ xt, (KernelOrientationCover.core V (n := n) (by simp)).proj (s xt) = xt)
    (z : Circle) (x : K) (t : Icc (0 : ℝ) 1) :
    let A := fun xt : K × Icc (0 : ℝ) 1 => JoinedCurvatureKernelFamily.family G f₁ f₂ W (xt.1.val,xt.2.val)
    let e := CurvatureJoinedInitialOrientation.actualModel G f₁ f₂ W K n φ
    Orientation.map (Fin n) (fiberEquiv G f₁ f₂ u hp a ha W K hreg hK z x t.val).toLinearEquiv
      (KernelOrientationPathTransport.actualOrientation A V e (n := n) (by simp) s (x,t)) =
      KernelOrientationPathTransport.actualOrientation A V e (n := n) (by simp) s (onRetained u K hK z x,t) := by
  intro A e
  let f := fun z : Circle => (onRetained u K hK z x,t)
  have hf : Continuous f := (continuous_onRetained u K hK x).prodMk continuous_const
  have h1 : f 1 = (x,t) := by rw [show f 1 = (onRetained u K hK 1 x,t) from rfl,onRetained_one]
  let q := fun z : Circle => fiberEquiv G f₁ f₂ u hp a ha W K hreg hK z x t.val
  have hq1 (v : (A (x,t)).ker) : (q 1 v).val = v.val := by
    rw [fiberEquiv_apply,JoinedKernelCircleAction.shiftLinear_one]
  have hq (v : (A (x,t)).ker) : Continuous (fun z : Circle => (q z v).val) := by
    change Continuous (fun z : Circle =>
      ((v.val.1.1,(z : ℂ) • v.val.1.2),v.val.2))
    fun_prop
  exact KernelOrientationPathTransport.preserves_actual_orientation_of_anchor
    A V e (n := n) (by simp) H hbase hφ s hs f hf 1 (x,t) h1 q hq1 hq z

end IndexTheory.Index.RetainedJoinedCircleOrientation
#lint- only unusedArguments simpNF checkType synTaut
