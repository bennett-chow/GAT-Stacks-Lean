import IndexTheory.Index.GivenKernelOrientationSection
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.KernelOrientationPathTransport
open Module Set Topology Bundle
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F V ι : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : B → E →L[ℝ] F) (Z : VectorBundleCore ℝ B V ι)
  (e : ∀ b, V ≃L[ℝ] (A b).ker) {n : ℕ} (hdim : finrank ℝ V = n)

/-- Recover the genuine kernel orientation from a section of the actual
given orientation cover; no new choice of a fiber model is made. -/
def actualOrientation
    (s : B → (KernelOrientationCover.core Z hdim).TotalSpace) (b : B) :
    Orientation ℝ (A b).ker (Fin n) :=
  Orientation.map (Fin n) (e b).toLinearEquiv (s b).2

omit A e in
theorem section_eta
    (s : B → (KernelOrientationCover.core Z hdim).TotalSpace)
    (hs : ∀ b, (KernelOrientationCover.core Z hdim).proj (s b) = b) (b : B) :
    s b = ⟨b,(s b).2⟩ :=
  congrArg (fun x : B => (⟨x,(s b).2⟩ : (KernelOrientationCover.core Z hdim).TotalSpace)) (hs b)

/-- A connected parameter family of actual fiber equivalences, equal to the
identity at one parameter and continuous on original ambient vectors,
preserves the orientation from a genuine global section. Covering uniqueness
is applied only after proving continuity of the transported actual rays. -/
theorem preserves_actual_orientation
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ b v, (H ⟨b,v⟩).val.2 = (e b v : E))
    (s : C(B, (KernelOrientationCover.core Z hdim).TotalSpace))
    (hs : ∀ b, (KernelOrientationCover.core Z hdim).proj (s b) = b)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → B) (hf : Continuous f) (x₀ : X)
    (q : ∀ x, (A (f x₀)).ker ≃L[ℝ] (A (f x)).ker)
    (hq₀ : q x₀ = ContinuousLinearEquiv.refl ℝ (A (f x₀)).ker)
    (hq : ∀ v : (A (f x₀)).ker, Continuous (fun x : X => (q x v : E)))
    (x : X) :
    Orientation.map (Fin n) (q x).toLinearEquiv
      (actualOrientation A Z e hdim s (f x₀)) = actualOrientation A Z e hdim s (f x) := by
  let k (y : X) : V ≃L[ℝ] (A (f y)).ker := (e (f x₀)).trans (q y)
  have hk : Continuous (fun y : X => (A (f y)).ker.subtypeL.comp (k y).toContinuousLinearMap) := by
    apply continuous_clm_apply.mpr
    intro v
    exact hq (e (f x₀) v)
  let o₀ : Orientation ℝ V (Fin n) := (s (f x₀)).2
  let Γ := GivenKernelOrientationSection.alongSection A Z e hdim f
    (fun y => Orientation.map (Fin n) (k y).toLinearEquiv o₀)
  have hΓ : Continuous Γ := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact GivenKernelOrientationSection.continuousAt_along_of_frame A Z e hdim
      H hbase he f hf y k hk _ o₀ (fun _ => rfl)
  have hk₀ : k x₀ = e (f x₀) := by
    apply ContinuousLinearEquiv.ext
    funext v
    change q x₀ (e (f x₀) v) = e (f x₀) v
    rw [hq₀]
    rfl
  have h0 : Γ x₀ = s (f x₀) := by
    calc
      Γ x₀ = (⟨f x₀,o₀⟩ : (KernelOrientationCover.core Z hdim).TotalSpace) := by
        apply congrArg (fun o : Orientation ℝ V (Fin n) =>
          (⟨f x₀,o⟩ : (KernelOrientationCover.core Z hdim).TotalSpace))
        change Orientation.map (Fin n) (e (f x₀)).symm.toLinearEquiv
          (Orientation.map (Fin n) (k x₀).toLinearEquiv o₀) = o₀
        rw [hk₀]
        exact (Orientation.map (Fin n) (e (f x₀)).toLinearEquiv).symm_apply_apply o₀
      _ = s (f x₀) := (section_eta Z hdim s hs (f x₀)).symm
  have hproj : (KernelOrientationCover.core Z hdim).proj ∘ Γ =
      (KernelOrientationCover.core Z hdim).proj ∘ (s ∘ f) := by
    funext y
    exact (hs (f y)).symm
  have heq := (KernelOrientationCover.isCoveringMap Z hdim).eq_of_comp_eq
    hΓ (s.continuous.comp hf) hproj x₀ h0
  have hraw := congrArg (fun z : (KernelOrientationCover.core Z hdim).TotalSpace => z.2)
    (congrFun heq x)
  have hor := congrArg (Orientation.map (Fin n) (e (f x)).toLinearEquiv) hraw
  change (Orientation.map (Fin n) (e (f x)).toLinearEquiv)
    ((Orientation.map (Fin n) (e (f x)).toLinearEquiv).symm
      (Orientation.map (Fin n) (k x).toLinearEquiv o₀)) = _ at hor
  rw [Equiv.apply_symm_apply] at hor
  change ((Orientation.map (Fin n) (e (f x₀)).toLinearEquiv).trans
    (Orientation.map (Fin n) (q x).toLinearEquiv)) o₀ = _
  rw [StableOrientationChoice.orientation_map_trans]
  exact hor

/-- A version anchored at the original base point, with the identity tested
on actual ambient representatives. No dependent carrier is silently replaced. -/
theorem preserves_actual_orientation_of_anchor
    (H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (hbase : ∀ z, (H z).val.1 = z.1)
    (he : ∀ b v, (H ⟨b,v⟩).val.2 = (e b v : E))
    (s : C(B, (KernelOrientationCover.core Z hdim).TotalSpace))
    (hs : ∀ b, (KernelOrientationCover.core Z hdim).proj (s b) = b)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → B) (hf : Continuous f) (x₀ : X) (b₀ : B) (hb₀ : f x₀ = b₀)
    (q : ∀ x, (A b₀).ker ≃L[ℝ] (A (f x)).ker)
    (hq₀ : ∀ v, (q x₀ v : E) = (v : E))
    (hq : ∀ v : (A b₀).ker, Continuous (fun x : X => (q x v : E)))
    (x : X) :
    Orientation.map (Fin n) (q x).toLinearEquiv
      (actualOrientation A Z e hdim s b₀) = actualOrientation A Z e hdim s (f x) := by
  subst b₀
  have hi : q x₀ = ContinuousLinearEquiv.refl ℝ (A (f x₀)).ker := by
    apply ContinuousLinearEquiv.ext
    funext v
    apply Subtype.ext
    exact hq₀ v
  exact preserves_actual_orientation A Z e hdim H hbase he s hs f hf x₀ q hi hq x

end IndexTheory.Index.KernelOrientationPathTransport
#lint- only unusedArguments simpNF checkType synTaut
