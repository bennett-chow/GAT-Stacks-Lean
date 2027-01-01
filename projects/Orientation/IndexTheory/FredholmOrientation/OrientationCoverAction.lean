import IndexTheory.FredholmOrientation.EquivariantActualField
import IndexTheory.FredholmOrientation.OrbitSectionDescent
import Mathlib.Tactic.Linter

/-! The action on the original kernel orientation cover, constructed from
literal ambient intertwining and the same bounded fiber maps. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.OrientationCoverAction

open Bundle IndexTheory.Index
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F V ι Γ : Type*} [TopologicalSpace B] [Group Γ] [MulAction Γ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : B → E →L[ℝ] F) (Z : VectorBundleCore ℝ B V ι)
  (e : ∀ b, V ≃L[ℝ] (A b).ker) {n : ℕ} (hdim : Module.finrank ℝ V = n)
  (ρ : Γ →* E ≃ₗᵢ[ℝ] E) (τ : Γ →* F ≃ₗᵢ[ℝ] F)
  (hinter : ∀ (g : Γ) b v, A (g • b) (ρ g v) = τ g (A b v))

omit [FiniteDimensional ℝ V] [TopologicalSpace B] in
/-- The literal ambient action expressed in the retained finite model. -/
def modelTransport (g : Γ) (b : B) : V ≃L[ℝ] V :=
  ((e b).trans (RegularKernelOrientationTransport.kernelEquiv (A b) (A (g • b))
    (ρ g).toContinuousLinearEquiv (τ g).toContinuousLinearEquiv (hinter g b))).trans
      (e (g • b)).symm

omit [FiniteDimensional ℝ V] [TopologicalSpace B] in
theorem ambient_modelTransport (g : Γ) (b : B) (v : V) :
    (e (g • b) (modelTransport A e ρ τ hinter g b v) : E) = ρ g (e b v : E) := by
  change ((e (g • b)) ((e (g • b)).symm _) : E) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

omit [FiniteDimensional ℝ V] [TopologicalSpace B] in
theorem modelTransport_one (b : B) :
    modelTransport A e ρ τ hinter 1 b = ContinuousLinearEquiv.refl ℝ V := by
  ext v
  apply (e ((1 : Γ) • b)).injective
  apply Subtype.ext
  change ((e ((1 : Γ) • b)) ((e ((1 : Γ) • b)).symm _) : E) = (e ((1 : Γ) • b) v : E)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change ρ 1 (e b v : E) = (e ((1 : Γ) • b) v : E)
  simp only [map_one, LinearIsometryEquiv.coe_one, id_eq]
  exact congrArg (fun c => (e c v : E)) (one_smul Γ b).symm

omit [FiniteDimensional ℝ V] [TopologicalSpace B] in
theorem modelTransport_mul (g h : Γ) (b : B) :
    modelTransport A e ρ τ hinter (g * h) b =
      (modelTransport A e ρ τ hinter h b).trans (modelTransport A e ρ τ hinter g (h • b)) := by
  ext v
  apply (e ((g * h) • b)).injective
  apply Subtype.ext
  change (e ((g * h) • b) (modelTransport A e ρ τ hinter (g * h) b v) : E) =
    (e ((g * h) • b) (modelTransport A e ρ τ hinter g (h • b)
      (modelTransport A e ρ τ hinter h b v)) : E)
  rw [ambient_modelTransport]
  conv_rhs => rw [mul_smul]
  rw [ambient_modelTransport, ambient_modelTransport]
  rw [map_mul]
  rfl

/-- The actual kernel action on the genuine orientation-cover total space. -/
abbrev action : MulAction Γ (KernelOrientationCover.core Z hdim).TotalSpace where
  smul g y := ⟨g • y.1, Orientation.map (Fin n)
    (modelTransport A e ρ τ hinter g y.1).toLinearEquiv y.2⟩
  one_smul := by
    rintro ⟨b, o⟩
    change (⟨(1 : Γ) • b, Orientation.map (Fin n)
      (modelTransport A e ρ τ hinter 1 b).toLinearEquiv o⟩ :
      Bundle.TotalSpace (Orientation ℝ V (Fin n)) (fun _ : B => Orientation ℝ V (Fin n))) = ⟨b, o⟩
    simp only [modelTransport_one, one_smul]
    congr 1
    exact congrArg (fun f => f o) (Orientation.map_refl (R := ℝ) (M := V) (Fin n))
  mul_smul := by
    intro g h y
    rcases y with ⟨b, o⟩
    change (⟨(g * h) • b, Orientation.map (Fin n)
      (modelTransport A e ρ τ hinter (g * h) b).toLinearEquiv o⟩ :
      Bundle.TotalSpace (Orientation ℝ V (Fin n)) (fun _ : B => Orientation ℝ V (Fin n))) =
      ⟨g • h • b, Orientation.map (Fin n)
        (modelTransport A e ρ τ hinter g (h • b)).toLinearEquiv
        (Orientation.map (Fin n) (modelTransport A e ρ τ hinter h b).toLinearEquiv o)⟩
    simp only [modelTransport_mul, mul_smul]
    congr 1
    exact congrArg (fun f => f o)
      (StableOrientationChoice.orientation_map_trans (Fin n)
        (modelTransport A e ρ τ hinter h b).toLinearEquiv
        (modelTransport A e ρ τ hinter g (h • b)).toLinearEquiv).symm

/-- The original orientation-cover projection is equivariant. -/
theorem projection_equivariant (g : Γ) (y : (KernelOrientationCover.core Z hdim).TotalSpace) :
    letI := action A Z e hdim ρ τ hinter
    (KernelOrientationCover.core Z hdim).proj (g • y) =
      g • (KernelOrientationCover.core Z hdim).proj y := rfl

/-- Invariance of actual orientations is exactly equivariance of their
section in the SAME orientation cover. -/
theorem section_equivariant
    (o : ∀ b, Orientation ℝ (A b).ker (Fin n))
    (ho : ∀ (g : Γ) b,
      Orientation.map (Fin n)
        (RegularKernelOrientationTransport.kernelEquiv (A b) (A (g • b))
          (ρ g).toContinuousLinearEquiv (τ g).toContinuousLinearEquiv
          (hinter g b)).toLinearEquiv (o b) = o (g • b))
    (g : Γ) (b : B) :
    letI := action A Z e hdim ρ τ hinter
    GivenKernelOrientationSection.sectionRay A Z e hdim o (g • b) =
      g • GivenKernelOrientationSection.sectionRay A Z e hdim o b := by
  change (⟨g • b, _⟩ : (KernelOrientationCover.core Z hdim).TotalSpace) = ⟨g • b, _⟩
  congr 1
  dsimp only [GivenKernelOrientationSection.sectionRay]
  rw [← ho g b]
  simp only [modelTransport, ContinuousLinearEquiv.trans_toLinearEquiv,
    ← StableOrientationChoice.orientation_map_trans]
  simp only [Equiv.trans_apply]
  apply congrArg
  apply congrArg
  exact (Equiv.apply_symm_apply (Orientation.map (Fin n) (e b).toLinearEquiv) (o b)).symm


end IndexTheory.FredholmOrientation.OrientationCoverAction

#lint- only unusedArguments simpNF checkType synTaut
