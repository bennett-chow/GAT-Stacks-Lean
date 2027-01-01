import IndexTheory.FredholmOrientation.ActualField
import IndexTheory.FredholmOrientation.ConnectedActionOrientation
import Mathlib.Tactic.Linter

/-! Package the SAME continuous actual field together with its proved
connected-group invariance. Equivariance is an output, not an orientation
premise. This is the bundle-level input for quotient descent. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.EquivariantActualField

open Bundle IndexTheory.Index
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F Γ : Type*} [TopologicalSpace B]
  [Group Γ] [TopologicalSpace Γ] [MulAction Γ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Exists (A : B → E →L[ℝ] F) (ind : ℤ)
    (ρ : Γ →* E ≃ₗᵢ[ℝ] E) (τ : Γ →* F ≃ₗᵢ[ℝ] F)
    (hinter : ∀ (g : Γ) b v, A (g • b) (ρ g v) = τ g (A b v)) : Prop :=
  ∃ n : ℕ, ∃ Z : VectorBundleCore ℝ B (Fin n → ℝ) B,
    ∃ H : Z.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A,
    ∃ e : ∀ b, (Fin n → ℝ) ≃L[ℝ] (A b).ker,
    ∃ o : ∀ b, Orientation ℝ (A b).ker (Fin n),
      (∀ b v, (H ⟨b, v⟩).val.2 = (e b v : E)) ∧
      (∀ z, (H z).val.1 = z.1) ∧
      (∀ _b : B, (n : ℤ) = ind) ∧
      Continuous (GivenKernelOrientationSection.sectionRay A Z e (by simp) o) ∧
      ∀ (g : Γ) b,
        Orientation.map (Fin n)
          (RegularKernelOrientationTransport.kernelEquiv (A b) (A (g • b))
            (ρ g).toContinuousLinearEquiv (τ g).toContinuousLinearEquiv
            (hinter g b)).toLinearEquiv (o b) = o (g • b)

/-- Connectedness proves equivariance of the existing continuous field,
without changing its underlying bundle, fiber maps, or orientation. -/
theorem of_field [PreconnectedSpace Γ] [ContinuousSMul Γ B]
    (A : B → E →L[ℝ] F) (ind : ℤ)
    (ρ : Γ →* E ≃ₗᵢ[ℝ] E) (τ : Γ →* F ≃ₗᵢ[ℝ] F)
    (hρ : ∀ v, Continuous (fun g : Γ => ρ g v))
    (hinter : ∀ (g : Γ) b v, A (g • b) (ρ g v) = τ g (A b v))
    (hfield : ActualField.Exists A ind) : Exists A ind ρ τ hinter := by
  obtain ⟨n, Z, H, e, o, he, hbase, hn, ho⟩ := hfield
  refine ⟨n, Z, H, e, o, he, hbase, hn, ho, ?_⟩
  exact ConnectedActionOrientation.preserves A Z e H hbase he (by simp) o ho ρ τ hρ hinter

end IndexTheory.FredholmOrientation.EquivariantActualField

#lint- only unusedArguments simpNF checkType synTaut
