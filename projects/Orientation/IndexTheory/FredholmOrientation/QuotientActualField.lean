import IndexTheory.FredholmOrientation.DescendedOrientationSection
import Mathlib.Tactic.Linter

/-! Public quotient-field package: the actual whole kernel bundle and its
continuous invariant orientation, together with a continuous section of the
original orientation-cover orbit quotient. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.QuotientActualField

open Bundle IndexTheory.Index
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F Γ : Type*} [TopologicalSpace B] [Group Γ] [MulAction Γ B]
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
      (∀ (g : Γ) b,
        Orientation.map (Fin n)
          (RegularKernelOrientationTransport.kernelEquiv (A b) (A (g • b))
            (ρ g).toContinuousLinearEquiv (τ g).toContinuousLinearEquiv
            (hinter g b)).toLinearEquiv (o b) = o (g • b)) ∧
      (let hdim : Module.finrank ℝ (Fin n → ℝ) = n := by simp
       let C := KernelOrientationCover.core Z hdim
       let act := OrientationCoverAction.action A Z e hdim ρ τ hinter
       letI := act
       ∃ s : Quotient (MulAction.orbitRel Γ B) → Quotient (MulAction.orbitRel Γ C.TotalSpace),
         Continuous s ∧
         (∀ b, s (Quotient.mk _ b) =
           Quotient.mk _ (GivenKernelOrientationSection.sectionRay A Z e hdim o b)) ∧
         ∀ q, OrbitSectionDescent.descend C.proj
           (OrientationCoverAction.projection_equivariant A Z e hdim ρ τ hinter) (s q) = q)

/-- Descent preserves the original field and every bundle witness. -/
theorem of_equivariant
    (A : B → E →L[ℝ] F) (ind : ℤ)
    (ρ : Γ →* E ≃ₗᵢ[ℝ] E) (τ : Γ →* F ≃ₗᵢ[ℝ] F)
    (hinter : ∀ (g : Γ) b v, A (g • b) (ρ g v) = τ g (A b v))
    (hfield : EquivariantActualField.Exists A ind ρ τ hinter) :
    Exists A ind ρ τ hinter := by
  obtain ⟨n, Z, H, e, o, he, hbase, hn, ho, hinv⟩ := hfield
  exact ⟨n, Z, H, e, o, he, hbase, hn, ho, hinv,
    DescendedOrientationSection.of_invariant A Z e (by simp) ρ τ hinter o ho hinv⟩

/-- Forgetting descent recovers the same equivariant actual-field contract. -/
theorem to_equivariant
    (A : B → E →L[ℝ] F) (ind : ℤ)
    (ρ : Γ →* E ≃ₗᵢ[ℝ] E) (τ : Γ →* F ≃ₗᵢ[ℝ] F)
    (hinter : ∀ (g : Γ) b v, A (g • b) (ρ g v) = τ g (A b v))
    (hfield : Exists A ind ρ τ hinter) : EquivariantActualField.Exists A ind ρ τ hinter := by
  obtain ⟨n, Z, H, e, o, he, hbase, hn, ho, hinv, _⟩ := hfield
  exact ⟨n, Z, H, e, o, he, hbase, hn, ho, hinv⟩

end IndexTheory.FredholmOrientation.QuotientActualField

#lint- only unusedArguments simpNF checkType synTaut
