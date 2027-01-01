import IndexTheory.FredholmOrientation.OrientationCoverAction
import Mathlib.Tactic.Linter

/-! Continuous sections of the actual orbit quotient of the original kernel
orientation cover. This is explicit descent data, without claiming that an
arbitrary free topological action supplies a moduli atlas. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.FredholmOrientation.DescendedOrientationSection

open Bundle IndexTheory.Index
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F V ι Γ : Type*} [TopologicalSpace B] [Group Γ] [MulAction Γ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The SAME continuous field descends through the original base and cover
orbit quotients, with its projection and every representative value retained.
Continuity of the full lifted group action is not needed for this section
statement; the quotient topologies and original section suffice. -/
theorem of_invariant
    (A : B → E →L[ℝ] F) (Z : VectorBundleCore ℝ B V ι)
    (e : ∀ b, V ≃L[ℝ] (A b).ker) {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (ρ : Γ →* E ≃ₗᵢ[ℝ] E) (τ : Γ →* F ≃ₗᵢ[ℝ] F)
    (hinter : ∀ (g : Γ) b v, A (g • b) (ρ g v) = τ g (A b v))
    (o : ∀ b, Orientation ℝ (A b).ker (Fin n))
    (ho : Continuous (GivenKernelOrientationSection.sectionRay A Z e hdim o))
    (hinv : ∀ (g : Γ) b,
      Orientation.map (Fin n)
        (RegularKernelOrientationTransport.kernelEquiv (A b) (A (g • b))
          (ρ g).toContinuousLinearEquiv (τ g).toContinuousLinearEquiv
          (hinter g b)).toLinearEquiv (o b) = o (g • b)) :
    let C := KernelOrientationCover.core Z hdim
    let act := OrientationCoverAction.action A Z e hdim ρ τ hinter
    letI := act
    ∃ s : Quotient (MulAction.orbitRel Γ B) → Quotient (MulAction.orbitRel Γ C.TotalSpace),
      Continuous s ∧
      (∀ b, s (Quotient.mk _ b) =
        Quotient.mk _ (GivenKernelOrientationSection.sectionRay A Z e hdim o b)) ∧
      ∀ q, OrbitSectionDescent.descend C.proj
        (OrientationCoverAction.projection_equivariant A Z e hdim ρ τ hinter) (s q) = q := by
  let C := KernelOrientationCover.core Z hdim
  let act := OrientationCoverAction.action A Z e hdim ρ τ hinter
  let : MulAction Γ C.TotalSpace := act
  let s := GivenKernelOrientationSection.sectionRay A Z e hdim o
  have hs : ∀ (g : Γ) b, s (g • b) = g • s b :=
    OrientationCoverAction.section_equivariant A Z e hdim ρ τ hinter o hinv
  refine ⟨OrbitSectionDescent.descend s hs, OrbitSectionDescent.continuous_descend s hs ho,
    (fun _ => rfl), ?_⟩
  exact OrbitSectionDescent.section_descend s C.proj hs
    (OrientationCoverAction.projection_equivariant A Z e hdim ρ τ hinter) (fun _ => rfl)

end IndexTheory.FredholmOrientation.DescendedOrientationSection

#lint- only unusedArguments simpNF checkType synTaut
