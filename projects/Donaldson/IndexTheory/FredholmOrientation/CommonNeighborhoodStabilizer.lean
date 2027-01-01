import IndexTheory.Index.CompactVaryingKernelStabilization
import Mathlib.Tactic.Linter

/-! Retain the open neighborhoods in the existing finite-subcover
stabilization argument. The common finite subspace lies in the original
target, and works on an open set containing the whole compact set. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.CommonNeighborhoodStabilizer

open Set Topology IndexTheory.Index
open scoped ContDiff

/-- A monotone finite-stabilizer property that holds locally near a compact
set holds for one finite stabilizer on an open neighborhood of that set.
The proof also covers the empty set without a chosen base point. -/
theorem exists_common_of_local {B Z : Type*} [TopologicalSpace B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Set B) (hK : IsCompact K) (P : B → Submodule ℝ Z → Prop)
    (hmono : ∀ x V W, V ≤ W → P x V → P x W)
    (hloc : ∀ x ∈ K, ∃ O : Set B, IsOpen O ∧ x ∈ O ∧
      ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧ ∀ y ∈ O, P y W) :
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
      ∃ O : Set B, IsOpen O ∧ K ⊆ O ∧ ∀ y ∈ O, P y W := by
  classical
  choose O hO hx W hW hp using fun x : K => hloc x.val x.property
  have hc : K ⊆ ⋃ x : K, O x := by
    intro x hxK
    exact mem_iUnion.mpr ⟨⟨x, hxK⟩, hx ⟨x, hxK⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hO hc
  let V : Submodule ℝ Z := s.sup W
  let : ∀ x : K, FiniteDimensional ℝ (W x) := hW
  refine ⟨V, inferInstance, ⋃ y ∈ s, O y,
    isOpen_iUnion (fun y => isOpen_iUnion (fun _ => hO y)), hs, ?_⟩
  intro x hxO
  obtain ⟨y, hy⟩ := mem_iUnion.mp hxO
  obtain ⟨hys, hxy⟩ := mem_iUnion.mp hy
  exact hmono x (W y) V (Finset.le_sup (f := W) hys) (hp y x hxy)

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace (P × E)] [CompleteSpace Z]

/-- One finite real subspace stabilizes the literal varying tangent-kernel
curvature family on an open neighborhood times the entire closed homotopy
interval. This strengthens the compact-set producer by retaining its local
open sets; the kernel frames and inclusion maps are unchanged. -/
theorem exists_curvature_neighborhood
    (G : P × E → F) (f₁ f₂ : P × E → Z)
    (hG : ContDiff ℝ ∞ G) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (K : Set (P × E)) (hK : IsCompact K)
    (hb : ∀ x ∈ K, (LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).IsFredholm)
    (hc : ∀ x ∈ K, IsCompactOperator (fderiv ℝ f₁ x - fderiv ℝ f₂ x))
    (hsplit : ∀ x ∈ K, ∃ S : F →L[ℝ] P × E,
      (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F) :
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
      ∃ O : Set (P × E), IsOpen O ∧ K ⊆ O ∧
        ∀ x ∈ O, ∀ t ∈ Icc (0 : ℝ) 1,
          ∃ R : Z →L[ℝ] (fderiv ℝ G x).ker × W,
            (CompactFredholmStabilization.augmented W
              (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).comp R =
                ContinuousLinearMap.id ℝ Z := by
  let S : (P × E) → Submodule ℝ Z → Prop := fun x W =>
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ R : Z →L[ℝ] (fderiv ℝ G x).ker × W,
      (CompactFredholmStabilization.augmented W
        (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).comp R = ContinuousLinearMap.id ℝ Z
  apply exists_common_of_local K hK S
  · intro x V W hVW hv t ht
    obtain ⟨R, hR⟩ := hv t ht
    exact ⟨CompactFredholmStabilization.enlargeRightInverse hVW R,
      CompactFredholmStabilization.comp_enlargeRightInverse hVW _ R hR⟩
  · intro x₀ hx₀
    obtain ⟨R₀, hR₀⟩ := hsplit x₀ hx₀
    obtain ⟨W, hW, U, hU, hxU, hu⟩ := LocalUniformStabilization.curvature_neighborhood
      G x₀ R₀ hR₀ hG f₁ f₂ h₁ h₂ (hb x₀ hx₀) (hc x₀ hx₀)
    refine ⟨Subtype.val '' U,
      (MovingCurvatureHomotopy.isOpen_domain G x₀ R₀ hR₀ hG).isOpenMap_subtype_val U hU,
      ⟨⟨x₀, MovingCurvatureHomotopy.center_mem_domain G x₀ R₀ hR₀⟩, hxU, rfl⟩,
      W, hW, ?_⟩
    rintro x ⟨y, hy, rfl⟩ t ht
    obtain ⟨R, hR⟩ := hu y hy t ht
    exact ⟨CompactVaryingKernelStabilization.transportRightInverse
        (MovingCurvatureHomotopy.kernelEquiv G x₀ R₀ hR₀ y) W R,
      CompactVaryingKernelStabilization.comp_transportRightInverse _ _
        (MovingCurvatureHomotopy.kernelEquiv G x₀ R₀ hR₀ y)
        (MovingCurvatureHomotopy.family_identification G x₀ R₀ hR₀ f₁ f₂ (y, t)).symm W R hR⟩

end IndexTheory.FredholmOrientation.CommonNeighborhoodStabilizer

#lint- only unusedArguments simpNF checkType synTaut
