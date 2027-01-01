import IndexTheory.FredholmOrientation.ComplexStabilizerNeighborhood
import IndexTheory.FredholmOrientation.CommonNeighborhoodStabilizer
import IndexTheory.FredholmOrientation.InvariantNeighborhood
import Mathlib.Tactic.Linter

/-! Simultaneous real and complex stabilization on one invariant open
neighborhood in a prescribed configuration locus. All subtypes retain their
original ambient points; the invariant neighborhood is relative to that
locus, which need not be open in the ambient Banach space. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.FredholmOrientation.CommonNeighborhoodData

open Set Topology IndexTheory.Index
open scoped ContDiff

variable {P E F Z Γ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace (P × E)] [CompleteSpace Z]
  [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]

/-- Construct both retained stabilizers near a compact invariant subset of
the original locus. The return value includes openness in that locus, literal
ambient containment, invariance, and actual bounded right inverses for both
the complex reference and every time of the real curvature homotopy. -/
theorem exists_invariant
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (f₁ f₂ : P × E → Z)
    (hG : ContDiff ℝ ∞ G) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (B : Set (P × E)) [MulAction Γ B] [ContinuousSMul Γ B]
    (hD : Continuous (fun x : B => D x.val))
    (hf : ∀ x ∈ B, (D x).IsFredholm)
    (hb : ∀ x ∈ B, (LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).IsFredholm)
    (hc : ∀ x ∈ B, IsCompactOperator (fderiv ℝ f₁ x - fderiv ℝ f₂ x))
    (hsplit : ∀ x ∈ B, ∃ S : F →L[ℝ] P × E,
      (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (K : Set B) (hK : IsCompact K)
    (hKinvariant : ∀ (g : Γ) x, x ∈ K → g • x ∈ K) :
    ∃ W : Submodule ℝ Z, FiniteDimensional ℝ W ∧
    ∃ U : Submodule ℂ F, FiniteDimensional ℂ U ∧
    ∃ N : Set B, IsOpen N ∧ K ⊆ N ∧
      (∀ (g : Γ) x, g • x ∈ N ↔ x ∈ N) ∧
      (∀ x ∈ N, ∃ S : F →L[ℂ] E × U,
        (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp S =
          ContinuousLinearMap.id ℂ F) ∧
      (∀ x ∈ N, ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ R : Z →L[ℝ] (fderiv ℝ G x.val).ker × W,
          (CompactFredholmStabilization.augmented W
            (RestrictedCurvatureHomotopy.family G f₁ f₂ x.val t)).comp R =
              ContinuousLinearMap.id ℝ Z) := by
  obtain ⟨W, hW, O, hO, hKO, hreal⟩ :=
    CommonNeighborhoodStabilizer.exists_curvature_neighborhood G f₁ f₂ hG h₁ h₂
      (Subtype.val '' K) (hK.image continuous_subtype_val)
      (by rintro x ⟨y, _, rfl⟩; exact hb y.val y.property)
      (by rintro x ⟨y, _, rfl⟩; exact hc y.val y.property)
      (by rintro x ⟨y, _, rfl⟩; exact hsplit y.val y.property)
  obtain ⟨U, hU, V, hV, hKV, hcomplex⟩ :=
    ComplexStabilizerNeighborhood.exists_neighborhood (fun x : B => D x.val) hD K hK
      (fun x _ => hf x.val x.property)
  have hopen : IsOpen (V ∩ (Subtype.val ⁻¹' O : Set B)) :=
    hV.inter (hO.preimage continuous_subtype_val)
  have hcontains : K ⊆ V ∩ (Subtype.val ⁻¹' O : Set B) := by
    intro x hx
    exact ⟨hKV hx, hKO ⟨x, hx, rfl⟩⟩
  obtain ⟨N, hN, hKN, hNV, hNinv⟩ :=
    InvariantNeighborhood.exists_invariant_open hopen hcontains hKinvariant
  refine ⟨W, hW, U, hU, N, hN, hKN, hNinv, ?_, ?_⟩
  · intro x hx
    exact hcomplex x (hNV hx).1
  · intro x hx t ht
    exact hreal x.val (hNV hx).2 t ht

end IndexTheory.FredholmOrientation.CommonNeighborhoodData

#lint- only unusedArguments simpNF checkType synTaut
