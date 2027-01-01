import IndexTheory.FredholmOrientation.CommonNeighborhoodData
import IndexTheory.FredholmOrientation.LocalRegularField
import IndexTheory.FredholmOrientation.ActualField
import Mathlib.Tactic.Linter

/-! Construct an actual oriented regular kernel bundle using analytic data
only on the retained base, near a compact
invariant set. Neither stabilizers, a kernel bundle, an orientation, nor an
orientation-equivariance hypothesis is supplied by the caller. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.LocalRegularNeighborhoodField

open Module Set Topology Bundle IndexTheory.Index
open scoped ContDiff
open LevelSetFredholmCriticalValues

variable {P E F Z Γ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]

/-- The open neighborhood is relative to the original regular solution
locus B. Its image in the ambient configuration space is the literal base
of the returned kernel bundle. Empty compact sets are included. -/
theorem exists_invariant
    (G : P × E → F) (D : P × E → E →L[ℂ] F)
    (f₁ f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (hG : ContDiff ℝ ∞ G) (B : Set (P × E))
    (hslice : ∀ x ∈ B, (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) =
      (D x).restrictScalars ℝ)
    (hsplit : ∀ x ∈ B, ∃ S : F →L[ℝ] P × E,
      (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hD : ∀ x ∈ B, (D x).IsFredholm)
    (hsecond : ∀ x ∈ B, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (complexIndex : ℤ) (hcomplexIndex : ∀ x ∈ B, (D x).toLinearMap.index = complexIndex)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    [MulAction Γ B] [ContinuousSMul Γ B]
    (hzero : ∀ x ∈ B, G x = 0)
    (η : Z) (hlevel : ∀ x ∈ B, f₁ x = η)
    (hη : η ∈ regularValuesWithin G f₁ B 0)
    (hb : ∀ x ∈ B, (restrictedDerivative G f₂ x).IsFredholm)
    (hc : ∀ x ∈ B, IsCompactOperator (fderiv ℝ f₁ x - fderiv ℝ f₂ x))
    (realIndex : ℤ) (hrealIndex : ∀ x ∈ B, (restrictedDerivative G f₂ x).toLinearMap.index = realIndex)
    (K : Set B) (hK : IsCompact K)
    (hKinvariant : ∀ (g : Γ) x, x ∈ K → g • x ∈ K) :
    ∃ N : Set B, IsOpen N ∧ K ⊆ N ∧
      (∀ (g : Γ) x, g • x ∈ N ↔ x ∈ N) ∧
      ActualField.Exists
        (fun x : (Subtype.val '' N : Set (P × E)) =>
          (fderiv ℝ G x.val).prod (fderiv ℝ f₁ x.val)) realIndex := by
  classical
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hDB : Continuous (fun x : B => D x.val) :=
      LocalCurvatureReference.continuous_slice G D hG B hslice
    obtain ⟨W, hW, U, hU, N, hN, hKN, hNinv, hcomplex, hreal⟩ :=
      CommonNeighborhoodData.exists_invariant G D f₁ f₂ hG h₁ h₂ B hDB
        hD hb hc hsplit K hK hKinvariant
    let : FiniteDimensional ℝ W := hW
    let : FiniteDimensional ℂ U := hU
    let O : Set (P × E) := Subtype.val '' N
    have hOB : O ⊆ B := by rintro x ⟨y, _, rfl⟩; exact y.property
    have hdata : ∀ x ∈ O, ∀ t ∈ Icc (0 : ℝ) 1,
        (∃ R : Z →L[ℝ] (fderiv ℝ G x).ker × W,
          (CompactFredholmStabilization.augmented W
            (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).comp R = ContinuousLinearMap.id ℝ Z) ∧
        FiniteDimensional ℝ (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).ker ∧
        (finrank ℝ (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f₁ f₂ x t)).ker : ℤ) =
            realIndex + finrank ℝ W := by
      rintro x ⟨y, hy, rfl⟩ t ht
      obtain ⟨R, hR⟩ := hreal y hy t ht
      have hf := RestrictedCurvatureHomotopy.fredholm_index G f₁ f₂ y.val
        (hb y.val y.property) (hc y.val y.property) t
      have hs : Function.Surjective (CompactFredholmStabilization.augmented W
          (RestrictedCurvatureHomotopy.family G f₁ f₂ y.val t)) := fun z =>
        ⟨R z, congrArg (fun A : Z →L[ℝ] Z => A z) hR⟩
      refine ⟨⟨R, hR⟩, CompactFredholmStabilization.finiteDimensional_augmented_kernel W _ hf.1, ?_⟩
      rw [CompactFredholmStabilization.stabilized_kernel_dimension W _ hf.1 hs,
        hf.2, hrealIndex y.val y.property]
    obtain ⟨n, V, H, φ, hφ, hbase, _⟩ := JoinedCurvatureKernelFamily.of_common_data
      G f₁ f₂ hG h₁ h₂ O W (fun x hx => hsplit x (hOB hx))
      (realIndex + finrank ℝ W) hdata
    have hs (x : O) : ∃ S : F →L[ℂ] E × U,
        (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp S =
          ContinuousLinearMap.id ℂ F := by
      rcases x with ⟨x, hx⟩
      obtain ⟨y, hy, rfl⟩ := hx
      exact hcomplex y hy
    choose S hS using hs
    have honto (x : O) : Function.Surjective
        ((restrictedDerivative G f₂ x.val).coprod W.subtypeL) := by
      obtain ⟨⟨R, hR⟩, _, _⟩ := hdata x.val x.property 0 (by simp)
      rw [RestrictedCurvatureHomotopy.family_zero] at hR
      exact fun z => ⟨R z, congrArg (fun A : Z →L[ℝ] Z => A z) hR⟩
    have hf₁ (x : O) : (restrictedDerivative G f₁ x.val).IsFredholm ∧
        (restrictedDerivative G f₁ x.val).toLinearMap.index = realIndex := by
      have ht := RestrictedCurvatureHomotopy.fredholm_index G f₁ f₂ x.val
        (hb x.val (hOB x.property)) (hc x.val (hOB x.property)) 1
      rw [RestrictedCurvatureHomotopy.family_one] at ht
      exact ⟨ht.1, ht.2.trans (hrealIndex x.val (hOB x.property))⟩
    obtain ⟨_, _, _, k, _, ZK, HK, eK, _, oK, hKe, hKb, hindex, _, _, hcont, _⟩ :=
      LocalRegularField.of_reference G D f₁ f₂ L hG O
        (fun x hx => hslice x (hOB hx)) (fun x hx => hsplit x (hOB hx))
        (fun x hx => hD x (hOB hx)) (fun x hx => hsecond x (hOB hx))
        complexIndex (fun x hx => hcomplexIndex x (hOB hx)) T3 hr hl W
        ⟨x₀.val, ⟨x₀, hKN hx₀, rfl⟩⟩ honto U S hS n V H φ hφ hbase h₁ η
        (fun x hx hz hfx => hη x (hOB hx) hz hfx)
        (fun x hx => ⟨hzero x (hOB hx), hlevel x (hOB hx)⟩)
        (fun x => (hf₁ x).1) realIndex (fun x => (hf₁ x).2)
    exact ⟨N, hN, hKN, hNinv, k, ZK, HK, eK, oK, hKe, hKb, (fun _ => hindex), hcont⟩
  · have hempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨∅, isOpen_empty, by simp [hempty], (by intro g x; simp), ?_⟩
    let : IsEmpty ↥(Subtype.val '' (∅ : Set B)) := ⟨fun x => by
      obtain ⟨y, hy, _⟩ := x.property
      exact hy⟩
    exact ActualField.of_empty _ realIndex

end IndexTheory.FredholmOrientation.LocalRegularNeighborhoodField

#lint- only unusedArguments simpNF checkType synTaut
