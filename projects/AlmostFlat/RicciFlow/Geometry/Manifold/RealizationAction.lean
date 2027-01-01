/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RealizationSymmetry
import DifferentialGeometry.Topology.Manifold.Quotient

/-! # The original group action in a coframe realization atlas

Every element acts by the same underlying map after the change of atlas.
The common coframe charts prove smoothness of this actual action and retain
its original constant coefficient transformation. No new action is chosen.
-/

noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry.Topology.Manifold
variable {P Q E H M Γ ι κ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ P H}
  [TopologicalSpace M] [ChartedSpace H M]
  [Group Γ] [MulAction Γ M] [ContMDiffConstSMul I 1 Γ M]

/-- The same coframe-preserving action is smooth in the realization atlas,
with exactly the same coefficient representation on every tangent vector. -/
theorem smooth_action_of_coframe_realization
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q 1)
    (hcover : ∀ x : M, ∃ i, x ∈ (f i).source)
    (omegaOld : ∀ x : M, TangentSpace I x →L[ℝ] E)
    (A : Γ → E ≃L[ℝ] E)
    (haction : ∀ a : Γ, ∀ x, (omegaOld (a • x)).comp
      (mfderiv I I (fun y : M => a • y) x) =
        (A a).toContinuousLinearMap.comp (omegaOld x)) :
    let _ := chartedSpaceOfOpenCover (fun i => (f i).toOpenPartialHomeomorph) hcover
    ∀ (omegaNew : ∀ x : M, TangentSpace 𝓘(ℝ, Q) x →L[ℝ] E),
      (∀ x, (omegaNew x).comp (mfderiv I 𝓘(ℝ, Q) (id : M → M) x) = omegaOld x) →
      ∀ (c : κ → PartialDiffeomorph 𝓘(ℝ, Q) 𝓘(ℝ, Q) M Q ∞),
        (∀ x : M, ∃ i, x ∈ (c i).source) →
        ∀ (theta : Q → Q →L[ℝ] E), ContDiff ℝ ∞ theta →
          (∀ i, ∀ z ∈ (c i).target, (theta z).IsInvertible) →
          (∀ i, ∀ x ∈ (c i).source,
            (theta (c i x)).comp (mfderiv 𝓘(ℝ, Q) 𝓘(ℝ, Q) (c i) x) = omegaNew x) →
          ContMDiffConstSMul 𝓘(ℝ, Q) ∞ Γ M ∧
            ∀ a : Γ, ∀ x, (omegaNew (a • x)).comp
              (mfderiv 𝓘(ℝ, Q) 𝓘(ℝ, Q) (fun y : M => a • y) x) =
                (A a).toContinuousLinearMap.comp (omegaNew x) := by
  let Φ (a : Γ) : Diffeomorph I I M M 1 :=
    { toEquiv := MulAction.toPerm a
      contMDiff_toFun := contMDiff_const_smul a
      contMDiff_invFun := contMDiff_const_smul a⁻¹ }
  have hΦ (a : Γ) (x : M) : (omegaOld (Φ a x)).comp (mfderiv I I (Φ a) x) =
      (A a).toContinuousLinearMap.comp (omegaOld x) := haction a x
  have hsame (a : Γ) := exists_same_smooth_symmetry_of_realization (κ := κ) f hcover
    omegaOld (Φ a) (A a) (hΦ a)
  let _ := chartedSpaceOfOpenCover (fun i => (f i).toOpenPartialHomeomorph) hcover
  dsimp only
  intro omegaNew hrel c hc theta htheta hinverse hchart
  have hs (a : Γ) := hsame a omegaNew hrel c hc theta htheta hinverse hchart
  constructor
  · refine ⟨fun a => ?_⟩
    obtain ⟨Ψ, hΨ, _, _⟩ := hs a
    have hh := Ψ.contMDiff
    rw [hΨ] at hh
    exact hh
  · intro a x
    obtain ⟨Ψ, hΨ, _, hform⟩ := hs a
    have he : (Ψ : M → M) = fun y => a • y := hΨ
    have hh := hform x
    change (omegaNew ((Ψ : M → M) x)).comp
      (mfderiv 𝓘(ℝ, Q) 𝓘(ℝ, Q) (Ψ : M → M) x) =
        (A a).toContinuousLinearMap.comp (omegaNew x) at hh
    rw [he] at hh
    exact hh

end DifferentialGeometry.Topology.Manifold
