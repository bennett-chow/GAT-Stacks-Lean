/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-! # Commuting complete vector fields generate a smooth action (statement)

Let `V i`, `i : ι` (finite), be smooth vector fields on a boundaryless smooth manifold `M`, and
let `U ⊆ M` be open. Suppose that the Lie brackets `[V i, V j]` vanish on `U` and that every
`V i` is complete in `U`: through every point of `U` there is a global integral curve of `V i`
that stays in `U`. Then the flows `φⁱ` of the `V i` commute on `U`, and
`Φ(x, v) = φ^{i₁}_{v i₁} ∘ ⋯ ∘ φ^{iₙ}_{v iₙ} (x)` is an action of `ι → ℝ` on `U`, jointly smooth
on `U × (ι → ℝ)` (smooth dependence on initial data), with `∂ᵥΦ · b = Σ bᵢ V i`. This is the
classical theorem on commuting flows and the fundamental theorem on flows (Lee,
*Introduction to Smooth Manifolds*, 2nd ed., Chapter 9).

`CommutingFlowActionStatement` records the statement as a named child; no proof is given here.
-/

set_option autoImplicit false

open Set
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Manifold

universe u

/-- **Commuting complete fields give a smooth action.** Smooth vector fields `V i` (`i : ι`
finite) with vanishing brackets on an open set `U`, each complete in `U`, generate a smooth action
`Φ` of `ι → ℝ` on `U` with `∂ᵥΦ · b = Σ bᵢ V i`. -/
def CommutingFlowActionStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (ι : Type) [Fintype ι] (V : ι → (x : M) → TangentSpace I x) (U : Set M),
    IsOpen U →
    (∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, V i x⟩ : TangentBundle I M)) →
    (∀ i j, ∀ x ∈ U, VectorField.mlieBracket I (V i) (V j) x = 0) →
    (∀ i, ∀ x ∈ U, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (V i) ∧ ∀ t, γ t ∈ U) →
    ∃ Φ : M → (ι → ℝ) → M,
      (∀ x ∈ U, Φ x 0 = x) ∧
      (∀ x ∈ U, ∀ v, Φ x v ∈ U) ∧
      (∀ x ∈ U, ∀ v w, Φ (Φ x v) w = Φ x (v + w)) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ι → ℝ)) I ∞ (fun p : M × (ι → ℝ) => Φ p.1 p.2) (U ×ˢ univ) ∧
      (∀ x ∈ U, ∀ v b : ι → ℝ,
        mfderiv 𝓘(ℝ, ι → ℝ) I (Φ x) v b = ∑ i, b i • V i (Φ x v))

end RicciFlow.Analysis.Manifold
