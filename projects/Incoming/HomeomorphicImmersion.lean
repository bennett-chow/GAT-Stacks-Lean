/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted transport of the projective chart test.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointchartsplit
import DifferentialGeometry.Topology.Manifold.Homeomorph.Transport

/-! # Projective coordinates in a transported complex atlas

In the pullback chart at a point of the new space, the inverse chart
followed by the original homeomorphism is the old inverse chart.
Thus the coordinate functions and their derivatives are unchanged.
-/

noncomputable section

open Manifold CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

variable {F V S : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [TopologicalSpace S]

/-- Transport the complex atlas and the projective immersion along the
given homeomorphism, with the same points and stalk evaluations. -/
theorem homeomorphic_immersion {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}}
    (i : X ⟶ Proj 𝒜) {β : Type*} (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (m : V → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    (hi : nativeDiscPointImmersion 𝒜 i v hv F m ε) (e : S ≃ₜ V) :
    ∃ _ : ChartedSpace F S, ∃ _ : IsManifold 𝓘(ℂ, F) ∞ S,
      nativeDiscPointImmersion 𝒜 i v hv F (fun y : S => m (e y)) (fun y => ε (e y)) := by
  let : ChartedSpace F S :=
    DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := F) e
  refine ⟨inferInstance, DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback
    (I := 𝓘(ℂ, F)) (n := ∞) e, ?_⟩
  intro x c
  let p := (chartAt F (e x)).symm
  have he : e ∘ c.symm = (p : F → V) := by
    funext t
    exact e.apply_symm_apply (p t)
  let test := fun q : F → V =>
    ∃ b, nativeDiscRegularPatch 𝒜 i v hv (m ∘ q) (fun t => ε (q t)) (c x) b ∧
      let Z := fun t l => nativeDiscPatchEval 𝒜 i (m ∘ q) (fun w => ε (q w)) (v b)
        (Away.isLocalizationElem (hv b) (hv l)) t
      Function.Injective (fderiv ℂ Z (c x))
  change test (e ∘ c.symm)
  rw [he]
  exact hi (e x)

end MMPCheck

end
