/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the prescribed volume.
-/
import AtlasTuple
import AtlasGram
import RootJacobian

/-! # The same adapted volume ratio on the prescribed regular locus

Use a reference metric on the prescribed atlas and its pullback on
the constructed one. At corresponding points the local unit is the
same. Both volume coefficients acquire the same nonzero Jacobian.
-/

noncomputable section

open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F U V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "IC" => 𝓘(ℂ, F)
local notation "II" => 𝓘(ℝ, F)

/-- Transfer the ratio law for every tuple and every incident patch,
without differentiating an arbitrary measurable density. -/
theorem atlas_ratio (b : V ≃ₘ⟮II, II⟯ U) (hb : ContMDiff IC IC ∞ b)
    {r : U → (Sℂ ⟶ X)}
    {Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis Iₙ ℂ F} {ℓ : ℕ} {W : X → X.Opens} {d : X → X.functionField}
    {H : X → (Sℂ ⟶ X) → ℝ} {C : ℝ} {h : SmoothRiemannianMetric II U} {R : V → ℝ}
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (hc : ∀ x, Nonempty (KltChart r E x)) (hℓ : 0 < ℓ)
    (hp : ∀ j x, r x (IsLocalRing.closedPoint ℂ) ∈ W j → 0 < H j (r x))
    (hr : IsKltRatio (r ∘ b) Q E ℓ W d H C (Diffeomorph.pullbackMetricCross h b) R) :
    IsKltRatio r Q E ℓ W d H C h (R ∘ b.symm) := by
  intro x
  obtain ⟨v, rfl⟩ := (show Function.Surjective (b : V → U) from b.surjective) x
  rw [Function.comp_apply, b.symm_apply_apply]
  refine ⟨(hr v).1, hc _, ?_⟩
  intro c j hj
  have hn := atlas_det_ne_zero b hb v
  let c' := atlasTuple hs b hb v hn c
  obtain ⟨hu, he⟩ := (hr v).2.2 c' j hj
  refine ⟨hu, ?_⟩
  intro a ha
  have he' := he a ha
  dsimp only [c', atlasTuple, Function.comp_apply] at he'
  rw [atlas_tuple_det hs b hb v c, atlas_gram E b hb h v,
    ← root_jacobian _ _ _ hℓ (hp j (b v) hj), ← mul_assoc] at he'
  exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)) he'

end MMPCheck
end
