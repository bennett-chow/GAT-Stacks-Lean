/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted specialization of Peng Lu's retained-open statement to a labelled curve.
-/
import CurveRetained

/-! # Nonempty target opens on a labelled curve

The inverse of the labelling homeomorphism maps the ordinary points of
the algebraic inverse image onto the retained open of the given manifold.
This supplies connectedness without changing the metric or heat rows.
-/

noncomputable section
open Set CategoryTheory AlgebraicGeometry Manifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- The original marked limit on the labelled manifold holds on the full
inverse image of every nonempty Zariski open of the target. -/
theorem labelled_retained {X X' : Scheme.{0}} [IsIntegral X] (π : X ⟶ X') [IsIso π]
    (s' : X' ⟶ Sℂ) (hj : HasProjectiveEmbedding (π ≫ s')) :
    let Y := OverPoint (π ≫ s')
    letI := ordinaryTopology (π ≫ s')
    letI := ordinaryTopology s'
    let m := fun y : Y => π (underlyingPoint (π ≫ s') y)
    let q := complexPointMap (π ≫ s') s' π rfl
    ∀ {Z : Type} [TopologicalSpace Z] (a : Z ≃ₜ Y) (p : Z → Y), (∀ z, a z = p z) →
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ∞ Z] [T2Space Z] [SigmaCompactSpace Z]
      {h : SmoothRiemannianMetric 𝓘(ℝ, F) Z} {T : ℝ} {G : ℝ → OverPoint s' → OverPoint s' → ℝ},
      nativeDiscPointRetained (m ∘ p) (q ∘ p) h T G →
        CurveRetained (m ∘ p) (q ∘ p) h T G := by
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  intro Y m q Z _ a p ha F _ _ _ _ _ _ _ h T G H O hO
  obtain ⟨Ω, he, hr⟩ := H O
  have := embedding_finite_type (π ≫ s') hj
  have : Nonempty (π ⁻¹ᵁ O) := by
    obtain ⟨x, hx⟩ := π.surjective (Classical.choice hO).val
    exact ⟨x, show π x ∈ O by rw [hx]; exact (Classical.choice hO).property⟩
  let W := ↥(underlyingPoint (π ≫ s') ⁻¹' ((π ⁻¹ᵁ O) : Set X))
  have : ConnectedSpace W := ordinary_connected_open (π ≫ s') (π ⁻¹ᵁ O)
  have hm (z : Z) : z ∈ Ω ↔ m (a z) ∈ O := by
    rw [ha z]
    exact he z
  let b : W → Ω := fun x => ⟨a.symm x.val, (hm (a.symm x.val)).2 (by
    rw [a.apply_symm_apply]
    exact x.property)⟩
  have hb : Continuous b := (a.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective b := by
    intro z
    exact ⟨⟨a z.val, (hm z.val).1 z.property⟩, Subtype.ext (a.symm_apply_apply z.val)⟩
  have hΩ : ConnectedSpace Ω := hs.connectedSpace hb
  exact ⟨Ω, he, hΩ, hr⟩

end MMPCheck.Projective
end
