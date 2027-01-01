/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the complex structures on the common open.
-/
import ProjectionHolomorphic
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull

/-! # The two analytic structures on the common open -/

noncomputable section

open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Filter Set Manifold
open scoped Manifold ContDiff Topology
open private full_sections from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X Y : Scheme.{0}} {m n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    [ChartedSpace F S] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "IC" => 𝓘(ℂ, F)

/-- The continuous section of the morphism is a biholomorphism onto
its open image, with the analytic structures supplied by the two models. -/
theorem lift_biholomorphic (p : X ⟶ Y) (U : Y.Opens) [IsIso (p ∣_ U)]
    (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    (a : V → (Sℂ ⟶ X)) (r : S → (Sℂ ⟶ Y))
    (ha : nativeDiscPointCompatible m i F a) (hr : nativeDiscPointCompatible n j F r)
    [IsManifold IC ∞ S] (k : S → V) (hk : Topology.IsOpenEmbedding k)
    (he : ∀ x, a (k x) ≫ p = r x) (hu : ∀ x, r x (IsLocalRing.closedPoint ℂ) ∈ U) :
    let W : TopologicalSpace.Opens V := ⟨range k, hk.isOpen_range⟩
    ∃ e : S ≃ₘ⟮IC, IC⟯ W, (∀ x, (e x).val = k x) ∧
      (∀ y, a y.val ≫ p = r (e.symm y)) := by
  intro W
  let e : S ≃ₜ W := hk.isEmbedding.toHomeomorph
  have h₁ : ContMDiff IC IC ∞ e := by
    apply (ContMDiff.subtypeVal_comp_iff W e).mp
    exact lift_holomorphic p U i j a r ha hr k hk.continuous he hu
  have h₂ (y : W) : a y.val ≫ p = r (e.symm y) := by
    have h : k (e.symm y) = y.val := congrArg Subtype.val (e.apply_symm_apply y)
    exact (congrArg (fun z => a z ≫ p) h.symm).trans (he _)
  have h₃ : ContMDiff IC IC ∞ e.symm := by
    have hs := full_sections (fun x => a x (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation (a x)) ha.1 W
    exact projection_holomorphic p j (fun x : W => a x.val) r hs hr e.symm e.symm.continuous h₂
  exact ⟨⟨e.toEquiv, h₁, h₃⟩, fun _ => rfl, h₂⟩

end MMPCheck.Projective
end
