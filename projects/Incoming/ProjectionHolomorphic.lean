/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the complex structures on the common open.
-/
import LiftHolomorphic

/-! # Holomorphic projection on the common open

An algebraic section on the target pulls back to an algebraic section
on the source. Its evaluation therefore gives a holomorphic function.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Filter Set Manifold
open scoped Manifold ContDiff Topology
open private back_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointback

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X Y : Scheme.{0}} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    [ChartedSpace F S] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ S]

/-- A morphism between projective models induces a holomorphic map
where the source and target labels are compatible and the map is continuous. -/
theorem projection_holomorphic (p : X ⟶ Y)
    (j : Y ⟶ Proj (grading n))
    (a : V → (Sℂ ⟶ X)) (r : S → (Sℂ ⟶ Y))
    (ha : nativeDiscPointSections F (fun x => a x (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation (a x)))
    (hr : nativeDiscPointCompatible n j F r)
    (k : V → S) (hk : Continuous k) (he : ∀ x, a x ≫ p = r (k x)) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ k := by
  intro x
  obtain ⟨b, hb, hrank⟩ := hr.2.1 (k x)
  refine back_patch (grading n) j MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
    (fun y => r y (IsLocalRing.closedPoint ℂ)) (fun y => nativeDiscPointEvaluation (r y))
    k x (chartAt F (k x)) b (IsManifold.chart_mem_maximalAtlas (k x))
    (mem_chart_source F (k x)) hb hr.1.1.1 hk.continuousAt ?_ hrank
  intro U hx u
  rw [← he x] at hx
  obtain ⟨E, _, hE⟩ := ha.1.2 (p ⁻¹ᵁ U) x hx
  let v := p.app U u
  refine ⟨fun t => E t v, ha.2 (p ⁻¹ᵁ U) x hx v _ (Eventually.of_forall fun t ht => hE t ht v), ?_⟩
  refine Eventually.of_forall fun t => ?_
  rw [← he t]
  intro ht
  refine (hE t ht (p.app U u)).trans ?_
  refine (congrArg (nativeDiscPointEvaluation (a t))
    (p.germ_stalkMap_apply U (a t (IsLocalRing.closedPoint ℂ)) ht u).symm).trans ?_
  exact (ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (a t) p)
    (Y.presheaf.germ U _ ht u)).symm

end MMPCheck.Projective
end
