/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the complex structures on the common open.
-/
import PairedModels
import RegularLabels

/-! # Holomorphic inverse to the outgoing morphism on regular labels

Over an isomorphism open a germ of a section on the source is the pullback
of a germ on the target. Evaluate on point labels, then use local projective
coordinates on the source to recover the complex differentiability of the lift.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Filter Set Manifold
open scoped Manifold ContDiff Topology
open private back_patch back_section
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointback
open private original_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X Y : Scheme.{0}} {m n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    [ChartedSpace F S] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

/-- A continuous lift of the terminal point labels through an isomorphism
open is holomorphic for the prescribed analytic atlases. -/
theorem lift_holomorphic (p : X ⟶ Y) (U : Y.Opens) [IsIso (p ∣_ U)]
    (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    (a : V → (Sℂ ⟶ X)) (r : S → (Sℂ ⟶ Y))
    (ha : nativeDiscPointCompatible m i F a) (hr : nativeDiscPointCompatible n j F r)
    (k : S → V) (hk : Continuous k) (he : ∀ x, a (k x) ≫ p = r x)
    (hu : ∀ x, r x (IsLocalRing.closedPoint ℂ) ∈ U) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ k := by
  intro x
  obtain ⟨b, hb, hrank⟩ := ha.2.1 (k x)
  refine back_patch (grading m) i MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
    (fun y => a y (IsLocalRing.closedPoint ℂ)) (fun y => nativeDiscPointEvaluation (a y))
    k x (chartAt F (k x)) b (IsManifold.chart_mem_maximalAtlas (k x))
    (mem_chart_source F (k x)) hb ha.1.1.1 hk.continuousAt ?_ hrank
  have hg : p (a (k x) (IsLocalRing.closedPoint ℂ)) ∈ U := by
    change (a (k x) ≫ p) (IsLocalRing.closedPoint ℂ) ∈ U
    rw [he]
    exact hu x
  exact back_section p a r k x ha.1.1.1 hk.continuousAt
    (Eventually.of_forall fun t => (he t).symm) hr.1 (original_iso p U ⟨_, hg⟩)

end MMPCheck.Projective
end
