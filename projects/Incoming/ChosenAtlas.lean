/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the prescribed target atlas.
-/
import RetainedCharts
import RetainedTarget
import RetainedImmersion

/-! # The chosen regular open and its inverse image in the terminal metric domain

The analytic inverse is induced by the supplied isomorphism. Only the
projective chart immersions and the ordinary point map are needed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates
open AlgebraicGeometry.ProjectiveComplexPoints DifferentialGeometry.PDE.RicciFlow Set
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

local notation "IC" => 𝓘(ℂ, F)

/-- A connected target gives connectedness of the whole retained inverse
image. In the two projective atlases its marking is biholomorphic. -/
theorem chosen_atlas {X Y : Scheme.{0}} (π : X ⟶ Y) (s : Y ⟶ Sℂ)
    (G : Y.Opens) [IsIso (π ∣_ G)]
    (hreg : ∀ x : OverPoint (π ≫ s), π (underlyingPoint (π ≫ s) x) ∈ G →
      IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s) x)))
    (n d : ℕ) (i : X ⟶ Proj (gradeℂ n)) [IsClosedImmersion i]
    (i' : Y ⟶ Proj (gradeℂ d)) [IsClosedImmersion i'] :
    letI := ordinaryTopology (π ≫ s)
    letI := ordinaryTopology s
    ∀ [CompactSpace (OverPoint (π ≫ s))] [T2Space (OverPoint s)],
    let πC := complexPointMap (π ≫ s) s π rfl
    nativeDiscPointConnectedMap πC →
    let V := {x : OverPoint (π ≫ s) //
      IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s) x))}
    let z := fun x : V => underlyingPoint (π ≫ s) x.val
    let S := underlyingPoint s ⁻¹' (G : Set Y)
    ∀ [ChartedSpace F V] [IsManifold IC ∞ V] [ChartedSpace F S] [IsManifold IC ∞ S]
      [ConnectedSpace S],
    nativeDiscPointCompatible n i F (fun x : V => x.val.val) →
    nativeDiscPointImmersion (gradeℂ d) i' MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F (fun y : S => underlyingPoint s y.val)
      (fun y => nativeDiscPointEvaluation y.val.val) →
    ∀ (O : TopologicalSpace.Opens V),
      (∀ x, x ∈ O ↔ ∃ A : Y.Opens, π (z x) ∈ A ∧ IsIso (π ∣_ A)) →
    ∀ (D : TopologicalSpace.Opens O),
      (∀ x : O, x ∈ D ↔ π (z x.val) ∈ G) →
      ConnectedSpace D ∧ ∃ b : D ≃ₘ⟮IC, IC⟯ S,
        (∀ x : D, (b x).val = πC x.val.val.val) ∧
        ∀ y : S, πC (b.symm y).val.val.val = y.val := by
  let := ordinaryTopology (π ≫ s)
  let := ordinaryTopology s
  intro _ _ πC hp V z S _ _ _ _ _ hc hi' O ho D hd
  obtain ⟨e, he, _, hinv⟩ := retained_target π s G hreg hp O ho D hd
  let a := fun x : V => x.val.val
  let ε := fun x => nativeDiscPointEvaluation (a x)
  have hO := retained_immersion (gradeℂ n) i MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) z ε hc.2.1 O
  have hD := retained_immersion (gradeℂ n) i MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) (fun x : O => z x.val) (fun x => ε x.val) hO D
  obtain ⟨b, hb, hbi, _⟩ :=
    retained_charts π G (fun x : D => a x.val.val) (fun y : S => y.val.val)
      e (fun x => congrArg Subtype.val (he x)) (fun y => y.property) n d i i' hD hi'
  refine ⟨e.symm.surjective.connectedSpace e.symm.continuous, b, ?_, ?_⟩
  · intro x
    rw [hb, he]
  intro y
  rw [hbi]
  exact hinv y

end MMPCheck
end
