/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the prescribed target atlas.
-/
import ChosenAtlas
import CompositeImmersion
import HomeomorphicImmersion
import TargetEvaluation
import ConnectedSource

/-! # Complex charts on the given target open

First pull the source atlas through the ordinary homeomorphism. In this
atlas the projective differential of the target is injective. Hence the
transported atlas agrees with every immersed atlas for the target.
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


local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

/-- The atlas and regular-section test on the ordinary target open
are conclusions of the geometric construction. -/
theorem constructed_atlas {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) (s : Y ⟶ Sℂ) (G : Y.Opens) [Nonempty G] [IsIso (π ∣_ G)]
    (hreg : ∀ x : OverPoint (π ≫ s), π (underlyingPoint (π ≫ s) x) ∈ G →
      IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s) x)))
    (n d : ℕ) (i : X ⟶ Proj (gradeℂ n)) [IsClosedImmersion i]
    (j : Y ⟶ Proj (gradeℂ d)) [IsClosedImmersion j]
    (hi : i ≫ baseℂ n = π ≫ s) (hj : j ≫ baseℂ d = s) :
    letI := ordinaryTopology (π ≫ s)
    letI := ordinaryTopology s
    ∀ [CompactSpace (OverPoint (π ≫ s))] [T2Space (OverPoint s)],
    let πC := complexPointMap (π ≫ s) s π rfl
    nativeDiscPointConnectedMap πC →
    let V := {x : OverPoint (π ≫ s) //
      IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s) x))}
    let z := fun x : V => underlyingPoint (π ≫ s) x.val
    ∀ [ChartedSpace F V] [IsManifold IC ∞ V],
    nativeDiscPointCompatible n i F (fun x : V => x.val.val) →
    ∀ (O : TopologicalSpace.Opens V),
      (∀ x, x ∈ O ↔ ∃ A : Y.Opens, π (z x) ∈ A ∧ IsIso (π ∣_ A)) →
    let S := underlyingPoint s ⁻¹' (G : Set Y)
    ConnectedSpace S ∧ ∃ _ : ChartedSpace F S, ∃ _ : IsManifold IC ∞ S,
      nativeDiscPointCompatible d j F (fun y : S => y.val.val) := by
  let := ordinaryTopology (π ≫ s)
  let := ordinaryTopology s
  intro _ _ πC hp V z _ _ hc O ho S
  have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper s := by rw [← hj]; infer_instance
  refine ⟨ordinary_connected_open s G, ?_⟩
  have hz : Continuous z := hc.1.1.1
  let D : TopologicalSpace.Opens O :=
    ⟨{x : O | π (z x.val) ∈ G},
      G.isOpen.preimage (π.continuous.comp (hz.comp continuous_subtype_val))⟩
  obtain ⟨e, _, _, hinv⟩ := retained_target π s G hreg hp O ho D (fun _ => Iff.rfl)
  let ε := fun x : V => nativeDiscPointEvaluation x.val.val
  have hO := retained_immersion (gradeℂ n) i MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) z ε hc.2.1 O
  have hD := retained_immersion (gradeℂ n) i MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) (fun x : O => z x.val) (fun x => ε x.val) hO D
  let r := fun x : D => x.val.val.val.val
  have hr : Function.Injective r :=
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext h)))
  have hcomp := native_disc_marking_pointcompatible n i F r hD
  have hproj := composite_immersion n d π i j s hi hj r hr
    (fun x => x.val.val.val.property) hcomp (fun x => ⟨G, x.property, inferInstance⟩)
  obtain ⟨c, hm, htest⟩ := homeomorphic_immersion (gradeℂ d) (π ≫ j) MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) (fun x : D => z x.val.val) (fun x => ε x.val.val)
    hproj e.symm
  refine ⟨c, hm, native_disc_marking_pointcompatible d j F _ ?_⟩
  exact target_evaluation (gradeℂ d) π j MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
    (fun y : S => r (e.symm y)) (fun y : S => y.val.val)
    (fun y => congrArg Subtype.val (hinv y)) htest

end MMPCheck

end
