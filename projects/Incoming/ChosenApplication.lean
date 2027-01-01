/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the prescribed target atlas.
-/
import ChosenAtlas
import ChosenMetric

/-! # The chosen regular open and its inverse image in the terminal metric domain

The analytic inverse is induced by the supplied isomorphism. Only the
projective chart immersions and the ordinary point map are needed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates
open AlgebraicGeometry.ProjectiveComplexPoints DifferentialGeometry.PDE.RicciFlow Set
open Manifold ComplexManifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

local notation "IC" => 𝓘(ℂ, F)

local notation "II" => 𝓘(ℝ, F)

/-- On the ordinary points the algebraic map supplies the identification
used in the heat formula. The terminal metric is on the prescribed target
open in its given compatible atlas. -/
theorem chosen_application {X Y : Scheme.{0}} (π : X ⟶ Y) (s : Y ⟶ Sℂ)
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
    ∀ [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V] (O : TopologicalSpace.Opens V),
      (∀ x, x ∈ O ↔ ∃ A : Y.Opens, π (z x) ∈ A ∧ IsIso (π ∣_ A)) →
    ∀ [PreconnectedSpace O] (k : SmoothRiemannianMetric II O)
      {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) (g : ℝ → SmoothRiemannianMetric II V)
      {W : Type} (q : W → OverPoint s) (j : W → V),
    IncomingOnOpen hτ g π (fun x : V => x.val.val) Subtype.val πC q j O k →
    ∃ D₀ : TopologicalSpace.Opens O,
      (∀ x : O, x ∈ D₀ ↔ π (z x.val) ∈ G) ∧
      nativeDiscPointLimit (fun s => ((g s).restrictOpen O).restrictOpen D₀)
        (k.restrictOpen D₀) T ∧
      ∃ f : D₀ ≃ₘ⟮IC, IC⟯ S, (∀ x, (f x).val = πC x.val.val.val) ∧
      let d : S ≃ₘ⟮II, II⟯ D₀ :=
        ⟨f.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff,
          SchwarzPotential.contMDiff_real_of_complex f.contMDiff⟩
      let : T2Space S := f.toHomeomorph.t2Space
      let m := Diffeomorph.pullbackMetricCross (k.restrictOpen D₀) d
      let : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace S := m.toPseudoMetricSpace
      let X := UniformSpace.Completion S
      let i := fun x : S => (x : X)
      let b := (Subtype.val : S → OverPoint s)
      ChosenHeat hτ g Subtype.val πC q j i b := by
  let := ordinaryTopology (π ≫ s)
  let := ordinaryTopology s
  intro _ _ πC hp V z S _ _ _ _ _ hc hi' _ _ _ O ho _ k T τ hτ g W q j hin
  refine chosen_metric hin G (underlyingPoint s) (fun _ => rfl) ?_
  intro D hd
  obtain ⟨conn, f, hf, _⟩ :=
    chosen_atlas π s G hreg n d i i' hp hc hi' O ho D hd
  exact ⟨conn, f, hf⟩

end MMPCheck
end
