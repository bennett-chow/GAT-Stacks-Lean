/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the image in the regular target.
-/
import CompatibleFull
import LiftBiholomorphic
import RegularTarget

/-! # The marking factors holomorphically through the regular target -/

noncomputable section

open CategoryTheory AlgebraicGeometry Manifold MeasureTheory Set
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
open private original_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse
open private full_sections from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X Y : Scheme.{0}} {E : Type*} {L : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace L] [ChartedSpace E L]

/-- Use the original stalk map at the specified regular point. -/
theorem target_stalk (π : X ⟶ Y) (x : X)
    (hr : IsRegularLocalRing (X.presheaf.stalk x))
    (hi : ∃ U : Y.Opens, π x ∈ U ∧ IsIso (π ∣_ U)) :
    IsRegularLocalRing (Y.presheaf.stalk (π x)) := by
  obtain ⟨U, hx, iso⟩ := hi
  have : IsIso (π.stalkMap x) := original_iso π U ⟨x, hx⟩
  exact IsRegularLocalRing.of_ringEquiv (asIso (π.stalkMap x)).commRingCatIsoToRingEquiv.symm

/-- Restrict the actual evaluation of sections twice. On the regular
target these evaluations test holomorphicity of the prescribed map. -/
theorem regular_projection (p : M ⟶ Y) (s : Y ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    {n : ℕ} (j : Y ⟶ Proj (grading n))
    (r : L → (Sℂ ⟶ M))
    (hsec : nativeDiscPointSections E (fun x => r x (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation (r x)))
    (Ω : TopologicalSpace.Opens L) (W : TopologicalSpace.Opens Ω)
    (a : W → OverPoint s) (ha : Continuous a)
    (he : ∀ x, r x.val.val ≫ p = (a x).val)
    (hr : ∀ x, IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s (a x)))) :
    let Z := {z : OverPoint s // IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s z))}
    ∀ [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z],
    nativeDiscPointCompatible n j E (fun z : Z => z.val.val) →
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : W => (⟨a x, hr x⟩ : Z)) := by
  intro Z _ _ hc
  have hΩ := full_sections _ _ hsec Ω
  have hW := full_sections _ _ hΩ W
  exact projection_holomorphic p j (fun x : W => r x.val.val) (fun z : Z => z.val.val)
    hW hc (fun x : W => (⟨a x, hr x⟩ : Z)) (ha.subtype_mk hr) he

end MMPCheck.Projective
end
