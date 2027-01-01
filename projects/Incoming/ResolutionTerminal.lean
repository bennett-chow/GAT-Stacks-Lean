/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the terminal comparison on the resolution.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgrading
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtargetform

/-! # Semipositivity of the terminal form on the resolution open

The terminal projective potentials give a semipositive form on the compact
resolution. Restrict it to the prescribed open and compare it with the given
background using the same potential at each center. This argument requires
neither injectivity of the terminal differential nor a trace of the flow.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

open private open_pair open_closed from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

/-- For the terminal map j on the resolution, the given background
restricts to a semipositive real (1,1)-form on every open Ω. -/
theorem resolution_terminal {M : Scheme.{0}} [IsIntegral M] (t : ℕ)
    (j : M ⟶ Proj (gradeℂ t))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (o : Y → Fin (t + 1)) (P : ∀ y, ({l // l ≠ o y} → ℂ) → ℝ)
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (C : Form E Y 2)
    (Ω : TopologicalSpace.Opens Y) (hs : nativeDiscPointSections E m ε)
    (hc : ∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source)
    (hu : ∀ p, c p p ∈ U p) :
    let v : Fin (t + 1) → MvPolynomial (Fin (t + 1)) ℂ := MvPolynomial.X
    let hv : ∀ i, v i ∈ gradeℂ t 1 := MvPolynomial.isHomogeneous_X ℂ
    let K := fun p y => P p fun l => nativeDiscPatchEval (gradeℂ t) j m ε (v (o p))
      (Away.isLocalizationElem (hv (o p)) (hv l)) y
    nativeDiscPointGerms (gradeℂ t) j v hv m ε o P →
    nativeDiscPointBackground c U (fun p => K p ∘ (c p).symm) C →
    IsSemipositive11 (DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C) := by
  intro v hv K hP hC
  obtain ⟨B, hB, _⟩ := native_disc_marking_pointcurveforms t j m ε o P hs hP
  have hp := (native_disc_marking_pointpositive (gradeℂ t) j v hv
    (native_disc_marking_pointgrading t).2.1 E m ε B hs hB.2).1
  have hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val : Ω → Y) := contMDiff_subtype_val
  have he : DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val B =
      DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C :=
    native_disc_marking_pointtargetform Ω Subtype.val hi c U K K B C hc hu hB.1 hC (fun _ => rfl)
  refine ⟨(open_closed Ω C hC.1).2, ?_⟩
  intro x u
  rw [← he, open_pair, show J x u = J (x : Y) u from
    HolomorphicPullbackHarmonic.canonicalJ_restrictOpen Ω x u]
  exact hp.2 x.val u

end MMPCheck
end
