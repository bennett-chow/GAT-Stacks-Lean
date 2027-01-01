/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndGH

/-! # The full common isomorphism locus -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open CategoryTheory AlgebraicGeometry

/-- On the full isomorphism locus of the second morphism,
the composite is locally an isomorphism wherever the first map is. -/
def nativeDiscEndLocusContract : Prop :=
  ∀ {M X Z : Scheme.{0}} (p : M ⟶ X) (f : X ⟶ Z),
    (∃ V : Z.Opens, Nonempty V ∧ IsIso (f ∣_ V)) →
    ∃ J : Z.Opens, Nonempty (f ⁻¹ᵁ J) ∧
      (∀ z : Z, z ∈ J ↔ ∃ V : Z.Opens, z ∈ V ∧ IsIso (f ∣_ V)) ∧
      ∀ x : X, f x ∈ J → (∃ U : X.Opens, x ∈ U ∧ IsIso (p ∣_ U)) →
        ∃ D : Z.Opens, f x ∈ D ∧ IsIso ((p ≫ f) ∣_ D)

open private disc_shrink_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPrincipal

/-- Retain the given point when restricting the two inverses. -/
theorem native_disc_end_locus : nativeDiscEndLocusContract := by
  intro M X Z p f hex
  let S := {z : Z | ∃ V : Z.Opens, z ∈ V ∧ IsIso (f ∣_ V)}
  have hs : IsOpen S := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro z ⟨V, hz, hi⟩
    exact ⟨V, fun y hy => ⟨V, hy, hi⟩, V.isOpen, hz⟩
  let J : Z.Opens := ⟨S, hs⟩
  refine ⟨J, ?_, fun _ => Iff.rfl, ?_⟩
  · obtain ⟨V, hv, hi⟩ := hex
    let x := inv (f ∣_ V) (Classical.choice hv)
    exact ⟨⟨x.val, V, x.property, hi⟩⟩
  rintro x ⟨V, hx, hi⟩ ⟨U, hu, hp⟩
  let F := inv (f ∣_ V) ≫ (f ⁻¹ᵁ V).ι
  let D := V.ι ''ᵁ (F ⁻¹ᵁ U)
  have hD : D ≤ V := V.ι_image_le _
  have h (y : X) (hy : y ∈ f ⁻¹ᵁ V) : f y ∈ D ↔ y ∈ U := by
    let z : f ⁻¹ᵁ V := ⟨y, hy⟩
    have he : F ((f ∣_ V) z) = y := by
      change ((f ∣_ V) ≫ F) z = y
      unfold F
      rw [IsIso.hom_inv_id_assoc]
      rfl
    have hm : ((f ∣_ V) z).val ∈ D ↔ F ((f ∣_ V) z) ∈ U := V.mem_ι_image_iff
    rw [morphismRestrict_base_coe f V z, he] at hm
    exact hm
  have hsub : f ⁻¹ᵁ D ≤ U := fun y hy => (h y (hD hy)).mp hy
  have h₁ := disc_shrink_iso p hsub
  have h₂ := disc_shrink_iso f hD
  refine ⟨D, (h x hx).mpr hu, ?_⟩
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' h₁ h₂

end DifferentialGeometry.PDE.RicciFlow
end
