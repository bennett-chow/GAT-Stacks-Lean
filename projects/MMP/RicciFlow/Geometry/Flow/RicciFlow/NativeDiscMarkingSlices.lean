/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTarget

/-! # Affine equations after restriction to a closed locus -/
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

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

/-- Restrict the original character family to a closed locus.
All polynomial relations on the remaining tuples suffice, even
when the restriction is empty. -/
def nativeDiscMarkingSlicesContract : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {Y ι : Type*}
    (e : Y → A →ₐ[ℂ] ℂ) (x : ι → A), Function.Surjective e →
    (∀ T : Subring A, (∀ a, (∃ c : ℂ, ∀ v, e v a = c) → a ∈ T) →
      (∀ l, x l ∈ T) → ∀ a, a ∈ T) →
    ∀ S : Set A,
      let Z := {v | ∀ a ∈ S, e v a = 0}
      let X := (fun v l => e v (x l)) '' Z
      X = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ X)

/-- Take the image algebra after restricting the characters.
The equations that cut out the locus vanish in this algebra. -/
theorem native_disc_marking_slices : nativeDiscMarkingSlicesContract := by
  intro A _ _ Y ι e x he hgen S Z X
  let f : A →ₐ[ℂ] (Z → ℂ) := AlgHom.pi fun v => e v.val
  let q := f.rangeRestrict
  let r := q ∘ x
  let B := Algebra.adjoin ℂ (Set.range r)
  have hB : B = ⊤ := by
    have hs : ∀ a, q a ∈ B := by
      refine hgen (B.toSubring.comap q.toRingHom) ?_ ?_
      · rintro a ⟨c, hc⟩
        have hq : q a = algebraMap ℂ f.range c := Subtype.ext (funext fun v => hc v.val)
        change q a ∈ B
        rw [hq]
        exact B.algebraMap_mem c
      exact fun l => Algebra.subset_adjoin ⟨l, rfl⟩
    apply top_unique
    intro b _
    obtain ⟨a, rfl⟩ := f.rangeRestrict_surjective b
    exact hs a
  refine le_antisymm (MvPolynomial.zeroLocus_vanishingIdeal_le X) ?_
  intro z hz
  have hz' : ∀ P : MvPolynomial ι ℂ, MvPolynomial.aeval r P = 0 →
      MvPolynomial.eval z P = 0 := by
    intro P hP
    apply MvPolynomial.mem_zeroLocus_iff.mp hz P
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro _ ⟨v, hv, rfl⟩
    let d := (Pi.evalAlgHom ℂ (fun _ : Z => ℂ) ⟨v, hv⟩).comp f.range.val
    have h := MvPolynomial.comp_aeval_apply r d P
    rw [hP, _root_.map_zero] at h
    exact h.symm
  obtain ⟨d, hd, _⟩ := (native_disc_marking_ideal r hB z).mp hz'
  obtain ⟨v, hv⟩ := he (d.comp q)
  refine ⟨v, ?_, ?_⟩
  · intro a ha
    have h₀ : q a = 0 := Subtype.ext (funext fun w : Z => w.property a ha)
    rw [hv, AlgHom.comp_apply, h₀, _root_.map_zero]
  change (fun l => e v (x l)) = z
  rw [hv]
  exact funext hd

end DifferentialGeometry.PDE.RicciFlow
end
