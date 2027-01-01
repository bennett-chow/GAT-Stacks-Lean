/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlines
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Use of the external projective point statement -/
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

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- External projective locus statement for a single topology family and locus
operation. The compactness and separation clauses belong to the same topology. -/
def nativeDiscPointLocusInput
    (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s))
    (L : ∀ n : ℕ, Set (MvPolynomial (Fin (n + 1)) ℂ) →
      Set (Projectivization ℂ (Fin (n + 1) → ℂ))) : Prop :=
  (∀ n : ℕ, T2Space (Projectivization ℂ (Fin (n + 1) → ℂ))) ∧
  (∀ n : ℕ, ∀ F : Set (MvPolynomial (Fin (n + 1)) ℂ),
    (∀ g ∈ F, ∃ d, g.IsHomogeneous d) → IsCompact (L n F)) ∧
  ∀ {M : Scheme.{0}} (s : M ⟶ Sℂ) (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    [IsClosedImmersion j], j ≫ baseℂ n = s →
    ∀ F : Set (MvPolynomial (Fin (n + 1)) ℂ),
      (∀ g ∈ F, ∃ d, g.IsHomogeneous d) →
      Set.range j = ProjectiveSpectrum.zeroLocus (gradeℂ n) F →
      letI := τ s
      ∃ e : ptsℂ s ≃ₜ ↥(L n F),
        ∀ (x : ptsℂ s) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
          Projectivization.mk ℂ v hv = (e x).val →
          ∀ (g : MvPolynomial (Fin (n + 1)) ℂ) (d : ℕ), g.IsHomogeneous d →
            (g ∈ (j (x.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
              MvPolynomial.eval v g = 0)

/-- Choose homogeneous equations of the actual scheme image and extract the
properties needed on the original space of over-base points. -/
def nativeDiscMarkingPointlocusinputContract : Prop :=
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s))
    (L : ∀ n : ℕ, Set (MvPolynomial (Fin (n + 1)) ℂ) →
      Set (Projectivization ℂ (Fin (n + 1) → ℂ))),
    nativeDiscPointLocusInput τ L →
    ∀ {M : Scheme.{0}} (s : M ⟶ Sℂ) (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
      [IsClosedImmersion j], j ≫ baseℂ n = s →
      letI := τ s
      T2Space (ptsℂ s) ∧ CompactSpace (ptsℂ s) ∧
        nativeDiscPointLines n j (fun y : ptsℂ s => y.val)

private lemma projective_equations {M : Scheme.{0}} (n : ℕ)
    (j : M ⟶ Proj (gradeℂ n)) [IsClosedImmersion j] :
    ∃ F : Set (MvPolynomial (Fin (n + 1)) ℂ), (∀ g ∈ F, ∃ d, g.IsHomogeneous d) ∧
      Set.range j = ProjectiveSpectrum.zeroLocus (gradeℂ n) F := by
  let A := gradeℂ n
  let Z : Set (ProjectiveSpectrum A) := Set.range j
  let I := ProjectiveSpectrum.vanishingIdeal Z
  obtain ⟨S, hs⟩ := (Ideal.IsHomogeneous.iff_exists A I.toIdeal).mp I.isHomogeneous
  refine ⟨(↑) '' S, ?_, ?_⟩
  · rintro _ ⟨g, _, rfl⟩
    exact g.property
  have hz : IsClosed Z := j.isClosedEmbedding.isClosed_range
  have h : ProjectiveSpectrum.zeroLocus A (I.toIdeal : Set _) = Z :=
    (ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure A Z).trans hz.closure_eq
  rw [hs, ProjectiveSpectrum.zeroLocus_span] at h
  exact h.symm

/-- Use the homeomorphism for this closed image. The inclusion of its compact
locus gives the embedding, and the chosen representative supplies every linear test. -/
theorem native_disc_marking_pointlocusinput : nativeDiscMarkingPointlocusinputContract := by
  intro τ L h M s n j _ hj
  let := τ s
  obtain ⟨F, hf, hz⟩ := projective_equations n j
  obtain ⟨e, he⟩ := h.2.2 s n j hj F hf hz
  have := h.1 n
  have := isCompact_iff_compactSpace.mp (h.2.1 n F hf)
  refine ⟨e.symm.t2Space, e.symm.compactSpace, Subtype.val ∘ e,
    Topology.IsEmbedding.subtypeVal.comp e.isEmbedding, ?_⟩
  intro x g hg
  exact he x (e x).val.rep (e x).val.rep_nonzero (e x).val.mk_rep g 1 hg

end DifferentialGeometry.PDE.RicciFlow
end
