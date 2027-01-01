/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgrading
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # The original maps on ordinary complex points -/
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

/-- External ordinary-point inputs, with continuity independent of the normality
and birationality assumptions used for the connected-fiber statement. -/
def nativeDiscPointFiberInput
    (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)) : Prop :=
  ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
    (sM : M ⟶ Sℂ) (sX : X ⟶ Sℂ) (p : M ⟶ X) (h : p ≫ sX = sM),
    (∃ (r : ℕ) (j : M ⟶ Proj (gradeℂ r)), IsClosedImmersion j ∧ j ≫ baseℂ r = sM) →
    (∃ (d : ℕ) (i : X ⟶ Proj (gradeℂ d)), IsClosedImmersion i ∧ i ≫ baseℂ d = sX) →
    letI := τ sM
    letI := τ sX
    let F := fun y : ptsℂ sM => (⟨y.val ≫ p, by
      rw [Category.assoc, h, y.property]⟩ : ptsℂ sX)
    Continuous F ∧
    ((∃ (r : ℕ) (k : M ⟶ pullback (baseℂ r) sX),
        IsClosedImmersion k ∧ k ≫ pullback.snd (baseℂ r) sX = p) →
      nativeDiscPointBirational p →
      (∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ x, IsConnected (F ⁻¹' {x}))

/-- Supply the graph and local domains and specialize both point statements.
The topology is a single family fixed before choosing either arrow. -/
def nativeDiscMarkingPointordinaryContract : Prop :=
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
    ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X] (r d : ℕ)
      (j : M ⟶ Proj (gradeℂ r)) [IsClosedImmersion j]
      (i : X ⟶ Proj (gradeℂ d)) [IsClosedImmersion i]
      (sM : M ⟶ Sℂ) (sX : X ⟶ Sℂ) (p : M ⟶ X) (h : p ≫ sX = sM),
      j ≫ baseℂ r = sM → i ≫ baseℂ d = sX →
      nativeDiscPointBirational p → (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      letI := τ sM
      letI := τ sX
      let F := fun y : ptsℂ sM => (⟨y.val ≫ p, by
        rw [Category.assoc, h, y.property]⟩ : ptsℂ sX)
      nativeDiscPointConnectedMap F ∧ Function.Surjective F ∧
      ∀ [CompactSpace (ptsℂ sM)] [T2Space (ptsℂ sX)],
        IsClosedMap F ∧ Topology.IsQuotientMap F ∧
        ∀ C, IsClosed C → _root_.IsConnected C → IsConnected (F ⁻¹' C)

/-- Apply the external statements only after deriving the relative projective
witness over the specified base. Nonempty fibers give actual surjectivity. -/
theorem native_disc_marking_pointordinary :
    nativeDiscMarkingPointordinaryContract := by
  intro τ ht M X _ _ r d j _ i _ sM sX p h hj hi hb hn
  let := τ sM
  let := τ sX
  let F := fun y : ptsℂ sM => (⟨y.val ≫ p, by
    rw [Category.assoc, h, y.property]⟩ : ptsℂ sX)
  have hpr := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper sX := by
    rw [← hi]
    infer_instance
  obtain ⟨k, hk, -, hkp⟩ :=
    ((native_disc_marking_pointgrading r).2.2.2.2.2 j p sX (hj.trans h.symm)).2.2.2
  obtain ⟨hc, hf⟩ := ht sM sX p h ⟨r, j, inferInstance, hj⟩ ⟨d, i, inferInstance, hi⟩
  have hconn : ∀ x, _root_.IsConnected (F ⁻¹' {x}) :=
    hf ⟨r, k, hk, hkp⟩ hb (fun x => ⟨inferInstance, hn x⟩)
  have hs : Function.Surjective F := fun x => (hconn x).nonempty
  refine ⟨⟨hc, hconn⟩, hs, ?_⟩
  intro _ _
  have hq := Topology.IsQuotientMap.of_surjective_continuous hs hc
  exact ⟨hc.isClosedMap, hq, fun _ hC hD =>
    hq.isCoinducing.isConnected_preimage_of_isClosed hconn hC hD⟩

end DifferentialGeometry.PDE.RicciFlow
end
