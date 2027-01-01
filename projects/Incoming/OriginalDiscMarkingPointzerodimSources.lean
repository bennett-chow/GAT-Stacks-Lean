/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointzerodim
import OriginalDiscMarkingPointkltframeSources

/-! # The singleton incoming case and its physical heat rows -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uResolution uPt uTar uModel uGrad

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- The singleton incoming case and its physical heat rows. -/
def nativeDiscIsoMarkingPointzerodimContract : Prop :=
  nativeDiscIsoMarkingPointkltframeContract.{uChart, uResolution} ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
  ∀ {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X'] (π : X ⟶ X')
    (s' : X' ⟶ Sℂ) [IsProper s'] [IsProper (π ≫ s')],
    Order.krullDim X = 0 → nativeDiscPointBirational π →
    IsIso π ∧ Order.krullDim X' = 0 ∧
    let Y := ptsℂ (π ≫ s')
    let N := ptsℂ s'
    letI := τ (π ≫ s')
    letI := τ s'
    let q := fun x : Y => (⟨x.val ≫ π, by rw [Category.assoc]; exact x.property⟩ : N)
    Nonempty Y ∧ Subsingleton Y ∧ Nonempty N ∧ Subsingleton N ∧
      nativeDiscPointZeroDim.{_, _, uChart} q

open private generic_transport from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphField

/-- Specialization orders collapse on the source. Properness makes the
dense image surjective, so the nonempty isomorphism open covers the target. -/
theorem native_disc_iso_marking_pointzerodim :
    nativeDiscIsoMarkingPointzerodimContract := by
  refine ⟨native_disc_iso_marking_pointkltframe, ?_⟩
  intro τ X X' _ _ π s' _ _ hd hb
  have he (x : X) : x = genericPoint X := by
    have hx := Scheme.le_iff_specializes.mpr (genericPoint_specializes x)
    have h := Scheme.le_iff_specializes.mp
      (Order.krullDim_nonpos_iff_forall_isMax.mp hd.le x hx)
    exact (h.antisymm (genericPoint_specializes x)).eq
  have : Subsingleton X := ⟨fun x y => (he x).trans (he y).symm⟩
  obtain ⟨V, hV, hi⟩ :=
    ((native_disc_marking_pointbirational π).2.1 (IsSeparated.of_comp π s')).2.mp hb
  have : UniversallyClosed π := UniversallyClosed.of_comp_of_isSeparated π s'
  have hs : Function.Surjective π := fun x =>
    (genericPoint_specializes x).mem_closed π.isClosedMap.isClosed_range
      ⟨_, (generic_transport π V).1⟩
  have : Subsingleton X' := hs.subsingleton
  have hiπ : IsIso π := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
    intro y
    obtain ⟨v⟩ := hV
    exact ⟨V, (Subsingleton.elim v.val y) ▸ v.property, hi⟩
  have hsingle {Z : Scheme.{0}} [IsIntegral Z] [Subsingleton Z]
      (s : Z ⟶ Sℂ) [IsProper s] : Nonempty (ptsℂ s) ∧ Subsingleton (ptsℂ s) := by
    let e := pointEquivClosedPoint s
    have hclosed : IsClosed ({genericPoint Z} : Set Z) := by
      rw [eq_univ_of_forall fun z => Set.mem_singleton_iff.mpr (Subsingleton.elim z _)]
      exact isClosed_univ
    exact ⟨⟨e.symm ⟨_, hclosed⟩⟩, ⟨fun x y => e.injective
      (Subtype.ext (Subsingleton.elim _ _))⟩⟩
  obtain ⟨hy, hy'⟩ := hsingle (π ≫ s')
  obtain ⟨hn, hn'⟩ := hsingle s'
  refine ⟨hiπ, Order.krullDim_eq_zero, ?_⟩
  intro Y N q
  let : TopologicalSpace Y := τ (π ≫ s')
  let : TopologicalSpace N := τ s'
  exact ⟨hy, hy', hn, hn', native_disc_marking_pointzerodim q⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointzerodim))

end DifferentialGeometry.PDE.RicciFlow
end
