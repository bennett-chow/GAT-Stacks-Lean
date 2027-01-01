/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpullratio
import OriginalDiscMarkingPointmarkedcurveSources

/-! # Projective ratios through the original source embedding -/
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

/-- Projective ratios through the original source embedding. -/
def nativeDiscIsoMarkingPointpullratioContract : Prop :=
  nativeDiscIsoMarkingPointmarkedcurveContract.{uChart, uResolution} ∧
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M X : Scheme.{0}} [IsIntegral X]
    (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (x : E) (b : β), ContinuousAt m x →
      nativeDiscRegularPatch 𝒜 (p ≫ i) v hv m ε x b →
      let ψ := fun y (l : {l : β // l ≠ b}) => nativeDiscPatchEval 𝒜 (p ≫ i) m ε (v b)
        (Away.isLocalizationElem (hv b) (hv l)) y
      ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
        (ℬ : ℕ → τ) [GradedRing ℬ] {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj ℬ)
        {γ : Type*} [Fintype γ] [DecidableEq γ] (w : γ → B) (hw : ∀ l, w l ∈ ℬ 1)
        (a : γ), (p ≫ π ≫ i') (m x) ∈ Proj.basicOpen ℬ (w a) →
        let ρ := fun y (l : {l : γ // l ≠ a}) => nativeDiscPatchEval ℬ (p ≫ π ≫ i') m ε
          (w a) (Away.isLocalizationElem (hw a) (hw l)) y
        nativeDiscPointRatioGerm ψ ρ x

/-- Use the actual degree-zero fractions of the target embedding as
regular sections on the source. The tuple excludes the constant slot. -/
theorem native_disc_iso_marking_pointpullratio :
    nativeDiscIsoMarkingPointpullratioContract := by
  classical
  refine ⟨native_disc_iso_marking_pointmarkedcurve, ?_⟩
  intro σ A _ _ _ 𝒜 _ M X _ p i _ β _ _ v hv ha E _ _ m ε _ x b hm hpatch ψ
    τ B _ _ _ ℬ _ X' π i' γ _ _ w hw a h ρ
  let U := Proj.basicOpen ℬ (w a)
  let k := π ≫ i'
  let s := fun l : {l : γ // l ≠ a} =>
    k.app U (Proj.awayToSection ℬ (w a) (Away.isLocalizationElem (hw a) (hw l)))
  have hx : p (m x) ∈ k ⁻¹ᵁ U := h
  obtain ⟨G, hg, he⟩ := native_disc_marking_pointpullratio 𝒜 p i v hv ha m ε x b hm
    hpatch (k ⁻¹ᵁ U) hx s
  refine ⟨G, hg, ?_⟩
  have ho : ∀ᶠ y in 𝓝 x, (p ≫ k) (m y) ∈ U :=
    ((p ≫ k).continuous.continuousAt.comp hm).eventually (U.isOpen.eventually_mem h)
  filter_upwards [he, ho] with y hy h₁
  refine hy.trans (funext fun l => ?_)
  have h₂ : p (m y) ∈ k ⁻¹ᵁ U := h₁
  have h₃ : (p ≫ π ≫ i') (m y) ∈ Proj.basicOpen ℬ (w a) := h₁
  simp only [ρ, nativeDiscPatchEval, dite_eq_left h₂, dite_eq_left h₃]
  rfl

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointpullratio))

end DifferentialGeometry.PDE.RicciFlow
end
