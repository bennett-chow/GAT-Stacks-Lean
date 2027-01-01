/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmix
import OriginalDiscMarkingPointpullratioSources

/-! # The proper background on the actual source chart -/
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

/-- The proper background on the actual source chart. -/
def nativeDiscIsoMarkingPointmixContract : Prop :=
  nativeDiscIsoMarkingPointmarkedcurveContract.{uChart, uResolution} ∧
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M X : Scheme.{0}} [IsIntegral X]
    (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (x : E) (b : β), ContinuousAt m x →
      (∀ᶠ z in 𝓝 x, nativeDiscRegularPatch 𝒜 (p ≫ i) v hv m ε z b) →
      let ψ := fun y (l : {l : β // l ≠ b}) => nativeDiscPatchEval 𝒜 (p ≫ i) m ε (v b)
        (Away.isLocalizationElem (hv b) (hv l)) y
      ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
        (ℬ : ℕ → τ) [GradedRing ℬ] {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj ℬ)
        {γ : Type*} [Fintype γ] [DecidableEq γ] (w : γ → B) (hw : ∀ l, w l ∈ ℬ 1)
        (a : γ), (p ≫ π ≫ i') (m x) ∈ Proj.basicOpen ℬ (w a) →
        let ρ := fun y (l : {l : γ // l ≠ a}) => nativeDiscPatchEval ℬ (p ≫ π ≫ i') m ε
          (w a) (Away.isLocalizationElem (hw a) (hw l)) y
        ∀ (P : ({l : β // l ≠ b} → ℂ) → ℝ) (Q : ({l : γ // l ≠ a} → ℂ) → ℝ),
          (∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 P (ψ z) ∧
            (∀ v, v ≠ 0 → 0 < nativeDiscLevi P (ψ z) v) ∧
            ContDiffAt ℝ 2 Q (ρ z) ∧ ∀ v, 0 ≤ nativeDiscLevi Q (ρ z) v) →
          ∀ (T s : ℝ), s ∈ Ioo 0 T → nativeDiscPointMixedChart ψ ρ P Q x (s / T)

/-- At the proper clock the source coefficient is strictly positive.
Use the actual regular patch on a neighborhood of the center. -/
theorem native_disc_iso_marking_pointmix :
    nativeDiscIsoMarkingPointmixContract := by
  refine ⟨native_disc_iso_marking_pointmarkedcurve, ?_⟩
  intro σ A _ _ _ 𝒜 _ M X _ p i _ β _ _ v hv ha E _ _ m ε _ x b hm hpatch ψ
    τ B _ _ _ ℬ _ X' π i' γ _ _ w hw a h ρ P Q hp T s hs
  have hr := (native_disc_iso_marking_pointpullratio.{0, 0, _, _, _, _, _}).2
    𝒜 p i v hv ha m ε x b hm hpatch.self_of_nhds ℬ π i' w hw a h
  refine native_disc_marking_pointmix ψ ρ P Q x hr ?_ (s / T)
    ⟨div_pos hs.1 (hs.1.trans hs.2), (div_lt_one (hs.1.trans hs.2)).mpr hs.2⟩
  filter_upwards [hpatch, hp] with z hz hpot
  refine ⟨contDiffAt_pi.mpr fun l => ?_, hpot⟩
  exact (hz.2.2 l.val).of_le (by simp)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointmix))

end DifferentialGeometry.PDE.RicciFlow
end
