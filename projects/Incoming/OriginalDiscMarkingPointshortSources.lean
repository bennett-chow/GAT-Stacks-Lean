/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointshort
import OriginalDiscMarkingPointmixformSources

/-! # The same projective scalar solution at an earlier horizon -/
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

/-- The same projective scalar solution at an earlier horizon. -/
def nativeDiscIsoMarkingPointshortContract : Prop :=
  nativeDiscIsoMarkingPointmarkedcurveContract.{uChart, uResolution} ∧
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {M X : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] [IsIntegral X]
    (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {κ : Type*} {A' : Type} [CommRing A'] [SetLike κ A'] [AddSubgroupClass κ A']
      (𝒞 : ℕ → κ) [GradedRing 𝒞] {X' : Scheme.{0}} (π : X ⟶ X') (i' : X' ⟶ Proj 𝒞)
      {γ : Type*} [Fintype γ] [DecidableEq γ] (v' : γ → A') (hv' : ∀ l, v' l ∈ 𝒞 1)
      {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (c : Y → OpenPartialHomeomorph Y E)
      (a : Y → β) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
      (o : Y → γ) (P₁ : ∀ p, ({l : γ // l ≠ o p} → ℂ) → ℝ),
      nativeDiscPointSections E m ε →
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source) →
      let ψ := fun p z (l : {l : β // l ≠ a p}) =>
        nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v (a p))
          (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let ρ := fun p z (l : {l : γ // l ≠ o p}) =>
        nativeDiscPatchEval 𝒞 (p₀ ≫ π ≫ i') (m ∘ (c p).symm)
          (fun y => ε ((c p).symm y)) (v' (o p))
          (Away.isLocalizationElem (hv' (o p)) (hv' l)) z
      nativeDiscPointGerms 𝒜 (p₀ ≫ i) v hv m ε a P →
      nativeDiscPointGerms 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ →
      ∀ U : Y → Set E, (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      ∀ C₀ C₁ : Form E Y 2,
      nativeDiscPointBackground c U (fun p => P p ∘ ψ p) C₀ →
      nativeDiscPointBackground c U (fun p => P₁ p ∘ ρ p) C₁ →
      ∀ (n : ℕ) {δ : Type*} [Fintype δ] (D₀ : δ → M.Opens) (α : δ → ℝ)
        (Ω : TopologicalSpace.Opens Y) (T : ℝ) (χ₀ A₀ : Form E Ω 2)
        (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω) (f₀ ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯),
        nativeDiscPointSlice p₀ m ε n D₀ α Ω C₀ C₁ T χ₀ A₀ g f₀ ν₀ →
        ∀ s ∈ Ioo 0 T, nativeDiscPointBlend c U ψ P C₀ C₁ (s / T) ∧
          nativeDiscPointSlice p₀ m ε n D₀ α Ω C₀ ((1 - s / T) • C₀ + (s / T) • C₁)
            s χ₀ A₀ g f₀ ν₀

/-- The proper reference forms come from the original projective maps.
The stopped path uses the original resolution, metric, potential and speed. -/
theorem native_disc_iso_marking_pointshort :
    nativeDiscIsoMarkingPointshortContract := by
  refine ⟨native_disc_iso_marking_pointmarkedcurve, ?_⟩
  intro σ A _ _ _ 𝒜 _ M X _ _ _ p₀ i _ β _ _ v hv had κ A' _ _ _ 𝒞 _ X' π i'
    γ _ _ v' hv' E _ _ _ Y _ _ _ _ _ m ε _ c a P o P₁ hs hc₀ ψ ρ hP hP₁ U hU
    C₀ C₁ h₀ h₁ n δ _ D₀ α Ω T χ₀ A₀ g f₀ ν₀ h s ht
  exact ⟨(native_disc_iso_marking_pointmixform.{0, 0, _, _, _, _, _, _}).2
    𝒜 p₀ i v hv had 𝒞 π i' v' hv' m ε c a P o P₁ hs hc₀ hP hP₁ U hU C₀ C₁ h₀ h₁ T s ht,
    native_disc_marking_pointshort p₀ m ε n D₀ α Ω C₀ C₁ T χ₀ A₀ g f₀ ν₀ h s ht⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointshort))

end DifferentialGeometry.PDE.RicciFlow
end
