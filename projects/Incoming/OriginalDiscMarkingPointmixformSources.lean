/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmixform
import OriginalDiscMarkingPointmixSources

/-! # Proper backgrounds and all open restrictions -/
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

/-- Proper backgrounds and all open restrictions. -/
def nativeDiscIsoMarkingPointmixformContract : Prop :=
  nativeDiscIsoMarkingPointmarkedcurveContract.{uChart, uResolution} ∧
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M X : Scheme.{0}} [IsIntegral X]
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
      ∀ (T s : ℝ), s ∈ Ioo 0 T → nativeDiscPointBlend c U ψ P C₀ C₁ (s / T)

/-- Apply the projective ratio and Levi results in the actual charts, then
restrict the same closed forms to every nonempty open locus. -/
theorem native_disc_iso_marking_pointmixform :
    nativeDiscIsoMarkingPointmixformContract := by
  refine ⟨native_disc_iso_marking_pointmarkedcurve, ?_⟩
  intro σ A _ _ _ 𝒜 _ M X _ p₀ i _ β _ _ v hv had κ A' _ _ _ 𝒞 _ X' π i'
    γ _ _ v' hv' E _ _ _ Y _ _ _ _ _ m ε _ c a P o P₁ hs hc₀ ψ ρ hP hP₁ U hU
    C₀ C₁ h₀ h₁ T s ht
  obtain ⟨V₀, ho₀, hv₀, _⟩ :=
    native_disc_marking_pointambient 𝒜 (p₀ ≫ i) v hv m ε a P c hs hc₀ hP
  obtain ⟨V₁, ho₁, hv₁, _⟩ :=
    native_disc_marking_pointambient 𝒞 (p₀ ≫ π ≫ i') v' hv' m ε o P₁ c hs hc₀ hP₁
  refine native_disc_marking_pointmixform c U ψ ρ P P₁ C₀ C₁ (s / T)
    (fun p => (hU p).1.mem_nhds (hU p).2.2) h₀ h₁ ?_
  intro p
  have h₀' := (ho₀ p).1.mem_nhds (ho₀ p).2.2
  have h₁' := (ho₁ p).1.mem_nhds (ho₁ p).2.2
  refine (native_disc_iso_marking_pointmix.{0, 0, _, _, _, _, _}).2
    𝒜 p₀ i v hv had (m ∘ (c p).symm) (fun y => ε ((c p).symm y)) (c p p) (a p)
    (hs.1.1.continuousAt.comp ((c p).continuousAt_symm ((ho₀ p).2.1 (ho₀ p).2.2))) ?_
    𝒞 π i' v' hv' (o p) (hv₁ p _ (ho₁ p).2.2).1 (P p) (P₁ p) ?_ T s ht
  · filter_upwards [h₀'] with z hz
    exact (native_disc_marking_pointpatch 𝒜 (p₀ ≫ i) v hv E m ε hs (c p) (hc₀ p).1
      z ((ho₀ p).2.1 hz) (a p) (hv₀ p z hz).1).1
  filter_upwards [h₀', h₁'] with z hz hy
  refine ⟨(hv₀ p z hz).2.1.of_le (by simp), (hv₀ p z hz).2.2.1,
    (hv₁ p z hy).2.1.of_le (by simp), ?_⟩
  intro w
  by_cases hw : w = 0
  · simp [hw, nativeDiscLevi]
  exact ((hv₁ p z hy).2.2.1 w hw).le

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointmixform))

end DifferentialGeometry.PDE.RicciFlow
end
