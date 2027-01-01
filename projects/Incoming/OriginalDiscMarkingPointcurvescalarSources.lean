/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvescalar
import OriginalDiscMarkingPointcurveformsSources

/-! # The actual scalar equation on a normal projective curve -/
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

/-- The actual scalar equation on a normal projective curve. -/
def nativeDiscIsoMarkingPointcurvescalarContract : Prop :=
  nativeDiscIsoMarkingPointkltinitialContract.{uChart, uPt, uTar, uModel, uGrad,
    _, uResolution} 𝒜 ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)),
    nativeDiscPointFiberInput τ →
  ∀ L : ∀ n : ℕ, Set (MvPolynomial (Fin (n + 1)) ℂ) →
      Set (Projectivization ℂ (Fin (n + 1) → ℂ)),
    nativeDiscPointLocusInput τ L →
  ∀ n t : ℕ,
    let ℬ := gradeℂ n
    let 𝒞 := gradeℂ t
    let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let v₁ : Fin (t + 1) → MvPolynomial (Fin (t + 1)) ℂ := MvPolynomial.X
    let hw : ∀ i, w i ∈ ℬ 1 := MvPolynomial.isHomogeneous_X ℂ
    let h₁ : ∀ i, v₁ i ∈ 𝒞 1 := MvPolynomial.isHomogeneous_X ℂ
    ∀ {X X' : Scheme.{0}} [IsIntegral X] [IsIntegral X'] (π : X ⟶ X')
      (j : X ⟶ Proj ℬ) [IsClosedImmersion j] (i' : X' ⟶ Proj 𝒞) [IsClosedImmersion i']
      (s' : X' ⟶ Sℂ), i' ≫ baseℂ t = s' → j ≫ baseℂ n = π ≫ s' →
      Order.krullDim X = 1 → (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      nativeDiscPointBirational π → (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) →
      IsIso π ∧
      let Y := ptsℂ (π ≫ s')
      let N := ptsℂ s'
      letI := τ (π ≫ s')
      letI := τ s'
      let m := fun y : Y => y.val (IsLocalRing.closedPoint ℂ)
      let ε := fun y : Y => nativeDiscPointEvaluation y.val
      let q := fun y : Y => (⟨y.val ≫ π, by rw [Category.assoc]; exact y.property⟩ : N)
      ∃ _ : CompactSpace Y, ∃ _ : T2Space Y, T2Space N ∧ CompactSpace N ∧
      ∃ e : Y ≃ₜ N, (∀ y, e y = q y) ∧
      ∀ [ConnectedSpace Y] (F : Type uChart) [NormedAddCommGroup F] [NormedSpace ℂ F]
        [FiniteDimensional ℂ F], Module.finrank ℂ F = 1 →
        ∃ _ : ChartedSpace F Y, ∃ _ : IsManifold 𝓘(ℂ, F) ∞ Y,
        nativeDiscPointCurveCharts n j (π ≫ s') F ∧
        ∀ (aX : (Sℂ ⟶ X) → Fin (n + 1)) (PX : ∀ g, ({l // l ≠ aX g} → ℂ) → ℝ)
          (aY : (Sℂ ⟶ X') → Fin (t + 1)) (PY : ∀ g, ({l // l ≠ aY g} → ℂ) → ℝ),
        nativeDiscPointAtlas ℬ (π ≫ s') j w hw aX PX →
        nativeDiscPointAtlas 𝒞 s' i' v₁ h₁ aY PY →
        let VX := nativeDiscPointCurveForms (F := F) n j m ε
          (fun x => aX x.val) (fun x => PX x.val)
        let VY := nativeDiscPointCurveForms (F := F) t (π ≫ i') m ε
          (fun x => aY (x.val ≫ π)) (fun x => PY (x.val ≫ π))
        ∃ B₀ B₁ : Form F Y 2, VX B₀ ∧ VY B₁ ∧
          (∀ B, VX B → B = B₀) ∧ (∀ B, VY B → B = B₁) ∧
        let H := fun (x y : Y) => PX x.val fun l =>
          nativeDiscPatchEval ℬ j m ε (w (aX x.val))
            (Away.isLocalizationElem (hw (aX x.val)) (hw l)) y
        let K := fun (x y : Y) => PY (x.val ≫ π) fun l =>
          nativeDiscPatchEval 𝒞 (π ≫ i') m ε (v₁ (aY (x.val ≫ π)))
            (Away.isLocalizationElem (h₁ (aY (x.val ≫ π))) (h₁ l)) y
        ∀ (T t₀ : ℝ) (ht : t₀ ∈ Ioo 0 T),
          let χ := T⁻¹ • (B₁ - B₀)
          ∀ (Φ : ℝ → Y → ℝ) (ρ : Y → ℝ), nativeDiscPointCurveScalar T H K χ Φ ρ →
          ∃ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (φ : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
          (∀ t ∈ Ioo 0 T, ⇑(φ t) = Φ t) ∧
          (∀ t ∈ Ioo 0 T, ∀ x : Y, ∀ v w : TangentSpace 𝓘(ℝ, F) x,
            (g t).inner x v w = localDdc (fun y =>
              (1 - t / T) * H x y + t / T * K x y + Φ t y) x v (J x w)) ∧
          ∃ (a b : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯) (u v : ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
          let ξ := χ + manifoldDdc J b b.contMDiff
          B₀ + manifoldDdc J a a.contMDiff = B₀ ∧ B₀ + T • ξ = B₁ ∧
          (∀ t x, u t x = φ t x - a x - t * b x) ∧
          (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => φ r x) (v t x + b x) t) ∧
          nativeDiscPointBarrier (g t₀) g B₀ ξ (fun x => Real.exp (-(v t₀ x) / 2)) u v T ∧
          let D := RealTimeInterval.openInterval 0 T t₀ ht
          let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D := { base := { metric := g } }
          IsSolutionOn S ∧
          (∀ s ∈ Ioo 0 T, ∃ C : ℝ, ∀ t ∈ Ico s T, ∀ x, |v t x| ≤ C) ∧
          (∀ t ∈ Ioo 0 T, nativeDiscPointFactor (g t₀) (g t)) ∧
          letI : MeasurableSpace Y := borel Y
          letI : BorelSpace Y := ⟨rfl⟩
          let d := fun t x y => (riemannianEDistOf (g t) x y).toReal
          let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g t)
          ∃ h, nativeDiscPointLimit g h T ∧
          nativeDiscPointLength d (fun x y => (riemannianEDistOf h x y).toReal) T ∧
          nativeBumpGeometry S T univ ∧
          (∀ s ∈ Ioo 0 T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T) ∧
          nativeDiscHeatControl S T ∧
          ∃ P, nativeDiscPointHeat S T P ∧ nativeDiscPointCaloric d T P ∧
          nativeDiscPointPeak μ (Module.finrank ℝ F) T P ∧
          ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ q T P k ∧
            let ν := fun s y => nativeRowMeasure (μ s) (k s y)
            nativeDiscPointFocus S q T ν ∧ nativeDiscPointSpread q d ν T ∧
            let G := fun s y z =>
              let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
              nativeDiscCompletedGap (ν s y) (ν s z)
            let : PseudoMetricSpace Y := h.toPseudoMetricSpace
            nativeDiscMarkedLimit (fun y : Y => (y : UniformSpace.Completion Y)) q T G ∧
            nativeDiscPointRetained (fun y => π (m y)) q h T G

/-- Use the physical Hessian metric throughout the curve conclusion.
Only the original scalar solution and its fixed density are supplied. -/
theorem native_disc_iso_marking_pointcurvescalar :
    nativeDiscIsoMarkingPointcurvescalarContract 𝒜 := by
  obtain ⟨hfull, hcurve⟩ := native_disc_iso_marking_pointcurveforms 𝒜
  refine ⟨hfull, ?_⟩
  intro τ hτ L hL n t ℬ 𝒞 w v₁ hw h₁ X X' _ _ π j _ i' _ s' hi hj hd hn hπ hn'
  obtain ⟨hiπ, H⟩ := hcurve τ hτ L hL n t π j i' s' hi hj hd hn hπ hn'
  refine ⟨hiπ, ?_⟩
  intro Y N
  let := τ (π ≫ s')
  let := τ s'
  intro m ε q
  obtain ⟨cy, ty, tn, cn, e, he, H⟩ := H
  refine ⟨cy, ty, tn, cn, e, he, ?_⟩
  intro _ F _ _ _ hF
  obtain ⟨cY, hm, hch, H⟩ := H F hF
  refine ⟨cY, hm, hch, ?_⟩
  intro aX PX aY PY hx hy VX VY
  obtain ⟨B₀, B₁, h₀, h₁', hu₀, hu₁, hflow⟩ := H aX PX aY PY hx hy
  refine ⟨B₀, B₁, h₀, h₁', hu₀, hu₁, ?_⟩
  intro H₀ H₁ T t₀ ht χ Φ ρ hs
  obtain ⟨g, φ, hf, hg, hp⟩ := native_disc_marking_pointcurvescalar hF T t₀ ht
    H₀ H₁ B₀ B₁ h₀.1 h₁'.1 Φ ρ hs
  exact ⟨g, φ, hf, hg, hflow T t₀ ht g B₀ χ φ hp⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointcurvescalar))

end DifferentialGeometry.PDE.RicciFlow
end
