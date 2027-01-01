/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtargetform
import OriginalDiscMarkingPointhorizontalSources

/-! # Exact terminal form and full regular metric comparison -/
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

/-- Exact terminal form and full regular metric comparison. -/
def nativeDiscIsoMarkingPointtargetformContract : Prop :=
  nativeDiscIsoMarkingPointhorizontalContract.{uChart, uResolution, 0, 0, 0, 0, 0, 0, 0} ∧
  ∀ {M X X' : Scheme.{0}} (p₀ : M ⟶ X) (π : X ⟶ X') (n : ℕ)
    (i : X' ⟶ Proj (gradeℂ n))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [ChartedSpace F Y]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ Y] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space Y] [T2Space V] [SigmaCompactSpace V] (Ω : TopologicalSpace.Opens Y)
    [SigmaCompactSpace Ω] (j : Ω → V) (hj : nativeDiscPointForward F j),
    DenseRange j →
  ∀ (u : Y → (Sℂ ⟶ M)) (r : V → (Sℂ ⟶ X)), (∀ x : Ω, r (j x) = u x.val ≫ p₀) →
  ∀ (a : (Sℂ ⟶ X') → Fin (n + 1)) (P : ∀ g, ({l // l ≠ a g} → ℂ) → ℝ),
    let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let hw : ∀ l, w l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
    let m := fun y => u y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (u y)
    let z := fun y => r y (IsLocalRing.closedPoint ℂ)
    let ev := fun y => nativeDiscPointEvaluation (r y)
    let H := fun y x => P (r y ≫ π) fun l => nativeDiscPatchEval (gradeℂ n) (π ≫ i) z ev
      (w (a (r y ≫ π))) (Away.isLocalizationElem (hw (a (r y ≫ π))) (hw l)) x
    let o := fun p => a (u p ≫ p₀ ≫ π)
    let K := fun p x => P (u p ≫ p₀ ≫ π) fun l =>
      nativeDiscPatchEval (gradeℂ n) (p₀ ≫ π ≫ i) m ε
        (w (o p)) (Away.isLocalizationElem (hw (o p)) (hw l)) x
    ∀ (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F) (B : Form F V 2) (C : Form F Y 2),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y ∧ p ∈ (c p).source) →
      (∀ p, c p p ∈ U p) → nativeDiscPointModel H B →
      nativeDiscPointBackground c U (fun p => K p ∘ (c p).symm) C →
      nativeDiscPointTargetForm Ω j hj.1 B C ∧
    ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Ω)
      (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
      (ν : ℝ → C^∞⟮𝓘(ℝ, F), V; ℝ⟯) (T τ N : ℝ) (D : V → ℝ) (ht : τ ∈ Ioo 0 T),
      0 < N → (∀ y, 0 < D y) →
      (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (h t)) →
      (∀ t ∈ Ioo 0 T, ∀ y, ν t y = 2 * Real.log (N * chartDensity (h t) y y / D y)) →
      nativeDiscJointMetric h T → nativeDiscPointTransport j h g →
      let ν₀ := fun t => (⟨(ν t) ∘ j, (ν t).contMDiff.comp
        (SchwarzPotential.contMDiff_real_of_complex hj.1)⟩ : C^∞⟮𝓘(ℝ, F), Ω; ℝ⟯)
      let R := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C
      let I := RealTimeInterval.openInterval 0 T τ ht
      let S : SolutionOn (I := 𝓘(ℝ, F)) (M := Ω) I := { base := { metric := g } }
      let A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) I := { base := { metric := h } }
      IsSolutionOn S → nativeDiscPointHorizontal g ν₀ R T →
      IsSolutionOn A ∧ nativeDiscPointLocalOrder h B T τ

open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas
open DifferentialGeometry.Topology.Manifold

/-- The two projective evaluations agree before taking derivatives. Thus
the original horizontal tensor controls the full regular evolution. -/
theorem native_disc_iso_marking_pointtargetform :
    nativeDiscIsoMarkingPointtargetformContract := by
  refine ⟨native_disc_iso_marking_pointhorizontal, ?_⟩
  intro M X X' p₀ π n i F _ _ _ Y V _ _ _ _ _ _ _ _ _ Ω _ j hj hd u r hi a P w hw m ε z ev
    H o K c U B C hc hu hb hC
  have hmatch (x : Ω) : H (j x) ∘ j = K x.val ∘ (Subtype.val : Ω → Y) := by
    let R := fun (t : Sℂ ⟶ X') (g : Sℂ ⟶ X) => P t fun l =>
      nativeDiscPatchEval (gradeℂ n) (π ≫ i)
        (fun g : Sℂ ⟶ X => g (IsLocalRing.closedPoint ℂ))
        (fun g => nativeDiscPointEvaluation g) (w (a t))
        (Away.isLocalizationElem (hw (a t)) (hw l)) g
    funext y
    change R (r (j x) ≫ π) (r (j y)) = K x.val y.val
    rw [hi, hi, Category.assoc]
    exact congrArg (P (u x.val ≫ p₀ ≫ π)) (funext fun l =>
      (atlas_patch (gradeℂ n) p₀ (π ≫ i) (u y.val) _
        (Away.isLocalizationElem (hw (o x.val)) (hw l))).symm)
  have he := native_disc_marking_pointtargetform Ω j hj.1 c U H K B C hc hu hb hC hmatch
  refine ⟨he, ?_⟩
  intro g h ν T τ N D ht hN hD hk hν hjoint hg ν₀ R I S A hS hhor
  obtain ⟨b, W, hw', hv, hbounds⟩ := hhor
  obtain ⟨O, f, _, hf⟩ := hj.2
  let e : Ω ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ O :=
    ⟨f.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff⟩
  have hj' : j = (Subtype.val : O → V) ∘ e := (funext hf).symm
  have hl : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ j := by
    rw [hj']
    intro x
    exact (e.isLocalDiffeomorph x).comp 𝓘(ℝ, F) V (isLocalDiffeomorph_subtype_val O (e x))
  refine ⟨native_disc_marking_heatflow T τ ht g h j hl hd (fun t _ => hg t) hS hjoint, ?_⟩
  apply (native_disc_iso_marking_pointlocalorder.{0, 0, 0, 0, 0, _, _, _}).2
    h B ν T τ N D ht hN hD hk hν j hj hd g b W hg hw' hv
  unfold nativeDiscPointTargetForm at he
  rw [he]
  exact hbounds

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointtargetform))

end DifferentialGeometry.PDE.RicciFlow
end
