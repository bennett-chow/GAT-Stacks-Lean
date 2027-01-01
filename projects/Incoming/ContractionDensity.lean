/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
-- Private adaptation using Peng Lu’s scalar comparison in the original affine gauge.
import LabelledDensity
import MeasuredDensity
import JacobianVolume
import MarkedWitness
import MeasuredLabels
import OpenMeasure
import TerminalMoments
import AmbientMoment

/-! # The terminal top power on the regular labels

Use the equation at one proper time. The measured label map comes
from the completion marking and the open embedding of the resolution.
No assertion of full mass across the exceptional image is implicit.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.FixedMeasure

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

open MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

set_option maxHeartbeats 1800000 in
-- Identify both projective coordinate systems with the supplied metric and marking.
/-- Use the prescribed projective atlas for the contraction on the
regular source and on its resolution. The top power of the pulled back
background on the regular labels is the reference in both conclusions. -/
theorem _root_.MMPCheck.contraction_density
    {V N X : Type} [TopologicalSpace X] [TopologicalSpace N] [T2Space N]
    {M M' R : Scheme.{0}} [IsIntegral M] {π : M ⟶ M'} {rV : V → (Spec (CommRingCat.of ℂ) ⟶ M)}
    {p : V → X} {πC : X → N}
    {E Y δ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [Fintype δ]
    [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {Ω : TopologicalSpace.Opens Y} [SigmaCompactSpace Ω]
    {n : ℕ} {α : δ → ℝ} {mem : Y → δ → Prop} {regular : Ω → Prop}
    {q : Y → N} {iV : Ω → V} {AV BV : Form E V 2}
    {T t₀ : ℝ} {l : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V}
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯}
    {D : TopologicalSpace.Opens Ω} {O : TopologicalSpace.Opens V} [PreconnectedSpace O]
    {kO : SmoothRiemannianMetric 𝓘(ℝ, E) O}
    (hn : Module.finrank ℂ E = n + 2) (hα : ∀ i, -1 < α i)
    (hm : ∀ y, y ∈ Ω ↔ ∀ i, mem y i)
    (hd : Dense (Set.range fun x : D => (x.val : Y)))
    (d t r : ℕ) (p₀ : R ⟶ M) (i₀ : M ⟶ Proj (gradeℂ d)) [IsClosedImmersion i₀]
    (j : M' ⟶ Proj (gradeℂ t)) [IsClosedImmersion j] (s : M' ⟶ Sℂ)
    (kR : R ⟶ Proj (gradeℂ r)) (h₀ : i₀ ≫ baseℂ d = π ≫ s) (h₁ : j ≫ baseℂ t = s)
    (rY : Y → (Sℂ ⟶ R)) (hy : ∀ y, (rY y ≫ p₀ ≫ π) ≫ s = 𝟙 _)
    (hc : nativeDiscPointCompatible r kR E rY)
    (hr : Function.Injective rV) (hv : ∀ y, rV y ≫ π ≫ s = 𝟙 _)
    (hV : nativeDiscPointCompatible d i₀ E rV)
    (hO : ∀ x ∈ O, ∃ U : M'.Opens,
      π (rV x (IsLocalRing.closedPoint ℂ)) ∈ U ∧ IsIso (π ∣_ U))
    (a : (Sℂ ⟶ M') → Fin (t + 1)) (P : ∀ g, ({l // l ≠ a g} → ℂ) → ℝ)
    (hi : nativeDiscPointForward E iV) (eq : ∀ x : Ω, q x.val = πC (p (iV x)))
    {τ : ℝ} {ht : τ ∈ Ioo 0 T} {S : Type} {b : S → N} {j₀ : S → V}
    (ho : IncomingOnOpen ht l π rV p πC b j₀ O kO) :
    let v : Fin (t + 1) → MvPolynomial (Fin (t + 1)) ℂ := MvPolynomial.X
    let hX : ∀ l, v l ∈ gradeℂ t 1 := MvPolynomial.isHomogeneous_X ℂ
    let z := fun y => rV y (IsLocalRing.closedPoint ℂ)
    let ev := fun y => nativeDiscPointEvaluation (rV y)
    let HY := fun y z' => P (rV y ≫ π) fun l => nativeDiscPatchEval (gradeℂ t) (π ≫ j) z ev
      (v (a (rV y ≫ π))) (Away.isLocalizationElem (hX (a (rV y ≫ π))) (hX l)) z'
    let m := fun y => rY y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (rY y)
    let c := fun p : Y => chartAt E p
    let o := fun y => a (rY y ≫ p₀ ≫ π)
    let P₁ := fun y => P (rY y ≫ p₀ ≫ π)
    let ρ := fun p z (l : {l // l ≠ o p}) =>
      nativeDiscPatchEval (gradeℂ t) (p₀ ≫ π ≫ j) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (o p))
        (Away.isLocalizationElem (hX (o p)) (hX l)) z
    nativeDiscPointAtlas (gradeℂ t) s j v hX a P →
    nativeDiscPointModel HY BV →
    MarkedWitness Ω n α mem regular q (fun y => P₁ y ∘ ρ y) iV AV BV T t₀ l
      (fun t x => φ t x) D O kO →
    letI : MeasurableSpace V := borel V
    letI : MeasurableSpace N := borel N
    let : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) D.isOpen)
    let ι := fun x : D => q x.val.val
    let i := fun x : D => iV x
    ∀ (μ : Measure V) (u : V → ℝ), RegularMeasureSolution T AV BV μ φ l u →
    MeasurableEmbedding ι ∧
    ∃ Ψ : N → ℝ, UpperSemicontinuous Ψ ∧ (∃ K : ℝ, ∀ z, |Ψ z| ≤ K) ∧
    (∀ x : Ω, Tendsto (fun s => φ s (iV x)) (𝓝[<] T) (𝓝 (Ψ (q x)))) ∧
    ∃ h : SmoothRiemannianMetric 𝓘(ℝ, E) Y, CanonicalKahlerPotential.IsKahler h ∧
    ∃ W : Ω → ℝ, adaptedVolume (h.restrictOpen Ω) W = μ.comap iV ∧
    let kD := (h.restrictOpen Ω).restrictOpen D
    let mD := fun x : D => W x
    let ψD := Ψ ∘ ι
    adaptedVolume kD mD = μ.comap i ∧
    (∃ p : ℝ, 1 < p ∧ Integrable (fun z => mD z ^ p)
      (riemannianVolumeMeasure 𝓘(ℝ, E) D kD)) ∧
    ∃ hin : ∀ x : D, i x ∈ O,
    let j := fun x : D => (⟨i x, hin x⟩ : O)
    ∃ hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV,
    let β := DifferentialForm.pullback (Subtype.val : D → Ω) contMDiff_subtype_val
      (DifferentialForm.pullback iV hr BV)
    let σ := DifferentialForm.pullback (Subtype.val : D → Ω) contMDiff_subtype_val
      (DifferentialForm.pullback iV hr (T⁻¹ • (BV - AV)))
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k : SmoothRiemannianMetric 𝓘(ℝ, E) D,
      TerminalData kD k mD ψD β σ T c C ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j ∧ nativeDiscPointIsometry k kO j ∧
      ∃ kβ : SmoothRiemannianMetric 𝓘(ℝ, E) D,
        (∀ x v w, kβ.inner x v w = β x ![v, canonicalRealTangentJ x w]) ∧
        let F := ENNReal.ofReal ((Module.finrank ℂ E).factorial : ℝ)
        let θ := (F • riemannianVolumeMeasure 𝓘(ℝ, E) D kβ).map ι
        HasHigherDensity ((μ.comap i).map ι) θ ∧
        HasHigherDensity ((F • riemannianVolumeMeasure 𝓘(ℝ, E) D k).map ι) θ := by
  intro v hX z ev HY m ε c o P₁ ρ hatlas hmodel hw
  have hpos := native_disc_marking_pointisopositive d t π i₀ j s h₀ h₁ rV hr hv hV
    a P hatlas BV hmodel
  have hg := (native_disc_marking_pointatlas (gradeℂ t) (p₀ ≫ π) s j v hX a P
    hatlas rY hy hc.1).1
  rw [Category.assoc p₀ π j] at hg
  refine labelled_density hn hα hm hd (fun x hx => hpos x (hO x hx)) ?_ hw hi eq ho
  intro U hu γ bg h hk
  exact projective_jacobian (gradeℂ t) (p₀ ≫ π ≫ j) v hX m ε o P₁ hc.1 hg
    h hk U hu γ bg

end DifferentialGeometry.PDE.RicciFlow.FixedMeasure
end
