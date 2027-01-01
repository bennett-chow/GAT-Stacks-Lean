/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvecharts
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcharttrace
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointminors
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointchartsplit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalkjets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointnormalcurve
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlocusinput
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointordinary
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointzeros
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgraphatlas
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointimplicit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpositive
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmodel
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Both projective endpoint forms from the actual ambient germs -/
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

/-- Each endpoint form glues the actual potentials and satisfies the
directional Levi test in the same projective ratios. -/
def nativeDiscPointCurveForms {X : Scheme.{0}} (n : ℕ) (j : X ⟶ Proj (gradeℂ n))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    (a : Y → Fin (n + 1)) (P : ∀ y, ({l // l ≠ a y} → ℂ) → ℝ)
    (B : Form F Y 2) : Prop :=
  let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hw : ∀ i, w i ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let H := fun p y => P p fun l => nativeDiscPatchEval (gradeℂ n) j m ε (w (a p))
    (Away.isLocalizationElem (hw (a p)) (hw l)) y
  nativeDiscPointModel H B ∧ nativeDiscPointAmbient (gradeℂ n) j w hw m ε B

/-- No rank hypothesis on the endpoint morphism is used in this construction. -/
def nativeDiscMarkingPointcurveformsContract : Prop :=
  ∀ {X : Scheme.{0}} (n : ℕ) (j : X ⟶ Proj (gradeℂ n))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    (a : Y → Fin (n + 1)) (P : ∀ y, ({l // l ≠ a y} → ℂ) → ℝ),
    let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let hw : ∀ i, w i ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
    nativeDiscPointSections F m ε → nativeDiscPointGerms (gradeℂ n) j w hw m ε a P →
      ∃! B : Form F Y 2, nativeDiscPointCurveForms n j m ε a P B

private lemma curve_levi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (f : Y → ℝ) (p : Y) (w : TangentSpace 𝓘(ℝ, F) p) :
    nativeDiscLevi (f ∘ (chartAt F p).symm) (chartAt F p p) w = localDdc f p w (J p w) := by
  rw [localDdc_eq_modelDdc]
  let a : F := w
  have hj : (J p w : F) = Complex.I • a :=
    FCapacityNineConsumers.canonicalRealTangentJ_eq_smul (E := F) p a
  have hJ := congrArg (modelDdc (f ∘ (chartAt F p).symm) (chartAt F p p) a) hj
  refine Eq.trans ?_ hJ.symm
  change nativeDiscLevi _ _ a = _
  simp only [modelDdc, nativeDiscLevi, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
    map_neg]
  ring

/-- The glued form and the chart Levi expression agree on the actual
rotated vectors. The full two-form model gives uniqueness. -/
theorem native_disc_marking_pointcurveforms : nativeDiscMarkingPointcurveformsContract := by
  intro X n j F _ _ _ Y _ _ _ _ m ε a P w hw hs hg
  obtain ⟨B, hb, hu⟩ := native_disc_marking_pointmodel (gradeℂ n) j w hw m ε a P hs hg
  refine ⟨B, ⟨hb, hb.1.2, ?_⟩, fun C hc => hu C hc.1⟩
  intro p c
  obtain ⟨hp, hd, hpos, _⟩ := (hg p).self_of_nhds
  refine ⟨a p, P p, hp, ?_⟩
  intro Z D
  let R := fun y (l : {l // l ≠ a p}) =>
    nativeDiscPatchEval (gradeℂ n) j m ε (w (a p)) (Away.isLocalizationElem (hw (a p)) (hw l)) y
  have he : D (Z (c p)) = R p := by
    change R (c.symm (c p)) = R p
    rw [c.left_inv (mem_chart_source F p)]
  refine ⟨by rw [he]; exact hd.of_le (by simp), by rw [he]; exact hpos, ?_⟩
  intro v
  rw [(hb.2 p).2]
  exact curve_levi (P p ∘ R) p v

end DifferentialGeometry.PDE.RicciFlow
end
