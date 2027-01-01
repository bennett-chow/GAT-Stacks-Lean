/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmonotone
import OriginalDiscMarkingPointsourceSources

/-! # Monotonicity and supremum of the physical completed-row distances -/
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

/-- Monotonicity and supremum of the physical completed-row distances. -/
def nativeDiscIsoMarkingPointmonotoneContract : Prop :=
  nativeDiscIsoMarkingPointsourceContract.{uChart, uResolution} ∧
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    [T2Space V] [PreconnectedSpace V] [MeasurableSpace V] [BorelSpace V]
    {N : Type*} [TopologicalSpace N] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (T : ℝ) (μ : ℝ → Measure V) (k : ∀ s, N → Lp ℝ 2 (μ s))
    (P : ℝ → ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ), 0 < T →
    (∀ a ∈ Ioo 0 T, ∀ z, nativeFixedPoleHeat a T (fun s => nativeRowMeasure (μ s) (k s z)) P) →
    (∀ s ∈ Ioo 0 T,
      let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
      let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
      CompactSpace (UniformSpace.Completion V) ∧ nativeDiscPointDualGap (μ s) (k s)) →
    (∀ r ∈ Ioo 0 T, ∀ f : V →ᵇ ℝ,
      (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf (g r) x y) →
      ∀ s ∈ Ioo r T, ∀ x y, edist (P r s f x) (P r s f y) ≤ riemannianEDistOf (g s) x y) →
    let G := fun s y z =>
      let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
      let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
      nativeDiscCompletedGap (nativeRowMeasure (μ s) (k s y)) (nativeRowMeasure (μ s) (k s z))
    ∀ {W Z : Type*} [PseudoMetricSpace Z] (j : W → Z) (q : W → N),
      nativeDiscMarkedLimit j q T G →
      nativeDiscPointOrdered T G (fun y z => limUnder (𝓝[<] T) (fun s => G s y z))

/-- Use the same terminal marking and the same limit appearing in the original comparison. -/
theorem native_disc_iso_marking_pointmonotone : nativeDiscIsoMarkingPointmonotoneContract := by
  refine ⟨native_disc_iso_marking_pointsource, ?_⟩
  intro F _ _ _ V _ _ _ _ _ _ _ N _ g T μ k P ht hrow hdual hprop G W Z _ j q hm
  obtain ⟨e, _, _, hu, he, _⟩ := hm
  apply native_disc_marking_pointmonotone g T μ k P ht hrow hdual hprop
  intro y z
  rw [← congrFun (congrFun he y) z]
  exact hu.tendsto_at (y, z)

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_pointmonotone))

end DifferentialGeometry.PDE.RicciFlow
end
