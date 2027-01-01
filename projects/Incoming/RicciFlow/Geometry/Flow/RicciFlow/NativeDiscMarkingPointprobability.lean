/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvescalar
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
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Canonical probabilities on the actual metric completion -/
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

/-- At a fixed proper clock the probability on the actual completion
is weakly continuous in the target pole. Only bounded unit-Lipschitz
tests and their regular terminal limits are used for uniqueness. -/
def nativeDiscPointProbability {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    {N W : Type*} [TopologicalSpace N] (μ : Measure V) (q : W → N) (j : W → V)
    (T : ℝ) (P : ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ) (k : N → Lp ℝ 2 μ) : Prop :=
  let C := Completion V
  letI : MeasurableSpace C := borel C
  letI : BorelSpace C := ⟨rfl⟩
  let i : ContinuousMap V C := ⟨fun x => x, Completion.coe_isometry.continuous⟩
  let ρ := fun y => (nativeRowMeasure μ (k y)).map i
  let Test := fun σ : N → Measure C =>
    ∀ f : C →ᵇ ℝ, LipschitzWith 1 f →
      let H := fun y => ∫ x, f x ∂σ y
      Continuous H ∧ ∀ x,
        Tendsto (fun t => P t (f.compContinuous i) (j x)) (𝓝[<] T) (𝓝 (H (q x)))
  (∃ h : ∀ y, IsProbabilityMeasure (ρ y),
    let R : N → ProbabilityMeasure C := fun y => ⟨ρ y, h y⟩
    Continuous R) ∧
    Test ρ ∧ ∀ σ : N → Measure C, (∀ y, IsProbabilityMeasure (σ y)) → Test σ → σ = ρ

/-- Arbitrary competing probability measures are allowed, including
measures initially supported on the added boundary of the completion. -/
def nativeDiscMarkingPointprobabilityContract : Prop :=
  ∀ {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {N W : Type*} [TopologicalSpace N] (μ : Measure V) (q : W → N) (j : W → V)
    (T : ℝ) (P : ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ) (k : N → Lp ℝ 2 μ),
    DenseRange q → nativeDiscRowTrace μ q j T P k →
      nativeDiscPointProbability μ q j T P k

open private trace_probability from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowglue

private lemma probability_ext_unit {C : Type*} [MetricSpace C] [MeasurableSpace C]
    [BorelSpace C] (μ ν : Measure C) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : ∀ f : C →ᵇ ℝ, LipschitzWith 1 f → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) :
    μ = ν := by
  let p : ProbabilityMeasure C := ⟨μ, inferInstance⟩
  let q : ProbabilityMeasure C := ⟨ν, inferInstance⟩
  have lim : Tendsto (fun _ : ℕ => p) atTop (𝓝 q) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f hb ⟨L, hl⟩
    let a : ℝ := (L : ℝ) + 1
    have ha : 0 < a := by unfold a; positivity
    let F : C →ᵇ ℝ := ⟨⟨f, hl.continuous⟩, hb⟩
    have hL : LipschitzWith 1 (a⁻¹ • F : C →ᵇ ℝ) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (a⁻¹ * f x) (a⁻¹ * f y) ≤ _ * dist x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha),
        inv_mul_le_iff₀ ha, ← Real.dist_eq]
      exact (hl.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) dist_nonneg)
    have hh := he _ hL
    change (∫ x, a⁻¹ * f x ∂μ) = ∫ x, a⁻¹ * f x ∂ν at hh
    rw [integral_const_mul, integral_const_mul] at hh
    have h := mul_left_cancel₀ (inv_ne_zero ha.ne') hh
    change Tendsto (fun _ : ℕ => ∫ x, f x ∂μ) atTop (𝓝 (∫ x, f x ∂ν))
    rw [h]
    exact tendsto_const_nhds
  have hpq : p = q := tendsto_nhds_unique tendsto_const_nhds lim
  exact congrArg (fun r : ProbabilityMeasure C => (r : Measure C)) hpq

/-- Push each actual probability along the metric inclusion. Equality
of regular traces first extends in the target variable, and the resulting
unit tests then identify the probability on the whole completion. -/
theorem native_disc_marking_pointprobability : nativeDiscMarkingPointprobabilityContract := by
  intro V _ _ _ N W _ μ q j T P k hq hk
  unfold nativeDiscPointProbability
  intro C
  let : MeasurableSpace C := borel C
  have : BorelSpace C := ⟨rfl⟩
  intro i ρ Test
  have hp (y : N) : IsProbabilityMeasure (ρ y) :=
    (Measure.isProbabilityMeasure_map_iff i.continuous.measurable.aemeasurable).mpr
      (trace_probability μ (k y) (hk.1 y).1 (hk.1 y).2)
  have hi (f : C →ᵇ ℝ) : (fun y => ∫ x, f x ∂ρ y) =
      (fun y => ∫ x, (f.compContinuous i) x ∂nativeRowMeasure μ (k y)) := by
    funext y
    exact integral_map i.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
  have ht : Test ρ := by
    intro f _ H
    refine ⟨?_, fun x => ?_⟩
    · unfold H
      rw [hi f]
      exact (hk.2 (f.compContinuous i)).1
    unfold H
    rw [congrFun (hi f) (q x)]
    exact (hk.2 (f.compContinuous i)).2 x
  refine ⟨⟨hp, ?_⟩, ht, ?_⟩
  · intro R
    apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    intro f
    change Continuous (fun y => ∫ x, f x ∂ρ y)
    rw [hi f]
    exact (hk.2 (f.compContinuous i)).1
  intro σ hσ htest
  funext y
  have := hp y
  have := hσ y
  apply probability_ext_unit
  intro f hf
  exact congrFun (hq.equalizer (htest f hf).1 (ht f hf).1 (funext fun x =>
    tendsto_nhds_unique ((htest f hf).2 x) ((ht f hf).2 x))) y

end DifferentialGeometry.PDE.RicciFlow
end
