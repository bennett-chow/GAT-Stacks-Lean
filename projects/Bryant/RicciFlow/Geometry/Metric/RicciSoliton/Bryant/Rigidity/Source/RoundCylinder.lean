/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.HeatPresentation
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalVossWeyl
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # The standard spherical shrinking cylinder as a measured heat flow -/

open Set Filter MeasureTheory Manifold Bamler
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
noncomputable section
namespace BryantBlueprint
universe u
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

/-- The spatial heat operator of the product metric at time t < 0. -/
def cylinderHeatOperator (t : ℝ) (φ : RoundCylinder → ℝ) (p : RoundCylinder) :=
  if ht : t < 0 then
    let G := cylinderSliceMetric ⟨t, ht⟩
    laplacian (LeviCivita G) G φ p
  else 0

/-- Uniform probability on the actual unit three-sphere, times the centered line Gaussian
with variance −2t. A constant axial translation is absorbed into the chosen coordinates. -/
def cylinderConjugate (t : ℝ) : Measure RoundCylinder :=
  let area := (volume : Measure (Euc 4)).toSphere
  ((area univ)⁻¹ • area).prod (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (-2 * t)))

/-- The explicit shrinker measure is normalized. -/
instance (t : ℝ) : IsProbabilityMeasure (cylinderConjugate t) := by
  let : NeZero (volume : Measure (Euc 4)).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  unfold cylinderConjugate
  infer_instance

/-- Every nonempty open subset of a negative cylinder slice has positive shrinker mass. -/
theorem cylinderConjugate_support {t : ℝ} (ht : t < 0) :
    (cylinderConjugate t).support = univ := by
  let area := (volume : Measure (Euc 4)).toSphere
  let : ((area univ)⁻¹ • area).IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul area (ENNReal.inv_ne_zero.mpr (measure_ne_top area univ))
  have hv : Real.toNNReal (-2 * t) ≠ 0 := (Real.toNNReal_pos.mpr (by linarith)).ne'
  let : (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (-2 * t))).IsOpenPosMeasure :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  exact Measure.support_eq_univ (μ := ((area univ)⁻¹ • area).prod
    (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (-2 * t))))

/-- Both the time-dependent metric and the transition measures use one identification on
all negative times; the distinguished conjugate flow has the normalized shrinker measure. -/
def IsRoundShrinkingCylinder (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  ∃ (h : Iio (0 : ℝ) ⊆ Q.times) (e : SliceCoordinates RoundCylinder (Q.flow.restrict h)),
    IsGeometricPresentation e cylinderSliceEDist
      (fun φ => ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ) cylinderHeatOperator ∧
    ∀ t : Iio (0 : ℝ),
      Measure.map (e t) (cylinderConjugate t) = (Q.conjugate.probability ⟨t, h t.2⟩).toMeasure

/-- A genuine tangent at infinity, including its distinguished probability measures. -/
def HasShrinkingCylinderTangent {J : Set ℝ} (F : MetricFlow.{u} J) : Prop :=
  ∃ (s : J) (p : F.Slice s) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))),
    F.IsTangentFlowAtInfinity s p Q ∧ IsRoundShrinkingCylinder Q

theorem IsRoundShrinkingCylinder.roundSlices {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : IsRoundShrinkingCylinder Q) : HasRoundThreeCylinderSlices Q := by
  obtain ⟨h, e, hg, _⟩ := hQ
  intro s
  refine ⟨h s.property, (e s).symm.toEquiv, fun x y => ?_⟩
  have hd := hg.distance s ((e s).symm x) ((e s).symm y)
  have heq := congrArg₂ (fun a b : (Q.flow.restrict h).Slice s => edist a b)
    ((e s).apply_symm_apply x) ((e s).apply_symm_apply y)
  exact heq.symm.trans hd


end BryantBlueprint
