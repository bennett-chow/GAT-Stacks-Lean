/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Theorems.Statements

/-!
# Unit initial-radius pseudolocality propositions

These are the exact normalized inputs of the contradiction engine. Their
reduction to arbitrary initial radius requires the separate parabolic-scaling
producer; merely declaring them does not prove either endpoint.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry RicciFlow.Geometry.Flow
open scoped Manifold ContDiff
universe u
namespace RicciFlow.Pseudolocality

/-- Complete unit-scale estimate for a fixed pair of universal constants. -/
def CompleteUnitScaleEstimate (n : ℕ) (a δ e : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
    (p : M) (ε : ℝ), 0 < ε → ε ≤ e → IsRicciFlowOn g (Icc 0 (ε ^ 2)) →
    (∀ t ∈ Icc 0 (ε ^ 2), RiemannianMetricComplete (g t)) →
    UniformCurvatureBound g (Icc 0 (ε ^ 2)) →
    InitialGeometry (g 0) p 1 δ → EstimatePlus g p 1 ε e a

/-- Closed unit-scale estimate, without added completeness or curvature assumptions. -/
def ClosedUnitScaleEstimate (n : ℕ) (a δ e : ℝ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
    (p : M) (ε : ℝ), 0 < ε → ε ≤ e → IsRicciFlowOn g (Icc 0 (ε ^ 2)) →
    InitialGeometry (g 0) p 1 δ → EstimatePlus g p 1 ε e a

/-- Normalized complete P+ statement; this proposition is not yet proved. -/
def NormalizedCompletePseudolocalityPlus (n : ℕ) (a : ℝ) : Prop :=
  ∃ δ e : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < e ∧ e ≤ 1 ∧ CompleteUnitScaleEstimate.{u} n a δ e

/-- Normalized closed P+ statement; this proposition is not yet proved. -/
def NormalizedClosedPseudolocalityPlus (n : ℕ) (a : ℝ) : Prop :=
  ∃ δ e : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < e ∧ e ≤ 1 ∧ ClosedUnitScaleEstimate.{u} n a δ e

end RicciFlow.Pseudolocality
