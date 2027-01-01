/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingJet

/-! # Partition energy from bilinear trace symmetry -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Integrate a partition of smooth tests using bilinear trace symmetry.
All measurable objects precede the pointwise derivative projections. -/
def nativeDiscMarkingIntegratedContract : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] (σ : Measure X) (j : X → Y) {l : ℕ}
    (w U V : Fin l → Y → ℝ) (D T : (Y → ℝ) → X → ℝ) (W : Y → ℝ) (α J : ℝ) (R : X → ℝ),
    (∀ x, (∀ i, 0 ≤ w i x) ∧ (∑ i, w i x) = 1) →
    (∀ i, Integrable (fun x => w i (j x) * T (V i) x) σ ∧
      Integrable (fun x => V i (j x) * T (w i) x) σ ∧
      (∫ x, w i (j x) * T (V i) x ∂σ) = ∫ x, V i (j x) * T (w i) x ∂σ) →
    Integrable R σ →
    (∀ᵐ x ∂σ, (∑ i, Real.sqrt (D (w i) x)) ^ 2 + ∑ i, |T (w i) x| ≤ J * R x) →
    (∀ᵐ x ∂σ, ∃ (g h : Fin l → ℝ) (u b : ℝ),
      (∑ i, h i) = 0 ∧ (∑ i, T (w i) x) = 0 ∧
      D W x = ((∑ i, w i (j x) * g i) + ∑ i, U i (j x) * h i) ^ 2 ∧
      (∑ i, |h i|) ^ 2 ≤ (∑ i, Real.sqrt (D (w i) x)) ^ 2 ∧
      ∀ i, (0 < w i (j x) → g i ^ 2 ≤ T (V i) x) ∧
        (h i ≠ 0 → |U i (j x) - u| ≤ Real.sqrt α) ∧
        (T (w i) x ≠ 0 → |V i (j x) - b| ≤ α)) →
    nativePartitionGreen σ (D W) α (J * ∫ x, R x ∂σ)

/-- Only the Green differences and the cost are integrated. The
projection and comparison centers are selected after fixing a point. -/
theorem native_disc_marking_integrated : nativeDiscMarkingIntegratedContract := by
  intro X Y _ σ j l w U V D T W α J R hw hgreen hR hcost hjet
  let G := fun i x => w i (j x) * T (V i) x - V i (j x) * T (w i) x
  refine ⟨l, G, fun x => J * R x, ?_, hR.const_mul J, (integral_const_mul _ _).le, ?_⟩
  · intro i
    obtain ⟨h₁, h₂, he⟩ := hgreen i
    refine ⟨h₁.sub h₂, ?_⟩
    unfold G
    rw [integral_sub h₁ h₂, he, sub_self]
  · filter_upwards [hjet, hcost] with x hx hcx
    obtain ⟨g, h, u, b, hh, ht, hd, hb, hi⟩ := hx
    refine ⟨fun i => w i (j x), fun i => U i (j x), fun i => V i (j x), g, h,
      fun i => T (V i) x, fun i => T (w i) x, u, b, (hw _).2, hh, ht, hd,
      (add_le_add_left hb _).trans hcx, fun i => ⟨rfl, (hw _).1 i, hi i⟩⟩

end DifferentialGeometry.PDE.RicciFlow
end
