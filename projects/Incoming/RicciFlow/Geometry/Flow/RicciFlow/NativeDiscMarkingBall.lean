/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingWindow

/-! # Arbitrary radius submean on a chart ball -/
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

/-- Pass the unit holomorphic disc inequality to translated
affine discs of arbitrary positive radius inside the open domain. -/
def nativeDiscMarkingBallContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (V : E → ℝ) (U : Set E), Measurable V → IsOpen U →
    (∀ (G : ℂ → E) (R : ℝ), 1 < R →
      (∀ z ∈ Metric.ball (0 : ℂ) R, ContDiffAt ℂ 2 G z ∧ G z ∈ U) →
      V (G 0) ≤ Real.circleAverage (V ∘ G) 0 1) →
    ∀ B : ℝ, (∀ z ∈ U, |V z| ≤ B) →
    ∀ x d : E, ∀ r : ℝ, 0 < r →
      (∀ z ∈ Metric.closedBall (0 : ℂ) r, x + z • d ∈ U) →
      0 ≤ Real.circleAverage (fun z : ℂ => V (x + z • d) - V x) 0 r

open Metric
open private scale_circle from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSmoothMean

/-- Enlarge the parameter disc, keeping the center and
the radius of the averaging circle fixed. -/
theorem native_disc_marking_ball : nativeDiscMarkingBallContract := by
  intro E _ _ _ _ _ V U hm hu h B hb x d r hr hd
  let G := fun z : ℂ => x + z • ((x + (r : ℂ) • d) - x)
  have hG : ContDiff ℂ 2 G := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hsub : closedBall (0 : ℂ) 1 ⊆ G ⁻¹' U := by
    intro z hz
    change G z ∈ U
    dsimp only [G]
    rw [add_sub_cancel_left, smul_smul]
    apply hd
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
    rw [mem_closedBall, dist_zero_right] at hz
    exact mul_le_of_le_one_left hr.le hz
  obtain ⟨e, he, he'⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open
    (hu.preimage hG.continuous) hsub
  rw [thickening_closedBall he zero_le_one] at he'
  have h₁ := h G (e + 1) (lt_add_of_pos_left _ he) (fun _ hz => ⟨hG.contDiffAt, he' hz⟩)
  rw [show G 0 = x by simp [G]] at h₁
  have hi : CircleIntegrable (fun z : ℂ => V (x + z • d)) 0 r := by
    rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    have hm' : Measurable (fun t : ℝ => V (x + circleMap 0 r t • d)) :=
      hm.comp (continuous_const.add ((continuous_circleMap _ _).smul continuous_const)).measurable
    apply Integrable.of_bound hm'.aestronglyMeasurable B
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs]
    exact hb _ (hd _ (by rw [mem_closedBall, dist_zero_right, norm_circleMap_zero,
      abs_of_pos hr]))
  rw [Real.circleAverage_fun_sub hi (circleIntegrable_const _ _ _), Real.circleAverage_const,
    ← scale_circle V x d r]
  exact sub_nonneg.mpr h₁

end DifferentialGeometry.PDE.RicciFlow
end
