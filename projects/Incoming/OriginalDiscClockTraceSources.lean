/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockTrace
import OriginalDiscSourceInverseSources

/-! # Weighted comparison of the actual incoming speeds -/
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

/-- The same positive reference density is used at every
clock, including the observation time. Compare the forms
on the actual tangent space. No auxiliary metric is chosen. -/
def nativeDiscVelocityTraceContract (h g : SmoothRiemannianMetric II M) : Prop :=
  ∀ (x : M) (R : ℝ), 0 < R →
    ∀ {ι : Type*} [Fintype ι] (G : ι → SmoothRiemannianMetric II M) (a l : ι → ℝ),
    (∀ i, 0 ≤ a i) → (∀ i, 0 < l i) → (∑ i, a i * l i) = 1 →
    (∀ u : TangentSpace II x, (∑ i, a i * (G i).inner x u u) ≤ g.inner x u u) →
    let v := fun q => 2 * Real.log (riemannianVolumeDensity h q x / R)
    (∑ i, a i * l i * (v (G i) - (Module.finrank ℝ E : ℝ) * Real.log (l i))) ≤ v g

open private frame_orthonormal from RicciFlow.Geometry.Operator.KahlerDirichletHessian
open MixedTrace

/-- At the observation metric the Gram determinant is one.
The reference Gram term and the fixed density offset cancel
because the velocity weights sum to one. -/
theorem native_disc_velocity_trace (h g : SmoothRiemannianMetric II M) :
    nativeDiscVelocityTraceContract h g := by
  intro x R hR ι _ G a l ha hl hw ho v
  let b := smoothOrthoFrameBasis g x
  let A := fun q => metricGram q x b
  have hg : A g = 1 := by
    ext i j
    exact frame_orthonormal g x i j
  have hp (q) : (A q).PosDef := metricGram_posDef q x b
  have hv (q) : v q = Real.log (A q).det - Real.log (A h).det - 2 * Real.log R := by
    have hh := (hp h).det_pos
    have hq := (hp q).det_pos
    dsimp only [v]
    rw [riemannianVolumeDensity_eq_gram_ratio h q x b,
      Real.log_div (Real.sqrt_pos.mpr (div_pos hq hh)).ne' hR.ne',
      Real.log_sqrt (div_pos hq hh).le, Real.log_div hq.ne' hh.ne']
    dsimp only [A]
    ring
  have hd (j) : (∑ i, a i * A (G i) j j) ≤ 1 := by
    have he : g.inner x (b j) (b j) = 1 := by
      change A g j j = 1
      rw [hg, Matrix.one_apply_eq]
    exact (ho (b j)).trans_eq he
  have H := native_disc_clock_trace (fun i => A (G i)) a l (fun i => hp _) ha hl hw hd
  have he (i) : v (G i) = Real.log (A (G i)).det + v g := by
    rw [hv (G i), hv g, hg, Matrix.det_one, Real.log_one]
    ring
  simp_rw [he, add_sub_right_comm _ (v g), mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  exact add_le_of_nonpos_left H

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_velocity_trace))

end DifferentialGeometry.PDE.RicciFlow
end
