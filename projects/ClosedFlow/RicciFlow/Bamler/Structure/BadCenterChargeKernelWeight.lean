/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.StoppingWindowGaussianTail

/-! # Kernel powers against the macro-pole potential weight

In dimension four, for the macro pole `(X.data.basepoint, 0)`, a power
`K ^ (1 - α)` of the original kernel equals `(4π(-s)) ^ (2α) · K · e^{α f}`,
where `f` is the actual normalized kernel potential. On the window
`s ∈ [-4, -1/2]` the prefactor is at most `(16π) ^ (2α)`.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure
universe u uE
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The exact four-dimensional identity between a kernel power and the
potential-weighted kernel at the macro pole. -/
theorem ClosedUnitRicciSource.kernel_rpow_one_sub_eq_weighted
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) (α : ℝ) {s : ℝ} (has : X.kernelStart ≤ s) (hs : s < 0)
    (z : X.data.M) :
    X.kernel X.data.basepoint 0 z s ^ (1 - α) =
      (4 * Real.pi * (0 - s)) ^ (2 * α) *
        (X.kernel X.data.basepoint 0 z s *
          Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
            X.data.basepoint z)) := by
  have hK : 0 < X.kernel X.data.basepoint 0 z s := by
    have hh := X.isKernel.positive s X.time has (by rw [htime]; exact hs) le_rfl
      X.data.basepoint z
    simpa only [htime] using hh
  have hP : 0 < 4 * Real.pi * (0 - s) := by
    have := Real.pi_pos
    have : 0 < 0 - s := by linarith only [hs]
    positivity
  rw [kernelPotential, hdim, Real.rpow_def_of_pos hK, Real.rpow_def_of_pos hP]
  conv_rhs => rw [← Real.exp_log hK]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  rw [Real.log_exp]
  ring

/-- On the window `s ∈ [-4, -1/2]`, a kernel power at the macro pole is
bounded by the potential-weighted kernel with constant `(16π) ^ (2α)`. -/
theorem ClosedUnitRicciSource.kernel_rpow_one_sub_le_weighted
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (has : X.kernelStart ≤ s) (hs : s ∈ Icc (-4 : ℝ) (-1 / 2)) (z : X.data.M) :
    X.kernel X.data.basepoint 0 z s ^ (1 - α) ≤
      (16 * Real.pi) ^ (2 * α) *
        (X.kernel X.data.basepoint 0 z s *
          Real.exp (α * kernelPotential X.data.S.base.metric X.kernel s 0
            X.data.basepoint z)) := by
  have hs0 : s < 0 := by linarith only [hs.2]
  rw [X.kernel_rpow_one_sub_eq_weighted hdim htime α has hs0 z]
  have hK : 0 ≤ X.kernel X.data.basepoint 0 z s := by
    have hh := (X.isKernel.positive s X.time has (by rw [htime]; exact hs0) le_rfl
      X.data.basepoint z).le
    simpa only [htime] using hh
  have hpi := Real.pi_pos
  have hP : 0 ≤ 4 * Real.pi * (0 - s) := by
    have : 0 ≤ 0 - s := by linarith only [hs0]
    positivity
  have hPle : 4 * Real.pi * (0 - s) ≤ 16 * Real.pi := by
    nlinarith only [hpi, hs.1]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK (Real.exp_pos _).le)
  exact Real.rpow_le_rpow hP hPle (by linarith only [hα.1])

end RicciFlow.Bamler.Structure
