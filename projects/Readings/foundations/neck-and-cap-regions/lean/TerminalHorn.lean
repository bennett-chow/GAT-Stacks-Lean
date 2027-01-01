/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Curvature.WarpedProduct
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricExistence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarSublevel
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Regular terminal cores and a model horn

A genuine incoming Ricci-flow slab has a smooth terminal metric with compact
scalar sublevels. The model with warping radius `u² / L` illustrates how a horn
can be incomplete while its metric in each small curvature neighborhood becomes
cylindrical. The model is a Riemannian time slice.
-/

noncomputable section

open Set DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace RicciFlow.TerminalHorn

/-- One terminal limit metric works for every low-curvature core. -/
theorem exists_terminal_metric_with_compact_cores {P : OrientedThreeStage} {a T : ℝ}
    (G : P.IncomingSlab a T) :
    ∃ L : G.TerminalLimitMetric, ∀ ρ : ℝ, 0 < ρ →
      IsCompact {x : G.terminalRegularOpen | metricScalarAt L.metric x ≤ (ρ ^ 2)⁻¹} ∧
      {c : ConnectedComponents G.terminalRegularOpen |
        ∃ x : G.terminalRegularOpen, ConnectedComponents.mk x = c ∧
          metricScalarAt L.metric x ≤ (ρ ^ 2)⁻¹}.Finite := by
  obtain ⟨L⟩ := G.nonempty_terminalLimitMetric
  refine ⟨L, fun ρ _ => ?_⟩
  exact ⟨L.isCompact_scalar_sublevel _, L.finite_components_meeting_scalar_sublevel _⟩

/-- Pull back the metric pairing by `u = u₀ + f(u₀) z`, then divide by `f(u₀)²`.
The fiber pairing `h` can be the unit sphere metric at any point and in any frame. -/
theorem rescaled_horn_pairing {F : Type*} (h : F → F → ℝ) {L u : ℝ}
    (hL : 0 < L) (hu : 0 < u) (z : ℝ) (X Y : ℝ × F) :
    let f := fun v : ℝ => v ^ 2 / L
    warpedPairing (f (u + f u * z)) h (f u * X.1, X.2) (f u * Y.1, Y.2) / (f u) ^ 2 =
      warpedPairing ((1 + u / L * z) ^ 2) h X Y := by
  dsimp [warpedPairing]
  field_simp

/-- The normalized radial and tangential sectional curvatures, and their scalar trace. -/
theorem scaled_model_curvatures {L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    let f := fun v : ℝ => v ^ 2 / L
    let kr := warpedRadialCurvature (f u) (deriv (deriv f) u)
    let kt := warpedTangentialCurvature (f u) (deriv f u)
    (f u) ^ 2 * kr = -2 * (u / L) ^ 2 ∧
      (f u) ^ 2 * kt = 1 - 4 * (u / L) ^ 2 ∧
      (f u) ^ 2 * (4 * kr + 2 * kt) = 2 - 16 * (u / L) ^ 2 := by
  let f := fun v : ℝ => v ^ 2 / L
  have hf (v : ℝ) : HasDerivAt f (2 * v / L) v := by
    simpa [f, mul_comm] using ((hasDerivAt_pow 2 v).div_const L)
  have hder : deriv f = fun v => 2 * v / L := funext fun v => (hf v).deriv
  have hsecond : deriv (deriv f) u = 2 / L := by
    rw [hder]
    simp
  change _ * warpedRadialCurvature (f u) (deriv (deriv f) u) = _ ∧ _
  rw [hsecond, hder]
  dsimp [warpedRadialCurvature, warpedTangentialCurvature, f]
  constructor
  · field_simp
  constructor <;> field_simp <;> ring

end RicciFlow.TerminalHorn
