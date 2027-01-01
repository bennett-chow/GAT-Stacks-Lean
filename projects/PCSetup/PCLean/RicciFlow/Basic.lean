import PCLean.Topology.Basic
import PCLean.Geometry.Basic

/-!
# Ricci flow

The Ricci flow equation `∂g/∂t = -2 Ric(g)`, short-time existence
(Hamilton 1982 / DeTurck), and the a-priori estimates needed for the
surgery argument.

Key milestones (see the project notes):

* Hamilton's maximum principle and pinching estimates.
* Hamilton–Ivey pinching in dimension 3.
* Perelman's `𝓕`, `𝓦` functionals and no-local-collapsing theorem.
* Perelman's reduced volume and canonical neighbourhood theorem.
-/

namespace PCLean

/-- A smooth one-parameter family of metrics on `M` over a time interval. -/
structure MetricFamily (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] where
  /-- The metric at time `t`. -/
  g : ℝ → RiemannianMetric M
  /-- Start time. -/
  t₀ : ℝ
  /-- End time (may be `+∞` in a later refinement). -/
  t₁ : ℝ
  t₀_lt_t₁ : t₀ < t₁

/-- A metric family is a *Ricci flow* if it solves `∂g/∂t = -2 Ric(g)`.

TODO: state the PDE once the curvature tensor is available. -/
def MetricFamily.IsRicciFlow {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (_F : MetricFamily M) : Prop :=
  True -- TODO

/-- **Short-time existence** (Hamilton 1982, DeTurck 1983). -/
theorem ricciFlow_shortTime_existence {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ClosedManifold3 M]
    (g₀ : RiemannianMetric M) :
    ∃ F : MetricFamily M, F.IsRicciFlow ∧ F.g F.t₀ = g₀ := by
  sorry

end PCLean
