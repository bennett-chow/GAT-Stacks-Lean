import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.FiniteInputs
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.UnitLimit

/-! Finite-ball Euclidean harmonic chart regularity. -/
noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
universe u

/-- For a finite observation radius and a dimension-dependent tolerance, proximity
to a Euclidean ball and small Ricci curvature give a genuine positive-radius
centered harmonic chart. No separate noncollapse hypothesis is needed. -/
theorem exists_euclidean_harmonic_chart_criterion {n : ℕ} (hn : 2 ≤ n) :
    ∃ R > 0, ∃ ε > 0, ε ≤ 1 ∧ EuclideanHarmonicChartCriterion.{u} n R ε ε := by
  classical
  by_contra! H
  obtain ⟨M, top, c, sm, sep, sepT, sc, conn, g, p, h, hreg⟩ :=
    exists_normalized_sequence_of_not_euclideanHarmonicChartCriterion hn H
  let : ∀ i, TopologicalSpace (M i) := top
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i) := c
  let : ∀ i, IsManifold (𝓡 n) ∞ (M i) := sm
  let : ∀ i, T2Space (M i) := sep
  let : ∀ i, T2Space (TangentBundle (𝓡 n) (M i)) := sepT
  let : ∀ i, SigmaCompactSpace (M i) := sc
  let : ∀ i, ConnectedSpace (M i) := conn
  exact h.false_of_uniformCharts hn (hreg 6)

end DifferentialGeometry
