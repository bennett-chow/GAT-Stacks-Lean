/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Theorems.Statements
import RicciFlow.Geometry.Flow.RicciFlow.CompactBounds

/-!
# Closed input supplies completeness and bounded curvature

The proof derives both properties from the actual metric family and compactness.
It also verifies that the complete theorem, once proved, specializes to the exact
closed contract without adding geometric hypotheses.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff
universe u
namespace RicciFlow.Pseudolocality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Closed input yields exactly the complete-class analytic hypotheses. -/
theorem closed_input_complete_bounded {g : ℝ → SmoothRiemannianMetric I M} {T : ℝ}
    (hT : 0 < T) (hg : IsRicciFlowOn g (Icc 0 T)) :
    (∀ t ∈ Icc 0 T, RiemannianMetricComplete (g t)) ∧ UniformCurvatureBound g (Icc 0 T) :=
  ⟨fun t _ => RiemannianMetricComplete.of_compact (g t),
    hg.exists_uniform_curvature_bound_of_compact hT⟩

/-- Specialization preserves the same constants. This implication does not prove
its complete-manifold premise or the closed pseudolocality endpoint. -/
theorem closedPseudolocalityPlus_of_complete {n : ℕ} {a : ℝ}
    (h : CompletePseudolocalityPlus.{u} n a) : ClosedPseudolocalityPlus.{u} n a := by
  obtain ⟨δ, e, hδ, hδ1, he, he1, h⟩ := h
  refine ⟨δ, e, hδ, hδ1, he, he1, ?_⟩
  intro M _ _ _ _ _ _ g p r ε hr hε hεe hg hi
  obtain ⟨hc, hb⟩ := closed_input_complete_bounded (sq_pos_of_pos (mul_pos hε hr)) hg
  exact h M g p r ε hr hε hεe hg hc hb hi

end RicciFlow.Pseudolocality
