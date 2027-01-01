/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.ClosedOperators
import RicciFlow.Geometry.Hodge.CodifferentialComplex

/-!
# The closed L² differential complexes

The minimal closed exterior derivative and codifferential remain complexes.
We state the domain information explicitly: if `(u,v)` belongs to one closed
graph, then `(v,0)` belongs to the next graph. Equivalently, each operator range
lies in the next kernel, including membership in the next operator's domain.

The proof first uses the actual smooth square-zero identity, then passes to the
closure of the smooth graph using closedness of the next graph. It does not
assume closed ranges or identify the minimal operators with maximal adjoints.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The closed exterior derivative output lies in the next domain and is killed there. -/
theorem exteriorDerivativeL2_graph_sq (g : SmoothRiemannianMetric I M) {k : ℕ}
    {p : FormL2 g k × FormL2 g (k + 1)} (hp : p ∈ (exteriorDerivativeL2 g k).graph) :
    (p.2, 0) ∈ (exteriorDerivativeL2 g (k + 1)).graph := by
  have hc : IsClosed {p : FormL2 g k × FormL2 g (k + 1) |
      (p.2, 0) ∈ (exteriorDerivativeL2 g (k + 1)).graph} :=
    (exteriorDerivativeL2_isClosed g (k + 1)).preimage
      (continuous_snd.prodMk continuous_const)
  have hs : ((smoothExteriorDerivativeL2 g k).graph : Set _) ⊆
      {p : FormL2 g k × FormL2 g (k + 1) |
        (p.2, 0) ∈ (exteriorDerivativeL2 g (k + 1)).graph} := by
    intro p hp
    rcases (LinearPMap.mem_graph_iff' _).mp hp with ⟨⟨a, α, rfl⟩, rfl⟩
    change (smoothExteriorDerivativeL2 g k ⟨toFormL2 g k α, ⟨α, rfl⟩⟩, 0) ∈
      (exteriorDerivativeL2 g (k + 1)).graph
    rw [smoothExteriorDerivativeL2_apply]
    have hm := (exteriorDerivativeL2 g (k + 1)).mem_graph
      ⟨toFormL2 g (k + 1) (exteriorDerivative α),
        toFormL2_mem_exteriorDerivativeL2_domain g (exteriorDerivative α)⟩
    rw [exteriorDerivativeL2_apply, exteriorDerivative_sq, map_zero] at hm
    exact hm
  apply closure_minimal hs hc
  change p ∈ (smoothExteriorDerivativeL2 g k).graph.topologicalClosure
  rw [(smoothExteriorDerivativeL2_isClosable g k).graph_closure_eq_closure_graph]
  exact hp

/-- The closed codifferential output lies in the next domain and is killed there. -/
theorem codifferentialL2_graph_sq (g : SmoothRiemannianMetric I M) {k : ℕ}
    {p : FormL2 g (k + 1 + 1) × FormL2 g (k + 1)}
    (hp : p ∈ (codifferentialL2 g (k + 1)).graph) :
    (p.2, 0) ∈ (codifferentialL2 g k).graph := by
  have hc : IsClosed {p : FormL2 g (k + 1 + 1) × FormL2 g (k + 1) |
      (p.2, 0) ∈ (codifferentialL2 g k).graph} :=
    (codifferentialL2_isClosed g k).preimage (continuous_snd.prodMk continuous_const)
  have hs : ((smoothCodifferentialL2 g (k + 1)).graph : Set _) ⊆
      {p : FormL2 g (k + 1 + 1) × FormL2 g (k + 1) |
        (p.2, 0) ∈ (codifferentialL2 g k).graph} := by
    intro p hp
    rcases (LinearPMap.mem_graph_iff' _).mp hp with ⟨⟨a, α, rfl⟩, rfl⟩
    change (smoothCodifferentialL2 g (k + 1)
      ⟨toFormL2 g (k + 1 + 1) α, ⟨α, rfl⟩⟩, 0) ∈ (codifferentialL2 g k).graph
    rw [smoothCodifferentialL2_apply]
    have hm := (codifferentialL2 g k).mem_graph
      ⟨toFormL2 g (k + 1) (codifferential g α),
        toFormL2_mem_codifferentialL2_domain g (codifferential g α)⟩
    rw [codifferentialL2_apply, codifferential_sq, map_zero] at hm
    exact hm
  apply closure_minimal hs hc
  change p ∈ (smoothCodifferentialL2 g (k + 1)).graph.topologicalClosure
  rw [(smoothCodifferentialL2_isClosable g (k + 1)).graph_closure_eq_closure_graph]
  exact hp

/-- Adjacent closed exterior derivatives form a complex, with domains included. -/
theorem exteriorDerivativeL2_range_le_ker (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (exteriorDerivativeL2 g k).toFun.range ≤ (exteriorDerivativeL2 g (k + 1)).ker := by
  rintro y ⟨u, rfl⟩
  have h := exteriorDerivativeL2_graph_sq g ((exteriorDerivativeL2 g k).mem_graph u)
  rcases (LinearPMap.mem_graph_iff _).mp h with ⟨v, hv, hz⟩
  exact LinearPMap.mem_ker_iff.mpr ⟨v, hv.symm, hz⟩

/-- Adjacent closed codifferentials form a complex, with domains included. -/
theorem codifferentialL2_range_le_ker (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (codifferentialL2 g (k + 1)).toFun.range ≤ (codifferentialL2 g k).ker := by
  rintro y ⟨u, rfl⟩
  have h := codifferentialL2_graph_sq g ((codifferentialL2 g (k + 1)).mem_graph u)
  rcases (LinearPMap.mem_graph_iff _).mp h with ⟨v, hv, hz⟩
  exact LinearPMap.mem_ker_iff.mpr ⟨v, hv.symm, hz⟩

end DifferentialGeometry.DifferentialForm
