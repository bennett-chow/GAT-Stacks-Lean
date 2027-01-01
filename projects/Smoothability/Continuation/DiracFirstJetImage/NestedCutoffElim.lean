import Continuation.DiracSecondCoordinate.Donor.NestedCutoff

/-! Eliminate the proved geometric cutoff producer before specializing Sobolev goals. -/
noncomputable section
namespace IndexTheory.Index.NestedChartCutoff
open Bundle Filter Set
open scoped Manifold ContDiff Topology
universe uE uH uM uF uV
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {F : Type uF} [TopologicalSpace F] {V : M → Type uV}
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]


/-- A larger genuine cutoff is constructed before proving the receiving result. -/
theorem with_nested_chart_cutoff {P : Prop} (a b : M) (χ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (χ : M → ℝ) ⊆ (trivializationAt F V b).baseSet)
    (h : ∀ η : C^∞⟮I, M; ℝ⟯,
      tsupport (η : M → ℝ) ⊆ (chartAt H a).source →
      tsupport (η : M → ℝ) ⊆ (trivializationAt F V b).baseSet →
      (∀ᶠ x in 𝓝ˢ (tsupport (χ : M → ℝ)), η x = 1) → P) : P := by
  obtain ⟨η, hη, hηa, hηb, he, _⟩ := exists_nested_chart_cutoff I a b χ ha hb
  exact h ⟨η, hη⟩ hηa hηb he
end IndexTheory.Index.NestedChartCutoff
