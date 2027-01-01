import Continuation.DiracSecondCoordinate.Donor.NestedCutoff
import Smoothability.Topology.TangentSmoothFrameCover

/-! Actual construction: actual outer cutoff, using the already accepted producer. -/
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual chart and original smooth frame-lift cover admit one common outer cutoff.
Its choice depends only on the inner cutoff and the two domains, not on a graph pair. -/
theorem exists_native_outer_chart_cutoff (s : TangentSpinLift I M)
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d) :
    ∃ η : C^∞⟮I, M; ℝ⟯,
      tsupport (η : M → ℝ) ⊆ (chartAt H c).source ∧
      tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d ∧
      (∀ᶠ x in 𝓝ˢ (tsupport (χ : M → ℝ)), η x = 1) ∧
      HasCompactSupport (η : M → ℝ) ∧ ∀ x, η x ∈ Icc 0 1 := by
  obtain ⟨η, hη, hηcompact, hηsupp, hηone, hηrange⟩ :=
    IndexTheory.Index.NestedChartCutoff.exists_smooth_cutoff_of_compact_subset I
      (isClosed_tsupport (χ : M → ℝ)).isCompact
      ((chartAt H c).open_source.inter (s.smoothFrameLiftCover.cover d).isOpen)
      (subset_inter hc hd)
  refine ⟨⟨η, hη⟩, ?_, ?_, hηone, hηcompact, hηrange⟩
  · exact fun x hx => (hηsupp hx).1
  · exact fun x hx => (hηsupp hx).2

end Smoothability.SpinSpinCCompatibility
