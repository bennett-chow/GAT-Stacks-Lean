import Continuation.KirbySiebenmannChoiceIndependence.Isomorphism
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Pull whole-fiber diagonal neighborhoods back along an actual homeomorphism of bases. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson
variable {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]

/-- Preimage of the given total neighborhood by the literal product of the base homeomorphism. -/
def homeomorphPullbackDiagonalNeighborhood (e : M ≃ₜ P) (T : Opens (P × P)) : Opens (M × M) :=
  ⟨(e.prodCongr e) ⁻¹' T, T.isOpen.preimage (e.prodCongr e).continuous⟩

/-- Conjugate a full diagonal chart by the same homeomorphism in both point coordinates,
and by its inverse in the output base coordinate. The model vector remains unchanged. -/
def TopologicalMicrobundleChart.pullbackDiagonalHomeomorph {E : Type*} [TopologicalSpace E] [Zero E]
    (c : TopologicalMicrobundleChart E (topologicalDiagonalSection (M := P))
      (topologicalDiagonalProjection (M := P))) (e : M ≃ₜ P) :
    TopologicalMicrobundleChart E (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M)) where
  baseSet := ⟨e ⁻¹' c.baseSet, c.baseSet.isOpen.preimage e.continuous⟩
  chart := ((e.prodCongr e).transOpenPartialHomeomorph c.chart).transHomeomorph
    (e.symm.prodCongr (Homeomorph.refl E))
  target_eq := by
    ext z
    change (e z.1, z.2) ∈ c.chart.target ↔ e z.1 ∈ c.baseSet ∧ z.2 ∈ univ
    rw [c.target_eq]
    rfl
  section_mem_source := fun x hx => c.section_mem_source (e x) hx
  chart_section := by
    intro x hx
    have h := c.chart_section (e x) hx
    change c.chart (e x, e x) = (e x, 0) at h
    change (e.symm (c.chart (e x, e x)).1, (c.chart (e x, e x)).2) = (x, 0)
    rw [h, e.symm_apply_apply]
  chart_fst := by
    intro z hz
    have h := c.chart_fst (e z.1, e z.2) hz
    exact (congrArg e.symm h).trans (e.symm_apply_apply z.1)

theorem TopologicalMicrobundleChart.pullbackDiagonalHomeomorph_apply {E : Type*}
    [TopologicalSpace E] [Zero E]
    (c : TopologicalMicrobundleChart E (topologicalDiagonalSection (M := P))
      (topologicalDiagonalProjection (M := P))) (e : M ≃ₜ P) (z : M × M) :
    (c.pullbackDiagonalHomeomorph e).chart z =
      (e.symm (c.chart (e z.1, e z.2)).1, (c.chart (e z.1, e z.2)).2) := rfl

theorem TopologicalMicrobundleChart.pullbackDiagonalHomeomorph_fills {E : Type*}
    [TopologicalSpace E] [Zero E] (T : Opens (P × P))
    (c : TopologicalMicrobundleChart E (topologicalDiagonalSection (M := P))
      (topologicalDiagonalProjection (M := P))) (hc : c.FillsOverBase T) (e : M ≃ₜ P) :
    (c.pullbackDiagonalHomeomorph e).FillsOverBase
      (homeomorphPullbackDiagonalNeighborhood e T) := by
  ext z
  change (e z.1, e z.2) ∈ c.chart.source ↔ (e z.1, e z.2) ∈ T ∧ e z.1 ∈ c.baseSet
  rw [show c.chart.source = (T : Set (P × P)) ∩ Prod.fst ⁻¹' (c.baseSet : Set P) from hc]
  rfl

/-- Pulling back the true chart atlas gives an atlas of the literal preimage on the original
topology of M; the charts need not have any relation to a previously chosen atlas on M. -/
theorem isDiagonalBundleNeighborhoodOn_pullback_top (e : M ≃ₜ P) (T : Opens (P × P))
    (hT : IsDiagonalBundleNeighborhoodOn T ⊤) :
    IsDiagonalBundleNeighborhoodOn (homeomorphPullbackDiagonalNeighborhood e T) ⊤ := by
  apply (isDiagonalBundleNeighborhoodOn_top_iff _).mpr
  intro x
  obtain ⟨c, hc, _, hf⟩ := hT.2 (e x) trivial
  exact ⟨c.pullbackDiagonalHomeomorph e, hc, c.pullbackDiagonalHomeomorph_fills T hf e⟩

end Smoothability
