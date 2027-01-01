import Continuation.SignatureChartProbe.Equation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Extending chart-smooth scalar values over one smaller base neighborhood. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Smoothability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The same smaller neighborhood extends every scalar smooth on a prescribed model open
to a global smooth manifold function with its true inverse-chart values on the neighborhood. -/
theorem exists_smaller_chart_scalar_extensions (a : M) (V : Opens E) (W : Opens M) (ha : a ∈ W)
    (hW : (W : Set M) ⊆ (extChartAt I a).source ∩ (extChartAt I a) ⁻¹' (V : Set E)) :
    ∃ U : Opens M, a ∈ U ∧ U ≤ W ∧ ∀ (s : E → ℝ), ContDiffOn ℝ ∞ s V →
      ∃ F : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, ∀ x ∈ U, F x = s (extChartAt I a x) := by
  classical
  let χ := extChartAt I a
  obtain ⟨ρ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    (n := ⊤) W.isOpen.isClosed_compl (isClosed_singleton (x := a))
    (disjoint_compl_left_iff_subset.mpr (singleton_subset_iff.mpr ha))
  have h1 : ∀ᶠ x in 𝓝 a, ρ x = 1 :=
    hone.filter_mono (nhds_le_nhdsSet (mem_singleton a))
  obtain ⟨O, hO, hopen, haO⟩ := mem_nhds_iff.mp h1
  let U : Opens M := W ⊓ ⟨O, hopen⟩
  refine ⟨U, ⟨ha, haO⟩, inf_le_left, fun s hs => ?_⟩
  let F := fun x : M => ρ x * s (χ x)
  have hF : ContMDiff I 𝓘(ℝ) ∞ F := by
    intro x
    by_cases hx : x ∈ W
    · have hchart : ContMDiffAt I 𝓘(ℝ, E) ∞ χ x := by
        apply contMDiffAt_extChartAt'
        simpa only [χ, extChartAt_source] using (hW hx).1
      exact (ρ.contMDiff x).mul
        ((hs.contDiffAt (V.isOpen.mem_nhds (hW hx).2)).contMDiffAt.comp x hchart)
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hx)] with y hy
      change ρ y * s (χ y) = 0
      rw [hy, zero_mul]
  refine ⟨⟨F, hF⟩, fun x hx => ?_⟩
  change ρ x * s (χ x) = _
  rw [show ρ x = 1 from hO hx.2, one_mul]

end Smoothability
