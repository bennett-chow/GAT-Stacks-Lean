/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMaps

/-! # Smooth physical time and testing by the actual covered product charts -/
noncomputable section
open Set Filter Topology Manifold
open scoped Manifold ContDiff
namespace RicciFlow.Geometry
universe u v
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}
  (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
  {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type v} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M']
include hc
namespace SpacetimeChart

/-- Smoothness can be checked on any actual product chart through the point. -/
theorem contMDiffAt_of_comp_toCoveredSpacetime {f : CoveredSpacetime A n → M'}
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    {p : φ.interiorTimeDomain × φ.Carrier}
    (hf : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) I' ∞
      (f ∘ φ.toCoveredSpacetime hφ hn) p) :
    ContMDiffAt (coveredSpacetimeModel n) I' ∞ f (φ.toCoveredSpacetime hφ hn p) := by
  have : Nonempty (φ.interiorTimeDomain × φ.Carrier) := ⟨p⟩
  have hopen := (φ.isOpenEmbedding_toCoveredSpacetime hφ hn).isOpen_range
  have hmem : φ.toCoveredSpacetime hφ hn p ∈ range (φ.toCoveredSpacetime hφ hn) :=
    mem_range_self p
  have he := (φ.contMDiffOn_coveredPartialHomeomorph_symm hc hφ hn).contMDiffAt
    (hopen.mem_nhds hmem)
  have hf' : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) I' ∞
      (f ∘ φ.toCoveredSpacetime hφ hn)
      ((φ.coveredPartialHomeomorph hφ hn).symm (φ.toCoveredSpacetime hφ hn p)) := by
    rwa [coveredPartialHomeomorph_symm_apply_toCovered]
  refine (hf'.comp _ he).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hmem] with z hz
  simp only [Function.comp_apply,
    toCovered_coveredPartialHomeomorph_symm_apply φ hφ hn hz]
end SpacetimeChart

namespace CoveredSpacetime
/-- The literal physical clock, rather than a replacement time coordinate, is smooth. -/
theorem contMDiff_clock :
    ContMDiff (coveredSpacetimeModel n) (𝓘(ℝ)) ∞ (clock : CoveredSpacetime A n → ℝ) := by
  intro z
  obtain ⟨φ, hφ, hn, p, rfl⟩ := z.exists_eq_toCoveredSpacetime
  apply φ.contMDiffAt_of_comp_toCoveredSpacetime hc hφ hn
  have heq : (clock ∘ φ.toCoveredSpacetime hφ hn) =
      (fun p : φ.interiorTimeDomain × φ.Carrier => (p.1 : ℝ)) := by
    funext q
    exact φ.clock_toCoveredSpacetime hφ hn q
  rw [heq]
  exact contMDiff_subtype_val.contMDiffAt.comp p contMDiffAt_fst
end CoveredSpacetime
end RicciFlow.Geometry
