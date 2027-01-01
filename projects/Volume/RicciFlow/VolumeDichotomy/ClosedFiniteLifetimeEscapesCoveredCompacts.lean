/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularPathContinuationAcrossMeeting

/-! # Escape of a maximal trajectory from compact subsets covered by uniform local flows -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- If the endpoint is outside the maximal domain, any local flow interval centered
on the trajectory misses that endpoint. Uniform local existence thus forces escape
from the neighborhood where the common duration works, in either time direction. -/
theorem closedRegularPath_avoids_uniform_neighborhood {X : Type*}
    (G : ℝ → (ℝ → X) → Prop) (c : ℝ → X) {I : Set ℝ} {b : ℝ} (outside : b ∉ I)
    (absorb : ∀ (J : Set ℝ) (d : ℝ → X), IsOpen J → IsPreconnected J →
      (∀ q ∈ J, G q d) → ∀ r ∈ I, r ∈ J → c r = d r → J ⊆ I)
    (U : Set X) {δ : ℝ} (pos : 0 < δ)
    (existsPath : ∀ r ∈ I, c r ∈ U → ∃ d : ℝ → X, d r = c r ∧
      ∀ s ∈ Ioo (r - δ) (r + δ), G s d) :
    ∀ᶠ r in 𝓝[I] b, c r ∉ U := by
  have around : Ioo (b-δ) (b+δ) ∈ 𝓝 b := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds around] with r ri rb
  intro inside
  obtain ⟨d,hit,sol⟩ := existsPath r ri inside
  have center : r ∈ Ioo (r-δ) (r+δ) := ⟨by linarith,by linarith⟩
  have contains := absorb _ d isOpen_Ioo isPreconnected_Ioo sol r ri center hit.symm
  exact outside (contains ⟨by linarith only [rb.2],by linarith only [rb.1]⟩)

/-- Local avoidance around each point of a compact set gives actual eventual
avoidance of that entire set, on the same maximal trajectory. -/
theorem closedRegularPath_escapes_covered_compact {X : Type*} [TopologicalSpace X]
    (c : ℝ → X) (I : Set ℝ) (b : ℝ) {K : Set X} (compact : IsCompact K)
    (localEscape : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ᶠ r in 𝓝[I] b, c r ∉ U) :
    ∀ᶠ r in 𝓝[I] b, c r ∉ K := by
  classical
  choose U near avoids using localEscape
  obtain ⟨cover,sub⟩ := compact.elim_nhds_subcover' U near
  have finite : ∀ᶠ r in 𝓝[I] b, ∀ x ∈ cover, c r ∉ U x x.property :=
    (eventually_all_finset cover).mpr (fun x _ => avoids x x.property)
  filter_upwards [finite] with r hr
  intro mem
  obtain ⟨x,hx⟩ := mem_iUnion.mp (sub mem)
  obtain ⟨i,chi⟩ := mem_iUnion.mp hx
  exact hr x i chi

end RicciFlow.VolumeDichotomy
