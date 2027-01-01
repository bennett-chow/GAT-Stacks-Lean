import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas

/-! Sublevel recognition from matched zero collars and an anchor on each other component. -/
open Set Filter
open scoped Topology
namespace DifferentialGeometry.FourManifold

private theorem eventually_nonpositive_iff {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {x : X} (hf : ContinuousAt f x) (hx : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, f y ≤ 0 ↔ f x ≤ 0 := by
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [hf.eventually_lt continuousAt_const h] with y hy
    exact iff_of_true hy.le h.le
  · filter_upwards [continuousAt_const.eventually_lt hf h] with y hy
    exact iff_of_false hy.not_ge h.not_ge

/-- Matching the signs near every zero determines the whole regular cut on a connected piece
which meets the zero set. Components away from the zero set may be anchored directly. -/
theorem sublevel_iff_of_matched_zero_collars {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hz : ∀ x, f x = 0 ↔ g x = 0)
    (hcollar : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, f y ≤ 0 ↔ g y ≤ 0)
    (hanchor : ∀ x, (f x ≤ 0 ↔ g x ≤ 0) ∨ ∃ K : Set X, IsPreconnected K ∧ x ∈ K ∧
      ∃ y ∈ K, f y = 0) : ∀ x, f x ≤ 0 ↔ g x ≤ 0 := by
  let A := {x | f x ≤ 0 ↔ g x ≤ 0}
  have hloc (x : X) : ∀ᶠ y in 𝓝 x, y ∈ A ↔ x ∈ A := by
    by_cases he : f x = 0
    · have hx : x ∈ A := iff_of_true he.le ((hz x).mp he).le
      filter_upwards [hcollar x he] with y hy
      exact iff_of_true hy hx
    · have h₁ := eventually_nonpositive_iff hf.continuousAt he
      have h₂ := eventually_nonpositive_iff hg.continuousAt (mt (hz x).mpr he)
      filter_upwards [h₁,h₂] with y hy hz'
      change (f y ≤ 0 ↔ g y ≤ 0) ↔ (f x ≤ 0 ↔ g x ≤ 0)
      rw [hy,hz']
  have hA : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      filter_upwards [hloc x] with y hy using fun h => hx (hy.mp h)
    · apply isOpen_iff_mem_nhds.mpr
      intro x hx
      filter_upwards [hloc x] with y hy using hy.mpr hx
  intro x
  rcases hanchor x with h|⟨K,hK,hx,y,hy,he⟩
  · exact h
  · exact hK.subset_isClopen hA ⟨y,hy,iff_of_true he.le ((hz y).mp he).le⟩ hx

end DifferentialGeometry.FourManifold
