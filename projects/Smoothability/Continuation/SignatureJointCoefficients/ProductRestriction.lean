import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Product-ball restrictions of genuine partial homeomorphisms inside a prescribed source. -/
noncomputable section
open Set Filter
open scoped Topology
namespace OpenPartialHomeomorph
variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E]

/-- A product partial homeomorphism can be restricted around a zero fiber inside any
prescribed open source neighborhood, retaining both original functions and a ball margin. -/
theorem exists_restrOpen_prod_ball (e : OpenPartialHomeomorph (X × E) Y) {c : X}
    (hc : (c, 0) ∈ e.source) {W : Set (X × E)} (hW : IsOpen W) (hcW : (c, 0) ∈ W) :
    ∃ S : Set X, IsOpen S ∧ c ∈ S ∧ ∃ r : ℝ, 0 < r ∧
      ∃ χ : OpenPartialHomeomorph (X × E) Y,
        χ.source = S ×ˢ Metric.ball 0 (2 * r) ∧ χ.source ⊆ e.source ∩ W ∧
        χ.target ⊆ e.target ∧ (∀ z, χ z = e z) ∧ (∀ y, χ.symm y = e.symm y) ∧
        S ×ˢ Metric.closedBall 0 r ⊆ χ.source := by
  have hn := (e.open_source.inter hW).mem_nhds ⟨hc, hcW⟩
  rw [nhds_prod_eq] at hn
  obtain ⟨B, hB, V, hV, hBV⟩ := Filter.mem_prod_iff.mp hn
  obtain ⟨S, hSB, hS, hcS⟩ := mem_nhds_iff.mp hB
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.mp hV
  let U := S ×ˢ Metric.ball (0 : E) R
  have hsub : U ⊆ e.source ∩ W := fun z hz => hBV ⟨hSB hz.1, hRV hz.2⟩
  let χ := e.restrOpen U (hS.prod Metric.isOpen_ball)
  have hs : χ.source = U := inter_eq_right.mpr (fun z hz => (hsub hz).1)
  refine ⟨S, hS, hcS, R / 2, half_pos hR, χ, ?_, ?_, inter_subset_left,
    fun _ => rfl, fun _ => rfl, ?_⟩
  · simpa only [show (2 : ℝ) * (R / 2) = R by ring] using hs
  · simpa only [hs] using hsub
  · intro z hz
    rw [hs]
    refine ⟨hz.1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hn : ‖z.2‖ ≤ R / 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
    linarith

end OpenPartialHomeomorph
