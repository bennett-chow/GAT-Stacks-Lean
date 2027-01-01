import Continuation.KirbySiebenmannKisterRelative.Transition
import Continuation.KirbySiebenmannKisterRelative.Tube

/-! A true transition seed preserving previously equal full chart fibers. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped unitInterval
namespace Smoothability
open IndexTheory.Donaldson

/-- Compress only where necessary to enter the true target chart. Near the protected compact
set the original chart fibers agree, the source path is literally the identity, and the
entire transition is onto. All model vectors satisfy the final coordinate equation. -/
theorem exists_relative_diagonal_transition_seed {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M]
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (U : Opens M)
    (hc : U ≤ c.baseSet) (hd : U ≤ d.baseSet) (W : Opens U) (r : ℝ) (hr : 0 < r)
    (htube : ∀ (p : W) v, ‖v‖ < r → c.chart.symm (p.val.val, v) ∈ d.chart.source)
    (O : Opens W) (J : Set W) (hJ : IsCompact J) (hJO : J ⊆ O)
    (hR : ∀ y ∈ O, range (fun v => c.chart.symm (y.val.val, v)) =
      range (fun v => d.chart.symm (y.val.val, v))) :
    ∃ V : Opens W, J ⊆ V ∧ (V : Set W) ⊆ O ∧ ∃ S : C(W × I, C(Model4, Model4)),
      ∃ g : C(W, C(Model4, Model4)), (∀ y, S (y, 0) = ContinuousMap.id Model4) ∧
        (∀ y t, IsOpenEmbedding (S (y, t)) ∧ S (y, t) 0 = 0) ∧
        (∀ y, IsOpenEmbedding (g y) ∧ g y 0 = 0) ∧
        (∀ (y : W) v, d.chart.symm (y.val.val, g y v) = c.chart.symm (y.val.val, S (y, 1) v)) ∧
        ∀ y ∈ V, Function.Surjective (g y) ∧ ∀ t, S (y, t) = ContinuousMap.id Model4 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Model4 M
  let : LocallyCompactSpace U := U.isOpenEmbedding'.locallyCompactSpace
  let : LocallyCompactSpace W := W.isOpenEmbedding'.locallyCompactSpace
  obtain ⟨V, hJV, N, _, hVN, hNO, weight, hone, hoff⟩ := exists_buffered_patch_time O J hJ hJO
  obtain ⟨D, hD, hsmall, _, hid, _⟩ := exists_radial_ball_shrink_path (E := Model4)
    (r / 2) (half_pos hr)
  let α := D.comp weight
  have hα (y : W) : α y = D (weight y) := rfl
  have hαid (y : W) (hy : y ∈ V) : α y = ContinuousMap.id Model4 := by
    rw [hα, hone y hy, hid]
  have hdom (y : W) (v : Model4) : c.chart.symm (y.val.val, α y v) ∈ d.chart.source := by
    by_cases hy : y ∈ O
    · have hmem : c.chart.symm (y.val.val, α y v) ∈
          range (fun w => d.chart.symm (y.val.val, w)) := (hR y hy) ▸ ⟨α y v, rfl⟩
      obtain ⟨w, hw⟩ := hmem
      rw [← hw]
      apply d.chart.map_target
      rw [d.target_eq]
      exact ⟨hd y.val.property, trivial⟩
    · apply htube y
      rw [hα, hoff y (fun h => hy (hNO h))]
      exact (hsmall v).trans_eq (by ring)
  obtain ⟨g, hg, hmatch, honto⟩ := exists_true_diagonal_transition_on_image c d U hc hd W α
    (fun y => hD (weight y)) hdom
  let time : C(W × I, I) := ⟨fun z => unitInterval.symm (z.2 * unitInterval.symm (weight z.1)),
    unitInterval.continuous_symm.comp
      (continuous_snd.mul (unitInterval.continuous_symm.comp
        (weight.continuous.comp continuous_fst)))⟩
  let S := D.comp time
  have hS (y : W) (t : I) :
      S (y, t) = D (unitInterval.symm (t * unitInterval.symm (weight y))) := rfl
  refine ⟨V, hJV, hVN.trans hNO, S, g, ?_, fun y t => hD (time (y, t)), hg, ?_, ?_⟩
  · intro y
    rw [hS, zero_mul, unitInterval.symm_zero, hid]
  · intro y v
    rw [hS, one_mul, unitInterval.symm_symm]
    exact hmatch y v
  · intro y hy
    refine ⟨honto y ?_ (hR y (hNO (hVN hy))), fun t => ?_⟩
    · rw [hαid y hy]
      exact Function.surjective_id
    · rw [hS, hone y hy, unitInterval.symm_one, mul_zero, unitInterval.symm_zero, hid]

end Smoothability
