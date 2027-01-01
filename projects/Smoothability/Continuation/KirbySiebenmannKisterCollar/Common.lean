import Continuation.KirbySiebenmannKisterCollar.Cutoffs
import Continuation.KirbySiebenmannKisterCollar.Radial
import Continuation.KirbySiebenmannKisterSupported.Update

/-! One supported shrink shared by all target charts on the original diagonal collar. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped unitInterval
namespace Smoothability
open IndexTheory.Donaldson

/-- A single full-model compression, fixed on a uniform positive ball, realizes the same
original shrunken source chart in every target chart for every vector. It admits a supported
base-dependent version equal to the identity on the exterior and to the common compression
near the compact core. Wherever the cutoff is below one, the whole prior fiber image remains. -/
theorem exists_local_diagonal_common_shrinking {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∃ r > 0,
      ∃ A : Fin 3 → Fin 3 → C(W, C(Model4, Model4)),
        TopologicalMicrobundleChart.RealizesTransitionsOn c (⨅ i, (c i).baseSet)
          (fun i => iInf_le _ i) W r A ∧ ∃ f : C(Model4, Model4),
        IsOpenEmbedding f ∧ f 0 = 0 ∧ (∀ v, ‖f v‖ < r) ∧ (∀ v, ‖v‖ ≤ r / 2 → f v = v) ∧
        (∀ i j (y : W) v, (c j).chart.symm (y.val.val, A i j y (f v)) =
          (c i).chart.symm (y.val.val, f v)) ∧ ∀ (U : Opens W) (K : Set W),
        IsCompact K → K ⊆ U → ∃ V : Opens W, K ⊆ V ∧ (V : Set W) ⊆ U ∧ ∃ τ : C(W, I),
          ∃ L : C(W, C(Model4, Model4)), (∀ y ∈ V, τ y = 1 ∧ L y = f) ∧
            (∀ y ∉ U, τ y = 0 ∧ L y = ContinuousMap.id Model4) ∧
            (∀ y, IsOpenEmbedding (L y) ∧ L y 0 = 0) ∧ (∀ y v, ‖v‖ ≤ r / 2 → L y v = v) ∧
            ∀ y : W, (τ y : ℝ) < 1 → Function.Surjective (L y) ∧ ∀ i,
              range (fun v => (c i).chart.symm (y.val.val, L y v)) =
                range (fun v => (c i).chart.symm (y.val.val, v)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Model4 M
  obtain ⟨W, hb, r, hr, A, hA⟩ := exists_local_diagonal_triple_overlap_embedding_cocycle c b
  let O : Opens M := ⨅ i, (c i).baseSet
  let : LocallyCompactSpace O := O.isOpenEmbedding'.locallyCompactSpace
  let : LocallyCompactSpace W := W.isOpenEmbedding'.locallyCompactSpace
  obtain ⟨D, hD, hn, hfix, hid, hsur⟩ := exists_radial_ball_shrink_path (E := Model4)
    (r / 2) (half_pos hr)
  have hbound (v : Model4) : ‖D 0 v‖ < r := (hn v).trans_eq (by ring)
  refine ⟨W, hb, r, hr, A, hA, D 0, (hD 0).1, (hD 0).2, hbound, hfix 0, ?_, ?_⟩
  · intro i j y v
    obtain ⟨hs, he⟩ := (hA.2 y (D 0 v) (hbound v).le).1 i j
    have hs' : (c i).chart.symm (y.val.val, D 0 v) ∈ (c j).chart.source := hs
    rw [← he, (c j).chart.left_inv hs']
  · intro U K hK hKU
    obtain ⟨V, hKV, N, _, hVN, hNU, τ, hv, he⟩ := exists_buffered_patch_time U K hK hKU
    let s : C(W, I) := ⟨fun y => unitInterval.symm (τ y),
      unitInterval.continuous_symm.comp τ.continuous⟩
    let L := D.comp s
    have hL (y : W) : L y = D (unitInterval.symm (τ y)) := rfl
    refine ⟨V, hKV, hVN.trans hNU, τ, L, ?_, ?_, fun y => hD (s y), fun y => hfix (s y), ?_⟩
    · intro y hy
      exact ⟨hv y hy, by rw [hL, hv y hy, unitInterval.symm_one]⟩
    · intro y hy
      have hz := he y fun h => hy (hNU h)
      exact ⟨hz, by rw [hL, hz, unitInterval.symm_zero, hid]⟩
    · intro y hy
      have hon : Function.Surjective (L y) := hsur (s y) (sub_pos.mpr hy)
      refine ⟨hon, fun i => Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨L y x, rfl⟩
      · rintro _ ⟨x, rfl⟩
        obtain ⟨w, hw⟩ := hon x
        exact ⟨w, congrArg (fun v => (c i).chart.symm (y.val.val, v)) hw⟩

end Smoothability
