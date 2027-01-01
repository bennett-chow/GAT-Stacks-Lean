import Continuation.KirbySiebenmannKisterSupported.Update

/-! Images of supported transitions inside the original diagonal total space. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped unitInterval

namespace Smoothability
open IndexTheory.Donaldson

/-- The terminal embedding in target-chart coordinates defines an actual open section
neighborhood in the original M × M. Its fibers recover the target chart over the open
core and over every initially onto fiber. On the exterior it retains the entire old
representative and the literal source chart on the uniform transition ball. -/
theorem exists_local_diagonal_supported_total_images {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∃ r > 0,
      ∃ A : Fin 3 → Fin 3 → C(W, C(Model4, Model4)),
        TopologicalMicrobundleChart.RealizesTransitionsOn c (⨅ i, (c i).baseSet)
          (fun i => iInf_le _ i) W r A ∧ ∀ (U : Opens W) (K : Set W),
        IsCompact K → K ⊆ U → ∃ V : Opens W, K ⊆ V ∧ (V : Set W) ⊆ U ∧
          ∀ i j, ∃ q : C(W × Model4, M × M), IsOpenEmbedding q ∧
            (∀ y v, (q (y, v)).1 = y.val.val) ∧ (∀ y, q (y, 0) = (y.val.val, y.val.val)) ∧
            (∀ y ∉ U, ∀ v, q (y, v) = (c j).chart.symm (y.val.val, A i j y v)) ∧
            (∀ y ∉ U, ∀ v, ‖v‖ ≤ r → q (y, v) = (c i).chart.symm (y.val.val, v)) ∧
            ∀ y : W, y ∈ V ∨ Function.Surjective (A i j y) →
              range (fun v => q (y, v)) = range (fun v => (c j).chart.symm (y.val.val, v)) := by
  obtain ⟨W, hb, r, hr, A, hA, h⟩ := exists_local_diagonal_supported_transition_update c b
  refine ⟨W, hb, r, hr, A, hA, fun U K hK hKU => ?_⟩
  obtain ⟨V, hKV, hVU, hV⟩ := h U K hK hKU
  refine ⟨V, hKV, hVU, fun i j => ?_⟩
  obtain ⟨F, G, _, hfix, hF, hjoint, hG, hpres⟩ := hV i j
  let O : Opens M := ⨅ i, (c i).baseSet
  let inc (y : W) : (c j).baseSet := ⟨y.val.val, iInf_le (fun l => (c l).baseSet) j y.val.property⟩
  have hi : IsOpenEmbedding inc := IsOpenEmbedding.of_comp inc (c j).baseSet.isOpenEmbedding'
    (O.isOpenEmbedding'.comp W.isOpenEmbedding')
  let Q (z : W × Model4) := ((c j).homeomorph.symm (inc z.1, F (z.1, 1) z.2)).val
  have hQ : IsOpenEmbedding Q :=
    (c j).totalSet.isOpenEmbedding'.comp ((c j).homeomorph.symm.isOpenEmbedding.comp
      ((hi.prodMap (IsOpenEmbedding.id (X := Model4))).comp (hjoint 1)))
  let q : C(W × Model4, M × M) := ⟨Q, hQ.continuous⟩
  have hq (y : W) (v : Model4) :
      q (y, v) = (c j).chart.symm (y.val.val, F (y, 1) v) := rfl
  have hext (y : W) (hy : y ∉ U) (v : Model4) :
      q (y, v) = (c j).chart.symm (y.val.val, A i j y v) := by rw [hq, hfix y hy]
  refine ⟨q, hQ, fun y v => (c j).projection_homeomorph_symm (inc y) (F (y, 1) v),
    ?_, hext, ?_, ?_⟩
  · intro y
    change ((c j).homeomorph.symm (inc y, F (y, 1) 0)).val = _
    rw [(hF y 1).2]
    exact (c j).homeomorph_symm_zero (inc y)
  · intro y hy v hv
    obtain ⟨hs, he⟩ := (hA.2 y v hv).1 i j
    have hs' : (c i).chart.symm (y.val.val, v) ∈ (c j).chart.source := hs
    rw [hext y hy, ← he, (c j).chart.left_inv hs']
  · intro y hy
    have hcore (p : V) : Function.Surjective (F (p.val, 1)) := by
      intro v
      obtain ⟨⟨u, x⟩, hu⟩ := G.homeomorph.surjective (p, v)
      rw [hG] at hu
      obtain ⟨rfl, hx⟩ := Prod.mk.inj hu
      exact ⟨x, hx⟩
    have hon : Function.Surjective (F (y, 1)) :=
      hy.elim (fun hp => hcore ⟨y, hp⟩) (fun hp => hpres y hp 1)
    apply Subset.antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨F (y, 1) v, (hq y v).symm⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨x, hx⟩ := hon v
      exact ⟨x, (hq y x).trans (congrArg (fun w => (c j).chart.symm (y.val.val, w)) hx)⟩

end Smoothability
