import Continuation.KirbySiebenmannKisterCollar.Common
import Continuation.KirbySiebenmannKisterCollar.Paste

/-! Modification of an original whole-fiber chart through a compactly supported collar. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped unitInterval
namespace Smoothability
open IndexTheory.Donaldson

private theorem exists_diagonal_chart_param {M : Type*} [TopologicalSpace M]
    (c : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (O : Opens M) (hO : O ≤ c.baseSet)
    (W : Opens O) (f : C(W, C(Model4, Model4)))
    (hf : ∀ p, IsOpenEmbedding (f p) ∧ f p 0 = 0) :
    ∃ q : C(W × Model4, M × M), IsOpenEmbedding q ∧
      (∀ y v, q (y, v) = c.chart.symm (y.val.val, f y v)) ∧
      (∀ z, (q z).1 = z.1.val.val) ∧ ∀ y, q (y, 0) = (y.val.val, y.val.val) := by
  let k (y : W) : c.baseSet := ⟨y.val.val, hO y.val.property⟩
  have hk : IsOpenEmbedding k := IsOpenEmbedding.of_comp k c.baseSet.isOpenEmbedding'
    (O.isOpenEmbedding'.comp W.isOpenEmbedding')
  let Q (z : W × Model4) := (c.homeomorph.symm (k z.1, f z.1 z.2)).val
  have hQ : IsOpenEmbedding Q := c.totalSet.isOpenEmbedding'.comp
    (c.homeomorph.symm.isOpenEmbedding.comp ((hk.prodMap (IsOpenEmbedding.id (X := Model4))).comp
      (OpenEmbeddingFamily.isOpenEmbedding_jointMap f (fun p => (hf p).1) f.continuous
        (fun p => (hf p).2))))
  refine ⟨⟨Q, hQ.continuous⟩, hQ, fun _ _ => rfl,
    fun z => c.projection_homeomorph_symm (k z.1) (f z.1 z.2), ?_⟩
  intro y
  change (c.homeomorph.symm (k y, f y 0)).val = _
  rw [(hf y).2]
  exact c.homeomorph_symm_zero (k y)

/-- In the original diagonal total space a whole source chart can be changed over a compact
subset of the overlap. Its entire parametrization is unchanged off a compact subset of the
prescribed patch. Near the new core its fibers are exactly the full fibers of the target
chart. The resulting single open embedding retains the original projection and zero section. -/
theorem exists_local_diagonal_compatible_chart_extension {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∀ (U : Opens W) (K : Set W),
      IsCompact K → K ⊆ U → ∃ N : Set W, IsCompact N ∧ IsClosed N ∧ N ⊆ U ∧
        ∃ V : Opens W, K ⊆ V ∧ (V : Set W) ⊆ N ∧ ∀ i j, ∃ q : C(W × Model4, M × M),
          IsOpenEmbedding q ∧ (∀ z, (q z).1 = z.1.val.val) ∧
          (∀ y, q (y, 0) = (y.val.val, y.val.val)) ∧
          (∀ y ∉ N, ∀ v, q (y, v) = (c i).chart.symm (y.val.val, v)) ∧
          ∀ y ∈ V, range (fun v => q (y, v)) =
            range (fun v => (c j).chart.symm (y.val.val, v)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Model4 M
  let O : Opens M := ⨅ i, (c i).baseSet
  let : LocallyCompactSpace O := O.isOpenEmbedding'.locallyCompactSpace
  obtain ⟨W, hb, _, _, A, hA, f, hf, hf0, _, _, hmatch, hsup⟩ :=
    exists_local_diagonal_common_shrinking c b
  let : LocallyCompactSpace W := W.isOpenEmbedding'.locallyCompactSpace
  refine ⟨W, hb, fun U K hK hKU => ?_⟩
  obtain ⟨N, hNc, hNcl, hKN, hNU⟩ := exists_compact_closed_between hK U.isOpen hKU
  let P : Opens W := ⟨interior N, isOpen_interior⟩
  obtain ⟨B, hKB, hBP, _, L, hcore, hout, hL, _, _⟩ := hsup P K hK hKN
  obtain ⟨V, hKV, D, hDc, hVD, hDB, θ, hθ1, hθ0⟩ := exists_buffered_patch_time B K hK hKB
  have hBN : (B : Set W) ⊆ N := hBP.trans interior_subset
  refine ⟨N, hNc, hNcl, hNU, V, hKV, (hVD.trans hDB).trans hBN, fun i j => ?_⟩
  let g : C(W, C(Model4, Model4)) := ⟨fun y => (A i j y).comp f,
    (A i j).continuous.compCM continuous_const⟩
  have hg (y : W) : IsOpenEmbedding (g y) := (hA.1 i j y).1.comp hf
  have hg0 (y : W) : g y 0 = 0 := by
    change A i j y (f 0) = 0
    rw [hf0, (hA.1 i j y).2]
  obtain ⟨H, hs, hH, honto, _⟩ := KisterDeformation.exists_surjectiveDeformation g hg hg0
  let F := H.comp (⟨fun y => (y, θ y), continuous_id.prodMk θ.continuous⟩ : C(W, W × I))
  obtain ⟨old, heold, hold, hpold, hzold⟩ :=
    exists_diagonal_chart_param (c i) O (iInf_le _ i) W L hL
  obtain ⟨new, henew, hnew, hpnew, hznew⟩ :=
    exists_diagonal_chart_param (c j) O (iInf_le _ j) W F (fun y => hH y (θ y))
  have hagree (y : W) (hy : y ∈ Dᶜ) (hb' : y ∈ B) (v : Model4) :
      old (y, v) = new (y, v) := by
    have he : F y = g y := (congrArg (fun t : I => H (y, t)) (hθ0 y hy)).trans (hs y)
    rw [hold, hnew, (hcore y hb').2, he]
    exact (hmatch i j y v).symm
  obtain ⟨q, heq, hproj, hleft, hright⟩ := exists_pasted_fiber_openEmbedding
    Prod.fst (fun y : W => y.val.val) (Subtype.val_injective.comp Subtype.val_injective)
    old new heold henew hpold hpnew Dᶜ B hDc.isOpen_compl B.isOpen
    (fun y => (em (y ∈ D)).elim (fun h => Or.inr (hDB h)) Or.inl) hagree
  refine ⟨q, heq, hproj, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ D
    · exact (hright y (hDB hy) 0).trans (hznew y)
    · exact (hleft y hy 0).trans (hzold y)
  · intro y hy v
    have hP : y ∉ P := fun h => hy (interior_subset h)
    rw [hleft y (fun h => hy (hBN (hDB h))), hold, (hout y hP).2, ContinuousMap.id_apply]
  · intro y hy
    have hFy : F y = H (y, 1) := congrArg (fun t : I => H (y, t)) (hθ1 y hy)
    have he (v : Model4) : q (y, v) = (c j).chart.symm (y.val.val, H (y, 1) v) := by
      rw [hright y (hDB (hVD hy)), hnew, hFy]
    apply Subset.antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨H (y, 1) v, (he v).symm⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨x, hx⟩ := honto y v
      exact ⟨x, (he x).trans (congrArg (fun w => (c j).chart.symm (y.val.val, w)) hx)⟩

end Smoothability
