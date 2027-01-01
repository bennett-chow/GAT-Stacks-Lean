import Continuation.KirbySiebenmannKisterRelative.Seed

/-! Relative whole-fiber change over a compact core of the original diagonal overlap. -/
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

private theorem range_eq_of_evaluation {E X : Type*} {a b : E → X} (f : E → E)
    (hf : Function.Surjective f) (he : ∀ v, a v = b (f v)) : range a = range b := by
  rw [show a = b ∘ f from funext he, range_comp, range_eq_univ.mpr hf, image_univ]

/-- Modify the original source over a compact subset of a tube and preserve all previously
equal full target fibers near another designated compact set. Both cores and the compact
support are in the original chart overlap. Agreement on the exterior is parametrized. -/
theorem exists_relative_diagonal_local_chart_extension {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M]
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (U : Opens M)
    (hc : U ≤ c.baseSet) (hd : U ≤ d.baseSet) (W : Opens U) (r : ℝ) (hr : 0 < r)
    (htube : ∀ (p : W) v, ‖v‖ < r → c.chart.symm (p.val.val, v) ∈ d.chart.source)
    (O : Opens W) (J : Set W) (hJ : IsCompact J) (hJO : J ⊆ O)
    (hR : ∀ y ∈ O, range (fun v => c.chart.symm (y.val.val, v)) =
      range (fun v => d.chart.symm (y.val.val, v)))
    (P : Opens W) (K : Set W) (hK : IsCompact K) (hKP : K ⊆ P) :
    ∃ N : Set W, IsCompact N ∧ N ⊆ P ∧ ∃ V : Opens W, K ∪ J ⊆ V ∧
      ∃ q : C(W × Model4, M × M), IsOpenEmbedding q ∧ (∀ z, (q z).1 = z.1.val.val) ∧
        (∀ y, q (y, 0) = (y.val.val, y.val.val)) ∧
        (∀ y ∉ N, ∀ v, q (y, v) = c.chart.symm (y.val.val, v)) ∧
        ∀ y ∈ V, range (fun v => q (y, v)) = range (fun v => d.chart.symm (y.val.val, v)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Model4 M
  let : LocallyCompactSpace U := U.isOpenEmbedding'.locallyCompactSpace
  let : LocallyCompactSpace W := W.isOpenEmbedding'.locallyCompactSpace
  obtain ⟨Z, hJZ, hZO, S, g, hsid, hS, hg, hmatch, hprot⟩ :=
    exists_relative_diagonal_transition_seed c d U hc hd W r hr htube O J hJ hJO hR
  obtain ⟨N, hNc, _, hKN, hNP⟩ := exists_compact_closed_between hK P.isOpen hKP
  let N' : Opens W := ⟨interior N, isOpen_interior⟩
  obtain ⟨B, hKB, D', _, hBD', hD'N, a, ha1, ha0⟩ := exists_buffered_patch_time N' K hK hKN
  obtain ⟨T, hKT, D, hDc, hTD, hDB, θ, hθ1, hθ0⟩ := exists_buffered_patch_time B K hK hKB
  have hBN : (B : Set W) ⊆ N := (hBD'.trans hD'N).trans interior_subset
  obtain ⟨H, hs, hH, honto, hpres⟩ := KisterDeformation.exists_surjectiveDeformation g
    (fun y => (hg y).1) (fun y => (hg y).2)
  let L := S.comp (⟨fun y => (y, a y), continuous_id.prodMk a.continuous⟩ : C(W, W × I))
  let F := H.comp (⟨fun y => (y, θ y), continuous_id.prodMk θ.continuous⟩ : C(W, W × I))
  obtain ⟨old, heold, hold, hpold, hzold⟩ := exists_diagonal_chart_param c U hc W L
    (fun y => hS y (a y))
  obtain ⟨new, henew, hnew, hpnew, hznew⟩ := exists_diagonal_chart_param d U hd W F
    (fun y => hH y (θ y))
  have hagree (y : W) (hy : y ∈ Dᶜ) (hb : y ∈ B) (v : Model4) :
      old (y, v) = new (y, v) := by
    have hf : F y = g y := (congrArg (fun t : I => H (y, t)) (hθ0 y hy)).trans (hs y)
    have hl : L y = S (y, 1) := congrArg (fun t : I => S (y, t)) (ha1 y hb)
    rw [hold, hnew, hl, hf]
    exact (hmatch y v).symm
  obtain ⟨q, hq, hp, hleft, hright⟩ := exists_pasted_fiber_openEmbedding
    Prod.fst (fun y : W => y.val.val) (Subtype.val_injective.comp Subtype.val_injective)
    old new heold henew hpold hpnew Dᶜ B hDc.isOpen_compl B.isOpen
    (fun y => (em (y ∈ D)).elim (fun h => Or.inr (hDB h)) Or.inl) hagree
  refine ⟨N, hNc, hNP, T ⊔ Z, union_subset_union hKT hJZ, q, hq, hp, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ D
    · exact (hright y (hDB hy) 0).trans (hznew y)
    · exact (hleft y hy 0).trans (hzold y)
  · intro y hy v
    have h0 : a y = 0 := ha0 y (fun h => hy (interior_subset (hD'N h)))
    have he : L y = ContinuousMap.id Model4 :=
      (congrArg (fun t : I => S (y, t)) h0).trans (hsid y)
    rw [hleft y (fun h => hy (hBN (hDB h))), hold, he, ContinuousMap.id_apply]
  · intro y hy
    have hnewrange (hB : y ∈ B) (hon : Function.Surjective (F y)) :
        range (fun v => q (y, v)) = range (fun v => d.chart.symm (y.val.val, v)) :=
      range_eq_of_evaluation (F y) hon (fun v => (hright y hB v).trans (hnew y v))
    rcases (show y ∈ T ∨ y ∈ Z from hy) with ht | hz
    · have hs' : F y = H (y, 1) := congrArg (fun t : I => H (y, t)) (hθ1 y ht)
      exact hnewrange (hDB (hTD ht)) (hs'.symm ▸ honto y)
    · by_cases hD : y ∈ D
      · exact hnewrange (hDB hD) (hpres y (hprot y hz).1 (θ y))
      · have hl : L y = ContinuousMap.id Model4 := (hprot y hz).2 (a y)
        have he (v : Model4) : q (y, v) = c.chart.symm (y.val.val, v) := by
          rw [hleft y hD, hold, hl, ContinuousMap.id_apply]
        exact (congrArg range (funext he)).trans (hR y (hZO hz))

end Smoothability
