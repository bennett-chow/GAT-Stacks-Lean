import Continuation.KirbySiebenmannGlobalBundle.Global
import Mathlib.Topology.FiberBundle.Trivialization

/-! Mathlib bundle trivializations on the original open total space. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson

/-- A full microbundle chart on an open ambient neighborhood produces a mathlib trivialization
of the original restricted projection. Its coordinate function is exactly the chart function. -/
theorem TopologicalMicrobundleChart.exists_trivialization_of_fills {B X E : Type*}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace E] [Zero E]
    {s : C(B, X)} {π : C(X, B)} (c : TopologicalMicrobundleChart E s π) (N : Opens X)
    [Nonempty N] (hc : c.FillsOverBase N) :
    ∃ T : Bundle.Trivialization E (fun z : N => π z.val),
      T.baseSet = (c.baseSet : Set B) ∧ ∀ z : N, T z = c.chart z.val := by
  let i := (Subtype.val : N → X)
  let e := N.isOpenEmbedding'.toOpenPartialHomeomorph i
  let t := e.trans c.chart
  have he (z : N) : e z = z.val := congrFun (N.isOpenEmbedding'.toOpenPartialHomeomorph_apply i) z
  have hN : c.chart.source = (N : Set X) ∩ π ⁻¹' (c.baseSet : Set B) := hc
  have hsrc : t.source = (fun z : N => π z.val) ⁻¹' (c.baseSet : Set B) := by
    change e.source ∩ e ⁻¹' c.chart.source = _
    rw [show e.source = univ from N.isOpenEmbedding'.toOpenPartialHomeomorph_source i,
      univ_inter, hN]
    ext z
    change (e z ∈ N ∧ π (e z) ∈ c.baseSet) ↔ π z.val ∈ c.baseSet
    rw [he, and_iff_right z.property]
  have htgt : t.target = (c.baseSet : Set B) ×ˢ (univ : Set E) := by
    change c.chart.target ∩ c.chart.symm ⁻¹' e.target = _
    rw [inter_eq_left.mpr ?_, c.target_eq]
    intro z hz
    have hm : c.chart.symm z ∈ (N : Set X) ∩ π ⁻¹' (c.baseSet : Set B) :=
      hN ▸ c.chart.map_target hz
    change c.chart.symm z ∈ e.target
    rw [show e.target = range i from N.isOpenEmbedding'.toOpenPartialHomeomorph_target i]
    exact ⟨⟨_, hm.1⟩, rfl⟩
  have hcoord (z : N) : t z = c.chart z.val := congrArg c.chart (he z)
  let T : Bundle.Trivialization E (fun z : N => π z.val) :=
    { toOpenPartialHomeomorph := t
      baseSet := c.baseSet
      open_baseSet := c.baseSet.isOpen
      source_eq := hsrc
      target_eq := htgt
      proj_toFun := by
        intro z hz
        rw [hcoord]
        have hb : z ∈ (fun w : N => π w.val) ⁻¹' (c.baseSet : Set B) := hsrc ▸ hz
        exact c.chart_fst _ (hN.symm ▸ ⟨z.property, hb⟩) }
  exact ⟨T, rfl, hcoord⟩

/-- The first projection on a single actual open neighborhood of the entire diagonal admits
mathlib trivializations with the original zero-section coordinates. -/
theorem exists_diagonal_trivialization_atlas {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace Model4 M] :
    ∃ N : Opens (M × M), ∃ hN : ∀ y : M, (y, y) ∈ N,
      ∃ A : M → Bundle.Trivialization Model4 (fun z : N => z.val.1),
        (∀ y, y ∈ (A y).baseSet) ∧
          ∀ x y, y ∈ (A x).baseSet → A x ⟨(y, y), hN y⟩ = (y, 0) := by
  classical
  obtain ⟨N, hN, h⟩ := exists_diagonal_full_fiber_bundle_neighborhood (M := M)
  choose c hbase hsrc using h
  have ht (x : M) : ∃ T : Bundle.Trivialization Model4 (fun z : N => z.val.1),
      T.baseSet = ((c x).baseSet : Set M) ∧ ∀ z : N, T z = (c x).chart z.val := by
    let : Nonempty N := ⟨⟨(x, x), hN x⟩⟩
    exact (c x).exists_trivialization_of_fills N (hsrc x)
  choose A hA hcoord using ht
  refine ⟨N, hN, A, fun y => (hA y).symm ▸ hbase y, fun x y hy => ?_⟩
  rw [hA x] at hy
  exact (hcoord x ⟨(y, y), hN y⟩).trans ((c x).chart_section y hy)

end Smoothability
