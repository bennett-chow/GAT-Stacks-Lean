import Continuation.KirbySiebenmannNeighborhoodTransport.Charts
import Continuation.KirbySiebenmannKisterRelative.Native

/-! Relative modification of a true diagonal bundle neighborhood with a retained chart cover. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability

theorem TopologicalMicrobundleChart.mem_source_iff_mem_fiber_range {B X E : Type*}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace E] [Zero E]
    {s : C(B, X)} {π : C(X, B)} (c : TopologicalMicrobundleChart E s π)
    (x : X) (hb : π x ∈ c.baseSet) :
    x ∈ c.chart.source ↔ x ∈ range (fun v => c.chart.symm (π x, v)) := by
  constructor
  · intro hx
    exact ⟨(c.chart x).2, c.inverseOnBase_coordinates c.baseSet le_rfl ⟨π x, hb⟩ x hx rfl⟩
  · rintro ⟨v, hv⟩
    have ht : (π x, v) ∈ c.chart.target := c.target_eq.symm ▸ ⟨hb, trivial⟩
    exact hv ▸ c.chart.map_target ht

open IndexTheory.Donaldson

/-- Update a full chart of an existing open diagonal neighborhood while preserving the
whole target fibers near an earlier compact set. Every old filling chart has a new
filling chart on its exact previous base, and the same actual homeomorphism matches all
its old and new coordinates. -/
theorem exists_retarget_diagonal_neighborhood {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M] (N : Opens (M × M))
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (hcN : c.FillsOverBase N) (U : Opens M)
    (hc : U ≤ c.baseSet) (hd : U ≤ d.baseSet) (O : Opens U)
    (J : Set U) (hJ : IsCompact J) (hJO : J ⊆ O)
    (hprev : ∀ y ∈ O, ∀ x : M, (y.val, x) ∈ N ↔ (y.val, x) ∈ d.chart.source)
    (P : Opens U) (K : Set U) (hK : IsCompact K) (hKP : K ⊆ P) :
    ∃ S : Set U, IsCompact S ∧ S ⊆ P ∧ ∃ V : Opens U, K ∪ J ⊆ V ∧
      ∃ N' : Opens (M × M), ∃ H : N ≃ₜ N',
        (∀ z, (H z).val.1 = z.val.1) ∧
        (∀ y (hy : (y, y) ∈ N), (H ⟨(y, y), hy⟩).val = (y, y)) ∧
        (∀ z : N, z.val.1 ∉ (Subtype.val : U → M) '' S → (H z).val = z.val) ∧
        (∀ y ∈ V, ∀ x : M, (y.val, x) ∈ N' ↔ (y.val, x) ∈ d.chart.source) ∧
        ∀ a : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
          (topologicalDiagonalProjection (M := M)), a.FillsOverBase N →
          ∃ a' : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
            (topologicalDiagonalProjection (M := M)),
            a'.baseSet = a.baseSet ∧ a'.FillsOverBase N' ∧
              ∀ (y : a.baseSet) v, ∃ z : N, z.val = a.chart.symm (y.val, v) ∧
                a'.chart.symm (y.val, v) = (H z).val := by
  let inc (y : U) : c.baseSet := ⟨y.val, hc y.property⟩
  have hfill : c.chart.source = (N : Set (M × M)) ∩ Prod.fst ⁻¹' (c.baseSet : Set M) := hcN
  have hrange (y : U) (hy : y ∈ O) : range (fun v => c.chart.symm (y.val, v)) =
      range (fun v => d.chart.symm (y.val, v)) := by
    ext z
    by_cases hz : z.1 = y.val
    · obtain ⟨p, x⟩ := z
      change p = y.val at hz
      subst p
      have hcs : (y.val, x) ∈ c.chart.source ↔ (y.val, x) ∈ N := by
        rw [hfill]
        exact and_iff_left (hc y.property)
      exact (c.mem_source_iff_mem_fiber_range (y.val, x) (hc y.property)).symm.trans
        (hcs.trans ((hprev y hy x).trans
          (d.mem_source_iff_mem_fiber_range (y.val, x) (hd y.property))))
    · constructor
      · rintro ⟨v, hv⟩
        exact (hz ((congrArg Prod.fst hv).symm.trans
          (c.projection_inverseOnBase U hc (y, v)))).elim
      · rintro ⟨v, hv⟩
        exact (hz ((congrArg Prod.fst hv).symm.trans
          (d.projection_inverseOnBase U hd (y, v)))).elim
  obtain ⟨S, hS, hSP, V, hV, e, he, hext, hcore⟩ :=
    exists_relative_diagonal_chart_with_target_core c d U hc hd O J hJ hJO hrange P K hK hKP
  have hi : Continuous inc := continuous_subtype_val.subtype_mk _
  obtain ⟨N', H, hproj, hsec, hout, hfill'⟩ := exists_replacement_neighborhood_homeomorph
    (topologicalDiagonalSection (M := M)) topologicalDiagonalProjection (fun _ => rfl)
    N c e hcN he (inc '' S) (hS.image hi) hext
  refine ⟨S, hS, hSP, V, hV, N', H, hproj, hsec, ?_, ?_, fun a ha => ?_⟩
  · intro z hz
    exact hout z (fun ⟨_, ⟨w, hw, rfl⟩, hiw⟩ => hz ⟨w, hw, hiw⟩)
  · intro y hy x
    have heb : y.val ∈ e.baseSet := he.symm ▸ hc y.property
    have hmem : (y.val, x) ∈ e.chart.source ↔ (y.val, x) ∈ N' := by
      rw [show e.chart.source = (N' : Set (M × M)) ∩ Prod.fst ⁻¹' (e.baseSet : Set M) from hfill']
      exact and_iff_left heb
    have heq : (y.val, x) ∈ range (fun v => e.chart.symm (y.val, v)) ↔
        (y.val, x) ∈ range (fun v => d.chart.symm (y.val, v)) := by rw [hcore y hy]
    exact hmem.symm.trans ((e.mem_source_iff_mem_fiber_range (y.val, x) heb).trans
      (heq.trans (d.mem_source_iff_mem_fiber_range (y.val, x) (hd y.property)).symm))
  · exact exists_transport_full_neighborhood_chart (topologicalDiagonalSection (M := M))
      topologicalDiagonalProjection N N' H hproj hsec a ha

end Smoothability
