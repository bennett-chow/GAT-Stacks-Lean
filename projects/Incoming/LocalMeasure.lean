/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted local comparison of Borel measures in the incoming proof.
-/
import IntrinsicVolume
import Mathlib.Topology.Compactness.Lindelof

/-! # Recovering a Borel measure from its chart germs

Restrict each measure to a chart source before mapping it. Pull the
comparison back to a neighborhood of the center and use a countable
subcover. No finiteness assumption on either measure is needed.
-/

noncomputable section

open Set Manifold MeasureTheory
open scoped Manifold Topology

namespace MMPCheck

variable {F V : Type*} [NormedAddCommGroup F] [TopologicalSpace V] [ChartedSpace F V]
    [SigmaCompactSpace V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- Equality of the pushed measures near every preferred chart center
identifies the measures on the whole manifold. -/
theorem measure_of_chart_germs (μ ν : Measure V)
    (h : ∀ v : V, ∃ s : Set F, IsOpen s ∧ chartAt F v v ∈ s ∧
      ((μ.restrict (chartAt F v).source).map (chartAt F v)).restrict s =
      ((ν.restrict (chartAt F v).source).map (chartAt F v)).restrict s) : μ = ν := by
  classical
  choose s hs hv he using h
  let U := fun v : V => (chartAt F v).source ∩ (chartAt F v) ⁻¹' s v
  have hU (v : V) : U v ∈ 𝓝 v :=
    ((chartAt F v).isOpen_inter_preimage (hs v)).mem_nhds ⟨mem_chart_source F v, hv v⟩
  obtain ⟨T, hc, ht⟩ := LindelofSpace.elim_nhds_subcover U hU
  apply Measure.ext_of_biUnion_eq_univ hc ht
  intro v _
  let c := chartAt F v
  let g : F → V := c.target.piecewise c.symm (fun _ => v)
  have hg : Measurable g :=
    c.symm.continuousOn.measurable_piecewise continuous_const.continuousOn
      c.open_target.measurableSet
  have hgc (x : V) (hx : x ∈ c.source) : g (c x) = x := by
    unfold g
    rw [Set.piecewise_eq_of_mem _ _ _ (c.map_source hx), c.left_inv hx]
  apply Measure.ext
  intro A hA
  let B := g ⁻¹' A
  have hB : MeasurableSet B := hA.preimage hg
  have hset : c ⁻¹' (B ∩ s v) ∩ c.source = A ∩ U v := by
    ext x
    change (g (c x) ∈ A ∧ c x ∈ s v) ∧ x ∈ c.source ↔
      x ∈ A ∧ x ∈ c.source ∧ c x ∈ s v
    constructor
    · rintro ⟨⟨ha, hz⟩, hx⟩
      rw [hgc x hx] at ha
      exact ⟨ha, hx, hz⟩
    · rintro ⟨ha, hx, hz⟩
      rw [hgc x hx]
      exact ⟨⟨ha, hz⟩, hx⟩
  have test (ρ : Measure V) :
      (((ρ.restrict c.source).map c).restrict (s v)) B = (ρ.restrict (U v)) A := by
    rw [Measure.restrict_apply hB, Measure.map_apply_of_aemeasurable
      (c.continuousOn.aemeasurable c.open_source.measurableSet) (hB.inter (hs v).measurableSet),
      Measure.restrict_apply' c.open_source.measurableSet, hset, Measure.restrict_apply hA]
  exact (test μ).symm.trans ((congrArg (fun ρ : Measure F => ρ B) (he v)).trans (test ν))

end MMPCheck
end
