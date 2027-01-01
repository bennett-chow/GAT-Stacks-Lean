/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Pair
import RicciFlow.Bamler.MetricFlow.AEFlowIsometry
/-! # Almost-always measure-preserving isometries of metric flow pairs -/
open MeasureTheory ProbabilityTheory Set
universe u
noncomputable section
namespace Bamler.MetricFlowPair
open MetricFlow
variable {I J K : Set ℝ}
/-- An almost-always flow isometry preserving the distinguished probabilities
at every common time (journal Definition5.1). -/
structure AEIsometry (P : MetricFlowPair.{u} I) (Q : MetricFlowPair.{u} J)
    extends AEFlowIsometry P.flow Q.flow where
  /-- Exact pushforward of every distinguished probability on the common domain. -/
  map_probability : ∀ t : times,
    (P.conjugate.probability ⟨t, subset_left t.2⟩ :
      Measure (P.flow.Slice ⟨t, subset_left t.2⟩)).map (iso.slice t) =
      (Q.conjugate.probability ⟨t, subset_right t.2⟩ :
        Measure (Q.flow.Slice ⟨t, subset_right t.2⟩))
namespace AEIsometry
variable {P : MetricFlowPair.{u} I} {Q : MetricFlowPair.{u} J}
  {R : MetricFlowPair.{u} K}
/-- The identity pair isometry on the entire actual domain. -/
def refl (P : MetricFlowPair.{u} I) : AEIsometry P P where
  toAEFlowIsometry := AEFlowIsometry.refl P.flow
  map_probability t := by
    let T : P.times := ⟨t, t.2⟩
    change (P.conjugate.probability T : Measure (P.flow.Slice T)).map id = _
    rw [Measure.map_id]
/-- The inverse pair isometry, with exact inverse probability transport. -/
def symm (φ : AEIsometry P Q) : AEIsometry Q P where
  toAEFlowIsometry := φ.toAEFlowIsometry.symm
  map_probability t := by
    let j : P.flow.Slice ⟨t, φ.subset_left t.2⟩ ≃ᵢ
        Q.flow.Slice ⟨t, φ.subset_right t.2⟩ := φ.iso.slice t
    change (Q.conjugate.probability ⟨t, φ.subset_right t.2⟩ :
      Measure (Q.flow.Slice ⟨t, φ.subset_right t.2⟩)).map j.symm = _
    rw [← φ.map_probability t]
    change (((P.conjugate.probability ⟨t, φ.subset_left t.2⟩ :
      Measure (P.flow.Slice ⟨t, φ.subset_left t.2⟩)).map j).map j.symm) = _
    rw [Measure.map_map j.symm.continuous.measurable j.continuous.measurable,
      IsometryEquiv.symm_comp_self, Measure.map_id]

/-- Compose pair isometries on the intersection of their domains.
The same composite slice maps preserve both kernels and distinguished measures. -/
def trans (φ : AEIsometry P Q) (ψ : AEIsometry Q R) : AEIsometry P R where
  toAEFlowIsometry := φ.toAEFlowIsometry.trans ψ.toAEFlowIsometry
  map_probability t := by
    have ht : (t : ℝ) ∈ φ.times ∩ ψ.times := t.2
    let a : φ.times := ⟨t, ht.1⟩
    let b : ψ.times := ⟨t, ht.2⟩
    let j : P.flow.Slice ⟨a, φ.subset_left a.2⟩ ≃ᵢ
        Q.flow.Slice ⟨a, φ.subset_right a.2⟩ := φ.iso.slice a
    let k : Q.flow.Slice ⟨b, ψ.subset_left b.2⟩ ≃ᵢ
        R.flow.Slice ⟨b, ψ.subset_right b.2⟩ := ψ.iso.slice b
    have h := ψ.map_probability b
    rw [← φ.map_probability a] at h
    change ((P.conjugate.probability ⟨a, φ.subset_left a.2⟩ :
      Measure (P.flow.Slice ⟨a, φ.subset_left a.2⟩)).map j).map k = _ at h
    rw [Measure.map_map k.continuous.measurable j.continuous.measurable] at h
    exact h

end AEIsometry
/-- The isometry is defined at every time in the specified set. -/
def AEIsometry.IsFullyDefinedOn {P : MetricFlowPair.{u} I} {Q : MetricFlowPair.{u} K}
    (φ : AEIsometry P Q) (J : Set ℝ) : Prop := J ⊆ φ.times
end Bamler.MetricFlowPair
