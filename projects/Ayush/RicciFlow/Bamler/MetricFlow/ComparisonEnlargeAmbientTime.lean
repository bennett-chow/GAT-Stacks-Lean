/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
/-! # Enlarge an actual comparison by adding exceptional times -/
universe u v w
open MeasureTheory Set
open scoped ENNReal
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
  {A B J : Set ℝ} {C : Correspondence.{u, v} F A}
  {i j : ι} {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r R : ℝ}
/-- Enlarge the ambient time domain of an actual comparison by declaring the
new times exceptional. Every old coupling is retained literally. -/
def AdmissibleComparison.enlargeAmbientTime (hBA : B ⊆ A)
    (D : (C.restrictTime hBA).AdmissibleComparison i j μ ν J r)
    (hnew : NullMeasurableSet (A \ B) volume) (hrR : r ≤ R)
    (hvol : volume (A \ B) + volume D.exceptional ≤ ENNReal.ofReal (R ^ 2)) :
    C.AdmissibleComparison i j μ ν J R where
  positive := D.positive.trans_le hrR
  exceptional := (A \ B) ∪ D.exceptional
  measurable_exceptional := hnew.union D.measurable_exceptional
  exceptional_subset := union_subset sdiff_subset (D.exceptional_subset.trans hBA)
  retained := by
    intro t ht
    have h := D.retained ht
    exact ⟨hBA h.1,fun hn => hn.elim (fun hn => hn.2 h.1) h.2⟩
  defined := by
    intro t ht
    have hb : t ∈ B := by by_contra hn; exact ht.2 (Or.inl ⟨ht.1,hn⟩)
    have hg : t ∈ B \ D.exceptional := ⟨hb,fun hn => ht.2 (Or.inr hn)⟩
    exact ⟨(D.defined hg).1.1,(D.defined hg).2.1⟩
  coupling t := D.coupling ⟨t,
    by by_contra hn; exact t.2.2 (Or.inl ⟨t.2.1,hn⟩),
    fun hn => t.2.2 (Or.inr hn)⟩
  isCoupling t := D.isCoupling ⟨t,
    by by_contra hn; exact t.2.2 (Or.inl ⟨t.2.1,hn⟩),
    fun hn => t.2.2 (Or.inr hn)⟩
  volume_le := (measure_union_le _ _).trans hvol
  kernel_cost_le s t hst := (D.kernel_cost_le
    ⟨s,by by_contra hn; exact s.2.2 (Or.inl ⟨s.2.1,hn⟩),
      fun hn => s.2.2 (Or.inr hn)⟩
    ⟨t,by by_contra hn; exact t.2.2 (Or.inl ⟨t.2.1,hn⟩),
      fun hn => t.2.2 (Or.inr hn)⟩ hst).trans (ENNReal.ofReal_le_ofReal hrR)
end Bamler.MetricFlow.Correspondence
