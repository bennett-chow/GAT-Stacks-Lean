/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondencePairIsometry
import RicciFlow.Bamler.MetricFlow.ComparisonNullTimes
import RicciFlow.Bamler.MetricFlow.PairIsometryTimes
import RicciFlow.MeasureTheory.Measure.CouplingMap
/-! # Transporting actual comparisons under almost-always pair isometries
The missing isometry times are a null set disjoint from the retained set.
The coupling is pushed through the actual slice isometry at each remaining
terminal time; its kernel cost is controlled at every earlier retained time.
-/
open MeasureTheory ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
variable {I J : Set ℝ} {P Q R : MetricFlowPair.{u} I} {r : ℝ}
/-- Transport an actual comparison along a J-retaining almost-always pair isometry.
The exact exceptional set is the original set union the missing isometry times.
The radius is unchanged, and each actual coupling is pushed through the first
slice isometry with the second coordinate unchanged. -/
def BinaryCorrespondence.transportLeftComparison (C : BinaryCorrespondence.{u, v} P R)
    (φ : AEIsometry P Q) (hφ : φ.IsFullyDefinedOn J)
    (B : C.AdmissibleComparison false true P.conjugate R.conjugate J r) :
    (C.transportLeft φ).AdmissibleComparison false true Q.conjugate R.conjugate J r := by
  have hJN : Disjoint J (I \ φ.times) := Set.disjoint_left.mpr (fun _ ht hn => hn.2 (hφ ht))
  let B₀ := B.discardNullTimes φ.null_ambient_left sdiff_subset hJN
  let T : Set ℝ := I \ B₀.exceptional
  have hg : T ⊆ φ.times := by
    intro t ht
    by_contra h
    exact ht.2 (Or.inr ⟨ht.1, h⟩)
  have hd : T ⊆ (C.transportLeft φ).commonTimes false true :=
    fun t ht => ⟨⟨(B₀.defined ht).1, hg ht⟩, (B₀.defined ht).2⟩
  let f (t : T) :
      P.flow.Slice ⟨t, φ.subset_left (hg t.2)⟩ ×
        R.flow.Slice ⟨t, C.subset_domain true (B₀.defined t.2).2⟩ →
      Q.flow.Slice ⟨t, φ.subset_right (hg t.2)⟩ ×
        R.flow.Slice ⟨t, C.subset_domain true (B₀.defined t.2).2⟩ :=
    Prod.map (φ.iso.slice ⟨t, hg t.2⟩) id
  have hf (t : T) : Measurable (f t) :=
    (φ.iso.slice ⟨t, hg t.2⟩).continuous.measurable.prodMap measurable_id
  refine {
    positive := B₀.positive
    exceptional := B₀.exceptional
    measurable_exceptional := B₀.measurable_exceptional
    exceptional_subset := B₀.exceptional_subset
    retained := B₀.retained
    defined := hd
    coupling := fun t => (B₀.coupling t).map (f t)
    isCoupling := ?_
    volume_le := B₀.volume_le
    kernel_cost_le := ?_ }
  · intro t
    have h := (B₀.isCoupling t).map
      (φ.iso.slice ⟨t, hg t.2⟩).continuous.measurable measurable_id
    exact ⟨h.fst_eq.trans (φ.map_probability ⟨t, hg t.2⟩), h.snd_eq.trans Measure.map_id⟩
  · intro s t hst
    let s' : (C.transportLeft φ).commonTimes false true := ⟨s, hd s.2⟩
    let t' : (C.transportLeft φ).commonTimes false true := ⟨t, hd t.2⟩
    calc
      _ = ∫⁻ p, (C.transportLeft φ).kernelTransportCost false true s' t' hst (f t p)
          ∂B₀.coupling t :=
        lintegral_map ((C.transportLeft φ).measurable_kernelTransportCost false true s' t' hst)
          (hf t)
      _ = ∫⁻ p, C.kernelTransportCost false true (B₀.commonTime s) (B₀.commonTime t) hst p
          ∂B₀.coupling t :=
        lintegral_congr (fun p => C.transportLeft_kernelTransportCost φ s' t' hst p.1 p.2)
      _ ≤ _ := B₀.kernel_cost_le s t hst

/-- Transport discards exactly the original exceptional set and the missing isometry times. -/
@[simp] theorem BinaryCorrespondence.transportLeftComparison_exceptional
    (C : BinaryCorrespondence.{u, v} P R) (φ : AEIsometry P Q) (hφ : φ.IsFullyDefinedOn J)
    (B : C.AdmissibleComparison false true P.conjugate R.conjugate J r) :
    (C.transportLeftComparison φ hφ B).exceptional = B.exceptional ∪ (I \ φ.times) := rfl
/-- The transported measure is the pushforward of the original coupling by the
actual first slice isometry and the identity on the second coordinate. -/
@[simp] theorem BinaryCorrespondence.transportLeftComparison_coupling
    (C : BinaryCorrespondence.{u, v} P R) (φ : AEIsometry P Q) (hφ : φ.IsFullyDefinedOn J)
    (B : C.AdmissibleComparison false true P.conjugate R.conjugate J r)
    (t : (I \ (B.exceptional ∪ (I \ φ.times)) : Set ℝ)) :
    (C.transportLeftComparison φ hφ B).coupling t =
      (B.coupling ⟨t, t.2.1, fun h => t.2.2 (Or.inl h)⟩).map
        (Prod.map (φ.iso.slice ⟨t, by
          by_contra h
          exact t.2.2 (Or.inr ⟨t.2.1, h⟩)⟩) id) := rfl
end Bamler.MetricFlowPair
