/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceBackwardTransfer
import RicciFlow.Bamler.MetricFlow.CorrespondenceSpatialTransfer
import RicciFlow.Bamler.MetricFlow.CorrespondenceComparison
/-! # Actual comparisons from ordered forward rounding of times -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v w
namespace Bamler.MetricFlow.Correspondence
/-- An ordered forward rounding of times, actual terminal couplings and actual
spatial inclusions construct ONE admissible comparison with no exceptional
set. Its couplings are the original independent backward pushes; the same
coupling at each time controls every earlier time. -/
theorem exists_comparison_of_ordered_time_rounding
    {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (i j : ι)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow)
    (hfull : A ⊆ C.commonTimes i j)
    (τ : C.commonTimes i j → C.commonTimes i j) (hτ : Monotone τ)
    (hge : ∀ t, t ≤ τ t) {H₁ H₂ : NNReal}
    (hH₁ : (F i).IsHConcentrated H₁) (hH₂ : (F j).IsHConcentrated H₂)
    (q : ∀ t : C.commonTimes i j,
      Measure ((F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)))
    (hq : ∀ t, (q t).IsCoupling (μ.probability (C.leftTime i j t))
      (ν.probability (C.rightTime i j t)))
    (e : ∀ t : C.commonTimes i j,
      C.Space ⟨τ t, C.subset_ambient i (τ t).2.1⟩ →
        C.Space ⟨t, C.subset_ambient i t.2.1⟩)
    (he : ∀ t, Isometry (e t)) {a b c d : ℝ≥0∞}
    (hcost : ∀ s t (hst : s ≤ t),
      (∫⁻ z, C.kernelTransportCost i j (τ s) (τ t) (hτ hst) z ∂q (τ t)) ≤ b)
    (hleft : ∀ s : C.commonTimes i j,
      (∫⁻ z, ∫⁻ x, edist (C.embedding i ⟨s, s.2.1⟩ x)
        (e s (C.embedding i ⟨τ s, (τ s).2.1⟩ z))
        ∂(F i).kernel (C.leftTime i j s) (C.leftTime i j (τ s)) (hge s) z
        ∂(μ.probability (C.leftTime i j (τ s)) : Measure _)) ≤ a)
    (hright : ∀ s : C.commonTimes i j,
      (∫⁻ z, ∫⁻ x, edist (C.embedding j ⟨s, s.2.2⟩ x)
        (e s (C.embedding j ⟨τ s, (τ s).2.2⟩ z))
        ∂(F j).kernel (C.rightTime i j s) (C.rightTime i j (τ s)) (hge s) z
        ∂(ν.probability (C.rightTime i j (τ s)) : Measure _)) ≤ c)
    (htime : ∀ t : C.commonTimes i j,
      ENNReal.ofReal ((H₁ : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ)) +
      ENNReal.ofReal ((H₂ : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ)) ≤ d)
    {r : ℝ} (hr : 0 < r) (hsmall : a + b + c + d ≤ ENNReal.ofReal r) :
    ∃ B : C.AdmissibleComparison i j μ ν A r, B.exceptional = ∅ ∧
      ∀ t : A, B.coupling ⟨t, B.retained t.2⟩ =
        ((F i).kernel (C.leftTime i j ⟨t, hfull t.2⟩)
          (C.leftTime i j (τ ⟨t, hfull t.2⟩)) (hge ⟨t, hfull t.2⟩) ∥ₖ
        (F j).kernel (C.rightTime i j ⟨t, hfull t.2⟩)
          (C.rightTime i j (τ ⟨t, hfull t.2⟩)) (hge ⟨t, hfull t.2⟩)) ∘ₘ
          q (τ ⟨t, hfull t.2⟩) := by
  let q' (t : C.commonTimes i j) :=
    ((F i).kernel (C.leftTime i j t) (C.leftTime i j (τ t)) (hge t) ∥ₖ
      (F j).kernel (C.rightTime i j t) (C.rightTime i j (τ t)) (hge t)) ∘ₘ q (τ t)
  have hq' (t : C.commonTimes i j) : (q' t).IsCoupling
      (μ.probability (C.leftTime i j t)) (ν.probability (C.rightTime i j t)) :=
    C.isCoupling_backward_parallel i j t (τ t) (hge t) μ ν (hq (τ t))
  have hbound (s t : C.commonTimes i j) (hst : s ≤ t) :
      (∫⁻ z, C.kernelTransportCost i j s t hst z ∂q' t) ≤ ENNReal.ofReal r := by
    let : IsProbabilityMeasure (q (τ t)) := (hq (τ t)).isProbabilityMeasure
    have hb := C.lintegral_kernelTransportCost_backward_parallel_le i j s t (τ t)
      hst (hge t) hH₁ hH₂ (q (τ t))
    have hs := C.lintegral_kernelTransportCost_le_spatial_costs i j s (τ s) (τ t)
      (hge s) (hτ hst) (e s) (he s) μ ν (hq (τ t))
    have hc := hs.trans (add_le_add (add_le_add (hleft s) (hcost s t hst)) (hright s))
    apply (hb.trans (add_le_add (add_le_add le_rfl hc) le_rfl)).trans
    calc
      _ = a + b + c + (ENNReal.ofReal ((H₁ : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ)) +
        ENNReal.ofReal ((H₂ : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ))) := by ac_rfl
      _ ≤ a + b + c + d := add_le_add le_rfl (htime t)
      _ ≤ _ := hsmall
  let B : C.AdmissibleComparison i j μ ν A r := {
    positive := hr
    exceptional := ∅
    measurable_exceptional := nullMeasurableSet_empty
    exceptional_subset := empty_subset A
    retained := by simp
    defined := fun _ ht => hfull ht.1
    coupling := fun t => q' ⟨t, hfull t.2.1⟩
    isCoupling := fun t => hq' ⟨t, hfull t.2.1⟩
    volume_le := by simp
    kernel_cost_le := fun s t hst => hbound ⟨s, hfull s.2.1⟩ ⟨t, hfull t.2.1⟩ hst }
  exact ⟨B, rfl, fun _ => rfl⟩
end Bamler.MetricFlow.Correspondence
