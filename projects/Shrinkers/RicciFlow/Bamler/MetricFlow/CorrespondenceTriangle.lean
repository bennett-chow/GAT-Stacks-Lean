/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.Bamler.MetricFlow.CorrespondenceCostLaws
import RicciFlow.MeasureTheory.Measure.CouplingGluing
/-! # Gluing comparisons and the within-correspondence triangle inequality
Journal Proposition 5.12. A joint coupling is chosen at each retained terminal
time before any earlier time; its outer marginal serves all kernel comparisons.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A} {i j k : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow}
  {ξ : (F k).ConjugateHeatFlow} {J : Set ℝ} {r₁ r₂ : ℝ}
/-- Glue two actual comparisons using one joint coupling per retained time.
The exceptional set is exactly the union, the radius is the sum, and the same
outer marginal family satisfies all ordered kernel comparisons. -/
def AdmissibleComparison.comp (D₁ : C.AdmissibleComparison i j μ ν J r₁)
    (D₂ : C.AdmissibleComparison j k ν ξ J r₂) :
    C.AdmissibleComparison i k μ ξ J (r₁ + r₂) := by
  classical
  let T : Set ℝ := A \ (D₁.exceptional ∪ D₂.exceptional)
  let t₁ (t : T) : (A \ D₁.exceptional : Set ℝ) :=
    ⟨t, t.2.1, fun h => t.2.2 (Or.inl h)⟩
  let t₂ (t : T) : (A \ D₂.exceptional : Set ℝ) :=
    ⟨t, t.2.1, fun h => t.2.2 (Or.inr h)⟩
  let a (t : T) := C.leftTime i j (D₁.commonTime (t₁ t))
  let b (t : T) := C.rightTime i j (D₁.commonTime (t₁ t))
  let c (t : T) := C.rightTime j k (D₂.commonTime (t₂ t))
  have hex (t : T) : ∃ Q : Measure (((F i).Slice (a t) × (F j).Slice (b t)) ×
      (F k).Slice (c t)), IsProbabilityMeasure Q ∧
      Q.fst = D₁.coupling (t₁ t) ∧
      Q.map (fun p => (p.1.2, p.2)) = D₂.coupling (t₂ t) ∧
      (Q.map (fun p => (p.1.1, p.2))).IsCoupling
        (μ.probability (a t)) (ξ.probability (c t)) :=
    Measure.exists_joint_of_isCoupling
      (μ.probability (a t) : Measure ((F i).Slice (a t)))
      (ν.probability (b t) : Measure ((F j).Slice (b t)))
      (ξ.probability (c t) : Measure ((F k).Slice (c t)))
      (D₁.isCoupling (t₁ t)) (D₂.isCoupling (t₂ t))
  choose Q _hQ h₁ h₂ h₃ using hex
  have hd : T ⊆ C.commonTimes i k :=
    fun t ht => ⟨(D₁.defined (t₁ ⟨t, ht⟩).2).1, (D₂.defined (t₂ ⟨t, ht⟩).2).2⟩
  refine {
    positive := add_pos D₁.positive D₂.positive
    exceptional := D₁.exceptional ∪ D₂.exceptional
    measurable_exceptional := D₁.measurable_exceptional.union D₂.measurable_exceptional
    exceptional_subset := union_subset D₁.exceptional_subset D₂.exceptional_subset
    retained := fun t ht => ⟨(D₁.retained ht).1, fun h => h.elim (D₁.retained ht).2
      (D₂.retained ht).2⟩
    defined := hd
    coupling := fun t => (Q t).map (fun p => (p.1.1, p.2))
    isCoupling := h₃
    volume_le := ?_
    kernel_cost_le := ?_ }
  · calc
      _ ≤ volume D₁.exceptional + volume D₂.exceptional := measure_union_le _ _
      _ ≤ ENNReal.ofReal (r₁ ^ 2) + ENNReal.ofReal (r₂ ^ 2) := add_le_add D₁.volume_le D₂.volume_le
      _ = ENNReal.ofReal (r₁ ^ 2 + r₂ ^ 2) :=
        (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [D₁.positive, D₂.positive])
  · intro s t hst
    let s' : (C.times i ∩ C.times j ∩ C.times k : Set ℝ) :=
      ⟨s, D₁.defined (t₁ s).2, (D₂.defined (t₂ s).2).2⟩
    let t' : (C.times i ∩ C.times j ∩ C.times k : Set ℝ) :=
      ⟨t, D₁.defined (t₁ t).2, (D₂.defined (t₂ t).2).2⟩
    let f₁ := C.kernelTransportCost i j (D₁.commonTime (t₁ s)) (D₁.commonTime (t₁ t)) hst
    let f₂ := C.kernelTransportCost j k (D₂.commonTime (t₂ s)) (D₂.commonTime (t₂ t)) hst
    let f₃ := C.kernelTransportCost i k ⟨s, hd s.2⟩ ⟨t, hd t.2⟩ hst
    have hf₁ : Measurable f₁ := C.measurable_kernelTransportCost i j _ _ hst
    have hf₂ : Measurable f₂ := C.measurable_kernelTransportCost j k _ _ hst
    have hf₃ : Measurable f₃ := C.measurable_kernelTransportCost i k _ _ hst
    have he₁ : (∫⁻ p, f₁ p.1 ∂Q t) = ∫⁻ p, f₁ p ∂D₁.coupling (t₁ t) := by
      have he := lintegral_map (μ := Q t) hf₁ measurable_fst
      exact he.symm.trans (congrArg (fun m => ∫⁻ p, f₁ p ∂m) (h₁ t))
    have he₂ : (∫⁻ p, f₂ (p.1.2, p.2) ∂Q t) = ∫⁻ p, f₂ p ∂D₂.coupling (t₂ t) := by
      have he := lintegral_map (μ := Q t) hf₂ (measurable_fst.snd.prodMk measurable_snd)
      exact he.symm.trans (congrArg (fun m => ∫⁻ p, f₂ p ∂m) (h₂ t))
    calc
      _ = ∫⁻ p, f₃ (p.1.1, p.2) ∂Q t :=
        lintegral_map hf₃ (measurable_fst.fst.prodMk measurable_snd)
      _ ≤ ∫⁻ p, f₁ p.1 + f₂ (p.1.2, p.2) ∂Q t :=
        lintegral_mono (fun p => C.kernelTransportCost_triangle i j k s' t' hst
          p.1.1 p.1.2 p.2)
      _ = (∫⁻ p, f₁ p.1 ∂Q t) + ∫⁻ p, f₂ (p.1.2, p.2) ∂Q t :=
        lintegral_add_left (hf₁.comp measurable_fst) _
      _ = (∫⁻ p, f₁ p ∂D₁.coupling (t₁ t)) + ∫⁻ p, f₂ p ∂D₂.coupling (t₂ t) :=
        congrArg₂ (· + ·) he₁ he₂
      _ ≤ ENNReal.ofReal r₁ + ENNReal.ofReal r₂ :=
        add_le_add (D₁.kernel_cost_le (t₁ s) (t₁ t) hst) (D₂.kernel_cost_le (t₂ s) (t₂ t) hst)
      _ = _ := (ENNReal.ofReal_add D₁.positive.le D₂.positive.le).symm
/-- Composition discards exactly the union of the original exceptional time sets. -/
@[simp] theorem AdmissibleComparison.comp_exceptional
    (D₁ : C.AdmissibleComparison i j μ ν J r₁)
    (D₂ : C.AdmissibleComparison j k ν ξ J r₂) :
    (D₁.comp D₂).exceptional = D₁.exceptional ∪ D₂.exceptional := rfl
/-- The extended triangle inequality within one correspondence, including infinite
values (journal Proposition5.12 in its conjugate-flow generality). -/
theorem fDistanceWithin_triangle :
    C.fDistanceWithin i k μ ξ J ≤ C.fDistanceWithin i j μ ν J +
      C.fDistanceWithin j k ν ξ J := by
  simp only [fDistanceWithin, ENNReal.iInf_add, ENNReal.add_iInf]
  apply le_iInf
  intro r₂
  apply le_iInf
  rintro ⟨D₂⟩
  apply le_iInf
  intro r₁
  apply le_iInf
  rintro ⟨D₁⟩
  exact (fDistanceWithin_le_of_comparison (D₁.comp D₂)).trans_eq
    (ENNReal.ofReal_add D₁.positive.le D₂.positive.le)
end Bamler.MetricFlow.Correspondence
