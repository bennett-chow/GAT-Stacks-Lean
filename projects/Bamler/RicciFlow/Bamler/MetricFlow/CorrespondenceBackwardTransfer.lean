/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCost
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric
import RicciFlow.MeasureTheory.Measure.CouplingParallelCost
import RicciFlow.Bamler.MetricFlow.KernelTimeTransfer
/-! # Actual backward transfer of correspondence couplings -/
universe u v w q a
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
/-- The actual independent backward pushforward of a terminal comparison coupling
is a coupling of the original earlier distinguished probabilities (display7.4). -/
theorem isCoupling_backward_parallel
    {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (i j : ι) (t T : C.commonTimes i j) (htT : t ≤ T)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow)
    {q : Measure ((F i).Slice (C.leftTime i j T) × (F j).Slice (C.rightTime i j T))}
    (hq : q.IsCoupling (μ.probability (C.leftTime i j T))
      (ν.probability (C.rightTime i j T))) :
    (((F i).kernel (C.leftTime i j t) (C.leftTime i j T) htT ∥ₖ
        (F j).kernel (C.rightTime i j t) (C.rightTime i j T) htT) ∘ₘ q).IsCoupling
      (μ.probability (C.leftTime i j t)) (ν.probability (C.rightTime i j t)) := by
  rw [μ.reproduction (C.leftTime i j t) (C.leftTime i j T) htT,
    ν.reproduction (C.rightTime i j t) (C.rightTime i j T) htT]
  exact hq.parallelComp _ _
/-- Under that SAME actual backward-product coupling, the averaged earlier-row
cost grows by at most the two exact square-root concentration errors. The
ambient may be incomplete or nonseparable. -/
theorem lintegral_kernelTransportCost_backward_parallel_le
    {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (i j : ι) (s t T : C.commonTimes i j)
    (hst : s ≤ t) (htT : t ≤ T) {H₁ H₂ : NNReal}
    (hH₁ : (F i).IsHConcentrated H₁) (hH₂ : (F j).IsHConcentrated H₂)
    (q : Measure ((F i).Slice (C.leftTime i j T) × (F j).Slice (C.rightTime i j T)))
    [IsProbabilityMeasure q] :
    (∫⁻ z, C.kernelTransportCost i j s t hst z ∂
      ((F i).kernel (C.leftTime i j t) (C.leftTime i j T) htT ∥ₖ
        (F j).kernel (C.rightTime i j t) (C.rightTime i j T) htT) ∘ₘ q) ≤
      ENNReal.ofReal ((H₁ : ℝ) * ((T : ℝ) - t)) ^ (1 / (2 : ℝ)) +
      (∫⁻ z, C.kernelTransportCost i j s T (hst.trans htT) z ∂q) +
      ENNReal.ofReal ((H₂ : ℝ) * ((T : ℝ) - t)) ^ (1 / (2 : ℝ)) := by
  let a (x : (F i).Slice (C.leftTime i j T)) (y : (F i).Slice (C.leftTime i j t)) :=
    wassersteinOnePrimal ((F i).kernelProbability (C.leftTime i j s)
      (C.leftTime i j t) hst y) ((F i).kernelProbability (C.leftTime i j s)
        (C.leftTime i j T) (hst.trans htT) x)
  let d (x : (F j).Slice (C.rightTime i j T)) (y : (F j).Slice (C.rightTime i j t)) :=
    wassersteinOnePrimal ((F j).kernelProbability (C.rightTime i j s)
      (C.rightTime i j t) hst y) ((F j).kernelProbability (C.rightTime i j s)
        (C.rightTime i j T) (hst.trans htT) x)
  have ha (x : (F i).Slice (C.leftTime i j T)) : Measurable (a x) :=
    (F i).measurable_wassersteinOnePrimal_kernel_to_kernel (C.leftTime i j s)
      (C.leftTime i j t) (C.leftTime i j T) hst (hst.trans htT) x
  apply Measure.lintegral_parallelComp_le_add_cost q _ _ _
    (C.measurable_kernelTransportCost i j s t hst) a ha
    (C.kernelTransportCost i j s T (hst.trans htT))
    (C.measurable_kernelTransportCost i j s T (hst.trans htT)) d
    (fun x => (F i).lintegral_wassersteinOnePrimal_kernel_le_sqrt_time hH₁
      (C.leftTime i j s) (C.leftTime i j t) (C.leftTime i j T) hst htT x)
    (fun x => (F j).lintegral_wassersteinOnePrimal_kernel_le_sqrt_time hH₂
      (C.rightTime i j s) (C.rightTime i j t) (C.rightTime i j T) hst htT x)
  intro x y x' y'
  let α := (F i).kernelProbability (C.leftTime i j s) (C.leftTime i j t) hst x'
  let α₀ := (F i).kernelProbability (C.leftTime i j s) (C.leftTime i j T) (hst.trans htT) x
  let β := (F j).kernelProbability (C.rightTime i j s) (C.rightTime i j t) hst y'
  let β₀ := (F j).kernelProbability (C.rightTime i j s) (C.rightTime i j T) (hst.trans htT) y
  let f := C.embedding i ⟨s, s.2.1⟩
  let g := C.embedding j ⟨s, s.2.2⟩
  have hf : Isometry f := C.isometry_embedding i _
  have hg : Isometry g := C.isometry_embedding j _
  change wassersteinOnePrimal (α.map f) (β.map g) ≤
    wassersteinOnePrimal α α₀ + wassersteinOnePrimal (α₀.map f) (β₀.map g) +
      wassersteinOnePrimal β β₀
  calc
    _ ≤ wassersteinOnePrimal (α.map f) (α₀.map f) +
        wassersteinOnePrimal (α₀.map f) (β.map g) :=
      wassersteinOnePrimal_map_triangle _ _ _ hf hf hg
    _ ≤ wassersteinOnePrimal (α.map f) (α₀.map f) +
        (wassersteinOnePrimal (α₀.map f) (β₀.map g) +
          wassersteinOnePrimal (β₀.map g) (β.map g)) :=
      add_le_add le_rfl (wassersteinOnePrimal_map_triangle _ _ _ hf hg hg)
    _ = _ := by
      rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hf,
        wassersteinOnePrimal_map_eq_of_complete_source _ _ hg,
        wassersteinOnePrimal_comm β₀ β, add_assoc]
end Bamler.MetricFlow.Correspondence
