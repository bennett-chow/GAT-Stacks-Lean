/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportConjugate
import RicciFlow.Bamler.MetricFlow.SupportConjugateEquivalence
import RicciFlow.Bamler.MetricFlow.HeatFlowCrossRestrict
import RicciFlow.Bamler.MetricFlow.KernelMixtureSupport
import RicciFlow.MeasureTheory.Measure.SupportClosedEmbedding
import Mathlib.Probability.Kernel.Composition.CompMap

/-!
# Strict-past support flows from arbitrary terminal probabilities

This extends the point-source support construction following Bamler's Definition
3.20 to every terminal probability. The kernel remains measurable in all ambient
terminal points, including points outside intrinsic support. Its actual inclusion
and reproduction equations allow evolution of measures without a moment bound.

Dirac probabilities recover `supportConjugateHeatKernel`. Supported terminal
probabilities recover the existing closed-past terminal producer after restricting
to the strict past. Strictness is essential for an unsupported terminal measure.
-/

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal Topology
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- The actual backward kernel from every ambient terminal point to intrinsic support.
The time separation is strict; an unsupported equal-time Dirac cannot be lifted. -/
noncomputable def supportBackwardKernel (s t : I) (hst : s < t) :
    Kernel (F.Slice t) (F.supportFlow.Slice s) :=
  (F.kernel s t hst.le).comapRight (F.supportFlow_measurableEmbedding s)

/-- The target pullback retains probability mass for every ambient terminal point. -/
instance supportBackwardKernel_isMarkovKernel (s t : I) (hst : s < t) :
    IsMarkovKernel (F.supportBackwardKernel s t hst) := by
  unfold supportBackwardKernel
  apply Kernel.IsMarkovKernel.comapRight
  intro x
  change F.kernel s t hst.le x (range Subtype.val) = 1
  rw [Subtype.range_coe]
  exact (prob_compl_eq_zero_iff (F.isClosed_sliceSupport s).measurableSet).mp
    (F.kernel_sliceSupport_compl s t hst x)

/-- Each kernel row is the previously constructed strict-past support probability. -/
theorem supportBackwardKernel_apply (s t : I) (hst : s < t) (x : F.Slice t) :
    F.supportBackwardKernel s t hst x = (F.supportKernelProbability s t hst x).toMeasure := rfl

/-- The inclusion recovers the actual ambient backward row. -/
theorem map_supportBackwardKernel (s t : I) (hst : s < t) (x : F.Slice t) :
    (F.supportBackwardKernel s t hst x).map Subtype.val = F.kernel s t hst.le x :=
  F.map_supportKernelProbability s t hst x

/-- The support inclusion pushes this entire measurable kernel to the original kernel. -/
theorem supportBackwardKernel_map (s t : I) (hst : s < t) :
    (F.supportBackwardKernel s t hst).map Subtype.val = F.kernel s t hst.le := by
  apply Kernel.ext
  intro x
  exact (Kernel.map_apply _ (F.supportFlow_measurableEmbedding s).measurable x).trans
    (F.map_supportBackwardKernel s t hst x)

/-- The same inclusion law holds for evolution of any terminal measure. -/
theorem supportBackwardKernel_map_comp (s t : I) (hst : s < t)
    (μ : Measure (F.Slice t)) :
    (F.supportBackwardKernel s t hst ∘ₘ μ).map Subtype.val = F.kernel s t hst.le ∘ₘ μ := by
  exact (Measure.map_comp μ (F.supportBackwardKernel s t hst)
    (F.supportFlow_measurableEmbedding s).measurable).trans
      (congrArg (fun κ : Kernel (F.Slice t) (F.Slice s) => κ ∘ₘ μ)
        (F.supportBackwardKernel_map s t hst))

/-- The support-valued backward kernels reproduce with the actual support-flow kernels. -/
theorem supportBackwardKernel_comp (r s t : I) (hrs : r ≤ s) (hst : s < t) :
    F.supportFlow.kernel r s hrs ∘ₖ F.supportBackwardKernel s t hst =
      F.supportBackwardKernel r t (hrs.trans_lt hst) := by
  apply Kernel.ext
  intro x
  apply (F.supportFlow_measurableEmbedding r).map_injective
  change (F.supportFlow.kernel r s hrs ∘ₘ F.supportBackwardKernel s t hst x).map
    Subtype.val = (F.supportBackwardKernel r t (hrs.trans_lt hst) x).map Subtype.val
  rw [F.supportFlow_map_comp, F.map_supportBackwardKernel, F.map_supportBackwardKernel]
  exact congrArg (fun κ => κ x) (F.kernel_comp r s t hrs hst.le)

private noncomputable def supportBackwardProbability (s t : I) (hst : s < t)
    (μ : ProbabilityMeasure (F.Slice t)) : ProbabilityMeasure (F.supportFlow.Slice s) :=
  (F.supportBackwardKernel s t hst ∘ₘ μ.toMeasure).toProbabilityMeasure

/-- Any terminal probability produces a conjugate heat flow on the original intrinsic
support over its strict past. No terminal support or moment hypothesis is needed. -/
noncomputable def supportConjugateHeatFlowOfTerminal (t : I)
    (μ : ProbabilityMeasure (F.Slice t)) :
    (F.supportFlow.restrict
      (show I ∩ Iio (t : ℝ) ⊆ I from inter_subset_left)).ConjugateHeatFlow where
  probability s := F.supportBackwardProbability ⟨s, s.property.1⟩ t s.property.2 μ
  reproduction s r hsr := by
    change F.supportBackwardKernel ⟨s, s.property.1⟩ t s.property.2 ∘ₘ μ.toMeasure =
      F.supportFlow.kernel ⟨s, s.property.1⟩ ⟨r, r.property.1⟩ hsr ∘ₘ
        (F.supportBackwardKernel ⟨r, r.property.1⟩ t r.property.2 ∘ₘ μ.toMeasure)
    rw [Measure.comp_assoc]
    exact (congrArg (fun κ : Kernel (F.Slice t)
      (F.supportFlow.Slice ⟨s, s.property.1⟩) => κ ∘ₘ μ.toMeasure)
        (F.supportBackwardKernel_comp ⟨s, s.property.1⟩ ⟨r, r.property.1⟩ t
          hsr r.property.2)).symm

/-- The constructed probability realizes the original evolution of the terminal measure. -/
theorem supportConjugateHeatFlowOfTerminal_map_probability (t : I)
    (μ : ProbabilityMeasure (F.Slice t)) (s : ↥(I ∩ Iio (t : ℝ))) :
    ((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure.map Subtype.val =
      F.kernel ⟨s, s.property.1⟩ t s.property.2.le ∘ₘ μ.toMeasure :=
  F.supportBackwardKernel_map_comp ⟨s, s.property.1⟩ t s.property.2 μ.toMeasure

/-- A Dirac terminal probability recovers the existing point-source construction exactly. -/
theorem supportConjugateHeatFlowOfTerminal_dirac (t : I) (x : F.Slice t) :
    F.supportConjugateHeatFlowOfTerminal t ⟨Measure.dirac x, inferInstance⟩ =
      F.supportConjugateHeatKernel t x := by
  apply ConjugateHeatFlow.ext
  intro s
  apply Subtype.ext
  change F.supportBackwardKernel ⟨s, s.property.1⟩ t s.property.2 ∘ₘ Measure.dirac x =
    (F.supportKernelProbability ⟨s, s.property.1⟩ t s.property.2 x).toMeasure
  rw [Measure.dirac_bind (Kernel.measurable _)]
  rfl

/-- For a supported terminal probability, this is the strict-past restriction of the
existing closed-past conjugate flow, with the same terminal probability. -/
theorem supportConjugateHeatFlowOfTerminal_of_supported (t : I)
    (μ : ProbabilityMeasure (F.supportFlow.Slice t)) :
    F.supportConjugateHeatFlowOfTerminal t (μ.map Subtype.val) =
      ((F.supportFlow.restrict
          (show I ∩ Iic (t : ℝ) ⊆ I from inter_subset_left)).conjugateHeatFlowOfTerminal
        ⟨t, t.property, show (t : ℝ) ≤ t from le_rfl⟩
        (fun s => show (s : ℝ) ≤ t from s.property.2) μ).crossRestrict
          (show I ∩ Iio (t : ℝ) ⊆ I from inter_subset_left)
          (show I ∩ Iio (t : ℝ) ⊆ I ∩ Iic (t : ℝ) from
            by
              intro a ha
              exact ⟨ha.1, show a ≤ (t : ℝ) from le_of_lt ha.2⟩) := by
  apply ConjugateHeatFlow.ext
  intro s
  apply Subtype.ext
  apply (F.supportFlow_measurableEmbedding ⟨s, s.property.1⟩).map_injective
  refine (F.supportConjugateHeatFlowOfTerminal_map_probability t
    (μ.map Subtype.val) s).trans ?_
  exact (F.supportFlow_map_comp ⟨s, s.property.1⟩ t s.property.2.le μ.toMeasure).symm

/-- Every nonzero terminal measure has full support after strictly backward evolution
into intrinsic support. Neither finite total mass nor finite moment is required. -/
theorem supportBackwardKernel_comp_support (s t : I) (hst : s < t)
    (μ : Measure (F.Slice t)) [NeZero μ] :
    (F.supportBackwardKernel s t hst ∘ₘ μ).support = univ := by
  let ν : Measure (F.sliceSupport s) := F.supportBackwardKernel s t hst ∘ₘ μ
  have hmap : ν.map Subtype.val = F.kernel s t hst.le ∘ₘ μ :=
    F.supportBackwardKernel_map_comp s t hst μ
  have he : Topology.IsClosedEmbedding
      (Subtype.val : F.sliceSupport s → F.Slice s) :=
    (F.isClosed_sliceSupport s).isClosedEmbedding_subtypeVal
  have hm : Subtype.val '' ν.support = F.sliceSupport s :=
    (Measure.support_map_of_isClosedEmbedding ν he).symm.trans
      ((congrArg Measure.support hmap).trans (F.kernel_comp_support_of_ne_zero s t hst μ))
  change ν.support = univ
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y, hy, hyx⟩ := (congrArg (fun A : Set (F.Slice s) => x.val ∈ A) hm).mpr x.property
  exact (show y = x from Subtype.ext hyx) ▸ hy

/-- Every strictly past probability of the constructed conjugate flow has full support. -/
theorem supportConjugateHeatFlowOfTerminal_support (t : I)
    (μ : ProbabilityMeasure (F.Slice t)) (s : ↥(I ∩ Iio (t : ℝ))) :
    ((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure.support = univ :=
  F.supportBackwardKernel_comp_support ⟨s, s.property.1⟩ t s.property.2 μ.toMeasure

end Bamler.MetricFlow
