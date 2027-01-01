/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportRestriction

/-!
# Conjugate heat kernels on the support from arbitrary ambient points

The terminal point need not belong to the support. The time domain is therefore
the strict past; the potentially unsupported terminal Dirac is not included.
-/

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal Topology

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- A strictly backward probability row on the support, from any ambient point. -/
noncomputable def supportKernelProbability (s t : I) (hst : s < t) (x : F.Slice t) :
    ProbabilityMeasure (F.supportFlow.Slice s) :=
  ⟨(F.kernel s t hst.le x).comap Subtype.val,
    (F.supportFlow_measurableEmbedding s).isProbabilityMeasure_comap (by
      filter_upwards [mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hst x)] with y hy
      exact ⟨⟨y, hy⟩, rfl⟩)⟩

/-- The support row realizes precisely the prescribed ambient backward kernel. -/
theorem map_supportKernelProbability (s t : I) (hst : s < t) (x : F.Slice t) :
    (F.supportKernelProbability s t hst x : Measure (F.supportFlow.Slice s)).map
      Subtype.val = F.kernel s t hst.le x := by
  change ((F.kernel s t hst.le x).comap Subtype.val).map Subtype.val = _
  rw [map_comap_subtype_coe (F.isClosed_sliceSupport s).measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem
    (mem_ae_iff.mpr (F.kernel_sliceSupport_compl s t hst x))

/-- Arbitrary ambient terminal points produce genuine conjugate heat flows on
the support over their entire strict past. -/
noncomputable def supportConjugateHeatKernel (t : I) (x : F.Slice t) :
    (F.supportFlow.restrict
      (show I ∩ Iio (t : ℝ) ⊆ I from inter_subset_left)).ConjugateHeatFlow where
  probability s := F.supportKernelProbability ⟨s, s.property.1⟩ t s.property.2 x
  reproduction s r hsr := by
    apply (F.supportFlow_measurableEmbedding ⟨s, s.property.1⟩).map_injective
    change (F.supportKernelProbability ⟨s, s.property.1⟩ t s.property.2 x :
      Measure (F.supportFlow.Slice ⟨s, s.property.1⟩)).map Subtype.val =
      (F.supportFlow.kernel ⟨s, s.property.1⟩ ⟨r, r.property.1⟩ hsr ∘ₘ
        (F.supportKernelProbability ⟨r, r.property.1⟩ t r.property.2 x :
          Measure (F.supportFlow.Slice ⟨r, r.property.1⟩))).map Subtype.val
    exact (F.map_supportKernelProbability ⟨s, s.property.1⟩ t s.property.2 x).trans
      ((congrArg (fun κ => κ x)
        (F.kernel_comp ⟨s, s.property.1⟩ ⟨r, r.property.1⟩ t hsr r.property.2.le)).symm.trans
        ((congrArg (fun μ => F.kernel ⟨s, s.property.1⟩ ⟨r, r.property.1⟩ hsr ∘ₘ μ)
          (F.map_supportKernelProbability ⟨r, r.property.1⟩ t r.property.2 x).symm).trans
          (F.supportFlow_map_comp ⟨s, s.property.1⟩ ⟨r, r.property.1⟩ hsr _).symm))

/-- Every row of the strict-past conjugate flow has the required ambient image. -/
theorem supportConjugateHeatKernel_map_probability (t : I) (x : F.Slice t)
    (s : ↥(I ∩ Iio (t : ℝ))) :
    ((F.supportConjugateHeatKernel t x).probability s).toMeasure.map Subtype.val =
        F.kernel ⟨s, s.property.1⟩ t s.property.2.le x :=
  F.map_supportKernelProbability ⟨s, s.property.1⟩ t s.property.2 x

/-- For supported terminal points, the strict-past rows agree with the ordinary
closed-past conjugate heat kernel of the support flow. -/
theorem supportConjugateHeatKernel_probability_eq (t : I) (x : F.supportFlow.Slice t)
    (s : ↥(I ∩ Iio (t : ℝ))) :
    (F.supportConjugateHeatKernel t x.val).probability s =
      (F.supportFlow.conjugateHeatKernel t x).probability
        ⟨s, s.property.1, show (s : ℝ) ≤ (t : ℝ) from le_of_lt s.property.2⟩ := by
  apply Subtype.ext
  apply (F.supportFlow_measurableEmbedding ⟨s, s.property.1⟩).map_injective
  exact (F.map_supportKernelProbability ⟨s, s.property.1⟩ t s.property.2 x.val).trans
    (F.supportFlow_map_kernel ⟨s, s.property.1⟩ t s.property.2.le x).symm

/-- Supported terminal points retain their terminal Dirac measure in the
ordinary closed-past conjugate heat kernel. -/
theorem supportConjugateHeatKernel_terminal (t : I) (x : F.supportFlow.Slice t) :
    ((F.supportFlow.conjugateHeatKernel t x).probability
      ⟨t, t.property, show (t : ℝ) ≤ (t : ℝ) from le_rfl⟩).toMeasure = Measure.dirac x := by
  change F.supportFlow.kernel t t le_rfl x = Measure.dirac x
  rw [F.supportFlow.kernel_refl, Kernel.id_apply]

end Bamler.MetricFlow
