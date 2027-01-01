/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowShiftKernelContinuityChildren
import RicciFlow.Probability.Kernel.IntermediateVariance

/-! # Child (M) of (B3): reading a reproduced kernel through a map

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_slight_timeshift`, l.7385–7387 (the
reproduction step). We prove `KernelMapMixtureStatement` for every metric flow: by
`kernel_comp`, `f_* ν_{x,t;r} = ((kernel r s).map f ∘ₖ kernel s t) x`, while
`ν_{x,t;s} = (Kernel.id ∘ₖ kernel s t) x`, and the uniform row bound survives mixing
(`Kernel.wassersteinOnePrimal_comp_comp_le_of_row_bound`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open Bamler Bamler.MetricFlow
open scoped ENNReal

universe u

namespace RicciFlow.Bamler.Structure

/-- **Child (M) of (B3)**, proved for every metric flow (Bamler III, l.7385–7387). If
`d_{W_1}(f_* ν_{y,s;r}, δ_y) ≤ c` for every `y ∈ 𝒳_s`, then
`d_{W_1}(f_* ν_{x,t;r}, ν_{x,t;s}) ≤ c` for every `x ∈ 𝒳_t`. -/
theorem kernelMapMixture : KernelMapMixtureStatement.{u} := by
  intro I F r s t hrs hst f hf c hc x
  have : IsMarkovKernel ((F.kernel r s hrs).map f) := Kernel.IsMarkovKernel.map _ hf
  have hrow (y : F.Slice s) :
      wassersteinOnePrimal (((F.kernel r s hrs).map f) y).toProbabilityMeasure
        ((Kernel.id : Kernel (F.Slice s) (F.Slice s)) y).toProbabilityMeasure ≤ c := by
    have h1 : (((F.kernel r s hrs).map f) y).toProbabilityMeasure =
        (F.kernelProbability r s hrs y).map f :=
      Subtype.ext (Kernel.map_apply _ hf y)
    have h2 : ((Kernel.id : Kernel (F.Slice s) (F.Slice s)) y).toProbabilityMeasure =
        (Measure.dirac y).toProbabilityMeasure :=
      Subtype.ext (Kernel.id_apply y)
    rw [h1, h2]
    exact hc y
  have h := Kernel.wassersteinOnePrimal_comp_comp_le_of_row_bound
    ((F.kernel r s hrs).map f) Kernel.id (F.kernel s t hst) c hrow x
  have hL : (((F.kernel r s hrs).map f ∘ₖ F.kernel s t hst) x).toProbabilityMeasure =
      (F.kernelProbability r t (hrs.trans hst) x).map f := by
    apply Subtype.ext
    change ((F.kernel r s hrs).map f ∘ₖ F.kernel s t hst) x =
      Measure.map f (F.kernel r t (hrs.trans hst) x)
    rw [← Kernel.map_comp, F.kernel_comp, Kernel.map_apply _ hf]
  have hR : ((Kernel.id ∘ₖ F.kernel s t hst) x).toProbabilityMeasure =
      F.kernelProbability s t hst x := by
    apply Subtype.ext
    change (Kernel.id ∘ₖ F.kernel s t hst) x = F.kernel s t hst x
    rw [Kernel.id_comp]
  convert h using 2 <;> first | exact hL.symm | exact hR.symm

end RicciFlow.Bamler.Structure
