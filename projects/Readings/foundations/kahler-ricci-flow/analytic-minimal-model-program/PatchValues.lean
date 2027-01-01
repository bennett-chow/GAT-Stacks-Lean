/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CompactChartSequence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-! # Identification from convergence in measure

Only the values need to be identified in measure. The patch has
its own full-support measure. No derivative is tested against it.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Real

variable {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [MetricSpace F] [Zero F]
  {K : Set E} {f : ℕ → E → F} {g : E → F}

/-- Compactness of the values and a continuous representative of
the limit in measure suffice for uniform convergence on the patch. -/
theorem uniform_of_measure_patch (hk : IsCompact K)
    (hc : Equicontinuous (fun j (x : K) => f j x)) {S : Set F} (hs : IsCompact S)
    (bound : ∀ j, ∀ x ∈ K, f j x ∈ S) (cg : ContinuousOn g K)
    {μ : Measure K} [μ.IsOpenPosMeasure]
    (h : TendstoInMeasure μ (fun j (x : K) => f j x) atTop (fun x => g x)) :
    TendstoUniformlyOn f g atTop K := by
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  refine (UniformFun.tendsto_iff_tendstoUniformly
    (F := fun j => UniformFun.ofFun (fun x : K => f j x))
    (f := UniformFun.ofFun (fun x : K => g x))).mp (tendsto_of_subseq_tendsto fun n hn => ?_)
  obtain ⟨m, w, sm, cw, hw⟩ := patch_subsequence hk hc hs bound n
  have hnm : Tendsto (fun j => n (m j)) atTop atTop := hn.comp sm.tendsto_atTop
  obtain ⟨l, sl, hl⟩ := (h.comp hnm).exists_seq_tendsto_ae
  have eq : (fun x : K => w x) =ᵐ[μ] fun x => g x := by
    filter_upwards [hl] with x hx
    exact tendsto_nhds_unique ((hw.tendsto_at x.property).comp sl.tendsto_atTop) hx
  have same : (fun x : K => w x) = fun x : K => g x := Measure.eq_of_ae_eq eq
    (continuousOn_iff_continuous_domRestrict.mp cw) (continuousOn_iff_continuous_domRestrict.mp cg)
  refine ⟨m, UniformFun.tendsto_iff_tendstoUniformly.mpr ?_⟩
  change TendstoUniformly (fun j (x : K) => f (n (m j)) x) (fun x => g x) atTop
  rw [← same]
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hw

end Real
