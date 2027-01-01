/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftTdrrm
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmUnique

/-! # The endpoint `T` does not change the truncated row radius

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_tdrrm` (l.4741–4748) at a limit
time `T`. `noncollapsedRFLimitOpenTruncRadius` proves `NoncollapsedRFLimitOpenTruncRadiusStatement`:
for `t < T` with `T` interior to the row lifespan, the radius on `(-T_m, T)` equals the radius on
`(-T_m, T]`. The two admissibility conditions agree for every `r`: at `s = T` the bound follows
from the bound on `(max t (-T_m), T)` by continuity of `s ↦ |Rm|_{g_s}(y)` at `T`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

/-- **The endpoint `T` does not change the radius.** For `T` in the row lifespan and `t < T`,
the radius on `(-T_m, T)` equals the radius on `(-T_m, T]`. -/
theorem noncollapsedRFLimitOpenTruncRadius : NoncollapsedRFLimitOpenTruncRadiusStatement := by
  intro n _ Y₀ τ₀ Tinf L m T hT x t htT
  have hcont := (L.rowSolution_isSolutionOn m).continuousOn_riemannNorm_time
  unfold NoncollapsedRFLimit.openTruncRadius NoncollapsedRFLimit.truncRadius
    parabolicBoundRadius
  refine iSup_congr fun r => iSup_congr_Prop ?_ fun _ => rfl
  constructor
  · intro h
    refine ⟨h.1, fun s hs hst y hy => ?_⟩
    rcases (mem_Iic.1 hs.2).lt_or_eq with hlt | rfl
    · exact h.2 s ⟨hs.1, hlt⟩ hst y hy
    · have hc := ((hcont y).continuousAt
        ((isOpen_limitTimes _).mem_nhds hs.1)).continuousWithinAt (s := Iio s)
      refine le_of_tendsto hc ?_
      have hev : ∀ᶠ u in 𝓝[<] s, u ∈ limitTimes (L.toSmoothSeq.T m) ∧ t < u :=
        nhdsWithin_le_nhds (Filter.Eventually.and ((isOpen_limitTimes _).mem_nhds hs.1)
          (Ioi_mem_nhds htT))
      filter_upwards [hev, self_mem_nhdsWithin] with u hu hus
      refine h.2 u ⟨hu.1, hus⟩ ?_ y hy
      have h1 : |u - t| = u - t := abs_of_pos (sub_pos.2 hu.2)
      have h2 : s - t ≤ |s - t| := le_abs_self _
      have h3 : u < s := hus
      rw [h1]
      linarith
  · intro h
    exact ⟨h.1, fun s hs hst y hy => h.2 s ⟨hs.1, mem_Iic.2 (le_of_lt hs.2)⟩ hst y hy⟩

end RicciFlow.Bamler.Structure
