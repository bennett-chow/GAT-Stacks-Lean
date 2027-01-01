/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceGreenIdentityChildren

/-! # Theorem 15.50 (v): smooth functions on the regular part are smooth on chart slices

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430. This file proves child (S), `Thm1550CutWeightChartSmoothStatement`
(`Thm1550LineSliceGreenIdentityChildren.lean`): the chart `c` restricted to its open times is a
chart of the regular-part spacetime (`toRegularPartChart`), the smoothness clause of
`IsSmoothWithGradientTimeBounds` gives a local `C^∞` extension `w` of `f ∘ c` near `(q, s)`, and
`q' ↦ w(q', s)` is `C^∞` at `q` and agrees with the slice reading near `q`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (S): smooth functions on the regular part are smooth on chart slices**
(`Thm1550CutWeightChartSmoothStatement`). -/
theorem thm1550CutWeightChartSmooth : Thm1550CutWeightChartSmoothStatement.{u} := by
  intro I F hI hIn hcompat f Cx Ct hf c s hc q
  obtain ⟨w, W, hW, hwsm, hweq⟩ := (hf c.toRegularPartChart ⟨c, rfl⟩ (q, ⟨s, hc⟩)).1
  have hAt : ContMDiffAt ((𝓡 c.toRegularPartChart.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w (q, s) :=
    hwsm.contMDiffAt hW
  have hinc : ContMDiffAt (𝓡 c.toRegularPartChart.dim) ((𝓡 c.toRegularPartChart.dim).prod 𝓘(ℝ, ℝ))
      ∞ (fun q' : c.toRegularPartChart.Carrier => (q', s)) q :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have hcomp : ContMDiffAt (𝓡 c.toRegularPartChart.dim) 𝓘(ℝ, ℝ) ∞
      (fun q' : c.toRegularPartChart.Carrier => w (q', s)) q :=
    hAt.comp_of_eq hinc rfl
  have hpre : (fun q' : c.toRegularPartChart.Carrier => (q', s)) ⁻¹' W ∈ 𝓝 q :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hW
  have hev : (fun q' : c.toRegularPartChart.Carrier =>
      elc1550CutWeight F f (c.toSpaceTime (q', ⟨s, hc.1⟩))) =ᶠ[𝓝 q] fun q' => w (q', s) := by
    filter_upwards [hpre] with q' hq'
    have h : w (q', s) = f (c.toRegularPartChart (q', ⟨s, hc⟩)) := hweq (q', ⟨s, hc⟩) hq'
    have hreg : c.toSpaceTime (q', ⟨s, hc.1⟩) ∈ F.regularPart := c.isRegularPoint _ hc.2
    rw [h, elc1550CutWeight, dite_eq_left hreg]
    rfl
  exact hcomp.congr_of_eventuallyEq hev

end RicciFlow.Bamler.Structure
