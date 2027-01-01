/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrm
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # The existence child of `Lem_tdrrm`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4799, citing Bamler II
`SYNThmExistencConvSeq`. `NoncollapsedRFLimitTdrrmExistsStatement` is proved: Bamler II's
existence theorem (`exists_pointConvergesWithin_of_full_times`) gives a full sequence `x_i → x`
within `𝔉`, and its restriction along `κ` converges within `𝔉 ∘ κ`
(`PointConvergesWithin.comp_strictMono`), rewritten into the `extend` form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **`NoncollapsedRFLimitTdrrmExistsStatement`** (l.4799, Bamler II `SYNThmExistencConvSeq`):
a full converging sequence from the existence theorem, restricted along `κ`. -/
theorem noncollapsedRFLimitTdrrmExists : NoncollapsedRFLimitTdrrmExistsStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn κ hκ x
  obtain ⟨X, rfl, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hIn (some k)).nonempty) hS.hConcentrated x
  refine ⟨fun k => X (some (κ k)), ?_⟩
  have hX : (fun o : Option ℕ => X (o.map κ)) =
      extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map κ)) (X none)
        (fun k => X (some (κ k))) := by
    funext o
    cases o <;> rfl
  exact (pointConvergesWithin_congr hX ∅).mp (hconv.comp_strictMono hκ)

end RicciFlow.Bamler.Structure
