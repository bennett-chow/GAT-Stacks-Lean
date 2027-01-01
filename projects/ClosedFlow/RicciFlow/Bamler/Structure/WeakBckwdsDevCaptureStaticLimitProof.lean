/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabCaptureStatic
import RicciFlow.Bamler.Structure.WeakBckwdsDevSurvivalFloorExit

/-! # The static child contains the first-exit floor

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199, and `Thm_limit_from_almost_cone`, case `k = n - Δ`, lines 5800–5838.

`weakBckwdsDevSurvivalFloorExit_of_staticLimit` shows that the static child
`WeakBckwdsDevCaptureStaticLimitStatement` implies the first-exit floor
`WeakBckwdsDevSurvivalFloorExitStatement` (3b-2a-S-F-X): a regular chart through `x` whose times
contain `(-3, 0)` carries the worldline of `x` to every `T ∈ (t(x), 0)`, so no first exit time
`T < 0` exists and the first-exit floor holds vacuously.

So the times clause of the static child is at least as strong as the survival-floor reduction
of 3b-2. In the paper the forward completeness of `∂_𝔱`-trajectories is the step at lines
5832–5835 (a finite exit time `t* < 0` forces `f_∞ → ∞` by `Lem_tdrrm` (g), contradicting
`∂_𝔱 q_∞ = 0`, `∂_𝔱 y^∞_j = 0`), which uses the bound `r̃_Rm ≥ c(Y) √q_∞` of the Claim at
line 5803 and hence the codimension-two `ε`-regularity `Prop_eps_reg_codim_2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The static child implies the first-exit floor.** Let `x` be regular with
`t(x) ∈ [-2, -1]` and `t(x) < T < 0`. The static chart `c` through `x` has times containing
`(-3, 0)`, a neighbourhood of `T` in `Iic 0`, so `T` is a relatively open time of `c`, and the
chart worldline of `x` survives until `T` (`RicciFlowSpacetime.survivesTo_chart`). Hence the
hypothesis `T ∉ I'_x` of the first-exit floor never holds. -/
theorem weakBckwdsDevSurvivalFloorExit_of_staticLimit
    (hst : WeakBckwdsDevCaptureStaticLimitStatement.{u} E) :
    WeakBckwdsDevSurvivalFloorExitStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat x hxt T
    hxT hT0 _ hTn
  exfalso
  obtain ⟨c, q, hy, hwin, -, hyeq⟩ := hst n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M
    hlt hS (x : R.flow.SpaceTime) x.2 ⟨by linarith [hxt.1], by linarith [hxt.2]⟩
  have hTwin : T ∈ Ioo (-3 : ℝ) 0 := ⟨by linarith [hxt.1], hT0⟩
  have h₁ : T ∈ c.openTimes :=
    ⟨hwin hTwin, mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hTwin.1 hTwin.2)
      hwin)⟩
  have h₂ : (((x : R.flow.SpaceTime).time : ℝ)) ∈ c.openTimes :=
    c.mem_openTimes_of_isRegularPoint (q, ⟨_, hy⟩) (by rw [← hyeq]; exact x.2)
  have hseg : uIcc (((x : R.flow.SpaceTime).time : ℝ)) T ⊆ c.openTimes :=
    c.ordConnected_openTimes.uIcc_subset h₂ h₁
  have hs := RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_chart
    (𝓢 := R.flow.regularPartSpacetime hI hIn hcompat) ⟨c, rfl⟩ q h₂ h₁ hseg
  have hx' : c.toRegularPartChart (q, ⟨_, h₂⟩) = x := Subtype.ext hyeq.symm
  rw [hx'] at hs
  exact hTn hs.mem_survivalTimes

end RicciFlow.Bamler.Structure
