/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528StarCoverPole
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof

/-! # `r̃_Rm = 0` off the smooth set of the window

Bamler III, arXiv:2009.03243v2, Lemma 15.16(b) (`Lem_tdrrm`) and Claim 15.17(a)
(`Cl_rrm_conv_pt`, l.4782), direction (i): at a window time, a point whose window point is not
in `ℛ*` of the window correspondence has `r̃_Rm = 0`, for every window radius `r̃_Rm`.

Proof (`limitRowWindowStarRadiusZero`): take row points `xᵢ → z` within the window
correspondence (`exists_pointConvergesWithin_of_full_times`). If `r̃(z) > 0`, the curvature
radii `r_Rm(xᵢ)` tend to `r̃(z)`, so their `liminf` is positive; the proved chart realization
(`limitRowWindowChartRealization`, Bamler II Theorem 9.31 on the window) gives the bounds of
Definition 9.20, and `isSmoothAt_of_eventually_chart_bounds` puts the window point in `ℛ*`.
-/

noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal NNReal Topology

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`r̃_Rm = 0` off the smooth set of the window** (`LimitRowWindowStarRadiusZeroStatement`;
Lemma 15.16(b), Claim 15.17(a)). A positive radius gives a positive `liminf` of the row
curvature radii along a window sequence converging to `z`, hence, by the chart realization,
the window point of `z` in `ℛ*`. -/
theorem limitRowWindowStarRadiusZero : LimitRowWindowStarRadiusZeroStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hIn rad hrad z hzt hns
  by_contra h0
  obtain ⟨W, hW, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hIn (some k)).nonempty) hS.hConcentrated
    (limitRowWindowPoint Z φ R M a z.time.2 hzt z.point)
  have hpos : 0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPoint Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time)) atTop := by
    rw [(hrad z hzt W hW hconv).liminf_eq]
    exact pos_iff_ne_zero.2 h0
  obtain ⟨r, α, hr, hα, hc⟩ :=
    limitRowWindowChartRealization Y Z hlim φ R C hZ a M hS W hconv hpos
  have hsm : W none ∈ smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
      hS.ordConnected_times hIn hS.regularPartsCompatible' :=
    isSmoothAt_of_eventually_chart_bounds W hconv (limitRowWindow_htop (W none)) hr hα hc
  rw [hW] at hsm
  exact hns hsm

end RicciFlow.Bamler.Structure
