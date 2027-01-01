/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashLocalGaussianAdapterU
import RicciFlow.Bamler.Structure.ChartBlowupRescaledEquationAssembly
import RicciFlow.Bamler.Structure.NashRowChartDim
import RicciFlow.Bamler.Structure.NashNullAe
import RicciFlow.Bamler.Structure.NashRowPoleMass

/-! # The local Gaussian child of Theorem 15.45(c)′, over the null condition at almost every scale

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5313–5325, and the remark after the theorem (l.5261): by `Thm_SS_dimension_bound_limit` (b)
the null condition `eq_dnu_SS_0_condition` holds for almost every `r`.

`NashLocalGaussianStatement' E` (`NashLowerBound.lean`) asks, below every `δ`, for one good scale
`r` (the null condition) at which a measurable `S` carries all but `η` of `ν_{z;s}|_{ℛ_s}` and
`∫_S f_z ≥ n/2 - η`. It splits into

* the local Gaussian bound at **every** good small scale, `NashLocalGaussianEveryStatement' E`,
  which is proved: `nashLocalGaussianEvery'` from the proved chart Gaussian
  `chartKernelNashLocalU` and the proved chart dimension `nashSmoothSetChartDim'`
  (`nashLocalGaussianEvery'_of_chartKernelNashLocalU`); it does not use Theorem 15.45(c);
* the existence of good scales below every `δ`, from the null condition at almost every earlier
  time, `NashSmallScaleNullAeStatement' E` (**child**, `Thm_SS_dimension_bound_limit` (b)), by
  `exists_small_scale_of_ae`.

* `nashLocalGaussian'_of_every_nullAe`: the statement over the two.
* `nashLocalGaussian'_of_children`: the statement over the null child alone.
* `nashLocalGaussian'_of_starCover`: the statement over `NashRowStarCoverStatement' E`
  (Theorem 15.28(a) for `𝒮*`), with the proved pole mass bound `nashRowPoleMass'`
  (`nashSmallScaleNullAe'_of_children`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **The local Gaussian bound at every good small scale, proved** (Bamler III, proof of
`Thm_NN_in_limit` (c), l.5313–5325): the chart Gaussian `chartKernelNashLocalU` and the chart
dimension `nashSmoothSetChartDim'`. -/
theorem nashLocalGaussianEvery' : NashLocalGaussianEveryStatement'.{u} E :=
  nashLocalGaussianEvery'_of_chartKernelNashLocalU chartKernelNashLocalU nashSmoothSetChartDim'

/-- **The local Gaussian child over the every-scale bound and the null condition at almost every
earlier time.** The every-scale bound gives `δ₁`; the null condition and
`exists_small_scale_of_ae` give a good scale `r < min δ δ₁`. -/
theorem nashLocalGaussian'_of_every_nullAe (hG : NashLocalGaussianEveryStatement'.{u} E)
    (hnull : NashSmallScaleNullAeStatement'.{u} E) : NashLocalGaussianStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hz htop η hη δ hδ
  obtain ⟨δ₁, hδ₁, hloc⟩ := hG P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hz htop η hη
  have hT := hS.ordConnected_times none
  have hlow : ∃ s ∈ (P none).times, s < (z.time : ℝ) := by
    obtain ⟨s, hs, hst⟩ := hS.leftOpen none _ ((P none).subset z.time.2)
    exact ⟨s, hS.fullyDefined none hs, hst⟩
  obtain ⟨r, hr, hrδ, hbase, hQ⟩ := exists_small_scale_of_ae hT z.time.2 hlow
    (fun s hs => ∀ hlt : s < (z.time : ℝ),
      (P none).flow.kernel ⟨s, hs⟩ z.time (show s ≤ (z.time : ℝ) from hlt.le) z.point
        {y | (⟨⟨s, hs⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    ((hnull P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z).mono fun s h hs hlt _ => h hs hlt)
    (lt_min hδ hδ₁)
  have h0 := hQ (sub_lt_self _ (pow_pos hr 2))
  obtain ⟨S, hSm, hmass, hint⟩ :=
    hloc r hr (hrδ.trans_le (min_le_right _ _)) hbase h0
  exact ⟨r, hr, hrδ.trans_le (min_le_left _ _), hbase, h0, S, hSm, hmass, hint⟩

/-- **The local Gaussian child of Theorem 15.45(c)′ over the null condition at almost every
earlier time** (Bamler III, proof of `Thm_NN_in_limit` (c), l.5313–5325, and the remark at
l.5261). -/
theorem nashLocalGaussian'_of_children (hnull : NashSmallScaleNullAeStatement'.{u} E) :
    NashLocalGaussianStatement'.{u} E :=
  nashLocalGaussian'_of_every_nullAe nashLocalGaussianEvery' hnull

/-- **The local Gaussian child over Theorem 15.28(a) for `𝒮*`**, with the proved pole mass bound
(`nashRowPoleMass'`, `nashSmallScaleNullAe'_of_children`). -/
theorem nashLocalGaussian'_of_starCover (hcover : NashRowStarCoverStatement'.{u} E) :
    NashLocalGaussianStatement'.{u} E :=
  nashLocalGaussian'_of_children (nashSmallScaleNullAe'_of_children nashRowPoleMass' hcover)

end RicciFlow.Bamler.Structure
