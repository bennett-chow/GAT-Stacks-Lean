/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashLocalGaussianAdapter
import RicciFlow.Bamler.Structure.NashLocalGaussianAdapterChartU

/-! # The adapter from the generic chart Gaussian to the small-scale lower bound, universe-general

Universe-general copies (add-only) of `nashLocalGaussianEvery'_of_chartKernelNashLocal` and
`nashSmallScaleLowerBound'_of_chartKernelNashLocal` (`NashLocalGaussianAdapter.lean`): for rows
and limit in `MetricFlowPair.{u}`, over Lane C's `ChartKernelNashLocalStatementU.{u}` and the
dimension child `NashSmoothSetChartDimStatement'.{u} E`. Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c), l.5306–5325. The proofs are verbatim, with
the chart lemmas of `NashLocalGaussianAdapterChartU.lean`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **The every-scale local Gaussian bound from the generic chart Gaussian** (Bamler III, proof
of `Thm_NN_in_limit` (c), l.5313–5325), over the dimension child. -/
theorem nashLocalGaussianEvery'_of_chartKernelNashLocalU (hK : ChartKernelNashLocalStatementU.{u})
    (hdim : NashSmoothSetChartDimStatement'.{u} E) :
    NashLocalGaussianEveryStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ _ z hz htop η hη
  obtain ⟨hord, hleft⟩ := hS.ordConnected_leftOpen_times none
  have heq : (P none).times = I none := (P none).subset.antisymm (hS.fullyDefined none)
  have hai := hS.isAlmostAlwaysIntrinsic none
  obtain ⟨b, hb, hzb⟩ := htop
  have hnhds : (P none).times ∈ 𝓝 (z.time : ℝ) := by
    obtain ⟨a, ha, haz⟩ := hleft _ z.time.2
    have hb' : b ∈ (P none).times := by rw [heq]; exact hb
    exact mem_of_superset (Ioo_mem_nhds haz hzb) (Ioo_subset_Icc_self.trans (hord.out ha hb'))
  obtain ⟨φ, hφ, ⟨p, t⟩, rfl⟩ := hz
  rw [nhdsWithin_eq_nhds.2 hnhds] at hφ
  obtain ⟨δ₁, hδ₁, hpos⟩ :=
    chart_kernel_image_posU hord hleft (hS.hConcentrated none) hai φ p t hφ
  have hdimr : ∀ r : ℝ, 0 < r → r < δ₁ →
      ∀ hbase : ((φ.toSpaceTime (p, t)).time : ℝ) - r ^ 2 ∈ (P none).times,
      (P none).flow.kernel ⟨_, hbase⟩ (φ.toSpaceTime (p, t)).time
          (show ((φ.toSpaceTime (p, t)).time : ℝ) - r ^ 2 ≤ (φ.toSpaceTime (p, t)).time from
            sub_le_self _ (sq_nonneg r)) (φ.toSpaceTime (p, t)).point
          {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      φ.dim = Module.finrank ℝ E := by
    intro r hr hrδ hbase hnull
    obtain ⟨S, hSc, hSpos⟩ := hpos r hr hrδ hbase
    have hex : ∃ y ∈ S, (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∈
        smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' := by
      by_contra hno
      refine hSpos.ne' (measure_mono_null (fun y hy => ?_) hnull)
      exact fun hy' => hno ⟨y, hy, hy'⟩
    obtain ⟨y, hyS, hy⟩ := hex
    obtain ⟨a, hsφ, ha⟩ := hSc y hyS
    have hlt : ∃ s ∈ I none,
        (((⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime)).time : ℝ) < s :=
      ⟨b, hb, by
        change ((t : ℝ) - r ^ 2) < b
        have h1 : ((φ.toSpaceTime (p, t)).time : ℝ) = t := rfl
        have h2 := pow_pos hr 2
        linarith⟩
    obtain ⟨ψ, c, hc, hψ, hψd⟩ := hdim P C W hS hIn τ₀ Y₀ hτ₀ ρ _ hy hlt
    rw [← hψd]
    exact RegularChart.dim_eq_of_toSpaceTime_eq_of_mem φ ψ hsφ hc (ha.trans hψ.symm)
  by_cases hm : 0 < φ.dim
  · obtain ⟨δ₂, hδ₂, hloc⟩ :=
      chart_nashLocal_everyU hK hord hleft (hS.hConcentrated none) hai φ hm p t hφ η hη
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hrδ hbase hnull => ?_⟩
    have hd := hdimr r hr (hrδ.trans_le (min_le_left _ _)) hbase hnull
    obtain ⟨S, hSm, hSR, -, hSc, hSi⟩ := hloc r hr (hrδ.trans_le (min_le_right _ _)) hbase
    refine ⟨S, hSm, ?_, ?_⟩
    · have hle : nashBaseMeasure (P none).flow (φ.toSpaceTime (p, t)) (r ^ 2)
          ⟨pow_pos hr 2, hbase⟩ Sᶜ ≤ ENNReal.ofReal η :=
        (Measure.restrict_apply_le _ _).trans hSc
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hη.le hle
    · have hres : (nashBaseMeasure (P none).flow (φ.toSpaceTime (p, t)) (r ^ 2)
          ⟨pow_pos hr 2, hbase⟩).restrict S =
          ((P none).flow.kernel ⟨_, hbase⟩ (φ.toSpaceTime (p, t)).time
            (sub_le_self _ (pow_pos hr 2).le) (φ.toSpaceTime (p, t)).point).restrict S := by
        unfold nashBaseMeasure
        exact (Measure.restrict_restrict hSm).trans (congrArg _ (inter_eq_left.2 hSR))
      unfold nashIntegrand
      rw [← hd]
      refine hSi.trans_eq ?_
      rw [hres]
      rfl
  · refine ⟨δ₁, hδ₁, fun r hr hrδ hbase hnull => ?_⟩
    have hd := hdimr r hr hrδ hbase hnull
    have hpos' := Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
    rw [← hd] at hpos'
    exact absurd hpos' hm

/-- **Theorem 15.45(c)′, lower half, from the generic chart Gaussian** (Bamler III
`Thm_NN_in_limit` (c), l.5256, proof l.5306–5325): the frozen
`NashSmallScaleLowerBoundStatement' E` over Lane C's `ChartKernelNashLocalStatementU` and the
dimension child. -/
theorem nashSmallScaleLowerBound'_of_chartKernelNashLocalU (hK : ChartKernelNashLocalStatementU.{u})
    (hdim : NashSmoothSetChartDimStatement'.{u} E) :
    NashSmallScaleLowerBoundStatement'.{u} E :=
  nashSmallScaleLowerBound'_of_every (nashLocalGaussianEvery'_of_chartKernelNashLocalU hK hdim)

end RicciFlow.Bamler.Structure
