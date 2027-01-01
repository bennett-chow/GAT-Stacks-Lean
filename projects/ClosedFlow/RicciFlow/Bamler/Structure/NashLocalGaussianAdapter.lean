/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashLocalGaussianAdapterChart
import RicciFlow.Bamler.Structure.NashLocalGaussianAdapterPiece
import RicciFlow.Bamler.MetricFlow.SliceBallDimension
import RicciFlow.Bamler.MetricFlow.SmoothSetChartDim

/-! # The adapter from the generic chart Gaussian to the small-scale lower bound, primed rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5306–5325, with Bamler II, Lemma 9.23 (`Lem_smooth_conv_local`) for the dimension.

* `NashSmoothSetChartDimStatement' E` (**child**, Lemma 9.23): in the primed setting, every
  point of `ℛ*` below a later limit time lies on a regular chart of the limit of dimension
  `dim E`. `nashSmoothSetChartDim'_of_rowChartDim` derives it from the dimension of the rows'
  regular charts by Lane C's `exists_regularChart_dim_eq_of_mem_smoothSet`.
* `nashLocalGaussianEvery'_of_chartKernelNashLocal`: `NashLocalGaussianEveryStatement' E`
  (`NashLocalGaussianAdapterPiece.lean`) from Lane C's `ChartKernelNashLocalStatement` and the
  child. At a regular point `z = φ_t(p)` the chart interval is a neighbourhood of `t` (the limit
  times are an interval with earlier and later times); `chart_nashLocal_every` gives `S`; the
  null condition makes the chart `dim E`-dimensional, because `ν_{z;s}` gives positive mass to
  chart points (`chart_kernel_image_pos`), so one of them lies in `ℛ*`, and two regular charts
  through one point have the same dimension (`RegularChart.dim_eq_of_toSpaceTime_eq_of_mem`).
* `nashSmallScaleLowerBound'_of_chartKernelNashLocal`: the frozen
  `NashSmallScaleLowerBoundStatement' E` over the two.

Universe: Lane C's chart statement quantifies over manifolds in `Type`, and the chart carrier of a
flow in `MetricFlow.{u}` lies in `Type u`, so the adapter is stated for `u = 0`.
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

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Child: points of `ℛ*` lie on `dim E`-dimensional charts of the limit, primed rows**
(Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Lemma 9.23 `Lem_smooth_conv_local`, l.5465, and
the local diffeomorphisms of Theorem 9.31 (journal 9.21)). In the setting of
`NashSmallScaleLowerBoundStatement' E`, every point `x ∈ ℛ*` of the limit below a later limit
time is `ψ_t(b)` for a regular chart `ψ` of the limit with `dim ψ = dim E`.

*Why true.* Lemma 9.23 gives a chart of the limit through `x` that is diffeomorphic to an open
subset of a row manifold `M_k`, which is modelled on `E`. In the repository this is Lane C's
`exists_regularChart_dim_eq_of_mem_smoothSet`, given that every regular chart of a row has
dimension `dim E` (`nashSmoothSetChartDim'_of_rowChartDim`); the rows are support pairs of
conjugate heat kernels of Ricci flows on `M_k`, and the identity chart of the Ricci flow is
`dim E`-dimensional. -/
def NashSmoothSetChartDimStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ _ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    ∀ x : (P none).flow.SpaceTime,
      x ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
      (∃ s ∈ I none, (x.time : ℝ) < s) →
      ∃ (ψ : (P none).flow.RegularChart) (b : ψ.Carrier) (ht : (x.time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (b, ⟨_, ht⟩) = x ∧ ψ.dim = Module.finrank ℝ E

variable {E}

/-- The dimension child from the dimension of the rows' regular charts (Lane C's
`exists_regularChart_dim_eq_of_mem_smoothSet`). -/
theorem nashSmoothSetChartDim'_of_rowChartDim
    (hrow : ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) (τ₀ Y₀ : ℝ),
      (∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k))) →
      ∀ (k : ℕ) (c : (P (some k)).flow.RegularChart), c.Carrier × c.times →
        c.dim = Module.finrank ℝ E) :
    NashSmoothSetChartDimStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ _ ρ x hx hlt
  exact exists_regularChart_dim_eq_of_mem_smoothSet hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' (hrow P τ₀ Y₀ ρ) x hx hlt

/-- **The every-scale local Gaussian bound from the generic chart Gaussian** (Bamler III, proof
of `Thm_NN_in_limit` (c), l.5313–5325), over the dimension child. -/
theorem nashLocalGaussianEvery'_of_chartKernelNashLocal (hK : ChartKernelNashLocalStatement)
    (hdim : NashSmoothSetChartDimStatement'.{0} E) :
    NashLocalGaussianEveryStatement'.{0} E := by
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
    chart_kernel_image_pos hord hleft (hS.hConcentrated none) hai φ p t hφ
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
      chart_nashLocal_every hK hord hleft (hS.hConcentrated none) hai φ hm p t hφ η hη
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
`NashSmallScaleLowerBoundStatement' E` over Lane C's `ChartKernelNashLocalStatement` and the
dimension child. -/
theorem nashSmallScaleLowerBound'_of_chartKernelNashLocal (hK : ChartKernelNashLocalStatement)
    (hdim : NashSmoothSetChartDimStatement'.{0} E) :
    NashSmallScaleLowerBoundStatement'.{0} E :=
  nashSmallScaleLowerBound'_of_every (nashLocalGaussianEvery'_of_chartKernelNashLocal hK hdim)

end RicciFlow.Bamler.Structure
