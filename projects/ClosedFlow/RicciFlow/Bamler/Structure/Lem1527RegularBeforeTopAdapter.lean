/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BoxesTwoSixteenEighteenSweep
import RicciFlow.Bamler.Structure.Thm1560RegularBeforePoleProof

/-! # The pole child of Lemma 15.27 over the dimension of the regular part (J119)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the smoothing step of the proof of
Lemma 15.27(b) (`Lem_eta_r_on_RR`, l.4952–4980), in the setting of Subsection 15.1
(`subsec_setup_limit`, l.4471–4495); `Cor_RRstar_RR` (l.5264).

`Lem1527RegularBeforeTopStatement n` (`Lem1527CutoffSmoothingWrapper.lean`) is **not** a direct
adapter of the proved `thm1560RegularBeforePole_closed` (`Thm1560RegularStarDischarged.lean`):

* `Thm1560RegularBeforePoleStatement E` concerns an `𝔽`-limit `R` over `(-∞, 0]` of *limit rows*
  `Z : ℕ → LimitRow E Y` with tolerances tending to `0` (`IsLimitRowSlabLimit`: slabs
  `[shiftStart, 0]` translated to the pole time `0`, entropy at scale `1`, compactness bounds on
  every `J ⊆ (-∞, 0]`, complete separable correspondence spaces). Its dimension step uses
  `ℛ ⊆ ℛ*` for that row setting (`limitRowRegularStar`) and `limitRowStarDim`.
* `Lem1527RegularBeforeTopStatement n` concerns an arbitrary `𝔽`-limit `Pinf` of compact
  `n`-dimensional flows on domains `D k` with greatest time `T`, entropy bound at scale `τ₀`,
  `Pinf.times` an arbitrary left-open order-connected set with greatest element `T`, and the
  convergence `C1` along an arbitrary subsequence `ρ`. No `LimitRow`s, no tolerances, no
  `(-∞, 0]` time domain, no compactness bounds.

The shared step, that a regular chart through a point of the singleton slice at the top time
has dimension `0` (`dim_eq_zero_of_subsingleton_chartedSpace`), is setting-free and is used here.
The remaining step, that a regular chart of `Pinf` with a point at a time `< T` has dimension
`n` (Bamler II, Theorem 9.21 and Lemma 9.23 on `ℛ*`; Bamler III, `Cor_RRstar_RR`, `ℛ = ℛ*`), is
frozen as the child `Lem1527RegularChartDimStatement n`.

* `lem1527RegularBeforeTop_of_chartDim` proves the pole child over it.
* `bamStruct_thm_2_16'_of_sweep'` is `bamStruct_thm_2_16'_of_sweep` with the binder `hpole`
  replaced by the child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v

namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

open Classical in
/-- **Child: the regular part of the limit is `n`-dimensional before the top time**
(Bamler III, Subsection 15.1, l.4471–4561, and `Cor_RRstar_RR`, l.5264; Bamler II,
Theorem 9.21 and Lemma 9.23). In the setting of `Lem1527RegularBeforeTopStatement` (same
binders), every regular chart of `Pinf.flow` with a point at a chart time `< T` has dimension `n`.

*Why true.* This is Bamler's setting `subsec_setup_limit` (compact `n`-dimensional flows,
`𝒩_{x_i,T}(τ₀) ≥ -Y`, a future continuous `H_n`-concentrated limit of full support with a
singleton final slice). By `Cor_RRstar_RR` (at `Δ = 1`, where the working assumption holds,
`canonicalSplittingRegularity_one`), `ℛ = ℛ*` before `T`; at a point of `ℛ*` with a later
limit time, Lemma 9.23 gives a chart of the limit that is locally diffeomorphic to the
`n`-dimensional rows (`exists_regularChart_dim_eq_of_mem_smoothSet`, with the `Setting` of the
source-cover atlas), and two regular charts through one point at a common chart time have the
same dimension (`RegularChart.dim_eq_of_toSpaceTime_eq_of_mem`). Related nodes in other
packagings: `NoncollapsedRegularDimensionStatement`,
`NoncollapsedRFLimitRegularDimensionAtStatement`. `RegularChart.dim` is a free field, so this is a
genuine input. -/
def Lem1527RegularChartDimStatement (n : ℕ) [NeZero n] : Prop :=
  ∀
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow)
    (_hfuture : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsFutureContinuous)
    (_hiInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.OrdConnected)
    (_hleftInf : ∀ t ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, ∃ s ∈
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, s < t)
    (_hHInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (_hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (_hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (_hτ₀ : 0 < τ₀)
    (_hpoint : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).HasSingletonSlice T)
    (_hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (_hincl : ∀ a b, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times → ∀ᶠ k in
      atTop, Icc a b ⊆ (D k).carrier)
    (_pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
      k)
    (_hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)) ,
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf)
        | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow
        | some k => F k
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      ∀ ρ : ℕ → ℕ, StrictMono ρ →
        let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
        let Cρ := reindexOriginalSources Pinf F μ ρ C
        let domainsρ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (ρ k)).carrier)
        let Pρ : ∀ o, MetricFlowPair.{u} (domainsρ o) := fun o => match o with
          | none => Pinf | some k => sources (ρ k)
        ∀ C1 : Correspondence.{u, v} (fun o => (Pρ o).flow) Iinf,
          HEq C1 (Cρ.restrictSourceSupport (fun k => μ (ρ k))) → C1.times = Cρ.times →
          MetricFlowPair.ConvergesWithinOnCompacts Pρ C1 ∅ →
          ∀ (_hI : ∀ o, (Pρ o).times.OrdConnected)
            (_hIn : ∀ o, (Pρ o).times.Nontrivial) (_hcompat : RegularPartsCompatible Pρ),
          ∀ (c : Pinf.flow.RegularChart) (q : c.Carrier × c.times), ((q.2 : ℝ)) < T →
            c.dim = n

/-- **The pole child of Lemma 15.27(b)** (`Lem1527RegularBeforeTopStatement`), over the
dimension child `Lem1527RegularChartDimStatement`. A regular point `x` at the top time `T` lies
on a chart `c` whose times are a neighbourhood of `T` in `Pinf.times`. The slice at `T` is a
point and the chart slice map at `T` is injective, so `c.Carrier` is a nonempty subsingleton and
`c.dim = 0`. The times of `Pinf` are order-connected and left-open, so `c` has a time `s < T`,
and the child gives `c.dim = n ≠ 0`. -/
theorem lem1527RegularBeforeTop_of_chartDim {n : ℕ} [NeZero n]
    (hdim : Lem1527RegularChartDimStatement.{u, v} n) :
    Lem1527RegularBeforeTopStatement.{u, v} n := by
  intro M _ _ _ _ _ _ Iinf FInf νInf hfuture hiInf hleftInf hHInf D S hi hreg hleft hf K hK
    T τ₀ Y hTInf hT hτ₀ hpoint hanchor hincl pInf p hN F μ sources domains P full C hconv ρ hρ
    Pinf Cρ domainsρ Pρ C1 hC1 hC1t hconv1 hI hIn hcompat x
  by_contra hxT
  push Not at hxT
  have hxle : ((x : Pinf.flow.SpaceTime).time : ℝ) ≤ T := hTInf.2 (x : Pinf.flow.SpaceTime).time.2
  have hxt : ((x : Pinf.flow.SpaceTime).time : ℝ) = T := le_antisymm hxle hxT
  obtain ⟨c, hnhd, ⟨⟨y₀, t₀⟩, hy₀⟩⟩ := x.2
  have htt : ((t₀ : ℝ)) = T :=
    (congrArg (fun z : Pinf.flow.SpaceTime => (z.time : ℝ)) hy₀).trans hxt
  -- the chart has dimension `0`
  obtain ⟨hT0, hsing⟩ := hpoint
  have heq : (⟨(t₀ : ℝ), c.times_subset t₀.2⟩ : Pinf.times) = ⟨T, hT0⟩ := Subtype.ext htt
  have : Subsingleton (Pinf.flow.Slice ⟨(t₀ : ℝ), c.times_subset t₀.2⟩) := by
    rw [heq]
    exact hsing
  have : Subsingleton c.Carrier := (c.injective_slice t₀).subsingleton
  have hd0 : c.dim = 0 := dim_eq_zero_of_subsingleton_chartedSpace (N := c.Carrier) y₀
  -- a chart time `s < T`
  have hnhd' : c.times ∈ 𝓝[Pinf.times] T := by
    rw [← hxt]
    exact hnhd
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhd'
  obtain ⟨s₀, hs₀, hs₀T⟩ := hleftInf T hTInf.1
  set s : ℝ := max s₀ (T - ε / 2) with hsdef
  have hsT : s < T := max_lt hs₀T (by linarith)
  have hsmem : s ∈ Pinf.times :=
    hiInf.out hs₀ hTInf.1 ⟨le_max_left _ _, hsT.le⟩
  have hsball : s ∈ Metric.ball T ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor
    · linarith
    · linarith [le_max_right s₀ (T - ε / 2)]
  have hsc : s ∈ c.times := hball ⟨hsball, hsmem⟩
  have hcn := hdim FInf νInf hfuture hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀
    ⟨hT0, hsing⟩ hanchor hincl pInf p hN C hconv ρ hρ C1 hC1 hC1t hconv1 hI hIn hcompat c
    (y₀, ⟨s, hsc⟩) hsT
  rw [hd0] at hcn
  exact NeZero.ne n hcn.symm

/-- **ConeALE box #1′, `bamStruct_thm_2_16_Statement'`, with `hpole` over the dimension child.**
`bamStruct_thm_2_16'_of_sweep` (J105) with the binder `hpole`
(`Lem1527RegularBeforeTopStatement`) replaced by `hchartDim`
(`Lem1527RegularChartDimStatement`), through `lem1527RegularBeforeTop_of_chartDim`; all other
binders unchanged. -/
theorem bamStruct_thm_2_16'_of_sweep'
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hvol : ∀ (n : ℕ) [NeZero n], Lem159bSmallSliceVolumeStatement.{0, 0} n)
    (hchartDim : ∀ (n : ℕ) [NeZero n], Lem1527RegularChartDimStatement.{0, 0} n)
    (hEnergy : ∀ (n : ℕ) [NeZero n], RowBridgeRicciEnergyStatement n)
    (hFinBridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n)
    (h1560S : ∀ n : ℕ, Thm1560StaticChartStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560X : ∀ n : ℕ, Thm1560CompletionStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hG : Box216BridgeGlobalChartStatement) (hM : Box216BridgeStaticModelStatement)
    (hR : Box216BridgeRegularStarStatement)
    (hFinStar : Box216FiniteStarStatement)
    (h222' : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement')
    (h229b : Box216VolumeBoundsStatement)
    (h229d : Box216ProductTopologyStatement) (hMink : Box216MinkowskiStatement)
    (hRem : ∀ (n : ℕ) [NeZero n], Box216RemovableHeatStatement n)
    (hExt : Box216RegularExtensionStatement) (h246 : Box216Thm246Statement) :
    BamStructBoxes.bamStruct_thm_2_16_Statement' :=
  bamStruct_thm_2_16'_of_sweep hA hDevWA hstar hvol
    (fun n _ => lem1527RegularBeforeTop_of_chartDim (hchartDim n)) hEnergy hFinBridge h1560S
    h1560X hG hM hR hFinStar h222' h229b h229d hMink hRem hExt h246

end RicciFlow.Bamler.Structure
