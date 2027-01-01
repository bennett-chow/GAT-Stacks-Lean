/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Lem1527RegularBeforeTopAdapter
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusSourceCoverAtlas
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularity
import RicciFlow.Bamler.Structure.NashRowChartDimPiece
import RicciFlow.Bamler.Structure.LimitRowChartTimesNontrivialProof
import RicciFlow.Bamler.Structure.CentredLimitBaseChangeRicciChildren
import RicciFlow.Bamler.MetricFlow.SmoothSetChartDim
import RicciFlow.Bamler.MetricFlow.ParabolicTopology

/-! # The dimension child of the pole of Lemma 15.27 over `ℛ ⊆ ℛ*` (J128)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the setting `subsec_setup_limit`
(l.4471–4495), `Cor_RRstar_RR` (l.5264), and Bamler II, Theorem 9.21 / Lemma 9.23.

`Lem1527RegularChartDimStatement n` (`Lem1527RegularBeforeTopAdapter.lean`, J119) says that in
the setting of the pole child of Lemma 15.27 every regular chart of the limit with a point at a
time `< T` has dimension `n`. This file proves it over one child,
`Lem1527RegularStarStatement n`: in the same setting (same binders), every regular point of the
limit at a time `< T` is a point of smooth convergence, `ℛ ⊆ ℛ*` below `T` (`Cor_RRstar_RR`).

## Proof of `lem1527RegularChartDim_of_regularStar`

* **An interior chart time.** The limit flow is `H_n`-concentrated and its times are
  order-connected and left-open, so a regular chart `c` with a point at a time `s` has an
  earlier chart time `t < s` (`RegularChart.exists_lt_time_of_isHConcentrated_of_acc`, the
  argument of `RegularChart.exists_ne_time_of_isHConcentrated` with the base of the parabolic
  ball taken inside the times). The chart point at `s' = (t + s)/2` is a regular point
  (`regularChart_toSpaceTime_mem_regularPart_of_interior`) before `T`.
* **The atlas.** `canonicalSplittingRegularity_one` (`Δ = 1`) gives, through
  `exists_canonical_original_radius_source_cover_atlas`, a subsequence `ρ'`, a correspondence
  `C1'` satisfying the binders of the child, and convergence charts `Q a` (Theorem 9.21, atlas
  form) whose limit charts cover `ℛ*(C1') ∩ {t < T}`.
* **The child** puts the regular point in `ℛ*(C1')`, so it lies on some `(Q a).lim`. For large
  `k` the map `(Q a).toCarrier k` is a local diffeomorphism into a regular chart of the `k`-th
  row (`IsLocalDiffeomorph.dim_eq_of_euclidean`), and every regular chart of a row with a point
  has dimension `n` (`originalSource_regularChart_dim_eq`, through
  `NashSupportRow'.regularChart_dim_eq`). Two regular charts through one point have the same
  dimension (`RegularChart.dim_eq_of_toSpaceTime_eq_of_mem`).

`bamStruct_thm_2_16'_of_sweep''` is `bamStruct_thm_2_16'_of_sweep'` with `hchartDim` replaced
by the child.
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

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

open _root_.Bamler.MetricFlow in
/-- **A regular chart of a concentrated flow has an earlier chart time.** In an
`H`-concentrated metric flow over an order-connected `I`, a regular chart with a point at a
chart time `s` that is a left-accumulation time of `I` has a chart time `t < s`. The argument of
`RegularChart.exists_ne_time_of_isHConcentrated`, with the parabolic ball chosen with its base
in `I` (`mem_nhds_iff_exists_parabolicBall`). -/
theorem RegularChart.exists_lt_time_of_isHConcentrated_of_acc {I : Set ℝ}
    {F : MetricFlow.{u} I} {H : ℝ≥0} (hF : F.IsHConcentrated H) (hIo : I.OrdConnected)
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ c.times) (hacc : IsLeftAccumulationTime I s)
    (q : c.Carrier) : ∃ t ∈ c.times, t < s := by
  set x : F.SpaceTime := c.toSpaceTime (q, ⟨s, hs⟩)
  have hx : (x.time : ℝ) = s := rfl
  obtain ⟨r, hr, hb, hball⟩ := (F.mem_nhds_iff_exists_parabolicBall x hacc _).1
    (c.isOpen_range_toSpaceTime.mem_nhds ⟨(q, ⟨s, hs⟩), rfl⟩)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set δ : ℝ := (r : ℝ) ^ 2 / ((H : ℝ) + 1) with hδdef
  have hH : (0 : ℝ) ≤ H := H.2
  have hδ : 0 < δ := by positivity
  have hδr : δ ≤ (r : ℝ) ^ 2 := div_le_self (sq_nonneg _) (by linarith)
  have hHδ : (H : ℝ) * δ < (r : ℝ) ^ 2 := by
    rw [hδdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hr']
  have hr2 : ((r ^ 2 : ℝ≥0) : ℝ) = (r : ℝ) ^ 2 := NNReal.coe_pow r 2
  have hτI : s - δ ∈ I := hIo.out hb (c.times_subset hs) ⟨by rw [hx, hr2]; linarith,
    by linarith⟩
  let τ : I := ⟨s - δ, hτI⟩
  let b : I := ⟨(x.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩
  have hbτ : b ≤ τ := by
    change (x.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ s - δ
    rw [hx, hr2]
    linarith
  have hτx : τ ≤ x.time := by
    change s - δ ≤ (x.time : ℝ)
    rw [hx]
    linarith
  obtain ⟨z, hz⟩ := F.exists_isHCenter hF τ x.time hτx x.point
  have hy : (⟨τ, z⟩ : F.SpaceTime) ∈ F.parabolicBall x r hb := by
    refine ⟨hbτ, ?_, ?_⟩
    · change s - δ ≤ (x.time : ℝ) + (r ^ 2 : ℝ≥0)
      rw [hx, hr2]
      nlinarith
    · refine (F.wassersteinOnePrimal_kernel_mono_of_terminal_times b τ x.time τ hbτ hτx le_rfl
        x.point z).trans_lt ?_
      rw [kernelProbability_self_u, wassersteinOnePrimal_comm]
      refine (F.wassersteinOnePrimal_le_of_isHCenter τ x.time hτx hz).trans_lt ?_
      have htime : (x.time : ℝ) - (τ : ℝ) = δ := by
        change (x.time : ℝ) - (s - δ) = δ
        rw [hx]
        ring
      rw [htime, ENNReal.ofReal_lt_iff_lt_toReal (Real.sqrt_nonneg _) ENNReal.coe_ne_top,
        ENNReal.coe_toReal]
      rw [Real.sqrt_lt' hr']
      exact hHδ
  obtain ⟨⟨q', t'⟩, hyq⟩ := hball hy
  refine ⟨t', t'.2, ?_⟩
  have ht' : (t' : ℝ) = s - δ := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hyq
  rw [ht']
  linarith

/-- **Every regular chart with a point of an original source row has dimension `n`.** The
support pair of the conjugate heat kernel based at the greatest time `T` of a Ricci flow on a
closed connected `n`-manifold, over order-connected left-open times, is a whole
restriction-branch row (`NashSupportRow'`, with the trivial noncollapsing data `τ₀ = 0`,
`Y₀ = -𝒩`), so `NashSupportRow'.regularChart_dim_eq` applies. -/
theorem originalSource_regularChart_dim_eq {n : ℕ} [NeZero n] {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := 𝓡 n) (M := M) D)
    (hi : OrdConnected D.carrier) (hleft : ∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T : ℝ} (hT : IsGreatest D.carrier T) (p : M)
    (c : (MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hi hf hK).conjugateHeatKernelOfGreatest hT p)).flow.RegularChart)
    (z : c.Carrier × c.times) : c.dim = n := by
  let Q := MetricFlowPair.ofConjugateHeatFlowSupport
    ((metricFlowOfRicciFlowOn hi hf hK).conjugateHeatKernelOfGreatest hT p)
  let row : NashSupportRow'.{u} (EuclideanSpace ℝ (Fin n)) 0
      (-pointedNashEntropy S.base.metric K (T - 0) T p) Q :=
    { M := M
      D := D.carrier
      ordConnected := hi
      metric := S.base.metric
      isRicciFlowOn := hf
      kernel := K
      isKernel := hK
      top := T
      isGreatest := hT
      pole := p
      ambient_subset := subset_rfl
      noncollapsed_mem := by rw [sub_zero]; exact hT.1
      noncollapsed := by rw [neg_neg]
      point := fun z => z.point.val
      realize := ⟨(MetricFlowPair.restrict_self_of_times_eq _ rfl).symm, fun z z' h => by
        have hz := NashSupportRow'.point_spec_self Q rfl z z' h
        subst hz
        rfl⟩ }
  exact (row.regularChart_dim_eq hi hleft c z).trans (finrank_euclideanSpace_fin)

open Classical in
/-- **Child: `ℛ ⊆ ℛ*` below the top time** (Bamler III, `Cor_RRstar_RR`, l.5264, at `Δ = 1`;
setting `subsec_setup_limit`, l.4471–4495). In the setting of `Lem1527RegularChartDimStatement`
(same binders), every regular point of the limit `Pinf.flow` at a time `< T` is a point of
smooth convergence of the subsequence `ρ` within `C1`.

*Why true.* The sequence `Pρ` is in Bamler's setting `subsec_setup_limit`: compact
`n`-dimensional Ricci flows with `𝒩_{p_k, T}(τ₀) ≥ -Y`, converging within `C1` on compact time
intervals (`ConvergesWithinOnCompacts … ∅`) to the future continuous, `H_n`-concentrated
`Pinf` with a singleton final slice. For `Δ = 1` the working assumption holds
(`canonicalSplittingRegularity_one`), so Theorem 15.28 gives `d ν_{x;t-r²}(𝒮*) = 0` for almost
every `r`, and Theorem `Thm_NN_in_limit` (b), (c) then put every regular point in `ℛ*`
(`Cor_RRstar_RR`: `ℛ* = ℛ`). A subsequence of the sequence is again in the setting, so the
statement holds for every `ρ`. This is the general-`𝔽`-limit form of the row-specific
`limitRowRegularStar` (`LimitRowRegularStarProved.lean`, `LimitRowRegularStarStatement`), whose
proof goes through Theorem 15.45(c)′ on limit-row windows. -/
def Lem1527RegularStarStatement (n : ℕ) [NeZero n] : Prop :=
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
          ∀ x : Pinf.flow.SpaceTime, x ∈ Pinf.flow.regularPart → ((x.time : ℝ)) < T →
            x ∈ smoothSet C1 ∅ _hI _hIn _hcompat

/-- **The dimension child of the pole of Lemma 15.27, over `ℛ ⊆ ℛ*`.** -/
theorem lem1527RegularChartDim_of_regularStar {n : ℕ} [NeZero n]
    (hstar : Lem1527RegularStarStatement.{u, v} n) :
    Lem1527RegularChartDimStatement.{u, v} n := by
  intro M _ _ _ _ _ _ Iinf FInf νInf hfuture hiInf hleftInf hHInf D S hi hreg hleft hf K hK
    T τ₀ Y hTInf hT hτ₀ hpoint hanchor hincl pInf p hN F μ sources domains P full C hconv ρ hρ
    Pinf Cρ domainsρ Pρ C1 hC1 hC1t hconv1 hI hIn hcompat c q hq
  obtain ⟨y, s, hs⟩ := q
  have hsT : s < T := hq
  -- an interior chart time `s' < T`
  have hsI : s ∈ Pinf.times := c.times_subset hs
  obtain ⟨t, ht, hts⟩ := RegularChart.exists_lt_time_of_isHConcentrated_of_acc hHInf hiInf c hs
    (isLeftAccumulationTime_of_leftOpen hiInf hleftInf hsI) y
  set s' : ℝ := (t + s) / 2 with hs'def
  have hs'int : s' ∈ interior c.times :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith))
      (Ioo_subset_Icc_self.trans (c.ordConnected_times.out ht hs)))
  have hs'c : s' ∈ c.times := interior_subset hs'int
  set x : Pinf.flow.SpaceTime := c.toSpaceTime (y, ⟨s', hs'c⟩) with hxdef
  have hxreg : x ∈ Pinf.flow.regularPart :=
    regularChart_toSpaceTime_mem_regularPart_of_interior c y hs'int hs'c
  have hxT : (x.time : ℝ) < T := by
    change s' < T
    linarith
  -- the source-cover atlas at `Δ = 1`
  have hcover : CanonicalOriginalRadiusSourceCoverAtlas.{u, v} n 1 :=
    (canonicalSplittingRegularity_one.{u} n).exists_canonical_original_radius_source_cover_atlas
      ⟨le_rfl, by norm_num⟩
  obtain ⟨r₀, C₀, -, hatlas⟩ := hcover
  obtain ⟨ρ', hρ', C1', hC1', hC1t', hconv1', hI', hIn', hc', R, -, -, -, -, -, -, -, -, -, -,
      C', -, -, ι, -, Q, -, hUcov, -⟩ :=
    hatlas FInf νInf hfuture hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
      hanchor hincl pInf p hN C hconv
  -- the child: the regular point is a point of smooth convergence
  have hxstar := hstar FInf νInf hfuture hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀
    hpoint hanchor hincl pInf p hN C hconv ρ' hρ' C1' hC1' hC1t' hconv1' hI' hIn' hc' x hxreg hxT
  have hxU : x ∈ ⋃ a, range (Q a).lim.toSpaceTime := by
    rw [hUcov]
    exact ⟨hxstar, hxT⟩
  obtain ⟨a, ⟨q', t'⟩, hq'⟩ := mem_iUnion.1 hxU
  obtain ⟨k, hsub, -, hdiff⟩ := (Q a).eventually_embedding.exists
  have hlim : (Q a).lim.dim = ((Q a).chart k).dim := hdiff.dim_eq_of_euclidean q'
  have hrow : ((Q a).chart k).dim = n :=
    originalSource_regularChart_dim_eq (S (ρ' k)) (hi (ρ' k)) (hleft (ρ' k)) (hf (ρ' k))
      (hK (ρ' k)) (hT (ρ' k)) (p (ρ' k)) ((Q a).chart k)
      ((Q a).toCarrier k q', ⟨t', hsub t'.2⟩)
  exact (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c (Q a).lim hs'c t'.2 hq'.symm).trans
    (hlim.trans hrow)

/-- **ConeALE box #1′ with `hpole` over `ℛ ⊆ ℛ*`.** `bamStruct_thm_2_16'_of_sweep'` (J119) with
the binder `hchartDim` (`Lem1527RegularChartDimStatement`) replaced by `hstarPole`
(`Lem1527RegularStarStatement`), through `lem1527RegularChartDim_of_regularStar`; all other
binders unchanged. -/
theorem bamStruct_thm_2_16'_of_sweep''
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{0} (EuclideanSpace ℝ (Fin n)) n)
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hstar : ∀ (n : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))],
      NashRowStarCoverStatement'.{0} (EuclideanSpace ℝ (Fin n)))
    (hvol : ∀ (n : ℕ) [NeZero n], Lem159bSmallSliceVolumeStatement.{0, 0} n)
    (hstarPole : ∀ (n : ℕ) [NeZero n], Lem1527RegularStarStatement.{0, 0} n)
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
  bamStruct_thm_2_16'_of_sweep' hA hDevWA hstar hvol
    (fun n _ => lem1527RegularChartDim_of_regularStar (hstarPole n)) hEnergy hFinBridge h1560S
    h1560X hG hM hR hFinStar h222' h229b h229d hMink hRem hExt h246

end RicciFlow.Bamler.Structure
