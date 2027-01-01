/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560KernelTranslationChartProof
import RicciFlow.Bamler.Structure.Thm1560KernelIdentityLocalCharts
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsDensity
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimitForwardReach
import RicciFlow.Analysis.Calculus.Compactness.SliceLimitHelpers
import RicciFlow.Analysis.Manifold.LocalReadSubseqGlue

/-! # Theorem 15.60, the weak kernel identity from the row translation asymptotics

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), proof, TeX lines 5476–5510.

The weak child `Thm1560KernelWeakLeftStatement E` (`Thm1560KernelTimeDerivProof.lean`) takes
glued maps `D : LimitRowSpacetimeMapsAlong'` along `κ`. Its chart form
`Thm1560KernelWeakLeftChartStatement E` is reduced (`thm1560KernelWeakLeftChart_of_translation`,
`thm1560KernelTranslationChart_of_rowAsymptotic`) to the row child
`Thm1560RowTranslationAsymptoticStatement E`, and the chart form gives the weak identity on `ℛ*`
for any local charts (`thm1560KernelWeakLeft_of_chart`). Here the glued maps are turned into
local charts:

* `ktrDensityLimit_eq`: the density limit `D.densityLimit` of glued maps is `v^∞ =
  limitRowStarDensity` at every point of a domain `U_n` read at an interior chart time (both are
  continuous densities of `ν^∞_s` against `dg^∞_s`, and `v^∞ > 0`);
* `LimitRowSpacetimeMapsAlong'.toLocalChartsAlong`: the charts `W_n = U_n`, `n ∈ ℕ`, with the
  single family of maps `ψ_k`;
* `limitRowLocalChartsAlong_of_glueAlong`, `limitRowLocalChartsAlong_glue`: the local charts
  statement over gluing along subsequences, and unconditionally over the proved gluing core
  `limitRowGlueMapsCoreTendsto'`;
* `thm1560KernelWeakLeft_of_rowAsymptotic`: `Thm1560KernelWeakLeftStatement E` over the row child;
* `thm1560KernelIdentity_of_rowAsymptotic`: `Thm1560KernelIdentityStatement E` over the row child;
* add-only siblings of the forward-reach consumers (`CodimTwoWorldlineEndpointReplacement.lean`,
  `CodimTwoConeSliceLimitForwardReach.lean`) with `hweak` replaced by the row child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Calculus.Compactness RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chart region over an open set of space-time is open. -/
theorem ktr_isOpen_lrstChartRegion₀ {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

/-- **The density limit of glued maps is `v^∞` on the domains.** At a point `c(z, s)` of `U_n`
with `s` interior to the chart times, `D.densityLimit = limitRowStarDensity`: on the open slice
`{y | c(y, s) ∈ U_n}` both are continuous (`D.densityLimit` as the locally uniform limit
`density_tendsto` of the row kernels read through `ψ_k`, continuous for `k ≥ n` by
`slice_smooth`), both are densities of `ν^∞_s` against `dg^∞_s` (`density_eq`,
`limitRowStarDensity_density_eq`), and `v^∞ > 0` on `ℛ*` (`limitRowStarDensityPos`). -/
theorem ktrDensityLimit_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (hκ : StrictMono κ) (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) (n : ℕ)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) (z : c.Carrier)
    (hz : c.toSpaceTime (z, ⟨s, interior_subset hs⟩) ∈ D.domain n) :
    D.densityLimit (c.toSpaceTime (z, ⟨s, interior_subset hs⟩)) =
      limitRowStarDensity R hZ.2.1 (c.toSpaceTime (z, ⟨s, interior_subset hs⟩)) := by
  set ι : c.Carrier → R.flow.SpaceTime := fun y => c.toSpaceTime (y, ⟨s, interior_subset hs⟩)
    with hιdef
  have hι : Continuous ι :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  set U : Set c.Carrier := ι ⁻¹' D.domain n with hUdef
  have hU : IsOpen U := (D.domain_open n).preimage hι
  have hsw : s ∈ Ioo a 0 := (D.domain_subset n hz).1
  have hr : s ∈ c.openTimes :=
    ⟨interior_subset hs, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)⟩
  -- continuity of `v^∞` on the slice of `U_n`
  have hc2 : ContinuousOn (fun y => limitRowStarDensity R hZ.2.1 (ι y)) U := fun y hy =>
    ((continuousAt_limitRowStarDensity hZ.2.1 hS hI hIn hcompat
      (D.domain_subset n hy)).comp hι.continuousAt).continuousWithinAt
  -- continuity of `D.densityLimit` on the slice of `U_n`
  have hc1 : ContinuousOn (fun y => D.densityLimit (ι y)) U := by
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
    intro y₀ hy₀
    obtain ⟨B, hB, hBU, hBc⟩ := local_compact_nhds (hU.mem_nhds hy₀)
    have hcB : ContinuousOn (fun y => D.densityLimit (ι y)) B := by
      have hLc : IsCompact (ι '' B) := hBc.image hι
      have hLs : ι '' B ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
        rintro _ ⟨y, hy, rfl⟩
        exact D.domain_subset n (hBU hy)
      refine TendstoUniformlyOn.continuousOn (p := atTop)
        (F := fun k y => (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (D.map k (ι y))
          ((Z (φ (κ k))).T + s)) ?_ (Eventually.frequently ?_)
      · rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        filter_upwards [D.density_tendsto _ hLc hLs ε hε] with k hk y hy
        rw [Real.dist_eq, abs_sub_comm]
        exact hk (ι y) ⟨y, hy, rfl⟩
      · filter_upwards [eventually_ge_atTop n, lrgt_eventually_shiftStart_lt hlt hκ]
          with k hk hks
        set Zk := Z (φ (κ k)) with hZk
        rw [LimitRow.shiftStart_eq] at hks
        have hK := Zk.heatKernel.smooth.continuous_earlier (s := Zk.T + s) (t := Zk.T)
          (by linarith [hsw.1]) (by linarith [hsw.2]) le_rfl Zk.p
        have hm : ContinuousOn (fun y => D.map k (ι y)) B :=
          ((D.slice_smooth c k s (interior_subset hs)).continuousOn).mono
            fun y hy => D.domain_mono hk (hBU hy)
        exact hK.comp_continuousOn hm
    exact (hcB.continuousAt hB).continuousWithinAt
  -- the two densities of `ν^∞_s`
  have : BorelSpace c.Carrier := borelSpace_borelOf _
  have := riemannianVolumeMeasure_sigmaFinite (I := 𝓡 c.dim) (c.metric s)
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 c.dim) (c.metric s)
  have hEq := ofReal_eqOn_of_withDensity_eq hU hc1 hc2
    ((D.density_eq c s hr hsw).symm.trans (limitRowStarDensity_density_eq R hZ.2.1 a c s hr hsw))
  have hp : 0 < limitRowStarDensity R hZ.2.1 (ι z) :=
    limitRowStarDensityPos Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat _ (D.domain_subset n hz)
  exact eq_of_ofReal_eq_of_pos (hEq hz) hp

/-- **Local charts from glued maps.** The domains `U_n` of glued maps along `κ` are local
charts `W_n` (`n ∈ ℕ`) with the maps `ψ_k` on every chart: `U_n ⊆ U_k` for `k ≥ n` gives the
eventual fields, the convergence fields on compacta of `ℛ*` restrict to `U_n ⊆ ℛ*`, and the
density field changes its limit from `D.densityLimit` to `v^∞` by `ktrDensityLimit_eq`. -/
def LimitRowSpacetimeMapsAlong'.toLocalChartsAlong [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (hκ : StrictMono κ) (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) :
    LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ where
  ι := ℕ
  countable := inferInstance
  dom := D.domain
  dom_open := D.domain_open
  dom_subset := D.domain_subset
  cover := fun x hx => by
    obtain ⟨k, hk⟩ := (D.exhausts {x} isCompact_singleton (singleton_subset_iff.2 hx)).exists
    exact mem_iUnion.2 ⟨k, hk (mem_singleton x)⟩
  map := fun _ k => D.map k
  eventually_injOn := fun n => by
    filter_upwards [eventually_ge_atTop n] with k hk
    exact fun x hx y hy => D.injOn k x (D.domain_mono hk hx) y (D.domain_mono hk hy)
  eventually_slice_smooth := fun n => by
    filter_upwards [eventually_ge_atTop n] with k hk
    exact fun c s hs => (D.slice_smooth c k s hs).mono fun y hy => D.domain_mono hk hy
  eventually_joint_smooth := fun n => by
    filter_upwards [eventually_ge_atTop n] with k hk
    exact fun c c' hc' => (D.joint_smooth c k c' hc').mono
      fun q hq => ⟨hq.1, hq.2.1, fun h => D.domain_mono hk (hq.2.2 h)⟩
  slice_metric := fun n c s hs c' hc' K hKt hK hKd p =>
    D.slice_metric c s hs c' hc' K hKt hK (fun z hz => D.domain_subset n (hKd z hz)) p
  joint_metric := fun n c c' hc' => by
    refine mapCInfConvergenceOnCompacts_mono ?_ (D.joint_metric c c' hc')
    exact fun q hq => ⟨hq.1, hq.2.1, fun h => D.domain_subset n (hq.2.2 h)⟩
  time_vector := fun n c c' hc' => by
    refine mapCInfConvergenceOnCompacts_mono ?_ (D.time_vector c c' hc')
    exact fun q hq => ⟨hq.1, hq.2.1, fun h => D.domain_subset n (hq.2.2 h)⟩
  density_joint := fun n c c' hc' K hK hKU p => by
    refine mapCPConvergenceOn_congr_limit (ktr_isOpen_lrstChartRegion₀ c c' (D.domain_open n))
      hKU ?_ (D.density_joint c c' hc' K hK
        (fun q hq => ⟨(hKU hq).1, (hKU hq).2.1, fun h => D.domain_subset n ((hKU hq).2.2 h)⟩) p)
    intro q hq
    simp only [lrstChartFun, dite_eq_left (interior_subset hq.1)]
    exact ktrDensityLimit_eq hlim hZ hlt hS hκ D n c hq.1 _ (hq.2.2 _)
  kernel_pairs := fun α β K hK hKs =>
    D.kernel_pairs K hK fun z hz =>
      ⟨D.domain_subset α (hKs z hz).1, D.domain_subset β (hKs z hz).2.1, (hKs z hz).2.2⟩
  radius_lower := fun n K hK hKd => D.radius_lower K hK (hKd.trans (D.domain_subset n))
  density_lower := fun n K hK hKd => D.density_lower K hK (hKd.trans (D.domain_subset n))

/-- **Local charts along subsequences from gluing along subsequences.** -/
theorem limitRowLocalChartsAlong_of_glueAlong
    (hglue : LimitRowSpacetimeGlueAlongStatement.{u} E) :
    LimitRowLocalChartsAlongStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨ns, hns, ⟨D⟩⟩ := hglue Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  exact ⟨ns, hns, ⟨D.toLocalChartsAlong hlim hZ hlt hS (hσ.comp hns)⟩⟩

/-- **Local charts along subsequences, unconditionally**, from the proved gluing core. -/
theorem limitRowLocalChartsAlong_glue : LimitRowLocalChartsAlongStatement.{u} E :=
  limitRowLocalChartsAlong_of_glueAlong
    (limitRowSpacetimeGlueAlong_of_glueCore limitRowGlueMapsCoreTendsto')

/-- **The weak left kernel identity over the row translation asymptotics** (Theorem 15.60,
TeX lines 5476–5503): the chart form from the row child
(`thm1560KernelTranslationChart_of_rowAsymptotic`, `thm1560KernelWeakLeftChart_of_translation`),
applied to the local charts of the given glued maps (`thm1560KernelWeakLeft_of_chart`). -/
theorem thm1560KernelWeakLeft_of_rowAsymptotic
    (hrow : Thm1560RowTranslationAsymptoticStatement.{u} E) :
    Thm1560KernelWeakLeftStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS hI hIn hcompat κ hκ D hflat c₁ c₀ s₁ s₀ h₁ h₀ h01
    p₁ hx₁ v hv hvc hvU
  exact thm1560KernelWeakLeft_of_chart
    (thm1560KernelWeakLeftChart_of_translation
      (thm1560KernelTranslationChart_of_rowAsymptotic hrow))
    hlim hB hZ hlt hS hκ (D.toLocalChartsAlong hlim hZ hlt hS hκ) hflat c₁ c₀ h₁ h₀ h01 p₁ hx₁ v
    hv hvc hvU

/-- **Theorem 15.60, conclusion (2) (`eq_K_dt_invariant`), over the row translation
asymptotics** (the gluing core and `ℛ ⊆ ℛ*` are proved). -/
theorem thm1560KernelIdentity_of_rowAsymptotic
    (hrow : Thm1560RowTranslationAsymptoticStatement.{u} E) :
    Thm1560KernelIdentityStatement.{u} E :=
  thm1560KernelIdentity_of_glueCore limitRowGlueMapsCoreTendsto'
    (thm1560KernelWeakLeft_of_rowAsymptotic hrow)

/-! ## The forward-reach consumers over the row child -/

/-- `codimTwoWorldline_forward_of_forwardReach` over the row child. -/
theorem codimTwoWorldline_forward_of_forwardReach' {n : ℕ}
    (hrow : Thm1560RowTranslationAsymptoticStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n)
    [NeZero (Module.finrank ℝ E)] (hE : Module.finrank ℝ E = n) (Y : ℝ)
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i))
    (hst : ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (hss : ∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
    (hRC : IsBadRowSlabLimit X φ R C) (x : R.flow.regularPart)
    (s : ℝ) (hxs : ((x : R.flow.SpaceTime).time : ℝ) ≤ s) (hs : s < 0) :
    s ∈ (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
      (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalTimes x :=
  codimTwoWorldline_forward_of_forwardReach (thm1560KernelWeakLeft_of_rowAsymptotic hrow) hreach
    hE Y X y δ htol hδ hsplit hst hss φ R C hRC x s hxs hs

/-- `codimTwoBadRowRegularSliceNonemptyStatic_of_forwardReach` over the row child. -/
theorem codimTwoBadRowRegularSliceNonemptyStatic_of_forwardReach' {n : ℕ}
    (hrow : Thm1560RowTranslationAsymptoticStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n) :
    CodimTwoBadRowRegularSliceNonemptyStaticStatementGen.{u} E n :=
  codimTwoBadRowRegularSliceNonemptyStatic_of_forwardReach
    (thm1560KernelWeakLeft_of_rowAsymptotic hrow) hreach

/-- `codimTwoRegularSliceConeDataAtAge_of_forwardReach` over the row child. -/
theorem codimTwoRegularSliceConeDataAtAge_of_forwardReach' {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hrow : Thm1560RowTranslationAsymptoticStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n)
    (hent : CodimTwoTdrrmRowEntropyFloorStatementGen.{u} E n)
    (hstatic : CodimTwoTdrrmRowStaticStatementGen.{u} E n)
    (hsplit : CodimTwoTdrrmRowSplitStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_forwardReach hconv
    (thm1560KernelWeakLeft_of_rowAsymptotic hrow) hreach hent hstatic hsplit

/-- `codimTwoConeSliceLimitGen_of_forwardReachLarge` over the row child. -/
theorem codimTwoConeSliceLimitGen_of_forwardReachLarge' [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceTailStatement.{u} E n)
    (hrow : Thm1560RowTranslationAsymptoticStatement.{u} E)
    (hreach : CodimTwoWorldlineForwardReachStatementGen.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n)
    (hCoord : CodimTwoConeSameChartsCoordTransferStatementGen.{u} E n)
    (hRadT : CodimTwoConeSameChartsRadialTransferStatementGen.{u} E n)
    (hMet : CodimTwoConeSameChartsMetricTransferStatementGen.{u} E n)
    (hExh : CodimTwoConeSameChartsExhaustionTransferStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n :=
  codimTwoConeSliceLimitGen_of_forwardReachLarge hconv
    (thm1560KernelWeakLeft_of_rowAsymptotic hrow) hreach hlarge hCoord hRadT hMet hExh

end RicciFlow.Bamler.Structure
