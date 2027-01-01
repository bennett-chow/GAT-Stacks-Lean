/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceLeavesTimeDeriv
import RicciFlow.Bamler.Structure.LimitRowSliceChartCaptureAtRegular
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabAlong2

/-! # Capture of converging row points in a slice chart, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753);
Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31 (a), (c)).

`weakBckwdsDevRowSliceChartCapture'` proves the frozen child
`WeakBckwdsDevRowSliceChartCaptureStatement'` (`WeakBckwdsDevRowSliceLeavesTimeDeriv.lean`) with
no children.

* `LimitRowSpacetimeMapsAlong'.chartSliceConvergence`: glued maps `Dg` along the whole sequence
  give, on every regular chart `c` whose slice at a chart time `s` lies in `ℛ*`, a
  `SliceConvergence` of the rows at times `T + s` to `(c.Carrier, c.metric s)` along any
  subsequence `φ ∘ ρ`, with charts `y ↦ Dg.map (ρ i) c(y, s)` (the fields `slice_smooth`,
  `injOn`, `slice_metric`, `radius_lower`, `density_lower`, `exhausts` of `Dg` on the slice).
* The assembly: the glued maps from `limitRowSlab_nonempty_mapsAlong''`; the chart `c` with
  `t(z)` an interior chart time and the capture of `p m` from `limitRowSliceChartCaptureAtRegular`
  at the constant times `t(z)`; the whole slice of `c` at `t(z)` consists of regular points (the
  chart times are a neighbourhood of `t(z)`), hence lies in `ℛ*` (`limitRowRegularStar`), so no
  sub-carrier is needed; `Q` is a compact neighbourhood of the chart point of `z` and `ν = id`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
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

/-- **The slice convergence of glued maps on a chart slice inside `ℛ*`, along a
subsequence.** Along `φ ∘ ρ`, the charts `y ↦ Dg.map (ρ i) c(y, s)` on
`{y | c(y, s) ∈ U_{ρ i}}` (as `LimitRowSpacetimeMaps.sliceConvergence`, restricted to `ρ`). -/
def LimitRowSpacetimeMapsAlong'.chartSliceConvergence [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
    (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times)
    (hall : ∀ y : c.Carrier,
      c.toSpaceTime (y, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    SliceConvergence Z (fun i => φ (ρ i)) s (c.metric s) where
  domain i := {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ Dg.domain (ρ i)}
  domain_open i :=
    (Dg.domain_open (ρ i)).preimage (LimitRowSpacetimeMaps.continuous_chartSlice c hs)
  exhausts K hK := by
    filter_upwards [hρ.tendsto_atTop.eventually (Dg.exhausts _
      (hK.image (LimitRowSpacetimeMaps.continuous_chartSlice c hs))
      (by rintro _ ⟨y, -, rfl⟩; exact hall y))] with i hi y hy
    exact hi ⟨y, hy, rfl⟩
  chart i y := Dg.map (ρ i) (c.toSpaceTime (y, ⟨s, hs⟩))
  chart_smooth i := Dg.slice_smooth c (ρ i) s hs
  chart_injOn i y hy y' hy' h :=
    congrArg Prod.fst (c.injective_toSpaceTime (Dg.injOn (ρ i) _ hy _ hy' rfl h))
  metric_converges c' hc' K hKt hK p :=
    (Dg.slice_metric c s hs c' hc' K hKt hK (fun _ _ => hall _) p).comp_subseq hρ
  radius_lower K hK := by
    obtain ⟨r, hr, hk⟩ := Dg.radius_lower _
      (hK.image (LimitRowSpacetimeMaps.continuous_chartSlice c hs))
      (by rintro _ ⟨y, -, rfl⟩; exact hall y)
    refine ⟨r, hr, ?_⟩
    filter_upwards [hρ.tendsto_atTop.eventually hk] with i hi z hz
    exact hi _ ⟨z, hz, rfl⟩
  density_lower K hK := by
    obtain ⟨η, hη, c₀, hc₀, hk⟩ := Dg.density_lower _
      (hK.image (LimitRowSpacetimeMaps.continuous_chartSlice c hs))
      (by rintro _ ⟨y, -, rfl⟩; exact hall y)
    refine ⟨η, hη, c₀, hc₀, ?_⟩
    filter_upwards [hρ.tendsto_atTop.eventually hk] with i hi σ hσ z hz
    exact hi σ hσ _ ⟨z, hz, rfl⟩

/-- **Capture of converging row points in a slice chart** (the frozen child
`WeakBckwdsDevRowSliceChartCaptureStatement'`; see the module docstring). -/
theorem weakBckwdsDevRowSliceChartCapture' : WeakBckwdsDevRowSliceChartCaptureStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS _ _ _ z hz κ p hκ hconv μ hμ
  have htol := (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨Dg⟩ := limitRowSlab_nonempty_mapsAlong'' htol hlim hlt hS hI hIn hcompat
  have hzw : ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 : ℝ) 0 :=
    ⟨by linarith [hz.1], hz.2⟩
  obtain ⟨c, q₀, ht₀, -, -, -, -, -, -, -, -, -, -, hcap⟩ :=
    limitRowSliceChartCaptureAtRegular htol hlim hS hI hIn hcompat Dg z.2 hzw hκ hconv
  have hts : ((z : R.flow.SpaceTime).time : ℝ) ∈ c.times := interior_subset ht₀
  -- the whole slice of `c` at `t(z)` is regular, hence in `ℛ*`
  have hall : ∀ q : c.Carrier, c.toSpaceTime (q, ⟨_, hts⟩) ∈
      limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat := by
    intro q
    refine mem_limitRowStar_of_regularStar (limitRowRegularStar.{u} E) htol hlim hS hI hIn
      hcompat ?_ hzw
    exact ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht₀), ⟨(q, ⟨_, hts⟩), rfl⟩⟩
  have hd : c.dim = Module.finrank ℝ E := Dg.dim_eq c (q₀, ⟨_, hts⟩) (hall q₀)
  have : LocallyCompactSpace c.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds q₀
  refine ⟨id, strictMono_id, c.dim, c.Carrier, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, c.metric _, hd,
    Dg.toLimitRowSpacetimeMapsAlong'.chartSliceConvergence c _ hts hall (hκ.comp hμ), V, hVc, ?_⟩
  filter_upwards [hμ.tendsto_atTop.eventually (hcap V hV)] with i hi
  obtain ⟨q', hq'V, _hτ, hpq⟩ := hi
  exact ⟨q', hq'V, hpq⟩

/-- **The splitting time derivative at the slice of a regular point**
(`WeakBckwdsDevRowSplitTimeDerivSmallAtSliceStatement'`), with no children: the consumer
`weakBckwdsDevRowSplitTimeDerivSmallAtSlice'_of_capture` on the proved capture. -/
theorem weakBckwdsDevRowSplitTimeDerivSmallAtSlice' :
    WeakBckwdsDevRowSplitTimeDerivSmallAtSliceStatement'.{u} E :=
  weakBckwdsDevRowSplitTimeDerivSmallAtSlice'_of_capture weakBckwdsDevRowSliceChartCapture'

end RicciFlow.Bamler.Structure
