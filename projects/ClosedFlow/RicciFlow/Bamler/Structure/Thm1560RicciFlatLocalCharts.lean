/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RicciFlatAssembly
import RicciFlow.Bamler.Structure.LimitRowLocalCharts
import RicciFlow.Bamler.Structure.LimitRowStarDim

/-! # Theorem 15.60, conclusion (1) (`Ric = 0`), over the local charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453), first sentence of the proof (lines 5480–5482: "the vanishing of `Ric` follows …
from (`eq_intint_Ric_to_0`)"), with Bamler II, Theorem 9.21 in the local-chart form
`LimitRowLocalChartsAlongStatement` (Lane C glue bypass, `the project notes`).

Add-only sibling of `thm1560RicciFlat_of_glue_star` (`Thm1560RicciFlatAssembly.lean`): the
energy argument needs the maps only on one open set around the point, so the global glue
`LimitRowSpacetimeGlueAlongStatement` is replaced by the local charts.

* `Thm1560LocalMaps … S κ`: the fields of `LimitRowSpacetimeMapsAlong'` that the floor proofs
  use, with `ℛ*` replaced by a set `S ⊆ ℛ*` (no density limit, no kernel field). A statement
  shape, not a hypothesis; built from `LimitRowMapsOn` (`LimitRowMapsOn.toLocalMaps`) and from
  one chart `W_α` of `LimitRowLocalChartsAlong` (`exists_localMaps_of_localCharts`: `U_k = W_α`
  past the threshold where `ψ^α_k` is smooth and injective on `W_α`, `U_k = ∅` before).
* Copies of the proved floor chain over `Thm1560LocalMaps` (the proofs are those of
  `thm1560RowGramSmooth`, `thm1560RowRicciNormChart_of_rowGramSmooth`,
  `thm1560RicciFloor_of_rowRicciNorm`, `thm1560SliceVolumeFloor`,
  `thm1560RicciEnergyDetects_of_floors`, with `ℛ*` read as `S`): the only use of `ℛ*` itself
  is that its points have window times, which `S ⊆ ℛ*` supplies.
* The headline `thm1560RicciFlat_of_localCharts_star`.

The open-domain point flagged by Lane C: the proofs use only that each `U_k` is open, and
`W_α` is open (`dom_open`); smoothness and injectivity are needed on `U_k = W_α` itself, which
the new structure states (eventually on the whole open `W_α`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-! ## Local maps on a subset of `ℛ*` -/

/-- **Maps into the rows on a subset `S ⊆ ℛ*`** (Bamler II Theorem 9.21, local form): the
fields of `LimitRowSpacetimeMapsAlong'` used by the Theorem 15.60 energy argument, with `ℛ*`
replaced by `S`. A statement shape, not a hypothesis. -/
structure Thm1560LocalMaps [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (S : Set R.flow.SpaceTime) (κ : ℕ → ℕ) where
  /-- `S ⊆ ℛ*`. -/
  S_subset : S ⊆ limitRowStar Z φ R C M a hI hIn hcompat
  /-- The open sets `U_k ⊆ S`. -/
  domain : ℕ → Set R.flow.SpaceTime
  /-- The spatial parts of the time-preserving maps `x ↦ (ψ_k x, T_k + t(x))`. -/
  map : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M
  domain_open : ∀ k, IsOpen (domain k)
  domain_mono : Monotone domain
  domain_subset : ∀ k, domain k ⊆ S
  /-- The `U_k` exhaust `S`. -/
  exhausts : ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ S → ∀ᶠ k in atTop, K ⊆ domain k
  /-- The time-preserving maps are injective on `U_k`. -/
  injOn : ∀ k, ∀ x ∈ domain k, ∀ y ∈ domain k, (x.time : ℝ) = y.time → map k x = map k y →
    x = y
  /-- Regular charts meeting `S` have dimension `dim E`. -/
  dim_eq : ∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times),
    c.toSpaceTime p ∈ S → c.dim = Module.finrank ℝ E
  /-- The slices of `ψ_k` read through regular charts are smooth on `U_k`. -/
  slice_smooth : ∀ (c : R.flow.RegularChart) (k : ℕ) (s : ℝ) (hs : s ∈ c.times),
    ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => map k (c.toSpaceTime (y, ⟨s, hs⟩)))
      {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ domain k}
  /-- The space-time reads of `ψ_k` are jointly smooth on `U_k`. -/
  joint_smooth : ∀ (c : R.flow.RegularChart) (k : ℕ),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
      (lrstRead (map k) (Z (φ (κ k))).p c c') (lrstChartRegion₀ c c' (domain k))
  /-- `ψ_k^* g_k → g^∞` jointly in `C^∞` on space-time compacta of `S`. -/
  joint_metric : ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' S)
      (fun k => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (map k) c c')
      (lrstChartMetricCoord c c')
  /-- A uniform conjugate-kernel floor on compacta of `S`, on a time window. -/
  density_lower : ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ S →
    ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        c ≤ (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (map k x)
          ((Z (φ (κ k))).T + (x.time : ℝ) + σ)

section Lemmas

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {S : Set R.flow.SpaceTime}
  {κ : ℕ → ℕ}

/-- **Maps on an open `S ⊆ ℛ*` are local maps** (forget the density, kernel and slice
fields). -/
def LimitRowMapsOn.toLocalMaps (D : LimitRowMapsOn Z φ R C M a hI hIn hcompat S κ) :
    Thm1560LocalMaps Z φ R C M a hI hIn hcompat S κ where
  S_subset := D.S_subset
  domain := D.domain
  map := D.map
  domain_open := D.domain_open
  domain_mono := D.domain_mono
  domain_subset := D.domain_subset
  exhausts := D.exhausts
  injOn := D.injOn
  dim_eq := D.dim_eq
  slice_smooth := D.slice_smooth
  joint_smooth := D.joint_smooth
  joint_metric := D.joint_metric
  density_lower := D.density_lower


/-- **A compact chart box around `x = c(p, s) ∈ ℛ*`.** Inside any neighbourhood `U` of `p`
and for any `η₀ > 0` there are a compact neighbourhood `B ⊆ U` of `p` and `0 < η ≤ η₀` with
`[s - η, s + η]` interior chart times `< 0` and `c(B × [s - η, s + η]) ⊆ ℛ*`: some domain `U_k`
is an open neighbourhood of `x` inside `ℛ*` (`exhausts`, `domain_open`, `domain_subset`). -/
theorem exists_compact_box_localMaps
    (D : Thm1560LocalMaps Z φ R C M a hI hIn hcompat S κ) (c : R.flow.RegularChart)
    {s : ℝ} (hs : s ∈ interior c.times) (p : c.Carrier)
    (hx : c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ S)
    {U : Set c.Carrier} (hU : U ∈ 𝓝 p) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ B : Set c.Carrier, IsCompact B ∧ B ∈ 𝓝 p ∧ B ⊆ U ∧ ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧
      s + η < 0 ∧ Icc (s - η) (s + η) ⊆ interior c.times ∧
      chartBox c B s η ⊆ S := by
  have hs0 : s < 0 := by
    obtain ⟨hsw, -⟩ := D.S_subset hx
    simpa only [RegularChart.toSpaceTime_time] using hsw.2
  obtain ⟨k, hk⟩ := (D.exhausts {c.toSpaceTime (p, ⟨s, interior_subset hs⟩)}
    isCompact_singleton (singleton_subset_iff.2 hx)).exists
  have hxk := hk (mem_singleton _)
  have hO : c.toSpaceTime ⁻¹' D.domain k ∈ 𝓝 (p, (⟨s, interior_subset hs⟩ : c.times)) :=
    c.isOpenEmbedding_toSpaceTime.continuous.continuousAt.preimage_mem_nhds
      ((D.domain_open k).mem_nhds hxk)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hO
  obtain ⟨v', hv', hv'v⟩ := (mem_nhds_subtype _ _ _).1 hv
  have hW : v' ∩ interior c.times ∩ Iio 0 ∈ 𝓝 s :=
    inter_mem (inter_mem hv' (isOpen_interior.mem_nhds hs)) (Iio_mem_nhds hs0)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
  have : LocallyCompactSpace c.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨B, hB, hBu, hBc⟩ := local_compact_nhds (inter_mem hu hU)
  refine ⟨B, hBc, hB, fun y hy => (hBu hy).2, min (r / 2) η₀, lt_min (by linarith) hη₀,
    min_le_right _ _, ?_, ?_, ?_⟩
  · have h1 : s + r / 2 ∈ Metric.ball s r := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith, by linarith⟩
    have h2 := (hball h1).2
    have h3 : min (r / 2) η₀ ≤ r / 2 := min_le_left _ _
    simp only [mem_Iio] at h2
    linarith
  · intro t ht
    have hm : min (r / 2) η₀ ≤ r / 2 := min_le_left _ _
    have : t ∈ Metric.ball s r := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hball this).1.2
  · rintro _ ⟨⟨y, τ⟩, ⟨hy, hτ⟩, rfl⟩
    have hm : min (r / 2) η₀ ≤ r / 2 := min_le_left _ _
    have hτb : (τ : ℝ) ∈ Metric.ball s r := by
      rw [Real.ball_eq_Ioo]
      have hτ' : |(τ : ℝ) - s| ≤ min (r / 2) η₀ := hτ
      exact ⟨by linarith [neg_abs_le ((τ : ℝ) - s)], by linarith [le_abs_self ((τ : ℝ) - s)]⟩
    have hτv : τ ∈ v := hv'v (show (τ : ℝ) ∈ v' from (hball hτb).1.1)
    exact D.domain_subset k (huv ⟨(hBu hy).1, hτv⟩)

/-- The chart box eventually lies in the domains `U_k` (`exhausts`). -/
theorem eventually_box_subset_domain_localMaps
    (D : Thm1560LocalMaps Z φ R C M a hI hIn hcompat S κ) (c : R.flow.RegularChart)
    {B : Set c.Carrier} (hB : IsCompact B) {s η : ℝ} (hJ : Icc (s - η) (s + η) ⊆ c.times)
    (hbox : chartBox c B s η ⊆ S) :
    ∀ᶠ k in atTop, chartBox c B s η ⊆ D.domain k :=
  D.exhausts _ (isCompact_chartBox c hB hJ) hbox

/-- **The kernel floor on the chart box** (`density_lower` at time shift `0`). -/
theorem eventually_kernel_floor_box_localMaps
    (D : Thm1560LocalMaps Z φ R C M a hI hIn hcompat S κ) (c : R.flow.RegularChart)
    {B : Set c.Carrier} (hB : IsCompact B) {s η : ℝ} (hJ : Icc (s - η) (s + η) ⊆ c.times)
    (hbox : chartBox c B s η ⊆ S) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ k in atTop, ∀ (σ : ℝ) (hσ : σ ∈ c.times), |σ - s| ≤ η →
      ∀ y ∈ B, c₀ ≤ (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T
        (D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) ((Z (φ (κ k))).T + σ) := by
  obtain ⟨η', hη', c₀, hc₀, hev⟩ := D.density_lower _ (isCompact_chartBox c hB hJ) hbox
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hev] with k hk σ hσ hση y hy
  have h := hk 0 ⟨by linarith, hη'.le⟩ _ (mem_chartBox c hσ hση hy)
  simpa only [RegularChart.toSpaceTime_time, add_zero] using h

/-- **The slice images are Borel.** Once the box lies in `U_k`, the map
`y ↦ ψ_k(c(y, σ))` is continuous on `B` (`slice_smooth`), so the image of the compact `B` is
compact in the Hausdorff row manifold, hence closed and Borel. -/
theorem measurableSet_image_slice_localMaps
    (D : Thm1560LocalMaps Z φ R C M a hI hIn hcompat S κ) (c : R.flow.RegularChart)
    {B : Set c.Carrier} (hB : IsCompact B) {s η σ : ℝ} (hσ : σ ∈ c.times) (hση : |σ - s| ≤ η)
    {k : ℕ} (hk : chartBox c B s η ⊆ D.domain k) :
    MeasurableSet (D.map k '' ((fun y => c.toSpaceTime (y, ⟨σ, hσ⟩)) '' B)) := by
  have hcont : ContinuousOn (fun y => D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) B :=
    (D.slice_smooth c k σ hσ).continuousOn.mono fun y hy => hk (mem_chartBox c hσ hση hy)
  rw [image_image]
  exact (hB.image_of_continuousOn hcont).isClosed.measurableSet

end Lemmas

open DifferentialGeometry.Geometry Bundle in
/-- **Joint smoothness of the row Gram reads** for local maps (copy of `thm1560RowGramSmooth`;
the chart time lies in `(a, 0)` since `U_k ⊆ S ⊆ ℛ*`). -/
theorem thm1560RowGramSmooth_localMaps :
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (S : Set R.flow.SpaceTime) (κ : ℕ → ℕ),
      StrictMono κ → ∀ D : Thm1560LocalMaps Z φ R C M a hI hIn hcompat S κ,
      ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
      ∀ k, M ≤ κ k →
        ContDiffOn ℝ ∞
          (lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (D.map k) c c')
          (lrstChartRegion c c' (D.domain k)) := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat S κ hκ D c c' hc' k hk
  set Zk := Z (φ (κ k)) with hZk
  set Ψ := lrstRead (D.map k) Zk.p c c' with hΨ
  have hJ := D.joint_smooth c k c' hc'
  have hO := isOpen_lrstChartRegion₀ c c' (D.domain_open k)
  have hlt' : Zk.shiftStart < a := by
    have h := hlt (κ k - M)
    rwa [Nat.sub_add_cancel hk] at h
  intro q hq
  obtain ⟨hq1, hq2, hq3⟩ := hq
  have hσ : q.1 ∈ Ioo a 0 := by
    obtain ⟨hsw, -⟩ := D.S_subset (D.domain_subset k (hq3 (interior_subset hq1)))
    simpa only [RegularChart.toSpaceTime_time] using hsw
  have hp₀ : (q.1, q.2.1) ∈ lrstChartRegion₀ c c' (D.domain k) := ⟨hq1, hq2, hq3⟩
  have hF := (hJ _ hp₀).contMDiffAt (hO.mem_nhds hp₀)
  have htime : Zk.T + (q.1, q.2.1).1 ∈ Ioo (splittingStart Zk.T Zk.tolerance 1) Zk.T := by
    rw [LimitRow.shiftStart_eq] at hlt'
    exact ⟨by simp only; linarith [hσ.1], by simp only; linarith [hσ.2]⟩
  have hB := contDiffAt_pullbackMetricCoefficients_partial Zk.isSolutionOn.smoothMetric
    isOpen_Ioo Zk.regularSlab Zk.T hF htime
  have hcomp := ((hB.comp q (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    ).clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hev : ∀ᶠ x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) in 𝓝 q, x.1 ∈ interior c.times :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hq1)
  filter_upwards [hev] with x hx
  have hx' : x.1 ∈ c.times := interior_subset hx
  simp only [lrstRowMetricCoord, hx', ↓reduceDIte, Function.comp_apply,
    pullbackMetricCoefficients_apply, lrstRead_slice_eq _ _ c c' hx']
  rfl

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry in
/-- **Uniform convergence of `|Ric|²` along local maps** (copy of
`thm1560RowRicciNormChart_of_rowGramSmooth`). -/
theorem thm1560RowRicciNormChart_localMaps :
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (S : Set R.flow.SpaceTime) (κ : ℕ → ℕ),
      StrictMono κ → ∀ D : Thm1560LocalMaps Z φ R C M a hI hIn hcompat S κ,
      ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
      ∀ K ⊆ lrstChartRegion₀ c c' (S), IsCompact K →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ q ∈ K, ∀ hq : q.1 ∈ c.times,
        |normSq0S ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
            (D.map k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩))) 2
            (metricRicciAt ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
              (D.map k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)))) -
          normSq0S (c.metric q.1) (c'.symm q.2) 2
            (metricRicciAt (c.metric q.1) (c'.symm q.2))| < ε := by
  classical
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat S κ hκ D c c' hc' K hKsub hKc ε hε
  rcases K.eq_empty_or_nonempty with hK0 | ⟨q₀, hq₀⟩
  · exact Eventually.of_forall fun k q hq => absurd (hK0 ▸ hq) (notMem_empty q)
  have hq₀t : q₀.1 ∈ c.times := interior_subset (hKsub hq₀).1
  have hd : c.dim = Module.finrank ℝ E :=
    D.dim_eq c (c'.symm q₀.2, ⟨q₀.1, hq₀t⟩) ((hKsub hq₀).2.2 hq₀t)
  have hdimV : Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hmd : c'.MDifferentiable (𝓡 c.dim) (𝓡 c.dim) := mdifferentiable_of_mem_atlas hc'
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  -- a slab `[c₁, d₁]` of chart times whose interior contains the times of `K`
  have hKt : IsCompact (Prod.fst '' K) := hKc.image continuous_fst
  obtain ⟨t₀, ht₀⟩ := hKt.exists_isLeast ⟨q₀.1, q₀, hq₀, rfl⟩
  obtain ⟨t₁, ht₁⟩ := hKt.exists_isGreatest ⟨q₀.1, q₀, hq₀, rfl⟩
  have hint : ∀ t ∈ Prod.fst '' K, t ∈ interior c.times := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hKsub hq).1
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.1 isOpen_interior t₀ (hint t₀ ht₀.1)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 isOpen_interior t₁ (hint t₁ ht₁.1)
  have hc₁ : t₀ - δ₀ / 2 ∈ c.times := interior_subset (hball₀ (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩))
  have hd₁ : t₁ + δ₁ / 2 ∈ c.times := interior_subset (hball₁ (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩))
  have ht01 : t₀ ≤ t₁ := ht₀.2 ht₁.1
  have hcd : t₀ - δ₀ / 2 < t₁ + δ₁ / 2 := by linarith
  have hslab : Icc (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ⊆ c.times := c.ordConnected_times.out hc₁ hd₁
  have hSol := c.isRicciFlowOn.isSolutionOn_closed hcd hslab
  have hP : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2)
      (Ioo (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ×ˢ c'.target) :=
    ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric isOpen_Ioo
      (fun t ht => ht) c'.open_target hcs
  -- the index `N` with the chart image of `K` in `U_N`
  set d₀ := c.toSpaceTime (c'.symm q₀.2, ⟨q₀.1, hq₀t⟩) with hd₀
  have hrc : ContinuousOn (lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c') K :=
    (continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
      ⟨interior_subset (hKsub hq).1, (hKsub hq).2.1⟩
  have hKst : lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' K ⊆
      S := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKsub hq)).2.2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (D.exhausts _ (hKc.image_of_continuousOn hrc) hKst)
  set N := max N₀ M with hN
  set U₀ := lrstChartRegion₀ c c' (D.domain N) ∩
    (Ioo (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin c.dim)))) with hU₀
  have hU₀o : IsOpen U₀ :=
    (isOpen_lrstChartRegion₀ c c' (D.domain_open N)).inter (isOpen_Ioo.prod isOpen_univ)
  have hKU₀ : K ⊆ U₀ := by
    intro q hq
    have hdom := hN₀ N (le_max_left _ _) ⟨q, hq, rfl⟩
    refine ⟨(mem_lrstChartRegion₀_iff c c' d₀ _ q).2 ⟨(hKsub hq).1, (hKsub hq).2.1, hdom⟩,
      ⟨?_, ?_⟩, mem_univ _⟩
    · linarith [ht₀.2 ⟨q, hq, rfl⟩]
    · linarith [ht₁.2 ⟨q, hq, rfl⟩]
  have hU₀sub (n : ℕ) : U₀ ⊆ lrstChartRegion₀ c c' (D.domain (n + N)) := fun q hq =>
    ⟨hq.1.1, hq.1.2.1, fun h => D.domain_mono (by omega) (hq.1.2.2 h)⟩
  have hU₀P : U₀ ⊆ Ioo (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ×ˢ c'.target := fun q hq =>
    ⟨hq.2.1, hq.1.2.1⟩
  have hU₀R : U₀ ⊆ lrstChartRegion₀ c c' (S) :=
    fun q hq => ⟨hq.1.1, hq.1.2.1, fun h => D.domain_subset N (hq.1.2.2 h)⟩
  -- the row and limit Gram matrices
  set bas := chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) with hbas
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) → ℝ, F = fun n =>
        lrstRowMetricCoord (Z (φ (κ (n + N)))).S.base.metric (Z (φ (κ (n + N)))).T
          (D.map (n + N)) c c' := ⟨_, rfl⟩
  have hFs (n : ℕ) : ContDiffOn ℝ ∞ (F n) (lrstChartRegion c c' (D.domain (n + N))) := by
    rw [hFdef]
    exact thm1560RowGramSmooth_localMaps Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat S κ hκ D c c'
      hc' (n + N)
      ((le_max_right N₀ M).trans ((Nat.le_add_left N n).trans (hκ.id_le _)))
  set G : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → Fin (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin c.dim))) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
    fun n q i j => F n (q.1, q.2, bas i, bas j) with hG
  have hF₀O : ContDiffOn ℝ ∞ (lrstChartMetricCoord c c')
      ((fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹' U₀) := by
    have h1 := (hP.mono hU₀P).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun x hx => hx) (s := (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹' U₀)
    exact (h1.clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).clm_apply
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  set G₀ : ℝ × EuclideanSpace ℝ (Fin c.dim) → Fin (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin c.dim))) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
    fun q i j => lrstChartMetricCoord c c' (q.1, q.2, bas i, bas j) with hG₀
  have hG₀eq (t : ℝ) : (fun y => G₀ (t, y)) =
      coefficientGram (pullbackMetricCoefficients (c.metric t) c'.symm) := by
    funext y i j
    rfl
  have hGs (n : ℕ) : ContDiffOn ℝ ∞ (G n) U₀ := by
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    refine (hFs n).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun q hq => ?_
    exact hU₀sub n hq
  have hG₀s : ContDiffOn ℝ ∞ G₀ U₀ := by
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    exact hF₀O.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun q hq => hq
  -- `C^∞` convergence of the Gram matrices on `U₀`
  have hconv : MapCInfConvergenceOnCompacts U₀ G G₀ :=
    mapCInfConvergence_gram_of_reads (F := F) (F₀ := lrstChartMetricCoord c c') hU₀o
      (fun n => (hFs n).mono fun x hx => hU₀sub n hx) hF₀O
      fun S hSc hSO p => by
        rw [hFdef]
        exact (D.joint_metric c c' hc' S hSc (fun x hx => hU₀R (hSO hx)) p).comp_subseq
          (φ := fun n => n + N) (fun x y h => Nat.add_lt_add_right h N)
  -- uniform convergence of `ricNormJet` of the spatial two-jets on `K`
  have hd₀ : ∀ q ∈ K, (Matrix.of (jet2 (fun y => G₀ (q.1, y)) q.2).1).det ≠ 0 := by
    intro q hq
    rw [hG₀eq q.1]
    exact ChartScalar.det_coefficientGram_ne_zero' fun v hv =>
      pullbackMetricCoefficients_pos (c.metric q.1) (hmd.symm.mfderiv_injective (hKsub hq).2.1) hv
  obtain ⟨n₀, hn₀⟩ := eventually_ricNormJet_close hU₀o hKc hKU₀ hGs hG₀s hconv hd₀ hε
  refine eventually_atTop.2 ⟨n₀ + N, fun k hk q hq hq1 => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + N := ⟨k - N, by omega⟩
  obtain ⟨hdetn, hclose⟩ := hn₀ n (by omega) q hq
  -- the row side
  set g := (Z (φ (κ (n + N)))).S.base.metric ((Z (φ (κ (n + N)))).T + q.1) with hg
  set Ψ : EuclideanSpace ℝ (Fin c.dim) → (Z (φ (κ (n + N)))).M :=
    fun y => D.map (n + N) (c.toSpaceTime (c'.symm y, ⟨q.1, hq1⟩)) with hΨ
  have hGΨ : coefficientGram (pullbackMetricCoefficients g Ψ) = fun y => G n (q.1, y) := by
    funext y i j
    simp only [hG, hFdef, lrstRowMetricCoord, hq1, ↓reduceDIte, coefficientGram_apply,
      pullbackMetricCoefficients_apply]
    rfl
  have hsl : IsOpen {y : EuclideanSpace ℝ (Fin c.dim) | (q.1, y) ∈ U₀} :=
    hU₀o.preimage (continuous_const.prodMk continuous_id)
  have hGnc : ContinuousOn (fun y => G n (q.1, y)) {y | (q.1, y) ∈ U₀} :=
    (hGs n).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => hy
  have hΨs : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ Ψ {y | (q.1, y) ∈ U₀} :=
    (D.slice_smooth c (n + N) q.1 hq1).comp (hcs.mono fun y hy => (hU₀sub n hy).2.1)
      fun y hy => (hU₀sub n hy).2.2 hq1
  have hrow := normSq_ricci_eq_ricNormJet_of_det g hsl hGΨ hGnc hΨs hdimV (hKU₀ hq) hdetn
  -- the limit side
  have hlimf := normSq_ricci_eq_ricNormJet (c.metric q.1) c'.open_target hcs
    (fun y hy => hmd.symm.mfderiv_injective hy) rfl (hKsub hq).2.1
  have e1 : normSq0S g (D.map (n + N) (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq1⟩))) 2
      (metricRicciAt g (D.map (n + N) (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq1⟩)))) =
      ricNormJet _ (jet2 (fun y => G n (q.1, y)) q.2) := hrow
  have e2 : normSq0S (c.metric q.1) (c'.symm q.2) 2 (metricRicciAt (c.metric q.1) (c'.symm q.2)) =
      ricNormJet _ (jet2 (fun y => G₀ (q.1, y)) q.2) := by
    rw [hG₀eq q.1]
    exact hlimf
  rw [e1, e2]
  exact hclose

/-- **The Ricci floor of Theorem 15.60 for local maps** (copy of
`thm1560RicciFloor_of_rowRicciNorm`). -/
theorem thm1560RicciFloor_localMaps :
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (S : Set R.flow.SpaceTime) (κ : ℕ → ℕ),
      StrictMono κ → ∀ D : Thm1560LocalMaps Z φ R C M a hI hIn hcompat S κ,
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ interior c.times) (p : c.Carrier),
        c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ S →
        metricRicciAt (c.metric s) p ≠ 0 →
        ∃ U ∈ 𝓝 p, ∃ η : ℝ, 0 < η ∧ ∃ m : ℝ, 0 < m ∧ ∀ᶠ k in atTop,
          ∀ (σ : ℝ) (hσ : σ ∈ c.times), |σ - s| ≤ η → ∀ y ∈ U,
            m ≤ normSq0S ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
              (D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) 2
              (metricRicciAt ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ))
                (D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩)))) := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat S κ hκ D c s hs p hx hne
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hc'
  have hc'a : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ p
  have hps : p ∈ c'.source := mem_chart_source _ p
  set q₀ := c' p with hq₀
  have hq₀t : q₀ ∈ c'.target := c'.map_source hps
  have hq₀p : c'.symm q₀ = p := c'.left_inv hps
  obtain ⟨f, hf⟩ : ∃ f : ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ, f = fun q =>
      normSq0S (c.metric q.1) (c'.symm q.2) 2 (metricRicciAt (c.metric q.1) (c'.symm q.2)) :=
    ⟨_, rfl⟩
  have hfc : ContinuousAt f (s, q₀) := by
    have h1 := RegularChart.continuousAt_normSq_ricci c hs p
    have h2 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c'.symm q.2))
        (s, q₀) :=
      continuousAt_fst.prodMk
        (ContinuousAt.comp (x := (s, q₀)) (c'.continuousAt_symm hq₀t) continuousAt_snd)
    rw [← hq₀p] at h1
    rw [hf]
    exact ContinuousAt.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c'.symm q.2))
      h1 h2
  have hpos : 0 < f (s, q₀) := by
    have hf0 : f (s, q₀) = normSq0S (c.metric s) p 2 (metricRicciAt (c.metric s) p) := by
      rw [hf]
      dsimp only
      rw [hq₀p]
    rw [hf0]
    exact lt_of_le_of_ne (normSq0S_nonneg _ _ _ _)
      (fun h0 => hne ((normSq0S_eq_zero_iff _ _ _ _).1 h0.symm))
  set m := f (s, q₀) / 4 with hm
  have hm0 : 0 < m := by positivity
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff.1 (hfc.eventually (lt_mem_nhds
    (show 2 * m < f (s, q₀) by linarith)))
  obtain ⟨B, -, hBp, -, η₁, hη₁, -, -, hJ, hbox⟩ :=
    exists_compact_box_localMaps D c hs p hx (c'.open_source.mem_nhds hps) one_pos
  have hO : IsOpen (c'.target ∩ c'.symm ⁻¹' interior B) :=
    c'.isOpen_inter_preimage_symm isOpen_interior
  have hq₀O : q₀ ∈ c'.target ∩ c'.symm ⁻¹' interior B :=
    ⟨hq₀t, by rw [mem_preimage, hq₀p]; exact mem_interior_iff_mem_nhds.2 hBp⟩
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hq₀O)
  set r := min r₁ (ε / 2) with hr
  have hr0 : 0 < r := lt_min hr₁ (by linarith)
  set η := min η₁ (ε / 2) with hηdef
  have hη0 : 0 < η := lt_min hη₁ (by linarith)
  set K := Icc (s - η) (s + η) ×ˢ Metric.closedBall q₀ r with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKO : ∀ q ∈ K, q.2 ∈ c'.target ∩ c'.symm ⁻¹' interior B := fun q hq =>
    hr₁O (Metric.closedBall_subset_closedBall (min_le_left _ _) hq.2)
  have hKη : ∀ q ∈ K, |q.1 - s| ≤ η := fun q hq =>
    abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have hKsub : K ⊆ lrstChartRegion₀ c c' (S) := by
    intro q hq
    have hq1 : |q.1 - s| ≤ η₁ := (hKη q hq).trans (min_le_left _ _)
    refine ⟨hJ ⟨by linarith [(abs_le.1 hq1).1], by linarith [(abs_le.1 hq1).2]⟩,
      (hKO q hq).1, fun h1 => hbox (mem_chartBox c h1 hq1 (interior_subset (hKO q hq).2))⟩
  have hKf : ∀ q ∈ K, 2 * m < f q := by
    intro q hq
    apply hεf
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
    have h2 : dist q.2 q₀ ≤ r := hq.2
    constructor
    · linarith [hKη q hq, min_le_right η₁ (ε / 2)]
    · linarith [min_le_right r₁ (ε / 2)]
  have hU : c'.source ∩ c' ⁻¹' Metric.ball q₀ r ∈ 𝓝 p :=
    inter_mem (c'.open_source.mem_nhds hps)
      ((c'.continuousAt hps).preimage_mem_nhds (Metric.ball_mem_nhds _ hr0))
  refine ⟨_, hU, η, hη0, m, hm0, ?_⟩
  filter_upwards [thm1560RowRicciNormChart_localMaps Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
    S κ hκ D c c' hc'a K hKsub hKc
    m hm0] with k hk σ hσ hση y hy
  have hqK : (σ, c' y) ∈ K := ⟨⟨by linarith [neg_abs_le (σ - s)], by
    linarith [le_abs_self (σ - s)]⟩, Metric.ball_subset_closedBall hy.2⟩
  have h1 := hk (σ, c' y) hqK hσ
  have h2 := hKf _ hqK
  have hy' : c'.symm (c' y) = y := c'.left_inv hy.1
  rw [hf] at h2
  dsimp only at h2
  rw [hy'] at h1 h2
  linarith [(abs_lt.1 h1).1]

/-- **The volume floor of the slice images for local maps** (copy of
`thm1560SliceVolumeFloor`). -/
theorem thm1560SliceVolumeFloor_localMaps :
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (S : Set R.flow.SpaceTime) (κ : ℕ → ℕ),
      StrictMono κ → ∀ D : Thm1560LocalMaps Z φ R C M a hI hIn hcompat S κ,
      ∀ (c : R.flow.RegularChart) (s η : ℝ), 0 < η → Icc (s - η) (s + η) ⊆ interior c.times →
      ∀ B : Set c.Carrier, IsCompact B → (interior B).Nonempty →
        (∀ (σ : ℝ) (hσ : σ ∈ c.times), |σ - s| ≤ η → ∀ y ∈ B,
          c.toSpaceTime (y, ⟨σ, hσ⟩) ∈ S) →
        ∃ v : ℝ≥0∞, 0 < v ∧ ∀ᶠ k in atTop,
          ∀ (σ : ℝ) (hσ : σ ∈ c.times), |σ - s| ≤ η →
            v ≤ RicciFlow.Analysis.Heat.Evolving.sliceVolume
              (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ)
              (D.map k '' ((fun y => c.toSpaceTime (y, ⟨σ, hσ⟩)) '' B)) := by
  classical
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat S κ hκ D c s η hη hJ B hBc hBint hbox
  obtain ⟨p, hp⟩ := hBint
  have hJ' : Icc (s - η) (s + η) ⊆ c.times := hJ.trans interior_subset
  have hs : s ∈ c.times := hJ' ⟨by linarith, by linarith⟩
  have hss : |s - s| ≤ η := by rw [sub_self, abs_zero]; exact hη.le
  have hd : c.dim = Module.finrank ℝ E :=
    D.dim_eq c (p, ⟨s, hs⟩) (hbox s hs hss p (interior_subset hp))
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hc'
  have hc'a : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ p
  have hps : p ∈ c'.source := mem_chart_source _ p
  set q₀ := c' p with hq₀
  have hq₀t : q₀ ∈ c'.target := c'.map_source hps
  have hO : IsOpen (c'.target ∩ c'.symm ⁻¹' interior B) :=
    c'.isOpen_inter_preimage_symm isOpen_interior
  have hq₀O : q₀ ∈ c'.target ∩ c'.symm ⁻¹' interior B := by
    refine ⟨hq₀t, ?_⟩
    change c'.symm (c' p) ∈ interior B
    rw [c'.left_inv hps]
    exact hp
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hq₀O)
  set L := Metric.closedBall q₀ r with hL
  have hLc : IsCompact L := isCompact_closedBall q₀ r
  have hLt : L ⊆ c'.target := fun z hz => (hrO hz).1
  have hLB : ∀ z ∈ L, c'.symm z ∈ B := fun z hz => interior_subset (hrO hz).2
  -- the identification `e : E ≃ ℝ^{dim}` and the scale `sc`
  have hfr : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) := by
    rw [finrank_euclideanSpace_fin, hd]
  set e : E ≃L[ℝ] EuclideanSpace ℝ (Fin c.dim) :=
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.modelEquiv hfr with he
  let β := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  set sc : ℝ := (1 + ∑ i, ‖e (β i)‖)⁻¹ with hsc
  have hsc0 : 0 < sc := by positivity
  have heβ (i) : sc • e (β i) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hsc0.le, hsc,
      inv_mul_le_iff₀ (by positivity)]
    have := Finset.single_le_sum (f := fun i => ‖e (β i)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  set Bp : Set E := e ⁻¹' L with hBp
  have hBpc : IsCompact Bp := e.toHomeomorph.isCompact_preimage.mpr hLc
  have hBpm : MeasurableSet Bp := hBpc.measurableSet
  have hBp0 : 0 < modelHaar (E := E) Bp := by
    have hop : IsOpen (e ⁻¹' Metric.ball q₀ r) := Metric.isOpen_ball.preimage e.continuous
    have hne : (e ⁻¹' Metric.ball q₀ r).Nonempty :=
      ⟨e.symm q₀, by simp [Metric.mem_ball, hr]⟩
    exact (hop.measure_pos (modelHaar (E := E)) hne).trans_le
      (measure_mono (preimage_mono Metric.ball_subset_closedBall))
  -- the limit Gram matrices, reindexed to `Fin (dim E)`
  set σi : Fin (Module.finrank ℝ E) ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    finCongr hfr with hσi
  have heβ' (i) : e (β i) = DifferentialGeometry.Tensor.Coordinates.chartModelBasis
      (EuclideanSpace ℝ (Fin c.dim)) (σi i) :=
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.modelEquiv_basis hfr i
  set H : ℝ × E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun x i j => lrstChartMetricCoord c c' (x.1, e x.2, e (β i), e (β j)) with hH
  set Q := Icc (s - η) (s + η) ×ˢ Bp with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod hBpc
  have hQne : Q.Nonempty := ⟨(s, e.symm q₀), ⟨by linarith, by linarith⟩,
    by simp [hBp, hL, hr.le]⟩
  have hHc : ContinuousOn H Q := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have h1 := RegularChart.continuousOn_lrstChartMetricCoord c (by linarith : s - η < s + η)
      hJ' p (σi i) (σi j)
    have h2 : ContinuousOn (fun x : ℝ × E => (x.1, e x.2)) Q :=
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)).continuousOn
    refine (h1.comp h2 fun x hx => ⟨hx.1, hLt hx.2⟩).congr fun x _ => ?_
    simp only [hH, Function.comp_apply, heβ']
    rfl
  have hdetc : ContinuousOn (fun x => Real.sqrt (Matrix.of (H x)).det) Q :=
    Real.continuous_sqrt.comp_continuousOn
      ((Continuous.matrix_det (by exact continuous_id)).comp_continuousOn hHc)
  have hdetpos : ∀ x ∈ Q, 0 < Real.sqrt (Matrix.of (H x)).det := by
    intro x hx
    have hxt : e x.2 ∈ c'.target := hLt hx.2
    have hpd := RicciFlow.Analysis.Manifold.ParamDensityTransfer.paramDensity_pos_of_injective
      (c.metric x.1) c'.symm (w := e x.2) (by
        have hext : e x.2 ∈ (extChartAt (𝓡 c.dim) p).target := by
          rw [extChartAt_target]
          exact ⟨hxt, mem_range_self _⟩
        exact Geometry.MetricSmoothing.injective_mfderiv_extChartAt_symm (I := 𝓡 c.dim) p hext)
    rw [paramDensity_apply, ← Matrix.det_submatrix_equiv_self σi] at hpd
    convert hpd using 3
    ext i j
    simp only [hH, Matrix.of_apply, Matrix.submatrix_apply, heβ']
    rfl
  obtain ⟨x₁, hx₁, hmin⟩ := hQc.exists_isMinOn hQne hdetc
  set m := Real.sqrt (Matrix.of (H x₁)).det with hm
  have hm0 : 0 < m := hdetpos x₁ hx₁
  have hSc : IsCompact (H '' Q) := hQc.image_of_continuousOn hHc
  obtain ⟨ρ, hρ, hρc⟩ := exists_sqrtDet_close hSc (δ := m / 2) (by positivity)
  -- the joint `C⁰` convergence of the Gram coefficients on the chart box
  set K4 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) :=
    Icc (s - η) (s + η) ×ˢ (L ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) with hK4
  have hK4c : IsCompact K4 :=
    isCompact_Icc.prod (hLc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hK4sub : K4 ⊆ lrstChartRegion c c' (S) := by
    intro q hq
    have hq1 : |q.1 - s| ≤ η := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    exact ⟨hJ hq.1, hLt hq.2.1, fun h => hbox q.1 h hq1 _ (hLB _ hq.2.1)⟩
  obtain ⟨k0, hk0⟩ := D.joint_metric c c' hc'a K4 hK4c hK4sub 0 (ρ * (sc * sc)) (by positivity)
  have hboxset : chartBox c B s η ⊆ S := by
    rintro _ ⟨⟨y, τ⟩, ⟨hy, hτ⟩, rfl⟩
    exact hbox τ τ.2 hτ y hy
  refine ⟨ENNReal.ofReal (m / 2) * modelHaar (E := E) Bp,
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hBp0.ne', ?_⟩
  filter_upwards [eventually_box_subset_domain_localMaps D c hBc hJ' hboxset,
    eventually_ge_atTop k0]
    with k hdom hk σ hσ hση
  have hσI : σ ∈ Icc (s - η) (s + η) :=
    ⟨by linarith [neg_abs_le (σ - s)], by linarith [le_abs_self (σ - s)]⟩
  set g := (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ) with hg
  set fk : E → (Z (φ (κ k))).M := fun w => D.map k (c.toSpaceTime (c'.symm (e w), ⟨σ, hσ⟩))
    with hfk
  set W := c'.target ∩ c'.symm ⁻¹' {y | c.toSpaceTime (y, ⟨σ, hσ⟩) ∈ D.domain k} with hW
  have hWo : IsOpen W :=
    c'.isOpen_inter_preimage_symm
      ((D.domain_open k).preimage (LimitRowSpacetimeMaps.continuous_chartSlice c hσ))
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target := contMDiffOn_chart_symm
  have hhs : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (fun q => D.map k (c.toSpaceTime (c'.symm q, ⟨σ, hσ⟩))) W :=
    (D.slice_smooth c k σ hσ).comp (hcs.mono inter_subset_left) (fun q hq => hq.2)
  have hfks : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fk (e ⁻¹' W) :=
    hhs.comp e.contDiff.contMDiff.contMDiffOn (fun w hw => hw)
  have hBW : Bp ⊆ e ⁻¹' W := fun w hw =>
    ⟨hLt hw, hdom (mem_chartBox c hσ hση (hLB _ hw))⟩
  have hci : InjOn c'.symm L := c'.symm.injOn.mono (by rw [c'.symm_source]; exact hLt)
  have hinj : InjOn fk Bp := by
    intro w₁ h₁ w₂ h₂ h12
    have h := D.injOn k _ (hBW h₁).2 _ (hBW h₂).2 rfl h12
    have h' := congrArg Prod.fst (c.injective_toSpaceTime h)
    exact e.injective (hci h₁ h₂ h')
  have hsubimg : fk '' Bp ⊆ D.map k '' ((fun y => c.toSpaceTime (y, ⟨σ, hσ⟩)) '' B) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, ⟨c'.symm (e w), hLB _ hw, rfl⟩, rfl⟩
  have hvol : RicciFlow.Analysis.Heat.Evolving.sliceVolume
      (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ) (fk '' Bp) =
      ∫⁻ w in Bp, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g fk w) ∂modelHaar (E := E) := by
    have h := lintegral_image_compact_eq g (hWo.preimage e.continuous) hBpc hBW
      (hfks.of_le (by simp)) hinj (fun _ => 1)
    simp only [mul_one, setLIntegral_one] at h
    rw [sliceVolume]
    exact h
  -- the pulled back Gram matrix in the parameter `w`
  have hP : ∀ w ∈ Bp, ∀ i j, paramGramMatrix (I := 𝓘(ℝ, E)) g fk w i j =
      rowSliceMetricCoord g (fun y => D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) c'
        (e w, e (β i), e (β j)) := by
    intro w hw i j
    have hw' : w ∈ e ⁻¹' W := hBW hw
    have hh : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E)
        (fun q => D.map k (c.toSpaceTime (c'.symm q, ⟨σ, hσ⟩))) (e w) :=
      (hhs.contMDiffAt (hWo.mem_nhds hw')).mdifferentiableAt (by simp)
    have hem : MDifferentiableAt 𝓘(ℝ, E) (𝓡 c.dim) e w :=
      (e.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hd' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) fk w =
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun q => D.map k (c.toSpaceTime (c'.symm q, ⟨σ, hσ⟩)))
          (e w)).comp (e : E →L[ℝ] EuclideanSpace ℝ (Fin c.dim)) := by
      rw [show fk = (fun q => D.map k (c.toSpaceTime (c'.symm q, ⟨σ, hσ⟩))) ∘ e from rfl,
        mfderiv_comp w hh hem, mfderiv_eq_fderiv, e.fderiv]
      ext v
      rfl
    rw [paramGramMatrix_apply, hd']
    rfl
  have hpt : ∀ w ∈ Bp, ENNReal.ofReal (m / 2) ≤
      ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g fk w) := by
    intro w hw
    have hwL : e w ∈ L := hw
    have hxQ : (σ, w) ∈ Q := ⟨hσI, hw⟩
    have hclose := hρc (H (σ, w)) ⟨(σ, w), hxQ, rfl⟩ (paramGramMatrix (I := 𝓘(ℝ, E)) g fk w)
      (fun i j => by
        rw [hP w hw i j]
        have h1 := hk0 k hk 0 le_rfl (σ, e w, sc • e (β i), sc • e (β j))
          ⟨hσI, hwL, heβ i, heβ j⟩
        simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
        simp only [lrstRowMetricCoord, hσ, ↓reduceDIte] at h1
        change |rowSliceMetricCoord g (fun y => D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) c'
            (e w, sc • e (β i), sc • e (β j)) -
          sliceMetricCoord (c.metric σ) c' (e w, sc • e (β i), sc • e (β j))| ≤
            ρ * (sc * sc) at h1
        rw [rowSliceMetricCoord_smul, sliceMetricCoord_smul, ← mul_sub, abs_mul,
          abs_of_pos (by positivity)] at h1
        have hss' : 0 < sc * sc := by positivity
        change |rowSliceMetricCoord g (fun y => D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) c'
            (e w, e (β i), e (β j)) -
          sliceMetricCoord (c.metric σ) c' (e w, e (β i), e (β j))| ≤ ρ
        nlinarith)
    have hmx : m ≤ Real.sqrt (Matrix.of (H (σ, w))).det := hmin hxQ
    rw [paramDensity_apply]
    apply ENNReal.ofReal_le_ofReal
    have := (abs_le.1 hclose).1
    change -(m / 2) ≤ Real.sqrt (paramGramMatrix (I := 𝓘(ℝ, E)) g fk w).det -
      Real.sqrt (Matrix.of (H (σ, w))).det at this
    linarith
  calc ENNReal.ofReal (m / 2) * modelHaar (E := E) Bp
      = ∫⁻ _w in Bp, ENNReal.ofReal (m / 2) ∂modelHaar (E := E) :=
        (setLIntegral_const Bp _).symm
    _ ≤ ∫⁻ w in Bp, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g fk w)
        ∂modelHaar (E := E) := setLIntegral_mono' hBpm hpt
    _ = RicciFlow.Analysis.Heat.Evolving.sliceVolume
        (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ) (fk '' Bp) := hvol.symm
    _ ≤ _ := measure_mono hsubimg

/-- **The Ricci energy detects `Ric_∞ ≠ 0`, for local maps** (copy of
`thm1560RicciEnergyDetects_of_floors`, with both floors proved). -/
theorem thm1560RicciEnergyDetects_localMaps :
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (S : Set R.flow.SpaceTime) (κ : ℕ → ℕ),
      StrictMono κ → Thm1560LocalMaps Z φ R C M a hI hIn hcompat S κ →
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ interior c.times) (p : c.Carrier),
        c.toSpaceTime (p, ⟨s, interior_subset hs⟩) ∈ S →
        metricRicciAt (c.metric s) p ≠ 0 →
        ∃ t₁ t₂ : ℝ, t₂ < 0 ∧ ∃ δ : ℝ≥0∞, 0 < δ ∧
          ∀ᶠ k in atTop, δ ≤ thm1560RicciEnergyOn (Z (φ (κ k))) t₁ t₂ := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat S κ hκ D c s hs p hx hne
  obtain ⟨U, hU, ηR, hηR, m, hm, hevR⟩ :=
    thm1560RicciFloor_localMaps Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat S κ hκ D c s hs p hx hne
  obtain ⟨B, hBc, hBp, hBU, η, hη, hηη, hs0, hJ, hbox⟩ :=
    exists_compact_box_localMaps D c hs p hx hU hηR
  have hJ' : Icc (s - η) (s + η) ⊆ c.times := hJ.trans interior_subset
  have hBint : (interior B).Nonempty := ⟨p, mem_interior_iff_mem_nhds.2 hBp⟩
  obtain ⟨v, hv, hevV⟩ := thm1560SliceVolumeFloor_localMaps Y Z hlim φ R C hZ a M hlt hS hI hIn
    hcompat S κ hκ D c s η hη hJ
    B hBc hBint fun σ hσ hση y hy => hbox (mem_chartBox c hσ hση hy)
  obtain ⟨c₀, hc₀, hevK⟩ := eventually_kernel_floor_box_localMaps D c hBc hJ' hbox
  have hevD := eventually_box_subset_domain_localMaps D c hBc hJ' hbox
  set δ₀ : ℝ≥0∞ := ENNReal.ofReal m * (ENNReal.ofReal c₀ * v) with hδ₀
  have hδ₀0 : δ₀ ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 hm).ne' (mul_ne_zero (ENNReal.ofReal_pos.2 hc₀).ne' hv.ne')
  refine ⟨s - η, s + η, hs0, δ₀ * ENNReal.ofReal (2 * η),
    pos_iff_ne_zero.2 (mul_ne_zero hδ₀0 (ENNReal.ofReal_pos.2 (by linarith)).ne'), ?_⟩
  filter_upwards [hevR, hevV, hevK, hevD] with k hkR hkV hkK hkD
  set X := Z (φ (κ k)) with hX
  -- the pointwise lower bound on each slice
  have hslice : ∀ σ : ℝ, |σ - s| ≤ η → δ₀ ≤
      ∫⁻ x, ENNReal.ofReal (normSq0S (X.S.base.metric (X.T + σ)) x 2
        (metricRicciAt (X.S.base.metric (X.T + σ)) x))
        ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) := by
    intro σ hση
    have hσ : σ ∈ c.times :=
      hJ' ⟨by linarith [neg_abs_le (σ - s)], by linarith [le_abs_self (σ - s)]⟩
    have hσ0 : σ < 0 := by linarith [le_abs_self (σ - s)]
    set A := D.map k '' ((fun y => c.toSpaceTime (y, ⟨σ, hσ⟩)) '' B) with hA
    have hAm : MeasurableSet A := measurableSet_image_slice_localMaps D c hBc hσ hση hkD
    have hne' : X.T + σ ≠ X.T := by linarith
    set μ := RicciFlow.Analysis.Heat.Evolving.sliceVolume X.S.base.metric (X.T + σ) with hμ
    have hν : conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) =
        μ.withDensity
          (fun y => ENNReal.ofReal (X.K X.p X.T y (X.T + σ))) := by
      simp only [conjugateKernelMeasure, hne', ↓reduceIte, hμ]
    have hνA : ENNReal.ofReal c₀ * v ≤
        conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) A := by
      rw [hν, withDensity_apply _ hAm]
      calc ENNReal.ofReal c₀ * v
          ≤ ENNReal.ofReal c₀ * μ A := by
            gcongr
            exact hkV σ hσ hση
        _ = ∫⁻ _x in A, ENNReal.ofReal c₀ ∂μ :=
            (setLIntegral_const A _).symm
        _ ≤ ∫⁻ y in A, ENNReal.ofReal (X.K X.p X.T y (X.T + σ)) ∂μ := by
            refine setLIntegral_mono' hAm ?_
            rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            exact ENNReal.ofReal_le_ofReal (hkK σ hσ hση y hy)
    calc δ₀ ≤ ENNReal.ofReal m *
          conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) A := by
          rw [hδ₀]
          gcongr
      _ = ∫⁻ _x in A, ENNReal.ofReal m
            ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) :=
          (setLIntegral_const A _).symm
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (normSq0S (X.S.base.metric (X.T + σ)) x 2
            (metricRicciAt (X.S.base.metric (X.T + σ)) x))
            ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + σ) := by
          refine setLIntegral_mono' hAm ?_
          rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ENNReal.ofReal_le_ofReal (hkR σ hσ (hση.trans hηη) y (hBU hy))
      _ ≤ _ := setLIntegral_le_lintegral A _
  -- integrate over the time interval
  unfold thm1560RicciEnergyOn
  calc δ₀ * ENNReal.ofReal (2 * η)
      = ∫⁻ _t in Icc (X.T + (s - η)) (X.T + (s + η)), δ₀ := by
        rw [setLIntegral_const, Real.volume_Icc]
        congr 2
        ring
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Icc ?_
        intro t ht
        obtain ⟨σ, rfl⟩ : ∃ σ, t = X.T + σ := ⟨t - X.T, by ring⟩
        exact hslice σ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-! ## One local chart gives local maps -/

/-- **One chart `W_α` of the local charts gives local maps on `S = W_α`.** Past a threshold `N`
the map `ψ^α_k` is injective, slice-smooth and jointly smooth on the open `W_α`; take
`U_k = W_α` for `k ≥ N` and `U_k = ∅` before. The dimension field is `limitRowStarDim`. -/
theorem exists_localMaps_of_localCharts [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 κ) (α : A.ι) :
    Nonempty (Thm1560LocalMaps Z φ R C M a hI hIn hcompat (A.dom α) κ) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((A.eventually_injOn α).and
    ((A.eventually_slice_smooth α).and (A.eventually_joint_smooth α)))
  let U : ℕ → Set R.flow.SpaceTime := fun k => if N ≤ k then A.dom α else ∅
  have hUo : ∀ k, IsOpen (U k) := fun k => by
    by_cases hk : N ≤ k
    · simp only [U, hk, ite_true]
      exact A.dom_open α
    · simp only [U, hk, ite_false]
      exact isOpen_empty
  have hUs : ∀ k, U k ⊆ A.dom α := fun k => by
    by_cases hk : N ≤ k
    · simp only [U, hk, ite_true]
      exact subset_rfl
    · simp only [U, hk, ite_false]
      exact empty_subset _
  have hUN : ∀ k, N ≤ k → U k = A.dom α := fun k hk => by simp only [U, hk, ite_true]
  have hU0 : ∀ k, ¬ N ≤ k → U k = ∅ := fun k hk => by simp only [U, hk, ite_false]
  refine ⟨{
    S_subset := A.dom_subset α
    domain := U
    map := A.map α
    domain_open := hUo
    domain_mono := ?_
    domain_subset := hUs
    exhausts := ?_
    injOn := ?_
    dim_eq := fun c p hp =>
      limitRowStarDim Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat c p (A.dom_subset α hp)
    slice_smooth := ?_
    joint_smooth := ?_
    joint_metric := A.joint_metric α
    density_lower := A.density_lower α }⟩
  · intro i j hij
    by_cases hi : N ≤ i
    · rw [hUN i hi, hUN j (hi.trans hij)]
    · rw [hU0 i hi]
      exact empty_subset _
  · intro K _ hK
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [hUN k hk]
    exact hK
  · intro k x hx y hy
    by_cases hk : N ≤ k
    · rw [hUN k hk] at hx hy
      exact (hN k hk).1 x hx y hy
    · rw [hU0 k hk] at hx
      exact absurd hx (notMem_empty x)
  · intro c k s hs
    by_cases hk : N ≤ k
    · rw [hUN k hk]
      exact (hN k hk).2.1 c s hs
    · rw [hU0 k hk]
      simp only [mem_empty_iff_false, ofPred_false]
      exact contMDiffOn_empty
  · intro c k c' hc'
    by_cases hk : N ≤ k
    · rw [hUN k hk]
      exact (hN k hk).2.2 c c' hc'
    · rw [hU0 k hk]
      have he : lrstChartRegion₀ c c' (∅ : Set R.flow.SpaceTime) = ∅ := by
        ext q
        simp only [lrstChartRegion₀, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hq _ h
        exact h (interior_subset hq)
      rw [he]
      exact contMDiffOn_empty

/-! ## The headline -/

/-- **Theorem 15.60, conclusion (1) (`Ric = 0` on `ℛ_{(a,0)}`), over the local charts and
`ℛ ⊆ ℛ*`.** A chart point `x` of `ℛ_{(a,0)}` is at an interior chart time and lies in `ℛ*`, so
in some chart `W_α` of local charts along `φ ∘ ns`; the local maps on `W_α` and `Ric_∞(x) ≠ 0`
would give a positive Ricci energy lower bound along `φ ∘ ns`, against (B). -/
theorem thm1560RicciFlat_of_localCharts_star
    (hlc : LimitRowLocalChartsAlongStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E) : Thm1560RicciFlatStatement.{u} E := by
  intro _ Y Z hlim hB φ R C hZ a M hlt hS c s hs p hx
  have ha : a < 0 := hx.2.1.trans hx.2.2
  have hI := fun o => hS.ordConnected_times o
  have hIn := limitRowWindow_nontrivial ha hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hIs : R.times ∈ 𝓝 s := by
    rw [hZ.2.1]
    exact Iic_mem_nhds hx.2.2
  have hint : s ∈ interior c.times := mem_interior_times_of_regularPart c hs p hIs hx.1
  by_contra hne
  obtain ⟨ns, hns, ⟨A⟩⟩ := hlc Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat id strictMono_id
  have hxs := thm1550Reg_subset_limitRowStar hstar hlim hZ hS hI hIn hcompat hx
  obtain ⟨α, hα⟩ := mem_iUnion.1 (A.cover hxs)
  obtain ⟨D⟩ := exists_localMaps_of_localCharts hlim hZ hlt hS A α
  obtain ⟨t₁, t₂, ht₂, δ, hδ, hev⟩ := thm1560RicciEnergyDetects_localMaps Y Z hlim φ R C hZ a M
    hlt hS hI hIn hcompat (A.dom α) (id ∘ ns) (strictMono_id.comp hns) D c s hint p hα hne
  have htend := (hB t₁ t₂ ht₂).comp (hZ.1.comp (strictMono_id.comp hns)).tendsto_atTop
  obtain ⟨k, hk1, hk2⟩ := (hev.and (htend.eventually (gt_mem_nhds hδ))).exists
  exact absurd hk1 (not_le.2 hk2)

end RicciFlow.Bamler.Structure
