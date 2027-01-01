/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocal

/-! # Local charts of maps into the rows, and maps on an open subset of `ℛ*`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21, local smooth convergence), in atlas form
(`thm921_atlas_of_setting_isOpen`). Add-only siblings of `LimitRowGlueLocalAtlas` and
`LimitRowSpacetimeMapsAlong'`, frozen for the Lane C glue bypass
(`the project notes`): the consumers of the glued maps need one chart at a time, so
no map injective across charts, and so no centre-of-mass gluing, is needed.

* `LimitRowLocalChartsAlong … κ`: `LimitRowGlueLocalAtlas` without `close` and `separated`;
  smoothness and injectivity hold eventually on the whole open `W_α` (not only on its compacta),
  and there are per-chart curvature-radius and conjugate-kernel floors on compacta of `W_α`.
  `LimitRowLocalChartsAlongStatement E`: along a further subsequence `σ ∘ ns` of every
  subsequence `σ`, such local charts exist (the same quantifiers as
  `LimitRowGlueLocalAtlasStatement`).
* `LimitRowMapsOn … S κ`: `LimitRowSpacetimeMapsAlong'` with `ℛ*` (`limitRowStar`) replaced by
  an open set `S ⊆ ℛ*`. `LimitRowSpacetimeMapsAlong'.toMapsOn` is the case `S = ℛ*`.
* The per-chart floor children `LimitRowLocalChartsRadiusFloorStatement`,
  `LimitRowLocalChartsDensityFloorStatement`, about one atlas member `K` (as the children of
  `limitRowGlueLocalAtlas_of_children`).

*Why the floors are true (per chart).* Fix an atlas member `K` and a compact `L ⊆ W_K`. Take a
compact neighbourhood `L'` of `L` in the open `W_K`, thickened in time along `∂_t`; it lies in
`ℛ ∩ {a < t < 0}`. Past the embedding threshold of `K`, `ψ^K_k` is smooth, injective on `W_K`
and static in time; by Theorem 9.21(a) the pulled-back metrics converge in `C^∞` on `L'`, so
`|Rm_{g_k}| ≤ 2A` on `ψ^K_k(L')` with `A = sup_{L'} |Rm_{g^∞}|`, and the `g_k(T_k + t)`-ball of a
fixed radius about `ψ^K_k x` lies in `ψ^K_k(L'_t)`; with the static time read this gives a
fixed `r > 0` below `r_Rm(ψ^K_k x, T_k + t(x))`. For the kernel floor, `v^∞ > 0` on `ℛ` (full
support of `ν^∞_s` and the strong maximum principle for `□* v^∞ = 0`), so `v^∞ ≥ 2c > 0` on
`L'`; for `|σ| ≤ η`, `(ψ^K_k x, T_k + t(x) + σ) = (ψ^K_k x', T_k + t(x'))` with `x' ∈ L'` the
worldline point, and the density convergence of Theorem 9.21(f) on `L'` gives the floor `c`.
Both constants depend on `L` only, and are chosen before `k`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The local charts -/

open scoped Classical in
/-- **Local charts of maps into the rows** (Bamler II Theorem 9.21, local form; Lane C glue
bypass note `the project notes`): a countable open cover `W_α` of `ℛ*` and maps
`ψ^α_k : X^∞ → M_{φ(κ k)}`, smooth and injective on same-time pairs of the whole open `W_α`
for large `k`, with the convergence fields of `LimitRowGlueLocalAtlas` on `W_α` and per-chart
curvature-radius and conjugate-kernel floors on compacta of `W_α`. No closeness or separation
across charts. A statement shape, not a hypothesis. -/
structure LimitRowLocalChartsAlong [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (hR : R.times = Iic 0)
    (κ : ℕ → ℕ) where
  /-- The index type of the charts. -/
  ι : Type
  /-- There are countably many charts. -/
  countable : Countable ι
  /-- The open sets `W_α`. -/
  dom : ι → Set R.flow.SpaceTime
  dom_open : ∀ α, IsOpen (dom α)
  dom_subset : ∀ α, dom α ⊆ limitRowStar Z φ R C M a hI hIn hcompat
  /-- The `W_α` cover `ℛ*`. -/
  cover : limitRowStar Z φ R C M a hI hIn hcompat ⊆ ⋃ α, dom α
  /-- The spatial parts of the local maps `x ↦ (ψ^α_k x, T_k + t(x))`. -/
  map : ι → ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M
  /-- For large `k`, the local maps are injective on same-time pairs of `W_α`. -/
  eventually_injOn : ∀ α, ∀ᶠ k in atTop, ∀ x ∈ dom α, ∀ y ∈ dom α,
    (x.time : ℝ) = y.time → map α k x = map α k y → x = y
  /-- For large `k`, the slices of the local maps are smooth on `W_α`. -/
  eventually_slice_smooth : ∀ α, ∀ᶠ k in atTop,
    ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
      ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => map α k (c.toSpaceTime (y, ⟨s, hs⟩)))
        {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ dom α}
  /-- For large `k`, the space-time reads of the local maps are smooth on `W_α`. -/
  eventually_joint_smooth : ∀ α, ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (map α k) (Z (φ (κ k))).p c c') (lrstChartRegion₀ c c' (dom α))
  /-- `(ψ^α_k)^* g_k(T_k + s) → g^∞_s` in `C^∞` on compacta of `(W_α)_s`, in every chart. -/
  slice_metric : ∀ α, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ K ⊆ c'.target, IsCompact K →
    (∀ z ∈ K, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ dom α) →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) p
      (fun k => rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
        (fun y => map α k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
      (sliceMetricCoord (c.metric s) c')
  /-- `(ψ^α_k)^* g_k → g^∞` jointly in `C^∞` on space-time compacta of `W_α`. -/
  joint_metric : ∀ α, ∀ c : R.flow.RegularChart,
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' (dom α))
      (fun k => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (map α k) c c')
      (lrstChartMetricCoord c c')
  /-- `(ψ^α_k)^* ∂_t → ∂_t` jointly in `C^∞` on space-time compacta of `W_α`. -/
  time_vector : ∀ α, ∀ c : R.flow.RegularChart,
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' (dom α))
      (fun k => lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (map α k)
        (Z (φ (κ k))).p c c')
      (fun _ => 0)
  /-- `v_k ∘ ψ^α_k → v^∞` jointly in `C^∞` on space-time compacta of `W_α`. -/
  density_joint : ∀ α, ∀ c : R.flow.RegularChart,
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (dom α))
      (fun k q => if h : q.1 ∈ c.times then
          (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T
            (lrstSliceRead (map α k) c c' q.1 h q.2) ((Z (φ (κ k))).T + q.1)
        else 0)
      (fun q => lrstChartFun c (limitRowStarDensity R hR) q.1 (c'.symm q.2))
  /-- Two-point kernel convergence on compacta of `{(x, y) ∈ W_α × W_β : t(y) < t(x)}`. -/
  kernel_pairs : ∀ α β, ∀ K : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact K →
    (∀ z ∈ K, z.1 ∈ dom α ∧ z.2 ∈ dom β ∧ (z.2.time : ℝ) < z.1.time) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
      |(Z (φ (κ i))).K (map α i z.1) ((Z (φ (κ i))).T + z.1.time) (map β i z.2)
          ((Z (φ (κ i))).T + z.2.time) - R.flow.regularPartHeatKernel z.1 z.2| < ε
  /-- A per-chart curvature-radius floor: for each compact `K ⊆ W_α` there is `r > 0`, chosen
  before `k`, below the curvature radius at `(ψ^α_k x, T_k + t(x))`, `x ∈ K`, for large `k`. -/
  radius_lower : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ dom α →
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      ENNReal.ofReal r ≤
        curvatureRadius (Z (φ (κ k))).S (map α k x) ((Z (φ (κ k))).T + (x.time : ℝ))
  /-- A per-chart conjugate-kernel floor on a time window: for each compact `K ⊆ W_α` there are
  `η, c > 0`, chosen before `k`, with `c ≤ K_k(p_k, T_k; ψ^α_k x, T_k + t(x) + σ)` for
  `|σ| ≤ η`, `x ∈ K`, for large `k`. -/
  density_lower : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ dom α →
    ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        c ≤ (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (map α k x)
          ((Z (φ (κ k))).T + (x.time : ℝ) + σ)

variable (E) in
/-- **Local charts of maps into the rows** (Bamler II Theorem 9.21, local form; Lane C glue
bypass note `the project notes`). In the situation of the gluing core, along a
further subsequence `σ ∘ ns` of every subsequence `σ`, there are local charts of maps into the
rows (`LimitRowLocalChartsAlong`). The same binders as `LimitRowGlueLocalAtlasStatement`. -/
def LimitRowLocalChartsAlongStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Nonempty (LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hZ.2.1 (σ ∘ ns))

/-! ## The per-chart floor children -/

variable (E) in
/-- **Child (per-chart radius floor).** For an atlas member `K` of the window family along `τ`
and a compact `L ⊆ W_K`, there is `r > 0` with `r ≤ r_Rm(ψ^K_k x, T_k + t(x))` on `L` for large
`k` (Bamler II Theorem 9.21(a) on a compact neighbourhood of `L` in `W_K`; see the module
docstring). -/
def LimitRowLocalChartsRadiusFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ τ : ℕ → ℕ, StrictMono τ →
      ∀ K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
        ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0),
      ∀ L : Set R.flow.SpaceTime, IsCompact L → L ⊆ lrglChartDom K →
        ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ x ∈ L,
          ENNReal.ofReal r ≤ curvatureRadius (Z (φ (τ k + M))).S (lrglMap K k x)
            ((Z (φ (τ k + M))).T + (x.time : ℝ))

variable (E) in
/-- **Child (per-chart kernel floor).** For an atlas member `K` of the window family along `τ`
and a compact `L ⊆ W_K`, there are `η, c > 0` with `c ≤ K_k(p_k, T_k; ψ^K_k x, T_k + t(x) + σ)`
for `|σ| ≤ η`, `x ∈ L`, for large `k` (`v^∞ > 0` on `ℛ` and Bamler II Theorem 9.21(f); see the
module docstring). -/
def LimitRowLocalChartsDensityFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ τ : ℕ → ℕ, StrictMono τ →
      ∀ K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
        ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0),
      ∀ L : Set R.flow.SpaceTime, IsCompact L → L ⊆ lrglChartDom K →
        ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧
          ∀ᶠ k in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ L,
            c ≤ (Z (φ (τ k + M))).K (Z (φ (τ k + M))).p (Z (φ (τ k + M))).T (lrglMap K k x)
              ((Z (φ (τ k + M))).T + (x.time : ℝ) + σ)

/-! ## Maps on an open subset of `ℛ*` -/

open scoped Classical in
/-- **The glued maps of Theorem 9.31 on an open `S ⊆ ℛ*`** (Bamler II Theorem 9.21, local
form; Lane C glue bypass note `the project notes`): `LimitRowSpacetimeMapsAlong'`
along `κ` with `ℛ*` (`limitRowStar`) replaced by `S`. A statement shape, not a hypothesis. -/
structure LimitRowMapsOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (S : Set R.flow.SpaceTime) (κ : ℕ → ℕ) where
  /-- `S` is open. -/
  S_open : IsOpen S
  /-- `S ⊆ ℛ*`. -/
  S_subset : S ⊆ limitRowStar Z φ R C M a hI hIn hcompat
  /-- The exhaustion `U_k` of `S`. -/
  domain : ℕ → Set R.flow.SpaceTime
  /-- The spatial parts of the time-preserving maps `x ↦ (ψ_k x, T_k + t(x))`. -/
  map : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M
  /-- The limit density `v^∞`. -/
  densityLimit : R.flow.SpaceTime → ℝ
  domain_open : ∀ k, IsOpen (domain k)
  domain_mono : Monotone domain
  domain_subset : ∀ k, domain k ⊆ S
  /-- The `U_k` exhaust `S`. -/
  exhausts : ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ S → ∀ᶠ k in atTop, K ⊆ domain k
  /-- The time-preserving maps are injective on `U_k`. -/
  injOn : ∀ k, ∀ x ∈ domain k, ∀ y ∈ domain k, (x.time : ℝ) = y.time → map k x = map k y →
    x = y
  /-- `S ⊆ ℛ`. -/
  star_subset_regular : S ⊆ R.flow.regularPart
  /-- Regular charts meeting `S` have dimension `dim E`. -/
  dim_eq : ∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times),
    c.toSpaceTime p ∈ S → c.dim = Module.finrank ℝ E
  /-- The slices of `ψ_k` read through regular charts are smooth on `U_k`. -/
  slice_smooth : ∀ (c : R.flow.RegularChart) (k : ℕ) (s : ℝ) (hs : s ∈ c.times),
    ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => map k (c.toSpaceTime (y, ⟨s, hs⟩)))
      {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ domain k}
  /-- `ψ_k^* g_k(T_k + s) → g^∞_s` in `C^∞` on compacta of `S_s`, in every chart. -/
  slice_metric : ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ K ⊆ c'.target, IsCompact K →
    (∀ z ∈ K, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ S) →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) p
      (fun k => rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
        (fun y => map k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
      (sliceMetricCoord (c.metric s) c')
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
  /-- `ψ_k^* ∂_t → ∂_t` jointly in `C^∞` on space-time compacta of `S`. -/
  time_vector : ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' S)
      (fun k => lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (map k)
        (Z (φ (κ k))).p c c')
      (fun _ => 0)
  /-- A uniform curvature-radius floor on compacta of `S`. -/
  radius_lower : ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ S →
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      ENNReal.ofReal r ≤ curvatureRadius (Z (φ (κ k))).S (map k x) ((Z (φ (κ k))).T + (x.time : ℝ))
  /-- A uniform conjugate-kernel floor on compacta of `S`, on a time window. -/
  density_lower : ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ S →
    ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        c ≤ (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (map k x)
          ((Z (φ (κ k))).T + (x.time : ℝ) + σ)
  /-- `v_k ∘ ψ_k → v^∞` locally uniformly on `S`. -/
  density_tendsto : ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ S →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
      |(Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (map k x) ((Z (φ (κ k))).T + (x.time : ℝ)) -
        densityLimit x| < ε
  /-- `v_k ∘ ψ_k → v^∞` jointly in `C^∞` on space-time compacta of `S`. -/
  density_joint : ∀ c : R.flow.RegularChart,
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' S)
      (fun k q => if h : q.1 ∈ c.times then
          (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (lrstSliceRead (map k) c c' q.1 h q.2)
            ((Z (φ (κ k))).T + q.1)
        else 0)
      (fun q => lrstChartFun c densityLimit q.1 (c'.symm q.2))
  /-- `dν^∞_s = v^∞ dg^∞_s` on window chart slices at relatively interior chart times. -/
  density_eq : ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s ∈ Ioo a 0 →
    Measure.comap (c.slice ⟨s, hs.1⟩)
        (R.conjugate.probability ⟨s, c.times_subset hs.1⟩ :
          Measure (R.flow.Slice ⟨s, c.times_subset hs.1⟩)) =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).withDensity
        fun y => ENNReal.ofReal (densityLimit (c.toSpaceTime (y, ⟨s, hs.1⟩)))
  /-- Two-point kernel convergence on compacta of `{(x, y) ∈ S × S : t(y) < t(x)}`. -/
  kernel_pairs : ∀ K : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact K →
    (∀ z ∈ K, z.1 ∈ S ∧ z.2 ∈ S ∧ (z.2.time : ℝ) < z.1.time) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
      |(Z (φ (κ i))).K (map i z.1) ((Z (φ (κ i))).T + z.1.time) (map i z.2)
          ((Z (φ (κ i))).T + z.2.time) - R.flow.regularPartHeatKernel z.1 z.2| < ε

/-- **`S = ℛ*`**: the glued maps along `κ` are maps on the open `ℛ*` (`isOpen_limitRowStar`). -/
def LimitRowSpacetimeMapsAlong'.toMapsOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (hR : R.times = Iic 0)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) :
    LimitRowMapsOn Z φ R C M a hI hIn hcompat (limitRowStar Z φ R C M a hI hIn hcompat) κ where
  S_open := isOpen_limitRowStar hR hS hI hIn hcompat
  S_subset := subset_rfl
  domain := D.domain
  map := D.map
  densityLimit := D.densityLimit
  domain_open := D.domain_open
  domain_mono := D.domain_mono
  domain_subset := D.domain_subset
  exhausts := D.exhausts
  injOn := D.injOn
  star_subset_regular := D.star_subset_regular
  dim_eq := D.dim_eq
  slice_smooth := D.slice_smooth
  slice_metric := D.slice_metric
  joint_smooth := D.joint_smooth
  joint_metric := D.joint_metric
  time_vector := D.time_vector
  radius_lower := D.radius_lower
  density_lower := D.density_lower
  density_tendsto := D.density_tendsto
  density_joint := D.density_joint
  density_eq := D.density_eq
  kernel_pairs := D.kernel_pairs

/-! ## The bridge to the local atlas -/

/-- **Local charts with closeness and separation are a local atlas**: the eventual smoothness
and injectivity on `W_α` restrict to its compacta. The floors are forgotten. -/
def LimitRowLocalChartsAlong.toGlueLocalAtlas [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ)
    (hclose : ∀ α β, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α ∩ A.dom β →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
        riemannianEDistOf (I := 𝓘(ℝ, E))
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + x.time)) (A.map α k x)
            (A.map β k x) < ENNReal.ofReal ε)
    (hsep : ∀ α β, ∀ L : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact L →
      (∀ z ∈ L, z.1 ∈ A.dom α ∧ z.2 ∈ A.dom β ∧ (z.1.time : ℝ) = z.2.time ∧ z.1 ≠ z.2) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ z ∈ L,
        ENNReal.ofReal δ ≤ riemannianEDistOf (I := 𝓘(ℝ, E))
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + z.1.time)) (A.map α k z.1)
            (A.map β k z.2)) :
    LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ where
  ι := A.ι
  countable := A.countable
  dom := A.dom
  dom_open := A.dom_open
  dom_subset := A.dom_subset
  cover := A.cover
  map := A.map
  eventually_injOn := fun α _ _ hK => (A.eventually_injOn α).mono
    fun _ hk x hx y hy => hk x (hK hx) y (hK hy)
  eventually_slice_smooth := fun α _ _ hK => (A.eventually_slice_smooth α).mono
    fun _ hk c s hs => (hk c s hs).mono fun _ hy => hK hy
  eventually_joint_smooth := fun α _ _ hK => (A.eventually_joint_smooth α).mono
    fun _ hk c c' hc' => (hk c c' hc').mono fun _ hq => ⟨hq.1, hq.2.1, fun h => hK (hq.2.2 h)⟩
  slice_metric := A.slice_metric
  joint_metric := A.joint_metric
  time_vector := A.time_vector
  density_joint := A.density_joint
  kernel_pairs := A.kernel_pairs
  close := hclose
  separated := hsep

end RicciFlow.Bamler.Structure
