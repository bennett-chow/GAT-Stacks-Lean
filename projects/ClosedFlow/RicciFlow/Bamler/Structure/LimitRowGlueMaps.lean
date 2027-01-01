/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof

/-! # The gluing-proper child over four named children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21), proof by the chartwise Theorem 9.21 in atlas form
(`thm921_atlas_of_setting`) and a diagonal gluing; Bamler III, arXiv:2009.03243v2,
l.5293–5302.

`limitRowSpacetimeGlueMaps_of_children` proves `LimitRowSpacetimeGlueMapsStatement E` from

* `LimitRowGlueMapsCoreStatement E` (**the gluing core**): along a further subsequence
  `σ ∘ ns` of every subsequence `σ`, maps `ψ_k` on an exhaustion of `ℛ*` with every field of
  `LimitRowSpacetimeGlueMaps` except the two floors and the locally uniform density
  convergence (`LimitRowGlueMapsCore`);
* three **derived-field** children, each stated for *every* core along *every* subsequence
  `κ`, so that no witness is chosen twice: the maps of the one core are passed on as data.
  - `LimitRowGlueRadiusFloorStatement E`: the curvature-radius floor;
  - `LimitRowGlueDensityFloorStatement E`: the conjugate-kernel floor;
  - `LimitRowGlueDensityTendstoStatement E`: `v_k ∘ ψ_k → v^∞` locally uniformly on `ℛ*`.

*Why the derived children are true.* Fix a compact `K ⊆ ℛ*`. `ℛ*` is open (Theorem 9.31,
first assertion) and lies in `ℛ` (`limitRowStar_subset_regularPart`), with times in `(a, 0)`;
so every `x ∈ K` lies in a regular chart `c` with `t(x)` interior to `c.times`, and in a compact
coordinate box inside `lrstChartRegion₀ c c' ℛ*`; finitely many boxes cover `K`.
* Density: on each box `density_joint` at order `0` is uniform convergence of
  `K_k(p_k, T_k; ψ_k(·), T_k + ·)` to `v^∞`; at a point `c(c'⁻¹ z, σ)` both sides are those of
  `density_tendsto`.
* Radius: on a compact neighbourhood `K'` of `K` in `ℛ*`, `|Rm_{g^∞}| ≤ A`; by `joint_metric`
  (order `2`), `ψ_k` is `(1 + ε)`-bi-Lipschitz on the slices of `K'` with
  `|Rm_{g_k}| ≤ 2A` on `ψ_k(K')`; by injectivity on `U_k ⊇ K'` and invariance of domain, the
  `g_k`-ball of radius `(1 - ε) d` about `ψ_k x` lies in `ψ_k(K'_{t(x)})`, `d` the slice
  distance from `K` to the complement of `K'`, and by `time_vector` the worldlines through it
  stay in `ψ_k(K')` for `|σ| ≤ d²`. So `r_Rm(ψ_k x, T_k + t(x)) ≥ r` for a fixed `r > 0`.
* Kernel floor: `v^∞ > 0` on `ℛ` (full support of `ν^∞_s` and the strong maximum principle for
  `□* v^∞ = 0` in a chart), so `v^∞ ≥ 2c > 0` on `K'`; by `time_vector` the point
  `(ψ_k x, T_k + t(x) + σ)` is `ψ_k(x')` for some `x' ∈ K'` with `t(x') = t(x) + σ` when
  `|σ| ≤ η`; the locally uniform density convergence on `K'` gives the floor `c`.

*Why the core is true.* `thm921_atlas_of_setting` along `σ ∘ ns` gives a countable locally
finite atlas of `ℛ*` of the window by `ConvergenceChart`s, with Claim 9.21.1 and
Theorem 9.21(b), (f). The stage charts are regular charts of the metric flows of the rows, so
by local Myers–Steenrod and the heat-equation condition (4) they are smooth time-preserving
embeddings into `M_k`; composing gives local maps into `M_k` converging chartwise. A compact
exhaustion of `ℛ*`, a centre-of-mass gluing of the finitely many local maps on each piece
(transitions tend to the identity), and a diagonal choice of the stage index give one map per
`k`; injectivity on `U_k` holds for large `k` (the limit charts are injective and the
transitions are close to the identity), and `U_k = ∅` with `ψ_k` the pole before that.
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

open scoped Classical in
/-- **The glued maps of the core**: the data and fields of `LimitRowSpacetimeGlueMaps … κ`
except `radius_lower`, `density_lower` and `density_tendsto`. A statement shape, not a
hypothesis. -/
structure LimitRowGlueMapsCore [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (hR : R.times = Iic 0)
    (κ : ℕ → ℕ) where
  /-- The exhaustion `U_k` of `ℛ*`. -/
  domain : ℕ → Set R.flow.SpaceTime
  /-- The spatial parts of the time-preserving maps `x ↦ (ψ_k x, T_k + t(x))`. -/
  map : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M
  domain_open : ∀ k, IsOpen (domain k)
  domain_mono : Monotone domain
  domain_subset : ∀ k, domain k ⊆ limitRowStar Z φ R C M a hI hIn hcompat
  /-- The `U_k` exhaust `ℛ*`. -/
  exhausts : ∀ K : Set R.flow.SpaceTime, IsCompact K →
    K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∀ᶠ k in atTop, K ⊆ domain k
  /-- The time-preserving maps are injective on `U_k`. -/
  injOn : ∀ k, ∀ x ∈ domain k, ∀ y ∈ domain k, (x.time : ℝ) = y.time → map k x = map k y →
    x = y
  /-- The slices of `ψ_k` read through regular charts are smooth on `U_k`. -/
  slice_smooth : ∀ (c : R.flow.RegularChart) (k : ℕ) (s : ℝ) (hs : s ∈ c.times),
    ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => map k (c.toSpaceTime (y, ⟨s, hs⟩)))
      {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ domain k}
  /-- `ψ_k^* g_k(T_k + s) → g^∞_s` in `C^∞` on compacta of `ℛ*_s`, in every chart. -/
  slice_metric : ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ K ⊆ c'.target, IsCompact K →
    (∀ z ∈ K, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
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
  /-- `ψ_k^* g_k → g^∞` jointly in `C^∞` on space-time compacta of `ℛ*`. -/
  joint_metric : ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' (limitRowStar Z φ R C M a hI hIn hcompat))
      (fun k => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (map k) c c')
      (lrstChartMetricCoord c c')
  /-- `ψ_k^* ∂_t → ∂_t` jointly in `C^∞` on space-time compacta of `ℛ*`. -/
  time_vector : ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' (limitRowStar Z φ R C M a hI hIn hcompat))
      (fun k => lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (map k)
        (Z (φ (κ k))).p c c')
      (fun _ => 0)
  /-- `v_k ∘ ψ_k → v^∞` jointly in `C^∞` on space-time compacta of `ℛ*`. -/
  density_joint : ∀ c : R.flow.RegularChart,
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts
      (lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat))
      (fun k q => if h : q.1 ∈ c.times then
          (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (lrstSliceRead (map k) c c' q.1 h q.2)
            ((Z (φ (κ k))).T + q.1)
        else 0)
      (fun q => lrstChartFun c (limitRowStarDensity R hR) q.1 (c'.symm q.2))
  /-- Two-point kernel convergence on compacta of `{(x, y) ∈ ℛ* × ℛ* : t(y) < t(x)}`. -/
  kernel_pairs : ∀ K : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact K →
    (∀ z ∈ K, z.1 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧
      z.2 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧ (z.2.time : ℝ) < z.1.time) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
      |(Z (φ (κ i))).K (map i z.1) ((Z (φ (κ i))).T + z.1.time) (map i z.2)
          ((Z (φ (κ i))).T + z.2.time) - R.flow.regularPartHeatKernel z.1 z.2| < ε

variable (E) in
/-- **Child (gluing core).** In the situation of the core, along a further subsequence
`σ ∘ ns` of every subsequence `σ`, there are glued maps with the fields of
`LimitRowGlueMapsCore`. See the module docstring for why it is true. -/
def LimitRowGlueMapsCoreStatement : Prop :=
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
        Nonempty (LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 (σ ∘ ns))

variable (E) in
/-- **Child (radius floor).** In the situation of the core, the maps of every core along every
subsequence `κ` have a uniform curvature-radius floor on compacta of `ℛ*`. See the module
docstring for why it is true. -/
def LimitRowGlueRadiusFloorStatement : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      ∀ K : Set R.flow.SpaceTime, IsCompact K →
        K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
          ENNReal.ofReal r ≤
            curvatureRadius (Z (φ (κ k))).S (G.map k x) ((Z (φ (κ k))).T + (x.time : ℝ))

variable (E) in
/-- **Child (locally uniform density convergence).** In the situation of the core, the maps of
every core along every subsequence `κ` satisfy `v_k ∘ ψ_k → v^∞` uniformly on compacta of
`ℛ*`. See the module docstring for why it is true. -/
def LimitRowGlueDensityTendstoStatement : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      ∀ K : Set R.flow.SpaceTime, IsCompact K →
        K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
          |(Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (G.map k x)
              ((Z (φ (κ k))).T + (x.time : ℝ)) - limitRowStarDensity R hZ.2.1 x| < ε

variable (E) in
/-- **Child (kernel floor).** In the situation of the core, the maps of every core along every
subsequence `κ` have a uniform conjugate-kernel floor on compacta of `ℛ*`, on a time window.
See the module docstring for why it is true. -/
def LimitRowGlueDensityFloorStatement : Prop :=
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
      ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      ∀ K : Set R.flow.SpaceTime, IsCompact K →
        K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧
          ∀ᶠ k in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
            c ≤ (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (G.map k x)
              ((Z (φ (κ k))).T + (x.time : ℝ) + σ)

/-- **The gluing-proper child over its four children** (gluing core; radius floor, locally
uniform density convergence and kernel floor, each for the maps of the one core). -/
theorem limitRowSpacetimeGlueMaps_of_children (hcore : LimitRowGlueMapsCoreStatement.{u} E)
    (hrad : LimitRowGlueRadiusFloorStatement.{u} E)
    (hdens : LimitRowGlueDensityTendstoStatement.{u} E)
    (hfloor : LimitRowGlueDensityFloorStatement.{u} E) :
    LimitRowSpacetimeGlueMapsStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨ns, hns, ⟨G⟩⟩ := hcore Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  have hκ : StrictMono (σ ∘ ns) := hσ.comp hns
  exact ⟨ns, hns, ⟨
    { domain := G.domain
      map := G.map
      domain_open := G.domain_open
      domain_mono := G.domain_mono
      domain_subset := G.domain_subset
      exhausts := G.exhausts
      injOn := G.injOn
      slice_smooth := G.slice_smooth
      slice_metric := G.slice_metric
      joint_smooth := G.joint_smooth
      joint_metric := G.joint_metric
      time_vector := G.time_vector
      radius_lower := hrad Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat _ hκ G
      density_lower := hfloor Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat _ hκ G
      density_tendsto := hdens Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat _ hκ G
      density_joint := G.density_joint
      kernel_pairs := G.kernel_pairs }⟩⟩

end RicciFlow.Bamler.Structure
