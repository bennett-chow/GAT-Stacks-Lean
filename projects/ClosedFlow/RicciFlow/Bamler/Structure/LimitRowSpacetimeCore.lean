/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartAlongProof

/-! # The glued maps of Theorem 9.31 in space-time, along the given sequence (draft core)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21, lines 5430–5455) and Definition 9.30 (journal 9.20); Bamler III, arXiv:2009.03243v2,
`Cor_RRstar_RR`.

In the window situation of `LimitRowSliceAlongStatement E` (`RegularPartAlongProof.lean`), the
structure `LimitRowSpacetimeMaps` records the conclusion of Theorem 9.31 along the **given**
sequence `φ`, in space-time: an increasing exhaustion `U_k` of `ℛ*` (of the window, pulled back
to the space-time of `R`, `limitRowStar`) by open sets and the spatial parts
`ψ_k : X^∞ → M_{φ k}` of the time-preserving maps `x ↦ (ψ_k x, T_k + t(x))`, with

* injectivity of the space-time maps on `U_k`, `ℛ* ⊆ ℛ` and the dimension `dim E` of charts
  meeting `ℛ*`;
* smoothness and `C^∞` convergence `ψ_k^* g_k → g^∞`, slice by slice on compacta of `ℛ*_s` and
  jointly in `(t, x)` on space-time compacta of `ℛ*` in the interior of the chart times;
* `ψ_k^* ∂_t → ∂_t` in `C^∞_loc`, as `C^∞` convergence to `0` of the mixed coefficient
  `g_k(∂_t Ψ_k, dΨ_k ·)` of the chart reads `Ψ_k(σ, z) = ψ_k(c(c'⁻¹ z, σ))`;
* the conjugate kernel densities `v_k ∘ ψ_k → v^∞`, locally uniformly on `ℛ*` and jointly in
  `C^∞` in charts, where `v^∞` is the density of `ν^∞` on window chart slices;
* uniform curvature-radius and kernel-density floors on compacta of `ℛ*`.

`LimitRowSpacetimeAlongStatement E` (a draft core, not frozen) asserts that such maps exist.
It implies Lane A's frozen `LimitRowSpacetimeConvergenceAlongStatement E`
(`limitRowSpacetimeConvergenceAlong_of_spacetime`, `LimitRowSpacetimeLaneA.lean`) and, with the
mass-capture child, `LimitRowSliceAlongStatement E` (`LimitRowSpacetimeSlice.lean`). It is
stronger than Lane A's statement: injectivity on `U_k`, `ℛ* ⊆ ℛ`, the floors and the
identification of `v^∞` with the density of `ν^∞` are needed for clause (B) of the slice core.
The maps are `E`-generic: the rows are modelled on `E`, the limit charts on `ℝ^{c.dim}`, and no
transport `E → ℝⁿ` is used.

*Why true.* Theorem 9.31 for the far tail `k ↦ k + M` of the window sequence (which satisfies
`Setting`) gives, for `k` large, open `U_1 ⊂ U_2 ⊂ ⋯` exhausting `ℛ*` (Definition 9.30 uses
witnesses along the whole sequence, and Theorem 9.31 is stated along that sequence) and
time-preserving diffeomorphisms `ψ_k : U_k → V_k ⊆ ℛ^k` with `ψ_k^* g_k → g^∞`,
`ψ_k^* ∂_t → ∂_t` and `v_k ∘ ψ_k → v^∞` in `C^∞_loc(ℛ*)`; `ℛ* ⊆ ℛ` and `ℛ*` is open
(Theorem 9.31, first assertion). Index shift by `M` and the empty domain for small `k` (with
`ψ_k` the pole) give the whole sequence. The floors: `ℛ*` is open, so a compact `K ⊆ ℛ*` has a
compact space-time neighbourhood in `ℛ*`, on which `|Rm|` is bounded, and `ψ_k` is almost
isometric there, so curvature radii are bounded below; `v^∞ > 0` on `ℛ` (full support and the
strong maximum principle), and `ψ_k^* ∂_t → ∂_t` keeps `(ψ_k x, T_k + t(x) + σ)` in the image of
that neighbourhood for `|σ| ≤ η`. The dimension: `ψ_k` is a local diffeomorphism from the
`c.dim`-dimensional chart into an `E`-manifold.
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

/-! ## Chart reads of space-time maps -/

/-- The slice `z ↦ ψ(c(c'⁻¹ z, σ))` of a space-time map `ψ` read through a regular chart `c`
and a chart `c'` of its carrier, at a chart time `σ`. -/
def lrstSliceRead {I : Set ℝ} {F : MetricFlow.{u} I} {N : Type*} (ψ : F.SpaceTime → N)
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (σ : ℝ) (hσ : σ ∈ c.times) : EuclideanSpace ℝ (Fin c.dim) → N :=
  fun z => ψ (c.toSpaceTime (c'.symm z, ⟨σ, hσ⟩))

open scoped Classical in
/-- The space-time read `(σ, z) ↦ ψ(c(c'⁻¹ z, σ))` of a space-time map, with the value `d`
off the chart times. -/
def lrstRead {I : Set ℝ} {F : MetricFlow.{u} I} {N : Type*} (ψ : F.SpaceTime → N) (d : N)
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) → N :=
  fun q => if h : q.1 ∈ c.times then lrstSliceRead ψ c c' q.1 h q.2 else d

open scoped Classical in
/-- The space-time coordinate expression `(σ, z, v, w) ↦ g(T + σ)(dΨ_σ v, dΨ_σ w)(Ψ_σ z)` of
the metrics of a row along a space-time map `ψ`, set to `0` off the chart times. -/
def lrstRowMetricCoord {I : Set ℝ} {F : MetricFlow.{u} I} {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (T : ℝ) (ψ : F.SpaceTime → M)
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun q => if h : q.1 ∈ c.times then
    (g (T + q.1)).inner (lrstSliceRead ψ c c' q.1 h q.2.1)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead ψ c c' q.1 h) q.2.1 q.2.2.1)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead ψ c c' q.1 h) q.2.1 q.2.2.2)
  else 0

/-- The space-time coordinate expression `(σ, z, v, w) ↦ g'_σ(dc'⁻¹ v, dc'⁻¹ w)(c'⁻¹ z)` of the
metrics of a regular chart. -/
def lrstChartMetricCoord {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun q => (c.metric q.1).inner (c'.symm q.2.1)
    (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm q.2.1 q.2.2.1)
    (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm q.2.1 q.2.2.2)

/-- The mixed coefficient `(σ, z, v) ↦ g(T + σ)(∂_σ Ψ, dΨ_σ v)(Ψ(σ, z))` of the space-time read
`Ψ = lrstRead ψ d c c'`: its `C^∞` convergence to `0` is `ψ_k^* ∂_t → ∂_t` in the chart. -/
def lrstTimeCoord {I : Set ℝ} {F : MetricFlow.{u} I} {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (T : ℝ) (ψ : F.SpaceTime → M) (d : M)
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun q => (g (T + q.1)).inner (lrstRead ψ d c c' (q.1, q.2.1))
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ => lrstRead ψ d c c' (σ, q.2.1)) q.1 1)
    (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun z => lrstRead ψ d c c' (q.1, z)) q.2.1 q.2.2)

open scoped Classical in
/-- A space-time function read through a regular chart as a function of `(σ, y)`, `0` off the
chart times. -/
def lrstChartFun {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (v : F.SpaceTime → ℝ) : ℝ → c.Carrier → ℝ :=
  fun σ y => if h : σ ∈ c.times then v (c.toSpaceTime (y, ⟨σ, h⟩)) else 0

/-! ## `ℛ*` of the window in the space-time of the limit -/

/-- **`ℛ*` of the window in the space-time of `R`**: the points at window times whose window
point lies in `smoothSet` (Definition 9.30 for the window sequence). -/
def limitRowStar [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) : Set R.flow.SpaceTime :=
  {x | ∃ hsw : (x.time : ℝ) ∈ Ioo a 0, limitRowWindowPoint Z φ R M a x.time.2 hsw x.point ∈
    smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn hcompat}

/-- The open set of chart coordinates `(σ, z, …)` with `σ` interior to the chart times,
`z ∈ c'.target` and chart point in a set `S`. -/
def lrstChartRegion {I : Set ℝ} {F : MetricFlow.{u} I} {β : Type*} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (S : Set F.SpaceTime) :
    Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × β) :=
  {q | q.1 ∈ interior c.times ∧ q.2.1 ∈ c'.target ∧
    ∀ h : q.1 ∈ c.times, c.toSpaceTime (c'.symm q.2.1, ⟨q.1, h⟩) ∈ S}

/-- The open set of chart coordinates `(σ, z)` with `σ` interior to the chart times,
`z ∈ c'.target` and chart point in a set `S`. -/
def lrstChartRegion₀ {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (S : Set F.SpaceTime) :
    Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) :=
  {q | q.1 ∈ interior c.times ∧ q.2 ∈ c'.target ∧
    ∀ h : q.1 ∈ c.times, c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩) ∈ S}

/-! ## The glued maps -/

open scoped Classical in
/-- **The conclusion of Theorem 9.31 along `φ`, in space-time** (Bamler II, arXiv v2
`Thm_smooth_convergence`). See the module docstring. A statement shape (the data and assertions
of the theorem), not a hypothesis. -/
structure LimitRowSpacetimeMaps [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) where
  /-- The exhaustion `U_k` of `ℛ*`. -/
  domain : ℕ → Set R.flow.SpaceTime
  /-- The spatial parts of the time-preserving maps `x ↦ (ψ_k x, T_k + t(x))`. -/
  map : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ k)).M
  /-- The limit density `v^∞`. -/
  densityLimit : R.flow.SpaceTime → ℝ
  domain_open : ∀ k, IsOpen (domain k)
  domain_mono : Monotone domain
  domain_subset : ∀ k, domain k ⊆ limitRowStar Z φ R C M a hI hIn hcompat
  /-- The `U_k` exhaust `ℛ*`. -/
  exhausts : ∀ K : Set R.flow.SpaceTime, IsCompact K →
    K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∀ᶠ k in atTop, K ⊆ domain k
  /-- The time-preserving maps are injective on `U_k`. -/
  injOn : ∀ k, ∀ x ∈ domain k, ∀ y ∈ domain k, (x.time : ℝ) = y.time → map k x = map k y →
    x = y
  /-- `ℛ* ⊆ ℛ`. -/
  star_subset_regular : limitRowStar Z φ R C M a hI hIn hcompat ⊆ R.flow.regularPart
  /-- Regular charts meeting `ℛ*` have dimension `dim E`. -/
  dim_eq : ∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times),
    c.toSpaceTime p ∈ limitRowStar Z φ R C M a hI hIn hcompat → c.dim = Module.finrank ℝ E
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
      (fun k => rowSliceMetricCoord ((Z (φ k)).S.base.metric ((Z (φ k)).T + s))
        (fun y => map k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
      (sliceMetricCoord (c.metric s) c')
  /-- The space-time reads of `ψ_k` are jointly smooth on `U_k`. -/
  joint_smooth : ∀ (c : R.flow.RegularChart) (k : ℕ),
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
      (lrstRead (map k) (Z (φ k)).p c c') (lrstChartRegion₀ c c' (domain k))
  /-- `ψ_k^* g_k → g^∞` jointly in `C^∞` on space-time compacta of `ℛ*`. -/
  joint_metric : ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' (limitRowStar Z φ R C M a hI hIn hcompat))
      (fun k => lrstRowMetricCoord (Z (φ k)).S.base.metric (Z (φ k)).T (map k) c c')
      (lrstChartMetricCoord c c')
  /-- `ψ_k^* ∂_t → ∂_t` jointly in `C^∞` on space-time compacta of `ℛ*`. -/
  time_vector : ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts (lrstChartRegion c c' (limitRowStar Z φ R C M a hI hIn hcompat))
      (fun k => lrstTimeCoord (Z (φ k)).S.base.metric (Z (φ k)).T (map k) (Z (φ k)).p c c')
      (fun _ => 0)
  /-- A uniform curvature-radius floor on compacta of `ℛ*`. -/
  radius_lower : ∀ K : Set R.flow.SpaceTime, IsCompact K →
    K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      ENNReal.ofReal r ≤ curvatureRadius (Z (φ k)).S (map k x) ((Z (φ k)).T + (x.time : ℝ))
  /-- A uniform conjugate-kernel floor on compacta of `ℛ*`, on a time window. -/
  density_lower : ∀ K : Set R.flow.SpaceTime, IsCompact K →
    K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        c ≤ (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (map k x) ((Z (φ k)).T + (x.time : ℝ) + σ)
  /-- `v_k ∘ ψ_k → v^∞` locally uniformly on `ℛ*`. -/
  density_tendsto : ∀ K : Set R.flow.SpaceTime, IsCompact K →
    K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
      |(Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (map k x) ((Z (φ k)).T + (x.time : ℝ)) -
        densityLimit x| < ε
  /-- `v_k ∘ ψ_k → v^∞` jointly in `C^∞` on space-time compacta of `ℛ*`. -/
  density_joint : ∀ c : R.flow.RegularChart,
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts
      (lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat))
      (fun k q => if h : q.1 ∈ c.times then
          (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (lrstSliceRead (map k) c c' q.1 h q.2)
            ((Z (φ k)).T + q.1)
        else 0)
      (fun q => lrstChartFun c densityLimit q.1 (c'.symm q.2))
  /-- `dν^∞_s = v^∞ dg^∞_s` on window chart slices at relatively interior chart times. -/
  density_eq : ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s ∈ Ioo a 0 →
    Measure.comap (c.slice ⟨s, hs.1⟩)
        (R.conjugate.probability ⟨s, c.times_subset hs.1⟩ :
          Measure (R.flow.Slice ⟨s, c.times_subset hs.1⟩)) =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).withDensity
        fun y => ENNReal.ofReal (densityLimit (c.toSpaceTime (y, ⟨s, hs.1⟩)))

variable (E) in
/-- **The draft core: Bamler II, Theorem 9.31 (journal 9.21) in space-time, along the given
sequence, on a window.** In the situation of `LimitRowSliceAlongStatement E`, the glued maps
`LimitRowSpacetimeMaps` exist. See the module docstring for the source and why it is true. -/
def LimitRowSpacetimeAlongStatement : Prop :=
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
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      Nonempty (LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)

end RicciFlow.Bamler.Structure
