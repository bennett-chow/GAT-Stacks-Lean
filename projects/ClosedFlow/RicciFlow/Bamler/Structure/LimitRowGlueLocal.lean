/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocalMaps

/-! # The local atlas of maps into the rows over chartwise children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21), proof l.6018–6186, in atlas form.

`limitRowGlueLocalAtlas_of_children` proves `LimitRowGlueLocalAtlasStatement E` from nine
chartwise children, each about one atlas member `K` (or a pair `Kα`, `Kβ`) of the window family
along an arbitrary subsequence `τ`, its domain `W_K = lrglChartDom K` and its local maps
`ψ^K_k = lrglMap K k` into row `φ (τ k + M)`:

* `LimitRowGlueLocalSliceSmoothStatement`, `LimitRowGlueLocalJointSmoothStatement`: the
  smoothness of `ψ^K_k` on compacta of `W_K` for large `k`;
* `LimitRowGlueLocalSliceMetricStatement`, `LimitRowGlueLocalJointMetricStatement`,
  `LimitRowGlueLocalTimeVectorStatement`, `LimitRowGlueLocalDensityStatement`: the convergence
  fields of Theorem 9.21(a), (f) on `W_K`, in every regular chart of `R`;
* `LimitRowGlueLocalKernelStatement`: Theorem 9.21(b) on compacta of `W_α × W_β`;
* `LimitRowGlueLocalCloseStatement`: Claim 9.21.1, closeness on compacta of `W_α ∩ W_β`;
* `LimitRowGlueLocalSeparatedStatement`: separation of distinct same-time points.

*The assembly* (proved here): for a subsequence `σ`, the window subsequence
`σ' j = σ (j + M) - M` (so that window row `σ' j` is row `φ (σ (j + M))`), Theorem 9.21 in atlas
form along `σ'` (`thm921_atlas_of_setting_isOpen`) gives `ns` and a countable atlas `K α` whose
limit charts cover `ℛ*` of the window below the top; the further subsequence of `σ` is
`k ↦ ns k + M`, since `σ (ns k + M) = σ' (ns k) + M`. The domains `W_α = lrglChartDom (K α)`
are open (`isOpen_lrglDom`), lie in `ℛ*` and cover it (the window times are below the top), the
maps are `lrglMap (K α)`, and their eventual injectivity is `lrglMap_eventually_injective`.

*Why the children are true.* Stage `k` of `K` is a regular chart of the window of a smooth closed
Ricci flow, and its slices are local isometries into `(M_k, d_{g_k(T_k + t)})`; by
Myers–Steenrod and the compatibility of regular charts (`RegularPartsCompatible`, transitions
time-independent), the stage charts read in `M_k` are smooth, static in time and isometric, and
the transitions from a regular chart `c` of `R` to `K.lim` are smooth, static isometries. So
`ψ^K_k` read through `c` is `φ_k ∘ toCarrier_k ∘ (K.lim⁻¹ ∘ c)`, smooth for large `k`
(`eventually_embedding`), with `σ`-independent reads (so the time-vector coefficient vanishes on
compacta for large `k`); the metric convergence is `MetricTendsto` composed with the fixed smooth
transition, in time through the Ricci flow equation of both sides; the density convergence is
`conjugate_tendsto` for the pole kernels (`limitRowStarDensity_density_eq`); the kernel
convergence is Theorem 9.21(b) (`HeatKernelPairTendsto`, locally uniform); closeness is
Claim 9.21.1 (`TransitionsTendstoId`) with the metric convergence; separation follows by
contradiction from `converges_iff` and the uniqueness of within-limits
(`ConvergenceChart.eq_of_pointConvergesWithin`, the `W_1`-monotonicity of conjugate heat
kernels).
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

/-! ## The chartwise children -/

variable (E) in
/-- **Child (slice smoothness).** For an atlas member `K` of the window family along `τ`, for
every compact `L ⊆ W_K`, for large `k` the slices of `ψ^K_k` read through every regular chart of
`R` are smooth on `L`. -/
def LimitRowGlueLocalSliceSmoothStatement : Prop :=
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
        ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
          ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => lrglMap K k (c.toSpaceTime (y, ⟨s, hs⟩)))
            {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ L}

variable (E) in
/-- **Child (joint smoothness).** For an atlas member `K` of the window family along `τ`, for
every compact `L ⊆ W_K`, for large `k` the space-time reads of `ψ^K_k` through every regular
chart of `R` are smooth on `L`. -/
def LimitRowGlueLocalJointSmoothStatement : Prop :=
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
        ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart),
          ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
            ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
              (lrstRead (lrglMap K k) (Z (φ (τ k + M))).p c c') (lrstChartRegion₀ c c' L)

variable (E) in
/-- **Child (slice metrics).** For an atlas member `K` of the window family along `τ`,
`(ψ^K_k)^* g_k(T_k + s) → g^∞_s` in `C^∞` on compacta of `(W_K)_s`, in every chart. -/
def LimitRowGlueLocalSliceMetricStatement : Prop :=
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
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ L ⊆ c'.target, IsCompact L →
        (∀ z ∈ L, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ lrglChartDom K) →
        ∀ p : ℕ, MapCPConvergenceOn
          (L ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) p
          (fun k => rowSliceMetricCoord
            ((Z (φ (τ k + M))).S.base.metric ((Z (φ (τ k + M))).T + s))
            (fun y => lrglMap K k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
          (sliceMetricCoord (c.metric s) c')

variable (E) in
/-- **Child (joint metrics).** For an atlas member `K` of the window family along `τ`,
`(ψ^K_k)^* g_k → g^∞` jointly in `C^∞` on space-time compacta of `W_K`. -/
def LimitRowGlueLocalJointMetricStatement : Prop :=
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
      ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        MapCInfConvergenceOnCompacts (lrstChartRegion c c' (lrglChartDom K))
          (fun k => lrstRowMetricCoord (Z (φ (τ k + M))).S.base.metric (Z (φ (τ k + M))).T
            (lrglMap K k) c c')
          (lrstChartMetricCoord c c')

variable (E) in
/-- **Child (time vector).** For an atlas member `K` of the window family along `τ`,
`(ψ^K_k)^* ∂_t → ∂_t` jointly in `C^∞` on space-time compacta of `W_K`. -/
def LimitRowGlueLocalTimeVectorStatement : Prop :=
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
      ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        MapCInfConvergenceOnCompacts (lrstChartRegion c c' (lrglChartDom K))
          (fun k => lrstTimeCoord (Z (φ (τ k + M))).S.base.metric (Z (φ (τ k + M))).T
            (lrglMap K k) (Z (φ (τ k + M))).p c c')
          (fun _ => 0)

variable (E) in
open scoped Classical in
/-- **Child (densities).** For an atlas member `K` of the window family along `τ`,
`v_k ∘ ψ^K_k → v^∞` jointly in `C^∞` on space-time compacta of `W_K`. -/
def LimitRowGlueLocalDensityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ τ : ℕ → ℕ, StrictMono τ →
      ∀ K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
        ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0),
      ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        MapCInfConvergenceOnCompacts (lrstChartRegion₀ c c' (lrglChartDom K))
          (fun k q => if h : q.1 ∈ c.times then
              (Z (φ (τ k + M))).K (Z (φ (τ k + M))).p (Z (φ (τ k + M))).T
                (lrstSliceRead (lrglMap K k) c c' q.1 h q.2) ((Z (φ (τ k + M))).T + q.1)
            else 0)
          (fun q => lrstChartFun c (limitRowStarDensity R hZ.2.1) q.1 (c'.symm q.2))

/-! ## The pairwise children -/

variable (E) in
/-- **Child (two-point kernels).** For two atlas members `Kα`, `Kβ` of the window family along
`τ`, the row kernels at `(ψ^α_k x, ψ^β_k y)` converge to `K^∞(x; y)` uniformly on compacta of
`{(x, y) ∈ W_α × W_β : t(y) < t(x)}` (Theorem 9.21(b)). -/
def LimitRowGlueLocalKernelStatement : Prop :=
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
      ∀ Kα Kβ : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
        ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0),
      ∀ L : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact L →
        (∀ z ∈ L, z.1 ∈ lrglChartDom Kα ∧ z.2 ∈ lrglChartDom Kβ ∧
          (z.2.time : ℝ) < z.1.time) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ L,
          |(Z (φ (τ i + M))).K (lrglMap Kα i z.1) ((Z (φ (τ i + M))).T + z.1.time)
              (lrglMap Kβ i z.2) ((Z (φ (τ i + M))).T + z.2.time) -
            R.flow.regularPartHeatKernel z.1 z.2| < ε

variable (E) in
/-- **Child (closeness on overlaps, Claim 9.21.1).** For two atlas members `Kα`, `Kβ` of the
window family along `τ`, on compacta of `W_α ∩ W_β` the two local maps are `g_k`-close for
large `k`. -/
def LimitRowGlueLocalCloseStatement : Prop :=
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
      ∀ Kα Kβ : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
        ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0),
      ∀ L : Set R.flow.SpaceTime, IsCompact L → L ⊆ lrglChartDom Kα ∩ lrglChartDom Kβ →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ L,
          riemannianEDistOf (I := 𝓘(ℝ, E))
            ((Z (φ (τ k + M))).S.base.metric ((Z (φ (τ k + M))).T + x.time))
            (lrglMap Kα k x) (lrglMap Kβ k x) < ENNReal.ofReal ε

variable (E) in
/-- **Child (separation).** For two atlas members `Kα`, `Kβ` of the window family along `τ`,
on compacta of distinct same-time pairs of `W_α × W_β` the images stay a fixed `g_k`-distance
apart for large `k`. -/
def LimitRowGlueLocalSeparatedStatement : Prop :=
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
      ∀ Kα Kβ : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
        ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0),
      ∀ L : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact L →
        (∀ z ∈ L, z.1 ∈ lrglChartDom Kα ∧ z.2 ∈ lrglChartDom Kβ ∧
          (z.1.time : ℝ) = z.2.time ∧ z.1 ≠ z.2) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ z ∈ L,
          ENNReal.ofReal δ ≤ riemannianEDistOf (I := 𝓘(ℝ, E))
            ((Z (φ (τ k + M))).S.base.metric ((Z (φ (τ k + M))).T + z.1.time))
            (lrglMap Kα k z.1) (lrglMap Kβ k z.2)

/-! ## The assembly -/

/-- **The local atlas of maps into the rows over its nine chartwise children.** -/
theorem limitRowGlueLocalAtlas_of_children
    (hss : LimitRowGlueLocalSliceSmoothStatement.{u} E)
    (hjs : LimitRowGlueLocalJointSmoothStatement.{u} E)
    (hsm : LimitRowGlueLocalSliceMetricStatement.{u} E)
    (hjm : LimitRowGlueLocalJointMetricStatement.{u} E)
    (htv : LimitRowGlueLocalTimeVectorStatement.{u} E)
    (hdn : LimitRowGlueLocalDensityStatement.{u} E)
    (hkp : LimitRowGlueLocalKernelStatement.{u} E)
    (hcl : LimitRowGlueLocalCloseStatement.{u} E)
    (hsp : LimitRowGlueLocalSeparatedStatement.{u} E) :
    LimitRowGlueLocalAtlasStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  have hσle : ∀ j, j ≤ σ j := fun j => hσ.id_le j
  set σ' : ℕ → ℕ := fun j => σ (j + M) - M with hσ'def
  have hσ' : StrictMono σ' := by
    intro i j hij
    have h1 := hσ (show i + M < j + M by omega)
    have h2 := hσle (i + M)
    simp only [hσ'def]
    omega
  obtain ⟨ns, hns, ι, hι, K, hU, -, -, -, -, -⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hcompat σ' hσ'
  have hτ : StrictMono (σ' ∘ ns) := hσ'.comp hns
  refine ⟨fun k => ns k + M, fun i j h => Nat.add_lt_add_right (hns h) M, ?_⟩
  have hκ : σ ∘ (fun k => ns k + M) = fun k => (σ' ∘ ns) k + M := by
    funext k
    have := hσle (ns k + M)
    simp only [Function.comp, hσ'def]
    omega
  rw [hκ]
  have hdomS : ∀ α, lrglChartDom (K α) ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro α x ⟨hsw, hx⟩
    have h : limitRowWindowPoint Z φ R M a x.time.2 hsw x.point ∈
        ⋃ β, range (K β).lim.toSpaceTime := mem_iUnion.2 ⟨α, hx⟩
    rw [hU] at h
    exact ⟨hsw, h.1⟩
  have hcov : limitRowStar Z φ R C M a hI hIn hcompat ⊆ ⋃ α, lrglChartDom (K α) := by
    rintro x ⟨hsw, hx⟩
    have h1 : a < (x.time : ℝ) := hsw.1
    have h2 : (x.time : ℝ) < 0 := hsw.2
    have h : limitRowWindowPoint Z φ R M a x.time.2 hsw x.point ∈
        smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn hcompat ∩
          {z | ∃ s ∈ Iic (0 : ℝ) ∩ Ioo a 0, (z.time : ℝ) < s} :=
      ⟨hx, (x.time : ℝ) / 2, ⟨show (x.time : ℝ) / 2 ≤ 0 by linarith, by linarith, by linarith⟩,
        show (x.time : ℝ) < (x.time : ℝ) / 2 by linarith⟩
    obtain ⟨α, hα⟩ := mem_iUnion.1 (hU.symm.subset h)
    exact mem_iUnion.2 ⟨α, hsw, hα⟩
  exact ⟨{
    ι := ι
    countable := hι
    dom := fun α => lrglChartDom (K α)
    dom_open := fun α => isOpen_lrglDom hZ.2.1 (K α).lim.isOpen_range_toSpaceTime
    dom_subset := hdomS
    cover := hcov
    map := fun α => lrglMap (K α)
    eventually_injOn := fun α L _ hL => (lrglMap_eventually_injective (K α)).mono
      fun _ hk x hx y hy => hk x (hL hx) y (hL hy)
    eventually_slice_smooth := fun α L hL hLd =>
      hss Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) L hL hLd
    eventually_joint_smooth := fun α L hL hLd =>
      hjs Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) L hL hLd
    slice_metric := fun α => hsm Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    joint_metric := fun α => hjm Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    time_vector := fun α => htv Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    density_joint := fun α => hdn Y Z hlim φ R C hZ a M hlt hS _ hτ (K α)
    kernel_pairs := fun α β => hkp Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) (K β)
    close := fun α β => hcl Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) (K β)
    separated := fun α β => hsp Y Z hlim φ R C hZ a M hlt hS _ hτ (K α) (K β) }⟩

end RicciFlow.Bamler.Structure
