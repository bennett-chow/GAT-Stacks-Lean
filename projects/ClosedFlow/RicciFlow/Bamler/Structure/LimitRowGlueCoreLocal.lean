/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCore

/-! # The eventual glued maps over a local atlas and a gluing step

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21), proof by the chartwise Theorem 9.21 in atlas form
(`thm921_atlas_of_setting`) and a gluing of the chartwise maps.

`limitRowGlueEventual_of_children` proves `LimitRowGlueEventualStatement E` from two children:

* `LimitRowGlueLocalAtlasStatement E` (**local maps**): along a further subsequence `σ ∘ ns`
  of every subsequence `σ`, a countable open cover `W_α` of `ℛ*` with maps
  `ψ^α_k : X^∞ → M_{φ(σ(ns k))}` having, on `W_α`, every field of `LimitRowGlueEventual`
  (`LimitRowGlueLocalAtlas`), together with two compatibility fields: on compacta of
  `W_α ∩ W_β` the two maps are `g_k`-close for large `k` (Claim 9.21.1), and on compacta of
  same-time pairs `(x, y) ∈ W_α × W_β` with `x ≠ y` their images stay a fixed `g_k`-distance
  apart for large `k`.
* `LimitRowGlueAssemblyStatement E` (**gluing**): for every subsequence `κ`, a local atlas
  along `κ` gives eventual glued maps along the same `κ`.

*Why the local maps exist.* The members `K_α` of `thm921_atlas_of_setting` along `σ ∘ ns`
(with `ns` shifted by the tail index `M`, so that window row `k` is row `φ(σ(ns k))`) have
limit charts covering `ℛ*` of the window, open in space-time; `W_α` is the image in the
space-time of `R`. The maps are `ψ^α_k(φ_∞(p, t)) = φ_k(toCarrier_k p, t)`, read in `M_k`
through the support identification of the slab pair; the stage charts of the row's metric flow
are smooth into `M_k` (local Myers–Steenrod for the slice isometries and condition (4) in time).
Theorem 9.21(a), (b), (f) give the metric, time-vector, kernel and density fields, the
embedding clause gives smoothness and injectivity, Claim 9.21.1 gives the closeness on
overlaps, and Theorem 9.21(d) (timewise convergence in the correspondence) together with the
`W_1`-monotonicity of conjugate heat kernels gives the separation.

*Why the gluing is true.* Hamilton's centre-of-mass gluing (Hamilton 1995, Compactness
theorem, §4), slice by slice in `(M_k, g_k(T_k + t))`: with a locally finite partition of unity
on `ℛ*` subordinate to `W_α`, `ψ_k(x)` is the `g_k(T_k + t(x))`-centre of mass of the points
`ψ^α_k(x)`, which lie in a small convex ball for large `k` near each compact set (closeness on
overlaps; curvature and injectivity-radius bounds from the metric convergence). The transitions
`(ψ^β_k)⁻¹ ∘ ψ^α_k` are isometries between metrics converging in `C^∞` and tend to the identity
in `C⁰`, hence in `C^∞`; so `ψ_k = ψ^β_k ∘ τ_k` with `τ_k → id` in `C^∞`, and all convergence
fields pass to `ψ_k`. Injectivity on compacta for large `k`: near the diagonal by the `C^1`
closeness to the injective `ψ^β_k`, away from it by the separation field.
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
/-- **A local atlas of maps into the rows**: a countable open cover `W_α` of `ℛ*` and maps
`ψ^α_k : X^∞ → M_{φ(κ k)}` with the fields of `LimitRowGlueEventual` on `W_α`, close on
overlaps and separated off the diagonal. A statement shape, not a hypothesis. -/
structure LimitRowGlueLocalAtlas [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (hR : R.times = Iic 0)
    (κ : ℕ → ℕ) where
  /-- The index type of the atlas. -/
  ι : Type
  /-- The atlas is countable. -/
  countable : Countable ι
  /-- The open sets `W_α`. -/
  dom : ι → Set R.flow.SpaceTime
  dom_open : ∀ α, IsOpen (dom α)
  dom_subset : ∀ α, dom α ⊆ limitRowStar Z φ R C M a hI hIn hcompat
  /-- The `W_α` cover `ℛ*`. -/
  cover : limitRowStar Z φ R C M a hI hIn hcompat ⊆ ⋃ α, dom α
  /-- The spatial parts of the local maps `x ↦ (ψ^α_k x, T_k + t(x))`. -/
  map : ι → ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M
  /-- For large `k`, the local maps are injective on a compact `K ⊆ W_α`. -/
  eventually_injOn : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ dom α →
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ y ∈ K, (x.time : ℝ) = y.time → map α k x = map α k y → x = y
  /-- For large `k`, the slices of the local maps are smooth on a compact `K ⊆ W_α`. -/
  eventually_slice_smooth : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ dom α →
    ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
      ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => map α k (c.toSpaceTime (y, ⟨s, hs⟩)))
        {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ K}
  /-- For large `k`, the space-time reads of the local maps are smooth on a compact
  `K ⊆ W_α`. -/
  eventually_joint_smooth : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ dom α →
    ∀ᶠ k in atTop, ∀ (c : R.flow.RegularChart),
      ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
          (lrstRead (map α k) (Z (φ (κ k))).p c c') (lrstChartRegion₀ c c' K)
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
  /-- Claim 9.21.1: on compacta of `W_α ∩ W_β` the two local maps are `g_k`-close for large
  `k`. -/
  close : ∀ α β, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ dom α ∩ dom β →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
      riemannianEDistOf (I := 𝓘(ℝ, E))
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + x.time)) (map α k x) (map β k x) <
        ENNReal.ofReal ε
  /-- Off the diagonal, the images of same-time pairs stay a fixed `g_k`-distance apart. -/
  separated : ∀ α β, ∀ L : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact L →
    (∀ z ∈ L, z.1 ∈ dom α ∧ z.2 ∈ dom β ∧ (z.1.time : ℝ) = z.2.time ∧ z.1 ≠ z.2) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ z ∈ L,
      ENNReal.ofReal δ ≤ riemannianEDistOf (I := 𝓘(ℝ, E))
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + z.1.time)) (map α k z.1)
          (map β k z.2)

variable (E) in
/-- **Child (local maps).** In the situation of the core, along a further subsequence
`σ ∘ ns` of every subsequence `σ`, there is a local atlas of maps into the rows. See the
module docstring for why it is true. -/
def LimitRowGlueLocalAtlasStatement : Prop :=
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
        Nonempty (LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 (σ ∘ ns))

variable (E) in
/-- **Child (gluing).** In the situation of the core, for every subsequence `κ`, a local atlas
of maps along `κ` gives eventual glued maps along `κ`. See the module docstring for why it is
true. -/
def LimitRowGlueAssemblyStatement : Prop :=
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
        LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hZ.2.1 κ →
        Nonempty (LimitRowGlueEventual Z φ R C M a hI hIn hcompat hZ.2.1 κ)

/-- **The eventual glued maps over their two children** (local maps; gluing). -/
theorem limitRowGlueEventual_of_children (hloc : LimitRowGlueLocalAtlasStatement.{u} E)
    (hglue : LimitRowGlueAssemblyStatement.{u} E) : LimitRowGlueEventualStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨ns, hns, ⟨A⟩⟩ := hloc Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  exact ⟨ns, hns, hglue Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat _ (hσ.comp hns) A⟩

/-- **The gluing core over local maps and gluing.** -/
theorem limitRowGlueMapsCore_of_local (hloc : LimitRowGlueLocalAtlasStatement.{u} E)
    (hglue : LimitRowGlueAssemblyStatement.{u} E) : LimitRowGlueMapsCoreStatement.{u} E :=
  limitRowGlueMapsCore_of_eventual (limitRowGlueEventual_of_children hloc hglue)

end RicciFlow.Bamler.Structure
