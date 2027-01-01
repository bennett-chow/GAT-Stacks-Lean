/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueKernel

/-! # The extended space-time core over two named children (gluing; whole sequence)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455) and Definition 9.30; Theorem 9.21 in atlas form
(`thm921_atlas_of_setting`, `ConvergenceChartAtlas.lean`).

`LimitRowSpacetimeMapsAlong' … κ` is `LimitRowSpacetimeMaps'` along a subsequence `κ` of the
window sequence, with `ℛ*` (`limitRowStar`) of the **original** sequence `φ`: maps
`ψ_k : X^∞ → M_{φ(κ k)}` on an exhaustion `U_k` of `ℛ*`, with all the fields of the core and the
two-point kernel field. Along `κ = id` it is `LimitRowSpacetimeMaps'` (`toPrimeOfId`).

`limitRowSpacetimeAlong'_of_children`: the extended core `LimitRowSpacetimeAlongStatement' E`
from the two children

* `LimitRowSpacetimeGlueAlongStatement E` (**gluing**, implementational): along a further
  subsequence `σ ∘ ns` of every subsequence `σ`, glued maps exist. *Why true.* This is what
  `thm921_atlas_of_setting` gives chartwise along `σ ∘ ns`, with `ℛ*` of the original
  sequence: a countable locally finite atlas of `ℛ*_{<0}` by `ConvergenceChart`s whose
  transitions tend to the identity (`TransitionsTendstoId`, Claim 9.21.1) and with two-point
  kernel convergence (`HeatKernelPairTendsto`, Theorem 9.21(b)). Gluing the chartwise maps on
  a compact exhaustion by a centre of mass in charts (or Bamler's construction in the proof of
  Theorem 9.31) gives one injective map on `U_k` with the same `C^∞_loc` limits; the floors
  follow from the metric convergence and the positivity of `v^∞` on `ℛ`.
* `LimitRowSpacetimeWholeSequenceStatement E` (**whole sequence**, mathematical): if glued
  maps exist along a further subsequence of every subsequence, they exist along the sequence.
  *Why true.* Its conclusion is Theorem 9.31 itself (Bamler II states it along the given
  sequence, Definition 9.30 using witnesses along the whole sequence). Route: metrize the
  convergence on a compact exhaustion `K_m` of `ℛ*` by a defect `d_k(ψ)` (a weighted sum over
  `m`, chart pairs of a countable atlas and orders `p` of the truncated `C^p` distances of
  the metric, time-vector and density coefficients and of the two-point kernel on `K_m`), take
  `ψ_k` with `d_k(ψ_k) ≤ inf d_k + 1/k`; every subsequence has a further subsequence with
  admissible maps of defect `→ 0`, so `d_k(ψ_k) → 0` along the whole sequence. The floors and
  injectivity are not part of a defect; they follow from the convergence (curvature of `g^∞`
  bounded on compacta, `v^∞ > 0` on `ℛ`, injectivity of the limit charts), as in the proof of
  Theorem 9.31.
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
/-- **The glued maps of Theorem 9.31 along a subsequence `κ`**, with `ℛ*` of the original
sequence `φ` and the two-point kernel field (see the module docstring). A statement shape,
not a hypothesis. -/
structure LimitRowSpacetimeMapsAlong' [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ) where
  /-- The exhaustion `U_k` of `ℛ*`. -/
  domain : ℕ → Set R.flow.SpaceTime
  /-- The spatial parts of the time-preserving maps `x ↦ (ψ_k x, T_k + t(x))`. -/
  map : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M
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
  /-- A uniform curvature-radius floor on compacta of `ℛ*`. -/
  radius_lower : ∀ K : Set R.flow.SpaceTime, IsCompact K →
    K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      ENNReal.ofReal r ≤ curvatureRadius (Z (φ (κ k))).S (map k x) ((Z (φ (κ k))).T + (x.time : ℝ))
  /-- A uniform conjugate-kernel floor on compacta of `ℛ*`, on a time window. -/
  density_lower : ∀ K : Set R.flow.SpaceTime, IsCompact K →
    K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        c ≤ (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (map k x)
          ((Z (φ (κ k))).T + (x.time : ℝ) + σ)
  /-- `v_k ∘ ψ_k → v^∞` locally uniformly on `ℛ*`. -/
  density_tendsto : ∀ K : Set R.flow.SpaceTime, IsCompact K →
    K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
      |(Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (map k x) ((Z (φ (κ k))).T + (x.time : ℝ)) -
        densityLimit x| < ε
  /-- `v_k ∘ ψ_k → v^∞` jointly in `C^∞` on space-time compacta of `ℛ*`. -/
  density_joint : ∀ c : R.flow.RegularChart,
    ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    MapCInfConvergenceOnCompacts
      (lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat))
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
  /-- Two-point kernel convergence on compacta of `{(x, y) ∈ ℛ* × ℛ* : t(y) < t(x)}`. -/
  kernel_pairs : ∀ K : Set (R.flow.SpaceTime × R.flow.SpaceTime), IsCompact K →
    (∀ z ∈ K, z.1 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧
      z.2 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧ (z.2.time : ℝ) < z.1.time) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z ∈ K,
      |(Z (φ (κ i))).K (map i z.1) ((Z (φ (κ i))).T + z.1.time) (map i z.2)
          ((Z (φ (κ i))).T + z.2.time) - R.flow.regularPartHeatKernel z.1 z.2| < ε

namespace LimitRowSpacetimeMapsAlong'

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- Along `κ = id` the subsequential glued maps are the extended glued maps. -/
def toPrimeOfId (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) :
    LimitRowSpacetimeMaps' Z φ R C M a hI hIn hcompat where
  toMaps :=
    { domain := D.domain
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
      density_eq := D.density_eq }
  kernel_pairs := D.kernel_pairs

end LimitRowSpacetimeMapsAlong'

variable (E) in
/-- **Child (gluing, implementational).** In the situation of the core, along a further
subsequence `σ ∘ ns` of every subsequence `σ`, glued maps with `ℛ*` of the original sequence
exist. See the module docstring for why it is true. -/
def LimitRowSpacetimeGlueAlongStatement : Prop :=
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
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Nonempty (LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat (σ ∘ ns))

variable (E) in
/-- **Child (whole sequence, mathematical).** In the situation of the core, if glued maps exist
along a further subsequence of every subsequence, they exist along the sequence itself. See the
module docstring for why it is true. -/
def LimitRowSpacetimeWholeSequenceStatement : Prop :=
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
      (∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Nonempty (LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat (σ ∘ ns))) →
      Nonempty (LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)

/-- **The extended core over the two children.** -/
theorem limitRowSpacetimeAlong'_of_children (hglue : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hwhole : LimitRowSpacetimeWholeSequenceStatement.{u} E) :
    LimitRowSpacetimeAlongStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨D⟩ := hwhole Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
    (hglue Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat)
  exact ⟨D.toPrimeOfId⟩

/-- **The core over the two children.** -/
theorem limitRowSpacetimeAlong_of_children (hglue : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hwhole : LimitRowSpacetimeWholeSequenceStatement.{u} E) :
    LimitRowSpacetimeAlongStatement.{u} E :=
  limitRowSpacetimeAlong_of_prime (limitRowSpacetimeAlong'_of_children hglue hwhole)

end RicciFlow.Bamler.Structure
