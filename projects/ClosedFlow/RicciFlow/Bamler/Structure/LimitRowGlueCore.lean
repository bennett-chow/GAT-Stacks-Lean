/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueMapsDensity

/-! # The gluing core over the eventual glued maps and the topology of `ℛ*`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21): the choice of the exhaustion `U_1 ⊂ U_2 ⊂ ⋯` of `ℛ*`
on which the glued maps `ψ_k` are injective and smooth.

`limitRowGlueMapsCore_of_children` proves `LimitRowGlueMapsCoreStatement E` from two children:

* `LimitRowGlueEventualStatement E` (**the eventual glued maps**): along a further subsequence
  `σ ∘ ns` of every subsequence `σ`, maps `ψ_k : X^∞ → M_k` with every convergence field of
  `LimitRowGlueMapsCore` (on compacta of `ℛ*`), such that for every compact `K ⊆ ℛ*`, for all
  large `k`, `ψ_k` is smooth on `K` (slice by slice and jointly in every regular chart) and
  the time-preserving map `x ↦ (ψ_k x, T_k + t(x))` is injective on `K`
  (`LimitRowGlueEventual`). No domain is chosen.
* `LimitRowStarTopologyStatement E` (**topology of `ℛ*`**): `ℛ*` is weakly locally compact and
  σ-compact in its subspace topology.

*The assembly* (proved here, no further input): `ℛ*` is open (`isOpen_limitRowStar`), so a
compact exhaustion of the subspace `ℛ*` gives open `V_0 ⊆ V_1 ⊆ ⋯` in space-time, each inside
a compact subset of `ℛ*`, eventually containing every compact subset of `ℛ*`
(`exists_open_exhaustion_of_isOpen`). For each `m` the maps are smooth and injective on `V_m`
for `k ≥ N_m`; with `N'_m = max_{j < m} N_j` and `m(k)` the largest `m ≤ k` with `N'_m ≤ k`,
the domains `U_k = V_{m(k) - 1}` (`U_k = ∅` when `m(k) = 0`) are open, increasing and exhaust
`ℛ*`, and the maps are smooth and injective on `U_k` for **every** `k`.

*Why the eventual child is true.* `thm921_atlas_of_setting` along `σ ∘ ns` gives a countable
atlas of `ℛ*` by `ConvergenceChart`s; the stage charts read in `M_k` are smooth embeddings; a
centre-of-mass gluing on `(M_k, g_k(T_k + t))` with a locally finite partition of unity on
`ℛ*` subordinate to the atlas gives `ψ_k`, defined and smooth near each compact `K ⊆ ℛ*` for
large `k`, with the same `C^∞_loc` limits (the transitions tend to the identity, Claim 9.21.1).
Injectivity on `K` for large `k`: near the diagonal the maps are `C^1`-close to injective local
maps; far from it, points with distinct limits have stage images at distance bounded below
(Theorem 9.21(d), timewise convergence in the correspondence).

*Why the topology child is true.* Every point of `ℛ* ⊆ ℛ` lies in the open image of a regular
chart `Carrier × times` (an open embedding; `Carrier` is a finite-dimensional manifold and
`times` an interval), so `ℛ*` is locally compact; `ℛ*` is the union of the images of the
countable atlas of `thm921_atlas_of_setting`, each σ-compact.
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

/-! ## A compact exhaustion of an open set by open sets -/

/-- **An open exhaustion of an open, weakly locally compact, σ-compact set** `S`: open
`V_0 ⊆ V_1 ⊆ ⋯`, each inside a compact subset of `S`, eventually containing every compact
subset of `S`. -/
theorem exists_open_exhaustion_of_isOpen {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsOpen S) [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S] :
    ∃ V : ℕ → Set X, (∀ m, IsOpen (V m)) ∧ Monotone V ∧
      (∀ m, ∃ K : Set X, IsCompact K ∧ V m ⊆ K ∧ K ⊆ S) ∧
      ∀ K : Set X, IsCompact K → K ⊆ S → ∃ m, K ⊆ V m := by
  let Kx := CompactExhaustion.choice S
  refine ⟨fun m => Subtype.val '' interior (Kx m), fun m => ?_, fun m n h => ?_, fun m => ?_,
    fun K hK hKS => ?_⟩
  · exact hS.isOpenMap_subtype_val _ isOpen_interior
  · exact image_mono (interior_mono (Kx.subset h))
  · refine ⟨Subtype.val '' Kx m, (Kx.isCompact m).image continuous_subtype_val,
      image_mono interior_subset, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  · have hK' : IsCompact (Subtype.val ⁻¹' K : Set S) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKS]
      exact hK
    obtain ⟨n, hn⟩ := Kx.exists_superset_of_isCompact hK'
    refine ⟨n + 1, fun x hx => ⟨⟨x, hKS hx⟩, Kx.subset_interior_succ n (hn hx), rfl⟩⟩

/-! ## The two children -/

open scoped Classical in
/-- **The eventual glued maps**: maps `ψ_k : X^∞ → M_{φ(κ k)}` with the convergence fields of
`LimitRowGlueMapsCore … κ`, smooth and injective (as time-preserving maps) on every compact
subset of `ℛ*` for all large `k`. A statement shape, not a hypothesis. -/
structure LimitRowGlueEventual [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (hR : R.times = Iic 0)
    (κ : ℕ → ℕ) where
  /-- The spatial parts of the time-preserving maps `x ↦ (ψ_k x, T_k + t(x))`. -/
  map : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M
  /-- For large `k`, the time-preserving maps are injective on a compact `K ⊆ ℛ*`. -/
  eventually_injOn : ∀ K : Set R.flow.SpaceTime, IsCompact K →
    K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∀ᶠ k in atTop,
      ∀ x ∈ K, ∀ y ∈ K, (x.time : ℝ) = y.time → map k x = map k y → x = y
  /-- For large `k`, the slices of `ψ_k` read through regular charts are smooth on a compact
  `K ⊆ ℛ*`. -/
  eventually_slice_smooth : ∀ K : Set R.flow.SpaceTime, IsCompact K →
    K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∀ᶠ k in atTop,
      ∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
        ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => map k (c.toSpaceTime (y, ⟨s, hs⟩)))
          {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ K}
  /-- For large `k`, the space-time reads of `ψ_k` are jointly smooth on a compact
  `K ⊆ ℛ*`. -/
  eventually_joint_smooth : ∀ K : Set R.flow.SpaceTime, IsCompact K →
    K ⊆ limitRowStar Z φ R C M a hI hIn hcompat → ∀ᶠ k in atTop,
      ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
          (lrstRead (map k) (Z (φ (κ k))).p c c') (lrstChartRegion₀ c c' K)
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
/-- **Child (eventual glued maps).** In the situation of the core, along a further subsequence
`σ ∘ ns` of every subsequence `σ`, there are maps with the fields of `LimitRowGlueEventual`.
See the module docstring for why it is true. -/
def LimitRowGlueEventualStatement : Prop :=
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
        Nonempty (LimitRowGlueEventual Z φ R C M a hI hIn hcompat hZ.2.1 (σ ∘ ns))

variable (E) in
/-- **Child (topology of `ℛ*`).** In the situation of the core, `ℛ*` is weakly locally compact
and σ-compact in its subspace topology. See the module docstring for why it is true. -/
def LimitRowStarTopologyStatement : Prop :=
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
      WeaklyLocallyCompactSpace (limitRowStar Z φ R C M a hI hIn hcompat) ∧
        SigmaCompactSpace (limitRowStar Z φ R C M a hI hIn hcompat)

/-! ## The assembly -/

section Assembly

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- The maps at stage `k` are injective, slice-smooth and jointly smooth on `U`. -/
def LimitRowGlueEventual.Good (G : LimitRowGlueEventual Z φ R C M a hI hIn hcompat hR κ)
    (U : Set R.flow.SpaceTime) (k : ℕ) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, (x.time : ℝ) = y.time → G.map k x = G.map k y → x = y) ∧
  (∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times),
    ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => G.map k (c.toSpaceTime (y, ⟨s, hs⟩)))
      {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ U}) ∧
  ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
      (lrstRead (G.map k) (Z (φ (κ k))).p c c') (lrstChartRegion₀ c c' U)

theorem LimitRowGlueEventual.Good.mono
    {G : LimitRowGlueEventual Z φ R C M a hI hIn hcompat hR κ} {U U' : Set R.flow.SpaceTime}
    {k : ℕ} (h : G.Good U k) (hU : U' ⊆ U) : G.Good U' k :=
  ⟨fun x hx y hy => h.1 x (hU hx) y (hU hy),
    fun c s hs => (h.2.1 c s hs).mono fun _ hy => hU hy,
    fun c c' hc' => (h.2.2 c c' hc').mono fun _ hq => ⟨hq.1, hq.2.1, fun h' => hU (hq.2.2 h')⟩⟩

theorem LimitRowGlueEventual.good_empty
    (G : LimitRowGlueEventual Z φ R C M a hI hIn hcompat hR κ) (k : ℕ) : G.Good ∅ k := by
  refine ⟨fun x hx => hx.elim, fun c s hs => ?_, fun c c' _ => ?_⟩
  · have he : {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ (∅ : Set R.flow.SpaceTime)} = ∅ := by
      ext y
      simp
    rw [he]
    exact contMDiffOn_empty
  · have he : lrstChartRegion₀ c c' (∅ : Set R.flow.SpaceTime) = ∅ := by
      ext q
      simp only [mem_empty_iff_false, iff_false]
      exact fun hq => (hq.2.2 (interior_subset hq.1)).elim
    rw [he]
    exact contMDiffOn_empty

theorem LimitRowGlueEventual.eventually_good
    (G : LimitRowGlueEventual Z φ R C M a hI hIn hcompat hR κ) {K : Set R.flow.SpaceTime}
    (hK : IsCompact K) (hKS : K ⊆ limitRowStar Z φ R C M a hI hIn hcompat) :
    ∀ᶠ k in atTop, G.Good K k :=
  (G.eventually_injOn K hK hKS).and
    ((G.eventually_slice_smooth K hK hKS).and (G.eventually_joint_smooth K hK hKS))

end Assembly

/-- **The gluing core over its two children** (eventual glued maps; topology of `ℛ*`): the
exhaustion `U_k = V_{m(k) - 1}` with the threshold diagonal of the module docstring. -/
theorem limitRowGlueMapsCore_of_children (hev : LimitRowGlueEventualStatement.{u} E)
    (htop : LimitRowStarTopologyStatement.{u} E) : LimitRowGlueMapsCoreStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨ns, hns, ⟨G⟩⟩ := hev Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨hwl, hsc⟩ := htop Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨V, hVo, hVm, hVc, hVex⟩ :=
    exists_open_exhaustion_of_isOpen (isOpen_limitRowStar hZ.2.1 hS hI hIn hcompat)
  choose Kc hKc hVK hKS using hVc
  have hN : ∀ m, ∃ N, ∀ k ≥ N, G.Good (V m) k := fun m =>
    (eventually_atTop.1 (G.eventually_good (hKc m) (hKS m))).imp fun _ hN k hk =>
      (hN k hk).mono (hVK m)
  choose N hN using hN
  set N' : ℕ → ℕ := fun m => (Finset.range m).sup N with hN'def
  have hN'm : Monotone N' := fun m n h => Finset.sup_mono (Finset.range_subset_range.2 h)
  set W : ℕ → Set R.flow.SpaceTime := fun m => if m = 0 then ∅ else V (m - 1) with hWdef
  have hWgood : ∀ m k, N' m ≤ k → G.Good (W m) k := by
    intro m k hk
    rcases m with _ | j
    · simp only [hWdef, ite_true]
      exact G.good_empty k
    · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact hN j k ((Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_self j))).trans hk)
  have hWm : Monotone W := by
    intro m n h
    rcases m with _ | i
    · simp only [hWdef, ite_true]
      exact empty_subset _
    · rcases n with _ | j
      · omega
      · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        exact hVm (by omega)
  have hWo : ∀ m, IsOpen (W m) := by
    intro m
    rcases m with _ | j
    · simp only [hWdef, ite_true]
      exact isOpen_empty
    · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact hVo j
  have hWS : ∀ m, W m ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    intro m
    rcases m with _ | j
    · simp only [hWdef, ite_true]
      exact empty_subset _
    · simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact (hVK j).trans (hKS j)
  set mk : ℕ → ℕ := fun k => Nat.findGreatest (fun m => N' m ≤ k) k with hmkdef
  have hmk : ∀ k, N' (mk k) ≤ k := fun k =>
    Nat.findGreatest_spec (P := fun m => N' m ≤ k) (Nat.zero_le k) (by simp [hN'def])
  have hmkm : Monotone mk := fun k l h => Nat.findGreatest_mono (fun _ hm => hm.trans h) h
  refine ⟨ns, hns, ⟨
    { domain := fun k => W (mk k)
      map := G.map
      domain_open := fun k => hWo (mk k)
      domain_mono := fun k l h => hWm (hmkm h)
      domain_subset := fun k => hWS (mk k)
      exhausts := fun K hK hKS' => ?_
      injOn := fun k => (hWgood (mk k) k (hmk k)).1
      slice_smooth := fun c k s hs => (hWgood (mk k) k (hmk k)).2.1 c s hs
      slice_metric := G.slice_metric
      joint_smooth := fun c k c' hc' => (hWgood (mk k) k (hmk k)).2.2 c c' hc'
      joint_metric := G.joint_metric
      time_vector := G.time_vector
      density_joint := G.density_joint
      kernel_pairs := G.kernel_pairs }⟩⟩
  obtain ⟨m₀, hm₀⟩ := hVex K hK hKS'
  refine eventually_atTop.2 ⟨max (m₀ + 1) (N' (m₀ + 1)), fun k hk => ?_⟩
  have h1 : m₀ + 1 ≤ mk k :=
    Nat.le_findGreatest (P := fun m => N' m ≤ k) (le_of_max_le_left hk) (le_of_max_le_right hk)
  refine hm₀.trans (le_trans ?_ (hWm h1))
  simp only [hWdef, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  exact subset_rfl

/-! ## The topology of `ℛ*` -/

/-- **The topology child** (`LimitRowStarTopologyStatement E`). Every point of `ℛ* ⊆ ℛ` has a
regular chart whose times are a neighbourhood of its time `< 0`, and the image of a compact
chart box inside the open set `ℛ*` is a compact neighbourhood; the regular part is second
countable (`secondCountableTopology_regularPart_of_ordConnected`), so `ℛ*` is σ-compact. -/
theorem limitRowStarTopology : LimitRowStarTopologyStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  have hR : R.times = Iic 0 := hZ.2.1
  set S := limitRowStar Z φ R C M a hI hIn hcompat with hSdef
  have hSo : IsOpen S := isOpen_limitRowStar hR hS hI hIn hcompat
  have hSR : S ⊆ R.flow.regularPart := limitRowStar_subset_regularPart hR hS hI hIn hcompat
  have hwl : WeaklyLocallyCompactSpace S := by
    refine ⟨fun y => ?_⟩
    obtain ⟨c, hct, ⟨p, t⟩, hq⟩ := hSR y.2
    have htime : (t : ℝ) = ((y : R.flow.SpaceTime).time : ℝ) := by rw [← hq]; rfl
    have ht0 : (t : ℝ) < 0 := htime ▸ y.2.1.2
    have hctn : c.times ∈ 𝓝 (t : ℝ) := by
      have hI0 : R.times ∈ 𝓝 (t : ℝ) :=
        mem_of_superset (Iic_mem_nhds ht0) fun z hz => by rw [hR]; exact hz
      rw [htime] at hI0 ⊢
      rwa [nhdsWithin_eq_nhds.2 hI0] at hct
    have hpre : c.toSpaceTime ⁻¹' S ∈ 𝓝 (p, t) :=
      c.isOpenEmbedding_toSpaceTime.continuous.continuousAt.preimage_mem_nhds
        (by rw [hq]; exact hSo.mem_nhds y.2)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hpre
    obtain ⟨u', hu', hu'v⟩ := (mem_nhds_subtype _ _ _).1 hv
    obtain ⟨δ, hδ, hδu⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hu' hctn)
    have : LocallyCompactSpace c.Carrier :=
      Manifold.locallyCompact_of_finiteDimensional (𝓡 c.dim)
    obtain ⟨Kc, hKn, hKu, hKc⟩ := local_compact_nhds hu
    set Tc : Set c.times := Subtype.val ⁻¹' Metric.closedBall (t : ℝ) δ with hTcdef
    have hTc : IsCompact Tc := by
      rw [Subtype.isCompact_iff, hTcdef, Subtype.image_preimage_coe,
        inter_eq_right.2 fun z hz => (hδu hz).2]
      exact isCompact_closedBall _ _
    have hTn : Tc ∈ 𝓝 t := continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ hδ)
    have hQS : c.toSpaceTime '' (Kc ×ˢ Tc) ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      exact huv ⟨hKu hz.1, hu'v (hδu hz.2).1⟩
    have hQc : IsCompact (c.toSpaceTime '' (Kc ×ˢ Tc)) :=
      (hKc.prod hTc).image c.isOpenEmbedding_toSpaceTime.continuous
    have hQn : c.toSpaceTime '' (Kc ×ˢ Tc) ∈ 𝓝 (y : R.flow.SpaceTime) := by
      rw [← hq]
      exact c.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds (prod_mem_nhds hKn hTn)
    refine ⟨Subtype.val ⁻¹' (c.toSpaceTime '' (Kc ×ˢ Tc)), ?_,
      continuous_subtype_val.continuousAt.preimage_mem_nhds hQn⟩
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hQS]
    exact hQc
  have : SecondCountableTopology R.flow.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected (by rw [hR]; exact ordConnected_Iic)
      (by rw [hR]; exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩)
  have : SecondCountableTopology S := (Topology.IsEmbedding.inclusion hSR).secondCountableTopology
  refine ⟨hwl, ?_⟩
  choose K hKc hxK using fun x : S => exists_compact_mem_nhds x
  rcases countable_cover_nhds hxK with ⟨s, hsc, hsU⟩
  refine SigmaCompactSpace.of_countable _ (hsc.image K) (forall_mem_image.2 fun x _ => hKc x) ?_
  rwa [sUnion_image]

/-- **The gluing core over the eventual glued maps** (the topology child is
`limitRowStarTopology`). -/
theorem limitRowGlueMapsCore_of_eventual (hev : LimitRowGlueEventualStatement.{u} E) :
    LimitRowGlueMapsCoreStatement.{u} E :=
  limitRowGlueMapsCore_of_children hev limitRowStarTopology

end RicciFlow.Bamler.Structure
