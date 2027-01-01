/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue
import RicciFlow.Bamler.MetricFlow.FlowBoxConjugateMeasure
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-! # The gluing child: the map-independent fields

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455) and Theorem 9.12(d) (journal numbering; densities on the regular part).

* `exists_limitRowSpacetimeMapsAlong'_of_glue`: the gluing child along `σ = id`.
* `limitRowStar_subset_regularPart`: `ℛ* ⊆ ℛ` (Theorem 9.31, first assertion), from Air's
  export of Lemma 9.23 (`lemma923_chart_uniform_bounded`) and `isRegularPoint_restrict_iff`.
* `limitRowStarDensity` and `limitRowStarDensity_density_eq`: `v^∞` is the density of `ν^∞` on
  the regular part before time `0` (`regularPartConjugateDensity`, journal Theorem 9.12(d)),
  and `dν^∞_s = v^∞ dg^∞_s` in every regular chart at relatively interior times `s < 0`.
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

/-- **The gluing child along `σ = id`**: glued maps exist along some subsequence. -/
theorem exists_limitRowSpacetimeMapsAlong'_of_glue
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E) [NeZero (Module.finrank ℝ E)] (Y : ℝ)
    (Z : ℕ → LimitRow.{u} E Y) (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (hZ : IsLimitRowSlabLimit Z φ R C) (a : ℝ) (M : ℕ)
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      Nonempty (LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) := by
  obtain ⟨ns, hns, hD⟩ := hG Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat id strictMono_id
  exact ⟨ns, hns, hD⟩

/-- **`ℛ* ⊆ ℛ`** (Theorem 9.31, first assertion): a point of `ℛ*` of the window is a regular
point of the window limit (Lemma 9.23, `lemma923_chart_uniform_bounded`; the window has no last
time), hence of `R` (`isRegularPoint_restrict_iff`). -/
theorem limitRowStar_subset_regularPart [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hR : R.times = Iic 0) {a : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) :
    limitRowStar Z φ R C M a hI hIn hcompat ⊆ R.flow.regularPart := by
  rintro x ⟨hsw, hx⟩
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have h1 : a < (x.time : ℝ) := hsw.1
  have h2 : (x.time : ℝ) < 0 := hsw.2
  have hreg := (lemma923_chart_uniform_bounded hS hI hIn hcompat _ hx
    ⟨(x.time : ℝ) / 2, ⟨show (x.time : ℝ) / 2 ≤ 0 by linarith, by linarith, by linarith⟩,
      show (x.time : ℝ) < (x.time : ℝ) / 2 by linarith⟩).1
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  exact (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
    (limitRowWindowPoint Z φ R M a x.time.2 hsw x.point)).mp hreg

/-- **The limit density `v^∞`** (journal Theorem 9.12(d)): the density of the conjugate heat
flow `ν^∞` of `R` on the regular part at times `< 0` (`regularPartConjugateDensity`), `0`
elsewhere. -/
def limitRowStarDensity (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (hR : R.times = Iic 0) :
    R.flow.SpaceTime → ℝ :=
  regularPartConjugateDensity (F := R.flow) (J := R.times ∩ Iio 0) inter_subset_left
    (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
    (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left)

/-- **`dν^∞_s = v^∞ dg^∞_s`** in every regular chart of `R`, at relatively interior chart times
`s ∈ (a, 0)` (`comap_eq_withDensity_regularPartConjugateDensity`). -/
theorem limitRowStarDensity_density_eq (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hR : R.times = Iic 0) (a : ℝ) (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes)
    (hsw : s ∈ Ioo a 0) :
    Measure.comap (c.slice ⟨s, hs.1⟩)
        (R.conjugate.probability ⟨s, c.times_subset hs.1⟩ :
          Measure (R.flow.Slice ⟨s, c.times_subset hs.1⟩)) =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).withDensity
        fun y => ENNReal.ofReal (limitRowStarDensity R hR (c.toSpaceTime (y, ⟨s, hs.1⟩))) := by
  have hJr : ∀ s ∈ R.times ∩ Iio 0, ∃ t ∈ R.times ∩ Iio 0, s < t := by
    intro s hs
    have h0 : s < 0 := hs.2
    exact ⟨s / 2, ⟨by rw [hR]; exact show s / 2 ≤ 0 by linarith, show s / 2 < 0 by linarith⟩,
      by linarith⟩
  exact comap_eq_withDensity_regularPartConjugateDensity (F := R.flow) inter_subset_left
    (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
    (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) hJr c hs
    ⟨c.times_subset hs.1, hsw.2⟩


/-! ## The two children and the assembly -/

open scoped Classical in
/-- **The glued maps without their map-independent fields**: the data and fields of
`LimitRowSpacetimeMapsAlong' … κ` other than `star_subset_regular`, `dim_eq` and `density_eq`,
with the limit density fixed to `limitRowStarDensity R hR`. A statement shape, not a
hypothesis. -/
structure LimitRowSpacetimeGlueMaps [NeZero (Module.finrank ℝ E)] {Y : ℝ}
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
        limitRowStarDensity R hR x| < ε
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
/-- **Child (dimension).** In the situation of the core, every regular chart of `R` meeting `ℛ*`
has dimension `dim E`. -/
def LimitRowStarDimStatement : Prop :=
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
      ∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times),
        c.toSpaceTime p ∈ limitRowStar Z φ R C M a hI hIn hcompat → c.dim = Module.finrank ℝ E

variable (E) in
/-- **Child (gluing proper).** In the situation of the core, along a further subsequence
`σ ∘ ns` of every subsequence `σ`, there are glued maps with all fields of
`LimitRowSpacetimeMapsAlong'` except the map-independent ones, with `v^∞ = limitRowStarDensity`. -/
def LimitRowSpacetimeGlueMapsStatement : Prop :=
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
        Nonempty (LimitRowSpacetimeGlueMaps Z φ R C M a hI hIn hcompat hZ.2.1 (σ ∘ ns))

/-- **The gluing child over its two children** (dimension, gluing proper); `ℛ* ⊆ ℛ` and the
density identity are proved here. -/
theorem limitRowSpacetimeGlueAlong_of_children (hdim : LimitRowStarDimStatement.{u} E)
    (hmaps : LimitRowSpacetimeGlueMapsStatement.{u} E) :
    LimitRowSpacetimeGlueAlongStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨ns, hns, ⟨G⟩⟩ := hmaps Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  exact ⟨ns, hns, ⟨
    { domain := G.domain
      map := G.map
      densityLimit := limitRowStarDensity R hZ.2.1
      domain_open := G.domain_open
      domain_mono := G.domain_mono
      domain_subset := G.domain_subset
      exhausts := G.exhausts
      injOn := G.injOn
      star_subset_regular := limitRowStar_subset_regularPart hZ.2.1 hS hI hIn hcompat
      dim_eq := hdim Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
      slice_smooth := G.slice_smooth
      slice_metric := G.slice_metric
      joint_smooth := G.joint_smooth
      joint_metric := G.joint_metric
      time_vector := G.time_vector
      radius_lower := G.radius_lower
      density_lower := G.density_lower
      density_tendsto := G.density_tendsto
      density_joint := G.density_joint
      density_eq := fun c s hs hsw => limitRowStarDensity_density_eq R hZ.2.1 a c s hs hsw
      kernel_pairs := G.kernel_pairs }⟩⟩

end RicciFlow.Bamler.Structure
