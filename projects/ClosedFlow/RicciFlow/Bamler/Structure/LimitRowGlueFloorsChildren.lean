/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueMapsDensity
import RicciFlow.Bamler.Structure.LimitRowLocalChartsRadiusPiece

/-! # The two floors of the glued maps over three named children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21), the curvature-radius and conjugate-kernel floors of
the glued maps. The per-chart floors (`limitRowLocalChartsRadiusFloor`) are about the maps of
one `ConvergenceChart`; the floors here are about the maps `ψ_k = G.map k` of an arbitrary
gluing core `G` (`LimitRowGlueMapsCore`), which are not chart maps, so the per-chart results
do not apply to them directly. The assembly of the radius floor follows
`limitRowLocalChartsRadiusFloor_of_children` (with `radiusFloor_choice`), over the analogous
children for `G`.

* `limitRowGlueRadiusFloor_of_children`: `LimitRowGlueRadiusFloorStatement E` over
  `LimitRowGlueFloorsCaptureStatement E` (ball capture) and
  `LimitRowGlueFloorsCurvatureStatement E` (curvature bound).
* `limitRowGlueDensityFloor_of_children`: `LimitRowGlueDensityFloorStatement E` over the same
  capture child (at the centre `y = ψ_k x`), `LimitRowStarDensityFloorStatement E`
  (`v^∞ > 0` on `ℛ*`, uniformly on compacta) and the proved `limitRowGlueDensityTendsto`.

*Why the capture child is true.* Fix a compact `K ⊆ ℛ*`. `ℛ*` is open
(`isOpen_limitRowStar`) and lies in `ℛ` with times in `(a, 0)`, so `K` is covered by finitely
many compact chart boxes `c(c'⁻¹ Q × [α, β])` inside `ℛ*`, and each box has a thickening
`L'_box = c(c'⁻¹ Q' × [α - η, β + η]) ⊆ ℛ*`, `Q'` a compact neighbourhood of `Q`; let `L'` be
their union. Eventually `L' ⊆ U_k` (`exhausts`), where `ψ_k` is injective on time slices
(`injOn`) and its slices are smooth (`slice_smooth`), with pulled-back metrics `C⁰`-close to
`g^∞` (`slice_metric`, order `0`), hence nondegenerate: each slice of `ψ_k` on `int Q'` is an
injective local diffeomorphism into `M_k` (equal dimensions, `dim_eq` of the glued maps), and
`ψ_k^* g_k ≥ g^∞ / 2` there. So a `g_k(T_k + t)`-curve from `ψ_k x` of length `< ρ`, `ρ` below a
quarter of the `g^∞`-distance from `Q` to `∂Q'`, cannot leave the image of the slice of `int Q'`
(`ball_subset_image_of_metric_lower_on_opens`). For the time shift, `time_vector` makes the
worldline velocity `∂_σ (ψ_k ∘ c)(σ, z)` tend to `0` uniformly on the thickened box, and the
curvature child bounds the distortion of `g_k` along `ψ_k(L')`; so for `|s - (T_k + t)| ≤ ρ²`
(`ρ² ≤ η`) the slice of `ψ_k` at time `s - T_k` still covers the `g_k(T_k + t)`-ball of radius
`ρ` about `ψ_k x`, with preimages in `L'`.

*Why the curvature child is true.* On a compact `L' ⊆ ℛ*`, covered by finitely many chart boxes,
`|Rm_{g^∞}|` is bounded by some `A₀`; by `joint_metric` at order `2` the pulled-back metrics
`ψ_k^* g_k` converge in `C²` on the boxes, and the slices of `ψ_k` are local diffeomorphisms
there (as above), so `|Rm_{g_k}|(ψ_k x', T_k + t(x')) = |Rm_{ψ_k^* g_k}|(x')`
(`curvDerivNorm_localPullMetric`) is at most `A₀ + 1` for large `k`.

*Why the density floor child is true.* `v^∞ = limitRowStarDensity R hR` is, in every regular
chart, the chart density of `ν^∞` (`regularPartConjugateDensity_toSpaceTime_eq_of_lt`), a
nonnegative smooth solution of the conjugate heat equation `□* v = 0` of the chart metric;
`ν^∞_s` has full support on the slice (metric flow pair, Bamler II Definition 5.1), so `v^∞` is
not identically zero on any chart box and the strong maximum principle gives `v^∞ > 0` on `ℛ`
at times `< 0`. Being continuous on the open `ℛ*`, it has a positive minimum on each compact
`K ⊆ ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The three children -/

variable (E) in
/-- **Child (ball capture for the glued maps).** In the situation of the gluing core, for the
maps `ψ_k` of every core along every subsequence `κ` and every compact `K ⊆ ℛ*`, there are a
compact `L' ⊆ ℛ*` and `ρ > 0` such that, for large `k`, for `x ∈ K`, every time `s` with
`|s - (T_k + t(x))| ≤ ρ²` and every point `y` of the `g_k(T_k + t(x))`-ball of radius `ρ` about
`ψ_k x`, there is `x' ∈ L'` with `t(x') = s - T_k` and `ψ_k x' = y`. See the module docstring
for why it is true. -/
def LimitRowGlueFloorsCaptureStatement : Prop :=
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
        K ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
        ∃ L' : Set R.flow.SpaceTime, IsCompact L' ∧
          L' ⊆ limitRowStar Z φ R C M a hI hIn hcompat ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ s : ℝ,
          |s - ((Z (φ (κ k))).T + (x.time : ℝ))| ≤ ρ ^ 2 →
          ∀ y : (Z (φ (κ k))).M,
            riemannianEDistOf (I := 𝓘(ℝ, E))
              ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + (x.time : ℝ)))
              (G.map k x) y < ENNReal.ofReal ρ →
            ∃ x' ∈ L', (x'.time : ℝ) = s - (Z (φ (κ k))).T ∧ G.map k x' = y

variable (E) in
/-- **Child (curvature bound for the glued maps).** In the situation of the gluing core, for
the maps `ψ_k` of every core along every subsequence `κ` and every compact `L' ⊆ ℛ*`, there is
`A` with `|Rm_{g_k(T_k + t(x))}|(ψ_k x) ≤ A` for `x ∈ L'`, for large `k`. See the module
docstring for why it is true. -/
def LimitRowGlueFloorsCurvatureStatement : Prop :=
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
      ∀ L' : Set R.flow.SpaceTime, IsCompact L' →
        L' ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
        ∃ A : ℝ, ∀ᶠ k in atTop, ∀ x ∈ L',
          Real.sqrt (normSq0S
            ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + (x.time : ℝ)))
            (G.map k x) 4
            ((Z (φ (κ k))).S.base.rm04 ((Z (φ (κ k))).T + (x.time : ℝ)) (G.map k x))) ≤ A

variable (E) in
/-- **Child (`v^∞ > 0` on `ℛ*`, uniformly on compacta).** In the situation of the gluing core,
for every compact `K ⊆ ℛ*` there is `c > 0` with `c ≤ v^∞` on `K`, where
`v^∞ = limitRowStarDensity R hR`. A statement about the limit alone (no maps). See the module
docstring for why it is true. -/
def LimitRowStarDensityFloorStatement : Prop :=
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
      ∀ K : Set R.flow.SpaceTime, IsCompact K →
        K ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
        ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ limitRowStarDensity R hZ.2.1 x

/-! ## The two assemblies -/

/-- **The radius floor of the glued maps over the capture and curvature children**: with
`r = min(ρ, 1/(max(A, 0) + 1))` (`radiusFloor_choice`), every point of the parabolic `r`-ball
about `(ψ_k x, T_k + t(x))` is `(ψ_k x', T_k + t(x'))` with `x' ∈ L'`, where `|Rm| ≤ A ≤ r⁻²`. -/
theorem limitRowGlueRadiusFloor_of_children (hcap : LimitRowGlueFloorsCaptureStatement.{u} E)
    (hcurv : LimitRowGlueFloorsCurvatureStatement.{u} E) :
    LimitRowGlueRadiusFloorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs
  obtain ⟨L', hL', hL's, ρ, hρ, hball⟩ :=
    hcap Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs
  obtain ⟨A, hA⟩ := hcurv Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G L' hL' hL's
  obtain ⟨hr0, hrρ, hAr⟩ := radiusFloor_choice (A := A) hρ
  set r := min ρ (1 / (max A 0 + 1)) with hr
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hball, hA] with k hk hkA
  intro x hx
  have hadm : IsCurvatureRadius (Z (φ (κ k))).S (G.map k x)
      ((Z (φ (κ k))).T + (x.time : ℝ)) r := by
    refine ⟨hr0, fun s _ hst y hy => ?_⟩
    have hsq : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr0.le hrρ 2
    obtain ⟨x', hx', ht', rfl⟩ := hk x hx s (hst.trans hsq) y
      (hy.trans_le (ENNReal.ofReal_le_ofReal hrρ))
    have hs : s = (Z (φ (κ k))).T + (x'.time : ℝ) := by rw [ht']; ring
    subst hs
    exact (hkA x' hx').trans hAr
  exact hadm.le_radius

/-- **The kernel floor of the glued maps over the capture child and `v^∞ > 0`**: with `L'`, `ρ`
from the capture child and `2c ≤ v^∞` on `L'`, take `η = ρ²`; for `|σ| ≤ η` the point
`(ψ_k x, T_k + t(x) + σ)` is `(ψ_k x', T_k + t(x'))` with `x' ∈ L'` (the capture child at the
centre of the ball), and the locally uniform density convergence on `L'`
(`limitRowGlueDensityTendsto`, accuracy `c`) gives the floor `c`. -/
theorem limitRowGlueDensityFloor_of_children (hcap : LimitRowGlueFloorsCaptureStatement.{u} E)
    (hpos : LimitRowStarDensityFloorStatement.{u} E) :
    LimitRowGlueDensityFloorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs
  obtain ⟨L', hL', hL's, ρ, hρ, hball⟩ :=
    hcap Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G K hK hKs
  obtain ⟨c₀, hc₀, hvc⟩ := hpos Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat L' hL' hL's
  have hdens := limitRowGlueDensityTendsto Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G
    L' hL' hL's (c₀ / 2) (half_pos hc₀)
  refine ⟨ρ ^ 2, by positivity, c₀ / 2, half_pos hc₀, ?_⟩
  filter_upwards [hball, hdens] with k hk hkd
  intro σ hσ x hx
  have hσ' : |((Z (φ (κ k))).T + (x.time : ℝ) + σ) - ((Z (φ (κ k))).T + (x.time : ℝ))| ≤
      ρ ^ 2 := by
    rw [show (Z (φ (κ k))).T + (x.time : ℝ) + σ - ((Z (φ (κ k))).T + (x.time : ℝ)) = σ by ring]
    exact abs_le.2 hσ
  have hy : riemannianEDistOf (I := 𝓘(ℝ, E))
      ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + (x.time : ℝ)))
      (G.map k x) (G.map k x) < ENNReal.ofReal ρ := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρ
  obtain ⟨x', hx', ht', hmap⟩ := hk x hx _ hσ' (G.map k x) hy
  have hs : (Z (φ (κ k))).T + (x.time : ℝ) + σ = (Z (φ (κ k))).T + (x'.time : ℝ) := by
    rw [ht']; ring
  rw [← hmap, hs]
  have h1 := hkd x' hx'
  have h2 := hvc x' hx'
  have h3 := (abs_lt.1 h1).1
  linarith

end RicciFlow.Bamler.Structure
